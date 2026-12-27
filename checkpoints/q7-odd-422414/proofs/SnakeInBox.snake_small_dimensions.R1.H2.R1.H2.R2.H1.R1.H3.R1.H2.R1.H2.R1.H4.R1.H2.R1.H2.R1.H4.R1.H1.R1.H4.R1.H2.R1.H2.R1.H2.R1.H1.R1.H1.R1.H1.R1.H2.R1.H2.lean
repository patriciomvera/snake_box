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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133603213631667) (lf 14698504347) (lf 3408175)) (node (lf 1812127763) (lf 102816351084699) (lf 136905372803241) (lf 3178861)) (node (lf 319523) (lf 7047028807) (lf 1085497268139327664) (lf 15436333158)) (node (lf 129205167022219) (lf 63227623530515) (lf 8389615731) (lf 131953878499386))) (node (node (lf 11208351879) (lf 16443187381) (lf 1135026967093543068) (lf 3440955)) (node (lf 5838659591) (lf 103916399599773) (lf 15906726115) (lf 3424633)) (node (lf 98967590600866) (lf 58829979607051) (lf 133605831098546) (lf 14362001443)) (node (lf 15906349229) (lf 14564368595) (lf 14020102025499227619388) (lf 14362001475))) (node (node (lf 10403029131) (lf 101167352037526) (lf 860261) (lf 3490127)) (node (lf 466967) (lf 12953551032) (lf 139104127639757) (lf 3473791)) (node (lf 8486285992611741450374) (lf 1679563) (lf 136905641074869) (lf 12886327342)) (node (lf 11879702671) (lf 119311441748119) (lf 14093889000144529768510) (lf 138552290541646))) (node (node (lf 5301723143) (lf 864792845495992488) (lf 15504007367) (lf 3318163)) (node (lf 102815008776331) (lf 47834057990151) (lf 1695919) (lf 15704752234)) (node (lf 1400875) (lf 936862535504150670) (lf 70926621122665) (lf 117659958689846)) (node (lf 132504104607913) (lf 8120901705) (lf 3547567) (lf 15435874405)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 8929061901273753084066) (lf 1794253) (lf 3522863)) (node (lf 5570256915) (lf 103366643761306) (lf 1117020816129196200) (lf 3408241)) (node (lf 1368227) (lf 14564335817) (lf 111830139851395719213367378) (lf 16644292728)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 8255332459) (lf 1572931))) (node (node (lf 13356032135) (lf 31339772796967) (lf 1777873) (lf 3350935)) (node (lf 100615985488019) (lf 139101174472885) (lf 129207851638955) (lf 3187075)) (node (lf 56628540153895) (lf 129207314784459) (lf 66528306159669) (lf 15435874339)) (node (lf 34637770743847) (lf 16443449557) (lf 16980484285) (lf 16107044931))) (node (node (lf 13624270987) (lf 66524279136309) (lf 65427989127267) (lf 3359063)) (node (lf 50031738707979) (lf 614467) (lf 1080994218401956012) (lf 1277987)) (node (lf 3288670247) (lf 1679501) (lf 8121147507) (lf 119858445107246)) (node (lf 11745419407) (lf 972895731106496662) (lf 3162371) (lf 128657222615126))) (node (node (lf 96217938911371) (lf 34638710399019) (lf 1044962122311188646) (lf 3342691)) (node (lf 120409073868939) (lf 118211393167559) (lf 62129722695729) (lf 16912711804)) (node (lf 32438747488267) (lf 62127843434569) (lf 113643749955258445950812216) (lf 131953610063926)) (node (lf 63225878454323) (lf 16711885015) (lf 3178789) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 14698586269) (lf 3359031)) (node (lf 14161207443) (lf 68723570860077) (lf 59930565173291) (lf 3539313)) (node (lf 368681) (lf 14564270217) (lf 134706483716307) (lf 12214255651)) (node (lf 90673421238059478307651596) (lf 120410953375891) (lf 8255266875) (lf 1572965))) (node (node (lf 1138699) (lf 93696104730989123407757334) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 118208171532423) (lf 9298010295745849426076) (lf 62129722712141) (lf 3416479)) (node (lf 88859811120682653817520134) (lf 129207314768011) (lf 68727597867061) (lf 16107044899)) (node (lf 11142112670088899674126) (lf 52232775721043) (lf 1056863) (lf 117661569302606))) (node (node (lf 95118293049483) (lf 8120639529) (lf 57731273252903) (lf 3490135)) (node (lf 102815008792731) (lf 1679561) (lf 1974503) (lf 12483526714)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 7986896999) (lf 131953073193006)) (node (lf 62125695688749) (lf 118211594469526) (lf 3285391) (lf 138552827412566))) (node (node (lf 113810124955783) (lf 32439015923739) (lf 66527500755017) (lf 3457383)) (node (lf 8043618172539877081226) (lf 127008023109831) (lf 13577380161132188991568) (lf 12215107638)) (node (lf 90067113590792198824411146) (lf 14027448525) (lf 136905641107641) (lf 12886425658)) (node (lf 63225610002451) (lf 1117012018962530504) (lf 3326245) (lf 133056342933606)))) (node (node (node (lf 4765048839) (lf 12416622771) (lf 1745053) (lf 3506487)) (node (lf 99516339626131) (lf 106115557187741) (lf 13355992207901063921738) (lf 3506547)) (node (lf 1482915) (lf 58829174317131) (lf 134156727894226) (lf 1572899)) (node (lf 15906218155) (lf 1089988771796639890) (lf 70926889492541) (lf 16241918066))) (node (node (lf 2885902347) (lf 101717107859607) (lf 128658297348258) (lf 3359055)) (node (lf 963857191810515078) (lf 4228309039) (lf 68727060930637) (lf 3359103)) (node (lf 100617059360903) (lf 1679437) (lf 139104664576213) (lf 16644333688)) (node (lf 97318524510351) (lf 103367511432038939215151174) (lf 1007679) (lf 128656685744206))) (node (node (lf 1171471) (lf 136902151184567) (lf 13208400238713586106406) (lf 3440987)) (node (lf 120407060603019) (lf 1630279) (lf 1925327) (lf 14362574934)) (node (lf 12416589993) (lf 14027448463) (lf 7986798647) (lf 102266795671606)) (node (lf 106114751783085) (lf 66526426882121) (lf 3416479) (lf 131956025983066))) (node (node (lf 401423) (lf 94905178124557991190806554) (lf 136905372803303) (lf 3391851)) (node (lf 10671571094) (lf 1035941177416278150) (lf 16175177905) (lf 13825720398)) (node (lf 102815948431499) (lf 16174948553) (lf 136905573990584) (lf 119859250413626)) (node (lf 100617462112403) (lf 12765696389844702937114) (lf 3162411) (lf 133056611369066))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 133602945163411) (lf 120410684874907) (lf 3440943)) (node (lf 3422740499) (lf 846779546229620890) (lf 132506789159081) (lf 3244397)) (node (lf 352291) (lf 14027399367) (lf 1990771) (lf 15704768618)) (node (lf 6862972516324592599178) (lf 63228026216531) (lf 8389615723) (lf 133053390143546))) (node (node (lf 13355835527) (lf 16443220149) (lf 6376087639) (lf 3473723)) (node (lf 5838921751) (lf 139100906021037) (lf 15906726059) (lf 3449251)) (node (lf 1368103) (lf 99739700883462732043010058) (lf 2007157) (lf 14362632278)) (node (lf 15906218125) (lf 1745107) (lf 14020102025499227553852) (lf 14630469699))) (node (node (lf 11476770955) (lf 100617260679318) (lf 893029) (lf 3539279)) (node (lf 729145) (lf 12953551024) (lf 139104127639725) (lf 3506559)) (node (lf 8486322021408760414342) (lf 1712333) (lf 1117027414004367540) (lf 11677491246)) (node (lf 96218744414351) (lf 119311441649815) (lf 8658067577) (lf 119861129461846))) (node (node (lf 5301985295) (lf 1116994424628740264) (lf 15504007335) (lf 3514795)) (node (lf 120407194820747) (lf 56630151012359) (lf 1080992568866095278) (lf 16107405424)) (node (lf 32438747504683) (lf 1712209) (lf 66528306077753) (lf 119858981978166)) (node (lf 1080961229026328744) (lf 14564384981) (lf 3383707) (lf 15704342629)))) (node (node (node (lf 1335435) (lf 8929043885775664726162) (lf 2072795) (lf 3162419)) (node (lf 5570453523) (lf 102816283967642) (lf 1117024664621220008) (lf 3441009)) (node (lf 1400995) (lf 15638077641) (lf 111830139851395719213367346) (lf 16912728188)) (node (lf 3288703019) (lf 120410953392339) (lf 8255332443) (lf 13825998926))) (node (node (lf 7305658333200028598407) (lf 65424633258023) (lf 1769680) (lf 3547567)) (node (lf 118208171532435) (lf 106115557073053) (lf 1062978719843958954) (lf 3219847)) (node (lf 30239724199943) (lf 120410282221707) (lf 68727329415253) (lf 15436374118)) (node (lf 25841409253391) (lf 2007253) (lf 139104597409980) (lf 16241279043))) (node (node (lf 11476885643) (lf 3825655849) (lf 57731273482311) (lf 3408215)) (node (lf 1270046982567772170) (lf 680003) (lf 1135037413930401964) (lf 1335452)) (node (lf 3825541159) (lf 1695823) (lf 8121147495) (lf 11677769774)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3187075) (lf 131955757547606))) (node (node (lf 113810124955787) (lf 33539064487979) (lf 1908841) (lf 3359079)) (node (lf 6862900449933387776138) (lf 113812943986823) (lf 70926084186193) (lf 1294371)) (node (lf 58827831894059) (lf 7583965263) (lf 113643749955258445145505848) (lf 133053121708086)) (node (lf 63225475784723) (lf 136903762043081) (lf 3227941) (lf 16912449637)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 16980336845) (lf 3408183)) (node (lf 12013756563) (lf 1423171021246464044) (lf 59930564976683) (lf 3359091)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 134706483716275) (lf 12215148598)) (node (lf 11879686315) (lf 133605092909203) (lf 8255135803) (lf 15436611686))) (node (node (lf 1812062219) (lf 93696104730988573316399126) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 118209782210711) (lf 9298023808193998979228) (lf 62129722712109) (lf 3441021)) (node (lf 100617059377319) (lf 981897982156300426) (lf 139104933028083) (lf 16107462768)) (node (lf 11142112670088899641358) (lf 52232775721031) (lf 1056831) (lf 119860592590926))) (node (node (lf 112711552966797) (lf 106115288719541) (lf 65427854647335) (lf 3539287)) (node (lf 120407194837147) (lf 1745097) (lf 1974479) (lf 1573020)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 7986896983) (lf 133052584837166)) (node (lf 62125695688745) (lf 1777753) (lf 3293443) (lf 14630559834))) (node (node (lf 113811198828687) (lf 94905178124558541550665770) (lf 66527500754985) (lf 3506535)) (node (lf 12684861595) (lf 118211393151111) (lf 13577380161132188991536) (lf 12483543098)) (node (lf 90068884478223274941366282) (lf 14027448521) (lf 136904835801273) (lf 12482797626)) (node (lf 92487031301390908245950482) (lf 1794139) (lf 3162407) (lf 136354877866086)))) (node (node (node (lf 79187223900077411688054791) (lf 12685058227) (lf 2072781) (lf 3522871)) (node (lf 116558702747794) (lf 139101174472891) (lf 13355992207901063921706) (lf 3252619)) (node (lf 1417385) (lf 58829979639883) (lf 134156727894194) (lf 1573027)) (node (lf 12685025453) (lf 1089990970819895442) (lf 68727329366077) (lf 16644571256))) (node (node (lf 5033385995) (lf 100617327796375) (lf 133056343859362) (lf 3408207)) (node (lf 963870386419851410) (lf 106115557171377) (lf 68727060930605) (lf 3383707)) (node (lf 127005875364007) (lf 5436448843) (lf 139104664576181) (lf 16912769148)) (node (lf 11879702699) (lf 103367511432038939215151126) (lf 974943) (lf 131955220676686))) (node (node (lf 3154239499) (lf 136901614297257) (lf 13208400238163494748198) (lf 3473755)) (node (lf 120409073885339) (lf 47834058006599) (lf 1925295) (lf 14631010394)) (node (lf 15637815465) (lf 13893198023) (lf 7986667575) (lf 12886392886)) (node (lf 106114751783081) (lf 5973401673) (lf 3449251) (lf 133055537627226))) (node (node (lf 663567) (lf 103916399648939) (lf 136904835915977) (lf 3457387)) (node (lf 10671571086) (lf 1035945575462789254) (lf 16175145169) (lf 14362591318)) (node (lf 129205167038635) (lf 1080978823360118984) (lf 1121530463204868280) (lf 12483076154)) (node (lf 133602945179827) (lf 104576584825607806998102042) (lf 3244331) (lf 136355146301546))))) (node (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 133603213598867) (lf 120410617757850) (lf 3457327)) (node (lf 5570224147) (lf 103366643826858) (lf 136904835670185) (lf 3342701)) (node (lf 417827) (lf 14564270279) (lf 64329148424243) (lf 16107421808)) (node (lf 8633859947400709554314) (lf 50033618214931) (lf 8389615707) (lf 136351925076026))) (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 6376087631) (lf 3522875)) (node (lf 47832446984211) (lf 139100906021021) (lf 130307900334251) (lf 3473785)) (node (lf 30239724216359) (lf 120410416455883) (lf 68727597867123) (lf 14630469667)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 16980549869) (lf 15435874371))) (node (node (lf 10403045515) (lf 1515577) (lf 958565) (lf 3162451)) (node (lf 1269787) (lf 12953518256) (lf 139104396091597) (lf 3539327)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 1135041812513849524) (lf 113261375242286)) (node (lf 11745452199) (lf 118211661586583) (lf 8658067569) (lf 14362124374))) (node (node (lf 43433863536651) (lf 1116998273120764072) (lf 127008828350631) (lf 3162467)) (node (lf 120409073901723) (lf 56630687883271) (lf 1974385) (lf 16241623154)) (node (lf 58827026571307) (lf 62127843434573) (lf 113643749955258445950943320) (lf 126456051843126)) (node (lf 1466419) (lf 136903762043093) (lf 3522823) (lf 16107044965)))) (node (node (node (lf 1335443) (lf 8929061900174174208146) (lf 1794205) (lf 3277107)) (node (lf 10403111059) (lf 1548349) (lf 1925227) (lf 3457393)) (node (lf 1466531) (lf 14027399305) (lf 111830139851395719213236274) (lf 11677319203)) (node (lf 4094009387) (lf 133605092925651) (lf 8255332411) (lf 14362869846))) (node (node (lf 73735) (lf 93696104730989123407855654) (lf 1859683) (lf 3178821)) (node (lf 118209782145171) (lf 139101174472877) (lf 1941613) (lf 3375485)) (node (lf 56628540203047) (lf 129207314800843) (lf 68727329415221) (lf 15704342563)) (node (lf 91276186993368266130636814) (lf 1745045) (lf 1056891) (lf 16643981379))) (node (node (lf 13624369291) (lf 66524279136297) (lf 57731273482279) (lf 3424599)) (node (lf 87421711769747) (lf 811075) (lf 1135039063399170220) (lf 11678220334)) (node (lf 7046766631) (lf 43435743043599) (lf 8121147479) (lf 126455514972206)) (node (lf 1450033) (lf 972895731106496662) (lf 3195139) (lf 133055269191766))) (node (node (lf 113811198697611) (lf 33539064487963) (lf 66528037642343) (lf 3408231)) (node (lf 8043492070650799079562) (lf 127008023060679) (lf 62129454063665) (lf 1335454)) (node (lf 58827026554891) (lf 7583965261) (lf 136905641238745) (lf 136351656640566)) (node (lf 32439284424723) (lf 16711885013) (lf 3260709) (lf 128658296356966)))) (node (node (node (lf 2617368583) (lf 4094107701) (lf 14698520733) (lf 3424567)) (node (lf 14161240211) (lf 106115557187765) (lf 67627146567723) (lf 3391859)) (node (lf 1384611) (lf 1663051) (lf 134706483585203) (lf 12482723875)) (node (lf 12684992683) (lf 133605361344659) (lf 2072701) (lf 15705047146))) (node (node (lf 2885804043) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3293511)) (node (lf 118209782145159) (lf 4228341815) (lf 68726792478797) (lf 3473789)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 136905641320661) (lf 16241279011)) (node (lf 11142112669538808283150) (lf 48934106488855) (lf 1007735) (lf 13825253454))) (node (node (lf 112160656171146) (lf 136901614297269) (lf 13208400238713586335814) (lf 3359067)) (node (lf 102814874558611) (lf 1745101) (lf 1974447) (lf 1278019)) (node (lf 11342766217) (lf 12322848423038629232654) (lf 7986896951) (lf 136351119769646)) (node (lf 7583703087) (lf 66526426882133) (lf 3326211) (lf 126458467762266))) (node (node (lf 927837190347636870) (lf 94905178124558541550665754) (lf 66528037642313) (lf 3539303)) (node (lf 846763051944411276) (lf 127008023044231) (lf 13577380161132188794928) (lf 1573022)) (node (lf 102816082665643) (lf 16174948559) (lf 136905574121688) (lf 113262180548666)) (node (lf 92487031319405306755432466) (lf 12765696389844703002698) (lf 3211559) (lf 138553901154406)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 1679517) (lf 3359035)) (node (lf 116560313360530) (lf 103916399665309) (lf 13355992207901063725098) (lf 3375481)) (node (lf 1482921) (lf 50033081278475) (lf 134156727763122) (lf 13825064995)) (node (lf 11879686285) (lf 7852433491) (lf 14020102025499227619436) (lf 16913006716))) (node (node (lf 5033517067) (lf 101167352135846) (lf 133056612294818) (lf 3440975)) (node (lf 963870385950048390) (lf 106115490054320) (lf 110016824881924623227781164) (lf 3408255)) (node (lf 127005875298439) (lf 7315497035) (lf 139104933028053) (lf 100067235512366)) (node (lf 97318524477583) (lf 103367511432038939215052822) (lf 974911) (lf 133054732320846))) (node (node (lf 5301723147) (lf 136902151184565) (lf 15638257891) (lf 3490139)) (node (lf 102815008776339) (lf 56630151028807) (lf 1892559) (lf 1278053)) (node (lf 15637881001) (lf 13893197967) (lf 2039929) (lf 12214362166)) (node (lf 132504104607919) (lf 8120901719) (lf 3482023) (lf 136354072559706))) (node (node (lf 663601) (lf 103916399648923) (lf 136904835915945) (lf 3506539)) (node (lf 10671538318) (lf 1646665) (lf 16174948529) (lf 14631026778)) (node (lf 102816082649227) (lf 1728595) (lf 136904768684216) (lf 126456320278586)) (node (lf 133603213615283) (lf 14698569931) (lf 3457325) (lf 138554169589866))))) (node (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 6863008549520194945170) (lf 1794261) (lf 3506479)) (node (lf 3422773267) (lf 103366643826842) (lf 1080992019110232232) (lf 3375473)) (node (lf 811043) (lf 15638012103) (lf 63228563054643) (lf 16241639538)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 8389615675) (lf 138550948364346))) (node (node (lf 13355901063) (lf 1499191) (lf 6376054863) (lf 3326269)) (node (lf 47832446984199) (lf 106115557138589) (lf 15772442795) (lf 3539321)) (node (lf 56628003282983) (lf 113813212455051) (lf 66528306159701) (lf 14631067738)) (node (lf 1433647) (lf 1777877) (lf 16980549821) (lf 15704342595))) (node (node (lf 11476787339) (lf 3825655861) (lf 1892455) (lf 3342675)) (node (lf 50031738707987) (lf 581699) (lf 139104396091565) (lf 1294492)) (node (lf 1384489) (lf 1941709) (lf 1135043461982617780) (lf 117659421818926)) (node (lf 11745452175) (lf 118761685926086) (lf 8658034801) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 1531963) (lf 15503777959) (lf 3309923)) (node (lf 120409073868947) (lf 98531217785703672605851654) (lf 70926084186217) (lf 16644276344)) (node (lf 58827831877675) (lf 5436465229) (lf 113643749955258445950943288) (lf 128655075131446)) (node (lf 32439284441139) (lf 14564384969) (lf 3244315) (lf 16241279077)))) (node (node (node (lf 89070240874630) (lf 3825639475) (lf 16980336853) (lf 3309875)) (node (lf 12013723795) (lf 68723570860085) (lf 59930565173323) (lf 3482023)) (node (lf 1859747) (lf 15638143177) (lf 111830139851395168316571698) (lf 11678277678)) (node (lf 7315267629) (lf 133605361377491) (lf 8255266907) (lf 14631305306))) (node (node (lf 13422895238) (lf 93696104730989123407855638) (lf 63229100089443) (lf 3227973)) (node (lf 100615985488007) (lf 139101174472861) (lf 68727060930667) (lf 3391869)) (node (lf 56628540137479) (lf 120410416439435) (lf 68727597867093) (lf 15704809578)) (node (lf 11142112670088899674150) (lf 1761367) (lf 1056887) (lf 16912449603))) (node (node (lf 13624500363) (lf 8120639543) (lf 65427989127239) (lf 3473751)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 1974507) (lf 12215091254)) (node (lf 7046832169) (lf 12322848423588720623686) (lf 8121147447) (lf 128654538260526)) (node (lf 3288719405) (lf 118761685827734) (lf 3227907) (lf 136353804124246))) (node (node (lf 96217938911367) (lf 33539064422427) (lf 62129454243881) (lf 3424615)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 70926083956785) (lf 11678236718)) (node (lf 58827831861259) (lf 7583965257) (lf 136905641238713) (lf 138550679928886)) (node (lf 63225878470707) (lf 16711885001) (lf 3309861) (lf 131956831289446)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 2072789) (lf 3473719)) (node (lf 14161436819) (lf 106115557187757) (lf 58830516477995) (lf 3424627)) (node (lf 1417379) (lf 50033081294923) (lf 133605898215603) (lf 12483584058)) (node (lf 11611234445) (lf 981902380739747986) (lf 70926889558125) (lf 16107700336))) (node (node (lf 5033287691) (lf 101717107957911) (lf 133606435250403) (lf 3162443)) (node (lf 819742003734659206) (lf 4228341807) (lf 68726792478765) (lf 3539325)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 136905641320629) (lf 16241680498)) (node (lf 97318524510375) (lf 52232641470535) (lf 1007711) (lf 126457662455886))) (node (node (lf 112161729912970) (lf 106115288719529) (lf 13208400238713586335782) (lf 3391835)) (node (lf 102814874558603) (lf 14228750536) (lf 1925351) (lf 13825704014)) (node (lf 15637749927) (lf 14027448519) (lf 7986798679) (lf 138550143057966)) (node (lf 7583703081) (lf 5973401685) (lf 3350935) (lf 128657491050586))) (node (node (lf 5435940877) (lf 94905178124558541550600218) (lf 66528037642281) (lf 3359083)) (node (lf 87421577519247) (lf 963883583378350214) (lf 13577380161131920359472) (lf 1294403)) (node (lf 96218878664843) (lf 16174948557) (lf 136905574121656) (lf 117660227125306)) (node (lf 102816619602099) (lf 12765696389844703002650) (lf 3326247) (lf 131957099724906)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 2072733) (lf 3391803)) (node (lf 1237015) (lf 139100906021045) (lf 13355992207350703931434) (lf 3408249)) (node (lf 1482925) (lf 58829174300683) (lf 1099011914909499570) (lf 13825761358)) (node (lf 15906250925) (lf 7852466261) (lf 114852675792889672658419772) (lf 13825065027))) (node (node (lf 9597722763) (lf 101167352135830) (lf 827491) (lf 3457359)) (node (lf 963870386419851398) (lf 106115490054320) (lf 139104396091627) (lf 3441023)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 139104933028021) (lf 102266258800686)) (node (lf 11879702695) (lf 103367511432038389123694614) (lf 778303) (lf 136353267253326))) (node (node (lf 3154239495) (lf 136902151184553) (lf 128108608643271) (lf 3539291)) (node (lf 120407194820755) (lf 56630687948871) (lf 1892527) (lf 15436316774)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 66528440393833) (lf 113261912113206)) (node (lf 132504104607917) (lf 8120901717) (lf 3514795) (lf 138553095848026))) (node (node (lf 1204243) (lf 103916399583387) (lf 136905372803273) (lf 3539307)) (node (lf 87421510402190) (lf 5973286983) (lf 132506789224625) (lf 1294437)) (node (lf 129205167055019) (lf 50033618231379) (lf 1121530463204868280) (lf 128655343566906)) (node (lf 102816619585683) (lf 14698569883) (lf 3359023) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d02405c38f078d 0xb3422a480d83aa 0x41c22b480f858e 0xc2416b48118202) (w 0x20562a584549027 0x180a40bc6bb0cd5 0x206e33788198d46 0x1a8240ec0c5050d)) (q (w 0x1a8c345481f8d46 0x208e27b88218d42 0x1d32412c6bb0bfd 0x152c2b2482788da) (w 0x1ae42e0482988da 0x1a842b4482b8bc6 0x1aec35c482d8bb6 0x115440b869c905f))) (q (q (w 0x20c62a5846d1052 0x19c230ec6bb0c39 0x20d622d88338bba 0x1a7241bc153047d) (w 0x20e62e0882f905e 0x1ae441dc6bb0d0d 0x20f609681ae8d73 0x170241fc8250d0d)) (q (w 0xadc3a048418d86 0x163c2c887789087 0x152c2a687c6908b 0x1fcc2ab87ce908f) (w 0x15343a34847908e 0x156c3b648498eaa 0x153c3b0484b8a9a 0x1d92425c84b0f9e)))) (q (q (q (w 0x1fca426c54b0a9e 0x2136426876d0ab2 0x1bcc427c16b0361 0x81400748518dde) (w 0x1aa43054853821a 0x7ce08981f30bd2 0x151a305c0b301fd 0xa3c2cf48558442)) (q (w 0x13ca42bc5c30a62 0xf3a42cc1d308ee 0x19aa42dc3030612 0x1164278885d9076) (w 0x152c2e184af08da 0x15ac41084f290bf 0x170c430c4af08da 0xa3440e48638a96))) (q (q (w 0x219610c8206903b 0x219e0ca81990b55 0x21a63c7840b0f39 0x21ae3ce82990f0d) (w 0x21ac15782a50ee1 0x21b61ba842a90d7 0x3a437c07301f5 0x1cc3af48718e46)) (q (w 0x1a400748738e7a 0x21de39e871310eb 0x18fa43cc5e30d59 0xde4215463f8d1e) (w 0x1906331864090f7 0x176c30a487d8c0e 0x220621186fc90ff 0x1952441c2b50de5))))) (q (q (q (q (w 0x16143c348858d76 0x1ac430f48878ef2 0x222e393800e9113 0x3a446c73b001d) (w 0x1c5c007488f8e36 0xb140cd82b08e2f 0x175c31948918582 0x22562f882cf1127)) (q (w 0x105c44bc37305ad 0x226e21588998836 0x170244ec409112d 0x105c16b46bf8d7e) (w 0x67c161489f8836 0x109421387c29143 0x222c03587b29147 0x229e2ee8604914b))) (q (q (w 0x91411848a98366 0x1e2c27087409157 0x22be1b882d6915b 0x109c37d48b18f16) (w 0x108c3b148b38df2 0x38c00748b58ec2 0x1f0c45cc0df116f 0x22ee21284270e46)) (q (w 0x186245ec6bb0c21 0x1a8c32645df8bbe 0x22fe35d86488c9b 0x23063e8854d1011) (w 0x230e27b85e10d21 0x23163df854f0ebd 0x231e3c6855b0eb5 0x2326378855b0df5)))) (q (q (q (w 0x1b02389c713001d 0x170430288cb8d1e 0x1822466c1b30c0b 0x23460d988cf8bc2) (w 0xef4469c64d0c79 0x76416148d586a6 0x1aba46cc2ad11af 0x1ac07d48db8d62)) (q (w 0x48246fc0e111bb 0x1cec3ab88e183b2 0x23962c085a091c7 0x17b40fa85d10c19) (w 0x238c0ed87568ba3 0x183639181208bdb 0x482471c62d059d 0xab4161473b8e76))) (q (q (w 0x1ddc2a6878491cf 0x44c2eb85f091d3 0x17c632483bc8baf 0x15e2324c06901f5) (w 0x76c47048eb8a66 0x23b614d828691c3 0x3fa477c0470515 0x1ac44748f181ca)) (q (w 0x1ac034874491e7 0x424086824291eb 0x38403480fe91ef 0x23ce479878a91f3) (w 0x223a47dc2b90e81 0x3a47ec0e101ba 0x1e6a47fc0e101ba 0x1e62480c75b0a9e)))))) (q (q (q (q (q (w 0x3a481c78d0aa6 0x3e411f80450126 0x184a482c0b301fa 0x8cc13a89079112) (w 0x242e299851a9213 0x21d243cc8790c71 0x21d607c80fb0156 0x18e2486c0df01f1)) (q (w 0x1ac432b490f8d76 0xfdc488c64b0caf 0x24562e1870a9227 0x116248bc5c30f35) (w 0xdd440149198cde 0x14cc2ba491b8f82 0x24662ed8918923b 0x185248fc8330c9d))) (q (q (w 0x8c40d988199032 0x248e0ef82c29243 0x2496084810d0479 0x6fc493c21b0479) (w 0x1f5a494c92511c2 0x2116422877f0b26 0x24ae37782b70de5 0x249409d892711c1)) (q (w 0x220644086fa91c3 0x1fc4492c3830fa9 0x1c1c10086f2925b 0x24be38585810b0e) (w 0x24c63c783830f31 0x1c14499c46d08b1 0x217427b49358e02 0x1c14236893510bb)))) (q (q (q (w 0x1c3c00749358e02 0x37c211878e8e1f 0x22ee45d88f30f1a 0x3a49bc8f7001d) (w 0x10bc381471f8e3e 0x24d249dc7071273 0x50249ac7090a96 0x15443e6493d8212)) (q (w 0x198c361493f8aae 0xa540fb82848d87 0x1a362ee868c9283 0x19da1a2c3450999) (w 0x250e34e86778d76 0x98a410c8210ad5 0x1a5a4a2c11b023e 0x1aec34946978d46))) (q (q (w 0x1d8c09687d48d27 0x25263498686928f 0x252e34a86b10c25 0x15aa4a6c21f0561) (w 0x176c359494f8d3a 0x3a4a8c6a10b42 0x22da4a9c0b10156 0x3f407d808d0162)) (q (w 0x86410f8286916f 0x255e46d869e92ab 0x6d24acc8190459 0xedc22d495b9032) (w 0x1aa42e443b78a1e 0x44c00085e912bb 0x5960b2816d12bf 0x1a520b6c5250e11))))) (q (q (q (q (w 0x1a4c34e49618d62 0x252c11749638a16 0x16fc2db850b1297 0x259e0b581b492cb) (w 0x37c4b4c0a901f1 0x1a54358866c92d7 0x5b60b6870a8cdb 0x17262e585c90001)) (q (w 0x3ea2e5c82d0d65 0x236c344482d81a6 0x25be292850c92db 0x187c4b8c6b10c01) (w 0x1e140b587548c3f 0x16dc0f7827892e7 0x4b40da49758b7e 0x17862f0862492ef))) (q (q (w 0x10ea312c12d08b5 0x1c407e443b821e 0x25ee2ee861692f3 0x15aa4bec09101f1) (w 0x20ec31c497f88da 0x20ee41084f68c73 0x143a4c0c9070459 0x11c07d498383de)) (q (w 0x10124c3c04b130b 0x150a4c4c0e70722 0x774382498b8752 0x263e4b88694931b) (w 0x19ea4c8c3ff0511 0x25ec33849938d1e 0x26560f7827492f7 0x19e24cbc16b0939)))) (q (q (q (w 0x148c2d549998d62 0x9407e499b895a 0x267e12b82be933b 0x6c24d0c5e104e5) (w 0x25c433c483f907e 0x268e096822c92e3 0x3e24d2c0ab01f1 0x1aa432249a7818a)) (q (w 0x1a5433783b68c8b 0x180430185d90bb6 0xede2df85b7036a 0xc8c31686a90c6d) (w 0x23c07c4323859e 0x10ac203889c8c6f 0x1c4039870e8d2b 0xcb61968404913b))) (q (q (w 0x1d024d4c1cd09e9 0x25fa4d5c6f500e6 0x168a4d6c5bb0b62 0x58414549af895e) (w 0x25c04888369363 0x13742028145127a 0xd8403988bb11e6 0x101c20482d706e6)) (q (w 0x109c3c586f50e36 0x22ee3c684230f1e 0x1bd445d80711339 0x22ee3c684270f16) (w 0xdcc4d9c3050855 0x26d6203840905ae 0x1e3a4dbc5470a35 0x109c3c58423136a))))))) (q (q (q (q (q (q (w 0x3ea45dc8bb0f1a 0x93c3cd49b59172 0x26ee07e86f49373 0x13740a249bd804a) (w 0x26f44da49bf89c2 0x108c3c786f50e36 0x7543cb49b58f1a 0x1e2c1ae89b49383)) (q (w 0x22ee45d878d084e 0xf2c17483e305ad 0x2cc37a49b587a2 0x271645c80f89387) (w 0x109437a878f0166 0xf9c17483ce938f 0x26f601089bc9393 0x13d24e5c38f0809))) (q (q (w 0x1c6c4e349cd895e 0x19ba4e3c9bd1176 0x2cc07c46a38d46 0x24f24e8c8bb139f) (w 0x1cc0498837906e 0x3f4059878b11e6 0x26f41e882f113a2 0x22ec05989c70f16)) (q (w 0x25447980fc93a3 0x2cc4e389bd13a2 0x13740a049d39176 0x1cc04b823f02a6) (w 0x27444e980ff11e6 0x26f445d871b0166 0x22c20a0c9c70f16 0xb5a458c78b06e6)))) (q (q (q (w 0x50437a49bd8812 0x271e1ab83c68283 0x22ec1a588b107c6 0xf2c1d382d693a3) (w 0x5124e9c34310b6 0x50438d89d589c2 0xa41b049d789ba 0x27444eb89d98042)) (q (w 0x275e01088b693a3 0x1e3c4eb88b90809 0x27443c584250dea 0x23ca4e8c8bb0e36) (w 0xf3a479c78b00e2 0x1e2c4df80250052 0xe2c1f1878f084a 0x27440a088bb0e36))) (q (q (w 0x13744ec89d493b7 0x50438d878b1162 0x22e443a49d593b6 0x2034031892093bb) (w 0xde43cd8797049e 0x1514189809f0af6 0x54c0ab8155079e 0x51409f82ed023a)) (q (w 0xb5c1f389dd0e82 0x16fc2dd84090816 0x5043ad81230e36 0x1e3c1c786f513b6) (w 0x22ec4e889d5084a 0x109437a878f13ae 0x55645d871b13aa 0x1e6c434836b10bd))))) (q (q (q (q (w 0x10943ca87970afa 0xc1c26d84d502a6 0x5140a1878b060a 0x119c1ad879305f2) (w 0x5540a081230e36 0x1bd20a2c02905b2 0x22ec1c883d10156 0x26fc3c54313828a)) (q (w 0x15ee3c7842506b7 0x12400781410626 0x3fa189c71b02aa 0x254c2bd885f81be) (w 0x3c18981411176 0xf1a189c6f50e36 0x10943c783e707fa 0xd6c45d8155028a))) (q (q (w 0xf1a2bdc1410e36 0xcac16b838b07c6 0x51445d84250f1e 0xd6c0aa83130af6) (w 0x13ca0aac1410e36 0xc4e0d784570922 0x176c2ff866b0d16 0x26b434e86a10bc6)) (q (w 0x1e6c127846d101a 0x1e5c3ca83d307d2 0x134c26c83cf0f26 0xd2c26e88ad09c2) (w 0x48c2df85bb0b62 0x5140a0875b1176 0x1e3a0a0c155004a 0x1e2c21286f5116e)))) (q (q (q (w 0x22ec0aa80210282 0xf9c16b41418e36 0x5561e5814587c6 0x91412782410eb5) (w 0xd6e17983d08657 0x6ba248c0e50de9 0xfbc16b457b9032 0x22ee1ae89ba916f)) (q (w 0xf22490c1450855 0x103436949bf828a 0x275608d826493a3 0x1bd41e8840301f1) (w 0x109c3c684250f1e 0x27124ebc8bb0f16 0x26ec38d89d70046 0x1e2c212878f0dea))) (q (q (w 0x135c21d48bb9176 0x5141e749bb8956 0x275e1d182d6938b 0x1e74195880d10c5) (w 0x5141f4841b0f36 0xf3c3cb879507a6 0x1e4c27084d309b2 0xcae0a0878b09ba)) (q (w 0x26fc4edc3ff01f1 0x109437a878f0812 0xb940b2432b8656 0x126c22d846f0a5a) (w 0x19e433784f30b3a 0x17642ed86870d5a 0x17fc30086030bc6 0x1d6c217812d0366)))))) (q (q (q (q (q (w 0x25c1ca82430f32 0x1e5420284af101a 0x1fc06f87930f2e 0x23cc26e84d309b2) (w 0xd8427080591356 0x1e3c43484071162 0x1bd421384230f16 0x16dc2d8832b0f1a)) (q (w 0x1e2438c85bf0b76 0x50645d81410f22 0x15d42be82210a89 0x17664e8878e8657) (w 0x1a9a33cc4071379 0x25407c48bb91a2 0x5041af878a91a3 0x3e20a0c5d9084a))) (q (q (w 0x26fe12189ab8126 0x50637a814101f9 0x72a4eec3dd0ad1 0x79414549df832a) (w 0x1e4c217879493c3 0x241e483822e93c7 0x15d24bdc97b0461 0x11ac2be49e58a46)) (q (w 0x180c338831293cf 0x178c2ed85dd0d0e 0x8c430886150c2e 0x16ec2d8824f08da) (w 0xd82189c12d0b7e 0x10ac1e18145064e 0x23cc38d89530f16 0x1e3c37a80ab084a)))) (q (q (q (w 0x121a193c14113a2 0x17762ba857902ba 0x1e4c3ca83130f36 0x22b426e84d903aa) (w 0x1d6c04f83c7074a 0xdcc0a086f50166 0xdd43cb88b107c6 0x1e3c212878b064e)) (q (w 0x56c2be414193a2 0xc4a38dc1590c23 0xd5c0a0495383aa 0x1e3c212878b064e) (w 0x108c2ec414193a2 0x13ca0a0c1410f1a 0x26cc1b04327889a 0x102444b83608bb3))) (q (q (w 0x22ba44bc40501ee 0xc1444b48af86e6 0x22bc215840905ae 0x134c0f14897880e) (w 0x46420582b10586 0x39445c8115022e 0x3e4038807301a6 0x228244bc89701fa)) (q (w 0x26b21a2c3450342 0x22e62df812d1176 0x21c2304c8c30c11 0x90a45dc88b0846) (w 0x3e404988c3906e 0x73416249b38152 0x1cbc131831313d3 0x45408c872b0e66))))) (q (q (q (q (w 0xe8c1e343138aba 0x10ac1ab88af13d7 0x3c189873907d2 0x134c26c870f0e26) (w 0x109438f84dd09c2 0x2ac059809f1116 0xdcc1b889d68627 0x27be1e2836113db)) (q (w 0xd824e3c9c70855 0xf0c1f189f1915e 0x3ec02689ef138e 0x109436d49ef80d6) (w 0x25d40f7890693e7 0xb0a483c5bf0b76 0x78c4fac2c5043e 0x1b5a4fbc11d023e))) (q (q (w 0x1ab42d149f393e6 0x206411849f98bc6 0x44ae862c93f7 0x10744f9462d859e) (w 0xf8c1f382d712bb 0x27f618989ef13e7 0x27fe17c84d106f5 0x10ac1e383030686)) (q (w 0x27f618989ef13fa 0x2194103821b0581 0x137c26d84389403 0x79c0f6895e9407) (w 0x534259812b140b 0x13dc27a8231045e 0x178c2ed86870c2a 0x5ac0d885ff0c06)))) (q (q (q (w 0x17fe2df85bb0b62 0x11b4096885d08ad 0x1f5c26b87d510bb 0x1d2403181d50bfe) (w 0x280428d842d1406 0x1e8c2dd85b10ef2 0x10943b187250fa6 0x169c1118546940f)) (q (w 0x8840ac81209413 0x282416182c1128a 0x15741278a071417 0x3d2503c4250ec6) (w 0x48406780510556 0x14dc12f8421013a 0x2c2ba857d0a66 0x1efc21287dc941b))) (q (q (w 0x2846501851a941f 0x251413181e30432 0x284e16182c102b2 0x28464fb821b1421) (w 0x280c47f8a010a35 0xa64210487590ea 0x16c442e4a158536 0x33c36b485d8b76)) (q (w 0x1ee42ff805901f6 0x1dd442e87b709ae 0x1eec127874503aa 0x1c743cf87b50ebe) (w 0x281c3ec45ff8062 0x146c21685ff084a 0x284c43a8a151402 0xde45068a0f1416)))))))) (q (q (q (q (q (q (q (w 0xd0c1cd82d70616 0xf0421583630746 0x2c01889ef13fa 0x27c05980ab0626) (w 0xb5c1d183ca8627 0x45400745ff828a 0x87c1318095022b 0xbe416282c307a2)) (q (w 0x216c03a84df0382 0x1c7a42ec04506b2 0x17fa43ac88b084a 0x217421583e712ba) (w 0x17fe18980fd01f2 0x1ccc12781d51171 0x1c4c38787390e56 0xd7c1e88095001e))) (q (q (w 0x17fc26e84e109a6 0x16442e842b07a6 0xc4c07e80f9008a 0x119c0e4893c8bff) (w 0x24c12b83d10486 0x24dc47b8905012a 0x217607e80f9008a 0xf2c1af809510e9)) (q (w 0x21742ff83e9079e 0xc4c07e80f9008a 0xd7e365800e8627 0xb0c160815904c5) (w 0x25140cd82c48bff 0xb5a365c5ff0562 0x21d64fb885d86f2 0x21d4105828b0d95)))) (q (q (q (w 0xd7c0058069008e 0xc2c16b46cb81f6 0x102c20486cb0656 0x2cc1e0842b081a) (w 0xe2c1c883ff01f2 0x27fa365c313071e 0x10ac1e389c70606 0x1b2c20481450812)) (q (w 0x80412143138626 0xf3c4ed89f28d97 0x3f4038802307a2 0x10aa189c3130162) (w 0xb541f888758686 0x108c3d848b985a2 0x22ea451c8a30f66 0x23de451806b00e2))) (q (q (w 0x1b622ecc3730bb1 0x23dc07d800f019e 0x1f3a391c3130e46 0xd84457895307da) (w 0xd0419b49059146 0x121a4edc4d912bb 0x15d42bc815d0bb2 0x22bc4a983ab0f9e)) (q (w 0x22d44ed8361120a 0x1c8c0018027015e 0x1f243a387c70f96 0x136426984e109ba) (w 0x23dc07e809f1146 0x106436d47238626 0x1c8c211842b115e 0x8f2482c3131146))))) (q (q (q (q (w 0x115c4d68123048a 0x23fc33586a1041a 0x1a2c05785e30bb6 0x13dc45a842f0d0e) (w 0x75423689530fb6 0xea44fb87dd0a32 0xd8c45783ed0742 0x27c07d85bb0b62)) (q (w 0x13843a488f701fa 0x1f543eb84d30fb2 0x1c8c21187270872 0xc4c45184d909ba) (w 0xd822f1c90507a6 0x222c02685d905f6 0x19ae4ed83608bb3 0x178c2ec8003004e))) (q (q (w 0x3ec07e87230846 0xc4c45184dd11ee 0x10bc0f783b68bb3 0x148402c816b0fb6) (w 0x37404980fd0ef2 0x10e42dd808d012a 0x13643eb87c3001a 0x22d43a487d5025a)) (q (w 0x176426e80051366 0xede18988a309c2 0x115c122846b0aed 0x185433785450462) (w 0x180c1f785db113e 0x10bc0d987dd0bb7 0x27dc3ed81d512a6 0x24404780590a42)))) (q (q (q (w 0xedc07c80fb013e 0x1f643eb87d5025a 0x134c2df85bb0e92 0x22d426c800d0872) (w 0x176426e80051366 0xe9c18988a309c2 0x176c3e743b78856 0x7544a9842f0366)) (q (w 0x16429089f70f9a 0x3ec04f8091011e 0x10e42df85bb01f2 0x1f2421583a7001a) (w 0x4b426987cb09b2 0xedc21187470f8e 0x137400289b3116a 0xc4c45184e10bb2))) (q (q (w 0x6d430f89748bb7 0x148402c816b0f9a 0x37404980fd0eee 0x176c062808d012a) (w 0x1f243a387c7025a 0x10e42df83b70846 0x26cc45a84d9001a 0x13842ec84dd000a)) (q (w 0x3f21dbc3131146 0x178e07d85db811a 0x228c2ec83b706b2 0x136c03a43b78626) (w 0x10141a0835d066a 0x37c07c80fb0122 0x17661db80050012 0xb0230ac2010515)))))) (q (q (q (q (q (w 0x109c36b466f84ae 0x1c8e14b82888d43 0x1a861db840d0d41 0xb02393c8950225) (w 0x1b6244ac2c50336 0xc4c1db840d0d42 0x43c1f789b68d43 0x102400782d7021a)) (q (w 0x10ac1d083990816 0x1ac03889f7112e 0x1384269835d06b2 0x17641db83130d42) (w 0x10041ff889686b3 0xd761db835901f6 0x1b5a2ecc4270db1 0xd741ac80fb01a6))) (q (q (w 0xc2c215435d876e 0x34c2ec835c8d43 0xedc189835901f6 0xd662ec86d68627) (w 0xd762d382230565 0xbda1dbc0910179 0x1ac07e45d9860a 0x22d61c783ca912f)) (q (w 0x15e247bc3ab0a31 0x44a47fc57502ba 0xd0420245d18ba2 0x254e1008520920b) (w 0x15a20fcc1f9047d 0x1494417c5c1105e 0x195c35e49758a92 0x27be2e083f5135b)))) (q (q (q (w 0x27ce18b831d0c59 0x150a4fec3e90795 0x132a4ffc21d0a2a 0x3941434a07868e) (w 0xfd44fc86549417 0x1014254828a8cab 0x12bc24c44a981ca 0xdfc31649f98b06)) (q (w 0xfb445b4a0d870a 0x21761bb885c916f 0xfd433d868f0cb5 0xa1233dc31b093e) (w 0xf42507c21d0446 0x198c34c4a1385e2 0x146a50bc65d0a12 0xe3c3a44a198402))) (q (q (w 0x286e2c085850ea6 0x8bc2efc5df0ca1 0x287e0c08614943b 0xb12510c2af0581) (w 0x28960f08a2384ae 0x1b0e2e086c30ca1 0x17c2513c6bd0b81 0x1ac435e45f18d76)) (q (w 0x1ac62e086af8d5e 0x18cc16746bb8b3a 0x1af6356859e8c67 0x19c2514c0b30ddd) (w 0x11b440a85c11196 0x1ac07f46718ea2 0x194633186509197 0x1abe2e086af0b45))))) (q (q (q (q (w 0x1b12515c09f0779 0x170413c8a2d8bc2 0x186e315861a945f 0x28c62e0822f0d8a) (w 0x28c2519c04901f5 0x28de0518a35849e 0xf2a51cc4190d99 0xb1251dc3c7004e)) (q (w 0x5741624a3d848a 0x29060f082c2947f 0x3f2521c0d10d99 0x186c1194a45804e) (w 0x28ec17c83c6948f 0x292e1e983c69493 0x13c2526c3e90bb9 0x20e44144a4f86d6))) (q (q (w 0x2946012893c9073 0x2942529c23d047e 0x294611e823f023a 0x205235cc6b90b81) (w 0x95c11e4a5588da 0x18be31782ce94af 0x2966278896d0b39 0x15d252dc223050d)) (q (w 0x9641204a5d88f2 0x298604583f694bf 0x121a531c8af0855 0x27c07e415782ae) (w 0xb3a533c3bd14cb 0x10b428c46318c62 0x148410e854694d3 0x224c2fb4a6b8a32)))) (q (q (q (w 0xa6436642cf859e 0x29b61f48a489127 0x101232ec6630cb9 0x28b42e0466381d2) (w 0x20e641c8750945b 0x19c63a6854b0ce1 0x20e63a6854b1071 0x2922537c2b50e7d)) (q (w 0x28b413a4a7187c6 0x7341b184f6945b 0x17044d683f694e7 0x29d61d3842a935b) (w 0xd3a53bc299050d 0xbc41e34a7985be 0x29f607c86ee94f7 0x3f253fc12308ad))) (q (q (w 0x2a0e07c8a81808a 0x1d02542c41d0d99 0x15e2543c73d04b2 0x43c21c4a8984b2) (w 0x836086820c8873 0x10f209fc109027d 0x434105443d821e 0x60e08581828417)) (q (w 0x6120c3c10b030d 0x4240a141858216 0x82608682088287 0x2192103c10d040d) (w 0x1ac44e4865821a 0x280e0878a02913b 0x5ca504c3ab1411 0x171c41441738206))))))) (q (q (q (q (q (q (w 0x215e2c388569053 0x12f20fac10503e9 0xb2c1c444bd8886 0x5c608181708713) (w 0xb9a098c1010261 0x41c21942e7858e 0x10c608384308867 0x216221ac1070869)) (q (w 0x171c41848598b8e 0x28060868a009063 0x23820f9c10503e5 0x15544b248e18576) (w 0x2146495885092cb 0x592484c2b51211 0xb244f941658206 0x19562c2865493e7))) (q (q (w 0x1c02506c2cb1419 0x156c51b4935926a 0x284608c8a10946f 0x22e9c5d30001) (w 0x173400045d58baa 0x62e780008b9b 0x44a00dc5e50035 0x17ac08945cf8bd2)) (q (w 0x44e2f781128bcb 0x17020c8c5fd0321 0x1b042e045e98d8a 0x64634781908b83) (w 0x199200dc62b0035 0x1aa42f945eb8d52 0x17ce35485f88bdf 0x22e6c6ab0b99)))) (q (q (q (w 0x1a6c2f240018d36 0x17e634d862e8bcb 0x174a2fec6610c69 0x198431845d38cc2) (w 0x17de31485f68c57 0x1752313c6290c4d 0x42400745d58c52 0x46608c800e8213)) (q (w 0x3a087c10f001d 0x434007410b8216 0x45e08b800e821b 0x3a314c6ed001d) (w 0x1cdc007462f8e56 0x18d6399800e8c63 0x3a330c739001d 0x1c090400f8e5e))) (q (q (w 0x2e0058120800f 0x10ca006c00d0241 0xb342184121859a 0x10ce16684348863) (w 0x10c2090c43f0241 0x10fc2194431887e 0x10d61d289fe8867 0x2842332c2bb1251)) (q (w 0xf54315468f8446 0xfa421543d587b2 0x1a6e18d8a7887b3 0x1cf2354c6570c75) (w 0xad454346ab84b2 0xad4059873c8d83 0x1bb611b88648d8b 0x90a395c0970a35))))) (q (q (q (q (w 0x1c086472f8042 0x1cac1cb47338016 0x1cde1f4872b8a32 0x1ce623884730e4d) (w 0x3ec07c801f0179 0x27fe02581849253 0x284600280911185 0x29e614381950309)) (q (w 0x2404a8a8b8516 0x168440e83f6951b 0x20ac51386ad0cae 0x2a3e35c84f4903b) (w 0xb5a548c26f0939 0x186c1174a939472 0x2a5e4698354952b 0x148247bc3a311ed))) (q (q (w 0xfea54cc51b074a 0x31407d4a9b9222 0x170254fc059153b 0x1d3c3a889f91326) (w 0x2a8e26e87449543 0x29162ec80231489 0x18b2552c53514b9 0x43a316c2e105b6)) (q (w 0xb0a553c0af0152 0xdf45344aa98556 0x2aae048839694d3 0x2ab609085d50cd1) (w 0x236c160828d0b45 0x28c5188a27048a 0x794100873d0ab6 0x2ac60238184955f)))) (q (q (q (w 0x3ec143828b052e 0x2ad65428a929567 0x2c00680070e1d 0x2ae61be851c956f) (w 0x1aba55dc00501dd 0x1d3c3a886af895e 0x78c08e82b0957b 0x2a3e2578a8e957f)) (q (w 0x1852560c37d0775 0xf4253cc20114f2 0xfb45524ac385ea 0x2b1e2688750958b) (w 0x734564c28d0585 0x18417183529597 0x2b3e35483f4959b 0xc6c2ce8879069d))) (q (q (w 0x27c1df4879895e 0x2b4e12282c095a3 0x2b56257831b0ca9 0x11541fa865d0ce5) (w 0x2ada56bc31b05be 0x28f256cc25d04be 0x1b144954adb839a 0x1b0439f46c58e7e)) (q (w 0x25840f2850c8d83 0x20762c58a27103a 0x27ca4a8c9510ad1 0x2b7e1708add85b6) (w 0x10bc414894313f1 0x2bc07e49438a4a 0x12ec25c872695c3 0xb140e684f695c7)))))) (q (q (q (q (q (w 0x78a572c2450ac6 0x2b9e16282c10336 0x1a1c34e8ae50ad5 0x3e2572c69d0aca) (w 0xb02574c0c5013e 0x2bb62cf8aeb851a 0x77c577c2970585 0x2bce35c84f095e3)) (q (w 0x2a4a57ac5230af1 0x25c5084af790ea 0x3140f282869423 0x2bee34b865895f3) (w 0x285e2c58a1707e9 0x27ba57ec02307a1 0x162c42049ef8636 0x175c3424aff8a92))) (q (q (w 0x2c06257859c8d0b 0xe6a581c2af0585 0x2c161e783c70122 0x314583c37d07ed) (w 0x2c2e19c862a9613 0x2ab2586c2490acd 0x126401980170112 0xce1a883f907ea)) (q (w 0x1752587c53b0a35 0xd4c1a780370026 0xef404283888027 0x4c3234b118772) (w 0xee41de80850712 0xeec1be85188027 0xe2605a8ac2810b 0x2c02323c2ed078d)))) (q (q (q (w 0x39407c4ac38a4a 0x2c5614d82889627 0x29462a3885514a1 0x82a58bc2f5079d) (w 0x2c6e1448b198436 0xbbc16b4b1d8516 0x2c8606b8288963f 0x24c11f4b238302)) (q (w 0x2c9e20686cc964b 0x14341fb826d0b41 0x289c34b865711b6 0x2c9c3a483830d7e) (w 0x1d4c29288490e8e 0xb0a594c7550eae 0x2ca439f49a99352 0x1d3416f86709653))) (q (q (w 0x134421c8a6a8ce3 0x2c9c3a489ef06fa 0x1d3c5948ab505a6 0xf52595c849099e) (w 0xdf41dc83f5062e 0x10b4219866714d6 0x135c3a6867105be 0x1d543a1874b091a)) (q (w 0x2ad416985030e8e 0x193459387491652 0x2cac51386570d7e 0x2a441fc43d59092) (w 0x1d3c55e831b095e 0x1d2439f875707aa 0x289c4cc8657164e 0xf564248b2b0ea2))))) (q (q (q (q (w 0x2c9c3a483831039 0x1d4c29288490e8e 0x19c63ab83d50eaa 0xee240ec2df0771) (w 0x10e416f8a6b06fa 0x1d1c1e984d10e9a 0x193421582d31092 0xde442484cf0d7e)) (q (w 0x2a32548c671156a 0xb7c1de4a8d812e 0xa1c0c989fe9653 0xa3455782850586) (w 0x1d443a78abd095e 0x12bc14689a8955f 0x1a343a8874f157a 0x17ac09049a98b82))) (q (q (w 0x2cae26b874c957b 0xf4c2b5846d155e 0x2abe35f881f0ea2 0x26a427b84d7104d) (w 0x914557842b06c6 0xa6416182c1039a 0x1d1c3ab87550e82 0x1d442e0868d07aa)) (q (w 0xb4c21088491522 0x2c9c3388ab505a2 0xa5c0bd828887ab 0x209e59387488ce3) (w 0x1d5c1ea88498b0a 0xd9425c84f087ab 0x26a61818b0486cb 0xbb45824a9185a6)))) (q (q (q (w 0x2a442154aaf85a6 0xf5455a83e7164e 0x27cc1ef8ae4965b 0x2cbe386874b018e) (w 0x2cbc39f8a150585 0xfd456684f7039a 0x195c320868d07ee 0x289c42085c11056)) (q (w 0x28563a4854b08da 0x27bc2a78a290e79 0x28543a684d70e9e 0xdf41c78a1b0e92) (w 0xd8c181885b078e 0x1d5443d842b0ea2 0xb4c16887410eae 0x2cb455a83e705fa))) (q (q (w 0x107c36643d587aa 0x20aa1eac3d5142b 0x80411e4a1b8b1a 0x105420882d69453) (w 0x17942fd81728823 0x105617783ce82e7 0x8322f2c259057d 0x17ee12182410432)) (q (w 0x15e2596c0af027a 0xb5a597c24507a6 0x2c5a1f2c3eb07ca 0xeac1954b31816a) (w 0x2cd623c8a5d1667 0x204e1d383431025 0x2cde169847f0655 0x4fa59cc47b0655))))))))) (q (q (q (q (q (q (q (q (w 0x11a401281530472 0x9542bb4b3b879e 0x2cec2be4b3d8a7e 0xa24049820a967f) (w 0x13c43a84b41850a 0xcaa5a1c46b08fe 0x2d1e1698b458616 0x5c62e785f302e1)) (q (w 0x17ce35f86970a11 0x90a5a4c409116d 0x9542bc4b4b83fe 0x2d3e1118544969b) (w 0x11f45a8c25b0af9 0x28e459c8af696a7 0x27c53e4b3987aa 0x2ce43a682df077e))) (q (q (w 0x194432e83f7018a 0xe0c2a9858b1082 0x2bda59cc8270ea6 0x209c1f98b05060e) (w 0x2ce43a38a390656 0x4742a24af787aa 0xc542554b39890e 0x2bde50a8af696ab)) (q (w 0xb6416f8b050e8d 0x2d6601385d896af 0x20762a883831039 0x1b0e2a9858b0d86) (w 0xf4c1f487471656 0xf543a9882715ee 0x27c0628a7c96b7 0x194432e83bb07f6)))) (q (q (q (w 0x2d6c3a7831b1082 0xfa43a385530706 0x209c2c58af707a6 0x2d32413c3d50ea6) (w 0x8041434a7d8a6e 0x2d3620983e495ef 0x16aa595c2df1655 0xfbc3504b5b898e)) (q (w 0x12aa5aec3d5156a 0xfbc2154b5f8802 0x2d8e21684aa96c3 0x294a5b2c297057d) (w 0x15645434b678402 0x15f41ea84d70e9a 0x2a1e1ea8ab507de 0x243c44286770065))) (q (q (w 0x29642ce844f0d5a 0x1d3c257831b10f2 0x140c3868743150e 0x2d742ba85230eae) (w 0xf544138ab507de 0x28c435540338e92 0xa1c39f826d0e82 0xdf428a83f7018a)) (q (w 0xfbc1e783c7013e 0x1d2412283d5156a 0x168414688410cba 0x209c291882b0d5a) (w 0x1aae181842a889f 0x15d4019857d089e 0xf5455a83ef16ba 0x2834568444f8eae))))) (q (q (q (q (w 0x1d2c3778acd01fa 0xc7455a82fd0e1a 0x2cac1a98059069e 0x135c3a6844f0e8e) (w 0x167425c84af0e9e 0x210435686410ca2 0x1d5c3a480331056 0xfbc5ae85750a46)) (q (w 0x202a019c3d5156a 0x2c9c019444f8d56 0xce3ab884906d6 0xfbc019887b0ea1) (w 0xce50a83d5156a 0x121a1eac003016d 0xf4191482782b6 0xc8e2ce849b0a56))) (q (q (w 0x15d2295c4c30b55 0x12bc19148498616 0xcc3a1874b1542 0x289c4cc882b0d5a) (w 0xc8e3a8874f0b12 0xa1a43cc33b1685 0xba45824a59811e 0x14944724a8785a6)) (q (w 0x11cc094845695a3 0x2cae291872a964f 0x212560c09f1581 0x20e442085230ca2) (w 0xf2a042c74d0a96 0x14625a1c393015a 0x147a5aec38d0a6a 0x78455b4b69846e)))) (q (q (q (w 0x2db61c983ca96d7 0xb025b7c21b040d 0x5bc24f4b718446 0x2dd61d0839a96e7) (w 0x2dde04a808d1425 0x4fa34cc6510d31 0x48424f413f82a2 0x14cc41c875496f3)) (q (w 0xb542644b7b8a46 0x2dfe1c183ba96fb 0x13da5c0c3830771 0x149441c4b8388da) (w 0x2e1e4298286970b 0x2e261fa8911077d 0x28e44578b611569 0x1d425b0c0330e8a))) (q (q (w 0x289c46d84d31586 0x1d345b087550a96 0x13643a7858309ba 0x2e2e3ab80330e8a) (w 0xf4c1f38b2b1071 0x137421c84d31472 0x1d1426c874f0b06 0x2d843aa87570066)) (q (w 0x10ac5c58753156a 0xcc3a28a39115e 0x2d245c287549073 0x13743a9883907a6) (w 0x1d5c26c874f0b06 0x2cae019874509a6 0xbf419588790645 0x10245618a930eaa)))))) (q (q (q (q (q (w 0x2a8446d868d1656 0x15442178a270b82 0x13743a68a390ea6 0x13643a784af0b06) (w 0xcc3a284d30ea2 0xc8e41c83f30eae 0x27c377889d01f9 0x29ac3a38395010a)) (q (w 0xf4c1f783e70eaa 0x134c26e84391472 0x1d1426c874f0b06 0x2ad441c87570066) (w 0x28e4457842b0646 0x227a042c0330e8a 0x20e6042832387de 0x8f243cc89f0109))) (q (q (w 0x143c39e889d83ca 0xf9c3a38383049e 0x15ac091824510f2 0x207c217846d08ae) (w 0x1d3c3a686a30d2e 0x152426c84dd0d7e 0x1d143a888390eaa 0x1d243a9858b0066)) (q (w 0xcc3a284d307a6 0x1d1451c88af0856 0x2dec39548398066 0x13743a784390b1e) (w 0x1d141e983e709b2 0x2143a48a390066 0x22bc2158839156a 0x134c01987451472)))) (q (q (q (w 0x21420580330e8a 0x21629f85788067 0x15d241cc3ab05ad 0x2a1445b48799026) (w 0x10ac01985c30eaa 0x2172550c757150b 0x1d445508b2b9472 0x2a8601987570b8a)) (q (w 0xb125b0c3230855 0x2b3c34d4b7b82b6 0x14ec2d54acf8636 0x2e2e20b885c970b) (w 0x2e365428b610ead 0xe0c56b8561142d 0xc6c2d785ad085e 0x14040ef8b6a8ac3))) (q (q (w 0x1d4c395853b0b4a 0xf9c18787470ac2 0x1d3c21c8417113e 0x1d4426884cf0e9a) (w 0x2e343aa85c70e82 0x1d140198a850eae 0x1d422b0c42b0e92 0x285e01985c51656)) (q (w 0x2122542c5e104ed 0x2e22595cab50a66 0x10ec5ab84ab062a 0x16bc2d684d70e9a) (w 0x2d5e3a487530706 0x48c32f861b0461 0x138c18d846907ea 0x28c5ab874f087a))))) (q (q (q (q (w 0xe0c161873d0326 0x169c122825915b2 0x15d42be87470b4a 0x227c181830b1522) (w 0x1d045958753082e 0x1d5c2d785ad1716 0xcc2b08813142e 0x1d4232fc7490e8a)) (q (w 0x197c3aa85c71716 0xcc2b08a170eae 0x197e26987508ac3 0x1d5c2b080330b8a) (w 0x197a595c323142f 0xcc59587550b8e 0x158450b889b0ac2 0x170c5a487548ac3))) (q (q (w 0x197c20587568cbf 0x22da019c5610066 0x97c2be465f86e2 0x15842058aa0942f) (w 0x2a8611082c08ac3 0x2d3a595c19f0b55 0x2d5e2bc82c10756 0x15125b5c2210b55)) (q (w 0x2e2e2bb8b898752 0x16cc29285cb11c9 0x14bc57148e58b7a 0x9442b54b8d8a62) (w 0x2e3e2de85b308ee 0x2e4601280910211 0xa225c9c2f3079d 0x3343894b9582fa)))) (q (q (q (w 0x3e25ccc045172f 0x5fc1454b9b803e 0x11d423b8ae2973b 0x2e5e0678b96973f) (w 0x26ba5d0c1810515 0x106416b49af8b06 0x154450d4ba3883a 0xa2410d828a9437)) (q (w 0x340058712974b 0x2ea606d8288974f 0x4fe01081bd027d 0x14625d3c007174d) (w 0xe5a5d5c3a90742 0xe0c4894bad8742 0xe9c4de49139702 0x2ec606880fa975f))) (q (q (w 0x2ece182802705f5 0x253a555c3a11555 0x2a5c40e4bb5917e 0x2a6c40e4a9785be) (w 0x24441dc481d8706 0x7f4142491187f6 0x38406e87129537 0x109c34d8012976f)) (q (w 0xb02009c8bf121e 0xa9c5d34bb9854e 0x14dc28d4bbb8556 0x8c1e74bbd83fa) (w 0x16f42dc8950977f 0x29a653489f892a3 0x2f0614480930509 0x2dfa5e1c1d50361))))))) (q (q (q (q (q (q (w 0xdac3b44b7f8aa6 0x2cce5998574978b 0x17725e3c1ef0a15 0x1422195c32b1672) (w 0x2e441e7466d8cda 0x7c0864b39878e 0x233c0d84b91811e 0x182630481b29793)) (q (w 0x20fe4e6816b107d 0x217a5e5c0ab1219 0x86c159485f8156 0x2f3e5ba83ce979b) (w 0x3ea5e8c08f0219 0x8741034bd381c6 0xbe25eac5210a32 0xf441e58bd7860a))) (q (q (w 0x2f6e1c7852097b3 0xe3c28c821d0a41 0x6360c6895e97bb 0xe3c5ee82070a41) (w 0x2f860be8b1c97bf 0x3f25f1c13b0481 0xe841e74be58162 0x2b825f3c2f306b6)) (q (w 0x260413a4be980e2 0xa2c14a820a9303 0x187c1394beb8512 0x8325f6c1b10c3f) (w 0x2fbe121824104a6 0x2fc60f181590581 0x2fce0d889710939 0x8fa5fac2ed05ad)))) (q (q (q (w 0x24f408e8153041a 0x10bc2844bf78bf6 0x2fee0f7850c97f3 0x6bc119816113c1) (w 0x2ffe4b0850c97fb 0x8b2600c8cf035d 0x10fc4af4c0383de 0x77c5b2495f859a)) (q (w 0xc3c18383ce980b 0x302603181b2980f 0x2f5a5a7c5a7169d 0x2f5e1e883cb0046) (w 0x302e5fb80210bf5 0x2fb230fc61f0369 0x10125f6c5b70b7e 0x2a44384c0d8732))) (q (q (w 0xe8c1cc4c0f815e 0x2f2609c6631823 0x3fa60ac0030012 0xf744144c17981e) (w 0x9cc091889c9833 0x227646785e1035e 0x90411e80af17a1 0x255e4ab859e9837)) (q (w 0xad40f3828f04e5 0x10ac20c88ae983b 0x2204189878e983f 0x26ac11f4c218846) (w 0xc8c44d4c238152 0x2bc05488ba984b 0xc4c0a048bb9102 0x2b0a614c881184f))))) (q (q (q (q (w 0x16ec5fc45cb8b96 0x12bc2cf4bf98b6e 0x17342fa81309857 0xbee18282fa8b9b) (w 0x142a182c0cf01f5 0x14cc50c45f5885e 0x12ac13d8206985b 0x13042d583410436)) (q (w 0xff413d84aa8983 0x16a44c84c2f8b56 0x15dc4328c2f0946 0xb5c1f2830f0e56) (w 0x146c28c80970982 0x16aa251cbab0a66 0x86439984c30546 0x128c2bc88ff10ca))) (q (q (w 0x14cc28d8519012e 0x130603186f88947 0x1d6a4c8c36b09ed 0xae437848fb91f6) (w 0xce4d18032985f 0x1cda4d1c0d101f1 0x1bba39bcbab1692 0x1a842ee4bab985e)) (q (w 0x1cdc2ba84cf09ae 0x1cde4d085e88d43 0x268600580070c61 0x30be0ed81d9000d) (w 0x30c60ed81d90e65 0x1c5a619c195030d 0xa2a61ac00b000e 0xad438b4c3781ca)))) (q (q (q (w 0x30ee03780fc9873 0x1d8a61ccc390e25 0x1bc261ec779056a 0xae453748839106) (w 0x72c26f814294df 0x1aa635483508287 0x30fe2df85b907f2 0xa22620c00d1869)) (q (w 0xe8c1cd4c4381c2 0x18a2623c3ff188b 0xd42624c0070016 0xdac18d89cd0c72) (w 0x31260068c489897 0x16ac626c3ab0a85 0x31462f58432989f 0x159a4b1c9630acd))) (q (q (w 0x16f42dc85b312ae 0x2c006888e92af 0x16cc6254c53800e 0x11b44ab4c4b8b7e) (w 0x2a6442a4957895e 0x1bc4474c558a36 0x1a4037811898af 0x315e0348c5698b3)) (q (w 0x316e07c80fd012a 0x25e462ec0731279 0x8462e4c5f81fa 0x210e421877098bb) (w 0x31863c982df0f19 0x313a631c21f0509 0x2d02632c2a30986 0xe8c1cb4c678546)))))) (q (q (q (q (q (w 0x2414039833498d3 0x24c1214c6b880a 0x318e10c8c6298db 0x31be0ac81530395) (w 0x3ba638c38917ad 0x2cc07e4c73871e 0x2f5c09d807498eb 0x31dc5098c5c98ef)) (q (w 0x24c1218c7502a6 0x284e0598937012a 0x284a62eca030a35 0x2cc07c80b31502) (w 0x4e410c82429427 0x61a540c84304ca 0x210c03781cb09b6 0x46c12b815902a6))) (q (q (w 0xaac61a41878006 0x31ee20e814498f3 0x31c41e7838f01de 0x25e407e80f90046) (w 0x2a04002800317de 0x2fbe0598a13030e 0x2fbc63ec02101f9 0x210a5f7ca130166)) (q (w 0x284c5f782591876 0xad43ad4a138166 0x1a461c4bef8ee2 0x284c07e8c7f80de) (w 0x30d415a8ba69903 0x30e40588c80986b 0x30d40ec81cb02ee 0x2fbc12e825f18fe)))) (q (q (q (w 0x13845ec4c819426 0x3fc04a8c8389be 0xb0a642c0ab000a 0x23445eb4c87832a) (w 0x2ac642807309be 0x2e6436748d19902 0x2ac0a18b9981f2 0x50a640c2b5000a)) (q (w 0x23446408c7f133a 0x97c15a8ba703b2 0x321c5098bef04ba 0x97c15a8ba703b2) (w 0x26765098bef04ba 0x34640c2ab0da1 0x2fbc09f8c7f0586 0x7640bb8142990b))) (q (q (w 0x2ac0128c351872 0x23444ce8c8501fa 0x284c5f7825d04be 0x1b0415b87588287) (w 0x50e509814314de 0x2c4360cb970d9d 0xad450980fd01f6 0x21dc0558b9891a3)) (q (w 0xadc39e88d100de 0x48243bc2b51426 0xd3a468c5d70cd2 0xc6c1a8499d8636) (w 0x30e606689a49733 0x31bc62e822104c5 0x1c5c07d804b188e 0x2ac058886518fe))))) (q (q (q (q (w 0xdec181885b078e 0x13540a188750856 0x21dc3ac8a6f09c2 0xe4c5ec4c6f9426) (w 0x12bc44f8786990b 0x15ac352868d09e2 0x16cc63783d307ce 0x136c3bf82450b7a)) (q (w 0x1e1426f877d08da 0x13843ba836b0286 0x1d6453784d50f02 0x26920a1c8771426) (w 0x241419a487781ba 0x1bc07f4335880a 0x31ac42f49a58162 0x3944d2810b0722))) (q (q (w 0x24da1c8c17f02fa 0x4e4121485f8166 0x97412f8006934b 0x31be068835e98d7) (w 0x71c07e80fb0162 0x321e0a1817d10ee 0x3ec05880e118dd 0x32260a1887701fa)) (q (w 0x3224034806f18dd 0xa2a645c14310ee 0x1a464580f917a2 0x50c6438c8900de) (w 0x37463e8936990f 0x50c11a828b01c2 0x322664388fb0166 0x1c40118bcf18e1)))) (q (q (q (w 0x3e407080e5126e 0x2cc6448b4b0d96 0x3f40a18c8711f6 0x2d2e64388fb0166) (w 0x50a644c0e50511 0x273c47d4c8b90ee 0x31f41214c8d990e 0x32340708281126e)) (q (w 0x23ec0598b4b1916 0x2b62140cc870286 0x97412c8ba70572 0x11a42714ad984be) (w 0xe6c14285170d42 0xf3c1d085710ae6 0x3f409f802307a2 0x322443b80b112f2))) (q (q (w 0x2edc15c870e827f 0x64c14480e1027e 0x96457888770586 0x50c6438ad9052e) (w 0xae4389413f8502 0x129c21c470f8e1e 0x1b2c1428c55027a 0x14943fc4ad98402)) (q (w 0x88427c85aa9697 0x1b2c4a2826303c6 0xf441e783a10736 0x3e4011802101ca) (w 0x56443b80b101fa 0x31f642f870e976f 0x38407d80470511 0x322c5db8c7c9917)))))))) (q (q (q (q (q (q (q (w 0xa04643829b0586 0x2ede0a18877027e 0xf441e78ad916e9 0x4fc1408c630bfe) (w 0x3f40118bb710ee 0x50c05880f901ca 0x78c2678184827f 0x4fc16181590326)) (q (w 0x4fe0018281190e 0x2b6626784d10871 0x1b3a5dbc3e71569 0xf3c1218bb70572) (w 0x1b3c15c86cc991b 0x4fc13e8c8c991f 0x3e4011802101a2 0x50c64380b101fa))) (q (q (w 0x323643a8420827f 0x2cc1408299191d 0x4fc63e80e101f2 0xa06643814310ee) (w 0xa22648c2190505 0x38407d80470502 0x321c43b813f18fa 0x344647413f8286)) (q (w 0xa0a63ec9550503 0x290c647c0fb1722 0xb0c0ac8ab70326 0x3ec5c882869927) (w 0x305464988fa9723 0x16aa649cc7d027e 0x18c46a4c958a66 0x16fc2de82df06d6)))) (q (q (q (w 0x32660318c4a992f 0x323c64dc0d10d9d 0xb0c0ac8ba70326 0x23ec63e8c930572) (w 0x1d9263ec13f182a 0x326c5d54c8f885e 0x326e14c86ce9927 0x23ec64980f918fa)) (q (w 0x290c5d54c939756 0x31f2521cc930572 0x2eac47d80f91126 0x290e5218c930572) (w 0x23ec387804717d5 0x224e44988fa98fb 0x272a5c8cc8b1721 0x1c3c63e8c938092))) (q (q (w 0x3e407d801f10ee 0x2eac07c8c151756 0x2441968ab28e1f 0x1c3c3898bd100ea) (w 0x7c5c888930572 0x2eac47d80f901f6 0x2acc26c80748e1f 0x3e45d58bd111f6)) (q (w 0x3ec5d548939756 0x3e45d548939126 0x2acc00f80fa9567 0x326c47d4ab39756) (w 0x32345db80bc98fb 0x1c3c63e82b91472 0xa6455988930012 0x23ec16088fb0536))))) (q (q (q (q (w 0xa045d580f91486 0x9fc0e542819756 0xa54160470f8586 0xc7418b8a0c9127) (w 0x290e0dd8c62862f 0x5fc264c3470991 0x8846318ab38b56 0x31f6086828a976f)) (q (w 0x15a0dcc0690372 0x2ec202bc0f50692 0xaf21a4c28118ae 0x3e20dcc06f0372) (w 0x1bc0dc813f017a 0x3441a4829901f6 0x1a41af41b98502 0x3ec0dc828100de))) (q (q (w 0x326e62b80fa8693 0x1b4a64ec3d30855 0x318c1604c9f8372 0x72c6178ca1852a) (w 0x6ec3874ca380de 0x32962918ab88e1f 0x3f4012870f1945 0x327c1a4828100de)) (q (w 0x6e41a480e106be 0x6e406e80fa8373 0x1e641c18ace8693 0x16fc2dc878d0f1e) (w 0x3740e3828a8e1f 0xd2614083490372 0x25f6004897d0669 0x2b3e16882d30841)))) (q (q (q (w 0x6e406e86370691 0xd261bd8a748373 0x18de0dc82c30de9 0x1c0a64fc25f0589) (w 0xa643634ca392ae 0x16aa31bc637194f 0xf4c2e544c98992 0x16f42dc85b30856)) (q (w 0xd8c64e45cb8a4a 0xa545db82c09953 0xa5452182c0976f 0x1bd40ec81db1892) (w 0x2da140c1b90502 0x18da655c3cb1476 0x6e60dc86f50502 0x55a140c54b1055))) (q (q (w 0x18de2bb8579061e 0xea416981570af9 0x1bf20abc6370a8a 0x227c38585850cf2) (w 0x32be23684f2995b 0xd3a658c5130875 0x2ea2659c3b911a6 0xa6c15f4ba9854a)) (q (w 0x1c1c2c586fc996b 0x14042688488996f 0x32e61f7887a8913 0x20aa65dc25f1969) (w 0xc6c1fc4cbd8b12 0x15443368454997f 0x2c1400282f88cdb 0x12bc5794cc18736)))))) (q (q (q (q (q (w 0xc3c2454af38b8a 0x126a245c57302ba 0x21f40d94cc382d6 0x331e2c385c0998b) (w 0x1c2a664c47b05ad 0x2d92665c6f30b0e 0x13742434ccd84b2 0x20d42e04ccf89a6)) (q (w 0x1e1241ac589085e 0xf743b64cd187ba 0x2eec46b8ba699a7 0xc2c2be825f04ba) (w 0x10ac367841905ae 0x1cf43ad83d310ea 0x3ea66ac2b5056e 0xf1c05583ff18fe))) (q (q (w 0x220c181885b159e 0x3366270837a99af 0x2eec5d382a919ae 0xb140ed81dd0336) (w 0x50c43a842b0582 0x220c66a8cd30ec2 0x99c1e9875b0e7a 0xb120a1c2b5056e)) (q (w 0x284c07e8241037a 0x8e40e54a138166 0x7741bd4cd5858a 0x1b6266bc04b19aa) (w 0x99c50982d70832 0x96433282c499b7 0x138466b83dd0cc2 0x3f407d80a9015e)))) (q (q (q (w 0x335e1e988750856 0xdea66ec3dd0cc1 0x10ac66b807309aa 0x336266bc3d310ea) (w 0x336c66b82c303ba 0xf4c43a842b0286 0x3124091892699af 0x7740cd88e1126a)) (q (w 0x249e16082c5039a 0x18a40bbc17719a9 0xdea66ac1d9015a 0x45c66a84d500da) (w 0x94c62483cb015a 0xf1c51d82d9124e 0x2a2438483dd0df6 0x335c16b83ab0746))) (q (q (w 0xd8c43a81430b66 0x328a036c3d30856 0x10ec38384ab0a4a 0x2b3c1e3880b07fa) (w 0x6540d086fb0e16 0x31241ee82ab055a 0x964129828d0e12 0xf4c16282c3048a)) (q (w 0x199416049278e02 0x312466ac2531947 0x137c382892703b2 0x335e12c857c924f) (w 0x2c306800d19b9 0xb140cd8cd5185e 0x4e40154cd98582 0x2b3a015c06f015e))))) (q (q (q (q (w 0x33406f81d911ce 0x5da473c969001a 0x1a400580fd03b2 0x5dc66e887082ef) (w 0x3364129802b11ce 0xc344938a1319ae 0x1b41bc830b0606 0x50c13383d30856)) (q (w 0x340848c1a8057 0x66c6178c490016 0x15e416082c50446 0x76c511406d84b2) (w 0xae0a1802b061b 0x1214473c87505ad 0x1e6c2bc8b510a6a 0x2cc106878d07ba))) (q (q (w 0xf4c120823d0152 0xf743cd4927823a 0x249c643825b0f1a 0xe5c29049278266) (w 0x10e411b80e30e1e 0x136c07e80fb0f2a 0x1e4c643888f18ae 0x26fe05489be8e1f)) (q (w 0x137c1bd82d30e1d 0x3f405784e1115a 0xd8c4df8c5709aa 0x284016801a8e1f) (w 0x30fc1a989f30c86 0x1e2c03f878f05be 0x16462b80c501be 0x1e4c07e80f918be)))) (q (q (q (w 0x1c3c091813b0472 0xf6c215887506c6 0xf4c643878d07ae 0x2863c887190b7e) (w 0x10ac43a830b1071 0x2cc62d83ca87b7 0x15e41ed857c8e1f 0x1c3c3c683dd0f36)) (q (w 0xac37a89270142 0x50c15b826707a6 0x145404b820c8057 0xb541bd40a1843a) (w 0x38c08442d585a6 0xc6c3fe470f81be 0x4cc0ed81ca9073 0xc1c20382d6924f))) (q (q (w 0x284e66b83c70812 0x8f45a781bf057d 0x284c1c7838b0142 0x2922509ca8904b2) (w 0xafa511c3c7060e 0x83261fc1d9055a 0x316e120823d011e 0xf743a380b310b5)) (q (w 0xb5c1858cd70eaa 0xf4c51c88750856 0x50c01588431256 0x3122015c2b704ce) (w 0x31220a1c2ab054e 0x312251cc1e103be 0x1c0262fc25f04ba 0x1a642874c8789ae))))))) (q (q (q (q (q (q (w 0x24da34cc38316fe 0x2cc30580e101ba 0x2c006800e99b3 0x336e12f825d18d6) (w 0x337e1e383070af9 0xa1c144817d17a1 0x20a4140869c99c3 0x7840ef8ba68503)) (q (w 0x339642e81e299c7 0x30825d7c3e7175d 0xf045554c21875e 0x2d3e1d58b4e9557) (w 0x303a623c095188d 0x17144e64c0f8166 0x1cce0068732939b 0x2b4260ec5871839))) (q (q (w 0x17144d74ad18b86 0x2dfe2118b7e935f 0x269263fcc7f1105 0x3461a49a5816a) (w 0x1a6e212869a986b 0x2c9a548c3091521 0x154c5c04b278a9e 0x305e3058c169703)) (q (w 0x31924afc10712bd 0x16446614c65823e 0x337e1f58cde9987 0x2cb2561c5891585) (w 0x10943614b2d800a 0x25462d989508d87 0x31c25dbc11f176d 0x37c4be4c71803e)))) (q (q (q (w 0xa062e3828092fb 0x19ea4bac5c312e9 0x163c4f7467b884a 0x2b8e2218ae293df) (w 0x244240ec4251039 0x162c48949118846 0x2e7e2208b9e9227 0x1ce25c6c4431719)) (q (w 0x109c65947398882 0x31de0108c769967 0x2b9256bc42715ad 0xadc44e4ae58b8e) (w 0x2ec00280be913b 0x2fe2e283648177 0x2b0a1b2c4231701 0x245f04ac38b8e))) (q (q (w 0x25d62c089749703 0x20724f7c42513dd 0x108c489481d8b16 0x2a5e2138a969227) (w 0x20d2579c58315e5 0x171441f48358aa2 0x2b5e2c78ad6907f 0x32f2009c5570025)) (q (w 0x155c5944be18aa6 0x137c27087650ebe 0xa6c14a85469653 0x1342008336997b) (w 0x26de54c89b6866f 0x3aa57ec01f15f9 0x3e2075c003000a 0x27c4864ce78d82))))) (q (q (q (q (w 0x19341b283bd187a 0x16fc2de83530c7a 0x2eec36743659106 0xb7c26f8764921b) (w 0x339a1b2c365187b 0xd943b04ce78156 0x21cc02c802b19ce 0x99c441806f18fe)) (q (w 0xd9615a82b70e7a 0xef4290809f1355 0x18f4659864d06fa 0xb7c3b183530636) (w 0x280c3b2876712fa 0x16fc2de84df09b6 0x1cf413388830056 0x4fc3b082b5056e))) (q (q (w 0xd943b581c1058a 0x164039887318fe 0x220c15a82b70e7a 0x167a1b2c26717de) (w 0x273425781cd1592 0x20a43b685330ede 0x1d943b3851b0a46 0x137c26d8a031402)) (q (w 0x16e42d984d50ed2 0xad415b873d0056 0x234356869d0d0e 0x220c5f780fd01f6) (w 0x1b3a673c36504ce 0x14943b74ce9854e 0x91411085690b56 0x16f42d98ce90582)))) (q (q (q (w 0xad41338bef0056 0x30cc0e54ceb895a 0x2f460a802509b6 0x23416282c3027e) (w 0x220c5f780fd01f6 0x15dc29f876e9867 0x1d9c3b689cd04ba 0x1dac34e84db19d6)) (q (w 0x76c61a84f519ce 0x73427b846b03b2 0xd9426a87691866 0x99c5f782b70e7a) (w 0xd9634385b3056a 0x15a673cce90581 0x241538099019a 0x76c61a86cf00af))) (q (q (w 0x99c5f7888303b2 0x26615a82b70e7a 0x1d825b5cb6b0581 0x16fc5cb80b11652) (w 0xad415b873d0056 0x220c07e809f01f6 0x26463f86cf04ce 0xd9445f82b70e7a)) (q (w 0x339a04cc2b504ce 0x30f41a94b2984ba 0xd9448785bf00b2 0x4fc3b08c3310e6) (w 0x220c5f78099058a 0xad415b873d04ce 0xd9621784568133 0x2f12439c0031575)))))) (q (q (q (q (q (w 0x1cf4270875f09aa 0x26604c82b5056e 0x10aa15ac253057d 0xb7c22c4abb916e) (w 0x7e605481f8972f 0x2f1613384d51085 0x1e3c54bc31b152d 0x164039878b066a)) (q (w 0x1d525f7c79501fe 0x30ce12282590ad6 0x30f612b8253156d 0x31fe16282c30556) (w 0x83610680051279 0x2645e28c7f0d99 0x339e12c82c4978b 0x33a63e082df0fe9))) (q (q (w 0x2f12675c21b047d 0x9025e2c2b709aa 0x50c3634ced803e 0x33c6066896899df) (w 0x3e209dc13b0c6d 0x12bc24d4cf3819a 0x33de673809899eb 0x1e6267cc1c901f9)) (q (w 0x9025f7c09317de 0x25c5f74cfb8276 0x2fbe62b80690406 0x90c09f878d01fa) (w 0x1bd404c802b0482 0x210c26d84df0f26 0x1b4a67eccf704ce 0x24c0868cff819e)))) (q (q (q (w 0x210c04c81390dea 0xdf42904d0184ce 0xb7c40e89110f32 0x340411f813f0f1a) (w 0x314387878f0636 0x33f40e4813901fe 0x26401585bd0b72 0x280c15b88ad0dea)) (q (w 0x136c3ca84df0f26 0x33f667b82671086 0x315c4478cff01f5 0x210c67e80af0152) (w 0x2641338cf70dea 0x20542478a4e99ef 0xee4327868d1066 0x16f42d9840506fa))) (q (q (w 0xb7c236802b0b7e 0x1e3c18a84df0f26 0x210c26d87950636 0x123e15b88ad04ce) (w 0x2bc60d81871501 0x38c06f888f0272 0xc6c3c7848f030f 0x22b43cd86f50132)) (q (w 0x210c26d8795056e 0x61c04c448f84ce 0x61e13388430dea 0x315c34e88bf14cd) (w 0x148429180931052 0x24443cc837d0a32 0x3140c3878f103a 0xac2df85bd0b72))))) (q (q (q (q (w 0xb7c501879b0dea 0x99c42184df0f26 0x61e24782b7115a 0x1bd404c80a91935) (w 0x90a247c2671086 0x123c07f81c917de 0x1bd404c802b030e 0x210c26f879309b6)) (q (w 0x33e4120418784ce 0x1e3409f80b30393 0x210c37a8099030e 0x2f143cb818784ce) (w 0x3e437a481599ee 0x210e1628814903b 0x18d403489df0015 0x26fc12b85fb015e))) (q (q (w 0x99c16282c313ea 0x24465e288150132 0x3f4541806f0c69 0x293e504851a93bf) (w 0xb0c4df89df046e 0x2f1404c8911058a 0x2446501881519ee 0x1a407d804b0395)) (q (w 0x11b45da83bc94cf 0x16fc2de85b305be 0x1c7c330862f1503 0xac04f80af181e) (w 0x1bc0864bb58132 0x299c5da824301fa 0x26416289bf048a 0x138426f881519ee)))) (q (q (w 0x26bc38549119222 0x312434f82ad11b6 0x91412b828d0ad6 0x11b416282c313ea) (w 0x1c1438487010e06 0x16cc26f84db1222 0x2f1404c802b0b7a 0xb0a488c81519ee)) (w 0x2444099881519de 0xa678132 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,4605259070036403376382635194481843891018940450),(13,130868802688602808906743815),(21,5973205051),(25,51511986550388283270948139002700947506),(43,7121258458553112567955),(54,9187451432342023168168),(66,1139547609419415733),(76,12214329403),(80,134704335896755),(93,117659959279767),(95,13577366650333038239821),(117,837756402579759239),(132,91819019944070),(133,94018043199622),(134,98416089710726),(135,124804368777350),(137,14905419600110310195234),(138,92918531571846),(139,95117554827398),(140,99515601338502),(144,194621209362531),(152,10847144912192706764806),(157,75264635363083714307678375),(159,118209916428351),(160,1572959),(161,869298643206914205),(162,14564384972),(170,118211594518678),(171,623997044361407791257462669479),(178,2170465435547780508135207559380998),(182,1135043456143368307),(184,2028384577127457100133599765872650),(185,2150183021712667094620374800023562),(187,58337423115480986845175947),(193,837765199746654346),(194,1053937981860438154),(195,1116998268287967291),(198,16616688737389691836617105506075492358),(200,128452353101016640017219596),(220,12550848575),(228,828762948495466646),(249,282280554095039643588122443794),(250,11289920815357093109778),(252,828762948898119827),(259,837769598330101906),(260,1089973376620331187),(261,1089971177462849682),(262,599232499111751435999570624679),(320,302093943871829718097587798078),(346,869298094457921712),(359,10884029409635961733186),(362,131955691233486),(371,12027736546106405347334),(381,1035947225669755014),(386,87421711663243),(390,106115154436265),(393,12953313375),(395,2028466291749516073564784185065478),(401,16980582617),(403,911162558709718156508953706535),(405,623997044361407791259610415304),(406,1058466323049865370),(410,8634062630277010899082),(411,128656552321179),(418,1135039063399211201),(420,1080981022383374536),(428,117661569876063),(429,968389382498336903),(430,1103487474507022492),(431,85771705991302),(434,108203214805083494590242854),(452,1040449725516931207),(456,8080642281020750913695),(475,963886330949066886),(490,819742003734659211),(492,16711868624),(493,16443580632),(498,136903762043084),(520,14698479773),(522,972895730502123655),(536,194620672491619),(537,194621209395299),(538,136355885244595),(540,15705358563),(541,16242229475),(542,16242262243),(551,1094495120471548105),(580,74962293209714411527602344),(581,131957033476281),(583,864775800984428603),(584,120409409675419),(593,9335174031210683580598),(596,71032767710572707816292511),(606,13429788193594314162220),(608,113260301246479),(612,9335151511563211866284),(661,1139544861915447469),(688,95663820357678),(701,11474154063415671603238),(736,15643415502336132104254),(740,14351864145614343323654),(741,515020839739211193444192477240),(742,2068969203979630533421375311396870),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,977398780709625990),(749,87421577486478),(750,9187577558973267247304),(751,2810167),(752,3547451),(753,10671513742),(754,1121502422705299632),(756,15938563407515484930110),(757,3187043),(758,9298028306845622304814),(759,3186983),(760,124825944730198607066087446),(761,2596450522304591288276824347000894),(762,916112505662633731796509712434),(763,3350823),(764,14647165200672710262850),(765,8929061901822569136274),(766,3318087),(767,1116998823077920948),(770,11179303436498420613182),(772,2596428235151315378489095767769102),(773,968374535870169230),(774,963869287847886934),(776,1121515066820534441),(778,1094477526070542490),(781,3547447),(782,3383611),(783,2474607494346439414101610206642190),(786,108203214751035348977377327),(787,3350845),(788,86871217619078),(789,14942313105852063088706),(790,16617114724944771795730637837180223498),(791,1035908187906162790),(792,1089951383434608754),(793,15052993570294320398402),(794,1080944184179867760),(795,9187577558973266985127),(796,3023183),(799,3481935),(800,3514703),(802,3187027),(803,1040450275608510665),(804,96217939001483),(806,3449175),(808,3514711),(810,316950432973840415855403941948),(811,3416411),(814,3514715),(815,136903761993935),(816,1116972981198831736),(817,986403780672577675),(818,869298644213702831),(821,8043717278672599761034),(822,302092432677621179267322363974),(823,106115490046121),(824,1058452027854921882),(827,3383659),(828,1794248),(829,36876185542880760437530666),(834,13466573562360965169186),(838,3481969),(839,1094506663799922869),(841,3383667),(842,14698610895),(843,3449203),(844,20273120544809029145508866894342799382),(845,100949254004974105169363023),(848,1121530463943221474),(849,3449191),(852,12802463769505168965646),(853,14497161415),(855,2596457951153826598147146302079036),(856,14056995511997110665278),(860,13614273654228081426494),(861,316950433490457350055968620606),(862,124524082349806706056069180),(863,15495841549746455691326),(864,819742553758810166),(865,316947410474810426097557692478),(866,7932937716893443678254),(869,1094477526070509718),(886,837771247530205330),(903,986380138286637190),(905,819735405792378934),(907,837749804301860922),(909,136903694622889),(911,927821796849270862),(913,869297544030929050),(915,2028448957264014187371642338213922),(917,9003105606939157643476),(919,824256598411174023),(921,98968060395688),(923,2596450522303779392825907806093354),(924,2454431560583041301546289728946210),(925,1135006073687965820),(1029,1094495120471548102),(1030,105564794134577),(1031,1612353544764842051),(1032,1612353544764842019),(1033,1777873),(1034,105564927942715),(1035,3383655),(1036,2548015),(1037,2941231),(1038,12886163606),(1039,3449209),(1040,111528129770932844089770040),(1041,13909421554458692288560),(1042,3383599),(1043,1080992019110232241),(1044,13872496542763753201752),(1045,15237587132714521968702),(1046,120407194837134),(1047,2596450523211359444465491267534904),(1048,36574286196931022469922886),(1049,3481959),(1050,316947410622438425180156444710),(1051,69519986937908557633470598),(1052,9298212923638247186507),(1053,2596448046424401987506737892491312),(1054,91277699689437103546294314),(1055,2535581007247054731934273276076046),(1056,15790989454925808517182),(1057,101166881431611),(1058,128657491705979),(1059,136354878636151),(1060,1121530462131069129),(1061,136353804632183),(1062,136354878374007),(1063,91277847263391892245962766),(1064,91280762353413126405619726),(1065,1094477525801844870),(1066,1135043461982617785),(1067,14020088512500382261301),(1068,13577348635934796931113),(1069,118211527385238),(1070,16174973137),(1071,7932924197847889428614),(1072,21270183533376267413450666906380337200),(1073,309521583996834513706558095408),(1074,837771247731761298),(1075,139104596893867),(1076,12885917786),(1077,103914385932346),(1078,16175005903),(1079,113811198828698),(1080,963850593868234838),(1081,981886983818403975),(1082,1769677),(1083,118210050646163),(1084,136905574121681),(1085,16175005897),(1086,2744623),(1087,3449143),(1088,119861130018911),(1089,102266796490815),(1090,3383643),(1091,1135026965348048954),(1092,3416379),(1093,981864992377716826),(1094,1134987379708313724),(1095,105562915291270),(1096,9298028310144627409052),(1097,106115422945461),(1098,12953518253),(1099,113810125013131),(1100,16980254927),(1101,16980312271),(1102,8782738975628487836682009014820906),(1103,2072776),(1104,130305081442477),(1105,119861130412127),(1106,65892323891216899329704014),(1107,3481903),(1108,15680011712221449338894),(1109,93698576846899878155304982),(1110,12885540910),(1111,14228791503),(1112,116562259869774),(1113,117661569892447),(1114,1094495120471548054),(1115,16711885004),(1116,16644751565),(1117,8043744287073070301279),(1118,3383607),(1119,3383639),(1120,1135043459901522039),(1121,8486326530506415587462),(1122,1117005969500332110),(1123,117660630564983),(1124,117659959279735),(1125,932332544376094859),(1126,2596450522303779392819309930921998),(1127,3547439),(1128,282281160255261575416230772770),(1129,2810191),(1130,2393557092557860886839529589358606),(1131,106115489980589),(1132,139101174358189),(1133,3416445),(1134,113810125045899),(1135,113812004135051),(1136,8523265060698026549423),(1137,14315123807345938333762),(1138,37783396492985339308638264),(1139,14497251528),(1140,1117010367815278650),(1141,1139547611231617208),(1142,1139516821147631770),(1143,842270997189091467),(1144,986391133402873998),(1145,864778549428609102),(1146,716150965162065966),(1147,16309305557),(1148,842269348257251467),(1149,105565331505215),(1150,864793943463911558),(1151,136905573990569),(1152,136352328237175),(1153,133055269830775),(1154,120410617782426),(1155,284754923200821343185946230806),(1156,2474746143630839399212046044315670),(1157,1139547611231699122),(1158,869298644146520118),(1159,3383631),(1160,792729752825225275),(1161,35667554839644464292085786),(1162,138549069357177),(1163,136352327803005),(1164,15532689992000989610022),(1165,1135022013384884302),(1166,1139547611231748312),(1167,2941271),(1168,14430109900),(1169,132504104698029),(1170,8486484121853924925523),(1171,7121267467402373046414),(1172,963870386486984850),(1173,102266259619903),(1174,8929260079443331440723),(1175,1135007723425087611),(1176,1089990969476702291),(1177,108203325499062034197168166),(1178,5030631862443535623144077129023526),(1179,824241204979908742),(1180,1053929181941653603),(1181,1089999763288154211),(1182,1035923583082487942),(1183,133055269232743),(1184,869297544702107818),(1185,309521584070648513799190675530),(1186,136351858475181),(1187,8486484158686758821927),(1188,3039601),(1189,112132223480112218322124822),(1190,9298010295746184970396),(1191,124524082331790107717861432),(1192,37783396497488938936008760),(1193,1094498968359362743),(1194,102816753819802),(1195,2535600817008984079946625629782072),(1196,91580484546663522352119846),(1197,11474154062865580212238),(1198,128657491845258),(1199,29922832695026112912244742),(1200,3416435),(1201,21270122686147456569155888854329655346),(1202,287236849347511855567058911254),(1203,91277847263391892178780174),(1204,100615985512595),(1205,120408805466259),(1206,3121521),(1207,916113412504594915006008148018),(1208,2973999),(1209,9150422825756194070571),(1210,37783396492988639521259576),(1211,91277699689437103479144462),(1212,113810125013127),(1213,108505446021268330797907990),(1214,1053962723153666195),(1215,930969599633477187580793126968),(1216,20273120413575898894542489486824357914),(1217,916112505662629218849355423799),(1218,94018915745931),(1219,11476918411),(1220,986406529451647123),(1221,1117027414004408500),(1222,869292046606909552),(1223,3039535),(1224,13577380161131920351280),(1225,3481963),(1226,777463221151747451945881100314),(1227,109412288167125514036142127),(1228,3416427),(1229,139100838338669),(1230,100949253964441708053258310),(1231,869298094457880745),(1232,8929034874177625145458),(1233,102815008792726),(1234,968374537145409671),(1235,10671538203),(1236,73148055839996933675032777),(1237,98416962224275),(1238,316949526648410586357713846298),(1239,1711436585461702716),(1240,102816283836459),(1241,8486326528306385674374),(1242,968389382498779286),(1243,9298276039463032750258),(1244,136352327213111),(1245,1090000867967975594),(1246,14698578120),(1247,100616455315603),(1248,131954280636463),(1249,118210386387095),(1250,118211191816342),(1251,118761685926095),(1252,118211393167510),(1253,1094495120404332698),(1254,13577366650333239574576),(1255,118209782210714),(1256,1794240),(1257,118211594559638),(1258,1116998273120764077),(1259,14161641672),(1260,936862535503896711),(1261,119860660625546),(1262,113643749955258445950804024),(1263,8855225372736616546416),(1264,102815746965555),(1265,1053968769527734371),(1266,136904768684149),(1267,136903694680169),(1268,12953518129),(1269,118761685950662),(1270,14161682639),(1271,38689980141204722456059966),(1272,954876934013632654),(1273,2028466290842674116885172300431366),(1274,12953493680),(1275,131954348826798),(1276,13356005721448725102666),(1277,91580484546663522352021526),(1278,136903627784342),(1279,1053937981860438171),(1280,869296994879168658),(1281,1859759),(1282,16616688732438838669006218255830958086),(1283,138554371817644),(1284,16645005501),(1285,986391685037965471),(1286,2028466291749516060052333485178886),(1287,134702725243050),(1288,1035943925054292115),(1289,616560336222705097724845809839),(1290,16979968046),(1291,1121523865061171369),(1292,1099011914909311159),(1293,124826313759663920238805051),(1294,103669742742809814099181590),(1295,8966176068551893532811),(1296,139101174431901),(1297,8597218685024632193230),(1298,132504104657065),(1299,15348267597156779278398),(1300,1094477526137757862),(1301,103368729025237493704482886),(1302,2596450522303779392825907806093338),(1303,2596450522303779392825357446234138),(1304,2596450522303779392823708514402326),(1305,111611101790347),(1306,2596450523211359345368705064648726),(1307,316949526759091048599605665842),(1308,1085473625149415582),(1309,118761685926023),(1310,12953452601),(1311,128106058088617),(1312,132504104698025),(1313,842274847292006575),(1314,977398780709626015),(1315,130870573684138420438614038),(1316,8486475169637500305608),(1317,118211594469465),(1318,9187577558973267239112),(1319,1117026313418809522),(1320,623996742240588306150480822446),(1321,8486331036855090659496),(1322,13208413754460270772294),(1323,869295345343209638),(1324,846779544618852499),(1325,1103484725191131290),(1326,1121530463808970968),(1327,1121502422369616022),(1328,104576584825607804917334035),(1329,14497251535),(1330,10671472663),(1331,792729752288354363),(1332,896342341883292443312474710090),(1333,9298276039463033012434),(1334,9187514494833246453960),(1335,102266258841655),(1336,8486470664938361307336),(1337,13577744987887720341608),(1338,1745104),(1339,869297544366366874),(1340,73450877460088965743984778),(1341,1040450275608510671),(1342,1121529912375042229),(1343,13208620922791976034402),(1344,2454451367623817491130021256298518),(1345,10671538315),(1346,130870721258093759498108954),(1347,8929206035155875651785),(1348,1121530462130938039),(1349,8633918497494601515146),(1350,1053958323832209555),(1351,21270183535852147492021422507839438896),(1352,1089990971021205705),(1353,112163609231406),(1354,130870573684138970530070550),(1355,284758551601751309691831050254),(1356,133605831123122),(1357,1094478076094881962),(1358,10671472667),(1359,10670530575),(1360,134703127953589),(1361,127005270589486),(1362,9187573055923462799573),(1363,1022417731398590602),(1364,106114684657821),(1365,119861331779735),(1366,282281160218219458583758716934),(1367,8929264583050610270409),(1368,1053937981860438159),(1369,626471413208682846405227020459),(1370,13423198254),(1371,810743601982406702),(1372,134156727500883),(1373,16711811276),(1374,213862662848611),(1375,623994322322715563010999812252),(1376,103370942783158321096097879),(1377,14020088512500852465771),(1378,1121529914053157077),(1379,127005270868014),(1380,12953452605),(1381,12952510513),(1382,12322888963682015502343),(1383,138553096478876),(1384,1711436585998639164),(1385,12953550905),(1386,2596457948433337590067419230625852),(1387,2393589283835175962066943874842703),(1388,1974499),(1389,12952477745),(1390,16617195862012337906097615151594356742),(1391,2028466291749552967052931537059858),(1392,100615985414279),(1393,2535581007851665260734022372622370),(1394,1020120927506593305097686155344),(1395,1080970025790455976),(1396,10670530583),(1397,12953518141),(1398,940892767316663763386097369196),(1399,106115422879917),(1400,132504104689837),(1401,309520677302469803284835729470),(1402,136903694680181),(1403,1094478076094898330),(1404,103366642786331),(1405,3039579),(1406,118211594018951),(1407,129359785610246974478180414),(1408,114852675792889672658460779),(1409,139101174366365),(1410,8929206035155875692742),(1411,12766097225604903165978),(1412,12766097243748724097115),(1413,14942785992609566883906),(1414,930969599633477189230127407157),(1415,1139544311555596466),(1416,56831352566439494956843066013801676870),(1417,120409073901718),(1418,1139516821147566234),(1419,1040450275608019079),(1420,1089975025887764626),(1421,73146911988722182323912850),(1422,8929066404872709161106),(1423,968390481809039495),(1424,846779545692643467),(1425,1058449279075721355),(1426,828762947153215635),(1427,13208413748962376736809),(1428,1121502422302629942),(1429,1139544858761240749),(1430,8929264565456209174663),(1431,136905572950073),(1432,1040450275608289415),(1433,1135044011537268952),(1434,9298280542513911357656),(1435,9298280542513911234761),(1436,972895730300936330),(1437,574474002033400409435051335854),(1438,1139547610493149365),(1439,616564265785070719723181228206),(1440,8929070911221921120426),(1441,1094493471136735379),(1442,76171514204260216671445193),(1443,9298280542512233455817),(1444,16711901401),(1445,8929278042715825545322),(1446,1139547609621012695),(1447,16443654333),(1448,1121523865061089449),(1449,1121523315305275561),(1450,1062978719843696715),(1451,9298280542512233324728),(1452,977398780709626007),(1453,1139544862318100653),(1454,1121529913046393045),(1455,8707921672962852602011),(1456,16980582608),(1457,1062978718233084003),(1458,869297544769175725),(1459,73450729886136926427529384),(1460,73753441132041179422449815),(1461,1139540461050364085),(1462,1094493471136465043),(1463,851282596369686674),(1464,134703127920821),(1465,109412288162616966606446603),(1466,1089990971155439762),(1467,1040449725315375251),(1468,896375582879170236882296061994),(1469,128106058154153),(1470,1080994218402029740),(1471,12618090910408166268950),(1472,8929066404873044705419),(1473,111225898316026437949849648),(1474,1139544312226742453),(1475,8965964399367460831366),(1476,1135041812513890484),(1477,76171514204269013099806900),(1478,2535600817311215543840439949131810),(1479,13872496541112807710761),(1480,846779544954421399),(1481,972895730904776839),(1482,846779546028163211),(1483,108203214755541698524864550),(1484,100949253964441708053258254),(1485,87421510344839),(1486,1058448728716075162),(1487,2535600816102142132265419658395682),(1488,1058448728715903115),(1489,1638557),(1490,102816485294234),(1491,819754099772031030),(1492,1139531114798727325),(1493,100067236364351),(1494,981904030141407378),(1495,14698619095),(1496,102815008792718),(1497,1035947225669755031),(1499,9335133471323024957615),(1500,106115221594269),(1501,7121294492848293650486),(1502,1121529913046163637),(1503,972895727079514247),(1504,103366643761299),(1505,11142342361366476963854),(1506,132502962823227),(1507,916112505662633731795905372215),(1508,15975159617400802197518),(1509,120410952949907),(1510,9298023808193931870364),(1511,73148055835491134084399250),(1512,98416425255046),(1513,120407194714251),(1514,8966135548799832473746),(1515,8486470663288824971407),(1516,8486470663288824971398),(1517,1094498968963571890),(1518,1094498968963571893),(1519,73450582456316567458594962),(1520,124826313759666119262265406),(1521,1040432681274695830),(1522,118208171458695),(1523,968391031765778567),(1524,113811735699591),(1525,73147133372170714242826386),(1526,235226743528457478738983337998),(1528,8855306453474639986860),(1529,2474721399035485505924750635253774),(1530,1040449725651321031),(1531,599232499111764944048062873734),(1532,111829918476951087208980562),(1533,916112505662633731794831630391),(1534,422000317131996492349348220955794663063574),(1535,126035018231867612016033842),(1536,15975159617400802197542),(1537,767558491911644794567556259878),(1538,1085473625619234989),(1539,128107534688406),(1540,11142189238979213516838),(1541,599232499111764944048062873743),(1542,73148092724476231900414098),(1543,824246153117778006),(1544,133055269986450),(1545,73148092724470733335576715),(1546,117659959222411),(1547,6752224487990373728342),(1548,13872496542763753201751),(1549,828762947891486858),(1550,11585118260682304167978),(1551,14497210525),(1552,14630510679),(1553,101167351980179),(1554,16980582607),(1555,1302623),(1556,14631485535),(1557,940873120095352198418110701628),(1558,9335174031210079281335),(1559,869293696008708231),(1560,7121253958802984001682),(1561,62477630765037680110752287931486634030),(1562,6863008549519725232191),(1563,986391134678106271),(1564,118208171581587),(1565,96217938968711),(1566,7121276478999942758446),(1567,1139516820946280621),(1568,837768498281513018),(1569,846779545692659851),(1570,133055538421906),(1571,16242073755),(1572,98967590600862),(1573,309519165923762284773838815246),(1574,136355885498548),(1575,9335169527061367193780),(1576,213862662881379),(1577,105565197271208),(1578,9298276039463032791218),(1579,864787346394071183),(1580,815247750492995727),(1581,8929061902373466046630),(1582,134156727500975),(1583,1121502422503882910),(1584,1035945574924935239),(1585,102816753819818),(1586,9335169527061300076717),(1587,76473487157030168680571050),(1588,119861130453138),(1589,1121502422503882887),(1590,824250001677009043),(1591,6899798441130074390662),(1592,7933045820878834753671),(1593,601703846640862854327546560650),(1594,118209782210702),(1595,532377693099126095157727977610),(1596,477901983772133113061960728634),(1597,14564384925),(1598,6899847980176219652230),(1599,7121267467952397197358),(1600,869298644414996538),(1601,968389380350853254),(1602,73450730012249808406995078),(1603,15771877478),(1604,986391685037899935),(1605,103366643671179),(1606,1135026967362044060),(1607,8486321992267675230262),(1608,6936818046562083356826),(1609,8966104026349072146571),(1610,1139547611231781052),(1611,279805581965369832403850616854),(1612,309519165923762284773838815279),(1614,1704025),(1615,136902151110825),(1616,106115422920874),(1617,869295895434633391),(1618,133602609111123),(1619,106115557187742),(1620,729169),(1621,7969961829223346978962),(1622,13423067259),(1623,111225898316026438285582384),(1624,134705611301043),(1625,292180448849484074698710532166),(1626,1139516821147680944),(1627,133055537987707),(1628,16712081609),(1629,9335174003719671251113),(1630,9150688559029829476539),(1631,104576584884156252025380890),(1632,4908912642396202648349303235002568),(1633,13355929156955920621615),(1634,12359597778953730048014),(1635,128150859808648393080160315),(1636,1121524415823773900),(1637,138550948642939),(1638,9187347846252058771629),(1639,128106997809320),(1640,1116994968142667834),(1641,1116992769119412278),(1642,869295345544601775),(1643,1121523865061171383),(1644,7932942225441410891910),(1645,9187532497135450030186),(1646,9150242661980829327447),(1647,1121514518809747640),(1648,6936818041062713122950),(1649,8892199938323725557814),(1650,7822360836893427728552),(1651,136902151168176),(1652,9298194954321929101383),(1653,851281496925184150),(1654,828762947891355783),(1655,106115557032094),(1656,100615985537171),(1657,87421711728787),(1658,109412398910643651826434090),(1659,136901009334331),(1660,96218475913366),(1661,75264635363083714307678358),(1663,105563787845771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20220fcc1f90019 0x33e25dac7f508da 0x26448888430472 0xb7c588484394ce) (w 0x238c26c86450e8a 0x26bc29784b90e9e 0xfcc56889510b46 0x22e454982fd159e)) (q (w 0x31fc09f828d0e8e 0x16fc2dc82c50586 0x99c49588150132 0x22fc2ca87430e96) (w 0x15ac34f88db0d3a 0x1d545e2875108da 0x16cc15b8cf71086 0x1262322c5bd0056))) (q (q (w 0x17ac31981210632 0x207c5c785cf0bae 0x1d1435686b30cee 0x1d3c26e84af135e) (w 0x2394298852f09ae 0x22e454982fd12a2 0x30f409f828d0312 0x19143a682c50586)) (q (w 0x205404c802b0b72 0x2f143a882671256 0x1d543a1874b0e1a 0x191615b8cf71086) (w 0xb1416182ad1879 0x205404c86450eae 0x205451e82b71086 0x205661e82c08c8b)))) (q (q (q (w 0x9a42e78abd0935 0x236c2d188571586 0x273434386890cee 0x7342dc85b3095e) (w 0xadc3a5870d0c8a 0x1c361b58aa284d3 0x111c26b874f04d2 0x1d0404c82590eaa)) (q (w 0x28543ab4269856e 0x1d5423b82690e97 0x6240cd82c104b2 0xadc3a080990c8a) (w 0x1d0451086cc84d3 0xdac3a24843856e 0x1a3438684f491cb 0x1d3c25789af0d6a))) (q (q (w 0xa342d98645039a 0x30f442187570582 0x1c3615b80990e82 0x1c32421c2b70d99) (w 0x54462d470d89ae 0x2b1c134870c9223 0x16cc6194269856e 0x1d0404c802b0b7a)) (q (w 0x66c3864951856e 0x1d443a086450582 0x2644551470d856e 0x1c344a886a50d1a) (w 0x19140e685b30ea2 0x2ada134c2b704d2 0x77c0f08c3d1772 0x191404c884304d2))))) (q (q (q (q (w 0x1b32134c2b70e82 0x78461e8ab71772 0x1d04322809903be 0x47c0f1470d856e) (w 0xb7c46a4a15823a 0x3ec02c88f506d6 0x27c36280cf0e8e 0x2adc0a882411836)) (q (w 0x16f442182c10336 0x1d443a6802b0b7e 0x1d04134870d142a 0xadc04c86451256) (w 0x12bc3a546c584ce 0x26443a284d90e9e 0x2544352868d09e6 0x1b1412c875508da))) (q (q (w 0x19140e680990b66 0x1d44134874d0e82 0x422134c2b70e1a 0x1c7a362cc1b0272) (w 0x1bc03981bd137e 0x178c057871e8e1b 0xdac38684e101fa 0x1c3613486450132)) (q (w 0x9a4270836b0f15 0x1d2e11185768e8b 0x76c04c8cd502ed 0x1914134870d0e8a) (w 0x1c36570888e82ef 0x94c3a2c8e10581 0x210e0ed81d91892 0x5dc1b584e10df1)))) (q (q (q (w 0x1384134417784d2 0x87431b893491ab 0x16cc120823f0246 0x2f8c0bb84e5039a) (w 0x76c0ec8c4904a6 0x26413486f50c8a 0x11b42bb87088c6f 0x210c134493588d6)) (q (w 0x210e37a80990c8a 0x210c3808b711269 0x76c0ec8c4904a6 0x1bd404c864504d2) (w 0x18de51586369087 0x94c0fd81bf0479 0x76c04c81d91892 0x24d632282690dea))) (q (q (w 0x5b44a8c2a90581 0x1c2441489350e0e 0x76462482530056 0x1a2c40f809903b6) (w 0x16cc0e6884309ee 0x5dc13486450dea 0xc1c5098b048d17 0x2a2453e84870a82)) (q (w 0x18da183c3e919ae 0x1a2c18386fb05be 0x99c2df85bd088e 0x312427280990056) (w 0x9a437a81db03b2 0x1a1c45f88d50df2 0x19140e6884309ee 0x1c02183c5b302ee)))))) (q (q (q (q (q (w 0x312412983070e8a 0x191413481db03b2 0x2012183c6f50132 0x1fea2a0c7f108da) (w 0x2b9231bc7ed08da 0x34317468b917e 0x76c0ec8c2f0016 0x16f42d9883a9087)) (q (w 0x5dc32281cd0056 0x1e4c12988429077 0x2c006866091ab 0x94c12c8935800e) (w 0x1672509c15903b2 0x4c46d83b9073a 0x12bc3438689117e 0xb7c3ca879d139a))) (q (q (w 0x22b426d8503192a 0x223c09c80af0bf6 0x16fc2de85b90b66 0x26401582b704ce) (w 0x1e2438c8177039a 0x9a4322819f0336 0x123c07f4013860e 0x23540098cff060e)) (q (w 0x314c1348c5709be 0x19140ac809904aa 0x4e183813f0f1a 0x7040df8c6d01fd) (w 0x26fc009448f8152 0x3f2515c3070132 0x2a45158a67837a 0x264509879b0026)))) (q (q (q (w 0x4e18382690c8a 0x22b2515c0a91649 0x14cc67d42b7856e 0xef44e6809f0f3a) (w 0xe0c32686870f32 0x1a6c659863d121e 0xac2df85bd05be 0x9a432281cd0132)) (q (w 0xae18d817709ca 0x2640598a670481 0x5de18382690c8a 0x1e3401584db0f29) (w 0x1e3c13482b702ee 0xac26f87928057 0x2a407f402b84d2 0x306c08481bd0e1e))) (q (q (w 0x5dc00286c482ef 0x6f60348bd282ef 0x2643cd802b02ee 0x4c18382690c8a) (w 0x2640fc86c48057 0x76c0ec8013060e 0x5de32282690056 0x121a0fccb710aed)) (q (w 0x76400581f90e8a 0x4c32281db02ee 0x26413484e50056 0xb04187874a856f) (w 0x26400582b700da 0xac0ed81d90026 0x1b60bb864504d2 0x2c0098bb90dcd))))) (q (q (q (q (w 0x76c0bb81d900da 0x4e32282690056 0x1a1a015c31b07f5 0x15740c3406d8be2) (w 0x2ee436f41778026 0xade5c685a2830f 0x14943e843078b42 0x91465145f18f9a)) (q (w 0x4c13486451076 0x328a387c1770132 0x5dc04c84df11aa 0x1c3c236864504d2) (w 0xc6c24f40138026 0x1c3e09f823e82ef 0x2c3a2c2530581 0x249c24780af0c6a))) (q (q (w 0x26433281c10376 0x4c322879703b2 0x123c4ef826909aa 0x9a4322809909aa) (w 0x263437a40998026 0x191413480130132 0x2660ef8ccc8027 0x47c4a089ff050d)) (q (w 0xa543a241bb852a 0x13545d5892b0383 0x123e0f0899e84d3 0x3122322c2691471) (w 0xb14578866584ae 0x9a426a8bab1256 0x80462a42698c8a 0x26dc09b84388c8b)))) (q (q (q (w 0x249e06289b09077 0x26424c6cc4d16b5 0x11ac234499f88da 0x277e1b78ae29363) (w 0x299e5b381511451 0x198444685251341 0x29f6003800b001a 0x8d60e582350509)) (q (w 0x43a551c1d915dd 0x2af6003800b001a 0x422563c1f70e65 0x7645b24ae1801a) (w 0x200c29287fe95df 0x2c960ed82c49623 0xa544a081b7057d 0x142c4a484f2836f))) (q (q (w 0x16e42d9842f08da 0x76c15f49418b7a 0x1340764b5b84be 0x1d82026cbc10512) (w 0xeac1954b7199a6 0x2e3e23685668657 0x220a5d5c38f0a31 0xcc433148838372)) (q (w 0x25b64b689cc8cc7 0x8041424bc5935e 0x28a4012823e97a7 0x96416040258402) (w 0x30ce12b86f497df 0x16f42dc85b312c5 0x22864508c4e92c7 0xa5c636c1930585))))))) (q (q (q (q (q (q (w 0x228263fc0130de6 0xa5c12c8c7f17a6 0x4c37982531892 0x5ec5e98c649143) (w 0x2d7c37e4c65852e 0xe0c21684ad0e06 0x1434285859d1586 0x1a7434f869311b6)) (q (w 0x16e42d983dd0ad2 0x1c0a63fc2450b7a 0x1a4c2e5850b16c6 0xd1c1a085690d3a) (w 0xf2c4e9815507a6 0x5b46238c7f0df6 0xa1438381e5046e 0x16e42d98bd30e46))) (q (q (w 0x9a438282450b7a 0x1bcc14b82590e12 0x27322e5c70b0026 0x31b42e549d386d6) (w 0x94c62482971142 0x2dfa2e5c0130de6 0x172c37a48a187ba 0x2df42a145cb9866)) (q (w 0x6e25b1c4c9189e 0x172e00986f30b96 0x33b2026c4010099 0xc242be4b7d8042) (w 0xfa405c4c338616 0x8040fb854498ff 0x326e0ad8c9e8a8b 0x4c37982990de9)))) (q (q (q (w 0xdac5e24cb38d8e 0x2d8c0cf8c4e978b 0x32cc2e582c096c7 0x22fc45045cb8dea) (w 0x90409b8ac69967 0x329c1604ccd847e 0x16043588ad0994f 0x32942d04cd38b86)) (q (w 0x20ac32e86ad07ee 0x115a652c5851082 0x335a66ac93b08da 0x33de2408ced9716) (w 0x1be2669c54919a5 0x13643814cf985be 0x33fe356830699fb 0x15f2680c4d70e05))) (q (q (w 0x11f4681c5771712 0x97c2bb4d0584be 0x34260f7822e9a0f 0x15dc683825d1579) (w 0x95412d8abc9a0f 0x343614f82869a17 0x272a52dca5b1431 0x1012687c04b009e)) (q (w 0x1c0074a339466 0x42a688c00d0016 0x26da689c00d000e 0x345612c8257157a) (w 0x3400580070e3d 0x1edc096875e9a2f 0x346e40d84569a33 0x34762b080130e7d))))) (q (q (q (q (w 0x263e285898f035d 0x127a68fc8cf109d 0x264c0da845b069a 0x9cc31188a71066) (w 0x345c217812d02d6 0x134c55b862f1a22 0x4c26a84d1099e 0xa340f785550b1a)) (q (w 0x242c4d0829b1882 0x2c0038abd0e66 0xb0415482ad001a 0xd3411e8ba6869b) (w 0x1ccc00680070212 0xb0415482ad0016 0x34862998576869b 0x1df43bc8a970eed))) (q (q (w 0x9da54bc77f0f06 0xae43ac4d238b22 0x78464f4d258026 0x21721a6c34d1a4f) (w 0x34a628088790a7a 0x34a4695c47f113d 0x34b61a682bb1a53 0x15c416184fd0855)) (q (w 0xd361a68d2d0b56 0x131445b85a50ae9 0xa121a6cd2b069a 0x275c51d44c58536) (w 0x34b6156892289fb 0x1dfa697c0630f79 0x1fc2698c58d0b12 0x5ac3b34d338ab2)))) (q (q (q (w 0x1c1af4d358eb2 0x300a1afc00b001a 0x109437c4c038026 0x34003862e9a6f) (w 0x93c3fd4d398016 0x268600689a09a77 0x21f60d8887d06a1 0x34f616082af0d8d)) (q (w 0x1fca600cc010bd1 0x17a269fc76d025a 0x24140aa4d1f9a3e 0xc244054d41871e) (w 0x17146634d438606 0xd40c64cc78026 0x28b201ac1b3035e 0x15ec116418d8026))) (q (q (w 0x28b60fe8b0e8af7 0x21526a2c17b17a5 0x4b42bd4d478752 0x35260f682328af7) (w 0x44a6a5c0130102 0x52e222814b042e 0x285a10bc2590479 0x2a43624d4d88fa)) (q (w 0x2fee1c18bfa8d8b 0x353e2aa855b0f99 0xd4416f831b0fd9 0x4b43f64d5186a6) (w 0x6cc42787671aa7 0x355e2578cc29aab 0x356614b817917a5 0x356e00981b90ee9)))))) (q (q (q (q (q (w 0xf2a6aec2010a39 0x129c0c24d5f811e 0xb7c1a94d619406 0x275608f89d49ac7) (w 0x22bc03882eb0cd5 0x17141b58a8e85d7 0x2e465c880f88cd7 0x3596292853111a1)) (q (w 0x6bc0d880150261 0x93412485d68263 0x35a606a88709acf 0x17be2e785ef0261) (w 0x161c3e685f1178d 0x264c24d4d6b8fa2 0x35be2c18a8e9adb 0x331a6b8c4790aed))) (q (q (w 0x35ce2c384af1ada 0x30aa542ca850bd1 0x2a641cb4d758a46 0xaac3064d778a42) (w 0x1f2c6ba87c89af3 0x35d626a84db18ba 0xb0c4fa8c9f1af1 0x35e61538d789af7)) (q (w 0x331a6bac6b11ae9 0x9742bc4d7d8d1a 0xbac4514d7f8a6e 0x305420c8a3105ae) (w 0x3f4416809f017a 0x91412e8c591172 0x18343b08bb900ae 0x6345748a309b03)))) (q (q (q (w 0xc4c26a87cb0b8a 0x36166bc86d89b07 0x77462e868f1541 0x1e340ed81d90c1a) (w 0x7bc6c086d89543 0x171455087cd1a9e 0x7740ed81d90f96 0x1ddc2c387610026)) (q (w 0x35d2550c6fb0f1a 0x1f2c3e385c50ab2 0x4c18984d509be 0x1bec3bb85870ec2) (w 0x1e3455082c3051a 0x353c0f78d829aeb 0xa341228d750f9a 0x4c55082c3058a))) (q (q (w 0x1e343bb85870ec2 0x1bc05e4aa18df6 0x76410c860c9aeb 0x360616182c103b6) (w 0x86c103808f1355 0x2a843c686fb1b02 0x36060ce80f49543 0x266e2b3899b09e5)) (q (w 0x2652583c657160d 0x1b624cac0130b1a 0x171c5c74d83883e 0x2a846c187d09b0f) (w 0x362612e82c09543 0x1f1c6c5c4d10f95 0x7b46a5818c9b1b 0x352e00985e90c36))))) (q (q (q (q (w 0x20433481690ba9 0x265421882730256 0x35ac0f78c031a12 0x4c39087a10f9a) (w 0x1ce2040c7d10b0e 0x48466144b5896a 0x25640d64d8f896e 0x6d40968d8c835b)) (q (w 0x199c219845692b3 0x4ac0928a049b23 0x8ca6c9c16302d2 0x3e43e3809f025a) (w 0x93c1184d9589ae 0x35e46c4860c9b2f 0x28126ccc1e103be 0x6c4095812500b6))) (q (q (w 0x1b646bd81cd035e 0x1e8451782770522 0x289c44487210f8a 0x4c2c385e9119e) (w 0x1f1c4d78d8a9b37 0x4c0b587369b17 0x35ee6cc8d7a8e6f 0x36543e3827112ed)) (q (w 0x233c062801309ae 0x19a46c749778c36 0x4ac09285d5140a 0x5ac39b81b5025a) (w 0x266446789770f92 0x1f143d08a270bd2 0x140c2c380130e42 0x1f0c18980c70192)))) (q (q (q (w 0x3ec02c87cf0b86 0x103436c4977818a 0x2b6c118497792ee 0x3e402c809f0366) (w 0x445024d8f81f6 0x3346bc8871028e 0x1b6439087c50f42 0x8c404f80fd008a)) (q (w 0x5a416182c5048a 0x9dc6c98d8f02c6 0x25dc0c68a271112 0x186c3d087c50e42) (w 0x170c2c385e9119e 0x1bec42587d10f9e 0x1d8455087470f1a 0x116a6cac7770026))) (q (q (w 0x281433480170866 0x27c118824d1ace 0x936009805901fa 0x9340d981cd1b29) (w 0x364c3e484d70f8e 0x9dc0b5816902c6 0x2224467861b0d46 0x289c2f486bf031a)) (q (w 0x4c39087c50f42 0x1f3c2e185030b0e 0x1e3437d884b12ee 0x1d8455087470fa2) (w 0x914117424d8eee 0x365602c81b292ef 0x26020e9c1d31719 0x25144a649818026)))))))) (q (q (q (q (q (q (q (w 0xb1404f88aa9b33 0x6bc02c81cd01fa 0xc4c12648ab836a 0x6b2126c6fb0f1a) (w 0x9bc13680fb00b2 0x21c20d6c013018a 0x34c06688a312f2 0x367607c80fd008a)) (q (w 0x21fc2e08231013e 0x17a26cfc603114e 0x9ac116861b0626 0x1f1c0968d9f035e) (w 0x212c3a3801309ae 0x7343b087cf049e 0x127a135c28d0586 0x8bc0908a05006e))) (q (q (w 0x3f42e7809f0bd6 0x164096812b024a 0x233c30d884f035e 0x4c51385e91332) (w 0x1f241898da182d6 0xb0c36c81cd04d6 0xa34148828f049e 0x1f3c42585c3049a)) (q (w 0x1d8439087c50f42 0x140c3bb87d10b0e 0x2a843a386fb0f1a 0x174c2378d90849b) (w 0x13b422c426b940a 0x19c17181b306a6 0x58c062818d04d6 0x186c4558d8f02d2)))) (q (q (q (w 0x352c453863f1066 0x1f2c2e28cc70bd2 0x136426783130f62 0x1c843e287a1091a) (w 0x4b428185870026 0x1f2c6bd86d884d7 0x11be4538cc708b3 0x3ec44480c51a45)) (q (w 0x6d445580590c26 0x11ba276c16b0026 0x9ac3e484ed0626 0xec502426b825a) (w 0x74439b8993093a 0x25642e28cc7095e 0x31407d80590362 0x4c39087c50f42))) (q (q (w 0x13b4092812b0b0e 0x135c3e4816b08de 0x3632237c26b0f8e 0x5ac2378d9b0b8a) (w 0x9ac3e384d70f92 0x10744578aba84d7 0x9aa276c41908df 0x3022135c7d10626)) (q (w 0x13643e387b1025a 0x368445387c909ae 0x1c843e287a1198e 0x171428185870026) (w 0x9146bd87cb0626 0xb0c16086d9039a 0x9ac1468291051e 0x7546c6426b8fa2))))) (q (q (q (q (w 0x1f240b58013035e 0x9ac2ac87c709ae 0x1bec3c68761049a 0x22ae55087470eee) (w 0x256630e86ad1b15 0x22ac30088db1b15 0x4c4ac82730456 0x1f240b587d10b0e)) (q (w 0x9ac2ac87c709ae 0x1bec3c68761049a 0x302655087470eee 0x10ac6a5c41d116d) (w 0x31411582789b17 0x233c2f080fb1156 0x273441f869100b2 0x35ec3e58d8b06c6))) (q (q (w 0xa3416186d9039a 0x135c3e4816b1812 0x93413585590f8e 0x2a843a387610026) (w 0x1e343bb87d10b0e 0x3146c7422b8df6 0x4c2f4818d0c36 0x8ca126c313025a)) (q (w 0x222443f899515d2 0x934135c6010c06 0x7bc6a78013025a 0x2b42455c7610f9a) (w 0x3146c7861311b6 0x3f40e68d949813 0x2424122809f058a 0x161c0098c091302)))) (q (q (q (w 0x1f340f78d4f0fa2 0x924044895e9213 0x35ac286816902c6 0x258430d82730102) (w 0x289c2f4818d1112 0x353c2c380130e6e 0x1f442e187cd03de 0x206092812b0be2)) (q (w 0x73443f89770589 0x4c1398bed0c42 0x1b6420687c292bf 0x10c44b24977818e) (w 0x174c2e786670492 0x5a40b189770b92 0x3e402c809f12be 0x1f143d080c501f6))) (q (q (w 0x2b42124c1ef0e42 0x265430ec61d0d5a 0x1f346a785870492 0x5ac30e82728493) (w 0x18760f785870026 0x353c009826b1211 0x202484c7cd03de 0x242409581250492)) (q (w 0x1f342c388ab0c3a 0x17c43e885c30ec2 0x21b43e540818f9e 0x159c45183d308da) (w 0x1a742f4882d0ad2 0x6cc45e861b00b2 0x4c0968d9f1806 0x11dc42e87ca8493)))))) (q (q (q (q (q (w 0x19a421585d70832 0x159c0b5843107a6 0x1a7413c8d6b0ad2 0x184c45e888912c2) (w 0x1c843e28c03035a 0xa3c14881ef0026 0x1b6416181cd0492 0x170c2f8828d049e)) (q (w 0x1f442c387cd1a9e 0x18764b08a26835b 0x5ac5188ae9145d 0x4c30e8d6b0862) (w 0x1f340f78d4f0b0e 0x241a30ec7d10b86 0x229c0b5884f153e 0x8bc4b286170862))) (q (q (w 0x19a430e8d9d013e 0x9240d681250bae 0x93c16186d9039a 0x2041468291051e) (w 0x1f143e785c30be2 0x1f442c380130e42 0x1d843e681ef1a9e 0x7bc009826a8103)) (q (w 0x1f442c3824c835b 0x93600f80748493 0x6b412485c508b1 0x7bc6a787d1025a) (w 0x8ac04087610f9a 0x1e3437d87770e8e 0x135c3e441ad9542 0x9ae0d682498f8e)))) (q (q (q (w 0x9ac0b5895904e5 0x7bc3e885870026 0x8ac0d687610f9a 0x6b63bb8aa10e8e) (w 0x6cc03184ed0f61 0x2a3a135c0131b3e 0x9ac09682490626 0x362c3e583630b8a)) (q (w 0x1b640e682451af6 0x6b414682c30582 0x1bec1158d4f0102 0x4c3e885870f1a) (w 0x2a843a387610eee 0x6b621b84a28103 0x44c21885290a15 0x25c103422b8cce))) (q (q (w 0x9ae0ef87ca8493 0x1f22189c6871321 0x25140f144318e6e 0x116616082c302b2) (w 0x11a2040cd830101 0x9ca30ec4d7087a 0x10bc6b9472182d6 0x88410f85aa8f8b)) (q (w 0x22ae217850e905b 0x209a45ec5490f99 0x209e4758d21061e 0x14fc243830f0af1) (w 0x7ec5874907967a 0x1a1634284bc9213 0x4c427805901f9 0x87c11e4959919e))))) (q (q (q (q (w 0xc6c4cb495f8436 0x112427949658b26 0x11e40ee8a5292ef 0x1494374498184b2) (w 0x16143eb49978dca 0x16043ed4a8f8b06 0x15342a988049543 0x2c860be8b2095d3)) (q (w 0xa1c14581950565 0xb1c16583be8567 0x18ac30781f4967b 0x183e2c28aa083eb) (w 0x2a862c185810ff1 0x1a825f6c2df0c49 0x345a604c5150a2e 0x162c4034d6b85be))) (q (q (w 0x1dba307c60f0fbe 0xeac2a24d738b06 0x156c2ab87649af7 0x344e0058d129b07) (w 0x1fe26c6c5330e55 0x13da6c7c58b0b1e 0x4b446646b98d72 0x12fc3fd48cd8ab2)) (q (w 0x42411e4d919002 0x366e031878a9b2b 0xf326cec04501d9 0x27bc3d343cd85f2) (w 0x358a6cfc2cb0f46 0x1f7a662c12d198a 0x4dc62d4da18b0e 0x111422085649b47)))) (q (q (q (w 0x1b3c2a786e69b4b 0x36a623c857c9b4f 0x1f6a6d5c10f1aed 0x363e6c787d70b12) (w 0x35a26d6cac714a5 0x2b1c6864d6981ae 0x140784d0d8016 0x161c3c040f18006)) (q (w 0x4346ca4daf9006 0x36862c98da09b2b 0x13da4b9c9730ff5 0x256c1194db1973e) (w 0x15162a2857892b7 0x36ce2aa81ef0319 0x600085e70195 0x32e57488bd0f9d))) (q (q (w 0x179e21c813d021d 0x2e5a45ec559190d 0x160c3fb4ae9825a 0x163c3fe4b979006) (w 0x1f62547ca8f0fbe 0x116a643c7f70b1e 0x156c5f64db585be 0x200c2c287d89b6f)) (q (w 0x1ee425787ba9b73 0x1f1c2ac87609b77 0x154c3f847619b06 0x1c0249fc93f0f8e) (w 0x18d26dec7090a96 0x36fe0058007001a 0x37060f783830a1d 0x1f4c39287a30e4d))))))) (q (q (q (q (q (q (w 0x1f943d487268e4b 0x25c43247d38e62 0x174a6e1c5190a36 0x15da6e2c0c70192) (w 0x144c2bb4dc78a6e 0x372e0c98d129b93 0x37362aa85510ec9 0x34ce6e68d330ed5)) (q (w 0x34426e7c12d06c9 0x1ff26e8cc410b22 0x346bb4dd38b12 0x16443dc4dd58e66) (w 0x2e3c3c24dd78eea 0x2af26ecc77d0f02 0x1d8a6edc2ad0552 0x1bca6eec7dd0a9e))) (q (q (w 0x24d26efc7030b22 0x13226f0c2ad0552 0x1f726f1c11f0552 0x1c126f2c7fb0b1e) (w 0x1ccc6bb4de783aa 0x37ae111851a9bd3 0x1e1a6f6c5870efd 0x1fda6f7c5910b06)) (q (w 0x20226f8c78102d6 0x1c126f9c76f0a9e 0x37d6379870b107e 0x1e0230fc16b0c3d) (w 0x7543dd4df783aa 0x36ce2c68db29bf3 0x221a6fdc58d0e0d 0x22f437848879b42)))) (q (q (q (w 0x1bcc2c986fc917b 0x16342c388069b43 0x1e1c2c087829bfb 0x153c3c24dfd9bfa) (w 0x16143ea4dff8eb2 0x380e2a687be9c03 0x1e0a702c1430581 0x1f6a703c58b0b26)) (q (w 0x381e70387790b1a 0x38263b4854f1001 0x37a2705c2531269 0x222a6f4c00d157a) (w 0x3836006800b000e 0x32fa707c2df0fdd 0x344c2624cbf8b1e 0x1832709cac71c23))) (q (q (w 0x28a46764e158a9a 0x95c08e815102b6 0x380e70187b09c2f 0x38663ee854d0f85) (w 0x386e373854d0db1 0x6ca70ec0630f65 0x387e3ec8e1d03aa 0x2682710cdbb0f81)) (q (w 0x15344004e2392ea 0x257c62d4e258f96 0x1f046dd85a29c4f 0x1f3c2f885a09c53) (w 0xeb404e45f18fa2 0x37bc6f640f581ea 0x37b6399890a875b 0x13445b38ad90c89))))) (q (q (q (q (w 0x38ae14b8d4496cf 0x201a716c01f0d95 0x1ff2550caa11ba6 0x2f621d6cdef075a) (w 0x374e12083d10052 0xf426e4c45d1b91 0xea4524446788ce 0xeac42a43a985a6)) (q (w 0xea442a4def8a3a 0x68c19984aa8753 0x3602029c19700a6 0x1ccc68a41978556) (w 0x20ec52b41a384a6 0x94c68a483b823a 0x1914231843890ab 0x80411f86cb04b2))) (q (q (w 0x1cec71189349a2b 0x15242a587f09b03 0x38be2a888049c47 0x1ffa3e2c5510f89) (w 0x1ff2718c80312ea 0x2002719c78702d6 0x1fcc3fd89730f8a 0x1f163c28809100a)) (q (w 0x36b26d1c11d1b45 0x2a8204cc2590132 0x38bc3f94dad899e 0x7dc0dd4e239c46) (w 0x38be71888008377 0x33de12b811d19ed 0x38c63ff85510fdd 0x38d63db85510f79)))) (q (q (q (w 0x10c2178c2f1079d 0x2b82218c777108e 0x253a570c00b000e 0x2cac264494f9056) (w 0x14ae156852a9657 0x38de3ba85930f65 0x14aa71cc46d129d 0x940854c4d989a)) (q (w 0x254c6898a1104ae 0x138c71584a71212 0x2f4c10082870096 0x31b45e949098536) (w 0xf0c2ec4c6d8536 0x67c0f14e3b804e 0x38fe3288b7e9c7b 0x48c0b585491801))) (q (q (w 0x36c66d884f49c83 0x20ac0d9845306a5 0x1a4434388cf121e 0x294a229c1d51322) (w 0x11b435c4e438436 0x83462d46b98a96 0x7ec399420d94a6 0x1fb2722c1a714a6)) (q (w 0x1fea723c77d0e6e 0x17d2724c7850e6e 0x392e3ff87f71622 0x30aa5a5c4af1695) (w 0x1fd43f887ed0a4a 0x12bc35d4c2b8fde 0x6ec23189b69c9b 0x393e26b82011452)))))) (q (q (q (q (q (w 0x39464d085810e75 0x31e65dc8c790581 0x1f22729c00301dd 0x26bc3ec4e558a9a) (w 0x396606788dc9caf 0x306a0c1c9870305 0x1b5a4c3cd95027a 0x396e36d86e112ca)) (q (w 0x2eac1c784d30751 0x35021d4c4cf0872 0x145c2344e5d81c6 0x1d45bb89369cbf) (w 0x24f44df4b77808a 0x114077493d800a 0x95c08b81a29cc3 0x3996009894e9cc7))) (q (q (w 0x198438b863508da 0x4c4ba4e678c5e 0x18c43308717111a 0x39ae02480749cd3) (w 0x3f2491c2ab1245 0x39b605980f916ee 0x3602028c05101e9 0x3d41558c410026)) (q (w 0x39a406780fb007e 0x302c07e4e6f99e2 0x1efa738c0b3127a 0xd0419b4e7380c6) (w 0xd06059870e866f 0x9d20a5c1010295 0x4c13b42758026 0x9e6009827884ef)))) (q (q (q (w 0x213a139c01304e5 0x1554601470f8026 0x300e0098d22909f 0x2672213c4271ac5) (w 0x47c626499d884a 0x19ee2c7867a989b 0x244a50dc0131435 0x47c02b49138aa6)) (q (w 0x348e2a689dc80af 0x3422682c11d1a09 0x7dc52d4d098aaa 0x2606240898094b7) (w 0x1c82657c5c7195d 0xd3467b47218b22 0x33ae10f8cea99ef 0x5c24c6c11f1319))) (q (q (w 0x4c41f41718206 0x358e0838d64907f 0x1cda5fdc58b17f5 0x4146c947378b22) (w 0x233615c88cc9acb 0x1a126c9c58b1b81 0x155c56b46858886 0x28be0098a2e95af)) (q (w 0x355234cc5530d31 0x108c6a84d558026 0x4160828a049aa3 0x256a502c0131509) (w 0x964676495b8572 0x1360268288950b 0xbaa019c5590065 0x172c6fa42eb85a6))))) (q (q (q (q (w 0x37062a58e4a99db 0x36c2615caa11855 0x15241154db18b86 0x34260098d088457) (w 0x1c82212c425197d 0xc245a347218026 0x2d1e2228d628613 0x2ba25fdc55b17f5)) (q (w 0x156c6c94ae98aae 0x6de12981b6997f 0x35ba211c4230d31 0x164430f46998b8a) (w 0xbae00182ea8c3f 0x3312335c5830cd5 0x2e5c6e04cc58572 0x358e0248c12972f))) (q (q (w 0x1c8e5b281930e45 0x2d9605780a90215 0x2e5e4008b970fdd 0x348a6b7cc110669) (w 0x364e40087cb1622 0xaf414481931561 0xaf6068829901f6 0x31f26e0c2990581)) (q (w 0x25a400f8d6316ca 0x31f607280fb01f2 0x3d4161819d03c5 0x95c068829919e2) (w 0x8c5e74df584a6 0x344a725cafd179f 0x1ccc7084e758332 0xaa450a82b49c23)))) (q (q (q (w 0x39e60318e029cef 0x13240ad851308d1 0x1fea289c11b057e 0xa343908e559caa) (w 0x39e41a982d90a26 0x144e0f288e91c06 0x1c3a70ace151269 0x1f243e58e7b83aa)) (q (w 0x200473d87fa9cfb 0x23a473c8e7d0a9a 0x39f625084389cf7 0x254273fc1930309) (w 0x13e4161495184a6 0x2c0e0e68b029d03 0x308a741c7370dc1 0x3f47388c0b04ae))) (q (q (w 0x2df449b4c0b8166 0x3e407e80451846 0x38f41614e858166 0x3bc28a82af0b56) (w 0x2bf4010838f0486 0x3e407e8045126e 0x3a1e74282570166 0x14c4297825113bd)) (q (w 0x15942b584f309ee 0x277e0048d6284a3 0x1a5c2b2844b0a11 0xfdc4898659103e) (w 0x18e421345098706 0x33e4380463989ee 0x1df416f87748cb3 0x1ec40ea89d29227))))))))) (q (q (q (q (q (q (q (q (w 0x1f2426884dd0f96 0x31b40c24cf989ae 0x126c0d4845698db 0x12bc67e41a9885e) (w 0x379c4c884f30df2 0x7546f84cfd8e16 0x19dc0d4882a9d13 0x12bc6578687102e)) (q (w 0x368c57341a98b02 0x3a3621784229d17 0x229466e862f001e 0x2296271834b00d6) (w 0x229426c8e6b1375 0x9f404f80af01f6 0x8f412081e504f6 0x6a437048a59846))) (q (q (w 0x39ae36f86e308da 0x2292747c46d0351 0x1b94266860f034e 0xa640a88c7d1172) (w 0xb041628ae7052e 0x32c73544cd834e 0xb0c0e686e7114b 0x39ae0d384cd1bea)) (q (w 0xcca748c29706bd 0x39ac26c89bb1916 0xb0c0f181931c7a 0x95c45c8c7d1d22) (w 0x69c2668df504a6 0x15ac1b188229cd7 0x7541ee882394ea 0x20244018bb505ae)))) (q (q (q (w 0x7542a088229d23 0x20143ff82d707ba 0x37d45678e911cd6 0x31f406584cd048a) (w 0x1b62266c8b9034e 0x13641a448239b82 0x208c6fa8acf05ae 0x75423681a90f92)) (q (w 0x1f3c3e687c70f96 0x32c45c84cd0fa2 0xbda0d4c1a718fa 0x2b3c6668469015e) (w 0xaf414b813702b6 0xb041628ae709ba 0xaf626b843d18fa 0xd262158a7507e1))) (q (q (w 0xd241f8c4dd06f5 0x6a415e8df5159e 0x6a60d388b918fa 0xaf63178e8f001d) (w 0x133645c837b0691 0x4c3568cb30ef1 0x1f22411ccd315a2 0x1f443e387cb1d1e)) (q (w 0x2b9c50a891095a3 0x32ce0d381a9058a 0x14224b6c96d1585 0x25b43f687d707ba) (w 0x22943e245098a4a 0xa3466948a5834e 0x37dc1618dc18026 0x2a5c3ba4e6b839a))))) (q (q (q (q (w 0x1641e989750026 0xd8c07e89790856 0x142615e8509015e 0x1fbc6c98a1b0d39) (w 0x33c2844a978f02 0x138a284ccf1018a 0x3e400f82bd00d6 0x2294678850901f6)) (q (w 0x37f40658e6b15a2 0x1f146598245152e 0x399215ec1a9034e 0x14263c38bb507ba) (w 0x32c3e282bd0fa2 0x32cc1228a971bfa 0x3ea15ec1a70352 0x13641bd48a581de))) (q (q (w 0x364e45c8acf0692 0x39964dd84d90665 0x6740c980f5019e 0x67616181e31c7a) (w 0x4c1ee89750e75 0xaac6bc8c41126a 0xaf46c98cf1033a 0x9140d381a91172)) (q (w 0x676659825304ae 0xaf63be8e8f0efd 0x364e00983dd105d 0x2b442848525057a) (w 0x37f406587c503aa 0x45a15ec1a7152e 0x3e44b48509803e 0x26ec200833101f6)))) (q (q (q (w 0x2a5e0f18e3d0326 0x3e2568ccd10eed 0xcc449e80fb0a12 0x6540d084ab0802) (w 0x103454b82c3129a 0x6a40d3819d057a 0x32cc12b82450876 0x4c2a0894e833b)) (q (w 0x20143c187ff07ba 0x32cc122819d0f9a 0x6760d48dfd0196 0x1d416980491819) (w 0xaf607d84dd099a 0xaf40718cdd1cd1 0x69c7458245165a 0x100407188708803))) (q (q (w 0x69c596896b057a 0x8e45418108857b 0x10ac181830b08d2 0x2b3c6788e6f07a6) (w 0x10f415e84dd099a 0x94c12b8245165a 0x1b4211cc1a71d16 0x135c11c42bd8026)) (q (w 0x18320cec1a9033a 0x310453e89351b26 0x399a0d4cdfd0196 0x3441af423999ba) (w 0x22fc450809f01f2 0x38343068d230d3a 0x94c4d08a7d126a 0xa541af4401848a)))))) (q (q (q (q (q (w 0x31f420082c10532 0x6a2200ca2515e2 0xb0c122825303be 0x6742008a250582) (w 0x21c602280748a13 0x1cec49a8dc11881 0x2286162819b144a 0x2bfa411c09f1045)) (q (w 0x1f7c1ee80131c7e 0x33ac04f88230f0e 0x3f2411c6e7051a 0x1b624a6c0af16fa) (w 0x14244508bb91046 0x1b92411c19d0802 0x66c41189a11772 0x14240ce8a25058a))) (q (q (w 0xf7415e882e9047 0x13443fa42bd8a4a 0x246c1ee80130d86 0xd2415e87870fbe) (w 0x6a44918acf0dce 0x36146fe84e50196 0x268449186e49143 0x289412282531142)) (q (w 0x208c284819d0802 0x4640718a328a13 0x21721ccca750732 0xac41cc8823880e) (w 0xb144a6819b081a 0xd221ccc96b0582 0x22862158501061e 0x77c16181a11046)))) (q (q (q (w 0xe6412282530352 0x67451284010a12 0x253c4ba8bb4833b 0x91412b81a88733) (w 0x25d41ee86fa8803 0x172c16082450e16 0x1c2a284c19d0e12 0x1c24284828d19a6)) (q (w 0x24d2284c19d0b96 0x1c1a48dc297052a 0x24d20cec19d0a12 0x42410b4509854e) (w 0x1ccc003800b001a 0x66c14a8e170213 0x4740ad8a84929b 0x25ac0d38ae692d7))) (q (q (w 0x29d60ce8259058a 0x86c11189810aed 0x11e4106498184b2 0x25ac53a8981150a) (w 0x9645f782c5129a 0x1f520cec1a7033a 0x21c407c447985be 0xd8c213487181fa)) (q (w 0x254448882c492d7 0xd7c0ce82c10536 0x254416082ad055e 0x2b1c2624911833a) (w 0x313c5b184c31cea 0x78c6268b2a94eb 0xb0c20b8543034e 0x6744a8891104ae))))) (q (q (q (q (w 0xab4157835e950b 0x244412b8a85152f 0xd7a488c19d12a2 0x28946968a85883e) (w 0x24460ce891112a2 0xab462d815115c1 0x9645f782c50536 0x6760ce89511222)) (q (w 0x8045e9819310a9 0xcec16682ce9223 0x27346ab849d0262 0xb3e00984af02d6) (w 0x1dd20d1c1a30339 0x1dfc3bc8c9909ba 0x1b42563c0130efa 0x218c5638ae1881a))) (q (q (w 0x33443c087850efe 0x2642563c0130eee 0x1dd423688219042 0x135c26c8aff8efa) (w 0x1e1c3c08cd1158e 0x2b1e00987770f0a 0x11dc23a836d0e4d 0x94434c85310a5e)) (q (w 0x1e04668877f1a46 0x1e1c3bd87730e2a 0x1a7434387770f0a 0xb3a606c3ad1056) (w 0x11dc23684750a5e 0x253c4178da5176a 0x2664415869d0d0e 0x32662e088a7144e)))) (q (q (q (w 0x3262659c3630d31 0xc9c6ab4ceb87ba 0x33ac40487f3095e 0x20ac343816b1802) (w 0x38e2193ca271332 0xc9c3fd87ed07ba 0x33ae2578cae864f 0x1f443e787c70f92)) (q (w 0xc9e4158687064e 0x215c468c43f11a1 0x364e2578d5710b2 0x364c03184dd0f81) (w 0x266441586ad0d0e 0x229c3878447144e 0x5ac60081010b82 0x370426e8e729b83))) (q (q (w 0x37062e088a70e1e 0x44c6d8836d0c55 0x14c4297847708ea 0x1f8c1ee8d23129e) (w 0x1ff43e4872d0f4e 0x89c1938dc10ff6 0xc9e415869d0d0e 0x17f4228830105cd)) (q (w 0x17c0a68113077a 0x253c298809f00c6 0x348c4ac870f1802 0x1c143fb8df107ba) (w 0x200c3e587310fca 0x229c60683271002 0x17042f4869d0c9a 0xb9e1d6882b0d7e))))))) (q (q (q (q (q (q (w 0x1e143c08cd115fd 0xdac6d843278eee 0x14bc3d287290f6e 0x253c417846d0a62) (w 0x253c5da882b0d0e 0x1f1c4cf87b086db 0x20ac343836d07ba 0x11d61b5842686db)) (q (w 0x1f3c3f98e730f7e 0x170431f836d0bfb 0x1f041ee882086db 0x161c3e88809176a) (w 0xd9c3e9436d86da 0x11cc298852f084e 0x17044a7882f0c7e 0x1eec2c383dd00c6))) (q (q (w 0x200440187cb0fde 0x133417e832706da 0x2b1c17384d709b2 0x73428181a30312) (w 0xb0c16082451222 0x211a239c19d0cde 0xdac41f47d389ba 0x20fe7018e791043)) (q (w 0x230447487c90fa6 0x20fa3e9c84709ae 0x1f4c2a687fb09ba 0x211c26b88c111d2) (w 0x24440e684731c4a 0x11ce0ce82c10586 0x1f4e28f8ac10485 0x1f4c11b80fd1471)))) (q (q (q (w 0x229c091870f00b2 0x170460085230c9a 0x4c0b5882f0d7e 0x18346208d1107ba) (w 0x77c49a8e15157a 0xeb41228253039a 0x133c5b382c10586 0x6740d3866f08e6)) (q (w 0x19be7278a6688e7 0x32bc34488db135d 0xa343c3877f095e 0x1a741ee82508fa7) (w 0x1ff439687a70d0e 0x1f4c00987371056 0x7342188e4708da 0x295c0f283ad1c92))) (q (q (w 0x67415d866f02a2 0x946239828d034e 0x1e1c3bf8bc50ee9 0x1cb43d38cfe8863) (w 0x4c39b882b0ffa 0x137426682fd0862 0x39240a381cd04a2 0x54452b81e5075a)) (q (w 0x69c0ce82bb0cde 0x1fda128c473051a 0x944218c7810e6e 0xa340a88a5703ca) (w 0x67423982bb0cde 0xd8c1a44251834e 0xaec1288ae68fa7 0x25ca128c473034e))))) (q (q (q (q (w 0x1a1c1398cf90a9a 0x39ec30088251112 0x54452b81e509ba 0x20fe4748847034e) (w 0x23a670a82a71c35 0xeb412888c1107e 0xaec337819b051a 0x9460d3819d08e6)) (q (w 0x20fe031836b0c71 0x1e043be877508da 0x1e82460c7770f0a 0xbf4183499f967a) (w 0x40c4cf84cd0bfa 0x18fc356864d113a 0x331c41586bf0bd2 0x135c42384d90b0e))) (q (q (w 0x109a2fec013028e 0x20fc3e0499f921e 0x17f43e88bb50fea 0x544120809f051a) (w 0x94426b84d91182 0x67423982bb0cde 0x109a2fec1cd034e 0x193431f83bd1952)) (q (w 0x18c16f86bf0b82 0x1f2c3f787bb0b0e 0x230400985fd1006 0x7340a88241013e) (w 0x69c23982bb0cde 0x94426b884709b2 0x69c15d8ae7033a 0xa5c42a425188e6)))) (q (q (q (w 0x320462044278402 0x109c4fa82570bfb 0x6742398251058a 0x140c00982e6907f) (w 0x95c0d18189048a 0xb140ce8427107e 0x7ca0d1c47304a2 0x14c4043894f029e)) (q (w 0x348c601818907ba 0x1fdc6f884311b7e 0x200440187cb0fca 0x1a7444481a303aa) (w 0x20fc009882b144e 0x27d41468503044e 0x109c1d68257048a 0x6742398251058a))) (q (q (w 0x38541558e1a8347 0xb1412b89f50346 0x29aa0d1c47304a2 0xdf421682e791ee) (w 0x22fc40b83b914aa 0x11b416f856b0d3a 0x1e14668877d0eea 0xdb2218c8470eee)) (q (w 0x109c12284310026 0x13642398251058a 0x6740d184d7108e 0xaac37141a383aa) (w 0xb1412b81a31b7e 0x68e239825113ea 0x66c62082a70da1 0x28945b38473058a)))))) (q (q (q (q (q (w 0x9460d3819d0346 0x13441b6c43911ed 0x31040d088a110ba 0x11cc12882530576) (w 0x68c5128b67099e 0x1b82128c1a7033a 0x22740b58d11054e 0x4c1d6828d0bd2)) (q (w 0x23a4162819b039a 0x133c23982c50336 0x6740d18a2516ce 0x2152218c251034e) (w 0x94c688873703ca 0x22841b6885c907f 0x133c146883f0342 0x9440d18a25033a))) (q (q (w 0x94623984310576 0x1b62239c3dd0f91 0x1344128483f87ba 0xc6c72a42518346) (w 0x248c70d48a186a2 0x10c412982511c2a 0x1b420d1c1a3144a 0x95c160829b055e)) (q (w 0x7941578e830346 0xa34162815114ae 0x9460d182570582 0x181c44486410a25) (w 0x380c73d836b0c02 0x9444238e2509ba 0xb1414d815114ae 0x6740d182570582)))) (q (q (q (w 0xb0c0c98e1284a3 0x10c64a8829b17a6 0x35dc08b8237112d 0x10e4271893d05d6) (w 0xdac0318b988a27 0x24ac28984dd0eea 0x243c42287791056 0x348c16b869d0816)) (q (w 0x1e143c0877f1882 0x148c12281a70eee 0xb0c45c8b2b0a72 0x6744a882510862) (w 0x8e244bc1a30582 0x1c005800d1ba2 0x20bc38442398c1a 0xb5c44d851307a6))) (q (q (w 0x138c11c840b108a 0x14e42918245034e 0x10c416188b91656 0xb040ce895104a2) (w 0x144e44b80130346 0x346e88cdd105d 0x24d430680070016 0x8441c281f28a73)) (q (w 0x28bc50283f70f62 0x11040a680c5084a 0x3874260856701f6 0x1c3c60080591ce6) (w 0x195c415869d02d6 0x4c2e088a7144e 0x1fec239882e83e7 0x624205884503e6))))) (q (q (q (q (w 0x4c28984dd0a72 0x25442818227112e 0xb0412282510862 0xb0c5958523039a) (w 0x22820f9c1a3033a 0xdac3038e190c82 0x380c73c8e7b0816 0x7cc4238e2509ba)) (q (w 0x6740d182510862 0x68c4a88251152e 0x6ac4b5842a83e7 0xb7c1de845b07a6) (w 0x227436c86d70dbe 0x17a432686a30c7e 0x94600986bf0b82 0x11b416f806d1321))) (q (q (w 0x1f643ea87b307ba 0x9442c987c30fba 0x102c504872b085a 0xa3442384cd05a6) (w 0x544120809f1182 0xb0416282af039a 0x135c26c890904ae 0x69c0d1819d03e6)) (q (w 0x734423832680db 0x1efc60c87b684a3 0x39cc23a43278f76 0xc9c4ee88010fe6) (w 0x1f2c5c787c6864f 0x1a7431f83270f9e 0xc9e423882b0b82 0x348c1b5899f0d39)))) (q (q (q (w 0x1f643ea8e1d0f66 0xc9c2c987c30fba 0x78c295840b0a46 0x9141288013034e) (w 0x136448482c10586 0x68c0ce81f309ae 0x293a0f9c06d034e 0x7cc1568ddb0e66)) (q (w 0x68c4a8819d00da 0x342058d7680db 0x34b45128ad90e66 0x6740d1895100da) (w 0x6760ff810c80db 0x15020d1cceb1085 0x1f1a0f9c94f0732 0x20a469c425187ba))) (q (q (w 0xf742cf86b3103e 0x29f439d8dbf095e 0xa5414b8d110c1a 0x2ada193caa1051a) (w 0xe1668e8295052e 0xe6626d83271235 0x76c12282530351 0x31f42e541a983b2)) (q (w 0x1b42b08a93159e 0xf7443144419172 0x34442f68dbf0c1a 0x9141298a1311aa) (w 0x76c0e682c109b6 0x76c1cc851383b2 0x25b21ccc06d0882 0x1d543ab84dd11ca)))))))) (q (q (q (q (q (q (w 0x137c3a787530ea2 0x734036839909ae 0x15846fa85ca8733 0x110426f85128883) (w 0x1b41cc82990582 0x137c26d83268733 0xa5c12b8c3d126a 0xe644fa82c3058a)) (q (w 0x6a4651432780da 0x6a6193806d1a3a 0x1ddc3c382bd0f05 0xaf66fe80cb0026) (w 0x32c1ccc1f31c5d 0x37f41ee85f08883 0x37f406584410d62 0xaac373828d057a))) (q (q (w 0xb0c4fa83270802 0x137c0d482c5048a 0x6a603683271a3a 0x289426a83851029) (w 0xc9e26a8d1c857b 0x1b40d482bd15e2 0xb0448882c28353 0x100633782c4870b)) (q (w 0x28a21c2c385084e 0x19140dbc9b7036e 0xe1610083851406 0xeb2213c0130de5) (w 0x20fc71c444189b6 0x236c14689ae8a27 0x15ac0e6869f0586 0x31e229cc46d10c6)))) (q (q (q (w 0x1b440ed84271846 0x16f429c8245058a 0x2b443c087870f0a 0x4c3be84db0efe) (w 0x1b40d483851a3a 0x6a41c28d1d09be 0x2aa411c442780da 0x3442337c8d50be3)) (q (w 0x76c0ec82a70346 0x68e16282c1039a 0x94c12288470cdd 0xd8c579466f84ae) (w 0x38e41e984730856 0x68c122866f08da 0x20ac343806d1a3a 0x764284466f908e))) (q (q (w 0x142616282c103b6 0x94c12b8a130be1 0x17c64238509048a 0xb1416082a70bd9) (w 0x2ed41ee894f048a 0x36fa337c66f0fa2 0xb040ed81d9054e 0xaac46b469f858a)) (q (w 0x94c12b82390eaf 0xac211cc69f048a 0xb1416081d90d1e 0x6a403683851a3a) (w 0x1b9c28986de8d1f 0x34742208427108e 0x9140d4806d070a 0x19ba289c6e30d1e))))) (q (q (q (q (w 0x17c442384270882 0xe1468e84db0a26 0x144c11c806d0352 0xe1468e84db108e) (w 0x347426f81a900da 0x8e60d4806d070a 0x191426a883b14a5 0xe1626784390402)) (q (w 0x6a411c806d064e 0x8f20d4c23909a2 0x1a1c0f2881714fe 0xd8c64e82808473) (w 0x11b465784f71696 0x172c55087050e16 0xa340e68c2b064f 0x20ac35686870582))) (q (q (w 0x3a143738aa10b96 0x13f2213c1a91c46 0xf4c567811710ea 0xe640f180e501c2) (w 0x24f4059813f01f2 0xa1a27ec2451c46 0x271c1e78c47046e 0xf4c21584e306ae)) (q (w 0x388c27e85cb0732 0x95c12281a91542 0xd5e21386e70576 0x10642068a9105ad) (w 0x31ec213c8750856 0x172a1abc1a906ae 0x1ab441584fd827e 0x344453e84af0b3e)))) (q (q (q (w 0xa5c12b8dbf0e76 0x27d416182c5051a 0xd5c5508e230352 0x20142c0880886af) (w 0x6a47428ca68a27 0x26444a4850c8be3 0x24dc0728bce8cdf 0x322c5c880fd17ae)) (q (w 0x33f2347c0b310ee 0x1c14384870108da 0x388c41586870eef 0x136415d868f0b96) (w 0x1a3e2f881a906ae 0x64c0cf8b5f0ce1 0x10ec347860f1ca2 0x17c412b825306ae))) (q (q (w 0x2f5c0728c448d1f 0x2cc07e80f910ee 0x334c39d47c78352 0xa3414b891b1342) (w 0x1a3c3e385cb0586 0x13642f8825304ae 0x1f1c2e545f186ae 0xd5c26c85f10ac2)) (q (w 0x10e40dd89b686af 0x7543f745f18402 0x38ac42a84008d1f 0xd5e1ab82010be2) (w 0x2cc07e80730f8d 0x172c200c3570352 0x34446758dbe8be3 0x1f1e0ed81cd1086)))))) (q (q (q (q (q (w 0x48c3828cd50e01 0x1f1c0fb823d102b 0x1afc351882b0d0e 0x2a8471182c515de) (w 0x10041ab870b0e12 0x7643e348298be2 0x159c2368d388f8f 0x20fe7118dbf14fa)) (q (w 0x20ac34e83571546 0x9147118aa10be2 0x1c24414825704a6 0x8040db44018802) (w 0x136c21c84010c8a 0x54410641b786ae 0x474721435798b6 0x100616282c106ae))) (q (q (w 0x17b46df8d7d0f8d 0x7640ed81a71882 0x250411c8cae8bdb 0x1494217846d095e) (w 0x1e0c3c0877f0efa 0x257a11cc0130f0e 0x1a8c74282c1102a 0xeb42f682390d7e)) (q (w 0x6dc20081cd1c46 0x13843df42398352 0x1e143fd80130cd6 0x73411c88091002) (w 0xb140db84011c46 0x109c19386de8473 0x20ac1cc868707a6 0x6a42f68e711256)))) (q (q (q (w 0x91471181b7075a 0x8e40e6825704a6 0xc9c50987c4864f 0x24aa193c239036e) (w 0xcec3154401827e 0xf840b58113093a 0x1fe43c1885909e2 0x111429285311696)) (q (w 0x49c39345f1873e 0xf8424d84570962 0x1ff47198529085e 0x11141cf85f1100e) (w 0x11b440788110ace 0x12d466145f1875a 0x159c21783df03d2 0x2c443fb8b970f02))) (q (q (w 0x1ffc39887a91006 0x62421386df0be2 0x258435183d3107e 0xe64343869d1332) (w 0x10044158a270d7e 0x6dc1d681a91a3a 0x95c12982451c46 0xf40b841e98472)) (q (w 0x126424d8caf0292 0x205c33b868d08ae 0x258c34e86a50422 0x10bc4ab81891bb2) (w 0x3104292846d095e 0x1e043bd877f0efa 0xeb400987870f06 0x109c4cb403d9c46))))) (q (q (q (q (w 0x1a740d4846d0ace 0xf41cc83d31056 0x94c12b81e9034e 0x8e412281b7075a) (w 0x109c36f41499c46 0x109c371417187a6 0xe641e981710292 0x6a40f481a7007a)) (q (w 0x91471181b7075a 0xf611c825704a6 0xf449a8aa90dcd 0x8e41298257064e) (w 0x526742892a807b 0x6dc0a485ed0589 0xd042e541498352 0x6a401e814903f6))) (q (q (w 0x12bc4f48cae8293 0x51420e82b082e3 0xd8c160842b0336 0x39120f4c1cd09ee) (w 0xb140cd81e9023a 0x20ac343846d0582 0x2cc38541e9875a 0xb142f681fb047e)) (q (w 0x8fc05987028473 0x5c416285ed03f6 0x1a1c0f485610472 0xeb40d481491056) (w 0x22720a4c03d036e 0x5c60b58d930522 0x7ec11f80b30e01 0x7340b885611086)))) (q (q (w 0xb1400987290a06 0x20ac34689930d5a 0x1fb40098cc70bd2 0x6a40a487f50efa) (w 0x52601e81b7075a 0x22720b8c55f15d9 0x8e668e81e982d6 0xb0414682a71086)) (q (w 0x5c427986910dbe 0x734257854b0efa 0x68c146823882e3 0x1ad434686df0582) (w 0x1df40e681710d6e 0x1fd4162854b0fda 0x6dc1d681490a96 0x293))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949415999091163636252678),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,516155),(13,130868802688602808906743815),(18,1094477526137757831),(21,856691383371008016592122011674),(25,6288084295701141292350960977764402),(26,27586958531725566733702461551460960173513735553030),(30,41875712504042078808148152644327702622),(38,7490224873471770607772),(40,56826155128963164183609483),(41,581900130816645208529855160458),(43,869294244556415123),(54,74961296891865898507026479),(64,117660227911766),(66,1139547609419415733),(76,616566985831122729758635704488),(80,134704335896755),(93,117659959279767),(95,13577366650333038239821),(101,136355683942519),(117,837756402579759239),(120,981886983952621703),(122,6936786505969716838540),(130,2028404386284037923462673126735878),(132,9187347844052834156712),(133,94018043199622),(134,98416089710726),(135,124804368777350),(137,14905419600110310195234),(138,92918531571846),(139,95117554827398),(140,99515601338502),(144,194621209362531),(152,6126015639875800311292665824362536),(157,75264635363083714307678375),(159,118209916428351),(160,1572959),(161,869298643206914205),(162,14564384972),(164,2810231495004430613694742379255061874096349278),(165,1819518574713471015),(170,118211594518678),(171,623997044361407791257462669479),(178,2170465435547780508135207559380998),(182,1135043456143368307),(185,2150183021712667094620374800023562),(187,109412288162616967747461162),(193,837765199746654367),(194,1053937981860438154),(195,1035934029516808294),(198,316949526648410569313740013594),(200,128452353101016640017219596),(203,7121240444704224657556),(206,842273747645841542),(212,76171477184658633355427934),(214,9335174031210683621558),(219,5111781310923742043900258867478622),(220,12550848575),(221,8633945524040772264110),(222,120408268595339),(224,106115422937269),(228,828762948495466646),(233,20771641895413477735140884063891873826),(244,8782738975628488048351741995253807),(249,23021416409797887839775358719599301358034753142840),(250,18943527388892315203066625550404968466),(252,1121523863517593781),(259,837769598330101906),(260,1089973376620331187),(261,1089971177462849682),(262,599232499111769452597506064552),(267,1121502422369714342),(277,4505254168279410255556399132841752717999538210),(282,465521978879489530049099808910),(284,589399967790383923731670281500076808822832),(292,950361788171845811),(294,927837190884548746),(296,1035945570160394329),(308,132504104452159),(309,7896075755594160406614),(313,11585104750433446281258),(314,11585104750433446281242),(315,11585104750433446215706),(316,11585104749883086422042),(320,302093943871829718097587798078),(345,76169411027718040785748122),(346,869298094457921712),(347,4237315833064344105112890494090111181385957410),(350,8892199938872943820846),(359,18482006788516210488493929972503486273765842265743151656722472),(362,131955691233486),(371,1135043461848514770),(373,981898531710427271),(376,1040450275608486038),(381,1035947225669755014),(386,87421711663243),(387,517250467903362317518515631788385938767906),(388,1135044011537080521),(390,106115154436265),(393,15200693639618360893488),(395,2028466291749516073564784185065478),(401,16980582617),(405,623997044472097268399620161736),(406,1058466323049865370),(410,8634062630277010899082),(411,15705137307),(418,1135039063399211201),(420,136353804845256),(422,139104932995265),(427,599232499111769452597506089134),(428,117661569876063),(429,968389382498336903),(430,1103487474507022492),(431,98967590600860),(434,108203214805083494590242854),(438,133606368133333),(450,623996742166850879347819503799),(452,1040449725516931207),(456,8080642281020750913695),(460,23021416409799551443590725019724396808876212076600),(468,623996742166850879349564563641),(470,138554170097787),(475,963886330949066886),(486,569517707998579937309006938246),(490,819742003734659211),(492,16711868624),(493,16443580632),(498,136903762043084),(504,1080990918189351112),(512,968376186882605119),(520,14698479773),(522,972895730502123655),(529,302092129818918422061672448022),(530,1558304301049831450),(531,133055404236957),(536,9335146982121907085480),(537,194621209395299),(538,136355885244595),(540,15705358563),(541,16242229475),(542,16242262243),(544,138550948782203),(551,1094495120471548105),(553,174244844882626021134427902359916717137934),(556,9150666030585996558510),(563,1040449725516800150),(567,136903426433181),(569,1053959968669909081),(570,12322934004626561294350),(572,8486484108109022879815),(580,74962293209714411527602344),(581,131957033476281),(583,1085473625686335657),(584,120409409675419),(593,9335174031210683580598),(596,71032767710572707816292511),(606,13429788193594314162220),(608,113260301246479),(610,1139516821147631786),(612,9335151511563211866284),(614,1117024663346200776),(630,16711803037),(638,14429921343),(644,9150454356454835200120),(649,1135043461780562040),(661,1139544861915488429),(668,32070221856261947028947588818875908152),(672,9150675058121249792105),(674,623997043402050974995499638963),(688,95663820357678),(701,2393579367619406385450883066748970),(736,15643415502336132104254),(740,14351864145614343323654),(741,1294399),(742,2068969203979630533421375311396870),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,977398780709625990),(749,87421577486478),(750,9187577558973267247304),(751,2810167),(752,3547451),(753,10671513742),(754,1121502422705299632),(755,8634098644228005576842),(756,15938563407515484930110),(757,3187043),(758,2810220604971686925577131365004658680789909598),(759,3367551376800435427685103380448792050972033058),(761,2596450522304591288276824347000894),(762,916112505662633731796509712434),(763,3350823),(764,14647165200672710262850),(765,8929061901822569136274),(766,7121294495048122302522),(767,1116998823077920948),(770,11179303436498420613182),(772,2596428235151315378489095767769102),(773,968374535870169230),(774,963869287847886934),(775,138554707230843),(776,1121515066820534441),(778,1094477526070542490),(781,3547447),(782,1089998668676251814),(783,264937908971150434294726705166),(786,108203214751035348977377327),(787,3350845),(788,86871217619078),(789,14942313105852063088706),(790,16617114724944771795730637837180223498),(791,1035908187906162790),(792,1089951383434608754),(793,15052993570294320398402),(794,1080944184179867760),(795,9150639029324163661929),(796,2596428235152164041324071425015822),(799,3481935),(800,3514703),(802,76171477315281164759933111),(803,1040450275608510665),(804,96217939001483),(806,3449175),(808,3514711),(810,316950432973840415855403941948),(811,3416411),(812,1035941174596788295),(814,3514715),(815,136903761993935),(816,1116972981198831736),(817,1058466323049701515),(818,7121276479000345411742),(821,309520677302469797786270810160),(822,302092432677621179267322363974),(823,174244844984067783341107646812980504838192),(824,1058452027854921882),(827,3383659),(828,1794248),(829,3948044634570608992298),(834,307042983687456028022492430370),(837,849285202085210827161607012432),(838,3481969),(839,1080990361251618863),(841,3383667),(842,14698610895),(843,3449203),(844,309520677302469797786337919024),(845,100949254004974105169363023),(847,8855306451275482374256),(848,1121530463943221474),(849,3449191),(852,12802463769505168965646),(853,14497161415),(855,2596457951153826598147146302079036),(856,14056995511997110665278),(860,2596450523211174918477958479331376),(861,316950433490457350055968620606),(862,124524082349806706056069180),(863,15495841549746455691326),(864,819742553758810166),(865,316947410474810426097557692478),(866,6789226074074862772362),(869,1094477526070509718),(886,837771247530205330),(902,7084373970457250087050),(903,11142315338119512449038),(905,819735405792378934),(907,837749804301860922),(909,136903694622889),(911,927821796849270862),(912,11585037196439035723823),(913,869297544769151130),(914,539769061058762446553242501160),(917,9003105606939157643476),(919,824256598411174023),(921,98968060395688),(923,316948317316762585062955171887),(924,2454431560583041301546289728946210),(925,1135006073687965820),(930,106115490046133),(933,1121523863249158325),(939,106114617548957),(944,126458199982199),(955,911200040391341654888709881903),(1001,136353804779601),(1029,1094495120471548102),(1030,105564794134577),(1031,1612353544764842051),(1032,1612353544764842019),(1033,1777873),(1035,3383655),(1036,2548015),(1037,2941231),(1038,12886163606),(1039,3449209),(1040,309519165923708230582187450382),(1041,16175030481),(1042,3383599),(1043,76473745663680668939780273),(1045,15237587132714521968702),(1046,139104060121269),(1047,2596450523211359444465491267534904),(1048,36574286196931022469922886),(1049,3481959),(1050,316947410622438425180156444710),(1051,69519986937908557633470598),(1052,9298212923638247186507),(1053,623996742166819333808791634089),(1054,91277699689437103546294314),(1055,4192883143160590263317100614335748457022562360),(1056,15790989454925808517182),(1057,8486371567602402451558),(1058,128657491705979),(1059,136354878636151),(1060,1121530462131069129),(1061,136353804632183),(1062,136354878374007),(1063,11437499272096421175334),(1064,91280762353413126405619726),(1065,1094477525801844870),(1067,14020088512500382261301),(1068,13577348635934796931113),(1069,118211527385238),(1070,16174973137),(1071,7932924197847889428614),(1072,21270183533376267413450666906380337200),(1074,837771247731761298),(1075,139104596893867),(1076,12885917786),(1077,103914385932346),(1078,16175005903),(1079,113811198828698),(1080,927837191421476998),(1081,981886983818403975),(1082,1769677),(1083,118210050646163),(1084,136905574121681),(1085,16175005897),(1086,1906744597028558015456429025345550),(1087,3449143),(1088,119861130018911),(1089,12215107647),(1090,3383643),(1091,138553096355963),(1092,3416379),(1093,981864992377716826),(1094,1134987379708313724),(1095,105562915291270),(1096,9298028310144627409052),(1097,106115422945461),(1098,12953518253),(1100,16980254927),(1101,16980312271),(1103,2072776),(1105,119861130412127),(1106,65893320073950822432620682),(1107,3481903),(1108,15680011712221449338894),(1109,916112505662629223798567223346),(1110,12885540910),(1111,14228791503),(1112,116562259869774),(1113,117661569892447),(1114,1094495120471548054),(1115,16711885004),(1116,16644751565),(1117,8043744287073070301279),(1118,129204831371383),(1119,3383639),(1121,8486326530506415587462),(1122,1117005969500332110),(1123,117660630564983),(1124,117659959279735),(1125,932332544376094859),(1126,316949526095008244352936173582),(1127,3547439),(1128,34458149440692921592774690),(1129,2810191),(1132,139101174358189),(1133,3416445),(1134,113810125045899),(1135,113812004135051),(1136,8523265060698026549423),(1137,14315123807345938333762),(1139,14497251528),(1141,1139547611231617208),(1142,1139516821147631770),(1143,842270997189091467),(1144,986391133402873998),(1145,864778549428609102),(1146,716150965162065966),(1147,16309305557),(1148,842269348257251467),(1149,105565331505215),(1150,864793943463911558),(1151,136905573990569),(1152,136352328237175),(1153,133055269830775),(1154,120410617782426),(1155,626472924366146514227314466984),(1156,5132051341127000919071551087108270),(1157,1139547611231699122),(1158,869298644146520118),(1159,3383631),(1161,8486430117690052501562),(1162,138549069357177),(1163,136352327803005),(1164,15532689992000989610022),(1165,9150454359204419666040),(1166,1139547611231748312),(1167,2941271),(1168,14430109900),(1169,132504104575133),(1170,8486484121853924925523),(1171,102816282927131),(1172,963870386486984850),(1174,8929260079443331440723),(1175,1135007723425087611),(1176,1089990969476702291),(1177,108203325499062034197168166),(1178,1116991675178483832),(1179,824241204979908742),(1180,1053929181941653603),(1181,1089999763288154211),(1182,8486326528306989752467),(1183,133056343752823),(1185,309521584070648513799190675530),(1186,136351858475181),(1187,8486484158686758821927),(1189,112132223480112218322124822),(1190,76171513983568989845381297),(1191,2596450523211359390422295739088952),(1192,139101174423733),(1193,1094498968359362743),(1194,102816753819802),(1196,130872086713497819736834095),(1197,292170473846255545673081602062),(1198,128657491845258),(1199,103916131229862),(1200,3416435),(1202,109411771653779054783848495),(1203,91277847263391892178780174),(1204,100615985512595),(1206,37783396492999086156939312),(1207,916113412504594915006008148018),(1208,2973999),(1209,9150639005139001606187),(1210,37783396492988639521259576),(1211,911162558931101606140653101104),(1212,113810125013127),(1213,108505446021268330797907990),(1214,1053962723153666195),(1215,930969599633477187580793126968),(1216,75264524470952838343073969),(1217,916112505662629218849355423799),(1218,94018915745931),(1219,8523224525001234464906),(1220,986406529451647123),(1221,1117027414004408500),(1222,9335169527061702738093),(1223,166077403523400067532851748251877536776230),(1224,13577380161131920351280),(1225,3481963),(1226,11585073225236054728730),(1228,3416427),(1229,511845829468812689047803776165025650507824),(1230,12322906976431257542726),(1232,1089970077414260850),(1233,102815008792726),(1234,968374537145409671),(1235,10671538203),(1236,73148055839996933675032777),(1237,98416962224275),(1238,316949526648410586357713846298),(1239,1711436585461702716),(1240,1040455772025438313),(1241,8486326528306385674374),(1242,968389382498779286),(1243,9298276039463032750258),(1244,136352327213111),(1245,1090000867967975594),(1246,14698578120),(1247,100616455315603),(1248,131954280636463),(1249,118210386387095),(1250,118211191816342),(1252,118211393167510),(1253,1094495120404332698),(1254,13577366650333239574576),(1255,118209782210714),(1256,1794240),(1257,13577366650333239566384),(1258,136352328261805),(1259,14161641672),(1260,936862535503896711),(1261,119860660625546),(1263,8929210537654111821963),(1264,102815746965555),(1265,1053968769527734371),(1266,136904768684149),(1267,136903694680169),(1268,12953518129),(1269,118761685950662),(1270,14161682639),(1271,38689980141204722456059966),(1272,954876934013632654),(1273,2028466290842674116885172300431366),(1274,12953493680),(1275,131954348826798),(1276,13356005721448725102666),(1277,91580484546663522352021526),(1278,136903627784342),(1279,1053937981860438171),(1280,869296994879168658),(1281,1859759),(1282,316949526648410569313739948058),(1283,138554371817644),(1284,16645005501),(1285,986391685037965471),(1286,2028466291749516060052333485178886),(1287,134702725243050),(1288,1035943925054292115),(1289,7121276479000144109688),(1290,131953543487662),(1291,1121523865061171369),(1292,1099011914909311159),(1293,15237587128865224638523),(1294,103669742742809814099181590),(1295,8966176068551893532811),(1296,139101174431901),(1297,8597218685024632193230),(1298,132504104657065),(1299,15348267597156779278398),(1300,1094477526137757862),(1301,828762947421692051),(1302,1139544311555645621),(1303,316949526648410568763380154394),(1304,2596450522303779392823708514402326),(1305,986403777786626187),(1306,2596450523211359345368705064648726),(1307,316949526759091048599605665842),(1309,118761685926023),(1310,12953452601),(1311,128106058088617),(1312,132504104698025),(1313,842274847292006575),(1314,977398780709626015),(1315,130870573684138420438614038),(1316,8486475169637500305608),(1317,118211594469465),(1318,9187577558973267239112),(1320,623996742240588306150480822446),(1321,8486331036855090659496),(1322,13208413754460270772294),(1323,869295345343209638),(1324,846779544618852499),(1325,8966135536155247419546),(1326,1121530463808970968),(1327,1121502422369616022),(1328,104576584825607804917334035),(1329,14497251535),(1330,10671472663),(1332,896342341883292443312474710090),(1333,9298276039463033012434),(1334,9187514494833246453960),(1335,102266258841655),(1336,8486470664938361307336),(1337,13577744987887720341608),(1338,344406966300796451057163960318324695769256),(1339,869297544366366874),(1340,73450877460088965743984778),(1341,1040450275608510671),(1342,76171477310752275358351477),(1344,2454451367623817491130021256298518),(1345,10671538315),(1346,139100301918376),(1347,8929206035155875651785),(1348,1121530462130938039),(1349,8633918497494601515146),(1350,1053958323832209555),(1351,138554170359931),(1352,1089990971021205705),(1354,130870573684138970530070550),(1356,133605831123122),(1357,1094478076094881962),(1358,10671472667),(1359,10670530575),(1360,138554707361915),(1362,9187573055923462799573),(1363,1022417731398590602),(1365,119861331779735),(1366,282281160218219458583758716934),(1367,8929264583050610270409),(1368,1053937981860438159),(1369,626471413208682846405227020459),(1370,13423198254),(1372,134156727500883),(1373,16711811276),(1374,124806650757288),(1375,623994322322715563010999812252),(1377,14020088512500852465771),(1378,1121529914053157077),(1380,12953452605),(1381,12952510513),(1382,12322888963682015502343),(1383,138553096478876),(1384,1117010367815032890),(1385,12953550905),(1386,2596457948433337590067419230625852),(1387,264950604278852041168223092815),(1388,1974499),(1389,12952477745),(1390,16617195862012337906097615151594356742),(1391,2028466291749552967052931537059858),(1392,14698364986),(1393,2535581007851665260734022372622370),(1394,1020120927506593305097686155344),(1395,1080970025790455976),(1396,108202698242195238399959087),(1397,12953518141),(1400,132504104689837),(1401,309520677302469803284835729470),(1402,136903694680181),(1403,1094478076094898330),(1404,103366642786331),(1405,3039579),(1406,118211594018951),(1408,114852675792889672658460779),(1409,139101174210609),(1410,8929206035155875692742),(1411,15385534884071659495450),(1412,12766097243748724097115),(1413,14942785992609566883906),(1414,930969599633477189230127407157),(1415,1139544311555596466),(1417,120409073901718),(1418,1139516821147566234),(1419,1040450275608019079),(1420,1089975025887764626),(1421,73146911988722182323912850),(1422,8929066404872709161106),(1423,968390481809039495),(1424,846779546028187787),(1425,1058449279075721355),(1426,106115221545129),(1427,13208413748962376736809),(1428,1121502422302629942),(1429,9335151511563211866289),(1430,8929264565456209174663),(1431,136905572950073),(1432,1040450275608289415),(1433,1135044011537268952),(1434,9298280542513911357656),(1435,9298280542513911234761),(1436,972895730300936330),(1437,574474002033400409435051335854),(1439,616564265785070719723181228206),(1440,8929070911221921120426),(1441,1094493471136735379),(1442,76171514204260216671445193),(1443,37783396502000237560561704),(1444,16711901401),(1446,1139547609621012695),(1447,16443654333),(1448,1121523865061089449),(1449,1121523315305275561),(1450,1062978719843696715),(1451,9298280542512233324728),(1452,977398780709626007),(1453,1121502422705234089),(1454,1121529913046393045),(1456,16980582608),(1457,626472622208523650349258932401),(1458,824252750724522122),(1460,73753441132041179422449815),(1461,1139540461050364085),(1462,1094493471136465043),(1463,851282596369686674),(1464,1117010367546597430),(1465,109412288162616966606446603),(1466,1089990971155439762),(1467,571993284664942015856612860038),(1468,896375582879170236882296061994),(1469,128106058154153),(1470,101167351849095),(1471,12618090910408166268950),(1472,8929066404873044705419),(1473,111225898316026437949849648),(1474,1139544312226742453),(1475,8965964399367460831366),(1476,1135041812513890484),(1477,76171514204269013099806900),(1478,2535600817311215543840439949131810),(1479,930969599633477189230731780152),(1480,103366643671194),(1481,972895730904776839),(1482,846779546028163211),(1483,7505115550093248009750285254524978),(1485,87421510344839),(1486,1058448728716075162),(1487,2535600816102142132265419658395682),(1488,1058448728715903115),(1489,1638557),(1490,102816485294234),(1491,819754099772031030),(1492,1139531114798727325),(1493,1099011914909573335),(1494,981904030141407378),(1495,14698619095),(1496,102815008792718),(1497,1035947225669755031),(1498,9298276032309361516649),(1499,9335133471323024957615),(1500,106115221594269),(1501,7121294492848293650486),(1502,1121529913046163637),(1503,972895727079514247),(1504,103366643761299),(1505,11142342361366476963854),(1507,916112505662633731795905372215),(1508,15975159617400802197518),(1509,120410952949907),(1510,9298023808193931870364),(1512,98416425255046),(1513,1094478076094898346),(1514,8966135548799832473746),(1516,8486470663288824971398),(1517,1094498968963571890),(1518,1094498968963571893),(1519,73450582456316567458594962),(1520,124826313759666119262265406),(1521,1040432681274695830),(1522,118208171458695),(1523,968391031765778567),(1524,113811735699591),(1525,73147133372170714242826386),(1526,886400735240481588170134577199),(1527,136902151209143),(1528,8855306453474639986860),(1529,2474721399035485505924750635253774),(1530,1040449725651321031),(1531,599232499111764944048062873734),(1532,111829918476951087208980562),(1533,111829918476942290041921591),(1534,422000317131996492349348220955794663063574),(1535,126035018231867612016033842),(1536,2596450522303779392819309930954790),(1538,1085473625619234989),(1539,128107534688406),(1540,1121529913650340019),(1541,599232500181721142918775160991),(1543,824246153117778006),(1544,133055269986450),(1545,73148092724470733335576715),(1546,117659959222411),(1547,6752224487990373728342),(1549,828762947891486858),(1550,11585118260682304167978),(1551,14497210525),(1552,14630510679),(1554,16980582607),(1555,1302623),(1556,14631485535),(1558,9335174031210079281335),(1559,869293696008708231),(1560,7121253958802984001682),(1561,136903225057464),(1562,6863008549519725232191),(1563,986391134678106271),(1564,118208171581587),(1565,96217938968711),(1567,1139516820946280621),(1568,837768498281513018),(1569,846779545692659851),(1571,16242073755),(1572,98967590600862),(1573,309519165923762284773838815246),(1574,9335169527061300125869),(1575,9335169527061367193780),(1576,213862662881379),(1577,105565197271208),(1578,9298276039463032791218),(1579,864787346394071183),(1580,815247750492995727),(1581,8929061902373466046630),(1582,134156727500975),(1583,1121502422503882910),(1584,1035945574924935239),(1585,102816753819818),(1586,76473708734137883092770989),(1587,76473487157030168680571050),(1588,119861130453138),(1589,1121502422503882887),(1590,5132051339312247045014261467537546),(1591,6899798441130074390662),(1592,7933045820878834753671),(1593,601703846640862854327546560650),(1594,118209782210702),(1595,532377693099126095157727977610),(1597,14564384925),(1599,9187455916698049331334),(1600,869298644414996538),(1601,968389380350853254),(1602,73450730012249808406995078),(1603,1080992568060108912),(1604,986391685037899935),(1605,103366643671179),(1606,1135026967362044060),(1607,8486321992267675230262),(1608,6936818046562083356826),(1609,8966104026349072146571),(1610,1139547611231781052),(1611,279805581965369832403850616854),(1612,103679242291070677543619716815355944068726618466148129094855163951),(1613,136904835604649),(1615,136902151110825),(1616,106115422920874),(1618,40378910957826702979563899394997059610),(1620,729169),(1621,7969961829223346978962),(1622,13423067259),(1623,13577348635934797389872),(1624,134705611301043),(1625,517496719707092479053071368240),(1626,1139516821147680944),(1627,133055537987707),(1628,16712081609),(1629,9335174003719671251113),(1630,9150688559029829476539),(1631,111829881506892948957519927),(1632,4908912642396202648349303235002568),(1633,13355929156955920621615),(1634,2089320948200596116642836349575182),(1635,15643401989337891192891),(1636,1121524415823773900),(1637,138550948642939),(1638,8523238036351483216022),(1639,128106997809320),(1641,4612231017210527072316),(1643,1121523865061171383),(1644,7932942225441410891910),(1645,9187532497135450030186),(1647,1121514518809747640),(1648,6936818041062713122950),(1649,8892199938323725557814),(1650,7822360836893427728552),(1651,136902151168176),(1652,9298194954321929101383),(1654,5111761487559958194503351561216014),(1655,106115557032094),(1656,100615985537171),(1657,87421711728787),(1658,109412398910643651826434090),(1659,9187568552321285021865),(1661,75264635363083714307678358),(1664,15503442026),(1665,9298280542513306992820),(1666,9298280542513239957673),(1667,9187577554575019221164),(1668,11437499272096421175318),(1669,1121521114201645228),(1670,76471457997162163756810379),(1671,1094495120404078731),(1672,1053941280395296874),(1673,98967590625448),(1674,76171292807289889076207766),(1675,927840490828922958),(1676,8486430115490425069607),(1677,11179258390605535658022),(1678,102266259095598),(1679,21270122678716490975544212208866418702),(1680,1139547611231748280),(1681,13872528070710125060152),(1682,102266795712559),(1683,136905372475561),(1684,1139547611097563312),(1685,139104932995305),(1686,139104395731117),(1687,1089984367172116495),(1688,128655343706227),(1689,133056343490679),(1690,8633913996085943459883),(1691,113260301639771),(1692,1035926881885814886),(1693,1117021357562339383),(1694,139101174431902),(1695,9150620988537844391975),(1696,1094495120403939478),(1697,1094495120404390089),(1698,8966176069101918019757),(1699,1135043461982658745),(1700,767558489956276409755230191635),(1701,16711884957),(1702,1121523315305357481),(1703,133055269232695),(1704,827014676888993628745944915982),(1705,8634112112688173015079),(1706,747786514375139103323181146126),(1707,109412398870107956040917039),(1708,8965986917367544127627),(1709,113261912113215),(1710,1099011913835569335),(1711,972895731106341011),(1712,124806113878154),(1713,73148092724462484246880395),(1714,247607957310063223079140941863),(1715,123617129618052973334986786),(1716,7896048723000072126550),(1717,62266321312731439733334087),(1718,15680281961188467425322),(1719,599233709255209296722970951818),(1720,1121530463808970936),(1721,1135007169910759478),(1722,64684246752442847222448271),(1723,8966135553199758000274),(1724,7896075762190894997590),(1725,1135041808822624435),(1727,1121529912375124149),(1728,41875712504023942633178390457624281144),(1729,126456051982423),(1730,963876435814318166),(1731,113643491687329515422146616),(1732,136902151209141),(1733,16711811229),(1734,76473745663672971553325268),(1735,133056612221051),(1736,9335169524304802873450),(1737,34714767716475112885402438281566097306805923577890),(1738,828762946549137542),(1739,93696215663658443332698134),(1740,76171477072064794515128476),(1741,113262582947855),(1742,8043492070650799079567),(1743,70730203804397572876427326),(1744,119859250970747),(1745,8929264565456276480169),(1746,13872528070710259392600),(1747,136351656935543),(1748,1121528813870317752),(1749,73450287285873046319087750),(1750,138554707419259),(1751,1135039059975954544),(1752,61147023406922231373257586619848196130),(1753,38689869402176441069002778),(1754,108203214751035350118424614),(1755,108202661326189092844003375),(1756,1135039062123438192),(1757,8855491110951476633678),(1758,136354878177399),(1759,1080962878159519856),(1761,9003105606937009922230),(1762,122407096840672632358789126),(1763,1121529913448792245),(1764,9187573050425635963059),(1765,98967926169768),(1766,126456051982451),(1767,886400735683243987683269599279),(1768,8633913994994351669371),(1769,69521167673662056447795350),(1770,73450582451812417672675496),(1771,1053955574985613390),(1773,1139535513248047272),(1774,1117012566570098778),(1775,128655343992955),(1776,9335169500120178032760),(1777,9335151511563211907253),(1778,1117021365079072888),(1779,131951998935087),(1780,8966099522201434030248),(1781,1094498966950027442),(1782,76473745663672969002844328),(1783,9298276039461959049394),(1785,1135043457754038391),(1787,1080966169043017775),(1788,1080977165501472815),(1789,133051511169083),(1790,138554706968699),(1791,1116994974384054330),(1792,1035947769452257382),(1794,869295894427844765),(1795,133055538217083),(1796,1117024661198004336),(1797,74960522092586008640290936),(1798,981883686357368922),(1799,8855473044873370263623),(1800,9334921798841533825192),(1801,76471679376111494900318376),(1806,981897974504611855),(1807,747788327321254770932340613158),(1808,9298240005716868702286),(1809,136355684073591),(1811,8929075414271926919334),(1812,7707939643711617773674651370242108),(1814,8965959893569615552647),(1816,1090003066655006832),(1817,9298212957725321977899),(1818,1089997567486255182),(1819,981897980947685454),(1820,21270122686147456458421375718314721336),(1821,119310837670039),(1824,227329891225873040143076892950292305674287),(1829,73148055835457595490033799),(1830,2596457951153826611661244591751230),(1831,5111781311830473302099378235170990),(1833,8043618171440365453447),(1835,114856808282398597606752316),(1836,113810125070475),(1837,896339318646771018263444283439),(1838,8966104026349407748235),(1839,73450803871286449283686566),(1840,8043618171440365453455),(1841,623995229164649726269585440902),(1842,73148720008353628869181578),(1846,8523364136590689689734),(1851,9335133471322756522158),(1854,15906685155),(1855,1053939631262097546),(1856,132507057529020),(1858,118209849516191),(1859,42041764586507857577563718332718506130),(1860,8855491099951259574315),(1861,599235523086565989850484760750),(1862,2474738730197105543031256487706646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec11f80b30e09 0x5c63f7854b0bda 0x5c468e8aeb03d1 0x4c2f487f7039a) (w 0xeb43f7854b0f02 0x6dc0d48149058a 0x32a427b4149807a 0x20ac343846d1c72)) (q (w 0xf7c08882ce82e3 0x1fb464c8d9307c2 0x1ca43f087f50efa 0x1a1c356899902e2) (w 0x17a44158a27119e 0x89c2f68d1d0802 0x140c0db83ad0352 0x7341298245007a))) (q (q (w 0x298413c41118292 0x148c5d587d51b8a 0x174c2ce87a50e52 0x127409080370cce) (w 0x1a1c44286771986 0x6bc00a85ef10b2 0x140c46785e10e1e 0x5ac3f087a50e52)) (q (w 0x5614884af10ae 0x5433f86911b25 0x26bc39485030522 0x19a200ac54b0b7a) (w 0x216409081310bee 0x233c33b868d1986 0x5435b86ad0d6a 0x210c2578d1d02d6)))) (q (q (q (w 0x152c3fa877d0fda 0x89c0e681110b7a 0x6dc1d684390352 0x524129803d0a06) (w 0x4465b483ca802b 0x310400a8c810585 0x6dc0a4825704a6 0x38e46548af28263)) (q (w 0x6dc1d681310026 0x4c62368149048a 0x344416182ab0dc1 0x52412b82530262) (w 0xe340884131802a 0xb0c43a82ab0842 0xf4c2b385231756 0x4c4158e390d3a))) (q (q (w 0x11b409887870e76 0x6dc1d684390352 0x95c1298245007a 0x34e201ec0150292) (w 0x44636f82c30556 0x52412b8253007a 0x152c088403d802a 0x95c1298015007a)) (q (w 0x31d438240158292 0x76468e870f00b2 0x1b8c15582c3039a 0x152c00985e9119e) (w 0x1fdc3f787811b7e 0x5241298257002a 0x560db83ad0352 0x142414681cd0471))))) (q (q (q (q (w 0x4c2f482c1058a 0x1134600403d8f0a 0x13cc68e89731aae 0xaac16181cd03b2) (w 0xf41298257126a 0x331c34689930dce 0x12bc3c28013075a 0xf640488010ff6)) (q (w 0x13cc68e84491aad 0x44625781cd1426 0x19fc34889771aad 0xa340e68d1d03d2) (w 0x1e1416082c50a12 0x4c64048801095e 0x52602c8c750e11 0x20944cc86870221))) (q (q (w 0x34740a4870f0c02 0xaac16181cd1426 0x4c41298257126a 0x1e143fd803d0dce) (w 0x5440488010fe6 0x560db81a9075a 0xac201ec37b0855 0x446160889513ee)) (q (w 0x4c600a81b709b6 0x159c27b81d309e1 0x5c6236880f1022 0x10ac1b183e10dbe) (w 0x1a74122839907a6 0x20cc34680131056 0x4c46fe86d1198e 0x34720d1ce23036e)))) (q (q (q (w 0x540d181d389b6 0x68e37486e3036e 0x1a8c215836302e1 0xf4c1f086870d3a) (w 0x152c71c882b0d7e 0x102411b815482e3 0x5c4443838f1bde 0x1b7a0f4c2450efa)) (q (w 0x2b3a11cc58702e2 0x2922167c3e7089e 0xc9e1c78409028a 0x1004122823903d1) (w 0x136c68e81a90262 0x1b8c0db80150346 0x76415f41318dd2 0x136c1ab41a38556))) (q (q (w 0x4c416082c5054e 0x5c211cc1b7002a 0x31043ab8d1d0802 0x109a1a0c2450efa) (w 0xd0400981f307a6 0x6dc0988dfd1c46 0x95c12982450352 0xa9c1ab41f38472)) (q (w 0xb04162869f0473 0x302c3824341836e 0x94c12b8dbf0eae 0x4c40d481f30682) (w 0x76c39d41f3836e 0xb1415582a706ae 0x29cc16143418582 0x20fc1e982ab0856)))))) (q (q (q (q (q (w 0x91412982570ad6 0x286c343869d0682 0x1fd45da8787100e 0x6dc71181f31006) (w 0x31ec21541f38262 0x13dc1ccc3630683 0x152c2368cc70d1a 0x1bcc38082c5039a)) (q (w 0x109e74287051d0a 0x27120b8c58702e1 0x3f44388023083a 0x5c438084498166) (w 0x91468e84d903d2 0x5c60d484db0802 0x20ac34384490eed 0x1fbc3c0854b0b0e))) (q (q (w 0x4c4213840102e2 0x136c68e81a909b2 0x5c60db801503e6 0x13640b884490e15) (w 0x540d4813109b6 0xb120b8c6e70263 0x6de28482c10472 0x3be07c8a8301dd)) (q (w 0x13640b884490e11 0x6a400a813109b6 0x379c33586f8802b 0x13f42b041318e06) (w 0x7a60ea882082e3 0x398a0f9c2571b45 0x2b44db8abd1ab2 0x20ec0dd8e4f016a)))) (q (q (q (w 0x135c10084df1a2a 0x1be41b58cec8377 0x8e626087031bce 0xf0c01ec8750079) (w 0x56c666846905da 0xb140cd8ae7026e 0x135c21e84dd0582 0x5474581a9002a)) (q (w 0x31c45ba8b168803 0x3e407e80e516ee 0x4c2213c0b310ee 0x1c1438587070a92) (w 0x10040b884fd0263 0x5426b84dd084e 0x2cb473644018352 0x113626e81308893))) (q (q (w 0x1122227cac91409 0x1b1c0d480150802 0x12d60cd8abe8803 0x1140028c7315f9) (w 0x11946a3851e8a13 0x26fc5a1820307a2 0x11428489370726 0x119605980f901fa)) (q (w 0x10040dd81110d8e 0x5426f80150352 0x109c2e581308223 0xa6426b82c102e2) (w 0x540d481bb09ba 0x33c49b41318222 0x2cb40598cf101f2 0x10060ea8d1e82e3))))) (q (q (q (q (w 0x4440b885cb0899 0x540988d1d0352 0x31220b8c01509ae 0x34420a1c1430e8a) (w 0x7344d08c411c82 0xb0416282a71c4e 0x122c72f8242889b 0x2c5c09e82f50917)) (q (w 0x33c07e893715fa 0x2cc7428cf101f2 0x137411c87048a13 0x8e668e850909ae) (w 0x522afc64705ad 0x4c40b881a90472 0x44600a84df0222 0x4c626e84270e11))) (q (q (w 0x5409884490e11 0x1efa098c1110352 0x5260a481e909ba 0x5c6742850908c9) (w 0x6ec3fd81490f09 0x6a43aa813109ae 0x4444008809002a 0x2efa00ac01509be)) (q (w 0x3846c0893707a6 0x3f4122825309fa 0x2cc742887701f2 0x294c14a87328223) (w 0xdf452441318582 0x10bc2f9886d10f6 0x268453e8d3907a6 0x9141298d811a22)))) (q (q (q (w 0x44413481310293 0x36b42678a2515e2 0x44671180150352 0x1b1a098c2531771) (w 0x8e60d481111816 0x6a46d681490899 0x544918a251c46 0x34746058269099e)) (q (w 0x5411c81a90222 0x246c3a289348223 0x6da0a4ca2515e2 0x52437389231c16) (w 0x134400a8111144a 0xea47304111802a 0x3a1407c80fd127a 0xe1451286c70166))) (q (q (w 0x5260d48111002a 0x256406281cd089d 0x17a40b580b301f2 0x152c0a181b78026) (w 0x310449a8d111a72 0x28940a489230262 0x133c1c28d1d075a 0x134400a81a90222)) (q (w 0x5600a84d5002a 0x704160825714e9 0x44600a829b0586 0xa1c02584d918d9) (w 0x4441008bd31212 0x384a088c0150536 0xa6c247898d12a2 0xa6c088848f0862))))))) (q (q (q (q (q (q (w 0x7045b14111802a 0x44426d829b0586 0x295c7094143802a 0x10e458781c502ea) (w 0x50c26d820117a6 0x5414d811109aa 0x130442887028223 0xd5c15d8b628287)) (q (w 0x526088801512a2 0x302c16282ad0cc9 0x540a482c312a2 0x5260888d1d00da) (w 0x11b4343869d1335 0x34e449a89a11436 0x91412b8c411b7e 0xb0c4a882c1039a))) (q (q (w 0x5246268e230222 0xd5c16241a9802a 0x6a41548c0b0cca 0x1b400a8149189a) (w 0x227a0a4c1111a3a 0x6a628d82371392 0x34f20e0c93d1d0d 0x347403680151d0a)) (q (w 0x107c36341c58222 0x71412b81c10473 0x44468e806d0292 0xaa415a4149802a) (w 0x7166fd86f28383 0x254446c830d1509 0x31220a4c0150292 0x310449a854b036e)))) (q (q (q (w 0x34b46e88d391a22 0x1b42678a2512a2 0x52408880151a3a 0x1c3a088c14909aa) (w 0x95c218414980c6 0xa6c16182c116c6 0x112403641b792a2 0x6dc11c81111a3a)) (q (w 0x9a600a811109ae 0x3a1c1c98467137d 0x347403686c70166 0x9a408884d7036e) (w 0x137c00a841f002a 0x1b608884d10222 0xc12134c13f1d09 0x296c4db42b598b2))) (q (q (w 0xd5e1008a1f0872 0xe1610088370d95 0xea639687a715c5 0x109e08786451b29) (w 0x112614482a31a19 0x3432226c58f0f1d 0x2e42224c44902f2 0x7fc085444f81a2)) (q (w 0x31ba233c289050e 0x464132448f81ba 0x1e6227ecd95022a 0x1e3a284c7950b12) (w 0x1e2a2f6c7710b26 0xae3ca878f0056 0x17be3c085930fb1 0x17c606e80e10cc1))))) (q (q (q (q (w 0x22aa2f9c2df0f79 0x17cc3f845f78706 0x14822f9cb7f077a 0x304a101c2031422) (w 0x119c02786458012 0x2e5423346479912 0x241988c1288cf 0xd5e1ab84268663)) (q (w 0x244a213cc610f15 0x1482332cce90b0e 0x1f02333c093012a 0x1374459467f8b0e) (w 0x2fa420680ea8d3f 0x1a9661388b281d7 0x22dc34a40eb81d6 0x22cc35bc4090d6b))) (q (q (w 0x3ae07580e50e4f 0x2d41f483ff0795 0x22ec4bc40eb81d6 0x1d5645188810006) (w 0x3f4078477781d6 0x1f143658c468f8b 0xf2c1e780290046 0x3ac3bb80b507d2)) (q (w 0x3ac05780f881d7 0xc9619288b68eef 0x22ca393c7770e4d 0xbbc4de46b58d6a) (w 0xfa41e583cf0716 0x305a393c727016a 0xc44088a300e2 0x1dde3938c2101d6)))) (q (q (q (w 0x305c3e3cd370df9 0xfa41e782f30046 0x1c9c6108777016a 0xd62075c00301d6) (w 0x25e405780f901a6 0x34e20686c7015e 0x16dc1d883b30cd9 0xe2c58f435982da)) (q (w 0xec60a28a3b079e 0x1bbc3858de710c1 0x16ec2d887050e06 0x2d420483b08767) (w 0xec63aa80d381a6 0x28ec1e7838d163d 0x6a41d945b7828a 0x90c1208435048a))) (q (q (w 0x1c0407587090872 0xbcc1e783d306b6 0x2762075c3b1016a 0x34c00180eb13b6) (w 0xec405a85b706e2 0x141ad839b09c2 0x2d406987c717ce 0x2d44bc40eb8762)) (q (w 0x1f1430541a98762 0x138c09c806f0d96 0xec405a80d30352 0x1472541a981d6) (w 0x34c0d480fd05e7 0x3ae07583b1016a 0x13640d4cc270f8d 0x6a2075c0eb01a6)))))) (q (q (q (q (q (w 0x3ae07580d309a6 0x13743e3848b130d 0xbd409e80b50006 0x34c59883e30736) (w 0xec40758389000a 0x1b1a069c0eb09a2 0x38c46540eb881a 0xe2661380ea86b7)) (q (w 0x226a1d8c17d0515 0x122e20d8435828a 0xe2461480b30f8e 0xf8c5558a6a8b6f) (w 0x13643e3466d87d2 0x19b421547278872 0x1f1c47b88af0b6e 0x1c9c1c48c290166))) (q (q (w 0x16de1c48c290166 0x22423aac5351499 0x50420e83b3048a 0xe1446181fb113e) (w 0xf4c1f4870909c2 0x1c044e4838d05ae 0x34c1c48c290b6e 0xecc1c688e68767)) (q (w 0xe2461485b71392 0xf8c44f85468767 0x14641e581fb07d2 0x272426c83b30a42) (w 0x7ee1c48c290b6e 0xdc4457838d1369 0xe2439381fa8767 0x6a61c481a9184e)))) (q (q (q (w 0x1c0438389430e09 0xc54205870b03f7 0x1c240468091080a 0x10241e988b70172) (w 0x1a5445943899102 0x6a438183891102 0x11b41ac438981a6 0x1bec383893b03f6)) (q (w 0xc5438586b50e12 0x284404984050816 0x6a420480d31186 0x1c0c38287011102) (w 0x18a41c488b309c2 0x7ee45984d901a6 0x34c27080b917ed 0x22cc19786450012))) (q (q (w 0x7ee0d4888103f6 0x159416c837d1495 0x1a4c40f8a5517f2 0x16c435686b3102e) (w 0x2b0c236842f0b76 0xe261c58a4886b3 0x2a1a1acc52506b1 0x1f1c44f85b787ce)) (q (w 0x18a60d481fb01d6 0x1c2431483590e15 0x1c1c382870103f6 0xcaa314c7030352) (w 0x18a41f48a4d113e 0x3ac0fd87c70b6e 0x3ac3e384d90352 0x7ee184837a8353))))) (q (q (q (q (w 0x134c0d4cc270351 0x2482349c6a50c53 0x1f1c34986a58812 0xe22359cc270c52) (w 0x18a43e3885d028a 0x1acc1bb83790d26 0x2cc4e243898352 0xde41bb82f90712)) (q (w 0x6a431486930d66 0xdde34f81a981a6 0xdda1bcc4dd0351 0xe263528377984e) (w 0x336410080e111dd 0x24dc63b89be8c53 0x3e407e8c47008a 0xe243e380b301a6))) (q (q (w 0x5c2349c37706f2 0x11444f893710ee 0x3e407e83e907ce 0x2cc06986930856) (w 0xddc1bc83890f8e 0x34e0d484d10352 0x34c1ba88230f8d 0x7544b68d0086ef)) (q (w 0x137c38387090dde 0x1c2c16b8d430612 0x1c142058409080e 0xd8c0d488b30f8e) (w 0x309c1bc837701a6 0x91468440d38de2 0x134c3e341a9813e 0xde605186fa86ef)))) (q (q (q (w 0xdda1acc3590e01 0x13741ac437781d6 0x1c2438183770e0a 0x16dc44f870b0e0e) (w 0xd6607588810f8e 0xd621c4c24f01a5 0xd6607587c709b2 0x502174c2e9113d)) (q (w 0x10ac1e9824f0a72 0x1c1406985bb0b62 0x122c38541418e12 0xddc26e87010282) (w 0x3ac38188810f8e 0x1a441c48a948283 0x11b428f84f103ca 0x29ec25787010872))) (q (q (w 0xe341d5809f0e16 0x22bc1d9889b0e0a 0x5041b1842906ea 0x16ec2df85b10e06) (w 0xd6438480d30f8e 0x1f1c26c80eb1102 0xcac2ee40d381d6 0x22041ec80d28283)) (q (w 0x29ec2ee432b81d6 0x22bc1acc3a30756 0xfa4195837506e6 0x3ac44087c701a6) (w 0x7a603181e881a7 0x1cb2195c0e51721 0xa2a1bbcb9f135e 0x1ac33043898722)))))))) (q (q (q (q (q (q (q (w 0xece0558b6c8723 0x202a069cc2701a5 0xe34536451f97ea 0x18d21c6c3e9154a) (w 0xd6229cc0dd01c2 0x2f407e435987d2 0xc0c1e345b18bc6 0x16ee20686e28b6f)) (q (w 0x16fe1628d990585 0x25e2349c3a31491 0x153c3b3469f8162 0x1ace2e186e68d4b) (w 0x200a35ac9b90eb5 0x1f7a377c5c70b86 0x1c9e3fe87c1084a 0xf3a3bbce570fad))) (q (q (w 0x20023e2c023003e 0x10aa3e3c5c30b8a 0x205620c880f90ba 0x1bf437c89ef0e05) (w 0x1d6c2ac8792903f 0xf3c3e282f89043 0x3622305c0b30c16 0x2b2c4d74825854e)) (q (w 0x11962328e849053 0xf9c41bcba30da5 0x20fe5d186c69077 0x369c367824f129d) (w 0x26ba421c0d30dce 0x1ab424e842504de 0x210441589930cba 0x12bc2e28013198e)))) (q (q (q (w 0x1a943fd426f81a6 0x2146069806d0d4b 0x2f42414c8291399 0x1a4c21048558162) (w 0x1a4e567887509a2 0x1a4a1c6c38d1919 0x156440f4693902a 0x6d242bc7010de2)) (q (w 0x34c09685590c0a 0x1404783cc8c0b 0x21662408b50879b 0x2a242bc83cd10c9) (w 0xf361d183ab0a3a 0x1e54137c31b04dd 0x9bc37048618f2e 0x21843c548638dc6))) (q (q (w 0x99c443869310c3 0x225e0698ad49103 0x220413381711201 0xbe244ec6f50d26) (w 0xf3c567860b1ca6 0x33c27e48a18166 0x228407e80f90f8a 0x21346de87c58166)) (q (w 0x23dc535839310c2 0x99c443889d0872 0xfda430c78f0d26 0x158c518837d04da) (w 0xc0c579809f078e 0x1aec215836310b6 0x38a436b875f1746 0x36ec3dd87b90f7e))))) (q (q (q (q (w 0x289c46d865700da 0x4c13388870f8e 0x9c45e1456381a6 0xc145188d1d00b2) (w 0x3c062824f0c92 0xfdc3fb87fb0ece 0x2c41e3837d13de 0xdec42d8303013e)) (q (w 0x99c1d988750856 0x195c2f488cf00da 0x34c00987c7144e 0xf1c1be881e913b) (w 0x1074215837b0606 0x4c2b18863113a 0x1a4c3e38267110e 0x734161456390c2))) (q (q (w 0x196c146868d139a 0xdf41b183f50caa 0x106420e855f0856 0x12bc462831b1b4e) (w 0x158c428884d1c12 0x1f1c133888700da 0x158e06988610d26 0x1c945a3831913f1)) (q (w 0x2bcc34c81d708da 0xbf43bb83630522 0x236c298852f0856 0x289c7268ba31332) (w 0x4c0368ddd0db6 0x1f5c3ee87d90f8e 0x21842b187b301a6 0xc663498267110e)))) (q (q (q (w 0x2b8a2b1c6930f2d 0x1e943948ba305fa 0x1c966288b268cab 0x2e8c17e8b8d11c6) (w 0x1c643c4875b0f26 0x110c25c852f09ae 0x123428185a30b42 0x1afc3518a2711b6)) (q (w 0x175a430c0d30026 0xe7c31988e30e4a 0x2fc35a8e390ace 0xbf426b879308da) (w 0x1c643c4875b1746 0x218414782910f22 0xc643c5848d0a06 0x1a8c415869d0d0e))) (q (q (w 0x221c34987c70d7e 0x1b4c2b1801304ce 0x5c43e240bf81a6 0x1a4c13383b3017e) (w 0x1e4a05fc79b0dea 0x2fc2a5817189ae 0x323205fc79b0632 0x2b3c26b8a490746)) (q (w 0xf7c417428f8632 0x31c4f9852f049e 0x2b341be83f707ea 0xb5c17e8303078e) (w 0x1cc43f287ef0ed2 0x289c32b83630f76 0x34c00988410c82 0x44c2368810873f)))))) (q (q (q (q (q (w 0x14bc0a3862b0caa 0xcf422184bb0a62 0x168c2d08abd0592 0xdf414682ab07ea) (w 0x27dc1e389b70bfe 0x136c5d182fd0606 0x1f1c03683b31402 0x81a221c0d30856)) (q (w 0x2c3408945638726 0x27cc25d81d70a5e 0x2b3427884f70ba6 0x1bc406480c708da) (w 0x1c0437c86f70dd6 0xdf41fb83f50dfe 0x2e8c17e8303078e 0x1a74351839f0886))) (q (q (w 0x195c46d86410d0e 0x289c420882b0d7e 0x1074215836309ae 0x221c009828f0832) (w 0x2fc036831904ce 0xe7e06986930f8e 0x136c68e81d51199 0x1c2406280fb00b2)) (q (w 0xc0c1e3837d07ee 0x20043f9876d0856 0xa3c1cf86571746 0x1b426b884d144e) (w 0x1f1c13388870026 0x34c05f83190d26 0x34740968e1e817f 0x1f54133801309b6)))) (q (q (q (w 0x1b43b1828f81a6 0x1a4c2f488cf09ae 0x34c13388870026 0x1a4c3e383190f1e) (w 0x135c3ea854b017e 0x2fe18c80bf0fba 0x106420e8cc90ae9 0xe7e26b88808633)) (q (w 0x110e52688491b15 0x1d6c1fb826d1461 0xf1c04f80b306fa 0xc0c42d85a1048a) (w 0x110c21585231866 0x4c51388db0cae 0x1b4c5d186f501a6 0x3d2136c267110e))) (q (q (w 0xe7c13646558a6e 0x20da136c693017e 0x144459f439f959e 0x2e8c2af847b05da) (w 0x1c9620c841d0632 0xe7e05f84df073e 0x22841e786ab1745 0x15643af47c58166)) (q (w 0x15643b348118f6e 0x1f1441048498fda 0xe7c13682670766 0xe7e04786ec84db) (w 0x1bb61e58cdf0a42 0x60a136c26d0de9 0x136c32a8821832a 0x21862e287968cab))))) (q (q (q (q (w 0x15d2136c69304da 0x22061d588f708ba 0xbb461985111675 0xb5c2af831908f6) (w 0x220626f88810842 0xf3656783cd1919 0x12ac03a80430ca9 0xc6c07d884909b6)) (q (w 0xfd440880c5062a 0x4c442882b07ee 0x34c288837d04ce 0x336c2578dbe8087) (w 0x195612f84e30eae 0x45c0cbc0cf032d 0xb0c32a84db19ca 0x1ab42d0859d051a))) (q (q (w 0xf1c058809d0086 0xc0c42d852304be 0x20945d184431866 0x22043e283cd0832) (w 0x221c43a842b068a 0x9b41d9869304ce 0x19563638043817e 0x212605f84df0e4a)) (q (w 0x22062ba845f0a31 0x146428d825d0ac5 0x215a2b1ca890af2 0x30cc376825906fa) (w 0x10e43638ba30856 0x2fc13682670026 0x362a42bc8490086 0x29342ba8acf0616)))) (q (q (q (w 0x14c15580f4913b 0x2dc00180f118d6 0x9641e383930a22 0x10ac619830310b6) (w 0x227429b86551746 0x9b4349826710ae 0x10e4248043017e 0x14e12f8611193d)) (q (w 0x1b8c078c4df0e49 0x1a4c02185c5017e 0xf3613383cc8c23 0x2c416181970c69) (w 0xe4c04e87050556 0x216c12f83c71b7e 0x2e8c2158c330606 0x22741d58537079a))) (q (q (w 0x9b402185c50c22 0xf1a021c0bf0d26 0xe8c04ec3ab1102 0x9b6021878e832f) (w 0x2fc02180f10db5 0x8c409681d2879b 0x17a4726861b0fae 0x27c12287630ab2)) (q (w 0xc2c42d8c3319ae 0x148c36d8ba30856 0x4c1e687d5113a 0x1f642e28267110e) (w 0x2fc13686930086 0x135c3fe404381a6 0x2cea05fcdf313de 0x1e720e9c57d09be))))))) (q (q (q (q (q (q (w 0x1b405f426d8086 0x20241be85c701a6 0x106420e80f10abe 0x200c3ef80130dd2) (w 0x9b402187c10d26 0xf36377880881e3 0x75428888cd0886 0x138c02c80490956)) (q (w 0x192418280471a3a 0xd143b7888d019e 0x200c44387c50162 0xf1c1c9885b0fea) (w 0x34c5d1842b0606 0x1a4c13386e90e16 0x10e078826d0086 0x369c43140f19076))) (q (q (w 0x99c363846509a2 0x221c26b86d70db6 0x9b6133804307d2 0x347437084b71cb5) (w 0x14bc26a84cf0e72 0x11b42b486e30a62 0x210c4cc869d049e 0x1b7c36486d50d9e)) (q (w 0x2134513882b0dce 0x34c133801300da 0x51413683390d66 0x221c1f480f118f6) (w 0x3c602183d304ce 0x2bf2136c1db193d 0x231438f8a27160e 0xdf457e434581a6)))) (q (q (q (w 0x34c21283f7001e 0x1846257896488cb 0xb0232ac0631199 0xc6c4fc46938432) (w 0x38e4127876e8e4b 0x10c63d86e88e73 0xdf44f7404381e2 0x1fd421c854b14d6)) (q (w 0x1b82078c7fd1012 0x148241dc01313de 0x210e1e58bd5011e 0x1b4a20ac0b50829) (w 0x215e0218849883e 0x15d444f830b16c1 0x227c02148638a66 0x19ea450c87b1103))) (q (q (w 0x20ec428867b82d6 0x377470e84009077 0x1b5c41d87d70fb2 0x34c13388450026) (w 0x1efc2e387ba8803 0x1fec2e387f69077 0x1f742e387d89147 0x100441d88a30cf6)) (q (w 0x146c62e842d1a3a 0x2cc1e3820706fa 0xecc21580ef0606 0x1b1c0698de304ce) (w 0x215c02188a11102 0x16ac1578e80840f 0x81c0218857055e 0xabc59582c28803))))) (q (q (q (q (w 0x10c42b8401040e 0x3bc05985fe840f 0x282442b82670766 0x3be02182070a76) (w 0x81e38485c70e09 0x10c20f80ef0d8d 0x1b8c0ea86b881df 0x4c2c986df0dce)) (q (w 0x4b468d440181a6 0x1d8c3ea828f08da 0xa3e42687dd0fb2 0x19ee37185c70dcd) (w 0x146c216828f0802 0xd8c4fb85ff0b4e 0x136c68e842b1402 0x3bc26783b309ae))) (q (q (w 0x34c133804310ae 0xabc22c428f8d8e 0x215c26d828f099e 0x81a147c0ef0086) (w 0x1b45a184cf1d0e 0x99c07784db051e 0x3be069804310ae 0x11ec22f89eb05ad)) (q (w 0x14ac64a8439068e 0x158c12e8abd1bb6 0x14cc475857511fe 0x10c133885701de) (w 0xa3e1f3889e81df 0x1e72021c0ef0086 0x80452840ef922e 0x1abc3ca43e79432)))) (q (q (q (w 0x3bc3ce89010f2e 0x11941a2440181a6 0x3e407e8657018a 0x6e43368a2711f2) (w 0x29ac1c98a8f191a 0x1ac4714434581a6 0x29a222fc0d3118a 0x39344f789990a46)) (q (w 0x1dc2232c31b144e 0xe8c53845638086 0x1ac602186d08d5f 0x1402232c0d308c9) (w 0x892244c489147e 0xa5450781fd18c6 0x3f44388ab1000e 0x26c24481e10d8e))) (q (q (w 0xe4c5788c8d1556 0x10845358343068e 0x13542688ad90d5e 0x26e36986b1159e) (w 0x8961e3846105cd 0x12260698a350ed1 0xddc1d4836915c9 0x14c42978489095e)) (q (w 0x20ac35685a30b42 0x1194400436981a6 0x367c0f283690ff6 0x2af422f851d028e) (w 0x27dc14682971412 0x27c058810f1916 0x2a3c535846107a2 0xf4c43b81b909be)))))) (q (q (q (q (q (w 0x8921b4c1bb191a 0x1ba2112c3a307c6 0xfda1b4c22506d2 0xda41be8aab134e) (w 0x6e45478a270cae 0x34c0dd8225191a 0x26bc1468c8a86d3 0x19dc05886ad021e)) (q (w 0x10b423089f907a2 0x318a1bbc87714d6 0x17fc160849d02c2 0x225c32d828d1326) (w 0xc6c1bb837d07ea 0x214470488c5095e 0x89454783691be6 0xf32112c0d30376))) (q (q (w 0x119437c43698f8e 0x2a3c37487030e0a 0x6e41128da706d2 0xd120ddc3690376) (w 0x207a112c0d3002a 0x29ac1be82251106 0x10e4357884d09c6 0x26c1b481bb002a)) (q (w 0x34c36986b1159e 0x14bc0fa409b8db6 0x8c423882130106 0x4b44a78033105e) (w 0x1ea43f78769049e 0x186c1e988010fca 0x20e069884d0bd2 0x1edc3af824f1c71)))) (q (q (q (w 0x6ee069884d0f7e 0x7d60698e390dbd 0x93c3b2836b0d71 0x91416280d3039a) (w 0x7d60dc884d03ea 0x2c411985f113c1 0x2c2407c4213813e 0xb6410983d1044b)) (q (w 0x34c21684a708b6 0x29ac33682248427 0x84c3f9422581a6 0x6e4426876d1a7e) (w 0x20c0fa81ba8427 0xf4c0dc84db0a06 0x1fd439c88028107 0x1a8c11282130106))) (q (q (w 0x17a435f86570c36 0x213419c8043144e 0x2b3c21084db156a 0xf4c1b480150372) (w 0x32f416041bb81a6 0x794216851b18aa 0x186c40b803308ae 0x93c2b586a70d3a)) (q (w 0x1fd45da876f025a 0x6ec2c28db91012 0x213464681b907a6 0x136c55a8369002a) (w 0x10c36984cf0da2 0x2b3c04d84d70d5e 0x20c374403381a6 0xce40218c8d0dce))))) (q (q (q (q (w 0x108426d8acf156a 0x32b40698369002a 0x1abc02186d10066 0x135c3698acf099e) (w 0xe3200ac6db0136 0xce00a83e9159e 0x32341f481970ea9 0x541f48acf0066)) (q (w 0xce6af8caa802b 0x1a92041cb21170d 0x214c545409b8636 0x4f405a86ca832f) (w 0x12c06a810a8377 0x21ea0facbd315ee 0x54109cba318f6 0xce614c844e844b))) (q (q (w 0x157a1a2c3e9101d 0xdde20c841d18f6 0x382432d89930e49 0x34c18d89ef07ea) (w 0x23ec3c580bf0f2a 0x270c1be842d01de 0x2e8c1bb82ed079e 0x300205fc4df18f6)) (q (w 0x13040b0887d0136 0x26e0698b910512 0x35c04d828d0801 0x270423481231672) (w 0x3bc21583630616 0x137c47d85610f16 0x31ec5d182ed017e 0x28240fa409b81a6)))) (q (q (q (w 0x2fc04d81bb1432 0x2fe06a810e8137 0x2a3c112809b0ee1 0x74a04dc043002a) (w 0x14445d1847b05da 0x10741f483190abe 0x36ec24d41d38832 0xa12176c7c10f72)) (q (w 0x20c42980d50216 0x74c04d40839642 0x35c05f409b802a 0x342c09b823c817f) (w 0x26c3c743198402 0x34942a784648137 0x1e043c28d1d0eb2 0xda43ba877f0f0e))) (q (q (w 0x2514672437781a6 0x56420c8c7b0856 0xddc14c82c30582 0x34c1b4806d09be) (w 0x26c0218a8f044a 0x7346594377802a 0x6e4161842b1bba 0x34c14c8c7b00da)) (q (w 0x1de43eb87d9071b 0x10c1b483770fbe 0x74c04d8225002a 0xe64278409b802a) (w 0x11b41fa865b0d1a 0x1e143be831b095e 0x1dd43bf87870f02 0x1bd21bbc0d306d2))))))))) (q (q (q (q (q (q (q (q (w 0x2e343fb4399889e 0x168c2d0872d0ff6 0x236c4f782fd028e 0x3c46cf8ba30e66) (w 0x21340dc8a2708be 0xa8450489b71432 0xda4547828d053a 0x10e447b8a6b06fa)) (q (w 0xddc1cc80f181a6 0x10e447b8a6b06fa 0x10c54782250136 0x290c6184399802a) (w 0xb0c16084e318aa 0xddc1c980f10732 0x10e447b8a6b06fa 0x5454782250136))) (q (q (w 0xe343c740f18086 0x1f643eb87df06d2 0x5402180f10ef2 0x8dc60340f1844a) (w 0x146c2bc857510ca 0x2214356859d0a46 0x1bb41be839307ea 0x171406983e91746)) (q (w 0x1e1c3c0831b095e 0xdde21c87750efe 0x1bc0e388530515 0x1bd40688bb10c92) (w 0x3c4021837709c6 0x5454782250136 0xe36430879c838f 0xb0c2718c2f0105)))) (q (q (q (w 0xddc5de81c70532 0x10c00a8a8f044a 0x20e04d843901e2 0x1e3c04dc3390df9) (w 0x5402180830ef2 0x1df2078c4db0107 0x135c3ac8df70caa 0x31ec5d1806d10f6)) (q (w 0x221c3ba8083002a 0x10c3c387850b86 0x3c42b180d31a3a 0xdde2c2879c838f) (w 0x8cc18e80870001 0xdf404f83f507ee 0xb6417183c7079e 0x1e6c3ad812d1266))) (q (q (w 0x1e2c3c487970f26 0x195c43f86a30e32 0x21341b48a270d7e 0x15841bb80d318f6) (w 0x89426b804311f6 0x34c00a808301e2 0x414c84588003 0x89400a80f1038e)) (q (w 0x105405f83568003 0xf9c63d8ba31686 0x5420c800109ae 0x607881c70106) (w 0x1d5c68e8df70ca9 0x171429b825f1882 0x362c3c0889d1866 0x1df43ac8771068a))))) (q (q (q (q (w 0x10c3ba8787110e 0xfa45d181d30832 0xa2a043c0d3002a 0x1d41e381810a2a) (w 0x362c07c801f0606 0x74c0688bb10886 0xfda05fc3e91746 0x233c32b81b1124e)) (q (w 0x22f406985e9144e 0x15d41e3837d0a2a 0xc2c18189c10982 0x15841f48ba31b16) (w 0x21ec05f838d11f6 0x21c07883e91746 0x34c00a80830002 0x32c414240bf86ee))) (q (q (w 0xccc0cf81930956 0xb0c6c5889d19ca 0xa641a280531646 0x20c04380f1017e) (w 0x540e9841d0832 0x1bca043c00107d2 0x2d0c00a81d30f8a 0x10c00083e9010e)) (q (w 0x185450f810a817f 0x105405f81f501e6 0xfa45d180871686 0x60008083002a) (w 0x20e3f7812d0ed1 0x1e3a043c3ab0bb9 0x1de400a809b0002 0x1b42000c0010086)))) (q (q (q (w 0x560218001083e 0x26e44f828f10f5 0x27041b580630c11 0x212400040bf8f2e) (w 0x137c268845881e3 0x28b42ff41c78536 0x5414d81c70872 0x26b20e3c00101e2)) (q (w 0xa6c22c41d381a6 0x3c40e384cf09b6 0x218a00ac001002a 0x56441341c787d2) (w 0x40e3801483eb 0x71e55e8dec802b 0x163c18d86a907e9 0x2754012422581a6))) (q (q (w 0x2bdc0258bd2804b 0xc761518d4485c7 0x1b42e3809b0f01 0x402180d30f0a) (w 0x10c2021c01501e2 0x407881b7144a 0x2422199c0150086 0x13140bf84cf09ae)) (q (w 0x3c402183330402 0x2af2021c0150002 0xb8c14f82a30632 0xe4c61681bb021e) (w 0x8fa078c5331aba 0xc7468588eb1556 0x8046ae80f10872 0x2a22078c533185a)))))) (q (q (q (q (q (w 0x14cc0788563051e 0x600080150086 0x452486af1981 0x153c2aa8804802b) (w 0x2e8c63d8aae8087 0x6ee06983b881e3 0xfda18cc0d307f1 0x34c1fa431d81a6)) (q (w 0xd1606983bc8667 0xeea1abc0d3077d 0x34c1fd437781a6 0xd4606983508727) (w 0xd3a1a9c0d306a5 0x34c1aa434f81a6 0xe66069897486ab 0x28da1d4c0d31461))) (q (q (w 0x34c41543b981a6 0xef6069882e8777 0x1afa1dfc0d30bd1 0x34c51343cd81a6) (w 0xfd6069884087cf 0x28ba1fbc0d30b81 0x34c2b043f981a6 0x10060698af287f7)) (q (w 0x2f8220ac0d31069 0x34c140443181a6 0x110e069887c8503 0x347222fc0d30d75) (w 0x34c669446181a6 0x636069818c88cb 0x19aa238c0d31949 0x34c39b448981a6)))) (q (q (q (w 0x14460698698894f 0x233228ac0d31801 0x34c662455f81a6 0x158e0698a048ac3) (w 0x38e22cec0d31b65 0x34c72645c181a6 0x114e06984528bbb 0x253a15ec0d30579)) (q (w 0x34c03645e981a6 0xae069802a80db 0x17ca088c0d30221 0x34c35c45f381a6) (w 0x182632e83f481a7 0xd9c02e80611419 0xb7c18d869b06aa 0x5633c801480bb))) (q (q (w 0x349c49188251341 0x19563cc86e500c3 0xd1232dc481142d 0xde4378466b8ca2) (w 0x16bc50e837686f3 0x14dc6ea466d8b66 0xfbc41b46998e56 0xdb2353c42b0d4b)) (q (w 0x1a9c42e8ac5099e 0x281c280436d8caa 0x19e2353c11b02b2 0x2b6439546a99972) (w 0x1ac629984170816 0x1ac41f48d2b0ae9 0x3e436346b18a66 0x1a644918c8c8d73))))) (q (q (q (q (w 0x2b6447b86790002 0xdb432d887b09a6 0x375232dc6550d62 0x1cac29b8571112a) (w 0x19541b68ad91a4e 0x2d2432d83e907da 0x13ec21546558cb6 0x140c1a68b491666)) (q (w 0x35443e444fb8caa 0x171439d465b8636 0x97c12e86bb9b7e 0xbce00f82f28d7f) (w 0x1bb611384dd1a65 0x227c39bc40b1521 0x103407847398856 0x986110826081e3))) (q (q (w 0x21d42158aaf06f5 0x1bb41138d3307d2 0x19e2376c0431a9e 0x1f1621587390612) (w 0x1f1e18d816b0885 0x13941f487c50dd9 0x1ffa021c0431a9e 0x89c699804309a2)) (q (w 0x24fc1f487388087 0x1abc42e46ed89a2 0xfa43768b3706ea 0xfa421584d1127e) (w 0x22ba376c4d1127e 0x25321acc37306b2 0x96474587398536 0xe6c07285fa8f8b)))) (q (q (q (w 0x182c17c80950052 0x216c52683a5115e 0x2cc1e583cf0dda 0xfa438380430ed6) (w 0x24fc1f4842b127e 0x2d4c2ec8468874b 0x23843e243cb88fa 0x1e6412c8bef058a)) (q (w 0xe94021876b0dda 0xe940368798874b 0x10e021876b0b5e 0xada1d2c0b51725) (w 0x4c1dd83bd0d5a 0x268415bc783028e 0xb0414682ab0532 0x10c39a87ab1772))) (q (q (w 0xa6415b82628bb3 0x1cd43d5828d054e 0x20143b5824f0086 0x197418b8318856f) (w 0x4400983f503a6 0x2ec431880c50f06 0x316415a87bd01f6 0x17fc50a805709c2)) (q (w 0x1cd43f382b70586 0x93c2ec87db0086 0x1034307806d0ed6 0x13943778ba305fa) (w 0x362c402841f100e 0xf4c63d87cd0e0e 0x209413689a08023 0x204c00842b58eae))))))) (q (q (q (q (q (q (w 0xade26a83fa8023 0x78416284cf0d4d 0xfd432885f2862f 0x1d4c15c84d109a6) (w 0xc5c4d089f503ba 0x170c036876b0146 0x201c307830f0fb6 0x107c5d1840d0f9a)) (q (w 0x248c402842918f6 0xf4c00887ff00c2 0x135c3f840118086 0x6cc4c8835308a2) (w 0x1863de81d51a5e 0x2e340788d230f99 0x13d44c884770a82 0x2e8c17e87350f56))) (q (q (w 0x201420f88070b8a 0xb0c146830681e3 0x93c07881cd03ae 0xad4402806d0ed6) (w 0x20a43fc806107f6 0x233c343869d0d5a 0xfd41df83bb0c82 0x183c02187350f56)) (q (w 0x17145d182fd081a 0x1863de841f100e 0x1e0c0dc8cd700d9 0x1ffc2e280610026) (w 0xd8c40383730616 0x10ac20f8ba3102a 0x2e82008c6e50022 0x443cc406181c2)))) (q (q (q (w 0x3c60b583f88023 0x1b4a026c04d1375 0x18fc1aa80591762 0x1dc42de83570c9e) (w 0xb7c18d86f50026 0x1dc44d186d283af 0x75c04f86f50026 0x1e5c4e0866e83af)) (q (w 0x133c23585230f16 0x1e6c2be857909b2 0x16e42d983d307ba 0x1d0411b81e50b7a) (w 0x1e3c1c1806109b6 0x1e64059878d0662 0x2bc44788fd143e 0x325c3c942b58152))) (q (q (w 0x133c26b878b0f2e 0x2cc3c6809f09b2 0xad615a84db0e82 0x1e3a183c72f1185) (w 0x234145431796fe 0x24419a431983fe 0xe0c0eb433181ce 0x150606b86d283af)) (q (w 0x4c3b880a90371 0x6e43b845b98dea 0x19143c745bd8026 0x2bc44783af03ae) (w 0x16f415a87950b72 0x1e6437a80130ee2 0x312c43586d283af 0x1e4c26887971382))))) (q (q (q (q (w 0x358c3a081d70f1e 0x164034804911e6 0x1e542dc888f075e 0x23f430a8289056a) (w 0x1dc42de86f5015e 0x2bc47e80fb0026 0x1bd400987710b7a 0x2bc47e888f130a)) (q (w 0x4c3b885b90b7a 0x1b4a0ebc81d0dea 0x4c3b881d701a2 0x4dc1e541d78dea) (w 0xd8426c8336856b 0x9a613481b8866f 0xf2e05880ab111d 0x1bd40eb82690f19))) (q (q (w 0x74a0ebc0130ee2 0xd120e9c58b0706 0xe0c1c942698bbe 0x16e635280ee8727) (w 0xfea2dec38d10da 0x140c59945d98366 0x3bc1c6836d0b72 0x1e3c1c18ad68bbf)) (q (w 0x10bc2ef846b0cf2 0x133c59b87930f2a 0x1e342de878b09a2 0x3bc1c6836d0a06) (w 0x134400a45bd8b72 0x1aba2fdc4d30bbf 0x2cdc1ba885d166a 0x16e41b685030b7a)))) (q (q (q (w 0x16e4215838d01de 0x195c062831c81df 0xe366318b4086db 0x263a2dcc1ef0f01) (w 0x16bc2d6812d03de 0x28c3ad45bd8b66 0x18c60f7866c8c17 0x3ba336c45d0871)) (q (w 0x288c2ba40ef9092 0x227a352ca5d0cdf 0x2bec18e46ed90f6 0xc760f280c50a1a) (w 0x1d62377c0e10891 0x1cbe6aa877d0abe 0xf3239ac38306ad 0x15e23b5c50b0d2e))) (q (q (w 0x1fd23c1c53f18c6 0x1a341fb47ab9c02 0x1f162e287c08d1b 0x6da3e6c65106ad) (w 0x196c1a841b797de 0x1f9e5ff83e68cb7 0x1fc61208b590af9 0x20160688b9b1761)) (q (w 0x1b430685c704d5 0x2fbc12b826b8f9e 0x20409882c30582 0x1b643c686fb100a) (w 0x35e412b8b7c8c1b 0x20460780fd0c1a 0x1e3436c86fb100a 0x10a42be460d8006)))))) (q (q (q (q (q (w 0x1f442e2806d1b16 0x28943e586d9055e 0x361412b82c502b6 0x95c129826a900f) (w 0x201c16182c117de 0x9ae068828884a7 0x9746e586d90df6 0xb040ac82530102)) (q (w 0x94c2ff48078586 0x15c05e4807900e 0x1b646b486fb01f2 0x94c040860d100e) (w 0x183414c86d88c1b 0x2063c682530102 0x94e3e4855b0ecd 0x371a306c21f0e95))) (q (q (w 0x9842be474b84ba 0x264c1fb42618aea 0x17141dd86bc8afb 0x186c5fe46bd895e) (w 0x25c1054807919e 0x67c64a838c901f 0x14fc26448178326 0x19041fa481d823e)) (q (w 0x36a2415c351103f 0x27fa417cd711712 0x20b46318955097e 0xa1c4ff8284897f) (w 0xffc04a8396906b 0x160c1dd43a38746 0x2b646f5883487ff 0x21060fe811f099e)))) (q (q (q (w 0xaa428c9150e11 0x1b3a015cd8f1262 0x6e43ac4857883e 0x3a240da48618026) (w 0x162c3c748638366 0x21344bf487d8f32 0x22063b685c70eca 0x1a6e2c7881f0d35)) (q (w 0xb0c16081591b95 0xb7c33583f49107 0x4c2c683ba8cd7 0x1604292845e910b) (w 0x225e19b80fa88bf 0x137407e842b1766 0x22741e18896913b 0xda244bc42b01fa))) (q (q (w 0x218a44ec41f1b16 0x93c051829b13f6 0x26cc3b485ff025a 0x27dc3a887ef0c6a) (w 0x137426c82eb00d6 0x1b8a3a8c80109c2 0x225407748a1913a 0x22861b188a09157)) (q (w 0x4cc6df829d0dc5 0xa7414b8796853b 0xa7409c8466853b 0x35406b8634853b) (w 0x35609c829d0dc6 0xda414ec29b0585 0x7dc0ff8c3100da 0x2e5a233c0d514be))))) (q (q (q (q (w 0x2d8c2c483cd0d2e 0x22ce71887ff0fee 0x35412184670f2d 0x18d429c83b081ab) (w 0x1c1406a80a9015e 0xda21d8c0d5046e 0x137c3cb81110536 0x119e59086e28223)) (q (w 0x30bc07781d71165 0x119c5e8801f0396 0x7dc11d84df09b6 0x4441428bd303ca) (w 0x2d94382411181aa 0x44606a811102fa 0x1a8c1e989e708a9 0x162421783cd0cd6))) (q (q (w 0x1b14382446785be 0x4ea2c4c3b101aa 0x11240ab86c58446 0x35411d81330506) (w 0x14e430a81110762 0x16240be84df0006 0x56c5a7857681ab 0x7dc144819b1b7e)) (q (w 0x185406a823d0396 0x4441d8853900d2 0x3562c4817d0006 0x44607781d707cd) (w 0x127a06ac0d50e09 0x10e439541578afa 0x1840c08b1a8763 0x14e60fe88828893)))) (q (q (q (w 0x15f60d085a9140d 0xfe22c4ca47077d 0x33d21fcc55503de 0x253416245b58b6a) (w 0x10a459c25917de 0x102c70348bb8aa2 0x2a3419a48bd9bfa 0x2962073c00901ce)) (q (w 0x255444148c1811a 0x34415282891442 0x23165f882c29187 0x3672135c2a504d5) (w 0x86444142a58126 0x60462148cb8582 0x21f446186da919b 0x442c5860f1c0e))) (q (q (w 0xc3c2a2460f996e 0x804681848705a6 0x10bc3b5454583ee 0x26667b80988ed7) (w 0x1bec38084670e05 0x75c077893f0e0e 0x21f64c8870488cf 0x1ee43db85f70f61)) (q (w 0x24fc30787b30f7a 0x119e23386f88f7b 0xb12461c5530085 0x1ce45f748d5846e) (w 0xb7c39a48d591aa 0x2bc46a86f48e6b 0xc5c3c648d5833a 0x2c2c08943178f32)))))))) (q (q (q (q (q (q (w 0x49c1e383e505ba 0xbe41ce852d06fa 0x115422b84670df2 0x24ec269850b0a1e) (w 0xfdc4b08833099e 0x135407783fb0222 0x1ccc45d8189180a 0x11ac23f84810e02)) (q (w 0x340c417892f0e16 0xc04f81f703ca 0x1bdc375823711aa 0x80438385cb0dfe) (w 0x44c1a686f48227 0x57c188802e8227 0x1f6c2fa87d6805f 0x7fc1508050824f))) (q (q (w 0x1ccc46a811301c2 0x8dc1008d030902 0x3a343a4405183ee 0x1d4c3a3874f0e9a) (w 0x19ac496837685bb 0x1a5c3de86d905f3 0x134c0eb83cd0c9a 0x3bc49f82d70812)) (q (w 0x1441f683d31542 0x26423f809f03ca 0x133c08980b309aa 0x8dc0fb882f1a06) (w 0x35ec2bc40518402 0xd72028c23700a2 0x2661a6828904d6 0x6c403184d30f79)))) (q (q (q (w 0xf341df8697119e 0x191c30782dd03ae 0x9ec0c084d1127e 0xbc0e6809902c2) (w 0x2164077857707a6 0x1bbc1a6811b0902 0x44c05980e100a2 0x27c10081e509aa)) (q (w 0x2354001823b046e 0x3bc0eb83f4805f 0x26646f88d480a3 0x8dc0fb87230e65) (w 0x138a089c8d501c2 0xbc459829b19c2 0xc08982b501c2 0x2cc100843d11aa))) (q (q (w 0x14341c181268227 0x192427141278c1e 0x9ae07087f10c3a 0x264135856d07b5) (w 0x8ec46a802f0166 0x1ef215ac201046e 0x75c1e6866b0d2e 0x183c15a857907a6)) (q (w 0x2cc3c988c301de 0x27c11b80990226 0xc4a15ac1e50402 0x3bc40681d70776) (w 0xad426f87970f16 0x9ac235860f1186 0xbc05980990226 0x80411b823b11aa))))) (q (q (q (q (w 0x2cc04c81130f1a 0x14341e98af48133 0xf343288697062e 0x240c3c7838300a2) (w 0x183c3cc81d70f1a 0x2c54459411381de 0x79404c81810226 0x2cc11b809f0402)) (q (w 0x3ea04cc8d501c2 0x2cc07080991ac6 0x26646a81ff0402 0x44e11b82c11091) (w 0x20da135c485106d 0x340c135854508f6 0xbc0fb82010226 0x132017c2370582))) (q (q (w 0x5e40d2404d8302 0x2d3c63f85788227 0x235404c802f0006 0xbe11b820103fe) (w 0x1fd204cc3ad07e9 0x316a0bcc77d0b0e 0x2b9a0fbc15103ea 0x88c5f7426b84b2)) (q (w 0xad61b583528447 0x344a16ec46f0ebd 0xd12188c15312aa 0x176c43743138146) (w 0x13846ad431780e6 0x6e439f439d844e 0x4c11382b9073a 0x2fbc13e8716873b)))) (q (q (q (w 0x28ac0098b7d008a 0x96411f80fd04b2 0x28521edc5b300da 0x309406788911302) (w 0xb1439c87750e2e 0x28ac1ed80af17de 0x16cc03682590026 0x1dd446e871687b7)) (q (w 0x2fbc14d88b288cf 0x2bc054846708df 0xf6c2d9806d0026 0x21840eb83db01f2) (w 0x21821edc39d0b96 0x13841ed439d873a 0x1dd406886d688cf 0x3fc23385cb0026))) (q (q (w 0x3744b4447f8b96 0x1dd423f806f0e3e 0xf6c2e5801308ce 0x23d407e447f873a) (w 0xf6c0d385cb08fe 0x1dd4070864888ff 0x2bc054871f0026 0x172c1ed839d08fe)) (q (w 0xf0c17d439d88ce 0x1ec42ab86bc85f7 0x1edc5ec87c10f72 0xa3426d84e10f76) (w 0x76461f82bf0882 0x148c10e80a10e66 0x33ec5f181330272 0x9641ce8241047e)))))) (q (q (q (q (w 0x76416240a180da 0x345a09cc06d04b2 0x964099813b0446 0x2fba09cc13900da) (w 0x85c0478c3112be 0x96409c82c500da 0x28627080a100da 0x362a09cc5331655)) (q (w 0x544573421786c6 0x2e8c1584223858a 0x56c0298d2107de 0x2b9c1118e270336) (w 0x1b4050825917de 0x2840368ce7142a 0x36fc2e389348143 0x95c0998222857f))) (q (q (w 0x316c5bd8d2087b7 0xf6e12b811d07b6 0x2272220c7c50f75 0x22441f68441115e) (w 0x47405083db00a6 0xec462d43db84ae 0xa3c2d384dd09b2 0x105c160889b0816)) (q (w 0x20ec1b484e10446 0x28408e825707b6 0x254446c89348447 0x1f2c02c87508763) (w 0x102c44f828f112e 0xda42d7889b0852 0x225c175839087b7 0x102c44f898b0406)))) (q (w 0x137459584390852 0x37841d882c31136 0x81c4a883db0b8e 0xe7441d836909b2) (w 0x101c2230142 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605294268622),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,1982578),(9,516155),(10,1035946675981107400),(13,130868802688602808906743815),(18,74962366798520776748540039),(21,856727655831627959772683886618),(23,1121499123834839191),(25,7969961829223347151006),(26,27586958531725566733702461551460960173513735553030),(30,131955892535496),(33,16241320050),(38,599234314308297810360860377227),(40,235308374245494),(41,136903694753961),(43,869294244556415123),(46,55497439296893703018447289698933604386),(48,1058448728715944075),(54,136352395354240),(64,1753174),(65,8855473083357954695207),(66,1139547609419415733),(67,9187559539076260077768),(76,129364360911723047284555838),(77,16980517079),(78,75264598429080764576080082),(80,8855306452375530635342),(93,117659959279767),(95,594269252019158934817727701030),(101,136355683942519),(105,316949526759176625789826744368),(106,1080966727188471920),(115,8634062628076712738963),(117,1794206),(119,1572993),(120,316949526648469115558536011802),(122,6936786505969716838540),(130,2028404386284037923462673126735878),(132,9187347844052834156712),(133,94018043199622),(134,98416089710726),(135,124804368777350),(136,228711304478838),(137,71333560175304735051579531),(138,92918531571846),(139,95117554827398),(140,99515601338502),(144,194621209362531),(147,61481703727598272022724719896649457714),(152,106115154485405),(156,76473745663680669208248497),(157,75264635363083714307678375),(159,118209916428351),(160,76171514204273412018995400),(161,747786513489713465412932730927),(162,14564384972),(164,11142315349115366932527),(165,1819518574713471015),(170,118211594518678),(171,316949526648469137000623489066),(178,2170465435547780508135207559380998),(182,1135043456143368307),(184,15772156006),(185,2150183021712667094620374800023562),(187,109412288162616967747461162),(188,1135033562417815654),(193,837765199746654367),(194,1053937981860438154),(195,1035934029516808294),(198,38690127764679864059576346),(200,128452353101016640017219596),(203,73450877460084016599351430),(206,842273747645841542),(209,869295894897729693),(212,11437814574651831443511),(214,9335174031210683621558),(219,76473413581729104179716279),(220,12550848575),(221,12618104419557713788998),(222,120408268595339),(224,1139516820879220912),(226,133053390504059),(227,9335174031206992150696),(228,828762948495466646),(233,38689980177233519810428954),(235,1572927),(244,4612194984014454939695),(249,8929264569304701395113),(250,76473745663680668939722921),(251,42041886280970012701146392644845707433),(252,1121523863517593781),(253,76171514204273410609627340),(257,9150666030585862348878),(259,136355549266049),(260,1089973376620331187),(261,1089971177462849682),(262,599232499111769452597506064552),(265,16174997661),(267,16711393361),(273,8855306452375530971214),(274,3948013104425280856078),(277,4505254168279410255556399132841752717999538210),(282,465521978879489530049099808910),(284,2072734),(292,950361788171845811),(294,927837190884548746),(296,1035945570160394329),(297,1053959972763656298),(304,9187523502581048852648),(308,11474406286987721490454),(309,9187559518733080051880),(310,136902151102633),(311,309521886412783881897936281659),(313,11585104750433446281258),(314,11585104750433446281242),(315,11585104750433446215706),(316,11585104749883086422042),(320,36876702132791713634910270),(327,16980320471),(334,139101174456496),(338,8043586647342552670351),(345,76169411027718040785748122),(346,1504264403250888718),(347,16173744174),(350,1085473625350701102),(351,9150666023438097121409),(359,1135040711190192284),(362,131955691233486),(366,9187433411894454108214),(369,1094478076094898315),(371,1135043461848514770),(372,139102651015367),(374,7342856270845887706040300701597738),(376,1040450275608486038),(377,1089990971020664967),(380,3813756860499642786694694429763299813716639766),(381,1035947224662728838),(386,87421711663243),(387,8486326530506415587471),(388,1135044011537080521),(390,106115154436265),(392,6899915544067912818842),(393,12618104419557713690679),(395,113811198828691),(396,842273747041968275),(398,443229384441213247814959325266),(401,16980582617),(402,1121516718302814411),(403,8966153568148090634440),(405,120409141239967),(406,1058466323049865370),(408,70730241049204429214081162),(409,1558312547387064394),(410,8634062630277010899082),(411,936862535235362958),(412,106115422740637),(416,14430109853),(418,12618104419557713690646),(420,136353804845256),(422,139104932995265),(423,1504246261309063238),(424,1504246261309063182),(425,1504246261309030414),(426,1504245711217672206),(427,12618104419007622332438),(428,1121528263040704719),(429,986402128519151755),(430,1103487474507022492),(431,98967590600860),(434,108203214805083494590242854),(436,138555110064257),(438,1878086264952676434),(443,12618104419557713788950),(444,117659959279639),(450,73450729886136376067539078),(452,66196621566123641020866714),(454,8929070911222122463402),(457,104576584920183399508426778),(460,4612231017210124419128),(462,639039),(463,102266997989527),(465,14363025563),(466,972895730905047175),(468,316949526648266451926372466710),(470,138554170097787),(473,1094493471136538771),(475,963886330949066886),(476,38690127778205506550030386),(477,1860057023036440638),(478,316949526759199150935326048312),(479,1945625415956480062),(485,968379483672469642),(486,1891582220428034110),(490,819742003734659211),(492,16711868624),(498,136903762043084),(499,1873567821918552126),(504,1080990918189351112),(506,1927611017446998078),(507,1909596618937516094),(508,38690127751168515153149978),(509,11677450286),(511,15237587134363789516862),(512,37783285803524145908678718),(520,14698479773),(522,38689869460746876463071270),(529,302092129818918422061672448022),(530,1558304301049831450),(531,1035945575865385031),(536,15237587128865493016638),(537,194621209395299),(538,139102651015372),(540,15705358563),(541,16242229475),(542,16242262243),(544,1135039061318180942),(545,198094285300995605387404460046),(548,599234010305928438636254216331),(550,119859653337195),(551,103366643671197),(553,21270122666336184220448167604114546702),(556,9150666030585996558510),(559,38690238458686994794774590),(560,12483674158),(562,563016481592819772),(567,136902151200951),(568,4929066279031579953558395099250714),(569,1053959968669909081),(570,12322934004626561294350),(572,8486484108109022879815),(580,37783285803524144230809648),(581,16980304079),(583,842260551895695494),(584,120409409675419),(593,9335174031210683580598),(595,38689980141187678482087983),(596,71032767710572707816292511),(602,76171181924159614625366172),(606,13429788193594314162220),(607,76473450263543670596026540),(608,113260301246479),(610,1139516821147631786),(612,9335151511563211866284),(614,1117024663346200776),(630,16711803037),(637,136905372688577),(638,9150449852303505703046),(644,133056612008059),(648,37783285803524144297918512),(649,1135043461780562040),(650,316949526648266447527789019174),(655,73450766923757856256327884),(661,1139544861915488429),(668,8965986917917568426155),(672,105565666893963),(687,38690127697123120131727374),(688,255041945181199821217651351566),(689,38690127764679864059510810),(701,2393579367619406385450883066748970),(702,15906717885),(708,316949526648266451376281010198),(718,4722884429816101527578),(728,963870386486886534),(730,109412398897132852944322602),(731,972895731106586825),(732,8855274888140710928435),(733,16107921520),(734,21436154476303134535663187721095340074),(735,76171477090079192823234716),(736,2596450523211359430959640187748408),(740,14351864145614343323654),(741,1294399),(742,2068969203979630533421375311396870),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,11142617080943813640206),(750,316950433490457350056304271422),(751,1085486271882182856),(752,3547451),(753,10671513742),(754,1121502422705299632),(755,8634098644228005576842),(756,316949526759199144338256281656),(757,3187043),(758,119859653853307),(759,1080983769819603056),(760,9150427321111833264248),(761,6937183316948720626917346711887894),(763,7504793646388258601357863297933362),(764,14647165200672710262850),(765,132505648423112),(766,7121294495048122302522),(767,1116998823077920948),(770,316949526094864129164793167886),(772,1562819447629987902),(773,105565330792471),(774,136904768463029),(775,16242131067),(776,896306371543924372040243961903),(778,1094477526070542490),(781,3547447),(782,1089998668676251814),(783,264937908971150434294726705166),(786,108203214751035348977377327),(787,3350845),(788,73450176483814163774267526),(789,14942313105852063088706),(790,16617114724944771795730637837180223498),(791,1035908187906162790),(792,2616715591679679256470698315931670),(793,15052993570294320398402),(794,1080944184179867760),(795,9150639029324163661929),(796,2596428235152164041324071425015822),(799,3481935),(800,3514703),(802,8929210537655118815371),(804,96217939001483),(806,3449175),(808,3514711),(810,16712081522),(811,3416411),(812,1035941174596788295),(813,827014676889547573699134742542),(814,3514715),(815,136903761993935),(816,1116972981198831736),(817,1058466323049701515),(818,76170813065839330475040839),(819,133605830647955),(821,2596450522304111551327669638905878),(822,15705383139),(823,75264635318065312367788238),(824,1058452027854921882),(827,3383659),(828,1794248),(829,136355549249665),(831,1135020364050055227),(834,307042983687456028022492430370),(837,849285202085210827161607012432),(838,1661898639432138814),(839,1080990361251618863),(841,106115490029747),(842,14698610895),(843,3449203),(844,616567590146571189319584022696),(845,2596440615459251277856039164829758),(847,118211392823431),(848,1121530463943221474),(849,3449191),(850,75264635367604908268863694),(851,76171219020335036124045481),(852,16712081627),(853,14497161415),(855,1035946126091075784),(856,139104933011697),(857,136349911883901),(858,136352328237113),(859,16711901391),(860,10470244502),(861,9298239976027773534337),(863,76171514195240371220742273),(864,819742553758810166),(865,316947410474810426097557692478),(866,616566682086994277461354995879),(869,1094477526070509718),(886,16980517080),(887,9334894775043940933771),(902,7084373970457250087050),(903,11142315338119512449038),(905,819735405792378934),(907,837749804301860922),(909,136903694622889),(911,927821796849270862),(912,11585037196439035723823),(914,109412398870107956041179215),(915,104581381609640746623664154),(917,9003105606939157643476),(919,50183103494236468530076297548616032270),(921,98968060395688),(922,846786654426093797340089016342),(923,1139543761061814473),(925,1135006073687965820),(930,106115490046133),(933,1121529913448865973),(938,75264598469620857803808968),(939,106114617548957),(944,126458199982199),(949,2596450522304591288281772753141810),(955,114856808354507320143331388),(961,9335174016364055011498),(981,1135033564565299302),(990,7505090787060779112545627602010162),(995,2170443156859309931684232843091982),(998,15827837887833084313622),(1001,136353804779601),(1011,316949526648509678743655530546),(1026,102815008792711),(1027,71948258463775652182507581014171500566),(1029,1094495120471548102),(1030,105564794134577),(1031,1089987120515678387),(1032,1035941176207663182),(1033,1777873),(1034,16175005853),(1035,626472922447491476327232839853),(1036,2548015),(1037,2941231),(1038,9335174029561348718773),(1039,1508776252101541950),(1040,851282595832750239),(1041,16175030481),(1042,136902151151773),(1043,76473745663680668939780273),(1044,114861530536291476970496080),(1045,316949526648347529365324021774),(1046,139104060121269),(1048,36574286196931022469922886),(1049,3481959),(1050,8633923006042299809964),(1052,9298212923638247186507),(1053,1117024662808698958),(1054,91277699689437103546294314),(1055,1638558),(1056,1094507213153018030),(1057,73450582442805770187129014),(1058,128657491705979),(1059,136354878636151),(1060,2072768),(1061,136353804632183),(1062,136354878374007),(1063,11437499272096421175334),(1064,138555109392513),(1065,1094477525801844870),(1066,968372336846889098),(1067,16980033590),(1069,118211527385238),(1070,16174973137),(1071,7932924197847889428614),(1072,12214329398),(1073,747788327911460493904329359374),(1074,837771247731761298),(1075,139104596893867),(1076,12885917786),(1077,103914385932346),(1078,16175005903),(1079,113811198828698),(1080,927837191421476998),(1081,981886983818403975),(1082,1769677),(1083,118210050646163),(1084,136905574121681),(1085,16175005897),(1086,111230030553340381506428976),(1087,3449143),(1088,931005871429744064899861381174),(1089,106115490021547),(1090,1860057022767980603),(1091,138553096355963),(1092,3416379),(1093,981864992377716826),(1094,1134987379708313724),(1095,105562915291270),(1096,9298028310144627409052),(1097,106115422945461),(1098,12953518253),(1099,114363102126222),(1100,16980254927),(1101,16980312271),(1103,2072776),(1104,131950053294161),(1105,1117024664687747178),(1106,65893320073950822432620682),(1107,3481903),(1108,15680011712221449338894),(1109,12349448321),(1110,12885540910),(1111,14228791503),(1112,116562259869774),(1114,1094495120471548054),(1115,16711885004),(1116,16644751565),(1118,16241868923),(1119,3383639),(1120,103366643605651),(1121,16241320023),(1122,1080970026058891436),(1123,117660630564983),(1124,117659959279735),(1125,106115490013355),(1126,1058449279075737739),(1127,3547439),(1128,34458149440692921592774690),(1129,2810191),(1132,139101174358189),(1133,3416445),(1135,113812004135051),(1137,14315123807345938333762),(1141,1139547611231617208),(1142,1139516821147631770),(1144,986391133402873998),(1145,864778549428609102),(1147,16309305557),(1148,842269348257251467),(1150,864793943463911558),(1151,136905573990569),(1152,136352328237175),(1153,133055269830775),(1154,120410617782426),(1155,626472924366146514227314466984),(1157,1139547611231699122),(1158,869298644146520118),(1159,3383631),(1164,15532689992000989610022),(1165,9150454359204419666040),(1166,1139547611231748312),(1167,2941271),(1168,14430109900),(1169,132504104575133),(1170,8486484121853924925523),(1172,963870386486984850),(1174,8929260079443331440723),(1177,108203325499062034197168166),(1178,1116991675178483832),(1180,1053929181941653603),(1183,133056343752823),(1187,8486484158686758821927),(1189,112132223480112218322124822),(1192,139101174423733),(1193,1094498968359362743),(1194,102816753819802),(1197,292170473846255545673081602062),(1198,128657491845258),(1199,103916131229862),(1200,3416435),(1202,109411771653779054783848495),(1203,91277847263391892178780174),(1207,916113412504594915006008148018),(1208,2973999),(1209,9150639005139001606187),(1213,108505446021268330797907990),(1214,1053962723153666195),(1216,75264524470952838343073969),(1217,916112505662629218849355423799),(1218,94018915745931),(1220,986406529451647123),(1222,9335169527061702738093),(1224,13577380161131920351280),(1225,3481963),(1226,11585073225236054728730),(1228,3416427),(1230,12322906976431257542726),(1233,102815008792726),(1234,968374537145409671),(1236,73148055839996933675032777),(1237,98416962224275),(1239,1711436585461702716),(1240,1040455772025438313),(1243,9298276039463032750258),(1245,1090000867967975594),(1248,131954280636463),(1249,118210386387095),(1253,1094495120404332698),(1254,13577366650333239574576),(1255,118209782210714),(1256,1794240),(1257,13577366650333239566384),(1258,136352328261805),(1259,14161641672),(1263,8929210537654111821963),(1264,102815746965555),(1265,1053968769527734371),(1266,136904768684149),(1268,12953518129),(1270,14161682639),(1271,38689980141204722456059966),(1272,954876934013632654),(1274,12953493680),(1275,131954348826798),(1276,13356005721448725102666),(1278,136903627784342),(1280,869296994879168658),(1281,1859759),(1284,16645005501),(1285,986391685037965471),(1290,131953543487662),(1295,8966176068551893532811),(1298,132504104657065),(1300,1094477526137757862),(1305,986403777786626187),(1309,118761685926023),(1310,12953452601),(1312,132504104698025),(1314,977398780709626015),(1316,8486475169637500305608),(1321,8486331036855090659496),(1322,13208413754460270772294),(1325,8966135536155247419546),(1329,14497251535),(1330,10671472663),(1335,102266258841655),(1339,869297544366366874),(1340,73450877460088965743984778),(1341,1040450275608510671),(1344,2454451367623817491130021256298518),(1346,139100301918376),(1349,8633918497494601515146),(1350,1053958323832209555),(1351,138554170359931),(1352,1089990971021205705),(1356,133605831123122),(1357,1094478076094881962),(1358,10671472667),(1359,10670530575),(1360,138554707361915),(1363,1022417731398590602),(1366,282281160218219458583758716934),(1367,8929264583050610270409),(1368,1053937981860438159),(1369,626471413208682846405227020459),(1372,134156727500883),(1373,16711811276),(1374,124806650757288),(1377,14020088512500852465771),(1380,12953452605),(1383,138553096478876),(1384,1117010367815032890),(1385,12953550905),(1388,1974499),(1389,12952477745),(1390,16617195862012337906097615151594356742),(1391,2028466291749552967052931537059858),(1392,14698364986),(1394,1020120927506593305097686155344),(1395,1080970025790455976),(1396,108202698242195238399959087),(1397,12953518141),(1400,132504104689837),(1403,1094478076094898330),(1404,103366642786331),(1406,118211594018951),(1408,114852675792889672658460779),(1409,139101174210609),(1410,8929206035155875692742),(1415,1139544311555596466),(1417,120409073901718),(1418,1139516821147566234),(1420,1089975025887764626),(1422,8929066404872709161106),(1425,1058449279075721355),(1426,106115221545129),(1428,1121502422302629942),(1429,9335151511563211866289),(1431,136905572950073),(1433,1135044011537268952),(1440,8929070911221921120426),(1442,76171514204260216671445193),(1443,37783396502000237560561704),(1444,16711901401),(1446,1139547609621012695),(1447,16443654333),(1448,1121523865061089449),(1450,1062978719843696715),(1451,9298280542512233324728),(1453,1121502422705234089),(1454,1121529913046393045),(1456,16980582608),(1458,824252750724522122),(1461,1139540461050364085),(1463,851282596369686674),(1464,1117010367546597430),(1465,109412288162616966606446603),(1466,1089990971155439762),(1468,896375582879170236882296061994),(1471,12618090910408166268950),(1472,8929066404873044705419),(1473,111225898316026437949849648),(1474,1139544312226742453),(1476,1135041812513890484),(1477,76171514204269013099806900),(1478,2535600817311215543840439949131810),(1479,930969599633477189230731780152),(1480,103366643671194),(1483,7505115550093248009750285254524978),(1485,87421510344839),(1486,1058448728716075162),(1487,2535600816102142132265419658395682),(1489,1638557),(1490,102816485294234),(1491,819754099772031030),(1492,1139531114798727325),(1493,1099011914909573335),(1494,981904030141407378),(1495,14698619095),(1496,102815008792718),(1499,9335133471323024957615),(1500,106115221594269),(1501,7121294492848293650486),(1502,1121529913046163637),(1504,103366643761299),(1507,916112505662633731795905372215),(1508,15975159617400802197518),(1509,120410952949907),(1510,9298023808193931870364),(1512,98416425255046),(1513,1094478076094898346),(1514,8966135548799832473746),(1516,8486470663288824971398),(1517,1094498968963571890),(1518,1094498968963571893),(1519,73450582456316567458594962),(1522,118208171458695),(1525,73147133372170714242826386),(1526,886400735240481588170134577199),(1527,136902151209143),(1529,2474721399035485505924750635253774),(1533,111829918476942290041921591),(1540,1121529913650340019),(1544,133055269986450),(1546,117659959222411),(1549,828762947891486858),(1550,11585118260682304167978),(1551,14497210525),(1554,16980582607),(1560,7121253958802984001682),(1561,136903225057464),(1562,6863008549519725232191),(1563,986391134678106271),(1564,118208171581587),(1565,96217938968711),(1567,1139516820946280621),(1568,837768498281513018),(1572,98967590600862),(1575,9335169527061367193780),(1577,105565197271208),(1578,9298276039463032791218),(1579,864787346394071183),(1582,134156727500975),(1583,1121502422503882910),(1584,1035945574924935239),(1586,76473708734137883092770989),(1587,76473487157030168680571050),(1588,119861130453138),(1589,1121502422503882887),(1597,14564384925),(1601,968389380350853254),(1602,73450730012249808406995078),(1603,1080992568060108912),(1604,986391685037899935),(1606,1135026967362044060),(1607,8486321992267675230262),(1608,6936818046562083356826),(1609,8966104026349072146571),(1610,1139547611231781052),(1613,136904835604649),(1615,136902151110825),(1616,106115422920874),(1620,729169),(1623,13577348635934797389872),(1626,1139516821147680944),(1629,9335174003719671251113),(1631,111829881506892948957519927),(1633,13355929156955920621615),(1637,138550948642939),(1639,128106997809320),(1645,9187532497135450030186),(1649,8892199938323725557814),(1650,7822360836893427728552),(1651,136902151168176),(1652,9298194954321929101383),(1655,106115557032094),(1656,100615985537171),(1657,87421711728787),(1661,75264635363083714307678358),(1666,9298280542513239957673),(1667,9187577554575019221164),(1668,11437499272096421175318),(1671,1094495120404078731),(1672,1053941280395296874),(1673,98967590625448),(1675,927840490828922958),(1676,8486430115490425069607),(1680,1139547611231748280),(1681,13872528070710125060152),(1683,136905372475561),(1684,1139547611097563312),(1686,139104395731117),(1688,128655343706227),(1690,8633913996085943459883),(1692,1035926881885814886),(1693,1117021357562339383),(1695,9150620988537844391975),(1696,1094495120403939478),(1697,1094495120404390089),(1698,8966176069101918019757),(1700,767558489956276409755230191635),(1701,16711884957),(1702,1121523315305357481),(1705,8634112112688173015079),(1706,747786514375139103323181146126),(1712,124806113878154),(1714,247607957310063223079140941863),(1715,123617129618052973334986786),(1717,62266321312731439733334087),(1718,15680281961188467425322),(1719,599233709255209296722970951818),(1721,1135007169910759478),(1722,64684246752442847222448271),(1723,8966135553199758000274),(1727,1121529912375124149),(1729,126456051982423),(1731,113643491687329515422146616),(1732,136902151209141),(1733,16711811229),(1734,76473745663672971553325268),(1735,133056612221051),(1736,9335169524304802873450),(1737,34714767716475112885402438281566097306805923577890),(1739,93696215663658443332698134),(1741,113262582947855),(1744,119859250970747),(1746,13872528070710259392600),(1747,136351656935543),(1748,1121528813870317752),(1749,73450287285873046319087750),(1751,1135039059975954544),(1752,61147023406922231373257586619848196130),(1754,108203214751035350118424614),(1755,108202661326189092844003375),(1756,1135039062123438192),(1758,136354878177399),(1759,1080962878159519856),(1761,9003105606937009922230),(1764,9187573050425635963059),(1765,98967926169768),(1766,126456051982451),(1767,886400735683243987683269599279),(1769,69521167673662056447795350),(1771,1053955574985613390),(1773,1139535513248047272),(1775,128655343992955),(1777,9335151511563211907253),(1778,1117021365079072888),(1779,131951998935087),(1780,8966099522201434030248),(1787,1080966169043017775),(1788,1080977165501472815),(1790,138554706968699),(1791,1116994974384054330),(1794,869295894427844765),(1798,981883686357368922),(1799,8855473044873370263623),(1800,9334921798841533825192),(1806,981897974504611855),(1808,9298240005716868702286),(1809,136355684073591),(1812,7707939643711617773674651370242108),(1814,8965959893569615552647),(1817,9298212957725321977899),(1818,1089997567486255182),(1819,981897980947685454),(1821,119310837670039),(1836,113810125070475),(1838,8966104026349407748235),(1842,73148720008353628869181578),(1851,9335133471322756522158),(1854,15906685155),(1855,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a175c2591155 0x1b144af43918262 0xe446df43b195ce 0x80c11180a105d6) (w 0x9641118ae685d7 0x14fc6f143918406 0x96461f8d1707b7 0x88c1c884db09c2)) (q (w 0x22ac39d43918406 0x4c4374446784b2 0xbac2e2839108ce 0x28605082230406) (w 0x24d4101c5c30e75 0xbae26980a08447 0x289469689511a2d 0x1efa1c8c2eb0142))) (q (q (w 0x11fe03684678b86 0xb144c081df1a2d 0x11fc12c8a2517de 0xbac05083910f82) (w 0x1b4270883a8143 0x6da175c0a108de 0xa6c12b82bf18ca 0xb0403683691cee)) (q (w 0x28403683690536 0xbc12041b785d6 0x28423781b684af 0xbae23780a0836f) (w 0x1d1414a82031235 0x134c68b42038446 0x2894578820312a2 0xbac0db80a100da)))) (q (q (q (w 0xd746c58a088143 0x15c44ea41b7906a 0x10ac0db811b14a6 0x2b6428d8a9910ba) (w 0x28426784d509a2 0x9c36541b78402 0x8471640298052 0xc640ca88c08407)) (q (w 0xd76050878a85d7 0xc4630a81950621 0x2441758d6112a5 0x2bda175c0090632) (w 0x80411f82430622 0x280c23183848623 0xbac12183110cce 0x1e2a175c201000a))) (q (q (w 0x284231843909b2 0x1b4a18cc2010486 0x146c11080070542 0x804121823f02a6) (w 0x35dc20189f08543 0xa410089531532 0x15c413240298406 0x35142718029074a)) (q (w 0xbac09e80070542 0x88412181530622 0xa6100823f0a36 0xe1409ec4dd0f15) (w 0xc640db80a10052 0x54e0d388ac8053 0x1852014c0a10052 0x80e30a810b130a))))) (q (q (q (q (w 0x80c07080e51b55 0xbac10080af0166 0x2842a042038052 0x90e17580a1111e) (w 0x2a6405c83c513e1 0x5f421c84e312a6 0x42c023804f143e 0xa417582430c2a)) (q (w 0x4f41008203036e 0x12446bb404f8142 0x136426e843914f2 0xbac10080a106ba) (w 0x13c05a81530006 0x1b4a014c0290142 0x2841ae804f89da 0x1e642fb878e816b))) (q (q (w 0x24fc3ca87930f1a 0x14243b540b98c1e 0x3bc3ca87930f32 0x54e0728388827b) (w 0x8f20dbc11f18cd 0x2bc07f420384ae 0x80a121c0e500de 0x2d0212bc13504b6)) (q (w 0x102c6c742a19106 0x36c37443199542 0x1dc42c8879486bb 0x211420583ac870b) (w 0xe4622687948713 0x7745db43a58816 0xa1c0258e7f1106 0xe9414d84c50586)))) (q (q (q (w 0x394363404b8712 0x1b8206dc28701b6 0x160c37443a58532 0xe2414c804b074a) (w 0xe240258a8f01b6 0x36c025879c81b7 0x12c2c187948097 0x160c446404b81b6)) (q (w 0x38424740db801e 0x100e2998518874b 0x3ba226c4d51081 0x13ec077447f8d7e) (w 0x123e15c883c890b 0x187a211c58b0845 0x15244b744918026 0x1426001862889f7))) (q (q (w 0xcc20bbc58f02ed 0x2a041ce43318012 0x14662a585c08a1b 0x1d5229fc8c30be5) (w 0xb4c357454185a6 0x5760ae86a68a8b 0x74a2b6c0130f8d 0x40c0b941d38aa6)) (q (w 0x5ce2a4845e8207 0x12fa22fc5570cd5 0x66c40b44bf823e 0x17062c785f68b17) (w 0x17722edc4411c51 0x171c06945dd8b8a 0x1126004844881a7 0x114a09ec1d70279)))))) (q (q (q (q (q (w 0x75c05f445386d6 0x136591804c817f 0x9042348e3b16a1 0x11f409b84dd04b6) (w 0xbee01382fa8be7 0x24ca23fc47f06d1 0x160427d45f58a96 0x14662e3851889f7)) (q (w 0x373a2fbc2b90c09 0x170c0b946058ab2 0x187e12a890682e7 0x9ba2e0c5510b81) (w 0x155c34d426f8b0a 0x114e03184528c53 0x1d9a026c8cd0099 0x11f421c46479ae6))) (q (q (w 0x1e9c2c887728cd7 0xa1c1d1851c8b23 0xbd4087469b8536 0x39746a083d101be) (w 0x103437446a7871e 0x1b420585c30d5f 0x228235ec40d0dce 0x170c3ef46bf86d6)) (q (w 0x11e43e146c58fba 0xada23cc65b06a6 0x196e2d980a100c6 0xfec18688d9057d) (w 0x196c1b4806312a2 0xc3603680a10b66 0x1e1a32dc6b30dd1 0x1b2359c7850b86)))) (q (q (q (w 0x248c69686f78cb6 0x180432b84248e0f 0x25441af47238e1e 0x1bde3838a250dee) (w 0x1b43918b030445 0x383415e830d0142 0x289435e86f70262 0x88c036430d8e0e)) (q (w 0xfe01f80f48d7b 0x7c1118075055e 0x33c407d80f900da 0x344418680c51892) (w 0x2841a58c41099e 0x1bdc09882bd034e 0x1af2050c707144a 0x1bdc09880a11c22))) (q (q (w 0xda2050ca250e0e 0x3d6050806d083e 0x4c63c085c70f09 0x28403680f50cf5) (w 0x1b412c81f680db 0x34840f940a1823a 0x3d6036825908fa 0x282084c10900d9)) (q (w 0x254408480a181ea 0x7ce0368259058a 0x7de37485c50dc5 0x33a423a88d30689) (w 0x17143e887f500c6 0x42215ec5af0696 0x964162819b0762 0x2242186c06d17de))))) (q (q (q (q (w 0x96408e83ef1746 0x1b4237830d00a6 0xec6673806c861b 0x187c0848c3f0419) (w 0x1b412c88270142 0x1b418683b108de 0x11be237806c841b 0x11bc050826b00d9)) (q (w 0x30fc0f940a1861a 0x1b412c846f0142 0x3d408440a1861a 0x17940e08cb5055a) (w 0x964186820d0142 0x207c23a40a180da 0x26045f740f58aae 0xec40ef81e10212))) (q (q (w 0x1b4c036c0a100da 0x2584093892c8143 0x1b437a41098fce 0x153c12783bc824f) (w 0x7ce41c87de8383 0x1c22106c31b1055 0x1df212cc701171e 0x17fa135c7590ab2)) (q (w 0x1614385430d855e 0xb7c0dd43b18dfa 0xa96152833688df 0xcde20d84350001) (w 0x183a174c2e9078d 0x101219bca8f066e 0x37c44743c79822 0x383c3dd45e581c6)))) (q (q (q (w 0x1af62c3879c8c3f 0x128a37bc91f06ad 0x22f442282550942 0x22dc47588ff038e) (w 0x22f429988450986 0x3254205889f05a2 0xdf41bb44a1917a 0x1c8e20585ec8e0f)) (q (w 0xc8c47f81c7055a 0x16a445e8533105a 0xc3c47544a18942 0x22f444f84a11a42) (w 0x128633f8774861f 0x221a043c3a7010d 0x2b842c3830f0d5e 0x1a82187c30f110e))) (q (q (w 0x161c37445378a6e 0x14d416b467f8da2 0x1a8603685ec8a6b 0x1abe3dd85610fdd) (w 0x1f720ddc6590375 0x196618787850b26 0x9cc01c818b0205 0x6145e9403984ea)) (q (w 0xf7422f410385c6 0x62e2e586fb06f2 0x1bee1f4886d0029 0x158231cc46d0c71) (w 0x121a39cc06303aa 0x1e6a27fc30b09fe 0x3bc3cb87931706 0x11ec1f8842a8e7f))))))) (q (q (q (q (q (q (w 0x10aa1f8c41b09a2 0x46c1f8874589fe 0x325420f86e487e3 0x1d1e0cd819f0dcb) (w 0x28c0f7894b17f5 0x148c00986db0d9e 0x102c20f82450aea 0x67c64a88c307e2)) (q (w 0x764573806d0336 0x21243a3811b069a 0xa141c1831c8e93 0x64c36886db0512) (w 0x148c205860f083e 0x325446183f10aea 0x1d1c3a4819b033e 0x1aac44f431d8102))) (q (q (w 0x67c64a831d160a 0xc7620584170336 0xfc61fb863f06a9 0xd42355c3910636) (w 0x10bc52a47478636 0xc742ff474985be 0x1b408f82ad0586 0x11ee23d889e8e9b)) (q (w 0xaa3a7c53311fd 0x230c30780ef0c12 0x18260b585628057 0x71a3a8c06d0619) (w 0x17043f741c78e9e 0x1f2c3ff87d90fee 0xf3434b80b88e9f 0x183c03680ef127e)))) (q (q (q (w 0x664151828503ca 0xd2c1ce840b09ba 0xf0c05982a48ea7 0x106c3a9815505d2) (w 0xa2414284170736 0x102c0cc82a31782 0xa9620b88af083e 0xa94627834b0169)) (q (w 0x2d626c82a3023e 0x130c0bd804d1cc9 0x13620582a30836 0x10445b831d0225) (w 0x80a020c2a30836 0x69418e81bf0ae2 0x5d4144804100aa 0x47c62785ab09c6))) (q (q (w 0x13420f82a30836 0x315c11a4041816a 0x1b401784e319f6 0x275202acbc1050a) (w 0x72a089c1c900da 0x138c089823b01ee 0x44e0eb81d281ef 0x2f04076805501ed)) (q (w 0x1f5202ac289050a 0x1f743eb87c30e92 0x1f2207bc7db01db 0x3dc21287f903a6) (w 0x4441e686570d46 0x8ec6e9813b127e 0x138c06a81cb046a 0x314142860f01de))))) (q (q (q (q (w 0x1540eb8289008a 0x66420b8bc10736 0x2d402085a5033e 0xa8c20f840b009a) (w 0x15437786f900da 0x1042d2819f0332 0x102c20f82a30236 0x2aba020c0b5009a)) (q (w 0x2be43f3404d828a 0x230c0eb838303a6 0x3bc205860f0546 0x156040852300da) (w 0xa2406281130101 0x3bc151805510ce 0x1654434801100da 0x13444f405580da))) (q (q (w 0x102c20d804100aa 0x22dc18e8d288083 0x106c020898d098e 0x325401240418546) (w 0xb8c17581990216 0x1b4151804117a6 0x10603681b8804b 0x13612780a10d9d)) (q (w 0x1563cb89c113a5 0x16bc172812f08b5 0x2d64e580008143 0x3567118c85108d) (w 0x3de14385390511 0x17da088c25d1125 0x3522032c16900ca 0xcfc24c40a5814a)))) (q (q (q (w 0x370c2bc41138676 0x1dfc217877c8277 0x666647876682f7 0x27020d2c16b091d) (w 0x190c46781b3099e 0x1e5a0dfc12d03ae 0x6fc15a81c9899e 0x1aac3ca41bf85be)) (q (w 0x75c07783f3037e 0x12546db41bf85be 0x233c35183f7036a 0x4b4321863d0c7e) (w 0x125c3518db68397 0x72c1aa85f7079a 0x160c43441cb85be 0xcb211ac7950b1e))) (q (q (w 0x1e2c479839501be 0x214c25485208477 0xa961e58d40850f 0x1e4c630855707e1) (w 0xb8e3c681d701de 0xba611d805909ae 0x161c3b88b9b050d 0xc541f9886905d2)) (q (w 0x2e6c44742e987fa 0xc1748405072a 0x3bc07a81c885d3 0x5c40e4c1d70f1a) (w 0xa9219dc23b00b2 0xe3c57e85e51926 0x2f340d084aa854b 0x1dc403088cd0a2e)))))) (q (q (q (q (q (w 0x102c206879d0b0e 0xcec0238049080a 0x1af43b841a1854a 0xe54143840b067f) (w 0xcec17481a1111e 0x18e40b841a1854a 0x133c3cb89c106d6 0x1bc18783fb0f36)) (q (w 0xcec0d085e501ca 0x16411d82a50f1a 0x40d0c1d701de 0x17b40e4423b80e2) (w 0x155c0df875b0d96 0x1e3c1fd823b0f1a 0x1640d0806f11e6 0x1e4c00f800503ae))) (q (q (w 0x68637a802109ae 0xb8a0dfc38f15f9 0x1e3c3ca83910636 0x17a41da82308393) (w 0x115c21986691ace 0xefc30d83f71066 0xa1e14a8a9a8477 0x6360c68d650ac5)) (q (w 0xa1c39981f51975 0x23aa171c5330d36 0x27044e642e9916e 0x1a3427b433b8f2e) (w 0x183c08483e6872b 0x1bf42e087028213 0x19441bb43b58e02 0x12c10083848787)))) (q (q (q (w 0xc421f8c06d0632 0x254c6bb80950122 0xd2c01440958402 0x125426c8318892b) (w 0x1b426c8384892b 0x2341964495892a 0x160c1fa44978122 0x1b46b386ce8933)) (q (w 0x1b7436882910da6 0x84411544a98d92 0x159c5c78477173e 0x14942c085490b8e) (w 0x99c14942118976 0x189c10882150952 0x12ec25c86330c56 0xf3423281730d2e))) (q (q (w 0x171c36a86c90dba 0x160429285490bba 0x171c026856882e7 0x1a72026c5250a92) (w 0x15242e3804d0776 0x5ca026c5810dce 0xeec34e83e107be 0x16042a485c7009a)) (q (w 0x44d4404d8dce 0x10ac44d889f082e 0xe0c3184173851e 0xb7c26886de8423) (w 0x8562d78651068a 0x1b7c09684d50d99 0x8c403686cf09a2 0x134c36b82150c32))))) (q (q (q (q (w 0x16bc1a686e7049e 0x3bc03686cf0b66 0xc8c33d80a307a6 0x856077806d0d9e) (w 0x102c10a81730db1 0x1c2c200870482e7 0x2c40558660842b 0x37c0728bde8457)) (q (w 0xa22147cd410d4e 0xe3c5ea8bab1412 0x38c1c78a328527 0x21342a7828f0456) (w 0x156c04085550086 0x135c426428f844e 0xc146d343df844e 0x156c04080fd0456))) (q (q (w 0x21f0c54f044e 0x21342ad808109ba 0x15540218227051e 0x2147c54f0e12) (w 0xd2c2aa804307e6 0x210a23bc55b0102 0xe3c20883eb15b2 0x21342ac82670dbe)) (q (w 0x89c2ad808109a2 0x2208c5550086 0x156c040841109a6 0x2922208c5550086) (w 0x12ae40984a98b6e 0xe3c42184d90871 0x12e4255842a8973 0x156c040838f07d2)))) (q (q (q (w 0x213413385550086 0x156c0408001044e 0x298a255c5550086 0x156c04083e90a82) (w 0x213420885550086 0x1ee2021c4ab044e 0x41c46844ab80c6 0x15640b585b5183a)) (q (w 0x19dc34885e10aaa 0x27416b44b98d0e 0x1bc38b409d87ca 0x2182261c0fb0c92) (w 0x75c03681b914de 0x32341d585748a73 0x4c3ab86d08a83 0x14e412f825d186a))) (q (q (w 0x1b422b3c1d700da 0x159c0eb85390346 0x2c9461a41a38026 0x2094368456980da) (w 0x14e42b381a30ad2 0x1b420d1c01303ae 0x76462080131772 0x4c29c81d703b6)) (q (w 0x1df22b3c1d7058a 0x13543c0850d09be 0x4fc0408ad10146 0x68c3c28567048a) (w 0x1b42e580130eb2 0x1b40dc853903ae 0x208c490413f83ae 0xc64196860e8347)))))))) (q (q (q (q (q (q (q (w 0x14360ad8b8a865b 0x132a29ccd891105 0x7842418501099e 0x159e1468ad28997) (w 0x6cc6b2818d0752 0x15a61df88cf0362 0xa34122818d0461 0x15a40e682c3058a)) (q (w 0x19220c6c3bf0c36 0xf741894569819e 0x1b447e89ce8627 0x1b426f87408aeb) (w 0x165603689c28b1f 0x19442918ab906ed 0xf742a68051077a 0x169626b804b01de))) (q (q (w 0x1e322dac36b0e8d 0x91411b85a50b2a 0x1b43cd809f03ae 0x6404485cc846f) (w 0x233c1a28377036a 0x3c402883bf0ca2 0x366c3ca838502d6 0x75c077822709ae)) (q (w 0x163c22387890e32 0x1b43c68771028e 0x22626c87948033 0xc404f84dd0031) (w 0x2cc3c6854d07ba 0x306c11e81e500da 0x1e6c11b8a29024e 0x8f200cc13700da)))) (q (q (q (w 0x17cc09b825b1b92 0xfc07d40198032 0xfe03680548063 0x102c3c78d9b0b69) (w 0x1e743cb87950f16 0x19043c584d1007e 0x163c218868700a2 0x240c077801103ae)) (q (w 0x1b43ca83190f1a 0x8de4e0870e807f 0x17e40f583810a1d 0x1a1434086830b92) (w 0x63c0a784e9097a 0x14541808037002e 0xefc4678365036a 0xf9c4b083f71066))) (q (q (w 0x5e2178157067a 0x8ca01bc81f1339 0x6cc301887f13c2 0x63e23d891c829f) (w 0x1c920f5cd430cf1 0x1e0c708423d885e 0xa6c29c80530e9a 0x7ae0f580008603)) (q (w 0xd0c0fd873706f5 0x4ec2958438867b 0x1b40c78533038e 0x2f6c00843819afe) (w 0xa1c29d8ab28863 0x7740ed81d91c22 0x384214ec29b053a 0xb0c0ee81db176e))))) (q (q (q (q (w 0x5d40db447b8536 0x6de036829d08f6 0xb04161858b0bfd 0xa7608f829b00da) (w 0x6b425184a505c5 0x1b42998c950992 0xa841a6829d0536 0xa6c349829b00da)) (q (w 0x6b429c8284835b 0x1b422c41ad8536 0x6b40db829b0543 0xb0425f85fe85c7) (w 0x6dc14d806d05c6 0x28c3b441ad835a 0xe0c1ee87dc85c7 0x362a22cc34506ae))) (q (q (w 0x1b8423dc41910ba 0x28c10844a38fee 0x1bb41e9809b0102 0x3bc0368767049e) (w 0x129420587d6894b 0xb7c1348230894b 0x28c26887ed025a 0x26c3dc83d30102)) (q (w 0x16bc12784d30dda 0x3bc03687670b66 0x128c4b985c31c66 0x6b2134c7f7034e) (w 0x12f607787f70136 0x2bc46888cdb1125 0x1ff42e187fb1a4e 0x3bc3fb8269097a)))) (q (q (q (w 0x6b41f4830084d3 0x18741f48a44897b 0x30411944bf9a9a 0x7bc2d985af109e) (w 0x3554096860310fe 0x18c00884bf0fda 0x34440a8815b1a42 0xb1445582c10552)) (q (w 0x1ee4036876713d2 0x1ff427288a3184a 0x1d320a8c0ef0b8a 0x1c0c0a88cdb0852) (w 0x2d8407784bd0efe 0x17143fe84e51146 0x3054126415184d2 0x93603680f901f6))) (q (q (w 0x21cc438808d0179 0x1bcc134c06d049a 0x134c04d840b083e 0x5ac07781a70262) (w 0xe0c112413182a2 0x2c1403180110102 0x1de41858303123a 0x102c20b889f0852)) (q (w 0x30945b0877506c6 0x4c60a8816b0262 0x7f40ac829d1c21 0x131416082c3071a) (w 0x3bc03681310536 0x107432d413182c2 0x7f609883e9028a 0xb1214ecca101dd)))))) (q (q (q (q (q (w 0xa7411181e102ba 0x10a4077836915e2 0x192c1b6880682bb 0x38341c18b7f0ca6) (w 0x34e4051812d090a 0x19546938ce309a2 0x1b42d985af0b5a 0x7dc1b6c1cd01de)) (q (w 0xb1445582c10532 0x574077808107a6 0xe360b0813103fa 0x10740fb8af106d9) (w 0x7f40ae808107a6 0xb5c07781610262 0x4c40ae83ef074e 0x140423f41fd82c2))) (q (q (w 0x7f416182970afa 0x10a4077838d0ae6 0x4440b0813102ba 0x4c40b080ef02ba) (w 0x1da403186ae82bb 0x28c3b741fd8696 0x1b404085c5057a 0x22840fe42bd81de)) (q (w 0x3bc0368081057a 0xaf623387c083fb 0xe0c15e80630449 0x217436288f70022) (w 0x10e421583631046 0x21b40778d2709a2 0x2bc414e8222844b 0x25ec6db429d81de)))) (q (q (q (w 0x34e4217812d0146 0x16bc122825d174e 0xdb6077806d0b66 0xb145a787450afd) (w 0x2bc41b680ef0582 0xdb632a850301de 0x13441b681111a2d 0x5440b08225053a)) (q (w 0x21b40778af10262 0x21ec2ef422582ba 0x57443682250102 0xa760f581fa844b) (w 0x204215887506b2 0x7ec1b4436d86d2 0x1da20fdc42b0686 0x3bc036876f0b8a))) (q (q (w 0x7ec27681f68687 0x333c16a41fb86d2 0x323456785410856 0x1c2c16ac44f0656) (w 0x35fc02986bb052e 0x1c12195c0ef06d2 0xa5c19585c505aa 0x7ec6bf80530d76)) (q (w 0x3bc0ae822506d2 0xf4c436415d8262 0x19446db8b7f0eea 0x7ee30b86191066) (w 0x284172801b0ce9 0x7c40b2805f005a 0x8c411982470496 0x16cc2d780a303f6))))) (q (q (q (q (w 0x4b40b587730ef6 0x1acc32a86a90ef2 0x17ea00dc16b0efa 0x6c04083e910f6) (w 0x1e0432a84d102f6 0x34d471986b30b8a 0x3bc036813102ba 0x1faa00dc15102d6)) (q (w 0x1c12016c7e50b8a 0x1812050c70b0b8a 0x34e2098c48f1036 0x86467184d10af6) (w 0x1b42d985af048a 0x7840e681e50036 0x1db20a8c0ef03be 0xb020aec76f0b86))) (q (q (w 0xdb20a8c0ef02a2 0x5961b483af07d2 0x21920fdc4dd010d 0x896036839f1356) (w 0x1c40fd88af112d 0xa2404980e1021a 0x8bc2e282e283f7 0x180c32b887f0e4e)) (q (w 0x110403181b10c02 0x2042d985af03f6 0x2b3c062806d02ca 0x894644828901a2) (w 0x91423f80a10326 0xd0c1b480ef0582 0x54400d81e5039a 0x4e450a820882cb)))) (q (q (q (w 0x69c10380ef00da 0x17fa0fdc16502a2 0xb56077824780da 0x4e41f4880f0065) (w 0x6b4595821d040e 0x544077806d03f6 0x12f416a403382ca 0xcc1608219044a)) (q (w 0x3ba019c16501de 0xce01981518586 0x5966c58c331745 0x7ee3fa85c50fdd) (w 0x760af801d05ed 0xb1435d82970449 0xda410d80ef193e 0x100a0afc0330142))) (q (q (w 0x81a10ecd210cd6 0x24c07c8733193e 0xa6c1568b6f011e 0x86c077806d02be) (w 0x874103415f8066 0x24c04b80f90e66 0xa6c5b78209011e 0x3bc15d821b00da)) (q (w 0x81e019815f0336 0x86c07781651121 0xb5614c81f6843b 0xaec1038369043a) (w 0x57e01980ef02be 0xa6414b8d2706bd 0x1b432a85030412 0x57c019821b01de))))))) (q (q (q (q (q (q (w 0x87607c8850840f 0x1b45b7809705cd 0xaee07784d10872 0x576077806d02b9) (w 0x2f426982930001 0x214407c80fb003e 0xaec13d827d040a 0x134421c803300da)) (q (w 0x57e103815f01de 0x82c13e808f0439 0x1b4103815f0412 0x57e019821b01de) (w 0x24c157808f0d71 0x1b4019829b16de 0x213a019c15f01de 0x229c43f848f15b6))) (q (q (w 0x7bc13986230c42 0x24e09680ef0b5a 0x24c0afcc550021 0x10e4019801b02ba) (w 0x24c4864207888e 0x1b4103865504be 0x24e077828d0036 0x24c359825f0bf9)) (q (w 0x3bc16280ef043e 0xa6412f835e8127 0x24c1628295052e 0x1f4c23c420781de) (w 0x3f407282f3159e 0x214415e887101f2 0x21fc3208231013e 0x31540da86030c0e)))) (q (q (q (w 0x4b426982bd00c6 0xb14122820702ba 0x111c21c80930532 0x69c07785b30b5e) (w 0x1fca049c0330036 0x1344103c7f50b86 0x349c2688d388413 0x3bc14b82950412)) (q (w 0x87e4fa80ee843b 0xaac28084811a71 0x1d1c36f84ad06c6 0x134c3db806312ca) (w 0x188c31f8993043e 0x1aa40f787d504e6 0x13443be87650fda 0x3bc03685ad0caa))) (q (q (w 0x24c10e828d0036 0x8740498208843b 0x9740c3409382a2 0x24c0ef81e11a72) (w 0x338a0c3c0ef09a2 0x24c0c3812d1652 0x1d7a104c0ef00da 0x127c3b1831b09a6)) (q (w 0x16b43b381990d52 0x66632a80ef00da 0x44468b81771c19 0x7e210ec0ef090a) (w 0x16f20fcc0ef04ba 0x7e439d8c410b2e 0x126c23584d3043a 0x19542d6842f0262))))) (q (q (q (q (w 0x16cc0d786011332 0x26640cc84a3030e 0x134410481af0c02 0x77c0f084e50b66) (w 0x6c0778093039a 0x1ff42e187fa8263 0x440008080830f 0x5dc1aa842f05be)) (q (w 0x420ccc3f30636 0xdf421781f98a42 0xf4c040846f1b6e 0x208c204842b1242) (w 0xaf403181990d8a 0x1934351864109a6 0x180430186071332 0x16bc21c8207091e))) (q (q (w 0x57400d81cd0066 0x134409881870126 0x102c0d682688127 0x134c37c841f0136) (w 0x4c604981a701de 0x126a0aeca4101dd 0x4b421781b512e2 0xd7a0c3c5b30b5a)) (q (w 0x2e1420f815103be 0x54404984f901de 0x13942528d908333 0x81e0778093069a) (w 0x266410389650df9 0x16cc26081b10c02 0x44098834b0036 0x26c1344207895a)))) (q (q (q (w 0x6641a58207083e 0x7340d38033106a 0x24c0988151098e 0x18c5f9420781de) (w 0x81c3bf87790636 0x5440e688350816 0x16cc2d684ad098e 0x24c019801b034e)) (q (w 0x2dac2a141318262 0xd3407784170b56 0x4c40cc809301de 0xab4154835e8263) (w 0x24c0988199855e 0x120c280413181de 0x105c2be889f10ba 0x3bc049813103c2))) (q (q (w 0x42049c13102ba 0x1b413141318272 0x33920aec15901de 0x14f42b8842b063a) (w 0xb040ac822102ba 0x69c07781511656 0x11fc160415d8126 0x2820f0c09301de)) (q (w 0x17143fb42078126 0x49411842098ffa 0x1e1c0518279020a 0x8762d985af0b5a) (w 0x17142cc82770f01 0x10b418f849b043a 0x93406283a30a42 0x20416382e1040e)))))) (q (q (q (q (q (w 0x11040f583530886 0xd8c1d58b33115e 0x16b42b8856f0856 0xda40168343034e) (w 0x18044cc88890412 0x624320860310fe 0x64c14282c1048a 0x6c4303803303c2)) (q (w 0x57400d85b3039a 0x412103c0ef0126 0xb84118822f024a 0x16cc2d782e3043b) (w 0xcf210fc0ef00da 0x9a61f4842b1016 0xd4c16c821f0102 0xd2c3c088a10fb2))) (q (q (w 0x9a61348368843f 0x9a404080a30439 0xad43c381f305b2 0xb2418d821f0b8a) (w 0xd0c1b485b30b5e 0xd2c0498209005a 0x127427588a0843b 0x87210fc5ad06a2)) (q (w 0x82400d821f063e 0x139c3c0421f8126 0x441b2884f030e 0x10e40fd851b025a) (w 0x81c10f844109ba 0x64c14282c1048a 0x1a8c32081e10312 0x180c303899910fe)))) (q (q (q (w 0x16bc0e681b10c02 0xd0c019801b0b66 0x24c0ae820901de 0x3ba0aec0ef0586) (w 0x7b4556418785aa 0x4040c3878103de 0x1ea41a1812d0256 0xb543c041e1863e)) (q (w 0x127424d81e104e6 0xa3400d80ef0b5a 0x266444484410412 0x24c0c341e18126) (w 0x17ac01d8b78830f 0x9cc2e7810503de 0x61c3c08c1d04ee 0x1ea440181e1096e))) (q (q (w 0x574146801b0b5a 0x4940808209005a 0x4b40fd84dd0256 0x266444480930686) (w 0x61e08282728077 0xac20f0c86b03ed 0x61c0c489f7081a 0xc7c0f981e104ce)) (q (w 0x7541b587af0886 0x16b4444803b0b8a 0x6c0d380ef0b66 0x824016815d051a) (w 0x1374220812b024a 0x24c1a1812d03f6 0x3bc51e821c805b 0xb540498209063e))))) (q (q (q (q (w 0x7540e788a106a2 0x184c31d81b1039a 0x3bc2d9802d0c02 0x1374220815d0036) (w 0x24c1a1812d03f6 0xee2e287d8805b 0x61e104831b03e6 0xdf4216850703f1)) (q (w 0x27dc290850c83c3 0x110426e843915ce 0xdf40f0849f030e 0x16bc2d6895b06ee) (w 0x8241a18033034e 0xf4c32686011332 0x6d430183e90102 0x3bc162801b0b66))) (q (q (w 0xb421583ef0cf2 0xd0a0c3c09306d2 0x9140c341ed8146 0xfa404081ed0462) (w 0xd0c1b485af0856 0x6d4301887f0126 0x61e016801b0b66 0x15e443a853516ad)) (q (w 0x914619881301de 0xda42d985af0462 0x21d44eb41f38686 0x2041f489fd10b6) (w 0x61c0f9809f03da 0xb40da860310fe 0x24c1b4801b0b66 0x242c3368d20805b)))) (q (q (q (w 0x73400e861c830f 0x16cc0da81b10246 0x9cc0f786ce803b 0x44077806d0b5a) (w 0x2dfc5a4877883e7 0x19340f987590146 0x7430086031112 0xfa41f780110102)) (q (w 0x97c6a6818707a6 0xa34019801b00da 0x57401682af0536 0xd4a00ec4dd01de) (w 0x18740d882d909de 0x188c09188a70c7e 0x440f782730922 0x2e9c6888d171216))) (q (q (w 0x746208dbf1bb6 0x1b42d985ad09ba 0xa3404980330036 0xb415482ad0536) (w 0x124200ec0ef02ba 0x344469c81ef025a 0x20a0c3cc41174e 0x16cc0da81b103aa)) (q (w 0x24c00d80ef00da 0x126c2738604836b 0x1dfc3ac817b0efa 0x266435181f30f02) (w 0x6d430086031112 0x7421c890b0022 0xcc00d806d0b5a 0xabc14d828d0126))))))))) (q (q (q (q (q (q (q (q (w 0x76077815d005a 0x242c0088c9b030d 0xa34019806d0872 0xb415482ad0536) (w 0x61e00e80ef02ba 0x740c3847d06bd 0xb415482ad055e 0xabc33d80ef02ba)) (q (w 0x24c077815d005a 0xb620f867a803b 0xb020aec09306d2 0x61e0ae80ef04be) (w 0x6d62608c250141 0x18c220865f112d 0x14c2bb81b50b4e 0x7402c809302b6))) (q (q (w 0xb140ae80ef04be 0x574077825f030e 0x3bc1ed8c48830f 0x2840c3815d0126) (w 0x11fc57341f38126 0x914573420781de 0x9e4310887f1a12 0x2af4485801103de)) (q (w 0xf6c7088c41174e 0x3f4062809f040e 0x16b40c381f301f6 0x6c0d380ef00da) (w 0x7402c80930066 0x15c4595401b82ba 0x3bc156874d0586 0xdcc04388ae8067)))) (q (q (q (w 0x1102043c4dd112e 0x2254019808700c6 0x7402c809301de 0x24c0da801b02ba) (w 0x5ca00dc15d003a 0x5640f1831d083e 0xce29d8de2803b 0x3bc15682a9057d)) (q (w 0x24e02980ee810f 0x1e1a0aec5e31149 0x1f7a0b9c7810b8a 0x174c0a5403b8076) (w 0x4ac06480c702c6 0x8cc13a827317f6 0x186c2f08961051a 0x192c08382cd0582))) (q (q (w 0x2dfc21182450ca6 0x16cc2d785ad0422 0x78a063c1ef01de 0x3bc16288ab0126) (w 0xd0c06383d3034e 0xb0c0cf89ba8127 0x9e4146831502c2 0x3bc2d689950726)) (q (w 0x932063c1ef0a06 0x3140fb80a109da 0x184c32e8889018e 0x91423f822f0c32) (w 0x16cc2d781ef0126 0xd0c00d81a701de 0x1582049c1ed075e 0x73426b81fb0d7e))))) (q (q (q (q (w 0x3bc15582c300c6 0x11fc0fb83430036 0x28600d84d90882 0x14dc1f78437090d) (w 0x3bc08e874b1afe 0xf4c26b81fc818f 0x31c35d80530193 0x28445582c5039a)) (q (w 0x24c00884d90882 0xec00d80ef075e 0x540f58b448127 0x135c21584d90a8a) (w 0x1bdc574401587d2 0x136422040a185be 0x6c2d7846b0142 0x2d3c2bf40a18686))) (q (q (w 0x186c11882450582 0x110416f83570ca6 0x16cc2d780a109b2 0x3bc00d80150102) (w 0x7f2050c343025a 0x8c412282c5039a 0x136432984410c36 0x4b405083d316fe)) (q (w 0xd0c2d985af03f6 0x204008838303da 0x135c077801b002a 0x32201dc03b0036) (w 0x1aec1628053039a 0x6c077829708fe 0x185c09688a88143 0x18c26b822f03f6)))) (q (q (q (w 0x734122828503ca 0x28416182c10a72 0xec06384d90882 0x2040f6809302e6) (w 0x16cc2d78343002a 0x71a00ac01b01de 0x31c2958b610852 0x5201dc0ef0a66)) (q (w 0x344c73240938646 0x24c02988750016 0x544fb801b0076 0x2312005c0ef034e) (w 0x69c077800b0b52 0x74161400b802a 0x69c00582ad112a 0x7da005c0ef002a))) (q (q (w 0x133c005840b081a 0x133c1b4400b8036 0x54200ac01b0016 0x6a00ec0ef0552) (w 0xdf41e1403b899e 0x69c01d8a148127 0x17fa00ec015003a 0x1b4005801d010e)) (q (w 0xee00d84cf01de 0x98c01d88ab0445 0x2c077806d003a 0xee05880f8803b) (w 0x3ba043c1a70541 0x47400a867b0ea2 0x6c267800b003a 0x5440ee802c8017)))))) (q (q (q (q (q (w 0x3bc2d9800b07f6 0x2a1412e8084802b 0x2c1fd801516b6 0x3ba00dc0ef0b66) (w 0x16cc00583fb11b2 0x74191801a803b 0x76c1af4015802a 0xab42d9800b07f6)) (q (w 0x3bc00a82a9055e 0x3bc0cc80148037 0x7400d8c9e803b 0x135433d401b81de) (w 0xfec00d8015055e 0x5607785b30016 0x1aec23f8bb903ed 0xfec0ee81db03b2))) (q (q (w 0x5407785b30016 0x1d5c00a81f68037 0x2c1fd82c508fe 0x5600a80ef0b66) (w 0x542d9800b056d 0x18c3af400b8036 0xdac39c401580da 0x7607087088037)) (q (w 0x269433080ad01a9 0x213471188470402 0x2160d3858e805b 0x138400e84df0059) (w 0x214147876c803b 0x213430a8e22805b 0x83200ec01d005a 0x2c3fd87dd1bca)))) (q (q (q (w 0x2163248708805b 0x214c384806f01f5 0x1e6a042c28b010a 0x21458c80a180da) (w 0x1f3a056c289000a 0x25c5e885c11906 0x443f980ad0cc2 0x741e68697010a)) (q (w 0x1f7200ec00b03ca 0x25c3fd801d066a 0x136c27080ad0cc2 0x144c5d486e6803b) (w 0x6e4042801d0c1e 0x76056866103fe 0x21400e80a11701 0x760bf84df0516))) (q (q (w 0x74384806f0be1 0x106020879a803b 0x2161b584d51001 0xa3c042897d0059) (w 0x19843cd806d0eda 0x1cc03780690f7e 0x76020801d00b2 0x1402588530631)) (q (w 0x74384402d8012 0x21662f8e048083 0x1fda050c00b0729 0x2b7c1a840ad8c6e) (w 0x3260318774818f 0x3be12380d58536 0x372c64480011681 0x3ba0a5c1ad00da))))) (q (q (q (q (w 0xb040ac8e110b16 0x32603680d50192 0x20206ac0630e3d 0x2c41d480ef8ab6) (w 0x35407e800b013e 0x374070828503ca 0x91415c805901ee 0x2d046448a8f0582)) (q (w 0x18c68b40d580da 0x546e580d482a3 0x7bc0d5858881ab 0x2c15c83f90aaa) (w 0x99c06480d482b3 0x3260a884c1052e 0x1eea0a8c0631a31 0x2a74078417380c6))) (q (q (w 0x5ac28a8125020a 0x130402c87751bae 0x1ee43da879f0572 0x324005805b00be) (w 0x62408d81cd00c6 0x352064c11f002a 0x155400881390236 0x47c00a80c907c2)) (q (w 0x77c0cd84c100b2 0x233c09281ae81ab 0x5ac15c86910972 0x27341b183d882ff) (w 0x1f0406a877502fe 0x5cc0c481cd0f72 0x4409c855b0102 0x5406483e10aaa)))) (q (q (q (w 0x77c0cd84c100b2 0x27c0ac40c980c6 0x16407d80fd018a 0x1dd4125810481ab) (w 0x8cc11881e5050a 0x62403684d702a2 0x17c3da879f0572 0x102c250405b80b6)) (q (w 0x16143e041399c6e 0x32240a58e1d02b3 0x66c0c9811b023e 0xefc09c80630982) (w 0x18c00a82b90c36 0x299402d411b8016 0x66c0c980590236 0x18c06484c1002a))) (q (q (w 0x5426b8810802b 0x5603680c900c6 0x4202dc38f0021 0x147400840c98a36) (w 0x4e621b80108237 0x420a5c5030879 0x140c10541738a2e 0x61e281839a82ff)) (q (w 0x15aa0c4c5330021 0x2c2b241938016 0x66e00584f48333 0x168a0cfc00b09e1) (w 0x2c27941b58016 0x77e005859e838f 0x420f6c00b0b41 0x81400841f38402))))))) (q (q (q (q (q (q (w 0x7ee00584f683ef 0x10ea0fec5031205 0x254c00841ff8a06 0x81600583a88403) (w 0xee2103c6cb0021 0x2c1dd42098016 0x83600583bc8417 0xf32108c00b077d)) (q (w 0x2c1f3421d8016 0x88e00583f4843f 0x27ba131c00b07ed 0x23dc00842698016) (w 0x9d654c801084e7 0xc2213bcb5d0021 0x140c54842798a06 0xa4e395801084f7))) (q (q (w 0x42154c00b0d85 0x2f7400842af97be 0xade5de80108563 0x105215dc50317d5) (w 0x2c4c842bd8016 0xb564858010857f 0x42173cc5d0021 0x2eac00842f7936e)) (q (w 0xc7651480108613 0x348a195cb0f0021 0x140c68243438016 0xdb65ea801086d3) (w 0x421c6cd0f0021 0x421c7c00b08e2 0x3504008439394b6 0xe6e2818b88872b)))) (q (q (q (w 0x129a1cfc5031375 0x35dc00843a78016 0xeae00585148753 0x157a1d7c00b1b49) (w 0x2c2b143b98016 0x32e28180ca8777 0x16721dec503127d 0x140c71a43bf8016)) (q (w 0xf6e0058452879b 0x421f0c5031bf9 0xb3c0084327864e 0xf9e2818b96859f) (w 0x277a1f7c00b0bd1 0x140c29f43f58a06 0xbce28182f287ef 0x420e2c5030389))) (q (q (w 0x140c32243f98a12 0x108e3338010882b 0x17da000c0010021 0x2c05f44298016) (w 0x10de28f8010817f 0x5021d9c3b30021 0x302400841418a06 0x65e0cb80108877)) (q (w 0x74a0fac1f50021 0x140c30e41d38016 0x110630a8010887b 0x42223c5031add) (w 0x140c5a0444f9bd2 0x119e005872e88a7 0x42238cd8d0021 0x100c008447d8d32))))) (q (q (q (q (w 0x11fe35880108807 0x55a22fc00b08bd 0x113400841578016 0x11262818448889b) (w 0xffa240c00b1109 0x2c31443ff8016 0x2c28182f88907 0xa6014801085f3)) (q (w 0x1ef205cc5030171 0x140c09e44858a06 0xc461888010827b 0x2c72243c00b10f9) (w 0x140c5ba44918a06 0x127e281860e893b 0x26218cc5030631 0xbac00840998016))) (q (q (w 0x128e00587e685d7 0xf1a07ac00b01e9 0x140c3a743c78a06 0xae281802a894b) (w 0x4205ac0b50021 0x40c00840f781ee 0x62e005818a8207 0x2c02078c00b01e1)) (q (w 0x2c12c44a78016 0x70600581c084b3 0x42032c00b00c9 0xa1c00842e985d2) (w 0x12e60058608850f 0x72a04ec09d0021 0x68400841cb8016 0x140c00581088343)))) (q (q (q (w 0x12f645a80108213 0x203a0c6c00b0319 0x4ec00844bf8a06 0xcb6281832c8277) (w 0x126204ac0950021 0xa9400844998016 0x6fe0df8010854b 0x4211dc00b0475)) (q (w 0x140c01f40198032 0x5e0058016807f 0x42005c00b006d 0x7ac0084037831e) (w 0x7ae281833c831f 0x4219ec3810021 0x20342ec40118066 0xe060378be48067))) (q (q (w 0x2c5414d88cb11d9 0x1d1c0a9888a898b 0x8141b5864103ca 0x3c38f86350446) (w 0x1c4c06d854f049e 0x740dc8877013e 0x3e402c806900e6 0x136c036838101f6)) (q (w 0x10aa00ec4c509aa 0x741f48875053a 0xe9443784d5098a 0xe041d2401d8702) (w 0x1ce02d833480d3 0x21dc1c0801d111d 0x35b2034c0690c92 0x1edc3dc8263085e)))))) (q (q (q (q (q (w 0x6d20a9c3cd073a 0x264c13141b991b6 0x15242368364853b 0x1df4302875886cb) (w 0x7bc09e439d8efe 0x1d6a1e6cdcd0eb6 0x13163c987950c0a 0x832078c1ef01e1)) (q (w 0x131e08d884b0a46 0x154c5bf864d0439 0x13ae235843c89cf 0x11941228aeb0d69) (w 0x362c3b7876d0732 0x21841e98813083e 0x79408d44ef8d9e 0x2e3435681b489e3))) (q (q (w 0x212c3b4820b041a 0x204c63d82fd0996 0x1d743888ba3083a 0x1b3c42b876f10c2) (w 0x6d63b6814707a6 0x20a444084d70ecd 0x1a7434388570ede 0x327c0da44cb8d5a)) (q (w 0xa345dd82ab048a 0x16143ad82c3058a 0x1dbc367840d0ec6 0x13743b241b590ae) (w 0xaae3b6886101a6 0x1ec38781b90c01 0x12bc0f4875f0556 0x71a0dcc8570ede)))) (q (q (q (w 0x82c1b78687171a 0x213414080d308da 0x6e43b384d70eca 0x51c0ed87590e7a) (w 0x17fc1468bbb0532 0x21843ae87110eda 0x10343b1858507a6 0x73442b876f0d9e)) (q (w 0x1d6c0da8ce30ed2 0x2e8a069c6cf1a96 0x3d20a3c42b04f2 0x20439e80150b0a) (w 0x416e87570ec6 0x1064130840d09da 0x135c3b2842b09fe 0x2e9c3b78861028e))) (q (q (w 0x215c36780d30e36 0x129c18589e4828f 0x27343448ba311b6 0x51c3b3864706c6) (w 0x215c21581cd0ede 0x1da20a3c0d30d9e 0x51e367814708f6 0x11940ed80010499)) (q (w 0x17fc1468bbb01e6 0x2e8c20683730eb6 0x1bc40a3842b0eda 0x1b3c42b876f10c2) (w 0x82c26540f381a6 0x9140008b711096 0xb0c14682c508ca 0xdcc3b185850eb6))))) (q (q (q (q (w 0x10ac5d1840d06c6 0x1b3c42b876f10c2 0x51e07980d30eda 0x2eea0dac8150d9d) (w 0x1b3c3ad82c3193e 0x3cc0da8769028e 0xa9c16140d381a6 0x9ec5b8839881e7)) (q (w 0x21842158ba3081a 0x1db412288570ede 0x1b3c15382c104ba 0x51e27780d30eb6) (w 0x2ee4110821905ce 0x46a0dac0d30d9e 0x6d4672892118d2 0x88420e80570832))) (q (q (w 0x4743678bb90432 0x1d6c0a380d3023e 0x15c079875a80af 0x1b3c20680d30d9e) (w 0x137c1fd40578de2 0xdcc49040d38c22 0x2079cba3083a 0xa6407b411d881a)) (q (w 0x51e2088dfe81ef 0xefa0dac0630771 0x1641dc41b9818a 0x76e0908156838f) (w 0x200ec01d0359 0x1ec387422189b2 0x106c13d892080f7 0x139a12ec89f0816)))) (q (q (q (w 0x28c2aa82050186 0x6b4368801303de 0x1b442b825d0102 0x102c36d8849093e) (w 0x52c2344261883e 0x127c0d083908297 0x114421e87928503 0x19042358033056a)) (q (w 0x84411180a1119e 0x1d0427289c103ae 0x39417942a786d6 0x8410381fd139e) (w 0x135c39f42ab803e 0x1a1c1518c5304ae 0xd440b0890f1912 0x273c1e383150886))) (q (q (w 0x1604072879d12aa 0xaac153849f0632 0x7c02c81d7040e 0x13944e080210046) (w 0x23cc1b58c570e82 0x7c589828084af 0x5cc4d880a08503 0x6fc19a8a8b118e)) (q (w 0xc1a581d701ca 0x23cc1b580210046 0xa041dc87930342 0x13944e080590eb6) (w 0x98a0b9cc570e82 0x1e3c3a3863f08ee 0x75c0d0879502e6 0x1d6c479836b00b2)))))))) (q (q (q (q (q (q (w 0x13ac05041738502 0xee43c981730aaa 0x1640eb875b0502 0x13944e080210046) (w 0x23cc1b58c570e82 0x8c12b82408047 0xe7a010c01f0042 0x1a1c01f819b095a)) (q (w 0x127c07a820b0f26 0x110420a878d03fa 0x23f41a581d70aea 0x135c3ca402386d6) (w 0x6c40cd83510926 0x88c46786870c82 0x27040eb82110416 0xfe1b5874109ca))) (q (q (w 0x1e3a050c4d70469 0x155446382a508ee 0x8c3ad80a1007e 0x12402384e51382) (w 0x315c3a08021111e 0x8d201fc05911e6 0x12445ec879b0876 0x53c236809f0516)) (q (w 0x4b41dc878d017e 0xfc3c985590036 0x11c4e080230eb6 0x8444788fd0092) (w 0x315c47987410696 0x8602c81d709ca 0x10c4211808f0729 0x148c2784023855e)))) (q (q (q (w 0x28634b821c807f 0x53e06f80e30e2d 0x5ce4d788db043d 0xb0a0dfc49f09cd) (w 0x1f3411141d78532 0x2ee09380ba83fb 0xd8211ac04304d5 0x9061c588af07fa)) (q (w 0x27b412bc95d06c1 0x7c05b42418482 0xf1409380910482 0x49c1ea84d90176) (w 0xf0421540b78122 0xff412b40bb93da 0xc038802706c2 0x27b405b80bb076e))) (q (q (w 0xc9427e402789b2 0xd82038c06d065e 0x137417d807111e6 0x2441a5842b175a) (w 0x9c05980af00da 0x322013c9ed016e 0x7bc27d407183ca 0x2ee0c38000816f)) (q (w 0xeac10881511791 0x5460518d968193 0xa340c3c0c50971 0x95e20982e88483) (w 0x55a063c0c706a5 0xb34164846102d6 0x1dcc009848d0b22 0x29ec01382f082af))))) (q (q (q (q (w 0xb342c6898284d7 0x2862c680a10596 0xb24140c06306a9 0x4b422d86730c82) (w 0x156416382cd0e86 0x1e7a151c4d10f4a 0xa8e26a82a309a6 0xa9616682c70c49)) (q (w 0xa9e16482c70501 0x103c2098b4d086d 0xa92157c0010557 0x1e9c26b87a50ab2) (w 0x18f44cc86a313f2 0x1ea416682c90c76 0x160c14e42dd8546 0x1e943d3855913f2))) (q (q (w 0xb3416484dd09b2 0xa7615187a90572 0xb7414e82810f3d 0xa0214ec2c9058e) (w 0xba613182dd8c7e 0xcda178c2c9058e 0xa943d284d70816 0x18f435182b905e2)) (q (w 0xabc3d642a7854e 0x15642aa854f0f4a 0x12f2153c34b054e 0x27c3d6883107a6) (w 0xc2411984030a46 0x12c19b81e500b6 0x19d4419861b04c6 0x156409682a5057a)))) (q (q (q (w 0x13643d284390f4e 0x6b4153879f09ba 0xb34163829d0f5e 0x1e2415187a90572) (w 0x7a43d7429d8e86 0x1dcc26b87a7055e 0x15542a787ad0696 0xa8c3d4829d046a)) (q (w 0xba2153c2270e86 0xb2416387a30b26 0x19cc3208280855f 0x8c09c87a5054a) (w 0x89c16482c7055e 0x1e9c3b987430572 0x28414e82a702ae 0x1dcc3a182b9054e))) (q (q (w 0x28c0fe40a1853a 0x1d0c15c82cb058e 0x4e605087a10ab6 0x1e842ad82c70625) (w 0xa0416e864e8503 0x28409c830f0f5a 0xa743a182c9058e 0x55c26c87a68143)) (q (w 0x4e6050879f053a 0xa3c3d083e904d5 0xa7411382350ab6 0x28609c80a10f3e) (w 0xdac1a7413989c2 0xb1c131863f02af 0x4c09c879f0592 0x1eba009c2a30f52)))))) (q (q (q (q (q (w 0x164c2c387a30816 0x55a009c7730026 0x1ea416482c70c82 0x4e609c879f0546) (w 0x27e43d384db0141 0xa8c3d482cd0592 0x1e2209cc1390cfa 0x4c09c87af036e)) (q (w 0x137c05040138142 0x4e00985590f4a 0x4c3ae806d0f11 0x139c2918b2e8027) (w 0x2862aa84a3040a 0x1e72015c02b0f19 0x2c438541398b02 0x16041ae83e0836f))) (q (q (w 0x3e43854281893e 0x1e72140c2810b02 0xa8e2c0829d80da 0x124404784bf02a9) (w 0xa8c1f0828b174a 0xd7418c849f0652 0x5562c0849f07c2 0xa8c07482bb0271)) (q (w 0x127c1f081551312 0xbbc0db83ce81d3 0x223451d838b05ae 0x5544c4858101d2) (w 0x3a60a2849f07c2 0x55418c8347073d 0x2ac44640e981d2 0x1c2c14081398162)))) (q (q (q (w 0xc641f080e90302 0x127c00040e98b02 0x1b43cb415589b2 0x6de23681928303) (w 0x4040838db50e51 0xa06009862c8203 0x1da20aac155190d 0x1d407d41818302)) (q (w 0x88c32080c68547 0x33cc37140c7827e 0xc842f581da854b 0x73c3fb85cf020a) (w 0x4ac09281b109ae 0x79c6b28083025a 0x1cc4684822f0462 0x186c46787690fca))) (q (q (w 0x4c09f85930422 0x93c27688008107 0x3ec1fd80590106 0x156c2dd87d9062e) (w 0x2a43b480ab0f96 0x4fc152809f011a 0x4840bb40838dc6 0xa04471816f0bd6)) (q (w 0x135c06387f706ce 0x117c16d861f06fe 0x1cc45bf834506ee 0x88c32887bb0fca) (w 0x1f642c982631326 0x31a090c13f0026 0xf741eb8801042e 0xb8c07d80590242))))) (q (q (q (q (w 0x1cc403f8c390f96 0x16ec3ec85930fca 0x89c06680830f76 0x156c61c87ca80ff) (w 0x99203fc18100fe 0x1b8a041c2d50656 0x4b40a8407f80fe 0x29dc3cb40c7827e)) (q (w 0x37437189a3011e 0x248203fc07f0f02 0x5540d640cd8836 0x6ca090cdb90bde) (w 0x4fc0d8412b827e 0x60609f81ae82ab 0x8b20d7c13f0461 0x4fc11941b1827e))) (q (q (w 0x73e09f83988367 0x8220edc13f0409 0x4fc10541e7827e 0x82609f820c840b) (w 0x872105c13f0421 0x4fc10f420d827e 0x85e09f82228423 0x9a210ec13f04c5)) (q (w 0x4c2ea421f827e 0x8b600986328447 0xaa2117c0130b91 0x4fc1fd4231827e) (w 0x98e09f84008467 0xd2132c13f0579 0x119201ac13f0026 0x4fc1c74269827e)))) (q (q (q (w 0xa9609f84888503 0x412153c13f0a21 0x4c6b241058026 0xabe09f83aa8553) (w 0xf6a15cc13f0a31 0x4c6d842bd827e 0xb2609f83ee858f 0x218a0e9c13f03a5)) (q (w 0x4fc22f42cb827e 0xb6e09f83fe859b 0xbe216ec13f0905 0x4fc04c42e3827e) (w 0x3d609f80f48133 0x2920e0c13f0381 0x4fc0e540a5827e 0x42609f81088397))) (q (w 0x13210ac13f0429 0x4fc0c6404d827e 0x4fc24c418d8026 0x8ee09f823a85d3) (w 0x4e009813f002d 0xca005c13f0015 0x17827e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119861197521010),(3,98967590600839),(5,36876591411782778559782982),(6,98967590600851),(7,1053922586415644778),(8,9335133493863415980146),(9,11327998195403995034260151152720303148608314982434),(10,7600927850414807048207),(11,11142698207314119540750),(12,1040432130579161202),(13,4169428079254035685423),(14,1139516821147607199),(16,7084391984855759577201),(17,8338914727845095194738),(18,139100771770541),(19,14161666199),(20,102816619053134),(21,579421832738861276574572331034),(22,128655411011707),(23,1121499123834839191),(24,56826155065912769400422539),(26,411077715827796721407849408258558233034758),(27,1139547610426310770),(28,427414925729817454208058675220165660360744),(29,118208171556999),(30,131955892535496),(31,115456573587507),(32,1116995523670302840),(33,126451823632439),(37,15704932475),(38,1116978477884399729),(39,16711803072),(40,235308374245494),(41,136903694753961),(42,111230030706461119770910767),(43,1490998),(45,120410953375858),(46,55497439296893703018447289698933604386),(48,1058448728715944075),(50,36876037883342183842832395),(52,118210050777247),(54,1581239),(56,134155586125875),(57,70730241089747271422132338),(61,11142315350214878560303),(63,131952066846832),(64,1753174),(65,76472896883739457244954738),(66,9187347838004714782877),(67,1117024661936767023),(68,13893107818),(73,15828256739641262792726),(74,8338910223695779127410),(76,1927679194684670070),(77,16980517079),(78,75264155635162102235725938),(80,41374696107530867356059210439863975958),(82,93696104843580763359461395),(86,9150666053128802877545),(90,968387183139569778),(91,111830250545370408382062647),(92,916146359718113035517862764594),(93,8043748806619643363474),(95,8855301903688946540582),(99,93696215663680985468690479),(100,4665464295146696103659582926479402),(101,136353804116083),(102,16980304080),(105,7342804242603155848208921638977595),(106,48059302853181891257163791),(109,9298212935736029659259),(115,8634062628076712738963),(116,138552894513267),(117,1794206),(118,59487983428382150590640564383324520527),(119,14362271799),(120,302093037140544473188650049562),(121,14430101661),(122,4501514517373711409166),(123,869297542957056114),(128,13208904649567359328291),(129,70729097265501268822294642),(130,247605841542286926641138581510),(132,579425459663497714503122608178),(133,94018043199622),(134,98416089710726),(135,124804368777350),(136,136902151200949),(137,13355992207350703988813),(138,92918531571846),(139,95117554827398),(140,99515601338502),(141,134154512908402),(142,118211325698162),(144,1080983770289365104),(147,1499294),(149,1360113478899384334),(152,76473745650166568704155762),(156,9298127374490807648380),(157,75264635300050911911919730),(158,70730646814485720540799026),(159,63),(160,76171514195260714266460275),(161,747786513489713465412932730927),(162,14564384972),(163,9150670530336930062391),(164,11142315349115366932527),(165,8634121188616502034547),(167,8080511661237051899962),(168,93696215663672187697946662),(169,579425459220793870582377201706),(170,1360113478899417102),(171,1504264403250921542),(172,1135020364050161742),(174,8043618173089699971210),(175,9298276030114432434290),(178,16711614621),(182,1135043456143368307),(184,15772156006),(185,37783433399998032458006588),(187,13355924648408021327914),(188,1135033562417815654),(189,8634112156672665083962),(191,819754100241612915),(192,1360113478899417126),(193,837765199746654367),(194,1053937981860438154),(195,46850377047104449579278383),(196,139104933027954),(197,64684246675861310578417743),(198,32070100144466815531399702016981909518),(199,118211527426162),(200,128452353101016640017219596),(201,13872496543862660726840),(203,70729060313450380912541810),(204,13872496543863466164312),(205,1657386792527724592),(206,842273747645841542),(207,1657386792527921232),(208,1058451475146006642),(209,132505849749708),(210,91277847448039477437923375),(212,11437814574651831443511),(214,139102583791803),(215,11437512781245968597014),(216,11437512781245968695334),(217,11437512780695877238806),(218,4501469468181150433327),(219,113643491687327865483493432),(220,698121168188039223),(221,846820507706598141195098710098),(222,120408268595339),(223,65890700330010193659674646),(224,549505682778030135),(226,102265185591411),(227,5276318300864011173935),(228,70730646931632092510543886),(229,2474746157837341237293557423136782),(231,563016481593032760),(233,63228026216474),(235,106115422879901),(237,4501537009531177287702),(239,14020088513050675347516),(240,97863179329587),(243,549505680831602738),(244,4612194984014454939695),(245,9187559530829453049971),(246,1711436586065756220),(249,102816619585650),(250,76473745650164368942637170),(251,102816350888050),(252,124258908258418),(253,1657386792259289136),(254,36876591321705837538820118),(255,15436898419),(256,1017928977057505394),(257,1121499123901980838),(258,27716960374),(259,842273746773524594),(260,4501550554419013812280),(261,28992028790),(262,28186722422),(264,27918286966),(265,16174997661),(266,76171181784510638083342416),(267,28723593334),(270,28455157878),(271,531483586009382991),(272,129207247757426),(273,1841990940500246534),(274,869296995080495263),(277,9150553421901131235448),(278,1837523629186318408),(279,1751918947952836614),(280,4243215057748501389391),(281,1425454),(282,1035930181091385399),(283,91282754682809839562121230),(284,2072734),(285,91302292196268987922997167842073534368857593475285026),(286,896306371617738378730550288463),(288,57127464016958111372238895),(289,8080516178032161185927),(291,136352395395252),(292,950361788171845811),(294,7896134311185476739226),(296,1035945570160394329),(297,1053959972763656298),(299,1139547609620742258),(300,931005871429635981259463073848),(302,16980303987),(304,2072691),(305,4612217505313006092368),(306,517972787932479526),(308,68727597850684),(309,127008090284239),(310,136902151102633),(311,37783285803524145036255291),(313,15168348274),(314,124259109585010),(315,1121520566459342962),(316,1135044009322422387),(317,981902930294153331),(320,53801811190356859962228762),(323,869297544567799922),(327,16643973175),(329,9003029041347177382002),(334,16912932988),(336,1117024661936767150),(337,7600842272125008035974),(338,4612217505313005887536),(339,4612217505313005895728),(340,30225322453892447301099559),(341,9335174024612539981938),(343,4501537005132593840166),(344,1017933926738862194),(345,76169411027718040785748122),(346,1504264403250888718),(347,1121520564580032626),(348,4501550551669362327608),(349,58337570698438026057629811),(350,4501514517924540964911),(351,1657386792259280944),(355,7464236255727811446930856802123810),(356,4501550554418208505912),(357,91282754872004453815599118),(358,4501469473131100495894),(359,1135025317087510642),(362,1139547610090455154),(365,227057540710507),(366,3948067152569081397327),(369,56829162313792727170708869477579743254),(371,134152365400178),(372,235303877918827),(373,102816619323506),(374,7342856270845887706040300701597738),(377,981902925864427635),(379,9298276030114096889970),(384,1139547609419489467),(386,87421711663243),(387,8486326530506415587471),(388,1099002568590942322),(390,9335169500119708369053),(391,16711630971),(392,842273745968218226),(393,12618117946849270218807),(396,15704481907),(398,842274297670320242),(401,16980582617),(403,8486488680436113932402),(406,945869731537051763),(408,8634062628076712550547),(409,1558312547387064394),(411,128657491943547),(412,106115422740637),(413,111230030706461119770918959),(414,9335174016364457705586),(415,138551351525499),(416,14430109853),(417,1693419988130127928),(418,12618104419557713690646),(420,136353804845256),(422,139104932995265),(424,1504246261309063182),(427,12618104419007622332438),(428,1121528263040704719),(429,986402128519151755),(431,98967590600860),(434,108203325485551235583762470),(436,9298280536463375671411),(438,8338874179505261527154),(443,12618104419557713788950),(444,117659959279639),(448,118209245339783),(450,128655746875515),(452,15704998011),(454,986406527370879090),(456,128657491755131),(457,8338770595064497520754),(458,986406526230118514),(461,1135041810835865715),(462,7261682063565781206096727329161263),(465,14363025563),(466,102815008776326),(467,4353913519544891490351),(468,8338910223695174844530),(470,138554170097787),(471,1693419988264460376),(472,138553096126587),(473,972895727683526770),(474,916146359718113004726369574962),(476,4501469454986541129742),(477,4501537011730468913178),(478,126458199466099),(479,517946946456313882),(481,15827837888383175770134),(485,968379483672469642),(486,70730646814520904912887867),(492,16711868624),(495,136355213402167),(496,138550948356211),(498,136903762043084),(499,7505115550093174195750185911320626),(504,15704973435),(506,8080637777418975797363),(507,846820507706404471567714803734),(508,7932942225441410867314),(513,1139547610090717298),(530,1558304301049831450),(531,1035945575865385031),(532,4501469454986473979918),(536,1017933926738837618),(537,194621209395299),(538,139102651015372),(539,69823546729544850863652978),(540,15705358563),(547,579422134970316159343226077299),(548,71031291804385585078034547),(550,132503701987442),(551,8043744285425212391538),(553,6936818044912748806259),(556,846825948315328119160984616982),(563,6125867125761287662359525789655054),(567,103367511472571335861485647),(568,76473745587107379573063794),(569,1053959968669909081),(570,12322934004626561294350),(572,827014676889565655717609332750),(573,16712081565),(574,616562451916671906465533198450),(575,139104932995186),(576,227057070923835),(578,7505070978810781986970028349177906),(579,13577884589029197471792),(581,16980304079),(583,11142297321521979711530),(584,6899902032168378056819),(586,13893034107),(587,1058466322848080019),(590,981904029939548275),(591,14630740083),(592,1135020368278282318),(594,7505085835300621971024521898885170),(596,8486475169637500330190),(597,1053955569616281615),(602,76171181924159614625366172),(604,36876591411765734720004122),(608,113260301246479),(609,6862977012776253407290),(610,886435798775146797732618633263),(611,337595669094214882998118978263379001983032),(612,9335151511563211866284),(614,1117024663346200776),(630,16711803037),(637,13651153631026661179442),(638,9150449852303505703046),(668,136902151209131),(691,12952510521),(692,96217939026059),(694,264946674421302480245042307086),(698,968376736504078470),(711,15503646766),(728,963870386486886534),(732,8855274888140710928435),(735,76171477090079192823234716),(736,111829881547431942942285874),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(747,15089887040847405711394),(749,940910601039015841512615952444),(751,1085486271882182856),(752,3547451),(755,8634098644228005576842),(758,119859653853307),(762,13208413754460270542886),(765,132505648423112),(773,105565330792471),(774,136904768463029),(776,896306371543924372040243961903),(781,3547447),(783,8855473096552094556231),(786,108203214751035348977377327),(791,1035908187906162790),(794,1080944184179867760),(795,9150639029324163661929),(799,3481935),(800,3514703),(804,96217939001483),(806,3449175),(808,3514711),(811,3416411),(812,119859250684024),(814,3514715),(816,1116972981198831736),(817,1058466323049701515),(818,76170813065839330475040839),(823,75264635318065312367788238),(824,1058452027854921882),(828,1794248),(831,138550948626555),(837,849285202085210827161607012432),(839,1080990361251618863),(842,14698610895),(843,3449203),(847,118211392823431),(848,119859251175547),(849,3449191),(850,75264635367604908268863694),(852,16712081627),(858,136352328237113),(859,16711901391),(864,819742553758810166),(882,1139547610761625714),(886,16980517080),(893,1121528813803200712),(899,12618523270815800811542),(902,7084373970457250087050),(903,11142315338119512449038),(911,927821796849270862),(912,11585037196439035723823),(913,139101107339387),(914,109412398870107956041179215),(915,104581381609640746623664154),(922,846786654426093797340089016342),(925,1135006073687965820),(931,12322906976431257542670),(932,886401642377635721902182555727),(939,106114617548957),(944,126458199982199),(955,114856808354507320143331388),(981,1135033564565299302),(1026,102815008792711),(1033,1777873),(1036,2548015),(1038,9335174029561348718773),(1040,851282595832750239),(1042,136902151151773),(1055,1638558),(1058,128657491705979),(1059,136354878636151),(1060,2072768),(1062,136354878374007),(1063,11437499272096421175334),(1066,968372336846889098),(1070,16174973137),(1071,7932924197847889428614),(1076,12885917786),(1079,113811198828698),(1080,927837191421476998),(1081,981886983818403975),(1082,1769677),(1083,118210050646163),(1084,136905574121681),(1087,3449143),(1089,106115490021547),(1091,138553096355963),(1093,981864992377716826),(1094,1134987379708313724),(1095,105562915291270),(1096,9298028310144627409052),(1100,16980254927),(1101,16980312271),(1103,2072776),(1107,3481903),(1111,14228791503),(1112,116562259869774),(1116,16644751565),(1119,3383639),(1123,117660630564983),(1124,117659959279735),(1127,3547439),(1132,139101174358189),(1135,113812004135051),(1144,986391133402873998),(1148,842269348257251467),(1150,864793943463911558),(1152,136352328237175),(1154,120410617782426),(1164,15532689992000989610022),(1168,14430109900),(1170,8486484121853924925523),(1172,963870386486984850),(1180,1053929181941653603),(1187,8486484158686758821927),(1200,3416435),(1202,109411771653779054783848495),(1203,91277847263391892178780174),(1209,9150639005139001606187),(1214,1053962723153666195),(1225,3481963),(1228,3416427),(1248,131954280636463),(1254,13577366650333239574576),(1256,1794240),(1265,1053968769527734371),(1274,12953493680),(1275,131954348826798),(1280,869296994879168658),(1281,1859759),(1284,16645005501),(1285,986391685037965471),(1322,13208413754460270772294),(1349,8633918497494601515146),(1350,1053958323832209555),(1351,138554170359931),(1359,10670530575),(1363,1022417731398590602),(1368,1053937981860438159),(1373,16711811276),(1377,14020088512500852465771),(1380,12953452605),(1383,138553096478876),(1384,1117010367815032890),(1388,1974499),(1390,16617195862012337906097615151594356742),(1394,1020120927506593305097686155344),(1395,1080970025790455976),(1396,108202698242195238399959087),(1400,132504104689837),(1443,37783396502000237560561704),(1446,1139547609621012695),(1450,1062978719843696715),(1456,16980582608),(1458,824252750724522122),(1465,109412288162616966606446603),(1480,103366643671194),(1486,1058448728716075162),(1489,1638557),(1495,14698619095),(1496,102815008792718),(1507,916112505662633731795905372215),(1509,120410952949907),(1512,98416425255046),(1522,118208171458695),(1526,886400735240481588170134577199),(1533,111829918476942290041921591),(1546,117659959222411),(1551,14497210525),(1554,16980582607),(1560,7121253958802984001682),(1563,986391134678106271),(1564,118208171581587),(1565,96217938968711),(1577,105565197271208),(1579,864787346394071183),(1588,119861130453138),(1589,1121502422503882887),(1597,14564384925),(1604,986391685037899935),(1608,6936818046562083356826),(1615,136902151110825),(1620,729169),(1623,13577348635934797389872),(1631,111829881506892948957519927),(1633,13355929156955920621615),(1637,138550948642939),(1655,106115557032094),(1656,100615985537171),(1667,9187577554575019221164),(1668,11437499272096421175318),(1672,1053941280395296874),(1673,98967590625448),(1675,927840490828922958),(1683,136905372475561),(1688,128655343706227),(1692,1035926881885814886),(1693,1117021357562339383),(1695,9150620988537844391975),(1705,8634112112688173015079),(1717,62266321312731439733334087),(1722,64684246752442847222448271),(1729,126456051982423),(1731,113643491687329515422146616),(1733,16711811229),(1737,34714767716475112885402438281566097306805923577890),(1741,113262582947855),(1744,119859250970747),(1748,1121528813870317752),(1751,1135039059975954544),(1755,108202661326189092844003375),(1758,136354878177399),(1759,1080962878159519856),(1766,126456051982451),(1773,1139535513248047272),(1775,128655343992955),(1779,131951998935087),(1787,1080966169043017775),(1788,1080977165501472815),(1798,981883686357368922),(1808,9298240005716868702286),(1819,981897980947685454),(1836,113810125070475),(1854,15906685155),(1855,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a019c13f0191 0x4fc0fe40c9827e 0x5ce09f817281a7 0x259a0fec13f098d) (w 0x4fc0a842ef827e 0x28609f80a082a3 0x6fa015c13f0055 0xfc0ed413f827e)) (q (w 0x89c11a403f8412 0x51e1138146837f 0x361a104c55708dd 0x156c05242358a96) (w 0x2ee05d8c68814b 0x542178c54d0625 0xfcc09f41518a9a 0xaee03682ba827f))) (q (q (w 0x16c217cc06d1401 0xdd41ac42fb80da 0xc562a887348627 0x31a078c55501e1) (w 0x1b427e40c78a96 0x6ee6c181ba862f 0x72a12ccdbd04b1 0x154c08441cb8aae)) (q (w 0xc862a984588213 0xc2192c06d0b7d 0x38c36340318012 0xd6c07540d981b2) (w 0x3641978405004e 0x85c28283c281b3 0x93c05181c103b6 0xc7e18f8b728653)))) (q (q (q (w 0x173a195c24f0f7d 0x27c0d9422f845e 0x98e1b58262865f 0x1da219ac61f05e1) (w 0x93c16443478b72 0xd4e43f820c869f 0x155442780c10365 0x159c0ed40c183de)) (q (w 0xd562aa81ef077e 0x39461b885501f1 0x754467818086b3 0x1b8c105812d02d6) (w 0x134c02186df0dc2 0xd5400084dd09b2 0x1b442c980fd013e 0x33c02280e30db6))) (q (q (w 0x10e0368057018a 0x3ec03580490169 0x36a457340458086 0x4b41f480530dbe) (w 0x91412780c10dce 0x7bc10581db0c36 0x15540d386d10b1a 0x2e8a035c06d00ae)) (q (w 0x38e20680cf84f6 0x1140358c7b0856 0x10e02180f9013e 0x19fc0ae81c70dbd) (w 0xf8c21a869504d6 0xae2022c8af06e2 0x1b9c36f806b849e 0x19fc1e983e909ba))))) (q (q (q (q (w 0x75402280cd0856 0x1b402b84d30dc6 0xfa402640458086 0x10ac37484090002) (w 0x1b820c0c0cd1242 0xee40f486df09ae 0x18c0ea867f0dd2 0x1b5c0c0818f04c2)) (q (w 0x114368806d00ae 0xa8425a83248303 0x9ae1798074838f 0x2ebc0aec15d0002) (w 0x21d40d1815c84f7 0x1140c086e304f6 0x8aa022c043034e 0xf24146813904d2))) (q (q (w 0x2ec18181eb0542 0x2e8c08e840d10ba 0x31ec215841f0832 0x10c0228c3901e6) (w 0x15740264043834e 0x1b240ea82c6808b 0x1a1c0f685310a5e 0x153c2c282050d5a)) (q (w 0xb2209cc06d00ae 0x13740b984d90c6e 0xd8c215800107a6 0x1b6c2c280450272) (w 0x1b402b824f0a9e 0xa6c37486e3051a 0x69c2ae82a10532 0x42c1ac40458086)))) (q (q (q (w 0x2d209cc0e50076 0x36402380490576 0x21dc07280fb0272 0xa6413486e88093) (w 0x76c0f28283051a 0x3ec04f80e9008e 0x384438809b0002 0x1240d3800311be)) (q (w 0x1b402b824f0a9e 0xee01d82a28007 0xe9205ac1a704d5 0xec05a80fd0162) (w 0x134c0008049034e 0x10c02480450006 0x2b3c2ef837a8007 0x21d421583010626))) (q (q (w 0x10c02486e707d2 0x324401840038006 0x3cc1608075008e 0x2ec40688299100a) (w 0xe02181a70006 0x31ec21580e30239 0x177c0f5403181e6 0x134371403b84f2)) (q (w 0xec19281dd0087 0xc40c782610dd2 0x10ac001823300d2 0xee001823309c2) (w 0x2ebc371804d0001 0xfa406684d50dd2 0x8cc01d84e10062 0xe01d88130006)))))) (q (q (q (q (q (w 0xee2478819035d 0xe00180310d8d 0xbda021c0430dd1 0x220a022c10f021a) (w 0x12741e840499042 0xc369404d879e 0x36600189d0816b 0x51460f80cf0001)) (q (w 0x2d2001c0030da6 0x107400140cf8682 0xe06c80b5019e 0x76a05ac5d70459) (w 0x215461b40cf83ca 0x11608c804481b3 0x38e11d89190419 0xcdc42281ad151d))) (q (q (w 0x274169843681d3 0x5d4119410d87ca 0x6cc0f281e0821f 0x1d9208cc12d1b6e) (w 0x4763af87630462 0x8ca049c093007d 0x3a41c8413989b6 0x4fc17187b282bb)) (q (w 0x834051864d027f 0xb3208ec49f023a 0x4c416141738146 0xa340dc4131855a) (w 0x25841a384a482eb 0x60618c83bd0422 0x68e21982230cd1 0x1fa20acc1590f65)))) (q (q (q (w 0x137c11941b9875e 0x7b613881b283c3 0x101c2048baf086d 0x59c25b849a8447) (w 0x44c258819e82cf 0x8b626a82328227 0x8c63c285871011 0x3444706800b1a2d)) (q (w 0xb4c1f584368017 0x2d34352423b85a2 0x19ba134c05b0312 0x9ae02d8189169a) (w 0x43602d84090219 0x1f72138c3dd0f7d 0x9ee28587df0a4a 0x10a2083c1070345))) (q (q (w 0x6da0d1c12d03da 0x1edc3df832b04e2 0x93c0c941b78f76 0x1de418a87748327) (w 0x5443c241ed8efa 0x7741924283825a 0x1e04035878483bb 0x125c07c42a38efa)) (q (w 0x6a416040df81be 0x1c84062828d01f2 0x1892078c1ef01e2 0x5d407c40138026) (w 0x6cc122809f0582 0xbe20d4c1ef109e 0x25e16a8403012e 0x3f4013808d06d9))))) (q (q (q (q (w 0x1b4165805901f6 0xb0a046c2330872 0x1640e680fb0482 0x82c46782ef055e) (w 0x1dc0c8424182d6 0x364c387829100ef 0x8ac61d86608323 0xa461798be48457)) (q (w 0x126024811f0305 0x1b43bc89470351 0x155424f820b0c36 0xab60f380808307) (w 0x127c2aa8cbf04f5 0x5d4223427b83de 0x6f446c84c912fa 0x14b40b7822e82eb))) (q (q (w 0x5d43e082ed02ce 0x142c2878523070e 0x4a409784850466 0x7bc07881a9085e) (w 0x1dd43db87b50e3a 0x1a5c10585e10c36 0xc641088999041a 0x330a0b7c0810aaa)) (q (w 0xe040a740138026 0x31a0a7cbcb0986 0x327a0bac6530c36 0x39f43728ddb03ea) (w 0x46406941f5812e 0x1940528107014e 0x123409682df1b6e 0x834351820b0c36)))) (q (q (q (w 0x11740988d068577 0x25e04b818903ea 0x1be4384818b0e01 0x4c61a6806d1bbe) (w 0x8cc0fac12d0481 0x754096812a858f 0x1b5c37186df00c6 0xb5412484028257)) (q (w 0x64e0c986588493 0x4a40e68ac90071 0x213c2438529025a 0x186c2f0824f04b2) (w 0x120410586870d3a 0x1bfc0df81c503de 0x136437c848d0de6 0x1c24382870108da))) (q (q (w 0x62c20582208073 0xe42058da100da 0x1c2438084d90df2 0x12cc17f80b48073) (w 0x3341b1819f15ca 0xed429385290102 0x4a452a81130a16 0xd9449c81ef0816)) (q (w 0x11b437986eb0dfe 0x1a8c10286870e06 0x8444cc820d0d2e 0x2d60df87010712) (w 0x44e44d83d3069d 0x62c094c18f0199 0x6fc05a81130df2 0x1b41c4870108da))))))) (q (q (q (q (q (q (w 0xe638287090072 0xcd205ac3dd0651 0x8cc09686e70bea 0x1a8c0db82df09b6) (w 0x81410686510d3a 0x44e04081bf042e 0x11b445f869d0325 0x196416f83dd05e2)) (q (w 0x6fc08981211c6e 0x354c0d441138102 0x82c2f0861b01e2 0xa8c1e9889a8327) (w 0x8cc0df83890326 0xa4a0cfc03909c2 0x226412380cd0b4e 0x102c0cf84170022))) (q (q (w 0x11b41ce40cd8872 0x64c3c0877d0f0a 0x6fc10686a300da 0x107c10f86e0833f) (w 0x6040db80ed0706 0x1a74205825d0102 0xe2410686a3040a 0x3b606681bf00da)) (q (w 0x233c12084ab0595 0x2b4415141c58416 0x96617887fa843f 0xd5c3f4805d0fb9) (w 0xb7c12c80a305e2 0x40416b82fd0dbe 0xee202ec8b9036e 0x40609c8de70982)))) (q (q (q (w 0xcf212ec701184a 0xc3c12e42a38646 0xfa40f5833c84bb 0x3140e942cb87b2) (w 0x8cc126818305a3 0xb2c040840b09b6 0x60e151825d09b2 0x47212ec4ed0d8d)) (q (w 0x28c0f6411d87a6 0x227c185887883db 0x7b40f781090a46 0x25c20586510102) (w 0x85c5b08c250596 0x4260c1830f037e 0x60e193840d059d 0x1c0466584d90201))) (q (q (w 0xa8e23682bc83db 0x1df43c287750466 0x53e1f08781029e 0x10240a284a91241) (w 0x34fc3fa84fb06fa 0x6a426d8233025a 0x186c036814f03de 0xf8410686970416)) (q (w 0x5160f684d9037e 0x1e143ba846d15d1 0x34fa165c7810efa 0xb2c0f781a903ce) (w 0x51404084db0466 0x1a8c105861b00da 0x13640df83e1041a 0x11b415f414583da))))) (q (q (q (q (w 0x73437382cb866a 0x2042068325036e 0x1a7434382170ca2 0x5140c181bf040a) (w 0xf74345414589b2 0x12846d7836b05e2 0x14945fd42cf89b2 0x7ec65482c885a7)) (q (w 0x814343846d049e 0xc6018804283f7 0x1fcc49280b70fe9 0x5b45e340b78efa) (w 0x6fc37987011272 0x1fec0fd87f682db 0x1aa0fdc12d0482 0x1c243638c1f07a6))) (q (q (w 0x1ae1c487050e02 0x1fdc05681d101c5 0x9040fd872d0ff6 0x1dc38740ad825a) (w 0x12bc0b58d93054e 0x1fb43fa868f051a 0xa843f787290fe6 0x20410f81b9015a)) (q (w 0x71c60f80f307a6 0x1ac2708233033e 0x1a1c10588cf043a 0x266410286ad0d3a) (w 0x1ae0df83890422 0x1be4236836b0429 0x1c1438087090e06 0x2b609681c480ef)))) (q (q (q (w 0x223438f8263001d 0x6f4115838108da 0x67c0f7823307ce 0x10e40118bcb029e) (w 0x1ac03b820d0d2e 0x38e0df806d0712 0xb2c40082a51011 0x103419281cd01e7)) (q (w 0x2040db82df04b2 0x1a1c10b865101c6 0xe2403582050d3a 0x103436f40e3837e) (w 0x1f5a071c0e3029f 0x1dfc3fd87fd05a6 0x1d2413d8784833f 0x6040cf816f085e))) (q (q (w 0x1dd20c0c08100da 0x1b8a0cfc78704c6 0x6e603f86350ad2 0xc40408181016d) (w 0x1dc10686970d46 0x38c0df838900d6 0x38c03580008063 0x89417341818062)) (q (w 0x73416182c51412 0x1dc018868701e6 0x1ac0db82df04b2 0x60404082050d3a) (w 0xe240df82170ca2 0x194416f8259058e 0x6dc10f8077042e 0x1a7403581810102)))))) (q (q (q (q (q (w 0xc60df8389040a 0x1f543f6826f0fe9 0x87c0db80310fde 0x1ac07181810102) (w 0x6fc1c482050d3a 0x97408087008063 0x37dc0da406b861e 0x4b40d480e38eea)) (q (w 0x82c30d84db0466 0x1ac0df830f09b2 0x91405181ae81e7 0x2041198891025a) (w 0x60c20684db13ee 0x1364105861b01e6 0x2d52080c1bf061e 0x3540cd8351095a))) (q (q (w 0x136c11980490d1e 0x1a1c10b864103fe 0x1df40df830f040a 0x1ac26c87b706d6) (w 0x632024c1010fde 0x28c0c0c0c500c6 0x136c040824d0466 0x1edc02481830337)) (q (w 0x6fc080877d0fc2 0x12626c806b061e 0x412080c1eb07b1 0x58c0b4805f0496) (w 0xcc1dc81af0366 0xaec3da8df90146 0x4b407180010102 0x1b407984db0466)))) (q (q (q (w 0xc3c26c820b0c36 0x93202fc049037e 0x136c080808105a2 0x1243ea84d900d6) (w 0x40cd40e380be 0x1df43f087b701c6 0x1ac26c804900be 0x33ba024c30f037e)) (q (w 0xa940e682c3193e 0x1c0c12e86f90e0a 0x17e0df80490e16 0x2aea035c16f0f71) (w 0x38e33c840904f2 0xe8c07c8d7501f5 0x8c271897d06da 0x1adc071843900da))) (q (q (w 0x1b42071c05f0092 0x186c467808d0352 0x13840df830f0416 0x23409686de811b) (w 0x12427684e10466 0x112c0ab408d80be 0x1dfc0cf831b0e4a 0x1e043c387790eea)) (q (w 0x1d5c1b1800a81e7 0x2e13688251b16 0x2c37085c10db5 0x204035823305be) (w 0x1a5c080819303de 0x234079805f041a 0x1904108899901c6 0x6fc024830f042e))))) (q (q (q (q (w 0x1d5c6b5800a80d7 0xbea005c82504da 0x6e2082c0fb10e6 0x41402c806f08ea) (w 0x2b4119800b0dae 0x3cc03580010102 0x8444cc82170c82 0x17c0df830f0092)) (q (w 0x34e2005c08d01c6 0x8cc412875704da 0x1fb43fa86110dbe 0x1df43f787d50f6e) (w 0x2664071808d0016 0x6fc18780490422 0x1ae0b987748017 0x7d4046c0c70ff5))) (q (q (w 0x6fc105861b00d6 0x62a035c4d50466 0x62a056c06d0046 0x134c37c80ad0002) (w 0x1c24106869702da 0x1b41c481bf0e02 0x93c0d740ad8872 0x1640d580fd013e)) (q (w 0x734019846712e6 0x13542068233064a 0x134c105861b119e 0x6fc0368389015a) (w 0x109454f81ca818f 0x119a071c7790efe 0xc9411981cd00c6 0x233c10986d703ba)))) (q (q (q (w 0x1b41c484d30416 0x90404640f3837e 0x82c30d812d0506 0x6fc0798081045a) (w 0x20fa046c0ad0712 0xd3423d86a9159e 0x38e071877c81e7 0x38c36f81f50dc1)) (q (w 0x197411980810dae 0x2b3c04c84d50df6 0x3cc23d84d30d52 0xd3418781bf099e) (w 0x38e383803e8133 0x73c111808106f2 0x1a5438583d3049e 0xe2410b86510816))) (q (q (w 0x379c0a140f380da 0x3cc26f81058466 0xe2410588cf0e12 0x32438540f3851e) (w 0x1bf426e86f90472 0x1c0c38286f301e6 0xa3c1c482111332 0x3ce09982328193)) (q (w 0x1d2037c06f0465 0x69c0c24075834e 0x50e0be82328267 0x138a0abc1c30465) (w 0x13841194163834e 0x5b60ec823282d3 0x27da0b7c1a703c5 0x280c1194173834e)))))))) (q (q (q (q (q (q (q (w 0x60e0d38a8c82fb 0x8ca0c2cc310465 0x1d5c119418b98ae 0x66e0d38ab08327) (w 0x8ca0cfc6490465 0x69c54541ab91f2 0x65e0d38196836b 0x8ca0dcc1a7060d)) (q (w 0x21bc11941c3973a 0x39e0d380e6838b 0x8ca0e5c1a71cfd 0x69c08141cf8486) (w 0x7662b482328207 0x932020c0410465 0x69c00b41dd834e 0x1a60348232802f))) (q (q (w 0x8ca00ec01d0465 0xe0411941e39876 0x6f60de823283d7 0x8ca0e3c1a7038d) (w 0x69c08241f584da 0x69e0018080820b 0x156c0d4812d016d 0x19c0d1818c816f)) (q (w 0x36dc21f8107014e 0x29410686a300ca 0x156c105861b025a 0x1a5c105861b016e) (w 0x1962ad8887041a 0xca033c3830141 0x1f403d40a18d1e 0x5600a870e80f7)))) (q (q (q (w 0x33203ec0031251 0x136461284d309ba 0x134c0058030814b 0x29626c80a509ba) (w 0xe626b84cf0071 0xe426b84cf03d9 0xd3426b81088073 0x26402f40a78072)) (q (w 0xe601c80a709ae 0x1b7a02fc003043d 0x102c20f80a50226 0x5140a740a78006) (w 0xaa405040b7814e 0x1f843f981e702a2 0x17c0db813900ca 0x82c34e861b016e))) (q (q (w 0x1234052806d040a 0x29c0d3803907be 0x8c423682ce8073 0xe46d781790cca) (w 0x69c1ef80a5014e 0x12201cc4d7099e 0xcca024c0990212 0xb841eb81f115ba)) (q (w 0x28c069837700ce 0x1dd408080810706 0x29438a877b0ef2 0x155410b865d0ca2) (w 0x135c024405f861e 0xc3402e40398072 0x3b400884170816 0x1904102869d014a))))) (q (q (q (q (w 0x83435182170ca2 0x1b401c8389051e 0x1b7a024c1a70006 0xf4c098806b083e) (w 0xe2405280490dda 0x1260d380030072 0x12dc1ee8b470381 0x9044b28177024a)) (q (w 0x1edc3ea87f502d6 0x8b43be87f30fda 0xc406380ad011a 0xa3c1088999014a) (w 0x1240d380390712 0x1d1a024c1e10063 0x78402ec36b00c6 0x1e043ba840b0ef2))) (q (q (w 0x85c32080a50efe 0xe40188389051e 0xb64235814a80c7 0x19615a81d5057e) (w 0x35407887b90fee 0x2940d481230092 0x85c32082050d0e 0xa3c10585e10c36)) (q (w 0xe401880c90712 0x1b82046c06300d7 0xa3400081dd030e 0x784008841f048e) (w 0x324031840b011a 0xa3c01c8389014a 0x4601884d10062 0x18e3c08df70549)))) (q (q (q (w 0x2943ba808d83c2 0x443c3877f051e 0x1ac050c0390062 0x10340e381e080d7) (w 0x46a008c0310022 0x794291837706fa 0x11cc0f383430146 0x1944102869d0102)) (q (w 0x1fec69d8001042e 0x2940358389051e 0x772053c0390022 0xa3425c80c50002) (w 0x4402480a7010e 0x29406480a100d6 0xc401c8389051e 0xaaa008c03109a2))) (q (q (w 0x87437e88c90aaa 0x13046f388a70ada 0x440368389020a 0xdac01c87030de6) (w 0x78405286f90e0a 0x25c205805e8063 0x19a024c0390022 0x78202fc7d70146)) (q (w 0x7bc02f806b81e2 0x20430d85e10092 0x155420581010416 0x2940848031012e) (w 0xc600880390712 0x7a40fa81930109 0x1c2c38287030d8e 0xe405286f30df2)))))) (q (q (q (q (q (w 0x232024c0110062 0x1dd401c877f0aaa 0x3bc031405f814a 0x2c02f81e1021a) (w 0x1dfc01887870022 0x18e05287750072 0x1e1c008805f0015 0x156c046405f8062)) (q (w 0x18c02f80010102 0x2943c3877f0eea 0x44018800b0072 0x103401c86e080bf) (w 0x186c2f0806a80c7 0xe41c485550416 0x5600a816e80d7 0xa3446782c3039a))) (q (q (w 0x156c12f83bb0416 0x7740408891018a 0x784086817302d6 0x294206806300d6) (w 0xc400580390712 0x18e02f80490022 0x3540d4812300c9 0x78434386410c36)) (q (w 0x155424082170416 0x44018800b0712 0x2943dc805f0092 0x772032c0390fee) (w 0x94c05181e10302 0x1f8c03280010102 0xe41c480a50f72 0x44018800b00da)))) (q (q (q (w 0x196031805f0092 0xb040e6825f0029 0x3141dd828d0586 0x233c0f0816b03ba) (w 0x4040855b0416 0x17c031806500d6 0x294018800b0092 0x2e00880390712)) (q (w 0x4400584d10131 0x1bd4005c06d00ae 0x6c429180708023 0x81434e8235109e) (w 0x115c216820b0c36 0x834351846d025a 0x89c3c987970d6a 0x7ac1d9888e802b))) (q (q (w 0xc61e983dd0f1a 0x20201cc42705e1 0x1b4c024c2130c16 0x18e005872280bf) (w 0x1dc2032c00b067d 0x4e40df800b002a 0x18e0318015899e 0x5603180650029)) (q (w 0x5600a800b0f35 0x142a031c26b0001 0x1e2a032c445087e 0x2c3b887930576) (w 0x1ae00a830f037e 0x502038c00b0ee1 0x4b4060408584f2 0x82c30d800b0f26))))) (q (q (q (q (w 0x4e4038830f037e 0x13c00a408d802a 0x1ac09c40158016 0x5600a81a7011a) (w 0x6fc3be8bed0ee9 0x23623d86d280d7 0x1e6c2c681ef0559 0x25e03880030016)) (q (w 0x2e200ac4d70029 0x54005877103de 0x34c410686970816 0x2660018555002a) (w 0xe1c0a6812f045d 0x143c296826508aa 0xf342138167063e 0x1e743c5879513c6))) (q (q (w 0x1a8c11387190f26 0x7bc03282111332 0x5a42aa820d0d2e 0xc0d3809900e2) (w 0x28600a8d310016 0x13140d284e91985 0x1e4c3cb879513c6 0x233c0058771044e)) (q (w 0x266410686a30416 0x5469885550422 0x182c03340a58142 0x69c04b840b0f1e) (w 0x89c005877103de 0x292033c0151a62 0x1543c5409783c2 0x2b0c3cd80a589da)))) (q (q (q (w 0x1e5c3ca879d0da6 0x81435686870016 0x546988555012e 0x86c40e406780ce) (w 0x5411382d50492 0x7540a4409780ce 0x330c2748198814f 0x8a42168523055e)) (q (w 0x89c0fe81f90236 0x8444cc82050d3a 0x2056c1e502d6 0xf7404081690046) (w 0x10e43c986b50572 0x1e5c113879b03c2 0x2c00a838500ce 0x2de00589d08047))) (q (q (w 0x64205cc3c3042d 0x5ac4e0833b195e 0x78421c40c1895e 0x25e0118015012e) (w 0xd8c4e680790e8d 0x2dc3c786d31b16 0x1a1c320804f0f16 0x1e543ce8205042e)) (q (w 0x69c2ad800b0f2e 0x8c00a8097075a 0xf7438380ac8047 0x1e6c35a860b03b6) (w 0x1e5c0018071044e 0xe1402886510f2a 0x8c0d3855b0016 0x22c2027c067002a))))))) (q (q (q (q (q (q (w 0x105c0278b61014e 0x233c3ca879700e2 0x156c00583850416 0x13e00a8023034e) (w 0x87438c80c10f35 0x233c10286ad0d0e 0x8444cc87970416 0x2c36940798ab6)) (q (w 0x1e7403c80a5012f 0xe141028687009e 0x1c4033800b0f2a 0x5401181a70ab6) (w 0x89c02f8d088047 0x8a027c20b0c36 0xf74071405f8136 0x13c02f80810c16))) (q (q (w 0x1e6c02886510d6a 0x541138771070a 0x13e01181470016 0x4a02fc2690001) (w 0x1e4c4f1816b025a 0x266435187190f2a 0x1a5c0f780650422 0x95c2384013841a)) (q (w 0x92409d83a10432 0x2640c4840305aa 0x13c00a82270872 0x13e01184d10006) (w 0x4c1d3859b1985 0x26643ca813d13c6 0x1aa009c1ef0422 0x1a8c011817b09a6)))) (q (q (q (w 0x5402783ad041a 0x4c0d380a1037e 0x13c1d6800b0142 0xb32009c1bf002a) (w 0x7643c580810062 0x1b4c02481690426 0xeb43c98023044e 0x2c00a8013009e)) (q (w 0x4c046879a8027 0x2c37a80230016 0x10a42698d9a8027 0x1dc43ca879302d6) (w 0x13c1d680230016 0x8c2688013002a 0x56005875b0027 0x1b4a011c059046d))) (q (q (w 0x2bc054888f1cb2 0x1dc43ca802301fa 0xc423820b119e 0x5a426c86f5092a) (w 0x137426980150016 0x542768096802b 0x27046cd856c802b 0x2c00a878b0ee2)) (q (w 0x1ecc13883f68047 0x12620b84708063 0x33c40ec818b0e19 0x78a027c00b0da6) (w 0x76418b8065815e 0xb74040406799e2 0x217c445871f0c5e 0x362c1b18065001e))))) (q (q (q (q (w 0x3e00a8cf103b2 0x5e00b84510569 0x11b415e858710d1 0x1e5c3c587930f36) (w 0xfcc00a800b0ee2 0x366c00b82bc80cb 0x1e6c2f682a2802f 0x2c3cb878b0f26)) (q (w 0x5c3c9406b802a 0x5400587970f16 0x1e541b58022802f 0x54005878b0f1e) (w 0x196032806a8047 0x44009804f00ad 0x1034011404f80ca 0x19600586d309ae))) (q (q (w 0x4c02b804f0b1e 0x3a027c00b0f2e 0x4c02b800f8272 0x18fc453801680d7) (w 0xc3c0d38553043a 0x44206806b009e 0x3d43c94017809e 0x16400a800b0f16)) (q (w 0xc2278117060a 0x95412d830f034e 0x1e5c00b8cf102ca 0x13c008840d0016) (w 0x3a035c01300ae 0x4420687970046 0x2c0098057009e 0x2bc0d080fc801f)))) (q (q (q (w 0x2c00b800f00d6 0x3e00980570022 0x1e5c007806503c1 0x3e00586d30016) (w 0xc8417182df04a1 0x4fa00bc0cb0062 0x1d1a011c2170ca2 0x82c32088cf00f6)) (q (w 0x1e546cd854d00a2 0x2c3c5879b0f1e 0x19c03881a7002a 0x4426780b70d42) (w 0x25c007801300ae 0x4663484028017 0x3c005847b012d 0x2a007c2670017))) (q (q (w 0xa7c0054013852a 0xc6072800a802b 0x2a027c0e10015 0x35c005405184fa) (w 0x1ae068800a80cb 0x2a038c0dd0015 0xa1400540798532 0x236145800a80f7)) (q (w 0x2a04bc1f30015 0x50c0054099821e 0x29614d800a8143 0x2a053c2970015) (w 0x9fc00540a983ee 0x2de100800a815b 0x2a060c2070015 0x60c00540c795e2)))))) (q (q (q (q (q (w 0x32e338800a8193 0x2a066cbb10015 0x322400540d1856e 0x35e5c8800a81ab) (w 0x2a06ec8fd0015 0x21dc00540e18512 0x396331800a81c7 0x2a076c31d0015)) (q (w 0xfd400540ef8726 0x4160d5800a81e3 0x2a083c3a50015 0xce400541098566) (w 0x44e0da800a821f 0x2a092c1970015 0x184005412f88a6 0x4c60e1800a80c3))) (q (q (w 0x2a09dc3310015 0x113400540e781ce 0x4fe224800a827b 0x2a014c0290015) (w 0x80c0054141839e 0xbe017800a8287 0x2a0a2c3110015 0x3c2e841478922)) (q (w 0x526505800a801f 0x2a0a5c2eb0015 0x40c0054025804a 0x536143800a8207) (w 0x2a04ac0950015 0xb4005414f835a 0x5461fc800a805b 0x2a0b2c5750015)))) (q (q (q (w 0x10400541118222 0x59e61b800a8083 0x2a07bc0f70015 0x237c005406980d2) (w 0x86010800a82d7 0x2a0b7c1d70015 0x674005401d803a 0x5de478800a82e7)) (q (w 0x151a005c0d90015 0x366158830904e6 0x3ce12d80f30285 0x420bcc28d00f5) (w 0x4624f8337005a 0x50a016ce2102a5 0x2640ab8d1304aa 0x1bc07f409981e6))) (q (q (w 0x7243c540f3815e 0x460088a8e8287 0x28404c8b6502ed 0xbc082817282a7) (w 0x5040a98167005f 0x2645b280fe820b 0x53c03b40998142 0x5a44268003045a)) (q (w 0xb0a03bc6f50272 0x202050c051030a 0x3fe1e983e90376 0xc37a814f0109) (w 0x21603b822d0856 0xde424f81690045 0x69c04280eb07a6 0x11f2042c0030ec2))))) (q (q (q (q (w 0x108437a81f50326 0xc024887504e6 0xb12024c17d01d6 0x7e405486f5030a) (w 0x3fc149837d0ae2 0x85c328804907da 0x5f406880eb0022 0x1d8404281690272)) (q (w 0x18d2024c0770006 0x36c38f862f01ea 0x3ec4be805900de 0x1de018840b037a) (w 0x3e407d806f0179 0x282408d408580d2 0x3e404280a90122 0x2b3c266408581ae))) (q (q (w 0x36e034801d01a3 0x21201cc0390f35 0x194403e813b002e 0x2f44098804b042e) (w 0x3ec04f804100de 0x2040e2819f01f2 0x5e02480690ec2 0x15c03580db0071)) (q (w 0x5a43b082170ca2 0x1a404080170062 0x4e40ae822d0092 0x5e02480170062) (w 0x36fc68b823d0e75 0x1067068d391a22 0x104053816d0585 0x10405083a88083)))) (q (q (q (w 0x8b40b4821d1326 0x1d8400e811103ea 0xc4008807100d2 0x5c09c84390092) (w 0x2041168076803b 0x5a409c804900d2 0xa340b080e08083 0x98423c85db005a)) (q (w 0x8c1e9842b06c6 0x1ab410b86410102 0x7e404f8761040a 0x1f4047809100b2) (w 0x12403480f901f6 0x10e4020801102d2 0x1b4a008c0170272 0x124008806b003a))) (q (q (w 0x5e0938011845a 0x1b4a00ec1690055 0x4400b806d00ce 0x8c04c808c8047) (w 0x42015c0170022 0xac0118017005e 0xae008801701e6 0x25401580c50039)) (q (w 0x8c08281390872 0x44036801700d2 0x182c0d9401183c2 0x91406740178eb6) (w 0x8e1cd8576803b 0xae10e88a702a9 0x72a016c5550169 0x14e4097402f80ca))))))))) (q (q (q (q (q (q (w 0x44436380790083 0x69a024c6f500da 0x16040368057005a 0x1bd4001814f0e16) (w 0x51a024c0490e12 0xbd4026404b8216 0x5fc08f8132809b 0xca032c113028e)) (q (w 0x843cb403382c2 0x12409f804a8043 0x19e5e881128097 0x2c403880310099) (w 0x39c0788446809b 0x194023814680d3 0x1d8c01687dc808f 0x734015402d893e))) (q (q (w 0x2042a98011193e 0x1fc0ea802a80cb 0x2b3c032834906ea 0x5840ee80df065a) (w 0x204046800d0aa6 0x2440478013014a 0x12c08780d701c6 0x16403680110196)) (q (w 0x12407c80fb003e 0x440558046801b 0x12407c80fb00da 0x23c089402b801a) (w 0x3401580bd182a 0x3ec00f806d0022 0x82006c04901f2 0x4403a8009099e)))) (q (q (q (w 0x12407c80fb003e 0x10a40b8402b801a 0x2340b08b6500ae 0xcb400f816b17a2) (w 0x16407c802b004e 0x44024800d01f6 0x1d40048020804f 0x3ec00880f9003e)) (q (w 0x50a004c049001a 0x1a402c800909a2 0x12407d8011004e 0x19a004c00d0006) (w 0x5ac07c80fb003e 0x4401380490012 0x1e4c00d87968013 0x1b4a006c75b0f16))) (q (q (w 0x9e024800900d6 0x1554040804d0d81 0x21a015c5531b9a 0x53c052809b0202) (w 0x202023c0270022 0x1b4080803d023a 0x31c003403d959e 0x29c020404b9a4e)) (q (w 0x1ac01e8369000e 0x1b401581070222 0x9c0048031008e 0x444083804b0092) (w 0xae0248009004e 0x1b404081d30059 0xc4013802b018a 0x41c14880490012))))) (q (q (q (q (w 0xae02480090062 0xd7a016c0ad0a71 0x1ac0278117022a 0xf6024800900e2) (w 0x56c088802300a5 0x29c6358007058a 0x444036803d025e 0x9840138009005a)) (q (w 0x10c269802a800f 0x240358261000e 0x5d401c40078092 0x6406040098f26) (w 0x5600a8c53026e 0x2dc21882750175 0x1c04b814b15b2 0xe5407283ca8033))) (q (q (w 0xcba011c03100b6 0xc4218839503ca 0x366c2c283b8804f 0x18c3c7879d1382) (w 0x1c26780110046 0x202011c4d70f26 0x133c26b8023001a 0x363ad86f50022)) (q (w 0x440b1810d0001 0xd4c0134023800e 0x2b3c2c18559025a 0x2b642fd879d0f26) (w 0x8c23d805f09a2 0x1e54003801107d2 0x58c1918036804f 0x152015c011000e)))) (q (q (q (w 0xde3ce82db0d0e 0x1e543c580110056 0xf6003847e8073 0x34c30d86a30231) (w 0x1e742c1820b041a 0x13443c98427007a 0x204463860b0072 0x1bd40068795004e)) (q (w 0x363ad80110f16 0x1e4c096846d017d 0x1e2c3cb801109ae 0x9e006879b0eb6) (w 0x9a004c0090101 0x190402e4027899e 0x102c19b878f042e 0x4401b87950022))) (q (q (w 0xe5a01bc7970f2a 0x102c0ae803f0192 0x4401b8007082e 0x24c17440398f16) (w 0xf7401c879d0b06 0x1c01b80810c16 0x240435a875b0f16 0x9c3ca800d0f36)) (q (w 0xe60038128806f 0x10e401c80d90001 0x1344004800709a2 0x343cd8027006e) (w 0x512004c0110eb6 0x25c018816716ca 0x20c0af400d800e 0x8fc00281350bce)))))) (q (q (q (q (q (w 0x54405981650182 0x3343694005812e 0x1c0a584cf0042 0x9c00c8022804f) (w 0x183422e80ee8033 0x25c01881490212 0x95406e81088047 0x118c06080ed015e)) (q (w 0x840668023012a 0x25c008802b02c6 0x6401380070296 0x25401881088043) (w 0x11ec01e8ad9027a 0x1c04b80190042 0x30409180be8033 0x11b43c580110166))) (q (q (w 0x133c3cb84d70f26 0x8600c879b000e 0x25455381b901f9 0x18400684d70042) (w 0x3600380970022 0x940b180150205 0x2400680070022 0x15414e40158dea)) (q (w 0x1a1c3ca878b002a 0x143c6854d040a 0xfc400c879b000e 0x4400486f5001a) (w 0x8241be80b6802b 0x5426887930872 0xf742a682170ca2 0x341f880050f1a)))) (q (q (q (w 0x1e2c00480190f36 0x2a002c6f5000e 0xe5407280b10216 0x26018805b01c6) (w 0xc406a838d00e5 0x3600382228017 0x52407d81950335 0x22200ac03102ce)) (q (w 0x137400240198b06 0x12ec01a81de8043 0x46c007852303a2 0xd141be808b05ca) (w 0x83c061824b0172 0x5c0d7879703ca 0x233c30d865109a6 0x81410582170d5a))) (q (q (w 0x640108793025a 0x1e4430588490f3a 0x69c2ad80110e32 0x141a5802900ae) (w 0x2a403e4005800e 0x3e0088031002a 0x8ec02d89050139 0x241104015800e)) (q (w 0x56400d81208013 0x2040ee80310f56 0x13642678009029e 0x1400384d70022) (w 0x560188014802f 0x1c00580a501b1 0x660bc82808017 0x1d8410e88a70255))))) (q (q (q (q (w 0x135c26c84cf0012 0x14087806d0022 0x540004009800e 0x77200ac00709ba) (w 0x5426e80110062 0x7c092401b800a 0x4407c80fb182a 0x7e002806d000e)) (q (w 0x76160801d00f5 0x14439380190eed 0xb4051801d051a 0x195c00d801f018a) (w 0x156c10282110d5a 0x137400a814f0102 0x24003800509a2 0x9dc457818e802b))) (q (q (w 0x7200cc00707b2 0xb41d480510146 0x1d8400f803100e2 0x5421c80190102) (w 0x14003806d0012 0x13740068000802b 0x133c095400d800e 0x229c087801109b2)) (q (w 0x541478005043a 0x2c0004019801a 0x112000c439000e 0x40b5848b0d3e) (w 0x1c071800d0032 0x342000c015000a 0x135c26e801f0062 0x140a7810f09a2)))) (q (q (q (w 0x5340e680328017 0x1c00882470586 0xea2006c00500da 0x10e4006801980a2) (w 0xc4038828f0016 0x40038009003e 0xec400e4001802a 0x3ac36380790a72)) (q (w 0x15c0d3855b029e 0x14036800306f2 0x584122803a801b 0x27d40a682c1039a) (w 0x69c2ad80070026 0x15c096800306f2 0x1c04008800500da 0x135c3638079048e))) (q (q (w 0x72006c00d000a 0x1e407b816f005e 0x156c00380110d8e 0xc1bc8057034e) (w 0x1407580e900da 0x5c004400d801a 0x34002806d00ae 0x1b4003800e8013)) (q (w 0x3e004800d000a 0x10e40388019010d 0x4005801f09a6 0x2400780e9002a) (w 0x1b40018057001a 0x38011000a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  intro h8 h12 h16 h95 h97 h110 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1274,(R u110 Z2311 110),Z3538⟩,⟨(R u1 Z417 1),Z1490,Z2691,Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R Z2911 u128 128),(R Z3975 u15 15)⟩,⟨Z1069,Z2074,(R u63 Z3125 63),Z4061⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1329 82),(R u110 Z2380 110),Z3593⟩,⟨(R u12 Z521 12),Z1534,(R u119 Z2727 119),Z3860⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1872,(R (R Z2964 u123 123) u125 125),Z3995⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),(R Z3200 u46 46),Z4081⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3686⟩,⟨(R u16 (R u12 Z571 12) 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2787,Z3884⟩,⟨Z966,(R u110 (R u98 Z1936 98) 110),Z3007,(R Z4019 u32 32)⟩,⟨(R u119 Z1165 119),Z2200,(R u63 (R Z3247 u55 55) 63),Z4113⟩⟩,⟨⟨(R u8 Z307 8),(R Z1441 u76 76),(R u119 Z2632 119),Z3756⟩,⟨Z658,Z1764,(R u127 (R u119 Z2852 119) 127),(R Z3956 u14 14)⟩,⟨Z1023,(R Z2006 u111 111),Z3082,Z4039⟩,⟨Z1226,(R u12 Z2243 12),Z3339,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1283,(R u112 (R u110 Z2357 110) 112),Z3543⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R Z2697 u114 114),Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2933,(R Z3979 u15 15)⟩,⟨Z1076,Z2089,(R u63 Z3135 63),(R Z4065 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1343,(R u112 (R u110 Z2472 110) 112),Z3613⟩,⟨Z550,Z1539,Z2745,Z3866⟩,⟨Z926,Z1886,Z2969,Z4005⟩,⟨Z1140,(R u98 Z2157 98),(R u110 Z3223 110),Z4095⟩⟩,⟨⟨(R u65 Z233 65),Z1398,Z2596,Z3716⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R Z2802 u114 114),(R Z3941 u14 14)⟩,⟨(R u18 Z971 18),(R u110 (R u98 Z1949 98) 110),(R u63 Z3019 63),Z4024⟩,⟨(R u119 Z1174 119),(R Z2218 u111 111),Z3317,Z4119⟩⟩,⟨⟨Z340,Z1449,(R Z2644 u123 123),Z3774⟩,⟨Z664,Z1777,Z2872,(R Z3960 u14 14)⟩,⟨Z1037,Z2017,Z3094,Z4046⟩,⟨Z1242,(R u112 Z2255 112),Z3488,Z4149⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R u110 Z2362 110),Z3572⟩,⟨(R u65 Z447 65),Z1509,Z2707,Z3832⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z2946,Z3983⟩,⟨Z1100,Z2103,(R u63 Z3139 63),(R Z4071 u32 32)⟩⟩,⟨⟨Z194,Z1366,Z2511,Z3639⟩,⟨Z556,Z1551,Z2756,Z3875⟩,⟨Z941,Z1898,Z2978,Z4009⟩,⟨(R Z1153 u55 55),Z2171,(R u63 Z3235 63),Z4103⟩⟩,⟨⟨Z281,(R u12 Z1414 12),Z2604,Z3722⟩,⟨Z647,(R u98 Z1735 98),(R u127 (R u119 Z2837 119) 127),(R Z3945 u14 14)⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),(R u63 Z3029 63),Z4030⟩,⟨Z1186,(R (R Z2222 u111 111) u123 123),Z3324,Z4123⟩⟩,⟨⟨Z344,Z1464,Z2655,Z3789⟩,⟨Z670,Z1789,(R Z2880 u55 55),(R Z3964 u15 15)⟩,⟨Z1044,(R u112 Z2039 112),Z3113,(R Z4050 u32 32)⟩,⟨Z1251,(R Z2273 u76 76),Z3496,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1316 82),(R u112 (R u110 Z2368 110) 112),Z3578⟩,⟨Z491,Z1529,(R Z2721 u55 55),Z3840⟩,⟨(R u82 Z903 82),Z1855,(R (R Z2959 u123 123) u125 125),(R Z3987 u32 32)⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3192,(R Z4076 u32 32)⟩⟩,⟨⟨(R u1 Z211 1),Z1375,(R (R Z2537 u97 97) u114 114),Z3680⟩,⟨(R Z560 u76 76),(R u63 Z1571 63),Z2767,Z3880⟩,⟨Z960,Z1905,Z2997,Z4014⟩,⟨Z1158,Z2191,(R u63 Z3240 63),Z4109⟩⟩,⟨⟨Z300,Z1427,(R Z2619 u55 55),Z3737⟩,⟨Z653,Z1746,(R u127 (R u119 Z2846 119) 127),(R Z3950 u14 14)⟩,⟨(R u82 Z1007 82),(R u119 Z1994 119),(R u63 Z3036 63),Z4034⟩,⟨Z1210,Z2231,Z3331,Z4129⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z1473,Z2678,Z3803⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1795 u97 97),(R u119 Z2889 119),(R Z3969 u15 15)⟩,⟨Z1057,(R u112 Z2054 112),(R (R Z3120 u123 123) u128 128),Z4055⟩,⟨Z1264,(R Z2300 u46 46),Z3517,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1277,Z2320,Z3539⟩,⟨(R u1 Z420 1),(R Z1494 u95 95),Z2692,Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2912,(R Z3976 u15 15)⟩,⟨Z1070,Z2076,(R u63 Z3126 63),Z4062⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R u63 Z2394 63),Z3594⟩,⟨(R u12 Z522 12),Z1535,(R u119 Z2730 119),Z3861⟩,⟨Z917,Z1874,Z2965,Z3996⟩,⟨(R u82 Z1121 82),(R u110 (R u98 Z2148 98) 110),(R Z3201 u46 46),Z4083⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3688⟩,⟨(R u16 (R u12 Z584 12) 16),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2788,Z3885⟩,⟨Z967,(R u110 (R u98 Z1942 98) 110),(R Z3015 u114 114),Z4020⟩,⟨Z1167,Z2205,(R u63 Z3265 63),Z4114⟩⟩,⟨⟨(R u8 Z310 8),(R Z1444 u76 76),(R u119 Z2633 119),Z3763⟩,⟨Z659,Z1765,(R u119 Z2855 119),(R Z3957 u14 14)⟩,⟨Z1025,Z2011,Z3086,Z4040⟩,⟨(R Z1231 u72 72),(R u112 Z2250 112),Z3341,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1285,(R u112 (R u110 Z2358 110) 112),Z3553⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R Z2699 u114 114),Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2934,(R Z3980 u15 15)⟩,⟨(R u18 Z1077 18),Z2091,(R u63 Z3136 63),(R Z4067 u32 32)⟩⟩,⟨⟨Z139,Z1356,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3620⟩,⟨Z551,Z1540,(R Z2751 u125 125),Z3868⟩,⟨Z934,Z1887,Z2971,Z4006⟩,⟨Z1141,(R u110 (R u98 Z2160 98) 110),(R (R Z3225 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z237 65),(R u12 Z1402 12),Z2597,Z3718⟩,⟨(R (R Z639 u14 14) u15 15),(R u34 (R u1 Z1668 1) 34),(R Z2804 u114 114),(R Z3942 u14 14)⟩,⟨(R u18 Z972 18),Z1958,(R u63 Z3023 63),Z4026⟩,⟨(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3318,Z4120⟩⟩,⟨⟨Z341,Z1452,Z2647,Z3784⟩,⟨Z665,Z1779,Z2873,(R Z3961 u15 15)⟩,⟨Z1038,(R u8 Z2021 8),Z3096,Z4047⟩,⟨Z1245,Z2257,Z3491,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R u110 Z2363 110),Z3574⟩,⟨(R u65 Z449 65),(R (R Z1521 u14 14) u32 32),Z2710,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z2947,Z3984⟩,⟨(R u82 Z1103 82),Z2106,(R u63 Z3140 63),(R Z4073 u32 32)⟩⟩,⟨⟨(R u1 Z205 1),Z1367,Z2512,Z3641⟩,⟨Z557,Z1552,Z2757,Z3876⟩,⟨Z948,(R Z1900 u97 97),Z2992,Z4010⟩,⟨(R Z1154 u55 55),Z2175,(R u63 Z3236 63),Z4104⟩⟩,⟨⟨Z293,Z1421,Z2614,Z3724⟩,⟨Z648,(R u98 Z1736 98),(R u127 (R u119 Z2840 119) 127),(R (R Z3946 u14 14) u32 32)⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),(R u63 Z3030 63),Z4031⟩,⟨Z1189,Z2223,Z3325,Z4125⟩⟩,⟨⟨Z346,Z1469,Z2656,Z3791⟩,⟨(R u110 Z707 110),Z1790,(R Z2881 u55 55),(R Z3965 u15 15)⟩,⟨Z1046,(R u112 Z2042 112),Z3117,Z4051⟩,⟨Z1259,Z2276,Z3498,Z4156⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1319 82),(R u112 (R u110 Z2369 110) 112),Z3579⟩,⟨(R (R Z507 u66 66) u76 76),Z1530,(R Z2722 u55 55),Z3854⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2960 u123 123) u125 125),(R Z3988 u32 32)⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),Z3195,(R Z4077 u32 32)⟩⟩,⟨⟨(R u1 Z212 1),Z1381,(R (R Z2538 u97 97) u114 114),Z3682⟩,⟨(R Z561 u76 76),Z1643,Z2768,Z3881⟩,⟨Z961,(R u34 Z1906 34),Z2998,Z4016⟩,⟨(R u119 Z1159 119),Z2193,(R u63 Z3242 63),Z4110⟩⟩,⟨⟨(R u8 Z303 8),Z1429,(R Z2620 u55 55),Z3738⟩,⟨Z654,Z1751,(R u127 (R u119 Z2847 119) 127),(R Z3951 u14 14)⟩,⟨(R u82 Z1009 82),(R u119 Z1996 119),(R u63 Z3037 63),(R Z4035 u32 32)⟩,⟨Z1213,(R u12 Z2232 12),Z3333,Z4130⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z1478,Z2681,Z3806⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1796 u97 97),(R u119 Z2891 119),(R Z3970 u15 15)⟩,⟨Z1058,(R Z2060 u72 72),(R Z3121 u123 123),Z4057⟩,⟨Z1265,Z2302,Z3521,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1280,(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2693,Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2922,(R Z3977 u15 15)⟩,⟨Z1072,Z2077,(R u63 Z3127 63),Z4063⟩⟩,⟨⟨(R u65 Z128 65),Z1337,(R u63 Z2396 63),Z3596⟩,⟨Z528,Z1536,Z2733,Z3862⟩,⟨Z922,Z1880,Z2966,Z3997⟩,⟨Z1126,(R u98 Z2151 98),(R u110 Z3220 110),Z4091⟩⟩,⟨⟨(R u65 Z231 65),Z1394,(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨Z618,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2793,Z3886⟩,⟨Z969,(R u98 Z1943 98),(R Z3016 u114 114),Z4022⟩,⟨(R u119 Z1168 119),Z2211,(R u63 Z3266 63),Z4116⟩⟩,⟨⟨Z316,(R Z1446 u76 76),Z2636,Z3765⟩,⟨Z660,Z1766,Z2859,(R Z3958 u14 14)⟩,⟨Z1027,Z2014,Z3092,Z4044⟩,⟨Z1235,Z2252,Z3349,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1286,(R u112 (R u110 Z2359 110) 112),Z3559⟩,⟨(R u65 Z443 65),Z1500,Z2700,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2935,Z3981⟩,⟨(R u18 Z1081 18),Z2093,(R u63 Z3137 63),(R Z4068 u32 32)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z1363,Z2488,Z3632⟩,⟨Z554,Z1541,Z2753,Z3873⟩,⟨Z935,Z1892,Z2972,Z4007⟩,⟨Z1150,(R u110 (R u98 Z2161 98) 110),(R u63 Z3232 63),Z4099⟩⟩,⟨⟨(R u65 Z238 65),Z1403,Z2598,Z3719⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R Z2805 u114 114),(R Z3943 u14 14)⟩,⟨(R u18 Z974 18),Z1971,(R u63 Z3024 63),Z4028⟩,⟨Z1182,(R Z2220 u123 123),Z3319,Z4121⟩⟩,⟨⟨Z342,Z1453,Z2652,Z3786⟩,⟨Z666,Z1780,Z2878,(R Z3962 u15 15)⟩,⟨Z1039,(R u8 Z2027 8),Z3111,Z4048⟩,⟨Z1247,(R u112 Z2261 112),Z3493,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),(R u110 Z2364 110),Z3575⟩,⟨(R u65 Z450 65),Z1527,Z2718,Z3835⟩,⟨(R u82 Z901 82),Z1852,Z2948,Z3985⟩,⟨(R u82 Z1107 82),Z2109,Z3177,(R Z4074 u32 32)⟩⟩,⟨⟨(R u1 Z206 1),Z1369,Z2513,Z3649⟩,⟨Z558,(R u63 Z1566 63),Z2761,Z3877⟩,⟨Z951,(R Z1901 u97 97),Z2994,Z4011⟩,⟨(R Z1155 u55 55),Z2179,(R u63 Z3237 63),Z4106⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1424,(R Z2615 u55 55),Z3733⟩,⟨Z650,(R u98 Z1739 98),(R u127 (R u119 Z2841 119) 127),(R Z3947 u14 14)⟩,⟨(R u82 Z999 82),(R Z1984 u55 55),(R u63 Z3031 63),Z4032⟩,⟨(R u8 Z1192 8),Z2226,Z3327,Z4127⟩⟩,⟨⟨(R Z349 u72 72),Z1470,Z2664,Z3792⟩,⟨(R Z718 u80 80),Z1792,(R Z2883 u55 55),(R (R Z3966 u15 15) u32 32)⟩,⟨Z1051,(R u112 Z2045 112),(R (R Z3118 u123 123) u128 128),Z4053⟩,⟨Z1260,(R Z2297 u46 46),Z3500,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R u112 (R u110 Z2370 110) 112),Z3589⟩,⟨(R (R Z509 u66 66) u76 76),Z1532,(R Z2724 u55 55),Z3858⟩,⟨(R u82 Z907 82),Z1867,(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),(R Z3198 u46 46),(R Z4078 u32 32)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),(R (R Z2539 u97 97) u114 114),Z3683⟩,⟨(R Z562 u76 76),(R (R Z1653 u80 80) u95 95),Z2779,Z3882⟩,⟨Z963,(R u34 Z1911 34),Z3003,Z4017⟩,⟨Z1161,Z2195,(R u63 Z3243 63),Z4111⟩⟩,⟨⟨(R u8 Z304 8),Z1433,(R u119 Z2621 119),Z3739⟩,⟨Z656,Z1752,(R u127 (R u119 Z2849 119) 127),(R Z3953 u14 14)⟩,⟨(R u82 Z1011 82),(R u119 Z2000 119),Z3071,Z4036⟩,⟨Z1217,(R u12 Z2233 12),Z3335,Z4131⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z1479,Z2682,Z3808⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1799,(R u119 Z2895 119),(R Z3971 u15 15)⟩,⟨Z1063,Z2064,(R (R Z3122 u123 123) u128 128),Z4059⟩,⟨Z1268,(R u110 Z2307 110),Z3531,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1282,(R u112 (R u110 Z2356 110) 112),Z3542⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),(R Z2696 u114 114),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2932,(R Z3978 u15 15)⟩,⟨Z1074,Z2080,(R u63 Z3128 63),Z4064⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u63 Z2399 63),Z3604⟩,⟨Z532,Z1538,(R u119 Z2739 119),Z3864⟩,⟨Z924,Z1882,Z2968,Z3998⟩,⟨Z1129,(R u110 (R u98 Z2154 98) 110),(R u110 Z3222 110),Z4093⟩⟩,⟨⟨(R u65 Z232 65),(R u12 Z1397 12),Z2594,Z3706⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2794,(R (R Z3940 u14 14) u15 15)⟩,⟨Z970,(R u110 (R u98 Z1948 98) 110),(R Z3017 u114 114),Z4023⟩,⟨(R u119 Z1171 119),(R (R Z2217 u111 111) u123 123),(R u63 Z3269 63),Z4118⟩⟩,⟨⟨Z319,Z1447,(R u119 Z2639 119),Z3773⟩,⟨Z663,Z1769,Z2870,(R Z3959 u14 14)⟩,⟨Z1032,(R u8 Z2015 8),Z3093,Z4045⟩,⟨Z1236,(R u112 Z2254 112),Z3445,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1290 18),(R u110 Z2361 110),Z3560⟩,⟨(R u65 Z446 65),Z1507,Z2706,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2938,Z3982⟩,⟨(R u18 Z1089 18),Z2102,(R u63 Z3138 63),(R Z4069 u32 32)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1364,Z2499,Z3635⟩,⟨Z555,Z1542,Z2755,Z3874⟩,⟨Z937,Z1893,Z2977,Z4008⟩,⟨(R Z1151 u55 55),Z2170,(R u63 Z3233 63),Z4101⟩⟩,⟨⟨(R u65 Z239 65),(R u12 Z1404 12),Z2602,Z3721⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2834 119) 127),(R Z3944 u14 14)⟩,⟨(R u18 Z983 18),(R Z1979 u55 55),(R u63 Z3025 63),Z4029⟩,⟨(R u8 Z1185 8),(R (R Z2221 u111 111) u123 123),Z3321,Z4122⟩⟩,⟨⟨Z343,Z1455,Z2654,Z3787⟩,⟨Z669,Z1781,Z2879,(R Z3963 u15 15)⟩,⟨Z1043,(R u8 Z2030 8),Z3112,Z4049⟩,⟨Z1248,(R u112 Z2266 112),Z3495,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R u112 (R u110 Z2367 110) 112),Z3577⟩,⟨(R u65 Z452 65),Z1528,Z2719,Z3837⟩,⟨(R u82 Z902 82),Z1854,Z2958,Z3986⟩,⟨(R u82 Z1108 82),(R Z2112 u97 97),Z3188,(R Z4075 u32 32)⟩⟩,⟨⟨(R u1 Z207 1),Z1370,Z2525,Z3661⟩,⟨(R Z559 u76 76),(R u63 Z1568 63),Z2762,Z3879⟩,⟨Z952,(R Z1903 u97 97),Z2995,Z4012⟩,⟨Z1156,Z2181,(R u63 Z3239 63),Z4108⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1425,(R Z2616 u55 55),Z3735⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2843 119) 127),(R Z3949 u14 14)⟩,⟨(R u82 Z1000 82),(R u119 Z1990 119),(R u63 Z3035 63),Z4033⟩,⟨(R u8 Z1201 8),(R u12 Z2227 12),Z3328,Z4128⟩⟩,⟨⟨(R u8 Z357 8),Z1471,Z2665,Z3801⟩,⟨Z761,(R Z1794 u97 97),(R Z2884 u55 55),(R Z3967 u15 15)⟩,⟨Z1052,(R u112 Z2051 112),(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨Z1262,(R Z2299 u46 46),Z3506,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),(R u112 (R u110 Z2371 110) 112),Z3591⟩,⟨Z512,Z1533,(R Z2726 u55 55),Z3859⟩,⟨(R u82 Z910 82),Z1868,(R Z2962 u123 123),Z3994⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3199,Z4079⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3684⟩,⟨(R Z563 u76 76),(R (R Z1654 u95 95) u128 128),Z2781,Z3883⟩,⟨Z964,(R u34 Z1917 34),Z3004,Z4018⟩,⟨(R u119 Z1162 119),Z2196,(R u63 Z3246 63),Z4112⟩⟩,⟨⟨(R u8 Z306 8),Z1438,Z2623,Z3741⟩,⟨Z657,Z1763,(R u127 (R u119 Z2850 119) 127),(R Z3955 u14 14)⟩,⟨Z1021,(R u119 Z2003 119),Z3073,Z4038⟩,⟨Z1223,(R u12 Z2239 12),Z3337,Z4132⟩⟩,⟨⟨Z406,Z1481,Z2690,Z3809⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),Z2904,(R Z3973 u15 15)⟩,⟨Z1064,Z2065,(R Z3123 u128 128),Z4060⟩,⟨Z1273,(R u110 Z2309 110),Z3536,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
