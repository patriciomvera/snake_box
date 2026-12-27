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
private def s2577738 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7986896951) (lf 141838208024582) (lf 141838208024582)) (node (lf 7583703087) (lf 3522871) (lf 7583703087) (lf 7583703087)) (node (lf 16980091061) (lf 133053390143546) (lf 16980091061) (lf 16980091061)) (lf 13208400238713586106406)) (node (node (lf 14698373275) (lf 8389615707) (lf 14698373275) (lf 14698373275)) (node (lf 1089973376620331187) (lf 3490135) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12027736546106405347334) (lf 136353267253326) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 13355992207901063725098)) (node (node (lf 100617059377319) (lf 1056887) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107859607) (lf 3482023) (lf 101717107859607) (lf 101717107859607)) (node (lf 63228026216531) (lf 131956831289446) (lf 63228026216531) (lf 63228026216531)) (lf 1892527)) (node (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 94905178124558541550665770) (lf 3539327) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1810525) (lf 68727329415221))) (node (node (node (lf 3154239495) (lf 2039929) (lf 3154239495) (lf 3154239495)) (node (lf 16174686381) (lf 3473723) (lf 16174686381) (lf 16174686381)) (node (lf 4228341815) (lf 1753174) (lf 4228341815) (lf 4228341815)) (lf 66528037642343)) (node (node (lf 10403111055) (lf 8255332411) (lf 10403111055) (lf 10403111055)) (node (lf 12416622771) (lf 3342691) (lf 12416622771) (lf 12416622771)) (node (lf 7315529805) (lf 128657222615126) (lf 7315529805) (lf 7315529805)) (lf 68727060930605)) (node (node (lf 7046766631) (lf 974911) (lf 7046766631) (lf 7046766631)) (node (lf 1515577) (lf 3424633) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 131957099724906) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13577380161132188991536)) (node (node (lf 15906250925) (lf 3326247) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826858) (lf 102266795671606) (lf 103366643826858) (lf 103366643826858)) (lf 6376087639) (lf 136905641320629))) (node (node (node (lf 1474709) (lf 113643749955258445950812216) (lf 1474709) (lf 1474709)) (node (lf 63225610018867) (lf 3342661) (lf 63225610018867) (lf 63225610018867)) (node (lf 12617973936) (lf 1966192) (lf 12617973936) (lf 12617973936)) (lf 13282196226605859799080)) (node (node (lf 160532187676712) (lf 114852675792889672658419772) (lf 160532187676712) (lf 160532187676712)) (node (lf 12416622741) (lf 3342697) (lf 12416622741) (lf 12416622741)) (node (lf 12322848423588720590862) (lf 138552827412566) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1974507)) (node (node (lf 12416589993) (lf 8658067569) (lf 12416589993) (lf 12416589993)) (node (lf 12416639157) (lf 3391869) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 136355548954736) (lf 1777753) (lf 1777753)) (lf 1990771)) (node (node (lf 11142112670088899674126) (lf 3457327) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (lf 1802448) (lf 138554908754100))) (node (node (node (lf 14362787991) (lf 136905573990584) (lf 14362787991) (lf 14362787991)) (node (lf 102816619602099) (lf 3457359) (lf 102816619602099) (lf 102816619602099)) (node (lf 1507504) (lf 117661569302606) (lf 1507504) (lf 1507504)) (lf 131957033582760)) (node (node (lf 12081004712) (lf 139104597409980) (lf 12081004712) (lf 12081004712)) (node (lf 93696104730989123407855654) (lf 3342701) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965263) (lf 133055537627226) (lf 7583965263) (lf 7583965263)) (lf 1925351)) (node (node (lf 58827831894059) (lf 3449251) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711622837) (lf 3408255) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 138555109113976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16376553650)) (node (node (lf 11745452175) (lf 3359031) (lf 11745452175) (lf 11745452175)) (node (lf 1548475) (lf 119859250413626) (lf 1548475) (lf 1548475)) (lf 1892455) (lf 8121147479)))) (node (node (node (node (lf 2617368583) (lf 7986798679) (lf 2617368583) (lf 2617368583)) (node (lf 11879702701) (lf 3359035) (lf 11879702701) (lf 11879702701)) (node (lf 1548461) (lf 136351925076026) (lf 1548461) (lf 1548461)) (lf 13208400238163494748198)) (node (node (lf 14698373275) (lf 8389615675) (lf 14698373275) (lf 14698373275)) (node (lf 133053122248883) (lf 3391835) (lf 133053122248883) (lf 133053122248883)) (node (lf 7047028807) (lf 138552290541646) (lf 7047028807) (lf 7047028807)) (lf 15839617194)) (node (node (lf 127005875314855) (lf 1056863) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352135846) (lf 3424627) (lf 101167352135846) (lf 101167352135846)) (node (lf 50033618214931) (lf 133056342933606) (lf 50033618214931) (lf 50033618214931)) (lf 1695919)) (node (node (lf 11879686315) (lf 3178789) (lf 11879686315) (lf 11879686315)) (node (lf 94905178124558541550665754) (lf 102266258800686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980353243) (lf 68727597867093))) (node (node (node (lf 5301985295) (lf 66528306077753) (lf 5301985295) (lf 5301985295)) (node (lf 16174686377) (lf 3522875) (lf 16174686377) (lf 16174686377)) (node (lf 4228341807) (lf 1785946) (lf 4228341807) (lf 4228341807)) (lf 66527500754985)) (node (node (lf 1261718) (lf 8255266907) (lf 1261718) (lf 1261718)) (node (lf 12685058227) (lf 3359079) (lf 12685058227) (lf 12685058227)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (lf 13429788193594314162220)) (node (node (lf 7046832169) (lf 778303) (lf 7046832169) (lf 7046832169)) (node (lf 66524279136309) (lf 3449251) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 136355146301546) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 13577380161132188794928)) (node (node (lf 1433647) (lf 3359023) (lf 1433647) (lf 1433647)) (node (lf 103366643826842) (lf 1490998) (lf 103366643826842) (lf 103366643826842)) (lf 6376087631) (lf 139104664576181))) (node (node (node (lf 1237015) (lf 113643749955258445145505848) (lf 1237015) (lf 1237015)) (node (lf 63225878470707) (lf 3293511) (lf 63225878470707) (lf 63225878470707)) (node (lf 12617973936) (lf 1982578) (lf 12617973936) (lf 12617973936)) (lf 136905372803303)) (node (node (lf 1417385) (lf 114852675792889672658288700) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 3359083) (lf 16443187381) (lf 16443187381)) (node (lf 12322848423038629232654) (lf 126458467762266) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1974503)) (node (node (lf 15637815465) (lf 8658034801) (lf 15637815465) (lf 15637815465)) (node (lf 136901614297269) (lf 3416479) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 138554572243056) (lf 8120901719) (lf 8120901719)) (lf 111830139851395719213367346)) (node (node (lf 11142112670088899641358) (lf 3506479) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 68723570860085) (lf 1523770) (lf 68723570860085) (lf 68723570860085)) (lf 1769680) (lf 138555110105268))) (node (node (node (lf 1269787) (lf 136904768684216) (lf 1269787) (lf 1269787)) (node (lf 133603213615283) (lf 3490127) (lf 133603213615283) (lf 133603213615283)) (node (lf 178126521466952) (lf 119860592590926) (lf 178126521466952) (lf 178126521466952)) (lf 59930565173291)) (node (node (lf 56628540153895) (lf 139104597278908) (lf 56628540153895) (lf 56628540153895)) (node (lf 93696104730989123407855638) (lf 3375473) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965261) (lf 136354072559706) (lf 7583965261) (lf 7583965261)) (lf 1925327)) (node (node (lf 58827026554891) (lf 3482023) (lf 58827026554891) (lf 58827026554891)) (node (lf 16711622825) (lf 3441023) (lf 16711622825) (lf 16711622825)) (lf 104576584825608357357895706) (lf 1990834)) (node (node (lf 11745419407) (lf 3424567) (lf 11745419407) (lf 11745419407)) (node (lf 16980091067) (lf 126456320278586) (lf 16980091067) (lf 16980091067)) (lf 57731273482279) (lf 8121147447)))) (node (node (node (node (lf 1409165) (lf 7986798647) (lf 1409165) (lf 1409165)) (node (lf 11879702697) (lf 3391803) (lf 11879702697) (lf 11879702697)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (lf 15571148966)) (node (node (lf 103364428988556) (lf 8255332459) (lf 103364428988556) (lf 103364428988556)) (node (lf 133053390684339) (lf 3318163) (lf 133053390684339) (lf 133053390684339)) (node (lf 58829979639883) (lf 119861129461846) (lf 58829979639883) (lf 58829979639883)) (lf 68727060930667)) (node (node (lf 127005875364007) (lf 1056831) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352037526) (lf 3506547) (lf 101167352037526) (lf 101167352037526)) (node (lf 1761367) (lf 136354877866086) (lf 1761367) (lf 1761367)) (lf 1974385)) (node (node (lf 12685025453) (lf 3309861) (lf 12685025453) (lf 12685025453)) (node (lf 94905178124558541550600218) (lf 1425454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1810651) (lf 68727597867061))) (node (node (node (lf 13892968591) (lf 113643749955258445950943320) (lf 13892968591) (lf 13892968591)) (node (lf 1080961229026328744) (lf 3547567) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 4228309039) (lf 1884262) (lf 4228309039) (lf 4228309039)) (lf 66528037642313)) (node (node (lf 1261710) (lf 8255266875) (lf 1261710) (lf 1261710)) (node (lf 16443154611) (lf 3424615) (lf 16443154611) (lf 16443154611)) (node (lf 12322848423588720623686) (lf 133055269191766) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 139104127639725)) (node (node (lf 11879653543) (lf 14093889000144529768510) (lf 11879653543) (lf 11879653543)) (node (lf 8120639543) (lf 3187075) (lf 8120639543) (lf 8120639543)) (node (lf 1769687) (lf 138554169589866) (lf 1769687) (lf 1769687)) (lf 13577380161131920359472)) (node (node (lf 34637770743847) (lf 3408175) (lf 34637770743847) (lf 34637770743847)) (node (lf 103366643761306) (lf 126456051843126) (lf 103366643761306) (lf 103366643761306)) (lf 6376054863) (lf 139104933028021))) (node (node (node (lf 5838921751) (lf 136905641107641) (lf 5838921751) (lf 5838921751)) (node (lf 63225610002451) (lf 3359055) (lf 63225610002451) (lf 63225610002451)) (node (lf 1540280) (lf 2031736) (lf 1540280) (lf 1540280)) (lf 136904835915945)) (node (node (lf 1482921) (lf 114852675792889672121417788) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 3391851) (lf 16443220149) (lf 16443220149)) (node (lf 14027448463) (lf 128657491050586) (lf 14027448463) (lf 14027448463)) (lf 1974479)) (node (node (lf 1400875) (lf 3162371) (lf 1400875) (lf 1400875)) (node (lf 12416639145) (lf 3359103) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 136355683172466) (lf 16711885015) (lf 16711885015)) (lf 111830139851395168316571698)) (node (node (lf 11142112669538808283150) (lf 3522863) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12685107381) (lf 113262180548666) (lf 12685107381) (lf 12685107381)) (lf 63229100089443) (lf 8121147507))) (node (node (node (lf 1532059) (lf 8389615731) (lf 1532059) (lf 1532059)) (node (lf 133603213631667) (lf 3359063) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630687948871) (lf 126457662455886) (lf 56630687948871) (lf 56630687948871)) (lf 13355992207901063921738)) (node (node (lf 56628540203047) (lf 139104060407996) (lf 56628540203047) (lf 56628540203047)) (node (lf 93696104730989123407757334) (lf 3408241) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965257) (lf 138553095848026) (lf 7583965257) (lf 7583965257)) (lf 1925295)) (node (node (lf 129205167055019) (lf 3514795) (lf 129205167055019) (lf 129205167055019)) (node (lf 1116994424628740264) (lf 3473791) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1802459) (lf 2007157)) (node (node (lf 1450033) (lf 3473719) (lf 1450033) (lf 1450033)) (node (lf 16980091067) (lf 128655343566906) (lf 16980091067) (lf 16980091067)) (lf 57731273252903) (lf 7986896999)))) (node (node (node (node (lf 1171471) (lf 7986667575) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 3440955) (lf 16174686383) (lf 16174686383)) (node (lf 2072765) (lf 1687630) (lf 2072765) (lf 2072765)) (lf 1908841)) (node (node (lf 120958896734348) (lf 8255332443) (lf 120958896734348) (lf 120958896734348)) (node (lf 4094074931) (lf 3514795) (lf 4094074931) (lf 4094074931)) (node (lf 5436448843) (lf 126458199326806) (lf 5436448843) (lf 5436448843)) (lf 68727060930637)) (node (node (lf 126455515512999) (lf 974943) (lf 126455515512999) (lf 126455515512999)) (node (lf 100617260679318) (lf 3375481) (lf 100617260679318) (lf 100617260679318)) (node (lf 103367511432038939215151126) (lf 138553901154406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13577380161132188991568)) (node (node (lf 11879686285) (lf 3326245) (lf 11879686285) (lf 11879686285)) (node (lf 94905178124557991190806554) (lf 136351119769646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2072797) (lf 139104933028083))) (node (node (node (lf 13825851535) (lf 113643749955258445950943288) (lf 13825851535) (lf 13825851535)) (node (lf 1466419) (lf 3293509) (lf 1466419) (lf 1466419)) (node (lf 12685090993) (lf 1917034) (lf 12685090993) (lf 12685090993)) (lf 66528037642281)) (node (node (lf 1228942) (lf 8255135803) (lf 1228942) (lf 1228942)) (node (lf 12685090997) (lf 3457383) (lf 12685090997) (lf 12685090997)) (node (lf 12322848423588720623630) (lf 136353804124246) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 131957302050988)) (node (node (lf 15637749927) (lf 8658067577) (lf 15637749927) (lf 15637749927)) (node (lf 8120639529) (lf 3375485) (lf 8120639529) (lf 8120639529)) (node (lf 1761430) (lf 133057014022256) (lf 1761430) (lf 1761430)) (lf 16175177905)) (node (node (lf 11142112670088899674150) (lf 3440943) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 102816283967642) (lf 136351656640566) (lf 102816283967642) (lf 102816283967642)) (lf 1802456) (lf 136355885498548))) (node (node (node (lf 14429905047) (lf 136905574121656) (lf 14429905047) (lf 14429905047)) (node (lf 11289920813158069854226) (lf 3440975) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1540272) (lf 2064508) (lf 1540272) (lf 1540272)) (lf 136905372803241)) (node (node (lf 1482925) (lf 139104664395965) (lf 1482925) (lf 1482925)) (node (lf 1499191) (lf 3457387) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (lf 1974447)) (node (node (lf 58827026571307) (lf 3350935) (lf 58827026571307) (lf 58827026571307)) (node (lf 16711622839) (lf 3383707) (lf 16711622839) (lf 16711622839)) (node (lf 16644776150) (lf 138554706460786) (lf 16644776150) (lf 16644776150)) (lf 1999091)) (node (node (lf 11879702695) (lf 3162419) (lf 11879702695) (lf 11879702695)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (lf 194621209362531) (lf 8121147495))) (node (node (node (lf 1794203) (lf 8389615723) (lf 1794203) (lf 1794203)) (node (lf 102266796671155) (lf 3424599) (lf 102266796671155) (lf 102266796671155)) (node (lf 56630151012359) (lf 131955220676686) (lf 56630151012359) (lf 56630151012359)) (lf 13355992207901063921706)) (node (node (lf 10847144912192706764806) (lf 1056891) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 93696104730988573316399126) (lf 3441009) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16107839694) (lf 128658296356966) (lf 16107839694) (lf 16107839694)) (lf 1892559)) (node (node (lf 128654538801323) (lf 3547567) (lf 128654538801323) (lf 128654538801323)) (node (lf 1531963) (lf 3506559) (lf 1531963) (lf 1531963)) (lf 1794202) (lf 68727597867123)) (node (node (lf 62125695688745) (lf 3506487) (lf 62125695688745) (lf 62125695688745)) (node (lf 1548469) (lf 131953878499386) (lf 1548469) (lf 1548469)) (lf 13208400238713586335782) (lf 7986896983)))))
set_option maxRecDepth 65536 in
private def p2577738 : Prog := (q (q (q (q (q (q (q (q (w 0x9ba155c2d70555 0xd76156835b8596 0xafe16482cb057d 0x832135c2d704d5) (w 0x932164c18903ee 0xb521afc26105aa 0xb5c141436185ae 0xd8e12d82ae8507)) (q (w 0xd8416341838306 0xb5416b82ba86c3 0xd9601e806e85ab 0x9321b3c26b0575) (w 0x8b417c42df85be 0x7e419343698456 0x80c197436b83ee 0xbb21b5c36b068a))) (q (q (w 0xd12176c1f703f6 0xbb617682ef040a 0x9da1b6c05900e1 0xc404b8263059a) (w 0x9de05981f2812f 0x93c0f280f30461 0x1fc0c781c881e7 0x84c15f81c880ff)) (q (w 0x7dc12781a50312 0xdc6054809e86df 0xa6a14cc2c10531 0xdce139829b854e) (w 0xa121bac25904f5 0x95c148428585a6 0xdde133811b0523 0x45a16dc2db0499)))) (q (q (q (w 0xde6082823d00d2 0x9fa1bdc25b04e1 0xb2c14f425d84ba 0xa7616b829c84ff) (w 0xa7e19881f906b1 0x93413882c105b9 0x9d21bec07304e3 0x9fc14b427584be)) (q (w 0xdfe0418116852f 0xe21c0c2d305a1 0x87411943838106 0xbdc0fc83028467) (w 0xc412b8266870b 0x99e042838284af 0xa8a14ac2d70529 0xd6c13d42a385a6))) (q (q (w 0xe0e044811686b7 0x99c03b80ab0185 0xbf4117833480ef 0x264074426786d2) (w 0xb5c159409981ea 0xafe15f82128567 0xb5e019803701b9 0x84a161c2cb0585)) (q (w 0x2bc0754369858e 0xb3412a43878152 0x16c018800104c6 0x16403a400180ae) (w 0xc0c02c82e680b7 0x97e12f828a84ab 0xada131c2bf0399 0xb4c15a428b8582))))) (q (q (q (q (w 0xade12f80e0856b 0x8d2160c36700e1 0x7cc0ec4235834a 0xb9e0d281ca859b) (w 0x722156c2cb0559 0x66e037817f0336 0x842165c35b00dd 0xabc0cd435b82a6)) (q (w 0x96412d82bb04de 0x9e413d827d04c2 0x90c0668189017a 0x2f601e824b048e) (w 0x2f20cdc0530435 0x5ec0e440bd8102 0x7e00f815e82f7 0xc52121c03d0619))) (q (q (w 0x5c0aa82eb017a 0x534186830f0026 0xc440df81bb029e 0xc240e182e5036a) (w 0x5ac183830b02d2 0x2bc08b40bd8616 0x2ac08a42478232 0x37212cc371013e)) (q (w 0x96e08b811500a2 0x2f40ae81650179 0x59606a8114817b 0x452130c3770061) (w 0x76a137c11900ca 0xd841084279813a 0x7d40ef8211849a 0x97612e82a084f7)))) (q (q (q (w 0x46213ec1070229 0xd8604582af81aa 0xb621b3c2d90499 0xb4612682d105a6) (w 0xb82150c2a70541 0x93407382a784be 0xa06146828081cf 0x30a146c0c90231)) (q (w 0xb541264047808e 0xb5606a80c285a7 0x5ba027c04f0331 0xa3c08d42d982a2) (w 0x76c05681f2851f 0xa4413441f383ae 0xa9c126411b8236 0x47409640e381c6))) (q (q (w 0x9a612982c8825b 0x1fa079c22301e5 0x994018407f84a6 0x996170824c8063) (w 0xa4a126c2dd0499 0xa941474291854a 0x1de0878076851f 0x72a096c1250259)) (q (w 0x45a149c1a505a6 0xa32152c07d01e2 0x69c130428d80fa 0x19404641a78352) (w 0x45a0d4c119022a 0x71a153c08901ee 0x95c15c41c785a6 0x7ae0f581d88573)))))) (q (q (q (q (q (w 0x3b2158c2570561 0x8a41af42c981f6 0xb7604e80c285a7 0x292170c0d70225) (w 0x31e06380c50152 0x34e0f680d3042d 0x11a0f6c0a301d1 0x14c0cc4377813a)) (q (w 0x6b60d682388713 0x7860f0809103a5 0x5fa119c1df0465 0x27a01dc18b0076) (w 0x2d408a438b8156 0xe3e15082c4871b 0x4620a3c141028d 0x97c072439180a6))) (q (q (w 0x86e06d821a81cb 0x85a1c9c0690471 0x63c0d341f183e2 0x87c11a4395831a) (w 0xb4e0fe82d2846b 0x8ea011c02302bd 0x7401643978156 0xa7614e83688733)) (q (w 0x51a1cdc0ff0229 0x164160414783fe 0x2b404f42c185ce 0x1ba1cec1db03ae) (w 0x24c05c439f84ea 0xe8e0a982688743 0x7321d2c1e703ad 0xadc13243a78272)))) (q (q (q (w 0xbac08482f2856f 0x76613b81d88753 0x2a605480af01d1 0xbaa0a7c017029d) (w 0x53c1d441098212 0xeae0a782ea8753 0x5de12b82a902ed 0x1e61d480790731)) (q (w 0x7ca12bc01d0751 0x3dc051803901b6 0xb241c380ed01de 0xea403c814f04ae) (w 0xb9408682ea80f3 0x1e603c814f0147 0x3a077c1e70471 0x3e408a40f78376))) (q (q (w 0x8e402e81ae84af 0xe202ec0b30152 0x20c042811501ea 0x6401541118222) (w 0x7407c811100f2 0x2a408a40198146 0x36c08c407981ea 0x4460d782388147)) (q (w 0x4520d7c16105b1 0xd7a02ec0f500ba 0x13c10b41f783ee 0x8e60c481c8809f) (w 0x56a154c0fb0225 0x6940e3415b824a 0x1640cf41c784a2 0x1ce1b980728593))))) (q (q (q (q (w 0x93216cc2230499 0x60e11281750306 0x4fa112c1530605 0x53c18443738386) (w 0x35c03b81188753 0xc521d6c153062a 0x21c1b943af82a6 0x4241d483ad022e)) (q (w 0x4521b9c15102e6 0x214157407780ee 0x20c0828112855f 0xec605280c2875b) (w 0xdce085837305c9 0x5040a3838f03a9 0x9a40fb82c6828f 0x5e00b830883ef))) (q (q (w 0x8ca134c25105cd 0x94411a4233849e 0x4b60b5812c846b 0xb2201dc1fb0075) (w 0xdc02e42c9845a 0x7de12981f680bb 0x9ee10e824f04f5 0x60a0e3c21f038d)) (q (w 0x944160418383fa 0xb9e0ba817e8583 0x6021c7c0d10225 0x35c08c4181823a) (w 0xc8c08e83468767 0xede0db82e4876b 0x11402743b98216 0x13e1d98108808b)))) (q (q (q (w 0xc1a03dc07b005d 0xee418843bb823a 0x62414e81488773 0x92c1248245023a) (w 0x5c1838315061a 0x92e08483730026 0xe4082827703ad 0x32406a824b018e)) (q (w 0x37c08c8117048e 0x70c0e0804f0212 0x6241ac404f8772 0x30403d40c7868e) (w 0xb94084804f0232 0x42c172404f8216 0x30602683b080f7 0x42e01a80370119))) (q (q (w 0x4e4125c1c3060d 0x40408a427780f6 0xd0c0c48354853b 0x92412282628687) (w 0x9dc027807d06e6 0x42406b83148493 0x98c1cd803884c7 0x13c03d80850106)) (q (w 0x9de1c6821684c7 0x13c12480c900ed 0x13e084826300f6 0x62403d81c10619) (w 0x6dc1888263009e 0x17c04c404f80f6 0x2740ec407b806e 0x42609e81a68133))))))) (q (q (q (q (q (q (w 0x4f61bb804d05b9 0x69e1a981df069d 0x3a2124c189041d 0x35c08a4263813a) (w 0xdde09c826886e7 0x93c10e82d10465 0x24c05d423383ea 0xb4608280388177)) (q (w 0x28a1c6c1e7042d 0x3ec07443b98116 0xef6082838281d3 0x9921d0c04f0741) (w 0x94416c439f873e 0x13c07142d9809e 0xb2e16580b881c7 0xb2a0f5c09b03d5))) (q (q (w 0x35c06142cb807a 0xb260d282c8877f 0xf06027801905e9 0xfa098c11d0261) (w 0xe03780710006 0xa4a01fc28b033d 0xfc16c406f843e 0x99201fc223034a)) (q (w 0x40c01c407181ca 0x862145c0ff01cb 0xada10cc1e901b2 0xca4149c04f00b2) (w 0x14416b808c856f 0x3821e1c115022e 0x5d401f43c580b2 0x7d60fa832c807f)))) (q (q (q (w 0x34a1c4c3890719 0xae40d540d38332 0xdb4003802e8333 0x30a017c275009e) (w 0x11a057c0ab015e 0x30e06b8193010e 0x6ae10f82210669 0xd5215cc21d0671)) (q (w 0xae219ac1f903fe 0x89c1ab42b98442 0xdf215cc2b9067a 0x4c21bec205007a) (w 0xec2039c03d00e6 0x9541a543c78086 0xe561ca81cc84ab 0x38e100809301c5))) (q (q (w 0x7d619a81f5065d 0xd320c0c03d0301 0x6ae0d5833d0456 0xb9a19ac0630071) (w 0x8b4187433d807a 0x88c17e43c985e6 0x8b410f83048797 0xbfc02c8348879b)) (q (w 0xf4604082fe879f 0xd5a071c22901c5 0xc021abc2290446 0xd5e1ab8305043a) (w 0xc021e9c1f90641 0xce2113c227045e 0x89e11382f90452 0x7c20adc22b02b5))))) (q (q (q (q (w 0xd4026805305ba 0xf4c18c42dd81aa 0xcec0fc832485f3 0xf4e005831a8673) (w 0xf5619581f906a1 0x921ebc0af0761 0xf341e540118022 0xe2012c3cd069a)) (q (w 0x35c04c43cb81a2 0xd440fe803e8133 0xd541a2834b04aa 0xf1a01fc30306b2) (w 0xdac15b43c7806a 0xd7c1b442b785ee 0x4461c9811086d3 0xda20d6c1050359))) (q (q (w 0x1a404643938312 0x72e1ca81ca879b 0xcfa023c0a5008d 0xd2a052c2fb0526) (w 0xb321cac3030526 0x1ee0dc809d00f6 0xb3619f82030651 0xcaa1ecc1f90651)) (q (w 0xda21edc3410406 0xc440c483dd809e 0xf7e186831505e6 0xc821c1c1030705) (w 0x13c07043e18016 0xdb6027836c81c3 0x4c21d0c2010741 0x13c169413182da)))) (q (q (q (w 0xb4e0fc835a82db 0x30a05dc2010175 0x94c11c40c3832e 0xf1611683c48473) (w 0xa4a160c04f0581 0x4341be422d845a 0x39e02780e68527 0x1c20a3c1ff028d)) (q (w 0x35c0f84071809e 0x72e12781ca83e3 0x56a05dc04f0175 0x13c1e2415b82d6) (w 0x606101818082d7 0x1ba0a3c169028d 0x434039406f84a2 0xcac0d382d280e7))) (q (q (w 0x18c02f416986a2 0x45c033808c80bf 0x35400e80f90022 0x2c17c401181a2) (w 0x69e1ec834a80cf 0xcac1bec08106d9 0xdf41a543c58652 0x19c1e281f906a2)) (q (w 0x34414e437d870a 0x78c0678108853b 0x84c0e481cd03ca 0x2041bb40cf841a) (w 0x6cc0df832b0632 0x5fa084c1b90652 0xd7c0ba819f00da 0x8e415d82ab0566)))))) (q (q (q (q (q (w 0x1b60c4821d034a 0x46035801104ad 0xc3a0bfc15702e5 0x5fa036c30d00da) (w 0x55c0b7419f827e 0x6a408580c082af 0x30603580110232 0x3c411981af04f5)) (q (w 0x1f41e88117009e 0x5a40b682c68217 0x1b20b4c2ff0682 0x3240b481f50216) (w 0x44035803f0182 0x31c0a983dc80db 0xfc0368331060a 0x3240b4835703ea))) (q (q (w 0xfe03580110182 0x2341e680630345 0x1ac01f828b022e 0x67a01fc0c101aa) (w 0xd0c1b4406d8376 0xc041a78153009e 0x32401f832d06aa 0x441ab81f50182)) (q (w 0xfe0df819e8023 0xf2c12b40118022 0xe2060c361054e 0x45408b80d10112) (w 0x5a600883610217 0xe20b6c3610071 0xd84145419f8706 0xe2008c1690022)))) (q (q (q (w 0x3d603280f505ba 0x5a601a805303e1 0x4640b4806b0351 0x85a0d1c01101ae) (w 0x35c05580b50186 0x7c40c980468187 0x3d40b481a30186 0x4406b83730232)) (q (w 0x82c0e6401180d6 0xc44186813703ee 0xc540bf83af07be 0x30e1af82bb0612) (w 0xa740b381ef0475 0xe20b4c011020e 0x3ec08283b1009a 0x5a406b83730232))) (q (q (w 0x46a008c011053a 0x9a40d08003024e 0xe02781a500b2 0xbf41b7803f05f5) (w 0xbdc11282ff0606 0xafc1d3411b809e 0x5a617d82f50312 0x89408d81b90376)) (q (w 0xbdc181830505fe 0x4ec130411b809e 0x7940f1818f031a 0xbf416980cf00de) (w 0xc0c18282ff044a 0xd7c16382bb05ee 0x78c001406f804a 0x31c0c78189031a))))) (q (q (q (q (w 0xd7c15d83690422 0x9341bd8367056a 0x5ec164400382a6 0xc1ac8345034a) (w 0xd7c15d8059073e 0xe4a001c367056a 0xc1a5833f02a6 0xca40d282388007)) (q (w 0xc198832f064e 0x5da001c35f0576 0x694164807f01e6 0x2c0df832280ff) (w 0xd7c16782bb00fe 0xdb40bc8367056a 0xf8203fc24d06f6 0xdec1b6807f037e))) (q (q (w 0x4ec147407f849a 0x63c0c680310396 0xb4c1b481e503c6 0xd2c1a6832902a6) (w 0xaec05b800300fe 0x482001c35f058e 0x524148817d0246 0x2c00480490062)) (q (w 0xe7c1b481e50026 0x54c169802f06da 0xd4c1958349079e 0xdec037800306a2) (w 0x93413282c704fe 0xe012835f05b6 0xc0c17f822502d1 0x4e4098400985ee)))) (q (q (q (w 0x46c0368002805f 0x1f40e883cb00c2 0x45c08a80c90132 0xdaa001c01102ca) (w 0x4e41604031837e 0xc4037c2f900ce 0x6e414f83850652 0x6fc037403186d6)) (q (w 0xe1401881f90696 0xf541b581b9053e 0x45c04c807d0006 0x5940858011022a) (w 0xc603d813c8007 0xe0411a816102ad 0xbf40d28239057a 0x33a037c0f1060a))) (q (q (w 0xd3415d82c702a6 0x1bc027822d06be 0x1f415b80a50312 0xb540478025072a) (w 0x440878031009a 0xfc00180f100d6 0xbfc1168348807f 0x13416a808f007e)) (q (w 0xc087803101e2 0x43c0d4806b0022 0x95201fc00300d6 0xaec070810903f2) (w 0xdf4136826b050a 0x13416a808f037e 0x1be1c2836b00d6 0x1bc03dc0ff0071)))))))) (q (q (q (q (q (q (q (w 0x3c4012803f053e 0xc087803100ca 0x4c2018c06b0022 0x1b4018403f852a) (w 0x35412380e48063 0xc018811900db 0x464032807a8063 0xe01883610006)) (q (w 0x69a037c1530651 0x67a03dc12f024a 0xc41b0800301a2 0xc606a827c8007) (w 0xcd408b407f8006 0x26614e80fb04c6 0xc008807f05e6 0x58c13380c2814b))) (q (q (w 0x45c03e803906f2 0x4414e807f0132 0x30e052804f0006 0xc640538143012d) (w 0x56c073807102b2 0x83c01680490036 0xe7c00383e107a6 0xd7c163805906da)) (q (w 0x9341bd83670546 0x1bc1084049809e 0x58c13380490696 0xe4030837902c2) (w 0x29402780c3037e 0x26414e81d1016e 0x1f408a80c900fe 0x4408b811103ba)))) (q (q (q (w 0xa6c03d40498006 0x58c09c82730672 0xde417c806706fa 0xdac01c83d5037e) (w 0x1fc04c829d0092 0xc08380110006 0x1f41b580088093 0xc841d1831c8013)) (q (w 0xf840174061863e 0x1841ad8351068a 0xcac124832680c3 0xb1c14c8061065e) (w 0x1861b5835f049a 0xb4c09c803f058d 0xcdc19983d30636 0x18411783250676))) (q (q (w 0xde40d6816303ba 0x24027806b011a 0x9e408a81170192 0x4402481b90376) (w 0x1fc168807f0006 0x5b2004c003053a 0xc14e8009077a 0x20c04283ca8007)) (q (w 0xe00182e500ee 0x2608c806d022d 0x13c17940038006 0xfe081837e8023) (w 0xf1a001c14f0005 0x3441cd404981aa 0x19e080838e80c3 0xe5a036c16702dd))))) (q (q (q (q (w 0x32405d406f815a 0x55418a40778026 0x1fe0aa814c80f7 0x236129824f06a5) (w 0x25e127825106a1 0x26613482a50469 0xf4102827100e9 0x66c0514075817a)) (q (w 0x2341ac40a381b6 0x29603f81f2811b 0x51406f83a90739 0x23604b808c814f) (w 0x96a04bc0510711 0x9e40eb823703ce 0x29c17980a503d6 0x29e05e8148814b))) (q (q (w 0x4ba056c0bd0295 0x2f409940bb817a 0x31e05e827a8187 0x992067c0bd06bd) (w 0x2f416d40d1817a 0x39605e836681bf 0x932079c0bd05bd 0x2f407340ff817a)) (q (w 0x40605e81c681cf 0xb62081c0bd0305 0x2f41164109817a 0x43e05e839e8217) (w 0x1ca08dc0bd0525 0x2f40384073817a 0x38e05e80e280e3 0x86a001c0bd0005)))) (q (q (q (w 0xa8405340bd832e 0xa9c1d9839c8243 0x86405e80390112 0x9bc01c40bd8626) (w 0x75c0f48215025f 0x2f605e83130772 0x36e06d80d90071 0x39a098c0fb01e9)) (q (w 0x2a40f640e780b2 0x4ce0a683088153 0x2a209dc01d01d9 0x1a6031806901de) (w 0xba209ec29b01e5 0x4b20a1c04f0032 0xcd2096c22b027a 0x52608b811500a2))) (q (q (w 0x48608e812101e5 0x462022c0b50089 0x2d606b837301ea 0x3b413e83870291) (w 0x3d600e80ed81fa 0xeea07ec2b9044e 0xa840b980ad026a 0x51c0ea8151058a)) (q (w 0x4d60a081ff02ea 0xc340e081bf001d 0x23c0af830b026a 0xa404e83130026) (w 0x6f407b4017802e 0x3f200bc017061e 0x274014801702be 0x25c1d840178732)))))) (q (q (q (q (q (w 0x35c0d44029809a 0x2dc0e183c0812f 0x27400c82e2813b 0x27602780b7021a) (w 0xdcc08c813105e5 0x91400180d7009e 0xdcc07d80b481ef 0x27407b8142816b)) (q (w 0xe40328372813b 0x35c08c8003009a 0x25c00140f78006 0xb3207bc0f7006a) (w 0x39411883db034a 0x3f61418285059e 0x8c418881a5061d 0xb340b582f28263))) (q (q (w 0x3f409882cf019e 0x80c08540fd82aa 0xc141a683470662 0x940df815501fa) (w 0x6ec10b838d03ba 0x28c07883d700a6 0x23c1b981190352 0xc06b80f7077e)) (q (w 0x1340d4405385ca 0x14c18340f78232 0xc52029c09d0496 0x3da04ec31104a6) (w 0xe32020c0d50082 0xd402083b10722 0x94418b404181aa 0x14c02080d58622)))) (q (q (q (w 0x104018808c8083 0x274029403180a6 0x6a402280ae8083 0x35c01881a8808b) (w 0xc1c0da824b0082 0xe04e80028063 0x35c1df80170189 0xc405a8002802f)) (q (w 0x14e0da83068083 0xc602080c10061 0x172020c16302b9 0x45c02f8149010e) (w 0x1761e480fb01d2 0xf22010c02101d5 0x1740d5802101f2 0x87c18b40218792))) (q (q (w 0x4341b2405d861e 0x2be101812080bf 0x612034c06500d1 0x232021c1950086) (w 0x43403a408d81b6 0x306102833c80eb 0xc3a06dc2030259 0xc5a075c30b0456)) (q (w 0xe207bc315049e 0xe0c1b080fd80c2 0xa2001c0030217 0xa601a800301ae) (w 0x35c0ca838d0091 0xa601480358006 0x35c08c829d0072 0x13407e40498006))))) (q (q (q (q (w 0xc06b811904de 0x44c1e680ee81fb 0xcc08283ad0762 0xc00b80d7006e) (w 0xc07e80170092 0xbc14b80a6802f 0xd1c00583b50067 0x90409582510662)) (q (w 0x5440aa80430622 0xc415780a305ca 0x3f400b80c50026 0x184097800301ae) (w 0xe200bc00301ae 0x35c08c8065008a 0x2ba022c00306e6 0xcac1a0804f0446))) (q (q (w 0xc32030c2ff06a6 0x1960188151015e 0xc22053c223062d 0x4c02180a700ca) (w 0x35c08c804d018a 0xc02280a302aa 0x4740194065802e 0xbec17b800b0406)) (q (w 0xcc02780648067 0x314009804300c2 0x134172815102aa 0x46402282af0146) (w 0xc06b8031016a 0xeb40234017802e 0xe2401480d30072 0x2405a800301ae)))) (q (q (q (w 0xa004c003002e 0x25c0014031816a 0xa600b80310052 0xc401483ad0091) (w 0xa600b800301ae 0xaa408280350071 0x2401482e100ce 0xe00180d7002e)) (q (w 0x26101813d005d 0x96a001c10b0005 0x9740564017820e 0x8a41794029817e) (w 0x88c179402f8626 0xbe01783a5062e 0xc6005808100e5 0x1c2019c1250175))) (q (q (w 0xc00b403580b2 0x49c094819c802f 0x11614d80c28087 0xbb2023c1fb0629) (w 0xc32024c0b70372 0x64008404d840a 0x1a412d40118006 0x3ec0018115022e)) (q (w 0xc1e14037806e 0x58c037809e809f 0xbca010c2670042 0xe2030c30f00b2) (w 0x2a404d8051006e 0x3ec0748115022e 0xde02a800300c2 0xe2030c3b901ed))))))) (q (q (q (q (q (q (w 0x15403082a700f2 0xbcc01b80d5006e 0x30201bc30f00b2 0xc3202ac05f06ba) (w 0x32417581b30596 0xdc00182450482 0xbba030c07d011e 0x452032c2f1049e)) (q (w 0x554099406180c2 0x1a6001837080cf 0x45404680630276 0x3d4034406180c2) (w 0x18608b8061022a 0x18400180fb0715 0x282034c0d500c7 0xc05e81d101f2))) (q (q (w 0x18603480610156 0x3da032c00300c9 0xe82030c06300c2 0xdec1ba805f051a) (w 0x24c0708289050e 0xc4a02fc03d047e 0xdc032805f03b2 0x17c175406180c2)) (q (w 0xdc0018061017a 0x3e408c82f301e2 0x1860d9830c80bf 0xbaa02fc11700be) (w 0x36413b40638006 0x2f402a81870072 0x22c031830f00c2 0xdc02f807d0112)))) (q (q (q (w 0x59c11e403781ee 0x41c08b8037039e 0xc06e4037806e 0x854036405180a2) (w 0x44408a80b300a2 0xdc06a8037022e 0x41c01b80d480a3 0x19c184403780a2)) (q (w 0x4740a0802880a3 0x1441228241002a 0x104049803d0616 0x354189830d060e) (w 0x6c40ed81b90376 0xbac01b82f304b2 0x3d406a40158006 0x5601b80150362))) (q (q (w 0x272014c1670475 0x5601b81b1002a 0x27201bc3630301 0x541728117010e) (w 0x1b410a802880a3 0xa60838051022a 0x20c01c808d0735 0x541728087010a)) (q (w 0xfc04640398052 0xa400a82e50232 0xa400a83b68053 0x4e401840158072) (w 0xc600583068053 0x33a01cc2790625 0x54068403f802a 0x15600a80de80a3))))) (q (q (q (q (w 0x3ca02fc01501c9 0x5407f4065802a 0x1a600a810280cf 0x43a036c39d0625) (w 0x5408d406f802a 0x1ce00a80e280e3 0x1d203cc0a50625 0x5406d4075802a)) (q (w 0x2600a80088107 0xd2042c01501cd 0x8c1854015802a 0x19409c829b0066) (w 0x7ec18783070622 0xc5400c82eb00ba 0xc0168007001a 0x1fc07681b7037a))) (q (q (w 0x24c042400d803a 0x8e00d80728033 0x56078801b0029 0xb201ac1b901d5) (w 0x4405c400f801e 0x1fe00880be80e7 0xfa042c011018d 0x44028403f8022)) (q (w 0x156008805480a3 0x19202fc01100bd 0x4403340658022 0x21e008810080cf) (w 0x1ba034c01100d1 0x44041406f8022 0x2600880088107 0xb9a008c01100b5)))) (q (q (q (w 0x80400c405b83fa 0x14e02983108033 0x192043c139010d 0x116101811d008a) (w 0xb5c0588005004d 0x59c13e8107002e 0x21418b40058006 0x1ec066806d000a)) (q (w 0xbac0a6815102aa 0x3e402740178006 0x9e00b806b0412 0x9c0da801d001d) (w 0x4ca007c01700d6 0x514007801d80f6 0x760a2801c801f 0x36172800d002d))) (q (q (w 0x6f4172400f801e 0x8e0788022802f 0x92013c1c105c9 0x4fc0b840218042) (w 0xac03b8114804b 0x640b5801b01e2 0x8c01540198126 0x1fc0648013022a)) (q (w 0x45a009c0930742 0x1c03e802d002a 0x14413a801100de 0xf4009401180b2) (w 0x4e100830d05e6 0x4200ac03d0021 0x70c17281bf0486 0x59c0124011861e)))))) (q (q (q (q (q (w 0x1b400980168037 0x13400180510502 0x6240434013805e 0x58409c80988047) (w 0xb60e182e48057 0xbca007c00f0611 0x81c0dd80210022 0x5a008c003001e)) (q (w 0x1418b8109006e 0xc1c17983110312 0xc3418a80490022 0x4c0dc81b1001e) (w 0xedc00d40058372 0xbcc187830d002a 0x1401080470022 0x8c18840138006))) (q (q (w 0xc3418b8015076e 0xbcc183830f062a 0x1401080110026 0x4e01380470006) (w 0x2e09c800b0065 0xc3c03680190025 0x14412f828105e6 0xc0028021008e)) (q (w 0x66008801a8027 0xc44183802b0049 0xc3c0088019062e 0x81c01f82cf0576) (w 0x4c104801d0612 0x4600180050042 0x6cc1868015076d 0x7418482070022)))) (q (q (q (w 0x4c10482f3061e 0xbac00180050042 0x4e404140058006 0x4e15881908023) (w 0x1200ac0390009 0x3d400240198732 0x2440658072800b 0x12c02b80128037)) (q (w 0x2009c07100ea 0x77c01d81d3012a 0xb0c0f080750026 0xf4034812300aa) (w 0x603383630182 0x81c032829b0015 0xc3c01a8311001e 0x7c18583070372))) (q (q (w 0xbaa005c02700c6 0x4e0fe8205002a 0xc2c1108005062d 0x3a00ac01f000b) (w 0xc3418883070052 0xc4004400f8016 0x5400783ab0612 0x2c1868311060e)) (q (w 0xc3c00883088013 0xc2c0048017001a 0xc44005830d003e 0x1040754009860e) (w 0x2e00481b100ba 0x36004801300c1 0x40ce80430331 0x16c0ba801b0316))))) (q (q (q (w 0xab40288281038a 0xcc02f82b500aa 0x494061811f003a 0x19414d801f0616) (w 0x15c01e8307001a 0x2c0d9830d00ea 0x240d8830f0756 0x403c81708003)) (q (w 0x7c1858033026e 0x2c00680650536 0x240d8830f060e 0xc2402280608003) (w 0x7c18581250002 0x2c18381b1061e 0x241db80310012 0x2004c12b0003))) (q (w 0x14038830d037e 0xbac0298081003e 0x62001c0090006 0x2001c003000e) (w 0x3005a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577738 : (runProg 5 (evenMask 217) (s2577738,get4 s2577738 0) p2577738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h97 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R u97 (R Z3948 u14 14) 97)
  have u79 := (R u97 (R Z3968 u15 15) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u96 := (R u97 (R Z4066 u32 32) 97)
  have u50 := (R u97 Z4089 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z3031 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u8 Z1192 8),Z3579,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u96 Z1539 96),Z4062,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R Z2619 u55 55)⟩,⟨⟨(R u78 Z654 78),(R u63 Z3127 63),(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R Z1283 u81 81),Z3722,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z1769 u33 33),Z4112,(R Z1769 u33 33),(R Z1769 u33 33)⟩,(R Z2724 u55 55)⟩,⟨⟨Z948,(R u63 Z3233 63),Z948,Z948⟩,⟨Z1375,Z3830,Z1375,Z1375⟩,⟨Z2076,Z4154,Z2076,Z2076⟩,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z1076,Z3341,Z1076,Z1076⟩,⟨Z1469,Z3886,Z1469,Z1469⟩,Z2329,Z2972⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3071,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u96 Z1223 96),Z3594,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u63 Z1566 63),(R u97 Z4082 97),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2652⟩,⟨⟨(R u79 Z761 79),(R u63 Z3137 63),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u82 Z1316 82),Z3774,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1917 34),Z4119,(R u34 Z1917 34),(R u34 Z1917 34)⟩,Z2768⟩,⟨⟨(R u18 Z974 18),(R u63 Z3243 63),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1394,Z3860,Z1394,Z1394⟩,⟨Z2195,Z4158,Z2195,Z2195⟩,(R Z2881 u55 55)⟩,⟨⟨(R u82 Z1115 82),Z3506,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4034,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u63 Z2394 63),Z2995⟩⟩,⟨⟨⟨(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),Z3094,(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106)⟩,⟨Z1239,Z3641,Z1239,Z1239⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u97 Z4096 97),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R Z2673 u50 50)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3199,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1328 82),Z3800,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z1983 u55 55),Z4123,(R Z1983 u55 55),(R Z1983 u55 55)⟩,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u82 Z1007 82),(R u63 Z3266 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u96 Z1421 96),Z3874,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2223,Z4163,Z2223,Z2223⟩,Z2912⟩,⟨⟨(R Z1153 u55 55),Z3540,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1500,Z4049,Z1500,Z1500⟩,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z3120 u123 123) u128 128),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨Z1262,Z3684,Z1262,Z1262⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z4103,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3225 u125 125) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1363,Z3817,Z1363,Z1363⟩,⟨(R u8 Z2021 8),Z4130,(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z1038,Z3333,Z1038,Z1038⟩,⟨(R u96 Z1433 96),Z3882,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2299,Z4167,Z2299,Z2299⟩,(R (R (R Z2960 u113 113) u123 123) u125 125)⟩,⟨⟨(R u119 Z1171 119),Z3572,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z4055,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,Z2594,(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u63 Z3035 63),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1210 96),Z3589,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z4063,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,(R Z2620 u55 55)⟩,⟨⟨(R u79 Z660 79),(R u63 Z3128 63),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3735,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u34 Z1802 34),Z4113,(R u34 Z1802 34),(R u34 Z1802 34)⟩,(R (R (R Z2751 u101 101) u113 113) u125 125)⟩,⟨⟨Z952,(R u63 Z3235 63),Z952,Z952⟩,⟨(R (R Z1389 u95 95) u123 123),Z3837,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2077,Z4155,Z2077,Z2077⟩,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u82 Z1103 82),Z3488,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1470,Z4018,Z1470,Z1470⟩,(R u112 Z2358 112),Z2977⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3086,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u96 Z1226 96),Z3596,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u63 Z1568 63),(R u97 Z4084 97),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2656⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u63 Z3138 63),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1319 82),Z3784,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1958,Z4120,Z1958,Z1958⟩,(R Z2779 u50 50)⟩,⟨⟨(R u18 Z983 18),(R u63 Z3246 63),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1398,Z3861,Z1398,Z1398⟩,⟨Z2196,Z4160,Z2196,Z2196⟩,(R Z2883 u55 55)⟩,⟨⟨Z1129,Z3536,Z1129,Z1129⟩,⟨(R (R Z1496 u95 95) u125 125),(R u97 Z4037 97),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u63 Z2396 63),Z2998⟩⟩,⟨⟨⟨Z512,Z3096,Z512,Z512⟩,⟨Z1248,Z3649,Z1248,Z1248⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u97 Z4098 97),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2678⟩,⟨⟨(R u82 Z906 82),Z3200,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3801,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1984 u55 55),Z4127,(R Z1984 u55 55),(R Z1984 u55 55)⟩,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u82 Z1009 82),(R u63 Z3269 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1424,Z3875,Z1424,Z1424⟩,⟨(R u12 Z2233 12),Z4164,(R u12 Z2233 12),(R u12 Z2233 12)⟩,Z2934⟩,⟨⟨(R Z1154 u55 55),Z3542,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1507,(R u97 Z4052 97),Z1507,Z1507⟩,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨⟨Z618,(R (R Z3122 u123 123) u128 128),Z618,Z618⟩,⟨Z1268,Z3686,Z1268,Z1268⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4104,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2707⟩,⟨⟨Z926,(R (R Z3226 u125 125) u128 128),Z926,Z926⟩,⟨Z1364,Z3826,Z1364,Z1364⟩,⟨(R u8 Z2027 8),Z4131,(R u8 Z2027 8),(R u8 Z2027 8)⟩,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z1039,Z3335,Z1039,Z1039⟩,⟨(R u96 Z1438 96),Z3883,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2300,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨(R u119 Z1174 119),Z3575,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u96 Z1530 96),Z4059,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2598,(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R u63 Z3036 63),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R u96 Z1213 96),Z3591,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1541 96),Z4064,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R (R (R Z2644 u99 99) u113 113) u123 123)⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R u63 Z3135 63),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3756,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1866,Z4114,Z1866,Z1866⟩,Z2755⟩,⟨⟨Z961,(R u63 Z3236 63),Z961,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),Z3840,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2170,Z4156,Z2170,Z2170⟩,Z2859⟩,⟨⟨(R u82 Z1113 82),Z3495,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1471,(R u97 Z4021 97),Z1471,Z1471⟩,(R u112 (R u78 Z2359 78) 112),Z2978⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3092,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1231 u72 72),Z3620,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u63 Z1571 63),(R u97 Z4092 97),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2664⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u63 Z3139 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1323 82),Z3787,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z1979 u55 55),Z4121,(R Z1979 u55 55),(R Z1979 u55 55)⟩,Z2788⟩,⟨⟨(R u82 Z997 82),(R u63 (R Z3247 u55 55) 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u12 Z1404 12),Z3866,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4161,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,(R Z2884 u55 55)⟩,⟨⟨Z1140,Z3538,Z1140,Z1140⟩,⟨(R (R Z1497 u95 95) u125 125),Z4044,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u63 Z2399 63),Z3004⟩⟩,⟨⟨⟨(R u12 Z522 12),Z3113,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1251,Z3680,Z1251,Z1251⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u97 Z4100 97),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,Z2682⟩,⟨⟨(R u82 Z907 82),Z3201,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z3803,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u119 Z1994 119),Z4128,(R u119 Z1994 119),(R u119 Z1994 119)⟩,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z1023,Z3317,Z1023,Z1023⟩,⟨(R u96 Z1425 96),Z3880,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2255 112),Z4165,(R u112 Z2255 112),(R u112 Z2255 112)⟩,Z2938⟩,⟨⟨(R Z1155 u55 55),Z3543,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u96 Z1527 96),Z4053,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2499,(R u63 Z3019 63)⟩⟩,⟨⟨⟨(R u79 (R u78 Z647 78) 79),(R u63 Z3125 63),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1274,Z3716,Z1274,Z1274⟩,⟨Z1763,Z4108,Z1763,Z1763⟩,(R Z2721 u55 55)⟩,⟨⟨Z935,(R (R Z3227 u125 125) u128 128),Z935,Z935⟩,⟨Z1366,Z3827,Z1366,Z1366⟩,⟨(R u8 Z2030 8),Z4132,(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z1064,Z3337,Z1064,Z1064⟩,⟨(R Z1444 u76 76),Z3884,(R Z1444 u76 76),(R Z1444 u76 76)⟩,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z2965⟩,⟨⟨Z1182,Z3577,Z1182,Z1182⟩,⟨(R u78 Z1536 78),Z4060,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2604,(R u63 Z3029 63)⟩⟩⟩,⟨⟨⟨⟨Z300,(R u63 Z3037 63),Z300,Z300⟩,⟨(R u96 Z1217 96),Z3593,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u97 Z4080 97),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2647⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R u63 Z3136 63),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u18 Z1293 18),Z3763,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u34 Z1906 34),Z4118,(R u34 Z1906 34),(R u34 Z1906 34)⟩,Z2767⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R u63 Z3242 63),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3858,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2193,Z4157,Z2193,Z2193⟩,(R Z2880 u55 55)⟩,⟨⟨(R u82 Z1114 82),Z3496,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1473,Z4032,Z1473,Z1473⟩,(R u112 (R u78 Z2371 78) 112),Z2992⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z3093,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z1235,Z3639,Z1235,Z1235⟩,⟨(R u96 Z1643 96),(R u97 Z4094 97),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2665⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u63 Z3140 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1325 82),Z3789,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z1982 u55 55),Z4122,(R Z1982 u55 55),(R Z1982 u55 55)⟩,(R (R Z2802 u102 102) u114 114)⟩,⟨⟨(R u82 Z1000 82),(R u63 Z3265 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u12 Z1414 12),Z3873,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4162,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,(R u119 Z2889 119)⟩,⟨⟨(R Z1151 u55 55),Z3539,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4048,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z3119 u123 123) u128 128),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1259 u17 17),Z3683,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u97 Z4102 97),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,Z2691⟩,⟨⟨(R u82 Z910 82),Z3222,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1341,Z3806,Z1341,Z1341⟩,⟨Z2011,Z4129,Z2011,Z2011⟩,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z1027,Z3328,Z1027,Z1027⟩,⟨(R u96 Z1427 96),Z3881,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2273 u76 76) u100 100) u106 106),Z4166,(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z2273 u76 76) u100 100) u106 106)⟩,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨(R u119 Z1162 119),Z3553,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R u96 Z1528 96),Z4054,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u63 Z3023 63)⟩⟩,⟨⟨⟨(R u79 (R u78 Z648 78) 79),(R u63 Z3126 63),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3719,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1765,Z4110,Z1765,Z1765⟩,(R Z2722 u55 55)⟩,⟨⟨(R Z941 u17 17),(R u63 Z3232 63),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1367,Z3828,Z1367,Z1367⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),Z4153,(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z3339,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1447,Z3885,Z1447,Z1447⟩,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z2966⟩,⟨⟨Z1189,Z3578,Z1189,Z1189⟩,⟨(R u96 (R u78 Z1538 78) 96),Z4061,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,(R Z2616 u55 55),(R u63 Z3030 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577738 ok2577738)
