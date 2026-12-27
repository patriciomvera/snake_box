import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479627 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607913) (lf 123709890978005) (lf 86871619387416)) (node (lf 10403111059) (lf 1548349) (lf 7181262891) (lf 16107462768)) (node (lf 120407194820755) (lf 15638077641) (lf 1121530463204868280) (lf 16643981390)) (node (lf 123705863938193) (lf 14564368595) (lf 3408215) (lf 123705863938193))) (node (node (lf 13355901063) (lf 12416622771) (lf 1585320401323098192) (lf 138548666662936)) (node (lf 17044108140551) (lf 1441187618913452080) (lf 925803) (lf 15704342574)) (node (lf 8117414155484147122316) (lf 7315496973) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 1482921) (lf 118211661586583) (lf 3211625) (lf 1482921))) (node (node (lf 10403029131) (lf 101167352135830) (lf 827491) (lf 10603577374)) (node (lf 118209782145171) (lf 811075) (lf 1666395641519816786) (lf 131953878499386)) (node (lf 35736342749213) (lf 647243) (lf 3359007) (lf 131956831289446)) (node (lf 15637815465) (lf 119311441764505) (lf 3187075) (lf 15637815465))) (node (node (lf 5301854225) (lf 136902151184565) (lf 127008761233574) (lf 1335342)) (node (lf 7969714099905612644488) (lf 1026937276964864194) (lf 139104933028021) (lf 15704342595)) (node (lf 53330676293657) (lf 132505178546321) (lf 3350935) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 9150593986187708924056) (lf 105562780467216) (lf 8707709976289488486540)))) (node (node (node (lf 1597575) (lf 1466419) (lf 139103322218709) (lf 105563317338136)) (node (lf 14161436819) (lf 68723570860061) (lf 1941613) (lf 12214255662)) (node (lf 8043618172539944263826) (lf 8560262142083443769480) (lf 2072763) (lf 14362124374)) (node (lf 123708011454617) (lf 16443449557) (lf 3440987) (lf 123708011454617))) (node (node (lf 84122371432583) (lf 12416622741) (lf 123709890961569) (lf 105563585773596)) (node (lf 30238650327059) (lf 106115557171361) (lf 876623) (lf 16912449582)) (node (lf 2214846491) (lf 14832771277) (lf 3227907) (lf 128657893703776)) (node (lf 30239724216359) (lf 118761685827734) (lf 3285391) (lf 30239724216359))) (node (node (lf 9887797121270329483274) (lf 66524279136309) (lf 1876195) (lf 10603839518)) (node (lf 118209782145159) (lf 1859779) (lf 16443662547) (lf 123158187999296)) (node (lf 53328528793625) (lf 62128917192783) (lf 3522847) (lf 133056611369066)) (node (lf 58827831894059) (lf 136903762043081) (lf 3416479) (lf 58827831894059))) (node (node (lf 97316510998665) (lf 136901614182553) (lf 132506789404873) (lf 639011)) (node (lf 1269787) (lf 127008023060679) (lf 9298276040562678857908) (lf 16241942642)) (node (lf 106113677910173) (lf 1080978823225868432) (lf 3522881) (lf 106113677910173)) (node (lf 3154468903) (lf 1558296054712582170) (lf 117657408552976) (lf 3154468903)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 139103053717661) (lf 119856968712216)) (node (lf 117108525703317) (lf 106115557187741) (lf 132507057873101) (lf 1597486)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 1925339) (lf 133055269191766)) (node (lf 1368227) (lf 9003002018649834406036) (lf 3375457) (lf 1368227))) (node (node (lf 900812294115631238) (lf 1499191) (lf 123709823778976) (lf 119857237147676)) (node (lf 118207768879251) (lf 106115490054304) (lf 647215) (lf 131953610063926)) (node (lf 87971601793174) (lf 14832738445) (lf 3449251) (lf 138553498501216)) (node (lf 1035920284480454790) (lf 53332287348761) (lf 3506547) (lf 1035920284480454790))) (node (node (lf 95118293049483) (lf 66524816023577) (lf 1892455) (lf 15369224222)) (node (lf 1253401) (lf 1679555) (lf 16309182643) (lf 1597518)) (node (lf 18143888220177) (lf 62128917192777) (lf 3408183) (lf 136355548954736)) (node (lf 7315234829) (lf 123709622493337) (lf 3383707) (lf 7315234829))) (node (node (lf 936845489248239752) (lf 1414163272303001642) (lf 136905372803273) (lf 14631067738)) (node (lf 50031738740763) (lf 1035937878814244998) (lf 1693419988130267192) (lf 14630469710)) (node (lf 123705863954585) (lf 63228026183699) (lf 3227973) (lf 123705863954585)) (node (lf 35737416622097) (lf 14698569883) (lf 15369109520) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 128653061865496)) (node (lf 954862087519248530) (lf 139101174472877) (lf 132507057627309) (lf 15033172014)) (node (lf 121506572181645) (lf 1679437) (lf 2072701) (lf 15369715802)) (node (lf 10773348927599370633250) (lf 1540279456911376406) (lf 3514795) (lf 10773348927599370633250))) (node (node (lf 2885787659) (lf 101717107957927) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 118207768879239) (lf 1597507) (lf 132506990543024) (lf 117660227125306)) (node (lf 10671571094) (lf 5436465227) (lf 3277077) (lf 16242221170)) (node (lf 11342766217) (lf 66526963769417) (lf 3408249) (lf 11342766217))) (node (node (lf 918828891648401546) (lf 106115288719513) (lf 127008828350631) (lf 133051511095326)) (node (lf 119307817394327) (lf 1876169) (lf 68727329415221) (lf 15033983072)) (node (lf 53328528777233) (lf 123709085556881) (lf 3391803) (lf 53328528777233)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 9663963152) (lf 15906250925))) (node (node (lf 1543675923) (lf 12685107379) (lf 9150666052578913616040) (lf 15436374118)) (node (lf 120407194837147) (lf 14564270279) (lf 136905574121688) (lf 15435874382)) (node (lf 88521223381137) (lf 8929206032956583854226) (lf 3162443) (lf 88521223381137)) (node (lf 106114751766673) (lf 68725987057755) (lf 133050571571216) (lf 106114751766673))))) (node (node (node (node (lf 1138823) (lf 132504104607889) (lf 123709890977997) (lf 10939990040)) (node (lf 12013723795) (lf 35738222026781) (lf 15906726115) (lf 16241680498)) (node (lf 102815008776331) (lf 14027399305) (lf 2072819) (lf 16912449614)) (node (lf 123708011454621) (lf 14832804051) (lf 3424599) (lf 123708011454621))) (node (node (lf 13356032135) (lf 12685058227) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 30238650343447) (lf 1441187618913452064) (lf 925799) (lf 16107044910)) (node (lf 8117414157133615890572) (lf 14027432139) (lf 139104664527037) (lf 138553095848026)) (node (lf 1482925) (lf 118761685926086) (lf 3342697) (lf 1482925))) (node (node (lf 13624254603) (lf 101167352037526) (lf 860261) (lf 102265185058846)) (node (lf 100615985488007) (lf 1630403) (lf 1666395641519816754) (lf 136351925076026)) (node (lf 53328528793629) (lf 1712209) (lf 3408159) (lf 133056342933606)) (node (lf 12416524425) (lf 123709622509769) (lf 3219847) (lf 12416524425))) (node (node (lf 5301985297) (lf 106115288604825) (lf 1908841) (lf 12483584058)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 136905641074869) (lf 15705071722)) (node (lf 53330676293649) (lf 132506252353681) (lf 3375425) (lf 53330676293649)) (node (lf 26941189349415) (lf 1794139) (lf 9664225296) (lf 26941189349415)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 123709890928797) (lf 13087473688)) (node (lf 10182981059645553156114) (lf 68723839311901) (lf 68727060930667) (lf 12482723886)) (node (lf 8043618172539944263818) (lf 50033081294923) (lf 1990891) (lf 15369683030)) (node (lf 123708011454609) (lf 14564368533) (lf 3490139) (lf 123708011454609))) (node (node (lf 110510650499207) (lf 16443187381) (lf 123709622460577) (lf 13087506460)) (node (lf 30238650327047) (lf 106115288670369) (lf 876591) (lf 12214452278)) (node (lf 2080595991) (lf 15906513101) (lf 3260675) (lf 131956428636256)) (node (lf 127005875314855) (lf 118211594469526) (lf 3359091) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 1908965) (lf 117658348077086)) (node (lf 6715326495144419672198) (lf 630857) (lf 16443662515) (lf 128655746220096)) (node (lf 35736342749201) (lf 53331750412305) (lf 3178789) (lf 136355146301546)) (node (lf 129204227498123) (lf 119311441666201) (lf 3441021) (lf 129204227498123))) (node (node (lf 114910844690577) (lf 7084382990303170461848) (lf 132506789404841) (lf 1335374)) (node (lf 32437673631771) (lf 118210990497927) (lf 2039929) (lf 16644595832)) (node (lf 123705863954589) (lf 1728595) (lf 3547567) (lf 123705863954589)) (node (lf 385067) (lf 1558295504352788506) (lf 119856431841296) (lf 385067)))) (node (node (node (lf 1597587) (lf 102816485367955) (lf 139103053652125) (lf 123155503644696)) (node (lf 117110136316053) (lf 106115557138589) (lf 132507057873069) (lf 639022)) (node (lf 85837127663781805736280084) (lf 129206375243915) (lf 1925307) (lf 136353804124246)) (node (lf 1400995) (lf 1761367) (lf 3408225) (lf 1400995))) (node (node (lf 900812294652502150) (lf 1396146674501828646) (lf 123709555343520) (lf 123155772080156)) (node (lf 87421443301511) (lf 106115489988768) (lf 7584194609) (lf 138550679928886)) (node (lf 87971601793174) (lf 15906480269) (lf 3514795) (lf 15436914790)) (node (lf 7046897705) (lf 66526426882073) (lf 3539315) (lf 7046897705))) (node (node (lf 95118293082253) (lf 106115288719541) (lf 128108608643271) (lf 126454441230366)) (node (lf 84628054144109948558278664) (lf 1745091) (lf 1099011914909499570) (lf 14362001475)) (node (lf 35736342732825) (lf 62128917192721) (lf 3424567) (lf 138554572243056)) (node (lf 11879686315) (lf 136904298930377) (lf 83572547584016) (lf 11879686315))) (node (node (lf 936845490254913676) (lf 1414163272303001626) (lf 136905372803241) (lf 15033720928)) (node (lf 87421711769747) (lf 5436416071) (lf 1693419988130136120) (lf 15033172046)) (node (lf 106113677910161) (lf 133605092925651) (lf 3293509) (lf 106113677910161)) (node (lf 62126769446959) (lf 990912328639266970) (lf 126453501706256) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 8929061900174174208146) (lf 9298154428528259072156) (lf 131951596797976)) (node (lf 1237015) (lf 139101174472861) (lf 9298240007368016167084) (lf 827438)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 1711436585663037532) (lf 126458467762266)) (node (lf 1384611) (lf 1540278906820018198) (lf 3539297) (lf 1384611))) (node (node (lf 352267) (lf 101717107859607) (lf 133606435250403) (lf 136349911810076)) (node (lf 118209782161559) (lf 581699) (lf 132506722107568) (lf 123157785346106)) (node (lf 1318945) (lf 5436465223) (lf 3522841) (lf 16644874360)) (node (lf 15637749927) (lf 66526963769369) (lf 3424633) (lf 15637749927))) (node (node (lf 5301739531) (lf 136902151184567) (lf 127558852821190) (lf 136350046027806)) (node (lf 101715094462601) (lf 1745101) (lf 136905641320661) (lf 1876163)) (node (lf 53330676293661) (lf 132505178579089) (lf 3440955) (lf 53330676293661)) (node (lf 12684992653) (lf 9150593986187843240088) (lf 10939924496) (lf 12684992653))) (node (node (lf 1812127763) (lf 12685107355) (lf 1925227) (lf 15704342563)) (node (lf 102814874558611) (lf 15638012103) (lf 136905574121656) (lf 15704342606)) (node (lf 106113677893785) (lf 1744981) (lf 3342667) (lf 106113677893785)) (node (lf 132504104607917) (lf 53332555816989) (lf 136349106503696) (lf 132504104607917))))) (node (node (node (node (lf 1204359) (lf 864788446778294416) (lf 123709890977949) (lf 10200924184)) (node (lf 14161207443) (lf 68723839311931) (lf 15772442827) (lf 16644333688)) (node (lf 120407194820747) (lf 15638143177) (lf 2072811) (lf 119861129461846)) (node (lf 106113677861009) (lf 14295916693) (lf 3359067) (lf 106113677861009))) (node (node (lf 1122313) (lf 16443154611) (lf 1585320401323032608) (lf 10940022812)) (node (lf 47830836387863) (lf 1441187618913386528) (lf 925775) (lf 16241279022)) (node (lf 1302559) (lf 14832738507) (lf 3162371) (lf 15369764960)) (node (lf 1876141) (lf 972895731106496662) (lf 3244397) (lf 1876141))) (node (node (lf 11476885643) (lf 100617260679318) (lf 893029) (lf 105563719991326)) (node (lf 118208171532423) (lf 1663171) (lf 1666395641519685682) (lf 13087801408)) (node (lf 18144022437905) (lf 53331750412365) (lf 3440927) (lf 138553901154406)) (node (lf 15637881001) (lf 136904298930391) (lf 3375485) (lf 15637881001))) (node (node (lf 5301985311) (lf 136902151184553) (lf 108807456308923179341512744) (lf 12886237248)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 9298276040563618513108) (lf 16107044931)) (node (lf 88521357631641) (lf 1080987069898653896) (lf 3408193) (lf 88521357631641)) (node (lf 3288719403) (lf 1558296054712647754) (lf 13087408144) (lf 3288719403)))) (node (node (node (lf 1335435) (lf 102816619602099) (lf 139103322218701) (lf 10201186328)) (node (lf 86321931657363) (lf 106115557187765) (lf 110016382146554406048989228) (lf 12885426222)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 1990875) (lf 128657222615126)) (node (lf 8264866511433774596240) (lf 16443482325) (lf 3539291) (lf 8264866511433774596240))) (node (node (lf 110511187370119) (lf 16443220149) (lf 123709823844560) (lf 10469621788)) (node (lf 47832447049751) (lf 869298094524989600) (lf 843855) (lf 119858981978166)) (node (lf 1288047087694594070) (lf 14027432077) (lf 3326211) (lf 133055940280416)) (node (lf 127005875298439) (lf 1777753) (lf 3391859) (lf 127005875298439))) (node (node (lf 95117487743115) (lf 66524279136297) (lf 1941733) (lf 119857371365406)) (node (lf 7895918115861830975622) (lf 11953940565911115726914) (lf 16309313747) (lf 131954281152576)) (node (lf 53328528793617) (lf 62127843434513) (lf 3326245) (lf 138554169589866)) (node (lf 837764100167843978) (lf 136903762043033) (lf 3506557) (lf 837764100167843978))) (node (node (lf 792721505079361672) (lf 9150418326558640242840) (lf 136904835915977) (lf 14362001443)) (node (lf 50029859676187) (lf 127008023044231) (lf 66528305946681) (lf 16913031292)) (node (lf 88521357598865) (lf 63228026200147) (lf 3178821) (lf 88521357598865)) (node (lf 385063) (lf 14832853203) (lf 123154966773776) (lf 385063)))) (node (node (node (lf 873787397950750854) (lf 133603213631667) (lf 9298167940976811344076) (lf 15369175064)) (node (lf 810733705035423890) (lf 139101174472885) (lf 139104396091597) (lf 14362001454)) (node (lf 85837127663781805736280076) (lf 981896882577490058) (lf 1794235) (lf 138552827412566)) (node (lf 1466531) (lf 1540279456911474758) (lf 3440993) (lf 1466531))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 1013430876934635680) (lf 15369207836)) (node (lf 100615985504407) (lf 106115221553312) (lf 132506990739664) (lf 13087752250)) (node (lf 10738720922) (lf 8707854109071898132620) (lf 3547567) (lf 15705350250)) (node (lf 11879653543) (lf 66526963769429) (lf 3252619) (lf 11879653543))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 128108608643239) (lf 128653464518686)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 2007157) (lf 14362894422)) (node (lf 53328528777241) (lf 101553901283135817486237712) (lf 3522871) (lf 136355683172466)) (node (lf 12685025453) (lf 123709622395033) (lf 85771570872336) (lf 12685025453))) (node (node (lf 936845490254913672) (lf 1414163272302936090) (lf 8855486620552901755048) (lf 1876131)) (node (lf 87421711769739) (lf 5973352521) (lf 1693419987324829752) (lf 827470)) (node (lf 123705863954577) (lf 118211795902611) (lf 3342661) (lf 123705863954577)) (node (lf 62125695688721) (lf 1810525) (lf 128652524994576) (lf 62125695688721)))) (node (node (node (lf 13355786375) (lf 8929061901273685835922) (lf 1843297) (lf 133051108442136)) (node (lf 17044108140563) (lf 139100905906333) (lf 9298226494919463764140) (lf 1876014)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 1711436585663037500) (lf 128657491050586)) (node (lf 1482915) (lf 119311441748119) (lf 3162467) (lf 1482915))) (node (node (lf 614411) (lf 100617327796375) (lf 8929260084949279064226) (lf 138548935098396)) (node (lf 100615985488019) (lf 614467) (lf 1990771) (lf 15369453626)) (node (lf 18144022470681) (lf 663631) (lf 3490077) (lf 16913309820)) (node (lf 12416589993) (lf 123709622509781) (lf 3449251) (lf 12416589993))) (node (node (lf 5301739527) (lf 136901614297257) (lf 127558852821158) (lf 138549069316126)) (node (lf 101715094446217) (lf 1876173) (lf 136905641320629) (lf 15435874371)) (node (lf 35736342700049) (lf 132506252353737) (lf 3506491) (lf 35736342700049)) (node (lf 15906349229) (lf 9150562459341049888920) (lf 9664053264) (lf 15906349229))) (node (node (lf 10403094675) (lf 12550824091) (lf 7315742763) (lf 15704809578)) (node (lf 102814874558603) (lf 13490512009) (lf 136905573990584) (lf 16107044942)) (node (lf 123705863938201) (lf 6241820755) (lf 3244369) (lf 123705863938201)) (node (lf 132503030833297) (lf 68725718605853) (lf 138548129792016) (lf 132503030833297))))) (node (node (node (node (lf 1335431) (lf 1080961228892078224) (lf 121510733389981) (lf 102264782405656)) (node (lf 12013756563) (lf 68723570860077) (lf 1062978719843958954) (lf 16912769148)) (node (lf 120409073901723) (lf 14564270217) (lf 2072795) (lf 123159664394326)) (node (lf 123705863905425) (lf 14832836821) (lf 3391835) (lf 123705863905425))) (node (node (lf 40133852274697) (lf 12685090997) (lf 1585320401054597152) (lf 10469359644)) (node (lf 47832447000599) (lf 1441187618644951072) (lf 925743) (lf 16643981358)) (node (lf 18144022454295) (lf 13758980237) (lf 3187075) (lf 126458870415456)) (node (lf 1026919682631073954) (lf 118761685926038) (lf 3342701) (lf 1026919682631073954))) (node (node (lf 13624369291) (lf 1515577) (lf 958565) (lf 13087522846)) (node (lf 118209782210711) (lf 1728707) (lf 16443662563) (lf 12885540928)) (node (lf 35736342749209) (lf 53331750412361) (lf 3490079) (lf 131957099724906)) (node (lf 1400875) (lf 123709622509721) (lf 3391869) (lf 1400875))) (node (node (lf 1187857) (lf 136902151184537) (lf 136905372803303) (lf 1597603)) (node (lf 7969822190145161576584) (lf 98531217785703672605851654) (lf 9298262528114529304756) (lf 16107724912)) (node (lf 88521357631633) (lf 1008921229187940496) (lf 3440961) (lf 88521357631633)) (node (lf 401455) (lf 1558296054712647706) (lf 9664315408) (lf 401455)))) (node (node (node (lf 1597579) (lf 100617462112403) (lf 123709890863261) (lf 117657945423896)) (node (lf 99516339658901) (lf 106115557187757) (lf 139104396091627) (lf 548910)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 1990843) (lf 131955757547606)) (node (lf 811043) (lf 14832803989) (lf 3318163) (lf 811043))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 123709823844512) (lf 117658213859356)) (node (lf 87421443301523) (lf 106115490054320) (lf 843823) (lf 123157516910646)) (node (lf 87971601793174) (lf 15906611405) (lf 3350935) (lf 136354475212896)) (node (lf 819747502366670982) (lf 66526963769431) (lf 3424627) (lf 819747502366670982))) (node (node (lf 112709673787531) (lf 66524279136281) (lf 2007269) (lf 123155906297886)) (node (lf 7896026205551422750854) (lf 1646787) (lf 16309313715) (lf 639043)) (node (lf 53330676293663) (lf 62128917192781) (lf 3359031) (lf 133057014022256)) (node (lf 7315365933) (lf 136904298930389) (lf 3539325) (lf 7315365933))) (node (node (lf 936836693155217544) (lf 9150449853405299277976) (lf 136904835915945) (lf 14362632278)) (node (lf 50031738724379) (lf 963880284776317062) (lf 1693419988130267224) (lf 14362001486)) (node (lf 106113677910169) (lf 63228026216531) (lf 3195205) (lf 106113677910169)) (node (lf 1450033) (lf 14698569931) (lf 9664503824) (lf 1450033)))) (node (node (node (lf 188423) (lf 133602945163411) (lf 9298167940976811344028) (lf 126454038577176)) (node (lf 954862087250813074) (lf 106115557073053) (lf 139104396091565) (lf 14630469678)) (node (lf 103914386137229) (lf 1053954476615417994) (lf 1135040162709586106) (lf 123159932829786)) (node (lf 1859747) (lf 1540279456911474710) (lf 3490145) (lf 1859747))) (node (node (lf 106507) (lf 1396146124410372118) (lf 1859683) (lf 128653330300956)) (node (lf 118208171548823) (lf 869298094524989600) (lf 132506990739632) (lf 12482887738)) (node (lf 10738720918) (lf 5436465227) (lf 3244301) (lf 16108003440)) (node (lf 12416524455) (lf 53332287332377) (lf 3375481) (lf 12416524455))) (node (node (lf 112711552966797) (lf 106115288719529) (lf 128108608413863) (lf 131951999451166)) (node (lf 101715094462613) (lf 1745097) (lf 68727597867123) (lf 14631329882)) (node (lf 35736342732817) (lf 132506252353741) (lf 3359035) (lf 138555109113976)) (node (lf 11879686285) (lf 136904298930329) (lf 86871082516496) (lf 11879686285))) (node (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 9150634525732254580904) (lf 15435874339)) (node (lf 102815008792731) (lf 14027399367) (lf 136905641238745) (lf 1876046)) (node (lf 123708011454623) (lf 133605092909203) (lf 3342663) (lf 123708011454623)) (node (lf 62126769446929) (lf 53332555817037) (lf 131951059927056) (lf 62126769446929)))) (node (node (node (lf 11208417415) (lf 4094107701) (lf 53332555800609) (lf 136349643374616)) (node (lf 47830433718291) (lf 9298010295745849426076) (lf 9298240007367613317292) (lf 15435874350)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 1711436585662906428) (lf 131956025983066)) (node (lf 1417385) (lf 119311441649815) (lf 3309923) (lf 1417385))) (node (node (lf 5033385995) (lf 101167352135846) (lf 8929278099347788546210) (lf 10940039198)) (node (lf 118208171532435) (lf 680003) (lf 64329148424243) (lf 128655343566906)) (node (lf 18144022470673) (lf 5302214727) (lf 3522845) (lf 128658296356966)) (node (lf 11879653513) (lf 136903762043093) (lf 3539321) (lf 11879653513))) (node (node (lf 3154370577) (lf 106115288703129) (lf 127558852591782) (lf 376867)) (node (lf 6789122479188201341064) (lf 1876181) (lf 139104933028053) (lf 15436636262)) (node (lf 53328528744465) (lf 123709085524113) (lf 3522875) (lf 53328528744465)) (node (lf 15906218125) (lf 9150593986187843141784) (lf 102264245534736) (lf 15906218125))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 59930565173323) (lf 16107044899)) (node (lf 102815008776339) (lf 14564335817) (lf 136904768684216) (lf 16241279054)) (node (lf 106113677893777) (lf 7852433429) (lf 3359063) (lf 106113677893777)) (node (lf 106114751733905) (lf 68725987057693) (lf 85772107743256) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d60fa81f70d19 0x7d42ee81f30bc1 0x7d625286f883e7 0x1d020fbc2ff05c1) (w 0x12bc35141f583ea 0x17ca0fac1f50946 0x17442a044a380be 0x17ce2e885628a83)) (q (w 0x1d4439583bb0c35 0x1d66078812c8e83 0x16ea2b4c5350ad1 0x1d762b3875b8b7a) (w 0x16523afc3cb05c1 0x1d8e2dd87618b7a 0x16da3b2c5410b21 0x17442ab47678ba2))) (q (q (w 0x194e25186528aaf 0x11e23b3c7670a9d 0x14d42a447698376 0x1c7c1fd86388a93) (w 0x1db605687588ed7 0x17b23b7c0b90751 0x4da3b8c14f0296 0x31c09c477382ea)) (q (w 0x1dde12582328eeb 0x1de617d845708ed 0x12da3bdc2850541 0xca3bec4bb0656) (w 0xbfc1d4401b8036 0x155c2b1477f85ee 0x1e0e0bb81368f03 0x13fa3c2c48f0969)))) (q (q (q (w 0x97c0d34787879a 0x171c2e485928f13 0x4da3c6c4250f17 0x2dc099478f816e) (w 0x523c8c6410d2a 0x165a3c9c6d50cde 0xf5c28047958b32 0x112c227873b04ce)) (q (w 0x1e5e10082b48a03 0x154a3ccc35d0865 0x1d9421245538a62 0x171c2e485648f37) (w 0x16123cfc2a50f3b 0x1e862c885858ba2 0x15623d1c5330ab9 0x1e962a185598b92))) (q (q (w 0x523d1c7a30b15 0x1712338c6d70ce2 0x1bb400a46d78b0a 0x199400a46ed8d0e) (w 0x1b6400a46658d8a 0x198c00a46738ce6 0x102417046638d6a 0x98c3c4440d881a)) (q (w 0x1d7e1e0875e8db3 0x426085800b0211 0x42e17086750029 0x13ca2a7c5d10a9d) (w 0x16f42c146758eba 0x15fa3d3c5450f13 0x1eae2db87a98ba2 0x16423d6c5530a89))))) (q (q (q (q (w 0x17242e347af8f52 0x14ce29985468b8f 0x4d22a3c5f30afd 0x19bc0d3457f8206) (w 0x15b416645f38e16 0x1cf434381a68cdf 0x195c25286488d0f 0x664297854c8e17)) (q (w 0x6440ca82448a5f 0xb0c16383aa8a9b 0x1ece06381368f63 0x161a3dac1010265) (w 0x119c35147b78b92 0x7040d347b98d3e 0x75427e84ff045a 0x1ef60fd82b28f77))) (q (q (w 0x65411f47bf8532 0xf5c28087bb0322 0x62415882b509d6 0xa2c35443d784b2) (w 0x12c436345018c4e 0x11823e0c68d0f77 0x523e1c2c30592 0x523e2c6610d22)) (q (w 0x522a6c7b10a9a 0x1c5a335c6d10cd6 0xe9a3e3c63301da 0x6c23e4c3c106ea) (w 0xc0423b41b18322 0x13ea3e5c4b9096e 0x12ea3e6c44b089e 0x1a8a3e7c2ff060a)))) (q (q (q (w 0x1a823e8c7470956 0x12863e884a70942 0x1f4634a83af0d4d 0x1a643e9c4ab0e51) (w 0x1cc41fe87168fab 0x72413a47d78c66 0x16f42d747d98512 0x17442d5455b8ab6)) (q (w 0x8160de82048b57 0x16be28f879d0545 0x4ca2dec79d0a3d 0x71418445d181e6) (w 0x1f6e113829e8613 0x16ec28f85310b95 0x31405f80148a63 0x1276226849c8b77))) (q (q (w 0x4d23eec5c70b71 0x17042924107820e 0x1f861dd84f28fbf 0x16b23f1c4d70cb5) (w 0x1f8c32e45ad8b92 0x149c29280008fc7 0x149e3c082748a4b 0x157a3c0c29f055d)) (q (w 0x135c28f45358a6a 0x1f8612787e08abf 0x10f60cb84490879 0xd9a3f2c5570b89) (w 0x1f9e25b84b90602 0x4da3f4c76309e9 0x11409a45bb8b76 0x1fb602f85ec8fd7)))))) (q (q (q (q (q (w 0x82c13947ef8c9e 0x1fce23484b48fe3 0x4ca2bcc5c10af1 0x135c38147f582ee) (w 0x122e24585208fef 0xeaa3fcc40305c1 0x11da3fdc01f0046 0x1ff625a84b90382)) (q (w 0x1ffe1de83c305c1 0x139a1e9c3d305c1 0x200627c84ff0456 0x13ca3fcc4010ff1) (w 0x6dc0d848038766 0x52402c2450482 0xaca301c60b0c06 0x1ba403c2b5044e))) (q (q (w 0x202603981ff0066 0xb3400087df0ad9 0x66e0cd80148fbf 0x2002405c35d05c1) (w 0x4d2406c4f9089e 0xca4217480f820a 0x2043c148118866 0x7541584081826a)) (q (w 0xbfc2174813856a 0x5d409a48158862 0x105c16d8418902f 0x10663af876e882f) (w 0x4b23b7c7650845 0x17242a14819814a 0x62c1ac84308b93 0xc2c18787de9037)))) (q (q (q (w 0xc0417b845e861f 0x20643d2827488bf 0xa2c151481d81d6 0x19d633a82a2903f) (w 0x10b4217818106d1 0x12da1b4c2db05ae 0xbf401948218402 0x208e0e1801d803a)) (q (w 0xac2412c4670975 0x17242c3482782f6 0x3c41f487590b0f 0xf541e882e08b93) (w 0x7bc23184ba87ab 0x94415384f51053 0xf4e1e783d29057 0xde2405c3571015))) (q (q (w 0x109a416c5110a16 0x3ac09647658eca 0x174c09f85fe905f 0x20ce1fc83e89063) (w 0x1e861f387a10845 0x15ea41ac1c30061 0x4188852d0ac2 0x20de0b681368af7)) (q (w 0x4ba41cc4a50d45 0x1842ee412f82da 0x20ee256869e82db 0x4b43d6c7ad0469) (w 0x20fe2568692907b 0x160e2c187610845 0x1a7a3b0c7650259 0x11ac22e4765907e))))) (q (q (q (q (w 0x24c072483f8356 0x3962ba82cc8127 0x1b22bac02901bd 0x1e74290484181b6) (w 0x211603086409087 0x1b6415a48478bba 0x15562b585548db3 0xe9a424c2890c4d)) (q (w 0x13c2425c3a30042 0xa2413944f1848e 0x213e12382b4909b 0x1482428c1c50569) (w 0x165e2cb85990b9a 0xe8a429c201055d 0x13fa42ac84b05e2 0x7c0d8425d84ba))) (q (q (w 0x4b242bc23f0482 0x17042b64859815a 0x1b622b6c2cd0b3a 0x1a342ee86050406) (w 0x4ec0a7814d0292 0xe5a36cc69d0cc2 0x6dc27f485b8f12 0xb3242ec46f08ba)) (q (w 0x129434945718ae2 0x8c177485f8d46 0x118c177c45b08ba 0x116c3b4846090c3) (w 0x218e23384f88ed3 0x11d2432c5010d19 0x21a627f88678376 0xfa2435c16b108d)))) (q (q (q (w 0x15cc166486d81e2 0x21be0bb88108ae7 0x16ea1e2c3c510a9 0x1e44320862701ea) (w 0x198409d814f02b6 0x17722ddc3930d22 0x53c0a6868d0406 0x162e2cc858a8cc3)) (q (w 0x5b242ac0b5026d 0xe1c219487186c6 0x1f9428f48738862 0x21de23384b490eb) (w 0x10f243cc25b09f9 0x6e400d443d8592 0x6e60ca821a8037 0x13920d7c191035d))) (q (q (w 0x113c273421b889e 0x10fe0cb843e89cb 0x7321bcc2c706f1 0xb1418a41cd8326) (w 0x8760ca821c862b 0xbc2273c44b0ef1 0x65410c42f18586 0x13a622784e88433)) (q (w 0x11d2162c2c5062d 0x112c23c43178896 0x11e6226849e88eb 0x11da24dc44d0935) (w 0xb1c41644778896 0x11962218464893f 0x1232188c2bd0621 0xaec1734445888a))))))) (q (q (q (q (q (q (w 0x63e0c7843885cf 0xda221cc0b10f91 0xaf42bd43698816 0xc3e15e830e891b) (w 0x2296c52d0001 0x14ac00045298a52 0x6662a581988003 0x14f2166c56f0599)) (q (w 0x15ac29d452b8b32 0x14f62b5853e8a77 0xb3229fc5c10b39 0x16d429442cd8b86) (w 0x152e2da85708a53 0x15ca000c5a90001 0x1584296456b8b1e 0x6460c880148a5b))) (q (q (w 0x520cec19d0029 0x64c00a4197832e 0x6560ca80148327 0x522b0c63f0029) (w 0x1a0c00a456f8cf2 0x15ce34080148ae3 0x522bdc6250029 0x19f400a458f8d0a)) (q (w 0x562ed80148b33 0x69a003c007034d 0x440d3400d801a 0x69e33381a68023) (w 0x63e22082c1031d 0x139a160c449087d 0xb240cb443f8376 0x69e36d81a6832f)))) (q (q (q (w 0x15ba220c6470ac1 0x1ba42b844e78dbe 0x15be37385728ac3 0x163a2b8c62b0af5) (w 0x1b8c2cc45738dd6 0x562f280148af7 0x12ea2c7c13d1039 0x12740ec819f08ee)) (q (w 0x96c34444778ffa 0x3bc42645998d1a 0x3400381948b3b 0x190407888188b53) (w 0x4ec0be816b0c0a 0x1706128881e8b6b 0x147a2e1c32f0971 0x176e1fa840f1092))) (q (q (w 0x179640d8177108d 0x21bc312c18b108d 0x13cc3d583968c7f 0x19e625486a08ccf) (w 0x12d425d81d90939 0x1a8425486928cfb 0x218a341c50b0d03 0x3d409a468589b6)) (q (w 0x1b7e14b82b28db7 0x2182371c8430549 0x2d43c14437886e 0xd640c084308dd3) (w 0x31409b46eb881e 0xa9c3ae84f48ef3 0x12e425a81ef08c6 0x4400387c48f07))))) (q (q (q (q (w 0x97c0fd87ab801a 0x1a7415882b304c6 0x2076002810c8f93 0x181431380ed1031) (w 0x20b609d81890306 0x1b8a421c16b1089 0x12d425d848903de 0xecc42d46e388ce)) (q (w 0xbb41d548458a8a 0x1a161e78684908f 0xf9c1f48371061d 0x1b5e36b83e69093) (w 0x1d92053c0a70ccd 0x9943d5466790c6 0x147a3b2c69d04c2 0x1b5e14480ef0dae))) (q (q (w 0x146a426c5130941 0x171c1f284c108fe 0x16141a083e888ff 0xa24077851f0b8a) (w 0x19e242dc4d70d16 0xfd4349885b0a26 0x100434b840b0c4e 0x1aa434186a50d4e)) (q (w 0x1a4434e82e10812 0x82c150859890b7 0x1714290859d0966 0x16342c285690a6a) (w 0x1a2c14480ef07ce 0x1a8c426836f048e 0x199c31386a907ea 0x1a5c20584090d2a)))) (q (q (q (w 0x13f434186a50802 0xb841c3838d10b6 0xf9a150c6910d3a 0x100628f859d097e) (w 0xa8442f88630789 0xe1c1c6885b0706 0xa86348869d05c2 0x2941cb8547054d)) (q (w 0x181432083b304a2 0x5f40b581f30d1a 0xa9e09d81810306 0xff4145879f0a3d) (w 0x170430243c589ae 0x7cc2e781870ad2 0xff414583c50a3e 0x61e09d84d70d1a))) (q (q (w 0xdbc41680a51089 0x62430281770c82 0xe5c04d813683e7 0x29e12780a68813) (w 0xff4145853109e5 0x10dc277428b89ae 0x5dc31244378982 0x190405283968967)) (q (w 0x168423244bf8f52 0x207c1fe85bc8a63 0x19040b586270a02 0x4ec28c84d700c2) (w 0x30c09b450184a2 0x1d6c2b1882a8a8f 0x1e3a2ccc5450a82 0x61c31345a182e2)))))) (q (q (q (q (q (w 0x170628286788b7b 0x60443546258d52 0x1e7e28284a08ccf 0x189c0f981870d52) (w 0x61e351836f054e 0x1a4c15084b3085d 0x1a8c1b485bc854f 0x1a4c28286a910e2)) (q (w 0x16f634986790c82 0x18142ee85010c49 0x1a342de817102ea 0x10b42178693054e) (w 0x1a7417082a10d4e 0xa9e34186a50d22 0x1a0218ec31d0919 0xa9c280c6970a22))) (q (q (w 0x16f61fe86d6854f 0x10262c487890811 0x10dc28284d70d51 0x12b4254869f0d42) (w 0x16043d485ad0b6e 0xfaa21bc6930d22 0xc3c09980e90812 0x26c052809f0c82)) (q (w 0xe541cb82e505c6 0x1a541b7865f0d36 0x1a9c1bd84370d26 0xdbc1e88605075a) (w 0xb8415383bd0d2a 0x1a0c35286910d3a 0xac40ea8206813f 0x27c28042e3856a)))) (q (q (q (w 0x16dc0b584be813f 0x135c14584f30c4e 0xfaa145c25106de 0x155c2c282750902) (w 0xa0c07782a30ac6 0x61c2cc85b50c4e 0x141428486a10d16 0x1a34128828b0d52)) (q (w 0x61e09d836f03e6 0x11f42a185c70a39 0x294075858f025a 0x5dc31386410512) (w 0x19d20f9c13b0306 0x7cc3468251050a 0x1a8434586a909ae 0x1a5c28885150a0e))) (q (q (w 0x27c09d842b030e 0xef41e886950c0a 0x1a7417082a7075a 0x1a0c35286a70d22) (w 0x7ec14782b2813f 0x7ce24984b6830f 0x189a145c7650556 0x171c28f83fd1086)) (q (w 0x1a3414282a30aca 0x135427f82470516 0x20ec09d886308ce 0x10bc34985130d16) (w 0x10b442f83630bba 0x1a7417083cf0542 0x1a4c33c809f0d22 0x100204fc6930c4a))))) (q (q (q (q (w 0x19e2145c3fd01de 0x27c28042a18a22 0x20e2153c811013f 0x18fc34642e586ae) (w 0x12e431381ef078a 0xd5c216832f081e 0x189409d84a50d46 0x1a5c349809f054e)) (q (w 0xa9e34186a50d4e 0x48c08f807d012d 0x13bc23184b4861f 0x10c21bdc5890eb6) (w 0x1f742ed42e585ca 0x144c231868b09de 0x12a435186a1096a 0x135c1978329094a))) (q (q (w 0x1a9c349809f05ca 0x18941d686830d4a 0x1eaa172c2a70d26 0xcec21044018d3a) (w 0x1edc3c48593072a 0x1ebc1ca433b8b12 0xf9419b833f0842 0xe9a19dc36f0676)) (q (w 0x104c1704409816e 0x4a432044118822 0x7f420041298812 0x10de312869283fb) (w 0xea41d1808506f1 0xadc23184f0810b 0x53c330868d096e 0x16ec3e4868c856f)))) (q (q (q (w 0x1112240c51f0502 0x111628d851f039e 0x116a25fc0171091 0x1aa2278c2e908d2) (w 0x1b6432045018a0a 0x1596260836b0812 0x20cc1f2836b0251 0x63c2cf856b0616)) (q (w 0x162c347869b0aca 0x146c2e285ab0253 0x159635084890926 0xadc34682970c4d) (w 0x63a15bc14f0286 0xf94260830b0ada 0xadc320840906d6 0x172c2d5875b0252))) (q (q (w 0x162c347869b0b8a 0x135c24084d70aca 0x4a42e684808253 0xdac1f3412989ae) (w 0x19043c8840901d2 0x3c425f8758856f 0xc2c289868a8617 0xade32f869b056e)) (q (w 0xada185c3411065 0x166c2c885490b0a 0x12a43508129084a 0x5bc4324129895a) (w 0x5e40b642b782ca 0x190418580ed0c4e 0x16142e3851f056e 0x4ec21285910b26)))))))) (q (q (q (q (q (q (q (w 0x146426b833d0252 0xeb425286a30c4a 0x1f441da83af0772 0x3b635383bb0c0a) (w 0x14c2094c2030565 0x13cc1b681b3059a 0x16143ad83e509de 0xf920b6c5c50b96)) (q (w 0x16941bd854b06da 0x5b428d84450912 0xd0c19b8347068a 0x5b626b84a9095a) (w 0x169c23282cb0889 0x6cc10f852f0b46 0x147c27784f3039e 0x16542e3875b0a36))) (q (q (w 0x135c0b684210b26 0x197c347869b086e 0x12b425286a30d4e 0x1892076c0ed0952) (w 0x12da076c0ed07f2 0x1a820b6c4b90602 0x3b435284a90a16 0x6ce0bf82b281db)) (q (w 0x3b40e7c2a10d2d 0x87e149800c81db 0x5fc15bc2030569 0xc2e0648846859b) (w 0xcde28f878b0845 0xbee23082fb08b9 0x4b2176c2ed0751 0x21c120433d8f36)))) (q (q (q (w 0xd1e4058430868b 0x10cc24182f908b5 0x1a8c234880b096a 0xb5c25684a50d3e) (w 0x16f4313866705ca 0xa8434b851706de 0x1a7434886a509ae 0x1aa407686990d4e)) (q (w 0x144c341868b0d2a 0xef4217437b8cf2 0xd5c04f43b5868e 0x1e0a1aec42d06ba) (w 0x12a412886a10922 0x10ac3ff83c70c0a 0xed41ae813b075a 0x1a641bd869d0d22))) (q (q (w 0x2121dec6a701da 0x20e2204c2d705ee 0x1e621dec68d077a 0x212172c2e50786) (w 0x20ec215c2d705d2 0xdec1728429054e 0xef441c80ed0d32 0x19f2150c6830542)) (q (w 0xd721dec2d508d2 0xa9e04f82a70806 0x1a7434885e50769 0x1a641bd82a1013e) (w 0x10a4172435d81da 0x27c153835d0806 0xa9e076869906f6 0xa9c1e184b30f31))))) (q (q (q (q (w 0x3b434c82a106f6 0x8fa076c5c11072 0x135427d4215842a 0x171c151851f048e) (w 0x10942cd85930ad2 0xa8623386e30686 0x1092153c25b055d 0xb961ff82890b2e)) (q (w 0x6ba1aec0f90269 0xdee22e845b0046 0x91412182210371 0x10a606181ad0443) (w 0x12d40de81fd06cd 0x11c417041fd896e 0xf241df82e0885b 0x11602281cc886f))) (q (q (w 0xbba232c0c905d9 0xad2240c45b05f2 0xe3440044b384ce 0x13062338863097f) (w 0x7de1c3832903ed 0x11c616b84711001 0xa8a28cc4910969 0x115c12142a3850a)) (q (w 0x14c614282a48a5f 0x956270825509f5 0x159616b83011001 0x7f413484930801) (w 0x11c440084ff09c6 0x1a7c351846710c6 0x9a634e84ad094a 0x1a8c16d84671001)))) (q (q (q (w 0x12b425282690d3e 0xec430280ed0d3a 0x73c35483f90676 0x1392134c6990d4a) (w 0x2174200456b845a 0xb6c0fe84830926 0x218c40084ff09c6 0x10ac41c869d08ce)) (q (w 0xf8c07682690d2a 0x7f6282883b039e 0xb6c40084671075 0x7f434e8471013e) (w 0xb6c04f426981da 0x9a441c409f85ae 0x12b425287b884d3 0x202c3c243e381da))) (q (q (w 0x27c13483e31072 0x19e4348869d03fa 0x3bc04580d283fb 0x4e434584d90136) (w 0x14e42898445004e 0x432085a701ca 0x17402d80610a5a 0x129432f868f0d36)) (q (w 0x1a4434e84370632 0xf34302815f0d42 0xfe41d6833b0d2a 0x7f407686a5039e) (w 0xf941b6837101d2 0x166c29d86a51066 0x164c2e385910b0a 0xeb40e783f90842)))))) (q (q (q (q (q (w 0xd6c2ee834103fa 0x1a8424884b50686 0x129435184670952 0x1a54348869d086e) (w 0x73c1fc83ad0676 0x60fe80ed0d4a 0x1ba013c52f0755 0x4280405b8276)) (q (w 0x641d86990cf2 0x20e402ec80b0a31 0x1a4434e83d3013e 0xf8c0fe80ed0002) (w 0xe7412040018cf2 0x27e14282a08117 0x2069c2ff0779 0x1b2000c6790a16))) (q (q (w 0xa3c15740e580a6 0x73e09583e681db 0xb9a0fec2890515 0x14b424685770596) (w 0xf9c00c803f00f6 0x661cb839507ca 0xfe33785790621 0x1ee23984670361)) (q (w 0x108a00cc36f0031 0x96c15842698ec6 0xddc06083a68517 0x11e0238134851f) (w 0x208210cc2230431 0x161400c42a188d6 0x6621185910f52 0xde2165c5110941)))) (q (q (q (w 0xdbc1cb42e7877e 0xc6605e81328623 0x1a4a1a0c7a304e9 0xcbc25a40018002) (w 0x119c22d437185c2 0xe7613284fe872b 0x13f4158838d0ad5 0xf8e2438516877b)) (q (w 0x13ec1f2c38909c9 0xffc0ac8336888b 0x12361938058866f 0x1aaa254c0ef07cd) (w 0xa2429044ad8962 0xa14293853089b3 0x103c20582e08a03 0x1aac25886888a33))) (q (q (w 0xfe419d86aa8a4f 0x14b61fc80188677 0x14be35884a50d55 0xf4a23ec47d0a39) (w 0xf7a02ec3cf00ba 0xad21edc3db05ae 0xac21efc1ff04c6 0x1b7a29cc29304be)) (q (w 0xa4c158456b83f2 0x47c03e81228adb 0x15de0b982b480fb 0x188a2bcc0ef0fb1) (w 0x1f94245458982b2 0x13e2245c2890fb2 0x31433944bf897e 0x165e05f87b48b1f))))) (q (q (q (q (w 0xeac1d382f905e1 0x11840dd81ae85e3 0x3d409841af88b6 0x166605f81328263) (w 0x167e30780bf0c05 0x1cea2d1c20b0989 0x82c11945a58f9a 0x16d60fd80ec8b4f)) (q (w 0x1222ddc0630bd9 0xe9a024c5290a6e 0x119c22e452987c2 0x67c0da87808a6f) (w 0x8fc06181b10342 0x1942eb45c18482 0x179a2edc0630b9b 0x176e2ed864900be))) (q (q (w 0x17822eec0650c9d 0x17963648645029a 0x1adc32480eb0c59 0x1cac25286f28c0b) (w 0x189e2ed80008c4b 0x1ce400680070ac1 0x3400386628ac3 0x110231fc0110d7a)) (q (w 0x443288007001a 0xcac24e46518ca2 0x13ca195c4b70976 0x10ec22e426984d2) (w 0x197e1b785bc893b 0x1bf2016c02d01c1 0x18f21a9c34b06a6 0x17fa31ec3f907f6)))) (q (q (q (w 0x1842330c63b0776 0x145a331c7210776 0x1ada162c2c507e6 0x3cc2cc43f380c6) (w 0x166607f85988ccf 0xcd233ac0c70a99 0xde42944679882e 0x1c8a294c2d505b6)) (q (w 0x18c631e863107fe 0x17e231ec7f70dfd 0xc4233ec5fd09ae 0xa3415845838b06) (w 0xb5416b841a8d03 0x1a2e31887d68d07 0xad2346c6831029 0xd7c170469184ca))) (q (q (w 0x142c21e435986b2 0xc144334693890e 0x21a234bc4fb09fa 0x1a5c272838905ae) (w 0x1a7616d83668d37 0xb8234fc467096d 0x12c432446a186c2 0x192425886408d47)) (q (w 0x29e1d980a68c83 0x8fa076c25b01d9 0x96c27f46a584b6 0x1c941d785a48d4f) (w 0xebc1d986128d63 0x187c1d8872e8daf 0xeec30746d78dae 0x4140c8460f8e0e))))))) (q (q (q (q (q (q (w 0x183c38941018202 0xec437741058dae 0x15343c9460f8c1a 0x8fc04181b88db3) (w 0xc0c01846df8486 0xa5c14986508dc7 0xb541ea87988ec7 0x1e0e1b185da8f03)) (q (w 0x9e636f8279047d 0x1dd408180ff0db1 0x11cc1954785818e 0x8c17e80308f23) (w 0x193a17ec3a901ce 0x1dc63b885d702c6 0xb023c9c7ff0865 0x10c24642c18592))) (q (q (w 0x12363b885e48087 0xf7a29cc17b0a71 0x442d445e5830a 0x1dc605988368b53) (w 0x11c2204c2ff0811 0x2420c447185b2 0x10a600284288833 0x1a5a01fc2bd007d)) (q (w 0x67c3c842bd8f9a 0x1e4600188088d2f 0x1e422d4c1a70b51 0x1af431f479182e6) (w 0x1af6001881c8c7f 0x1e6e381834b0bf9 0x4e23d1c253055d 0x140d847ab8202)))) (q (q (q (w 0x88c13c87af8372 0x112c22684b68f6b 0x1ee61118240889b 0x6423e4c0f30631) (w 0x18a23e8c00d034e 0xbec23a47d782aa 0x197c32642fb88ba 0x2f41a2831888eb)) (q (w 0xa2426b8336868b 0x40608087748fb3 0x13ea3bac1690ad9 0x8b427d47f788ce) (w 0x17b41a686f29003 0x13ec1128240869b 0x20563b182b09013 0x15ca40ec2890abd))) (q (q (w 0x1cec003800d0022 0x1c5c1888706903f 0x135c38a482b8e5a 0x7ec07647118e22) (w 0x20b605d824081db 0x33241cc40f0ffd 0x135c39e40218042 0x158239dc73b0e72)) (q (w 0x442b986ed09ae 0x15ce39d8007001a 0x1c0068011032d 0x8342d444498892) (w 0x1bb60088190841b 0x1cee3a984d70e9d 0x13fa39ec3b30621 0x902180c30105fe))))) (q (q (q (q (w 0x6ac10640c18182 0x157a41dc2410486 0x1a9a3c5c4230f16 0x210e2398445888a) (w 0x11bc27d83e509fd 0x82c11a43e584ca 0xe4c062859e846b 0x34008860288df)) (q (w 0x167e30a80070c2a 0x4400680070af5 0x1c0c946038e6a 0x1c33541938022) (w 0x185637b8011001a 0x1cd600a80630cd5 0x1cfa422c4ab0af5 0x439fc4af0956))) (q (q (w 0x13ec2338505108f 0x213625586029093 0x213242dc46706f5 0x138442fc4010a0a) (w 0xabc0fd88531092 0x1854031801489c3 0xa6442f4849800e 0x2082429c4e1052a)) (q (w 0xfcc2ef45238a46 0x1bcc186871687e7 0x11cc29184e0861b 0x214c23984fb10a6) (w 0x180c255876489c3 0x994130848f092e 0x12bc273448f89c2 0x148e257873289cf)))) (q (q (q (w 0x99413084e7000e 0x148c00644e789c2 0x1384130826509ce 0x139c291801089cf) (w 0x216c270826504c2 0x984132844904b6 0x994130840109c2 0x18c37f440189c2)) (q (w 0x12bc30b40638bf2 0x12dc233873e89c3 0x123c20081fb0a0a 0x94c42644018002) (w 0x440038672891f 0x5542e944e7801a 0x10402c452382b2 0x1ae202cc123023a))) (q (q (w 0x185e3038643014a 0x1cce0a281490bd9 0x139a3b2c00d0029 0x442b044e78e4a) (w 0x17d402f865490a7 0x12ac25886fa90bf 0x4432c50510c3 0x21a6255885e90cf)) (q (w 0x17e62fc805f0cb1 0x196e2fd805f0cb5 0x1bca2ddc5bb0de5 0x12c437945dd8bba) (w 0x86a34cc69910d7 0x12bc393421b8712 0x168e1b785a28e4f 0x21be227844b09f1)))))) (q (q (q (q (q (w 0x4d2438c34107d1 0x17c325487b82ee 0x102c1ac487d8bd2 0x1bac1ea8433085e) (w 0x21fe05785d087ab 0x17ca342c6851015 0x8b414f4881852e 0x220614988809107)) (q (w 0x221626e826109f9 0x1f7a443c2610ee9 0xdfc03c801705ea 0x109428f831f006e) (w 0x454089812d0846 0x14ac29987950b8a 0xffc139855d0aae 0xcf200bc28901d6))) (q (q (w 0x46a01bc0f107f2 0xfec254407983ae 0xd1c1e7842e8227 0x1c3c1a486ee85eb) (w 0xcf625886ee863f 0x1a521bfc0650ddd 0xcbc17043cf867a 0x1ca295c4b90f9e)) (q (w 0x17c2f445338662 0x1bbe317817f0d2b 0x6a612681a90465 0xac2119c289066d) (w 0x129c387424d84c2 0x1c3e1e98798866f 0x10c4219840f07a5 0x3a404d87f4881f)))) (q (q (q (w 0x66429f818e8fbf 0x6661c3852a831f 0x10b2295c40d085d 0x10b625c84bb0932) (w 0x10b424cc35b0d41 0xaf4112869a8a7f 0x11a41b084ba857b 0x88c113823e86c3)) (q (w 0x102c405840e88d3 0xe40e880488817 0x148404e80a10642 0x171c417811504ea) (w 0x164c2a4853d0a6a 0xe607582890b36 0x12612d846710ad 0x197204ec4b10e05))) (q (q (w 0xdbc26240a180be 0x7460328702822b 0x2190c4ab0e95 0xafc1cd440f8962) (w 0x12ac00042bb8576 0x2b43d68858898b 0x14f61fc851e8a43 0x18b234dc0650001)) (q (w 0x19431146a1881e 0x222602f85f68f5b 0xd4c2f383490bed 0x222e253800086a7) (w 0x223625884af0df1 0x1c02447c40f0bcd 0x17c2fd4891875e 0xfe41a586f09127))))) (q (q (q (q (w 0xf6244ac423084e 0x13f427d8387060a 0x225e4308000860b 0x1bf244cc3f90b05) (w 0x2276258889b894e 0x129c30d489f8002 0x228e258860c9143 0xfe425584af0031)) (q (w 0x1b3c33486f10dfe 0x69c0068192914b 0x229e25386388327 0x1b8433d83fb0031) (w 0x214a33dc7490c6e 0x19432b46e18e72 0x214e0c8823e8e73 0x1102454c0650cd5))) (q (q (w 0x19432848ab80ca 0x17f41fc85ea915b 0xce619c8424915f 0x22c611b81e904ed) (w 0x190a459c4b10d6d 0x18b245ac6b700ca 0x7f245bc6f101de 0x1b7a45cc5850b8e)) (q (w 0x7ac13a48bb8356 0x79c0f58500917b 0x110c27741e781e2 0x119c27f4443888e) (w 0xb24161845a888f 0x22fe02a806e8a03 0x19ea106c20d10ad 0x19ee3a5871d075e)))) (q (q (q (w 0x1d9600380110ec9 0x23060018005021d 0x214a44dc89b0001 0x15f41aa4853832a) (w 0xdf417983f70a96 0xaec1cb83990846 0x1d6c3c485910886 0x1d643b085450a82)) (q (w 0x6ba15dc0f1075e 0x6be16480090586 0x18b2059c0b30cd5 0x442b842f38962) (w 0x15ba1aac00d000e 0xdf600680070022 0xe5e3a683f90e39 0x18a21ccc4dd09f5))) (q (q (w 0x125443b43f78286 0x12560ee84b68887 0x19520e9c1d30325 0x19432644dd80ca) (w 0x152e13387868a83 0x17d22bec2030bb5 0x137437d464d80be 0x15062a086f089bb)) (q (w 0x1d860a1814d0ba9 0x1c823c3c1850565 0x1d2c3ab863b0af2 0x61415b45798d86) (w 0x1d842c485d69187 0x1f1645587c48b13 0x2132050c0a10bf9 0x154c45848ab852e))))))))) (q (q (q (q (q (q (q (q (w 0x154e2a185450ab2 0x1caa2b7c4a70add 0x19ec38648b1894e 0x194e25786528cf7) (w 0x1822386c1fb055d 0x1802462c14f0292 0x174a463c14f02c2 0x1c33848c980be)) (q (w 0x17fa338c011001a 0x188a465c1490286 0x2336465860102aa 0xdf2010c0830041) (w 0xeec380437d8e6e 0x233e03287378c1a 0x1b0a338c7190ce1 0xeec2e947198776))) (q (q (w 0x109439b834b0bf6 0x5fc2ed48d18846 0x175246ac2b111a7 0x148e29185ff02be) (w 0x235e31083bb0ead 0x206238cc7190c0d 0x1c0a40cc60d0c0a 0x1e6a46cc62d07fe)) (q (w 0x1e6e213842307f2 0x18b438186690071 0xfe446b48db80ca 0x80c1be48dd91a2) (w 0x23743cd48df83f2 0x19ee255867a8f37 0x183e30788d90845 0x7fc46ec17f0569)))) (q (q (q (w 0x85422248e18bb6 0x95c0d081b50382 0x1cdc1a48740842b 0x1d0620e8423084a) (w 0x238e0a6815f0c01 0x238c2eb81490ba5 0x239e258861491cb 0x95c3cb48e983f6)) (q (w 0x18340aa862c91d7 0x186c0aa863891db 0x1c4c388851e91df 0xc043f947118e2a) (w 0xe2428d83d90912 0x119c3fb84ff09aa 0xfe43b787588e27 0x23c614986148edf))) (q (q (w 0x8fc12081ad0199 0x7ec1a940cd90ae 0x15f415748f383f2 0x23d414b88f091eb) (w 0xe4c30788f5913a 0xadc39c48f781a2 0xd242e687ad02fe 0x109c1ff88f70696)) (q (w 0xd2646982b2856f 0x18544798739852e 0x183e06883930c1e 0x23cc0d9c2970365) (w 0xd2c3d688ad0b9a 0x109c15b82530c1e 0x23d440c42b787fe 0x23521a5c0d10c92))))) (q (q (q (q (w 0xd2c03286230ec6 0x1bfa2e6c59b0a92 0x1c0427984d70a1a 0x1734123825b0962) (w 0xffc15b85950eb6 0x16962d285a8856f 0x6ce31b81b30c05 0x2054129856b0ca1)) (q (w 0x233447181490bae 0xade06882b70276 0x185401281f901c9 0x91c129817f01aa) (w 0x19440c834b0bb6 0x152435180d1014a 0xadc211859b0a76 0x3560bf8812804b))) (q (q (w 0x9601281490c81 0xade25585110e99 0xa4c3384025804a 0x1dbc378434b852e) (w 0x5fc094453b8d6e 0x744032853a8b9b 0xec40a480250c1f 0x17c15d4025814a)) (q (w 0x129c38e874b0d7e 0x140c01242bb8956 0x9628380248a07 0x1dbe18887a70eb1) (w 0x19435b86f10dfe 0x2941d88149004a 0x140e28780258a06 0x1941d888a503a1)))) (q (q (q (w 0x145401241d18292 0x1b7429687428f5b 0x14b638d87450cee 0x1c743a483970b05) (w 0x1d3a1cbc4ab0a26 0x129c3a9871f1132 0x140c3d683968cef 0x9405283b10292)) (q (w 0x1182012c0250a12 0x10ec121823f0042 0x12841c981f50356 0x86012825701a2) (w 0x80428586970575 0x52428680650042 0x2182010c025014a 0x22ec21e423f8a22))) (q (q (w 0x12ac29642bb8342 0x19dc032883f095e 0x52401082bb047e 0x9412b80a50762) (w 0x96287802190ca 0x84012851503a1 0x18ba010c0210a12 0x7ec00b82af052e)) (q (w 0x19b436987090d72 0xbc2012c5f30e2a 0x8e12183ab0046 0x74609680650c09) (w 0xac415781ff0319 0xaee0cf81a1053e 0x21e427d83c9062d 0x1d642a0431784b6)))))) (q (q (q (q (q (w 0x166c2a48397916a 0xabc0eb81208763 0xec43a041d7852e 0x15021d8c41d0d16) (w 0x1d042c88585039e 0x73e20e868b0762 0x22d21d8c8d30245 0x1d041e4c2bf11b6)) (q (w 0x1c4029868b039e 0xd942ed806703f2 0x1c8c331889480e3 0x10ee468879b115e) (w 0x22d42a080f10f41 0x34420e868b119e 0xeec3d0443d8292 0x18fc40f83f901e2))) (q (q (w 0x140e0a486710d0e 0x1e614b82ab00f1 0x19438187370a75 0x904296c09b0a13) (w 0x134404588788a83 0x1154269408b8992 0x13dc22d44c989f6 0x115c35344f78746)) (q (w 0x132426384f7073e 0x131e04582410d4a 0x132611e839f08c1 0x9a27bc4570755) (w 0x132c43c84fb0992 0x9e04584c7099e 0x22e0a480d10a81 0x131e0a480d10a59)))) (q (q (q (w 0x13260fd8495055d 0xec614b80510761 0xafc45a805f11b5 0x1a2c0e78741057f) (w 0xe1c2d484c90762 0x115c1f082df0716 0xeac1d3854d05d2 0x134418584c70486)) (q (w 0x9c0458211042e 0x14341bf80d1083a 0x1182045c1490042 0x1df20e7c23b0742) (w 0xf8417083a908ae 0xe860d284f103f6 0x176c0fc817f00ed 0x105419482d50036))) (q (q (w 0x6b40c880510762 0x140c04b81cf048a 0xddc1b984cd087a 0x34420e82c706d6) (w 0x94c010850d06fe 0x142200dc08b04b6 0x134a03bc14901a2 0x11641f081cf8712)) (q (w 0x9141d583a705d2 0xdfc068841d0036 0x96c03b809b0042 0x108a00dc50d0116) (w 0x1ce4345843d057e 0x112c1d685a903f6 0x8e417d845d074e 0x26c00d84cf09a2))))) (q (q (q (q (w 0x22c129825b00ee 0x84286837f083a 0x236c35a401b8292 0x108c033853f0572) (w 0xabc14b868b031a 0x7ec1d683bf056a 0x132c2d28879062e 0x96c3e688570422)) (q (w 0xdfc068841d09d6 0x6c0a480210a1a 0x1dc04d80228117 0x14341bf885709a2) (w 0x8e6045801b0042 0x25c14b80790691 0xdac1b9843d0a06 0x201400288c10ff6))) (q (q (w 0x841bf80d1048a 0x94c03b809b0036 0x1e6286808b0472 0x48434583c90879) (w 0x109c03381df03ba 0x7ec1a183670f96 0x1c40a4841d08ee 0xb6c1c583870b52)) (q (w 0xeb446083e105be 0xe9c178801d05d6 0x26c03c84d10756 0x22c11c825300ee) (w 0x34420e850b0036 0x524010850d06fe 0x7647082ba8037 0x19e0ff88dd0575)))) (q (q (q (w 0x6c12b841d0039 0xa4c3e8401b81a2 0x7606a817f0562 0x18bc038c17f0ad5) (w 0x17c21185e90072 0x1ae42f9810507f2 0x1c1438a866d0da6 0xe60a480d1083a)) (q (w 0xea203cc12b04ed 0x22e0198823060e 0x17c2f580f10bbd 0x143c00d4097825a) (w 0x171c389831e8037 0xdc3ac83f90a86 0x107438a86b90e0a 0x1a9c1d6860e8257))) (q (q (w 0xa4c3d1423988ce 0x68c1718207031a 0xd441db803e840f 0x172429d8037069e) (w 0x1bc437a87030dfa 0x1a2c03281490d6e 0x742ed4037883a 0x8e44548035006e)) (q (w 0x30412d87cd0292 0x34423d85110256 0x215c35280210292 0xe7c353403584b6) (w 0x18b201bc467072a 0x1bf446c86050916 0x137403286b70e06 0x30401b85db003a))))))) (q (q (q (q (q (q (w 0x96c42b87cd06fe 0xd4352801f0582 0x6c01086a5003e 0x5c377401d8136) (w 0x19b436987090d72 0x5fc33c401f8e2a 0x120c103804f00d6 0x1fdc0ce8437090a)) (q (w 0x96c3e687c308c2 0xc5a01ac51110f2 0xe7c01a80378afa 0x21e420e801f0192) (w 0xe7c2308036806b 0x21e401a82c1003e 0x88c11282a70516 0x824041823d0372))) (q (q (w 0x840a480d1003a 0x1444284401d8036 0x3440a4809b003a 0xd614b821e803b) (w 0x111200ec01d10c1 0x96c11187b508ce 0x7c1738022806f 0x89410788790fee)) (q (w 0xa9c14581fb0b52 0x8243e68511006e 0x1392011c25b0482 0x75c1d58305071a) (w 0x115c043807f0112 0x63422285a50372 0xaf427582e3040e 0x96c12182410f9a)))) (q (q (q (w 0xefc24f83aa806f 0xa2c43c8457003e 0x88c112820f1012 0x96c12082090486) (w 0x1ae400b862e803f 0x1c5433686d30e12 0x115c06a80890756 0x7c22285a50372)) (q (w 0x107401182bd006e 0x82412187cd09d6 0x111200fc25b0482 0xa9a011c25b1012) (w 0x140dc82230afa 0x1ac19a403f80f6 0x88c24d82a70516 0x6e436c804f0346))) (q (q (w 0x2241f783ed086e 0x9043d883ab0752 0x115c1bf851704b6 0xfc15e8037035a) (w 0x904121801f0046 0x7e20e825b0f9a 0x1324044843f0755 0x88c2d481b9004a)) (q (w 0x176c10182af089a 0x524010801b003e 0x904104824301a2 0x1e445a4025803a) (w 0x121c2cd81c70a6a 0x114c03b8315084e 0x1f2c25c84b70686 0xb6c2d481fb0926))))) (q (q (q (q (w 0xbe41d683e105be 0x22410483ab074e 0x107411082450016 0x9412985110072) (w 0x52400d801d003e 0x1b201bc02101a2 0x72c24981e10552 0x80c226800d009a)) (q (w 0xb841ba83aa807f 0x12e425b835b087e 0xfc0c880110926 0x94c0d683610116) (w 0xfe101844d0f62 0x6c43e58493000d 0x176c101844d007e 0x7c2888039006e))) (q (q (w 0x524010801b003a 0x76012825301a2 0xf841c382db0589 0x2241d583a705f2) (w 0x884122800b010e 0x227400e8860803f 0x860d088ba803b 0x1d143a184d70a39)) (q (w 0x224c2c985c7095e 0x20841a18489084e 0x1b7c0dd84450976 0x6c01081a10292) (w 0xa0420e80d100ce 0x7412b8201055e 0x95c00d802103ea 0x1a9c4494025803a)))) (q (q (q (w 0x95c0d086df0376 0xeec12b8067075a 0x34420e801d004a 0x144c430401b8036) (w 0x83200dc01b003b 0x9612d87cd01da 0x9e201bc5130e7d 0x80415781a10356)) (q (w 0x684421403984ae 0xa64386403f84ae 0x69c00386ec809b 0x219400d406b801a) (w 0xeac17c83e08037 0x96c0134077874e 0x6e00d86a2804f 0x80403cc46b0655))) (q (q (w 0xfc012407b833e 0x14e414b837c804b 0x440c886a4807f 0x69c2d4800700ff) (w 0x20e29c8297001a 0x19c2cf82931199 0xad40ea841d0ba6 0x1d92033c13b0562)) (q (w 0x5343b085f10a72 0x17c46185f48117 0x142c25584a10c32 0x36446440c18036) (w 0x8b4153828b0406 0x1fdc35384450046 0x6c45040c988ce 0x176400b85d481db)))))) (q (q (q (q (q (w 0x17f42ef85e30bde 0x26c120820900be 0x108c2cd8549012e 0x1074171817b0d16) (w 0x152404d81d08257 0x108c111859b0482 0x20c0ea868b053e 0x4ac0c2828b056a)) (q (w 0x32407687cd083a 0x30401085110036 0xa2c04188a68293 0x3b40a4813b0286) (w 0x8400d87cd0192 0x14d445c40838182 0x166c2c885930bfe 0x19c2e98423059a))) (q (q (w 0x187430883f900be 0x1e2a033c6070c42 0x1a1c370828107f2 0x14e441382970696) (w 0x19c46185da8193 0x19e28880c10036 0x32629c80c9103d 0x171c04d86770e21)) (q (w 0x88c2c98241105a 0x324345829f0846 0xac415a828103aa 0x228420e812b030a) (w 0x129c01f40c98036 0x50c15888a7007f 0x19c45080c90276 0x8400d85110106)))) (q (q (q (w 0x12ac30c40678182 0x8b406c828a8107 0x1fdc35384450046 0x22ac41340c988ce) (w 0x1f6431b40d98a72 0x1afc3a4874b0bea 0x364095c4ab056e 0x145c04188c30192)) (q (w 0x19c06080210036 0x1a9a033c0670942 0x13441d3408388ce 0xc82060c0bb105a) (w 0x230c0608695075e 0xeb4041850b119e 0x2ec17e40c180ce 0xa5c40f83af1102))) (q (q (w 0x5ec29c88270dbe 0x19a400b40d9875a 0x18b435b86cf0dea 0x1a5441682090e06) (w 0x16242588893075e 0x6c45188c301b2 0x8403383ad0106 0x30607680178182)) (q (w 0x840bd803f0561 0x754441403f8a16 0x176c0c284b30516 0x30401f83ad09fa) (w 0x6e206cc067002e 0x22424f80310126 0x20b423283a70856 0x224c1d783370176))))) (q (q (q (q (w 0x8601083ad0a22 0x302018c4a70ea1 0x142c03380170042 0x194448402181b2) (w 0xa7c111882d066e 0xfc15882b503aa 0x30406c8021030a 0x1282010c01700ce)) (q (w 0x128a00bc021002e 0x1b7a010c017095e 0x7d201fc8570f5e 0x6c01084e11186) (w 0x232200bc6a3002e 0x94c2cf860100e2 0x6c00b825904ae 0xd0c3c6855e8043))) (q (q (w 0x124c28584b90c3a 0x12ac30c88a103f6 0x232c2ff83ff0512 0x181c310861f0042) (w 0x96c12b859f0c02 0x6c00b825304b2 0x174c02f8600802f 0x7443280168037)) (q (w 0x7631a8354802f 0x9c06984db07b1 0x8628580830fee 0x13442d482df00ed) (w 0x9e06382410422 0x90c26484d109ed 0x9e06380270482 0x5a43ba88ab0561)))) (q (q (q (w 0x142c03d801700cf 0xa2407788bc8113 0x1d3431b871d0a6a 0x108c255859b0d7e) (w 0x143404485230d16 0x142c03d8027020a 0x8620e8021002e 0x1cfa013c2011099)) (q (w 0x160a010c50b0042 0x3435885f102be 0x26c06388531102 0x167c0d3868707f2) (w 0xa5c1a582410ac2 0x1f243ba82b10372 0xe52044c41d02d2 0xc0417c87f30906))) (q (q (w 0x8c1c480c707b2 0x24e04184670fee 0x18b438181fd0de1 0x171c25886b70dfe) (w 0x16442c985350b0a 0x1a2c29188d10b36 0x144421480390112 0x107400b80210126)) (q (w 0xe241cf83d88113 0x1fdc1ca80d30046 0x8e160808308ce 0x145c03381050255) (w 0x22401180170072 0x1eaa033c41d0042 0x19c06382430f62 0x22400b85170852)))))))) (q (q (q (q (q (q (q (w 0x1282010c88d0042 0x1fac0e640678a16 0x1d3c00c871e8113 0x12c425386e50cfe) (w 0x8444e4093866e 0x1cec11985f68043 0x129c3a986c10c72 0x80c03340318062)) (q (w 0x5c0108173056a 0x1f2436d856e8177 0x5cc2a382cd0183 0xf8a069c0170042) (w 0x214c23c880f008e 0x11541ec82d305b6 0x13f427d80c708da 0x11a411687b90b82))) (q (q (w 0x80c14f80890446 0x151c14582b503f2 0x23ba023c173068a 0x12ac0494089894e) (w 0x107434581050112 0x31c228856f101e 0xa7c11187b90b82 0xac415a81f90406)) (q (w 0x11c0b983450a8e 0x5c01080bb01a6 0x5bc42a4021883a 0x8600b8021008f) (w 0x1f24044c50b1089 0x1b6a049c01702d2 0x151c04940bb82d2 0x24e00b81690176)))) (q (q (q (w 0xb82044c0bd0111 0x12ec266845f0722 0x118c26a845d0efa 0x1d6c2bc84f509e6) (w 0x108c2cd85950a6a 0x1434226868b082e 0xaac0498523048e 0x96c20e83db020a)) (q (w 0x34e285802104b2 0x19c007850b0e7e 0x2f411d80950112 0x24c1298017018e) (w 0x18da044c02104b2 0x12ac35f874d05ca 0x12ec25b83430912 0x1d6c2bc84f508c6))) (q (q (w 0x108c2cd85950a6a 0x1a2c291810501b3 0x11640e740ed883a 0xa3c12283ab00ee) (w 0x3b42a6821706ee 0x964123841d0a1a 0x84155809304b6 0x2112076c50b0112)) (q (w 0x3b40d88245042e 0x22401082570a16 0x1a2c06c40ed80ce 0xaac29182470a1a) (w 0x1074082850b0126 0x366010825904b6 0x171c17984d90139 0xb6c1d041498b26))))) (q (q (q (q (w 0x5b425b836708aa 0x1a2c0a484890972 0xd9c16d8076831b 0x91425c816d09a2) (w 0x9640a4818d0912 0x143434582ab04b6 0x148c21183f300ef 0x1434345800f04b2)) (q (w 0x95c0068093083a 0x84155844d04a6 0x52604480ed01b2 0x52421d80770e31) (w 0x1074286844d001a 0x148c12b825b04a6 0x8415582590126 0x364076800f0112))) (q (q (w 0x1de033850b0e7e 0x2406984d10615 0x9640498005012a 0x6b4122802104a6) (w 0x19c00b80770186 0x1dc285873e80ef 0x7ec24a82b280ef 0x13d4231884d0113)) (q (w 0x165429a875b0af2 0x1a2c08284230b36 0x142c28687b3083a 0x96c1298247002e) (w 0x964049852304ae 0x1de03380770042 0x80c08884ab0365 0x1d6c27a85788127)))) (q (q (q (w 0x10842cd85950a6a 0x77423184b90686 0x24c3ed868b0112 0x4a4123841d020a) (w 0x142c28687b30406 0x95c12d825904a6 0x5c03b81730042 0x24e05e813680ef)) (q (w 0x1b403983030065 0x19e03b8066812b 0x1c8203bc5110255 0x1d5c31d875503fa) (w 0x7cc2b940c38d86 0x30c27a84f308c6 0x14d42c285c70eb6 0x166c2c885930b2a))) (q (q (w 0x1dc34585170846 0x95c129841d020a 0x4ec00b81690556 0x91c12c825b00ce) (w 0x1eac00f40d38042 0x31c3d884290a22 0x171c3f480c2803f 0x14d42c885850b26)) (q (w 0x107434584250b36 0xeec0fe861c81b3 0x235c33087190cc6 0x16142e380c301b2) (w 0x166c2c885930a6a 0x12dc1a18463084a 0x113400884930972 0x1f9a06cc41d0d16)))))) (q (q (q (q (q (w 0x644294800d0926 0x7c28b80d90442 0x113406980c70f62 0x9641298247083a) (w 0xaac09d825704b6 0x19c21481690042 0x414018401f802e 0x7c16540d3883a)) (q (w 0x16142c8843a81b3 0x198c1d3836b0952 0xc41d686610e32 0x34c06380d90d16) (w 0x5c0b4841d003e 0x96412d80670276 0x1ef200fc88d0042 0x94c47380d3852e))) (q (q (w 0x2242b940d984ae 0x30c27a84f308c6 0x14d42c285c70eb6 0x166c2c885930b2a) (w 0x41403b868b0846 0x7c12b8253083a 0x96412d80670a46 0x8406c8021048e)) (q (w 0x1de00b801f0f66 0x41403b80c10061 0x5c20e84290f66 0x19c010825b04b2) (w 0x25200fc88d003e 0x96406c87db03b6 0x4a42a3802104ae 0x7c101801702e6)))) (q (q (q (w 0x7c0b980928063 0x129c46f4067802e 0x15bc09a8041012a 0xc40b9854700ce) (w 0x5c1298257003e 0x8a00fc02104b2 0x8612d80250a26 0x4e2011c4b10cf5)) (q (w 0xc60d6824504fa 0x5bc010813b0045 0x1454287851308a2 0x5c0b4841d003e) (w 0x31c01887848047 0x7c00b80230726 0x19e05b846e8047 0x21fa03bc1ff11bd))) (q (q (w 0x59c36d409382ca 0x30e16787808183 0x122076c1a107c9 0x11343e5404988e6) (w 0x52616c85648257 0x10b20b6c17907a9 0x96c222418d834a 0x2060bb80808357)) (q (w 0x522061c2d90185 0x11340cc414985fe 0x8406480248333 0x26c2c1402184b6) (w 0x1a2c37086710be6 0xa4414681330a46 0x9628a841d04f6 0x61c2898039091d))))) (q (q (q (q (w 0x80c01240c98a1e 0x41406482b1056a 0x5c28780390042 0x7c0118187083a) (w 0xc4081854c8043 0x9606385990266 0x964099827b0561 0x8c0128021016a)) (q (w 0x1a7200bc017003e 0x5c01b402185ae 0x7c28984a1003e 0xad414a8026802f) (w 0x213200fc2b1009a 0x7c12b82530f7e 0x219400b401f8a0a 0x5c0bb88b0802f))) (q (q (w 0x5c0bb87268047 0x1edc2d6847e804b 0x26c2da883a804f 0x1604279882b048e) (w 0x1a2c1b780270b72 0x144c28a87290e2e 0x1cb426b87070e4a 0x5c3e940278e62)) (q (w 0x144432f87168063 0x9401386bb0062 0x135c38381690c66 0x5c0bb87310e5a) (w 0x1c1c0b786d70e5e 0x8e011801702ee 0x8c012c50b0fa9 0x1f52011c01702ee)))) (q (q (q (w 0x5c0bb80230a0a 0x18cc0bf87ec8047 0x144438b836f0b7a 0x1c1c01885130d76) (w 0x5c398872d09ae 0x5c011864f0e5e 0xde02f867c804f 0x190a00dc3b30035)) (q (w 0x1954289851108ea 0x13632e86230fc6 0x1bc202fc4ab0c99 0x25c2a287890622) (w 0xdbc2de8620812f 0x29430b85ff0c22 0x17c2898511012e 0x12ac02680370962))) (q (q (w 0x6e43e801b0bf2 0x60c0c581890cb6 0x9e011813b004e 0x217a01bc017004a) (w 0x8c04bc4ab0a16 0x9e01b818b004e 0x8c25585050ca9 0x5c3f64023804e)) (q (w 0x2962828728806f 0x2940c5850500bd 0x8c01380170956 0x824024872a8047) (w 0x14d427d859d094e 0x12a42de858d09aa 0x144438b868b06de 0x1cc412d81690c66))))))) (q (q (q (q (q (q (w 0x5c28986bb0e5a 0x9c01b864e804f 0x5cc2ee4027802e 0x1c1c0118031004e) (w 0x10044584027802e 0x9400b8023004e 0x1740414025802e 0x1f34323865708ce)) (q (w 0x4c066402784b6 0x20c0d5805d044a 0x9c44487f708ce 0x129c32980ed10d2) (w 0xf5c0c5825b0f9a 0x4e01281770046 0x8c00984010f3d 0x4c0c580968027))) (q (q (w 0x22c2009c02502ee 0x3043394023802e 0x9e1298680804b 0xde475818709ce) (w 0x1dd438b865f0c65 0x75401884e70a22 0x1cc426b82b1056a 0x5c01b86bb11d6)) (q (w 0x171c0fe87168063 0x16e428885350b0a 0x18cc3ea85bf0b6e 0xc412380d91006) (w 0xdc35d80470c26 0x1cb439884d70046 0x4c00b872f0e0e 0xc643983dc8047)))) (q (q (q (w 0x7201bc4a700ed 0x3a407b83e707fa 0x161439e809b0fea 0x200c1b785b70f52) (w 0x15cc40f86710be6 0x94c37086870b3e 0x1f7c1f34047848e 0x17143d485850e7a)) (q (w 0x17cc1fe836f0abe 0x1a1c2cf881f0ce2 0xa44146801d0dc2 0x41c02382b10502) (w 0x7637488eb030e 0xac4159825311d1 0x11e009889d11d6 0xad40ea88eb11cd))) (q (q (w 0x197c316405f8026 0x1adc378863d00ef 0x12c4041c7010e06 0x11c02f8775067a) (w 0x8c009889d003a 0x1f3c018405f80c6 0x20c06986148063 0x1bfa031c33d0962)) (q (w 0x23ac12980630962 0x4c011889d003a 0xad4101805e803b 0x7644e8013003a) (w 0x72011c4b10da1 0x5142ea401d847e 0x18e418860080bf 0x20e32b813d0c71))))) (q (q (q (q (w 0x6a04bc29309cd 0x175c3b1862302a2 0x4c475801d0c02 0x4f402f40a5913a) (w 0x29400e801b00c6 0x10bc1e883468037 0x19643b1804c80bf 0xc4219404d8c96)) (q (w 0x23c2018c3630406 0x6c380406381a6 0x11c435803100c6 0x227400988eb002e) (w 0xa3430a401b8962 0xac415a81d511d6 0x1dc378403184b2 0x8fc05084d70d6e))) (q (q (w 0x4c258887d0062 0x227400d82591186 0xc625886ff003a 0x224a023c5390c29) (w 0x1340ea80470062 0x96446182b1056a 0x23ac25884ab0036 0x6e009801d113a)) (q (w 0x1694003800d00fd 0x13ac1468215034e 0x760ea825b0f9a 0xc60d081c10355) (w 0x88c116804909f5 0x119c01f404784b6 0xc444e80470356 0x96c14582b5003a)))) (q (q (q (w 0x1e7c00dc0130036 0x4e009801b003e 0x4009850b10c1 0x6e041861a8027) (w 0x18ca00ec18b0bb5 0x5cc2dd401f827a 0x3ac139403182ee 0x5c398403f8512)) (q (w 0x94c2b640478d52 0x13644680008093 0xc600080170061 0x18e000801710d5) (w 0x18a03bc3fd1039 0xc60008031003a 0x144c0c380271099 0x77c3ed40278072))) (q (q (w 0xd8c15a80730972 0x1fe2ed81290406 0xc43d9802700c6 0x9e44f8013009a) (w 0x10cc21882030331 0x69c27387830bb6 0x9c024c0d30092 0xc43d98039002e)) (q (w 0x4009889f009a 0x9c2858846804f 0xe618688708063 0x1a2c0e4828901de) (w 0x11c31987290e2e 0x5c0bb81690d76 0xa2401c40638002 0x1c5c34587c70392)))))) (q (q (q (w 0x11c32786330e52 0xe600080170d76 0x18c000801d00c6 0x5fc3f7401d8a16) (w 0x142c031801d0306 0xe200ec001002e 0x74000850b00fe 0x743d980490a1a)) (q (w 0x1ec2868001002e 0x9c28580310a1e 0x4e433889f0026 0x5e46288c70c89) (w 0xc6200ec15f0bc1 0x3dc2b8402782ce 0x74304403181fe 0x2340bc80de803b))) (q (q (w 0x11e1fb86448073 0x11c0ad814f0c45 0x1b1c0a78648808f 0x18e12888028093) (w 0x1fe0b181610ba5 0xe8a041c1470c19 0x9ba050c2c70586 0x6544298245016a)) (w 0x2960ce819b0322 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,1581239),(10,657604719695413264),(11,864778000075071521),(12,1282437145588709876344517400990511179273355296),(13,8855148809893817745441),(14,7084234350619175419937),(15,8264843959342521901081),(16,123159598211216),(17,1597487),(18,67705712670180088998838368),(19,6752224489640446550161),(22,65289410570967669760229511),(24,6899798441129537486876),(26,8412584596254762442891),(27,869293696008462383),(28,55616380669045303061651592),(31,11585118260681968443421),(33,111611974123661),(34,102266125508763),(35,864778000343506977),(36,864777996383928353),(38,230),(44,544755279439118145865691332752),(45,936828446482432033),(46,616566986015765833424005963970),(47,72846193360509894789431449),(49,13872496542762008059929),(51,968361341193633816),(53,1026919682631073959),(56,106114483200145),(59,114852565094406981922807837),(60,76171219020334484220641449),(61,9298244509318174482601),(62,8117414157133615882380),(63,684626314707607585),(64,123708011438227),(65,684590028676145183),(66,8929206035155875692742),(68,1085495066498539680),(69,477896845173195353846318374943),(73,87421711753363),(74,53198934889711963091337350),(75,67706967192906584519057504),(78,16912449583),(79,5050916748228279694518374927654944),(80,14497276099),(82,614076899472173896322188918918),(83,4464634531228745654297),(89,5866753749205552021582),(93,106113543676043),(96,87421711687819),(97,1085491218744606873),(105,1085473624679514269),(106,869295894763380881),(114,6494033124652764766344),(118,9298280542513239957673),(128,66196621597651586654658694),(130,1117015867252736089),(132,981886983952629915),(133,64080595611984007657504902),(137,12765583798204147130397),(138,13651113095329869389874),(148,1085473625686147217),(149,9150670557827942449320),(151,716157013416132753),(152,720663362091008139),(164,1135044011537080521),(182,8412728714190879137937),(198,75264524556531677361733805),(199,262474119626695491017844785186),(200,873790146729820294),(201,1026919682631098536),(203,124804368777350),(205,873791246241448070),(206,873797843311214726),(211,107214464712872),(212,11437526291494759424041),(215,15503745206),(230,102266125508746),(233,1026919682966642856),(243,37782289463144991374442527),(250,1966310),(251,1026942225639678146),(258,864792845160382608),(268,851282596369686674),(269,1135043461982863577),(270,1089973376620322962),(282,11437499272096421175318),(294,1121502422705283232),(298,1139547610493149365),(302,1121523865061089449),(308,36574286124867380446691360),(336,1085497268072095913),(337,11806479192865622130720),(352,16242262243),(358,1085473625417687185),(374,1040450275608019079),(375,8560329705974331408578),(378,75264524628598618993475744),(388,65289669010057027776749704),(391,544757697290793403921059741836),(398,269902967976462551764787347462),(412,12986944727638216368160),(413,450647957474929413375727951926),(416,1562782060006162458),(421,8043649714780571410522),(422,1008885488952279121),(425,131951059804241),(428,8412728724089973784721),(430,120407261962397),(436,1080987620124303517),(440,596757225045801650684908077250),(444,1089990970819895442),(445,1044962122311057576),(459,708167595791306904534069272598),(460,1121529913448792245),(462,1121523865061171369),(474,72846193360509896198996128),(478,623997044361322215168565248160),(482,309521584070549411513952895005),(487,1753174),(489,9187505493132019597506),(495,869287647553724561),(512,139104932995265),(516,1089990971021205705),(517,616566985757479887344309108893),(518,9335079445721964413122),(519,79),(520,9335079443521531822237),(524,8412683683694915035271),(532,8929264565456209174663),(533,8929264583050610270409),(540,118211795427475),(544,711649014735487006),(545,9335174030110903369933),(547,1121528813870317752),(548,124806650757288),(568,9298280542513911234761),(574,14020088509751536091179),(576,8560329705974532849858),(582,1008911880251637793),(588,8892357580805304238225),(590,1094503917638443174),(592,1966314),(598,12214255663),(601,1121502421899804825),(607,76171514204269013838307544),(608,623997044361412295409798979800),(610,107),(627,1008905284121591904),(628,1135043461982617780),(640,15571148995),(652,8412728729037172129949),(656,26296202859679909463449626),(658,14351864145614343323654),(659,1490998),(661,76472970819351583693226144),(663,16107618358),(664,11806479192865622065184),(665,8154397742013869195409),(666,3547451),(667,1121528813870399654),(668,106115020071065),(670,14020088509750865256508),(675,100616052662407),(676,3547423),(677,1121523864994062489),(679,3383607),(681,86742604520875811462660118),(682,3547447),(683,3383611),(684,3416379),(685,3039547),(687,14020088512500852293692),(692,3547457),(694,869295895300276381),(695,1080944184179867695),(697,76171477310752275358351477),(698,55616491349509745386070151),(699,869295894964723857),(701,1053922586415644778),(703,102815075917963),(707,2842911),(709,3514715),(711,67707778714526292569571424),(715,986406526632845459),(716,968376734960574611),(718,11585118278274758623261),(720,123709487833241),(721,111829918476942290041921591),(723,11437499272096421175334),(725,3383667),(726,3416435),(727,37783211921949166198521888),(733,123154966773807),(737,1085489020191482032),(739,3416445),(742,1085473625686122641),(744,720663362091008147),(749,10604380207),(754,106114214731921),(769,1053941280395296874),(778,98967590600782),(786,16107962464),(787,1294480),(792,1135026963334570077),(798,1135040155125456974),(799,837768498281513018),(800,1294366),(808,810742502202261534),(815,37783212025546253091168285),(818,864771402066083904),(819,968361891486474387),(821,80273610948686),(823,14315123807345938333762),(824,981883686357368922),(825,1008886590141939808),(826,7932924197847889428614),(833,1135028616763613340),(834,616567590700032066023480500418),(835,1135006073687965820),(838,9298172442926029996188),(840,1121502421899878560),(841,1062978720112394410),(843,9298280541963685331113),(844,1835104),(845,647199),(847,1121528814205984944),(848,1277980),(862,981886983818403975),(877,87971601817739),(881,941344690761965702),(885,123708816728209),(901,16107421726),(903,616566985757479877998930313376),(921,1008885483583037465),(922,657604719695413295),(923,1116976276981882958),(940,10551947470165694996502),(941,3449209),(942,3088705),(943,8412692696941886718105),(945,7121294485151041167390),(947,3088695),(948,74962256293719262832951494),(949,8855419025868775497821),(950,86441553801713007995387935),(951,284753715345052498618726211606),(952,87421443252359),(953,123705729663121),(955,11437526296992653131814),(956,118208238706823),(957,11806479192865622130736),(959,118211527385238),(963,869298093987930257),(965,309521584070576447957808676896),(967,118208238706841),(968,515043509754858294182025461899),(969,68917073721255315042222240),(970,3514721),(971,1085473625417785504),(972,1085491219751575712),(974,3121473),(978,2580767),(979,2810143),(989,12885426223),(992,1572928),(994,711649014735487055),(1002,15705309280),(1003,7084252339176946802713),(1006,3121529),(1008,13872496542762679066649),(1010,3121467),(1016,11585073225236054728730),(1019,1121530463808970936),(1020,8412728729038447247554),(1022,74962293209726508034818248),(1023,8412728726839155589314),(1024,1121523863249158325),(1025,13872496542762007986201),(1027,106115020226720),(1029,8892357587952331268290),(1030,9298280542513307254996),(1031,120407261962379),(1032,123709555318944),(1035,123705729695889),(1037,1013430876196315281),(1039,1116991675178483832),(1042,1121528813870252208),(1043,869298094524833945),(1044,132505110650929),(1047,10551803340134145040406),(1049,12765709902292852490266),(1050,900821639964467334),(1051,87421443293329),(1052,68917073748281861346967709),(1054,16926990841650492131721238),(1056,55919313131750608245760140),(1060,564555065922452710034360057903),(1061,118761685926023),(1063,106114684551225),(1064,1049444827861950624),(1066,100616052662425),(1068,10551929453568162258970),(1069,9187564043226314096808),(1070,1121523315976634537),(1072,1916975),(1073,1121530463808970968),(1075,253),(1077,15033172015),(1078,12765561280205473407007),(1079,16711983320),(1082,1418702609883824188),(1083,1121528814205984976),(1085,123708011438234),(1090,1121529912375124149),(1091,1121502422235340957),(1093,113),(1094,1884207),(1095,1179664),(1099,234),(1101,1966158),(1102,1966127),(1103,240),(1105,10200932376),(1112,131956428505135),(1113,12482723887),(1115,981870485908709403),(1119,7674768860558251925640),(1121,1085473625417654417),(1122,864774697848676383),(1126,711654513232846881),(1138,711652313672720417),(1142,702645111263707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479627,get4 s2479627 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479627 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x64a05ac55b0fe1 0x1d9c11a40c983f6 0x3660ab85d2819b 0x1752074c3b30c19) (w 0x17fa075c15302ba 0xbac1d240d981b2 0x91c26a85ae81ff 0x1202083c4ff09f2)) (q (w 0x6d434b413388ce 0x5e642d846708ba 0x13fa0bfc171085d 0x217423384e304d6) (w 0x5dc217418790c6 0x62e285889682ef 0x175206cc0eb01b1 0xf9a075c14b0282))) (q (q (w 0x1ccc327419581e2 0x1bca0ccc8e50c26 0x53c36540498092 0x58c2fa41a18e52) (w 0x6860d086548357 0x18a4304813d0c89 0x6c60e48000835b 0x18620d9c1470bfd)) (q (w 0x1b120dac6cb02c2 0x6ac39441b9828e 0x184c0ae85ec8357 0x804348407f80fe) (w 0x70619485c28377 0x71e07883410329 0x726194832f0ff9 0x9720e5c851096d)))) (q (q (q (w 0x129437841cf88e6 0xca429941d18e3e 0x1c0c252875283af 0x6ce0a081b283b7) (w 0x1b1c324814b0bcd 0x77e175841883bb 0x193a0dac1b50e51 0x11c36486330282)) (q (w 0x23405880e0808f 0x1fc00e86c883c3 0x1fe1e1840c803b 0x188a0f9c4a50c71) (w 0x6b40d9860102a6 0x1e60cf8078835b 0x10ca0cfc3c70865 0x175a0d9c35f02ea))) (q (q (w 0x3220abc62302ae 0x1b42ed40c98402 0x3ae075815683fb 0x16720abc63d0e01) (w 0x10aa03bc0770fca 0x157a100c5191072 0xe72103c2730fca 0x7ec0c6420988e6)) (q (w 0x8363d3839a831b 0x9aa100c4050401 0xd5c221420f8456 0x85626f88628423) (w 0x76643b81d91049 0x85e10188411185 0x200a10fc40f0dfd 0x2fc332422189ae))))) (q (q (q (q (w 0x2d42d14223818a 0x8962c383ea816b 0x8da115c4670a01 0x6cc295422d8416) (w 0x28436a41b382ea 0x8e63cc852a8467 0x8ee43b844f1015 0x8f6233850105dd)) (q (w 0x85643182150475 0x8ee17782f708b5 0x16a11fc1410c59 0x1a6c44d405b8052) (w 0x30c28c805e8483 0x2661c780988487 0xe62122c2271001 0x83c27f425184c2))) (q (q (w 0xfec1f4420f89f2 0x90e0be824284a7 0xacc15881bd03a5 0x94e077825283a7) (w 0x9c212bc8c50d91 0x9662ac85c708fa 0x96e2e9824f0bf5 0xd9201fc7a5007d)) (q (w 0xac037425d86d2 0x193c0a382568057 0x14f200bc0170c26 0x1caa12bc2a50f3a) (w 0x1ada135c353069a 0x762137c6c1094a 0x20ba0d2c1a50d0a 0x80c313403f807e)))) (q (q (q (w 0x20e041864884e7 0x9e60ff82630559 0x18a4322813f0bc1 0x40c01840eb81d6) (w 0x40e0c282788063 0x692013c0f3004d 0xb540ef413f8456 0x77e1158214834b)) (q (w 0xe5a10ac86f097d 0xb540e44279824a 0x8ee280823a8393 0x69212ec2d704b9) (w 0xb740e441a585b2 0x4ce11581328393 0x1a12ec2db04b9 0x74a13dc26304be))) (q (q (w 0x184a13ec53902f6 0x48a00fc8cd003e 0x42608781090082 0x192437880f10d6d) (w 0x4ec08f80468517 0xa3e1c484e8851b 0xe214ac24b0545 0xfe438140398162)) (q (w 0x426084811c8533 0x151a14cc2990de1 0x14143a9416782ce 0x7dc1b8429f8512) (w 0xd8c12e41f7870e 0x1bac3c987ff06b2 0x1de105807684bb 0x382053c36f014d)))))) (q (q (q (q (q (w 0x1b42151c0e70452 0x17940d342a5881e 0xa9e120870a834f 0x1b1a154c40f0c19) (w 0x1ada141c62d0506 0x50431c42af881e 0x20c36341418cae 0xade25e84708107)) (q (w 0x9d20a9c1530c65 0x52c32b427590ea 0x38215cc6cd0bee 0x18b215dc3850702) (w 0x57c00a41f383e6 0x19e05f80c500ce 0x1ae03584490a6d 0x4215ec0f50271))) (q (q (w 0x1af215fc293052e 0x31409b813902d2 0x6060c0825c858b 0x976148827d04fd) (w 0x17a0e9c24d03a5 0x1fe202fc0c30ff2 0x30e17a84030e1e 0x7660ec84670475)) (q (w 0x9c2126c50b043d 0x78e10585a703c6 0x1a2425880130d55 0x1fc1da427d8026) (w 0x143c10f42398472 0xb1e05182a884ff 0x206040810d10f5 0x1ada086c23f0d8d)))) (q (q (q (w 0x19438186f103ce 0x19940b1801480cb 0x22e045865083cf 0x16211fc363113d) (w 0x8a41138123065a 0x175c0a385d280b3 0x5740a58600844f 0xa641344227844e)) (q (w 0x143410f426982ae 0xb4e269821e8597 0xde2160c4bd0581 0x12f410e42d7897a) (w 0xb6625e880c843b 0x1302042c4bd0109 0x12f421542dd897a 0xb8e25e842885bf))) (q (q (w 0x10220a4c4bd0291 0x12f41de42e5897a 0x85625e821485cf 0x3b2174c4bd0ae5) (w 0x62c10f40ed897a 0x55e25e81568317 0x87a177c885043d 0x94410f42f1893a)) (q (w 0x86e25e821a84a3 0x80209fc13f043d 0x12f41344201897a 0x9a609d8136843f) (w 0x47a179c5a10551 0xb1a087c07d021e 0x58415442f78312 0x963bc802485f3))))) (q (q (q (q (w 0xbee31b81430ca9 0x3208bc11700d9 0x3217ec25f04c6 0xacc15881bd0452) (w 0xc062b7800085ff 0xb1409b80670ce5 0x2fc2c740678276 0x54e0b08152860b)) (q (w 0xaa40a987d70d91 0xc1e466864e82a7 0xc2e03681c30aed 0x62182c305026d) (w 0x55c05340198d9e 0xc3625886f10e02 0x8f611e8133056d 0xaca15bc40f0ded))) (q (q (w 0x3c411242918522 0x10cc00b42258eb2 0xd615b80348567 0x209a188c2d70315) (w 0xadc0c04315806a 0xc5e13187968303 0x1440fe431982f6 0xc5406d82fd03f6)) (q (w 0x5ec44f80010632 0xadc00980030196 0x2e43e2866a80a3 0x3942ed40cb80a2) (w 0x406580cf04f6 0xadc06d817b0026 0xccc25c40cb84e6 0x47409082ab065a)))) (q (q (q (w 0xb6c2038310819f 0x1acc19d86ac81b7 0x4451830d0d5e 0x60c4084105820a) (w 0x98417382ee823b 0x7040e486930192 0xadc2488413064a 0xadc14981d28243)) (q (w 0xab4133830e8393 0x3240c9829700ae 0x15e15b82db0392 0x72615b80111091) (w 0x7241498887021d 0x12e40c682030002 0x1a4c19383130646 0xb6c10480570a22))) (q (q (w 0x15e090849105a2 0x68c1498045023d 0x1ff41918693065a 0x47e15b849105aa) (w 0x47c06481cb0255 0x15c3fe83230d26 0x144c24882d50242 0x1cd40004057856e)) (q (w 0x121c19184b90406 0x340088449000e 0xadc24882a10326 0x162006c05701a6) (w 0x70425c82ad06b6 0xac2064c2930346 0xa4c0d1832900b2 0x4141e740598406))))))) (q (q (q (q (q (q (w 0x121c2298085810a 0x1040218511039a 0x97c11480cf0246 0xb6c00985050ada) (w 0x16425a82030526 0x3406481a3049a 0x124408e851300ae 0x21616d80848087)) (q (w 0x2142298045090d 0x4c12f82290236 0xc9415882930346 0x10c20984070662) (w 0x3241268059096a 0x474289800d0526 0x932006c49100ae 0x34200846705b2))) (q (q (w 0xb82006c2db00ae 0xadc3af4043856e 0x15e15b87fe808b 0xf4a02cc2b70ed1) (w 0xadc0084085856e 0x1e15b80068023 0xed2064c2b705b9 0xadc02e40cf856e)) (q (w 0x41615b841080bb 0x1fa08ec2b702d9 0xadc41c407f856e 0x48615b8518823f) (w 0x6ca095c2b70931 0xadc121416d856e 0x64e15b8792831b 0x7da0d1c2b704f5)))) (q (q (q (w 0xadc12e41b3856e 0x1ae15b806a8383 0x17a0e4c2b7057d 0xadc061405f856e) (w 0x72e15b82f48187 0x8020e6c2b70471 0xadc20541d3856e 0x7ee15b82fc83ef)) (q (w 0x9da0fec2b705fd 0x12c434741eb83d6 0x61425942018d9e 0x59c0608664830b) (w 0x5143224167804e 0x51611386090bc2 0x6e632381b90c15 0x2f605e80f30271))) (q (q (w 0x38a09cc81b00ad 0xf1c0be81e10386 0xce4129417d811a 0x1fc42ae858b0f2a) (w 0x18e43b580ef053e 0x168a077c6c10e3e 0x80433741c38b5a 0x80610085248413)) (q (w 0x14200fc125003d 0x7c183400b8016 0x1460098166803f 0x2920b3c1f70395) (w 0x83442c40a58026 0x20d407141f7815a 0x8361c083850576 0x17a100c2010411))))) (q (q (q (q (w 0x47430d417182e2 0xae40a781470e56 0x1b3432b86e70282 0x5061268860823b) (w 0x51e380824f0c19 0x55c28e87dd0fc1 0xbc424487030e02 0x9b40e281b70542)) (q (w 0x1aa0a7c01301a2 0x53c03c41b784ca 0xa0414d81b704da 0x34c2e682cd100e) (w 0x1bf400980d10406 0x1be400084a70962 0x23b400084af0962 0x34409d80130a4e))) (q (q (w 0x5843e080010962 0x57c00084b10bce 0x2ec059813680f3 0xaa404980010962) (w 0x22a049c0790276 0x4ec0698539062e 0x195a045c41d0332 0x22c44585f7029a)) (q (w 0x7a4000408b8126 0x5642f3409384e2 0x22c00084b10c5a 0x223c0b187c08117) (w 0x2bc41b408b8116 0x2ee207866a8167 0x425880c10c59 0x1dc415480b30176)))) (q (q (q (w 0x1e415487c102b6 0x103c02440d18116 0x14c14e8122829b 0x57e258866a829f) (w 0x20f2066c0cd09e5 0x58e105824f0146 0xf41b683b90401 0x44c21184250636)) (q (w 0xfec2c5879510da 0x2e401482a2807b 0x66603c82a88227 0x19a012c6670049) (w 0x199c07b80f901ea 0x4d40cc813b004a 0x80c45840678276 0x3dc185809481ef))) (q (q (w 0x1de409a80410002 0x19c31981510bda 0xc1409d81990552 0x4e2033c1990276) (w 0x57a03fc16d00fe 0x57a04ac13b0b2e 0x19c04a80810cce 0x57a040c13b0ef2)) (q (w 0x4ec04087790b32 0x1e441b1889c8103 0x205c03f80410d1a 0x20400780c1101e) (w 0x18b2033c0670276 0x12c403fc5e702a2 0x4d403382a901ea 0xd7416240818276)))))) (q (q (q (q (q (w 0x1fc33384b10cd6 0xaa4040813b0962 0x4ec2bf407f80ce 0x540a880308103) (w 0x166409a8137018a 0x19c15480810276 0x25a018c00100fe 0x21aa033c2ad01aa)) (q (w 0x60203fc0010332 0x8e000807f0046 0xa4c02581fd0235 0x20609c842e80ff) (w 0x80c1b181d70325 0x18ac040888b0036 0x8c00f8641027a 0x176c01882a90276))) (q (q (w 0x7d200dc0310002 0x634090818b05be 0x2841e3842f080a 0xd8c153401f878e) (w 0x6c31383c70866 0x1c40d340238276 0x2c0cd40318a72 0x45c06f40818172)) (q (w 0xbc13180390102 0x6c01881ff0206 0x1dfc08540818276 0x1d40fd81a300aa) (w 0x37406b80e500da 0x25615681090122 0x254046814f0021 0x23614d82ad04be)))) (q (q (q (w 0x25e14982970d0d 0x256029807d0129 0x25c156825f0d0e 0x6c0188081011a) (w 0x254338408d8276 0x2861a582ad04be 0x97c27382970129 0x23405083f900ce)) (q (w 0x4ec00d80230062 0x6a033c3f50102 0x14442bd408d8f0e 0xba427985b904b2) (w 0xa041238267103e 0x82c20f82b5000e 0x25c31f84e70596 0xa4c14b80350392))) (q (q (w 0x4ec033808d0536 0x8c00d80130a4e 0x24c11b40678102 0x173c09385550a6a) (w 0x149c105855f040e 0x213c11a40938026 0x81c2e781270aaa 0x82c0c2881f0abe)) (q (w 0x1d8c04b863f0596 0xa0414d8293052e 0x4ec00985270036 0x6c3c380670102) (w 0x1c0658300812b 0x6c430140a1856a 0x163429a87f1049a 0x18fc0788195038e))))) (q (q (q (q (w 0x207c04982d28197 0xdac1d383cd051e 0x112431f80a10196 0x7241a58219012e) (w 0xa4c14b8763006a 0x25404682810536 0x4c293813b00ce 0x4ec14880810036)) (q (w 0x23601b800080cf 0x1fa049c0b90ae9 0x23c049819d01fa 0x4ec018808d04be) (w 0x1fe00d806703f2 0x3ec00882130381 0x7e4040801b00fe 0x86c0c5401180ce))) (q (q (w 0x46c2098087045e 0x1a41e6804500fa 0x23c058803901c6 0x87410d822e8073) (w 0xf341e581050316 0x2c02580e30246 0x23c0498039033a 0x4401b801304be)) (q (w 0x409d801b0062 0xa4c01b400b80ce 0x2e03380010016 0x190434c81430d41) (w 0x130a005c00b0046 0x21aa008c1a9031e 0x2e401640318116 0xc4000402d8796)))) (q (q (q (w 0x6c3c780230016 0xcb4036400b8276 0x314134401b80ea 0x17840a886288047) (w 0xbac184403181b2 0x1540298043000e 0x10cc24640378012 0x8c005813b00b6)) (q (w 0x10d401581208073 0x4ec01c8017028a 0xae01180090016 0x8c005813b0565) (w 0x48408c802c8073 0xda016c009086a 0x44c07380e10122 0x2e4016848d0052))) (q (q (w 0x2c09d802b0072 0x10cc023402b8046 0x8c005813b0056 0x123401488be8057) (w 0x4ec1e38045008e 0xac01180090016 0x6b40c081448057 0x2c0158017005b)) (q (w 0x10ba015c0230012 0x123407583c70242 0x24005813b028a 0xde01583030046) (w 0xa400b81810359 0x8c004800b006e 0x24005802c8053 0xc4407f402d8046)))))))) (q (q (q (q (q (q (q (w 0x24421784050242 0x2e40708009000a 0xa409d802d078e 0xdc04c842e806f) (w 0x2e41e382a301c2 0xa4002813b005a 0xb5c13f810e805b 0x14001828d07e2)) (q (w 0x1c0ea832d1096 0x6c08980e7037a 0x38404881a50086 0x11c00b80290172) (w 0x2c246802b0012 0x36c011802d0276 0x140d2884b0086 0x4ec05c80e10122))) (q (q (w 0xb402380170052 0xe004800b0046 0x4ac02484a50239 0x5c24680030782) (w 0x24011802b005a 0x1e3c0a940038016 0x92002c00b0276 0x88a003c0050276)) (q (w 0x9a400580b705f2 0x1e00280c1000e 0x1bc03981bf0065 0xc2e886728013) (w 0x2c00e80b70262 0x17440f3401b8276 0xc09d81310036 0x1c005801d016e)))) (q (q (q (w 0xb940904005800a 0x1e02b842f0316 0x168400580310551 0x540ae82f28037) (w 0x199c001800b0cca 0x6c09d86db0276 0x4ec219401b800a 0xc05f80ba8047)) (q (w 0x9600d80050ee6 0xa6002823f0035 0xf0c02b804f0011 0x3c001819f0866) (w 0x6c01280290276 0x5f43714005800a 0xc09d80b103c2 0x52c332401b878e))) (q (q (w 0xae200ac441002a 0x54007818d094a 0x51407580030036 0x2c002823f03ba) (w 0x3e0058005029a 0x15400440158046 0x532004c3c300ae 0x540a6401b878e)) (q (w 0x2c00d800b000a 0x2400a401b800a 0x5c0dc81ad028a 0x4ec002800f0036) (w 0x64a001c0030016 0x3042bd4005800e 0x15ea003c12f015e 0x1dc400380f501e6))))) (q (q (q (q (w 0x6d40d5815b0c6e 0x1e20e86cb0342 0xa4c14b83df0c05 0x1282004c0070276) (w 0x129437d400b8406 0x4ec00582ac801f 0x180a005c0070012 0x40c005825f00e2)) (q (w 0x1862004c0070012 0x26045800900f2 0x10410b800f0e8d 0xbec09d8135026e) (w 0x18640ac85f5000e 0x1e004863702aa 0x1dc400380b30af5 0x5642fa81550c32))) (q (q (w 0x1e004863705f6 0x3c4112833f03ed 0x26390870106de 0x2e00080650f81) (w 0x1dba007c0ad0459 0x243614015815a 0xa543814009815a 0x1b1c35b87010d56)) (q (w 0x6e1d78014802f 0x13ba011c8670015 0x7bc23185310eba 0x9626b84b9096a) (w 0x1d6c298882909dd 0x14742e785cb0ad2 0x135c14280250912 0x1240c6810c804b)))) (q (q (q (w 0x8c09280830da2 0x70a011c89f081e 0x1db4290854309da 0x14440114015802a) (w 0x9601287028047 0xc72014c023112d 0x20cc28d80ab0076 0x162c2e2812d04ee)) (q (w 0x16c42d585490a6a 0x111a015c3f90b66 0x7640998825040a 0x106a016c4670476) (w 0x10bc40880050706 0x8cc04d82f7074e 0x144444b40058726 0xce0c4805e8063))) (q (q (w 0x33a01bc0e90e01 0x185201cc1d30306 0x5ec29c80d3062e 0xa1c2aa80108077) (w 0x1e2c01582490b36 0x55c381821f0846 0x1c0433486f50532 0x1832008c20b0de2)) (q (w 0x154c13c402b8076 0x494258828b0d6e 0x114428280108083 0x4941458861098a) (w 0x1adc10580410152 0x425886ab0062 0xbc01a40118026 0xaec1c1866b0212)))))) (q (q (q (q (q (w 0x10c21c8091041a 0xe9c368817b001a 0xf42ae81ea801b 0xb7c176800d0c5a) (w 0x2a40558011075a 0xf3c30680410136 0xa2c105801b02c6 0x19a435587010de2)) (q (w 0x227443086f50d6e 0x49400980010962 0x162006c18b0062 0x4616482cf0586) (w 0x3c410580150011 0x96c03081468013 0x60c00f82c7107a 0xb1a00ac20b0302))) (q (q (w 0x76a002c005078e 0x540f98005007e 0x241e785050022 0x744250820b01e2) (w 0x1894009852f0062 0x18ca004c26f001a 0x1a62008c73100ee 0x104000400d801a)) (q (w 0x9f41058031015a 0x1417b81cc802b 0x425880410da2 0x9f41058015079e) (w 0xabc0048031001a 0xb040bc40058316 0x1832004c4010026 0x2b405183cf0a96)))) (q (q (q (w 0x1adc355820b0082 0xc400080130962 0x62c002889f08ce 0x131400387d4800b) (w 0x15442ac81ea800f 0x340f6800e801b 0x142888006801b 0xc00683ce801f)) (q (w 0xa2c00985270416 0x49400084b1001e 0x332007c2af000a 0x1c040ab8147006e) (w 0x141c36880c30066 0x149c00183cf0276 0x82c00640158026 0x103c00a828b0002))) (q (q (w 0x4c29380ad024a 0x9040028003079e 0x1340c582af001e 0x361d78018800b) (w 0x1902007c0050e15 0x51c10f4015800a 0x6620787010e6e 0x141400a8137016e)) (q (w 0xa64006401b8a22 0x103c33486f10e02 0x114423d801b079e 0x3602685050a22) (w 0x1ac13082450561 0x6e0dd84670112 0x227c00d800d0d31 0x225c1268897009a))))) (q (q (q (q (w 0x1674381400d84fa 0x1294077401f8c5a 0x10942cd8535003e 0x82c288863103a2) (w 0x9ac0b4850504de 0x1894006800f02e6 0x3e250824d0942 0x340b785110031)) (q (w 0x6600a824d0a0a 0x1c0c35b82890a3d 0x12c426a85c70c5a 0xaac21287f70b26) (w 0x120c43b869f0686 0x1444000837b0c62 0x141400c846701da 0x540b4804d049a))) (q (q (w 0x225c007800d0026 0x1e64090400d8d32 0xf3a007c0cf023e 0x1e401540038006) (w 0x2d200ac00d0de6 0xa0445b86f102ae 0x4438b40198252 0x5400c808b0e5e)) (q (w 0x12c444f85050d6e 0x34001813b0a22 0x227a008c24d0002 0x3409d80110036) (w 0x149c0068007009a 0x94403540078026 0x1832006c467027e 0xe401d83cf014e)))) (q (q (q (w 0x144437880770c5a 0x1adc38081570e06 0x13428280010962 0x93444b8007113e) (w 0x5dc3244011912e 0x17425881410192 0x4e23384010002 0x4c03d80090019)) (q (w 0x227c008804d0802 0x9f41528007000a 0x14d40f1877a800b 0x1e14285690aaa) (w 0x1dda004c0050f81 0x153c2ab827103d2 0x5c3818563050a 0x82c2588231000a))) (q (q (w 0x1adc28287010002 0x3600084b10012 0x12c402480d10de5 0x1400680010023) (w 0x88400385be8027 0x92c0b8860d0e06 0x16cc08a86f0802b 0x5438184d7000e)) (q (w 0xc32487bb0496 0x1c0428284b10416 0x3400982af0962 0x40028023113e) (w 0x9340268231035e 0x361fc809e800f 0x4e00085050139 0x12c43798299013d))))))) (q (q (q (q (q (w 0x1400987bb1166 0x14442828007009a 0x1eea009c001113e 0x440094015800a) (w 0x1922008c0050002 0x428884b10016 0x1a7a005c505000a 0x83c0c381bd0906)) (q (w 0x111c16c800b02fe 0x8ac233805d042a 0x1341188005113e 0x2e00380110a0a) (w 0x119c02e82150395 0x2c09d889f0456 0x13400385050022 0x1e0008861049a))) (q (q (w 0x14da005c16b02cd 0x292008c1970322 0x30431940138db6 0x215200bc01d0ce6) (w 0x8ac008401982ca 0x6e42a801c8023 0x7601380c10149 0x9c0288161002d)) (q (w 0x215415481530222 0x1400d813b0a8e 0x5e00385270276 0x6e00280290c81) (w 0x73c0ef849700d5 0x119c12a8211010a 0x8e00384ac803f 0x79412b40278002)))) (q (q (q (w 0x22dc14c828304ea 0x1adc0ab87030de2 0x5443084b10a0a 0x740188001000a) (w 0x6c026802705c6 0x95a00ac00110d6 0x1bc42f3828503e2 0x141435b81570e06)) (q (w 0x1443087bb0962 0x16ec00a80310002 0x1c0200ac001002a 0x12c428286b7004a) (w 0x10cc1d6800910c2 0x6c0ba800106c6 0xf3a004c89f002a 0x634007860d00c6))) (q (q (w 0x159c316875b02d6 0x55c3818531078a 0x1bc42f3850503e2 0x1eec25886b70e02) (w 0x24018800110c2 0x6c44f8005002a 0x13417180128013 0x149c00d80bd0276)) (q (w 0x1bc2007c0070012 0x55c38185110cbe 0x12c428286b70c5a 0x4004800310c2) (w 0xaf433a4003801e 0xb62004c0bd018e 0x21dc0a4802107b2 0xb416084830a0a))))) (q (q (q (w 0x223423380110182 0x2c00280190012 0x9c05e8003113e 0x2232004c0010036) (w 0x4013800905c6 0x40411e40098036 0x144428382c10a6e 0x6c026800305c6)) (q (w 0x174083400b913e 0x1bc400683fd0de6 0x1adc31682830e06 0x21843dd84b10a0a) (w 0x8c23380050016 0xc0048001009a 0x1a0c0d94005913e 0x72c00f80c30192))) (q (w 0x1409d8527002e 0xc004804d08ce 0x93400d889f000e 0x144c152800110c2) (w 0x110c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h87 h95 h103 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2479627 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1226,Z2356,Z3919⟩,⟨(R u65 Z443 65),Z1500,(R u55 Z2716 55),Z4010⟩,⟨Z657,(R u98 Z1837 98),(R Z3123 u128 128),(R Z4112 u103 103)⟩,⟨Z818,(R u98 Z2145 98),Z3718,Z818⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),(R (R Z2456 u47 47) u64 64),Z3939⟩,⟨Z517,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),(R Z4029 u87 87)⟩,⟨Z722,(R u34 Z1924 34),(R (R Z3201 u61 61) u64 64),Z4131⟩,⟨(R u82 Z907 82),Z2211,Z3794,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3963 u87 87)⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z4061⟩,⟨Z780,(R u55 (R u7 Z1974 7) 55),Z3460,Z4154⟩,⟨(R u82 Z1009 82),Z2253,Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1433,(R (R Z2646 u119 119) u123 123),(R Z3982 u87 87)⟩,⟨Z613,(R u98 (R Z1745 u66 66) 98),Z3004,Z4093⟩,⟨Z796,Z2056,Z3613,Z796⟩,⟨Z1126,Z2275,Z3903,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2367,Z3925⟩,⟨(R u65 Z452 65),Z1510,Z2753,(R Z4017 u87 87)⟩,⟨Z667,Z1850,(R u127 (R u125 Z3154 125) 127),Z4116⟩,⟨Z822,(R u98 Z2157 98),Z3737,Z822⟩⟩,⟨⟨Z172,(R u82 Z1328 82),Z2474,Z3946⟩,⟨Z524,Z1644,(R u63 (R u55 Z2820 55) 63),(R Z4033 u87 87)⟩,⟨(R u7 Z726 7),(R u98 Z1942 98),Z3321,Z4136⟩,⟨Z922,(R (R Z2221 u111 111) u123 123),Z3823,Z922⟩⟩,⟨⟨(R Z270 u2 2),Z1398,(R u98 (R u82 Z2577 82) 98),(R Z3969 u103 103)⟩,⟨Z558,(R u98 (R u65 Z1695 65) 98),(R u125 Z2944 125),Z4070⟩,⟨Z784,Z2019,Z3467,Z4159⟩,⟨Z1038,Z2257,Z3875,Z1038⟩⟩,⟨⟨Z391,Z1440,Z2679,(R Z3993 u103 103)⟩,⟨Z618,Z1780,Z3017,Z4098⟩,⟨Z806,(R Z2060 u103 103),Z3619,Z806⟩,⟨(R u55 Z1142 55),(R (R Z2300 u47 47) u61 61),Z3907,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2374,Z3930⟩,⟨Z498,Z1529,Z2782,(R Z4021 u87 87)⟩,⟨Z671,Z1875,(R u127 (R u125 Z3164 125) 127),Z4121⟩,⟨(R u82 (R u65 Z859 65) 82),Z2166,Z3758,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1341,(R (R Z2485 u111 111) u128 128),Z3951⟩,⟨Z542,(R (R Z1655 u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),Z4046⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1949 98),Z3333,Z4140⟩,⟨(R Z966 u87 87),Z2230,Z3840,(R Z966 u87 87)⟩⟩,⟨⟨Z281,Z1413,Z2594,Z3974⟩,⟨Z565,(R u98 Z1731 98),(R u125 Z2957 125),(R Z4080 u103 103)⟩,⟨Z788,Z2028,Z3574,Z4163⟩,⟨(R u18 Z1095 18),Z2262,Z3881,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1469 u31 31) u61 61),Z2690,Z3998⟩,⟨Z634,(R Z1795 u103 103),(R (R Z3093 u59 59) u64 64),(R Z4104 u103 103)⟩,⟨Z810,Z2083,Z3635,Z810⟩,⟨Z1190,(R u125 Z2321 125),Z3911,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1282,Z2379,Z3935⟩,⟨(R Z510 u66 66),Z1541,Z2795,(R Z4025 u87 87)⟩,⟨Z715,Z1905,Z3177,Z4126⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2195 u47 47) u59 59),Z3763,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1369,Z2511,Z3957⟩,⟨Z547,Z1659,(R (R Z2909 u119 119) u128 128),Z4054⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u7 Z1962 7),Z3417,Z4148⟩,⟨(R u82 Z999 82),Z2240,Z3859,(R u82 Z999 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1426,Z2636,Z3978⟩,⟨Z598,(R u98 Z1737 98),Z2972,Z4086⟩,⟨Z792,Z2052,Z3591,Z792⟩,⟨(R u82 Z1115 82),Z2271,Z3898,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u125 Z1480 125),Z2699,Z4006⟩,⟨Z648,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R Z4108 u103 103)⟩,⟨Z814,Z2115,Z3661,Z814⟩,⟨Z1222,Z2332,Z3915,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1228,Z2357,Z3921⟩,⟨(R u65 Z446 65),Z1503,(R u125 Z2731 125),Z4012⟩,⟨Z658,(R u98 Z1838 98),(R u127 (R u125 Z3151 125) 127),(R Z4113 u103 103)⟩,⟨Z819,(R u98 Z2148 98),Z3719,Z819⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z518,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),(R Z4030 u87 87)⟩,⟨Z723,(R u98 Z1932 98),Z3221,Z4132⟩,⟨(R u82 Z910 82),(R (R Z2217 u111 111) u123 123),Z3800,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3965⟩,⟨Z555,(R u98 (R u65 Z1689 65) 98),(R (R Z2934 u59 59) u61 61),Z4063⟩,⟨Z781,Z2011,Z3462,Z4155⟩,⟨(R u82 Z1010 82),Z2254,Z3868,(R u82 Z1010 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1437,Z2647,Z3986⟩,⟨Z614,Z1751,Z3007,Z4094⟩,⟨Z797,Z2057,Z3614,Z797⟩,⟨Z1130,Z2276,Z3904,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2368,Z3927⟩,⟨(R Z484 u2 2),Z1516,Z2755,(R Z4018 u87 87)⟩,⟨Z668,Z1854,(R u127 (R u125 Z3161 125) 127),Z4117⟩,⟨Z823,(R u98 Z2158 98),Z3739,Z823⟩⟩,⟨⟨Z174,(R u82 Z1329 82),Z2479,Z3948⟩,⟨Z529,Z1649,(R u63 (R u55 Z2821 55) 63),(R Z4038 u103 103)⟩,⟨(R u7 Z735 7),(R u98 Z1943 98),Z3323,Z4137⟩,⟨Z952,(R (R Z2222 u111 111) u123 123),Z3833,Z952⟩⟩,⟨⟨Z275,Z1401,(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨Z559,(R u34 Z1719 34),(R u125 Z2945 125),Z4074⟩,⟨Z785,Z2020,Z3488,Z4160⟩,⟨Z1059,Z2258,Z3876,Z1059⟩⟩,⟨⟨Z399,Z1441,Z2680,(R Z3994 u103 103)⟩,⟨Z621,Z1781,Z3071,Z4100⟩,⟨Z807,Z2064,Z3620,Z807⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z2302 u47 47) u61 61),Z3908,(R u55 (R u7 Z1145 7) 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1267,Z2375,Z3931⟩,⟨Z501,Z1538,Z2783,(R (R Z4022 u87 87) u103 103)⟩,⟨Z694,Z1888,(R u127 (R u125 Z3165 125) 127),Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),Z2170,Z3759,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1363 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3952⟩,⟨Z543,(R (R Z1656 u95 95) u128 128),(R u55 Z2863 55),Z4049⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1950 98),Z3337,Z4142⟩,⟨(R u18 Z985 18),Z2233,Z3841,(R u18 Z985 18)⟩⟩,⟨⟨Z287,Z1421,Z2623,Z3975⟩,⟨Z587,(R u98 Z1732 98),(R Z2962 u123 123),Z4081⟩,⟨Z789,Z2031,Z3575,Z4164⟩,⟨(R u82 Z1103 82),Z2266,Z3895,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1470 u31 31) u61 61),Z2691,Z4000⟩,⟨Z645,(R u34 Z1800 34),(R (R Z3094 u59 59) u64 64),(R Z4105 u103 103)⟩,⟨Z811,Z2093,Z3639,Z811⟩,⟨Z1191,(R Z2324 u111 111),Z3912,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1286,Z2380,Z3936⟩,⟨Z512,Z1542,Z2801,(R Z4026 u87 87)⟩,⟨Z718,(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),Z4127⟩,⟨(R u82 Z901 82),(R (R Z2196 u47 47) u59 59),Z3764,(R u82 Z901 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1375,Z2525,Z3959⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4056⟩,⟨Z777,(R u55 Z1964 55),Z3439,Z4150⟩,⟨(R u82 Z1000 82),Z2242,Z3860,(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 Z304 7),Z1427,(R (R Z2641 u119 119) u123 123),Z3979⟩,⟨Z599,(R u98 Z1739 98),Z2994,Z4090⟩,⟨Z793,Z2053,Z3593,Z793⟩,⟨(R u82 Z1119 82),Z2272,Z3899,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u125 Z1483 125),Z2700,Z4007⟩,⟨Z650,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R Z4109 u103 103)⟩,⟨Z815,Z2117,Z3670,Z815⟩,⟨Z1223,Z2333,Z3916,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1229 u87 87),Z2359,(R Z3922 u87 87)⟩,⟨(R u65 Z447 65),Z1504,(R u125 Z2743 125),Z4014⟩,⟨Z659,(R u98 Z1839 98),(R u127 (R u125 Z3152 125) 127),Z4114⟩,⟨Z820,(R u98 Z2152 98),Z3733,Z820⟩⟩,⟨⟨Z141,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3942⟩,⟨Z519,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),(R Z4031 u87 87)⟩,⟨Z724,(R u98 Z1936 98),Z3317,Z4134⟩,⟨(R u82 Z912 82),(R Z2218 u111 111),Z3813,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3966⟩,⟨Z556,(R u98 (R u65 Z1692 65) 98),(R (R Z2935 u59 59) u61 61),Z4066⟩,⟨Z782,Z2013,Z3463,Z4157⟩,⟨(R u82 Z1011 82),Z2255,Z3873,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 Z320 7),Z1438,Z2670,Z3988⟩,⟨Z615,Z1764,Z3012,Z4095⟩,⟨Z804,(R Z2058 u103 103),Z3615,Z804⟩,⟨(R u55 Z1133 55),(R (R Z2297 u47 47) u61 61),Z3905,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1262,Z2369,(R Z3928 u103 103)⟩,⟨Z486,Z1527,Z2776,(R Z4019 u87 87)⟩,⟨Z669,Z1866,(R u127 (R u125 Z3162 125) 127),Z4119⟩,⟨Z825,(R u98 Z2160 98),Z3741,Z825⟩⟩,⟨⟨Z176,(R u82 Z1332 82),(R (R Z2482 u111 111) u128 128),(R Z3949 u103 103)⟩,⟨Z531,(R Z1653 u95 95),(R u63 (R u55 Z2823 55) 63),Z4040⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1944 98),Z3327,Z4138⟩,⟨Z963,Z2223,Z3835,Z963⟩⟩,⟨⟨Z276,Z1403,(R u98 (R u82 Z2586 82) 98),Z3971⟩,⟨Z560,(R u34 (R Z1729 u2 2) 34),(R u125 Z2955 125),Z4075⟩,⟨Z786,Z2021,Z3496,Z4161⟩,⟨(R Z1070 u87 87),Z2259,Z3878,(R Z1070 u87 87)⟩⟩,⟨⟨(R Z400 u71 71),Z1444,Z2681,Z3995⟩,⟨Z622,Z1792,Z3087,Z4102⟩,⟨Z808,Z2070,Z3632,Z808⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u125 Z2308 125),Z3909,(R u55 (R u7 Z1148 7) 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1274,Z2376,Z3933⟩,⟨(R Z506 u66 66),Z1539,Z2793,(R Z4023 u87 87)⟩,⟨Z695,(R Z1900 u103 103),(R u127 (R u125 Z3166 125) 127),Z4123⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2191 u47 47) u59 59),Z3760,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),(R Z2487 u128 128),Z3954⟩,⟨Z544,(R (R Z1657 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z4052⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1955,Z3339,Z4144⟩,⟨(R u82 Z997 82),Z2235,Z3854,(R u82 Z997 82)⟩⟩,⟨⟨Z288,Z1424,Z2624,Z3976⟩,⟨Z590,(R u98 Z1735 98),Z2965,Z4082⟩,⟨Z790,Z2034,Z3579,Z4165⟩,⟨(R u82 Z1113 82),Z2267,Z3896,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1471 u31 31) u61 61),Z2696,Z4004⟩,⟨Z646,(R u34 Z1810 34),(R (R Z3096 u59 59) u64 64),(R Z4106 u103 103)⟩,⟨Z812,Z2094,Z3641,Z812⟩,⟨Z1192,Z2329,Z3913,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1287,Z2435,Z3937⟩,⟨Z513,Z1546,Z2804,(R Z4027 u87 87)⟩,⟨Z720,(R u34 Z1911 34),(R (R Z3199 u61 61) u64 64),Z4128⟩,⟨(R u82 Z903 82),Z2200,Z3765,(R u82 Z903 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1381,Z2538,Z3960⟩,⟨Z550,(R u34 (R u1 Z1666 1) 34),Z2912,Z4058⟩,⟨Z778,(R u55 (R u7 Z1968 7) 55),Z3456,Z4152⟩,⟨(R u82 Z1007 82),Z2250,Z3861,(R u82 Z1007 82)⟩⟩,⟨⟨(R u7 Z307 7),Z1429,(R (R Z2642 u119 119) u123 123),Z3980⟩,⟨Z605,(R u98 Z1740 98),Z2995,Z4091⟩,⟨Z794,Z2054,Z3595,Z794⟩,⟨(R u82 Z1120 82),Z2273,(R Z3900 u87 87),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u125 Z1492 125),(R u55 Z2704 55),Z4008⟩,⟨Z652,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R Z4110 u103 103)⟩,⟨Z816,(R u34 Z2122 34),Z3691,Z816⟩,⟨Z1224,Z2339,Z3917,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1231 u87 87),Z2364,Z3924⟩,⟨(R u65 Z449 65),Z1509,(R Z2749 u119 119),Z4016⟩,⟨Z660,(R u98 Z1840 98),(R u127 (R u125 Z3153 125) 127),Z4115⟩,⟨Z821,(R u98 Z2154 98),Z3735,Z821⟩⟩,⟨⟨Z159,(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),(R Z3943 u87 87)⟩,⟨Z522,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),(R Z4032 u87 87)⟩,⟨Z725,(R u98 Z1938 98),Z3318,Z4135⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2219 u111 111) u123 123),Z3817,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R u34 (R u18 Z2561 18) 34),Z3968⟩,⟨Z557,(R u98 (R u65 Z1694 65) 98),(R u125 Z2943 125),(R Z4067 u103 103)⟩,⟨Z783,Z2016,Z3465,Z4158⟩,⟨Z1023,Z2256,Z3874,Z1023⟩⟩,⟨⟨Z353,Z1439,Z2678,Z3992⟩,⟨Z616,Z1769,Z3016,Z4096⟩,⟨Z805,(R Z2059 u103 103),Z3616,Z805⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z2299 u47 47) u61 61),(R Z3906 u103 103),(R u55 (R u7 Z1139 7) 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1264,Z2370,Z3929⟩,⟨Z497,Z1528,Z2781,(R Z4020 u87 87)⟩,⟨Z670,Z1867,(R u127 (R u125 Z3163 125) 127),Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3756,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z184,Z1337,(R (R Z2484 u111 111) u128 128),Z3950⟩,⟨Z539,(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2824 55) 63),Z4041⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1948 98),Z3328,Z4139⟩,⟨(R Z964 u87 87),Z2229,Z3837,(R Z964 u87 87)⟩⟩,⟨⟨Z277,Z1404,(R u98 (R u82 Z2587 82) 98),Z3972⟩,⟨Z564,(R u98 Z1730 98),(R u125 Z2956 125),(R Z4079 u103 103)⟩,⟨Z787,Z2025,Z3572,Z4162⟩,⟨(R u18 Z1094 18),Z2261,Z3879,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z401 u71 71),Z1446,Z2682,Z3996⟩,⟨Z628,(R Z1794 u103 103),(R (R Z3092 u59 59) u64 64),(R Z4103 u103 103)⟩,⟨Z809,Z2076,Z3633,Z809⟩,⟨Z1182,(R u125 Z2319 125),Z3910,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1277,Z2378,Z3934⟩,⟨(R Z509 u66 66),Z1540,Z2794,(R Z4024 u87 87)⟩,⟨Z714,(R Z1901 u103 103),(R u125 Z3175 125),Z4124⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2193 u47 47) u59 59),Z3762,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1367 u31 31) u59 59),Z2488,Z3956⟩,⟨Z545,(R Z1658 u128 128),(R (R Z2907 u119 119) u128 128),(R Z4053 u103 103)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u55 Z1961 55),Z3375,Z4146⟩,⟨(R u82 Z998 82),Z2236,Z3858,(R u82 Z998 82)⟩⟩,⟨⟨Z293,Z1425,Z2630,Z3977⟩,⟨Z594,(R u98 Z1736 98),Z2966,Z4084⟩,⟨Z791,Z2051,Z3589,Z4167⟩,⟨(R u82 Z1114 82),Z2268,Z3897,(R u82 Z1114 82)⟩⟩,⟨⟨Z405,(R (R Z1473 u31 31) u61 61),Z2697,Z4005⟩,⟨Z647,(R u98 Z1826 98),Z3111,(R Z4107 u103 103)⟩,⟨Z813,Z2106,Z3651,Z813⟩,⟨Z1202,Z2331,Z3914,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2448,Z3938⟩,⟨Z516,Z1551,Z2805,(R Z4028 u87 87)⟩,⟨Z721,(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),Z4129⟩,⟨(R u82 Z906 82),Z2205,Z3773,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1389 u95 95) u123 123),Z2539,Z3962⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),Z2922,Z4060⟩,⟨Z779,(R u55 Z1970 55),Z3458,Z4153⟩,⟨(R u82 Z1008 82),Z2252,Z3864,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1432,(R (R Z2645 u119 119) u123 123),(R Z3981 u87 87)⟩,⟨Z612,(R u98 Z1742 98),Z3003,Z4092⟩,⟨Z795,Z2055,Z3596,Z795⟩,⟨(R u82 Z1121 82),Z2274,Z3902,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1494 u95 95),Z2706,Z4009⟩,⟨Z656,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R Z4111 u103 103)⟩,⟨Z817,(R u34 Z2137 34),Z3716,Z817⟩,⟨Z1225,Z2345,Z3918,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
