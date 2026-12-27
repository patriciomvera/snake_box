import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 155655) (lf 136901614280857) (lf 194621209395299) (lf 3457383)) (node (lf 5570453523) (lf 14027399367) (lf 139104127639757) (lf 131951865233436)) (node (lf 85837127663781805736280084) (lf 132505178595533) (lf 66528306077753) (lf 85837127663781805736280084)) (node (lf 12684992683) (lf 118211661586583) (lf 3211559) (lf 12684992683))) (node (node (lf 13355901063) (lf 1024061) (lf 127558852591782) (lf 3457393)) (node (lf 954862087519248530) (lf 58829979607051) (lf 13577380161131920359472) (lf 136354072559706)) (node (lf 270365) (lf 63227757748243) (lf 68727329235005) (lf 270365)) (node (lf 11216124826914660876304) (lf 119311441666201) (lf 3522875) (lf 11216124826914660876304))) (node (node (lf 13624254603) (lf 1441222253261226016) (lf 136905372803241) (lf 3449251)) (node (lf 117657878806662) (lf 1053962173398212746) (lf 1666395641519685682) (lf 138555109113976)) (node (lf 15503532199) (lf 981902380739747986) (lf 8658067577) (lf 15503532199)) (node (lf 12081062034) (lf 120410684874907) (lf 3408207) (lf 12081062034))) (node (node (lf 1216014781417340934) (lf 127008023060679) (lf 1062978719843958954) (lf 1179664)) (node (lf 237595) (lf 1695823) (lf 13724936101522781667380) (lf 237595)) (node (lf 15637749897) (lf 16443449557) (lf 3547567) (lf 15637749897)) (node (lf 3825623063) (lf 139103053766813) (lf 3440987) (lf 3825623063)))) (node (node (node (lf 1204363) (lf 4094058539) (lf 16242262243) (lf 3342697)) (node (lf 12013723795) (lf 14564335817) (lf 139104396091565) (lf 1687630)) (node (lf 8117288054694580748428) (lf 132505178595473) (lf 13872528070710125068344) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 972895731106496662) (lf 3309867) (lf 12684992653))) (node (node (lf 92919001391241) (lf 8389107765) (lf 62129454243913) (lf 3391859)) (node (lf 5838675991) (lf 129206509478091) (lf 132506789224625) (lf 1966192)) (node (lf 88521223381137) (lf 12470512453668838203410) (lf 14020102025498287898684) (lf 88521223381137)) (node (lf 16174686377) (lf 977398781112287384) (lf 3440961) (lf 16174686377))) (node (node (lf 909820593553113227) (lf 1745097) (lf 1117020816129196200) (lf 3391869)) (node (lf 101715094462613) (lf 6241787981) (lf 134156727894194) (lf 101715094462613)) (node (lf 3288670247) (lf 1744981) (lf 1056889) (lf 3288670247)) (node (lf 12416622771) (lf 120960977551514) (lf 3162451) (lf 12416622771))) (node (node (lf 114910844559497) (lf 118211393151111) (lf 68727060930667) (lf 113259898847256)) (node (lf 221195) (lf 12322848423588720623686) (lf 136905641320629) (lf 221195)) (node (lf 7181000715) (lf 16443416725) (lf 3359007) (lf 7181000715)) (node (lf 170428060712982) (lf 995415378645057692) (lf 3244381) (lf 170428060712982)))) (node (node (node (lf 319495) (lf 172627352502314) (lf 1612345848116068390) (lf 3457387)) (node (lf 14161436819) (lf 15638012041) (lf 1080994218401956012) (lf 136353267253326)) (node (lf 8117414157133615890572) (lf 941365585509941392) (lf 136905574121688) (lf 8117414157133615890572)) (node (lf 1450151) (lf 66526426882133) (lf 3424567) (lf 1450151))) (node (node (lf 1138699) (lf 138551150149804) (lf 66528037642281) (lf 3178869)) (node (lf 188423) (lf 129206375243915) (lf 132506722107568) (lf 131956831289446)) (node (lf 1417385) (lf 133605361361107) (lf 139104597410012) (lf 1417385)) (node (lf 1080961228892078224) (lf 51133398278171) (lf 3195205) (lf 1080961228892078224))) (node (node (lf 112710479126669) (lf 56630151028807) (lf 1630362445917470762) (lf 3383707)) (node (lf 119307280507017) (lf 15906480331) (lf 2007157) (lf 119307280507017)) (node (lf 7046832169) (lf 6241853525) (lf 3195139) (lf 7046832169)) (node (lf 12685090997) (lf 68725718605909) (lf 3424599) (lf 12685090997))) (node (node (lf 936845489248239752) (lf 1035941177416278150) (lf 68727060930637) (lf 131951596797976)) (node (lf 6107127819) (lf 13960339658) (lf 139104933028021) (lf 6107127819)) (node (lf 128654404575370) (lf 48934106587159) (lf 3522847) (lf 128654404575370)) (node (lf 466985) (lf 778331) (lf 3162467) (lf 466985)))) (node (node (node (lf 4765048839) (lf 1548349) (lf 127008828350631) (lf 3244397)) (node (lf 86321931657363) (lf 58829979623499) (lf 62129722695729) (lf 1785946)) (node (lf 221207) (lf 63227757764691) (lf 1121530463204868280) (lf 221207)) (node (lf 7583703085) (lf 12691900403601361141784) (lf 3359035) (lf 7583703085))) (node (node (lf 2885902347) (lf 3825606689) (lf 132506789404841) (lf 3342709)) (node (lf 118207768879239) (lf 129207314768011) (lf 64329148555315) (lf 136355146301546)) (node (lf 1368103) (lf 120410953375891) (lf 1139544861982818492) (lf 1368103)) (node (lf 417811) (lf 12765570287955624935450) (lf 3375433) (lf 417811))) (node (node (lf 139271) (lf 56630151012359) (lf 130307900137643) (lf 3506559)) (node (lf 7969822190145161576596) (lf 14027432077) (lf 68727329415221) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 14832804051) (lf 3350935) (lf 12416589993)) (node (lf 16443220149) (lf 139103053766869) (lf 3211609) (lf 16443220149))) (node (node (lf 1204243) (lf 7047028807) (lf 13429788193594314162220) (lf 119857237147676)) (node (lf 119857237680274) (lf 62127843434573) (lf 1117027414004367540) (lf 119857237680274)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 3260709) (lf 7315234859)) (node (lf 8120639513) (lf 1859683) (lf 3342691) (lf 8120639513))))) (node (node (node (node (lf 141838208024582) (lf 136901614182553) (lf 133606435250403) (lf 3506535)) (node (lf 10403094675) (lf 14564270279) (lf 139104127639725) (lf 136349911810076)) (node (lf 103914386186381) (lf 114912858316945) (lf 66527500640313) (lf 103914386186381)) (node (lf 15906218155) (lf 118761685926086) (lf 3309863) (lf 15906218155))) (node (node (lf 13356032135) (lf 8389107765) (lf 127008761233574) (lf 3482023)) (node (lf 1237015) (lf 12175256455500821782538) (lf 132507057856721) (lf 138553095848026)) (node (lf 270361) (lf 63228026183699) (lf 14020102025498824900700) (lf 270361)) (node (lf 11879686289) (lf 136903762043033) (lf 3350935) (lf 11879686289))) (node (node (lf 11476885643) (lf 630857) (lf 132506789159081) (lf 3187075)) (node (lf 1253401) (lf 1679437) (lf 1666395090623021106) (lf 1253401)) (node (lf 127004935774343) (lf 1089988771796639890) (lf 8658067569) (lf 127004935774343)) (node (lf 1482805) (lf 120960977617098) (lf 3440975) (lf 1482805))) (node (node (lf 1187857) (lf 118210990497927) (lf 129758144315562) (lf 128652524994576)) (node (lf 6107144219) (lf 5436465227) (lf 13724936103172250435636) (lf 6107144219)) (node (lf 8560118009301034123400) (lf 14564368533) (lf 3383707) (lf 8560118009301034123400)) (node (lf 3422871575) (lf 139103053717661) (lf 3473755) (lf 3422871575)))) (node (node (node (lf 9799024774) (lf 4094058523) (lf 1892455) (lf 3359083)) (node (lf 14161207443) (lf 15638077641) (lf 132507057627309) (lf 126457662455886)) (node (lf 8117414157133615939732) (lf 132505178579089) (lf 13872528070709319761976) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 118761685827734) (lf 3326251) (lf 15906349229))) (node (node (lf 110511187435657) (lf 139100905971869) (lf 66527500755017) (lf 3424627)) (node (lf 5838675991) (lf 113813212455051) (lf 132506990739664) (lf 1982578)) (node (lf 10805805200) (lf 120410953392339) (lf 139104664527069) (lf 10805805200)) (node (lf 16174686353) (lf 1117012018828214424) (lf 3522881) (lf 16174686353))) (node (node (lf 86321394720907) (lf 1745101) (lf 1117024664621220008) (lf 3416479)) (node (lf 119307280507029) (lf 7315628109) (lf 134156727763122) (lf 119307280507029)) (node (lf 3825541159) (lf 5973385299) (lf 1056881) (lf 3825541159)) (node (lf 12685058227) (lf 990912328639266970) (lf 3293523) (lf 12685058227))) (node (node (lf 114910844690577) (lf 127007486173319) (lf 62129722712141) (lf 117657945423896)) (node (lf 6107127819) (lf 114912858300615) (lf 139104664576213) (lf 6107127819)) (node (lf 1342130966025822218) (lf 9003002018649834406036) (lf 3408159) (lf 1342130966025822218)) (node (lf 170427658059798) (lf 1135028616360984732) (lf 3342685) (lf 170427658059798)))) (node (node (node (lf 581639) (lf 172627352502298) (lf 1612345298024710182) (lf 3506539)) (node (lf 7748434236364146507923) (lf 8560262142083443769480) (lf 1135037413930401964) (lf 138552290541646)) (node (lf 2214813719) (lf 1080978823225868432) (lf 136905574121656) (lf 2214813719)) (node (lf 1400999) (lf 66526426882121) (lf 3473719) (lf 1400999))) (node (node (lf 221195) (lf 4094107697) (lf 13282196226605859799080) (lf 3228021)) (node (lf 5838659591) (lf 129207314800843) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 1482921) (lf 120410819158163) (lf 139104597409980) (lf 1482921)) (node (lf 1466419) (lf 50033349713947) (lf 3227973) (lf 1466419))) (node (node (lf 918828891648401546) (lf 56630687899719) (lf 1630362445917274154) (lf 3408255)) (node (lf 119307280490633) (lf 13758980237) (lf 68727597867123) (lf 119307280490633)) (node (lf 11879653543) (lf 7852466261) (lf 3227907) (lf 11879653543)) (node (lf 12416622741) (lf 68725718605901) (lf 3473751) (lf 12416622741))) (node (node (lf 936845490254913676) (lf 1035945575462789254) (lf 68727060930605) (lf 136349643374616)) (node (lf 120407060603027) (lf 13960339654) (lf 136905641074869) (lf 120407060603027)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3178789) (lf 1417261)) (node (lf 466969) (lf 6376054863) (lf 3228003) (lf 466969)))) (node (node (node (lf 11208302727) (lf 499765) (lf 127558852821190) (lf 3342701)) (node (lf 99516339658901) (lf 58829979639883) (lf 13577380161132188991568) (lf 126458467762266)) (node (lf 1288081172622163990) (lf 63228026200147) (lf 2072701) (lf 1288081172622163990)) (node (lf 3288670225) (lf 136903762043093) (lf 3391803) (lf 3288670225))) (node (node (lf 5033517067) (lf 1441222253529727024) (lf 136904835915977) (lf 3252619)) (node (lf 83573018345606) (lf 981897982156300426) (lf 63228563054643) (lf 138554169589866)) (node (lf 6912548903) (lf 133605092909203) (lf 1139544861982818492) (lf 6912548903)) (node (lf 942131) (lf 12765570287405265141786) (lf 3162443) (lf 942131))) (node (node (lf 647185) (lf 118211393167559) (lf 129207851638955) (lf 3539327)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 68727597867093) (lf 7969822190145161576584)) (node (lf 15637815465) (lf 16443416787) (lf 3449251) (lf 15637815465)) (node (lf 16443154581) (lf 121510733455517) (lf 3342681) (lf 16443154581))) (node (node (lf 3422740499) (lf 7047094345) (lf 139104396091627) (lf 1277980)) (node (lf 119857237680266) (lf 62127843434569) (lf 1135041812513849524) (lf 119857237680266)) (node (lf 7315267629) (lf 119311441748167) (lf 3309861) (lf 7315267629)) (node (lf 8120639541) (lf 63229100089443) (lf 3359079) (lf 8120639541))))) (node (node (node (node (lf 1138823) (lf 101716906541208) (lf 15705358563) (lf 3539303)) (node (lf 12013707411) (lf 15638012103) (lf 130307900154029) (lf 138548935098396)) (node (lf 121506572181645) (lf 132505178595529) (lf 13872528070710125199448) (lf 121506572181645)) (node (lf 12685025453) (lf 972895731106496662) (lf 3162411) (lf 12685025453))) (node (node (lf 84122371432583) (lf 8389107757) (lf 1908841) (lf 3506545)) (node (lf 47830433718291) (lf 12175328513094859710474) (lf 132507057856689) (lf 1884262)) (node (lf 270353) (lf 12470404365078758055954) (lf 14020102025498824900668) (lf 270353)) (node (lf 16174686381) (lf 136903762026649) (lf 3375425) (lf 16174686381))) (node (node (lf 13624369291) (lf 178126521466952) (lf 136904835670185) (lf 3219847)) (node (lf 31337759285257) (lf 6241755211) (lf 134706483716307) (lf 31337759285257)) (node (lf 15503515783) (lf 1089990970819895442) (lf 1056893) (lf 15503515783)) (node (lf 7852171315) (lf 990912328639266970) (lf 3490127) (lf 7852171315))) (node (node (lf 97316510998665) (lf 127007083520135) (lf 129207784521898) (lf 131951059927056)) (node (lf 221203) (lf 5436465223) (lf 139104933028083) (lf 221203)) (node (lf 1400875) (lf 16443482325) (lf 3244303) (lf 1400875)) (node (lf 170428060811302) (lf 139103053652125) (lf 3490139) (lf 170428060811302)))) (node (node (node (lf 1105927) (lf 3422904347) (lf 1612345848116297798) (lf 3391851)) (node (lf 12013756563) (lf 15638143177) (lf 1135039063399416012) (lf 128656685744206)) (node (lf 8117414157133615939724) (lf 132505178546321) (lf 136905641238745) (lf 8117414157133615939724)) (node (lf 15906218125) (lf 118211594469526) (lf 3211569) (lf 15906218125))) (node (node (lf 900812294115631238) (lf 139100905906333) (lf 66527500754985) (lf 3506547)) (node (lf 188435) (lf 129207314784459) (lf 132506990739632) (lf 2031736)) (node (lf 10805772432) (lf 133605092925651) (lf 139104664395965) (lf 10805772432)) (node (lf 132503030833297) (lf 1794139) (lf 3547567) (lf 132503030833297))) (node (node (lf 112709673787531) (lf 14228750536) (lf 1925227) (lf 3539325)) (node (lf 101715631349911) (lf 14027432139) (lf 1099011914909499570) (lf 101715631349911)) (node (lf 7046766631) (lf 6241820755) (lf 3162371) (lf 7046766631)) (node (lf 12148170901) (lf 120410617757850) (lf 3342675) (lf 12148170901))) (node (node (lf 792721505079361672) (lf 127008023044231) (lf 62129722712109) (lf 119856968712216)) (node (lf 745499) (lf 114363102478534) (lf 139104664576181) (lf 745499)) (node (lf 15772000427) (lf 1761367) (lf 3440927) (lf 15772000427)) (node (lf 1515577) (lf 6376087639) (lf 3318163) (lf 1515577)))) (node (node (node (lf 2617434119) (lf 172627352436762) (lf 128108608643271) (lf 3539307)) (node (lf 29139004497941) (lf 1663051) (lf 1135039063399170220) (lf 119861129461846)) (node (lf 270363) (lf 1728595) (lf 136905573990584) (lf 270363)) (node (lf 11812552870) (lf 66526426882073) (lf 3506487) (lf 11812552870))) (node (node (lf 352267) (lf 4094107681) (lf 136905372803303) (lf 3277173)) (node (lf 712727) (lf 120410416439435) (lf 1990771) (lf 138553901154406)) (node (lf 1482925) (lf 133604958691475) (lf 139104597278908) (lf 1482925)) (node (lf 434227) (lf 12765570287955625001034) (lf 3293509) (lf 434227))) (node (node (lf 918828892453707914) (lf 56630687948871) (lf 1630361895557480490) (lf 3441023)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 66528306159701) (lf 6789122479188201341064)) (node (lf 12416524455) (lf 7852499029) (lf 3293443) (lf 12416524455)) (node (lf 16443187381) (lf 12839352759550854397980) (lf 3490135) (lf 16443187381))) (node (node (lf 936845490254913672) (lf 1646665) (lf 13429734148749316948012) (lf 138548666662936)) (node (lf 120407060603019) (lf 13893189830) (lf 139104664330421) (lf 120407060603019)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 3195173) (lf 3288703019)) (node (lf 991289) (lf 778327) (lf 3260771) (lf 991289)))) (node (node (node (lf 13355786375) (lf 499757) (lf 127558852821158) (lf 3285391)) (node (lf 117108525703317) (lf 50033081278475) (lf 13577380161132188991536) (lf 128657491050586)) (node (lf 1318945) (lf 63228026216531) (lf 68727329366109) (lf 1318945)) (node (lf 7583703081) (lf 119311441764505) (lf 3473723) (lf 7583703081))) (node (node (lf 10403029131) (lf 1441222253529727008) (lf 136904835915945) (lf 3375481)) (node (lf 117657945956498) (lf 1053955576194228362) (lf 1666395641519816786) (lf 136355548954736)) (node (lf 6912532487) (lf 133605361344659) (lf 1056863) (lf 6912532487)) (node (lf 7717937171) (lf 121510733439179) (lf 3244363) (lf 7717937171))) (node (node (lf 647179) (lf 127007486189767) (lf 129758144512202) (lf 113259361976336)) (node (lf 7969822190145161560200) (lf 15906480269) (lf 68727597867061) (lf 7969822190145161560200)) (node (lf 12416524425) (lf 14295916693) (lf 3482023) (lf 12416524425)) (node (lf 9002857885867424759956) (lf 139103053766861) (lf 3359067) (lf 9002857885867424759956))) (node (node (lf 5570224147) (lf 7047159881) (lf 132507057873101) (lf 126454307012636)) (node (lf 119857170497674) (lf 44535523123217) (lf 1135043461982617780) (lf 119857170497674)) (node (lf 7315365933) (lf 119311441748119) (lf 3326245) (lf 7315365933)) (node (lf 8120639529) (lf 194620672491619) (lf 3408231) (lf 8120639529))))) (node (node (node (node (lf 1204359) (lf 136351858458792) (lf 16242229475) (lf 3178857)) (node (lf 10403111059) (lf 13490512009) (lf 139104396091597) (lf 119860592590926)) (node (lf 6936696433977169445004) (lf 114912858284177) (lf 13872528070710125199416) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 118761685926038) (lf 3244331) (lf 15906250925))) (node (node (lf 110511187370119) (lf 8389107741) (lf 66528037642343) (lf 3359091)) (node (lf 204823) (lf 120410416455883) (lf 132507057660081) (lf 1917034)) (node (lf 2214830105) (lf 12470512451469814947858) (lf 14020102025498824769596) (lf 2214830105)) (node (lf 11879653521) (lf 136903761928345) (lf 3408193) (lf 11879653521))) (node (node (lf 13624500363) (lf 1679561) (lf 1080992019110232232) (lf 3375485)) (node (lf 84122774184073) (lf 7315497035) (lf 134156727894226) (lf 84122774184073)) (node (lf 126455112851590) (lf 1089990970954113170) (lf 8658034801) (lf 126455112851590)) (node (lf 7852204085) (lf 120960977617050) (lf 3244369) (lf 7852204085))) (node (node (lf 114909770817677) (lf 127008023109831) (lf 1941613) (lf 138548129792016)) (node (lf 6107127827) (lf 5302214727) (lf 136905641320661) (lf 6107127827)) (node (lf 7181017131) (lf 14832803989) (lf 3375389) (lf 7181017131)) (node (lf 170428060811286) (lf 1135028616763703500) (lf 3539291) (lf 170428060811286)))) (node (node (node (lf 188423) (lf 1414163271698956314) (lf 1612345848116297766) (lf 3441003)) (node (lf 14161240211) (lf 14564270217) (lf 1135039063399415980) (lf 131955220676686)) (node (lf 8117414155484147122316) (lf 1080978823360118984) (lf 136905641238713) (lf 8117414155484147122316)) (node (lf 1450155) (lf 1777753) (lf 3359031) (lf 1450155))) (node (node (lf 900812294652502150) (lf 103915929829532) (lf 66528037642313) (lf 3539315)) (node (lf 5838659603) (lf 120410282221707) (lf 132506990543024) (lf 2064508)) (node (lf 160532187676712) (lf 118211795902611) (lf 139104127525053) (lf 160532187676712)) (node (lf 132503030800529) (lf 51133398278219) (lf 3178821) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 1630279) (lf 1630362445917470794) (lf 3359103)) (node (lf 101715094462601) (lf 14832738507) (lf 133605831098546) (lf 101715094462601)) (node (lf 3825606697) (lf 7852433491) (lf 3187075) (lf 3825606697)) (node (lf 16443154611) (lf 1810525) (lf 3359063) (lf 16443154611))) (node (node (lf 936836693155217544) (lf 963883583378350214) (lf 68726792478765) (lf 1245208)) (node (lf 6107127827) (lf 114363102478534) (lf 139104933028053) (lf 6107127827)) (node (lf 15771984011) (lf 48934106587207) (lf 3490079) (lf 15771984011)) (node (lf 466997) (lf 6376087631) (lf 3514795) (lf 466997)))) (node (node (node (lf 4764917767) (lf 172626681348122) (lf 128108608413863) (lf 3178861)) (node (lf 46731190542357) (lf 50033081294923) (lf 1974385) (lf 1753174)) (node (lf 270359) (lf 50033618231379) (lf 136904768684216) (lf 270359)) (node (lf 1450033) (lf 12691760790363645214744) (lf 3522871) (lf 1450033))) (node (node (lf 614411) (lf 4094042145) (lf 132506789404873) (lf 3309941)) (node (lf 118207768879251) (lf 129206509461643) (lf 64329148555347) (lf 131957099724906)) (node (lf 12081004712) (lf 133605361377491) (lf 139104060407996) (lf 12081004712)) (node (lf 7717953587) (lf 12765570287955625000986) (lf 3342661) (lf 7717953587))) (node (node (lf 139275) (lf 47834057990151) (lf 130307900334283) (lf 3473791)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 66528306159669) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 14564368595) (lf 3326211) (lf 15637749927)) (node (lf 12685058197) (lf 12839492372788570325020) (lf 3539287) (lf 12685058197))) (node (node (lf 7674638256168252833928) (lf 5973286983) (lf 13429788191944845393964) (lf 113260167282716)) (node (lf 85772310036618) (lf 1712209) (lf 1135043461982863540) (lf 85772310036618)) (node (lf 4094009387) (lf 12617996333166656798742) (lf 3227941) (lf 4094009387)) (node (lf 8120639529) (lf 778319) (lf 3309923) (lf 8120639529)))) (node (node (node (lf 11208417415) (lf 499741) (lf 1044962122311188646) (lf 3375473)) (node (lf 810733705035423890) (lf 58829174300683) (lf 13577380161132188794928) (lf 131956025983066)) (node (lf 2214830097) (lf 50033618214931) (lf 68727329366077) (lf 2214830097)) (node (lf 7583703057) (lf 136903762043081) (lf 3506491) (lf 7583703057))) (node (node (lf 11476770955) (lf 1441222253529661472) (lf 136905372803273) (lf 3424633)) (node (lf 117657945956486) (lf 1053962173263995018) (lf 1666395641519816754) (lf 138554572243056)) (node (lf 1324114368224616454) (lf 1089990970954121427) (lf 25636634718) (lf 1324114368224616454)) (node (lf 133602810945683) (lf 121510733373595) (lf 3342667) (lf 133602810945683))) (node (node (lf 647175) (lf 113812943986823) (lf 129758144512170) (lf 117657408552976)) (node (lf 1269787) (lf 8707854109071898132620) (lf 13724918087124272185396) (lf 1269787)) (node (lf 15637881001) (lf 14832836821) (lf 3514795) (lf 15637881001)) (node (lf 3825623079) (lf 121510733389981) (lf 3391835) (lf 3825623079))) (node (node (lf 5570256915) (lf 99135754527527676485877768) (lf 132507057873069) (lf 128653330300956)) (node (lf 1286173) (lf 12396576851988690042896) (lf 2039929) (lf 1286173)) (node (lf 11879686315) (lf 119311441649815) (lf 3162407) (lf 11879686315)) (node (lf 8120639513) (lf 194621209362531) (lf 3424615) (lf 8120639513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc2361c2890499 0x17ea362c2f50502 0x19442b446c78ca2 0x109c35645698b4a) (w 0x19442d246c98d4a 0x1b36076811a8d97 0x16aa367c30305e1 0x190431f45ab8ac2)) (q (w 0x100c20d45a98b52 0x1b461d0824c8c7f 0x1a6a369c4270a09 0x193c29f46d581da) (w 0x194431e45638ac6 0x1b66328864e8daf 0x15ea2ccc6510b31 0x91409785b50bda))) (q (q (w 0x1b762ae86008db7 0x1b6431e46df8826 0x1b4c370c53f0db3 0x1b5e36b858e8dc7) (w 0xbd2372c2b30785 0x55c22546e78702 0x1bae13482f48dd3 0xbcc376c2cd0d85)) (q (w 0x1bc616682f28ddf 0x932379c6510c3d 0x15c237ac303060e 0x18ec30c46f78ac2) (w 0x11de12284770b66 0x196a37cc6590a7d 0x15c62b8853f0ac2 0xe2a37dc21f0d01)))) (q (q (q (w 0x1bbc17a46fd8172 0x1bfe15a82f48ddf 0x1982380c3f10d31 0x140c2504703824a) (w 0x1c160fa81e48a07 0x17ea383c2210475 0x7022fdc49b0de6 0x60c29946f38392)) (q (w 0x16642d247098302 0x1c3623d84aa8e17 0x17a4387c63b0b65 0xf561ea8711848a) (w 0x132a389c3a30a2d 0x11ec22e471589ca 0x1c6621f85108e2f 0x16422e2c5ef0b89))) (q (q (w 0x192c2d3455b8ab6 0x3d400545918c92 0x177238ec0f30e37 0x157c2cf45dd8ca2) (w 0x166e325859a8e3f 0x1c7c2f247218ad6 0x1c8e2a286ae8e3f 0xbb2392c3e10d5d)) (q (w 0x195429f472784ce 0x1b461ce86d08cab 0x3e607d800901f1 0x142207dc6510b1d) (w 0x3ec2d2458f8b52 0x1cae2af85948e53 0x15b42e8c6410ba1 0x173a397c3770e5b))))) (q (q (q (q (w 0x15b22e7c63d0ca2 0xf74126456d8ab6 0x1cce32586488e63 0x14522afc55f0add) (w 0x7d4356456f8746 0x1cde2d782448e6b 0x156609785590af9 0x14522bec08b078d)) (q (w 0x1394264473989ca 0x1cf6201845e8e77 0xbca39fc64b0bbd 0x96c179474184ce) (w 0x1d1627285108e87 0x12ba3a3c5470d59 0x15243564749890e 0x50421c84208e97))) (q (q (w 0x1d3e15a83c28e9b 0x1d46110821f0d09 0x14fc11f86cb0c9d 0x1b2e21384108c9f) (w 0x1a9a3a9c3f50d2d 0x1d5e355875587f6 0xaa40b6848508c1 0xe74197838688c3)) (q (w 0x12b41458448865f 0x17bc32c4485895e 0x1d1e3a386a88cb3 0x1d66144828d0961) (w 0x10223adc55d0c41 0xa4a3aec04508c6 0x1d86182875f886e 0x1d8e0c0818b08c5)))) (q (q (q (w 0x1d96124824b0625 0x18f4305c6510c15 0x1da613582f28ecf 0x18aa3b5c3150799) (w 0xfc036476d8c82 0x189e3288626807f 0x81a328c26905e5 0x8f23b7c131026a)) (q (w 0x191a2c8c5270b22 0xa4a305c44f0c16 0x1c2c109477182be 0x190c2a64773847a) (w 0x4bc00185730eeb 0x18a632586288eef 0xb2050c3630141 0x7d435c4363851e))) (q (q (w 0x153c2a680028ef3 0x153e14082728a9b 0x142a3bdc02105e5 0xbc23bec1e90dae) (w 0x19ca2a7c2f50a9e 0x8523bfc1f303ea 0xa9c17a47818e16 0x1e16182824c8f07)) (q (w 0x1baa2b0c5610b41 0x166432345a18566 0x15762ae85928f0f 0x11923c4c2b705e9) (w 0xbd23c5c043008a 0xa2c188478d8566 0x117a3c7c4ad095e 0xfdc344479188f6)))))) (q (q (q (q (q (w 0x1e4e38082b307ef 0x1dce29e821f0ee5 0x1e5626882190a69 0x1dca3cbc47b0a61) (w 0xf6439847738376 0x13e23ccc3c30e63 0x190c2b9479b86c2 0x18422e4c12f0b92)) (q (w 0x764298479d8c46 0x1574300479f8a6e 0x18060dd82128abb 0x18323d0c4670a61) (w 0xd6c1a1460d8c96 0x1e9618282f28f47 0x11523d3c4a70921 0x190430747a987f6))) (q (q (w 0x18ae25e844f0c56 0x12aa3d5c5610421 0xd9429b47ad886e 0x16ee32185ba8f5f) (w 0x142a3d8c2b30799 0x11a429447b3884a 0x1ede12e82f28f6b 0x17fa3dcc3370799)) (q (w 0x99c17a45ff8c82 0x1eee12d824c8c83 0x1ef600f80230719 0xbb23dfc35f0499) (w 0xb543dd47c184b6 0x4d40d847c385ea 0x12bc0ad84488363 0xd8412647c58956)))) (q (q (q (w 0x1f26134838c8f8f 0x1f2e126835f078d 0x9323e6c2830499 0x75427d47cf86b2) (w 0xbc23e8c5110a2e 0x57c22347d3808a 0x14a23eac5110a2a 0xbca305c53d0c16)) (q (w 0x1dd42d747d78506 0x1dda2d7c2450006 0x13f23bac1b50372 0x14b629687d983b2) (w 0x14c23edc2190a6d 0xd5c1e147dd86c2 0x1f86141826e8fbf 0x1bf23f1c337070d))) (q (q (w 0xd9426346fd8da2 0x1f9e19883c70fcb 0x14523f4c2b305d9 0xe1a3f5c51102be) (w 0xf1a3f6c38d0506 0x101a3f7c3cd059e 0x192c2b547f18832 0x14fc36c85088ad7)) (q (w 0x1fce39f86528db3 0x16ba3fac53f076a 0x108214ec297053a 0x131a3fbc28b0502) (w 0x1c8410a47f98806 0xf0c02282bc8e43 0x62c09b47fb878e 0x14543f5853103a2))))) (q (q (q (q (w 0x15242c7823c8ffb 0x115410684c28b1f 0xe041bf836a8fff 0x200e234844e9003) (w 0x201600e8287005d 0x10d4258480782ba 0x15ae2b585de9013 0x177e07683b90d9a)) (q (w 0xbfc122870f0b8d 0xc7c18b85ae85ff 0x195e32b853e8b8f 0x17bc37c470f8c46) (w 0x188c2f1480b8bca 0xa6c22a83b50c22 0x1846070811a8bc7 0xb2311c2670719))) (q (q (w 0x120422e415d82ba 0x132a407c2a9101b 0x1cac2ea48118366 0x1344408472b83ce) (w 0x204e2b681e69023 0x2d4397c72f0235 0x205e0258048902b 0xddc29f86590ba9)) (q (w 0x20662b886cc8cb3 0x194a40dc6530a7d 0x192629f86490c96 0x16dc12245238a46) (w 0x192e32385248b6f 0x10322b8c5710235 0x128c28845fb8bf6 0x17562f785d48ca7)))) (q (q (q (w 0x196a32cc0b50cb1 0x14fc10b881d8ac2 0x84c3c38528903f 0x16b42cb4821844e) (w 0x14fc0f3865b0b2f 0xe0c01083868b5b 0x208c13883829047 0x18863878620904b)) (q (w 0x2d408d470f8936 0x20a6213840c904f 0x10f420e81550a2d 0x1ff63fe85349057) (w 0x9ba2d9c5b30489 0x106c416c41d0046 0x20c61358422905f 0x1ba620d86e90845))) (q (q (w 0xbc2419c4350a21 0x13942984835856e 0x20e60088412906f 0xee241dc3f90819) (w 0x16d4122483d81da 0x20fe15683c28b6b 0x131c26781cf09f9 0x1b86370850a89fb)) (q (w 0xbc223bc17b08ed 0x10ca420c2a90602 0x5362068413029a 0x1452421c8410499) (w 0x17bc2f24845874a 0x17be40e853e8bcb 0x79a40ec4250819 0x2741b54847816a))))))) (q (q (q (q (q (q (w 0x17be2f782129093 0xaea425c3d90a61 0x213622f845d008e 0x1fce29f87f3076d) (w 0xe0a427c25505d1 0x10d4255485184ce 0x14b61b2852c90a7 0x1b4a42ac54b0d51)) (q (w 0x2dc19746d38a8e 0x1d8612e8760865f 0xa366c3f10d99 0x155c00145558aaa) (w 0x15462a880028aaf 0x4ba001c5530005 0x15d409745538ae6 0x15d62bb812e8ae7))) (q (q (w 0x4ba2bbc579025d 0x16c4122412f8af6 0x9fe2dc827e848b 0x17c229fc65b0a7d) (w 0x190c2bf45798c86 0x15fe32185848af7 0x15ca2a8c6450aa1 0x191412245738c8a)) (q (w 0x161631d85f2848b 0xa2d8c63b0c65 0x18ec2ba40038c76 0x16ce31d85b28aeb) (w 0x15da2dcc61d0be9 0x17b42e545778c3a 0x15562f685548b97 0x162a2dac5ed0b69)))) (q (q (q (w 0x168c2ab458b8b46 0x168e16b87a68aaf 0x209a2f6c5450e0d 0xfc42ef45f187ea) (w 0x17ce021875c8bbf 0x16d22fac3f50cb1 0xd0230ec3930722 0x18ce048800b04da)) (q (w 0x170231dc29b109d 0x8cc28346438e7e 0x18f424e85250c8b 0x206c2b1875b0e66) (w 0xb3c17846598cae 0x1c1e10f823c8cb7 0x1d761a080910991 0x1f123d3c2db095d))) (q (q (w 0x158c2d24827890e 0x127e310849e909f 0x84a42bc2210425 0x1f9242cc21f01c2) (w 0xd6c26747e586b2 0x61c249485b8992 0x124242ec4ab0962 0x20ca42fc5350316)) (q (w 0xcb4428486189ce 0x21961fc844e90c7 0x17e2433c84f0481 0x16a428545f98aae) (w 0x12ac0cb84250482 0x155c2e64869895e 0x21b618a84ca90d7 0x59c36d486f8366))))) (q (q (q (q (w 0x1e1e3c3821490e3 0xf1a24fc469093d 0x180a439c0df062a 0x10341da88758bca) (w 0x8f243bc29b04aa 0x9cc179484f909e 0x21ee15f8879800a 0x60c24a487d85e2)) (q (w 0x220622e846510ff 0x2132395c1bb0e55 0x1e742e9488388f6 0x9541fd8373089e) (w 0x200a442c31d0536 0x134c1fd86d30ece 0x11cc23886da8ecf 0x217e42f853088e7))) (q (q (w 0x13bc298488789de 0x220615988809113 0x7b4445c4d10a29 0x223e0ec8536911b) (w 0x1782448c1d909f1 0x109425545e18eda 0x14c444885369127 0x2256167845c9123)) (q (w 0x1fd2432c46710c9 0xf9412647f58536 0xcb4424489787c6 0xd7c3ee489989d6) (w 0xd1244dc8910fbb 0x22761c583830116 0x186423a489f84c2 0x228e21b841a9143)))) (q (q (q (w 0x92444f48a584c2 0x229e130841a913f 0x2132130c2610715 0xa0425548a9848e) (w 0xa2c25648ab850a 0x172c2fb48ad895e 0x13f2193c3ff064e 0x100c22e44fd8806)) (q (w 0x142c0e384e08b97 0x13ac19684c6915f 0x22be45785049163 0x1fea459c4ed0991) (w 0xba245ac47b090e 0xf2245bc2c9058a 0xc9245cc0f50572 0xc9625f84bd0102))) (q (q (w 0x22ee23e82ad08b9 0x1ba45ec0b90719 0xb2c23b48bf85a6 0x11de213849b0942) (w 0x230616582c5089d 0x1072461c0f50f71 0x1032462c423050a 0xb3c42648939126)) (q (w 0xe2a463c4030b96 0x22ac1c148c984da 0xa24146870c9197 0x232e23d88cb119b) (w 0xd0a467c5a50481 0x193a468c3c9011e 0x2cc14e464f8442 0x234e12a8372853b)))))) (q (q (q (q (q (w 0x11cc0fe819d0475 0x14a429384dd09b6 0xbe4238849a91ab 0x91c21b885c91af) (w 0x236e243889091b3 0x2404782bd0791 0x8f215ec7fb0686 0x18e23cac6d90f2a)) (q (w 0xf6c12648dd8ab2 0xb6c43f48df87be 0x5aa43fc45d08ca 0x1ca2c3c5750b0e) (w 0x121c29848e18312 0x7b41c7851491c7 0x239e23e845c91cb 0x932474c43f0499))) (q (q (w 0x106a475c39f0736 0x10ec45348ed8876 0x106c141882e914f 0xe9c1d2824c91df) (w 0x23c61b287d0874f 0x1b0a479c4351066 0x1f42361c35f05aa 0x8f247ac249087e)) (q (w 0x22361108527111a 0x8f2468c8d10785 0x3cc1e348f78442 0x23ee110823e91f3) (w 0x4fa406c2ad1019 0xa2c3e845818b02 0x1db425e48fd8492 0x8b429b48ff8caa)))) (q (q (q (w 0x145a481c4831203 0x11ec22084ad02b2 0x111c09984fa920b 0x242608e806e920f) (w 0x20da469c31d11a5 0x6b4259490b8e62 0x236614488d8921b 0x702487c18b0a69)) (q (w 0x144c26581c9011a 0xb6c16883c29223 0x24561ee88369227 0x245e19b891311d5) (w 0x245248cc2d50499 0x1b248ac8eb122e 0x12242994917809e 0x93424388369237))) (q (q (w 0x247e1988731123b 0x229a3aec75d098d 0xacc17849218806 0x249623e824c9247) (w 0x1b92493c2670835 0xdec377492986ae 0x24b615388d09257 0x24be0d085730b19)) (q (w 0x24c612484ef0fa9 0xa92499c35b0499 0x138a2ddc7370b76 0x24d625e84c3038a) (w 0x24de1b2835b0dc9 0x24b2443c8870499 0x2224126492d8496 0x237c1e448898e62))))) (q (q (q (q (w 0x92412d889c9273 0x24a61af89289277 0x149a473c2a911cd 0x9241f4493d89a6) (w 0x6640ce8558927f 0x10b409d840e9283 0x251614282f29287 0x16d62da863709bd)) (q (w 0x131a4a3c2cf0f7d 0xaa4367494989ce 0x1c9c16884aa9297 0xbc24a6c301086a) (w 0xc043c2494f85a2 0xc1421f885c8f0b 0xc143e04951849a 0x23343ee824c8f83))) (q (q (w 0x564258495388f6 0x255e14186ee92ab 0x16024acc0b50d99 0x72c0e045818292) (w 0x1f3e16787ce92b7 0x21724aec435124d 0x93c153840d084a 0xbd24afc2f305e2)) (q (w 0x5a422a496184d6 0x23e619e88f892c7 0x188a4b2c3570689 0x1ba24b3c08f010e) (w 0x236a4b4c41b051a 0x80c28b48db8496 0x974476496b887a 0x25b616b824c91db)))) (q (q (q (w 0xdd24b7c25f05e5 0xc741b94971863a 0x163e269858e92e7 0x14524bac52b0a21) (w 0x29c2ef497789e2 0x14c436185108bbf 0x25ee286853092f3 0x8524bec4ed0a65)) (q (w 0xb6c255497f8ac2 0x196c1264981849a 0x15762ae840c9307 0x25ee243897b0955) (w 0x261612683570ff5 0x13ea4c3c5550c6d 0xb4c029498986c2 0x262e07183b685a7))) (q (q (w 0x2a4c6c7350a0d 0x11924c7c01f0116 0xc0c15f49918806 0xd5c377499385ea) (w 0x1f2413489958716 0x163402d81a08f93 0x3a42ab41a18ae6 0x8a411e457381ca)) (q (w 0x1e0447d422983f6 0xc2c3a4458d8442 0x201c0b085168e93 0xd5c2634781900a) (w 0x201e201880586c2 0x106c2048911078d 0xd5c1a04911886a 0x266616b8462932f)))))))) (q (q (q (q (q (q (q (w 0xf0a3f8c4b50fe1 0x13324cdc3c9011e 0xafc17844cd837e 0x267e1158534933b) (w 0xafa4d0c1410839 0x20c08849a3859a 0x55c0a34083821a 0x269e146824c934b)) (q (w 0x26a6201880711de 0x14a4d5c185095d 0x26b6084810b0312 0x9340b282db08c5) (w 0xd8410a86e50f26 0x133c2658599080a 0x1dcc11e86ab0b4a 0x259c04680df0a7a))) (q (q (w 0x21c1c6825b070e 0x4843a983f70672 0x1c04079867b043e 0x1cd41d1866e8ee7) (w 0xe1c3b989af83e6 0x1d4c3808339010e 0x26c617883f68ee7 0x118c29381650f0d)) (q (w 0x1f723c3c40509a2 0x21c00549b388ce 0x224a4dbc3c5136b 0x1cc41e348938dba) (w 0x1d4c37589b69373 0x1bae361870107ee 0x1f52478c8f10a21 0xbb2483c7d1120e)))) (q (q (q (w 0xb5c41a49b7860a 0x9a412d800b049a 0x1e4c1fb845d0ea6 0x1fa436183829377) (w 0x96c3cc49bd8dca 0x26ec17a49bf937a 0xce419b832b080e 0xfdc3a98793137e)) (q (w 0xbd41fb49bf8e02 0x270e0a381949383 0x27161178131030a 0x271e1c1898f0715) (w 0x108c21281390ef9 0x18f43d9477d8836 0x79c3de80fb0842 0x132c0d980890016))) (q (q (w 0x1ab40fc877d0812 0xe741b0839b0cde 0xe3c05189bd0a7a 0x1c0413388510dfe) (w 0x1bbc1fb87530c46 0xfdc3a9826710a2 0xe3437582ec8efb 0x1c043a983830dfe)) (q (w 0x6ec0f342ed87ee 0x1ab40fc80a30dd7 0x1b44337838d11d6 0x1c041fb82ed054e) (w 0x1aba37fc7530706 0x142423384d30fba 0x3ec3ce863d089e 0x1bfc1c7853d0b26))))) (q (q (q (q (w 0x1ab40fc82950d4e 0xa9c368866f11d6 0x1d5c355838305da 0x1d4c1fb8701137a) (w 0xfdc377877d0d4a 0x1bba07dc7530706 0xe0c20280fb100a 0x1c041fb8753137a)) (q (w 0x89c3c340fb8efa 0x2c04684cf0996 0xb5446f87d30cf6 0xf0c06f86af079e) (w 0xa9c3f789130f32 0x96c134877d0a7a 0x1c043a983f701f6 0x118c233882085db))) (q (q (w 0x21c0d9800b0086 0xe1c26580df0cf6 0x1ee435783cf07b6 0x26fc3728929126e) (w 0x9a43be853d0f26 0x96c176824d0e02 0x14263a983f701f6 0xe1c044874f0015)) (q (w 0x1014402885b0fca 0x1c04176824d0a12 0x3ec12d82690efa 0x1aa2176c75307ee) (w 0x167423486dd12be 0x6ec11382130c16 0x1aac38083f701c2 0x1abc35287570d4e)))) (q (q (q (w 0x21c1e6829505d6 0xd7c1ed83870cf6 0xbb412d83cf0e62 0x3ec134800b0efa) (w 0x14263a9870107ee 0x1c042848773078d 0x1d4c07d82690016 0x694242450987ee)) (q (w 0x89c33d44858262 0x164e1e783db0a4e 0x1e64357853d0e9e 0xfdc12d8509056a) (w 0x17f439987010ea6 0xbb43ab8425081a 0x1df435280fb049e 0x1d4c1cd85171116))) (q (q (w 0x182e0b289c28b3b 0x3841e283db0cf5 0x147c10a46ff81be 0x1834302856108a2) (w 0x12a4305451f8bfa 0x10343ea851f05e2 0xad4352842502be 0x147e26883f70e02)) (q (w 0xe6c17688f10e9d 0x3ec12d82b50f32 0x1424380875307ee 0x74c064809e8c0b) (w 0x164c1e2836b01ea 0x147c20685fd0e66 0x1bfc30284250a1e 0x9a4127853d0b3a)))))) (q (q (q (q (q (w 0x1a9417687570d4e 0x1e6435780090efa 0x3ec12d8509056a 0xe6c1c3870107ee) (w 0x10b42e4409f8ea6 0x10341928167036e 0x1b1c31382150426 0x193432382270ac2)) (q (w 0x14f41ed85930cf6 0xd2438083ad07ea 0x27c356874f09a6 0xad43cc86af0dfe) (w 0x1c0435387570a12 0x96c127877d0d4a 0x1aac3a983f701f6 0x10c4da409f85da))) (q (q (w 0x24a423283cd070e 0x9a4380809f0f26 0x101c1fb875301f6 0xbc204fc77d05da) (w 0x93415383c305aa 0xfdc07d825b013e 0xfda04fc7530e02 0xdec380832b0dde)) (q (w 0x1b2207dc09f0ea6 0x11a42fd84250fa2 0xcdc195853d0a36 0x1a943a98701013e) (w 0x18bc2b08600844f 0x14dc2688219097a 0xcdc35583150a62 0x1abc3a98701013e)))) (q (q (q (w 0x1d5c1e480df044e 0x1a9420389bb0d4e 0x1aa44e0824f04ce 0xfdc17b830105ae) (w 0x93407d83370672 0x1c043a9809f0656 0xbd2113c3f705e2 0x1d4c1fb822704b6)) (q (w 0x7e428b86ac844f 0x18bc2cb81e703da 0x1aac18a81bb0986 0xce400586fd0cde) (w 0x1d5c145838b0146 0x96c4e387f70d4a 0xad419582a7049a 0x27c19b80fb07ee))) (q (q (w 0x89c3c987530e02 0x89c15a800b0ca2 0x1c0404f833907ee 0xef44d840fb8ea6) (w 0x1f0c380809f01f6 0x27c19580fb077a 0x27e3a983f70e02 0x2a07dc2cd0621)) (q (w 0xd6448c41f98112 0x702113c3cd0792 0x133c26382ed839e 0xf364d182f2864b) (w 0x11bc29243f785ea 0xe1c1418270885b 0xcdc2674509871a 0x73c267451f8d56))))) (q (q (q (q (w 0x133a29ec337098e 0x14f619b853d0382 0x188a2c9c7ef0f95 0x17e4200459d932a) (w 0x17e604c80d88b93 0x164a2fdc1af00e9 0x108a2c9c3870fda 0xa04113460584ce)) (q (w 0xfa2113c2f505e2 0x182e29a853305b6 0x189e14a846708c5 0x2a326c6290981) (w 0x6ec0f246c78672 0x1676133859c8dff 0xe2a380c3571255 0x1e923a9c28d050a))) (q (q (w 0x1d5e126800b04be 0x8423b9c4350839 0x2492111c1b50446 0x2074288477d8eb2) (w 0x1e4e1fd869c8f0f 0x12fa3d2c28504e5 0x10fc25547b387f6 0x1f0e37985148f7b)) (q (w 0x1f2e37989a70a25 0x132426380910f86 0x256c29947d189ca 0x20143e847ef8902) (w 0x131c04887ef0f86 0x1f2a3e8c4e50992 0x201426484c70122 0x117c16884648f97)))) (q (q (q (w 0x1a3c02d86648fdf 0x1a4c0cf858c8ccb 0x9b41d4458d8cba 0x24400581450846) (w 0x16c2fa865e8cbb 0x47433287230b1a 0x5941c7865d01aa 0x8412781cd0de6)) (q (w 0x7403882f104da 0x18cc1e480df031e 0x70400581450846 0x11f4223816f0122) (w 0xb6c16b82d105ba 0x1fbc0e08133048e 0x108c223401d8122 0xdec0c78193095e))) (q (q (w 0x117415682cd0eba 0x1bcc0998513003a 0x1f2c12387ef0382 0x132426380910fa2) (w 0x384340401d900a 0xdee070867a839b 0x1f0a223c47f08bd 0x13242638091003a)) (q (w 0x8843d5853e803b 0x16262aa85888b1b 0x12c4319c2d70925 0x2314137465d895a) (w 0x197e201842284df 0xd02332c4030839 0x1ebc27c468186b2 0x1ebe48785308f57))))))) (q (q (q (q (q (q (w 0x1f0e0b6848308bd 0x12b227bc7ab09ed 0xa6c17447ab88f6 0x207619d85088f97) (w 0x352410c4e50a65 0x1242050c0db0142 0x1344436449185b6 0x14cc248853490db)) (q (w 0xe1c41180ba8923 0x243e0d281369117 0x1cc41f449198352 0x24961b2889705aa) (w 0x111a495c47f08c5 0x3d41e4444782da 0x2656125831092bf 0x35a4d1c4270939))) (q (q (w 0x223c3cb49a78056 0x249429b488f88f6 0x10d425649258a66 0x26ae24489aa9363) (w 0x25524dac04501ed 0x11ec29949558882 0x26f627885309377 0x9324dfc29b0771)) (q (w 0x1c13849c1861a 0x1c3a4e4c345113a 0x18fa387c54308d2 0x10724e5c28d0506) (w 0x11407e49cd887a 0x225c116853a939f 0xfec36f865693a3 0x274e145844a8dbf)))) (q (q (q (w 0xe5635683950cdd 0x27561c182851049 0x275e18a85e51315 0xe1c263808905d9) (w 0xbb642d8805065a 0x197428983610ef9 0x162c2df465d8a2e 0x16fe4a382f08b17)) (q (w 0x3723bec2cd1331 0x13d412649998136 0x14d416b87c689eb 0x1f1e14486c3124a) (w 0x1124146829101b9 0x168e0c385a28893 0x212a169c04105a5 0x151447d484b89d6))) (q (q (w 0x20f61f8883c91f7 0x24f24ecc3050f79 0x150c3da493d8a82 0x25c61f689708f6b) (w 0x2262495c16d1255 0xfbc31d4899873a 0x234e1f788d28c77 0x8a23ebc2890fad)) (q (w 0x151c37142298a82 0x178e1f785e28dc7 0x21da2c8c5450b21 0x150432c487787e6) (w 0x21a62a488688cb3 0x2f605e8007017d 0x235a05fc3e31131 0xfb44b948998a86))))) (q (q (q (q (w 0x235e1cf893a87db 0x193a3fac3ef0fe9 0x15142c6464f8a8a 0xfce1f988848b1b) (w 0x18223bc54708ed 0x3da030c0030aca 0x20b207bc005000e 0x103a2b2c63f0806)) (q (w 0xacc113482d87f6 0x8c20b89a4910b 0x11c0c18170882f 0x9c41c5497388b2) (w 0x276e023854e934b 0x277620e88c50895 0x144a4efc04f00e5 0xacc36249e183b2))) (q (q (w 0x117c3f7849493c7 0x279e117853493cb 0x1152137c26f0845 0xb7402a49e98536) (w 0x122427b891a80ab 0x246e1de838289ef 0x241a27dc35b09f5 0x109c283490786ca)) (q (w 0x27b619b882293d7 0x27be277835f0a29 0x27c614582890a2d 0x24f243bc31d10ed) (w 0x149a2a0c5410c92 0x179432383b710da 0x145a324c6f90ac6 0x11c3dc486d9312)))) (q (q (q (w 0x249425749f38086 0x38433c49f5890e 0x21de1fd887693ef 0x144a4fcc4f1026d) (w 0xa6c34c49fb89ca 0x3b44fb49fd8d12 0x27fe287853293ef 0x19aa500c489026d)) (q (w 0x14a335c0b5014e 0x14e088810b007a 0x164a501c3090961 0x150c32b4593866e) (w 0x281e05a81e8940b 0x8f2504c1f9070d 0x1252505c1f30246 0x71c09742dd85ba))) (q (q (w 0x2e40054a0d8296 0x2ea508c0b7141f 0x284e00480050402 0x285639184f10e95) (w 0x4da433c1f510cd 0x61c0394a178406 0xbdc4914a19831a 0x137c4a086389437)) (q (w 0x51441841c7838e 0x5600a813e9063 0x140624e85010a49 0x263a50ec2b31335) (w 0xad41784a1f856a 0x288e074854c9443 0x2732512c4350a25 0x289e20189cd8282)))))) (q (q (q (q (q (w 0x14fa2bac5751141 0x27c2c648a192fe 0x11f415684628b1b 0x255e4ab824c92ff) (w 0x28a6267885b0681 0x248a515c0f30f61 0x27c29f4a2d85ae 0x28c611f85ab145f)) (q (w 0x652519c0b10a99 0x10e43d54a3582ca 0x14dc4568896946f 0x2640604a398912) (w 0x28f645687309477 0x154a1a7c34f09c5 0x110428c4a3f8af6 0x27c40d45198406))) (q (q (w 0x290e109859b1483 0x73e0e581cf0a69 0x14d2522c4d10f2d 0x151c4f54a4789ca) (w 0x104c13c843293d7 0xb6c1264279881e 0x288a219c4af0eb2 0x2b4519475981ca)) (q (w 0x28ce243824c9447 0xd3e25f834f0985 0x15642bc863907fa 0x100c3e845798aa6) (w 0x292e39885349493 0x14d2526c0910381 0x11ec2574a4f89d6 0x10ce1af843294a3)))) (q (q (q (w 0x89a529c40304dd 0x118a52ac4650086 0x23a252bc17f030e 0x122e25784b10916) (w 0x122c4e0c30b1381 0x193e04f864e8917 0x29660ea81d10a65 0x296e1e782190a75)) (q (w 0x27ec523828d112d 0xc343d64a5d8e72 0x142c1a984e08f5b 0xb1c23c44e18a0e) (w 0x10dc18684b0858f 0x1246278849094bf 0x268a530c60904f1 0x19162a484270c8a))) (q (q (w 0x12b243dc7d710f5 0x16c344465d8cba 0x66e0cd824094c7 0x204e05a88130be1) (w 0x154a532c05b0d25 0x111428b4a6783de 0x6144d84445849a 0x29943334a698316)) (q (w 0xd7c14683a894cb 0x12c21d4c5150a26 0x29ae1848441035e 0x29b627882010a29) (w 0x1282537c4e50eb9 0xae423146218c42 0x185e2a6861694e3 0x145a539c1b30bdd))))) (q (q (q (q (w 0x2d434a4a75886a 0x29de07385ae8d2b 0x277a53cc201026d 0x14403749df835a) (w 0x29f6027810c94f7 0x1ba4efc30913bd 0x1440844a7f8056 0x2a0e27785149503)) (q (w 0x273a53ec22d14f9 0x422542c2df0106 0x42a543c3db013a 0x12c2544c09b0456) (w 0x8b44104a8b8872 0x26c06c4a8d8906 0x16d613d85b4951f 0x110e0d784431405))) (q (q (w 0x432548c04b00dd 0x6ec2f74a85950a 0x80427485149527 0xd7c1b380d6952b) (w 0x2a660fa8682952f 0x144a54dc1f50d21 0x4da54ec203087a 0x2a861168a9f8456)) (q (w 0x2a8e0dd831d0985 0x62611881890211 0x1324552c0910de5 0x3c42aa4aa7898e) (w 0x219643284ac9553 0x1112554c0ef1551 0xc541e544459262 0xc6618c85ae8797)))) (q (q (q (w 0xeea2d7c48710a5 0x4da555c0eb0542 0x56e0ad817f82fe 0xb7a1d9c3b30985) (w 0x19ea032c06900ca 0x3b4351411f823e 0x2abe16884ae955b 0xeaa558c9690715)) (q (w 0x99c55843ab8496 0x227c50f87269563 0x25a437489d310a2 0x274e4ee8267124e) (w 0x1b824eec2670715 0xdfc3f04a1f884e 0x109c310437f8042 0x184436686788c43))) (q (q (w 0x148e23485228c23 0x92c156887f11a1 0x123416b8a188cf3 0x63402a448d891e) (w 0x6360c682dc80ab 0x2aaa16ec3ef0f95 0x151c4d143f187e2 0x13de09a84f68f97)) (q (w 0x23521fac3f51029 0xfbc4df48158a96 0x235614488fc87df 0x127a433c54910cd) (w 0x6b4245449f8a86 0x23f61168a388917 0x265233cc8bb0cf1 0x62c4f249958492))))))))) (q (q (q (q (q (q (q (q (w 0x19f4071869a9347 0x47e08f86608d37 0x1774109886f1315 0x55c4e945dd8b32) (w 0x55e49386051562 0x1982437c3370785 0x38c1f749bf94c6 0x28e61b284ca93a7)) (q (w 0x352531c04705e1 0x42a555c0990252 0xac44b8a7d153e 0x41a54fc0990052) (w 0xf841e34ab18252 0x3641b180d49567 0x2ad61f0868286c7 0xd1412483571349))) (q (q (w 0x7f40cd49a58a12 0x2ade413824c8337 0x1e562b185a50f29 0xbca297c52f1479) (w 0x4b40294a3d8f0a 0x23404784ce80a7 0x2ae61ab824c825b 0x288218cc3210631)) (q (w 0x1ebc4f34a218612 0x2aee15783c293cf 0x1fea142c28504e1 0x6442104abb9576) (w 0x10de21b84b1157b 0x23ba483c9070fa9 0xafc17a4abf886a 0x2b0e40583ee9583)))) (q (q (q (w 0xede04f80ed076d 0x2b1604f88670d59 0x1a9c33789fd0bbd 0x262e405898a8bbf) (w 0x192604f8a730c91 0xf9e123824907cd 0xeda539c4e91065 0x2b1e18a880b9016)) (q (w 0x4da324c0ed0c91 0xf3c3244ac988fe 0x652324c2210e46 0xb543d34acb8272) (w 0x192632486988f4f 0x27c3448ac30d4d 0xb3c52b87a69587 0x192632486ae959b))) (q (q (w 0x2b3e35384690d51 0x7de0fb813b03d1 0x131a568c0890de5 0x1bf2569c511082a) (w 0x27c2b146fd84c6 0x274e4e9867a8ac7 0x20f256ac1210cf5 0x133a56bc6a713fa)) (q (w 0x2b661c383250112 0x2b5e40d873f15ad 0x1a6404f874b079e 0x2b5e04f8ad695b7) (w 0x35a52fc1ab14bd 0x8f256ec099016e 0x87c29f85ab03ea 0x1d2c04f86ad0cf6))))) (q (q (q (q (w 0x2b7e23d88ac8a7f 0x100c16d88b107d1 0x2b1c3fc4ae1918e 0x19241e788c70a56) (w 0x91c49f47f9813e 0x27c4c5867a927f 0xf3c41283151317 0x2b6c3248ae1127e)) (q (w 0x232c18a83b6958f 0x93c41d8ad89197 0x1b241db83150706 0x17942ff88cb0d52) (w 0x1fe435286f90caa 0x19241e78ac7112e 0x1d2c34c809f15b6 0x2b542a5823c8ff3))) (q (q (w 0x1cec20284350d52 0x16942b082130366 0x87c1f785dd0bce 0x1a64344867b01c6) (w 0x7b404f84e50d4e 0xf3c27285110e72 0x1bca2f3c6490ff2 0x10144ea84c90676)) (q (w 0x1ce42f388970876 0x19243fc84e50a22 0x7443b1822e8bcf 0x139449f860b0f9e) (w 0x202a3e7c3590e72 0x27c34c86a90a96 0xc543e78897087e 0xf3c2f38a4913aa)))) (q (q (q (w 0x19243fc84e50a22 0x179e3a58ad68a97 0x179c35081f510d1 0xf3c56a8ab7118e) (w 0xb6c49f86c3071e 0x19242a5835f07d2 0x1f3e1e78ad68bcf 0x179c1f2895315b5)) (q (w 0x1a222f3c54b0c92 0x206c39f86a713a6 0x179c3a3809f079e 0x1b8c40885ee8ff3) (w 0x1a94071821f062a 0x1ab433d86a91316 0x1fe4570809f0e8e 0x19242f3838f079e))) (q (q (w 0x1a922f7c6990a96 0x7fc3e789cb143e 0x1aa444b86d10cde 0x1d1c2a5838f0d5a) (w 0x19242f783e50bce 0x177a0ffc699013e 0x17722efc3a315aa 0xf3c2ef45e781c6)) (q (w 0x225c34c854b03fe 0x152c0ff839f0c92 0x132c4eb859e8bbf 0x4dc0b281cb042a) (w 0x1c3422084630ec6 0x27c071821909ca 0x944214827e8bdf 0x250406285b705f6)))))) (q (q (q (q (q (w 0x1aa442a823f047a 0x40404a80970bde 0x49c2ee85a50ace 0x19bc33d86a501c6) (w 0xe8c272838f0d12 0x179a04ac09f0432 0x25434c4097813e 0xb0c16a82db059e)) (q (w 0xf3c57083e90c16 0x7fc32484e506be 0xe7c44b85df0a96 0x256324854b03fe) (w 0x28e2062c09f109d 0x514211410186b2 0x2b3c35741ff84da 0x20922a5c44f04ff))) (q (q (w 0x219a2b3c35906be 0x161430c45dd813e 0x177e04f87f28b0b 0x25441285671391) (w 0x46e04f811a8bcf 0xee21b9c09f06e5 0x27c1da43b9813e 0xdde04f8376876b)) (q (w 0xdd21bcc09f06f1 0x27c1dd4375813e 0xba604f82e88777 0x1b622d6c09f0b59) (w 0x27c32c45ef813e 0x195604f86548c93 0x195a32cc09f0df1 0x27c40f4657813e)))) (q (q (q (w 0x15c604f85708db3 0x1c3a37cc09f116d 0x27c36f470f813e 0x1f3e04f88fe8dbf) (w 0x1502371c09f0dc5 0x27c5024541813e 0x127e04f849e8fe7 0x2a4a3fcc09f1141)) (q (w 0x27c50f480b813e 0x148e04f85229023 0x1b82308c09f0c21 0x27c31046e1813e) (w 0x1cbe04f872e8c43 0x1e5240cc09f1031 0x1224436409f813e 0x1e564d88a25086a))) (q (q (w 0x14c240dc0a90e5d 0xdda40fc4ef0ca6 0x13a409b484f8baa 0x1c6448e48678eba) (w 0x17fc41d486989ca 0xa5417485c30fca 0x1cb639683789077 0x9cc15f80091115)) (q (w 0x13ea436c2f305e2 0x13ee4198a7503aa 0x24ca445c04b0211 0x228628b8515087e) (w 0x188a45bc2cd061d 0x13bc41948c78672 0x214c0c388089197 0x225c4e08a7e91ff))))) (q (q (q (q (w 0x191c40a491d87c6 0x88451785630b56 0x34c03749338a8a 0x1ccc520498b8222) (w 0xbe147802e93a7 0xbba04fc549013d 0xa0c3f442ef8506 0x17841dd47e98512)) (q (w 0xc742ef45e18986 0x20ee41d840693af 0x2816186830b1111 0x204a50fc0e11025) (w 0x17541f64a398376 0x2a4e0e8853494ff 0x1452563c4f10a2a 0x15ac1dd4acf94b2))) (q (q (w 0x185e30b84788ad7 0x15256bc2cf0575 0x2b6e17880710082 0x243a038c1ab00e1) (w 0x145c28a8441142a 0x144450a813695c3 0x276421f8ae38912 0x296409b4ae58e46)) (q (w 0x2b94126848715cf 0x1d2c570872302b2 0x26ac32d853a95d3 0x121c255850f15d2) (w 0x1c8c0ac8ae5049a 0x143e3a58ae10f0a 0x12c4257843f1465 0x1c8c3a587850a1e)))) (q (q (q (w 0xbac3b1450f90aa 0x14cc09b83831356 0x11ec3cb8a5906b2 0x1c8c27785150fd6) (w 0x652519c8550e96 0x14441ac8383082e 0x74409b8181030a 0x1d2c27787eb0a2a)) (q (w 0x4dc24485310e46 0x13bc28a87eb03a2 0x1c8c28788550e96 0x13bc1ac853495c3) (w 0x1baa574c7230e96 0x1a9c35583fb0aba 0x7b428884250d4a 0xe0c12780a30a2a))) (q (q (w 0x22c45708ae9070e 0x13bc4658a33080a 0x1c8c28788550e96 0x1c8c32d88e28a1f) (w 0x1e14255850d11d6 0x121c28788550736 0x143c42a872311d6 0x60409b450f8e96)) (q (w 0x157628a81d10fd6 0x196e39184ef0e11 0x276e0b8800513b5 0x1e14465850f0cb6) (w 0x196e3a588550e46 0x12bc53184871339 0x1c8c0c7865b10aa 0x26760e881368cb7))))))) (q (q (q (q (q (q (w 0x28ce29987eb0a2a 0x276442147098e12 0x210c27787089087 0x1c8c42a847b0e96) (w 0x28e4355465b8cb6 0x28e638180ed0e13 0x14c44f787e503da 0x101434c850f0d2e)) (q (w 0x934465872309de 0x1d2c18287230602 0xc0412684ef0ca6 0x1f96391874b060a) (w 0x12a437980071385 0x27bc48285110996 0x1e443cb840706b2 0x93427788cb0fca))) (q (q (w 0x1d2c39183050602 0x10fc43e47e58cb6 0x12bc40484b1090e 0x26ac4ce487d94a2) (w 0x12944ff49c38e46 0x2b8c25549ef90fa 0x1c8c28789c313de 0x27fe3a587e512aa)) (q (w 0x25d64ec843f12e9 0x4da570c4a50a2d 0x1c8c29b879f1356 0x1e4415f82cf15c7) (w 0xbc4203844110f2 0x2b844ec88530956 0x1f9443e89ff0e72 0x196c3a5850f0e46)))) (q (q (q (w 0xf643fe465b90aa 0x1cc23f2c72309de 0x255428b47fd92ea 0x93421f8ae510fb) (w 0x1ff443488d1054e 0x21543f287230f0a 0x12653180488fcb 0x143c3a587e50cb5)) (q (w 0x1d2c4aa89c28cb7 0x21a63eb865a8fcb 0x4dc25381550329 0x144c0e887e513b6) (w 0x14d43ee84890a1e 0x1c8c39883571222 0xa9c126865b06c2 0xbca488c2b310d2))) (q (q (w 0x1c8c3ee89110946 0x21a4153824d0cb6 0x206c33749118e96 0x1d2c1d386970e06) (w 0x26e406f8911049e 0xe3c287824d06ae 0xa9c39188690cb6 0x247c1a1481b90aa)) (q (w 0x1cc43cc899b06ae 0x1c8c434865b0a1e 0x206e3a588551036 0x132c53481cb026d) (w 0x10842048155148e 0x108651284350836 0x1bcc00481710329 0x131c53484a70832))))) (q (q (q (q (w 0x1c8c52388370996 0x7b437f4419944a 0xfb409c85d70b2e 0x106420486ab083a) (w 0x10d45128421049e 0x1a642878697071e 0xc044a986c31036 0x1e141ab83610e46)) (q (w 0x12243ee45d78cb6 0x261a488c65b0e46 0x1e7c09b4017802e 0x144c22084a312eb) (w 0x28e434b49878e46 0x1a64488898703da 0x1e141b086c31036 0x1d2c287865b05e2))) (q (q (w 0xd5c2eb8405098e 0xc043c2895306c2 0x196c391874b05e2 0x254c42a491190aa) (w 0x244432d87230552 0x21e44bd82be930f 0x24d4052801690f3 0x17443b6897107da)) (q (w 0x26cc2274017863a 0x1aac1fd80170c1e 0xafc3378031098e 0xd241b08357074a) (w 0x1c8c28d86ed0602 0x1d2c2a48295071e 0x1a64287869710aa 0x196c48886a51036)))) (q (q (q (w 0x21e44c386a7080a 0x1d2c42a8947130e 0x21a432d850f0e46 0x14d200bc9111036) (w 0x9341b08a250fca 0x175c4298947090e 0x196c391874b10aa 0x5e00b891110d2)) (q (w 0x156510805500e1 0xbc00d81ab0329 0xbc44ed887b00aa 0x8ac24383a711d6) (w 0x14d43f28a2508f6 0x2b8c2448137142a 0x5c42a8a6b0e46 0x14d43f285150e96))) (q (q (w 0x2b8c2448137142a 0x5c3a5885514d6 0xc2442a401b8e46 0x2854567402f802e) (w 0x1c8c25781ad026e 0x5c42a8a6b005e 0x129456d40558e96 0xbcc2888a6d0f02)) (q (w 0x154244852b026e 0x6c3918ae5112e 0x5c42a8a6b005e 0x121c4ab40178e96) (w 0x6c00b835f0e46 0x16fa02ac855005e 0x215400b805513b2 0x5e017801b0e96)))))) (q (q (q (q (q (w 0x224c2e9401b8d12 0x9541f988d308ce 0xbf4330402f87f6 0xfbc1dd834d0b66) (w 0x4dc0e1834f041a 0x18640d581a50b62 0xb744f4816708f2 0x17142f2860d0c52)) (q (w 0x146c20686030bfa 0x125c3a584ff0e46 0xfec00d829b10aa 0xc8c0de85e080ab) (w 0x5a40b3861680e3 0x85452d83ee814b 0x184c2b085e5041b 0x1c405289e90c2a))) (q (q (w 0x12f217ec29b0a36 0x183c2f1876d06aa 0x29439b89e90636 0xbf407880ef0a9a) (w 0x146c02a825104b2 0x6c42a84970e46 0xd54315405587f6 0x183c3b683b1126a)) (q (w 0x5a410640a5889e 0x3bc03840f181e2 0xeec05283b480e3 0x155c31c85b70636) (w 0x6412880f100e2 0x17fc2f2840f081a 0x185430786130ac2 0x14342208055089e)))) (q (q (q (w 0x121c25784ab084a 0xbc34b88eb0586 0xe3c391851b07f6 0xa6c3a584ff10aa) (w 0x254471402f8036 0x1394402875d11d6 0x1c8c34c802f0d56 0xbe42a874b002e)) (q (w 0x244379828d0a25 0x139439d84c7123e 0x1c0c1bd870880ab 0x1a5c29a83e10356) (w 0x7b40ac88eb1386 0x12ac2588513090e 0x1a94353802f00aa 0x1c8c3a58855080a))) (q (q (w 0x1cc44bd898480e3 0xaf429580708123 0x92414687bd073e 0xbc02a8091048e) (w 0x5c39186a7080a 0xbe35288550e96 0x25ec167818f08c5 0xbc4a9847b14a2)) (q (w 0xbe42a874b0e46 0xd7c12682831579 0x27ec0ac89c30a6a 0x23ac477840909ca) (w 0x2024429870d090e 0x5c391802f086a 0x131a017c8550e96 0x1d2c391873b154a))))) (q (q (q (q (w 0xfcc55f86a480ab 0x1a5c00d838f08ce 0x1fec34c86a70736 0x5c361830b12a6) (w 0xd5c1b084c70d56 0x1d2c42a802f1382 0xbc4e087dd0e46 0x1082038c8550e46)) (q (w 0x1c420484050832 0xc2c1b0835712a6 0x1b0c3a587231382 0x4da038c855005e) (w 0x1c8c0d281a9137a 0x238a048c8550e96 0xb5c04884ad0a1a 0x1b0c14480710622))) (q (q (w 0x1c8c3a58855005e 0x5e410a402f802e 0x6ec0f5407182fa 0xba432183b48123) (w 0x1442052c255063a 0x2415d40ef93aa 0x5e64e4833e81e3 0xbc39180550e71)) (q (w 0x96455440558e96 0x179431b840d0776 0x183c30984e30bfe 0x1aac1fd844f0c56) (w 0xd2427781c300aa 0x93409b86a5080a 0x109421f8441086a 0x13fc42a87230a36)))) (q (q (q (w 0x5f6353829b0e96 0x83620688750775 0x17441dd811906f1 0x18ec2e085c30e7e) (w 0x20ba12cc29b04aa 0x24ac5194289886a 0x109441d428d88f6 0x13bc3d5828d1106)) (q (w 0x294355428d9196 0x1a9c202829b098e 0xd643528255051a 0xb544e084ef1196) (w 0xbc00b872305ee 0x21540d586990e96 0x21dc35540a5879e 0x10141268359098e))) (q (q (w 0x109421f852b0d4e 0x1e9c2578a510d4a 0xf3c05288090962 0x6ac34c874b0e46) (w 0xfec10640a590aa 0x15407686ab063a 0x954126829b09de 0x10fc24386a7080a)) (q (w 0x12bc52886a5084a 0x215439188090962 0x131c35540558e96 0x96418a831d041b) (w 0x1e5c35286a7080a 0xbdc4e084ef1196 0x19840d580a500aa 0xbc391869900b6)))))))) (q (q (q (q (q (q (q (w 0x270202ac74b10aa 0x1d2c0178723103e 0xc540be40a590aa 0x27542338489090e) (w 0x202425884af14a2 0x215401780170e46 0x232c2b3417d8e96 0x5f418689c1014a)) (q (w 0x1a5c02d86610356 0xbc00b87230d32 0x15602a874b10aa 0x2282052c4ef0ca5) (w 0x93409b835b1526 0x10fc2208489116a 0x1d2400b84b1095e 0x15402d86610356))) (q (q (w 0x1c8c42a802f0e96 0x281405289c0802f 0x15402d8661002e 0x1c8c01788550e96) (w 0xbe21f84b0802f 0x5c1ec87311382 0x15402d86610356 0x5e3a588550e46)) (q (w 0x28ea02ac4891201 0x58c06e80db003e 0x6bc10180290e26 0x241420441638882) (w 0x5f622087451056 0x4da00bc0170035 0x13c4344878511fe 0x6e41988cb02fa)))) (q (q (q (w 0x27e20bec563119d 0x145c288848912aa 0x110450042598956 0x110409b428d84b2) (w 0x13bc4c142bb84b2 0x96421f85330a6e 0xa3614682bb1356 0x14d43fe835910d9)) (q (w 0x934278851503a2 0x29b423d843f090e 0x194452c8259051a 0x14540e88a4b13de) (w 0x96421f828d09e2 0x2c199836a84b3 0x6c12c41d783ae 0x96600b80c48037))) (q (q (w 0x6c18482190e06 0x7b45418784851b 0x19ea146c01b051a 0x1e1215dc0170e0e) (w 0xa341828925014a 0x11ec492401b8036 0x1174166884c814b 0x2b340c08536851b)) (q (w 0x1a2217ec4890f22 0xa0420d43238036 0x1d6c32b4333905e 0x5f43ad8502867f) (w 0x162c0b5436b8cae 0x5dc01d82c5054a 0x85c10983b70776 0x18bc31685610bca))))) (q (q (q (q (w 0xde2152c0ed0986 0x193452042c58baa 0xeec173837886f7 0xfb618484ae876f) (w 0x24221f9c02500e9 0x5c32c440f804a 0x14418580768833 0x138e04c810888f3)) (q (w 0x2782281c0210525 0x1e7432b450f83a2 0x150c2b1864a8b17 0xe9c39c45bf88d2) (w 0x170e18387b68b83 0x1912248c1350921 0x9e22e9c4d108ce 0x171432c427983be))) (q (q (w 0x178614d83ba8baf 0x1dda2f1c9d30a51 0x85401a800f02ce 0x856520859b0ae2) (w 0x16da2fec5d70c75 0x1962301c2fb05f2 0x178a307c255109e 0xa0c4a345e38442)) (q (w 0xf1a309c2f105e6 0x1c1a30ac3c3136a 0x5c52046178242 0x162e2c584548c33) (w 0x15d2315c0ed0d3d 0x6ec36c45758596 0x18de2a186588c5b 0x18ee055872b06ed)))) (q (q (q (w 0x23da321c9530645 0x5c2322c6eb0e52 0x654531818308b2 0xde41a583288307) (w 0x11f4421437786ee 0x14941aa84de88b3 0x158c32382210bc6 0xbcc20b818289bf)) (q (w 0x6ac50183ed05e2 0x86c2a941838612 0x192e08c8a230426 0x15c42d6875914cd) (w 0x28bc2b087750c96 0x5bc232464b802e 0x5ec2ba42b7856e 0x17402f864a82f7))) (q (q (w 0x90410e81f10aeb 0x5c2b185a5047e 0x19461668aae8c9b 0x53c0f282090479) (w 0x2952329c0170292 0xb3445f465b8566 0x15f6043857c8d3f 0x269a384c0a71031)) (q (w 0x91c37e47238252 0x1ca656f80a48dfb 0xa3c3df472b94a2 0x145a147c0d501b2) (w 0x1d2628984ef0f9a 0x19ba219c6c30865 0x1d5435241238246 0x1d563d9867e8e97)))))) (q (q (q (q (q (w 0x14543aec35b0689 0xa2c45b478192ca 0x47403687028517 0x2a6054866e8f4f) (w 0x218451283a50409 0x4c409a848b09ce 0xe961258ac0840b 0x422378c6f105e9)) (q (w 0x1bc412647b381be 0x1ef61ee892c8f6f 0x1e0a0a2c1451189 0xcc4265478384d2) (w 0x2acc56a47bf89d6 0x1f9627284c68f9b 0x23da3fec3dd11b5 0x1d3c55d481b8a8a))) (q (q (w 0x66e2a4819a8e9f 0x159a2a4c80d0cf1 0x151432245678492 0x148e2a185228c8b) (w 0x58a2a1c5470c41 0x121c29b41638252 0x75e0ec81d68c43 0x247233cc249061d)) (q (w 0x5c11f481f8252 0x151e2a38810847f 0x178a3cac1350f29 0x92c33c45458a8a) (w 0x10863cb84208bc7 0x27b233cc5f10d2d 0x81431948118746 0x2082102c9b11012)))) (q (q (q (w 0x225a16dc53505b6 0xbc2319c0950d8a 0xe0a417c6c512da 0x894216483b898a) (w 0x10b656884ca844b 0x12aa421c4e715a5 0x11f414684af02b6 0xf4088415b8fde)) (q (w 0x42a01ec0fd01f2 0x3b434340f98312 0x178607685e08313 0x213e34c87090cdd) (w 0x215608e810d15a9 0x26321b5c19f06d5 0x1d1c35486ad0d92 0x21a60ad88828e8f))) (q (q (w 0x121c4e082810621 0x20da258c4ad0962 0x206a436ca470316 0x2dc555487583ea) (w 0x21e63688adc90ef 0x28243dc19f1461 0x2dc04940a18256 0x224e276899e8127)) (q (w 0xdca01ec03d0215 0x1c7c10b48a184aa 0x1c7e18e81bb0776 0x22d61af86c31301) (w 0x208245bc2b91185 0x72241c4830ec6 0x2ae4265476389d2 0x13b609b84ed039e))))) (q (q (q (q (w 0x84401c81750b0d 0x188412648bf8426 0x69c09b4621912e 0xb2c1ea41a78346) (w 0x233e01289169187 0x23ca469c7330c31 0x1f1247bc435116a 0x35a480c4ab128a)) (q (w 0x1faa0e9c0db03a6 0x7cc33647eb89ca 0x24263f58136920b 0xdda488c1a9146d) (w 0x1ee404a425784ae 0x2076003881c8f73 0x202247ac4b511e9 0x116248bc9b105ae))) (q (q (w 0x1e1401744598496 0x1fac4ce491d849a 0x4b23f5ca470e72 0xe741c3492b8806) (w 0x2014504492d865a 0x293a402c32d10b6 0x1d0404a485b87c6 0x56e45d815a926b)) (q (w 0x19ea4a2caa70a29 0x254a093c66f024e 0x1fa412649558ffa 0x21b43f547e99252) (w 0x11ec44a88828fd7 0x13942e083a8912b 0x201c4e5824c8753 0x296052870c8b83)))) (q (q (q (w 0xcc407b88df0dc9 0x1282403c249110a 0xd5c06b433f867e 0x255e0cb817c9253) (w 0x1b3216dc4e505b5 0x24a24b2c81b0ad2 0x9c149492986ba 0x278c398402784be)) (q (w 0xaac026804884bf 0x4cc0d840498fa6 0xa440b0844a809b 0xa46184877a8363) (w 0x132a149c9a308bd 0x198a155c95b0a5a 0x20ec452452d833e 0x248442e824d0502))) (q (q (w 0x21844198745049a 0x198e21a891711d6 0x24d43c286c310c5 0x10b428a47d3812a) (w 0x10b619684e7070e 0x21f2266c33b0999 0x99c3db44418882 0xe0c20a8ad88f6f)) (q (w 0x1054044838c9077 0x20ea263c4c70996 0x137a263c4c70a1a 0x250425c84df8c72) (w 0x11a411184510b1a 0x28bc2b087f30f3a 0x137a286c2210b7e 0x16d424e44df9282))))))) (q (q (q (q (q (q (w 0x11442c6850d0972 0x1fcc3ce875b0446 0x16fc1aa8a2f0ac2 0x11a42a282c90442) (w 0x88c13d88708447 0x127c24e81f10592 0x16ac3f9875b0bda 0x8842df8355145e)) (q (w 0x1d62111c4690a8a 0x11da02cc11b00b2 0x1f41dd427b8c3e 0x19642f280e70ae2) (w 0x15c410581e680fb 0x12e65178597014e 0x1e5a0eec20103b9 0x2bc1db450d8a5e))) (q (q (w 0x11c1fb43b7863e 0x9744db452f85ea 0x31410585ac8b6b 0xdda062c0170ae2) (w 0x91c41343778b9a 0x1d6e53482308cb3 0xc541e482950ffd 0x25a23cecab307c2)) (q (w 0x175c16e47f387f2 0x67c092864e85bb 0x141c11c84a08baf 0x209e1ad885e8fff) (w 0x20ee20188bb1351 0x150440583b106f5 0x280a1d8c4d30376 0x197c355485d8356)))) (q (q (q (w 0xb6e16d86aa8cbf 0x1d0e37a87430499 0x15123e8c7d10d55 0x21cc1bd486388ce) (w 0x27d2438c1bb0c5a 0x133c3554873848e 0x12bc4568924899f 0xfe425d84ce90fb)) (q (w 0x1c5435544bb862a 0x248604a88368e2b 0x25da222c8eb0889 0x2074355492591d6) (w 0x23fc5398136903b 0x112c0af80dc926b 0x8e437041b18362 0x187c21782fb0942))) (q (q (w 0x1402217c0170ac6 0x8ec0fd81fd08e6 0x7ee2db8941002e 0xcfa000c00104ad) (w 0x134c3e74257802e 0x215a19fc017063a 0x39c1db444b81da 0x6ec0f788be81cf)) (q (w 0x1cf435543b7829e 0x1406201876288e7 0x1aaa19bc3370d55 0x13a435541bf837e) (w 0x132626486aa89d3 0x1aaa265c4cb0d55 0x12d427c44038806 0x102625a840889f3))))) (q (q (q (q (w 0x902262c4c50d55 0x5c11d4241802e 0xd1625a83448477 0x1aaa272c4e50d55) (w 0x5c28544eb89d6 0x141600b85048a17 0x1aaa283c0170a0d 0xcc4355432d865a)) (q (w 0xcd619a86aa8663 0xd1a1a1c4b50685 0xcf43554347896a 0xcee19d86aa867b) (w 0x14a224dc0170935 0x5c24e4529802e 0x149600b8524893b 0x1aaa293c0170a4d))) (q (q (w 0x5c11e44e789ce 0x128600b84a0847b 0x1e8a2dbc4b50be5 0x12d420345f3896a) (w 0x1cf625a879a880f 0x16b23b1c7e70d55 0x20dc35545ad802e 0x17d600b85f48f37)) (q (w 0x224227ec4fd0d55 0x12d444e47a3896a 0x20de43086aa8fcf 0x1aaa42bc8b10d55) (w 0x5c2b1463f8c7e 0x17be00b85ee8ac7 0x28ba05fc0bf0d55 0x5c32a4861802e)))) (q (q (q (w 0x195e00b86568cab 0x22ba3fac0170fe9 0x5c36c4891802e 0x212e42586aa8db3) (w 0x23ca2b8c0170ae1 0x172c355489d896a 0x227e25a889e8b97 0x1aaa15ec4b50579)) (q (w 0x12d446848af922a 0x234625a88d49163 0x24ea46ac91f0d55 0x12d444d48f3896a) (w 0x236e25a88da9137 0x1aaa46bc4b511ad 0x14f435548f991f2 0x7600e86aa8a7b))) (q (q (w 0x1aaa478c4b511e1 0x5c36f49159352 0x1f3e00b87ce8dbf 0x1aaa39dc73b0d55) (w 0x12d427b45658aca 0x208641086aa89ef 0x1aaa176c2ed0d55 0x27ec35548b39166)) (q (w 0xc9619286aa923f 0x1aaa49dc9f30d55 0x5c521490b9216 0x25a600b8a0a92b7) (w 0x26222c9c5930d55 0x5c518496d896a 0x25ee52386aa92ef 0x1aaa39cc7390d55)))))) (q (q (q (q (q (w 0x28a4355498194ba 0x261652486aa9307 0x1aaa270c01709c1 0x289c35549879322) (w 0x1fe600b87f89313 0x55a405c0171015 0x5c3704157896a 0x152625a85488dc3)) (q (w 0x1ff240cc0171031 0x12d44d247fd896a 0x4b609686aa931b 0x1aaa04ac0950d55) (w 0x21bc355499195b2 0x25e04b86aa90df 0x177a4ceca8d0d55 0x12d448345df802e))) (q (q (w 0x13ee25a84fa920f 0x275a3cac4b50f29 0x5c0be49a3802e 0x5e625a817882fb) (w 0x1aaa4d2ca6f0d55 0x1f94355486790ce 0x1d163a286aa8fcb 0x18b230bc0170c2d)) (q (w 0x5c10a462d802e 0x1c2600b8708842b 0x1aaa383c0170e0d 0x5c30746658cca) (w 0x162e00b858a8c1f 0x1aaa2fec0170bf9 0x12d43c04205840a 0x1ef625a87bc8f03)))) (q (q (q (w 0xdea408c8110d55 0x1efc355437b802e 0x1d7625a875c8f7f 0x1aaa112c0170449) (w 0x210c35546338c66 0x25264a486aa9087 0x1aaa436c86d0d55 0x242435544838906)) (q (w 0x1ee63dc86aa9213 0x21ea449c8930d55 0x5c1b5487b802e 0x22de45b86aa86d7) (w 0x1aaa427c017109d 0x1f4c35544ed89da 0x255e00b89568fa7 0x1aaa42dc85b0d55))) (q (q (w 0x12d447b43a98752 0x133626686aa91ef 0x1aaa495c92b0d55 0xaac35545c18b82) (w 0x269e00b8ac28557 0x1aaa111c0170445 0x10b435547eb8fd6 0x201640286aa885b)) (q (w 0x1aaa3f1c7e30d55 0x198c355492d925a 0x25164a286aa8cc7 0x1aaa26fc01709bd) (w 0x12d44aa4807900e 0x131e26386aa896b 0x1f225cc0170971 0x294c355407d802e))))) (q (q (q (q (w 0x40608086aa92ab 0x1ffa16ec01705b9 0x5c44647ff802e 0x20ee41d86aa911b) (w 0x21c21d8c0170761 0x25f43554017802e 0x248649086aa90e3 0x1aaa49ac9350d55)) (q (w 0x1404355497d952a 0x83c0ba823e8a03 0x7bc0f08553043a 0x83e2b085ab03e2) (w 0x13d211fc1f304b1 0x13d629b8535090e 0x20e04180fd0219 0x16b2355c4271059))) (q (q (w 0x91c1d549a98376 0x1f7e3ef88b08757 0x22c24d9c21912ed 0x22c612582ad07ba) (w 0x134c49e88c30a49 0x25c42e886549187 0x8ec2b185a48ba3 0x92c1b3828e8477)) (q (w 0x8c60c28230851f 0xba49ec1b30995 0xab4437402f8356 0x26d60f6817c92e3) (w 0x22b24dbc1cf0381 0x270e3988489034a 0x47c1e480df0be1 0x3ec437869700aa)))) (q (q (q (w 0x22b44d587851382 0x212c4e18537030a 0x3ee43086f70912 0x202a186c30d1219) (w 0x37c1e548ad81be 0xb340dd880b0982 0x19543b684d11356 0x14dc10c843f1112)) (q (w 0x270c3d780fb0912 0x270c29b8185095a 0x44c37542cd8912 0x13dc10c880b04b2) (w 0x3ec4308597059a 0xf2c0708a988797 0x13dc11682191016 0x24fa07dc0fb059a))) (q (q (w 0x122427b87a3045a 0x6ec1bd42cd8492 0x17bc4d483710797 0x2b521b8c6970d5a) (w 0xdc4268848913a2 0x21f2166c0fb059a 0x23821b8c1a50912 0xa3c09347af830a)) (q (w 0xd6415584cb0112 0x1ebc4e084eb0a62 0xdc41168207023e 0x12240988135059a) (w 0x8b456a411f823a 0x13ac3c28900824f 0x14dc29980950fa6 0x47c093848909ee)))))))))) (q (q (q (q (q (q (w 0xc3208fc73501f6 0x225c02a4127887e 0x2b543818489024e 0x6944d8411f823e) (w 0x81e45588a2824f 0x195a147c1a511f9 0x9e41a742ab8dba 0x15dc2ac86350c12)) (q (w 0x190a13cc1ef03e2 0xb3617e888305c2 0x1a6c33e821f1015 0x1e443c9827885fb) (w 0x8440fa80e302ca 0x125c10f87070c02 0x101c08f81730a36 0x21842b085ab0376))) (q (q (w 0xbf432a876d0bfe 0x19fa071c0fb051e 0xb343aa430d87f6 0x122429984f709a2) (w 0x7d41868278859b 0x8640c082590f22 0x1db417e80e3059a 0x101c0dd86550bfe)) (q (w 0x47c0b9851b092e 0x13da071c0fb051e 0xaea093c489024e 0x29a429f41818e6a) (w 0x38c147811f024e 0x141c2d4823c81c7 0x1094356812783ea 0xb3608f8489095a)))) (q (q (q (w 0xbf624489ab1041 0x40424180f10381 0x25141f482e1080a 0xbf436182d50646) (w 0xb344d8886d09ca 0xa3c07d8489026a 0x14fa166c1a501c6 0x1ce2186c11f051e)) (q (w 0x169436182bb03da 0x1a6433d809705fa 0xc342448531079e 0x47c07d82cd09a2) (w 0x1cd204bc0e3051e 0x122404b82191042 0x12bc0cb817d01c6 0x14cc1b283e905aa))) (q (q (w 0xa3c04b82190a6e 0x25e24480fb023e 0xd9c06c815d152d 0x79c00a81e481c7) (w 0xe3c05185d0802b 0x21dc4cc8aab0d2e 0xac08e8a5910e2 0x1fd4353411f8456)) (q (w 0x6fc26541e58d12 0x14ac0f28315063a 0x1a641e7811f08f6 0xac43c869707c2) (w 0x48c08e8703112e 0x1d842a7411f87ca 0x1c23d82bf05de 0xf8c4e083e10012))))) (q (q (q (q (w 0x225c1f2802b10f2 0x6b4573844883cb 0x1eb41f684ab13b2 0x225c08e844303ca) (w 0x2641f187031382 0x1da08fc11f0246 0x4da0d6c1ad009e 0xac08f81ad0bf6)) (q (w 0x1c0c09188971382 0x47e56a83e3023a 0x4140258a0f01ad 0x474091802b103e) (w 0xf9408f824d0e06 0x140a082cad507c6 0x266452c80c1094a 0x47c0d7813703a6))) (q (q (w 0x47456a802b035a 0xac08e810500ea 0x93438189c10246 0x41656a83e307ca) (w 0x23343eb80ed134d 0xf3c34c824d020a 0x2b541f283e107c6 0x6544b982f4820b)) (q (w 0x4b40448592823f 0x24f2044c53d0a3e 0x81c126412d89a2 0x100c45d847b1096) (w 0x7961fc8786835b 0x242c27288cd0e31 0x1c341f3420788f6 0x1952166c6c3116a)))) (q (q (q (w 0x75409b42ef8eda 0x6a40d28a751066 0xbf60fa823c834b 0x11d2162c2c50831) (w 0x23d2186c3fd0b0a 0xdea144c289157e 0xc7440589a30a42 0x234c3da43658376)) (q (w 0xdd42e7850a86cf 0x1b34076856a86e3 0x1fdc198824c87cf 0x1e343bd86f10812) (w 0x11408443e98846 0xf9c34c40418082 0xff6094888a87db 0x7b406680f90575))) (q (q (w 0x157428a86f303ba 0x1c0c28884a9032a 0xc8c060801f017a 0xf0417088610b56) (w 0x2f41d382f5077a 0x924189835d0be6 0x84378877b0686 0x1f520eec08b0182)) (q (w 0x17cc12481dd0612 0x2f41d3877b0686 0x22c06080210de2 0x1adc296864e83bb) (w 0x127c35442bb8d76 0x11a44d681cc8627 0x27c422980cd0192 0x65c0ca857102ca)))))) (q (q (q (w 0x28c30c860d0626 0xbdc00f8005017a 0x1c0c15d86af0e06 0x1fac12686f50f0a) (w 0x2f41d381dd0662 0xa543bd86f10f1a 0x8417a83bd0782 0x198205ec08b0182)) (q (w 0xdd435486ad06d6 0x1c0c34b84190baa 0xc5405183310f0a 0x22c060877b05ee) (w 0x168c08f40c9817a 0x25da08fc531019b 0x276c0e6c195032e 0x43c3a841dd890a))) (q (q (w 0x774242821905a6 0x8417a801f019a 0xd743b2811f0ef6 0x7c06483430be6) (w 0xef41e0877b0f1a 0x22c060802105ea 0x1aba05ec703017a 0x1a941fd880310be)) (q (w 0x186430686a90d4e 0xc2437a835b0662 0x1dec378878d017a 0x8417a83bd052a) (w 0x7c1f4808b0182 0x2f604580c10042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,218254266155014),(10,11438305440069220450344),(11,990912322330320938),(13,9335174030109896728654),(14,1121530463406276722),(19,70125667467950870095929479),(23,1121528812326690961),(30,66498963705985443386523794),(31,6494024117452704669832),(32,8117481711128026448011),(36,936862535705043083),(38,131953543487632),(41,544755279439118144216088346768),(42,1139543211641249949),(44,1752057487357558801),(48,351290667613372422),(50,71334740848004539675189385),(56,172630640795674),(62,50032745381907),(65,66498963705985443386458250),(68,124259512541298),(72,170432020135958),(73,64987511238522682488291475),(74,995415378846400626),(75,16980517037),(79,9335043359741414146080),(80,455616341874975883689278439560),(82,9335137998015416565948),(84,10201260055),(94,986405980299976855),(95,9335020892325443477618),(98,3758358550),(113,4482947376886669760739649415938182),(115,12766687180113188610067),(119,75264635318065312367788238),(120,981897982156300435),(123,10470252679),(124,76170444013849974603464852),(125,139104395944109),(128,121510330515570),(130,139104395960353),(141,157232310468630),(145,1245217),(147,544999333566054432),(150,115456573587507),(151,222104838832168),(162,127008761258119),(166,891425031574052344718489616454),(171,74962256293718162583183475),(173,8892389113699075989684),(174,900821639964467334),(177,75264524574524632911257745),(188,569518312498392242719450267763),(189,33853944816850376856051752),(190,3758489632),(191,98967926169768),(192,175938504720416),(193,16174932113),(196,119860592492571),(198,138554573168781),(205,1441218403963764753),(208,4132426485472092848168),(210,1121528813870317745),(211,12081045649),(214,9335137998015349612658),(216,614090803631881119930512515220),(223,99517816004722),(227,36272091640024608841080881),(230,93469628923936),(231,139102986346675),(233,7969808679346279465096),(235,544759813944144032382082695302),(242,108208048433061136637419590),(251,1396182411850883094),(252,98416425255046),(253,517290348698313165347014245000251636678708),(255,127008761372807),(258,623997044324487282061497999474),(259,9335174030111171895410),(262,134155586912370),(263,15976627795826120540183),(266,32340979518189348573102098),(273,4612226512512260407344),(274,1711436585663029293),(275,120410416431258),(276,1441220608355901472),(280,138551150149809),(285,4026990640),(286,175925887434784),(287,4026794009),(288,175925618933792),(290,216059672625224),(299,62129386946608),(300,4026990624),(303,1139539913173852367),(304,1040450275608436886),(311,8523413693231168536710),(316,61484056214735868180431193447038656556),(317,68457757101329665834318438384343318600),(319,138554573144173),(322,1049465170840576134),(324,623997044324473768516387455091),(325,1080992017700995275),(326,8707921672962785812686),(327,139104395567261),(328,1085481319784390791),(329,9298240006267967348906),(334,225331384385924658206475477010),(338,34760528465067011962683442),(341,359),(347,129207784562827),(350,579422437386274564424498511987),(354,47834259308566),(355,13429788193594314154028),(358,8892389116998617612505),(365,1139547608681250930),(366,481935193277063238),(372,1504246261309063238),(374,124259244089458),(375,371),(382,175929981108256),(383,3099417838839076028432),(390,33853944816855327812714540),(396,34759827421229969580310534),(402,124258907996274),(403,34458149440711615975153682),(406,118211795902578),(407,118211795427475),(408,120410819158130),(409,8560329705974331482318),(410,117112149532786),(411,120410953375858),(413,118211661160562),(414,120410684416114),(415,4612231017210795745367),(418,981901281160478835),(419,981902380672106611),(423,921139219441970303187357696050),(433,455612715245090992391564951686),(434,563013181447528474),(435,563012083009683516),(440,36573843362474465589395478),(441,1540279456911474758),(442,1540279456911474710),(443,1010262439420710375717817466898),(444,1540278906820018198),(445,63779392602162),(447,119310837670039),(458,136349643120727),(466,8634058128326718439562),(467,136903761952921),(468,76473745564587181741637746),(469,136354006147224),(472,563016481593057340),(473,111829881506892948152139803),(474,1558296054712647754),(475,11585073250524889292849),(476,1558296054712582170),(477,1558295504352788506),(485,7785570386),(486,8634058125027915120778),(490,3431499767861029175324),(499,409872651033772054),(502,981829803709825046),(503,12765628834750780792858),(504,1558304301049856011),(505,7674638256168789745799),(506,396364600662294554),(507,1053962173465280650),(510,66496713050082214595928203),(513,129208120270962),(515,15436898419),(516,15705333875),(519,7674534665130150518817),(523,15637995687),(524,428),(528,626472924513770032253898473670),(534,1121515068901204082),(535,4464621020979418177569),(537,132505983983792),(539,1085494517749588166),(544,1121528812863619241),(546,626472924366146531271154008233),(547,132506923581613),(549,172631714914354),(556,1121528814138679501),(560,1058470171139219629),(569,1062978720179241074),(571,61147003124512628533347499552801423432),(572,72845344589573134576918664),(581,1121528812594897041),(582,9298240007368015610001),(584,9335174029561348718773),(589,1657386792527921232),(590,1657386792527921200),(591,563012083009585200),(592,1657386792259289136),(600,76473450466220498912600240),(602,76473708761182572748939379),(604,33538863005721),(605,97863179329587),(610,134705409843314),(611,75264229494198740293148786),(612,134155586650226),(613,134154512908402),(614,9003029039695694815346),(615,124258908258418),(623,37783359595007339177345073),(624,931043344219167655751412285492),(625,66496823744058005826723980),(626,139104933027954),(627,136905641074802),(628,136905640812658),(629,139104664330354),(630,626464158805286995980201558130),(634,9335137989766931775669),(636,1117027411990839411),(637,76171514199764863649734771),(638,76171477279255118197964914),(640,1121525515335147634),(642,1693419988130267224),(643,1693419988130267192),(644,8486470663288824971398),(645,1693419987324829752),(646,76473561187229983072297136),(647,136904768463029),(652,9187577559522083152025),(655,1017933926738837618),(657,563013732679901276),(658,1711436585663037500),(659,1711436585662906428),(660,1711436585126035516),(663,1053962173465280683),(671,16644276256),(672,563016481593065532),(673,544997684231667760),(674,8389492828),(675,544997684231733304),(676,8670987648570161209459),(677,109417084915129650535743562),(678,213856219643910),(679,1035945575932575878),(680,216055242899462),(681,213308745809960),(682,222652312666118),(683,224851335921670),(684,224853617901608),(685,3449143),(687,3514655),(688,3547451),(689,413),(690,71032952232058840738758770),(691,1035949424760234190),(692,2629919),(694,2547999),(695,1121530462063755417),(696,2147696662),(697,27447746566),(698,43433662414880),(700,61479310120983581885907971940762877992),(701,3186983),(702,120960977133715),(703,3186987),(704,1765467132310904838),(707,3910943954999190028298),(708,164378196393990),(709,58830449360938),(710,8389017642),(711,37783396492985339107278880),(712,4612208486565724749856),(713,986406526230118514),(715,3547447),(716,3383611),(717,3416379),(718,127008023109782),(720,1058466323385409671),(721,130307833077937),(725,3547457),(726,3758506006),(727,9335174030110903369933),(728,3252597),(729,218258695880776),(730,1085494517682487497),(731,1062974317032202355),(732,3285347),(733,32039633624114613744893962),(735,563013732679901244),(736,1058472920589369458),(737,127007486189713),(738,3514703),(739,27506272503542194532073478),(740,4206335084793312657414),(741,1062978720179503218),(744,517963990832963606),(745,931042139757982528365619109949),(746,3514711),(747,8389533713),(750,8120565792),(751,50583642456090),(752,1558304301049856079),(753,131955691233486),(754,3514715),(755,69521389070625237620080840),(758,175930249510960),(759,66528238829624),(760,157236001505306),(761,1103499570611110003),(762,5906292806),(764,65288783381671362860073107),(766,3948067152569081397327),(767,3449191),(768,172631043571738),(769,1837530776011939919),(770,1040455773166624934),(773,9335151499467107565724),(774,3416427),(775,463919145969901590),(776,1288149350664634390),(777,121510599196879),(778,990912328638890130),(779,21475295261),(780,416),(782,1824024375511933004),(784,9335137985368885264541),(785,1040449725517127830),(787,129204025663563),(788,3416435),(789,131956025983003),(790,7717863450),(793,76472712533408804746010738),(795,28723617905),(797,4243147501553859362841),(799,1058473471284658290),(800,127008023109834),(801,9335174030111171772494),(802,563013179098267670),(804,4612231017761558331496),(805,198180375984422918),(806,5301993504),(807,8389001248),(808,132504910127280),(809,11807312349999518785568),(810,420),(811,424),(812,9335169526511208890573),(813,1058470171944542347),(814,76171514199765411257778348),(815,1058472919313989746),(817,9187564043225575850098),(818,1058473471284396146),(821,14362542103),(828,157244524331034),(832,995415378779332754),(842,119861129461783),(847,923349534779777160),(853,108203325485551235583762470),(865,14832836817),(866,13893189833),(867,986406530055225478),(868,136354877808745),(869,13208413754460270542886),(871,113813212446865),(872,119311441690777),(873,13872496542763753201752),(874,126458467762203),(875,3088695),(876,3355787290),(877,3099395317540793450536),(878,3481959),(879,517972787932479526),(880,66527433523256),(881,544999334170386520),(882,1058466873409683663),(883,968389932254576791),(884,9150666051479267770566),(885,170432020283414),(886,119311240405195),(887,119311240388806),(890,116562259992721),(891,3547423),(892,1504253408134668358),(893,131951865233469),(894,118210990121095),(895,170432020283430),(896,119311441748175),(897,1179681),(898,170432422887462),(900,6107168793),(901,2629947),(902,1139543212648366288),(903,563012083009781840),(904,191870416814152),(905,1121523864993988761),(906,1139547609016713330),(907,1139543212648317130),(909,986374640459989126),(910,120407060603014),(911,4243161012353009795098),(912,157783945461786),(913,65289410557456870878118033),(914,121510732996732),(915,1040449725382910154),(916,9335137998013872963760),(917,1139543212648005808),(918,1292580927314640918),(919,3247018808625516986390),(920,139103053766856),(921,3416445),(922,2031673),(923,213310893555784),(924,1139547609419415666),(925,1139547610090455154),(926,1117027412326383731),(927,3416411),(928,127008023118031),(929,968390482010407057),(930,1139547610493419634),(931,1693489815441162356),(932,9335174025161289031864),(933,128658296430691),(934,132506654916777),(935,1053963273782313099),(936,16912711741),(937,128107534688406),(939,8892285520462151303306),(940,26105569286),(941,9298280541963484111028),(942,1103501769634365555),(943,72846304000435343800713352),(945,1017933926604423282),(946,131955691233424),(947,309521584070648513799190675530),(948,127007553347719),(949,120410080493651),(950,3449203),(951,16644513965),(952,65289669010057027776749704),(953,1121528813870399654),(954,229707772936142854),(955,1918659564040838266886),(956,136355146186809),(957,114363102060679),(958,129206643695786),(959,16644243513),(960,9187460449436949430387),(961,986406529787338887),(962,132505379938511),(963,108208048433055081740124230),(964,129206509420683),(965,129207784136843),(966,129207314800838),(967,8892393606303452627088),(968,1139543212648317098),(970,75264524642086874934255731),(971,1139544862318485724),(972,1139531116342493384),(973,1139547610761887858),(974,61484137663792735386492122205717807131),(975,139104060407989),(976,139104597278829),(977,9335169523761758765171),(978,1049465171377447046),(979,96766419599393),(980,13355960682153647882282),(981,1139543212648366256),(982,1085497268072161425),(984,1058466323049865370),(985,8117288054694178029595),(987,1040449725651345608),(988,8154429267762761384050),(989,968390482010407111),(990,9335038907277064642675),(991,1139531116543623282),(992,1085485721589465289),(993,139103993348269),(994,9150670557827942711496),(995,139102785249468),(996,118211392749703),(997,13577348635934797389872),(998,1139531116342100001),(999,63779392733266),(1000,1139547610694828146),(1001,8892371096552592826482),(1002,9187577558973267247304),(1003,14564319433),(1004,1135043461982617789),(1005,139104060407869),(1006,139104060383445),(1007,8117553800061971415155),(1008,977398780709625990),(1009,986407080079573106),(1010,1139547610090717298),(1011,8043753311868605218931),(1012,1058466323519627468),(1013,1139547609688113266),(1014,118211594494102),(1015,129207784546474),(1016,124807925784691),(1017,9150666051478663774307),(1020,4026875930),(1021,8634067138824709456076),(1022,9335169526510470668403),(1023,931042135182645058132087799841),(1024,73752592532275843088703636),(1026,8338896712343852466290),(1027,8670956120073764397170),(1028,1121528813870252208),(1029,7718010906),(1030,1139539913509396685),(1031,1139539913509298381),(1032,9187464955233519591538),(1033,391843957262516250),(1034,940931148534689195368192213052),(1035,7453250304037310570635),(1036,6107168790),(1037,175930249510944),(1038,8486470661086043594866),(1040,1139547610761625714),(1041,118761685926023),(1042,8486475169637500305608),(1043,76473413581743949264609484),(1044,13208413754460270772294),(1045,1121523315976634537),(1046,13208386729564038815782),(1047,130306356666570),(1048,127008761307271),(1049,1121530463808970968),(1050,129206576603275),(1051,9187564043225643262066),(1052,1612345298024710151),(1053,596758131850837821648973447282),(1054,190221686366282),(1055,1058466873409683661),(1056,132506923425997),(1057,75264155639667351533183090),(1058,1121530461929537689),(1059,170430141235250),(1060,73752592536779443454320793),(1062,8707921672962785788108),(1063,14630977568),(1064,1040450275608510671),(1065,1121528814205984976),(1066,990895282450432033),(1067,1139534964968824946),(1068,21072592925),(1069,1139527816330846322),(1070,132506722099345),(1071,9335151511563212128460),(1072,432),(1073,15905824860),(1074,109416679050727388246532170),(1075,616562451916671906465533198450),(1076,76473450479738995181469876),(1077,186368428949510),(1079,990912328974811250),(1081,1139543210634739888),(1082,175930250043424),(1084,64987289796530653948436616),(1085,62126433763345),(1087,9298240006267967611082),(1088,76171182131347190535807180),(1089,76473450479738995181469900),(1090,129207314800794),(1091,76473745650166570851860680),(1092,9335174027361318961352),(1094,114859759901112008570535968),(1095,1139543212648267957),(1096,931043344219167655751412547668),(1097,1139531664151781490),(1098,76473450479738995382894798),(1099,139103053611165),(1100,13577366650333038239821),(1101,9335169523761758806131),(1102,76171514199764863985320051),(1103,8523377665534265466995),(1104,12618036865563303231567),(1106,1085494518957662409),(1107,1121523315976626377),(1108,8707921672962785788105),(1110,10402816060),(1111,9335174018015335997554),(1112,9335110967620351402099),(1113,1139534962686836850),(1114,1085495068377948360),(1115,8670956121169920614514),(1116,1058466873409249419),(1117,1085496717980950733),(1118,968389381894381703),(1119,94904587819736584939773992),(1120,1630361895557636173),(1121,7707625170971705306018316785516572),(1122,127008761258150),(1123,8523382168583599734931),(1124,1040450275608019079),(1125,9335174030110903435477),(1126,1139543212648243401),(1127,53199119357155449502834823),(1128,1135044009322422387),(1129,381),(1130,76473745654661923538010226),(1131,9187460451637516640371),(1132,9298244509318174679241),(1133,9335169526510537777267),(1134,205062408601640),(1135,121510733349021),(1137,1139544862318362829),(1138,136905572950073),(1139,1085496717980852429),(1140,1121528814004502732),(1141,136903762043084),(1142,1121523315976560841),(1143,8560329705974532849870),(1144,9298280537015010918515),(1145,8043753311868269699187),(1147,76171514199764863985188979),(1148,990912325082046578),(1149,175930249445408),(1151,1121528813870252205),(1153,1139539913106366621),(1154,119856968712249),(1155,623997044287575774020696080499),(1156,9335174016363585175666),(1157,9335174027361318928498),(1159,132503232192680),(1160,1139543212648358057),(1161,130306826453197),(1162,71032915275520298536501362),(1163,1121528813870227632),(1164,16174710961),(1165,8154447287659701821638),(1166,9187564032779678744752),(1167,1139547610493157490),(1168,76473745632143375913828466),(1169,129207314809039),(1170,9335174015815440072885),(1171,1044962122311327951),(1172,7859263322892843270280),(1173,1058472916428152946),(1174,968391028141899890),(1175,4132304886632550826000),(1176,9335174029561080512725),(1177,563016481458847816),(1178,75264524642104469267742834),(1179,1103511116020621519),(1180,986399382491603098),(1181,986406527370879090),(1184,224857711607857),(1185,1612355193965133865),(1186,1121530462802215026),(1187,121510599155912),(1188,1121520566325100658),(1189,129206509478033),(1190,9187564043225576104141),(1191,130306088231117),(1192,76171514199766512648708300),(1193,1139543212648243404),(1194,71032915262005098922950770),(1195,11878727712),(1196,157236270391328),(1197,4026941466),(1198,9187564043226314367183),(1199,990912328102027403),(1200,127007486197895),(1201,1630361895557480459),(1202,562999984958734358),(1203,1040449725315375251),(1204,21475328025),(1205,1121523315305160857),(1206,1135041810835865715),(1207,114363102470279),(1208,8670960626972464095346),(1210,1139540462862172328),(1211,4026925088),(1212,9335174031760506552529),(1213,1139547609687883890),(1214,1121515066619011186),(1215,1085496717511073962),(1216,9335174000970690699378),(1217,8338910223695174844530),(1218,1139547610694869106),(1219,1058472919582457970),(1220,1121525515335049330),(1221,4462667441651496664702395689869452),(1222,569518312461471699435135221875),(1223,116009685147786),(1224,1017932277471658098),(1225,70730204169238078947467402),(1226,117112015798416),(1227,981904030141407378),(1228,65288783476248604570755208),(1229,120960977551507),(1230,9335174026808475754610),(1231,1139544860908757149),(1232,127558852821161),(1233,517964540790104090),(1234,76473745587107379573063794),(1235,1053955568677117978),(1236,7717978134),(1239,14564384825),(1241,12683968544),(1242,12415533088),(1243,139102986330258),(1244,1139531116342476954),(1245,1139544862318485692),(1246,1139547610761887925),(1247,1687696),(1248,132505379938449),(1250,8486353553203423051910),(1251,972895730300936330),(1254,136904701657257),(1255,119860391796882),(1258,8597218685024632193230),(1262,1040450275608486038),(1263,8892262983769364078737),(1265,129207314800841),(1266,9298240006267967209642),(1267,1139544860908748956),(1269,13872496542763753201720),(1272,136903225057464),(1275,14631010331),(1278,119860592730187),(1282,76473745654671269923790993),(1283,170430141235238),(1286,1819518574713471015),(1287,968358042658816138),(1288,118207768879242),(1289,1121498024188764299),(1291,1121498024121827481),(1292,1067467472507240593),(1293,129207314800721),(1294,1058466873409659027),(1295,391843957262516253),(1296,1085487920612253835),(1297,26105536522),(1298,1121530463808970936),(1301,8670956118424497135763),(1302,1067482319001608397),(1306,11812519979),(1310,132505379922118),(1311,162181455118376),(1314,1139543212648267893),(1317,1139544860841803964),(1318,14161445043),(1320,1139543212648169648),(1323,129206173704365),(1327,132506654941329),(1328,1010267275345448851108805279782),(1329,114363102224523),(1330,138552290705532),(1331,213309081354280),(1333,1121528812259319953),(1334,1139547609419391129),(1336,1062978719373934731),(1338,1121528813870317752),(1339,27506161791550352840015878),(1340,1121498023584923801),(1341,7674768860558251925640),(1342,76472675437228434505547921),(1343,15827824379233628250182),(1344,66498483964537087903039633),(1346,4787193425973211725245748555784332),(1347,66196547657538609962229900),(1348,76472675473257231524511897),(1349,1085494517749383337),(1351,65288783476248604570755222),(1352,7674566196924947456136),(1356,136349911293980),(1357,136353266909241),(1358,1121530463137374361),(1359,626446022704158281875865084041),(1360,139100905865373),(1361,1666395090623094871),(1366,138553095847963),(1368,56825306493165181198278796),(1369,1139531116342124698),(1370,9335169515515353694236),(1371,76473708761179823500034248),(1375,75264524642109967430238414),(1378,16643391520),(1379,1139547609688113333),(1380,1085497818096238760),(1381,11812552743),(1386,1277985),(1387,995415378242396298),(1390,65289927079803932852248712),(1391,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c064c29507d9 0xc5401080a305ea 0x33604580c1017a 0x47e31287a10935) (w 0x17942b1827b0769 0x1b241b88393023e 0x1cd435686a50d52 0x28c28d87eb0d32)) (q (w 0x197c226835b0692 0xd0412582bf003e 0x8417a8295000a 0x334148877b05ee) (w 0x2f44cb8681068e 0xc5404580c10d2e 0xf4c0758a76823f 0xdd41da83bb0726))) (q (q (w 0x1abc31b85d50bca 0x28c34c86ad0d52 0x197c08f87d50d2e 0xc5417a8295057e) (w 0x8400f800d000a 0xd241258249068e 0x265c148834106b6 0x22c06080bd019a)) (q (w 0x2f605183ec8043 0x336010808b141d 0xe0417a82950179 0x48a05ec3150042) (w 0xe043c480bd019a 0x841c0878d0042 0x3363738020817b 0x19543b681bb0985)))) (q (q (q (w 0x1024302874b01d7 0x33415a898f062a 0x3360108337017a 0xf9c35081f50c89) (w 0x47c1f386a2823f 0xbd414a85310e06 0x102420d895d0946 0x7d4062411f8612)) (q (w 0x9ee1f386a103bb 0xbd428c82950e06 0xbcc184811f028e 0x2b544fb8570823f) (w 0x1d9417a804507fa 0x7c05d82f3023e 0x1d7418a80a3138e 0xd641ae80bd0116))) (q (q (w 0x841be83810fce 0x10456a401f819a 0x12a43ea4045823a 0xa54022827b0a22) (w 0xbd4297819505e6 0x1d7447983150146 0x1f9c1ac835d0116 0x1814066837d0702)) (q (w 0x2f42048021003e 0xe041d287e6803f 0x7c05e802106fa 0x31c548401f819a) (w 0xc5406482f4817b 0x841c080cd0146 0xcb437a87028193 0xbcc0648021003e))))) (q (q (q (q (w 0x1bba00fc0210702 0xd1404a4021873a 0x33612583df0193 0xca208fc8e702b5) (w 0xb141a5807f10d6 0xcc02f82550c1e 0xf741d4407f8ae2 0x25dc1aa81c682b7)) (q (w 0x71e2df836704b2 0x6cc1ba83150e29 0x2ac20c85ad0baa 0x214400f89dc8157) (w 0x9ec133802084f7 0x206c1db88fa8043 0x86439542918442 0x7d412082fd032e))) (q (q (w 0x225c52281268577 0x1cac56f84250432 0x170215fc47b095a 0xb12169c40311ce) (w 0x253444d4313816a 0xc8e13d847b12a6 0xacc4408a2d08b9 0xacc4f187988653)) (q (w 0xcf43d84341866e 0x218c2e543439256 0xdae1ec8886868f 0x20ea1b8c3311291) (w 0x1b0c39342d385a6 0xcd44a4437d84f6 0x174426888e4866b 0x12ba1bdc37b0b5a)))) (q (q (q (w 0xf8c29c43a59382 0x29c2b8436186c2 0x15a411e43b58cde 0x4940be423d8236) (w 0xcac12643c1833e 0x934195879887b3 0xf9e19d800a87bb 0xcec1c6825b1039)) (q (w 0xfb640c869887d3 0x110e07687210235 0x100c3f1880d0b81 0x9342e082608893) (w 0xe1c46483e684c3 0x114e20181fe87cf 0x11a60b68141026d 0x47439a809f0d59))) (q (q (w 0x4dc0b0815f01aa 0x214234866502da 0xe3c19d84cf037e 0x24841f3800b0756) (w 0x172c15482b1059e 0x112413087ef0902 0x216229840310ae 0x2419d880509f9)) (q (w 0xcb41c340d58806 0x5b62e0826102c3 0x114c06a816f0015 0x356201816d0fde) (w 0x100c0b6816f0fdd 0x131c0c9866484c3 0x354130800b0676 0x100c0b687ef08a6)))))) (q (q (q (q (q (w 0x28c2ce4085810a 0x103413b850481ab 0x2254447416d8856 0x15b408d426190d2) (w 0xf3432042a983ce 0x9ec1d181568757 0x1b9416a892282af 0x1f8c40e84050fd2)) (q (w 0x23c04680870a3e 0x2361d187e2810f 0x7ac506813d0aa9 0x22821e6c0b5108e) (w 0x6ec15443e7875e 0x2dc1c3442b8c56 0x17bc09685ac8893 0x3260648680825b))) (q (q (w 0x14da143c28700dd 0xcac417879f138a 0x3d436287990e62 0x1415a86410086) (w 0xcac3a888ac8657 0x129c0ca445381ea 0x4cc09a8147092a 0xfac23181010382)) (q (w 0x21bc04482d5080a 0x10c07a832b08a6 0x19041788009000a 0x40615a8227056a) (w 0x4d633583950e5d 0x105c0e640a18142 0x17cc1ab85110383 0x1b0c0e088f0839b)))) (q (q (q (w 0x10c00481cd0e9e 0x210a0e0c0f50ea2 0x704198874f0d86 0x2d439685f08383) (w 0x93416a83c3062a 0xbd412786c50382 0x4042a7869705e2 0x2b5406f82b5000a)) (q (w 0x1f7c00d41c181ea 0x242a00dc2e111aa 0x6c44382d70f7a 0x1b140e087990e62) (w 0x6e08082b505e2 0x4c43b7802d0141 0x1bd43cf8537045e 0x30417886c5105e))) (q (q (w 0x92c413402d8d2e 0xd8c09a402d805a 0x14d44f381d10266 0x1e14095835b06ba) (w 0x1e64398802d1442 0xbc417a824f0d8a 0x2406080df056a 0x6c07a8ad5000a)) (q (w 0x362016c1010d2e 0xd5c1ae892902ba 0x2860958697026a 0x1b0c071839507e9) (w 0x1e1409580a10e9e 0xbd412786c51442 0x30406f82b505e2 0x6c56a80050012))))) (q (q (q (q (w 0x28607a81010d2e 0x1abc1b387790479 0x38e34b80b50d52 0xf3c1e183150625) (w 0xb43a880a101c6 0xad417a824f0036 0x2b5406f81010d2e 0x36409a401b81ea)) (q (w 0xd740e8804d00d6 0x1e64398853513ce 0x129c52b8511092a 0x20bc0ca87e9126e) (w 0x261c20a87f105ae 0x2b5400d865b08c6 0xbc417a824f0d8a 0x37c15a854f0d2e))) (q (q (w 0x2406080f50086 0xad41138101000a 0x1aec43a86b88037 0x6c50e800a805b) (w 0x1ae155882c809b 0x84a050c29f12c5 0x15c2071c2110072 0x2ac2080c95b03c2)) (q (w 0x9e2095c1a70136 0xfec10e86dd0eda 0x25dc32b865502fa 0x4c635b85dd0c9e) (w 0x4ce0f980a70855 0x161a09ac59d0d2d 0x194c325415d806a 0x18b42d2859702d2)))) (q (q (q (w 0x4c40e0c56310c2 0x19320e6c6b70d62 0x7340ab868f0382 0x9620abc4090d6e) (w 0x4cc3388157043a 0x204c34b842b0162 0x10da0abc1bb0c56 0x100c19241c184ba)) (q (w 0x84e0d587aa839b 0x89e027822d0221 0x20cc0b184f3026d 0x5be0b78a70847b) (w 0xa7e21a87950cb9 0x182155c0a70551 0x1c2c17e42b5806a 0x225c27a43138c02))) (q (q (w 0x6bc545432b8456 0x8740a4892e86c7 0xbf42ee87050436 0x68e0d18702872b) (w 0x74e05c802503a5 0x28aa1fac09d0499 0xe6c21644178672 0x26411381368857)) (q (w 0x10b61d18a6c844f 0x25c221bc2af1271 0xb64036445391be 0x98c3b8446980ea) (w 0x144027824d026e 0x48c2078702809f 0x35c04e804e84c7 0x1c0c01281d301b6))))))) (q (q (q (q (q (q (w 0x47413181230172 0x9453d404f95aa 0x4743688ad50e06 0x48a027c123009e) (w 0x1a9a131c703004a 0x14dc357849f08c6 0x65c16b869f05ee 0x56409b818502fe)) (q (w 0x93423481d301b6 0x2744e086a90dfa 0x48c13180b901ae 0x474381804f15aa) (w 0x1bf4411824d019a 0x35c04e86f5000e 0x48c131811d0172 0x336027870315aa))) (q (q (w 0x11a435281970a85 0x98c17b811d04da 0x1aa436883a30d5a 0x48c066839d1382) (w 0x48a0e9c04f0e06 0x8e412b440f917a 0x11d6213854704af 0xe8c356838f05ee)) (q (w 0x3341ce89c10d52 0x120e02787030246 0x42404d823108d1 0x2b54131811d01fa) (w 0x14c4002870305b2 0x1c02786c305ae 0x3f609180cd0da2 0x21bc26987f30f9d)))) (q (q (q (w 0x1abc24186a501fa 0x74c20783150a62 0x1bb41d186ad0d86 0xe744e086d105ae) (w 0x13c3818123019a 0x158c31e850481fb 0xe3c0a1841f084a 0x48c06683a30d5a)) (q (w 0x1a94136838d098a 0x13e411681370dc6 0x3f426881d90fb2 0x1ab41c780b915aa) (w 0xe744e086a90746 0x13c3818123019a 0x103c18a83ca8173 0x134c23a86a504da))) (q (q (w 0x21bc39e853b0d5e 0x2e4088809b0106 0x1bb416c82d70d52 0xe7436886ad1382) (w 0x3341c786c30746 0xbdc0918ad50e06 0x13e08e8005009e 0x2e619c80f30789)) (q (w 0x13c05c895f0015 0x4544ad40b995aa 0x84410c812a819b 0x158440b8165007e) (w 0x12c08e81bb10c2 0xac56a804f0016 0x1ee446f87030246 0x2c07a80b90036))))) (q (q (q (q (w 0x1c8a01fcad5009e 0x2dc04c88df0da2 0x48c05c83df007e 0x1aba01fc70315aa) (w 0x2b5419c80f30f9a 0x3ce0d3806c8173 0x26c04e824d0056 0xf840258045055e)) (q (w 0x47405c86af0016 0x1c0c56a8123009e 0x26c11840b9807e 0x3f602583fd021a) (w 0x1bc03682811236 0x2a1c368824d0056 0x48c08e804b055e 0x43628d870315aa))) (q (q (w 0xf7c46f802b10f1 0x42c0e580f88257 0x26419c80930256 0x13c08e810d0016) (w 0x146c3818ad50246 0x2b5401f80b90e3a 0x1fb4126403f809e 0x2e611085408127)) (q (w 0x42e40582351351 0xb5416c84e30689 0x23c54f410d8496 0xec4042412b95ba) (w 0xdfc35682dd0d4e 0x1a2409182f70746 0xa040278271049e 0x158422541438d5e)))) (q (q (q (w 0x6ec26984c10c5e 0x74e1c38085062a 0xe040e682210761 0x1a6409181d3016e) (w 0x8f20e9c6af007e 0xb5c126830f08fe 0x23dc04e83fc845b 0x31c3d342359382)) (q (w 0xc3c16a83fd01fa 0x47414685b7046a 0x1c0c56a804b0246 0x2dc1c0800b039a) (w 0x50c0e986ad045a 0xfc34c86af0442 0x1c0c140804f04e2 0xd12116c12315aa))) (q (q (w 0x92c086c10d011e 0xe1c04284fb061e 0x4740e986ad045a 0x13c1388ad50246) (w 0x1abc11081430502 0x1a9a0a1c03f0d32 0x1a6417b814305ba 0x50e1278689007e)) (q (w 0x29b4481896b026d 0x84c2f141d3912e 0xa3420184150f46 0x225c16e86a703a6) (w 0x1a6434482f7049e 0x1c0c140804f04e2 0x74e01f812315aa 0x84e16b847b061d)))))) (q (q (q (q (q (w 0x93c16e86a703a6 0xfc34c868905ee 0xba20e9c2810286 0x18b42e2876d0766) (w 0x1df40b284190caa 0x100c0dd81d30da2 0x1a9c109828d07f2 0xa04138814305ba)) (q (w 0x48c17b804f049e 0x50e344803f0d32 0x169430f864703f5 0x158c21784dd09b6) (w 0x1ab41c781f50bde 0x74e11081230746 0x95a0fdc6af0d52 0x1a9435485470d92))) (q (q (w 0x48c1d186ad071e 0x14c426286e88427 0xe3408681fb0426 0xe8456a82f7023a) (w 0x1c0c4e086c30746 0x1b4416b82c3073a 0x65c3d3410d8246 0xf40fa82190476)) (q (w 0x43406880b70196 0x1a2456a803f023a 0x1b0c1d186ad0286 0x32e09186d105b2) (w 0x42a086c32d0705 0xe0c05183590f66 0x274086811d0716 0x12c09189c103f7)))) (q (q (q (w 0x652109c70315aa 0x864021823b032e 0x3ca116c03d0212 0x474116809b018e) (w 0x1c0c56a804b0246 0x1ab40fa81e90272 0x3ce43085970146 0x69c0348a131331)) (q (w 0x51c23986a680d3 0x10c1dd81950536 0xc3c08482d701be 0x1b4014802b018e) (w 0x1a24091811d00d2 0x3cc3818ad50096 0x84c34c84190bca 0xc541c5804f0016))) (q (q (w 0x32c1c180c90fce 0x154a034c03f0286 0x7ec03440c9833a 0x2b54027800b0096) (w 0x48c0a180cb0e06 0x1a405b838a80d3 0x1a609181430196 0x202c19684e70995)) (q (w 0x1abc110844b0366 0x18642cd80ed1262 0x9dc36540cb84f6 0x6542ed8139072e) (w 0x1b840e281651282 0x8dc11c895b0ff2 0x1b2425087ff032e 0x18f42ff80cb0d5a))))) (q (q (q (q (w 0x3b42b186550c3e 0xd2413d86a50d52 0xc0c18486f50da2 0x48c38186990186) (w 0x1a417b803f06da 0xcbc028824c80d3 0x298c0c7800b00e6 0x1c0c56a804f023a)) (q (w 0xcec024800a8197 0xfec1768991049a 0x1274233845f0d4e 0xfe40658195032e) (w 0x109c36588290272 0xbcc12781830d52 0x17fc2b1861f009e 0x1ab403487030caa))) (q (q (w 0xcec1c340cb8d4a 0x2a4443c800a81e7 0x2b5406582470056 0x1a4381804f023a) (w 0x1abc3b386a88197 0x4dc11581d9099a 0xa40d581a30106 0x184c3538405052a)) (q (w 0x252c367806f00e6 0x13c08e80490016 0x1ab4352838f007e 0xe841ce824d00a2) (w 0x32c56a80690e06 0x134c32440838246 0x2c50885f88197 0x119c22e884d0562)))) (q (q (q (w 0x109c4f581ed0196 0x101c091804f023a 0xfc2b1863d15aa 0x1ab426980830d4a) (w 0x50e45487c48197 0x51e26982210a49 0x1a406581430d51 0x1abc0a38467080e)) (q (w 0x1ab404185630c8e 0x6ec25f40cb807e 0x186431486a707f6 0x12ca0a1c6ad09a6) (w 0x1b8c21286a90356 0x1a4065838f0a0a 0x50c23384d30e06 0x1abc3568647028e))) (q (q (w 0x32e35285630c7a 0x12fc26b84d50db5 0x20a412881bb1286 0x17fc1fd846b08da) (w 0x4ac1c241438caa 0x91c0058a1104e2 0x47422e884d0562 0x4ae3818ad5009e)) (q (w 0xfec14d8143089d 0xe5c12285d88287 0xbec2a3850706a6 0x1f2c24d823905f2) (w 0x50c353812b08ce 0x101c061836d084e 0x18f430f86ad0d32 0x1864314860d0ac6)))))))) (q (q (q (q (q (q (q (w 0x48c06586890d4a 0x4ae354803f0106 0x119c3d182490f89 0x1a9c1fd829b089e) (w 0x101c08288db1106 0x1a9430c860d0d32 0x69c03941438d12 0x113c2338a850456)) (q (w 0x47435383fb0536 0x1c0c02886890d32 0x12043d141a395aa 0xe8436888970346) (w 0x32c0a1812b073a 0x2b5435286190c1a 0x48c0418069007e 0x4ae05b881c8197))) (q (q (w 0x151c0a1c2390f95 0xb7c233847d0d52 0x1ab42b1861f0562 0x68c2f086a68347) (w 0x10642f2838f0da2 0x68e381804b0d4a 0x68c1c5828704e1 0x1a408e8509062a)) (q (w 0x1a2401f8699012a 0x48c095800b0096 0x32c56a804f0106 0x31c03741a38e06) (w 0x1b24171849a838b 0xb7c233847d0d52 0xeec14d86a7049a 0x179434c8315065a)))) (q (q (q (w 0x7ee2b1861f0832 0xac0fd80d11049 0x42402080df00de 0x2c02581a3017a) (w 0x13c08e87030d12 0xfc04a8ad500d2 0x20c09180cb0256 0x1aa426885228083)) (q (w 0x225c4ef86af0faa 0x1a9c014802b026e 0x48c08e88351522 0x20e1e7870315aa) (w 0x20c00580b701e5 0xe8c027809512fa 0x122c53c40bd8246 0x2dc04c832f01b2))) (q (q (w 0x8042b740cb8746 0x20c024895109e6 0x29ac065800b106a 0x13c46b8897120e) (w 0x48c1d1870315aa 0x26a2024c0bd023a 0x263428b80a303da 0xac3f38879050a)) (q (w 0x1242f38567048e 0x1c0c56a804f017a 0x12608e81230746 0x7b43c089d50e25) (w 0x13c4c680a31352 0x1c8c0bc40838746 0x2dc04c832f0a12 0x1c0c56a804f0106))))) (q (q (q (q (w 0x2a02041c1230746 0xcbc1c3824d011e 0x1e1a05ec0b70132 0xe1c1c5875d049e) (w 0x76455082308197 0x33c063856f007a 0xfec32a85ff0196 0x2a4403986a70052)) (q (w 0x2f4005804b106a 0x2b54027808311ae 0x48c1d186a50e06 0x1a4020811d0092) (w 0x1941264083807e 0x4444e78187013a 0xac11880fd026e 0x12c54880730052))) (q (q (w 0x2b54091811d0016 0xfa405e40658e06 0x8c403940bd816e 0x25f405e80648197) (w 0x13c02480830fd6 0xe8c3818ad5007e 0x10408e80690246 0x41c0e880ca8083)) (q (w 0x4741c380d9011e 0x12604c80b700d2 0x74c35481ab0865 0x196357837d0d12) (w 0xb0c02882cf0092 0x1041978897049a 0x20e1d087228093 0xeec227834d064d)))) (q (q (q (w 0x18642f2860d0772 0xa6c16f84670832 0x102c49586a70582 0x1a6406f80790012) (w 0x259c10c880b0d12 0x144084811101be 0xdb4041824d0092 0x2dc034803f023a)) (q (w 0x1c0c04c8041065e 0x3b4405404995aa 0x225c35782210d32 0xfc13d8095113e) (w 0xe1a03ccad50082 0x2741a28a91018e 0x37c10c880a8107 0x4740418109007a))) (q (q (w 0x2c0258069007e 0x1c0c56a804f0092 0x2004086408380f2 0xb7c0d5848c811f) (w 0x74406c808f049a 0x614550813703b2 0x1cc4c380290056 0x11401e804300de)) (q (w 0xfc034811d0212 0x124005804b0082 0x1e43818ad5009e 0x4740e2403d8106) (w 0x124005804b00d2 0x2b5401e8703009e 0x1dc0ac80da8087 0x2a8406540778052)))))) (q (q (q (q (q (w 0x1a408e804300ee 0x13c024800b0096 0x2b5401e809b0e06 0x9340c38a848087) (w 0x1cc014802b026e 0x26c04e804300de 0x2c0258079007a 0x13c08e8ad50e06)) (q (w 0xf60248069007e 0x1c0c56a811d1315 0xb0c03287028087 0x225c4a3839d049a) (w 0x1a40218ad50742 0x124005804b0082 0xf43818ad5009e 0xb7c0d5848e8087))) (q (q (w 0x12c04a8085008a 0x51a03bc70315aa 0xb7a03cc46711a6 0x1c0c56a804b008a) (w 0x1144a38064808b 0x2a84357807700f2 0xa406880d3030a 0x10c3db806f00e6)) (q (w 0x934356804b0586 0xe8c56a87030016 0x12401e839d0742 0x1a401f804f023a) (w 0x1d0a01ec1230082 0x12043cd403f9296 0xe2c380838c8083 0x1da413589928087)))) (q (q (q (w 0x2d440c4005800a 0x12602f8572808b 0x12e00880130dbd 0x8fa027c2430545) (w 0x6cc25d40658442 0x19ea037c2c500d3 0x100c130407787c2 0x1a94307868880f3)) (q (w 0x4fc2aa85828107 0x26e0768698811f 0x2763758233076d 0x1bfa05bc201151d) (w 0x2f6212850b0dae 0x242063c43510b9 0x2743264091816a 0x18642cd8689016a))) (q (q (w 0xa4204ec8610b2e 0x18642cd85630b4a 0x33e4ac86a28197 0x10642af809b0be1) (w 0x2d42b840d18d2e 0x71a069c9f70d2e 0x1aa435786a70442 0x3f60d583a481e7)) (q (w 0x52083c4df0445 0x2b5429f4015947e 0x43602a89748213 0x268c4a9889f0d2d) (w 0x4341e783e5112e 0xe52086c47b1222 0x16c35681118376 0x21842cb85ab092e))))) (q (q (q (q (w 0x5e643a86ae82b3 0x16c1ca41858d5a 0xcfc038830c830f 0xa5c08686af028e) (w 0x3b42f083bb0d4e 0x1a5c34c86ad063a 0x125c2058159007a 0x1ccc39f859b0212)) (q (w 0x216c31040718c32 0x198417e8a5f0432 0x16ac084805b0d5a 0x612086c07110c2) (w 0x4340a3c8610b56 0x6bc43289a0821b 0x1a9c09b829b0872 0x41403c889300aa))) (q (q (w 0x1864306870305c2 0x8ec2c081e880f3 0x17439a85510442 0x21842cb80b500be) (w 0x175430c873f01ce 0x56601e86970832 0x1fbc07841858816 0x6cc0b28983130e)) (q (w 0x1aba078c44b0ff2 0x4240868079030a 0xc4a038c69900e2 0x21434b40798442) (w 0x302084c0a3016a 0x37406c80250116 0x30615d86908117 0xc8c466894706f9)))) (q (q (q (w 0x1c406080d104f6 0x192a060c8610b56 0x2c410e814902d2 0xc4c2ee862d0dfe) (w 0x1a443468a9b1032 0x36643085970312 0xc0404d86d10769 0x364068827b0e82)) (q (w 0x1a4a060c0710182 0x206206ec69110ea 0x37406ac0d101aa 0x1c406088610b56) (w 0x15444981368183 0x6160388688821b 0xf8c44b87850381 0x13b40c587dc8313))) (q (q (w 0xbcc18087850f8e 0x99c3e987d70e9a 0x6fc459418b84f6 0xadc41881370016) (w 0x68e2018911088e 0x6140c5818901a5 0x6a454541bf8182 0x6140c580d28383)) (q (w 0x15409b41c58182 0x9740e081c50656 0x6fe0c281bf05e6 0x6540b280b50885) (w 0x4dc10c85a30282 0xcac02a885b0a62 0x1e1427580d30312 0x62c34b81bf060a))))))) (q (q (q (q (q (q (w 0x50606081850346 0x1a4c1108a9b04b1 0x1aba0c2c14100e2 0x1dfc31180a312ca) (w 0xc043c286d1065a 0x504060827b0e82 0x246454540c1830a 0x2d44b24185826e)) (q (w 0x50435786ad03ea 0x30634c80c10d2e 0x249c1c781390179 0x1a2205ec27b0c0a) (w 0x30438180710306 0x1740ce864a80e3 0xaa410e80b10bba 0x1ab435481bb0626))) (q (q (w 0x1c407686890e6a 0x30634c80d50d32 0x1a5c04d80b50215 0x1aa2060c0c1007a) (w 0x86c06440d580e2 0x9640be8a23043a 0x35440c805d0e6a 0x2ea064c6990d12)) (q (w 0x167401083ab0012 0x42440c4005800a 0x2d409a40bb8182 0x843bf41358146) (w 0x141e086608043 0x1a5a002c2670042 0x32406a8005008a 0x167434a40058176)))) (q (q (q (w 0x1a840fa80c50146 0x2552002c0c9000a 0x281c4c18139000e 0x21842d685970366) (w 0x2d406084030e6a 0x86002803d0d2e 0x17ac1eb83ff1181 0x15542ab834d0bee)) (q (w 0x17c2f0815900ba 0x26c35389a701ce 0x1a5c56a80ff0d12 0x183420c85e50baa) (w 0x28d2022c03d0c32 0x102c02240bb832e 0x1a6400280210182 0x23141fa81b08043))) (q (q (w 0x4e42e084030cca 0x21842cb894b140e 0x1c409187030e6a 0x840608ad5023a) (w 0x116002803d0d2e 0xc542c583f9099d 0x1841f881690542 0x281c00884190bca)) (q (w 0x16b42cb81b30372 0x1a6439a86a710c2 0xf434b80b5024a 0x1401082e1008a) (w 0xd6c4dc40058182 0x1cac56f824d0a1a 0x288c02c40218ffa 0x1662c4816a808b))))) (q (q (q (q (w 0xd4413e87331185 0x244409b40718b4e 0x1eb4398888f01f6 0x38403840c188f6) (w 0x21d42c781270b22 0x1cd411084d300f2 0x26fc06086ad0d5e 0x52038c005075a)) (q (w 0x193410e821b033a 0x165c39a81bb05fa 0x1a242b188610b4a 0x1c403cc6a90d5a) (w 0x6742ba40718816 0x51a060c64d0332 0x1c60388005035a 0x1c4064c0c10d51))) (q (q (w 0x37c44240718d12 0x1914392867a81ab 0xdf434b80b5143e 0x1cd40dd8961009a) (w 0x3ee00280710566 0x100c41883430015 0x14038801b01f6 0x3ee23d87a280e3)) (q (w 0x7320a0c0b503b9 0x100c3b183311256 0x9d449986ae82b3 0x2b541e788df07c2) (w 0x1cd405a89a88313 0x65601e818b8d2e 0xef41a341a380e2 0xf6c1f084fd0d5e)))) (q (q (q (w 0x1d7a0d6cad5079e 0x56412689c104ca 0x9420182d31176 0x93c0a286e88363) (w 0x2d40e68315058a 0x22e447c800b0362 0x48c34b8005035a 0x1c401e870315aa)) (q (w 0x602038c1a30806 0xf840a341458b4a 0x1aba0a3c0050a7e 0x1ab456a83e10172) (w 0x2e600283cf028e 0x3d41e3843707b1 0x1a0c0dd8858828f 0x1ff41ec87fa8347))) (q (q (w 0x6820d6c409114a 0x16340a781ef02ce 0x1b040dd864d1036 0x169401680dd092e) (w 0x442016c0710ac6 0x156c2b185a500b6 0x6b406e802d0caa 0x169424b80b9000a)) (q (w 0x22a06ec0710ac6 0x65c54583110252 0x25dc0f6877f026e 0xcac29a821904b2) (w 0x9241ae835706b6 0x1ff402a87fb057a 0x22c0bc802c8117 0x158c2d2853f01ba)))))) (q (q (q (q (q (w 0x1e405c8071000a 0x2a016c1950816 0x7ac41880a3118e 0x1e600d86050272) (w 0x874045c1670421 0x3a400881f10c96 0x1a5c04885f1108e 0x157c2ad856100f2)) (q (w 0x106432a88610376 0x1c420480050d72 0x62c0fa80bc80f3 0xb4038840900f2) (w 0x40430b402d832a 0x158c2d280e1043e 0xf843a6810c80f3 0x23e43a7800a8173))) (q (q (w 0x2e205ec33707c2 0x1a5a05cc0bd04da 0x2e435740bd8b26 0x2d433d82210d2e) (w 0x1cd4062807904b2 0x2e60168071000a 0x2e406ec0c90d11 0x224c4e081848173)) (q (w 0x2b5408287bf051e 0xfe4264410d8e06 0x89423784d108a2 0x17b40a4892f02ce) (w 0x49424b810d0d5e 0x18342b186470b4a 0x16b40da81b30c32 0x19542ad8a07016a)))) (q (q (q (w 0x1382086c03d0d2e 0x155c3ba86390862 0x18f410e805f00ba 0x16b40da81b90ac6) (w 0x15ec000813e8223 0x6744a085530b9a 0x10642ea823b0332 0x411081108003)) (q (w 0x6d4503810d0d52 0x1cd432a85ad0ab6 0x1a5c3538689016a 0xeb420580b9007a) (w 0x1ab40168071000a 0x188c051812c8003 0x9ec19b838f03ea 0x2e40a086968173))) (q (q (w 0x1401686ad0002 0x43608686a68173 0xfe43df82950a95 0x4e421186f505ea) (w 0x2c0f4826b0ed2 0x23e40d9855b0c1a 0x6242d686550c32 0x2d439a810d0d52)) (q (w 0x1a5c56a87030d4e 0x400d80b9007a 0x1401680710d5a 0x1602485708003) (w 0x1fe2016c9a70d31 0x75c117404981be 0x1e3c4e083bf01ee 0x11ec52880210e56))))) (q (q (q (q (w 0x65c5624021896a 0x5bc04b880d0042 0x101c23d845d04c2 0x134400b40218002) (w 0x59401083e10f2e 0x4203879104c2 0x8606c8686802f 0x6ec01081870d59)) (q (w 0x19542ad85630b4a 0x28405687768043 0x86c10e813b027a 0xbf438283fb018a) (w 0x68c33e867f1532 0x19542ad85630b4a 0x1e40dd88610ac2 0x1de41fd86b28173))) (q (q (w 0x14d410c825905fa 0xc5426184c109a2 0x1db42b185a50ff6 0x2e433b40d98caa) (w 0x6ec03c80d907c2 0x186430680210ffa 0x5e24b8001002e 0x512010c18f057d)) (q (w 0x2e64fb82170b32 0xe2412482eb0f89 0x28c1e7831501f6 0x179408d883d0776) (w 0x85c34b859f0abe 0x1e440b280ed0e3e 0x239c23d8953052a 0x3660dd84070e2e)))) (q (q (q (w 0x2e406c80210d41 0x1c5c0b282b30376 0x5c00084070f22 0x2e63e083dc8043) (w 0x1694325819b00c1 0x12c056816702d2 0x1a9440c862d0ac6 0x1a6404d86a70d5a)) (q (w 0x8400b82e10002 0x38455a83c88097 0x13c0a640d981be 0xbd430385bd049e) (w 0x2bc01b854d0006 0x1a5c06c85710166 0xb8424b82950172 0xe32a85ff075a))) (q (q (w 0x9e41f087db04b1 0x113c0b384670346 0x158430680030b16 0x218430c85ff0eda) (w 0x1acc35c83fb0caa 0x1ff424b851b0002 0x3843ce867a8007 0x65c565404f81be)) (q (w 0x25c2ee86ff02e2 0xc32a855b0e6a 0x5c010804b0036 0x6640ce815c8007) (w 0x1d1c2ee862d09ae 0x18f404d86ad0d52 0x113400180010ac6 0x1af40608690802f))))))))) (q (q (q (q (q (q (q (q (w 0x3640b2862c8043 0x101c01082b308ca 0x12e50d849a8043 0x2acc18a81190589) (w 0x95406f80e10cf6 0x119c301849a815f 0x135410c85391282 0xbf41f084d109ae)) (q (w 0x1a240c087470bba 0x5c01086a5084e 0x187c2d280030d52 0x2ce00085630c7a) (w 0xacc22e84670095 0x158c213861f0166 0x101c01086a50d52 0x5e00b80030002))) (q (q (w 0xc414a807d00c1 0x8617083f705ea 0x1f42a6831b0e6d 0x2842f082511182) (w 0x1794344802d13fa 0xc635386990832 0xc401087350781 0x20a4355824f0032)) (q (w 0x1a9c35686a50d52 0x17fc3a586990136 0x5c30c860d0caa 0x115200cc0010006) (w 0xb9417384a10176 0x862b1861f0d12 0x28c01080430cf1 0x1b242b8824f0272)))) (q (q (q (w 0x1aa402788290d56 0x1d2c35386ad0d4a 0x17fc3b6860d0032 0x106432a86190abe) (w 0xe0008003002e 0x149c29281fd02f5 0x88440d864f0452 0x191c35686af09a6)) (q (w 0x113400185630b4a 0x8840934017892e 0x1aa435784d3084e 0x400b86ad0d4a) (w 0x11bc22840178006 0xd3436d401982ce 0x5b4112814f1182 0x183412c85410452))) (q (q (w 0x169431e86470bfe 0x1864110864f0f9e 0x1abc26985630caa 0x1d2c35386ad0d4a) (w 0xe0008003002e 0x82422882c70b15 0x156430d8639069e 0x19543b6821b043a)) (q (w 0x5440a4806a802f 0xfec12c817d002e 0x3c01b85548043 0x82c10485710b16) (w 0x4bc31c834f037a 0x1db410d821d0ab2 0x6dc10a40318caa 0xde2b8895b00f6))))) (q (q (q (q (w 0x86429b85d30a69 0x13e559867a8097 0x1cd4035c0b50189 0x13c19b807b8d2e) (w 0x1abc07080df0006 0x2d405e404f8136 0x96c55b407d8146 0x101442b8785147a)) (q (w 0x6740cc864a8143 0x83a059c64d00ba 0x21841e080571446 0x1d4c25840578ae2) (w 0xe3c439838b049a 0xbf40cb809f0432 0x158c2d285dd03ea 0x25415d840510ae))) (q (q (w 0x15c405185630b4a 0xc20c855f0cf2 0x584126409f8002 0x10c420825b12a6) (w 0x28c04f86790142 0x420c85710abe 0x12c352409f8006 0xbf431e861f0d52)) (q (w 0x19e404a85630b4a 0xc00084190abe 0x12e02786ad013e 0x78c03080350db1) (w 0x93c36580ad00ae 0x3c05182e10086 0x19542ff85710d52 0x27c025807b0d4a)))) (q (q (q (w 0x1abc356804f0002 0x1ee1c785468097 0x21bc04982ad0809 0xf8405f83370112) (w 0x29c34186970ce6 0x27e0518079016a 0xab422b83610125 0x1cc43cc82190c2a)) (q (w 0x1fb404382fd080a 0xcdc04485930fc6 0xc025809f0cf2 0x157c05185630b4a) (w 0x13c00085710832 0x101422986d0810f 0xcdc04487e30fda 0x29c34286970cea))) (q (q (w 0x28c0438079016a 0x13c00180010ae2 0x169443a40038096 0xe35680030ac6) (w 0x10e021892d0f75 0x18544bf856707d5 0xcdc004893b116e 0x12e06a85f08013)) (q (w 0x1a9a027c1950005 0x27042fe84eb0f2e 0x6bc014807505ee 0x41402a8893026e) (w 0x2b5401e8697023a 0x1a2438181230d32 0xee43138528810f 0x183c1c985c68127)))))) (q (q (q (q (q (w 0xeec08b805f00ba 0xa7204fc03d0d2e 0xebc45082c50726 0x39c1e983d1013e) (w 0x95420c85e50baa 0xb2050c03d0d2e 0x1fe40b280a10126 0x1a6404386af0442)) (q (w 0x10642f285630c8e 0x1874448402d8d12 0x177c1dc8317052e 0x10642f285630c7a) (w 0x21e2dc86350bee 0x1be404f861d07cd 0x17542e285f7010e 0x1a5c12a84190bca))) (q (q (w 0x1be404f4087807a 0x1a5c12a83ef0536 0x1874217409f807a 0x8840508899102a) (w 0x27c20085f7010e 0xb435484271052 0xf434b868904aa 0x191c30f85a50d32)) (q (w 0x10642f285c50ac6 0x20e2016c6550bfe 0x17dc01a854d0802 0xe4c30e836f0e6e) (w 0x27e0c18702810f 0x28635286ad005a 0x2e612182c908ed 0x16c42d983931121)))) (q (q (q (w 0x2e405dc3d70bd2 0x109c1dd83b9069a 0x8e403d88488173 0x1bd4250889709d6) (w 0xc5417882f7060e 0xe4c2a3407b884e 0x12841a4823908ee 0x177c17882f70dea)) (q (w 0x113405c829500f6 0x187c090803d0d2e 0x10642f285630c7a 0x1c441eb407b884e) (w 0x11ac164849a8173 0xeec1dc834d0176 0x17942b1863d0c3e 0x4436540bb8832))) (q (q (w 0x2f61c9836f0b8e 0x2f436984d10419 0xe4405c40bd862a 0x94c05c40bf8726) (w 0x2fc369837306aa 0xa6415080bd0bbe 0x1ec20286a70176 0x2b5409086970d5e)) (q (w 0x158c31e87030246 0x19542ff84190baa 0x1a943568427007a 0x50a03dc0030002) (w 0x2e636985470a3a 0xe4c04382ff0e1d 0xd3418f83d30172 0xf434b83bb0772))))) (q (q (q (q (w 0x158c31e861f024a 0x19542ff84190bca 0x24c3534087884e 0x1c3c2dd409386ce) (w 0xf4405c839305fe 0x21c01d809307a6 0x1ec11087f902ca 0xb8405086a9084e)) (q (w 0x18f432385e5005a 0x1a5c2b184190c3e 0x1a640278125007a 0x26c35680010d4a) (w 0xe4c217402d8006 0x2a01dc03d0d2e 0x57c37a824d004e 0x35c06d89290132))) (q (q (w 0xa400d801f071e 0x4dc34482a706ea 0x29f405783c9062a 0x47403b87cd1512) (w 0x10642ea803d0d2e 0x37c3818ad50246 0xcc43ab40278226 0x1ca203dc01b067a)) (q (w 0x1b43fd87cd0206 0x1a5c1bc831500ea 0x47423c85d5007a 0x4dc01481af022e) (w 0x106402a804f1126 0x1dc3818ad50246 0x1a2412a802d0242 0xf434b80010d4a)))) (q (q (q (w 0xbe43ff40298006 0xde402e8319096e 0x187c01e869700be 0x10642ea85630c7a) (w 0x20a421381170076 0x1a9412a86550bfe 0x100201dc03d0d2e 0x18743fd85f7089a)) (q (w 0xba401282f90d3e 0xf0c07a82950016 0x183c1bc83150f9a 0x10642ea85c5023a) (w 0x17fc41487030246 0xf434b82550caa 0xec08b8ad511f2 0x1a9434480290d52))) (q (q (w 0x48403b80010d5a 0xc92012c02d0006 0x1964491840500f6 0x1c0c56a88f90612) (w 0x138410e88dc8053 0x1aa401a84270ff2 0x6d40dc802900c2 0x7dc50381e7027a)) (q (w 0xb840ca8735016a 0x1a5c3578077004a 0x158c31e8121024a 0x1a9401e86550ab6) (w 0xc01681150d5a 0xe4c18c40258002 0x183c02f837900ba 0x1494165811704aa))))))) (q (q (q (q (q (q (w 0xf434b84d30a82 0x10642ea85630c8e 0x155c1bb40298d4a 0x17c1bc805d0102) (w 0x95401481170baa 0x1a9420c803d0d2e 0xad2014c22112b6 0x23e4005800d0372)) (q (w 0x13c04f86a90312 0x1fe401486890036 0x454012822112b6 0xeb409286ad15aa) (w 0xe0008003005a 0x7b410c89f10149 0x1eac0cb817d12ee 0x193c53240258e1a))) (q (q (w 0x26541268917032e 0x76c029402991a2 0x289416683a712da 0x7b410c87510a2e) (w 0x65c23e817d12ee 0xa447f880910a6 0x960018435004a 0x1c344bc84ef1381)) (q (w 0x6ac404402d88f6 0x3e4033810e8077 0x15c4308875b01be 0x20cc05181d506d2) (w 0xe6c27d838714ea 0x23dc4e084190abe 0x1a8a027c00311a2 0x96425e831d0442)))) (q (q (q (w 0x29d441981ed09a2 0xfb2029c6550eda 0xfe402983a70152 0xc2c02786970666) (w 0x10d4012802d0076 0x232c12640258006 0x26f4487402d91d6 0x16bc24382d502a6)) (q (w 0x1dcc453802d122e 0x694404402d8006 0x14e21a8333157e 0xb401481911011) (w 0x94204877300a6 0xe6c46540298006 0x10d401d89c10666 0xc01d8028805b))) (q (q (w 0xa40168289009e 0x9600180250812 0x1704426882b1591 0xa62808403023e) (w 0x144a016c4411269 0x65c09b84e9136a 0x10d447f880906c6 0xee4df8003004a)) (q (w 0x10844db80070fc1 0x7b44ab40078e2a 0xd5c2898007040a 0x139c41b839b06be) (w 0xa44df803b1382 0x1e0018435004a 0x372012c4ef0499 0x240c0ab4029800e))))) (q (q (q (q (w 0x1bec1198137112e 0x202c326842d12d6 0x18ac34781330ce2 0x1a2201dc003113e) (w 0x1c01d804f8182 0x1c1d1884e800f 0x902003c0d10006 0x1faa01dc1f1033a)) (q (w 0x1aba029c04111d6 0x2dc40d8137012e 0x1aa4094820f02c6 0x2cc3308a230746) (w 0x16c02e867b0d2e 0x169405180b50162 0x158c430881900f2 0x1a2434c809b109e))) (q (q (w 0xe7c44e40558006 0xab4475405b91ee 0x16c1e383c909f6 0x1b643f83c880cf) (w 0x3ba03ac0f5086d 0x1de19b84e5115e 0x1ee23d8a0514a1 0x19a2040c0cb0d75)) (q (w 0x7b410182590972 0x23ac5638137088a 0x19dc1f08903101a 0x244c298408780f2) (w 0x130c268831510be 0x20440054093897e 0x297c2b282048133 0x23a050c4350356)))) (q (q (q (w 0x1bac07281eb0296 0x234334408f8376 0x28c05a80a70d2e 0x9ec1cd87b6811b) (w 0x29e13a824c814b 0x133a054c4e71089 0x292057c01f03f2 0x13ec37240b191ae)) (q (w 0x16d422c88f70fd2 0xf8456a40b38566 0x133c4c780da816f 0x7ac0f481b303da) (w 0x934462802b0272 0x100c15c82ad122a 0xd40bb80588057 0x3c405862d015a))) (q (q (w 0xfe496803e801f 0x1e34126880704e5 0xce4224405993c6 0xce42be8386815b) (w 0x258412f804c8173 0x1cec52687e4809b 0x2f601e86968177 0x145205fc31d06f5)) (q (w 0x100a012c43b004a 0x162068c3f91546 0x242202cc7031296 0x235a06bc99d12fa) (w 0x23ac498824d13c6 0x26a06cc407101e 0x36e2f880df110a 0x218437b80d90d2e)))))) (q (q (q (q (q (w 0x115c31940d98006 0xd0427288210c16 0x1ce2070c42b00a6 0x86412c81ed135e) (w 0x36a070c7d101c2 0x36e34b88610dee 0x36600180d901c2 0x101c02a80c9010d)) (q (w 0x1a5a043c0d90006 0x3642268087013a 0x14c03b8094810f 0x1ce40f680c480a7) (w 0x1a5c05a8083071e 0xc06c808700a6 0x42c013809a80a7 0x2b5407f80bd016a))) (q (q (w 0x102013c0530d4a 0x9c06b83a707ca 0xc029812315aa 0x7b4055866e804f) (w 0x1d1448f838f074e 0x32c3574041817a 0x9c03bc44d00a7 0x1a640768364810f)) (q (w 0x215204ac6af017a 0x119c0c68545079e 0x59406f845f0526 0x1abc110858d1016) (w 0x21c20380270376 0x2ab40078570810f 0x12c34b400f8196 0x105c2d0800a8097)))) (q (q (q (w 0x1e4342804b0036 0x402025c8610dee 0x12c110881b01aa 0x19d204ec5630b4a) (w 0x1a5c0518667007e 0x33c2b880570e12 0x9c35f8aad0d46 0xfe43086f7010e)) (q (w 0x126402bc0130821 0x1b5443d84df00c2 0x17fc08080330c56 0x7bc110864f0caa) (w 0x6e42b185a51036 0x53c0f788bf03be 0xfc110864f1036 0x13fc22682e1013a))) (q (q (w 0x158c2d28087004e 0xce00188610ac2 0x18424c80570d15 0x17fc2eb84df0182) (w 0x3a40f7864f0caa 0x158c2d2881b0202 0x1724530403f8442 0x1ac4347805f000a)) (q (w 0x17fc08080e9007e 0x6e40f081df0caa 0x21842b081ef117e 0x169440d864f029e) (w 0x113435782210ac6 0xc01384ff0066 0xf402c4005810e 0x4c03784128067))))) (q (q (q (q (w 0x6e401a8061027a 0x2d404d844b0ff2 0x19542ff88610ac2 0x1c0c34c80630442) (w 0x2f401386a50d5e 0x21c002803305c2 0xce0f2801c8027 0xf3c1ea883f014d)) (q (w 0x139c292852708e2 0x33201ac3ad09a2 0xd2c01a84cb0366 0x2d42fa82c5062a) (w 0x158c32382210d52 0x95456a80ff0d5e 0xd605e86890d4a 0x10342ed84290731))) (q (q (w 0x1a418b805d0aae 0x39c2fa82c500be 0x1a6435480b50896 0x1a240618255006a) (w 0x13fc35286af0246 0x1405e8087004e 0x17942ea88610ac2 0xc32a85ff0832)) (q (w 0x203c32140058026 0x190c025401385c2 0x3c06582e11176 0x142038013089a) (w 0x10c33a40138006 0x15c434b87090146 0x12c55680cf0d46 0x210432188610dee)))) (q (q (q (w 0x9e001800505c2 0x65c48e842b01b5 0x1442080270c9e 0xaaa009c0130006) (w 0x23a428b402783e6 0x4a01ac3a70152 0x26ea009c005013e 0x6a40bf821909e2)) (q (w 0x22240b28adf0422 0x14c45d847b0f22 0x101c22688610ac2 0xfe00280030376) (w 0x1abc11081151015 0xfc38181ab00f6 0x3a01fc0050006 0xfc130800f889a))) (q (q (w 0x2540098005080e 0x4c002803f04c2 0xab449c403f880e 0x19dc06f8035048e) (w 0x1e42b8866903da 0x1a4c04680651036 0x81c2b185a50026 0x262021c003000a)) (q (w 0x2610380090256 0x19d40f984b912d1 0x1fa025c5630b4a 0x2445f869703c2) (w 0x206c33781f103de 0x1abc32680650442 0xeb410380430d4a 0x1401f8013089a)))))))) (q (q (q (q (w 0x21842b085630b4a 0x2600980550006 0x58c273848b026d 0x17d41c7803312fa) (w 0x1a2412a86550bfe 0x2b5435287030246 0x1401f8009017a 0x1c4002c0130006)) (q (w 0x86c0a480148013 0x9640be86ff043a 0x4e0dd88610b2e 0xa200ac3a714d9) (w 0xa600480050162 0x145a019c3e5133d 0x14ca012c3a7004a 0x13c411580150902))) (q (q (w 0x1a24159804c807f 0x10e35480050182 0x4dc216803f01a5 0x1400489cd0f86) (w 0x6ec04d80270cde 0xc7406082a4804f 0x9c1fc80290d2e 0x1aa40dd80430d32)) (q (w 0x13c44bc4027889a 0x11ec488870d026e 0x240138435012e 0x23bc4154027800a) (w 0x5543a44029887a 0x10e21e841d0836 0x2dc0128903142d 0x9601f803d1162)))) (q (q (q (w 0xcc00ac0150245 0x1f0c09b403389e2 0x15240218015007f 0x11c56b404d807a) (w 0x1fbc407845d0f3e 0x10a00ac0150902 0x5401f8029101e 0xf40028009009a)) (q (w 0x9456a4015804e 0x9c00280090246 0x1a6417780d0804b 0x2f40028015004a) (w 0x7c42bc4015804e 0x844065821d0026 0x14205844d0376 0x1db4430856109fe))) (q (q (w 0x9ba012c0090caa 0xf4381812307e6 0x70c1458025023a 0x64c0c78137083a) (w 0x12540b2845d139a 0x54004832913ca 0x1e2c0054025800a 0x16c47580670172)) (w 0x2cc20d82890046 0x2401284350ee6 0x11c005002a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031847),(1,248),(2,1925350),(3,9335092952671548497952),(4,2031851),(7,1135036313344303136),(9,63228764160032),(10,16980467827),(11,7342539321923665311814897101152296),(12,1630371791766306861),(13,14698537099),(14,1121530463406276722),(15,14161666199),(16,7342539321923665311814897436655648),(17,8670987648569489850483),(21,28319214875304370380707880418238179542199977263126),(22,9187564043225643221106),(23,1121528812326690961),(24,307045401760595823043713237024),(25,1139547607070384161),(26,9187564028380088311922),(27,4243233055101358964762),(29,175929444081696),(30,1761313),(32,9335174025161288335393),(34,1752057487357517834),(36,10402365482),(37,138548666662944),(39,13825351712),(42,14631419936),(50,8388870169),(53,5838929952),(54,76171182131347190535766170),(58,986401031759044747),(59,138554236624928),(60,262173),(62,120406858940439),(64,1135035756676202528),(65,1035941169899167766),(66,1058472920454709362),(68,124259512541298),(69,1414189110893363245),(71,93695994230652721111842822),(72,170432020537382),(73,7505118023555179703296150748282930),(74,138553095774241),(75,16980517037),(77,1785883),(80,623997044324473761918780317810),(82,1121523315238363336),(86,986407080079597715),(87,8338860649461973041266),(91,139103053766689),(93,1139547610090471538),(94,704545),(95,9186996512698122256406),(98,3758358550),(99,1121528813870243985),(110,16107814944),(113,172627352502283),(117,7718322258),(120,3501536899980256258043176708946773079834984474),(121,9298240005711097380896),(126,132506990575761),(128,32989174300698),(131,37783359595007339177795636),(132,129208119345175),(133,63224133402646),(143,1085496717980836020),(145,1245217),(152,72544182771079783263895584),(154,15503843351),(163,8117553798961519894667),(172,1058472920723660914),(173,76473745564589931191795826),(190,3758489632),(193,16174932113),(211,12081045649),(231,139102986346675),(255,127008761372807),(273,4612226512512260407344),(275,5131994377749018893908951772061841),(300,4026990624),(316,61484056214735868180431193447038656556),(319,138554573144173),(324,623997044324473768516387455091),(335,76171514199764861501964403),(347,129207784562827),(365,1139547608681250930),(404,9298240006267967594703),(410,1121520566324584562),(414,120410684416114),(423,921139219441970303187357696050),(437,626472924366164547869290889416),(440,1121520566727778418),(467,136903761952921),(468,76473745564587181741637746),(486,767558189237580618183309672458),(505,7674638256168789745799),(513,129208120270962),(516,15705333875),(524,428),(549,172631714914354),(560,1058470171139219629),(581,1121528812594897041),(584,9335174029561348718773),(626,139104933027954),(627,136905641074802),(628,136905640812658),(640,1121525515335147634),(647,136904768463029),(676,8670987648570161209459),(679,1035945575932575878),(681,213308745809960),(688,3547451),(689,413),(703,3186987),(710,8389017642),(715,3547447),(735,563013732679901244),(736,1058472920589369458),(737,127007486189713),(752,1558304301049856079),(754,3514715),(760,157236001505306),(766,3948067152569081397327),(767,3449191),(774,3416427),(780,416),(789,131956025983003),(790,7717863450),(797,4243147501553859362841),(799,1058473471284658290),(805,198180375984422918),(807,8389001248),(808,132504910127280),(809,11807312349999518785568),(810,420),(817,9187564043225575850098),(867,986406530055225478),(871,113813212446865),(891,3547423),(895,170432020283430),(897,1179681),(909,986374640459989126),(920,139103053766856),(925,1139547610090455154),(930,1139547610493419634),(932,9335174025161289031864),(940,26105569286),(945,1017933926604423282),(949,120410080493651),(950,3449203),(953,1121528813870399654),(961,986406529787338887),(965,129207784136843),(972,1139531116342493384),(978,1049465171377447046),(980,13355960682153647882282),(989,968390482010407111),(990,9335038907277064642675),(996,118211392749703),(1002,9187577558973267247304),(1010,1139547610090717298),(1029,7718010906),(1037,175930249510944),(1048,127008761307271),(1049,1121530463808970968),(1059,170430141235250),(1071,9335151511563212128460),(1072,432),(1075,616562451916671906465533198450),(1087,9298240006267967611082),(1091,76473745650166570851860680),(1094,114859759901112008570535968),(1099,139103053611165),(1107,1121523315976626377),(1114,1085495068377948360),(1117,1085496717980950733),(1127,53199119357155449502834823),(1131,9187460451637516640371),(1132,9298244509318174679241),(1137,1139544862318362829),(1141,136903762043084),(1142,1121523315976560841),(1154,119856968712249),(1161,130306826453197),(1163,1121528813870227632),(1164,16174710961),(1167,1139547610493157490),(1170,9335174015815440072885),(1175,4132304886632550826000),(1186,1121530462802215026),(1191,130306088231117),(1196,157236270391328),(1197,4026941466),(1205,1121523315305160857),(1207,114363102470279),(1213,1139547609687883890),(1216,9335174000970690699378),(1218,1139547610694869106),(1219,1058472919582457970),(1220,1121525515335049330),(1229,120960977551507),(1232,127558852821161),(1234,76473745587107379573063794),(1239,14564384825),(1241,12683968544),(1246,1139547610761887925),(1248,132505379938449),(1254,136904701657257),(1272,136903225057464),(1292,1067467472507240593),(1298,1121530463808970936),(1317,1139544860841803964),(1331,213309081354280),(1338,1121528813870317752),(1340,1121498023584923801),(1342,76472675437228434505547921),(1343,15827824379233628250182),(1358,1121530463137374361),(1360,139100905865373),(1361,1666395090623094871),(1386,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2332797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x266c3c581ff0015 0xab42a4806d10fe 0x5400280231176 0x130c06f876a8047) (w 0x19543b681bb0c5a 0x9e00a8076804b 0xfe40b2845b0049 0x25ac53c8514804b)) (q (w 0x48c25f83a709a2 0x8c1fc80270376 0x2432a876d000a 0x8c01284628053) (w 0x3aa012c029055a 0xfe40128913062a 0x3a011c0290046 0x252007c023002a))) (q (q (w 0x3e00780150046 0x244423814b14cd 0x2f4226816b0afe 0x256c01c85970376) (w 0x1abc110858d10c2 0x3c0b980150376 0x1184126400f804e 0x2bc042833510ce)) (q (w 0x262441882b70016 0x261420188ed0652 0x140078009002b 0x594024402381ba) (w 0x564015898700da 0x5408e8403130a 0x165c002800f007a 0x96004802310c2)))) (q (q (q (w 0x9434c809b01e1 0x42411088610ac2 0x261438181230d5e 0x3c01e80150806) (w 0x5601180050012 0x170412682810059 0x7431f811f09ce 0x100c00a84350a02)) (q (w 0x160028009001e 0xe0a004c24906d5 0x9a43c1801f11d6 0x1eec1c1400f8f92) (w 0x1e6200ac8eb0012 0x5600a8247054e 0x19ba00ec3a30159 0x2c00e804b00ca))) (q (q (w 0x1400786c7002a 0x211a007c01b0006 0x21842cb89f103da 0xbcc3d28748802b) (w 0x25bc34b884703da 0x1ef4004824d002a 0xc00288610b2e 0x260dd800f0d2e)) (q (w 0x23c14a81670f51 0x3a4008854f0c96 0x1bdc05a85f10122 0x186430688610b2e) (w 0x1aa4040803b0d2e 0xd3a00ac5630b4a 0x18c432583fb0032 0x1d64074808f03de))))) (q (q (q (q (w 0x1bdc05a85f1108e 0x186430688610b2e 0x6e32a876d0376 0x2042b185a50076) (w 0x1634329801a803b 0x7435886bf0262 0x165c2b185a50102 0x5200ec1bb10c2)) (q (w 0x1a5c004801d001a 0xc27f8005001e 0xe8c482400981ba 0xdc12c87d501da) (w 0xfec25f803109a2 0x19543b681bb09fe 0x158c2d2803b0a36 0x84119880a801b))) (q (q (w 0x1ac435b81310c56 0x3e00286190c1a 0x235c352800d0d4d 0x13fc28d8005001e) (w 0x4400d869c801b 0x3434b809112b2 0x158c2d2800f0076 0x1443085970dee)) (q (w 0x24001851b09fe 0x1abc2258698801b 0x6ec00488610ac2 0x260048055001a) (w 0x2d41e680e90215 0x6ec05e88610b2e 0x18643068019001b 0xfec2618321097e)))) (q (q (q (w 0x2f40dd86550eda 0x1abc05b8092801f 0x6ec5518699001e 0x2f435386a507f6) (w 0x1432a876d0012 0x3a4008808e8013 0x3e04880b50be2 0x292008c7bd110d)) (q (w 0x51c0054015914e 0x26bc337867b015a 0x7cc00380790e62 0x4c45381ff002a) (w 0x400284090816 0x3c34b40078012 0x165c37b8007001f 0x1e004840b10c2))) (q (q (w 0x2fa00dc0010011 0x225c0088699016a 0x102456a801b11da 0x6ec05e803d0012) (w 0x1c6a008c005000e 0x4dc0d38a7d119e 0x1a6405b8033044e 0x48c56a8703023a)) (q (w 0x7418e85e0803b 0x1a9c00d8689139a 0x179405e80090812 0x4400280070832) (w 0x37400a800e800f 0x21842cb86f70812 0x24000840b000a 0x88c11c88468003)))))) (q (q (q (q (q (w 0x165c05e85bf09b2 0x6ec357822110c2 0x1a9c00d84ff0d52 0x60008007000a) (w 0x1cec05d81cb0921 0x102003c001000a 0x25ec44b83e50876 0x1b3a004ca9d1542)) (q (w 0x225c42f853105a2 0x4d4062400f8b86 0x460028007080a 0x19844c0819f1365) (w 0x1394008800f03da 0x19ec0008007080a 0x13c001800500f2 0x24091400f8d52))) (q (q (w 0x4272800f15aa 0x140018007080a 0x1c00080f2800f 0x2600184ff000a) (w 0x41c0f781b5108d 0x165c354827f0d5e 0x2405e86a710c2 0x14003800309fe)) (q (w 0x24941d440018002 0x7240e581cf05b6 0x1a9a003c73b0176 0x186430680130042) (w 0x3e00286a68013 0xc4008c08b04f1 0x17fc430856107f6 0x7c432a876d0376)))) (q (q (q (w 0x14004800f0d4a 0x427f851b092e 0x5c008400f8006 0x17fc430856107f6) (w 0x1db40dd86190c1a 0x1a008c1f10caa 0xc0028405001e 0x1bfc0f68a24800f)) (q (w 0x107409b813909e2 0x10d404b8409139a 0x1a5c0cb8662801f 0x7b400ac06b02fa) (w 0x1c21a800f123e 0x44308597000a 0x29fc33640078006 0x1a5c007863b0b2a))) (q (q (w 0x22d44de848711d6 0xa0c0f682011496 0x143c4198a25071e 0x2684127813709e2) (w 0x25c00284090836 0x3e0008003086a 0x2f44308597108d 0x1a9200bc1bb000e)) (q (w 0x424b80170022 0x1a9c00184ff0a36 0x56c4d24017800a 0x25141ab81c9039e) (w 0x13943f2873b0176 0xc0028405002e 0x3c00bc007007a 0x91c45a88e2801f))))) (q (q (q (q (w 0x3c27287450082 0xc0038017086a 0x206c00440078002 0x1ad2004c5630b4a) (w 0x114497400f8022 0x163407181750aa6 0x7c400782210c9e 0x125c040800903de)) (q (w 0x13fc43085610dee 0x1400380010376 0xc8400640098006 0xfec00c84bf0986) (w 0x1a9c05e86af0d4a 0x183432a876d0012 0x6ec00280070c32 0x3600386ae8013))) (q (q (w 0xd4180894f095d 0x932007c1ed0cde 0xf3c21f83c90ca2 0x20c1c7888d0a2e) (w 0x2243b1807d0d2e 0x191c202800f00aa 0x65c03280090002 0x40406f81ed0c9e)) (q (w 0x158c2d2881b0442 0x36001800d000a 0x244c03a833d0015 0x122c01783f30926) (w 0x4741b889c101fa 0x1c0c0d5812315aa 0x1cc02884928017 0x17f417b84af1432)))) (q (q (q (w 0x6ac344800b0d32 0x2b5438186a50306 0x1a9c05e811d080a 0x1400380090002) (w 0x282004c003001a 0xa7a005c703018e 0x1c00981ed0322 0x1420487730816)) (q (w 0x3600180090002 0xf414480c70e05 0x1c0028409001a 0x3600080030012) (w 0xc00480150001 0x246448b400f801a 0x236427384e9049a 0x3c0f68a75144a))) (q (w 0x40018007000a 0x2a002c00d0012 0x1c0068005007a 0x180010012) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h48 h55 h59 h61 h95 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1436,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3789⟩,⟨(R u1 Z426 1),(R u98 Z1826 98),Z2787,Z3957⟩,⟨Z694,Z2040,Z3086,Z694⟩,⟨(R u82 Z1107 82),Z2211,Z3500,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u29 Z1504 29) 32),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R Z510 u66 66),Z1872,(R Z2884 u55 55),Z4131⟩,⟨(R u32 (R u15 Z780 15) 32),Z2080,Z3196,(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1205 u23 23),Z2258,Z3596,(R Z1205 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R Z1631 u31 31) 32),Z2691,Z3861⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1904 u97 97),(R (R Z2935 u59 59) u61 61),Z4167⟩,⟨(R u87 Z950 87),(R Z2112 u97 97),(R u63 Z3265 63),(R u87 Z950 87)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2320,Z3682,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R (R u7 Z323 7) u23 23),Z1780,(R Z2749 u119 119),(R (R Z3909 u48 48) u112 112)⟩,⟨(R u29 (R u15 Z621 15) 29),Z1958,(R Z2990 u50 50),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3339,(R u82 Z1012 82)⟩,⟨(R u27 Z1344 27),Z2365,Z3737,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1452 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩,⟨(R u65 Z446 65),(R u98 Z1836 98),Z2794,(R (R Z4105 u48 48) u112 112)⟩,⟨Z719,Z2047,(R Z3094 u59 59),Z719⟩,⟨(R u82 Z1119 82),(R Z2220 u123 123),Z3524,(R u82 Z1119 82)⟩⟩,⟨⟨Z184,(R u32 Z1513 32),Z2653,Z3835⟩,⟨(R u15 Z519 15),Z1881,Z2904,(R (R Z4137 u48 48) u112 112)⟩,⟨Z814,(R Z2089 u33 33),(R Z3201 u61 61),Z814⟩,⟨(R u87 Z1215 87),(R Z2271 u112 112),Z3616,(R u87 Z1215 87)⟩⟩,⟨⟨(R Z244 u71 71),(R u98 Z1736 98),(R Z2697 u114 114),Z3874⟩,⟨Z594,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z594⟩,⟨(R u18 Z971 18),Z2117,(R u63 (R u32 Z3271 32) 63),(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3697,(R u82 Z1316 82)⟩⟩,⟨⟨Z398,Z1790,Z2755,Z3928⟩,⟨(R u29 (R u15 Z632 15) 29),(R Z1979 u55 55),Z2995,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u29 Z1043 29),(R u98 Z2163 98),Z3460,(R u29 Z1043 29)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2377 u112 112),Z3745,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u65 Z452 65),(R u98 Z1841 98),(R Z2802 u114 114),Z4112⟩,⟨Z723,(R Z2059 u112 112),(R (R Z3118 u123 123) u128 128),Z723⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2226,Z3575,(R u95 (R u87 Z1160 87) 95)⟩⟩,⟨⟨Z194,(R (R Z1548 u93 93) u96 96),Z2665,Z3842⟩,⟨(R u27 (R u15 Z529 15) 27),Z1888,(R (R Z2910 u119 119) u128 128),Z4154⟩,⟨(R u82 Z906 82),Z2096,(R (R Z3224 u125 125) u128 128),(R u82 Z906 82)⟩,⟨(R Z1234 u96 96),Z2283,Z3633,(R Z1234 u96 96)⟩⟩,⟨⟨Z288,Z1752,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z600,(R u98 Z1937 98),Z2965,Z600⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3319,(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),Z2335,Z3719,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z402 u71 71),(R Z1795 u97 97),Z2767,Z3936⟩,⟨(R u29 Z638 29),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3004,(R u29 Z638 29)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2174,Z3467,(R (R Z1074 u81 81) u93 93)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R u63 (R u15 Z2398 15) 63),Z3765,(R u32 (R u27 Z1399 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1500,Z2636,Z3813⟩,⟨Z486,Z1860,Z2872,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u15 (R u7 Z735 7) 15),Z2067,(R Z3123 u128 128),(R u15 (R u7 Z735 7) 15)⟩,⟨(R u32 Z1197 32),(R Z2249 u48 48),Z3589,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1623 32),Z2680,Z3849⟩,⟨Z547,Z1898,Z2921,Z4160⟩,⟨Z917,Z2103,(R Z3228 u125 125),Z917⟩,⟨(R u29 (R u27 Z1247 27) 29),(R Z2300 u61 61),Z3652,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1765,Z2736,Z3885⟩,⟨Z614,(R u98 Z1944 98),Z2972,Z614⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3328,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z2361,Z3726,(R u82 Z1332 82)⟩⟩,⟨⟨Z406,(R u34 Z1802 34),(R Z2779 u50 50),Z3951⟩,⟨(R (R Z667 u79 79) u93 93),Z2014,(R Z3015 u114 114),(R (R Z667 u79 79) u93 93)⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),Z3493,(R u18 Z1083 18)⟩,⟨(R u27 Z1404 27),Z2488,Z3774,(R u27 Z1404 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1440,Z2525,Z3791⟩,⟨(R u65 Z437 65),(R u98 Z1827 98),Z2788,Z3959⟩,⟨Z705,Z2041,Z3091,Z705⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3505,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1507 29),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z512,(R Z1874 u33 33),Z2897,Z4132⟩,⟨(R u32 (R u15 Z783 15) 32),Z2083,(R Z3198 u61 61),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u87 Z1211 87),Z2259,Z3613,(R u87 Z1211 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1719 34),Z2692,Z3866⟩,⟨Z565,Z1905,(R (R Z2938 u59 59) u61 61),Z565⟩,⟨Z953,(R Z2114 u97 97),(R u63 Z3266 63),Z953⟩,⟨Z1288,(R (R Z2323 u111 111) u125 125),Z3683,Z1288⟩⟩,⟨⟨Z353,Z1781,(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u29 Z628 29),(R u7 Z1962 7),(R Z2991 u50 50),(R u29 Z628 29)⟩,⟨Z1021,(R u98 Z2158 98),Z3341,Z1021⟩,⟨(R u27 Z1355 27),Z2374,Z3738,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u29 Z1453 29),Z2594,Z3801⟩,⟨(R u65 Z447 65),(R u98 Z1837 98),Z2795,Z4108⟩,⟨Z720,Z2053,(R Z3096 u59 59),Z720⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3525,(R u82 Z1120 82)⟩⟩,⟨⟨Z185,Z1545,Z2655,Z3837⟩,⟨(R u27 Z522 27),Z1882,(R (R Z2906 u119 119) u128 128),(R (R Z4138 u48 48) u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2091,Z3220,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u87 Z1218 87),(R Z2275 u112 112),Z3619,(R u87 Z1218 87)⟩⟩,⟨⟨Z275,(R u98 Z1739 98),(R Z2699 u114 114),Z3875⟩,⟨Z595,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z595⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),(R u63 (R u32 Z3273 32) 63),(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),(R Z2327 u125 125),Z3704,(R u82 Z1319 82)⟩⟩,⟨⟨Z399,Z1791,Z2756,Z3929⟩,⟨(R u15 Z633 15),Z1985,Z2997,(R u15 Z633 15)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2166,Z3462,(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2381 u112 112),Z3749,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z455,Z1850,(R Z2804 u114 114),Z4113⟩,⟨(R u15 Z725 15),(R Z2063 u112 112),(R (R Z3119 u123 123) u128 128),(R u15 Z725 15)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2231,Z3577,(R u95 (R u87 Z1166 87) 95)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1617 32),(R Z2673 u50 50),Z3845⟩,⟨(R u15 Z530 15),Z1892,(R Z2911 u128 128),Z4156⟩,⟨(R u82 Z907 82),Z2097,(R (R Z3225 u125 125) u128 128),(R u82 Z907 82)⟩,⟨Z1235,Z2294,Z3635,Z1235⟩⟩,⟨⟨(R Z296 u66 66),Z1754,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z606,(R u98 Z1938 98),Z2966,Z606⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3321,(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2337,Z3721,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1796 u97 97),Z2768,Z3938⟩,⟨Z651,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3007,Z651⟩,⟨Z1076,(R Z2191 u59 59),Z3488,Z1076⟩,⟨(R u32 (R u27 Z1400 27) 32),(R u63 Z2399 63),Z3769,(R u32 (R u27 Z1400 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 (R u29 Z1501 29) 32),(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨Z497,Z1866,(R Z2880 u55 55),Z4127⟩,⟨(R (R u15 Z747 15) u31 31),Z2070,Z3177,(R (R u15 Z747 15) u31 31)⟩,⟨(R u32 Z1199 32),Z2252,Z3591,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 (R Z1628 u31 31) 32),Z2681,Z3854⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1900 u97 97),Z2932,Z4161⟩,⟨(R u27 Z926 27),Z2106,(R Z3229 u128 128),(R u27 Z926 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R Z2302 u61 61),Z3661,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1777,Z2745,Z3886⟩,⟨Z616,(R u98 Z1948 98),Z2977,Z616⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3333,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),Z2362,Z3732,(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1811 34),Z2781,(R (R Z3952 u48 48) u112 112)⟩,⟨(R (R Z668 u79 79) u93 93),Z2017,(R Z3016 u114 114),(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z1089 18),Z2198,Z3495,(R u18 Z1089 18)⟩,⟨(R u32 Z1407 32),Z2499,Z3784,(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1441 u91 91) u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3792⟩,⟨(R u65 Z440 65),(R u98 Z1828 98),Z2789,Z3960⟩,⟨Z715,Z2043,(R Z3092 u59 59),Z715⟩,⟨(R u82 Z1113 82),(R Z2218 u111 111),Z3517,(R u82 Z1113 82)⟩⟩,⟨⟨Z172,(R u29 Z1509 29),Z2647,Z3831⟩,⟨Z516,(R Z1875 u33 33),Z2898,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2086 u33 33),(R Z3199 u61 61),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u87 Z1212 87),Z2265,Z3614,(R u87 Z1212 87)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3868⟩,⟨Z579,(R u34 Z1910 34),Z2946,Z579⟩,⟨(R u87 Z962 87),(R Z2115 u97 97),(R u63 (R u32 Z3268 32) 63),(R u87 Z962 87)⟩,⟨(R u18 Z1297 18),(R Z2324 u111 111),Z3686,(R u18 Z1297 18)⟩⟩,⟨⟨Z391,Z1782,(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R u29 (R u15 Z630 15) 29),(R u7 Z1965 7),Z2992,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1023,(R u98 Z2160 98),Z3385,Z1023⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2375,Z3739,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u29 Z1464 29),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u65 Z449 65),(R u98 Z1839 98),(R Z2800 u114 114),Z4109⟩,⟨Z721,Z2056,Z3111,Z721⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3546,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1546,Z2656,Z3840⟩,⟨(R u27 (R u15 Z524 15) 27),Z1886,(R (R Z2907 u119 119) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2093,Z3222,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨Z1224,Z2276,Z3620,Z1224⟩⟩,⟨⟨Z277,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3879⟩,⟨Z597,(R u98 Z1932 98),(R Z2962 u123 123),Z597⟩,⟨(R u18 Z974 18),(R u34 Z2122 34),Z3317,(R u18 Z974 18)⟩,⟨(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3706,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1792,Z2757,Z3930⟩,⟨(R u29 (R u15 Z634 15) 29),(R (R Z2005 u111 111) u119 119),Z2998,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u87 Z1053 87),Z2170,Z3463,(R u87 Z1053 87)⟩,⟨Z1394,(R u63 Z2394 63),Z3756,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2623,Z3809⟩,⟨Z471,Z1852,(R Z2805 u114 114),Z4114⟩,⟨(R u15 (R u7 Z726 7) 15),Z2064,(R (R Z3120 u123 123) u128 128),(R u15 (R u7 Z726 7) 15)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),Z2233,Z3578,(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1618 32),Z2678,Z3847⟩,⟨(R u27 (R u15 Z531 15) 27),Z1893,Z2912,Z4157⟩,⟨(R u82 Z910 82),Z2100,(R (R Z3226 u125 125) u128 128),(R u82 Z910 82)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R Z2297 u61 61),Z3639,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R Z298 u66 66),Z1763,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z612,(R u98 Z1942 98),Z2968,Z612⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3325,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R Z2351 u48 48),Z3722,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1799,(R Z2776 u50 50),Z3939⟩,⟨Z653,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3010,Z653⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3489,(R u18 Z1077 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R u63 (R u15 Z2401 15) 63),Z3771,(R u32 (R u27 Z1401 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R u29 Z1502 29) 32),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z498,Z1867,(R Z2881 u55 55),Z4128⟩,⟨Z777,Z2076,Z3194,Z777⟩,⟨(R u32 Z1200 32),Z2253,Z3594,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R Z1629 u31 31) 32),Z2682,Z3858⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z4163⟩,⟨(R u27 Z937 27),Z2109,(R u63 Z3235 63),(R u27 Z937 27)⟩,⟨(R u29 Z1254 29),Z2307,Z3665,(R u29 Z1254 29)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1778,(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨Z617,(R u98 Z1950 98),Z2978,Z617⟩,⟨(R u82 Z1010 82),(R u98 Z2152 98),Z3335,(R u82 Z1010 82)⟩,⟨Z1337,Z2363,Z3733,Z1337⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1813 34),Z2782,Z3955⟩,⟨(R (R Z670 u79 79) u93 93),Z2018,(R Z3017 u114 114),(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1094 18),Z2200,Z3496,(R u18 Z1094 18)⟩,⟨(R u32 Z1412 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1442 u91 91) u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩,⟨(R u65 Z443 65),(R u98 Z1829 98),Z2793,Z4104⟩,⟨Z718,Z2044,(R Z3093 u59 59),Z718⟩,⟨(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3521,(R u82 Z1115 82)⟩⟩,⟨⟨Z176,(R u29 Z1510 29),Z2652,Z3833⟩,⟨(R u27 (R u15 Z518 15) 27),Z1880,Z2901,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u32 Z789 32),(R Z2088 u33 33),(R Z3200 u61 61),(R u32 Z789 32)⟩,⟨(R u87 Z1214 87),Z2269,Z3615,(R u87 Z1214 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),(R Z2696 u114 114),Z3873⟩,⟨Z593,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z593⟩,⟨(R (R Z967 u81 81) u91 91),(R Z2116 u97 97),(R u63 Z3269 63),(R (R Z967 u81 81) u91 91)⟩,⟨(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3691,(R u18 Z1303 18)⟩⟩,⟨⟨Z394,Z1789,Z2753,Z3917⟩,⟨(R u15 Z631 15),(R u7 Z1971 7),Z2994,(R u15 Z631 15)⟩,⟨(R u29 Z1032 29),(R u98 Z2161 98),Z3451,(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2376 u112 112),Z3741,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u29 Z1468 29) u31 31),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u65 Z450 65),(R u98 Z1840 98),(R Z2801 u114 114),Z4110⟩,⟨Z722,(R Z2058 u112 112),Z3112,Z722⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2223,Z3572,(R u95 (R u87 Z1157 87) 95)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1547 u93 93) u96 96),Z2664,Z3841⟩,⟨(R u15 Z525 15),Z1887,(R (R Z2909 u119 119) u128 128),(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2094,Z3223,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1227,Z2281,Z3632,Z1227⟩⟩,⟨⟨Z287,Z1746,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z599,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z599⟩,⟨(R u18 Z981 18),(R u34 Z2125 34),Z3318,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),Z2329,Z3716,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1794 u97 97),Z2762,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u29 Z637 29),(R (R Z2006 u71 71) u111 111),Z3003,(R u29 Z637 29)⟩,⟨(R u87 Z1065 87),Z2172,Z3465,(R u87 Z1065 87)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R u63 Z2396 63),Z3763,(R u32 (R u27 Z1395 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2630,Z3810⟩,⟨Z472,Z1854,Z2859,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u15 (R u7 Z729 7) 15),Z2065,(R (R Z3122 u123 123) u128 128),(R u15 (R u7 Z729 7) 15)⟩,⟨Z1182,(R Z2245 u48 48),Z3579,Z1182⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1620 32),Z2679,Z3848⟩,⟨Z542,Z1894,Z2920,Z4158⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2102,(R (R Z3227 u125 125) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 Z1242 29),(R Z2299 u61 61),Z3641,(R u29 Z1242 29)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1764,Z2732,Z3884⟩,⟨Z613,(R u98 Z1943 98),Z2969,Z613⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3327,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R Z2355 u48 48),Z3724,(R u82 Z1331 82)⟩⟩,⟨⟨Z405,(R u34 Z1801 34),(R Z2778 u50 50),Z3949⟩,⟨(R (R Z665 u79 79) u93 93),Z2011,(R Z3013 u114 114),(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1081 18),(R Z2195 u59 59),Z3491,(R u18 Z1081 18)⟩,⟨(R u27 Z1403 27),(R u63 (R u15 Z2402 15) 63),Z3773,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 (R u29 Z1503 29) 32),(R Z2644 u123 123),Z3826⟩,⟨(R Z506 u66 66),Z1868,(R Z2883 u55 55),Z4129⟩,⟨(R u15 Z779 15),Z2077,Z3195,(R u15 Z779 15)⟩,⟨(R u32 Z1202 32),Z2257,Z3595,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R Z1630 u31 31) 32),Z2690,Z3860⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z4164⟩,⟨(R (R Z940 u17 17) u23 23),(R Z2111 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z940 u17 17) u23 23)⟩,⟨Z1271,Z2311,Z3670,Z1271⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1779,(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨Z618,Z1955,(R Z2989 u50 50),Z618⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3337,(R u82 Z1011 82)⟩,⟨(R u27 Z1343 27),Z2364,Z3735,(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z424 1),Z1824,Z2783,Z3956⟩,⟨Z671,(R Z2033 u48 48),Z3071,Z671⟩,⟨(R u82 Z1103 82),Z2205,Z3498,(R u82 Z1103 82)⟩,⟨(R u32 Z1413 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787,(R u32 Z1413 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
