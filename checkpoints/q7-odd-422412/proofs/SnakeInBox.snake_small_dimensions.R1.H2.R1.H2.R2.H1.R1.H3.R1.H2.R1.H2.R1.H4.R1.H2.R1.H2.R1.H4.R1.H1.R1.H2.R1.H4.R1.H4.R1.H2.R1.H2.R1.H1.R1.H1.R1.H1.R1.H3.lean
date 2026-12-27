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
private def s2199549 : Store4 := (node (node (node (node (node (lf 2113554) (lf 1654982) (lf 3506535) (lf 2113554)) (node (lf 117657878806662) (lf 12765570287955624935450) (lf 117657878806662) (lf 117657878806662)) (node (lf 7181017131) (lf 129207784521898) (lf 7181017131) (lf 7181017131)) (node (lf 172627352436762) (lf 139104664527069) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 11476885643) (lf 133605361361107) (lf 3252619) (lf 11476885643)) (node (lf 745499) (lf 139103053717661) (lf 745499) (lf 745499)) (node (lf 352295) (lf 13577380161132188991568) (lf 352295) (lf 352295)) (node (lf 103366442483872) (lf 3227907) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 114361021759628) (lf 16443449557) (lf 117657945423896) (lf 114361021759628)) (node (lf 270359) (lf 1612345848116297766) (lf 270359) (lf 270359)) (node (lf 942131) (lf 134156727763122) (lf 942131) (lf 942131)) (node (lf 14027399367) (lf 3359031) (lf 14027399367) (lf 14027399367))) (node (node (lf 99516339658901) (lf 118761685827734) (lf 138553095848026) (lf 99516339658901)) (node (lf 843815) (lf 136905372803241) (lf 843815) (lf 843815)) (node (lf 170428060811302) (lf 1135043461982617780) (lf 170428060811302) (lf 170428060811302)) (node (lf 14698504331) (lf 3244363) (lf 14698504331) (lf 14698504331)))) (node (node (node (lf 9799024774) (lf 16174948553) (lf 3441003) (lf 9799024774)) (node (lf 101715094446217) (lf 990912328639266970) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094042157) (lf 139104396091627) (lf 4094042157) (lf 4094042157)) (node (lf 8389107765) (lf 139104597410012) (lf 8389107765) (lf 8389107765))) (node (node (lf 10537246859) (lf 981902380739747986) (lf 3219847) (lf 10537246859)) (node (lf 119857237680274) (lf 778331) (lf 119857237680274) (lf 119857237680274)) (node (lf 7583703081) (lf 132506990739664) (lf 7583703081) (lf 7583703081)) (node (lf 1745097) (lf 3449251) (lf 1745097) (lf 1745097))) (node (node (lf 10134659219) (lf 9003002018649834406036) (lf 119857237147676) (lf 10134659219)) (node (lf 2214830105) (lf 127558852821158) (lf 2214830105) (lf 2214830105)) (node (lf 16241811602) (lf 13724936101522781667380) (lf 16241811602) (lf 16241811602)) (node (lf 14564335817) (lf 3506487) (lf 14564335817) (lf 14564335817))) (node (node (lf 1237015) (lf 66526426882073) (lf 1982578) (lf 1237015)) (node (lf 3825541159) (lf 1080992019110232232) (lf 3825541159) (lf 3825541159)) (node (lf 1515577) (lf 136905641238745) (lf 1515577) (lf 1515577)) (node (lf 14027432139) (lf 3424599) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 13356032135) (lf 16174948553) (lf 3375473) (lf 13356032135)) (node (lf 7969822190145161576596) (lf 1810525) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906218155) (lf 139104127639725) (lf 15906218155) (lf 15906218155)) (node (lf 16980091061) (lf 1056863) (lf 16980091061) (lf 16980091061))) (node (node (lf 13758603405) (lf 1744981) (lf 3539325) (lf 13758603405)) (node (lf 103914386137229) (lf 194621209362531) (lf 103914386137229) (lf 103914386137229)) (node (lf 1450153) (lf 1990771) (lf 1450153) (lf 1450153)) (node (lf 179227241021511) (lf 3383707) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 10403111059) (lf 12617996333166656798742) (lf 131951865233436) (lf 10403111059)) (node (lf 1319065) (lf 66528037642343) (lf 1319065) (lf 1319065)) (node (lf 12148170901) (lf 139104664576213) (lf 12148170901) (lf 12148170901)) (node (lf 1663051) (lf 3440955) (lf 1663051) (lf 1663051))) (node (node (lf 188435) (lf 119311441666201) (lf 138553901154406) (lf 188435)) (node (lf 12416524455) (lf 1630362445917470794) (lf 12416524455) (lf 12416524455)) (node (lf 16711622837) (lf 136905574121656) (lf 16711622837) (lf 16711622837)) (node (lf 15906513101) (lf 3318163) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 900812294652502150) (lf 12470512453668838203410) (lf 3424627) (lf 900812294652502150)) (node (lf 237595) (lf 121510733455517) (lf 237595) (lf 237595)) (node (lf 15906218125) (lf 139104127393965) (lf 15906218125) (lf 15906218125)) (node (lf 139100905906333) (lf 8658034801) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 14027202697) (lf 14832804051) (lf 3441023) (lf 14027202697)) (node (lf 8117414157133615939732) (lf 16242229475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1466419) (lf 1666395090623021106) (lf 1466419) (lf 1466419)) (node (lf 15503909063) (lf 3522847) (lf 15503909063) (lf 15503909063))) (node (node (lf 14161240211) (lf 119311441649815) (lf 1785946) (lf 14161240211)) (node (lf 1482925) (lf 132506789404841) (lf 1482925) (lf 1482925)) (node (lf 16443220149) (lf 139104933028021) (lf 16443220149) (lf 16443220149)) (node (lf 13758980235) (lf 3350935) (lf 13758980235) (lf 13758980235))) (node (node (lf 118207768879239) (lf 977398781112287384) (lf 118207768879239) (lf 118207768879239)) (node (lf 15637749897) (lf 130307900334283) (lf 15637749897) (lf 15637749897)) (node (lf 1116994424494424216) (lf 68727329366077) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14027415751) (lf 3359079) (lf 14027415751) (lf 14027415751))))) (node (node (node (node (lf 1138823) (lf 1712209) (lf 3539303) (lf 1138823)) (node (lf 84122774184073) (lf 12765570287405265141786) (lf 84122774184073) (lf 84122774184073)) (node (lf 876587) (lf 1941613) (lf 876587) (lf 876587)) (node (lf 172626681348122) (lf 139104664527037) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 13624369291) (lf 133605361377491) (lf 3375481) (lf 13624369291)) (node (lf 120407060603027) (lf 139103053652125) (lf 120407060603027) (lf 120407060603027)) (node (lf 166029477363750) (lf 13577380161132188991536) (lf 166029477363750) (lf 166029477363750)) (node (lf 630857) (lf 3260675) (lf 630857) (lf 630857))) (node (node (lf 114361021759624) (lf 16443482325) (lf 1245208) (lf 114361021759624)) (node (lf 221207) (lf 1612345848116068390) (lf 221207) (lf 221207)) (node (lf 133602810945683) (lf 133605831098546) (lf 133602810945683) (lf 133602810945683)) (node (lf 14564270279) (lf 3408183) (lf 14564270279) (lf 14564270279))) (node (node (lf 117108525703317) (lf 118211594469526) (lf 1884262) (lf 117108525703317)) (node (lf 11275657350) (lf 132506789159081) (lf 11275657350) (lf 11275657350)) (node (lf 170428060811286) (lf 13872528070710125199416) (lf 170428060811286) (lf 170428060811286)) (node (lf 15772246155) (lf 3162451) (lf 15772246155) (lf 15772246155)))) (node (node (node (lf 13355786375) (lf 1712329) (lf 3457387) (lf 13355786375)) (node (lf 119309428007049) (lf 120960977617050) (lf 119309428007049) (lf 119309428007049)) (node (lf 11879686315) (lf 132507057873101) (lf 11879686315) (lf 11879686315)) (node (lf 8389107757) (lf 139104597409980) (lf 8389107757) (lf 8389107757))) (node (node (lf 11610988683) (lf 1089988771796639890) (lf 3375485) (lf 11610988683)) (node (lf 119857237680266) (lf 778327) (lf 119857237680266) (lf 119857237680266)) (node (lf 1450157) (lf 132506990739632) (lf 1450157) (lf 1450157)) (node (lf 1745101) (lf 3482023) (lf 1745101) (lf 1745101))) (node (node (lf 10403094675) (lf 1761367) (lf 1277980) (lf 10403094675)) (node (lf 10805813401) (lf 127558852591782) (lf 10805813401) (lf 10805813401)) (node (lf 4094107701) (lf 139104933028083) (lf 4094107701) (lf 4094107701)) (node (lf 15638077641) (lf 3522871) (lf 15638077641) (lf 15638077641))) (node (node (lf 204823) (lf 136903762043093) (lf 2031736) (lf 204823)) (node (lf 7046832169) (lf 1117020816129196200) (lf 7046832169) (lf 7046832169)) (node (lf 8120639529) (lf 136905641238713) (lf 8120639529) (lf 8120639529)) (node (lf 14832738507) (lf 3490135) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 10268778631) (lf 1728595) (lf 3482023) (lf 10268778631)) (node (lf 7969822190145161576584) (lf 68725718605901) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685025453) (lf 139104396091597) (lf 12685025453) (lf 12685025453)) (node (lf 12684992669) (lf 25636634718) (lf 12684992669) (lf 12684992669))) (node (node (lf 13758734477) (lf 5973385299) (lf 3359103) (lf 13758734477)) (node (lf 121506572181645) (lf 194621209395299) (lf 121506572181645) (lf 121506572181645)) (node (lf 16174686377) (lf 1666395641519816786) (lf 16174686377) (lf 16174686377)) (node (lf 14430052551) (lf 3408159) (lf 14430052551) (lf 14430052551))) (node (node (lf 12013723795) (lf 12617996332616565440534) (lf 119861129461846) (lf 12013723795)) (node (lf 160532187676712) (lf 66527500754985) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443154611) (lf 139104664576181) (lf 16443154611) (lf 16443154611)) (node (lf 181425459003467) (lf 3473723) (lf 181425459003467) (lf 181425459003467))) (node (node (lf 5838659603) (lf 136903762043033) (lf 136355146301546) (lf 5838659603)) (node (lf 15637749927) (lf 1630362445917470762) (lf 15637749927) (lf 15637749927)) (node (lf 12416524441) (lf 136905573990584) (lf 12416524441) (lf 12416524441)) (node (lf 14027432077) (lf 3514795) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 10403029131) (lf 120410953392339) (lf 3506547) (lf 10403029131)) (node (lf 6107144219) (lf 139103053766861) (lf 6107144219) (lf 6107144219)) (node (lf 8707709976289488486540) (lf 1080994218401956012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1135011022027194524) (lf 3162371) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 96767761809544) (lf 16443416787) (lf 3473791) (lf 96767761809544)) (node (lf 8117414157133615939724) (lf 16242262243) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 434227) (lf 134706483716307) (lf 434227) (lf 434227)) (node (lf 14430036103) (lf 3178789) (lf 14430036103) (lf 14430036103))) (node (node (lf 14161436819) (lf 118211661586583) (lf 126458467762266) (lf 14161436819)) (node (lf 12081004712) (lf 136904835915977) (lf 12081004712) (lf 12081004712)) (node (lf 16443154581) (lf 136905641074869) (lf 16443154581) (lf 16443154581)) (node (lf 129207314784459) (lf 3547567) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 83573018345606) (lf 1794139) (lf 83573018345606) (lf 83573018345606)) (node (lf 8560118009301034123400) (lf 129758144512202) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 3422904347) (lf 14020102025498824900668) (lf 3422904347) (lf 3422904347)) (node (lf 13960298694) (lf 3408231) (lf 13960298694) (lf 13960298694))))) (node (node (node (node (lf 1204359) (lf 16174948557) (lf 3359083) (lf 1204359)) (node (lf 101715094462613) (lf 121510733439179) (lf 101715094462613) (lf 101715094462613)) (node (lf 11544125578) (lf 68727060930667) (lf 11544125578) (lf 11544125578)) (node (lf 1548349) (lf 139104664395965) (lf 1548349) (lf 1548349))) (node (node (lf 13624500363) (lf 120410953375891) (lf 3449251) (lf 13624500363)) (node (lf 120407060603019) (lf 995415378645057692) (lf 120407060603019) (lf 120407060603019)) (node (lf 1450033) (lf 132507057856721) (lf 1450033) (lf 1450033)) (node (lf 178126521466952) (lf 3293443) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 936845490254872712) (lf 14832803989) (lf 128653061865496) (lf 936845490254872712)) (node (lf 1288081172622163990) (lf 128108608643271) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 12081062034) (lf 2007157) (lf 12081062034) (lf 12081062034)) (node (lf 15638012103) (lf 3424567) (lf 15638012103) (lf 15638012103))) (node (node (lf 810733705035423890) (lf 1777753) (lf 1917034) (lf 810733705035423890)) (node (lf 15436406918) (lf 136904835670185) (lf 15436406918) (lf 15436406918)) (node (lf 170428060712982) (lf 13872528070710125068344) (lf 170428060712982) (lf 170428060712982)) (node (lf 129207314768011) (lf 3277139) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 11208417415) (lf 1974481) (lf 3539307) (lf 11208417415)) (node (lf 6789122479188201341064) (lf 120960977551514) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12684992683) (lf 132507057873069) (lf 12684992683) (lf 12684992683)) (node (lf 8389107741) (lf 139104597278908) (lf 8389107741) (lf 8389107741))) (node (node (lf 13758472331) (lf 1089990970819895442) (lf 3391869) (lf 13758472331)) (node (lf 119857170497674) (lf 1859683) (lf 119857170497674) (lf 119857170497674)) (node (lf 16174686381) (lf 132506990543024) (lf 16174686381) (lf 16174686381)) (node (lf 14228750536) (lf 3514795) (lf 14228750536) (lf 14228750536))) (node (node (lf 12013707411) (lf 12617996333166656897094) (lf 126454307012636) (lf 12013707411)) (node (lf 10805813401) (lf 127008761233574) (lf 10805813401) (lf 10805813401)) (node (lf 12416622771) (lf 136905641320661) (lf 12416622771) (lf 12416622771)) (node (lf 15638143177) (lf 3359035) (lf 15638143177) (lf 15638143177))) (node (node (lf 5838675991) (lf 119311441764505) (lf 2064508) (lf 5838675991)) (node (lf 7046897705) (lf 1925227) (lf 7046897705) (lf 7046897705)) (node (lf 8120639513) (lf 136905641107641) (lf 8120639513) (lf 8120639513)) (node (lf 15906480331) (lf 3391835) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 11342651529) (lf 63228026216531) (lf 3359091) (lf 11342651529)) (node (lf 7969822190145161560200) (lf 68725718605853) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15906250925) (lf 139104396091565) (lf 15906250925) (lf 15906250925)) (node (lf 16980091053) (lf 8658067577) (lf 16980091053) (lf 16980091053))) (node (node (lf 918828892453707914) (lf 7852466261) (lf 3383707) (lf 918828892453707914)) (node (lf 6936696433977169445004) (lf 133606435250403) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16174686377) (lf 1666395641519816754) (lf 16174686377) (lf 16174686377)) (node (lf 15503794375) (lf 3440927) (lf 15503794375) (lf 15503794375))) (node (node (lf 14161207443) (lf 119311441748167) (lf 1753174) (lf 14161207443)) (node (lf 1417385) (lf 136905372803303) (lf 1417385) (lf 1417385)) (node (lf 12416622741) (lf 134706483601589) (lf 12416622741) (lf 12416622741)) (node (lf 14698520779) (lf 3506491) (lf 14698520779) (lf 14698520779))) (node (node (lf 712727) (lf 136903762026649) (lf 138554169589866) (lf 712727)) (node (lf 15637815465) (lf 1630362445917274154) (lf 15637815465) (lf 15637815465)) (node (lf 16711622825) (lf 136904768684216) (lf 16711622825) (lf 16711622825)) (node (lf 15906611405) (lf 3309923) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11476770955) (lf 133605092925651) (lf 3539315) (lf 11476770955)) (node (lf 221203) (lf 121510733389981) (lf 221203) (lf 221203)) (node (lf 3288686631) (lf 1135037413930401964) (lf 3288686631) (lf 3288686631)) (node (lf 1548473) (lf 3187075) (lf 1548473) (lf 1548473))) (node (node (lf 114359947853960) (lf 14295916693) (lf 3506559) (lf 114359947853960)) (node (lf 8117414157133615890572) (lf 1892455) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7717953587) (lf 134156727894226) (lf 7717953587) (lf 7717953587)) (node (lf 127008023044231) (lf 3309861) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 86321931657363) (lf 118761685926086) (lf 131956025983066) (lf 86321931657363)) (node (lf 1368103) (lf 136904835915945) (lf 1368103) (lf 1368103)) (node (lf 3825623063) (lf 139104664330421) (lf 3825623063) (lf 3825623063)) (node (lf 129206375243915) (lf 3178821) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 117657945956498) (lf 12765570287955625001034) (lf 117657945956498) (lf 117657945956498)) (node (lf 1400875) (lf 129758144512170) (lf 1400875) (lf 1400875)) (node (lf 172627352502314) (lf 14020102025498824769596) (lf 172627352502314) (lf 172627352502314)) (node (lf 1704138) (lf 3424615) (lf 1704138) (lf 1704138))))) (node (node (node (node (lf 1204363) (lf 1712333) (lf 3391851) (lf 1204363)) (node (lf 101715094462601) (lf 120960977617098) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009387) (lf 68727060930605) (lf 4094009387) (lf 4094009387)) (node (lf 4094074909) (lf 139104127525053) (lf 4094074909) (lf 4094074909))) (node (node (lf 909820593553113227) (lf 133605092909203) (lf 3187075) (lf 909820593553113227)) (node (lf 85772310036618) (lf 6376087639) (lf 85772310036618) (lf 85772310036618)) (node (lf 7583703085) (lf 132507057856689) (lf 7583703085) (lf 7583703085)) (node (lf 1679561) (lf 3326211) (lf 1679561) (lf 1679561))) (node (node (lf 5570453523) (lf 16443416725) (lf 136349643374616) (lf 5570453523)) (node (lf 1318945) (lf 127558852821190) (lf 1318945) (lf 1318945)) (node (lf 16241819827) (lf 68727597867123) (lf 16241819827) (lf 16241819827)) (node (lf 13490512009) (lf 3473719) (lf 13490512009) (lf 13490512009))) (node (node (lf 954862087519248530) (lf 66526426882121) (lf 1966192) (lf 954862087519248530)) (node (lf 1384489) (lf 1117024664621465800) (lf 1384489) (lf 1384489)) (node (lf 170427658059798) (lf 13872528070709319761976) (lf 170427658059798) (lf 170427658059798)) (node (lf 1053962173263995018) (lf 3408215) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 13355901063) (lf 16174948557) (lf 3285391) (lf 13355901063)) (node (lf 7969714099905612644488) (lf 120410617757850) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11611234445) (lf 139104127639757) (lf 11611234445) (lf 11611234445)) (node (lf 12685058205) (lf 139104060407996) (lf 12685058205) (lf 12685058205))) (node (node (lf 11611119757) (lf 1089990970954113170) (lf 3416479) (lf 11611119757)) (node (lf 51131384602653) (lf 63229100089443) (lf 51131384602653) (lf 51131384602653)) (node (lf 16174686381) (lf 132506722107568) (lf 16174686381) (lf 16174686381)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279))) (node (node (lf 14161191059) (lf 12617996333166656897046) (lf 128653330300956) (lf 14161191059)) (node (lf 1319069) (lf 1908841) (lf 1319069) (lf 1319069)) (node (lf 12685058227) (lf 136905641320629) (lf 12685058227) (lf 12685058227)) (node (lf 14564270217) (lf 3391803) (lf 14564270217) (lf 14564270217))) (node (node (lf 5838675991) (lf 136903762043081) (lf 128658296356966) (lf 5838675991)) (node (lf 11879653543) (lf 58830516477995) (lf 11879653543) (lf 11879653543)) (node (lf 12416622745) (lf 136905574121688) (lf 12416622745) (lf 12416622745)) (node (lf 14832771277) (lf 3490139) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 13490135177) (lf 12470404365078758055954) (lf 3391859) (lf 13490135177)) (node (lf 1269787) (lf 139103053766869) (lf 1269787) (lf 1269787)) (node (lf 15906349229) (lf 132507057627309) (lf 15906349229) (lf 15906349229)) (node (lf 16980091037) (lf 8658067569) (lf 16980091037) (lf 16980091037))) (node (node (lf 11879424137) (lf 14564368595) (lf 3408255) (lf 11879424137)) (node (lf 8117288054694580748428) (lf 15705358563) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1974449) (lf 1666395641519685682) (lf 1974449) (lf 1974449)) (node (lf 127008023060679) (lf 3490079) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12013756563) (lf 119311441748119) (lf 136353804124246) (lf 12013756563)) (node (lf 1482921) (lf 132506789404873) (lf 1482921) (lf 1482921)) (node (lf 16443187381) (lf 139104933028053) (lf 16443187381) (lf 16443187381)) (node (lf 15772262603) (lf 3522875) (lf 15772262603) (lf 15772262603))) (node (node (lf 118207768879251) (lf 136903761928345) (lf 136355683172466) (lf 118207768879251)) (node (lf 15637881001) (lf 1630361895557480490) (lf 15637881001) (lf 15637881001)) (node (lf 16711622809) (lf 2072701) (lf 16711622809) (lf 16711622809)) (node (lf 15906480269) (lf 3342691) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 13624254603) (lf 118211795902611) (lf 3309941) (lf 13624254603)) (node (lf 6107127827) (lf 139103053766813) (lf 6107127827) (lf 6107127827)) (node (lf 401451) (lf 1135039063399170220) (lf 401451) (lf 401451)) (node (lf 1548465) (lf 3195139) (lf 1548465) (lf 1548465))) (node (node (lf 114361021595784) (lf 14832836821) (lf 3539327) (lf 114361021595784)) (node (lf 270363) (lf 1612345848116297798) (lf 270363) (lf 270363)) (node (lf 417811) (lf 134156727894194) (lf 417811) (lf 417811)) (node (lf 1035945575462789254) (lf 3522863) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 117108257235091) (lf 118761685926038) (lf 136354072559706) (lf 117108257235091)) (node (lf 335911) (lf 136905372803273) (lf 335911) (lf 335911)) (node (lf 3422871575) (lf 1135041812513849524) (lf 3422871575) (lf 3422871575)) (node (lf 15772377291) (lf 3211591) (lf 15772377291) (lf 15772377291))) (node (node (lf 117657945956486) (lf 12765570287955625000986) (lf 117657945956486) (lf 117657945956486)) (node (lf 368683) (lf 129758144315562) (lf 368683) (lf 368683)) (node (lf 172627352502298) (lf 14020102025498287898684) (lf 172627352502298) (lf 172627352502298)) (node (lf 1704134) (lf 3457383) (lf 1704134) (lf 1704134))))))
set_option maxRecDepth 65536 in
private def p2199549 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b223cc22304b9 0x7040fe447b8392 0x10d41fc447d8402 0x118c168846a88ff) (w 0x120605080c485a3 0xb1a241c20703f9 0x9c40d64485856a 0x1226050845a890f)) (q (w 0xec61d884330725 0x10ca245c4350845 0x10d41e64433886a 0xeae1d583fe879b) (w 0xf021ffc4330845 0x77c14344338916 0x12360dd82008917 0x123e0ff81e908f5))) (q (q (w 0x1042248c1e903fd 0x82c0d64493886a 0xee224bc207092b 0x3840914499875e) (w 0x10f621e83928937 0xee41c983af087d 0x127624b81fa8773 0x802247c48f0401)) (q (w 0xaa422c449f83c2 0x128e0ab83608943 0x12960e081c904c1 0xc86190849307f1) (w 0xca21fcc14d0289 0x65c05d44938612 0x12a61398374894f 0xf12255c34b0681)))) (q (q (q (w 0xeb41ea43a98752 0xf3e21783ce878b 0xf141f744ad8766 0x10e621c8392878b) (w 0x12be14d81d50519 0x2a2243c26d090d 0xf02054c0ab000e 0x10941f440ab886a)) (q (w 0xed21f4c3b50783 0x14404044b18752 0xefe1d783be8967 0x10b225ac29b0359) (w 0xeb41db442d885e 0xede1398372875b 0xf0a25bc34b06e5 0x12e60b3817f079e))) (q (q (w 0xbf225dc34b067d 0x10bc1f644bd856a 0x7fa1f3c3e7097f 0x6cc0ff44c18372) (w 0x13161a5836e8987 0x11aa1cac39508d5 0xc4c19643998732 0x13260f08286898f)) (q (w 0x1192265c2ab08a9 0x19a266c469055e 0x87c12f44cf82a2 0x3cc197421f84da) (w 0x26422644d181de 0xe661cc846689a7 0x13560e481cd065d 0x112c236829508b1))))) (q (q (q (q (w 0x43408b82fe89af 0x136e0f8831e89b3 0x602202c4350809 0x137e0c684dd8206) (w 0x5e606a80d902f1 0xea270c4250831 0x10d420a44e3803a 0x10d6181832a882b)) (q (w 0x116a272c1bb03fd 0x101421544e781c2 0x10bc1e1440585e2 0x109c1cd44e9882e) (w 0x34c00083bb09d7 0x105e217841689db 0x13a619a84e902c5 0x2277c16d0885))) (q (q (w 0x6fa1cdc39d0736 0xf3c1fd41bf8382 0x13c600781fe873b 0x10ce0b2843306cd) (w 0x6fe10081bf03f9 0x60a279c2090359 0xebc1eb44f58282 0xf361e6842a875f)) (q (w 0x8021ebc1e30401 0xc2417e44f783be 0x13ee0ef84a089f3 0x12d227ec3090711) (w 0x13fe14384b5852e 0x34c1f184270775 0x102e209840a87c7 0x13d417b841387a6)))) (q (q (q (w 0xe22213c4690206 0x5fa27ac38f02b2 0x104c0c045018282 0x10bc203441385ea) (w 0x10642128408880f 0x140e1d7817c8833 0xdfa282c2cf06cd 0x6d40ff4507860a)) (q (w 0x142e111828e8a13 0x8021fec42507f9 0x6cc0d644258372 0x3400882628a1b) (w 0x144611f81ac8a1f 0x143610081ef0a19 0x98a289c2410359 0x8fc14545158376))) (q (q (w 0x70c0d64517835a 0xdd40ab835e8a33 0x8c0fe451b86de 0xdcc07b82e88a3b) (w 0x10141bf451f86de 0x13ac1ee44058722 0x13b20d2c1a50002 0xd821eec13b027e)) (q (w 0xe22275c38502b2 0x8c10045218482 0x1496111825e8a47 0xa2c293c2430679) (w 0x77c0fd45298442 0xdbc07b83728a57 0x98c0e1825e8a5b 0xa3c0f5828a8a5f)))))) (q (q (q (q (q (w 0x10be21783b28a63 0xffe1c983ff06c9 0xb2a299c4bf086d 0xcf229ac1cb0382) (w 0x45c06d4537856a 0x14ee0fa831c8a73 0xbc229ec1330655 0x71c00c453f860a)) (q (w 0xb54197400b8016 0x71e21783ec8033 0x3121f6c43b0725 0x6e4131442f8132) (w 0x150618782fa8877 0x1202258c4b102c5 0x10dc1c945438772 0x1516009808c886f))) (q (q (w 0xafa1dcc3b90189 0xfcc1f543218642 0x514003810487d7 0x15261d7843e8a8f) (w 0xdfa2a5c3930306 0x15360c6817f079a 0x10fc1e5c3db0795 0x97a1edc39302c6)) (q (w 0x59a2a7c25d001e 0xff415f45518796 0x155603a80c48aa7 0xb7416480f106e9) (w 0x156616a836e8aaf 0xbfa2adc1e303f9 0x7f22aec0fd03a2 0x2840c1455f83ae)))) (q (q (q (w 0x158e05082808ac3 0xcf41a1815306c1 0x75c10281fc8acb 0xfba2b4c1ad0acf) (w 0x15241c943ef87e6 0x152603a816287e7 0x5fa2b5c0630491 0x14cc13f43f387e6)) (q (w 0x6e412e45338726 0x13602684ce8adb 0x87a267c24309d5 0xaa4240421f80ee) (w 0xe961d280008903 0x21d3c3a70001 0xe84000439f873e 0x61d180008743))) (q (q (w 0x34a1d1c3bb01a5 0x10fc1c940d3877a 0xe7e214839e8727 0x21d0c4210741) (w 0xfc41d24001881e 0xe9e1ec83a6874b 0xcb21ddc2ab0aa9 0x2640bf43bd83ea)) (q (w 0xfc60ea81fc87b3 0x149a207c3cb02c5 0x8ec1a144218472 0x45418e4429867e) (w 0xc6a21fc329065e 0x1562275c38d022e 0x8742b64527869a 0x15be1d383f68aab))))) (q (q (q (q (w 0x6022b8c2130681 0x44418f4573879a 0x13ae27583888aeb 0x6b22bbc34506e5) (w 0x15aa151c2a10546 0x14822b5c351043a 0x1541164521847e 0xb1a116c26104ba)) (q (w 0xb1a2bcc1b705ae 0x6dc130457b836e 0xcb40e5832a8afb 0x159615a85648397) (w 0xcf22bfc2b505f5 0xcfa2c0c351043a 0x11c10b458386a6 0xbea023c3350666))) (q (q (w 0x36a10bc30b03b6 0x4340824585831e 0xb340e282c88b0f 0x162e0de82608b13) (w 0x8ae14680590455 0x19a2c6c213066d 0x12604980950092 0xa7614e82990359)) (q (w 0xbec18081f50ae9 0x163e1a283708aeb 0xb24163801101c5 0xbea2c8c5570023) (w 0xb7c0d645938616 0x6b22cbc51b0b2b 0x15ea2ccc26f04d6 0x9d40d6457b85b6)))) (q (q (q (w 0x90c28d427584ee 0x8fc0f7847a8b37 0x8ae115828688f7 0x16761c7830f0359) (w 0xe3a2cfc17706e9 0x76c2a045a1832e 0x164615a85908a83 0xa1a062c06b0189)) (q (w 0x6b22d1c1f503da 0xbc01d45a583de 0x16a618a838a8b4f 0x123a2bdc2b50af5) (w 0x77c0fe45ab8372 0x16be18581ac8b5b 0x122a2d8c1b9058d 0x75411545b3846e))) (q (q (w 0x68e0d181b08b6b 0xdca0d8c1110209 0xd5c28f435b86b6 0xc441c545b78352) (w 0x90c11d848a8b73 0x16d60d585b48b77 0x164a2d9c23f0b65 0x9ac247459383ae)) (q (w 0x16fe0f585108b7b 0x13ca241c1d70905 0xb542c844f3840a 0x17060a781448b23) (w 0xfc22e1c2d90a79 0xb3c21f43f1840a 0x7f40d781d5057e 0x14421d45c583fe))))))) (q (q (q (q (q (q (w 0xfac20d45c780b2 0x17260f881ac8837 0x9322e5c215049d 0x6cc12e424d842a) (w 0x173e1ac83728b9b 0xe2a2e8c3530719 0xebc0c045d386a6 0x175e0ba83748bab)) (q (w 0xd7a2ecc1150715 0x176e1b8835f8482 0xc022eec09b04fd 0x8dc24745df856a) (w 0x14540dd85e184c2 0xe9e04e83a68a2b 0xcf2107c20f098d 0xad4263c241046e))) (q (q (w 0x179611b82288bc7 0x179e1468059050d 0x2f22f4c1930b09 0x6b2025c0bb0096) (w 0x44c19645eb839a 0x5bc0b980da8227 0x6d60da81ac8bdb 0x15ca2f7c2730885)) (q (w 0xd1417f837d01fa 0x11ec0fe40fd856e 0x14412f81d50bce 0x15ce25084cb044a) (w 0xd040e884cd084d 0x16cc12085e708ca 0x25c2b981ad047e 0x171c231825f00ae)))) (q (q (q (w 0x89402882630366 0x22213c4cb0942 0x171e144857380a2 0x63426f83cd0a0d) (w 0x137e25a828a879b 0x1284265848d0b8d 0x166c1b7450788f6 0x171e0f8855a8b37)) (q (w 0x6ec0d98009035a 0x179e27d82fb0996 0x122c295847b04b9 0x17c40d984fe8be3) (w 0xae42f382008be7 0x17cc11282230436 0x17ce25084cb09f6 0xb3416780dd0865))) (q (q (w 0x108c2824433858e 0x58c28780ab0596 0xd0409c80530012 0x11ac0b684330576) (w 0x9b4120826b0886 0x99403485f10722 0x12840dc856d093e 0x15b424784cb0876)) (q (w 0x7ea219c4cb0372 0x97424f82630a0e 0x5920fdc4a10996 0x10cc24fc46301c2) (w 0x1664235816d00d2 0x754243844304c6 0x132c12e84a103f6 0xd1c290846c8a0b))))) (q (q (q (q (w 0x108c17883650606 0xe441e380ab0816 0x744232850504ca 0x110c2cc846b02da) (w 0x9740fd81d5090e 0x12842f884cd08d2 0x123c21984630996 0x123a055c4cb04ba)) (q (w 0x97415b80ab098e 0x10cc25084cb0be2 0xd040c680fc8157 0x112c00480570686) (w 0xa440f7829d0a3a 0x13fc143809708da 0xe440ea85310b46 0x2ac0d981bb0866))) (q (q (w 0x153207ec4a10996 0x2401082ff0606 0x25c22580510272 0xa4414c825f0682) (w 0x16cc2dd850b08da 0xe4427d85f30916 0x6b425081bb0866 0x132c05581b301fa)) (q (w 0x14c264800883f7 0x131c214842104be 0x3f40d681fb056e 0x6cc0dd84330942) (w 0x119a07ec4cb0156 0xf4c18283ab0b8a 0x5040c6817f080a 0x119423484a10132)))) (q (q (q (w 0x7e42368463099a 0x112c028828f03a2 0x12d411f829904be 0x10cc07e81b30522) (w 0x128405581bb0012 0x109c14541f98996 0x6ec00484a103f2 0x112a0fcc4cb0156)) (q (w 0xa4414c837d031a 0x11b41c884c903f7 0x6cc0fc81e109fe 0xfec21684a10996) (w 0x3f426682cf057e 0x10cc23180ab035e 0x132c13583750aee 0xa2414c844a85e3))) (q (q (w 0x6021b2c0970132 0x100c1d782f306f2 0xafc08183fb080e 0x13221bcc463059e) (w 0x13fc13580fd0b36 0x132c05581b303c2 0x192202c1f90942 0x9240528155010a)) (q (w 0xfec21681fb0512 0xb3c1b58379057e 0xe441788365080a 0x3f42668465035e) (w 0x11b4003843308c6 0x6cc0fc81e109fe 0x9ac12f84a10156 0xb4c1f140658996)))))) (q (q (q (q (q (w 0xafc0238101027a 0x11fc20a818102fe 0x10c4215818d075e 0xe4414c81fb0896) (w 0x8c4250827b0556 0x19423584c9068e 0x78427f846d06ca 0x128423284cd03f2)) (q (w 0x6cc0d7843308c6 0x3f423484cb0156 0x97c0108572808f 0x13ec2d98301051e) (w 0x2ac0dd84a1008e 0x10cc07e82b90996 0xa1c0f781fc808f 0x6cc02381ad03aa))) (q (q (w 0x11e26584a10156 0x954250821b091d 0xb42032c0470996 0xc1419082cf0a36) (w 0x88c10d839106ee 0x118c26584a1008e 0x10741d784dc8157 0xe3c1a281850666)) (q (w 0x88c23482130712 0x11b426584a1008e 0x133414680970156 0x118c15c85e708ca) (w 0x119c10081af0372 0x894101820503e2 0x86c0d680650446 0x7f425084cb008e)))) (q (q (q (w 0x1940d9820080cb 0x86c24a40658996 0x128403281d5008e 0x78400484e50996) (w 0x1284023822500ca 0xa140fe40658996 0x1434250804700ca 0x11c10d8065050a)) (q (w 0x22023c4cb0942 0x8e42d2406580a6 0x512055c28f051a 0x3f61a1833d02a6) (w 0x40623482230685 0x88c19e81530685 0x41e08384ec8367 0x88c0d981450685))) (q (q (w 0x6ee29885168367 0xb1c16680f301c5 0x7e62f0843a81e7 0x11920fdc56f0565) (w 0x6c417d42038206 0x14bc0dd41b18602 0x6e416641bb84be 0x7f40e080aa840b)) (q (w 0x6dc0d640ab8402 0x8960dc80f2836f 0xe341c581f50549 0xa261df81228493) (w 0x7e2159c14102c1 0x6e416541f98372 0x7340e28260857f 0xbc620383fa85a7))))) (q (q (q (q (w 0x5f2190c0e108c5 0x16ba0c4c13b0312 0xb7c194433389aa 0xd961fc8372868f) (w 0xde61fc85eb06e1 0xcfc19e805b06ca 0x17041c543918696 0x131c1c843e3861e)) (q (w 0xcf402d83e306ca 0xde21c8c34b067e 0x131c19f833d00b6 0xbf40f6830086f3) (w 0x7c42ad810483db 0x16c0f6814501b2 0xbec0ee810487c7 0x7b40a280d907c6))) (q (q (w 0xcfc19e805b06f2 0xf8e03a824e86f3 0x11421fdc0310089 0xc3417e44058132) (w 0x16c1bc8364882b 0xe4a1b2c33f067a 0x7c418e43798a06 0xb32213c32b065e)) (q (w 0xad41644431856a 0xce01980448867 0x36a175c2d305d5 0x11fe0b8845182ea) (w 0xd224ac34b0715 0x7ce01d804303e6 0x15c2250c1f50635 0x12841c644cb868a)))) (q (q (q (w 0x44406d44a18716 0x7bc25a82a48223 0x1342152c2430546 0xb8c16482c70382) (w 0x134600b808e899b 0x3bc0d044dd81a2 0xa941c744e581e2 0xb5419542a58716)) (q (w 0x44e18a811289f7 0xdc2053c023014d 0x40c179450382ea 0x7340e184848a0b) (w 0x143616d81ac8a0f 0x110a1cac39508d9 0x9a622a846b04d2 0x4cc287c12d01b5))) (q (q (w 0x14860b880da8a2f 0x109c1b882410665 0x106c19c433386ea 0x109a20dc2150b96) (w 0x324062452f85c2 0x9740e28374818b 0x1536187838e8a63 0x156e095813101b5)) (q (w 0x144a2b7c0610129 0x11ec152838d03e2 0xaa42b145138392 0xd1e10483468553) (w 0x172a155c2ab07c5 0x9b42b543e3854e 0x14c613785308ac7 0x14ba1e6c3970799)))))))) (q (q (q (q (q (q (q (w 0x1403f452f81aa 0xa842b1407d80fa 0x936153824c80ff 0xcfa2b1c0d100f9) (w 0xb022b5c42906c2 0x77c0554571855e 0xbec01281048ae7 0x42c082457785fa)) (q (w 0x166e25e857f004a 0x168e17e81ed063d 0x169600181e3037d 0x11a422c83e308a9) (w 0xd60fb80348b5f 0x1442036c06d07c5 0x16ee12f82630386 0x17161ab823f06e5))) (q (q (w 0x132e13f84cb06f9 0x10f41d883ef0856 0xdc41af83748b97 0x58a1afc17505ba) (w 0x140c29045e18282 0xe0c195450386e2 0x144c19745e786e2 0x4cc17085eb86ea)) (q (w 0xc4c152832c8be3 0x17d61ab81ad0be7 0xe3418985c50359 0x17ac16f85f50716) (w 0xe2c19383708b8b 0x17d604c84488bd7 0xcd22f5c5eb0b89 0x50415785050832)))) (q (q (q (w 0x17de16a80108833 0x17c42f5835901b5 0x163a2e2c5c5025a 0x36a2c7c335059e) (w 0x17142f5c191032a 0xcd427083b48be3 0x17ee1a583708bf3 0x17d2209c1030825)) (q (w 0xb842f345f58142 0x17162e285f10266 0x36a2f3c36b0715 0x17140b88175062a) (w 0x11fe23f85c48be3 0x1714195836b0b51 0x17c423f8195025a 0x1d4035844088ff))) (q (q (w 0xc0c0e882f48883 0xa2614483928b8b 0x6ea2f8c20d065d 0xe5c1f641bb8446) (w 0x17fe03a81648bfb 0x682083c1070245 0x264062412382d2 0x180e032825e8c03)) (q (w 0xc7a302c13f02cd 0x1e400441f783ee 0x175a303c077063f 0xc14282460985ba) (w 0x18361fa82b08c17 0xdc2307c1e103f9 0x17541c9461185aa 0x10d616784348bab))))) (q (q (q (q (w 0x132a309c2650a4d 0xdca265c42d097e 0xe4a30ac34f02e2 0x72c25a4617808e) (w 0x10de02384368c33 0xe3230dc17f079e 0x163230ec14f02a6 0xd2c1c6458d868a)) (q (w 0x188616785f08c3f 0xcb426a81f50359 0x188609b86208c47 0x17c2193c3270021) (w 0x37c0b045f1826e 0x30c0b3416182d6 0xe8c04e839a82d7 0x6240b5818b01be))) (q (q (w 0xebc1e5854b02fa 0x1c41cd409d8726 0x626081837881bf 0x140a0c5c2b50721) (w 0x12d41c6437985ba 0xe6e1a8838c8727 0x188a281c3090659 0x840554623847e)) (q (w 0x77c0d886258602 0x42c08a82fe8c4f 0xcbc18b8594822b 0xa8a18bc4f3065a) (w 0x12dc2fd861f039a 0xd9c11a83488b2b 0x70c165423586c6 0xd8e1ac84a08693)))) (q (q (q (w 0xeea199c3330655 0xe5c23343678932 0x8fc0e682788c53 0xcba11fc37306e2) (w 0x4d610682e1026a 0xb960d682e501b5 0xfca026c2470099 0xb541ba462b8272)) (q (w 0x114e03a84528c5b 0x2ea04fc09f0349 0x54c06d41a5805e 0x5e00b803c8c5f) (w 0xcba01ec1990349 0x5041f9419985b2 0x50410a8338834b 0xfce1a783708673))) (q (q (w 0x36a2b0c1030ac1 0x3842b8410b8216 0x3640c884a08c63 0x18d618485c28c67) (w 0x18de067812b0341 0xbfa31cc3090aed 0x9bc174463b89b6 0x64e0c986368c7b)) (q (w 0x982230c0a108c1 0x176425046378372 0x16e60ca85b88943 0x4cc213c2d9084d) (w 0x120422445d981aa 0x15d4115463f885e 0x6fa2bac1ab03b6 0x46401a41bf8046)))))) (q (q (q (q (q (w 0x7de08c81f6806b 0x106a1afc0d706bd 0x4bc18b42a7854e 0xc5e10b8574825f) (w 0x168a20dc0c9085d 0x3242254575822e 0x168e11182868193 0x36a1ecc18d07b1)) (q (w 0x90c1a046418b72 0x191601281fc8c87 0x191e02e80cb0119 0x2d2324c21d0681) (w 0x43431c464b8196 0xe1c30c44f989f2 0x128e12184a28c33 0x18e602b80590685))) (q (q (w 0x1922307c20d0c1d 0x103c206464986a2 0x6de0db8478881f 0xb5416480ef0a5d) (w 0x79c10040ef8bee 0x7de0fb82fe88f3 0x17de02380a104fd 0x26c023862b0b95)) (q (w 0xef60f783bc8b97 0x119a315c1eb022a 0x172a182c465060a 0x14c1fc45cb831a) (w 0xec602383b08c9b 0x97c07e80530685 0x194618481ca8c9f 0x15ba329c4ad0305)))) (q (q (q (w 0xcb22b7c14507f2 0x3542134655825a 0x190e11c8642884f 0x11b232bc30508d9) (w 0x11c29946298c52 0xa0602382808a67 0x9f213fc04704fd 0x11c128427d808e)) (q (w 0x94e023825284a3 0xa0a127c047049d 0x11c2174283808e 0xf6e02383da885f) (w 0x10e21ffc04707fd 0x11c21e4439808e 0xfb602383ec887b 0xee22a5c0470a95))) (q (q (w 0x11c2ee43b9808e 0x31602380c48bbb 0x17f2300c0470c01 0x11c0c445fd808e) (w 0x132e02384ca8313 0xa2204ec0470139 0x11c2ea4289808e 0x69602381a48bab)) (q (w 0x106a31fc0470c7d 0x11c2a1441b808e 0x150e17085d6808f 0x150a1adc17106b5) (w 0x35c17081750bb6 0x154420142e188fe 0xfa61f482528baf 0xba22edc029016d))))) (q (q (q (q (w 0x11ec02242d385a6 0x40c2a542e9811e 0x7240e1852a8cb3 0x71e0e382828393) (w 0x7f401f801f0069 0xd1e1a385688a57 0xe3c27a811301b5 0x9e32280268227)) (q (w 0xa9227ac14102cd 0xa542e545698612 0xa5614a84ca8b97 0xcb2265c3eb04a5) (w 0x5c41f9465b841a 0x197620583ec87e7 0x6d232fc275096d 0x125c0fe81ff03aa))) (q (q (w 0x7561058508836b 0x16fa105c0d906c5 0x70e0fe81ff0386 0x29e14380a70515) (w 0x942145c65d05ed 0x1172126c24d08a6 0xe1c29d42f78142 0x154430b4363822e)) (q (w 0x114e0a0854a870f 0x10f21ecc4ad07b1 0x8cc10c4397872e 0xd1a10cc25104a6) (w 0x43417e42338616 0x4641c74347871e 0x11760ef86248233 0x124a256c0cb09a1)))) (q (q (q (w 0x15a2249c50301ea 0x1442268c5030ca2 0x140e0468091039e 0xdc41ab851906e9) (w 0x14ee23d86228a33 0x11e22a5c0f90091 0x135413c44798356 0x9e6308862d0482)) (q (w 0x8020dfc003037d 0xd2c25044918922 0xf661ec842e89ab 0x16d22a8c4910359) (w 0x125c0ff45698536 0x6a41ab83928b6b 0xd4411083408727 0x4c40b981a08c47))) (q (q (w 0x19461a5833c8c4b 0xc5a312c0d10c49 0x92c12643178a82 0xe340fa84948497) (w 0x11f42e481fc849b 0x172619d825c8a83 0xd022e8c1910ba1 0x324221464d8c9a)) (q (w 0x5b403583da8193 0x2f232ec44308d6 0x6e05680a90036 0x2e2054c0d10121) (w 0xee2330c185019a 0x1752331c44300d6 0x1dc32346658142 0x6e00d80b88c8f))))))) (q (q (q (q (q (q (w 0x44617d81110601 0x10401f80cb0015 0xbfc18785988017 0xa3411b80210456) (w 0xbfa0f2c1e5050e 0x76c187838f0b0e 0x167a0f2c29b03ca 0x16fc08a428784ea)) (q (w 0xad42ab8110822b 0xc061a783648537 0x169a2c3c34d0359 0x14c0a445a78026) (w 0x17741f382528ccf 0x5540474253842a 0xd2c296408f8126 0xf9e08185d48127))) (q (q (w 0xce22eec1330331 0x105c0c1828305de 0x8541d983cf097e 0x113c22485f50c7e) (w 0x1cc30242ef8282 0x3b407482c080e7 0x3b6188834681d3 0x7c627d81f10031)) (q (w 0x18e2119c1ab0465 0x9b412f4339856a 0x131c3014347843a 0xe6a224c21d0852) (w 0x176428742a18542 0x12fe081849a8737 0x7262d981c90359 0x131e1a5865f047d)))) (q (q (q (w 0x13ee2f185070359 0x11dc22f806d088d 0xd2c126406d88ae 0x6c60eb81b0849b) (w 0x111e0f1864505fd 0x14740ec802d004d 0xb610684f0804f 0x183222bc57505f9)) (q (w 0x40c24d845f874a 0x49c09484ec88ef 0xd0223bc60b08ee 0x15e2267c5c1099e) (w 0x10fc0d681c10b92 0x156426281ad0af6 0xb540f885990a4e 0x8940068514887f))) (q (q (w 0x11ec2aa4205840a 0xdca112c4c109e6 0x8741a6825f0c9a 0x1542260c1ad069b) (w 0xb1432744c58372 0x14c131450784ba 0x98e19e8341058a 0x98e13183690a0d)) (q (w 0x1ac062816d0961 0xb1614885f6818b 0x1302218c43108d1 0x130c0d644b18b32) (w 0xa7c25344c1892e 0x276081809c894f 0x50409d813f08ed 0xfb404e83bf0816))))) (q (q (q (q (w 0x1bc2d743ed8c2e 0x4dc314406f8886 0x51c26a83988817 0x4dc20584a102a6) (w 0xbcc220840e8817 0x131c156816902ee 0x16c18185bb067a 0x187c126849500a6)) (q (w 0x82c0a381450696 0x103e23281390732 0x31c26f82a30c7d 0x5a406e81a10a6a) (w 0x12641e5816302ce 0x17741798075081a 0x36c15682b708aa 0x16a419e83030b76))) (q (q (w 0x14c09c838b071a 0x58e0a2805b00ae 0x18bc17184f3065d 0xd440d681cb062a) (w 0x103c232840b02c6 0x69c2f941638406 0x10341b3845485c7 0xab415b82f3044a)) (q (w 0x12d415184210bea 0x7140ff4225835a 0xc0c1128211065e 0x18740d0838b018e) (w 0xb8c0b1814d02a6 0x80c20784650816 0x3842eb863082a7 0x16241978463059e)))) (q (q (q (w 0xf0403641638422 0x110c13483b5018a 0x2a431f82ef0bea 0x1d40b184b50546) (w 0x38c2dd80c708aa 0x16c0d083bd0a76 0x5340a8861d000a 0x51c0a4866701ae)) (q (w 0x11fc0a984690576 0x4e41018465081e 0xbc417a40058816 0x6bc0e880e10586) (w 0x7f418182cf08c6 0x196c2f8801903fe 0x18a42328395041a 0x16002840b0406))) (q (q (w 0xcb407c8035007d 0x36c0038517065e 0x53c0cb81950b82 0x14e432d4019800a) (w 0xd61ca8137026a 0x53c01a820d0031 0xde406d4019800a 0xd2c3288035856e)) (q (w 0x6542e0814700b6 0x640a783990c52 0xfcc15d4005800a 0x94200cc2d501de) (w 0x14d40d781ad0c26 0x60a02dc0dd0596 0x1b61e583af02d6 0x10342b8843505e5)))))) (q (q (q (q (q (w 0xabc0a0806d0806 0x384232820308d2 0x31609780da8153 0xcfc214852f069e) (w 0xaf415b8395000a 0x17fa054c1370152 0x5a41e583c100b6 0x110413c840d0812)) (q (w 0x10fc14382f308aa 0xab415d81f10606 0x641cd832b065e 0x118a00cc2d501de) (w 0x11941ca80190152 0xd0c23440198406 0x6441ae838c80b7 0xc5418980db035a))) (q (q (w 0x118c2ee81130a12 0xe3423483450832 0xc0c10684650ba2 0x640c881370cb6) (w 0x10c067852a8153 0xc5405480db01f2 0x4dc2f8865b041a 0xe740be40a98032)) (q (w 0x18c2077c1410ae2 0x1b420180f98c42 0x17da036c14101c2 0x15841ea821507de) (w 0x4be27985088227 0x115209ac297096a 0x4d422c8113040a 0x118a089c1410522)))) (q (q (q (w 0xcc415d811300da 0x6405484650406 0x44e32a80da80db 0xcfc2c184f30702) (w 0x4bc0d641358852 0xe2c1a083130472 0xd4c2798112825f 0xadc09783810486)) (q (w 0x17ac0368469026a 0x1b60548019000a 0x170c1b18381025d 0x13cc1c0832c8227) (w 0x44c15b8643067e 0x61407741138266 0xb3c23182a501c2 0x14f42e1832d0396))) (q (q (w 0x94c17740ef8266 0x12d403a80c708b2 0x115427281af0546 0x16c416482c70412) (w 0x4cc14882d90332 0x10241fe80f8825f 0x4bc23182af05e6 0x11a4232830306c6)) (q (w 0x2a403681130576 0x3bc10180050032 0x2a4036811308d2 0x64002820308ca) (w 0x1b60c8820a8033 0x112c30080990ca5 0x11a40a08203019e 0x2a406884428153))))) (q (q (q (q (w 0x64036855a8153 0xa7c08c84a681df 0x1584225809708b2 0xeb41e786010306) (w 0x1ac2f083c90786 0x5d40bb80db0886 0x2a407781a102d2 0x1b410184690282)) (q (w 0xaac22a406d8032 0xdbc1e0826504de 0x6b417982db0812 0xadc18182130472) (w 0x12ac30f824d055a 0x1b425d84950696 0x1b623280050406 0xd625d834b0069))) (q (q (w 0x11540d785690495 0x9941398275058e 0x2a6234855705ba 0x118c157858f0c61) (w 0x138430084430152 0xf441d583ad07d6 0x5040be83d307aa 0x5d401a84690576)) (q (w 0x80c23280db0896 0x6440ca8185000a 0x18ca002c06d032e 0x141cc403586a6) (w 0x1600c86290032 0x660c3813d02fd 0xae2036c2b50aed 0xbfc17e81eb0a1a)))) (q (q (q (w 0xe140d080f50216 0x18a41ac84b70702 0x2a61b98243000a 0xbec06d86150571) (w 0x6b418581eb0c56 0x2a42a1862d05be 0x2a61b980050486 0x36430a82b90aed)) (q (w 0x7a42c382b881df 0x68408684d9082a 0x3bc06d812d065a 0x18b42a1800506e6) (w 0x36c1ad81ac81f3 0xb7c07c830d0616 0x68207cc0050a86 0xc441c180db01ea))) (q (q (w 0x36a07ac629000a 0xe3c0ca81970a96 0x18a41ac835701ea 0x167c1b980a901f2) (w 0x11ec2af40f582ee 0x9d418783690712 0x116207cc629000a 0x11a40f28141054e)) (q (w 0x15dc15680f90bf6 0x115403a826502ee 0x1413a830f04e6 0x4540d040f98c52) (w 0xc3c07c8195071e 0x5dc002862904ea 0x9d207cc0f504ee 0x1407a80f90466))))))))) (q (q (q (q (q (q (q (q (w 0xd6c2cb40f581a2 0x196a07cc47f0c2a 0x3e406d812d061a 0x31207cc543000a) (w 0x6ac2a182bd01de 0x31600280f90616 0x118c2c882d50a35 0x11fc07c81ab018a)) (q (w 0xab427440c5800a 0xdd4008834502d2 0x179a077c60906de 0xab42fc40f9833a) (w 0x7ac06382fb0c7e 0x153405482a3096a 0x173c1a280db032a 0x69c18780f906e6))) (q (q (w 0x11a40a080ef0c12 0x1ac31480050316 0x2a606280f50886 0x6b41ab835b0c81) (w 0x50407780a905b6 0x140c5860908d2 0x110c062806b0c52 0x14b429040a981ea)) (q (w 0x18a400285b906e6 0xc5c07682e481df 0x115410a8459053e 0x11a419b821304ba) (w 0xab40d7844b0722 0x105c16082c30c02 0xf241e183ab075a 0x1ac0028167078e)))) (q (q (q (w 0x3842db80f50886 0xd641a280a908c6 0xb3c062862901de 0xa7c154845881f3) (w 0x112c0e880ed0522 0x5d4300811101b6 0xf241ba83ad07de 0xae40a0816701f2)) (q (w 0x3bc1ac834b08d2 0x1ac054846301c2 0x110c00280c50c52 0x73c01f40a981ea) (w 0xbf42df810b021e 0xe3c15e82b90222 0x36c0ca80050622 0x64c225403f8c52))) (q (q (w 0xcd420e84990c02 0xfc2318011055a 0xda41a584690282 0x16e4289834506da) (w 0x2a400280db032a 0xfe07a84430c52 0xe340e6830f0a21 0x6441ac83710716)) (q (w 0x111c08240c582e2 0x16642df830f05fe 0x3541b8823f039a 0xd2415140ef88f6) (w 0x18040b3844b01ba 0xcd420e84990796 0x15dc0a082ad0572 0xda41a5838108d2))))) (q (q (q (q (w 0x110c03580ef068a 0xfc0ba80d501ea 0x140548629018a 0x107424c841a81df) (w 0xab40cb83350896 0x18a40028577071e 0x116207cc14100d6 0xab417c82a70456)) (q (w 0x41622a8469000a 0xaac22c82130915 0x59c1e483eb07c6 0x414163846301c2) (w 0xc3c2cc851908aa 0xd2c234814101f2 0x9941a2824106d2 0x35407a844300d6))) (q (q (w 0x18a4062803f02ea 0x3e607780050152 0x4e40a084ab08d1 0x38404c82370972) (w 0xc3c231844b035a 0x73416e8185032e 0x3e41b8838d0712 0x31401f817501de)) (q (w 0x110c002862900d6 0x1ba01fc0a901ea 0x59c1e483eb0b5a 0xdc4231832501c2) (w 0x50406d81710c22 0x1ac132846905c2 0x115418680f50886 0xfc054830b0b32)))) (q (q (q (w 0x11441b8406f800a 0xc940fe40c587e6 0x1bc1b282f9018a 0x1be01f8005061a) (w 0xfc03781370cb5 0x316106832880df 0x31418681370665 0x11fc037836d06d2)) (q (w 0xfe00280a9007e 0x18d42f5813709a1 0x1401f83950732 0x1344096857680df) (w 0xe541cc80a98612 0x1427c8005007e 0x31601f83950732 0x26c0c0855d0501))) (q (q (w 0x614148861908b2 0xfbc20183af0266 0x14f416782c10802 0xe6400283090bd6) (w 0x118c06282ad01c2 0xe540cb844b00de 0xd44279409b807e 0x17ac249809b09fa)) (q (w 0xfc1cc8005072a 0x26e03780c50572 0x26c26885d30a2d 0xc2403780c50572) (w 0x1401f8399072a 0x15941aa8536800b 0x5040908386807f 0x11a2037c00508a6)))))) (q (q (q (q (q (w 0xad4180409b897a 0x3be1118468818b 0x11a207ac14308d1 0xcfc23440f986a6) (w 0x42e1a08468820b 0xaea087c2b508d1 0xcec23441118662 0x45610e84688227)) (q (w 0x8ba08cc22108d1 0x89c23441218662 0x4be002837e825b 0xdea099c0050645) (w 0x141be4135800a 0x50e2858468827b 0x11a20a3c3310571 0x141ed41498a52))) (q (q (w 0x54e2b2846882a3 0x11a20b1c3310459 0x121423441758b02 0x60e00283b08303) (w 0x11a20c3c00507fd 0x1430b407f80fe 0x66600284388317 0x10f20e2c005086d)) (q (w 0x10a423441cb800a 0x73e00283b8839b 0x11a20f2c57f08d1 0x6cc23441e98bc6) (w 0x7ae25d84688367 0xd7a0f8c56b08d1 0x3f423441ff8662 0x80e002861a81fb)))) (q (q (q (w 0x6220ddc1bb08d1 0x16542344189800a 0x8262cd8468840b 0x11a2108c0050469) (w 0x1414442158bbe 0x88600285d4843b 0x11a20d2c0050349 0x192423442238a6e)) (q (w 0x11e0028046844b 0x11a2113c63908d1 0x168c234422b8c9e 0x6de0db8468845b) (w 0x172a117c0050a65 0x11a2119c469000a 0x1422942358c2a 0x8fe2198468846f))) (q (q (w 0xa2a120c3f308d1 0x1414a424b800a 0x188c234424d88d2 0x94e14d846884a3) (w 0x11a2134c5d108d1 0x1432c42758602 0x9e6002865c84ef 0x198a049c09308d1)) (q (w 0x143324281800a 0xa261508468850f 0x11a2145c00507cd 0x13ec23442958672) (w 0xa8626784688537 0x11a2153c34d08d1 0x149423442a98892 0xad61a384688557))))) (q (q (q (q (w 0x11a2131c26308d1 0x12c423442b98c86 0x276002809c8577 0x11a2002c00507d9) (w 0xd423442c38ba6 0x1b60368468806b 0x11a201fc03f08d1 0x2b405d40c5818a)) (q (w 0x5040a840ad8096 0xb260a08276858f 0x140a058c0b10075 0x42a165c1ab048a) (w 0x12640c542d58272 0x17b4009809485b7 0xb8627280e285bf 0x62a171c0a100dd))) (q (q (w 0x30403742e58796 0x30405f806e85df 0x19c027805a8183 0x136123815b009a) (w 0x40411380530375 0xd1416a404f8366 0x136026809080cf 0x72a0adc2e502cd)) (q (w 0x10b40e241b38996 0x120405081c68377 0x14d408c81ac838f 0x13dc27884910222) (w 0x8c05b4111859a 0x71c22c4023803e 0x32e06585da838f 0xabc29f84eb08d9)))) (q (q (q (w 0x101c233846508c6 0x125c11d8119038a 0x13c424884f7041a 0x3c100828503a2) (w 0x3408880550102 0x44602a8081001e 0xb7a113c1d1038d 0x8ec11e85630b72)) (q (w 0xc11481ab03ce 0x179403e800f0402 0x1f602a80810222 0xa0c1338293013d) (w 0xfac1f7824f04fa 0x11ac233846d072e 0x147c22a806908b2 0x7440f3843100fa))) (q (q (w 0x3400182130402 0x6ac0d48121001e 0xb4114823b0462 0x15404081110bca) (w 0xb612d85b4801f 0x2da03ec00f022a 0x17d413f409f819a 0x15418f40b789ae)) (q (w 0x1a40e34111801e 0x3c12d820103a2 0xf1414141218426 0x6c0c280a10a02) (w 0x8040e884590192 0x84c09080c70222 0x58c11c823d00aa 0x1f612b825b00fa))))))) (q (q (q (q (q (q (w 0x3c12d83d7001e 0x446007825b09ee 0xb6007821b0059 0x802065c0cb0c7d) (w 0x17d403740238046 0x148c06580c70046 0xc03d81cb075a 0x8e411e805500d2)) (q (w 0xb412b825b02c6 0x11e40b14023801e 0x444007825704b6 0x802011c02d0046) (w 0xb40348213044e 0x6b2065c00f04b6 0x12740ec801f002e 0x1ec06580c7092e))) (q (q (w 0x45412d80550006 0x1f200bc00f0046 0x3e0078017005a 0x5e12c826d091d) (w 0x7e0f080a5051d 0x972011c00f0b99 0xa8405a402d801e 0x7f202ac0cd013e)) (q (w 0xb8c22d407d841a 0x27c07084f4813f 0x15b403481990752 0xc040800f003e) (w 0xd842b7810a803f 0x2d4122808300c2 0x18c02a40838176 0x42c0cb818f06c2)))) (q (q (q (w 0x154c0cc40558b82 0x1542cf82cf08c6 0x7600e81f680ab 0x15428e80210c75) (w 0x15626c8197003a 0x36405e81450571 0xbfc2a084db00c6 0x27e00e851d0042)) (q (w 0xaec0fa81ef088d 0x7404f80830176 0x3c2b6822b056e 0xa8c03f859c803b) (w 0xab415b8055003a 0x33403e801f0456 0x6bc00780230ada 0xc040807b005a))) (q (q (w 0xadc00f822a803b 0x3c2b6801d03c6 0x20400b80030102 0xc7c00bc00300f6) (w 0x7e1728164803b 0xa02011c0990349 0x33c068844b0132 0x40c125402d818e)) (q (w 0x15b4007863680ab 0xa7405180b880f7 0x206087862680ff 0x20e03d81b90b79) (w 0x116204fc1df0285 0xa6c2be4047808e 0x7a42d540a3835a 0x75c0f240b98b16))))) (q (q (q (q (w 0x43c0ba80a3061e 0x4b415481528197 0x97a068c10f000e 0x28e14d80a3022a) (w 0x2401285c703c9 0x28c0f680b901a2 0x9d41294025821e 0x77407980fd04aa)) (q (w 0x43c05180b9000e 0x151a068c0cb004a 0x8fc07a80e301aa 0x24096826300b6) (w 0x7b405c802501a2 0x96065810f0146 0x88a051c06903f1 0x16a01fc03f01f2))) (q (q (w 0x94087818104b6 0x340de843080b7 0x7bc2d6400d8172 0xaac15b81c90916) (w 0x16402b80510202 0x42c1a2813c80a3 0xf641d98139085a 0x15e0c68075085e)) (q (w 0x54205cc18502f9 0x5a033c18700ce 0x7840554017800e 0x1d41f483ba8197) (w 0x36430784da81a3 0x8b414b82b9028a 0x16b42d281470a82 0x784003845d05fe)))) (q (q (q (w 0x6fa06cc0cb0042 0x32c06c82b7009e 0xb4c254847281e7 0x614083862502c2) (w 0x69400c811f02d2 0x38411b82b30282 0xb24237844f088a 0x1d422a807100d6)) (q (w 0xefc1e583af00d2 0x25c079818b039e 0x32c06c860f014a 0x6417780f28033) (w 0x1ba00cc0cb012e 0x109422a8075012e 0x1be06581e10032 0x90c16583f90215))) (q (q (w 0x3240da81190992 0x109425980a5000e 0x32c0f080c70006 0x62037c06f0032) (w 0x15c22740d9836a 0x42c09c827708ea 0x13fc26482910486 0x29404b80d90232)) (q (w 0x1bc212845508fa 0x32c01081e1042a 0x5041ec40218032 0x84c27f844b08da) (w 0x29404b807501a2 0x1bc10081af08fa 0x78421284550042 0x115200cc0190196)))))) (q (q (q (q (q (w 0xc9c104402183f2 0x43c07e4057821e 0x1e4009808e80df 0x23e13582a68027) (w 0x64a020c4970081 0x53408540cb82f2 0x3fc1ee40d182ae 0x62c1d7817f0442)) (q (w 0x1164162801a81b3 0xfbc109812d01de 0x55416381cb01a2 0x3ce087849e81a3) (w 0x36c0c780d10341 0x1ac23580cb02da 0xbc02040cb8886 0x5c416380db011e))) (q (q (w 0x64c2c2404182d2 0x32c020808f8342 0x106221806b018e 0xf2c0b282bf0641) (w 0x3c4221806b0316 0xada065c16901ee 0x4e423381f1084e 0x119406b8279000a)) (q (w 0x1423340d188da 0x3d623684650a5e 0x3d413c814101a1 0x31c06581a1032e) (w 0x3cc0f840cb8082 0x5b409c81410796 0x1ac23582790316 0x4d418384ec81a3)))) (q (q (q (w 0xccc1b88467068a 0x4d2079c46d059e 0x15dc0828303068a 0xc8407982c081eb) (w 0x3d4156810f08c6 0x60c0cc842b07fa 0xb7402d40f388da 0x4fc09d80f280b7)) (q (w 0x39c06a81390282 0x39e190815a81ab 0x9402d801700c9 0x35407381ff001a) (w 0x35c221806b01a2 0x31c0d08197030a 0x7a02dc0cb0082 0xb1c11f801f8642))) (q (q (w 0x16c0b480f701e2 0x110c03580410196 0x16e002846c8083 0x34032c465006a) (w 0x4dc23382c7003e 0x32e095813101b6 0x119c232820b00b5 0x904006863c81a3)) (q (w 0x11ac06880c1046a 0x63c03580cb02da 0x4dc098812b01b6 0x18f2006c4430082) (w 0x31611a8241018a 0x5b423580d10182 0x16c23240cb8886 0x119c0b880c5040a))))) (q (q (q (q (w 0x194233405b831e 0x9412d843080cb 0x16c00f8065007e 0x3407180cb058e) (w 0x4ac06d806b031e 0x110c02081370262 0x460878010801b 0x232006c00d0191)) (q (w 0x5cc323801d0162 0x340988625002a 0x12940d6401f818e 0x21401d80430062) (w 0x68400d80630112 0xee2d38008804b 0x36a020c01f0bd1 0x1040d0816f003e))) (q (q (w 0x112021c00d018e 0x2d414e8089094a 0xec00b80a50176 0x6840068043005e) (w 0x137201dc0c70082 0x1dc02e807f04e2 0x31c00680410076 0x164045825e8077)) (q (w 0xbc056864b05d2 0x1c03b805d01b6 0x125c018800a800f 0x9842568239035a) (w 0xfea005c01b04be 0x2c243808b08f6 0x125c022400b8036 0x18c04480250166)))) (q (q (q (w 0x6840b780070016 0x6840b78007003a 0xec00f80c7001a 0x1512003c01f0bd2) (w 0x70c025400b80f2 0x191c04880370072 0x147200dc06100ee 0x24405a80bd08f6)) (q (w 0x6c00480170052 0x36c0b780610016 0x4ac00f80c7001a 0x1e00f85e9000e) (w 0x4e40a0812d0215 0xddc0c683610406 0x144c019400b8132 0x97c00bc4870116))) (q (q (w 0x2c23680c1025a 0x6840bb821f00ee 0x2e00680c70256 0x46c0e083190359) (w 0x21c01584e3008a 0x153c12f825d0012 0x7614584648037 0x44c14880af01da)) (q (w 0x3bc22c8249045e 0x89400b801b0426 0xfe404c800d0182 0x5e063812b0342) (w 0x3bc05384a30215 0x80c0a0823308b2 0xfe400b846d031a 0x6840bb80990016)))))))) (q (q (q (q (q (q (q (w 0x1c31280db0256 0x1162005c00d018e 0x112a00bc0ef016e 0x24a005c00b000e) (w 0x17c2e0401b84e6 0x7e0248095044a 0x7ca011c0230895 0xb9c07d80e50006)) (q (w 0x74187806c8007 0x6c13884870006 0x36c0cd8015003e 0x3042258099030a) (w 0x674063800d000e 0x8b2001c00b033e 0x104c14884d703a2 0x112c2328657079a))) (q (q (w 0xaea00dc46d08ce 0x3bc0ed82d10a62 0x8cc1d584590582 0xab423183210bfa) (w 0x6c26c84570136 0x654086811708da 0x119c04c819d0006 0x2c0c280070896)) (q (w 0x45c32d40038182 0x7600181370016 0x5cc1078487003d 0x7406d819b002a) (w 0x2c0608003026e 0xe003800d018e 0xcb418181bb025d 0x3bc08a84d709e6)))) (q (q (q (w 0x53c23680230216 0x644003818502b2 0x340b781370342 0x1162005c003018e) (w 0x694126810b01de 0x6142258099038a 0x6440ac814f08da 0x5bc00380c70342)) (q (w 0x5a00ac00d0006 0x8fc16840178426 0xb842088133059e 0xc0c24380130306) (w 0xb0c01a81f5076e 0x644060826901f2 0x36006816f018e 0xfc24680510011))) (q (q (w 0x5c00c81df013e 0x72c11983ef08b2 0x6340d2801b018a 0x112c04c800d08da) (w 0x119c092800301ae 0xe00a80070016 0x1302003c49703f9 0x28422c40098906)) (q (w 0x3603a84f48017 0x72c1d6800b0775 0x74403e401388aa 0x1a403a8020802b) (w 0x81c01381b0802f 0x46414a806e8037 0x130200ec10f0292 0x9bc0db401f856a))))) (q (q (q (q (w 0x2a2010c1a70352 0x5dc221402389f2 0x84c19b834506e6 0x66427085ef04be) (w 0x163412f402580d2 0x5040bb8273076e 0xc1428240278886 0x5c023402988da)) (q (w 0xa6403186608057 0x6d40c482790896 0x15cc23281410132 0x5c01581cf012e) (w 0x1ac0138454802f 0x664270806900ea 0x9ac2624027802e 0xe4c0da402f80f6))) (q (q (w 0x2740c4846d030a 0x25c2b984650282 0x5c0158027039e 0x11941588054802f) (w 0xe9c2b981d107ee 0xb6c1dd80970156 0x1154013c017057a 0x181c27780668057)) (q (w 0x1ec132801908d6 0x5c077843b00d2 0x1d402380198056 0x28c023402b88aa) (w 0x92a00cc0190056 0xba015c10308be 0x5c01384550042 0x6404180130032)))) (q (q (q (w 0xb5c26680108027 0x3c029806e8023 0x5e0608012801f 0x49408e80b90341) (w 0xab4305846c8033 0x4e40da81cd04a2 0x119c23280bf04ee 0x5c04081c5080e)) (q (w 0x74401540218026 0xfd41588028804f 0xaf413b813f074a 0x1a014c1c5080e) (w 0x65c144813f004e 0xaf405f802904ee 0x1e0098465002e 0x7f428283030549))) (q (q (w 0xac1fa81d10562 0x4fc0c283a503aa 0x17d42b082870052 0x1194081800708b2) (w 0xebc00b8021057a 0x1e0e284070316 0x8600d81d50359 0x15dc181813308cd)) (q (w 0x88a013c10f0326 0x9c10980c9009a 0x10c416781af0366 0x5a406e8019047e) (w 0x4e4007854902ce 0x6c14d8021039a 0xea41d78007021e 0x60c0cc818b0822)))))) (q (q (q (q (q (w 0xc22a8075018e 0xaa003c0170026 0xaf413b813f002a 0x11940038017017e) (w 0x43c008400f8026 0x7410b81ac8023 0x6141014015821e 0x15c22c81a10142)) (q (w 0x5a406e823f05b2 0x73409c815102ce 0x1d40638593035a 0x4400a81990752) (w 0x3c0038017021e 0x1e009800308aa 0x5ac070809d08e1 0x6641d481410592))) (q (q (w 0x4614f85a0801f 0xa7c008803d0635 0x26407084af089a 0x504164816b012e) (w 0x1c00781990752 0x384067844c801f 0x504164816b0132 0x6641d48465001e)) (q (w 0x139c0b5400f800e 0x3c0a082c90ac2 0x6640c583a9075e 0x11c2007c465000e) (w 0xf740b34013800a 0x12fc0708129024e 0xea423284670026 0x1d40c583bf0332)))) (q (q (q (w 0x442e2828c8027 0x49c1ee4011853e 0x59c20280158252 0x4422684bf01c2) (w 0xeec21780970026 0x1154232810300ea 0x72c1d6800f009e 0x62c1df81990752)) (q (w 0x1c15b81c5080e 0x49409181648027 0x74a00bc4bf01c2 0xf7c01582190346) (w 0xe7c00b83e507c2 0x4fc0c280010742 0x1d405f82770516 0xea41df8013018e))) (q (q (w 0x72c0cc818b07d6 0xadc13d804f08aa 0x60078465000e 0x1617b800508c1) (w 0x119c08180150439 0x140e7827702be 0x38400a816a800b 0xea424482f7097e)) (q (w 0x4e0c583bf0332 0x11ac10880eb07b9 0x7ac10e841f0212 0x4ec0af815d074a) (w 0x9dc14580710272 0x141bb8013039e 0x1c15b81830846 0x400784650206))))) (q (q (q (q (w 0xefc00b84628003 0x6640c581850752 0x115405f80750516 0x1c00080c70006) (w 0x1ac012400188ca 0x5424d40058282 0x25c2b9400f82f6 0x30c00781668027)) (q (w 0x28424482f709ce 0x62c1df81990752 0x5040b5400f800e 0x1c0cc83a90642) (w 0xe8c0b0846a8033 0x52c07f80df000a 0x115400c81a5046e 0x50400682b301ce))) (q (q (w 0x1c19081990752 0x36009800e800b 0x1a422a82b50011 0x340e783bb0502) (w 0x40e583ad000a 0x41a004c0c1000b 0x3a41ee400d8212 0x59410e81fb01fe)) (q (w 0x39c1908015027e 0x66400483a907fa 0x4176846308ce 0xc22a8075000e) (w 0x442384001800a 0x139c07084d3013a 0x50404b80a102d6 0x6641d481030592)))) (q (q (q (w 0x119400381c5080e 0x4dc312808e800b 0xacc2258169019a 0xa041d48185031a) (w 0xc8423681990406 0x50400280190046 0x160038001028e 0xfc432d81930639)) (q (w 0x12fc0088169024a 0x101c08183210bfe 0x71422a83a9077e 0x119402781990316) (w 0x1c2318001056e 0x1400580990896 0x25c0058573012e 0xbac1b581a08013))) (q (q (w 0x189401685f1020a 0x115409c8185024a 0x1d413b828b097e 0xa040e783bf00d2) (w 0x415b84650316 0x24002800708c6 0x159c00f84548017 0xa040e7806900ea)) (q (w 0x400280090016 0x362002c0bf0003 0x3a41d280d3001a 0x59c0b281fb0276) (w 0xefc23180e100e6 0x6640c583a907fa 0x26001845500ea 0x2fc00b81850441))))))) (q (w 0x62c1d483bf0206 0x1d406384650332 0x2e231800308aa 0x1407381410011) (w 0x115403a800b05da 0x380010006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2199549 : (runProg 5 (evenMask 217) (s2199549,get4 s2199549 0) p2199549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h23 h48 h55 h59 h61 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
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
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u8 := (R u23 (R u15 (R u7 Z308 7) 15) 23)
  have u5 := (R u23 (R u15 (R u7 Z314 7) 15) 23)
  have u3 := (R u23 (R u15 (R u7 Z317 7) 15) 23)
  have u39 := (R u23 (R u15 (R u7 Z320 7) 15) 23)
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u103 := (R (R (R Z4105 u39 39) u48 48) u112 112)
  have good : Claims4 f s2199549 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3791,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z2300 u61 61),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u29 Z1032 29),(R (R Z2752 u119 119) u125 125),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3220,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),Z2096,Z3854,(R u65 Z237 65)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2374,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z2880 u55 55),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R (R u96 Z1658 96) u128 128),Z3321,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),(R u98 Z2157 98),Z3929,(R u72 (R Z403 u71 71) 72)⟩,⟨(R u15 (R u7 Z729 7) 15),(R (R Z2616 u55 55) u59 59),(R u15 (R u7 Z729 7) 15),(R u15 (R u7 Z729 7) 15)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R Z2961 u123 123) u125 125),(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨(R u98 Z1826 98),Z3572,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z497,(R (R Z2221 u111 111) u123 123),Z4132,Z497⟩,⟨(R u27 (R u23 Z935 23) 27),Z2691,(R u27 (R u23 Z935 23) 27),(R u27 (R u23 Z935 23) 27)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z3017 u114 114),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u103 Z1893 103),Z3665,(R u103 Z1893 103),(R u103 Z1893 103)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u103 Z2043 103),Z3805,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z605,(R Z2324 u111 111),Z605,Z605⟩,⟨(R u18 Z1087 18),Z2781,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u29 Z1507 29),(R (R Z3224 u125 125) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R u72 Z275 72),(R Z2112 u97 97),Z3868,(R u72 Z275 72)⟩,⟨(R (R Z667 u79 79) u93 93),(R u63 (R u15 Z2398 15) 63),(R (R Z667 u79 79) u93 93),(R (R Z667 u79 79) u93 93)⟩,⟨(R u23 Z1189 23),(R (R Z2906 u119 119) u128 128),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u98 Z1736 98),Z3333,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2166,Z3951,(R u65 Z434 65)⟩,⟨(R u15 Z778 15),(R (R Z2642 u119 119) u123 123),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),(R Z2990 u50 50),(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,⟨(R u98 Z1836 98),Z3578,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z512,Z2233,(R (R Z4138 u48 48) u112 112),Z512⟩,⟨(R u18 Z972 18),(R Z2696 u114 114),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1394,Z3111,Z1394,Z1394⟩,⟨(R u98 Z1932 98),Z3719,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u72 Z2056 72),Z3826,(R u65 Z130 65)⟩,⟨Z614,Z2329,Z614,Z614⟩,⟨(R u82 Z1109 82),Z2788,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1539 96),(R u63 Z3235 63),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u72 Z288 72),Z2117,Z3879,(R u72 Z288 72)⟩,⟨Z714,(R (R (R Z2512 u17 17) u33 33) u50 50),Z714,Z714⟩,⟨(R u96 (R u72 Z1225 72) 96),Z2912,(R u96 (R u72 Z1225 72) 96),(R u96 (R u72 Z1225 72) 96)⟩,⟨(R (R (R Z1769 u3 3) u33 33) u39 39),Z3341,(R (R (R Z1769 u3 3) u33 33) u39 39),(R (R (R Z1769 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2195 u59 59),Z3957,(R u65 Z443 65)⟩,⟨(R u96 (R u72 Z820 72) 96),Z2652,(R u96 (R u72 Z820 72) 96),(R u96 (R u72 Z820 72) 96)⟩,⟨(R u82 Z1322 82),Z2997,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1852,Z3593,Z1852,Z1852⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z2258,Z4157,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z998 82),(R (R Z2721 u55 55) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u96 Z1433 96),(R (R Z3119 u123 123) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u98 Z1943 98),Z3756,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z2089 u33 33),Z3837,(R Z191 u66 66)⟩,⟨(R u29 (R u15 Z621 15) 29),Z2362,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1121 82),Z2799,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1546,(R u63 Z3269 63),Z1546,Z1546⟩⟩,⟨⟨(R u72 Z398 72),(R u98 Z2148 98),Z3883,(R u72 Z398 72)⟩,⟨Z720,(R (R (R Z2538 u81 81) u97 97) u114 114),Z720,Z720⟩,⟨Z1235,(R (R Z2938 u59 59) u61 61),Z1235,Z1235⟩,⟨(R u103 Z1789 103),Z3467,(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩,⟨⟨(R u65 Z450 65),Z2205,(R (R Z4124 u48 48) u112 112),(R u65 Z450 65)⟩,⟨(R u82 Z910 82),Z2680,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),Z3004,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u103 Z1882 103),Z3613,(R u103 Z1882 103),(R u103 Z1882 103)⟩⟩,⟨⟨Z547,(R Z2271 u112 112),Z547,Z547⟩,⟨(R u82 Z1012 82),Z2732,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1444 u91 91),Z3195,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 Z1985 103),Z3784,(R u103 Z1985 103),(R u103 Z1985 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2011,Z3792,(R u65 Z24 65)⟩,⟨Z593,(R Z2302 u61 61),Z593,Z593⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2753,(R u29 (R u23 Z1038 23) 29),(R u29 (R u23 Z1038 23) 29)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3221,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),Z2102,Z3858,(R u65 Z238 65)⟩,⟨Z651,Z2375,Z651,Z651⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2881 u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u34 Z1719 34),Z3323,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u72 (R Z404 u71 71) 72),(R u98 Z2160 98),(R (R Z3931 u48 48) u112 112),(R u72 (R Z404 u71 71) 72)⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R Z2619 u55 55) u59 59),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1271,(R (R Z2964 u123 123) u125 125),Z1271,Z1271⟩,⟨(R u98 Z1827 98),Z3574,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z498,(R (R Z2222 u111 111) u123 123),(R (R Z4135 u48 48) u112 112),Z498⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2692,(R (R (R Z964 u81 81) u87 87) u91 91),(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z3093 u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R u103 Z1894 103),Z3697,(R u103 Z1894 103),(R u103 Z1894 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u103 (R u72 Z2044 72) 103),Z3806,(R u65 Z118 65)⟩,⟨Z611,(R (R Z2325 u111 111) u125 125),Z611,Z611⟩,⟨(R u82 Z1103 82),Z2782,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u29 Z1509 29),(R (R Z3225 u125 125) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨(R u72 Z276 72),(R Z2114 u97 97),Z3873,(R u72 Z276 72)⟩,⟨(R (R Z668 u79 79) u93 93),(R u63 (R u15 Z2401 15) 63),(R (R Z668 u79 79) u93 93),(R (R Z668 u79 79) u93 93)⟩,⟨(R u96 (R u72 Z1222 72) 96),(R (R Z2907 u119 119) u128 128),(R u96 (R u72 Z1222 72) 96),(R u96 (R u72 Z1222 72) 96)⟩,⟨(R u98 Z1739 98),Z3335,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z437 65),Z2170,(R (R Z3952 u48 48) u112 112),(R u65 Z437 65)⟩,⟨(R u72 Z814 72),(R (R Z2645 u119 119) u123 123),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u18 Z1299 18),Z2992,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1837 98),Z3579,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2252,(R (R Z4139 u48 48) u112 112),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u18 Z983 18),(R Z2697 u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u27 Z1403 27),Z3112,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u98 Z1936 98),Z3722,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z2064,Z3830,(R u72 Z172 72)⟩,⟨Z616,Z2337,Z616,Z616⟩,⟨(R u82 Z1113 82),Z2793,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1540 96),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u72 Z289 72),(R u34 Z2119 34),Z3880,(R u72 Z289 72)⟩,⟨Z715,(R (R (R Z2513 u17 17) u33 33) u50 50),Z715,Z715⟩,⟨(R u96 Z1226 96),(R (R Z2933 u59 59) u61 61),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z1777 103),Z3462,(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2196 u59 59),Z4114,(R u65 Z446 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2656,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),Z2998,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R (R Z1874 u5 5) u33 33) u39 39),Z3594,(R (R (R Z1874 u5 5) u33 33) u39 39),(R (R (R Z1874 u5 5) u33 33) u39 39)⟩⟩,⟨⟨(R u27 Z528 27),Z2259,Z4160,(R u27 Z528 27)⟩,⟨(R u82 Z1000 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u96 Z1437 96),(R (R Z3120 u123 123) u128 128),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u98 Z1944 98),Z3763,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z2091,Z3840,(R u65 Z225 65)⟩,⟨(R u29 Z628 29),Z2363,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1126,(R Z2802 u114 114),Z1126,Z1126⟩,⟨(R Z1551 u93 93),Z3317,(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨(R u72 (R Z400 u71 71) 72),(R u98 Z2151 98),Z3884,(R u72 (R Z400 u71 71) 72)⟩,⟨Z721,(R (R (R Z2539 u81 81) u97 97) u114 114),Z721,Z721⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2946,(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨(R u103 Z1790 103),Z3488,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩,⟨⟨(R u65 Z452 65),Z2211,Z4127,(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2681,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1334 82),Z3007,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z1886,Z3620,Z1886,Z1886⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z2276,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨Z1021,(R (R Z2747 u119 119) u125 125),Z1021,Z1021⟩,⟨(R u29 Z1464 29),(R Z3199 u61 61),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z3786,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u103 Z2040 103),Z3801,(R u65 Z25 65)⟩,⟨Z594,Z2307,Z594,Z594⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2755,(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨Z1500,Z3222,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z239 65),Z2103,Z3861,(R u65 Z239 65)⟩,⟨Z653,(R Z2377 u112 112),Z653,Z653⟩,⟨Z1182,Z2897,Z1182,Z1182⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3325,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u72 Z405 72),(R u98 Z2161 98),Z3935,(R u72 Z405 72)⟩,⟨(R (R u15 Z747 15) u31 31),Z2623,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2965,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R u98 Z1828 98),Z3575,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z506 u66 66),Z2223,(R (R Z4136 u48 48) u112 112),(R Z506 u66 66)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2693,(R (R (R Z969 u81 81) u87 87) u91 91),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z3094 u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨Z1898,Z3703,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 (R u72 Z2047 72) 103),Z3809,(R u65 Z128 65)⟩,⟨Z612,(R (R Z2326 u111 111) u125 125),Z612,Z612⟩,⟨(R u82 Z1107 82),Z2783,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u29 Z1510 29),(R (R Z3226 u125 125) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u72 Z277 72),(R Z2115 u97 97),Z3874,(R u72 Z277 72)⟩,⟨(R (R Z670 u79 79) u93 93),Z2488,(R (R Z670 u79 79) u93 93),(R (R Z670 u79 79) u93 93)⟩,⟨(R u96 Z1223 96),(R (R Z2909 u119 119) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3337,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2191 u59 59),Z3955,(R u65 Z440 65)⟩,⟨(R u96 Z815 96),(R (R Z2646 u119 119) u123 123),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u82 Z1316 82),Z2994,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1839 98),Z3589,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z519 15),Z2253,(R (R Z4140 u48 48) u112 112),(R u15 Z519 15)⟩,⟨(R u18 Z985 18),Z2700,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u27 Z1404 27),Z3113,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u98 Z1937 98),Z3735,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z2076,Z3833,(R u72 Z184 72)⟩,⟨Z617,Z2339,Z617,Z617⟩,⟨(R u82 Z1115 82),Z2794,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1541 96),(R u63 Z3265 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z2131 34),Z3881,(R Z298 u66 66)⟩,⟨Z718,Z2525,Z718,Z718⟩,⟨(R u72 Z1227 72),(R (R Z2934 u59 59) u61 61),(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨(R u103 Z1778 103),Z3463,(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩,⟨⟨(R u65 Z447 65),Z2198,(R (R Z4115 u48 48) u112 112),(R u65 Z447 65)⟩,⟨(R u82 Z906 82),Z2678,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1328 82),Z3001,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u103 Z1880 103),Z3595,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z2265,Z4161,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u82 Z1009 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u96 Z1438 96),(R (R Z3122 u123 123) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u98 Z1948 98),Z3773,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2093,Z3841,(R u65 Z226 65)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2364,(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,⟨(R u23 Z1130 23),(R Z2804 u114 114),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z3318,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),(R u98 Z2152 98),Z3885,(R u72 (R Z401 u71 71) 72)⟩,⟨Z723,Z2594,Z723,Z723⟩,⟨(R u29 Z1242 29),(R (R Z2959 u123 123) u125 125),(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨Z1792,Z3495,Z1792,Z1792⟩⟩,⟨⟨Z486,(R (R Z2217 u111 111) u123 123),Z4129,Z486⟩,⟨Z917,Z2682,Z917,Z917⟩,⟨(R u27 Z1344 27),Z3010,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z1888,Z3632,Z1888,Z1888⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z2297 u61 61),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨Z1023,(R (R Z2748 u119 119) u125 125),Z1023,Z1023⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z3200 u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3787,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 (R u72 Z2041 72) 103),Z3803,(R u65 Z28 65)⟩,⟨Z599,(R (R Z2323 u111 111) u125 125),Z599,Z599⟩,⟨(R u18 Z1081 18),Z2768,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u29 Z1506 29),Z3223,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨(R Z244 u71 71),Z2106,Z3866,(R Z244 u71 71)⟩,⟨(R (R Z665 u79 79) u93 93),(R u63 Z2394 63),(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨(R u23 Z1186 23),Z2898,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u98 Z1735 98),Z3327,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2163 98),Z3938,(R u1 Z426 1)⟩,⟨Z777,(R (R Z2641 u119 119) u123 123),Z777,Z777⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z2966,(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,⟨(R u98 Z1829 98),Z3577,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R Z510 u66 66),Z2231,(R (R Z4137 u48 48) u112 112),(R Z510 u66 66)⟩,⟨Z970,(R Z2694 u114 114),Z970,Z970⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z3096 u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R Z1903 u97 97),Z3718,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u72 Z2053 72),Z3823,(R u65 Z129 65)⟩,⟨Z613,(R (R Z2328 u111 111) u125 125),Z613,Z613⟩,⟨(R u82 Z1108 82),Z2787,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u96 Z1538 96),(R (R Z3227 u125 125) u128 128),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u72 Z287 72),(R Z2116 u97 97),Z3875,(R u72 Z287 72)⟩,⟨Z687,Z2499,Z687,Z687⟩,⟨(R u72 Z1224 72),(R (R Z2910 u119 119) u128 128),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1746,Z3339,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z441 65),(R Z2193 u59 59),Z3956,(R u65 Z441 65)⟩,⟨(R u96 (R u72 Z817 72) 96),Z2647,(R u96 (R u72 Z817 72) 96),(R u96 (R u72 Z817 72) 96)⟩,⟨(R u82 Z1319 82),Z2995,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1840 98),Z3591,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u27 Z522 27),Z2257,Z4153,(R u27 Z522 27)⟩,⟨(R u82 Z997 82),Z2719,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u96 Z1432 96),(R (R Z3118 u123 123) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u98 Z1942 98),Z3739,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z2086 u33 33),Z3835,(R u72 Z185 72)⟩,⟨Z618,Z2361,Z618,Z618⟩,⟨(R u82 Z1120 82),Z2795,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1542 96),(R u63 Z3266 63),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R u72 Z391 72),(R u98 Z2145 98),Z3882,(R u72 Z391 72)⟩,⟨Z719,(R (R (R Z2537 u81 81) u97 97) u114 114),Z719,Z719⟩,⟨(R u96 (R u72 Z1228 72) 96),(R (R Z2935 u59 59) u61 61),(R u96 (R u72 Z1228 72) 96),(R u96 (R u72 Z1228 72) 96)⟩,⟨Z1780,Z3465,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z449 65),Z2200,Z4122,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),Z2679,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),Z3003,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u103 Z1881 103),Z3596,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨Z542,Z2269,Z4165,Z542⟩,⟨(R u82 Z1011 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u96 Z1439 96),Z3177,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u98 Z1950 98),Z3774,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2094,Z3848,(R u65 Z227 65)⟩,⟨(R u15 Z631 15),Z2365,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z2805 u114 114),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z3319,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨(R u72 (R Z402 u71 71) 72),(R u98 Z2154 98),Z3886,(R u72 (R Z402 u71 71) 72)⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R Z2615 u55 55) u59 59),(R u15 (R u7 Z726 7) 15),(R u15 (R u7 Z726 7) 15)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R Z2960 u123 123) u125 125),(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨(R Z1796 u97 97),Z3543,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z489,(R (R Z2219 u111 111) u123 123),Z4131,Z489⟩,⟨(R u27 (R u23 Z922 23) 27),Z2690,(R u27 (R u23 Z922 23) 27),(R u27 (R u23 Z922 23) 27)⟩,⟨(R u27 Z1355 27),(R Z3016 u114 114),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u103 Z1892 103),Z3644,(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R Z2299 u61 61),(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R Z2750 u119 119) u125 125),(R u29 (R u23 Z1025 23) 29),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z3201 u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3789,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2199549 ok2199549)
