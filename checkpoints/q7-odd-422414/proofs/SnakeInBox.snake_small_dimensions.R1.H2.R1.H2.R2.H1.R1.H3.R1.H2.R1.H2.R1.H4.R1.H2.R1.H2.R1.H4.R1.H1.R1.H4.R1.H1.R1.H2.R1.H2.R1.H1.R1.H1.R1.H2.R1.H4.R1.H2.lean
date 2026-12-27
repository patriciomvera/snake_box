import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2421855 : Store4 := (node (node (node (node (node (lf 90119) (lf 132504104607913) (lf 3350935) (lf 90119)) (node (lf 7748434236364146507923) (lf 12953559213) (lf 3285391) (lf 7748434236364146507923)) (node (lf 1286173) (lf 13960298694) (lf 10604134430) (lf 1286173)) (node (lf 1859747) (lf 1585320401323032608) (lf 835685) (lf 1859747))) (node (node (lf 13355786375) (lf 16443154611) (lf 3490079) (lf 13355786375)) (node (lf 10671562903) (lf 614467) (lf 86871082516496) (lf 10671562903)) (node (lf 1288047087694594070) (lf 14698569875) (lf 12482723894) (lf 1288047087694594070)) (node (lf 7046766631) (lf 7181262891) (lf 16107110512) (lf 7046766631))) (node (node (lf 5033287691) (lf 66524816023593) (lf 3522871) (lf 5033287691)) (node (lf 7969822186296669536392) (lf 5436416009) (lf 105563317338136) (lf 7969822186296669536392)) (node (lf 53328528793625) (lf 118761350283414) (lf 12483084346) (lf 53328528793625)) (node (lf 15772000427) (lf 925799) (lf 15772000427) (lf 15772000427))) (node (node (lf 17043571204107) (lf 1548349) (lf 3293509) (lf 17043571204107)) (node (lf 102815008792731) (lf 14698520779) (lf 131951865233436) (lf 102815008792731)) (node (lf 106113677910173) (lf 120410617757850) (lf 983107) (lf 106113677910173)) (node (lf 1441958) (lf 16443416757) (lf 1441958) (lf 1441958)))) (node (node (node (lf 1335431) (lf 63225610018867) (lf 3244303) (lf 1335431)) (node (lf 86321931657363) (lf 1581121) (lf 3309941) (lf 86321931657363)) (node (lf 103914654638235) (lf 1712209) (lf 12886237248) (lf 103914654638235)) (node (lf 1876137) (lf 958565) (lf 16107044965) (lf 1876137))) (node (node (lf 40134926016521) (lf 12685058197) (lf 3227941) (lf 40134926016521)) (node (lf 711652314142883974) (lf 1679561) (lf 119856431841296) (lf 711652314142883974)) (node (lf 87971601793174) (lf 6241820693) (lf 786486) (lf 87971601793174)) (node (lf 11342766217) (lf 1062978719843958954) (lf 11342766217) (lf 11342766217))) (node (node (lf 11476885643) (lf 1531963) (lf 3506491) (lf 11476885643)) (node (lf 17044376608779) (lf 14564270279) (lf 131951596797976) (lf 17044376608779)) (node (lf 18143888220177) (lf 66526963769369) (lf 12483231802) (lf 18143888220177)) (node (lf 8633913990596238000266) (lf 7583965233) (lf 8633913990596238000266) (lf 8633913990596238000266))) (node (node (lf 936836693155217544) (lf 35738221977629) (lf 3359067) (lf 936836693155217544)) (node (lf 102814874558603) (lf 14698504331) (lf 10940039198) (lf 102814874558603)) (node (lf 106113677893785) (lf 53332555816989) (lf 14630568026) (lf 106113677893785)) (node (lf 35737416572945) (lf 1693419987324829752) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 89070240874630) (lf 102816485367955) (lf 3375385) (lf 89070240874630)) (node (lf 1237015) (lf 106115557105825) (lf 3506553) (lf 1237015)) (node (lf 121508719763613) (lf 16174948553) (lf 835619) (lf 121508719763613)) (node (lf 1026919682631073954) (lf 2007269) (lf 15704342630) (lf 1026919682631073954))) (node (node (lf 92919001391241) (lf 1396146674501730326) (lf 3211559) (lf 92919001391241)) (node (lf 84628054252200188107210760) (lf 1876181) (lf 128652524994576) (lf 84628054252200188107210760)) (node (lf 10671571094) (lf 14295916693) (lf 16107044918) (lf 10671571094)) (node (lf 15637815465) (lf 132507057873101) (lf 15637815465) (lf 15637815465))) (node (node (lf 24740957921293) (lf 1414163272302936090) (lf 3375425) (lf 24740957921293)) (node (lf 32437673615379) (lf 15638077641) (lf 10469425180) (lf 32437673615379)) (node (lf 53328528777233) (lf 1558296054712647706) (lf 12885737536) (lf 53328528777233)) (node (lf 12684992683) (lf 132506990543024) (lf 12684992683) (lf 12684992683))) (node (node (lf 3422724115) (lf 12953559227) (lf 3318163) (lf 3422724115)) (node (lf 120409073901723) (lf 5167996941) (lf 10603749406) (lf 120409073901723)) (node (lf 864779649745649808) (lf 121510733455517) (lf 14630715482) (lf 864779649745649808)) (node (lf 12953460905) (lf 16376365244) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 1543626759) (lf 3825639445) (lf 3490077) (lf 1543626759)) (node (lf 30238650327047) (lf 106115490054304) (lf 3416479) (lf 30238650327047)) (node (lf 8117414155484147122316) (lf 1728595) (lf 16107044899) (lf 8117414155484147122316)) (node (lf 10847144904496058220550) (lf 108807456308923179341512744) (lf 131957099724906) (lf 10847144904496058220550))) (node (node (lf 900812294652502150) (lf 35737953558553) (lf 3359031) (lf 900812294652502150)) (node (lf 101715094462601) (lf 13490512007) (lf 86871619387416) (lf 101715094462601)) (node (lf 35736342749213) (lf 14832803989) (lf 119859250413626) (lf 35736342749213)) (node (lf 1400875) (lf 16175177933) (lf 1400875) (lf 1400875))) (node (node (lf 95118293082253) (lf 103366643826858) (lf 3522881) (lf 95118293082253)) (node (lf 50031738707987) (lf 8560262142083443769480) (lf 10469769244) (lf 50031738707987)) (node (lf 53330676293657) (lf 121510733373595) (lf 14630469699) (lf 53330676293657)) (node (lf 15906250925) (lf 1666395090623021106) (lf 15906250925) (lf 15906250925))) (node (node (lf 12013723795) (lf 12685107357) (lf 3490145) (lf 12013723795)) (node (lf 8043618172539944263826) (lf 14832771277) (lf 15369224222) (lf 8043618172539944263826)) (node (lf 417827) (lf 14832803997) (lf 15704342624) (lf 417827)) (node (lf 16174686353) (lf 3187075) (lf 16174686353) (lf 16174686353))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607889) (lf 3449251) (lf 9518817198302440800262)) (node (lf 1220629) (lf 12953559197) (lf 3424627) (lf 1220629)) (node (lf 85835946946058649289785356) (lf 1704138) (lf 10604183582) (lf 85835946946058649289785356)) (node (lf 10773348927599370633250) (lf 1585320401054597152) (lf 1876070) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 12685090997) (lf 3522847) (lf 11208417415)) (node (lf 10268893319) (lf 680003) (lf 10939924496) (lf 10268893319)) (node (lf 1288047087694594062) (lf 119860996235410) (lf 12885426230) (lf 1288047087694594062)) (node (lf 3825606697) (lf 130307900137643) (lf 3825606697) (lf 3825606697))) (node (node (lf 5033517067) (lf 106115288703129) (lf 3359035) (lf 5033517067)) (node (lf 7969822190145161576584) (lf 7047028745) (lf 10201333784) (lf 7969822190145161576584)) (node (lf 35736342749201) (lf 1777753) (lf 128655343566906) (lf 35736342749201)) (node (lf 12550758539) (lf 876647) (lf 12550758539) (lf 12550758539))) (node (node (lf 1215980696489771014) (lf 35738222026805) (lf 3342661) (lf 1215980696489771014)) (node (lf 120407194837147) (lf 15772262603) (lf 10469916700) (lf 120407194837147)) (node (lf 88521357598865) (lf 1810525) (lf 14630518874) (lf 88521357598865)) (node (lf 1392806) (lf 134705476960436) (lf 1392806) (lf 1392806)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 3178773) (lf 1204363)) (node (lf 117108257235091) (lf 1441187618913452064) (lf 3252619) (lf 117108257235091)) (node (lf 121506840682651) (lf 62128917192721) (lf 14630469667) (lf 121506840682651)) (node (lf 1482925) (lf 1876195) (lf 16108003440) (lf 1482925))) (node (node (lf 84122371432583) (lf 16443220149) (lf 3260709) (lf 84122371432583)) (node (lf 1253401) (lf 1745097) (lf 9664462864) (lf 1253401)) (node (lf 87971601793174) (lf 7852433429) (lf 1876022) (lf 87971601793174)) (node (lf 15637749927) (lf 129758144315562) (lf 15637749927) (lf 15637749927))) (node (node (lf 13624369291) (lf 33539064487979) (lf 3522875) (lf 13624369291)) (node (lf 32437673631771) (lf 15638012103) (lf 10201481240) (lf 32437673631771)) (node (lf 35736342732825) (lf 14564368537) (lf 12885450816) (lf 35736342732825)) (node (lf 4094009387) (lf 132507057660081) (lf 4094009387) (lf 4094009387))) (node (node (lf 936845490254913676) (lf 11658617006051033448476) (lf 3391835) (lf 936845490254913676)) (node (lf 120407060603019) (lf 15772246155) (lf 10603642910) (lf 120407060603019)) (node (lf 106113677893777) (lf 53332555767837) (lf 128657491050586) (lf 106113677893777)) (node (lf 62126769446953) (lf 15906611389) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 1105927) (lf 98968060313746) (lf 3490073) (lf 1105927)) (node (lf 30238247673875) (lf 106115288670369) (lf 3539321) (lf 30238247673875)) (node (lf 6936696433977169445004) (lf 14027399313) (lf 1335398) (lf 6936696433977169445004)) (node (lf 1368103) (lf 7047274535) (lf 16107044966) (lf 1368103))) (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 3244331) (lf 110511187435657)) (node (lf 84122774184073) (lf 125358554317000) (lf 131951059927056) (lf 84122774184073)) (node (lf 1318945) (lf 14832836821) (lf 933942) (lf 1318945)) (node (lf 12416524425) (lf 132507057873069) (lf 12416524425) (lf 12416524425))) (node (node (lf 86321394720907) (lf 1414162721943142426) (lf 3408193) (lf 86321394720907)) (node (lf 32437673615371) (lf 14027399305) (lf 102265050841116) (lf 32437673615371)) (node (lf 53330676293661) (lf 1558296054712582170) (lf 128655746220096) (lf 53330676293661)) (node (lf 15906218155) (lf 132506722107568) (lf 15906218155) (lf 15906218155))) (node (node (lf 5570207763) (lf 103916399665309) (lf 3375457) (lf 5570207763)) (node (lf 120409073868947) (lf 6241787981) (lf 119857371365406) (lf 120409073868947)) (node (lf 864779649611399312) (lf 14832853197) (lf 827488) (lf 864779649611399312)) (node (lf 16174686377) (lf 15839494332) (lf 16174686377) (lf 16174686377)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 3359007) (lf 2617368583)) (node (lf 87421443301523) (lf 106115489988768) (lf 3383707) (lf 87421443301523)) (node (lf 8117414157133615890572) (lf 63228026200147) (lf 16107462768) (lf 8117414157133615890572)) (node (lf 11342766215) (lf 128108407095464) (lf 15704408170) (lf 11342766215))) (node (node (lf 5033271307) (lf 66524816023607) (lf 3408183) (lf 5033271307)) (node (lf 6789122479188201341064) (lf 13490512007) (lf 10939990040) (lf 6789122479188201341064)) (node (lf 53328528793629) (lf 16443416725) (lf 12483035194) (lf 53328528793629)) (node (lf 58827831861259) (lf 16175177901) (lf 58827831861259) (lf 58827831861259))) (node (node (lf 112710479126669) (lf 103366643826842) (lf 3547567) (lf 112710479126669)) (node (lf 50031738707979) (lf 1663051) (lf 15369207836) (lf 50031738707979)) (node (lf 53330676293649) (lf 120960977617098) (lf 835651) (lf 53330676293649)) (node (lf 15906218125) (lf 2007157) (lf 15906218125) (lf 15906218125))) (node (node (lf 12013756563) (lf 106115557138589) (lf 3514795) (lf 12013756563)) (node (lf 8043618172539944263818) (lf 15906513101) (lf 10604036126) (lf 8043618172539944263818)) (node (lf 1368227) (lf 14832738461) (lf 16107044960) (lf 1368227)) (node (lf 106114751766673) (lf 3227907) (lf 106114751766673) (lf 106114751766673))))) (node (node (node (node (lf 1138823) (lf 8855301943827363070096) (lf 3514795) (lf 1138823)) (node (lf 10182981059645284720658) (lf 12685058205) (lf 3506547) (lf 10182981059645284720658)) (node (lf 85837127663781805736280084) (lf 1704134) (lf 1335350) (lf 85837127663781805736280084)) (node (lf 1417385) (lf 15302680738) (lf 15704342629) (lf 1417385))) (node (node (lf 13355901063) (lf 12416622741) (lf 3178789) (lf 13355901063)) (node (lf 10671546515) (lf 811075) (lf 9664118800) (lf 10671546515)) (node (lf 1288047087694561294) (lf 1744981) (lf 548918) (lf 1288047087694561294)) (node (lf 11879653543) (lf 129758144512202) (lf 11879653543) (lf 11879653543))) (node (node (lf 10403029131) (lf 106115288604825) (lf 3391803) (lf 10403029131)) (node (lf 7969822190145161560200) (lf 99135754527527676485877768) (lf 10201382936) (lf 7969822190145161560200)) (node (lf 53328528793617) (lf 66526963769429) (lf 131953878499386) (lf 53328528793617)) (node (lf 15772115115) (lf 7584161873) (lf 15772115115) (lf 15772115115))) (node (node (lf 114910844690577) (lf 35738222026797) (lf 3424585) (lf 114910844690577)) (node (lf 102814874558611) (lf 129207314784459) (lf 10469965852) (lf 102814874558611)) (node (lf 106113677910169) (lf 53332555817045) (lf 14630559834) (lf 106113677910169)) (node (lf 1450033) (lf 1693419988130267192) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1335435) (lf 63225610002451) (lf 3277077) (lf 1335435)) (node (lf 99516339658901) (lf 1441187618913386528) (lf 3424633) (lf 99516339658901)) (node (lf 103914386186381) (lf 16174948557) (lf 786467) (lf 103914386186381)) (node (lf 1876141) (lf 1908965) (lf 1876082) (lf 1876141))) (node (node (lf 92919001325703) (lf 1396146674501828646) (lf 3309861) (lf 92919001325703)) (node (lf 48932092846103) (lf 1876169) (lf 15369109520) (lf 48932092846103)) (node (lf 10738720922) (lf 14832804051) (lf 835638) (lf 10738720922)) (node (lf 12416589993) (lf 129207784521898) (lf 12416589993) (lf 12416589993))) (node (node (lf 13624500363) (lf 1414163272303001642) (lf 3277117) (lf 13624500363)) (node (lf 50029859676187) (lf 13490512009) (lf 86871887822876) (lf 50029859676187)) (node (lf 53328528777241) (lf 14564270233) (lf 119859653066816) (lf 53328528777241)) (node (lf 4094042157) (lf 132506990739664) (lf 4094042157) (lf 4094042157))) (node (node (lf 1204243) (lf 106115557187765) (lf 3490139) (lf 1204243)) (node (lf 102815008776339) (lf 1053962173263995018) (lf 102265185058846) (lf 102815008776339)) (node (lf 106113677861009) (lf 53332555702301) (lf 131956025983066) (lf 106113677861009)) (node (lf 12953460909) (lf 16376496348) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 1006706695) (lf 1482805) (lf 3522841) (lf 1006706695)) (node (lf 30238650343447) (lf 869298094524989600) (lf 3187075) (lf 30238650343447)) (node (lf 8117288054694580748428) (lf 16174948497) (lf 15704342563) (lf 8117288054694580748428)) (node (lf 56628540153895) (lf 1908841) (lf 933990) (lf 56628540153895))) (node (node (lf 110512261243017) (lf 1515577) (lf 3162419) (lf 110512261243017)) (node (lf 101715094462613) (lf 1630279) (lf 9664610320) (lf 101715094462613)) (node (lf 18144022470681) (lf 16443449557) (lf 105565599039546) (lf 18144022470681)) (node (lf 15637881001) (lf 15906726093) (lf 15637881001) (lf 15637881001))) (node (node (lf 95118293049483) (lf 103916399648939) (lf 3440961) (lf 95118293049483)) (node (lf 50029859659787) (lf 15638143177) (lf 105563585773596) (lf 50029859659787)) (node (lf 35736342700049) (lf 1558295504352788506) (lf 131954281152576) (lf 35736342700049)) (node (lf 12685025453) (lf 64329148424243) (lf 12685025453) (lf 12685025453))) (node (node (lf 3422773267) (lf 12685107381) (lf 3408225) (lf 3422773267)) (node (lf 120409073868939) (lf 14027432139) (lf 10603986974) (lf 120409073868939)) (node (lf 319523) (lf 121510733389981) (lf 1876064) (lf 319523)) (node (lf 12953460881) (lf 134156258083004) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 10134560903) (lf 12685058227) (lf 3408159) (lf 10134560903)) (node (lf 10268893331) (lf 106115221553312) (lf 83572547584016) (lf 10268893331)) (node (lf 1302559) (lf 14698586323) (lf 1335410) (lf 1302559)) (node (lf 92370185240710) (lf 1925227) (lf 15704457322) (lf 92370185240710))) (node (node (lf 1812062219) (lf 66524279136297) (lf 3424567) (lf 1812062219)) (node (lf 7969714099905612644488) (lf 1630343) (lf 10200989720) (lf 7969714099905612644488)) (node (lf 18144022437905) (lf 1728711) (lf 12483076154) (lf 18144022437905)) (node (lf 10994736873683535806474) (lf 8855504637150434525356) (lf 10994736873683535806474) (lf 10994736873683535806474))) (node (node (lf 112711552966797) (lf 103366643761306) (lf 3178821) (lf 112711552966797)) (node (lf 87421711769747) (lf 58829979607051) (lf 10469818396) (lf 87421711769747)) (node (lf 88521357631641) (lf 120960977617050) (lf 15704342595) (lf 88521357631641)) (node (lf 11812552870) (lf 66528306159701) (lf 11812552870) (lf 11812552870))) (node (node (lf 14161240211) (lf 12953559221) (lf 3539297) (lf 14161240211)) (node (lf 8043618171440365453450) (lf 15906611405) (lf 128653464518686) (lf 8043618171440365453450)) (node (lf 1400995) (lf 995415378645057692) (lf 933984) (lf 1400995)) (node (lf 132504104607917) (lf 3293443) (lf 132504104607917) (lf 132504104607917))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 3547567) (lf 1204359)) (node (lf 10182981059645553156114) (lf 7084401006900703232156) (lf 3539315) (lf 10182981059645553156114)) (node (lf 85837127663781805736280076) (lf 1654982) (lf 12482723875) (lf 85837127663781805736280076)) (node (lf 1482921) (lf 860261) (lf 15705350250) (lf 1482921))) (node (node (lf 13356032135) (lf 16443187381) (lf 3195173) (lf 13356032135)) (node (lf 10671546503) (lf 11953940565911115726914) (lf 105562780467216) (lf 10671546503)) (node (lf 87971601793174) (lf 7852433491) (lf 14630469686) (lf 87971601793174)) (node (lf 12416524455) (lf 129758144512170) (lf 12416524455) (lf 12416524455))) (node (node (lf 13624254603) (lf 101716906541208) (lf 3440955) (lf 13624254603)) (node (lf 1269787) (lf 14027399367) (lf 128653061865496) (lf 1269787)) (node (lf 53330676293663) (lf 66526963769417) (lf 12483182650) (lf 53330676293663)) (node (lf 15771984011) (lf 7584161841) (lf 15771984011) (lf 15771984011))) (node (node (lf 792721505079361672) (lf 35738222026781) (lf 3162443) (lf 792721505079361672)) (node (lf 120407060603027) (lf 15772377291) (lf 10603487262) (lf 120407060603027)) (node (lf 106113677910161) (lf 53332555817037) (lf 15369715802) (lf 106113677910161)) (node (lf 62126769446957) (lf 1693419988130136120) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 92487031319405306755432466) (lf 3293461) (lf 1335443)) (node (lf 117108525703317) (lf 1441187618644951072) (lf 3449251) (lf 117108525703317)) (node (lf 121508719730843) (lf 14027432081) (lf 1335392) (lf 121508719730843)) (node (lf 1876149) (lf 1941733) (lf 1876088) (lf 1876149))) (node (node (lf 110511187370119) (lf 1396146674501828630) (lf 3326245) (lf 110511187370119)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 9664512016) (lf 84628054252200188107210772)) (node (lf 10738720918) (lf 16443416787) (lf 15704342582) (lf 10738720918)) (node (lf 11879653513) (lf 16175177963) (lf 11879653513) (lf 11879653513))) (node (node (lf 15944059559947) (lf 1414163272303001626) (lf 3350935) (lf 15944059559947)) (node (lf 50031738724379) (lf 14564335817) (lf 10940022812) (lf 50031738724379)) (node (lf 35736342732817) (lf 1558296054712647754) (lf 12885688384) (lf 35736342732817)) (node (lf 11879686315) (lf 132506990739632) (lf 11879686315) (lf 11879686315))) (node (node (lf 1812111379) (lf 106115557187741) (lf 3539291) (lf 1812111379)) (node (lf 102815008776331) (lf 5436448843) (lf 105563719991326) (lf 102815008776331)) (node (lf 725166411895472272) (lf 14832853205) (lf 14630666330) (lf 725166411895472272)) (node (lf 16174686381) (lf 16376496316) (lf 16174686381) (lf 16174686381)))) (node (node (node (lf 2617319431) (lf 7852171315) (lf 3391773) (lf 2617319431)) (node (lf 30238650327059) (lf 106115490054320) (lf 3219847) (lf 30238650327059)) (node (lf 8117414157133615939732) (lf 1080978823225868432) (lf 15704809578) (lf 8117414157133615939732)) (node (lf 56628540137479) (lf 66527500509225) (lf 983142) (lf 56628540137479))) (node (node (lf 900812294115631238) (lf 66524279136309) (lf 3309875) (lf 900812294115631238)) (node (lf 119307280507029) (lf 1646791) (lf 85772107743256) (lf 119307280507029)) (node (lf 18144022470673) (lf 16443482325) (lf 12482797626) (lf 18144022470673)) (node (lf 15637749897) (lf 15906726061) (lf 15637749897) (lf 15637749897))) (node (node (lf 112710479093899) (lf 103916399583387) (lf 3506497) (lf 112710479093899)) (node (lf 50031738740763) (lf 14564270217) (lf 119857237147676) (lf 50031738740763)) (node (lf 53328528744465) (lf 121510733439131) (lf 12885835840) (lf 53328528744465)) (node (lf 11879686285) (lf 1666395641519816754) (lf 11879686285) (lf 11879686285))) (node (node (lf 10403111059) (lf 12685107373) (lf 3440993) (lf 10403111059)) (node (lf 8043492070650799079562) (lf 13758980237) (lf 10604027934) (lf 8043492070650799079562)) (node (lf 352291) (lf 14832853149) (lf 835680) (lf 352291)) (node (lf 16174817457) (lf 3162371) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 3440927) (lf 11208302727)) (node (lf 87421443301511) (lf 869298094524989600) (lf 85771570872336) (lf 87421443301511)) (node (lf 17044242358287) (lf 14295916691) (lf 1335416) (lf 17044242358287)) (node (lf 3288670247) (lf 7181459531) (lf 16107061360) (lf 3288670247))) (node (node (lf 2885804043) (lf 66524279136281) (lf 3506487) (lf 2885804043)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 102264782405656) (lf 7969822190145161576596)) (node (lf 35736342749209) (lf 1630359) (lf 15369453626) (lf 35736342749209)) (node (lf 12550774955) (lf 925803) (lf 12550774955) (lf 12550774955))) (node (node (lf 918828891648401546) (lf 102816283967642) (lf 3260741) (lf 918828891648401546)) (node (lf 87421711769739) (lf 12175328511995280900106) (lf 128653330300956) (lf 87421711769739)) (node (lf 88521357631633) (lf 120960977551514) (lf 16107044931) (lf 88521357631633)) (node (lf 1441962) (lf 13724918087123332661300) (lf 1441962) (lf 1441962))) (node (node (lf 14161436819) (lf 106115557073053) (lf 3309929) (lf 14161436819)) (node (lf 8043618172539877081226) (lf 14027415751) (lf 131951999451166) (lf 8043618172539877081226)) (node (lf 1466531) (lf 1585320401323098144) (lf 983136) (lf 1466531)) (node (lf 106114751733905) (lf 3326211) (lf 106114751733905) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def p2421855 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a2d1c2cf0565 0x106a2d2c307058e 0xd24262441b8936 0x15ec1a484c88b4f) (w 0x35c09045a98b42 0x16b603b825a8b57 0x15da22cc40708b1 0x115a2d3c5970b4e)) (q (w 0x16be210828f080a 0x11542d8c48f0919 0x16d606b853a8b67 0x11da2dbc34d0565) (w 0xf9c1c1848d091e 0x110e24d8442891b 0xc2c25745b988e6 0xb9c1ad45bb8b26))) (q (q (w 0xc3c18982b28b7b 0xc4e2038422861f 0x1382211c1c503c5 0x13822dfc56d06d2) (w 0x27c09745c184ce 0xefc1e185928b87 0x171606b8122877f 0x50e0a381430955)) (q (w 0x8b221ac4950869 0xb2c1cd45c78476 0x50404a81248b93 0x173622184508b97) (w 0xe922e7c3af0799 0x90c0c845d1875e 0x1756050812e8ba7 0x115c23cc47b08f1)))) (q (q (q (w 0x100e201843c8baf 0x11cc21ec49b08d1 0x1766202844888d3 0x11b2222c4990889) (w 0x142400845d98bb2 0x143e28780108a13 0xd7a2e9c2450ba5 0x16da2edc37305c2)) (q (w 0x175c14645b78696 0x3ec00580f88baf 0x3ee24d843881f3 0xfb221cc23108a2) (w 0x107a24dc38f0722 0x141400845dd8806 0x177e0f6829a8a0b 0xdcc15945e18502))) (q (q (w 0x1016202842086e7 0x14a42a7823b0afd 0x178e22e82a68843 0x17960be817f04b1) (w 0x179e1c7839107dd 0x10ba2e9c5e50ba6 0xa5a200c1830802 0x111421d442f83ee)) (q (w 0x11ae24c846a8877 0x179614081fd0535 0x13722f4c2e906b5 0x151a2f5c54104ce) (w 0xe6a2f6c4e304ce 0x17be1e883cf05a2 0x17c61e183c10b31 0x17ce16782d507a5))))) (q (q (q (q (w 0x17d615582af062d 0x4aa241c48f0905 0xd022fbc0a102ba 0xaf418345f9863a) (w 0xb660da82d88bf7 0x17522fec3090609 0x12541fb45ff82ca 0x60c00184250c03)) (q (w 0xf761ee83e68c07 0xda302c34907cd 0xfdc001460785ae 0x73c0e443f787f2) (w 0x78a1fcc1e303c2 0xfe4304c17b02fa 0x182e18882b287f3 0xe92203c4070895))) (q (q (w 0x8fc302444b85ce 0x6041c583848c0b 0x12402583ac870b 0x183e17383068c1b) (w 0xe9a308c23b051d 0x6e40f14613875e 0x7140ef46158326 0x186621d822c8c2f)) (q (w 0x13ba30dc3af07d9 0x82c1ec461d8476 0xdce1b783728c3f 0x18862db809d0681) (w 0xd72311c22107e1 0xadc1b9462581e6 0xfb2313c30706b6 0x77a314c3f30456)))) (q (q (q (w 0x77a315c1d303b2 0xfcc316c1d103aa 0x6940ef462f8c56 0x694011819c8c63) (w 0x78a319c1df03c6 0x93a31ac3f90092 0x7fc03346378416 0x18ee18883048c73)) (q (w 0xfca31ec3cb0779 0x1254233463f866e 0x125613883f088cf 0xc02320c3330565) (w 0x6c41cd4301856e 0x78a321c3cd07a2 0x12ec0084645838e 0xa74111829a8977))) (q (q (w 0xc300845c8c8f 0x9fc089445d854e 0x6b4123405580aa 0xfb2300c29b0532) (w 0x175c1bf4335866a 0x192618583828baf 0x49611785dd0249 0xa62325c201079d)) (q (w 0x8ac12c464d82d2 0x32c090464f8442 0x18c631881e28ca3 0x194e1a8846906fd) (w 0x4ba32ac3b50749 0x58c093465782c6 0x4842ee822e824f 0x118e23182a682c7)))))) (q (q (q (q (q (w 0x11022eec2830c99 0x11a41c0444188b6 0x196e06b83528cb3 0x11b2230c461054d) (w 0x16cc145446d88f6 0x197e16d83a48cbb 0xf8a330c261052d 0x5fc10943e38722)) (q (w 0x7260be81c88427 0x17220cec17b0339 0xe3c1de45c9871a 0xe6e1c6839a877b) (w 0xe620dec1770379 0xa8416f4387870e 0xe261c483de85bf 0x662107c179041d))) (q (q (w 0xe3c31e417582ea 0xe6613885d28333 0xa1efc6090c65 0xffc00143fd87fa) (w 0xe1fd800287ff 0x60a1fdc4250305 0x10a40c14425884e 0x10a62158182884f)) (q (w 0xa9a0c1c42d0305 0x119416242a788be 0x105e24c8416858b 0x104a162c48f0589) (w 0x11ec20c441388f6 0x105622d84148833 0xa212c4970849 0x122c21340038916)))) (q (q (q (w 0x10a62408428884f 0x103a153c481054d 0x11c41fe440f88e2 0x10ae238846087fb) (w 0x421ffc44f07fd 0x604008417b82f6 0x5f60be80108303 0x420bfc17f0021)) (q (w 0x144c008442d89d2 0x116e28e8010889f 0x4222fc51b0021 0x147c0084461899e) (w 0x11c628b801088cb 0x642008c4a30021 0x340c840098012 0x3e0078190801b))) (q (q (w 0x6620c8c1ab0b91 0x9c0bd419985f6 0x34004817e88f7 0x122e133828a8903) (w 0x190a21bc3fd086d 0x9fc14d448f8772 0xa3c2d983e8892f 0x128e00380fc8933)) (q (w 0xfc2267c2350cc1 0xb9c1af44e984f2 0x145e11583f28a27 0xfb41f9822b07c5) (w 0xde41bd82b28457 0xcd6199833486f3 0xa6a1bdc2830535 0xb1c1e643ed8406))))) (q (q (q (q (w 0xb441e7451b8596 0xa0c14f451d87a2 0x80e0b58203053f 0x197a28fc27b0019) (w 0x9c412e45b3875e 0x97410e82128b93 0xb542e745d384be 0x3a412e42cf859e)) (q (w 0xdd41b882b285ab 0x109c21981bc86e3 0xec61d883a4837b 0x109e19982f90b45) (w 0xfc2172c2e50ca9 0x10c40ba443384ea 0x97403d821282eb 0x9941fd443184b2))) (q (q (w 0x173e04a81208b47 0x4b217cc2f90565 0xedc1f7460982be 0xcdc19785bc8c67) (w 0x18f61b8835e865f 0xcbe19783730c35 0xf1e1f483c7051d 0x112a1d8c2e30761)) (q (w 0x7ac200444b875e 0x9c412c41e783ce 0x19560b5829883d7 0xc02305c30d0c15) (w 0xcd415943018622 0x4b2167c3af059e 0x8aa19ac3070096 0xaca32fc2af0772)))) (q (q (q (w 0x176412842fb85f6 0x49604a81248bb3 0xd4217bc2f700bd 0x71c1d54351819e) (w 0x37c06e85048cc3 0x97410e825e8cc7 0x14bc1e1852c8ccb 0x3c00685048ccf)) (q (w 0x19ae00486698a56 0x972336c1450a51 0xf04296466f838a 0xf2c0ef46718a62) (w 0x19d60f781de8ce7 0x78a33bc09b0261 0xec233cc631033a 0x14b41e08531070a))) (q (q (w 0xf0416785308cf7 0x19ee295867b0a5a 0xd6a33ec02703c5 0x199a1adc35f00fa) (w 0x7e40f0467b8cf6 0xbd617a82ec8cff 0x1a0607780ed0a09 0x1a0e14d810d00cd)) (q (w 0x198a335c52b0cd5 0x13ac25e86090b86 0x54c0a3815909a2 0x198c30446858266) (w 0x1a26122829c8d0f 0x9ec334468b83fe 0x7ec334468d84fe 0x1a3414c829b0486))))))) (q (q (q (q (q (q (w 0x50425e46698d16 0x4cc34384eb0cd2 0x13aa334c6850a46 0x53409d84bd0bfe) (w 0x1a14291866909a2 0x1a1e12182988cd3 0x7ec24b468d84f6 0x13443468009092f)) (q (w 0x1a2c2e184eb0276 0x1a1429181330a56 0x7d4341468f8cd2 0x1344304812f003a) (w 0x12f40a0814d09d6 0x1a1429186690d1e 0x67225ec5290266 0x59c14e46698356))) (q (q (w 0x97403d82588d07 0x1a3e0a884cc8d0b 0x84a1aec37306b9 0x7bc2f742218442) (w 0x10e41474691830a 0x1a4e053850e8873 0xbe234ac07902fd 0xd7e1b0835f065a)) (q (w 0xbd418242c7858e 0x70c2e942f5860e 0x5f40bd81e28ba7 0x1a660fb81728d2f) (w 0x1a6e0f081a70339 0x93a21cc2390871 0x29409546198c32 0x1a7e05284ba8d3b)))) (q (q (q (w 0xb1e18382c70605 0xfc41f782fd06f9 0x1a86105822c86fb 0x167a311c21d0c45) (w 0xae431d430b8616 0x13c02886028573 0x13bc0a284a6809f 0xecc1d340518a9e)) (q (w 0x12d40fa85568767 0x34004845a8c07 0x7b400446a38b1a 0x5ec0ee46a583e2) (w 0x3400486a782fa 0xcb419146a9801e 0x34216432d86ae 0x13e400784f90012))) (q (q (w 0x1aae03f836086af 0xf8a356c22304b1 0xbc05e463f8c7e 0xeee1dd86908d5f) (w 0x1a460e083b7074d 0x6fe0df862d04b9 0x134a10dc21b0d59 0xf3a356c53b06d2)) (q (w 0x37434e46b1875e 0x1ace05381308d3b 0xfbc0e282fd0779 0x86e113821b07e2) (w 0x78210fc21f04b1 0x7141d643bd834e 0x9b410d82988d6b 0x9b60cd81e08437))))) (q (q (q (q (w 0xd5a35bc02303c1 0xbe235cc1f303de 0x7041d942f9866e 0xece0d683bc866f) (w 0x186a1dec271052d 0xfca28bc3af0a2e 0x13f217cc3ef05f2 0xebc1f746bb8786)) (q (w 0xbac0e383ac8d7b 0x1b0617383028d7f 0x1b0e13f827b06ad 0x1b1610081fd06ad) (w 0x6c60d881ab03c1 0x1692363c0a50d2d 0x173a364c2a905da 0xb3401b45cf826a))) (q (q (w 0x12840ad84f48d97 0xf8415941438286 0x6660ec81988d9b 0xbda196c07d0659) (w 0x50c02842f7808e 0x50e0b4868c80a3 0x672345c16d0d15 0x3c240468d804e)) (q (w 0x1b3e04f86568903 0x19d21ddc18d0775 0x1434d46758382 0x86e0c5821a8d37) (w 0x18a2e9c00b0ba5 0xa62001c0030812 0x8c097406384fa 0x128e00284a28813)))) (q (q (q (w 0x722368c2e7058d 0x1b4e1d1804d03a6 0xf3a36ac19303c1 0x135236bc38d071e) (w 0x1240ef46d9829a 0x1b7606f812c8db7 0x1a5a36fc2e707f1 0x1a9400686e1801e)) (q (w 0x1192352c1ed03e2 0x163c004800d001e 0x7840c883048b1f 0x10a6214844c8323) (w 0x1a1412e804b01ed 0x3cc355825a889b 0x11361ac844c8d57 0x8ba371c3c109f5))) (q (q (w 0x29c34f46e58416 0x3400484708d3f 0x5f2373c587001e 0x135a374c00f0012) (w 0x48c2e286eb8196 0x1bbe0fb86d68ddb 0x1baa378c1c903bd 0xf0c2a046eb81ae)) (q (w 0x64c0dc81dc8de7 0x3c004850e8deb 0x53424e46f7801a 0x1437846f982a2) (w 0x33c06b84cc8de3 0x1bf606684d28df7 0x4f609e81410955 0x1bda37fc00d0021)))))) (q (q (q (q (q (w 0x2422745758aea 0x1bde2c1800d001e 0xa6a351c00f0d45 0x6b42ba470182ce) (w 0x274051817c835b 0x1c161b185168e07 0xa6a383c1f50535 0x17641a9470983f6)) (q (w 0x1c2e0dc82528bb3 0xfda386c2e706b5 0x31c09840d381a6 0x171a388c0910e1f) (w 0x2641fb47138326 0x1c5e0eb81128e2b 0x181a38cc68d0609 0x8a405f80bb003e))) (q (q (w 0x14741b942298446 0x1c761b483508e37 0x1c2a193c3270711 0xf6c30d4389818e) (w 0x17cc17e82b28c37 0x34406942fd87a2 0x34e04b871481a3 0xc9e1eb832707b1)) (q (w 0xf421ebc3770a25 0xccc17e43d9875e 0xcce21e865a85fb 0xeae0e781d90755) (w 0x144e113822307dd 0xefc2f8c5f10b21 0x10de21b820e8be7 0x1b5216ac1c305a9)))) (q (q (q (w 0x1d421b46d583ca 0x7a4147407582f2 0x9ae214826a82f3 0x1a8a214c00d0dd1) (w 0xdac23144378b1a 0x1c07b436b86da 0xc403340f7800a 0x2400786fe8063)) (q (w 0x1400380fe86db 0x1ba602980688d47 0x1bfe0a9815b093d 0xf641d782d105f1) (w 0x3c23042d18d62 0x49a230c00d0012 0x3c22f412781be 0xff2385c00d0012))) (q (q (w 0x135206cc0d901b6 0x73c21443fd8276 0x1c561cc83bc839f 0x1c7e09d8145093d) (w 0x1282343c27d0d0d 0x117a347c71f0d1e 0x1362227c44f0782 0x5042604137826e)) (q (w 0x56425c4721828e 0x4ec25b4723828e 0x53426647258282 0x1c2a392c7250972) (w 0xd242a4470b8b16 0x1ca608583f28e4f 0xdb2395c1fb0e01 0x55c24f472d895a))))) (q (q (q (q (w 0x1caa37cc6f9096e 0x1c9c25f472b8502 0x5140ab84b88e4f 0x12840a0849c8973) (w 0x53427044a18972 0x7ec14a44b98992 0xa0c32a472f82d6 0x9fc14987168cab)) (q (w 0x1c5e13f872e8527 0x147a0b5c16b092d 0xa04319449784fe 0xede14083b70c7e) (w 0x14e20bdc5e902f5 0x50c1b6451f8d5a 0xdb60a2871f095a 0x12b626980cd0a71))) (q (q (w 0x135e32885ab09ad 0x11822f4c17d0759 0xb4c01c446189b6 0x1a7a01cc06700d6) (w 0x62c1db406b8142 0xb4e0af86dc8317 0x8a203cc0790b59 0x1b5c2f74229830e)) (q (w 0x1136226825c876f 0x127a17ec6d705f9 0x10a224fc4a906d2 0x197c36641d383a6) (w 0x63c1b984a987e2 0x16b6169850e89b7 0x17be26e80cf0ad1 0x166e2cd83c30b29)))) (q (q (q (w 0x1a3c255813709e9 0x177e13f85de826f 0x137a319c6f30a85 0x15aa31fc4dd0786) (w 0x1362328c5690786 0xf042a04135826a 0xf042bb45418a8a 0x7c414e465f8af6)) (q (w 0x1a7e14087088d1f 0x1ab62d083c10b2d 0x1b36390872309dd 0xaca379c157094d) (w 0x13022edc2b70bb6 0xff427746f38de6 0x1c261e0855087fb 0x11dc22c85b1078d))) (q (q (w 0xf1424c43c788fa 0xf161e383830792 0xf1e0bf817d04bd 0xff40a981470999) (w 0x15440a384fa87fb 0x2fc30380ba88ef 0x14240a3842c8933 0x15441e185528c0f)) (q (w 0x5e612081788aa3 0xbac18186730751 0x123c1594241838e 0x1c6a157c2af061a) (w 0x302186c6d707d6 0x77a164c2c9059a 0x1aec27d43a983ca 0x56c0ac849c891f)))))))) (q (q (q (q (q (q (q (w 0x13540a884a6893b 0x1dc09744a78dfe 0x1aee1e1859c8ce7 0xe361c6838f0799) (w 0x4ba1e6c3210c49 0x61434646ff814e 0x117a346c3f90392 0x19e238dc0ed01de)) (q (w 0x162c159471f8386 0x1cbe32382468b17 0x1284261813d09e9 0xdb61b68574827b) (w 0x12862bc81470aa5 0x13f2398c15b0961 0x56426344a18942 0x1cc42bc47338aa6))) (q (q (w 0x130c0aa84aa8e63 0x196432d4155893a 0x914347449d828e 0x1a3e39985788cb3) (w 0x1cce06782670bb1 0x153c26c813909e9 0x27405e413987fa 0xebc28e43fd8112)) (q (w 0x554379854e8a3b 0x4cc383813c8de7 0x1cde17c86428e6b 0x1a9a2e0c5c10aa9) (w 0x5f2353c0e901ca 0xea414747398386 0x13840a9857a8753 0x179c1d787368e77)))) (q (q (q (w 0x4842d586fc8e6f 0xca4037845c8b57 0x4ac06e845a80df 0x12d409386cf0257) (w 0x132c0a984e302b6 0x4cc0a3850102b2 0x27c169845a824f 0x138c25a81270136)) (q (w 0x54c0ad85010996 0x1b72093c14702b2 0x26c22d43298266 0xf042ca445d813e) (w 0xfb61f686cf8b3e 0x9ec0868639086d 0x741f6810d84fe 0x155c099845b025a))) (q (q (w 0x132c0ab84b5024e 0x4b2194c32908ba 0xca6099832900ee 0x7ec0ff8687086d) (w 0x1174096804903be 0x5340a884cb096a 0x155c099832909c6 0x2e414e4329824e)) (q (w 0x12d42ab860300ce 0x1c5c0ff843687db 0x2cc05a808d00ce 0x132c02983ec8167) (w 0x90c21b4053896a 0x7ec0ff80c507db 0x1a4033811b084e 0x195231cc58d0166))))) (q (q (q (q (w 0x1640ff84370486 0x9141f6468789c6 0x164343829507db 0x116c00e810d0c72) (w 0x132c2ab807700a6 0x138a00ec4e3096a 0x138c02c83ed0caa 0x10dc0ff803080a7)) (q (w 0x2cc089827f04f6 0x12d400e84e300a6 0x5040a2813b0996 0x155c09983290a02) (w 0xfb432a401d824e 0x4ec25a84e302d6 0xc60938557028a 0xc4029c12f0a01))) (q (q (w 0x14a018c01d0266 0x7401884cb0282 0xd4a00ec57d0266 0x294284403188d2) (w 0x243704053814e 0x43633a80b3801a 0x1862093c20b0a89 0xf0c2bc427b8416)) (q (w 0x122c26c43298aee 0x14e21f6c54f0a76 0xbe2234c4d70b56 0x7141d444b5875e) (w 0x16ae06685ce89af 0x77a2e7c31507a1 0xb9c1b0461983ee 0x18e61b4835286c3)))) (q (q (q (w 0x6960ef81a50845 0x18f232ac1c50c25 0x149c26882e70602 0x1a1e29580d70196) (w 0x190a370c3850ba1 0xbfc15b86790746 0x24418c8341057a 0x11b409083550cf6)) (q (w 0xb6c2958449080a 0x18ea33dc2e70a4e 0x98439b86fd856e 0x184a38bc1b904a2) (w 0x19b42524737870a 0x1cdc38b867b097a 0x4c405386c6894b 0xbac25284bd89d6))) (q (q (w 0x198c08486fe8cdb 0x14a41b484d107e6 0x1124236835306c6 0x149c1d1871709d6) (w 0xb9c3368737094a 0x12f2252c6e105b6 0x90425280c70d0e 0x174c2824241870a)) (q (w 0x1a0409880a7014a 0x4341bc8516894b 0xf0429881f30572 0xbd40e280fd0a5a) (w 0x1acc00380050a56 0x9401181e30d6e 0x43407886de821b 0x140118025060e)))))) (q (q (q (q (q (w 0xc5c181410d8d66 0xed41d183af0b4a 0x42c0af810907e6 0x1acc003800501fa) (w 0x108c0f1810d025e 0xc5e15e860e82bf 0xc41c0415f82be 0x4cc063852906d2)) (q (w 0xc1c293830905b6 0x1acc07084d10c1e 0x4bc0af8027060a 0xae425a4031821a) (w 0x3f408483c10a62 0x14b4182860f0062 0x14295815f004e 0x43409786b3000e))) (q (q (w 0x1bc40cc86288063 0xfe40cd862f0cd6 0xc1417a8359000a 0x141fc8027060e) (w 0xbd207ec0310d66 0x3f4078810d857a 0xc600286b30062 0x1a34024833f0261)) (q (w 0x3f601884a50cf2 0x7241fc81850339 0x3f4183804d02bf 0xc433c8031094a) (w 0x1484120867081fb 0xc601880fd094a 0x18e207ec0a50261 0x7cc1364185819e)))) (q (q (q (w 0x8ae1d7822a8333 0x14d2120c1470af5 0x153a136c5490476 0xa5c21043a38e42) (w 0x92c14543b5846a 0x67e0cf81a3045a 0x68e188832f0c15 0x166c1e086130b3d)) (q (w 0x692125c595070a 0xb5c32041a5838a 0xbf216bc0bb017e 0x7bc24042fd884e) (w 0x15dc0a084c4865f 0x4fc1d1442789f6 0x4fe36684c309ea 0x15d21d1c1c5074d))) (q (q (w 0xf042bd448184fa 0x12f6339812c894b 0x4b2102c3cb0409 0x14160b381f50db6) (w 0x1724311810b0899 0x4ba0f5c27103d6 0xf841fa444d82ce 0x9de13b843687c3)) (q (w 0xc76155831d06b9 0xa520e9c38f03a5 0xd760b681ff048a 0xc7217ec6d705f9) (w 0xe34321431d8562 0xbe62f382f8871b 0x220bbc1770379 0x13aa0dec2450486))))) (q (q (q (q (w 0xbec18143f58c3a 0x4d426142fb8b4a 0x11408d41358e4a 0x177a07cc0ff01f2) (w 0x12b4091452b82d2 0xfd428144ad8dda 0x9b6136852087eb 0x45a1fec5b707f9)) (q (w 0x7cc19740f981f2 0x4f40a18136865f 0xe940e983ac8b4b 0xcd4053850883a7) (w 0x19e219ac12f097a 0x9428485c98092 0x4bc09684bd066a 0xcd63848554804b))) (q (q (w 0x11ee21180ed08f5 0x12aa2f3c13300c5 0x129c26c854f029e 0x129e39284f4829f) (w 0xbd230ec3c10b05 0x18442ce4623800a 0xfba308c5530a5e 0x89405e43e387c6)) (q (w 0x1bec26942258186 0x3363758539019a 0x111437284cf0c6d 0x133e20f8403083a) (w 0x1302269c2830c01 0x12de25b84c302a6 0x188a300c14b09b1 0x188e0f18679004e)))) (q (q (q (w 0x94a314c2c100dd 0x35c1aa45b98b72 0x18e608487288c5f 0x1982120c24109fd) (w 0x1438f42eb85d6 0x7c0d4819c8c83 0x29c05284648353 0x4a606f812888cb)) (q (w 0x29c03581570021 0x584251406b814a 0x190e053812f0262 0x4aa330c1610d39) (w 0xe1435f412b88ba 0x10c40f5821a8cc7 0x4aa336c1c50d6a 0x4ae0ae85c30dba))) (q (q (w 0x19ce0f0867f0d31 0x7940fb828d0aad 0x33c368856e8cf7 0x193a33fc58d018e) (w 0x9d413b464f838a 0x7060e0859a84ef 0xc2421b87050701 0x166c35883d90356)) (q (w 0x11e40f081df0382 0x110c228867b0afa 0x166a0d5c2510892 0x12d42cd41c187b2) (w 0x9840e0858d0622 0x182c1bc83e08383 0x10dc2c683cb0622 0x166a128c1f303de))))))) (q (q (q (q (q (q (w 0x146c18243d98a2e 0x10dc2c683d906f2 0x166a1ecc1f303de 0x17b412883d9075e) (w 0x9840e081f70aae 0xf420d5c2490356 0x6ac36741c185f2 0x180c0fb830a85f3)) (q (w 0x69421b430b8aae 0x7140d5854687a3 0xbd20d5c1df0372 0xeb2026c307009a) (w 0x17b414643e1870a 0x116423983810616 0x6141b4846f087a 0xf8416d82e70ade))) (q (q (w 0x40412481e5003a 0x6e4125428d8b36 0xf62125c01d05f2 0x10dc1d7828504a2) (w 0x1af2128c1f303de 0x7bc21b82770c9e 0x9de2cd86cf03e6 0x151c12580c701f9)) (q (w 0xa34271428584ee 0x166c22e812b038e 0x151c12580c70262 0x1acc22d412b84ee) (w 0x155c21c81930c8a 0x19fc29984e302c2 0x4b4048812b0996 0x31c2cd82850262)))) (q (q (q (w 0x79413b85470496 0x29422d412b803a 0x4ac0ef81c70d6e 0x7406382f8838f) (w 0x77c0e285470372 0x9dc0e3813084ef 0x6441e9412b8256 0x4ae095859a8323)) (q (w 0x71e0f0802705e9 0x6e42b780d705f1 0x742c681df0da2 0x151c2cd812b0a02) (w 0x6aa13bc59b0c2e 0x166c13b80c7003a 0x6ae2ca83c10b3e 0xebc1f7864f0bd9))) (q (q (w 0x10dc0fb855704a2 0x9840d581ef03e6 0x6ac00e867b04ef 0x30400f845a850b) (w 0x9cc04682d50d0a 0x41404180be803f 0x71400f84228107 0x5c41b18082803f)) (q (w 0x94428b827709c6 0x48404880ad0996 0x1144229841b082e 0x10dc0fb801d050a) (w 0x4ac28081ef03e6 0x8d41a181ab03f2 0x2fc114821e8107 0x714211801f02e2))))) (q (q (q (q (w 0x92c2a3401f8256 0x7bc0f98437003e 0x484048834303f2 0x20c14784510836) (w 0x6ac0f281f70aae 0x7e0958501003a 0x7c26580950a65 0xa3c228841b0242)) (q (w 0x7940fb85570106 0x4ac280801d0356 0x88c11386bc803f 0x7bc0f98437003e) (w 0xd8c2eb401f8356 0x10dc00f851704ee 0x7dc0f981ef0aae 0x1b3c0d581e5003a))) (q (q (w 0x15bc17383aa803b 0x754337854701ae 0x31c0d5812b0a02 0x8741e8401f803a) (w 0x31c0e2866f04be 0x15ba00fc01f003a 0x32c06b84e307ae 0x4ac280801f0a8e)) (q (w 0x15f42cd801d018e 0x13241e084c4803b 0x12ec35b81f9003f 0x1b74096812f00ee) (w 0xd941b385e280ef 0xa2403b84b68107 0x4cc0aa84c30e46 0x1241ef812e815b)))) (q (q (q (w 0x12f437f84bb025a 0x2fe26181330e4a 0xdf42fa847b0609 0x183435a866d06b2) (w 0x1254138866f0216 0x192424f837e8217 0x1ee03d82208257 0x3041648021006d)) (q (w 0xee40e040378682 0x133c09041558552 0xe6c165863a82e3 0x165c0e286ba8357) (w 0xf2c1e085a08383 0x77c1c286bb0746 0xaf418285970382 0xe9c0ec82048383))) (q (q (w 0x18c4321838500ca 0x3fc0ef8465025e 0xc1400380050c1e 0x1aec2cb41d5857a) (w 0x119431c812e83b3 0x75425180ff0da6 0x1c00281d90c1e 0x3fe0e082bd060e)) (q (w 0x97431682750b1d 0x3fe318867901fe 0x94a0e0c0ad0981 0x17042a241d58876) (w 0x162c30e82b283df 0x8762f981d305c6 0x108c086c0050219 0x81210fc6b301e2)))))) (q (q (q (q (q (w 0xe8c182862b00ca 0x9c0cd810d0c2e 0x1acc0788385043e 0x432032c0a7025e) (w 0x42a078c6b301e2 0x7dc12c838500f6 0x3c40e286170522 0x29c097806502ce)) (q (w 0x3b434b40658d66 0xf1c03dc0ef00ca 0x174c03d80fd00ca 0x37c098406580f6) (w 0x29e0c784a880f7 0x143a056c1590159 0x1bfc2d640ed8dfe 0x3c6196834081df))) (q (q (w 0x7d432385e10165 0xb6c0c240fd8d16 0x43621083ec8217 0x66e11d865d07c9) (w 0x122416f839f064d 0x214205840f08ce 0x1cc18d823b0472 0x122c178803b0432)) (q (w 0x41c082835106a6 0x1064236848308a2 0x93c22484470886 0xee10580cf04ce) (w 0x142039c1f705a1 0x91400741058b4a 0x32083c2d70486 0x42102c243048a)))) (q (q (q (w 0xd5a10cc50f028a 0x47409a421f8cb2 0x8861418734826b 0x1a7416986ff0a11) (w 0x4bc035850e8447 0x1a4a113c1330c86 0x1a740764229814a 0x1802076c1330dba)) (q (w 0x1b642a7424b82b2 0x1a0a125c1c10496 0x4ba033c0670366 0x54423041b38452) (w 0x6c405942298e5a 0x143c0ad8508849f 0xb405d40118022 0x56e11d828a805b))) (q (q (w 0x872128c12d09f1 0xac4156838b0dde 0x94210ec18f0312 0xb6c0dc85d901ae) (w 0xe2c0c781d3074e 0xe441f782610312 0x14fc24d8363071e 0xf0c2c141898ace)) (q (w 0xddc0c4858703a7 0x874143810f0222 0xe441f7818d031e 0x161a087c49b071e) (w 0xe2c08781d30746 0x9bc14d410f871e 0x626303850e8223 0x15a20a3c1470aa9))))) (q (q (q (q (w 0x4520c6c56d0782 0x864216411582d2 0x13b40a084be831f 0xde414180f883a7) (w 0x5a407480eb021e 0xa0c08940e9869a 0x43c2db805702d2 0x1405480b701d2)) (q (w 0x5a40d7829e80af 0x2de00280a90172 0x2dc326810f092d 0x2de00280a90172) (w 0x2dc06280550409 0x15c00280a902d2 0x7b414a4055821e 0x7c4006405782d2))) (q (q (w 0x2d40b4829500ae 0x140548055011a 0x1a9202ac283021e 0x12408781df0286) (w 0x15600280a900aa 0x15e0fb816906f5 0x16da054c10f0565 0x43c1b940b5821e)) (q (w 0x2e60878626816f 0x3a062c10f0c41 0x43c006400f821e 0x260878008801b) (w 0xdc2074c10f059d 0x43c1bc40f9821e 0x876087835e8433 0x182a128c10f058d)))) (q (q (q (w 0x43c354425d821e 0x9be087842884bf 0xaba139c10f0c79 0x43c2ed4277821e) (w 0x2ce08780b2850b 0xb5a0e7c10f039d 0x43c1874287821e 0x68e08781a28517)) (q (w 0x6f2146c10f05f5 0x43c19741bd821e 0xa7e08786d08523 0x3f2156c10f05a1) (w 0x43c03940fd821e 0xabe08783fc80e7 0x812083c10f020d 0x43c1274205821e))) (q (q (w 0xa741d9825e821f 0x1a6c0e4424f8c8e 0x18a405842b183be 0x13fa159c2f3015e) (w 0x50c10f42c78dc6 0xab210fc1690a56 0xa3c0ad81e504c2 0x186c0cd42c98476)) (q (w 0x14741ca82610432 0x66e1d783cf055a 0xa9615182a50c3d 0xab615182a10c5d) (w 0xab41aa870f09e1 0x2443608559055b 0x1214220846d0dca 0xa8c15082a5090e))))))))) (q (q (q (q (q (q (q (q (w 0x195429b42cb803a 0x1952165c3850596 0xe241d642cf870a 0xab210ec2e7043a) (w 0x1562150c2a30542 0x24418882a1043a 0x1104203846d0dca 0x82c1528487090a)) (q (w 0xe1416582cf0a6e 0x9f412f421d803a 0x6c435842a183ee 0x7dc21782a18542) (w 0x158433a823b0a96 0x157210ec21d046a 0x8762ad821d0786 0x8742af83c10ab5))) (q (q (w 0x16bc091421d8a4a 0x1ac40d883b68547 0xc1c19e80b8854b 0x6940ce40b985ce) (w 0x199405942ad8846 0x6960e281a5037e 0x15ea0a5c14b0915 0xc6401b41bf8b7e)) (q (w 0x9061208554806f 0x16f41b7828d0749 0xe1403e85f305ce 0xb2e1b085f2851b) (w 0x56a15bc2b70189 0xc8416542cf84c2 0x90c385428d851a 0xa340df42cb848a)))) (q (q (q (w 0x12ca0dfc67701ba 0x1cec0a88555089a 0x72168c57b09c2 0xa342a2856d0076) (w 0x17fc2aa853109c2 0xb440df80070e36 0xee33b809b01ba 0x26e2df84b906fd)) (q (w 0x52c27080dd0261 0x13242988239014a 0x7bc31b414b8076 0x110c09880c701ba) (w 0x2942aa814b08a2 0x296298801d0492 0x16a422484790135 0x15ec33c81b904a6))) (q (q (w 0x26e2b684e1019e 0x1c10580a50cc2 0x14c400e803b051a 0x1a7201dc0650a8a) (w 0x8741ff40a58266 0x6fe10e82a68297 0x178a11cc21d0855 0x87423142a7843a)) (q (w 0xb5610e83f685a3 0x34a027c21d009d 0x87406840d3843a 0xb5e10e836a81a3) (w 0x36203ac21d00e9 0x87403740d9843a 0xe10e800280df 0xaca041c21d0105))))) (q (q (q (q (w 0x474066421d843a 0x2e0058054819b 0x172202ac135094d 0x161748251000a) (w 0x604002870d0bd1 0xa9a09ac35b000a 0xf74106818185aa 0x170c22f420d845e)) (q (w 0x13242fb815d01be 0xb5427f806d0126 0x7bc13183fb01a6 0xa2428c85890a8a) (w 0x98c13281768127 0x1074222863704a6 0x5da0f7c20b0246 0xd9c037403f807e))) (q (q (w 0xdfc1c182c1002a 0x104c23c80b1015e 0x8bc0b1803d087e 0xf604a8141024a) (w 0xe0c00a80d50439 0x2c409085cb06fe 0x504209840508f2 0xf543294015812a)) (q (w 0x6fc10780d506ce 0x102c206843505aa 0x5c038832b010e 0x50405880af0586) (w 0x83403a4017842e 0x35400d8367057e 0x4842e5837f0706 0x104420a841b08fa)))) (q (q (q (w 0xfa41188217002e 0x54248843f0c0a 0xd240a08095007a 0x12bc0ab84c4802b) (w 0xf4c0da8246802f 0xfea00dc29d0c8e 0x7dc00d403d85aa 0x1be20486968037)) (q (w 0x4cc37c84bd0dba 0x8c34b40718156 0x12f42828023889a 0x5640a6813309aa) (w 0x12f436e802280eb 0x4cc0388075004a 0x7d4012402382b2 0x5a038c13303c2))) (q (q (w 0x7840fb84b30782 0x8c03886f302ae 0x6a00bc0ab02b2 0x109c1e084ff062a) (w 0x4cc00b813f027a 0x7a00bc1410156 0x1a5c04f86b703ee 0x4cc36e84bd025e)) (q (w 0x804344401b802e 0x177c32c872c803f 0x4f409981450286 0x6c09e821f0036) (w 0x90c2f282288037 0x4cc00d86f9003e 0x7f413e82288047 0x7c011829d0532)))))) (q (q (q (q (q (w 0x7e00d86f90266 0x7c25983c1095d 0x13841e084dc8047 0x6c00f802302a2) (w 0x170c25e86968037 0x704099801f8dba 0x6c0a78051002e 0x1c60a384fe8047)) (q (w 0x58a03ac1270a61 0x94a043c23f012a 0x21a04fc5c70c2a 0x17340ad40878416) (w 0x1bd412940ab8c6e 0x2be21f84490b8e 0x2c60dc81d50d41 0x10418d83470301))) (q (q (w 0x1c741bf838105de 0x11b423c81230cb6 0x8b206ac369080a 0xa5c0ee82350326) (w 0x18dc12982610372 0x496105843f0892 0x892093c34d0431 0x1aa0a0c0a30056)) (q (w 0x1ae099812f0dba 0x51e14181330e0d 0x1aa0abc2210e49 0x5c0ab80bf00ee) (w 0x1a74077406b8266 0x38c06f822680ef 0x4cc03b869d01c2 0x1de099812d00d6)))) (q (q (q (w 0x4cc0c381f50071 0x130c26c81490956 0x6b414c40bf80d6 0x1bfc05f872b0e02) (w 0x12ac099812d008a 0x130c03b84d90292 0x7ec24040bf80d6 0x19c01c40e183fe)) (q (w 0x4b402280bf01c2 0x13640a484ab0dfe 0x4cc03584c300ee 0xe603581330366) (w 0x80a033c18709a5 0x7d4033865f0e5e 0x1ac099813d00aa 0x4ec2ba40398072))) (q (q (w 0x1a7c02ac46106ae 0xe4099814706ba 0x1a2c02a40678502 0x1560a3803900ce) (w 0xe402a82430bcd 0x22033c5a500ab 0xb605181bd005a 0xe404e800b031d)) (q (w 0x1b0a005c055026e 0x4dc13f824506da 0x1a8c0eb811080d7 0x6bc14a4077805a) (w 0x31204ec2450176 0x3c02e82af0d96 0x2c0c7807d013a 0x45c08d804500ee))))) (q (q (q (q (w 0x15409b80390266 0x15409b828300ce 0x3ac073818e808b 0xbdc1394077826e) (w 0x2ec01a8077022a 0xb4005806b0932 0x4dc01c813304fe 0xd6022806700aa)) (q (w 0xbc01085f90151 0xb402e80b5017a 0x45c08d80770146 0xe40998045006a) (w 0x860338055026e 0xb61a680a30d5d 0xa6c0c782930409 0x1ac16683410642))) (q (q (w 0x2c03b8287017a 0x3e41ba834d005a 0x15409b80390266 0x41a017c02100ce) (w 0x44c1f1832303b6 0xb3414180f10682 0x86415482ab069a 0x15409b80390266)) (q (w 0x2c017802100ce 0xbc09380bc805f 0x4dc01c81330016 0x862005c02100aa) (w 0x4cc010800b005a 0x2e02a81370072 0x1b1439681450ae9 0x63a010c20103fa)))) (q (q (q (w 0x914006c009001a 0x4cc14183bb052a 0x2240338021026e 0x15409b80390016) (w 0x175402a801b0cbe 0x1bfa005c1330072 0x16c03440218266 0xac09c8133016a)) (q (w 0x2c010813f00a2 0x2415d82d8805b 0x1a402d80590152 0x50405e80c3011e) (w 0x144051802b005a 0x2c099813f0272 0x11dc2bb402d8042 0xd60058050805f))) (q (q (w 0xac09f40398042 0xae010800b0072 0x28c05e808f0515 0x4e409f802b0266) (w 0xb4005802100a2 0xac1a5828a8057 0x2c0168051027e 0x195c0a740218042)) (q (w 0xae005824b0142 0x2b4029402d81da 0xe632b800b0142 0x4cc01c80ad0445) (w 0xb4c016802b0016 0x294008402d8056 0x4cc094800b0042 0xb400586f30142))))))) (q (q (q (q (q (q (w 0xf0403840118056 0xbc252800b005e 0x440058051062a 0xf4c0d8839a8057) (w 0xd41e0824103f2 0x2c008802f0056 0x1ba41578188805b 0x4e401682a90066)) (q (w 0xd4010800b0266 0x2c09f80110056 0x374238400b8022 0x137c2e1860901be) (w 0x1284347873102a6 0xa0c008c1330aa6 0x4cc0fa82948043 0x1b9a015c0110042))) (q (q (w 0xd74015824302d6 0x131a010c0110042 0x5e0118021002e 0x53425880fd098d) (w 0x4400b84df02a2 0x18c37340118266 0x170c2f08471040a 0x5e0b28659097a)) (q (w 0xcc4045817b0ad5 0x3041f5825d01aa 0x24404c8097052e 0x5c4122864b07a6) (w 0x6a40ce8669024a 0x150c0f086f10196 0x13f400885850a2a 0x137c0fb859d002e)))) (q (q (q (w 0x14bc2f983bb00ae 0x17cc0fb83bb0e2a 0xd3413b85f0802f 0x5e00e8017016a) (w 0x131c010c3490b39 0x7dc2f94023802e 0x125409285428057 0xc7423c83db018e)) (q (w 0x9741c1848d06de 0x166400e83d30612 0x8fc01585910782 0x16742978017098e) (w 0x642016c0110046 0x11e41c1802f8612 0xb41ca83e90922 0x164401583c10b32))) (q (q (w 0x131c2ce823f0022 0x8e011852f002e 0x6740d38283085d 0x7840ef804d057a) (w 0xb601185f303ee 0x33c01581250039 0x16ac27e80650a86 0xdfc23e84790626)) (q (w 0x4401684df06d2 0x15ac00b84c70a5e 0x5c26380210046 0x116416783f0802f) (w 0xe0c246847d07b6 0x8e36a82308043 0x1a840d08393070d 0x7cc37384330a86))))) (q (q (q (q (w 0x8e41dd847f07a6 0xe5415f830905e6 0xfa41ee838307b6 0x3ec2d8847907ce) (w 0x1614228845508ae 0x441e2859906c6 0x82015c0170aa6 0x441e28599005e)) (q (w 0xd8c0f280170aa6 0x5c008802b0c22 0x861d782a48023 0x97a015c5b50ac5) (w 0x1a2c0b686470d3e 0x3c006402d83ea 0x77c0e8825e801b 0x6ec0cf803c8067))) (q (q (w 0x1114201845104a6 0xa8c20e841f0836 0x58c04c80970b8a 0xe6134803c806b) (w 0x1b0201ec34705ad 0x147c1a940458346 0xd3a02ac539019a 0x1c14289808d006e)) (q (w 0x7e425f80b30e06 0x4040cd801503e6 0xb24228843d00aa 0x152429d852104da) (w 0x184c29c853d0a0e 0x3a416d82eb066e 0x174417383b1075e 0xda43994037870a)))) (q (q (q (w 0x7cc08786b080b3 0xe1419b85170cd6 0x16c37e821880b7 0x14a4293805909a2) (w 0xb9c16d86130372 0x139202dc3850ba2 0xb24086857100b2 0x334129844308a2)) (q (w 0xaac17f838c80bb 0xd8c18c822b0682 0x48432d83550122 0x94c224840508da) (w 0xb6c30981b901ae 0x17441d883af01d2 0x168a031c20b070a 0x8540ca819701a2))) (q (q (w 0x2cc2e38253049a 0x11440f980fb0886 0x15c42b482c90336 0x174031850b0aca) (w 0xb9c01b805b0416 0xcdc2e881b905b6 0x18cc01bc3850c26 0x17601b866680b7)) (q (w 0xa8c20281e5015d 0x7a415140678b8a 0xb44069840100c2 0xd9c00883470106) (w 0xc2418a849d0962 0x9dc05483250606 0x82c11d81630602 0x1614055826504c6)))))) (q (q (q (q (q (w 0xfa008c0d70a2a 0x110c2e38253032a 0x23c08c403f81f6 0xbb405480470096) (w 0x11e37e82770432 0x98404384c70022 0x1152008c0d70156 0xa40bc8397058a)) (q (w 0x34c04183fb068e 0xad424e84af00c2 0xc0c1838309062a 0x16042888035008e) (w 0x21c00883c3098a 0x984105823b02c6 0x99c31f826504c6 0x4632880d70156))) (q (q (w 0x11140f7804304a5 0x1714151841d03d2 0xfea014c0d70416 0x10422880d302f2) (w 0xc542588029007e 0x161428a85910606 0x994131823b0416 0xa616d80d70156)) (q (w 0xfec001845102f1 0x94c06980350886 0xe8416e85810a22 0x25c00880290786) (w 0x58c13182650132 0x8ec32880d70156 0x174105803703b2 0xe01b832900b6)))) (q (q (q (w 0xc7412e82850609 0xf2c38c4011818e 0xfcc0ef83f90c62 0x984133863f06ee) (w 0x199c00280110156 0x76400283bb0392 0xe01b805b0006 0x8ec03340298a82)) (q (w 0x77a01ac20b01ae 0xa3c0f286d50162 0x164c01a803f08a2 0x994131839d0b12) (w 0x63406b823b0156 0x110c04f40358416 0xd9c168403781f6 0xa3c1e481e70702))) (q (q (w 0xd1c01b845108e6 0xf142c08511068a 0x2ac13180350782 0x35c338820b0476) (w 0xa4356865f031a 0x17ec22f40298006 0xd61738005051a 0x4d419082b7016d)) (q (w 0xf142d38317089e 0x19c411d80350782 0x141c282e50d5a 0xc014865f05ce) (w 0x48a001c0030be6 0x18c291402980c2 0x15442e882e70a9a 0xcd40018535070a))))) (q (q (q (q (w 0x173a001c01d0006 0xf042f5403583f2 0x2c001403f8b82 0x5e00b85788007) (w 0x7d40f681050019 0x36099829d03e2 0x6e0e9802d0035 0x1bda016c67d0cf1)) (q (w 0x50c29581690cb2 0x35c14f818c8083 0x11ca021c5f3018e 0xeb41c082db0666) (w 0x94c0fa81b90b76 0xda406a8449024a 0x25c04c804109ba 0x160410583850cbe))) (q (q (w 0x21c1e084c50a22 0x5d2020c6710d5a 0x72c0bb84250002 0x100c31b82530466) (w 0x107c11e8237088a 0x1040908163083a 0xe741e085810a22 0x635686710416)) (q (w 0x19341d6810b09c1 0x18dc12982610372 0x106105844508d6 0x94c18281b90059) (w 0x3541c084490612 0x11d42ee84e10b7e 0x63404b80990082 0x162428c820b070a)))) (q (q (q (w 0x1ab404384c90596 0x1072016c18b0ce2 0xb2c01681210082 0x1ab404380010992) (w 0xe140c6865f0316 0x17cc02180b90ce2 0x1942000c00b003a 0x4600080d70022)) (q (w 0x18fc1c1803d0701 0x15c184814b0b2e 0x12bc262819100c2 0x48c1e185810a22) (w 0x26404a840508f2 0x440b88125012e 0x199c00081f7002e 0xc540c84011803a))) (q (q (w 0x40fb8011005b 0xf614180728023 0x40fb80210021 0xca4022802a8023) (w 0x40a010c0010022 0x8dc0278261010a 0x102c2bf823d076a 0xc9420180d30d42)) (q (w 0x12ac12e844700c2 0x64c016819104a6 0x77c0f084d90372 0x25409184c300ae) (w 0x106420280970132 0x15cc0fb812502e2 0x44294820b0a1a 0x4600e80210002)))))))) (q (q (q (q (q (q (w 0xa6c32383b30065 0x4cc08e81f7001a 0x18cc000c0110002 0x460008540801b) (w 0x12b2010c0c90051 0x16cc02a40298896 0x1074235844b0057 0x15c00683850052)) (q (w 0x442908095097e 0x16cc1a940298002 0x147c1c08473087a 0x644184844b0a72) (w 0x12fc02b8029023e 0xe1429d8521012a 0x400881f7001a 0x401e802a8053))) (q (q (w 0x112c0068011070a 0x341c2841d08d6 0xf4234402b8022 0xac09080c7053e) (w 0x6c00680110052 0x6000853b023a 0xb9c097833f060d 0x12f40378634801b)) (q (w 0x188c0248011825a 0x198c34b401b825a 0x41634029897a 0x424780450057) (w 0xcc00680108067 0x7dc127400d800a 0xce01580118776 0xcc00686430051)))) (q (q (q (w 0x36019800d0036 0x400dc03109d5 0x6e42dc812a8063 0x190c33c85a70bde) (w 0x5941e085410416 0xce006816102ce 0x151403a86430135 0x340b081650066)) (q (w 0xae32f802b0172 0x7401583bf002d 0x1cc0fb82a08057 0x123c019c02b0776) (w 0x17bc13d40018002 0x64c217800504c2 0x1bc430c823f02be 0x13140fb86730562))) (q (q (w 0x5c1e181d90c66 0x40b081650066 0x7401583bb001a 0xa4251812c8003) (w 0xc40058000801b 0x400182c68003 0x99406c81828057 0x94c10a8197032a)) (q (w 0x110c35c86a1049a 0x1334228819b01f6 0x13cc02880590592 0x13dc2738045006a) (w 0x82c1d784ef09ea 0x17441d382db0372 0x13ec28184ed070a 0xebc000800307ea))))) (q (q (q (q (w 0xcd2015c01d0056 0x31c35940318002 0x16a41c140338156 0x4bc013815d0bfa) (w 0xa3c0f286b703c2 0x24a013c45108e6 0x171c37280db032a 0x99401380fb006e)) (q (w 0x113c0098033007e 0x8ec00083c10076 0x2aa009c65f0416 0x4c40ae80c7007e) (w 0xf142d380a10baa 0x63433180130b26 0xac00085410cbe 0x170c05640138476))) (q (q (w 0x4c099865f0052 0x4e01580b90062 0x1ab200fc15d003d 0x4241f940138026) (w 0x6141a984d506c6 0x31c129844908da 0x942a6820b0262 0x429a854f00a6)) (q (w 0xdfa012c045075e 0x7cc39381cf0e0a 0x115c23c819b003e 0x284387401f8592) (w 0x147c006817306a6 0x429d8539003e 0x10f402283af006a 0x6e401282c908a2)))) (q (q (q (w 0x198c2e882db0c26 0xac00983850016 0x1b943888036801b 0x3ec006820b003f) (w 0x2c11d82c908a2 0xb6c30981b9004a 0x4c1c286630ba2 0x18e4272400d8056)) (q (w 0x15c4097813100b2 0x342a4857f08ca 0x198c1d78045004a 0x184c0dc85d105b6) (w 0x740158013070a 0x4e0fc802c801b 0x17ca012c3090605 0x42a84027801a))) (q (q (w 0x343194029801a 0x4001848e8057 0xcfc026402d801a 0x77c0e4800500f6) (w 0x1601383bb001a 0x8ec10580fb003d 0x794002863e803f 0x7c228828f0916)) (q (w 0x3401481d90476 0x74005802d0056 0x6c0008002800b 0xe1248001800a) (w 0x2002c0b90be5 0x9d4000400d8422 0x7e0e280008037 0x2013c0f50001)))))) (q (q (q (q (q (w 0x394000402981e6 0xb612c80008057 0x2018c25b0001 0x70c000403384f2) (w 0xde1388000806b 0x201dc2550001 0xe64000403d84ae 0x1063128000807f)) (q (w 0x2021c3bd0001 0x1e400040458436 0x1263558000808f 0x2025c00304d5) (w 0x10c4000404d8d4e 0x14e32a8000809f 0x202ac4d70001 0x7ac0004057879a))) (q (q (w 0x16e274800080b3 0x202ec64f0001 0x199400040638c82 0x1a607f800080cf) (w 0x2035c7390001 0xab4000406580ca 0x60d2800080df 0x2ca001c0030029)) (q (w 0x7cc18640158c62 0xeec00d800f00ae 0x3e018800500d6 0x944170831d0151) (w 0x3e002800f0572 0x66415c84db0011 0x5f4004c0050776 0xd4007803d0052)))) (q (q (q (w 0xd0417f8190801f 0x124020829105fa 0x1ac34a807f001a 0x3c01d8035000a) (w 0xec15c84da801b 0x3c00680070426 0xe140294007800a 0xeec0338014801b)) (q (w 0xd600d8014801f 0xee00280070776 0xec016800902fd 0x1400780270052) (w 0x42f94005800e 0x1e00f85f28003 0xdc02780590089 0x3dc02e805a8013))) (q (q (w 0xd4c1b1806f002a 0x8ec02a8451087a 0x24338818d066a 0x31c34883ad05b6) (w 0x1c2f9838500d2 0x600580050002 0xc2624007801a 0x165c28885810ad2)) (q (w 0xf0c080852d09f6 0x10c11a803f02de 0x7dc1948011002e 0x400383bb000a) (w 0x2636a85c68007 0x2e2208031040e 0x18fc00c80610071 0x31c01581230242))))) (q (q (q (q (w 0x161425881e90016 0x1b40e682610a2a 0x1104004400b8626 0x8406981208013) (w 0x20402583fb018e 0x7a400482070412 0x160426284af0116 0x73400583c30a22)) (q (w 0x261898261008e 0x110400480950045 0xf0c2d340098476 0xfc419c80c1098e) (w 0x6d40db83e507b6 0xd241e983950356 0xe041bf83090686 0xcec02681188017))) (q (q (w 0xd8c1b483f10c7e 0x11f4249800b8016 0x11c054831f0012 0xbb402f806b0602) (w 0x9840f28155038e 0x2611d815b051e 0xda40f9802f0701 0xcc00d863f04de)) (q (w 0x2c054400d8776 0xbb402f80470602 0x2e0e3815500d6 0xd8c17680250701) (w 0x9bc36480a704ee 0x11e4006800b03e6 0x2422a84570b62 0x4c03185510476)))) (q (q (w 0x260ec86510776 0xb4103871303c5 0xea422880fb006a 0x2403485510476) (w 0x1424786670776 0x400380130006 0xe0038329003a 0xc099801100a1)) (w 0x3280010026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2421855 : (runProg 5 (evenMask 217) (s2421855,get4 s2421855 0) p2421855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h55 h59 h71 h87 h95 h97 h103 h107 h112 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2421855 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1226,Z3328,(R u1 Z8 1)⟩,⟨Z455,(R u126 Z1541 126),Z3823,Z455⟩,⟨Z671,(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z3978 u121 121),Z671⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2459 u47 47) u64 64),(R Z4141 u115 115),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1323 82),Z3465,(R u65 Z118 65)⟩,⟨(R u107 Z545 107),(R u34 (R u1 Z1666 1) 34),Z3897,(R u107 Z545 107)⟩,⟨(R (R Z747 u31 31) u47 47),(R u107 Z2103 107),(R Z4034 u91 91),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z974 18),(R u55 Z2716 55),(R Z4163 u124 124),(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1412,Z3579,(R u1 Z207 1)⟩,⟨Z615,(R u34 Z1812 34),Z3925,Z615⟩,⟨Z784,(R (R u107 Z2218 107) u111 111),(R Z4059 u115 115),Z784⟩,⟨(R u87 Z1053 87),(R u63 (R u55 Z2811 55) 63),(R u87 Z1053 87),(R u87 Z1053 87)⟩⟩,⟨⟨Z302,Z1500,Z3639,Z302⟩,⟨Z647,(R u103 Z1880 103),Z3957,Z647⟩,⟨Z806,(R (R Z2328 u111 111) u125 125),(R Z4099 u124 124),Z806⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R u126 Z3010 126),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1239,Z3385,(R u65 Z26 65)⟩,⟨Z486,Z1606,Z3848,Z486⟩,⟨Z700,Z2011,Z3988,Z700⟩,⟨(R u82 Z909 82),(R u34 (R u18 Z2561 18) 34),Z4145,(R u82 Z909 82)⟩⟩,⟨⟨Z160,(R u82 Z1331 82),Z3491,Z160⟩,⟨(R Z559 u91 91),(R u98 Z1735 98),Z3908,(R Z559 u91 91)⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z2135 34),(R (R Z4041 u91 91) u112 112),(R (R Z772 u71 71) u111 111)⟩,⟨(R u82 Z999 82),(R Z2749 u119 119),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,Z3595,(R u65 Z237 65)⟩,⟨Z620,(R u98 Z1827 98),Z3936,Z620⟩,⟨Z788,Z2242,(R Z4063 u124 124),Z788⟩,⟨Z1074,(R u55 Z2869 55),Z1074,Z1074⟩⟩,⟨⟨(R Z401 u71 71),Z1512,Z3733,(R Z401 u71 71)⟩,⟨Z652,(R u103 Z1893 103),Z3962,Z652⟩,⟨Z815,Z2333,(R Z4127 u115 115),Z815⟩,⟨Z1199,(R (R Z3096 u59 59) u64 64),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1267,Z3432,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z512,Z1646,Z3863,Z512⟩,⟨Z713,(R u103 Z2043 103),(R Z4005 u115 115),Z713⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2587 82) 98),(R Z4153 u115 115),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z184,(R (R Z1366 u31 31) u59 59),Z3500,Z184⟩,⟨Z590,(R u98 Z1742 98),Z3913,Z590⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z2152 98),(R Z4046 u91 91),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1009 82),Z2782,(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨Z261,(R (R Z1471 u31 31) u61 61),Z3614,Z261⟩,⟨Z630,(R u98 Z1837 98),(R Z3944 u91 91),Z630⟩,⟨Z792,(R (R Z2299 u47 47) u61 61),(R Z4073 u115 115),Z792⟩,⟨(R u82 Z1107 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u126 Z1530 126),Z3756,(R u1 Z414 1)⟩,⟨Z660,(R u34 Z1912 34),Z3967,Z660⟩,⟨(R Z827 u112 112),Z2362,(R Z4131 u124 124),(R Z827 u112 112)⟩,⟨(R u87 Z1213 87),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u87 Z1213 87),(R u87 Z1213 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1302 18),Z3456,(R u1 Z99 1)⟩,⟨Z529,(R (R Z1655 u95 95) u128 128),Z3875,Z529⟩,⟨Z722,Z2064,Z4009,Z722⟩,⟨(R Z940 u23 23),Z2670,Z4158,(R Z940 u23 23)⟩⟩,⟨⟨(R Z191 u66 66),Z1400,Z3572,(R Z191 u66 66)⟩,⟨Z599,(R u103 Z1779 103),Z3919,Z599⟩,⟨Z780,(R u98 Z2161 98),Z4055,Z780⟩,⟨Z1023,(R u126 Z2793 126),Z1023,Z1023⟩⟩,⟨⟨Z287,(R (R Z1495 u95 95) u125 125),Z3619,Z287⟩,⟨Z637,Z1850,(R Z3952 u112 112),Z637⟩,⟨Z796,Z2311,Z4083,Z796⟩,⟨(R u82 Z1115 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u126 Z1536 126),Z3762,(R u65 Z446 65)⟩,⟨Z667,(R u98 Z1942 98),Z3974,Z667⟩,⟨(R u18 (R u1 Z838 1) 18),(R u126 Z2374 126),(R Z4136 u112 112),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u87 Z1218 87),Z3318,(R u87 Z1218 87),(R u87 Z1218 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1228,Z3333,(R (R u1 Z18 1) u2 2)⟩,⟨Z459,(R u126 Z1542 126),Z3837,Z459⟩,⟨Z692,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R Z3979 u124 124),Z692⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2460 u47 47) u64 64),(R Z4142 u115 115),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z3467,(R u65 Z128 65)⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1668 1) 34),Z3899,(R u107 Z547 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2115 u97 97) u121 121),(R Z4035 u91 91),(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2736,(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1432,Z3589,(R u1 Z213 1)⟩,⟨Z616,(R u34 Z1815 34),(R Z3931 u112 112),Z616⟩,⟨Z785,Z2223,Z4060,Z785⟩,⟨(R u87 Z1063 87),(R u63 (R u55 Z2817 55) 63),(R u87 Z1063 87),(R u87 Z1063 87)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1501,Z3641,(R (R Z323 u23 23) u39 39)⟩,⟨Z648,(R u103 Z1881 103),(R Z3958 u121 121),Z648⟩,⟨Z808,Z2329,(R Z4124 u112 112),Z808⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R Z3015 u121 121) u124 124),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z3412,(R u65 Z28 65)⟩,⟨Z489,(R (R Z1629 u31 31) u64 64),Z3854,Z489⟩,⟨Z701,Z2031,Z3997,Z701⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2577 82) 98),Z4146,(R u82 Z910 82)⟩⟩,⟨⟨Z172,(R u82 Z1332 82),Z3493,Z172⟩,⟨Z565,(R u98 Z1736 98),(R Z3909 u112 112),Z565⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z2137 34),(R Z4043 u91 91),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1452,Z3596,(R u65 Z238 65)⟩,⟨Z621,(R u98 Z1828 98),(R Z3937 u121 121),Z621⟩,⟨Z789,(R u107 Z2253 107),Z4065,Z789⟩,⟨(R u18 Z1081 18),Z2901,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1525 u62 62),Z3735,(R Z403 u71 71)⟩,⟨Z653,(R u103 Z1894 103),(R Z3964 u91 91),Z653⟩,⟨Z817,Z2342,Z4128,Z817⟩,⟨Z1200,(R u126 Z3223 126),Z1200,Z1200⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1285 u91 91) u121 121),Z3437,Z88⟩,⟨Z515,Z1649,Z3864,Z515⟩,⟨Z718,(R u103 Z2044 103),(R Z4006 u115 115),Z718⟩,⟨Z917,(R u55 Z2601 55),(R Z4154 u115 115),Z917⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u59 59),Z3521,Z185⟩,⟨Z593,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3914,Z593⟩,⟨Z777,(R u98 Z2154 98),(R (R Z4047 u91 91) u121 121),Z777⟩,⟨(R u82 Z1010 82),Z2783,(R u82 Z1010 82),(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R (R Z1473 u31 31) u61 61),Z3615,Z275⟩,⟨Z632,(R u98 Z1838 98),Z3945,Z632⟩,⟨Z793,(R (R Z2300 u47 47) u61 61),Z4074,Z793⟩,⟨(R u82 Z1109 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1532,Z3758,(R u1 Z415 1)⟩,⟨Z663,(R u34 Z1916 34),Z3971,Z663⟩,⟨(R Z829 u112 112),(R u126 Z2363 126),(R Z4133 u112 112),(R Z829 u112 112)⟩,⟨(R u87 Z1215 87),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u87 Z1215 87),(R u87 Z1215 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),Z3460,(R u1 Z100 1)⟩,⟨Z539,(R (R Z1656 u95 95) u128 128),Z3881,Z539⟩,⟨Z723,Z2070,Z4010,Z723⟩,⟨(R u87 Z949 87),(R (R Z2697 u115 115) u124 124),(R Z4159 u121 121),(R u87 Z949 87)⟩⟩,⟨⟨(R u1 Z201 1),Z1401,Z3574,(R u1 Z201 1)⟩,⟨Z612,(R u107 Z1781 107),Z3921,Z612⟩,⟨Z781,(R u98 Z2163 98),(R Z4056 u112 112),Z781⟩,⟨Z1043,(R u126 Z2794 126),Z1043,Z1043⟩⟩,⟨⟨Z288,(R (R Z1496 u95 95) u125 125),Z3620,Z288⟩,⟨Z638,Z1852,Z3954,Z638⟩,⟨Z797,(R (R Z2323 u111 111) u125 125),(R Z4091 u115 115),Z797⟩,⟨(R u82 Z1121 82),Z2965,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1538,Z3763,(R u65 Z449 65)⟩,⟨Z668,(R u98 Z1943 98),(R Z3975 u115 115),Z668⟩,⟨(R u82 (R u65 Z859 65) 82),(R u126 Z2375 126),(R Z4137 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1222,Z3321,Z1222,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1234,Z3337,(R u65 Z24 65)⟩,⟨(R Z483 u2 2),(R u126 Z1545 126),Z3840,(R Z483 u2 2)⟩,⟨Z694,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R Z3984 u91 91),Z694⟩,⟨(R u82 Z906 82),(R (R (R Z2538 u97 97) u115 115) u121 121),Z4143,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),Z3488,(R u65 Z129 65)⟩,⟨(R u107 Z551 107),(R u34 (R u1 Z1669 1) 34),(R Z3901 u91 91),(R u107 Z551 107)⟩,⟨(R (R Z749 u31 31) u47 47),Z2117,(R Z4036 u91 91),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R (R Z2747 u119 119) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1437,Z3591,(R u65 Z225 65)⟩,⟨Z617,Z1824,(R Z3934 u115 115),Z617⟩,⟨Z786,Z2235,Z4061,Z786⟩,⟨(R u87 Z1064 87),(R u55 Z2865 55),(R u87 Z1064 87),(R u87 Z1064 87)⟩⟩,⟨⟨Z399,Z1502,Z3654,Z399⟩,⟨Z650,Z1886,(R Z3959 u124 124),Z650⟩,⟨Z809,Z2330,Z4125,Z809⟩,⟨Z1182,(R (R Z3093 u59 59) u64 64),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1251,Z3417,(R u65 Z29 65)⟩,⟨Z497,(R (R Z1630 u31 31) u64 64),Z3860,Z497⟩,⟨Z705,(R u103 Z2040 103),(R Z3999 u112 112),Z705⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2583 82) 98),(R Z4148 u121 121),(R u82 Z912 82)⟩⟩,⟨⟨Z175,(R (R Z1363 u31 31) u59 59),Z3495,Z175⟩,⟨Z575,(R u98 Z1737 98),Z3911,Z575⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z2148 98),(R (R Z4044 u91 91) u115 115),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u61 61),Z3602,(R u65 Z239 65)⟩,⟨Z622,(R u98 Z1829 98),Z3940,Z622⟩,⟨Z790,(R u107 Z2258 107),Z4069,Z790⟩,⟨(R u18 Z1087 18),(R (R Z2906 u119 119) u128 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z406,Z1527,Z3739,Z406⟩,⟨Z656,(R Z1903 u97 97),Z3965,Z656⟩,⟨Z820,Z2344,Z4129,Z820⟩,⟨(R u87 Z1210 87),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u87 Z1210 87),(R u87 Z1210 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1288,Z3439,(R u1 Z89 1)⟩,⟨Z518,(R Z1653 u95 95),Z3866,Z518⟩,⟨Z719,(R u103 Z2047 103),Z4007,Z719⟩,⟨Z926,Z2647,(R (R Z4155 u115 115) u121 121),Z926⟩⟩,⟨⟨Z187,Z1394,Z3553,Z187⟩,⟨Z594,Z1746,(R Z3915 u121 121),Z594⟩,⟨Z778,(R u98 Z2157 98),Z4050,Z778⟩,⟨(R u82 Z1011 82),(R u126 Z2787 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨Z281,Z1478,Z3616,Z281⟩,⟨Z633,(R u98 Z1839 98),Z3946,Z633⟩,⟨Z794,(R (R Z2302 u47 47) u61 61),Z4075,Z794⟩,⟨(R u82 Z1113 82),Z2922,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u126 Z1533 126),Z3759,(R u1 Z423 1)⟩,⟨Z664,(R u98 Z1932 98),(R Z3972 u112 112),Z664⟩,⟨(R u18 (R u1 Z833 1) 18),Z2364,(R Z4134 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u87 Z1216 87),(R u126 (R Z3228 u125 125) 126),(R u87 Z1216 87),(R u87 Z1216 87)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1319 82),Z3462,(R u65 Z116 65)⟩,⟨(R u107 Z542 107),(R (R Z1657 u95 95) u128 128),Z3895,(R u107 Z542 107)⟩,⟨Z724,(R u107 Z2091 107),(R Z4012 u121 121),Z724⟩,⟨(R (R Z967 u91 91) u115 115),Z2700,(R Z4160 u124 124),(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1403,Z3575,(R u1 Z205 1)⟩,⟨Z613,(R u107 (R u103 Z1790 103) 107),(R Z3923 u91 91),Z613⟩,⟨Z782,(R u123 (R u107 Z2210 107) 123),Z4057,Z782⟩,⟨(R Z1046 u23 23),Z2802,(R Z1046 u23 23),(R Z1046 u23 23)⟩⟩,⟨⟨Z293,(R (R Z1497 u95 95) u125 125),Z3632,Z293⟩,⟨Z645,Z1872,(R Z3955 u115 115),Z645⟩,⟨Z804,(R (R Z2325 u111 111) u125 125),Z4093,Z804⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2968,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),(R u126 Z1539 126),Z3764,(R u65 Z450 65)⟩,⟨Z669,(R u98 Z1948 98),Z3976,Z669⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2377 u112 112),(R (R Z4138 u112 112) u121 121),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,Z3325,Z1223,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z3339,(R u65 Z25 65)⟩,⟨(R Z484 u2 2),Z1547,Z3841,(R Z484 u2 2)⟩,⟨Z695,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3985,Z695⟩,⟨(R u82 Z907 82),(R u34 (R u18 Z2557 18) 34),Z4144,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),Z3489,(R u65 Z130 65)⟩,⟨(R u107 Z556 107),(R u34 (R Z1729 u2 2) 34),Z3903,(R u107 Z556 107)⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z2125 34),(R Z4040 u91 91),(R (R Z771 u71 71) u95 95)⟩,⟨(R u82 Z998 82),(R (R Z2748 u119 119) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1444 u91 91) u124 124),Z3593,(R u65 Z227 65)⟩,⟨Z618,(R u98 Z1826 98),Z3935,Z618⟩,⟨Z787,Z2240,(R Z4062 u121 121),Z787⟩,⟨(R u87 Z1065 87),(R u55 Z2866 55),(R u87 Z1065 87),(R u87 Z1065 87)⟩⟩,⟨⟨(R Z400 u71 71),Z1503,Z3661,(R Z400 u71 71)⟩,⟨Z651,(R u103 Z1892 103),Z3961,Z651⟩,⟨Z811,Z2331,Z4126,Z811⟩,⟨Z1197,(R (R Z3094 u59 59) u64 64),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1260,Z3418,(R u65 Z31 65)⟩,⟨Z498,(R (R Z1631 u31 31) u64 64),Z3861,Z498⟩,⟨Z707,(R u103 Z2041 103),(R Z4000 u112 112),Z707⟩,⟨(R u82 Z914 82),(R u98 (R u82 Z2586 82) 98),(R Z4150 u124 124),(R u82 Z914 82)⟩⟩,⟨⟨Z176,(R (R Z1364 u31 31) u59 59),Z3496,Z176⟩,⟨Z588,(R u98 Z1739 98),(R Z3912 u115 115),Z588⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z2151 98),(R Z4045 u91 91),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1008 82),(R u126 Z2781 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z249,(R (R Z1470 u31 31) u61 61),Z3613,Z249⟩,⟨Z628,(R u98 Z1836 98),Z3942,Z628⟩,⟨Z791,(R (R Z2297 u47 47) u61 61),(R Z4070 u112 112),Z791⟩,⟨(R u82 Z1103 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1529,Z3741,(R u1 Z411 1)⟩,⟨Z658,(R u34 Z1906 34),Z3966,Z658⟩,⟨(R Z825 u112 112),(R u126 Z2361 126),(R Z4130 u121 121),(R Z825 u112 112)⟩,⟨(R u87 Z1212 87),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u87 Z1212 87),(R u87 Z1212 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1297 18),Z3452,(R u1 Z91 1)⟩,⟨Z524,(R (R Z1654 u95 95) u128 128),Z3868,Z524⟩,⟨Z720,(R Z2063 u112 112),Z4008,Z720⟩,⟨Z937,Z2667,(R (R Z4156 u115 115) u124 124),Z937⟩⟩,⟨⟨(R Z190 u66 66),Z1398,Z3560,(R Z190 u66 66)⟩,⟨Z595,(R u107 (R u103 Z1777 103) 107),Z3918,Z595⟩,⟨Z779,(R u98 Z2160 98),Z4051,Z779⟩,⟨(R u82 Z1012 82),(R u126 Z2788 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨Z282,Z1481,Z3618,Z282⟩,⟨Z634,(R u98 Z1840 98),Z3951,Z634⟩,⟨Z795,Z2309,(R Z4076 u121 121),Z795⟩,⟨(R u82 Z1114 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u126 Z1535 126),Z3760,(R u65 Z443 65)⟩,⟨Z666,(R u98 Z1938 98),Z3973,Z666⟩,⟨(R u18 (R u1 Z836 1) 18),(R u126 Z2365 126),(R (R Z4135 u112 112) u115 115),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u87 Z1217 87),Z3317,(R u87 Z1217 87),(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),Z3463,(R u65 Z117 65)⟩,⟨Z543,(R Z1658 u128 128),Z3896,Z543⟩,⟨Z735,(R u107 Z2094 107),(R Z4014 u124 124),Z735⟩,⟨(R u18 Z971 18),(R u55 Z2712 55),(R Z4162 u121 121),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1404,Z3578,(R u1 Z206 1)⟩,⟨Z614,(R u34 Z1811 34),Z3924,Z614⟩,⟨Z783,(R u123 (R u107 Z2216 107) 123),Z4058,Z783⟩,⟨(R u87 Z1051 87),(R u63 (R u55 Z2808 55) 63),(R u87 Z1051 87),(R u87 Z1051 87)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1499 u95 95) u125 125),Z3637,(R Z296 u66 66)⟩,⟨Z646,(R Z1875 u39 39),Z3956,Z646⟩,⟨Z805,(R (R Z2326 u111 111) u125 125),Z4095,Z805⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R Z2991 u62 62),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z452 65),Z1540,Z3799,(R u65 Z452 65)⟩,⟨Z670,(R u103 Z1985 103),Z3977,Z670⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2458 u47 47) u64 64),(R (R Z4139 u112 112) u124 124),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,Z3327,Z1225,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2421855 ok2421855)
