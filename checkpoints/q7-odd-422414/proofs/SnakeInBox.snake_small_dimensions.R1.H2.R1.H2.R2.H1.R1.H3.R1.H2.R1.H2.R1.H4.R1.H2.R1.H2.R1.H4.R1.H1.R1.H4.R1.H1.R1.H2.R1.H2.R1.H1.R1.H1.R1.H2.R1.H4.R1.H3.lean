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
private def s2456242 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (lf 7852171315) (lf 135804116164759) (lf 3391773)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 14967070935) (lf 3391835)) (node (lf 53328528793625) (lf 598083) (lf 130307900137643) (lf 16241278992)) (node (lf 1400875) (lf 1827019) (lf 16443416757) (lf 1335392))) (node (node (node (lf 2885787659) (lf 16241279072) (lf 2885787659) (lf 2885787659)) (lf 1499191) (lf 66526963769417) (lf 3309863)) (node (lf 1269787) (lf 103366643826858) (lf 827491) (lf 3228003)) (node (lf 12886220956) (lf 127008023060679) (lf 925803) (lf 128653061865496)) (node (lf 15906218155) (lf 63228026200147) (lf 1693419988130267192) (lf 119858981978166))) (node (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 1107986675685179542) (lf 51133398278171) (lf 3522875)) (node (lf 102814874558611) (lf 103916399665309) (lf 135805324288199) (lf 3506547)) (node (lf 1876137) (lf 15638077641) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 12953460909) (lf 981902380739747986) (lf 16443613373) (lf 126456320278586))) (node (node (lf 117108257235091) (lf 106115288719541) (lf 1810525) (lf 3211591)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 132506789404873) (lf 3383707)) (node (lf 3825541159) (lf 6241787981) (lf 1108019665060905138) (lf 16107044894)) (node (lf 100617462112403) (lf 14832836821) (lf 3326211) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 14630559834) (lf 1335443) (lf 1335443)) (lf 4094074901) (lf 9076770979996205891734) (lf 3440927)) (node (lf 117659959222418) (lf 9150449853405433495704) (lf 53332555800609) (lf 3244381)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 129758144315562) (lf 10200834072)) (node (lf 129205167038635) (lf 62128917192781) (lf 16712130775) (lf 15436374118))) (node (node (node (lf 42333143965709) (lf 15704342629) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501730326) (lf 119311441764505) (lf 3162419)) (node (lf 50029859676187) (lf 1548349) (lf 1908965) (lf 3178857)) (node (lf 811043) (lf 5436416071) (lf 1974385) (lf 10469228572)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 136905775554777) (lf 126456051843126))) (node (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 1558296054712582170) (lf 3408193)) (node (lf 102265051635858) (lf 12685107357) (lf 135805190037671) (lf 3309941)) (node (lf 1026919682631073954) (lf 15638012041) (lf 1666395641519816754) (lf 1335326)) (node (lf 16174817457) (lf 1744981) (lf 16376496316) (lf 136351925076026))) (node (node (lf 1237015) (lf 106115288719513) (lf 53332555767837) (lf 3260747)) (node (lf 1288047087694594070) (lf 106115557171361) (lf 136905372803273) (lf 1335312)) (node (lf 7046832169) (lf 15906480331) (lf 2007157) (lf 12215148598)) (node (lf 133602810945683) (lf 14832803989) (lf 3514795) (lf 1876035)))) (node (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (lf 12685058227) (lf 53332287348821) (lf 3178789)) (node (lf 119307817394327) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3375457)) (node (lf 53328528777233) (lf 1745101) (lf 132507057873069) (lf 105563317338136)) (node (lf 3288703019) (lf 62128917192721) (lf 16577880247) (lf 16107462768))) (node (node (node (lf 10035389090458612408332) (lf 16241279077) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 135802102669491) (lf 136903762026649) (lf 3424567)) (node (lf 50031738724379) (lf 33539064504349) (lf 7047274567) (lf 3211631)) (node (lf 1859747) (lf 7047094345) (lf 132507057856721) (lf 105563585773596)) (node (lf 1450151) (lf 133605361361107) (lf 136905641107641) (lf 136351656640566))) (node (node (lf 7748434236364146507923) (lf 66524279136297) (lf 121510733439131) (lf 3547567)) (node (lf 1286173) (lf 12953559213) (lf 1108013067185733798) (lf 3408249)) (node (lf 10846928731713944436742) (lf 14698520779) (lf 135806129692883) (lf 548894)) (node (lf 1466419) (lf 6241853525) (lf 134156258083004) (lf 12885688384))) (node (node (lf 30238650327059) (lf 136901614297241) (lf 14832853205) (lf 3359063)) (node (lf 157232243359766) (lf 106115490054320) (lf 8855486620552901755048) (lf 548880)) (node (lf 12416524455) (lf 15906480269) (lf 13724918087123332661300) (lf 12886237248)) (node (lf 133603213598867) (lf 48934106587159) (lf 3260681) (lf 16241279043)))) (node (node (node (node (lf 9740205152083120300038) (lf 1876064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16443187381) (lf 53332287348761) (lf 3309861)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 133606435250403) (lf 3514795)) (node (lf 53330676293657) (lf 1630279) (lf 16175177933) (lf 10201333784)) (node (lf 3288702989) (lf 131955422757064) (lf 9150697582724241866934) (lf 102266795671606))) (node (node (node (lf 5570207763) (lf 128658296356966) (lf 5570207763) (lf 5570207763)) (lf 828762948696850582) (lf 1117012018962530456) (lf 3359035)) (node (lf 50029859659787) (lf 106115557187765) (lf 6912794663) (lf 3482023)) (node (lf 1417379) (lf 14564270279) (lf 132506990739664) (lf 10469769244)) (node (lf 62126769446957) (lf 120410953375891) (lf 1121531563521802424) (lf 119859250413626))) (node (node (lf 10182981059645284720658) (lf 66524816023593) (lf 8191345281055680184474) (lf 3260741)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 66527500755017) (lf 3539321)) (node (lf 127005875314855) (lf 128657491853515) (lf 135805995344083) (lf 827422)) (node (lf 63225878470707) (lf 7852433429) (lf 3187075) (lf 128655746220096))) (node (node (lf 47832446984199) (lf 106115288604825) (lf 14832853149) (lf 3490135)) (node (lf 35736342749213) (lf 581699) (lf 7181459531) (lf 1875984)) (node (lf 11879653513) (lf 14966988999) (lf 16443662549) (lf 14362632278)) (node (lf 8929061900174174208146) (lf 1540278906820018198) (lf 3277079) (lf 14362124374))))) (node (node (node (node (node (lf 548871) (lf 133055269191766) (lf 548871) (lf 548871)) (lf 4094107701) (lf 9076798002144061571270) (lf 3522845)) (node (lf 118209782145171) (lf 9150449853405433594024) (lf 1827035) (lf 3440987)) (node (lf 35736342749201) (lf 630851) (lf 129207851638955) (lf 16643981328)) (node (lf 10994736873683535806474) (lf 1827015) (lf 9150688575524852891828) (lf 1876003))) (node (node (node (lf 2885902347) (lf 16643981408) (lf 2885902347) (lf 2885902347)) (lf 11437233557518980268054) (lf 66526963769369) (lf 3244331)) (node (lf 17044376608787) (lf 103366643826842) (lf 860261) (lf 3309923)) (node (lf 319523) (lf 15503909063) (lf 925799) (lf 131951596797976)) (node (lf 12685025453) (lf 63228026216531) (lf 1693419988130136120) (lf 12214599734))) (node (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 1107986125593821334) (lf 51133398212635) (lf 3277117)) (node (lf 120407060603027) (lf 12685107381) (lf 135805324288167) (lf 3539315)) (node (lf 1482925) (lf 14027399305) (lf 1990771) (lf 133051376877596)) (node (lf 16174686381) (lf 1089988771796639890) (lf 16443482301) (lf 128655343566906))) (node (node (lf 117110136283283) (lf 101717107974297) (lf 53332555817045) (lf 3293511)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 132506789404841) (lf 10200743952)) (node (lf 7046766631) (lf 5436448781) (lf 9076897096180008894642) (lf 16241279006)) (node (lf 133602945179827) (lf 16443449557) (lf 3350935) (lf 14630469699)))) (node (node (node (node (lf 1327250) (lf 15369715802) (lf 1327250) (lf 1327250)) (lf 7852236853) (lf 9076798002144061472918) (lf 3473695)) (node (lf 1253401) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 3277149)) (node (lf 35736342732825) (lf 1679561) (lf 129207784521898) (lf 10939990040)) (node (lf 15772115115) (lf 53331750395921) (lf 16712130743) (lf 15704342563))) (node (node (node (lf 112711552966797) (lf 15705350250) (lf 112711552966797) (lf 112711552966797)) (lf 1396146124410372118) (lf 136903762043081) (lf 3277107)) (node (lf 50029725442067) (lf 35738222026805) (lf 1941733) (lf 3211625)) (node (lf 1368227) (lf 5973286983) (lf 7584161873) (lf 10940022812)) (node (lf 15906218125) (lf 120410953392339) (lf 136905775456473) (lf 128655075131446))) (node (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 1558295504352788506) (lf 3440961)) (node (lf 119857237680274) (lf 106115557138589) (lf 1108013067185963206) (lf 3342709)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1666395641519685682) (lf 12214255646)) (node (lf 132504104607917) (lf 5973385299) (lf 16376365244) (lf 12885450816))) (node (node (lf 30238650343447) (lf 136902151184567) (lf 53332555702301) (lf 3342667)) (node (lf 1288047087694594070) (lf 106115557105825) (lf 136905372803241) (lf 12214255632)) (node (lf 7046897705) (lf 14832771277) (lf 66528306159701) (lf 12482723875)) (node (lf 102816619585683) (lf 16443416725) (lf 3547567) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 16443154611) (lf 48934106603545) (lf 3195173)) (node (lf 101715631349897) (lf 1414163272303001626) (lf 1859683) (lf 3408225)) (node (lf 53330676293661) (lf 1876173) (lf 15906726093) (lf 10201096216)) (node (lf 4094009387) (lf 12396716465226405969936) (lf 16577781975) (lf 16241680498))) (node (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 101717107859607) (lf 136903761928345) (lf 3506487)) (node (lf 32437673615379) (lf 33539064438813) (lf 7047274535) (lf 3244399)) (node (lf 368681) (lf 5436416009) (lf 132507057856689) (lf 10469531676)) (node (lf 1400999) (lf 120410819158163) (lf 136904835801273) (lf 105565599039546))) (node (node (lf 1220629) (lf 66524279136281) (lf 121510733373595) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 12953559197) (lf 1108012517094375590) (lf 3424633)) (node (lf 10847144904496058220550) (lf 15772262603) (lf 135806129692851) (lf 14362001438)) (node (lf 63225610018867) (lf 5973385237) (lf 2023647) (lf 12885729344))) (node (node (lf 30238650327047) (lf 106115288703129) (lf 121510733455517) (lf 3408215)) (node (lf 1318945) (lf 106115490054304) (lf 9150634525732254580904) (lf 14362001424)) (node (lf 11342766217) (lf 14027415751) (lf 16712114419) (lf 548899)) (node (lf 6863008549520194945170) (lf 1540279456911474758) (lf 3457297) (lf 16643981379)))) (node (node (node (node (lf 9740205152083657170950) (lf 15435874400) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12685058197) (lf 48934106505241) (lf 3326245)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 1053968771944571042) (lf 3539297)) (node (lf 53330676293649) (lf 12027736542807803314182) (lf 16175177901) (lf 10201374744)) (node (lf 11879686315) (lf 1728595) (lf 2039929) (lf 105565330604086))) (node (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 1107986675685277862) (lf 1117012018962432152) (lf 3391803)) (node (lf 50031738740763) (lf 106115557187757) (lf 13208337187768711561254) (lf 3359091)) (node (lf 1482915) (lf 15638012103) (lf 132506990739632) (lf 15369207836)) (node (lf 35737416572945) (lf 133605092909203) (lf 1121531562716496056) (lf 12483035194))) (node (node (lf 10182981059645553156114) (lf 66524816023577) (lf 999920078253867162) (lf 3293509)) (node (lf 121506840682651) (lf 1581121) (lf 66527500754985) (lf 3187075)) (node (lf 15503646887) (lf 5436448843) (lf 135805995344051) (lf 1875998)) (node (lf 92487031301390908245950482) (lf 14564368595) (lf 3260675) (lf 131954281152576))) (node (node (lf 84022336846697872777953286) (lf 136902151184553) (lf 14832803997) (lf 3539287)) (node (lf 53328528793629) (lf 614467) (lf 7181459499) (lf 15435874320)) (node (lf 15637815465) (lf 1712327) (lf 16443662517) (lf 14630469667)) (node (lf 8929061901273685835922) (lf 119311441748119) (lf 3375385) (lf 15369683030))))) (node (node (node (node (node (lf 548875) (lf 136353804124246) (lf 548875) (lf 548875)) (lf 3825639445) (lf 8191327264458147414166) (lf 3359007)) (node (lf 117657945956498) (lf 9150449853405433594008) (lf 1827031) (lf 3490139)) (node (lf 53328528793617) (lf 696387) (lf 129758144512202) (lf 85772107743256)) (node (lf 12550774955) (lf 122059750981830) (lf 16712130803) (lf 1876131))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 17044376608779) (lf 103366643761306) (lf 958565) (lf 3342691)) (node (lf 352291) (lf 126458200129735) (lf 876647) (lf 133051108442136)) (node (lf 11879686285) (lf 50033618214931) (lf 1693419987324829752) (lf 12214640694))) (node (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 1558296054712647754) (lf 3350935)) (node (lf 120409073885339) (lf 103916399599773) (lf 128108608413863) (lf 3178869)) (node (lf 1876141) (lf 15638143177) (lf 64329148424243) (lf 136349911810076)) (node (lf 12953460905) (lf 1089990970819895442) (lf 15906611389) (lf 131953878499386))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 53332555817037) (lf 3342663)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 136904835915977) (lf 10469212176)) (node (lf 3825606697) (lf 14027432139) (lf 1099011914909499570) (lf 16643981342)) (node (lf 102816485367955) (lf 14564368533) (lf 3449251) (lf 786499)))) (node (node (node (node (lf 2617319431) (lf 126458467762266) (lf 2617319431) (lf 2617319431)) (lf 7852171285) (lf 9076798001593970114710) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 1585320401323098144) (lf 3342685)) (node (lf 53328528777241) (lf 1745097) (lf 16175177963) (lf 100065759117336)) (node (lf 1053944578930204834) (lf 62128917192777) (lf 16577880295) (lf 15704809578))) (node (node (node (lf 13691617421) (lf 16107044965) (lf 13691617421) (lf 13691617421)) (lf 101717107957927) (lf 119311441666201) (lf 3359031)) (node (lf 32437539397643) (lf 35738222026797) (lf 2007269) (lf 3309929)) (node (lf 1400995) (lf 7047028807) (lf 7584161841) (lf 100066027552796)) (node (lf 11879669927) (lf 133605092925651) (lf 136905641238745) (lf 131953610063926))) (node (node (lf 14161240211) (lf 35737953558553) (lf 122610379350227) (lf 3506497)) (node (lf 119859250954395) (lf 12953559221) (lf 1108013067185963174) (lf 3252619)) (node (lf 56628540153895) (lf 1663051) (lf 1666395090623021106) (lf 12482723870)) (node (lf 132504104607913) (lf 6241820755) (lf 15839494332) (lf 117660629778496))) (node (node (lf 47830836387863) (lf 101717107875993) (lf 12839352759550854397980) (lf 3211601)) (node (lf 157232310509594) (lf 106115288670369) (lf 132506789159081) (lf 12482723856)) (node (lf 7046766601) (lf 15906513101) (lf 66528306159669) (lf 12483584058)) (node (lf 133603213631667) (lf 9003002018649834406036) (lf 3383707) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 136354072559706) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 53332287348809) (lf 3227941)) (node (lf 119309428072601) (lf 1414163272302936090) (lf 63229100089443) (lf 3440993)) (node (lf 35736342700049) (lf 1876181) (lf 15906726061) (lf 117657945423896)) (node (lf 3020251149) (lf 16174948557) (lf 16577781943) (lf 16643981347))) (node (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 135802102669463) (lf 1117012018962530504) (lf 3522871)) (node (lf 50029859659795) (lf 35738221912093) (lf 6913024071) (lf 3285391)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 132507057660081) (lf 117658213859356)) (node (lf 11812552870) (lf 133604958691475) (lf 1121531563521933528) (lf 12482797626))) (node (node (lf 15944596496403) (lf 35737953542169) (lf 122610245066907) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 12685058205) (lf 1908841) (lf 3449251)) (node (lf 12282306727) (lf 129207314784459) (lf 134706483716275) (lf 14630469662)) (node (lf 63225878454323) (lf 7852499029) (lf 2015454) (lf 15369502784))) (node (node (lf 47830836371463) (lf 136902151184565) (lf 14832853197) (lf 3424599)) (node (lf 18144022470681) (lf 106115489988768) (lf 9150666052578913616040) (lf 14630469648)) (node (lf 15637749927) (lf 14966989003) (lf 136905641320661) (lf 1335363)) (node (lf 8929061901273753084066) (lf 1540279456911474710) (lf 3178773) (lf 119861129461846)))) (node (node (node (node (lf 11275534473) (lf 15704342624) (lf 11275534473) (lf 11275534473)) (lf 16443220149) (lf 66526426882073) (lf 3162407)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 1089997568963535010) (lf 3162467)) (node (lf 106113677893785) (lf 14430052551) (lf 15906480301) (lf 15369175064)) (node (lf 12684992683) (lf 50033618231379) (lf 66528305946681) (lf 12214362166))) (node (node (node (lf 10134659219) (lf 133056342933606) (lf 10134659219) (lf 10134659219)) (lf 1107986675685277846) (lf 1117012018828214424) (lf 3440955)) (node (lf 50031738707987) (lf 106115557187741) (lf 128108608643271) (lf 3391859)) (node (lf 1417385) (lf 13490512009) (lf 132506990543024) (lf 126454307012636)) (node (lf 62126769446953) (lf 133605361344659) (lf 1121530463204868280) (lf 12483076154))) (node (node (lf 86321931657363) (lf 66524279021593) (lf 999920078253801626) (lf 3342661)) (node (lf 121508719763613) (lf 35738222010417) (lf 108807456308923179341512744) (lf 3219847)) (node (lf 1035927981128999074) (lf 6241755211) (lf 1108019665061036242) (lf 15435874334)) (node (lf 92487031319405306755432466) (lf 14832804051) (lf 3285391) (lf 133053792796736))) (node (node (lf 100615582834835) (lf 136902151184537) (lf 14832738461) (lf 3293529)) (node (lf 18144022437905) (lf 680003) (lf 7181262891) (lf 15704342544)) (node (lf 15637881001) (lf 1827025) (lf 16712114389) (lf 14631067738)) (node (lf 1482805) (lf 122610110881943) (lf 3424537) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630518874) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7852204085) (lf 9076798002144061571222) (lf 3408159)) (node (lf 117659959230615) (lf 9150418326558640242840) (lf 53332555800657) (lf 3539291)) (node (lf 53330676293663) (lf 630857) (lf 129758144512170) (lf 10200793112)) (node (lf 15772000427) (lf 1712209) (lf 16712130791) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 15436914790) (lf 5033517067) (lf 5033517067)) (lf 1396146674501828630) (lf 136903762043093) (lf 3326251)) (node (lf 32437673631771) (lf 102816283967642) (lf 1876195) (lf 3457383)) (node (lf 417827) (lf 1646665) (lf 201218144944230) (lf 136349643374616)) (node (lf 15906250925) (lf 102158438002440724053245970) (lf 136905775554793) (lf 15369420854))) (node (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 35737953558581) (lf 1558296054712647706) (lf 3375425)) (node (lf 120409073868947) (lf 12685107373) (lf 135805190037703) (lf 3277173)) (node (lf 1876149) (lf 14564270217) (lf 1666395641519816786) (lf 286750)) (node (lf 16174686377) (lf 1089990970954113170) (lf 16376496348) (lf 133053390143546))) (node (node (lf 117108525703317) (lf 106115288719529) (lf 53332555816989) (lf 3162443)) (node (lf 8117414157133615890572) (lf 106115557171377) (lf 136904835915945) (lf 245776)) (node (lf 3288670217) (lf 14832738507) (lf 1108019114164240562) (lf 12214255651)) (node (lf 133603213615283) (lf 16443482325) (lf 3482023) (lf 827459)))) (node (node (node (node (lf 4764803079) (lf 128657491050586) (lf 4764803079) (lf 4764803079)) (lf 12416622771) (lf 1777753) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 33539064487963) (lf 1585320401323032608) (lf 3318163)) (node (lf 35736342732817) (lf 1876169) (lf 132507057873101) (lf 102264782405656)) (node (lf 1417261) (lf 53331750363153) (lf 16577880279) (lf 16107044899))) (node (node (node (lf 10035244966473436856328) (lf 16108003440) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 101717107957911) (lf 136903762043033) (lf 3408183)) (node (lf 50029725442059) (lf 35738222026781) (lf 1892455) (lf 3162479)) (node (lf 1466531) (lf 5973352521) (lf 7583965233) (lf 102265050841116)) (node (lf 1450155) (lf 118211795902611) (lf 136905641238713) (lf 133053121708086))) (node (node (lf 14161436819) (lf 66524816023607) (lf 122610379350219) (lf 3522881)) (node (lf 119859250946194) (lf 106115557073053) (lf 1044962122311188646) (lf 3375481)) (node (lf 56628540137479) (lf 12175328511995280900106) (lf 135806129692899) (lf 12885426206)) (node (lf 1080969475564863656) (lf 7852433491) (lf 134156258083004) (lf 119859653066816))) (node (node (lf 47832447000599) (lf 136901614297257) (lf 12839366271999003951132) (lf 3162451)) (node (lf 157232310509590) (lf 869298094524989600) (lf 136904835670185) (lf 12885426192)) (node (lf 11879653543) (lf 15906611405) (lf 13724904574675183108148) (lf 12885426211)) (node (lf 133602945163411) (lf 1761367) (lf 3211529) (lf 16107044931)))) (node (node (node (node (lf 1122313) (lf 827488) (lf 1122313) (lf 1122313)) (lf 12416622741) (lf 66526963769431) (lf 3260709)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 53328528744465) (lf 125358554317000) (lf 130307900154029) (lf 119856968712216)) (node (lf 4094042157) (lf 16174948553) (lf 16577650871) (lf 16644333688))) (node (node (node (lf 3422724115) (lf 16644874360) (lf 3422724115) (lf 3422724115)) (lf 135801968418983) (lf 977398781112287384) (lf 3211577)) (node (lf 32437673615371) (lf 11658617006051033448476) (lf 6913024039) (lf 3309935)) (node (lf 1384611) (lf 14027399367) (lf 132506789224625) (lf 119857237147676)) (node (lf 1450033) (lf 133605361377491) (lf 1121531563521933496) (lf 117660227125306))) (node (node (lf 46731190542357) (lf 35737953443865) (lf 999920078253867210) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 12684992669) (lf 66528037642343) (lf 3506553)) (node (lf 15503532199) (lf 15772377291) (lf 134706483585203) (lf 786462)) (node (lf 32439284424723) (lf 6241820693) (lf 3162371) (lf 126456722931776))) (node (node (lf 47832447049751) (lf 136901614280857) (lf 121510733389981) (lf 3473751)) (node (lf 18144022470673) (lf 106115221553312) (lf 1925227) (lf 786448)) (node (lf 12416589993) (lf 1712331) (lf 136905641320629) (lf 14362001443)) (node (lf 8929043885775664726162) (lf 1540279456911376406) (lf 3277077) (lf 14362083414)))) (node (node (node (node (lf 13423149193) (lf 16107044960) (lf 13423149193) (lf 13423149193)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3211559)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 1089999767986790562) (lf 3195235)) (node (lf 10805805208) (lf 15503794375) (lf 8855504637150434525356) (lf 126454038577176)) (node (lf 11611234445) (lf 63227757764691) (lf 1693419988130267224) (lf 117659958689846))) (node (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 9076626847213796245654) (lf 1794139) (lf 3506491)) (node (lf 50031738707979) (lf 12953559227) (lf 128108608643239) (lf 3424627)) (node (lf 1482921) (lf 14564335817) (lf 132506722107568) (lf 128653330300956)) (node (lf 62126769446929) (lf 1089990970954121427) (lf 16443613405) (lf 15369453626))) (node (node (lf 99516071190675) (lf 94300641436780481642561560) (lf 999919527894007962) (lf 3162439)) (node (lf 6936696433977169445004) (lf 11806208974138999439392) (lf 136905372803303) (lf 3416479)) (node (lf 3288670247) (lf 5167996941) (lf 1108019665061036210) (lf 15704342558)) (node (lf 102816619602099) (lf 16443416787) (lf 3293443) (lf 136352327729216))) (node (node (lf 118207768879251) (lf 136901614182553) (lf 995415378645057692) (lf 3359067)) (node (lf 35736342749209) (lf 811075) (lf 130307900334251) (lf 16107044880)) (node (lf 15637749897) (lf 1663175) (lf 16712114357) (lf 786467)) (node (lf 4094074931) (lf 118211661586583) (lf 3522841) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5a426c5230df5 0x1b84302484f867e 0x3ac428c6470c0b 0x2156211871e90a7) (w 0x212440f84230e45 0x216605d80ea90af 0x20543b287c9020e 0x217602282a290b7)) (q (w 0xb94327c5eb0c9d 0x20fc42a881a90bf 0xb942f4864c90ab 0x28415148618c1a) (w 0x219636a86d290c7 0xb942d088678c96 0x21ae05d87ba90d3 0x183c2d185eb0db1))) (q (q (w 0x21be24c84ca90db 0x1a52438c42d062d 0x21d636988738daa 0x21e62d188778922) (w 0x1f0243dc1070921 0x1a4243ec80d0176 0x1b84367487f8c0a 0x179436985a29103)) (q (w 0x220e37086908da7 0x1bea31cc6e10c71 0x1b9a442c83b0722 0x1862443c7610722) (w 0x222609a865b0d1e 0x179c353488b8612 0x1a9e440862c8bcf 0x8f2440c35708ad)))) (q (q (q (w 0x5d427a488d848a 0xd961b2884e911f 0xa82307c5eb0c1d 0x119c3a0489183da) (w 0x1dc42c48939022 0x1d0244bc107112b 0xabc39b4899855e 0x62c3a6489b85c2)) (q (w 0x227e034823c913b 0x22861c881170921 0x1484451c5251075 0x229e05d80ec914b) (w 0x40c37b48a9820e 0x7c400548ab820e 0x1b6c31448ad825e 0x22be12782248c53))) (q (q (w 0x131619d84c509e5 0x22c619b833f0815 0x3ba431c2a910c5 0x7ca459c10100d6) (w 0x6842e448b5841e 0x18e432348b7833a 0x22ee28685389173 0x137c45ec15b0999)) (q (w 0x1f6c3cd87d70b16 0x15cc2b048bf8fbe 0x230e28685049183 0xb8c462c85101dd) (w 0x23261398148918f 0x232e16982c90f65 0x1752466c2c90545 0x1de400548cf8b26))))) (q (q (q (q (w 0x234e34c869691a3 0x235e24788d58c9a 0x123a2f2c5e50c61 0x1b8433f463190fe) (w 0x18fa46cc6910cff 0x1b7c31d48db8bd2 0x1a1246ec6070c77 0x1df400548db91b6)) (q (w 0x1dc63b8800a8efb 0x2a46fc7810015 0xc8c1c2476d8eda 0x17340d382f491c3) (w 0x9e446448e385a2 0x11d41a8845c9193 0x10a6214887091cb 0xb8a438c15b0369))) (q (q (w 0x1e1400548e791aa 0x1b843164785862e 0x23ae43385a291d3 0xa4a476c5970479) (w 0x17a431948ef83a2 0x23ce306822911e3 0x23d625584ad0b8d 0x182447bc6d50ce9)) (q (w 0x19c247dc3f711f3 0x23f636786718dc2 0x22247fc5e50c11 0x1da40054901808a) (w 0x240e0e082f48ed3 0x93c402490585a2 0x90a483c7cd0f3e 0x11d418b490982b6)))) (q (q (q (w 0x1e7c20b87b09217 0x19c4348490d8f46 0x18362f4860c921f 0x208a488c42f0b71) (w 0x244e3d187d1049e 0x4d431b86dd0c25 0x17a434b848e8c6f 0xae40e281488bd3)) (q (w 0x68c3db87fb0ef2 0x24560e081488d2f 0x185c0ee85dd0c55 0x1fec3bc81488bbb) (w 0x1de632983088c57 0x245e096812f0541 0x246625584ad0b91 0xbd2464c9171192))) (q (q (w 0x178c30d491785a2 0x81444445e3826a 0x16442ea461b8612 0xa84025800a9113) (w 0x16e248dc185054a 0x71448a491d8ae6 0xbc40cd82a0922b 0x12b42af491f8576)) (q (w 0xa8a491c4a71243 0x62c0da4925857e 0x24a60c58508924f 0x157a495c1c905e1) (w 0x1264283492d8ae6 0x24c636f8680925f 0x24d622389338ce6 0x111a49bc4990acd)))))) (q (q (q (q (q (w 0x15cc2da49398746 0x137c3fe493b8b0a 0x146429e493d9002 0x55c27184d0927f) (w 0x52448a89169283 0xbd23c0c7811032 0x3ba48ac2d10396 0x14843af491791f6)) (q (w 0x56c26849438ec2 0x251e1d1880c928b 0xabc39e4949907a 0xabc3e3494b8f82) (w 0x6840da494d8e86 0x3ba4a7c1c30a7a 0x12543af495190c2 0x2a440344958ec6))) (q (q (w 0x12b42ae49538e72 0xd042794955894e 0x21024abc53d0a76 0x1cf24acc5250a46) (w 0x256e3e0875d014e 0x257615c81df0541 0x257e25484ad0b6d 0x258619f83450a7d)) (q (w 0xd2e1cb84e10695 0x258e0ce81a90a11 0xa16144813f0509 0xa2609e8143050d) (w 0x18f435fc6d50d7d 0x1b8637086ba92cb 0xa0e09e81430505 0xd441bf84290809)))) (q (q (q (w 0x174c1dc807f08be 0x1af436f862e92cf 0x25a636785a48c5f 0x25ae2c9858f1079) (w 0x25ac3fe858d1005 0x83c10a82a292d7 0xb8445c829292db 0x25c636d85d692df)) (q (w 0x25ce09a80070c22 0x168a4bac4d50b41 0xddc29f49778846 0x1af636f86bc92f3) (w 0x15224bdc1b70a79 0x7a2f6c5ed0d76 0x164c40246bb868e 0x16243fe497d907e))) (q (q (w 0x1a4bec97d0b0e 0x16922ebc5d90bae 0xb822ecc2290d4e 0x93c393497f8552) (w 0xe5c18b4981849a 0x17ae2f586409307 0x25da320c3570a09 0x129c24e497784a6)) (q (w 0x93c17249858262 0x26262868506930f 0x15a44c5c2a90b95 0x263e28685c6931b) (w 0x208a4c8c24f0e9d 0x15324c9c7a30b16 0x161424e499583b2 0x165424e49978b0e))))) (q (q (q (q (w 0x11c4485449d8b22 0x10124ccc4571217 0x172a4cdc42900fe 0x15a42e5499d8426) (w 0x2686063845a933f 0x268e2e6821d0b8d 0xf0a4d2c1d90525 0x99c17849a787be)) (q (w 0x26ae27085389353 0x17324d6c1b70a7d 0x1b6c33749af87ce 0x15a42d1466f8ca6) (w 0x199e36d86669363 0x172a4d9c4d50b49 0x15f42e549b5857e 0x26e612987de936f))) (q (q (w 0x102a4ddc31f0995 0xf8418b49bd863a 0xdac4588407137f 0x270618e83849163) (w 0x13ca4e1c143039d 0x271629c853d02f6 0xa2a4e3c1a305b1 0x10742d149c9827a)) (q (w 0x27360e882a69397 0x2a4e7c17b0b75 0x85417a470b8e16 0x25c432949d185ee) (w 0x2a329c309000e 0x7b41214137826e 0x274e0f682a692e3 0x171a4eac2a90b99)))) (q (q (q (w 0x129c24d49d787c6 0x2766473848c8937 0x101a4edc3910921 0x11724eec3b70b1e) (w 0x15724efc47506aa 0x161448e49e187ce 0x278e1ab8384923b 0x27962da817d0b71)) (q (w 0x12322eec5dd0269 0x27a607589e790fe 0x27ae22f836708b5 0x159a4f6c06d01d5) (w 0x78411e49ef83da 0x27ce36f860693e3 0x3ba4fac8dd0529 0x27e611389f791fe))) (q (q (w 0xa9a475c8eb05c1 0x73429d45038a06 0x27f626f853e93f7 0x27fe1fb890f0921) (w 0x1a02500c11d05e5 0x112442c868193e6 0xe7432949f38176 0x161c2db4a03874a)) (q (w 0x281e26a853e940b 0xb942d28a09836e 0x8741504a0b84b6 0x21fc2484a0d8426) (w 0x3aa508c0ed141f 0x21dc2d24a13814e 0x23ea43bc4d70846 0x28564f6806d0832))))))) (q (q (q (q (q (q (w 0x285e24283230819 0x286622388d90919 0x1a142a386990d81 0x1784322866a9437) (w 0x141250ec007069e 0x23c433c4a1f8a26 0x23fe47f822691e3 0x21cc2464a2181d6)) (q (w 0x23e407746758cea 0x3aa511c3f510e7 0x23ec0754a0f941e 0x1332512c07711f7) (w 0x1572513c15909c6 0xaf45004a298af2 0x197632e83089457 0x18b2516c2d31401))) (q (q (w 0xe1c247462d9106 0x28be29885b49107 0x27fa518c5850ba9 0x19e2519c06f0232) (w 0x194431a46798d32 0xc641c383848c6b 0x28de31a822a946b 0x3b251cc3250709)) (q (w 0x144c18b4a3b90fe 0x28fe03b80ea947b 0x15bc32d868f0d91 0x23dc1fa4a418612) (w 0x12411e4a438d2a 0x13340b885ba948b 0x5642664a4789ce 0x15dc0f1855e9493)))) (q (q (q (w 0x195e32b83089497 0x223e265888f09a5 0x171a526c4df0b69 0x5d42784a4f8ae6) (w 0x15dc0f1856094a3 0x295605d844894a7 0x167a32dc65b0611 0xa642e44a5790ea)) (q (w 0x19be337830894b3 0x1a6434243a98752 0x1a6603b82268d0b 0xb8252dc4710b8d) (w 0xd342824a5d90ce 0x298615482f094bf 0xbc215ec2bd0545 0x135429d4a6382fa))) (q (q (w 0x299e1c3849094cb 0x14e2534c3230805 0x2841534a6b89be 0x126e098849a94db) (w 0x160a0fcc12f03f1 0x4c424f4583895a 0x7de09781f6893f 0x5720c6c12d0319)) (q (w 0x4bc0fd415d8256 0x131625484c483f7 0x7ca0fac12f03e9 0x12ac28f41f3825e) (w 0x13c625484f08a3f 0x13ca27ac4a909e9 0x120c47244f38952 0x22d609788b491cb))))) (q (q (q (q (w 0x23824a2c5951289 0x4c44cb48e1890a 0x1276098849c932f 0x29324f7c59113dd) (w 0x164c50b4a4d8b0e 0x25c62c88970942f 0x13720c1c1250305 0x12942b744dd8946)) (q (w 0xd3e17d834e8adf 0x7722b8c4a50ae1 0x49c0ed41dd824e 0x546091815083b7) (w 0x54a1d3c2fd074d 0xbe418d41538246 0x125e09484968637 0x22021a5c31f0695))) (q (q (w 0xafc46448818906 0x291e2c38a469193 0x2a50ec2fb1439 0xbf450147498e92) (w 0x246e09c891a9407 0x2162519c4191465 0x177c0034a6f81fa 0x17862f080068bbf)) (q (w 0x4d2003c5db000d 0x184c09a45db8c22 0x184e30a81348c23 0x4d230ac6170269) (w 0x195418441358c32 0xc2632c83088c2f 0x149a30cc6b30a4d 0x1adc29346558d62)))) (q (q (q (w 0x149e35785268cb3 0x17f2300c6df0c01 0x1ae42f945fd8daa 0x17fe32885fe8be7) (w 0x1a72301c6510c05 0x1b6c32f46518db6 0x187636d861c8cbf 0x1a7a293c6db0a4d)) (q (w 0x1b74308469d8dba 0x185e36e86168c23 0x184a34fc6cd0d41 0x1b3432b46138d9a) (w 0x17c635a85f08caf 0x1a334c6b50cd1 0x1ad430a40078d6a 0xc2635a83088c2b))) (q (q (w 0x19f2331c68f0cc5 0x1a3c2ef467d8d1e 0x196e347865a8bbf 0x1782313c6450c4d) (w 0x4ac00545e18c8a 0x4ee09d800a8257 0x2a098c1310015 0x4bc005412d825a)) (q (w 0x4e609c800a825f 0x2a322c7750015 0x1e4c005468f8f12 0x1abe3c8800a8d43) (w 0x2a358c72b0015 0x1e3400546b38f2e 0x2e374800a8d6b 0x125a004c0090291)))))) (q (q (q (q (q (w 0x127a0a4c4a105fe 0x5d42624497894e 0x13160808a14893f 0xa4a35bc3190709) (w 0x8bc45a46b98c76 0x1b5615782e08d9b 0x222a36dc36f0a79 0xfd226cc4d909b6)) (q (w 0x28e226dc5a311fa 0x1ae430346dd86a2 0x1b7e43285a48d73 0x2712374c0a9147d) (w 0xf744f0472b8a32 0x157c1ef85668eeb 0x1e361ac83848f13 0x1e462e581a90a3d))) (q (q (w 0xf023c9c5751499 0x13c1e047978092 0xb9443385a493c3 0x14e40db84d510cf) (w 0xe6c2b04a158a7a 0x7444464a7183a2 0x29861228a60911b 0xb82539c2a905e9)) (q (w 0x1bc26d4a758c9e 0x29de340844689b7 0x288253cc3591471 0xb242e54a7b83b2) (w 0x29fe03783f494fb 0x136a44fc1d1113d 0x3f451144db84a6 0x168a540c41d00da)))) (q (q (q (w 0x193c36782e1131a 0x1752541c67b0ce2 0x1aac26e4a858b2a 0xd5c22e46ab8c22) (w 0x21943238a0a950f 0x171a544c6090c0a 0x2a2e2be87918f22 0x14ea546c57d0b8d)) (q (w 0x15a42dc4a8f8a22 0x2a4e10e85cc9523 0x111254ac21d0b05 0x135429c4a1b9436) (w 0x171c54a85cc952f 0x2a6608989d8952b 0x13721d3c66f074d 0x11f418b416b82d6))) (q (q (w 0xf844eb466f88f6 0xb8254dca9513af 0xb4c17a4a9d8232 0x100c02483c4953f) (w 0x13842654aa18816 0x111a190c3210b26 0xcdc29c4aa38736 0xd0429d43378676)) (q (w 0x12642824aa58a7a 0x1694103856e954f 0x15e41d6855c8adf 0x15bc2cf4aa98b1e) (w 0x2aae2bd855e8adf 0x5ac2d14aad83c6 0x1a24236416b8b3e 0xd542824aaf8cae))))) (q (q (q (q (w 0x23542464ab18a1e 0x29d434d4ab385c2 0x2ade3108152956b 0x175252fc50d14bd) (w 0xcec2664ab98b1a 0xafc1524abb89a6 0x2afe2e182a2957b 0xa8a521ca430919)) (q (w 0xabc54c4ac1818a 0x54630e81509533 0xa94561c21103ed 0x18c40754ac5854e) (w 0xcfc1a288ba958f 0x15ec0f3855e9593 0x2b3602e80509597 0xf0e22e804d0785))) (q (q (w 0x1752437c58d10dd 0x9141704acf8b0e 0x11dc239831695a3 0x184c311818288e7) (w 0x2b4e28c85c68c47 0x90c120820f03f1 0x2b5e287850495ab 0x109e2158427062d)) (q (w 0xc5a215c4e50995 0x213a56cc4330862 0x115a427c3e106d6 0x258c2e643c38786) (w 0x28f42e64adb8a2a 0x2b76061845a947b 0x2b7e2bf82650b6d 0x17321aac355143d)))) (q (q (q (w 0x172a50fc515058e 0x1752570c57f0586 0x12c0fb4ae38902 0x27fa572c2a1054a) (w 0x90a573c10100da 0x9942dc4ae983d6 0x145416b85cc95d7 0x14ec0bb85ba95db)) (q (w 0x22ea577c50d09d6 0x14742e64af189aa 0x16cc25f82408a3b 0x15dc5754af38b0e) (w 0x6a42e54aeb8b0a 0x2bde03580ea95eb 0x2be61b7836908ad 0xc5a57dc8d30921))) (q (q (w 0x9c42dc4afd86d6 0x2c060f682a295ff 0x2c0e2bb81e70ac1 0x293a582c51b0b91) (w 0x157a583c3170a32 0xbc24f0c55d13c2 0xd3435b4b098576 0x19c433f83f3088a)) (q (w 0x2c2e0bd84f08d6f 0x2202586c3230995 0x213c2e34b0f87b6 0x2c4e28c8ad89623) (w 0xc6a58ac3510785 0x178450e8665060e 0x111c00980250076 0x961fa83f3088a)))))))) (q (q (q (q (q (q (q (w 0xd3a183c15f1115 0x15c2333c7790cce 0x2c5e2a3854d0402 0x2c5a58cc5150b91) (w 0xf7c4404b178292 0x106453f4b1b87ce 0x2a2e545831694ff 0x16d258ac3111629)) (q (w 0x2a3418b4b1d8b7e 0x8741514a8d9216 0x11cc22e4b1f8426 0xfcc009831a9643) (w 0xe8c012431b87ea 0x2c3e1f08b0e804b 0x10d4427831f0709 0x2c8e1ab8b0f0786))) (q (q (w 0x2c6e58d890b131d 0x2c962d2852d05c9 0x123256bc35315ad 0xc3423f487590ea) (w 0x19062868640964f 0x6e60dc81bd0bc5 0x89a0dec2bf0541 0x1dc0774b298a8a)) (q (w 0x1ade1d186b69657 0x117a596c367137d 0x14e2597c3bd018e 0xe5426f88e106d2) (w 0x2cce1a983849663 0x27024c1c3951305 0xd4c51c49c1872e 0x275c18b4b358616)))) (q (q (q (w 0x1a6a59bc50d1592 0xd644704b3990be 0xc2c18884349677 0x27ee27189fa967b) (w 0xa9a4ddc4e11375 0x19fc0124b3f83e2 0x9624686910ce2 0x196c3644b418a46)) (q (w 0x2d0e12289b08d93 0x12425a2c60f01dd 0xef456e4b47882e 0x2d2624285d495bb) (w 0x1245344b4b8b26 0xc8c2c984850816 0x2d3e0b784d0969b 0x2d461ef83e314d1))) (q (q (w 0x2d4e0268045142d 0x2d562658345111d 0xc6a52bca570921 0x2a5232fc7790cbe) (w 0x16ea5abc3110a32 0x2d662c384e704fe 0x1752215c31f0855 0x293c4e24b5b8906)) (q (w 0x147a5aec3170a32 0xe8c1fa4b5f8622 0x2d8e1d183f296c3 0x288a5b2c8ad0545) (w 0x2da60368b678746 0x2dae222893307f1 0x100a5b6c8db0529 0x1e325b7c3b7063a))))) (q (q (q (q (w 0x2dc618583391592 0x172a5b9c57f0b71 0x1ac4fc4b758afe 0x2de62bd85ca96ef) (w 0x14e25bdc57b0b91 0x16ea5bec31706de 0x16b429c4b7f84f6 0x17225c0c5190b8e)) (q (w 0x162c2ea4b83834e 0x2e1e0588446970b 0x223a5c4c58b0b75 0x124095488f8932) (w 0x119c164872c9717 0x96c59c8490971b 0xd8c1e9861a971f 0x35406981650332))) (q (q (w 0x186e12d87b087a7 0x142a5c8c18b054d 0x119c3d14b938932 0x108c12d8ab2972b) (w 0x2cc05b85e0972f 0x2d405c85de9733 0x2e6e2338a98816b 0x956155825505c1)) (q (w 0x2e761528211054d 0x2e7e3d585250f51 0x2e863d380090ed1 0x2e8e3d588bb0f59) (w 0x133a5d2c1b109a1 0x163424b8ba78362 0x258429287a9174a 0xce41a288bb0f56)))) (q (q (q (w 0x243c32f4ba5867e 0xe8c231846513b6 0x1d2c3d086eb020a 0x161c2c9879f1646) (w 0x1e943ce87a70ba6 0x21bc3d78327081e 0x148c3d485210f56 0xd1419c8ba50f5a)) (q (w 0x1194338865e9753 0x1e8434883a308c6 0x121424189db0f3e 0x1d2c37585d5020a) (w 0x1ebc29187a50f3a 0x1ea43d5886f1752 0x2e943d685230a42 0xce41a28327081e))) (q (q (w 0x1e7c01287a0974b 0x1e741c288e10906 0x17525d4c7a90ece 0x1bac0828ba90702) (w 0x21bc3d784f70e96 0x2e9419f840f0f52 0x25825d4c339068a 0x1eac29087ad0362)) (q (w 0xce41a284d11752 0x6c429f4ba98f52 0x125c29084cf0f5a 0xe243d64bab8f56) (w 0x286c2b5865f1176 0xc6c330869d0292 0x1114245868311ee 0x1e8435b83a30d22)))))) (q (q (q (q (q (w 0xd345d584f71646 0xe143d787b10f3e 0x174c2c685870b26 0x1e743d387a91752) (w 0xd14193840f0f4a 0x122e5d2833f0672 0x122c29185251745 0x122e3d1833f068a)) (q (w 0x2eac0d8858d09a1 0x1ea429087ad0a7e 0x2e8232fc7ab0a4a 0x172c090869d859a) (w 0x91404b89d70a36 0x3b430488650b4a 0x116c05080c3008a 0xf941f183db0f1a))) (q (q (w 0x10d421d8b3d07c2 0x1e8c08285d50b26 0x1bac3b4874b081e 0x7c26f87b109aa) (w 0x14943d4865f09c6 0x1eac24585210f5a 0x286e0e481b48d6f 0x1eb459e84df0cbd)) (q (w 0x121429287a90a42 0x2e82591c7ab0d6e 0x138c25f81e9129e 0x15842ae865f0ed2) (w 0x14943d485210f5a 0x286232fc5d30f56 0x1cb405d894f88ce 0x2e8416182d50f32)))) (q (q (q (w 0x14f4082851b0b96 0x134c27181b10dd6 0x1ebc24b83a30996 0xf841f183db0cbe) (w 0x1e7c3d08b23062e 0x1214241874b0f46 0x1eb43d486b70ba6 0x1e9c3d585210a4a)) (q (w 0x157232fc48b081e 0x2cda35bc3e307b6 0x2cda591c7a706a6 0x14225d1c7a70622) (w 0x143c29e8ba5835e 0x2c8c5d183171753 0x2c8e32f848b0f4e 0xe1447084830781))) (q (q (w 0x157c2ae8353009e 0x223c35b85ad062e 0x223e437858d0932 0x144c3cc82c90b99) (w 0x119c307872d114e 0x12445a0869b08c2 0x1e8c3758391020a 0x120c3a5879f0f42)) (q (w 0x1e741a9838511c2 0x148c3d484f70ece 0x172c5c687989747 0x2eae34d860f114e) (w 0x1bac08289db1682 0x1e8c3a587670f3a 0xf8427b84850f3e 0xc5c58787a107c6))))) (q (q (q (q (w 0x1ea444787af1746 0x1e9c245840f0a46 0x2d0659187ad0cbe 0x4140128bab13b5) (w 0x17542c9879f0f46 0x1e845a0874b0dd6 0xc5c1f083e3161e 0x103c3b3879d1746)) (q (w 0x1ea444787af09ee 0x197c59187ad0a46 0xa9232fc7a70916 0x263c1cc488f8316) (w 0x1e9c32f884f0916 0x1ada1ccc3e30622 0x229c3cc4b238932 0x276c34d89290c1e))) (q (q (w 0xdb43d686eb020a 0x1e9c18b8365072a 0x1d2c32f848b081e 0x1da21b2c7a30732) (w 0xd5c440845d009a 0x1e9c32f884f0906 0xe641b287a08733 0x15841088ba086cb)) (q (w 0xe664a084cb092e 0xb541668121012d 0x1a400f8ba1042a 0xe8c26783f502ae) (w 0x10ec3cf87af092e 0xe642c385930b1a 0x275c2e585310a36 0xf9429287a9109e)))) (q (q (q (w 0xe5418b83db07c6 0x1a4433887a70916 0x103c37581050922 0x1eb432f83870f46) (w 0x1d2c1b287ab0a42 0x2d061bb84568733 0xf6c1cc87a10906 0x1eb42458395062e)) (q (w 0x213c1b287ab0a42 0xf021b2c7a70cbe 0x1634591439987b6 0x1cb423e8b5c8cbf) (w 0x120c3d187a11736 0x6dc0e485d50f36 0x24a429e89970f32 0xe542878985138a))) (q (q (w 0x1ea429187ad15ae 0x2c8e1a983110f4e 0xaa423085690ba1 0x1af414a84470a8e) (w 0x19ec33985eb1262 0x1e8405d8b630746 0x6043cc85d50906 0x24a424984c70f5e)) (q (w 0xc642828aa70a12 0x131e3a583230f3e 0x24d65b183a31269 0x2c8c1a98513098d) (w 0x131e1b2840f0916 0x11ba591c90f10f5 0x1d43458859020e 0x9c1a78a1d0cd2))))))) (q (q (q (q (q (q (w 0x24d4225829506ba 0xb4c3cc879b0176 0xe8c3b380d10592 0x24c433d85eb0c1e) (w 0x19a61548b630ce6 0x1cb40548b951269 0x172c3b480330cd2 0xd9418c840f0f3e)) (q (w 0xf8c1f083c909ee 0x131c18b8b0f0f42 0xf263d787a70916 0x1ea42918b370f59) (w 0xd941e483230cd3 0xf263a587a7098e 0xc5c1e4865f0cd1 0xf2624587a7098e))) (q (q (w 0x115a263c37f06c9 0x131c22bc45d009a 0x1e9c48584830ed2 0x29ac21a44c78916) (w 0xf84427831706de 0x14843d6848b0f4e 0x1eac29287a90646 0x2cf2334c3650792)) (q (w 0x1eac29287a90646 0x172a49ac3650792 0x146c5d08a1d85aa 0x1eba5aec4670e5a) (w 0x1a443388b630d6e 0x138c25e8b5d091a 0xb8c0db853f0982 0x14843d68319081e)))) (q (q (q (w 0x14943d483230f3e 0x1e841b283c90f56 0x12f61f18669098e 0x7440f882930f31) (w 0x1ebc220858d0ac2 0x234c5b183f3091a 0x191c32686390ce2 0xb8c25e897a96bb)) (q (w 0xc6420787a316ba 0xc8c3cf85210f5a 0x1eac29287a90ed2 0x131c3d083650792) (w 0x122c18b83db07c6 0xe0c2ea44bd8f4e 0x13060e4853f0982 0xc5c1f186690b95))) (q (q (w 0xaa4245c7a70916 0x1ea4260879b097a 0x1eac29087ad0a4a 0x1e8a25ec3650792) (w 0x13043cd84bd020e 0x1eb41b289350e96 0x1eac29287a90a42 0x72454f44bd8792)) (q (w 0x46c088879b0e5a 0x19c4348849101e6 0x1bac55c87af16c6 0x103c1c383790f46) (w 0x1e7c29087ad0632 0x1eac29287a90646 0x131c3d083650792 0x16dc10a848a86cb))))) (q (q (q (q (w 0x29ac2c385190afe 0x14fc0e181c71742 0x12f429287a909be 0x1eac29087ad06ca) (w 0x1b448b43658792 0x122e0ab84cc8793 0x174c1f083db08b5 0x1306230848c897b)) (q (w 0x1662263c3db0f2d 0x1112334c49b0aca 0x2366246879791b2 0x245e225893307e5) (w 0x172a49ac1e70541 0xc3421d4b5d88c2 0x1b242b744398872 0x1b2613982f28877))) (q (q (w 0x7c41514b958596 0x161c2c9890c9747 0x38c01f80e69757 0x2ebe0ba815c975b) (w 0x2ec60f385770abd 0xa825d9c1570369 0x14f25dac2a50096 0x9e45d04bb78346)) (q (w 0x2a40764bb984e6 0x239418f83169777 0x15441ef8582977b 0x2f0615482e2977f) (w 0x116a5e1c1110e51 0xe5c1c24bc59216 0x2f2610981f6978f 0x9142a3862f0451)))) (q (q (q (w 0x18be2da85bb0ad2 0x2f2e2018b8b0815 0x134c26a814b0bb1 0x70c4ab4bcd8996) (w 0xce45e24bcf827a 0x4ba5e8c40d080e 0xf7457e4bd3808e 0x7ca5eac45f08ba)) (q (w 0x2f5e2b3855d0426 0x159a5ecc3b70acd 0x2f6e1db855d0426 0xedc5ed81f30acd) (w 0x2f760ad824097b7 0x2f7e157810f05c5 0x13425f0c4790e71 0xe443794be3868a))) (q (q (w 0x2f9e19184d297cb 0x11fa5f4c4790e69 0x2fae2e585c906de 0x20da5f6c1d90a95) (w 0x7641124bef92be 0x12a4586882697e3 0x84c2e44bf3894e 0xbfc250897297eb)) (q (w 0x2fe619184d097ef 0x17324cec2111339 0x15844104bfb833a 0xc5c1d88bc497fb) (w 0x2ffe26f84cc8763 0xc92600c33b0649 0x15406943258672 0x13a429c40558156)))))) (q (q (q (q (q (w 0x1574027812e9807 0x30162c285730abe 0x301e28383690a15 0x1bba604c07707e9) (w 0x302e3e8874f020a 0x1f143b080a70e81 0x303e0bb85b6981b 0x27e2608c5110a0d)) (q (w 0x6740c64c1380ee 0x4ac0da4c15836a 0x1db260cc12d182f 0x11842e6476d8012) (w 0x30765da8c169837 0x307260fc0091831 0xf741e24c21830a 0x243a44c2388a2))) (q (q (w 0xf9c2c14c258eb6 0x1dc2613c5cd0b92 0x1f540c28c298012 0x30a63ea8c289857) (w 0xa8a43ac8750b45 0x117a616c2a7033a 0x12642694c2f809e 0x30ce24c84cc9863)) (q (w 0x6d261ac2150541 0x134a61bc17702e2 0xb1c5724c398632 0x30f61ee83c09877) (w 0x6844d7c9af0b05 0x2bd42e34c3f916e 0x12ac23f85c695eb 0x31062568313062a)))) (q (q (q (w 0x141a621c51b179d 0x311e0c38c458a2a 0x21da61ac20f1869 0x1cba43bc1170722) (w 0x1cb2624c7bb08ce 0x143429d4c4b88ce 0x313e2b985c8989b 0x1aa233ac67516c1)) (q (w 0xafc17a46a98c3a 0x314e15c82f298a3 0x62c62ac36f0a3d 0x30d462bc5cb0b92) (w 0x79414f4c598432 0x7040e280090572 0x10643e8429f835e 0x31760c5850a98b7))) (q (q (w 0x307a334c58d0cd1 0x317e15d82b9186e 0xbda630c18b186d 0x163424d4c6384f6) (w 0x2ed42b285610316 0x172a632cba3009a 0x86462ac5c918aa 0xae462c82f298cf)) (q (w 0x30f62288c3c98b3 0x31a62af85650b1e 0x904635cbd30475 0x70c6124c6d8ba6) (w 0xf9c57e4c6f838e 0x31c616382a095fb 0x31ce292815b0eb9 0x2614608c1871821))))) (q (q (q (q (w 0x31d60f781e10012 0x16dc2dc834514a1 0x31de0bb853a94a3 0x31e60d081a70369) (w 0x31ee09e818d186d 0x2d4263ec2bf05e1 0x2d462c98983090a 0x2a4e2868a93131d)) (q (w 0x2bf62e48afd0b99 0x2a9263fc4df0a75 0x295a640c51b0386 0x15a45a88753082e) (w 0x2a342e3876512ae 0x260c1ca838708e2 0x14ec26a87570eb6 0x13f44b1875e94af))) (q (q (w 0x19fc14a8449069a 0x123c34d86910bd6 0x295c3aa84670162 0x4f4373810f0eae) (w 0x1ca40d182a9070e 0xb1c3a6874f05ae 0x146c6408afd05a2 0xb0c2e4410f8eb6)) (q (w 0x14943ae4a578afe 0xf84641ca4d16a3 0x1d543af843f08fe 0x14fc274890b0cde) (w 0x2b841b7857f0eb6 0x320a642ca570a1a 0x2d42641c75b109e 0x2ce42464c878b0e)))) (q (q (q (w 0x9d4383874f0232 0x16dc2078ad9048a 0x15fc3ad8c870b6a 0x14cc3ab8b3988c2) (w 0x1d7c6418c85036e 0x2b8452b836f0a1a 0x16fc63b4c838afe 0x31de27589e50b76)) (q (w 0x321627581770a7d 0x14e2644c75b109e 0x213c64485b70b7e 0x31de275875b18ee) (w 0x3134644c5250ebd 0x161c3ae8c6f1917 0x31de2758c77191b 0x161c3ae84eb1915))) (q (q (w 0x324613d8c7c991f 0x3222647cc6f191d 0xe1c29f4c93931e 0x19344698491192b) (w 0x1d3c383811905c2 0x9ec13f81770552 0x13ac2db85cb048a 0xe1c29c4c97881e)) (q (w 0x326632688d30922 0x326417181b70a75 0xaa416487290226 0x258418b4c998b9a) (w 0x326428c8c6f0eb6 0x323c64b857d081e 0x31f264cc4eb18ee 0x16c464c874f039a))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c6478c77192e 0x325e4c1853e8b63 0x27942dd857d02ee 0x30942758c8f0b62) (w 0x2d422d8c75b1906 0x1d7c24b8171099a 0x15cc2758aef0b76 0x320e275813f191a)) (q (w 0x322a646c26f1711 0x29342de875d02ee 0x1d7a641c4eb1906 0x8542e4850d190e) (w 0x321e2bf85b50b7a 0x15c1978419074d 0x123c24681d906c6 0x2e1c02a80d501a6))) (q (q (w 0x19fc30088d30526 0x191c324864d0c72 0x1ca415780b105c2 0x1184485866f0eaa) (w 0x1d2c3ab81190b96 0x9dc132874f0e0e 0x1d6c122821504ea 0x13a42bf87590ea2)) (q (w 0x15e28685c880ab 0xa4c2a682a9092a 0x1a1c34185eb0d7e 0x1ca41d180b1170e) (w 0x1184485866f0eaa 0x125664987630eb6 0x1252645c5310b8d 0x1d2c3a9876303b2)))) (q (q (q (w 0x16e42c585890b0a 0x1d7464384e900aa 0x320c612857f149a 0x324a02ac5b10e9a) (w 0x125626f875d0b5a 0xb343a7897b1735 0x1ca418b85190b92 0x19bc42783e10eaa)) (q (w 0x30943ab84951216 0x1d6c27584e90b5a 0x15420785b10e9a 0x16c62e28538892b) (w 0x1d5c29f81b71671 0x213c45d875f0a32 0x15fc2d885c90eb6 0x30922d8c75b109e))) (q (q (w 0x125402a85b118ee 0x25ee637853e8b63 0x1d5c08d88e70921 0x103c3ad8afd0552) (w 0x1b9c3a7833f070e 0x25ec0db81cd0a6a 0x16dc2c5874a91cf 0x193c1708245049a)) (q (w 0x2ce608c84910d36 0x9ec5a8ca0516a1 0x172c1548b390e9e 0xc5c38387570afa) (w 0x313428c875f15b2 0x103c3ad88e70a76 0x30944bd833f070e 0x1562d8849500aa))))) (q (q (q (q (w 0x2d42473c57f0b8d 0x263c3af85cb042a 0x12542d880550afe 0x12560db885e80ab) (w 0x16c61a2833910dd 0x217e1a98513154d 0x1d224bdc4e70999 0x217c18b8a29076a)) (q (w 0x12642c6875b063e 0x136e20e84da90bf 0x15742af804f0e91 0x28a624c857b0b1a) (w 0x3092087c10f0a79 0x134c0ba8a29030e 0x217c43784990b1a 0x2ce628a8c249453))) (q (q (w 0x1634269817503d2 0x28a4283885f10de 0x2ce25a8c7490932 0x141c5a8855f0af6) (w 0x21bc26981751452 0x217e2c6849910be 0x28a633782d70ba1 0x2ce620b841d0e31)) (q (w 0x2ce439384191045 0x1fdc211871496a3 0x71413382f698ef 0x321e62d87cc9907) (w 0x84c2ab804f03f1 0x2d4463b88048aaf 0x207420c872096a3 0x1c9420c8820991f)))) (q (q (q (w 0x326624d85669927 0x326e0e082d105e1 0x7e264ec1c11849 0x7e6120823b008e) (w 0x173464fc3710059 0x9d46124ca181ce 0x217c3b14ca384f6 0x2f662c78bd8994b)) (q (w 0xa8a57bc0f515ed 0x2f4c1514ca783ca 0x189e313866a9953 0x1d5a335c33d003d) (w 0x22ae45586e70236 0x27a655c581062d 0x27e27983450692 0x32b61858311086d))) (q (q (w 0x12724cbc4a7132d 0xfec263449d894e 0x131e0268c2287f7 0x2b7a586c5931619) (w 0x161c2154adf8b16 0x2ee61348bb88857 0x2e52605c8ab1815 0x16545d54b95823a)) (q (w 0x2ce659c8c769757 0x294a496c5851259 0x12145344a538b16 0x296e2bc8a5a94d3) (w 0x4ba4e0c4851381 0xe5c6014c238012 0x310e0a28c429807 0x2dba5b8c33f16e1)))))) (q (q (q (q (q (w 0x163c5ed4b6f890a 0x4a60948bf697b7 0x2b9a1d3c2fd074d 0xbec3334ae78832) (w 0x2fde0a18c588ccf 0x28a24afc95f14a1 0xc2c36e4a29828a 0x136625184d88dbb)) (q (w 0x278a528c59314d1 0x16145d849e38906 0x2ec62c98be694d3 0x31925b7c58f16dd) (w 0x5145e74be783e2 0x1b7624186dc979f 0x147a5cbc119172d 0x1efc3b64c598342))) (q (q (w 0x319616682f28edb 0x31de13082cd05e1 0x32be0da81a10319 0x32c660f826105e1) (w 0x32ce25484ab0a75 0x6a40ce8871179d 0x56c0aa8956996b 0x32e62b985b6996f)) (q (w 0x257a65dc57312bd 0x30a24afc58b02b6 0x32f60f181ef0272 0x257e2c5895f0481) (w 0x13d62668abb09e9 0x2aee26a83191289 0x306a65fc77513c1 0x16da660c1a3034e)))) (q (q (q (w 0x84c11e4cc3843a 0x2f72662c58b0b6e 0x243594bdd8b2a 0x2d843fb4cc7906e) (w 0x332e4108cc9900e 0x43a666c18b1839 0xae460f410f8a36 0xddc2824ccf8576)) (q (w 0x334e2868cd18a7a 0x14ea4d4c1cd1351 0x146c29d4cd589fe 0x336628d85cc99af) (w 0x2c1266dc3a30a8d 0x4c266ec51b135e 0x308a66fc4a70012 0x240954ce183be))) (q (q (w 0x2c260e08b0899c7 0xbc2321c6150c85 0x339e13d8ce5838a 0x33a65da80cb0549) (w 0xa8a675c06d16c1 0x117a617c0c7185e 0x28c2f04ced8906 0xe4424740a3814a)) (q (w 0x33be2c885608bc3 0x319a678c1850369 0x10745b04c678286 0x309c5af858299e7) (w 0xe4443c4b5f98aa 0x33de2298ce899eb 0x8ea476c08311d9 0x33ee2ca8cf982b6))))) (q (q (q (q (w 0x1d7267ec1c51765 0x31c60b4cff8a46 0x340e2c78ae29a03 0x33f2682c58f1691) (w 0x1bc2ec4cfd8316 0x89a2ecc253083a 0x30dc66f4d0783b2 0x9bc66f4d09986a)) (q (w 0xb0c1514d0b84ca 0x1c74004870a9a1b 0x20ac00486b48e3b 0x9b40aa82409a1f) (w 0x6145da4d118ba6 0x3456004812c9a27 0x1cda68bcafd0a79 0x3b44538d19814e))) (q (q (w 0x4ac0968a1a9a37 0x166c5f78a1b8012 0x347649582cd05a2 0x262468fc5251a1d) (w 0xb4466f812d0d1e 0x7246594d21859a 0x34742c38d209a47 0x348c0044d1d9256)) (q (w 0x24ac16682d11a3a 0x32e62c28cb89a3b 0x1704690cad90b79 0x47c29f83950a76) (w 0x24ac631814105a6 0x347668e84eb039a 0x1f0268cc0bb1a31 0x146c50d4d258a4a)))) (q (q (q (w 0x347413d82750956 0x349e15f85c89437 0x9d40e48cb3183d 0x6d2694cd1d04f6) (w 0x2c12695c14b0302 0x72c68e853b0b5e 0x286e50d8d2905a2 0x347638a8b770f3d)) (q (w 0x34a603b806b0e29 0x1ac446f84670ef9 0x2446f4d2d8012 0x2c405d87289a5f) (w 0x34ce054872e9a63 0x1eda69ac17102b9 0x34de387874d00da 0x34a4386806d0f3d))) (q (q (w 0x3f408086f69a53 0x34be40c8d2e9a73 0x34ee41380090d1d 0x1e6269ec0090d41) (w 0x163c2c887b700ee 0x12041db8bd09a7f 0x21b64368af697a3 0x2bda6a0c0770451)) (q (w 0x6246224d43814e 0x35160c48890988b 0xb826a3c851147d 0x60a6a4c24d01fe) (w 0x352e14882930046 0x207a5bfc4e716fd 0x353e40e8d4d8a42 0x2a4a67cc5d319f1))))))) (q (q (q (q (q (q (w 0xe8c5f64d5188c2 0x354e23c85ca97db 0x16d26aac7f50e6a 0x6d26abc4ad0952) (w 0x33ba6acc2a1045a 0x50c4e44cef83da 0x2db65b684489393 0x16940b4800f12e5)) (q (w 0x2194172808f07ee 0x1a5432785ff0ce2 0x1234156869b0d22 0x17f434a4973972e) (w 0x16c1b0808d0922 0x175c34685f508da 0x2dc05980bb1732 0x18142fd468d814e))) (q (q (w 0x1a34007808f01de 0x2a0c1fa83f7079a 0x1dec036897308c2 0x2dc05d88090fc6) (w 0x232059c0ff0166 0x23ac325820d0bfa 0x1b405982ab04aa 0x3fc05d87f5100e)) (q (w 0x90a059c08b1672 0x18e4075806911de 0xa2c32381710c0a 0x174c0fe82ab04aa) (w 0xb6c045828501fe 0x23be30280ec8d1b 0x356e17089738c8e 0x26c42e54d5d81fe)))) (q (q (q (w 0x3b24d8c24508c2 0x28ec2464d5f8c1e 0x1b626b1c0ff1ac3 0xaa46b189b11abe) (w 0x181407549b181fe 0x1fdc4d88d5c9ac7 0x914059808b1672 0x1dfc1c58a0e9363)) (q (w 0x17c430a83090032 0xabc156805b0bee 0xcd4007803905fa 0xb94251816907b2) (w 0x2341fa83f705c2 0x191c2d285a3011e 0x181443285fd11ee 0x26c403689ed0c12))) (q (q (w 0x91459c80b30d1a 0x3e07f808b0b36 0x663cf8d2914f5 0xe63ff85211001) (w 0x31e2059caed0a36 0x2d445c745f182b6 0x185638a87f7100a 0x18aa346c25b1539)) (q (w 0x150c0fc49b183c6 0x2e3e0608ca6953b 0x446a5813302a5 0x23a468381d917e2) (w 0x440a941338c72 0x94412485e29a97 0x357606088d084a3 0xa5a6b2c45711a1))))) (q (q (q (q (w 0x135c3fe4d678302 0x35a6485888089af 0x54a6b5c4990ff9 0x442ed861d8c3a) (w 0x35be0c3892e9adb 0x3b26b8c35708ad 0x137c5024d739732 0x25ee0ab897a9aeb)) (q (w 0x70c3154d778932 0xd4c2844d79838e 0x4ca6bec50f1af7 0x8c2ef86210c4a) (w 0x189608387f68267 0xa4401d80110265 0x18e46838bf10526 0x764170864711d2))) (q (q (w 0x54c35484dc8023 0x159c3c483c08077 0x1aa6061845e8267 0x1c5403483bd1599) (w 0x2b3645980ef11a2 0xbdc16782790c55 0x35fe08e8b9505ea 0x34726c0c18d1765)) (q (w 0x7641788d7f048a 0x360e3db879f1006 0x2e540e281c10c55 0x1cd438a8d7f9afe) (w 0x1cd26c2c0fb0202 0x3f407b8715172a 0x7140e086f30c56 0x15dc13a85b89b0f)))) (q (q (q (w 0x1fdc5a88cf49b13 0x362e03985d699eb 0x3636108820f1255 0x1ffc3fe896b1865) (w 0x5bc40085210a46 0x363e2a181c702f6 0x364616a82d70c55 0x20026c9c4610bc1)) (q (w 0x241c0df8cb909d6 0x1f3417082e3048a 0x2b3656687f69b2b 0x1fd26cbc4e31899) (w 0x23bc566c0bb159a 0x36446ca86470c0a 0x200206cc79f01b2 0x16142dc8c4f1626))) (q (q (w 0x91448381bf0ae6 0x1f343fd82e105c6 0x23bc0508acc9627 0x36458986470c0a) (w 0x1ff206cc6f30f3e 0x24c3ff85250696 0x87c286866f012a 0x1940e785cb0b92)) (q (w 0x2b363fd81430af6 0x2c4e1c888d705c9 0x1734400890708c2 0x18ac0d381c3189e) (w 0x1bcc0db8d8f159a 0x34d2566c7cd0fee 0x34d62868caf0696 0x34d440081bf1625)))))) (q (q (q (q (q (w 0x19bc12280950126 0x172c2e4821f08c2 0x1bcc3fd857b00ca 0x2a9433740938fee) (w 0x146c6cac5cd012b 0x1ff428a8d6e9b33 0x200429085230ffe 0x1ff26b7c7fb1b32)) (q (w 0x1ffc657852502ae 0x1fec6ca8d9b8a1a 0x36761c184d29b2b 0x25ac55c81570932) (w 0x148429187ff0ffa 0x18ac6ca8d9f9002 0xaa456680931ade 0x150c3e687b701b2))) (q (q (w 0x3662b489748127 0x1582049c0930ea5 0x191c4b5867f1546 0x1ffc17280bb0a4a) (w 0x11e428682450fea 0x172c2e4821f08c2 0x70c315857b00ca 0x363c6c881b70a86)) (q (w 0x6960d280de9547 0x4cc026862b00ba 0x2d6c24c85671556 0x148c3ff87fd12d6) (w 0x364455188010a42 0x260a551c5431b1e 0x2a9433785c70af2 0x367c3fd8d9b0a7a)))) (q (q (q (w 0xd0c29f4acd8a86 0x258469a8d9f8692 0x25ac24c8aaa9a6b 0x200428f85230ffa) (w 0x87c337847d1a6a 0x15ec03285cb0b92 0x2b346c88d6f0c56 0x150c3db87fb1546)) (q (w 0x24e3a987cd0126 0x1aee04d86bb012d 0xb8a551c2150436 0x6dc05382af12e6) (w 0x1d4c04987350f9a 0x2a944854d358f6e 0x263c1b5853c9b43 0x16e424d8ad90a1a))) (q (q (w 0x15cc496858509be 0x1fec12289071972 0x1cd405382af1ab6 0x241a6adc7cd0f6e) (w 0x1ff41708499125a 0x148429186470ffe 0x15826d1c7cd11de 0x368c4004da5889a)) (q (w 0x29c3e682af1ab6 0x1d4c04987b70e6a 0x363c6c840939a6a 0x15cc4bb88049a6b) (w 0x11e469a85cb0ad2 0x181443288590fea 0x1fdc17286470c96 0x34d63cf81b7049a))))) (q (q (q (q (w 0xb7c323860515ed 0x34d439a82af014e 0x1e7c1268753036e 0x34d65668d9085bf) (w 0x12340eb841f074d 0x17943488447044e 0x1824302835b1262 0x21644f98ac70c0e)) (q (w 0x19bc3fa83270176 0x15ec2e5846108f2 0x1fe45668d6f0c56 0x34d42a187b70ff6) (w 0x1c541268d290fee 0x18aa0ebc79f0f9a 0x75a1d3cacd1ade 0x1c543a98d2905be))) (q (q (w 0x75e3db87cd0126 0x2bdc30286471a91 0x75c39a82af014e 0x1e7c3db80930e2a) (w 0x1ffa049c7530f9a 0x148c4008c4d0a4a 0x75e0ab81750ffa 0x18aa16fc5230ff9)) (q (w 0x2e1a20fcd9116f2 0x35ac3ff4acd88ce 0x241a69ac5210a46 0x443fe8483159e) (w 0x1ddc3f085210a46 0x46401879f0f9a 0x1ffc27dc4fb0a91 0x18ac2e58a930ad2)))) (q (q (q (w 0x20040e181c71b22 0xa4405d87f50022 0x191c31c86e10526 0x200c0ec87cd05c6) (w 0x356e3a981b70f3e 0x35b21e7c3cf0ae1 0x22bc68384b302c6 0x1fe440289070b42)) (q (w 0x1e7c40181d90eee 0x15c63e682ab055a 0x18ac2908aed0ffd 0x25f4266817b127a) (w 0x124c0a584b70ffa 0x2dc07644b78b36 0x4a603880730252 0x12dc5f8822b0496))) (q (q (w 0x15a42a485710afe 0x23a437088651316 0x764323864b0c0a 0xaac156879f1006) (w 0x4a4115493d8f9a 0x23a43708549096e 0x4a640181d90c0a 0x16ec379840f13b5)) (q (w 0x1fdc0e3817b1002 0x70c5768038896f 0x35ae291897c9317 0x18ac0e384b71002) (w 0x15fc09486911316 0x93c12585cb0ad2 0x24f41728245120e 0xab415481b70f3e)))))))) (q (q (q (q (q (q (q (w 0x356c3a987cd0556 0x36642bf862a8253 0x364440089071aaa 0x52c0eb801117e2) (w 0x2ec0c087f5036a 0x23a431c88ef0522 0x1e7c40181d90ff6 0x6fc379401181a2)) (q (w 0x171c6c88d9b1002 0x13ac29d41d78b96 0x18aa25bcd910b82 0x1fec25b8d991b2a) (w 0x2d6431544b78afe 0x21ec576840f11df 0x148c29787ff0ffa 0x14943fe493d8a42))) (q (q (w 0x24f425b88009aab 0xb8c48381d70afe 0x44323869105c2 0x463fb87cd0f6e) (w 0x1ffc3fe842b1479 0x15f440085210a46 0x15242b88493096e 0x1b8443285cb0ad2)) (q (w 0x1fec323864b11d2 0x1edc3cf880303b2 0xe5c29f41d78552 0x149418b87fd09c2) (w 0x143431587ff0b02 0x12de3fd8d9b0a32 0x1a9436781490bd9 0xb9429681b90b42)))) (q (q (q (w 0x1ddc3fc8805120e 0x14b629185210f9a 0x14b456c857f11dd 0x148c3ff87fd0a26) (w 0x2cc25b88010a42 0x1e7c40181d90ff6 0x172c2e685690f6e 0x4415582a903ae)) (q (w 0x16ea059c7b70f9a 0x9fc28c84eb15b2 0x1edc09480b283af 0x2002059c0930ea6) (w 0x2b6443d85190a5e 0x171c2dc87f7081e 0x146c31544b78ff6 0x75e3fd81d70a5b))) (q (q (w 0x18fc2b8c60d01d9 0x1a960ec82930bdb 0xabc053879f1006 0x21ee3db87cd0e6a) (w 0x2ce04987530166 0x4a44c58d8f083d 0x18e414980a70e6a 0x1f340db82e30c8e)) (q (w 0x34ac14841298ea6 0x191c4748639115e 0x1edc402890705c2 0x23be0e887cd0f3e) (w 0x13c4008d350ab9 0x172c16a81f303ae 0x23bc2b98585149e 0x161425b40118022))))) (q (q (q (q (w 0xb8c12289070ae6 0x18e4469864705c2 0x21ec05382930c7e 0x1edc09480110e6a) (w 0x2cc0e887530f9a 0x39464f85d08023 0x12c02081430426 0x327a094c1fb03ea)) (q (w 0x12c02080e50356 0x15542a9855717ae 0x1cd409485cb0b9a 0x2cc00882a9055e) (w 0x200a008c7cd0f6e 0x1edc0e881d90126 0x93468e40938f3e 0x1f343cf80110e2a))) (q (q (w 0x229a008c0930ea6 0x2ec149863f0c1a 0x2ce3a984790fea 0x1834094c0a701d9) (w 0x1cd405382930c7e 0x25ca059c7530166 0xe8421241d78176 0x24c43488447091a)) (q (w 0x200c45386070c0a 0x10cc09a867d123a 0x914483824f0496 0x22c3cf87770ff2) (w 0x7ee3e680bb064e 0x6e433681bb0725 0x196c32e8617026a 0x123424783cb06b6)))) (q (q (q (w 0x24c43488a55088e 0xb9445386070c0a 0x1fdc05d81d703f6 0x11e433787f5064e) (w 0xab415782ab0e6a 0x1fec3fc87e10166 0x11843a987cd0eee 0xab41e583068167)) (q (w 0xd6c2238223091a 0x1a446a4825505ca 0x75c56389310bca 0x27cc30386090c0a) (w 0xc9c3fb80bb10b2 0x1f8423c866f0fea 0x11843bb87fb0ff2 0x1ae46a141b9849a))) (q (q (w 0x6e439a82af014e 0x4405987151a52 0x1f343cf87b70126 0x1f343a986250ea6) (w 0x24e0508d668023 0x282a059c569131d 0x15cc2e541b9870e 0x191c31c89a483af)) (q (w 0x276c3168d0683f7 0x34a45a8880304a6 0x1e7c6bf841f0e2a 0x20040e081c5100a) (w 0x1fdc6c386f30392 0xc1e30788a68447 0xe4e233848f0d36 0xf0c1b483570a3d)))))) (q (q (q (q (q (w 0x15ec2c083930fea 0x1fdc1c885cb0b9a 0xb3411187351002 0x361c0e081c50c56) (w 0x1fd21c9c1c90de6 0x11e438a8d2914de 0x14843ff43a19afe 0xe8409487348797)) (q (w 0xe86247869b0c1e 0x1fdc1c8839308c2 0x361c0e488010de6 0xe4e00887b70ea6) (w 0x31ea20fc2190b95 0x33d2212c17d189a 0x18ac2128801133e 0x91414486f3083e))) (q (q (w 0x20141698d7f05e2 0xa2600887f71b0a 0x107e166841f05e1 0x366c34d88830a79) (w 0x1edc05384671abe 0x15566cd85c6896f 0x17045df8b410a79 0x175425b87f50aaa)) (q (w 0xb4431587f71b0a 0x1a6c5f2848e8aab 0x174623385579abe 0x3592312c0a70fee) (w 0x18b629087ff06ae 0x1fdc6c286250fea 0x1cd420f85551002 0x1edc00883930512)))) (q (q (q (w 0x14b6212852c8aab 0x189631585150795 0x9e438a8b5110d9 0x15a429688010c4a) (w 0x20143cf85cb0b9a 0xa2439a80a7083e 0x4417882450f6e 0x15561c98555083f)) (q (w 0x19b634d85eb1349 0x1fd22aac5550ea5 0x1fec55284b71216 0x361405385568cfb) (w 0x1cd433e88010fee 0xb4416985c50c56 0x11841c987b7059a 0x443fb8d850aaa))) (q (q (w 0x350c5f487f48aaf 0x123434d860f10b2 0x1e7c38a8d2916a2 0x345a33ec7f708c2) (w 0x1fec28d8777954a 0x168455c84d690db 0x17244328569135e 0x18941c8848f0d2a)) (q (w 0x18ac379886d1002 0x91433e827304f2 0x1edc6c2855705e2 0x155423083930022) (w 0xe4e3a988050fee 0x1fd42338a3b091d 0x88c39a80a70906 0x1bcc3fb83910ea6))))) (q (q (q (q (w 0xbcc07981c91002 0x18ac16685cb0432 0x1782111c1c1038a 0x135e6af88010d36) (w 0x1edc0538467096e 0x155624187f4896f 0x18ac6c286f3096e 0x155e39a82d1059a)) (q (w 0xe4c1118289083e 0x1d4c3fb87b70022 0xa2630781288447 0x123c6bf869b0e6a) (w 0xe442308d870cfa 0x1bcc0e488010fee 0x35fc2ab441f8ea6 0x18ac43684d68aaf))) (q (q (w 0xbc413982790de6 0x35fc39a80a70aae 0x107c2308d850cfa 0x1edc00883930446) (w 0x2dd2111c7530fee 0x7140e0862b059a 0x107e25b87f68727 0x361450d85d11001)) (q (w 0x1cd405382230fee 0x12de3db801105a6 0x1fd450d862d1001 0x12de0088223096e) (w 0x1d4c3fa841f0de5 0x18ac39a84b70906 0xe4c16682d105a6 0x1fdc3a98d850446)))) (q (q (q (w 0x360c39a441f8022 0x9f44018019014e 0x107c17881d7048a 0x1edc1c987531b0a) (w 0x6600882230fee 0x118437983910741 0x1fdc6c28a1b1002 0x4411180190ea6)) (q (w 0xdbc18b40118f6e 0x25d200cc53d12c2 0x1c46c5422390ca 0xe4e328814880e3) (w 0x15321d0c57d1305 0x1b2c0a48549079e 0xf3e2ed85e30ca2 0x133220fc4991809))) (q (q (w 0x163424c855f01b2 0x12de48585ca81b3 0x172a26bc04f03e5 0x11e454345578af2) (w 0x1896286853c8ba3 0x62316cd290ea5 0x134634401987c2 0x9bc315467d8aca)) (q (w 0x61c28446cb84ca 0x21ee2c58a4a90db 0x1422441c67f14a9 0x2f72477c19b034e) (w 0x18aa49ec15b18d6 0x1c540348d1104c6 0x2d6c3fa800f10b2 0x201400887b71886))))))) (q (q (q (q (q (q (w 0x30440be89b092eb 0x56c24c88bd01b2 0x192c302886512ea 0x175412288050c8e) (w 0x25439a40d98022 0xaa415781b70b9a 0x143406c82e105ca 0x25612287b70ff6)) (q (w 0x70c06cc37d0a79 0x1c54131862b0a36 0x25463d8483001e 0x201400887b70baa) (w 0x33740e18cb4812b 0x25d6131826d0c56 0x15a40db8da10b8d 0x28541c388790c2a))) (q (q (w 0x25d438a8b51001e 0x1edc3fd85d50a1a 0x91440280110fee 0x262e1bd853c8c2b) (w 0x1b624cfc51b0386 0x2d4403485a5168a 0x18ac10782630486 0x22f426984d5133e)) (q (w 0x31ec29287fd02b6 0x25430a87ff092e 0x1d4c4028011048a 0x216444f8292812b) (w 0xb8c32386050c72 0x71c1d346158176 0x172439a857b0c56 0x14343db82a9055e)))) (q (q (q (w 0x227e65b8c6c874f 0x78c2bd8da50fe9 0x17543db83a70c2a 0x1fd21d3ca930022) (w 0x443db861516b6 0x26140d689888c2b 0x17241098cf90476 0x18ac1d386150552)) (q (w 0x227c0db81c3038e 0x443fd85d50a1a 0x149449e87fc874f 0x2541d387ff0c2b) (w 0x285204ac7530022 0x9144ba8b5106ee 0xe9e0088591100a 0x1a41548bf50471))) (q (q (w 0x2a4c23089f316da 0x440e381ad0c56 0x1edc05d81810a1a 0x227c1bb8624913f) (w 0xd341ab87f5074e 0x1ffc28689890a0a 0x12743fe8c430a4a 0x1d4c00880950b2a)) (q (w 0xe9e10a85c8812b 0xe9a212c1c70849 0x55463643a78432 0x1f3404a8800913f) (w 0x123c2308af4812b 0xabc170864d11a6 0x16bc1c38a290e6a 0x14b429d853d154a))))) (q (q (q (q (w 0x91413286cb1af2 0x1cd2296c0110f6e 0x1184337840f1532 0x15fc54984e90b72) (w 0x1fec0db8d7915be 0x16be008858b0f6e 0x1fd44c28ab11519 0x2b1c2078467123a)) (q (w 0x29c11e8069141e 0x3644468873518ea 0x2a941c384eb15fa 0x16bc49e8625189a) (w 0x162c3db87fb0a1a 0x18522d7c52d0022 0x16bc3ff80110b16 0x2543a988010a5a))) (q (q (w 0x1fd204ac7cd0fee 0x191c3028b5b114e 0x1edc12281b705ca 0x165416f452d8ea6) (w 0x14b6008852d0b5f 0x61c131826d0c55 0x56c00781b50e2a 0x1edc29187fd16b6)) (q (w 0x1754402852d0022 0x3e00885af0ea6 0xf2a296c07d11a1 0x3e04a87cd001e) (w 0x2f7467c804711a1 0x175400885230ffa 0x3c00885af0c2b 0xe04284400f812a)))) (q (q (q (w 0x1b2c2d7c515030e 0x25d6008858b0baa 0x247465c83451615 0x442c58614933f) (w 0x25400783cb12ea 0x256230898e801f 0x18562ca817d1491 0x25d62ca84991559)) (q (w 0x289a4d8c2a916b9 0x19bc4db4a278b2a 0x28f62bf8c54936f 0x1fdc00781070ea5) (w 0x85411d400f8f9a 0x5f429d4a498422 0x29be0aa81f89497 0x2294543c9591071))) (q (q (w 0x2c2e127872c955b 0x152a5a0cc9f01c9 0x4ac1214b5d8746 0x2f5e2e98ce10012) (w 0xbc01883330035 0xbe417e83f88037 0x1d8442f8cfe805f 0x23fc51f40319286)) (q (w 0x190c15b485f80ee 0x190e03b872c856f 0xe6228bc5170a11 0x19c46044be5809a) (w 0x6a40d18c7e97d3 0x31ae290881098d3 0x27a21a4c349003d 0x139c26849e98152)))))) (q (q (q (q (q (w 0xf841a2843698eb 0x1c3264fc5b90b6e 0x1c4230dc9810c36 0x1c1a4c0c9811372) (w 0x26e61f78d2900de 0x32d62bf82770b71 0x15cc4f04cf58ba6 0x34762898d7a9a2f)) (q (w 0x279e374846713cd 0x32a69ac4ef062d 0xb0c6974d438012 0xdd450a4d5b858e) (w 0x212428688449abf 0x359e18c8b629acb 0x8f4136826317ad 0x119c4f44d6d8ba6))) (q (q (w 0x25564aa883293d3 0x141a69ec8331a79 0x33626b7ccdf1a2a 0x13b429f4d7b858e) (w 0x275623089d49b07 0x1ad26c2c12b0475 0x207a6c3c68f0a4a 0x34541534d8b89be)) (q (w 0x350c1534d8f9846 0x11a432e4d439a2a 0x33846b6446988d6 0x364647786249adb) (w 0x2aca6cac3871429 0x2dd26cdc417049e 0xb5c66c4da388c2 0x36960ac81f899b3)))) (q (q (q (w 0x369e25284a30b3d 0x16ea578caf10fb5 0x1dc3d04da989be 0x6245724dab8fea) (w 0x28de51b867a8313 0x350a6d6c46115c1 0x240054d439846 0xb0c1638d8e9b5f)) (q (w 0x36c61098c229b1f 0x16ea6d9c0bb0f31 0x11f428e4db589d6 0x5d40fc451d85ae) (w 0x2e262e98b89123a 0x36de2e98c231b09 0x19603282d501c1 0x35126c2c12f1b09))) (q (q (w 0xb5c6274d45858e 0x143452b4db98a2a 0x36f606088de9b77 0x1b926dfc4830ea9) (w 0x32fa6e0c1130236 0x174c2e485cb09fe 0x370e03e8748997f 0x36d62e9827f1b69)) (q (w 0x371613b85770b71 0x371e12784170b49 0x1894286834115f9 0xb046124dc9989a) (w 0x2c2c3a24dcb858a 0x2e841278cc69617 0x2ace20b8ab29b9b 0x29aa358c0090d61))))) (q (q (q (q (w 0x24357450f8a1e 0x1dec3f1888a9b9f 0x1fbc4454dd19012 0x22d2445c78f105a) (w 0x174c2ae855f009e 0x157426b855e916b 0x2fc2ef4dd38ba6 0x232c39840bd817a)) (q (w 0x97e31b825e817f 0x30e22efc5770b6d 0x183c07846378296 0x30e607d87309197) (w 0x27a26eac4670e61 0x66c68a49e981f6 0x37661688cdc9baf 0x31f26edca1b1089))) (q (q (w 0xb3466f4ddd9192 0x18c45dd4ddf85a2 0x5bc2664de188ce 0x174c13c82f702f6) (w 0x3ec08286e49bc7 0xb441668cc69bcb 0x50c1668c549bcf 0x37ae61181329bd3)) (q (w 0x174c108821d0abd 0x1b2616686c89bdb 0x1b9a6dbc0091b6d 0x284a5e1cde51786) (w 0x148c3574de581f6 0x3dc39c4def8d1e 0x37c61ca853c81ef 0x31524f3c0fb13cd)))) (q (q (q (w 0x279a6f9c1430af6 0x119c3944df5882e 0x37e664f85ca9bef 0x4043884dfb8afe) (w 0x4643834dfd820e 0x337c6f54119820e 0x243be4deb8012 0x139c65c81f89bff)) (q (w 0x1c12700c5d302b2 0x1ca2701c10101f6 0x4367018707021a 0xa826e7c82f1b9d) (w 0x1f22701cc231a2a 0x37fa702c8150176 0x9945b94dff9016 0x382668a81bc9c0f))) (q (q (w 0x382e38a81170de5 0x2a9a37cc6f91b5d 0x1c1a553cb930342 0x1b8a08bc105022e) (w 0x45e08b86e70202 0x7e26d7c4190e3d 0x308c4964e0d9492 0x2bd41668ddf1c1f)) (q (w 0x10da708c57303ae 0x32e448e86b709de 0x37660a18dd889df 0x2d84709c8f910b1) (w 0x385e5aa840a9c2b 0x385a70cc0830261 0x294270bc32317e6 0xc8c5f98b551716)))))))))) (q (q (q (q (w 0x385a5aac4f5095e 0x16546d24e17895e 0xf7c5504da5827e 0x102a550c32314a2) (w 0x2e0c62a4e1b8646 0x2c661688b189707 0x30344498a191021 0x103419c843c9c3b)) (q (w 0x145460d4e1f880e 0x388e2cb85d49c43 0xb4428a89af1631 0x389e62487b89c4b) (w 0x238429e83690f19 0x2a43dc4e298646 0x1f44f84e2b8e5e 0x284c42c873693e3))) (q (q (w 0x38be0bd84cc9c5b 0x1ac2718c12d0a15 0x106440046b18e76 0x323c3ff4e338e46) (w 0x1c3c20c87b69c6b 0x1c1420c87349c6f 0x38ee27284369c73 0x2e3a5bfc58716fd)) (q (w 0x8844dc4b8f8582 0x319e10a8c669373 0x37626bbc5871aed 0x50c7124dd99436) (w 0x33161328cc49c4b 0x2f4242ec04710b9 0x4fc5514bd18b1e 0x255e65989569547)))) (q (q (q (w 0x2e2266ec14319b9 0x9bc7004b8984de 0x2a862428aa09c03 0x385a65dc5851975) (w 0x33dc1524e17890a 0x36660a28d9899ef 0x22f221dcda70875 0x161458148bd8b2a)) (q (w 0x24f62ca893c9607 0x38025c4c13f1711 0x164c5504e01827e 0x6665980189543) (w 0x385a6f0c0fb1bc1 0xb5c6cc4e178b26 0x2d562c98b549b33 0x141c15084ab1845))) (w 0x95d92ba 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073939),(5,1196048),(7,117660630597718),(8,117660227911766),(12,1085489020795486384),(13,5517469059042582755128629304328198),(18,156547503123621811077211596800598703620128),(23,188022327369750),(24,16309420062),(28,131957100560470),(29,33853797224871842992676870),(42,136905372303390),(43,134156593750204),(50,8117382631936224346265),(56,117570471175457090184601610),(73,1414224301640867890),(74,134156593750109),(79,614088687900872197106937569428),(81,123615100178952994481725446),(89,132506923532405),(90,122407096840658888262115334),(94,122407096840672632358789126),(95,864795036599402524),(108,132506990665904),(123,702614320642777105),(134,85772108308513),(135,132502963724318),(139,10201341985),(140,83569393803297),(148,1288061931168718877),(149,1368210),(150,1400978),(151,1466514),(152,1859730),(153,74357904041852894002430098),(154,14905419600110310195234),(155,1384594),(156,1417362),(157,1482898),(164,194620672491619),(168,1751929944545746950),(169,1324114368224616454),(174,126456052383911),(181,931039717331005828323848421448),(193,1342130966025822218),(196,73148682903179255057121453),(198,128655344107691),(210,56826044448500371395133588),(220,7626978365440415862988649202450457),(222,106115422896298),(235,136905506914492),(237,11289920813158069854226),(238,11289920815357093109778),(249,837769598330101906),(250,1089973376620331187),(251,1089971177462849682),(252,74357866968202067710476454),(253,11843327642267988451354),(273,1896143544348737592),(296,123617129618052973334986786),(298,11806208973589042167833),(303,2434136759790973803798492227059736),(321,1116998273120780461),(322,1116998273120780440),(324,1950091076392181789),(335,8412584595155854770323),(347,247606446115881701997610811420),(350,869297544366366874),(367,126458199416918),(387,1950108670390173727),(388,14794739153262386675778),(397,103375185313602399407587400),(400,1085494518957662409),(402,126458401571015),(411,132506990485703),(420,15637741705),(421,1085494518286459016),(423,1486246156249423882),(426,129207784661197),(434,14564114486),(457,213862125977699),(460,981904030141407378),(464,1121531013564760273),(467,15839207605),(468,2312442310028077872559061452996626),(472,73450656256805861410275482),(481,73148203431966121018425546),(484,3247018808625517027353),(485,128657222672470),(487,503637843795665278203456558679590902759458),(489,212523165492200682788326650029407069528578917757329434),(509,119861331779735),(527,136905507037415),(530,132503634911401),(531,1121521666105204940),(532,1026940026482163865),(533,136904701657289),(540,136354006220952),(541,7626485626920758319577906935300162),(555,999920078253801619),(564,123314123386407213708361757),(569,1026942225773822109),(581,1108013067185963177),(586,1950155949793017888),(587,16242262243),(589,15705358563),(590,16577749175),(591,136355079839911),(603,1099003668102447292),(606,1112509519048122522),(608,1585388571379564576),(610,3579060201952221806617),(611,133055739748507),(619,950361788171845811),(620,2454431560583041301546289728946210),(621,4464634531228745654297),(622,13282160193960348811304),(631,616568497468161227592729698456),(632,1080992019110232232),(633,1117020816129196200),(634,74962477695182193261084838),(637,13651113095330942828587),(641,8670992143371883397274),(647,9187564045425673109709),(651,1058458625931321514),(654,13758734493),(655,1080994218401956012),(659,213862528663654),(662,963870935840120918),(682,122609908531286),(683,133605428469948),(695,113652751966364216383438932),(696,235847391895578),(705,1117027414004367540),(727,15772410029),(728,1094503917571219657),(744,1058467972920877210),(747,14351864145614343323654),(748,4464580488031405129753),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,9187586567821923385525),(752,12987016787981905428497),(753,15089887040847405711394),(754,3449143),(755,3481959),(756,1932097572630560800),(757,3547451),(758,173175229112346),(760,130307631538349),(761,3481873),(766,3449113),(767,3547417),(768,3416349),(769,3547421),(770,3383583),(774,3514655),(775,3547423),(776,14499591230488700059682),(777,14647165183078376472610),(778,1040455771153162409),(779,14499591248083033849922),(780,217710819360870),(781,1116992773347090489),(782,1751956332824813574),(785,262473513392650549699564290058),(786,132506923434160),(787,2711851),(788,3186995),(789,963869287847886934),(790,963870386016665623),(791,41377211416037469320923458104017076246),(792,1292586425543950368),(794,3547447),(795,1108012517093335079),(796,3383611),(797,3416379),(800,132506923581659),(801,6715317452202982998039),(802,1196099),(807,3547457),(808,3187043),(809,2028448957264014187361744988487686),(810,215511796105318),(811,14647165200672710262850),(812,222108865871974),(813,14942313105852063088706),(814,15052993570294320398402),(815,1094503917571219669),(817,3318087),(819,32040223946946570214768650),(820,5030649197838462411066895628681394),(821,13356040329),(822,13023919262985399754778),(823,125359158263965),(824,3383639),(826,284755528881373903497283764246),(828,3514711),(830,9003105606939358675099),(831,3383643),(832,2842911),(834,3514715),(838,11806461196059701379097),(839,15436234854),(843,7896075762191498395706),(844,11437373169657520209951),(846,7121294492848562176054),(847,3252579),(848,16241541234),(850,34758831188952050651357210),(851,3088695),(852,8191340772507713249427),(853,2271889873848535090615370251567138),(855,16107323504),(856,810742502202245148),(857,16644194424),(858,15704670314),(859,1108019114164297941),(860,1292566082363998234),(861,6789158511833712345236),(862,3416435),(863,3449203),(868,106115020095641),(869,9187442420744721891414),(870,837771247530205330),(873,1896081971361808440),(874,11806208973589243494429),(877,1085489020191482032),(878,1035948325181456589),(879,1896081970556502072),(880,3383667),(884,86441553801710807428620317),(892,98967590600720),(901,10201743384),(910,810742502202212376),(917,74962293182703809416765640),(932,1196062),(948,12215009334),(950,837768498281513018),(952,12886097984),(954,1108019114164330709),(955,1085497267870728368),(956,14315123807345938333762),(958,14630928474),(960,869293695404605536),(962,116561924391058),(964,1108019114164265138),(966,8634076145474074149062),(968,1099010266179010764),(969,9187573055923462799573),(971,1589821252104241226),(1062,15435964432),(1063,125359158403281),(1064,2629919),(1065,1445673074652561430),(1066,1117019161626460249),(1067,1117024659184681049),(1068,10551947470165694996502),(1069,708176663915671775896394014742),(1070,103366643605651),(1071,26296202859679909463449626),(1072,1292568830941724704),(1073,102816283074587),(1074,3449209),(1075,36573843362462369216593952),(1076,36574286156377732283760672),(1077,837722313356206107),(1078,129758144315565),(1079,1094503917638443206),(1080,127005875372202),(1081,188568391901206),(1082,36574286124867380446691360),(1083,36574175471427282584936465),(1084,36574286124865180886564896),(1085,1121529913046130869),(1086,8486484160886587252763),(1087,2892063),(1088,129207382008018),(1089,15237424986082553323551),(1090,1080990361252012113),(1091,131947905556510),(1092,16309272759),(1093,594245071879327059109264850984),(1094,1107986123713880115),(1095,129205234262170),(1096,1094478076094898346),(1097,8855419025868775497821),(1098,86441553801713007995387935),(1099,708131022280062442320593084447),(1100,8855139778499468304443),(1101,792347517355601883927392223264),(1102,129204092354590),(1103,122607896027305),(1104,12987016787981636935697),(1105,131956831289451),(1106,16108011627),(1107,1288079525166710815),(1108,10551974509357860085791),(1109,532513),(1110,16308986035),(1111,11437526296992653131814),(1112,609135416291474911569611726998),(1113,1288082823433150489),(1114,73753441132048326315155638),(1115,16375980203),(1116,2629947),(1117,132506923630800),(1118,127558852821175),(1119,68311392898444387619962934),(1120,1121531563454644402),(1121,132506923581642),(1122,176473763995670),(1123,2398346971950310744086),(1124,869297544836251801),(1125,238046348001302),(1126,102816283861146),(1127,15503966423),(1128,14362493014),(1129,3514721),(1130,2892097),(1131,1445708812874547232),(1132,29319845736440270149992480),(1133,2842939),(1134,2580767),(1135,1196128),(1136,127008023118026),(1137,120959232483488),(1138,14698520730),(1139,136905037152437),(1140,3383607),(1141,36574286084320138514333728),(1142,968375087236792467),(1143,129206173704365),(1144,2810167),(1145,1292563883072208918),(1146,1876188),(1147,3449175),(1148,2810143),(1149,26599578080260235488083990),(1150,3088727),(1151,1292563883072307222),(1152,117659959255191),(1153,106115489964192),(1154,12953428128),(1155,9150548936445525671993),(1156,1108012514208530582),(1157,125359158419656),(1158,1117010367546597430),(1159,2892119),(1160,9187586568370538348697),(1161,1116998272918749241),(1162,132504104575136),(1163,27506309415048039130251290),(1164,1876156),(1165,12617998509),(1166,136905506881720),(1167,869297544769192109),(1168,1108019114365698226),(1169,135256239546546),(1170,106115422896282),(1171,129205167063206),(1172,129758144315579),(1173,132504104698040),(1174,136905506963634),(1175,1094504467595583658),(1176,3416411),(1177,2842967),(1178,1094478076094881962),(1179,9076892588182670557362),(1180,12765664863547799822362),(1181,136905507012824),(1182,15503655095),(1183,132505111470256),(1184,1108018014988058793),(1185,16108044318),(1186,127558852591799),(1187,8486484121853924925523),(1188,8929260079443331440723),(1189,8486340029205837258813),(1190,8929061886975671803965),(1191,29319808829438021958082586),(1192,2398328957551801262102),(1193,981870487116439579),(1194,135255299866738),(1195,9150670557827942449320),(1196,16108044391),(1197,1035930179346415643),(1198,4766925864093507155963178103685288),(1199,9187577558970179969174),(1200,132505715417264),(1201,129206173802669),(1202,3039547),(1203,74659582062907489323786387),(1204,1855549573910167608),(1205,135797337276502),(1206,102816753819802),(1207,19647258443769736931311642),(1208,1094477526070509718),(1209,176473763995674),(1210,1094503917570941109),(1211,13872496542762679066649),(1212,132506722066608),(1213,1121531562649469097),(1214,135797739929686),(1215,1441255788969918496),(1216,1116998270905163831),(1217,132506453704913),(1218,16242229475),(1219,11806461178466844147744),(1220,132506923581610),(1221,132506990469296),(1222,14764908605),(1223,134156593750236),(1224,864757652734271518),(1225,135797739880502),(1226,13651108582383788974135),(1227,16712130787),(1228,8412715217139449544904),(1229,564567761230167837053526679699),(1230,14765433011),(1231,9187573055373639614641),(1232,8191345281055680061587),(1233,15839494325),(1234,11585073225236054728730),(1235,1103514963975757970),(1236,1085473625686335657),(1237,1085497268072218825),(1238,132506722107441),(1239,9150688575525389566132),(1240,16375324733),(1241,1693481561116835896),(1242,134155184119995),(1243,9187505486533808849053),(1244,83568722632727),(1245,1108018014988288201),(1246,9076798002144061497494),(1247,1026942225639637192),(1248,132505581207753),(1249,1080969475833340072),(1250,74962293209726508034818248),(1251,7084401006900703273116),(1252,1116998273120706712),(1253,13872496542762007986201),(1254,102815746965555),(1255,9187586552975295127721),(1256,106115020226720),(1257,1094477526070542490),(1258,15838453821),(1259,15839469781),(1260,29319845722916825407553568),(1261,12987016787981636993041),(1262,8966117539351138853014),(1263,1058467972921270426),(1264,74357941011906633402073300),(1265,129207314809030),(1266,1121531563521802409),(1267,29319808829440772280672285),(1268,3579078226246335963158),(1269,999919527894032538),(1270,10551929440923711389721),(1271,1094498968359362743),(1272,9076626847213997465747),(1273,27808651491856696322809878),(1274,1292566082363932698),(1275,170976205856790),(1276,2066283061724913590294),(1277,1085497268072095913),(1278,1121528813870252208),(1279,29319698144468883111936022),(1280,869298094524833945),(1281,2028466291749516060052333485178886),(1282,1121530463204991160),(1283,132505111232617),(1284,132505110650929),(1285,7626978365443625745080110658355225),(1286,134702725243050),(1287,29319698112917294823981078),(1288,3579064711049474465818),(1289,10551803340134145040406),(1290,596758433233301074223644999712),(1291,127008023134358),(1292,29319845736440270149648410),(1293,16712081601),(1294,134155184021661),(1295,129207381745837),(1296,16926990841650492131721238),(1297,3247018815222586794006),(1298,26599578080272879938953242),(1299,1085494518957400233),(1300,1099008064873668765),(1301,869297544769020057),(1302,106115221397657),(1303,75264709168105747360973009),(1304,16712098014),(1305,29319661219450040407744537),(1306,122059347337287),(1307,1544764912113598486),(1308,8486502190685374464200),(1309,194065950040090),(1310,9187559541273404022956),(1311,10551929453568162258970),(1312,289712427268365160154757873716),(1313,29319845722928921511723030),(1314,9076748444953826705555),(1315,1121523315976634537),(1316,1107989424464371878),(1317,1085497264984948905),(1318,1121530463808970968),(1319,136905507045596),(1320,127008090284242),(1321,1121529911972389045),(1322,12765561280205473407007),(1323,136905036882101),(1324,1099008064001302699),(1325,133606502260949),(1326,1697892797673570336),(1327,132506923581515),(1328,106114683740217),(1329,1049444828667314345),(1330,132506990280809),(1331,1585381974309797920),(1332,1121529913046163637),(1333,1121528814205984976),(1334,102816283967515),(1335,74357866968202067710476457),(1336,1108019665059864627),(1337,106114684551229),(1338,1950094376806318112),(1339,1292583676697788442),(1340,579425459811522080937847914696),(1341,284744042757759830836367278102),(1342,134155184070813),(1343,12618009843415447429145),(1344,4464503924087350042641),(1345,103673506144330821719752736),(1346,15503966391),(1347,131957100691562),(1348,710650428004830577800832614425),(1349,75264487762133718606119112),(1350,9187541523578440220872),(1351,1085496718383251629),(1352,1121531561642492021),(1353,132506923532469),(1354,1117025764334338260),(1355,132506990542953),(1356,29319845722916825340444701),(1357,1117025764334338265),(1358,74355800923858063028699251),(1359,106114684551325),(1360,9039994594235728462039),(1361,851279846114009238),(1362,132506990485680),(1363,1094503917571096749),(1364,133605831139541),(1365,1108019114164002994),(1366,16108044518),(1367,247616118703174372530829410332),(1368,1085496717980950733),(1369,299610809352780439751368310816),(1370,1589806406616678432),(1371,1819510327235371014),(1372,16309346526),(1373,127005874790471),(1374,106115422830746),(1375,1103503417291456666),(1376,986391685037965469),(1377,1089975025887764626),(1378,8929066404872709161106),(1379,29319845686869884500394006),(1380,132506923507913),(1381,1108019114164052149),(1382,12765583798204147130397),(1383,16711999710),(1384,1441253589946695712),(1385,134156593627341),(1386,74357866968201516813566098),(1387,132506923581645),(1388,1121521666105114777),(1389,129207381868717),(1390,8966117539901095518355),(1391,136904768413877),(1392,136903963140277),(1393,16510574807),(1394,8929070911221921120426),(1395,3579060207452397232153),(1396,9076640358011872919699),(1397,1121529912375042229),(1398,129207381631133),(1399,9187586566722613346473),(1400,8670906568926615642176),(1401,75264229494205337832972438),(1402,16376365229),(1403,10551785325185745502233),(1404,1067475172176052429),(1405,1932097572362125344),(1406,1062974870412394684),(1407,9187586568370605449369),(1408,1094478076094898330),(1409,1121529911972421813),(1410,134156593365165),(1411,75264598474123358255087816),(1412,106115422945453),(1413,9150404801458388541468),(1414,127558852821207),(1415,129207314882773),(1416,1099008066753077457),(1417,279803768724115271212572344337),(1418,8929224051753676882125),(1419,7545972555181855351556413193879634),(1420,134156190752941),(1421,8892389114799460098248),(1422,9187586564523388805336),(1423,134702725243034),(1424,68916963058801972490772634),(1425,12654903332112488210463),(1426,931027628072796158036596424736),(1427,995415378108162204),(1428,93696068076206599713513494),(1429,1288077325875019807),(1430,1026942225639629000),(1431,8966117539350199099539),(1432,1121528813870309581),(1433,1058467972183072966),(1434,8671005664617938157773),(1435,1085496718115152076),(1436,117657945710681),(1437,8634116677871190278348),(1438,136354006221005),(1439,1094477525197996179),(1440,71636972226330509287047316),(1441,1693488162481840216),(1442,238046415151126),(1443,12987052816778589241376),(1444,2015447),(1445,1892567),(1446,127008090284179),(1447,9076843046385531363497),(1448,136353804386393),(1449,127008022683795),(1450,74962256293718162582864023),(1451,1117025764669882573),(1452,1121523315305160857),(1453,2015451),(1454,13651113095329869389874),(1455,74962330121231250302075052),(1456,12618090910408166268950),(1457,12618090910408166268998),(1458,133603280773274),(1459,34759975017706602023346198),(1460,34759975017706602023346201),(1461,27808651550416138681237526),(1462,27808651491857247890653210),(1463,1094495120471548105),(1464,1085489570618482889),(1465,1121531561642492085),(1466,136903963148469),(1467,2066283061724913590297),(1468,133605428265141),(1469,133606502006965),(1470,72846340947973834312122568),(1471,1121523315305357481),(1472,9187564037178396377293),(1473,1099010266178748593),(1474,16711925943),(1475,12765561280206010277917),(1476,9187482970183999873193),(1477,14161338519),(1478,57128644878783260614418486),(1479,102816485187731),(1480,129205167079578),(1481,1094503917571096746),(1482,106115020071065),(1483,4464548965583463874585),(1484,123615100291544634567647238),(1485,29319808829428677921341469),(1486,102816485294234),(1487,128658296979510),(1488,819754099772031030),(1489,1094478076094660755),(1490,129758144315569),(1491,1044962122311188657),(1492,1085496716772876490),(1493,135805188907062),(1494,8117414157133615882380),(1495,128108541165735),(1496,127008761372838),(1497,127005405561001),(1498,103366643761299),(1499,1085497266528559277),(1500,869296444452053046),(1501,1288079523354763293),(1502,8523422703179605270682),(1503,1117028513717313716),(1504,1441255788969852960),(1505,10469777441),(1506,8412715217139449528474),(1507,1085489569544609990),(1508,1103514961828012178),(1509,9076798002144061472935),(1510,4990044759108075033841701747089430),(1511,1117025214578606253),(1512,8966144560948835467414),(1513,1466519),(1514,68916963058805820916039834),(1515,564568062428483462197262221462),(1516,1094498968963571890),(1517,73450582456316567458594962),(1518,127005942538390),(1519,11806208973588706598929),(1520,121510732496924),(1521,9076838535089524097190),(1522,981904030141407387),(1523,1099011912359174291),(1524,15237406969485557424159),(1525,1098998170074448028),(1526,111829918476942290041921591),(1527,135255299653752),(1528,11437499272096421175334),(1529,135255299907686),(1530,129754990026931),(1531,1080970025991839904),(1532,1108013067185873062),(1533,129757137445035),(1534,9076897078034845024352),(1535,9187586566722344992934),(1536,128108541427911),(1537,136905372827849),(1538,16712098018),(1539,129207784546474),(1540,12617969311018801094687),(1541,1572897),(1542,1080966175620202523),(1543,9187586568371679142057),(1544,132506923581613),(1545,3209985700644520198175),(1546,1053946229137211558),(1547,11812552850),(1548,1441938),(1549,15839232093),(1550,103366643810474),(1551,1026919682899542184),(1552,103366643810477),(1553,1026919683100868776),(1554,98967590600734),(1555,1117025764334076084),(1556,864790096045736000),(1557,7084391996402309595200),(1558,102816283992218),(1559,8191340768108727459987),(1560,9076892588182670459046),(1561,9076892588182737838246),(1562,102816753819818),(1563,12416532649),(1564,7084252339176946802719),(1565,8929066404873380405418),(1566,995413179554291858),(1567,9150675035035935285419),(1568,15369715868),(1569,136355616964781),(1570,129207784399021),(1571,15772434605),(1572,837755298839748666),(1573,6715317457704702402614),(1574,132506923630768),(1575,136905507045564),(1576,106115422879904),(1577,869297544769216672),(1578,1099010266178748588),(1579,9003092075247473885355),(1580,1080994218401956011),(1581,864740062561566745),(1582,129207784521915),(1583,68915893012529461171978410),(1584,129205167136937),(1585,1121502421899878560),(1586,106115221594272),(1587,131957100322997),(1588,1121528813870096557),(1589,131956025942106),(1590,122607896027302),(1591,132503232192542),(1592,102816283992234),(1593,100616521998366),(1594,9187586561222571794598),(1595,106115154485424),(1596,15906218150),(1597,128655344214185),(1598,106115422945456),(1599,1121528814205984944),(1600,16174882989),(1601,106115154387104),(1602,1121528812326559913),(1603,963875879346765849),(1604,15704317982),(1605,1099010815867715793),(1606,1121523865061089449),(1607,1053925882802675799),(1608,1121502422638133417),(1609,1089954680358510679),(1610,132506721845329),(1611,1085495068847669424),(1612,9076892587632847634610),(1613,12953518253),(1614,869293696008650782),(1615,75264709168094750700929176),(1616,8117414163730887057556),(1617,1121502422503882782),(1618,129208119345182),(1619,846779546430816403),(1620,103366643630231),(1621,1103507266723184821),(1622,119311374590104),(1623,1067481767030948006),(1624,68915893008023661917339816),(1625,16175112368),(1626,1121531561642467481),(1627,74962293209725405503029415),(1628,136905507012792),(1629,9187573055373639614631),(1630,8965982411568625025088),(1631,604188190085781300094659166379),(1632,11879686237),(1633,9187586561771723751605),(1634,1121523862846480534),(1635,1116991675178483832),(1636,103371201321300480420937750),(1637,103372086783084842814472214),(1638,129205234262192),(1639,8412584596256037666984),(1640,1085497268340801712),(1641,132506923581616),(1642,8892389116999019921579),(1643,132506721845421),(1644,132505916514461),(1645,13651113095330339184727),(1646,1117025764669620397),(1647,124806650757288),(1648,8412557571359201657000),(1649,1026919682631073959),(1650,106115490054313),(1651,136902151209129),(1652,981888085410529436),(1653,103367400738063698075312153),(1654,120410617757850),(1655,1099011913835569335),(1656,102816149774502),(1657,103367622207080622914215958),(1658,1121518917258748057),(1659,8154375214670621786268),(1660,1040454121818611890),(1661,127005942538418),(1662,1058472918978617513),(1663,15435964446),(1664,986391134543888539),(1665,16309248215),(1666,1990871),(1667,11437499272096421175318),(1668,1022419932166848682),(1669,1121521114201645228),(1670,102816485359770),(1671,1053941280395296874),(1672,1004403333560213654),(1673,103366643785875),(1674,1026919682631098536),(1675,75264709163593900121309396),(1676,981870484633411611),(1677,10552519480646496944159),(1678,15772262570),(1679,1053941280395296871),(1680,75264635327079107953885337),(1681,16175112385),(1682,126456320319546),(1683,134156257861819),(1684,963870386016215063),(1685,11811512359),(1686,68916815309192502525001821),(1687,98967590600800),(1688,85768014356507),(1689,6862891406993494630427),(1690,9187528012779088347305),(1691,963872585039691799),(1692,2214846489),(1693,1035926881885814886),(1694,1089970077414260850),(1695,9113786049380443480087),(1696,11437373169657520111647),(1697,68916815340722098231640220),(1698,1094503914618151085),(1699,11843201538727830872090),(1700,11806208974138932191257),(1701,1324114368224616471),(1702,16107004000),(1703,16108044384),(1704,132506923212893),(1705,134155116970141),(1706,126458199367766),(1707,136905708314840),(1708,6936818046562217623722),(1709,103916399558752),(1710,963873135131844694),(1711,4888645089583699638254480300376096),(1712,3579082729846030458906),(1713,1860004240370647062),(1714,1117023007769755754),(1715,12618469225971206258775),(1716,1058471271456194760),(1717,135797740019798),(1718,564568062428483457798947152022),(1719,8707921674059747000488),(1720,1058467972988493971),(1721,1012721392766779459654996189190),(1722,1121530463808970936),(1723,1121529913650503849),(1724,1085485170021507158),(1725,132505916629165),(1726,132506923409578),(1727,963876433666711638),(1728,8634116660276386693289),(1729,1085481872895901865),(1730,135252279746706),(1731,15705358482),(1732,9187586567820849717429),(1733,1121524415822954592),(1734,132504104640691),(1735,1026924631440031898),(1736,1085496716772851885),(1737,12987503185538090008593),(1738,596758430023418982762189094944),(1739,1085496718316142761),(1740,132502963724445),(1741,299610809352780439751368302624),(1742,1108012517094580390),(1743,132504641470601),(1744,8892393618399221735600),(1745,136901815607389),(1746,8929264565456276480169),(1747,206716307021912),(1748,9187586566722344911032),(1749,8043744286519219970071),(1750,136901748498525),(1751,8486186877131357364311),(1752,1103507265045233832),(1753,6863008500583537827867),(1754,9187564038827596390553),(1755,68916999794653686249390248),(1756,1121529913650028701),(1757,1121528814138515637),(1758,102814874558560),(1759,14966013982),(1760,85768417058849),(1761,100615582834718),(1762,9187586567820849619097),(1763,113643491624268673533354039),(1764,1085496718114914480),(1765,851283145185796126),(1766,74960116241692341310070841),(1767,1080962878159519856),(1768,539769061058762446553242501160),(1769,73753441132048326315131060),(1770,7084252339178893434944),(1771,1026919682966642856),(1772,133057081778349),(1773,1085496166009733226),(1774,869297544232272025),(1775,124807523311784),(1776,436899197002965021),(1777,69823805015474982675021977),(1778,10551974491763392094230),(1779,1116998823144915064),(1780,1099010266178789557),(1781,609139949984645883962880000168),(1782,1094498969231794357),(1783,16108011666),(1784,132506990518448),(1785,1094506666551378101),(1786,36573585121568230725640221),(1787,702614874425614366),(1788,75264709168090900665401496),(1789,75264709032968617924665496),(1790,864774697848676383),(1791,981883686357368922),(1792,9187519002829309534377),(1793,8412562077157919391912),(1794,9150566947541339070491),(1795,1121531561642483893),(1796,68915893003518413156745384),(1797,963853889651261473),(1798,74357866981713966171349158),(1799,75264598415575460902961320),(1800,9187573048775898833064),(1801,12654876294568583880726),(1802,284753715345052498618726211606),(1803,9150666051479267893398),(1804,124808999657623),(1805,9076838537839309938838),(1806,4868318102954335828234940816441376),(1807,614092616614777675253462270102),(1808,129205234147421),(1809,14899929271),(1810,1117025764267008173),(1811,981886983817895994),(1812,596757829619396429340384821424),(1813,8043618171433854951451),(1814,86446239585456102966550550),(1815,9076838540035715571878),(1816,129207784521874),(1817,8855401009271242760281),(1818,1053959970750283865),(1819,7896044216647773003834),(1820,7895909108658951888924),(1821,75264229494199840073744536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456242,get4 s2456242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe43f88b630fc1 0x38fe09782a69c7b 0x1b9637a84670dc9 0x382237ac1a11a29) (w 0x2c44a74e099846 0xc2c1b589c49c83 0x17342e483e708fe 0x260c54b4e43828e)) (q (w 0x31961308c64952f 0xa82722c06d1425 0xae466342318462 0xbc3f04e478576) (w 0x392e0aa89269c93 0x13d2726c1eb025d 0x2572727c59502b6 0x105c3dd495d8316))) (q (q (w 0x11c04247b78f6e 0x31ce639875e9ca3 0x394e42185251079 0x7a6aacd550ffd) (w 0x3dc3ab4d9f9b3e 0x1d7207bcbc30dee 0x1f0438f873d1c8a 0x105c40d4e458ffa)) (q (w 0x240e16789029cab 0x1cfa692cd250f85 0x203a72bc73d0a4a 0x1ce272cc80d0a4a) (w 0x29c45c34e5b81ea 0x2e1e31c867f0526 0xbc2537c13f14dd 0x397e1678e5d8382)))) (q (q (q (w 0x2ec470b817516a9 0x29c1494b55961a 0x25740e28e4a9c2f 0x261455682bf1c4a) (w 0x7246218cb092bb 0x22244ae49a99352 0x257615f89191352 0x337c2558c230abd)) (q (w 0x1f024d4cb190b92 0x206a730c7c50a46 0x399640f8e638a46 0x399e6e785231a75) (w 0x554734c18d0369 0x105c6974e6b838a 0x1a6a736c62b198e 0x1b44508e6f968a))) (q (q (w 0x1c7c3ae881b0df6 0x3ba450c5230ffa 0x11844404e7180da 0x12344088e738736) (w 0x23dc3488cf307ea 0x1b473886090c0a 0x211c40f87610e46 0x3cc45088491002)) (q (w 0x276a450cb51155a 0x256c37d8cf39476 0x39d6291875d1036 0x387640883a31c39) (w 0xbc435785c508ad 0xd5c2858505035e 0x2004423881f1c3a 0x47413489851cea))))) (q (q (q (q (w 0x25740798aad1142 0x200420b881e9143 0x395441f4e1d9092 0x228470e85230ffa) (w 0x39563db87c89143 0xbda450c8891141 0x320c7334e77838a 0x22864508c65120a)) (q (w 0x2282641c4671029 0x34643aa48a19c46 0x334c7354e799a62 0x31dc4448c1f130a) (w 0x22840e48c431966 0x23b2450ca8512ba 0x4144ed48ed83d6 0x39ae42e808492bb))) (q (q (w 0x39ee11d81ad0541 0x39ea73ec1851a29 0x148c41f4e7b99c2 0x1b7a740c8491cff) (w 0x3a0e30486df8962 0x3a166fe81190e9d 0x3a1e121804f15a9 0x1dc2744c4670ce9)) (q (w 0x1d3c07d87310182 0xa8c0f5812c9d17 0x2042964e8d854a 0xe6c2308a428a5b) (w 0x2762521c45f08ba 0x118423c8e8f9296 0x3a4e33785ce9d23 0x101a61ccc390e9d)))) (q (q (q (w 0x105c0078e958b2e 0x148c3eb4e97881e 0x3a6e1d685609d33 0xa9a74ec08315d1) (w 0x299a74fc18b03d6 0x22244a44ea18d22 0x22a443f895c9293 0x3a8e291880d109a)) (q (w 0xd5c22b84791ce9 0x148c3eb875d1d46 0x39d65568e9f1cc2 0x1a5432788651649) (w 0x14ac4334b258d36 0x219e59284910a5e 0x2c9620b8e23001d 0x2ab46f78e9f1cea))) (q (q (w 0x37543e74e759142 0x105c4a48a189bab 0x219a4a4c80d0ffa 0x23b42038245081e) (w 0x1cf423389490b2e 0x30429187d7101a 0x13402280a1018e 0x252673a88a11bde)) (q (w 0x11474b8ea30eb9 0x1f5c73a8def009a 0x22844a485230f82 0x3a960df884c9d47) (w 0x3a8c55688811d22 0x37bc02680451d2e 0x228429187d71cea 0x91443349499292)))))) (q (q (q (q (q (w 0x30e66e08c389ceb 0x1d726e0c47908b5 0x3a32748c7d7020e 0x148c7484ea38592) (w 0x30408387489d4f 0x3a9a745cc391d16 0x2ab24a4c9491142 0x3a9e4a486af1d3e)) (q (w 0x3aa64f68e830989 0x3aae1d18889108d 0xfcc248834d1469 0x24c447b86910896) (w 0x229c30386090c0a 0x388c05d88011d56 0x25243e287611022 0x12346068a3a9d5b))) (q (q (w 0xd5c22e846108f2 0x1d847538aad1d5a 0x388c70e4a3b9292 0x387251dc9491476) (w 0x2b4274ac40f1d2a 0x193c5da88ed0552 0x3aac34d818b1002 0x224c50c848d155a)) (q (w 0x28406080c71022 0x1140268e951d5a 0x22843ed8a3b0d5e 0x11846b048ed9292) (w 0x3a544768aad1102 0x1d843578045009a 0x23b651d80a11292 0x1f6c47681070ec1)))) (q (q (q (w 0x23b674088a11292 0x395a4a4c5250fb1 0x25243eb4a3b88ce 0x3a56090809895a3) (w 0x38fe74f818b1c7d 0x1ec2fc8747000d 0x4c74682a90d1a 0x2d8c05780a90156)) (q (w 0x193c3388a191c7a 0x1a6c34886750746 0x12346aa8e531cae 0x38fc5688a3b0442) (w 0x3552003cea31142 0x38fc003807b882e 0x8e2003c8891c46 0x38fc72c40ab80fa))) (q (q (w 0x191c0dc4007800e 0x18243028a0f10ca 0xc5a057c8590176 0xda44e241b98e56) (w 0x1e341c2830b0626 0xe1c5b183190bf3 0x181447b86910922 0x1d7c395c8a70c12)) (q (w 0x349420b88ed0a4a 0x28ee00388a1001e 0x394c51d872b0eb9 0x3c20b88ed1a4a) (w 0x3342395c0071142 0x2a4c3b68a3b838e 0x1f1c1d188d908c2 0x26142868505069a))))) (q (q (q (q (w 0x23d451d80089d4f 0x1d8a755c50d1526 0x1a441d1867f14aa 0x3aac230848d11b2) (w 0x14141a6812d1d4e 0x1cac621850d1312 0x1c450800f082e 0x6e2395c98511da)) (q (w 0x1caa0dcc311072a 0x347c69d472b9c46 0x3a9e12d8ea89a3f 0x6d2395c8890e55) (w 0x2f3a754c1c702aa 0xaa46134ead8a22 0x3abe0e881e10522 0x96c38b82630155))) (q (q (w 0x255c0db81ad05ca 0x17ac7578a3b0012 0x604246869b0c9e 0x3aac286898908c2) (w 0x105c3be8e591822 0x22843e788ed001e 0x1c39587b91016 0x1e4448e23130a)) (q (w 0x360a055c5c51b41 0xecc395c3171306 0x1dc4055845b16ae 0x1df63ea8c29038e) (w 0x6dc6d0ccb30155 0x2766154846113b2 0xc5c4c181c71b05 0x23d46c383b30012)))) (q (q (q (w 0x1df44ec845b16ae 0x310c74682c31c7e 0x1ec47680071142 0x1ee2ea85971c7e) (w 0x2efa3bec04f1489 0x1992522c98f1526 0x1d745dfc31b1ae6 0x4c17c87870f82)) (q (w 0x35ce1cd83f507e6 0x343c16a81211545 0x1c840c685cb1d52 0x1d7c2a3806d0ad2) (w 0x165c0078525096a 0x2a8e034839b0baa 0xecc18b8327177d 0x2a8c3c3875d1b0e))) (q (q (w 0xfd41f982f90026 0x1a4430786710dc2 0x17542cb800f0d36 0x349422d839b11ea) (w 0xfd455183f28027 0xe6c2ea8597001e 0x25846cf809c9547 0x8e43908bbf8362)) (q (w 0x25a26c1c24504b6 0xfcc55184b10dc2 0x3aa418b8d831506 0x13c02483b30086) (w 0x3c2928d87031a 0xe6c47a85d50b2e 0x5aa4b4cad108b6 0x185c356886507aa))))))) (q (q (q (q (q (q (w 0x35cc33086630c12 0x20943f5839b0636 0x8e45df871e9547 0x2a8c541824504b6) (w 0x10c7548317064e 0x63402780490766 0x12441b089691b0e 0x2b447298013091a)) (q (w 0x165c00784170a52 0x291447a845b0baa 0x1ec450845b16ae 0x1c47685d51886) (w 0x34c0538c728027 0x8dc60f821f00a6 0x2a942df8caf02aa 0x6dc1228cb31216))) (q (q (w 0x27641578a9905c2 0x17545688d251cae 0x1a6c301864f08f2 0x4c3208461091a) (w 0x17542cb800f082e 0x22844c2807b1886 0x1e444800711da 0x2622009c9830709)) (q (w 0x1ee6c38053825a 0x355211bc98511da 0x119c2cb8a190746 0x39647298e570baa) (w 0xa6c7218c268c07 0x25a64c2850d1312 0x23b411b80c10c06 0x355211bc0070142)))) (q (q (q (w 0x8de11b84171c46 0x261402980c112d1 0x14e00388ed046e 0x1ea11bc2450471) (w 0x26140038053018e 0x33c003405391da 0x8dc172407b80a6 0x19ec0db81b10c9e)) (q (w 0xc6460083f30a7e 0x32243ae46038bf2 0x1a6c30788a712d3 0xe8c30183870922) (w 0x39647298d2515a2 0x14c0268e97001e 0x1ec02580451142 0x1a6a03dc8ed000e))) (q (q (w 0x388c03d4495892a 0x37fc1d3823880f7 0x19fc4ab8449035a 0x118424686911476) (w 0x12c0228eab082e 0xd342cb812d001e 0x26242828bcf0baa 0x284450807b0a1a)) (q (w 0x14c4768985000e 0x6d40768c7280f7 0x2a6434d81b70c1e 0x27c29f4603891a) (w 0x98c11c81b10242 0x14947538720813f 0x1c7c5448e4493b3 0x12c007809f13b2))))) (q (q (q (q (w 0x23d4004803f008a 0x30c72b860308c2 0x28469288a115a2 0x14c621818d1d52) (w 0x1c6c3896911da 0x118422b837700f6 0x6340618e570c06 0x34945688c431b0e)) (q (w 0x23b400380a11142 0x2c94711807b00a6 0xb6204fc0531142 0x4b454985cd0186) (w 0x26242828bcf08a6 0x14c03d809f0a1a 0x1c47688a1130a 0x1342b340079112))) (q (q (w 0xf6c18b40538096 0x2284605800680f7 0x1d6c08387d4800f 0x114e2928844813f) (w 0xa4a301c08317a1 0x193431f82e1111a 0xd5c5ea89e2911b 0x28ee2bc8e9a93b3)) (q (w 0xf0e18883690785 0x291625484ab0a71 0x2d345e581311761 0xee44d04a998646) (w 0xeb61d68a509547 0x2692592c6151b49 0x26e4316496592ca 0x2cea4dcc2290c5b)))) (q (q (q (w 0x158a5a6c8e106ce 0xc5a2b1c3dd07ce 0x19a42b04bbf905e 0x26064c0879a8cd3) (w 0x111a5e5ccaf0a79 0x21643408bd58176 0x1c6469c87569803 0x3fc38c4117822e)) (q (w 0x3e439b4c898fa2 0x3d43a74d398eaa 0x1c1207ac7310e22 0x1ac4294d7381fe) (w 0x15dc52648539a92 0x1c6408a86f69b07 0xdac36d41158232 0x323208cc36711de))) (q (q (w 0x11c36646db89d6 0x9ec4e78c628d9b 0x318e07c8d72939f 0x337c6b9c2791ced) (w 0x369608e8b951206 0x388e05882af16d9 0x1f4439c80f90ead 0x23cc0754c399872)) (q (w 0x17403f809891e7 0x39162868aa49c87 0xa4a593c30b164d 0x22643ed4e779a62) (w 0x3a3630d82e49133 0x34c473b8a71088d 0x1a4433f869b0bd6 0x1c1c085872894e3)))))) (q (q (q (q (q (w 0x308a07ac0f518c6 0xa9415181e7030a 0x30660608c1898c7 0x224458080c10259) (w 0x39de06081309a63 0xa8263ac15718e9 0x2d9445680c1025a 0x6dc1548c1c96cb)) (q (w 0x207a74bc2e505c2 0x232274dc7410226 0xafc49581c91842 0x3aae0bb899e9d4f) (w 0x4b2707ccdf1c1d 0x3abe2cb82430106 0x90c12281d112dd 0x8f24b7c15b17ba))) (q (q (w 0x3ac65eb8ce1186a 0x3ac40aa8c370481 0x2c1e47a8b069d63 0x18b6694862d0e95) (w 0xfe2759c0fd0791 0x16146c44eb591f2 0xe8c0548a769b13 0x9ec13a8c1e9d6f)) (q (w 0x3aee5d781b49d73 0x34ca75ec5890ba9 0x2b92699c0eb10b2 0x3afe63e82bf04ea) (w 0x3afc13a89191cf9 0x324663e82bf1922 0x293273ec18b19d1 0x146463f4ebf8afa)))) (q (q (q (w 0x3b0e122893c9d83 0x95c2f14ec585c2 0x29c4b98bde9d8f 0x26c62b489b097bf) (w 0xd61eb80350ca5 0x2eda1ebc3b9142d 0x69c4fe46538a36 0x144463f4bb794d6)) (q (w 0x386e2428e1a9d93 0x371a765c4831025 0x34f2766c86509aa 0x1c02767c27904e6) (w 0x20843b18ed1820a 0x3b561318d3c9da7 0x3b5e19f833913c5 0x324c20b8cf51095))) (q (q (w 0x343276cc821081e 0x2d843e74edb818e 0x3a762cb8e9c9dbb 0xa9a76fc0451a19) (w 0x8f4770c1eb008a 0x134a771c5d303d6 0x16144604ee58b2a 0x19cc49884449183)) (q (w 0x162c137823c9dcf 0x3b960ad8ee49dd3 0x3bae2e982630479 0x23dc115863707f1) (w 0x2ff231bc5d30bca 0x2ff62e9839b0746 0x14fa776c5251035 0x303e2e984eb181e))))) (q (q (q (q (w 0x764777c0a710bd 0x3bce56c8db49de3 0x2fa77ac67916c5 0x112a05fc0bb0152) (w 0x8542e54ef78746 0x174c2bf85b91df3 0x25964b28bec9df7 0x18aa77ec0550ec9)) (q (w 0x112a77fc00f15c2 0x162c57f4f018d02 0x3c0e61a8ae495ff 0x3c162de853115f9) (w 0x14fc28c84e914f1 0x29e6312853d13fa 0x1ba2783c8dd147d 0x2c72784c0a91e02))) (q (q (w 0x355c4858c0309d2 0x13ac64285bc963b 0x3c362c2855c9e17 0xc963c684270649) (w 0x15942b0849d0cd1 0x19a630d8980893b 0x3aa4c0c5851a2d 0xe6c05083f511f2)) (q (w 0x2be61b48af908ba 0x14fa68bc0450ee1 0x2bbc24b4f0f89d2 0x13ac49d8587148e) (w 0x15fc77c85bc948f 0x2bbe28685311a1e 0x3c4605d8f01114d 0x31fa645cc8b0b79)))) (q (q (q (w 0x1e1263fc51b0386 0x337c00485190856 0x15fc4c18bb714d6 0x293475f8a47095a) (w 0x29ae0048d86948f 0x16d428d8c850afe 0x291445d85390b76 0x146c2868a6a990b)) (q (w 0x3afe64284eb148a 0x2468a89891b0d 0x32142758a4519be 0x3c560e1853c9e27) (w 0x24e275fcebf1e26 0x394c72c8d551262 0x3d405080ef0c0e 0x121415180550c5a))) (q (q (w 0x2fac24d85630baa 0x118458e866f0a1a 0x13a45228ae114ae 0x83c65a8143190a) (w 0x15fc2dc8265042a 0x5745e540f59d7e 0x15fc2dc826509d6 0x143464285331d7e)) (q (w 0x15fc2dc83a701ea 0x6bc4c440f59d7e 0x28e42e3836706b2 0x265c27485a70a66) (w 0x3d42e9858914f2 0x158e4a88ad086cf 0x18b42b18e851911 0x146c0db80550ac7)))))))) (q (q (q (q (q (q (q (w 0x14e42c58277048a 0x16242e98a791176 0x15fc07a83670b7a 0x29140e38a6a8b4f) (w 0x162453c851b1273 0x22ec29c85a70ba6 0xd9e52380f506ce 0x3aea2d3cc031519)) (q (w 0xecc1f64a798a66 0x29ac10dc21b0276 0x242c2be85cb1e16 0x169c28d850d062e) (w 0x291407a85890dba 0x146c286893887db 0x9dc2b149398a7e 0x24e42bf85bd048a))) (q (q (w 0xfb4274853f036e 0x169c28d850d00aa 0x162c2c483670dba 0x3d65228a4701ea) (w 0x2e1c4c28c111291 0x2fc24787b30d22 0x1f3c39887d1058e 0x302c3a78c290fae)) (q (w 0x2eec3ab43678552 0x234c24788070e72 0xb84323864d0c0a 0xd9e1548c0b06ce) (w 0x206c1f6c5251039 0x2a342be83668ac7 0xe5c1c38d571306 0xd9e52380f5072a)))) (q (q (q (w 0x1dc3e780bf158d 0x1f443cd87cd151a 0x269205fc7d50e9e 0x1eec4108a8d1a32) (w 0x356c3ab89931032 0x193431c88d3091e 0x162405f82e10c8e 0x166c1b385850b16)) (q (w 0x302c1ca8397070e 0x34ea05fc2a901ea 0x171457783678a4a 0x235c17049398a36) (w 0x2fc16b8c291a5e 0x302c49c82a9070e 0x262205fca4701ea 0x6dc6878cb31a2a))) (q (q (w 0x30a469d82e30a4a 0x193c4c282a905ae 0x2a346a149498d36 0xb6417181b71966) (w 0x302c1ca83971852 0x162c75d49938552 0x260c29d857d0b72 0x264c0a2819d0346)) (q (w 0x123c34d864f1292 0x24746058939070e 0x6744c483ec9273 0x261449c8d2f1036) (w 0x3d405f8245123a 0x1b5439c40bf948e 0x2bf21f6c7d10f76 0x24e61cb81450a36))))) (q (q (q (q (w 0xa5468781811311 0x1db415780a70a4a 0x2464701494999be 0x123c34d85eb1292) (w 0x30a469d8d2f0d62 0x302c1c3893900aa 0xe5c4db89828d63 0x2fc35889191273)) (q (w 0x355205fca4701ea 0x394c72b8e591d6e 0xe5c49c84b701de 0x24ec09e80551816) (w 0x9fc3168177189a 0x27942c484eb0b7a 0x1b6c0a089830afa 0x2b4446282e08d63))) (q (q (w 0x18b435882a9118b 0x9140bb827f189a 0x15f44f285bd0b12 0x13ac36d80551306) (w 0x302c05f813d0282 0x3aea05fca4701ea 0x1ee2358c537031a 0x334435849499a66)) (q (w 0x26142c585370a62 0xb0c48e85b90b7a 0x14de0a1857f042a 0x25b42dece2d1291) (w 0x1a6c3078ac70142 0x22c2358c387091e 0x22c6034862d0b12 0xabc40e8dbb0f75)))) (q (q (q (w 0x1c644a988530a4a 0x1f4440d87390f46 0x9dc13288b10d62 0x12dc2e58f0507ba) (w 0x1544c185371272 0x2fc0a181470afe 0x291c1be8c0b072e 0x12b41d040bf81ea)) (q (w 0x1c644a988528743 0x231229bc7d10f46 0x9141548461131e 0x22c616b8d1e8d63) (w 0x1184696851b0b8d 0x22c6230898f1162 0x279413f85890c59 0x85460586b11162))) (q (q (w 0x1d5416b8df68d63 0x166c3588efd0eae 0x9fc31688c48d63 0x1542c48245183e) (w 0x169c57a8535145e 0x263c60583950d62 0x172c64582150552 0x171a2d3c4610742)) (q (w 0xe842d3858b145e 0x2fc23088f508c2 0x2bf205fc0f5148e 0x162c70340f58a1a) (w 0x169e0e18c208743 0x146c4c4811917f5 0x1ac661a85b88233 0x3fc42948b18afe)))))) (q (q (q (q (q (w 0x2316137889e90a7 0x345249cc18b1d2d 0xe7418d4949830e 0x107403683f49327) (w 0x28be12989b2936f 0x60e1a786270305 0x112c0c9802706ba 0x1a1414b829317aa)) (q (w 0x153436186c10bd6 0x3fc4f6434f8176 0x183c17088630c4f 0x2e42431c0ff0c9e) (w 0x8442b04a478142 0x3392535c5d3043a 0x39ec1784a8d84ce 0xae458485d3151a))) (q (q (w 0x3e43a94aef828e 0x18145dd8752963b 0xaa458e82e30c8e 0xa3434b87cd036e) (w 0xd5c6bc8038963b 0x8440278ced036a 0x28400782a5054e 0x191c302875301da)) (q (w 0xbda01cc7cd05c6 0x62c0e48c1d18be 0xe1c24787f6970f 0x300e1ab8cec97f7) (w 0x2ecc25f8a8f0c55 0x2a3e0c58d79036a 0x317e4688d5d194d 0x382c3e68d7f0e69)))) (q (q (q (w 0x1bcc3fb811b0222 0x1bce271853e8223 0x32160cb815f056d 0x299a644c2151985) (w 0x3bfc49d8c0f081e 0x299e0888d7b0ae6 0x61415d81c11839 0x177e13a85de9917)) (q (w 0x327a634cc690b4d 0xf02653c91d15b2 0x159c3c4804d08aa 0x11560f38ded0546) (w 0x330e0ab8e2f1765 0x11540c58c450c56 0x16341e584991572 0x6d216fc2df0022))) (q (q (w 0x2b6448e4ce582ba 0x34ce02781f69a3f 0x200a61fcc3f1e05 0x34d43154d7b85be) (w 0x22c42dd857d1876 0x62c68e8d6b0b72 0x2b6400885430ff6 0x241c12287fb1a3a)) (q (w 0x1e7c1268715049e 0x441e5818b0f9a 0x33941c08ace9163 0x4f457281a312c6) (w 0x2c5269ac18b0286 0x22c46bd4b158906 0x191c49c83ca9163 0x35ee23384489ad7))))) (q (q (q (q (w 0x1f3445881111ad5 0x3b43a94d6b8022 0x7445c88d7f8142 0x181447483cb044a) (w 0x443cf81111ad6 0x2ed446848b19162 0xf2c0c582bf1ad7 0x35aa458c0111162)) (q (w 0xa340c581b50d2e 0xf2c458814b0022 0x1a5e0a18a3c8797 0xe40768ac3148d) (w 0x2c7430287f50ea6 0xb2417187350c8e 0x5ec65c8ae50552 0x287c5708eff02ee))) (q (q (w 0x6dc1e587cd0222 0x52c008818b036a 0x287e29087ff1162 0x34d41c18c75039d) (w 0xf2c29489850baa 0x22c40a5818b036a 0x174c00885210ffe 0x291e1c0850a947b)) (q (w 0x14843ff818b147a 0x17146b54a3d8022 0x28f269ac18b0a0e 0x34d44cb85d505be) (w 0x14843ff8011143e 0x2c7401c87f4932f 0xaa41648ac30e6a 0x6d40db83cb0222)))) (q (q (q (w 0x22c40a580110316 0x35aa01cc5210ffe 0x14843ff80110316 0x287e0888d7e9163) (w 0x22c450f80391721 0x241c49c86470c0a 0x1f3429087ff132e 0xb7c00881110796)) (q (w 0x14fc1bd84ce8073 0x35e4271815705bf 0x287c68643cb8c56 0x234428d83cb03ca) (w 0x160454b85a09163 0xf2c16185c90ad2 0x192c43287fb030a 0xb9432386051162))) (q (q (w 0x17224cbc111049e 0xf2a51ec2c3141a 0x22c44cb8a3d1876 0x181400880391002) (w 0x44412782e50c8e 0x62c4c448b18f3e 0x265c4588d54932f 0x22c600880391002)) (q (w 0x1a6c3078af70ea5 0x1cd43fb8b39091a 0x2844da846101b6 0x35541e5896d0432) (w 0xafc17a82f10e2a 0x37640e48a979d4e 0x1e7c08888b10f9a 0x4401c8801132e))))))) (q (q (q (q (q (q (w 0x4446ec8a969163 0xe440089970f3e 0x1e7e45881b70022 0xf840908d9f0131) (w 0x317c48080c717d6 0x4fc01c880111a2 0x2a5e00882c30b96 0x127e24f83790a7d)) (q (w 0x25b410c8217152d 0x200414282830796 0x307210bc0110072 0x146c1e582c30366) (w 0x17546ce837d0a7a 0x1604031821e8507 0x146c1e582c303ca 0x234429f853b1306))) (q (q (w 0x1b4a031c7fb0986 0x25c30485691672 0x240401f8a1f043e 0x7946cf81210546) (w 0x234409f82c318be 0x18c0da81850796 0x166c1418907042e 0x6dc00880391002)) (q (w 0x1aaa031c79f1162 0x18c6aa416982d2 0x4401c8801132e 0xce41f0843680c7) (w 0x15fc5028a4d04ee 0x31a42658eff0c56 0x35542c3897b09be 0x265c03188051436)))) (q (q (q (w 0x18e01c88010022 0x2a3c0c5850d1479 0x440318497130a 0x21a2031c0391002) (w 0x14f429c81b709aa 0x88e111864a842f 0x295c1b785331a41 0x2342141cae10afe)) (q (w 0x21e42b4828597ce 0x201408887f716a2 0x91450d853f070e 0x734178817d04f2) (w 0x44031862b057e 0x169a0e6c0391002 0xe44008011057e 0x12745f38c3c8797))) (q (q (w 0x343469389b50a1a 0xf2c0e681e70af6 0xe44008a1b057e 0x12720e6c01100c6) (w 0x4fc0f38c63187a 0x146439543cb97ce 0x15ec6bc85790ff6 0x15ec3158d790eee)) (q (w 0x4403187fb050a 0x303a142c0391002 0x299a355c9e5109e 0x1aac12287f7156a) (w 0x161427585d51972 0x1aae3e687fb0222 0x3b407780730145 0x123c23385548147))))) (q (q (q (q (w 0xa643c445558222 0x13b475d849b062e 0x1fda276c53f0de6 0x174c27683870aaa) (w 0xb2439a80630ff6 0x200400882c31af2 0xb8432688d30072 0x1f3408882a9120e)) (q (w 0x2ae46aa44ed839a 0x1aac4c78ad309da 0x4401c880100c6 0x14f2276c1cd0552) (w 0x13b423085c517f6 0x241c170864d11a6 0x1f3403181110d56 0xb0c6bc82a9039a))) (q (q (w 0x13b601c88010022 0x241c29d822305c1 0x15a42b985c1100a 0xb0c3158d7909da) (w 0x44400882850552 0x1f3403180391002 0xb1c2d34063839a 0xe44008063039b)) (q (w 0x1341e040118022 0x24aa01cc3dd08a2 0xb0460f406384e6 0x16745f64223858a) (w 0x18d403b8c091a0e 0x1a0c35f88f70d0e 0x226c3e742858746 0x191c3678a0a8783)))) (q (q (q (w 0x13b60d78e4488a3 0x2d822aac4190921 0x171620c8491121e 0x1a0e3d685230f51) (w 0x2a52355c0b11af5 0x14943d546d38a1a 0x1dde28689288e57 0x1de23cfca0307e5)) (q (w 0x116a1c5c38b071e 0x1654484438f8192 0x226e07c86d490d3 0x2ab2458cbb50d5d) (w 0x56c45889078316 0xb0c1638dce9163 0x1aba458c1551162 0x68c6e749098182))) (q (q (w 0x280e10a81b5186e 0x8c611c82310485 0x8c2505c1eb0d5d 0x22c450582391406) (w 0x8c65058869120e 0x22c6131826d1b9d 0xf22483cc6716bd 0x3abc18c8801083a)) (q (w 0x3fc5568c3709a2 0x5f43ed8e4b0ec2 0x8d46e7826702ee 0x1c8c118822f0466) (w 0x254211ac8491162 0x3a747354a03836e 0x22c411882330d5e 0x373a119c235042a)))))) (q (q (q (q (q (w 0x8ce119826504de 0x8bc119818518e1 0x3b84357422f8462 0x165455642338462) (w 0x5546c742358baa 0x8bc41785d30476 0x8d4119829b0532 0x39aa117c2330316)) (q (w 0x2f4c3578eaf00fa 0x8cc11782310366 0x8c669c87ce845f 0x2d8c1fb8dab0ea9) (w 0x1f2412787b28467 0x1ee411883c0846b 0x1d8c7698b2a8463 0x2ec3e243c18f5e))) (q (q (w 0x37f43e84a0b9022 0x299e2c38da8943f 0x154415185c308b5 0x22822a8c5d30aa6) (w 0x150c66e45538b16 0x4f428d89569143 0x2a5e0e38bb2951f 0x2bba55acccf1961)) (q (w 0xaec6ac4ac384c2 0xaee58481c1030a 0x341a577c58d1865 0x1bc1fb8b0991e2) (w 0x6f259cc41d163b 0x156c24d8d2709fe 0x2fa2a7c58d0a9e 0x2b64533455b966e)))) (q (q (q (w 0x93412787251096 0x260a5fdc833048a 0x211a58dc3971636 0x261472985231312) (w 0x5ec45d4c33907a 0x164c70d4c3d8c4a 0x172c5068ae498bf 0x93407f8b7698c7)) (q (w 0x26c1a389be98cf 0x19c453f409b812e 0x1dc75a8b2a868f 0x664278018937f) (w 0x6d4638c1c31845 0x287a658c1df1d52 0x1c643ab80ff81fe 0x3b743e64d219d0a))) (q (q (w 0x207a69cc7dd1a6b 0x27c40c4d599c66 0x24645468c22813f 0x35ae15d81df057e) (w 0x36da6bcc18b0a0d 0x8ec48f8ac302aa 0x349a48fcd6b0ba6 0x247c561c4ad0956)) (q (w 0x345417382a0923f 0x99c13082bb156a 0xaee6b5891f1586 0x6b44c285071559) (w 0x84c11d8cf91256 0x174c2bd83a718ee 0x326c6db491f8b92 0x9142b48874956b))))) (q (q (q (q (w 0x34145a88117156a 0x247c4d78ab504d2 0x2a342e485cd08c2 0x11344f0491f9232) (w 0x15762e987750aba 0x99e0aa826718d9 0xb9e60f82e71b6d 0x99c17384831881)) (q (w 0x247c16882d3059a 0xb3413382e68eeb 0x37ba173c4ab05a2 0x337c0e4812b09ea) (w 0x247e2e98009183e 0xf410f85bf1681 0x27c411e811f008a 0xf62e98d8503c2))) (q (q (w 0x2a3448f8c6504c2 0xb9e3ba82e70956 0x146c48fc5151559 0x1dd41738ab58be2) (w 0x2054036885885cf 0x1a6c30784830eca 0x3cc15d87c9091a 0x20142308727120a)) (q (w 0x26bc6828b5105ce 0x2ad42e681430b92 0x9a664d826905a2 0x3cc03480eb0ec9) (w 0x1dd45ee8e7e8eeb 0x1c0c2f0869b0c1e 0x984079892b1092 0xb9c5468cc718ca)))) (q (q (q (w 0x99c6f3477584d2 0x267467c8e7e935f 0x24ac424877508c2 0x26bc5468cc704c2) (w 0x1d92134c2e704d2 0xaec3e482690176 0x120c40a426985ce 0x3baa134c2e704d2)) (q (w 0x9ac64d42bb83c6 0x148440e42e784d2 0x56c0da81870eeb 0xb9c0e0881f1cc6) (w 0x26bc0e080d8935f 0x17c42888562951b 0xb9e17389af151a 0xb9c16682671a5d))) (q (q (w 0x39945fa8cf8935f 0x34bc13089af1256 0xf24d7c2e704ce 0x9844d78c7705d6) (w 0xf617382671a5e 0xb9c1338c651a5d 0x2a36291881e935f 0x9a201ec03d135d)) (q (w 0x8f46c6821312be 0x257e130803d0ba6 0x37e24d7c2690079 0xe842bf83fd0122) (w 0x98417589af0ba6 0x2466328c7712be 0x9ac5f782671b6d 0xb9c13485d30b36))))))))) (q (q (q (q (q (q (q (q (w 0x345201ec091007a 0x35d2048c17112da 0xfda130c2650aee 0x9a620c826780de) (w 0x33da135c5d30aa5 0x6f455e899d01b6 0x9ac2ea41bd857e 0xb9e2b98b8284d7)) (q (w 0x37821fec57f1bd1 0xf41354553870e 0xeec041840c807b 0x2172135c5910646) (w 0x2482206cee1033a 0x274c0ce809119be 0x8540b881ed0b22 0x224442e812c8123))) (q (q (w 0x90c0488b009243 0x2460f68591047a 0x34024afc4751629 0x50c61d429b8536) (w 0x11d623a8b56935f 0x274e62c89af0a3d 0x173a55ac8651b8d 0xb1c69e4ac38b02)) (q (w 0x2c5620b848c9603 0x162c5a0ce4d0475 0xc341d58bc496af 0x25ee2c3897a9707) (w 0x14fa488c5891221 0x12ac37a4bef89d6 0x2fd61668df28deb 0x19ea61dcdc11871)))) (q (q (q (w 0xe6c5f448cb9196 0x2b061648ac097d3 0x3c32620c58718e9 0x286c05f4c598ae6) (w 0x2a8e2408aa298cb 0x157207fc08b01fd 0x98c4f8455d9a0a 0xf0e1b783c293e3)) (q (w 0x115263ac1411de5 0x32cc00c44558ba6 0x2e0e18a8b828033 0x2bf24e2ca451389) (w 0x121454c4a459232 0x2bf62e98eb09533 0x2f7a092c1250c45 0x128c0b4462381f2))) (q (q (w 0x2ce61298b3882d3 0x86a2adca1b0ab5 0xfbc119421b843a 0x8ce2c284ee843b) (w 0x38a21f7c2c7187d 0xdbc57c44ef890a 0x28ee2c78a3a95f3 0x1a2efc5850bbd)) (q (w 0x12045c140078b36 0x2a662c98a989707 0x36724ecc48313b1 0x50c1f74bdf8ba6) (w 0xa0e13b828287df 0x15924b7c59512dd 0x126a2a8c5670aa2 0x2a0c1fa456589ce))))) (q (q (q (q (w 0xe42a785608acf 0xafc15189b50cfa 0x19f620b88748a9f 0x30fe16382c319bd) (w 0xc5c2e5836f189d 0x15cc27384e5187e 0x32ce1c38ac698ef 0x1d5a4c8c9910e95)) (q (w 0x172a559c74f1566 0x7fc6424cf7987e 0x33e60588738990b 0x2de26b5c1a112ad) (w 0x24647044b79859a 0x396c38c4d7b857e 0x26746114d7f821a 0x1c5c03587a09b1b))) (q (q (w 0x367608e89029b1f 0x346a6cfc2c916c9 0x33926d4cd1913ea 0x38ac0764dbb830e) (w 0x26443b24d1b9a36 0x8d611a87989bc3 0x1eb43ed824f1091 0x1b9c12988769bcf)) (q (w 0x1d2c3b287070ec2 0x240a43bc7570eba 0x6a45274ded81e6 0x10a47214df783ae) (w 0x31b427f8a4a9bfb 0x292e0e381551d52 0x380e29e817b0a71 0x360609e8d810935)))) (q (q (q (w 0x3be250ec57b1439 0x71c6384e078432 0x45c5ca80f698e3 0x6c425f853e9c13) (w 0x386e1a98c5c9c17 0x38a628286f50a15 0x76422588db052d 0x12e42ec48db8746)) (q (w 0x3a643ed4e2d8962 0x98c4f88d849c5f 0x1dc3ae49f18ba6 0x213c5be4e338f52) (w 0xf40084b7d87c2 0x10bc203400f801e 0x14544b18c4e9c87 0x3cc6b98c0a8a2b))) (q (q (w 0x2fbe0e38bee9c97 0x15ec4ce807b0ac1 0x243c4878480f7 0x1ee03d8c2319be) (w 0xa4401181910249 0x96c3b240238526 0xcbc1e947858e0e 0x1640cc80d687a7)) (q (w 0xc2432e85f70bc6 0x35e725811680b3 0x7bc1dd826b1931 0x209a0ccc58f090a) (w 0x14843e1426b8a46 0x261c4224c998f8a 0x17224c3c7d90f56 0x85a725c58f0b06)))))) (q (q (q (q (q (w 0x32fc1504217849e 0x396e16181e71be6 0x26da68ccd191c55 0x29dc07548f991f2) (w 0x38ae2b989e494ef 0x346c07880f90c85 0x114620e845081e3 0x18ec6838a611349)) (q (w 0x190e30485e50c0e 0x18ec4d2898d17d9 0x9343e7498d8d7a 0x36cc3d04a618e2e) (w 0x398e0ac8b569b67 0x1232735c1c71b2d 0xb8c170848f07a6 0x181430086470d22))) (q (q (w 0x2eec73dc2af0c0e 0x205441184670162 0x3a1641a87950fe6 0x1d143e4803d0fbe) (w 0x12140074e998906 0x29c74c87b1147e 0x35b274cc7450f92 0x2ca41fa4d6d9a22)) (q (w 0x3c3a74ec67111d2 0x383a753c3171306 0x24747158d57042a 0x12640294d5783ae) (w 0x11ee23d85569d63 0x155e3d1885f0ead 0x17542ac86a90261 0x120c1ab850b130a)))) (q (q (q (w 0x2c3c76b83168ab3 0x3ade30788b28d53 0x1b64248852b0b49 0x1e6c3348eb70d36) (w 0x2bc275fc7110fbe 0x12442d28ebf070e 0x108c75b869b0db2 0x1e6c07f86690fbe)) (q (w 0xccc01a40ff8e22 0x2bc603f8770806b 0x1404668c1af19a1 0x30c62c68c308a03) (w 0x2e4275bc0c30ee1 0x3adc6e04ebf915a 0x3adc1de87709d6f 0x1dc41de8c029d6f))) (q (q (w 0x103c63287de9dbb 0x38bc3e8848d162a 0x30e409486050d22 0x31c3d9888108c2) (w 0x1cc476e8771077a 0x120c257874f1d6e 0xef47588c029d6f 0x3adc3eb858d0ee2)) (q (w 0x277476b8d689d6f 0x1f5476e8771008a 0x3adc3e683b70902 0x301660287de9ad3) (w 0x24d26abcdf71aad 0x161465342b98572 0x5fc1a449358ae6 0x1bfc08187608693))))) (q (q (q (q (w 0x2f5275bc7db194f 0xc5a142c3a3050a 0x1f6232fc65f0b62 0x14843ed4edd8a42) (w 0x3bce05d844a9dc3 0x363277cc03d0ee1 0x336c3fc4d8d91ea 0x129425088091062)) (q (w 0x1fe620b83f2894b 0x1ff441f8b471035 0x90c0be8ce099b7 0x2082121c4a90482) (w 0x1d9277fc763141e 0x212c40a872719d6 0x276c3ed4ceb900a 0x242782c7d10dde))) (q (q (w 0x27bc099804d0092 0x300a4f7c1ed0b22 0x1ca2785c049008a 0x4fc4e14f0d947e) (w 0x3c3e18c89be9387 0x3c4e266817d09e9 0x3c5e0b9800702b9 0x2ffa78cc5690cf9)) (q (w 0x2ec278dcce319be 0x16c45964f1d8362 0x12141c28a99169a 0x213c1d645b18646) (w 0x2ea21d6c5b11306 0x2d361ca85b186a6 0xb2e16582cf0011 0x2ec25d4cdaf1035)))) (q (q (q (w 0x35ac75d4daf8366 0x6d40ad883e9ad7 0xb244484f1f8a4a 0x3c8e4b585d49e43) (w 0x1ac57b825311fd 0x31606282bc91ff 0xaf64b584171095 0x200a57bc42310cd)) (q (w 0x3c9620784171532 0x1f72793c3910e01 0x71c16f4f2985c6 0x8a216fc4e302ae) (w 0x28342db4f2b84a6 0x3cb62e9818b186a 0x34f429082df108d 0x62c0c284971086))) (q (q (w 0xb7c0e18d3c9e5f 0x125c4218521108e 0x6dc0e48f289e63 0x8401481829e53) (w 0x35414a8449032a 0xa6300863b1262 0x28320c1c41d04cd 0xb0c58041958316)) (q (w 0x1434668898884cf 0x334607687629603 0x2f2c72984c316b5 0x3342799c6250a7e) (w 0x3cd614a863f0c1a 0x2d2279bce4501e9 0x212c20b880312d6 0x2084248840f18ca))))))) (q (q (q (q (q (q (w 0xe1c79b88430a4a 0x16042e54f379066 0x138469e83170cde 0x394c28d851902ea) (w 0x189429e853f1796 0x334430286911e6e 0x16061548833129a 0x3b3c59d85e51371)) (q (w 0x394c28c814b0c12 0x2f2c7998cd119ba 0x1ebc50d86250a7a 0x26e64958245007a) (w 0x334430286911e6d 0xaa42c087dd1372 0x260c3378ac28b03 0x34f44198535072e))) (q (q (w 0x1eba29ac1c70386 0x84c67d884b042e 0x394c2b482190afe 0x30ca109ca930b9e) (w 0x84c33789ab035e 0x34f40e487dd1066 0x334210bc1c70386 0x2fec17286470c0a)) (q (w 0x125c72988bd0f5e 0x85c299850d0a32 0x7243ee894d0a6a 0x3cd41548581036e) (w 0x33ec3d74581851a 0x14f22e7c24517f6 0x5d473449ab948a 0xe0c26849b9827a)))) (q (q (q (w 0x9c42c5823c948b 0x2cee1368ed49587 0x1f1c5c88211111d 0x33762308e0697f7) (w 0x2ec3a182230f8d 0x3b2a767c8330152 0x68c15287c70176 0x1f1a76ac0a10336)) (q (w 0x204c05d8ecf1842 0x3b5609e8ed50906 0x3cbc799c1e50d41 0x333415282a31ca6) (w 0x62c7978e529e6b 0x261462e8e529e5f 0x3cbc5d98f378702 0x28479a8ecf0582))) (q (q (w 0x2ec3e380a90e86 0x2cec5ee4ecb9d96 0x1b403b87250f5e 0x6b42664b3b80d2) (w 0x174c44782a5092e 0xb0479982a2835b 0x2a405d87430f8e 0x5ec5224ecf8142)) (q (w 0x204c7678d3d02de 0x3b2c76a85d30906 0x1f1c160888e948b 0x204c05480bb0e86) (w 0x211c0e384831a7a 0x291441e8e530a46 0x29160508ed51d96 0x30ca765c38118b9))))) (q (q (q (q (w 0x3cdc3e385810302 0x3b442918847148a 0x1c02619c83d1042 0x55c69e8ed913b6) (w 0x16044238c33030e 0x200c07686050d22 0x1f1c4108ed1090a 0x3b3e0c08a450316)) (q (w 0x13fc3808d930b99 0xa541548ecf17be 0x181c302863b0d22 0x1f1c2c080ed108e) (w 0x30cc52281810316 0x212a14ac8211da2 0x103c20b82450b76 0x1a444ed807711e6))) (q (q (w 0x181438087af108e 0x52c0ad84bf1c16 0x6d45238cd106fa 0x30cc52285d3052a) (w 0x208476884851006 0x1194194843a852b 0x2c5447d8a0f08c6 0x14fc42584d5082e)) (q (w 0x16ee76887f113fa 0x324c3ee8a2d0e85 0x2b1c77f85cf08ce 0x7442dd8387072a) (w 0x21942f286910456 0x23cc3048605048a 0x211c3d78077147e 0x2f7c290814b02b6)))) (q (q (q (w 0x3b4414a84971086 0x121441088131006 0xa566198a450906 0x105c425827714cd) (w 0x264a2e7c40f1926 0x1824194838b11ee 0x173c07588fb141e 0x198c40988031676)) (q (w 0x19642938483090a 0x20c43f884f71042 0x14a461984af148a 0x40c0e181c71a7a) (w 0xa5438081c90fba 0x123429989d48cb3 0x191c34884cb1e52 0x3ac47d86050632))) (q (q (w 0x20844018b3b0b9e 0x40c32c8497090a 0x71c38087dd1a7a 0x29142e981c30392) (w 0x276a32cc2951866 0x3ac30286911db2 0x200c61981431676 0x211c4108ed1090a)) (q (w 0x198e3808a450cb2 0x23ba4c9ca111041 0x2d6469e89d58702 0x103c7928c931096) (w 0x198c38083911326 0x121441088031da2 0x196442385211086 0xa565228c33052a)))))) (q (q (q (q (q (w 0x1d8a32cc20f10d1 0x161c15e4295852a 0x56c00342bd895e 0xb5429a82168cc7) (w 0x70c69e8ed30a1a 0xe5c2a04217838e 0x394409847309c2 0x6740d0819f0176)) (q (w 0x20cc3e3818d0b02 0x34320cfc1811da6 0x67c0d0cf2f03ca 0x1484423876300ba) (w 0x67e72986a11086 0x16020d0c1a10d41 0x1d0c0d087c7014e 0x211c3b18ed3033e))) (q (q (w 0x67e0c088430a42 0x3b4c1c38e6f0921 0x1eba0d0c76300da 0x219477284cf145e) (w 0x3bc1e486090632 0x6844fe884b0366 0x1d8c7698c9300da 0x210c2908847092e)) (q (w 0x200a0d0ce530e4a 0x125c0cf81a11b5e 0xa542ea419f9ca6 0x14fc3028ea08343) (w 0xaf44b584c30782 0x67c0da815b0342 0x394c2908525108e 0x19520cfced31086)))) (q (q (q (w 0x3c9c1b083cd0c2e 0xfd42488b150652 0x181447b869107ee 0x3b4c41887f10c12) (w 0x1dc07783c192d6 0xaf44b5884b0f5e 0x1d8c76985870b2a 0x1754257819f09ee)) (q (w 0x2b3c4254541852a 0x2ebc4bc46559e4a 0x14fa392c92718ba 0x140628083771d76) (w 0x148c423898519a5 0x67e0cf8541107a 0xa542c580071095 0x604280850a8a83))) (q (q (w 0x150439287c70b02 0x26140cf80a11da6 0x20f429188471ca6 0x212a280c2950baa) (w 0x12bc2c382bd0782 0x1dc0508ed319a2 0x11402588690f5e 0x67c3508b531006)) (q (w 0x13dc0d087630a02 0xca42dd83a88783 0xfdc1e6838706c2 0xaf46048491091a) (w 0x210c29088470342 0x219447b86910782 0x334403b86090c0a 0x12c40188690f5e))))) (q (q (q (q (w 0x1a840198b53008a 0x1d8c76988310fe2 0x67e280819f0142 0x14342e481951299) (w 0x191c79482a9042e 0x1d8c76980ed0c0a 0x71c69e81c90fba 0x28420d0c19f0386)) (q (w 0x211c79387631da6 0x20f414a86550342 0x6860d088470a46 0x2ec409835711dd) (w 0x1d8c0d1888f0f8e 0x85e0d080a1033e 0x148c41e8b3b1e45 0xaf610b8763052a))) (q (q (w 0x6bc5e3831f0ab1 0x1d0c40983571642 0xa5441986230176 0x6843b180a1036e) (w 0x211c38081c90fba 0x34f45fd819f057a 0x67c15e8847038e 0xaf610b81a10142)) (q (w 0x34f40e288c70fb9 0x223c15382a90422 0x6dc3b18ed30316 0x85c0d080a1033e) (w 0x17444094217857a 0x1f1c05380bb0e86 0x2843b18295042e 0x4fc13341a18342)))) (q (q (q (w 0x67c0d08e531e62 0x6bc5da86a0842f 0x133a10bc19f042e 0xc6423082130a66) (w 0x1a441fb848d0a6a 0x1814154894d11ee 0x6c407788c70c12 0x1d8c76985cf1676)) (q (w 0x3cc40a18497036e 0x211c0e487dd1ca6 0x67c0d088430a42 0x3c744014213842e) (w 0x68424b8e530426 0x5ec5a7419f833e 0x84e0d18d088343 0x56c45e8cf10485))) (q (q (w 0x14644e242178b2a 0x67c41042678616 0x33ec10982a0833f 0x2e42109c15b036a) (w 0xf472688691a2e 0xaf61d18f10852b 0x3f4785819f0f9e 0x69c1a686ef125e)) (q (w 0x232a1d4c74f11de 0xf063e78d390176 0x1f7c2b0841d1806 0xea461482650432) (w 0x1f43a787cd0e22 0x345c77c80490106 0x56c2ca81b5186e 0x33ec01e82950f66)))))))) (q (q (q (q (q (q (q (w 0x1dc21d4c86900d2 0x140601e88691e16 0xf0229ac03d190d 0x16542808535126e) (w 0x3abc03482950f66 0x1c443a7804902b6 0x21a41d4877100fa 0x1b41e043a9807a)) (q (w 0x12c0278c030e9e 0xa543e683a90f66 0x1f3462d8ef9007a 0xe8c1a743c1807a) (w 0x124c601874f0f9e 0x7e463882711e26 0x1f540f0804b009e 0x7443d984f702b6))) (q (q (w 0x165414a819f0752 0x1f341d4812f007a 0x78601e83c10e22 0x6d4107826d1291) (w 0xf0438881e1127a 0xf41d4815b0faa 0x24f40be8cbc83c3 0xea40ad8aef007a)) (q (w 0x1b347438a1683f3 0xea40fc81e1127a 0x7860ad8595052a 0x56c789898b1dc9) (w 0x78424b8595127a 0x166c29088be83f3 0x12bc11081f9052b 0xf40f084970fb2)))) (q (q (q (w 0x7840ad81af195e 0x12bc110829483f3 0xf40f084970fb2 0xa7465482428753) (w 0x16540fc81850532 0x78424b88bd02b6 0x30ac76f813a83f3 0x1f44e44243807a)) (q (w 0x90c01e818d0272 0x7e44348cfb0c2a 0x7e61d481e1092e 0x1c443a7841d1d65) (w 0x4ec041807d0f9a 0x13d40e186ef1852 0x6d477283190fbe 0x125c2ca8cc302b6))) (q (q (w 0xa5401e81f903c2 0x125c3ec84af0442 0x3b82121c03d03c2 0x2f74434820f18e2) (w 0x1f540fc81b50486 0xf40f087d902b6 0xf40f08edc83f3 0x2edc1bd89448487)) (q (w 0x98426f826f1e36 0x2aec1fb42958b2a 0xa543ef841d0b4a 0x219447b82430fb6) (w 0x1c4407e80ef0c12 0x1f34034807d048a 0x7bc0cc886919f6 0xf43ea874f0ee2))))) (q (q (q (q (w 0xf437781f903c2 0x78677087d88333 0x1cc2121c39b1501 0x66471742958162) (w 0x26e429f437b8a52 0xf9c1ee85608753 0x14064e6822a8783 0x217229ac15b16ad)) (q (w 0x30c40cf42c18582 0x118c23287788a83 0x16065ec819e8ab3 0x2d7a2ddca1b0e45) (w 0x125c1f7828705be 0x173e290872087df 0x5f464b45d18e46 0x153c10c8579050e))) (q (q (w 0x322c75c803d1a0a 0x307414e82f11232 0x276c4244287857e 0x2d444e588230e06) (w 0x1814348860910ca 0xa1c62a8569048a 0x322c75c8011199a 0x3cc07482f11232)) (q (w 0x18b405082bf05ea 0x33341438943007a 0x333414385d1057e 0x2492074cd05057e) (w 0x322c46480e9115a 0x315a074c2bf05e2 0x7046bd82b90af6 0xafc07481c9038a)))) (q (q (q (w 0xa845da812e81d3 0x72415f8c550316 0xa1c0d78a0c850f 0x14fa143c1c51af6) (w 0x47a14ec17d06fa 0x25b470380db81b6 0x232417a829d1af6 0x26d214ec2bf05e2)) (q (w 0xfbc4b6821901b6 0xbd414e85d50b32 0x3c0c0c589071192 0xa1c178803d1922) (w 0x26ba06dc2bf01d2 0xf407480db030a 0x1c0c082882281b7 0x161c26640e98eca))) (q (q (w 0xa7674e8690850f 0xe8c38b841d1029 0x123215cc3f707f2 0x332a1f7c9db0dca) (w 0x67a20ec71900de 0x12b46d844cd9572 0xc2c28c89aa8a9f 0x1856035870e8ba3)) (q (w 0x67a311c64301d5 0xe5c2fc46438af6 0x309a19dc4f30676 0xb9c0cf44f38a86) (w 0x26342308c0085cf 0xac40ea82928bf3 0xac6230898c83ab 0x267a32ac8c1033d)))))) (q (q (q (q (q (w 0x174c20246a1883e 0x109c5b944098812 0x2d4c35946cd8b12 0x148442246e581b6) (w 0x2122380c8490ddf 0x114c41f47258a46 0x1f7c5e08bb48e87 0x191c29188490392)) (q (w 0x6d40db80ed0c0a 0x208c2a9853e8ec7 0x26244c28889175e 0x20543a287650362) (w 0x1d943b184af0e4a 0x31c06080a108a6 0x1d1407d88228363 0x3043b281b10aa7))) (q (q (w 0x32dc49489588363 0x2bf40d181a90702 0x2d42392cbb5106e 0x30dc0b9840f013a) (w 0x1c943d8815d13ce 0x201441184af0ec6 0x59402c4725890a 0xb8c170835f040a)) (q (w 0x1f7c06a80d30892 0x1b9430089310c8e 0x105420886070c0a 0x1ec44f38a3f0832) (w 0x1fcc392883f10d2 0xcc0508795106a 0x154c01f804b008a 0xaa424288050eca)))) (q (q (q (w 0x1d144118467176a 0x16606388150182 0xe8c53b84671045 0x20143d88077099a) (w 0x6c441f8b5310d2 0x1d1440a855300b2 0x12c06080c70eca 0x1d9202cc0a1008a)) (q (w 0x52c28040d381de 0x231c2f281b7036a 0x1acc3b2860900b2 0x1f7c15487b101a6) (w 0x3c7c42241b19c8e 0x1644638e9f036e 0x1f7c0d886b30eca 0x6c615282a91c8e))) (q (q (w 0x6c60d880590d65 0x6dc46382a91769 0x6d414f87df0206 0x1d94359883700b2) (w 0x71c74042058e06 0x285c402435f836a 0x1ec41538077009e 0x814034835f17ba)) (q (w 0x1acc02c8765186e 0x10a470d8452840b 0x1ac4028727013a 0xd7e020883700ee) (w 0x3cc07e80970e4d 0x8ac319860d01a6 0x7445e9804106be 0x1c0c3b28c37054e))))) (q (q (q (q (w 0x261441f81730296 0x1acc02c8b3f02ae 0x81610281550f62 0x285c0d880771009) (w 0xb143b28ce50aa6 0x13c66387b10346 0xa9c5ce81eb17a6 0x1acc1028059176a)) (q (w 0x67a0d8c18b00b3 0x149441f4205967e 0x114e2ea858d06bf 0x14060d88383108a) (w 0x34542bd82c317cd 0x148441f88491282 0x1640c288370a4a 0x1acc28084530ba6))) (q (q (w 0x3452229c1b1108a 0x7ac11c826d04c6 0x1dc03687b10e4e 0xd7a11cc069106e) (w 0x211411c88051762 0x1640d981850eca 0x6c422984970d66 0x20fc16f88488473)) (q (w 0x1e321afc5250a42 0xddc29e83691db6 0x3b6a280c1e506fe 0x11844d1455383ca) (w 0x133c1c38531091e 0xe8c1fc8319070a 0x154c5d88805102a 0x2f7c280819f1046)))) (q (q (q (w 0x149441f85211092 0x20dc422835f1a2a 0x6cc3598453092e 0x6c402c8185035e) (w 0x1814348860911ee 0x34e074823901a6 0x3a65db8d831e35 0x3a211cc5851b89)) (q (w 0xe1c3ef87111b6a 0x2b1c20784170832 0x1e6c054807713ce 0x1f6c0cc87cf1baa) (w 0x1f642908ad10906 0x1cc43a785d31872 0x12143e887cd0faa 0x1f3420b8c0481d3))) (q (q (w 0x1f3a1afc499090a 0x114e39889e70906 0x14061c0837d1b21 0xd7c7178db51852) (w 0x1f7c388840f0472 0x1e6c22984170832 0xd7e24287d10f9a 0x9c46da85011b6d)) (q (w 0x10643ef871115d6 0x1f343ea840f082e 0x183c5dd4453890a 0x114c24685318d36) (w 0x1f6c5ad87cf1baa 0x1cc42e9835f06f6 0x1d3c61c80e90fa2 0x17240d38c2081d3))))))) (q (q (w 0x35fa1afccdf187e 0x114e0798a1f1206 0x6222a9c1150e21 0x8a0c4c14312c6) (w 0x8e0b281d9048e 0x314a0b2c26d113d 0x144c366457b84ea 0x51c1fe8a5701b6)) (w 0xedc0cf43fd84ea 0x16462c8819e876f 0x67a2c7c58f033d 0x5858b0a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1035949972367810657),(4,1026919682631073939),(5,1196048),(7,14362820694),(8,14362787926),(9,8892357586303063769286),(12,132505983983792),(13,5517469059042582755128629304328198),(17,52174531574135881825911143057186021425),(18,156547503123621811077211596800598703620128),(20,69288159443515199456957103638206169105),(23,188022327369750),(24,16309420062),(26,136128400686889749762659555718424179056646),(28,121510397894811),(29,33853797224871842992676870),(30,1581239),(41,1108019114163789971),(42,136905372303390),(43,134156593750204),(44,136351992594552),(49,1085473625686319257),(50,8117382631936224346265),(56,117570471175457090184601610),(61,4990074470274292881924202700308648),(72,1094477526070411414),(73,1414224301640867890),(74,134156593750109),(77,564567458592767445992035500180),(79,15369502753),(81,1012721392766761445256486707229),(85,8892357585753777610928),(87,328052308252839988871399135960322678136854),(89,132506923532405),(90,122407096840658888262115334),(94,122407096840672632358789126),(95,136905372664000),(98,986394433817034909),(105,16644530296),(107,1384481),(108,132506990665904),(109,14362878139),(116,1094497317883707456),(120,5801308944723272096581231774523418),(122,8892389114798788903100),(123,1277985),(127,614089290961820438820022648863),(134,85772108308513),(135,132502963724318),(136,14362001441),(138,10201079841),(139,1245217),(140,1085496717980836013),(146,32040223802813787805122570),(148,1288061931168718877),(149,1368210),(150,1400978),(151,1466514),(152,1859730),(153,74357904041852894002430098),(154,14905419600110310195234),(155,1384594),(156,1417362),(157,1482898),(164,194620672491619),(168,1751929944545746950),(169,1324114368224616454),(174,126456052383911),(178,122607828803737),(180,277330306866150144393750085666),(181,931039717331005828323848421448),(193,12618117929805699014681),(196,8929282588651080302765),(198,128655344107691),(202,134705946517685),(204,15503646784),(207,1982578),(208,1108012515215155369),(210,56826044448500371395133588),(214,599233105235061869680669368474),(216,136355213959288),(220,9150670554529273585864),(222,7490247391470645756065),(230,16174768301),(234,11585073224685896048666),(235,136905506914492),(237,11289920813158069854226),(238,11289920815357093109778),(240,131957100380224),(249,837769598330101906),(250,1089973376620331187),(251,1089971177462849682),(252,133056410607680),(253,11843327642267988451354),(258,842266599142613106),(265,8523418181985845526698),(267,8523413678386218139798),(269,8117553799512148385973),(270,103371201177185291808202822),(273,8412566580757278294173),(279,131953946189936),(280,96722109214379864847237176),(281,75264598406561664846864536),(282,9150449853955188408377),(283,824256599484973113),(284,1121529912375025817),(289,7785070982491178999825),(296,123617129618052973334986786),(298,11806208973589042167833),(303,2434136759790973803798492227059736),(304,9187573055923462529205),(307,1117025214175772877),(308,12618009843414642122777),(309,15436914801),(321,75264524628577725655163033),(322,299616249518986732075724759071),(323,1121523866068074662),(324,1950091076392181789),(330,7084252335878412132379),(333,986392234793762971),(334,874021033058849703535061688342),(335,8412584595155854770323),(344,1032476752812825342963425402906),(347,247606446115881701997610811420),(348,846825948315481241548315213846),(349,8966122023157207605398),(350,34759975013195857382342687),(352,842272646657925267),(357,8412584596254762442899),(367,132506655146153),(371,9187559541273403990130),(387,1950108670390173727),(388,14794739153262386675778),(397,103375185313602399407587400),(400,1085494518957662409),(402,5050899416769298836589286069502156),(411,132506990485703),(413,614091105900306089425726292136),(419,15237447501882203758617),(420,1908873),(421,1085494518286459016),(423,284758249185828961997027688479),(426,129207784661197),(431,1099003116198985896),(434,14564114486),(435,1035926881885814891),(445,105565398114368),(453,117269494288329120636485649),(455,67103500542408130997485714),(457,213862125977699),(460,981904030141407378),(464,136903694672053),(467,15839207605),(468,8892384600202501554345),(470,73451135912689123448275159),(472,73450656256805861410275482),(475,120410953375858),(480,1108019113828720818),(481,8929291606847599067341),(484,3247018808625517027353),(485,41211017378985272733454442195265740981),(487,503637843795665278203456558679590902759458),(489,25942769225122153660669548427196984680334556897306),(491,1040451924875460755),(502,96721149956649937485103136),(503,106393515609127175525695520),(509,119861331779735),(510,1121528261564129461),(516,972895731106496662),(518,842273747243294867),(526,6937183313322238469103774650261559),(527,136905507037415),(530,132503634911401),(531,1121521666105204940),(532,1026940026482163865),(533,136904701657289),(540,136354006220952),(541,7626485626920758319577906935300162),(552,1020135437826175645975857856537),(553,779206302714044447),(554,8966135555948537143477),(555,999920078253801619),(564,123314123386407213708361757),(569,1026942225773822109),(570,1117025764669874381),(573,133604958503069),(581,1108013067185963177),(586,1589867979603378208),(587,16242262243),(589,15705358563),(590,74962403921718345767469234),(591,9150670550679036493991),(594,1666464917665529957),(603,1099003668102447292),(606,1112509519048122522),(608,1585388571379564576),(610,3579060201952221806617),(611,133055739748507),(614,15503966322),(619,950361788171845811),(620,2454431560583041301546289728946210),(621,4464634531228745654297),(622,13282160193960348811304),(630,132506923376811),(631,72846414748459278966325424),(632,1080992019110232232),(633,1117022462577901683),(634,74962477695182193261084838),(637,13651113095330942828587),(640,132506923557037),(641,8670992143371883397274),(647,9187564045425673109709),(650,1121529913650266285),(651,1058458625931321514),(654,13758734493),(655,1080994218401956012),(659,213862528663654),(662,100615582834774),(664,1589820698388586525),(666,1121523313359126711),(667,4422040717583030599662610818531359),(672,1058472919313989746),(679,134702188298408),(680,73450582456313818746601626),(681,105563317084184),(682,12986944724889504055321),(683,55009666959171736945557530),(684,117269494288334069109948482),(685,1121528814138851532),(686,1099011914909606109),(689,15705358432),(690,1121524965713928361),(691,4462429720892452689616495507144726),(695,113652751966364216383438932),(696,235847391895578),(701,1121502422638174368),(704,1017933926738837618),(705,1117027414004367540),(706,16712130674),(711,16577650802),(712,16577388658),(723,132503769145517),(727,15772410029),(728,132506923434189),(733,1121502420288798744),(734,86446239720617418101612566),(738,284755528844462396549617623062),(743,128653061922840),(744,132504910004400),(747,14351864145614343323654),(748,4464580488031405129753),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,1121529913448865973),(752,12987016787981905428497),(753,15089887040847405711394),(754,3449143),(755,3481959),(756,1932097572630560800),(757,3547451),(758,173175229112346),(760,130307631538349),(761,3481873),(764,567610097522479465506875767785882801881110),(766,3449113),(767,3547417),(768,3416349),(769,73450656243292862095245459),(770,3383583),(774,3514655),(775,3547423),(776,14499591230488700059682),(777,14647165183078376472610),(778,6862873374452841963543),(779,14499591248083033849922),(780,217710819360870),(781,1116992773347090489),(782,1751956332824813574),(785,3914940843157395123115444261830678),(786,132506923434160),(787,10551929459065653248025),(788,3186995),(789,963869287847886934),(790,117659959230487),(791,41377211416037469320923458104017076246),(792,1292586425543950368),(794,3547447),(795,8539466439748039542110470267093014),(796,3383611),(797,3416379),(800,132506923581659),(801,16443154546),(802,1196099),(807,3547457),(808,3187043),(809,132505111339181),(810,136903291977842),(811,14647165200672710262850),(812,1040433231030558870),(813,14942313105852063088706),(814,15052993570294320398402),(815,8966176092744169758924),(817,999899733798363233),(819,32040223946946570214768650),(820,1116998272919207993),(821,13356040329),(822,13023919262985399754778),(823,125359158263965),(824,3383639),(826,284755528881373903497283764246),(828,3514711),(830,36574286124867380379582496),(831,3383643),(832,2842911),(833,131956831862838),(834,3514715),(838,11806461196059701379097),(839,15436234854),(843,1121528264315601077),(844,11437373169657520209951),(846,7121294492848562176054),(847,3252579),(848,9187573055373975158961),(850,34758831188952050651357210),(851,3088695),(852,1058471271456252108),(853,12765583798203610259485),(855,16107323504),(856,75264709168092000109895850),(857,16644194424),(858,15704670314),(859,1108019114164297941),(860,1292566082363998234),(861,6789158511833712345236),(862,3416435),(863,3449203),(868,106115020095641),(869,9187442420744721891414),(873,9150675064176684794068),(874,11806208973589243494429),(877,1121528812863414441),(878,1035948325181456589),(879,15532703502249109282872),(880,3383667),(884,86441553801710807428620317),(887,136355146301553),(889,1085494517749383337),(890,130304208887976),(892,98967590600720),(896,136355549888632),(901,10201743384),(910,810742502202212376),(917,128655075106870),(929,136355147202680),(932,1196062),(948,12215009334),(950,837768498281513018),(952,12886097984),(954,15704399968),(955,132506923385019),(956,14315123807345938333762),(958,1108001519159402643),(960,869293695404605536),(962,1116976274834137118),(964,1108019114164265138),(966,8634076145474074149062),(968,1099010266179010764),(969,9187573055923462799573),(971,1589821252104241226),(975,465522895143708307142464802077541291606022),(987,963872582959571002),(1020,12618117935304398225478),(1062,15435964432),(1063,125359158403281),(1064,2629919),(1065,2398346975798534291481),(1066,1117019161626460249),(1067,1117024659184681049),(1068,10551947470165694996502),(1069,708176663915671775896394014742),(1070,103366643605651),(1071,26296202859679909463449626),(1072,1292568830941724704),(1073,1072112597870639041122626953241),(1074,3449209),(1075,36574175444400737622622240),(1076,127005875388566),(1077,837722313356206107),(1078,129758144315565),(1079,1094503917638443206),(1080,127005875372202),(1081,188568391901206),(1082,36574286124867380446691360),(1083,9150666050926558773278),(1084,36574286124865180886564896),(1085,1121529913046130869),(1086,8486484160886587252763),(1087,2892063),(1088,129207382008018),(1089,15237424986082553323551),(1090,1080990361252012113),(1091,131947905556510),(1092,16309272759),(1093,594245071879327059109264850984),(1094,8681480432176133911903036615426074),(1095,129205234262170),(1096,1094478076094898346),(1097,8855419025868775497821),(1098,86441553801713007995387935),(1099,708131022280062442320593084447),(1100,8855301932278463569979),(1101,11806208973589243486237),(1102,129204092354590),(1104,1117025211356913779),(1105,131956831289451),(1106,16108011627),(1107,1288079525166710815),(1108,10551974509357860085791),(1109,532513),(1110,16308986035),(1111,11437526296992653131814),(1112,8855270421928506237040),(1113,1288082823433150489),(1114,73753441132048326315155638),(1115,16375980203),(1116,2629947),(1117,132506923630800),(1118,127558852821175),(1121,132506923581642),(1122,136904164434089),(1123,2398346971950310744086),(1124,869297544836251801),(1126,102816283861146),(1127,15503966423),(1128,14362493014),(1129,3514721),(1130,2892097),(1131,1445708812874547232),(1132,29319845736440270149992480),(1133,284753715308100463677694885914),(1134,2580767),(1135,1196128),(1136,127008023118026),(1137,120959232483488),(1138,14698520730),(1139,136905037152437),(1140,3383607),(1141,36574286084320138514333728),(1142,9150666050929243381857),(1143,129206173704365),(1144,2810167),(1145,16926990787607296603275286),(1146,1876188),(1147,3449175),(1148,10588976081698453446681),(1149,26599578080260235488083990),(1150,3088727),(1151,36572035410387666330664985),(1152,117659959255191),(1153,106114483224733),(1154,12953428128),(1156,1080966725443477616),(1157,125359158419656),(1158,1117010367546597430),(1159,2892119),(1160,1121530462063755417),(1161,1116998272918749241),(1162,132504104575136),(1163,27506309415048039130251290),(1164,1876156),(1165,12617998509),(1166,136905506881720),(1167,131957302018221),(1168,1094478076094898327),(1169,135256239546546),(1170,106115422896282),(1171,129205167063206),(1172,129758144315579),(1173,132504104698040),(1174,136905506963634),(1176,3416411),(1177,2842967),(1178,75264598415572714405855416),(1180,11806974655895244832800),(1181,136905507012824),(1182,15503655095),(1183,132505111470256),(1184,1108018014988058793),(1185,16108044318),(1186,127558852591799),(1187,8486484121853924925523),(1189,8486340029205837258813),(1191,29319808829438021958082586),(1192,2398328957551801262102),(1193,981870487116439579),(1194,135255299866738),(1195,9150670557827942449320),(1197,1035930179346415643),(1198,12987016787981636984849),(1199,133055605555405),(1200,132505715417264),(1201,129206173802669),(1202,287236849089221411937397956634),(1203,74659582062907489323786387),(1204,15705358366),(1205,135797337276502),(1206,102816753819802),(1207,571983612040409045366091284506),(1208,1094477526070509718),(1209,176473763995674),(1210,1094503917570941109),(1211,13872496542762679066649),(1213,136904701657257),(1214,135797739929686),(1215,1441255788969918496),(1216,9187573047676253159636),(1217,132506453704913),(1218,16242229475),(1219,792356587177400500631468638240),(1220,132506923581610),(1223,134156593750236),(1224,864791192133902366),(1226,13651108582383788974135),(1227,132506923581627),(1228,8412715217139449544904),(1229,564567761230167837053526679699),(1230,14765433011),(1232,8191345281055680061587),(1233,15839494325),(1234,11585073225236054728730),(1235,1103514963975757970),(1236,609140252769579659480790368424),(1237,1085497265991680176),(1238,132506722107441),(1239,1089973926376087722),(1240,7852499005),(1241,1693481561116835896),(1242,134155184119995),(1243,12618117929806504124441),(1244,1053970418393022633),(1245,1108018014988288201),(1246,9076798002144061497494),(1247,3210102802481504583711),(1248,132505581207753),(1249,131954281717937),(1250,9150670557827942711496),(1251,7084401006900703273116),(1253,13872496542762007986201),(1255,9187586552975899041952),(1256,106115020226720),(1257,73148867591322213893497014),(1258,129207582990509),(1259,15839469781),(1260,8670996655768476369050),(1261,12987016787981636993041),(1262,8966117539351138853014),(1263,1058467972921270426),(1264,74357941011906633402073300),(1265,129207314809030),(1266,1121531563521802409),(1267,29319808829440772280672285),(1268,3579078226246335963158),(1269,999919527894032538),(1270,10551929440923711389721),(1271,8966135553199758074039),(1272,122607828902041),(1273,27808651491856696322809878),(1274,1292566082363932698),(1275,170976205856790),(1276,2066283061724913590294),(1277,1085497268072095913),(1278,1121528813870252208),(1279,29319698144468883111936022),(1280,869298094524833945),(1281,6530440166857433669654),(1282,1121530463204991160),(1283,132505111232617),(1284,132505110650929),(1285,8855419042361449373723),(1287,29319698112917294823981078),(1288,3579064711049474465818),(1289,10551803340134145040406),(1290,596758433233301074223644999712),(1291,127008023134358),(1292,29319845736440270149648410),(1293,16712081601),(1294,133605428207773),(1296,16926990841650492131721238),(1297,3247018815222586794006),(1298,26599578080272879938953242),(1299,1085494518957400233),(1300,1099008064873668765),(1301,869297544769020057),(1302,106115221397657),(1304,16712098014),(1305,29319661219450040407744537),(1306,122059347337287),(1307,1544764912113598486),(1308,8486502190685374464200),(1309,133605092925618),(1310,129754922918058),(1311,10551929453568162258970),(1312,289712427268365160154757873716),(1313,4503237210804313755287719671758870),(1316,1107989424464371878),(1317,8892389114249972474025),(1318,1121530463808970968),(1319,136905507045596),(1320,127008090284242),(1321,1121529911972389045),(1322,12765561280205473407007),(1323,136905036882101),(1324,1099008064001302699),(1325,133606502260949),(1326,1697892797673570336),(1327,132506923581515),(1328,8043645190834743615543),(1329,1049444828667314345),(1330,132506990280809),(1331,1121528813870317752),(1332,1121529913046163637),(1333,1094497319091937461),(1334,102816283967515),(1335,9076888057641853968553),(1336,7160299730341808883472958084317243),(1337,106114684551229),(1338,1950094376806318112),(1339,27808651527870649867649046),(1340,8892398124748231852202),(1341,284744042757759830836367278102),(1342,134155184070813),(1343,12618009843415447429145),(1345,103673506144330821719752736),(1346,15503966391),(1347,131957100691562),(1348,710650428004830577800832614425),(1349,75264487762133718606119112),(1350,16106971232),(1351,1117025214175510701),(1352,1121531561642492021),(1353,132506923532469),(1354,1117025764334338260),(1355,132506654687401),(1356,15503917271),(1357,1117025764334338265),(1358,74355800923858063028699251),(1359,106114684551325),(1360,9039994594235728462039),(1361,990912328974688403),(1362,132506990485680),(1363,1094503917571096749),(1364,133605831139541),(1365,1108019114164002994),(1366,16108044518),(1367,247616118703174372530829410332),(1368,1085496717980950733),(1369,475405548486222123813044486174),(1370,127243907094933251748798519),(1371,1819510327235371014),(1374,106115422830746),(1375,1103503417291456666),(1376,120409074057373),(1377,1121496924475826326),(1378,8929066404872709161106),(1379,29319845686869884500394006),(1380,132506923507913),(1381,1108019114164052149),(1382,12765583798204147130397),(1383,16711999710),(1384,128658297061440),(1385,134156593627341),(1386,74357866968201516813566098),(1387,132506923581645),(1388,1121521666105114777),(1389,129207381868717),(1390,8966117539901095518355),(1391,136904768413877),(1392,136903963140277),(1393,16510574807),(1394,8929070911221921120426),(1395,3579060207452397232153),(1396,9076640358011872919699),(1397,1121529912375042229),(1398,129207381631133),(1400,968379483269816384),(1401,75264229494205337832972438),(1402,16376365229),(1403,36574175444388092634726425),(1404,4807480787639140784653320109416470),(1405,1932097572362125344),(1407,1121530462130856089),(1408,16175161570),(1409,1121529911972421813),(1410,134156593365165),(1411,9187573055922724569288),(1412,12654984380961251581974),(1413,9150404801458388541468),(1414,127558852821207),(1415,129207314882773),(1416,1099008066753077457),(1417,279803768724115271212572344337),(1418,12987052816778924843040),(1419,7545972555181855351556413193879634),(1420,134156190752941),(1421,1085496718115168465),(1422,284752808613717738307371589657),(1423,134702725243034),(1424,68916963058801972490772634),(1425,12654903332112488210463),(1426,8929264587446643253417),(1427,121510666248348),(1428,93696068076206599713513494),(1429,1288077325875019807),(1430,1026942225639629000),(1431,8966117539350199099539),(1432,1121528813870309581),(1433,1058467972183072966),(1434,8671005664617938157773),(1435,1085496718115152076),(1436,36574249186331140179812377),(1438,136354006221005),(1440,1107988325019869350),(1441,1693488162481840216),(1442,238046415151126),(1443,12987052816778589241376),(1444,2015447),(1445,1892567),(1446,16175161549),(1448,136353804386393),(1449,127008022683795),(1450,1117024664487215319),(1451,1121499123901980838),(1452,1121523315305160857),(1453,2015451),(1454,13651113095329869389874),(1455,74962330121231250302075052),(1456,12618090910408166268950),(1457,12618090910408166268998),(1458,133603280773277),(1459,34759975017706602023346198),(1460,34759975017706602023346201),(1461,27808651550416138681237526),(1462,27808651491857247890653210),(1463,1094495120471548105),(1464,1085489570618482889),(1465,1121531561642492085),(1466,136903963148469),(1467,2066283061724913590297),(1468,133605428306101),(1469,133606502006965),(1470,8892375604000712237256),(1471,1121523315305357481),(1472,9187564037178396377293),(1473,120410953392282),(1474,16711925943),(1475,8892389114797715054752),(1476,9187482970183999873193),(1477,14161338519),(1478,57128644878783260614418486),(1479,102816485187731),(1480,129205167079578),(1481,1094503917571096746),(1482,106115020071065),(1483,4464548965583463874585),(1484,123615100291544634567647238),(1485,29319808829428677921341469),(1486,102816485294234),(1487,128658296979510),(1488,819754099772031030),(1489,1094478076094660755),(1490,129758144315569),(1491,1044962122311188657),(1492,1035911484024758359),(1493,135805188907062),(1494,8117414157133615882380),(1495,128108541165735),(1496,127008761372838),(1497,127005405561001),(1498,103366643761299),(1499,1121528813870252205),(1500,869296444452053046),(1501,1288079523354763293),(1502,8523422703179605270682),(1503,1080980472493310064),(1505,10469777441),(1506,8412715217139449528474),(1507,1085489569544609990),(1508,1103514961828012178),(1509,8892384600202501554342),(1510,4990044759108075033841701747089430),(1511,1117025214578606253),(1512,8966144560948835467414),(1513,1466519),(1514,12765561280206010277919),(1515,564568062428483462197262221462),(1517,73450582456316567458594962),(1518,127005942538390),(1519,127008761438374),(1520,121510732496924),(1521,9076838535089524097190),(1522,981904030141407387),(1524,15237960912789815353375),(1525,1098998170074448028),(1526,111829918476942290041921591),(1527,136905372598441),(1528,11437499272096421175334),(1529,135255299907686),(1530,1094506666551419061),(1531,1080970025991839904),(1532,1108013067185873062),(1534,73752703046042770454798419),(1535,9187586566722344992934),(1536,27808651527885493341773846),(1537,129207314825370),(1539,129207784546474),(1540,12617969311018801094687),(1541,1572897),(1542,1080966175620202523),(1543,9187577559522553233577),(1544,132506923581613),(1545,3209985700644520198175),(1546,1053946229137211558),(1547,11812552850),(1548,102816149643419),(1549,15839232093),(1550,103366643810474),(1551,1026919682899542184),(1553,1026919683100868776),(1554,98967590600734),(1556,864790096045736000),(1558,102816283992218),(1559,8191340768108727459987),(1562,102816753819818),(1563,12416532649),(1564,12886179873),(1565,8191340772507042136097),(1566,132506923434153),(1567,124807254859944),(1568,136904701427881),(1569,136355616964781),(1570,129207784399021),(1571,15772434605),(1572,837755298839748666),(1573,6715317457704702402614),(1574,132506923630768),(1575,136905507045564),(1576,106115422879904),(1578,1099010266178748588),(1580,136905506963666),(1582,129207784521915),(1583,127008090284182),(1584,129205167136937),(1585,8929215026960088350890),(1586,16712081624),(1587,292764215704543257),(1588,1121528813870080173),(1589,131956025942106),(1590,122607896027302),(1591,132503232192542),(1592,1085492866602918065),(1593,128655142739998),(1594,9187564038826791084185),(1595,616567590404884160844261916859),(1596,15906218150),(1597,128655344214185),(1598,106115422945456),(1599,136905372786861),(1600,16174882989),(1601,9150566911255912357917),(1602,247606446115877201146695401500),(1604,1121531562716274869),(1605,12953542829),(1606,1121523865061089449),(1607,1053925882802675799),(1610,132506721845329),(1612,131957100331066),(1613,12953518253),(1614,869293696008650782),(1615,75264709168094750700929176),(1616,8117414163730887057556),(1617,1121502422503882782),(1618,129208119345182),(1619,131948912058401),(1621,1103507266723184821),(1622,119311374590104),(1623,1067481767030948006),(1624,72846193189352766977687718),(1625,63169953157563434016129046),(1626,1121531561642467481),(1628,136905507012792),(1629,9187573055373639614631),(1631,604188190085781300094659166379),(1632,11879686237),(1633,1108012517094146217),(1634,1121523862846480534),(1635,1116991675178483832),(1636,103371201321300480420937750),(1638,129205234262192),(1639,8412584596256037666984),(1641,132506923581616),(1642,8892389116999019921579),(1643,132506721845421),(1644,132505916514461),(1645,106394622747093496196890656),(1646,12416622685),(1647,124806650757288),(1648,8412557571359201657000),(1649,1026919682631073959),(1650,1035927981665894568),(1651,136902151209129),(1652,981888085410529436),(1653,846825949201222249091968204888),(1654,120410617757850),(1655,1099011913835569335),(1657,34155733468797935313698833),(1658,1121518917258748057),(1659,1099003118413635752),(1660,702614324535320603),(1661,127005942538418),(1662,1058472918978617513),(1663,15435964446),(1664,986391134543888539),(1665,16309248215),(1666,1990871),(1667,11437499272096421175318),(1669,1121521114201645228),(1670,102816485359770),(1671,1053941280395296874),(1672,1004403333560213654),(1673,103366643785875),(1674,1026919682631098536),(1676,981886983817388059),(1677,10552519497145680920607),(1678,15772262570),(1679,9187573048774825017497),(1680,12886147105),(1681,16175112385),(1682,128658297012282),(1683,134156257861819),(1684,963870386016215063),(1685,11811512359),(1686,68916815309192502525001821),(1687,98967590600800),(1688,1094478076094898333),(1689,1089987120515678387),(1690,846816881224440323224990384150),(1691,963872585039691799),(1693,1035926881885814886),(1695,9113786049380443480087),(1696,11437373169657520111647),(1697,68916815340722098231640220),(1698,1094503914618151085),(1699,11843201538727830872090),(1700,11806208974138932191257),(1701,1324114368224616471),(1702,16107004000),(1703,16108044384),(1704,132506923212893),(1705,134155116970141),(1706,128658297241686),(1707,1121531563454726360),(1708,1080981568514555993),(1709,103916399558752),(1710,963873135131844694),(1711,4888645089583699638254480300376096),(1712,3579082729846030458906),(1713,1860004240370647062),(1714,1117023007769755754),(1715,12618469225971206258775),(1716,1094503916765708352),(1717,614091105863399064088058634408),(1718,68916999808164484594475158),(1719,8707921674059747000488),(1720,1058467972988493971),(1721,106114214789273),(1722,1121530463808970936),(1723,1121529913650503849),(1724,129758144512187),(1725,869297544500707496),(1726,132506923409578),(1727,85772107784223),(1728,1053967119858139305),(1729,9187573055923462799541),(1730,135252279746706),(1731,15705358482),(1732,1121529912375124149),(1733,1121524415822954592),(1734,120958292951208),(1735,8043600154838469697559),(1738,596758430023418982762189094944),(1739,1085496718316142761),(1740,132502963724445),(1741,299610809352780439751368302624),(1742,106114483200153),(1743,16308986013),(1744,1085489020929548464),(1745,136901815607389),(1746,124807523049625),(1747,206716307021912),(1748,65892212823396703455674399),(1749,8043744286519219970071),(1750,136901748498525),(1751,127008761372843),(1753,8043618185727237677083),(1755,68916999794653686249390248),(1756,1121529913650028701),(1757,8671005642625155178664),(1758,102814874558560),(1759,14966013982),(1760,999919527893639322),(1761,100615582834718),(1763,113643491624268673533354039),(1764,1085496718114914480),(1765,851283145185796126),(1766,74960116241692341310070841),(1767,1080962878159519856),(1768,539769061058762446553242501160),(1769,73753441132048326315131060),(1770,8043645193034236928064),(1771,1026919682966642856),(1772,133057081778349),(1773,1085496166009733226),(1774,869297544232272025),(1775,124807523311784),(1776,1116998272918429726),(1777,69823805015474982675021977),(1778,10551974491763392094230),(1779,9150666030035837517881),(1780,1099010266178789557),(1781,609139949984645883962880000168),(1782,106114483200033),(1783,16108011666),(1784,132506990518448),(1785,1094506666551378101),(1786,36573585121568230725640221),(1787,136905506914477),(1788,75264709168090900665401496),(1789,75264709032968617924665496),(1790,564565645203929936007949082760),(1791,981883686357368922),(1792,9187519002829309534377),(1793,132506990543017),(1794,9150566947541339070491),(1796,12953493537),(1797,1085494519024713895),(1798,74357866981713966171349158),(1799,9187573048773214306472),(1800,9187573048775898833064),(1801,12654876294568583880726),(1802,284753715345052498618726211606),(1803,11584825526706189361181),(1804,124808999657623),(1806,1117024663345430617),(1807,614092616614777675253462270102),(1808,129205234147421),(1809,27808651491859996669722653),(1810,1117025764267008173),(1811,981886983817895994),(1812,1058470170803470504),(1813,1121531563454693545),(1814,4464575984432851640345),(1815,131956831944768),(1816,129207784521874),(1817,1035927976699158551),(1818,1053959970750283865),(1819,7896044216647773003834),(1820,7895909108658951888924),(1821,75264229494199840073744536),(1822,12618662935181008764995),(1823,129205167120538),(1824,29319808829438023770046493),(1825,75264709069012260095205526),(1826,132506923376816),(1828,188030850195478),(1829,74962514570647145138323636),(1830,12550856883),(1831,9150666051479267631272),(1832,117659757904023),(1834,1117010367815032890),(1835,128658296766492),(1836,128658297274458),(1837,604188190270248740831754674357),(1838,106115490054317),(1839,106115221528733),(1840,131956831895610),(1841,9187518983037966016681),(1842,16108011616),(1843,1080990366487117992),(1844,1053944579198648486),(1845,132506923622569),(1846,9150548929847785488473),(1847,194065950040086),(1848,1288077324331507737),(1849,129207313866835),(1850,55917283778202527154577440),(1851,124807120396443),(1852,119857236893723),(1853,390660774542806199975480254115423709274138),(1854,1058465771817492636),(1855,136354877866097),(1856,136355549855864),(1857,10588976090494949449784),(1858,614084150370228957743799328797),(1860,284755528844466903997535723542),(1861,864793943195000865),(1862,96723215973969593341706272),(1863,38219077793270734001204855832526061600),(1864,1035933474257379361),(1865,9003074082840069505181),(1866,65289078511559944478818440),(1867,11806758473767282212896),(1868,708176664100139236426242064415),(1869,1080949679992610849),(1873,102816619405466),(1874,126451421028401),(1875,9187564041576107311280),(1876,132503433461929),(1877,9187573055373639557289),(1878,1117025214511497389),(1880,9076892588182670106771),(1882,1292580927314640918),(1883,131954281152545),(1884,9187505475537685840044),(1885,1049465169229775018),(1886,16711925975),(1887,133606434889882),(1888,1121528813870227632),(1889,15503646777),(1890,11806956639297712128032),(1891,1012665177679264893948108488729),(1892,9187564045425672847533),(1893,129207784693947),(1894,127248039242166956353658935),(1899,129207314882761),(1904,131954281111616),(1905,8228090131172130373779),(1906,127008761233591),(1907,1544785255830536266),(1908,1121496924475957398),(1909,8228072115124017766550),(1910,15435915360),(1911,215419400557778545337688121373),(1912,284752505349182113926925770781),(1913,12765556771658043711519),(1914,15827824379233628250182),(1915,12765664862997775466522),(1916,12282118208),(1917,1121518917527470261),(1918,132502694854686),(1920,1292583126337929242),(1922,12987588797361115627552),(1923,11621840609843316252698),(1924,225331384312115152915699851293),(1925,129207314342035),(1926,86443951878440389670305818),(1927,7342195999587650764831),(1928,3357676757270472687647),(1929,74962477695182193261224102),(1930,132506990543021),(1931,8486502164842085818465),(1932,74051171000361621890990112),(1933,616568497394396776992341328040),(1934,127008761372849),(1936,1094477526070542493),(1941,11437526291493953937430),(1942,9187537022178104402101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456242 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67a0f1c1e3033d 0x7a40cf41e783ce 0x15de2bb819e83d3 0x67a2afc55f033d) (w 0x12640cf45618ac2 0x160e2a185828933 0x125a366c8ad033d 0x150c0fb44978a86)) (q (w 0xf162a183c483ef 0x67a2b9c573033d 0xed40cf45798af2 0xefe2a183be876b) (w 0x67a1e3c543078d 0xeec0cf43bd877a 0x16362c6819e8777 0x67a2ccc5430b31))) (q (q (w 0x150c0fa41ed83da 0x15d62ba819e83eb 0x67a0f8c1f1033d 0x150c4d341ef83de) (w 0x1c962a189848dcb 0x67a3b1c889033d 0x25c40cf47af949e 0x1f56529819e8f8f)) (q (w 0x67a3eec5431529 0x2aa40cf47938f26 0x200e437819e8fe3 0x67a3c4c789033d) (w 0x27840cf481394b6 0x20c6575819e9043 0x2a6a419cb2f033d 0x1adc0cf483d8a86)))) (q (q (q (w 0x210e5b7819e8d6f 0x67a423cadd033d 0x150c56a484b97b6 0x2226534819e90df) (w 0x131a1d8c3b1033d 0x2e8c0cf44c78a86 0x22b6496819e913f 0x67a448c891033d)) (q (w 0x2aac0cf48bf989e 0x232e2a18b5e9183 0x67a483ccef033d 0x2c0c0cf492d9972) (w 0x24de69f819e925f 0x67a4a4cd03033d 0x2b2c0cf494d97a2 0x75e0eb819e92b3))) (q (q (w 0x67a48ec91d033d 0x21ec0cf497192ea 0x4ce099819e90f7 0x67a20fc41f033d) (w 0x35dc0cf49759726 0xc6018819e92f3 0x67a4c2c54315c9 0x374c0cf48b5916a)) (q (w 0x263665f819e9317 0x67a4c9caa7033d 0x150c712499f9be6 0x27262a18e0c934f) (w 0x37624e6c5431541 0x150c71e49e18a86 0x287e708819e941b 0x67a119c233033d))))) (q (q (q (q (w 0x150c5374a2f9976 0x28ee51d819e948b 0x11d21e1c5430785 0x180c0cf44758a86) (w 0x26a64d4819e8c07 0x67a523c5431649 0x2d940cf405380a6 0x294e698819e949f)) (q (w 0x67a52dca71033d 0x35140cf4a699b72 0x29c66c1819e94df 0x67a540ceab033d) (w 0x26040cf4a959bd6 0x2a6e62c819e9303 0x67a24ec49d033d 0x2c1c0cf493b9276))) (q (q (w 0x2a9e6c4819e9543 0x67a554c5431791 0x11540cf4aab9a3e 0x1b4e2a186d288ab) (w 0x67a55cc54318c5 0xf2c0cf45df8bbe 0x29ae535819e8797 0x67a4e9c54313a5)) (q (w 0x34140cf426184c2 0x15762ae819e9577 0x67a565cc77033d 0x2440cf4a319462) (w 0x2486490819e8123 0x2b124afc54312bd 0x15440cf4ac58a86 0x248e491819e8aa3)))) (q (q (q (w 0x67a4d7c543135d 0x396c0cf4ad59bee 0x2b966cf819e95bb 0x67a28ac515033d) (w 0x2de40cf4aeb9c1e 0x287650e819e95df 0x67a57ece2b033d 0xeb40cf407b80f6)) (q (w 0x11ee23d819e875b 0x67a581cf21033d 0x3ac40cf4935926a 0x197e32f819e960f) (w 0x1292592cd69033d 0x150c67544a58a86 0x2cee6ab819e965f 0x67a59fcebf033d))) (q (q (w 0x150c69949dd93ba 0x27be4f7819e969f 0x7e20d6c5430359 0xf040cf41f98a86) (w 0x10762a1841c8783 0x67a5afcb7b033d 0x1a840cf4b6597ea 0x8e611c819e8d43)) (q (w 0x67a15dc2bb033d 0x150c0c440e981d2 0x67e44c87c48313 0xd4c5df826b062d) (w 0x208a135caad1c52 0x22663a285439906 0x2dbe32388e91a0d 0x50c0c6899d0545)))))) (q (q (q (q (q (w 0x172c28c8caa933b 0x20525bcc1470b9a 0x2d8a5bdc807082e 0x119c20b8b15121e) (w 0x2d8e635880e921f 0x33e5d680cf01c5 0x2e4e3d585210f59 0x23e64f683a311f1)) (q (w 0x102420584c70b1d 0x2e8e0c289ae898f 0x4143a54bad9742 0x1aaa5dfc6eb0f46) (w 0x12642ae46ab869a 0x1a462f862c9783 0x514640890a9793 0x2f662c68a8e97a3))) (q (q (w 0x194a5edc1a3151d 0x5145e885cd1306 0x31925f3c51b1026 0x68c2d6c53b0b5a) (w 0x146c5e885cd15ea 0x2f445ed88a097a3 0x3c1c0084bdb97ce 0xe3c0508b53134a)) (q (w 0x43c2418221178a 0x2bd43ee83df1872 0xaa44f081451216 0x146c55282d7058e) (w 0x2f444508bdb0346 0x3954475410f97ce 0xf7c61c8a510ad2 0x2ac18b8af5107a)))) (q (q (q (w 0x43c3e487b3046a 0x11d44f081450442 0x2a9416b82c70552 0x22845ed81a30a36) (w 0x13ca055cbe717a2 0x302a087c143058e 0x36621c7c0f3122a 0x2c9c4d543df8386)) (q (w 0xb440e5851b0b9a 0x1edc4f3874c8397 0x4439787b90f76 0x2ac0e544f38442) (w 0x105c72047b787be 0x61467247dd8746 0x4642ad4915827a 0x2c446324119828a))) (q (q (w 0x70c5e785ad0a7a 0xfb22d6c51b028a 0xa543e749ab9226 0x118424787ba852b) (w 0x234c2d085690b8e 0xb84325864d10ca 0x13543e482350f66 0x33e44034a518a76)) (q (w 0x234c4d2848f154b 0x2c46323864d0c72 0x1cc424780b10cd9 0x2c4417083ed0f9e) (w 0x93c05888148cdb 0x17ac4d282951616 0x19b4489848f0d36 0xe1c52884610442))))) (q (q (q (q (w 0x228415481a30ca6 0x2ac1ef8c7f021e 0x146c1c787b70b5a 0x29742d040b18442) (w 0x1f3c55a88068cdb 0x26944b2863d102a 0x15a44e680111cf2 0x2944058883d15ea)) (q (w 0x194c29d838709aa 0x228408782a90346 0x146c11085ad18fe 0x1edc1ef838f0156) (w 0x43e127866c8163 0x16b656a801918c9 0x260c247857914b5 0x1d1440a85430cdb))) (q (q (w 0x37543364543870e 0x5142a1810f0f9e 0x1edc1ef838f0156 0x14f41c3853b09aa) (w 0x19b6058851b17b2 0x19b4411810f0fa1 0xe3c28d853b09aa 0x194c45f466d8f6e)) (q (w 0x213c63246538a36 0x5143368ad50ca6 0x2992329c1c30162 0x7343e4810f0386) (w 0x19b6329838f0a36 0x1edc33681cd0f65 0x68c2d641cd8ca6 0x146c0e688bf0ca7)))) (q (q (q (w 0xe1c46b41cd8162 0x194c11a853d05c2 0xb1c28d87b30f76 0x371c14a46538346) (w 0x150c2f588650526 0x194c247869b0d2a 0xe1c1c787b708c2 0x13541ee856103a2)) (q (w 0x2a3c1d680110a76 0xf7c29e836b08fe 0x171c58281a317b2 0x15a40a280ab0a36) (w 0xa5611080b1039a 0xa544898aa50aad 0x74454783ad0022 0xdac23f83dd0ac2))) (q (q (w 0x68c0a28bd90a7a 0x11841ef80ab0ca6 0x15a4582851b0b8e 0xe3c3db80b1039a) (w 0x2c140d185ad0442 0x2c605881cd0ad2 0xf9c23f836b1e29 0x2c415485cd0b92)) (q (w 0x2ae28d80ab07be 0x892058c1c91b91 0x206a0e6c2271a96 0x260c49f42959d22) (w 0x1c7c632843115b2 0x209c127824d107e 0x16b616d82948a87 0x1cf2329c5191be1))))))) (q (q (q (q (q (q (w 0x20347448ce305aa 0x120c63685cb15ea 0x2a6c00c840f170a 0x16dc275849b07b6) (w 0x1ff40368ea70afa 0x1d744138653084e 0x2fc40d866d8b16 0x16b416d825b107e)) (q (w 0x150e2a187a9048a 0x9942d98cd71a75 0x2b6438f866d04de 0x16ce41386531036) (w 0x2034327897f096d 0x209c24885c50d36 0x228616a8b748cdb 0x1f043ae8ef10e7a))) (q (q (w 0xe1c5f78d3b15c2 0x1ea4055806f0cda 0x206c2a18a9b0b66 0x1c7c3fe857d07b6) (w 0x258456c84271d4e 0x126c41386530032 0x150e632840f0b5a 0x23022d9c06b0eb9)) (q (w 0x89c68381d10b0a 0x16ce3e0849b0b66 0x1ea456f85330b8d 0x12342308ae10b66) (w 0x191c32688e911a6 0x16b4632840f05ca 0x71c69d857f036e 0x286c3eb85430386)))) (q (q (q (w 0x19bc747881a8b67 0x13a452b85c708c2 0x9343d48adf0a66 0x16b4632840f104e) (w 0x71c69d857f036e 0x286c3eb85430386 0x16cc40d4533955a 0x3a4a299caad0a66)) (q (w 0x20345cd873d05aa 0x206c28c86dd0f82 0x2b6421782831306 0x14cc38f84310866) (w 0x71c0e18d3b0afe 0x1f5c2078543036e 0x2ab44138a1b18ca 0x14ce7048c0a8507))) (q (q (w 0x26c13982790011 0x37c02289190a87 0xe3c08b802d00ba 0x3cc23e8c0b05a6) (w 0x1d6c07d873a871f 0xe3c07b447d9032 0x237c082800a871f 0xe3c3a4838f0017)) (q (w 0x11f41698918871f 0x16b6272893a88fb 0x2f8a2d9cd731849 0x42439c466d8672) (w 0x42608686f70e32 0x160402980471299 0xefa086c58f1096 0x8440fa43bf87b6))))) (q (q (q (q (w 0x15fc1668df88423 0xa3c2a6458184ea 0x13e432786e105c2 0x9446c869b0d22) (w 0x105c1d18b151432 0x132c79684968dbb 0xab41e7484b8ba6 0x235e02f86ba9183)) (q (w 0xc5a49fca9117d9 0x159a4b2c4351d82 0x3c6a4bfc67508c2 0x70c5338a4d0432) (w 0x29fc3e849cd838e 0x2946530824d0746 0x9aa52bc24f05c1 0xc5418784a71a46))) (q (q (w 0x163452dc1470282 0x2694053875a94bb 0x18ac58a869b0bd6 0x296c2c38593106e) (w 0x1e9c39d847d14ba 0x5040a3803d05a6 0x17241548819028a 0x23d423084ab095a)) (q (w 0x1b74315447d8f7e 0x16542c988371b9a 0x51c29288270b0e 0x1fa43c181450282) (w 0x2ec3ad47839032 0x141c1a6818116da 0x50425381471c52 0x12ac25685c90552)))) (q (q (q (w 0x202c3df88f508c2 0x133404f87828eb7 0x30a42e98525104e 0x20ac0a281470282) (w 0xb6423c880b0eb6 0x5140a387bf08fa 0x118425584ad0b92 0x161c1b3447d91ea)) (q (w 0x1d6e0a281470282 0x1fec2928593104d 0x118415487a71b36 0xb2439d811311ea) (w 0x206425584ad0b92 0x50423e8d7b1852 0x1d6c41b8145028e 0x12b42ca8366895b))) (q (q (w 0xd9e0a281470282 0x11f41b38d791055 0xb621b3c4ab094e 0x135c4aa42d988f2) (w 0x11f61b381471246 0x51c71483750ba9 0x14e41b38141094e 0x1752256c4ab0952)) (q (w 0x209c26584d786f2 0x129c256882b0a4a 0x12ac254853906ce 0x51c45e826a895b) (w 0xc540a0830f094e 0x11f4135c4ad0952 0x93c20b8866861f 0x246416c88f48953)))))) (q (q (q (q (q (w 0x2fca16cc145028e 0x12b441783670a46 0x9ae13587a68eb7 0x9aa3adc75b0ff5) (w 0x27c6128c0100ee 0x1d6c1d188f508c2 0x5040a382d91016 0x27e18787bf028a)) (q (w 0x129c6bc85211055 0x12b4417809f0956 0x379405386b8813f 0x76415482d30e76) (w 0x309403b847d1232 0x35ec3df803d0f4e 0x51c0a2862b013e 0x2b8c23f41418282))) (q (q (w 0x50448c88f505a6 0x27c1b383150626 0x1243a4409f9032 0xfd447e85a48283) (w 0x1d943c28af6828b 0x9ae3cb848e828f 0x36140da82451405 0x2e2c0968771022a)) (q (w 0x100401e804900d2 0x3c02040c1410102 0x142a16cc8590176 0x4c40968d8706ae) (w 0x2f4c099430f8092 0xc3c1e385910262 0x134a040c0810092 0x12404085950262)))) (q (q (q (w 0x41c3ed40819716 0x4dc7368a228267 0x41c09d813911a2 0x3612187cef911be) (w 0xe6c187858b04e2 0x50404083ff010a 0x2cea040c04900d2 0x148c40641418b0a)) (q (w 0x1f7a189c811061f 0x2c8c1fa431590b6 0x204024808886cf 0x2042008b488103) (w 0x2e00587488103 0x1e62044c0ff0e9d 0x2a7a07fc7a105b2 0xc5a1e3c1c9023a))) (q (q (w 0x27c2144317813e 0x100604f890a87ff 0x266a214c09f12cd 0x27c004447d813e) (w 0x109e04f84268013 0x2cda253c09f1515 0x27c42744ab813e 0x11ce04f8472895b)) (q (w 0x19ba35cc09f15b1 0x27c611466f813e 0xec604f83b08e77 0x2f123adc09f1331) (w 0x27c5de4783813e 0x1e5e04f89828f0b 0xa7a3d3c09f1659 0x27c60f429f813e))))) (q (q (q (q (w 0x1fa604f8ce08f7f 0x34b23fdc09f199d 0x27c4a6480b813e 0x209e04f8bd69033) (w 0x350a415c09f1add 0x27c68a482f813e 0x213e04f8db6906f 0x287a42dc09f1641)) (q (w 0x27c00948bd813e 0x6e604f81b88027 0x2762301c09f0c05 0x27c25b48f5813e) (w 0x23f604f8a94896f 0x3ae207ac09f01e9 0x27c192490b813e 0x88e04f8222864b))) (q (q (w 0x2e1a48cc09f1555 0x27c6eb4923813e 0x26e04f809a929b 0x2c6a1e5c09f0795) (w 0x27c2ad4955813e 0x259e04f8ce28ab7 0x2b2a4c1c09f1961 0x27c6b64999813e)) (q (w 0x276604f8aea9337 0x2df2501c09f1d4d 0x27c6384a1f813e 0x1ee04f807a94b7) (w 0x24d21d6c09f0759 0x27c32f4935813e 0x297604f8f1a8cbf 0x1aa2165c09f0595)))) (q (q (q (w 0x27c6e446a9813e 0x2c604f80b094c3 0x150a532c09f1bf9 0x27c0864543813e) (w 0x259604f8964821b 0x3caa04fc09f1399 0x1edc3d149cd80de 0x72462847b7807a)) (q (w 0x2a2c63d87809517 0x353c0e489d105ee 0x27ec0ab8cae8f03 0x1edc1668c7d1a5e) (w 0x1ede0e4892b0ac6 0x2ec39c8d53100d 0x39a40a588f3014e 0x18c10c871900d6))) (q (q (w 0x1d5c3dd8c7b1a5e 0xba412281c901e6 0x1e8c05587810f6e 0x2d2c06d42e9807a) (w 0x207477682e90f03 0x2caa174c81d1a9a 0x295c3dbc6470c0a 0xa8c547c2a913f7)) (q (w 0x293a548c69903a2 0x23a432382e10552 0x266424d4a4f9522 0x14846c582829333) (w 0x914489892d0a4a 0x21445094a91903a 0x2a5607c80771136 0x1e8a54dc39b0ca9)))))))) (q (q (q (q (q (q (q (w 0x342c0a5806d11e6 0x1fdc215866d0e32 0x287c35c80bb048a 0x137c58283ad071e) (w 0x207c63287571aea 0x75c45f836f0a42 0x207440385730b0a 0xd4047436f8f76)) (q (w 0x264201ac361011a 0x235a1c7c245127a 0x16fc28443ad9e16 0xeb4175821f035e) (w 0x1d2422b805f0096 0x3094066848306ae 0x123a02fc1c1038a 0x278c1c3875701ee))) (q (q (w 0xc5c360831f11a6 0x11841cd83dd0a9a 0x6d4176805e819b 0x175458c84c90a86) (w 0x1a4437085490ad2 0xf0c285849308ae 0x120c78583d70a12 0xf43a5874d03b2)) (q (w 0x17e01f835712ea 0x117c02f80f71629 0x4422b8461019a 0x2b3c3b2850b0926) (w 0xf43a5874d03b2 0xf5c28483c30eae 0x120c1ab89751e16 0xc7c1a189e280bf)))) (q (q (q (w 0x47402e84730132 0xf0c354845700be 0x25d478583d70a12 0x17a202fc48306ae) (w 0x18cc1c38757022e 0x94c18c822713c6 0x17c3838bc91672 0x115c230874d03b2)) (q (w 0x14241e186a90022 0xd5c4ba8f0b07ae 0x2b3c3b2803d0e96 0xa7c3fd405f8906) (w 0x17c67e80c7185e 0xd2a02fc3570906 0x17fc0478943002e 0x13544a2862d0d36))) (q (q (w 0x1a5443287070b4a 0x1d2a00bc969063e 0x5c270894504a6 0x1c1c4a18969063e) (w 0x1d4c31685c4802f 0x33fc3b040cd8e0e 0x36745ca85b2843f 0x221c066429f823a)) (q (w 0x24ac1fe8c2485d7 0xafc6738c8b1946 0x1dc72442ed8e9a 0x121406d43438fc2) (w 0x2dac2448916875b 0x1f8403b80bb05b2 0x12143a887e50fc6 0xbec17c85d316b6))))) (q (q (q (q (w 0xf0e3c087b505fa 0x19e41f9841705d1 0x7643f9854d0d82 0x175426687e10b0e) (w 0xbf417f82f9119e 0x14f41b483fe87fb 0x1ed21b4ca9911c2 0x13dc3c083c307fa)) (q (w 0xc0b1803a8787 0x371c3f2403b8602 0x18d43678d410076 0x1dc017867b0ce2) (w 0x1f843f9824f0ea2 0x14a42ea88cf0b0e 0xee1e187cb095e 0x19e401780770ea1))) (q (q (w 0xbfc0ec854d0d82 0xa3c34c416385fa 0xff61268d490c4e 0x41c51f828f05c1) (w 0x13263e586990fca 0x2b92284cf110fc5 0x1af453e85690a8e 0x119c33987b50e66)) (q (w 0x41c01782d908c2 0x1f943f0807716d6 0x120c24287510fc6 0xbe41e187cb0076) (w 0xee17e82ff05f6 0xf0e17e82f9137d 0x1bc22d9c4850fc2 0x122a2d9c5b3020a)))) (q (q (q (w 0x174c2718bb319aa 0x88e1118ccc8b7f 0x29822d9c5b30fc9 0xb9452b81b70552) (w 0x2cc08745c5849e 0x391426a82a90cde 0x2ce286853b14c2 0x43e17e82ff1329)) (q (w 0x9141278a670fe5 0x193c30786350992 0x1f8403b802f0cf6 0x197a017c7cb1532) (w 0x4a264c49915ae 0x1f8c1918357161e 0x7640b1834f0fc2 0xbf417f802f0992))) (q (q (w 0xbe2d9803b0fda 0x1ed40c58a970445 0xbe01d87ed005e 0xbe44df88cf0fc1) (w 0x3e40b1c5b305fa 0xbe3e5802f0e66 0x1b0433c88cf0685 0xbf417f81d90a9a)) (q (w 0x1fec66640f9899a 0x3e43da8cfd0447 0x16cc01d87ed005e 0x1bc40818162805f) (w 0xbe01781c90f96 0xee17e82fb1de5 0x20f207cc1050fc9 0x2a6428684ab1662)))))) (q (q (q (q (q (w 0xbe01787508207 0x6dc0e482e50f95 0x16941c384d50a7e 0x193c34886cf0922) (w 0x105c1f9867b0ce2 0x1bc20b1c2fd05f2 0x1f843a883c301f2 0x10a21e1cabb01f3)) (q (w 0xa5c3f087130142 0x6042ea807700d6 0xd5c322850b0ea2 0xee01d87508853) (w 0x1a1468384290fc6 0x1b0c36086350bd6 0xf0c39281d9021e 0x265c3da4429805e))) (q (q (w 0xf0c39284290993 0x1c944cb4429805e 0x1f8434c87508b67 0x43c3618635090a) (w 0x10a42d987b503b2 0x142a1e1c3c3005e 0x2aec3f040938126 0x1d4406b89bf0b66)) (q (w 0x88417e82f919ca 0x1fca214c18b005e 0x7243e5824f0ab6 0xf0c0c58d7d0852) (w 0x16ce2ba83168853 0x93c3e581c90c49 0x17a61e1855b0fe6 0x3cc3a889550a11)))) (q (q (q (w 0x93c3e581c905ee 0x91417e82fb0fe6 0x156c21487b50786 0x1fb21e1cb4d0bd2) (w 0x1fac1e184298a4a 0xbe43fc402f805e 0x3b5c42143c385fa 0xede1db83570eb6)) (q (w 0x1faa284c69112b9 0x17a601787ef0a46 0x3114661896709e9 0x16340c5841f12b2) (w 0x24cc1a144f58932 0x13342f447f98076 0x19cc498803a8ff7 0xeec1de83430fc6))) (q (q (w 0x1f8c24287f8907b 0x1d4441e8c030ff6 0x17a42c68645160e 0xbc3f785210fda) (w 0x3bda087c6c1021e 0x1f8c3f083431266 0xbec0638b530ea2 0x15340e88b910142)) (q (w 0xbfc36085e909ea 0x1fbc29087ed05fa 0x191408787b5005e 0x1bc44ae87e4821f) (w 0x234c01787ef0ea2 0x3e454c840f021e 0x16445ad402f8bd2 0x21b207cc02f0f3a))))) (q (q (q (q (w 0x3aa466f410f8a22 0x24ea087c10f0a16 0xbec135434389be 0x337c3f8426b85fa) (w 0x1ccc50e8cd911fa 0x1e742c8846108ce 0x144607c87e3005e 0x9ac2f4c1070ea1)) (q (w 0x1e7401e87cb0a22 0x9ae07c87e3005e 0x1bc601787630f39 0x24f412285e902c5) (w 0x1e7401e87cb0fca 0x1fcc54c87e1005e 0x253431243438686 0x126451389711312))) (q (q (w 0x56426b84d08bd3 0x1e742c8826b09c6 0x5663f28387005e 0x10d4135c4850de1) (w 0x5661a1833f02b2 0x2b544968d0b0d6d 0xcfc0ac84df1542 0xbc3ce8591095a)) (q (w 0x5dc49641598686 0x9844fe8bb713b2 0xffc145426189be 0x1e742c8803d11fa) (w 0x21a219fc0f9005e 0x78c321856107f6 0x3e42c88177067e 0xbc3ce82610686)))) (q (q (q (w 0x14e428c851b0a7e 0xbc3ce893d02b2 0xf8457a807a867f 0x2aec21a8b3d07c6) (w 0x98419f84e109c6 0x1e742c8834302b2 0x9640a8407b805e 0x12ec2b785a50d8a)) (q (w 0x19dc33885e70d9e 0xbfc17c84170786 0xf43e583050006 0x3b9a0a8c02f0f3a) (w 0x1c4a0acc2fd05f6 0x1e74207841915fe 0x5643cf4259805e 0xc5c12c84eb0a22))) (q (q (w 0x5443f9857309d2 0x1f9c18182f909aa 0xc0400280030ee6 0x1ec3f580f90fc6) (w 0x1635b88208007 0x24ec2b984ab0936 0x56621487ea82a3 0x78c16a83c108fd)) (q (w 0x20ac32185c70b92 0x564626850d038e 0x164400181511886 0x1f943f0807b01f2) (w 0x3902001c02f0f3a 0x1ccc3da82590226 0x126c5258c3f04ce 0x20842e4836b0cde))))))) (q (q (q (q (q (q (w 0xf43e582fd15a6 0x1ec07c87e30b22 0x1e743b187e50fc2 0x1464188830b005e) (w 0x15cc0dc41138006 0x1ec001830b0226 0x1ee24287628007 0xe017879d0006)) (q (w 0x2364774846119ed 0x15cc32a82590102 0x7b43f182fd05f6 0x3e413589ef0fc2) (w 0xf43e58751020e 0x44e3f2802f0f3a 0x24844f482c90e65 0x1f943a887e1082e))) (q (q (w 0xbc3ce8763090a 0x44c3f980f90fc6 0x105c48b415980d2 0x1d8c24287e50fc2) (w 0x1fcc0ac80910142 0xbf417d82f90226 0x3e43f1802f0f3a 0x245c05d87508123)) (q (w 0xbf417d82f9082e 0x3e43f180910f6a 0xdfc71440918fca 0x12644bc8ee510f6) (w 0x148c29087eb0fda 0xc3f7802f0f3a 0xe3f080910fe6 0x2460f783bb0ca9)))) (q (q (q (w 0xbc3ce807b0005 0x1c4c1388bdc8007 0xf0c03484190fe6 0xbe43f08e4907e6) (w 0x3e6017879d05fa 0x1fca089c2af1c2d 0x165c2c587e10786 0x2b0a0acc02f0f3a)) (q (w 0x1c4c12c86db0a9e 0xf0c036840f0fe6 0x1f8c3f08e49141a 0x175424184851822) (w 0x1c943a887e502b2 0x1fb429187ef0006 0xbc3ce87eb0a4a 0xec49c87b482b3))) (q (q (w 0x120c11e87e3048a 0x1f2c3a881070ba6 0xbc3ce87e5007a 0x198c11b81628077) (w 0x165c2c587e10fe6 0x15340e8803b0baa 0x19cc32789310d7a 0xbf417f81590cf6)) (q (w 0xf43e58751020e 0x148c3f780030fca 0x1e743f585250fda 0x1c3f9403b805e) (w 0x1f94017879d0b16 0xb6426441598baa 0x1a40ac84830fc6 0x14943f787ed0076))))) (q (q (q (q (w 0x41c17e82fb0a46 0x1e7401e87cb0ea2 0x1c943f587e5005e 0x284601403b8006) (w 0x566034808101d6 0x58e54c84ad11c1 0x38642d2824517b9 0x2a645fc840f09aa)) (q (w 0x8de0ad85951762 0x8dc3f98e1915e5 0x3e45d88a9917f2 0x1b0437086790d9e) (w 0xbf417f81d10a9a 0x56c2ca87e50006 0xe017879d0076 0x19ec07c80830c89))) (q (q (w 0xc4348069168a 0xf43e58751020e 0xec017879d0fca 0x38fc063812a8007) (w 0xee06d87d0805f 0x1f7a029c0530195 0x119404a843b0ae6 0x123419484b1073a)) (q (w 0x23ec69a8a0f07ea 0x23dc34887cd0832 0x1824302848510ca 0x2ec42c8ad11c5e) (w 0x25600187d70f9e 0x3e6075885105c1 0x1f1211bc86101d9 0x9145a04259845e)))) (q (q (q (w 0x62c0da81b7046e 0x9862ca815b0332 0x16942d1856d02d1 0x117422b80c884cf) (w 0xc5c1d5875a8193 0x242c16982f084d7 0x1c5c1228b7685f3 0x39e417c8d9d1cbe)) (q (w 0xbe60ec86230176 0x16f217dc13d1b75 0xbf61468e7913ea 0xc5a17fc9f501d5) (w 0x16e42748399076a 0x15dc10a8c8914d6 0x25e440643018ba6 0x14a4408852316c6))) (q (q (w 0xc6462081508607 0x201c63a87171466 0x14ec3d0838706da 0x1f3c0e388c517de) (w 0xc0c4088a1b09d6 0x54624287f50ba6 0x20840bd89991371 0x2bf42b9892d0862)) (q (w 0xc0e13f84850ba6 0x19bc10f8da91cc1 0x13fc2e485c70552 0x6d449389810302) (w 0x15cc51784310866 0x174c1be8bef15fa 0x25e4242827f01ae 0x71c540427f8606)))))) (q (q (q (q (q (w 0x9fe181897904fe 0x327c2e384ff0369 0x8cc20f8a2f0d42 0x286c13d85d30ae6) (w 0x2ec17f4303890a 0xc0e13f8302860b 0x15cc6568c9f0f21 0x9ec50d830315fa)) (q (w 0xc0e13f84850ba6 0x8ce11985651259 0xf842538379181d 0x32b4268866d086e) (w 0x5f42e9857315fa 0x121413f823302e2 0x174c35b898082e3 0x5c424d4233890a))) (q (q (w 0x5c62e98afd0466 0x5c44eb84ff186d 0xcfe2e98afd0466 0x13fc19f8a2f0369) (w 0x197c540823313ae 0x9fc65681710956 0xcfe2e98afd090a 0x191c34882e11e09)) (q (w 0x18b442c80308687 0xaa41a186051cc2 0x30dc63084ff0b92 0xd14496824504de) (w 0x12ac32f833f086e 0x103c656823302e2 0x12142e98afd0ae6 0xc0c13f80d702a2)))) (q (q (q (w 0x12142e9800482a3 0x46e08d8b12800b 0xc23284631481 0x42e08586d482e3) (w 0xe9c2e482d71b9d 0xd143d3851684ff 0x247445b89350936 0x15cc56a855d125a)) (q (w 0x69e0d388be8607 0x2d5a19fcba90ff9 0x5d61378c8d02ea 0x207a1a1c1c70a7d) (w 0x2d521b6c461162a 0x2c1a1d3ca99085e 0x3ec40f43ab8b1a 0x387a1dac7410ec2))) (q (q (w 0xf5c55643c39476 0xf8e2c38b5a87c3 0x1d043b088ff1092 0x147a1fdc7c503b2) (w 0xdb44d189e312be 0x7041c386911b9e 0x283c3028319038a 0x1dc51f88fb0c46)) (q (w 0x120c46788011c3a 0xed41f18849103e 0x30c05087c50ec2 0x12047214429818e) (w 0x295c4008de712fa 0x18343238a3f1136 0x3a6c089863f0c72 0x1c8c21487db033e))))) (q (q (q (q (w 0x13402280a107f6 0x12bc06187410ec2 0x1eb406387c503b2 0x191c30281288853) (w 0x207c73d80ec886b 0x2ab4440846108ff 0x1e3c01e87db1d36 0x1d8402680a1105a)) (q (w 0x30c3a080c70f8a 0x17b414b44818006 0xed4253c50b0302 0x30c0508aad06ae) (w 0x31c3e281d90ec2 0x120639284810f5a 0x103c51889dd1c39 0x207c3028691091a))) (q (q (w 0x120c44084610252 0x11424083b5155a 0x31c3e28761009a 0x1334240c0c30e82) (w 0x1144348428895b 0x12b2025c4810096 0x21d2025c04b0906 0x1184424881f10ae)) (q (w 0x10a6391884904a6 0x12063b08101103d 0x15a424086550851 0x1fc02387230ac2) (w 0x12c22d858f1032 0x11c32a4429877a 0xef40258dc08903 0x12ee43f8b14895b)))) (q (q (q (w 0x12b43a083b51426 0x12c22d8461103e 0x1dc42487c5077a 0x10a621488010ec2) (w 0x1eb2256cc031559 0x33ea214ca310852 0x207c476867d048a 0x116c23086551092)) (q (w 0x15a402586031002 0x10a40f785910ac2 0xf43ed8ca7077a 0x140c2a844298852) (w 0xef422f84290d9a 0x2afc2b044c98096 0x1544264849b0b1a 0x12c22d84290d9a))) (q (q (w 0x168a214c483077a 0x2f4c1f044c98d4e 0xf86027804b1806 0x135e025804f0959) (w 0x138e6e08de9033d 0x30343ed8de701f1 0x1a5c6f484e31876 0x7d43b080771b82)) (q (w 0x135c54287ad0422 0x13c0258c030906 0x7d61f088010852 0x133a0e7c1cf19c9) (w 0x7140ab837f14c6 0x274c6934211955a 0x7d424181eb13d6 0x10a4027804b1806))))))))) (q (q (q (q (q (q (q (q (w 0x26c06e812087c3 0x261461b8c670e46 0x373c3b087db0f5a 0x37618e847c8137) (w 0x1040e88a590135 0x300c4e981e51342 0x10a424189eb03d6 0x7d41f08bd30096)) (q (w 0x7d40f58ba3009e 0xaa452b409b8852 0x41c06287da83eb 0x2e421f0c761076a) (w 0x2caa26bc04b0136 0xf863b0881f07c2 0x120c26b8acf1559 0xf8630683e089af))) (q (q (w 0x302418b842b1c39 0xc5a271c39b0766 0x7941f385830856 0x20044d083e10136) (w 0x125c1a887ad0906 0x125c271842906ae 0x19e4214835106ae 0x138e40087ad0ec2)) (q (w 0x138c22f804f07c1 0x1eb424188010096 0x12b602584ac87c3 0x117c256837f1dc9) (w 0x12c60184970906 0x133c41d44ad8852 0xd2424984b50296 0x179404e854d0456)))) (q (q (q (w 0x182418c840f0d7a 0x2cac4df8a230c0e 0x41440f434980ee 0xe6c2148349096b) (w 0x1d841dc88010086 0x288a021c6ff0092 0x200439180fd1ab2 0x91425a8c1281fb)) (q (w 0xe6c37f80fd0086 0xee4400876100ee 0x3f6241845c8087 0x11e43a08c0d08fd) (w 0x22944208d7108c2 0x8bc12c87db1d6e 0x20b43c7803d10d2 0x1243b0804f0906))) (q (q (w 0x2e4455643498006 0x764021447f8096 0xd243d684290f8a 0x3adc06283b48087) (w 0x134c2c38e1c818b 0x3144df8a230632 0x11fc15384970366 0x1eb403b80431722)) (q (w 0x10a402587610692 0xee4400804f0736 0x31678789e28087 0x37021a4c0430959) (w 0x11fe02580430906 0x4745008d730595 0x30341fd8aac8597 0x116c1b6884887f7))))) (q (q (q (q (w 0x28fc302869107c6 0x120c55683a71002 0xfec3918c03092e 0x1d8423f83b5181a) (w 0x10a402580431806 0xdb41a487ac86db 0x12c6e083b48693 0x153a1b6c4830086)) (q (w 0x125c04d85c30422 0x117c4d084291806 0x322c02580430906 0xd2402589250692) (w 0x2a642138b548423 0xb84556864d07c2 0x300c1178429092e 0x10c025834913d6))) (q (q (w 0x8443ed836d0906 0xdb426b8de686db 0x268415182a90b86 0x12c021822f0906) (w 0x228a108c2110692 0xf9c2c183170856 0x2104108809b03ca 0x26842148c03092e)) (q (w 0x10c241834913d6 0x237408940438096 0x9cc6e7404b9bca 0x2dbc36a409b84f2) (w 0x1234469888c8423 0xdb60608ea28693 0x29ea1dac6bd17d9 0x134a1f0c7c51416)))) (q (q (q (w 0x52c18c84970b0e 0x35041fc8939155a 0x18142f288f70c8e 0x80426c43e38c12) (w 0x168c2d2846508c6 0x200470e8293162a 0x20ec476848504b2 0x18e442488110f1e)) (q (w 0x234c32588650c8e 0x8f412282e10c9a 0xf43ed81070b22 0x21a4001881f0ec2) (w 0x10c11e88b1031e 0xf9e03e859103de 0x28bc45684bf1259 0x7bc138823f847e))) (q (q (w 0x8f21fcc07d0b22 0xfee03e859103de 0x173413f84611e31 0x2004434891f048a) (w 0xf43ed810703de 0x212403e881f0ec2 0x9b41fc83e70552 0x9fe55d83fb1162)) (q (w 0xf9c13f822f033d 0x27a20cfc03d07f2 0x207c4008d5900da 0x20443a0807b0e46) (w 0x1ee0cf87610086 0xeec04180910785 0x67c2c881ef090a 0x169419681708107)))))) (q (q (q (q (q (w 0x212412d89cb098a 0x12343048865105a 0x200431386050d22 0x342c11f4091820e) (w 0x195456a88ad0092 0xdb43e282550122 0x191c348848d08c2 0x20046ac86270c0a)) (q (w 0x67c391807b0106 0x7bc2c887db020e 0x1d840218811007a 0x74454d4049903e) (w 0x103c3e282931812 0x75c0a08a7d0552 0x18ec23088930ae6 0x1ee30488f70c0e))) (q (q (w 0x57c1cd8c010bb9 0xb84172865503fe 0x217c3ed818f03a2 0x91413e8dcf1a82) (w 0x1e3c57e891d196a 0x17942c28077105a 0x28fc30286470c12 0x1ec246840f1ab2)) (q (w 0x204451f86050d22 0xb2a03dc801103e 0x1f6c391874104fa 0x1ec083810101f6) (w 0x1eb440f80430066 0x3282041c7610092 0x1a44246846105a6 0x1bfc0828a3f0c0a)))) (q (q (q (w 0x47402e89e70e82 0x20c70e89e70e82 0x1eb40218811103e 0x2463b088010092) (w 0x1aec17780450349 0x174048813d059e 0x38744f38741023a 0x10c408881f0106)) (q (w 0x1d8440080490f5a 0x123410081708123 0xca443286910b46 0x283c42f86090c0a) (w 0x3ee03b8a3f144a 0x3ec0afc1050dfd 0x21244168091048a 0x204440f80831c3a))) (q (q (w 0x200402487ad0086 0x41c07d40918ec2 0x1eb441687db1bce 0x94c07d419f9092) (w 0x67c04887230202 0x200404188491c3a 0x1d840218811105a 0x20e02487ad103e)) (q (w 0x1234100833102e1 0x219434885a30b4a 0x283c51086090c0a 0xa4c3e2409181d6) (w 0x5c40e886cd0416 0x12442b483310ac2 0x219434885a30b4a 0x181c30486050c76))))) (q (q (q (q (w 0x20c1dd858f105a 0x10c408881f1092 0x1d820d2c76101da 0xffa0ffc81f1ac2) (w 0x47420380cf06e2 0x17343918a2b00fe 0x9146f3825305a6 0x7fc2308893034a)) (q (w 0x163c3d6881f0086 0x212404183bb090a 0x57c3b040cf8092 0x101a067c0cf103e) (w 0x103c42b815f80fe 0xeec242858f019e 0x120420340cf8106 0x163c1dd8485081e))) (q (q (w 0x1f6a0d2c0cf0106 0x75c15482d310a6 0x1d04348848d08c2 0x1ac07589e90c0a) (w 0x10bc0af41ff8202 0x33c0d281ff0e46 0x20c2c784850776 0x10c40880490f5a)) (q (w 0x2aba041c81f0ec2 0xc32b40cf8006 0x696001830882bf 0x1de20ffc0030cb5) (w 0xc32e420b8006 0x8fe0018616845f 0x2d213fc0030bad 0xc01240b58006)))) (q (q (q (w 0xb2e0018b98804b 0x1c2167c0030875 0xc23440718006 0x2f600180bc8613) (w 0xe2a051c0030145 0xc1e9432d8006 0xe2e0018e7a86db 0x1b721ddc0030ab1)) (q (w 0xc01a43c38006 0xd613e891c8007 0x3a1e9c1d1044d 0xf41bd43e7851a) (w 0xfe66ae800e86f7 0x2ffa1fdc48508a9 0x164c5fc44078b0e 0x10ee2c38a5c8853))) (q (q (w 0x2b7204fc587013d 0x162472544558c86 0x11fe242898c88d3 0x3c2240cd7f0a6d) (w 0x10743fb40f19a32 0x1dc75a8a3e883b 0x37845598764895b 0x250c03b8b92896b)) (q (w 0x1366290873e89af 0x1eb43d185e10dd5 0x13ae1cd89be89c7 0x31459583870c61) (w 0x120c6b88e30818b 0x115e24184570262 0xe62001c2530005 0x20c43ea82650efa))))))) (q (q (q (q (q (q (w 0x93c59485a28733 0x14465e38a388a07 0xf820fdc1fb05c5 0xa5a28bc24d00d6) (w 0x181c16c863b09fa 0x125c1d38aac8a6f 0x217c00785170e46 0xe9e3e281d91416)) (q (w 0x14e650586a50f89 0x4010801b0dfd 0x18442f784f7024a 0x17cc14b878f105a) (w 0x3b4303860b0c76 0x282c0ec824b05ba 0x14e415682ab0a2e 0x4045bb40018f8a))) (q (q (w 0x8630688b28037 0x2e423285451431 0x18a413f81a503ba 0xf6402d85f50bee) (w 0x23419a800d006e 0xde1008101011e 0xdc2fd86051165 0x18cc4bb85a50452)) (q (w 0x1ac00d80210dae 0x216412c40378846 0x2e608085fb0c0a 0x4963b080bb04b1) (w 0x59c23284631115 0x1a44172848d032e 0xccc30282090c8e 0x49450780eb01f2)))) (q (q (q (w 0x40405c808f011a 0xf43ed84230ec2 0x4961ab84568173 0x1be20b3c08b022d) (w 0x4145ca89031ae6 0x45c14f811701e6 0x77660581059786 0x38a2099c1330ec1)) (q (w 0x5bc4e4420199be 0x268c1648c2502ee 0x119c39484611836 0x5be66087570eaa) (w 0xa920bbc06b1441 0x5da0cdc19b0346 0x19645ee417784a6 0x5de0ec81768413))) (q (q (w 0xcd64d288b914ad 0xa5a031c2cd00c5 0x18cc31f88af1a56 0x9140a5822487b3) (w 0xaa40c082f1036a 0x18cc31f89a5052e 0x19bc5bc422583b2 0x271a29cc2d50a2f)) (q (w 0x28a42e48871058e 0x56c63c803d116e 0x38041378e628a9b 0x15660ba8b888a9f) (w 0x15963e780bb0f65 0x237a2b6c42d0cdd 0x30c601456f80fe 0x15dc2b0458b8772))))) (q (q (q (q (w 0x83c2b0458d83d2 0x1fc00542198432 0x5e4177407f822e 0x11f2177c279012e) (w 0x240158a650cd6 0x1fc005804d05de 0x3cc24280e101ce 0xb4c70480f7022e)) (q (w 0xee4005402b81ee 0x1fc04c833d080a 0x3cc2428473085a 0x39e01580f7022e) (w 0x11a41e281ab0a85 0x102c20280df0b1e 0x10b419e82d3098e 0x19bc242830b061a))) (q (q (w 0x382407b811701e6 0x37e03f80e70056 0x1fc06f856d0131 0xac07b811701e6) (w 0xac02e800a8057 0x2a62015c0f7022e 0x58412f405d881e 0xa54291813280ff)) (q (w 0xae0158c0a8133 0x1eba06fc0810805 0x121475e40e78a26 0xbbe50d8aac8267) (w 0x4aa19ec42f1532 0x1a404e879700c2 0x2ebc31182790a7e 0x39a40538f1702ba)))) (q (q (q (w 0x12143af81dd0f86 0x1cfc0e4833d108a 0x164c55680ab078e 0x2ac6ee803d0f56) (w 0x1eac2c98aad0392 0x2a1a0aecb49007a 0x10b45a485930372 0x2aec19e815d07fe)) (q (w 0x5aa0dcc0db02bb 0x21142b482cf0a56 0xb4c35681d70b96 0xf34230846503fe) (w 0x1a4419483f5091a 0x283c512886511ee 0x225405d86090c0a 0x27a439f81b90f86))) (q (q (w 0x1ffc03b81dd1052 0x1d7c01e87ab02ba 0xd4422416b901e 0x5ac2078035882e) (w 0x5ae0ae87ff095e 0x1cfc4f384171bb5 0x1ffc0b58aad078e 0x1d7c01e87ab02ba)) (q (w 0x28b439f416b901e 0x300442f8467048a 0x6e43e181d90176 0x774407816b0746) (w 0x1eac0ae87ff00ee 0x2be20b5c75f007a 0x24ac20b851f0906 0x5842e6825f1936)))))) (q (q (q (q (q (w 0x8ac15482030326 0x18ec2f289a5052e 0x217c3038609048a 0x774414878b147e) (w 0x1ffc03b808b05b6 0x1f0c0ec875f02ba 0x64e0b5803d0f56 0xdc42c18a1b0a3d)) (q (w 0x17342e580670356 0xb4c03280e101c6 0x284053873f023a 0x1963e1875f0326) (w 0x8ac58a82b300fd 0x179434889a503aa 0x181c30486050c76 0x1cfc0538de51de2))) (q (q (w 0x1e2c032846108f2 0x22c16d81dd1052 0x1d7c0ae87ff00ee 0x1eac3e181d902d6) (w 0x7646094065807a 0x57406d806480cf 0x24146b98d0e80cb 0x11840328aef023a)) (q (w 0x2bd420b8b4280ff 0x22f468788451936 0x2194230806515de 0x1fc39f8de50c12) (w 0x1ffc03b80db0f86 0x1d7c01e87ab02ba 0xd0c4ed88408117 0x28c44228377082e)))) (q (q (q (w 0x1bf424180c91372 0x1940ee808b038a 0x1814348846102d6 0x1f0c03f873f1bca) (w 0x5743ff807701b6 0x1fe3af803d0f56 0x123434d860f1655 0xf43d5807f03ba)) (q (w 0x1fe0ae87ff0ebe 0x1940ae80350ffd 0x38d201ac07f081e 0x1c8421188451d7a) (w 0x7245564065806a 0x17542c382ee80ff 0x26d411287c28117 0x2e0c46985690142))) (q (q (w 0x1e5c248887908e2 0x21044a4853f070e 0x94c03f88390a46 0xf43d580350e42) (w 0x774032808b108a 0x386459875e8193 0x13542d286d90c1e 0x1c8442282530192)) (q (w 0x22c01e87ab006a 0x1272064c8cf00ca 0x1a6c2b4863507a6 0x1d7a071c48d0cfa) (w 0x268405087c302ee 0x341c3e1415d88b6 0x15a433d89b50c6a 0x1bc12984db14fe))))) (q (q (q (q (w 0xf43d580350e42 0xe6c0ae86b482d7 0x3243ff81dd02d6 0x1c840458845099a) (w 0x57601e87ab006a 0x1184246829d0cf9 0x1940ee84cd02ba 0x1bc045884504a6)) (q (w 0xd439080c90ffe 0x6320aec03d0f56 0x5ae75d89b91ad6 0x52c4ff84b10bb1) (w 0x14ec29f8caf070e 0x210406d806f02d6 0x57441c807f0a46 0x1940ee80c90ffe))) (q (q (w 0xd4390808b108a 0x196241803d0f56 0x2ec50783910df9 0x1bc032880f03ba) (w 0xf43d580350e42 0x210406d87c30ebe 0x187203fc7ff1bb6 0x340b683bb0966)) (q (w 0x273458a85a50666 0x18d434886cf011e 0x27fc33d86710bfe 0x22e129806f0306) (w 0x18cc68380bb01f5 0x1d7c4f38021006e 0x20a43c5807f04a6 0x1bc032880f03ba)))) (q (q (q (w 0x1eac01a87210ffe 0x5f419d407f807a 0x286c29f892b095e 0xcb442085270392) (w 0x118c16986fd0722 0xe1c032880f1052 0xf407087aa8193 0x1a6c30780350e42)) (q (w 0x3240aec48d01c3 0x1fe03f848503ba 0x1242064c2d31255 0x1fe0ee807f01c2) (w 0x1fc39f846702b9 0x196032880f03ba 0x108c2428ebd1089 0xd439080651c6a))) (q (q (w 0x1961b080ce806b 0x193c03fc1f50b95 0x124443c869b0ad2 0x16941c38a0881c3) (w 0x191c3678491130e 0x341c31988e911a6 0x219c420859b0442 0x57601a87d903ba)) (q (w 0x2f220b6c1d90455 0x1b8a0c1c0690412 0x38d20c9c7190722 0xd3427c84931c52) (w 0x1c5c1d184450a8e 0x1b8433f84850e2a 0x6ae38c848f0d22 0x15fc23081170906)))))))) (q (q (q (q (q (q (w 0x2d442b98193027a 0x154a0dcc569090a 0x323a0eac0f311c6 0x119c3828aed0a42) (w 0x15fc38c87170356 0x15cc0c9813d0e2a 0x7542b4848516a2 0x2d4209ec4830372)) (q (w 0x3564207848518ca 0x1c1a09ec485027a 0x2fb4361860f112a 0x38d20c9c4850e2a) (w 0x2846ac8521111e 0x1c1c3168a7718ca 0x1c5c1d181931c6e 0x121438a8b51081e))) (q (q (w 0x64a0d5c70d0e32 0x64e38b871903ba 0xb2453b80a91c71 0x154c0d587070c5a) (w 0x1c640c98e3701b6 0x103c5a885590e1a 0x121438a87170746 0x183c44a80cc8327)) (q (w 0x6ae2428bed0d86 0x3564290818b1c69 0x38dc164898518ca 0x122424387050356) (w 0x1c6438b819308ce 0x2d442ac870d0e2a 0x1c74241840f090a 0x15a42b9857f027a)))) (q (q (q (w 0x123a09ec48516a2 0x1a446ac82e50a5e 0x1a1c33f8c650c9e 0x91438c870717aa) (w 0x2d442e9813d0b72 0x154c38b840f090a 0x18b453b41938e22 0x64c05d803d022e)) (q (w 0x6ae3838717090a 0x30d4140854d0e39 0x38d419f818b09ca 0x356406d85210a46) (w 0x1c640d58c651c6e 0x4f44f285b90b6a 0xe8c20785d316a2 0x6e624287150e2e))) (q (q (w 0x279477d8af50e39 0x120c0dc41d58ba6 0x2d4409e81d508c2 0xb9a0dcc40f090a) (w 0x286c6ef82f51352 0x27940798553154e 0x7d60ea855d0ba6 0xd7c4b68039125d)) (q (w 0x172201cc55d090a 0x1954154822d18f2 0x2ec1cd83f101f2 0x91438a87070326) (w 0x279401c870f08c2 0x1574685871703ea 0x4f42dc81d50372 0x103c2428b510ba6))))) (q (q (q (q (w 0x19520c9c03d0e22 0x2ec1cd8a2103a2 0x914383862d0356 0x75401c870f08c2) (w 0x7d42e985b913ca 0x12145a8813d0372 0x64c3868717081e 0x1cec28a849a8327)) (q (w 0x100432a821909ca 0x15740c9844d089e 0x16e44f281d50372 0x103c2e9813d0b6a) (w 0x4209ec48516a2 0x3a0c9c4850742 0x3a8a0d5c4851236 0x1214007801107f2))) (q (q (w 0x24742b980388373 0x20c43158ad50073 0x1214008800f02ea 0x103c5a8813d0832) (w 0xdbc24d41d5890a 0xe601c814083eb 0x29a416b81f50ab9 0x34ba0fac1410ae6)) (q (w 0x6aa101c9cf1bda 0x6ae242800f058e 0x3c0c981750c56 0x2d4420784190022) (w 0xe820c9c13d090a 0x97e2428b51081e 0x1a2412b810b08dd 0x8bc0af82550bc6)))) (q (q (q (w 0x3004302835d0c8e 0x42e03682d910b2 0x191c182819105c5 0x21640858605055a) (w 0x205c3bf87d11a42 0x24fa085c75700da 0x155c30382450d7a 0x12143fb85d310b2)) (q (w 0x1e8c0ec87570176 0x103c085803d022e 0xe8c209841b16a2 0x4f43ab806d100e) (w 0x57e24281930fee 0x2d440ba8d5b1235 0x97c697840f090a 0x12145a8840f02ea))) (q (q (w 0x5d60c9815f0f76 0x1fdc5a883e31655 0x2d44207824d18ca 0x1d5c03688070746) (w 0x1e8c24287f7027a 0x64c0af87bb02ea 0x57c3dd84850076 0x15ec10141758326)) (q (w 0x5d40798d210212 0x174c0c9815f0f76 0x57e2428b51081e 0x42c2dc820f17f9) (w 0x1fdc2e98aa70aee 0x9141f6410b890a 0xf40bac91d03ea 0x5442e9810b11fa)))))) (q (q (q (q (w 0x1b442c86050c8e 0x1eec40384850fee 0x191c0ba41918eae 0x1fdc03688590c0a) (w 0x5d63dd8807090a 0xba40e0841f05f5 0x1d5c0c881750327 0x104c3dd810b11fa)) (q (w 0x75440387f70836 0x5442e9840f027a 0x120c0af848516a2 0x34846f6810882eb) (w 0x1eec08588fd02ea 0x2d440a8840f0ba6 0x1fdc209841b100e 0x1214241815f03aa))) (q (q (w 0x57c0a88039027a 0x103c2428b510906 0x25b458f85b88213 0x654358410b8ba6) (w 0x1a8a09ec5d30316 0x2d8440a415f83fe 0x22604487d082eb 0x1d4c4f481b90e69)) (q (w 0x64624287f50fee 0x355424b81b7042d 0x15a4327805705ca 0x123443a82a90d36) (w 0x6e439a8467172e 0x3c3fa819100d2 0x1f3412d88671002 0x120c24287f7007a)))) (q (q (q (w 0x2d720c8c485100a 0x233453e81d10ad2 0xc5405084610e8a 0x27b435e86751d12) (w 0x19ec339806d0c1e 0x208c40a8b2f0eca 0x4240c8803d090a 0x7561d1897e8373)) (q (w 0x3b920face6f0aa9 0x14341fb84970632 0xe1c2288a150ce2 0x7543aa881103ea) (w 0x80e0cc825b10ce 0x2563a780950f65 0x39640fa850d1b29 0x219c0ea87551022))) (q (q (w 0xf4101809504b6 0x365c61242038212 0x174c2868a9302de 0x31cc269416f88c2) (w 0xfcc18c816f092e 0xf0c2308a8319b2 0x1d3c3a385d3095e 0xe8c7208729007a)) (w 0x16f8eaa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,326710122738502948880034163708071736770591),(1,209531928449054416897175884165599798392596960473333766),(2,9003029044096224927858),(3,1035949972367810657),(4,98967590600851),(5,1196065),(7,14362820694),(8,14362787926),(9,1085489570215706822),(11,58656931932711449301669082909898965022),(12,132505983983792),(13,3578920582118711222297),(16,1932097570147131417),(17,52174531574135881825911143057186021425),(18,19109802627395240610011181250072821792),(20,69288159443515199456957103638206169105),(21,1761313),(23,1058466321506164903),(24,16107061278),(26,128655813328993),(27,164713282907300581937537245383196120678425),(28,9187482970184066859122),(29,117660294316096),(30,1581239),(33,131956093378672),(36,8855261394934149546010),(37,29318849468124207614500886),(41,9076816017638122807410),(42,136905372303390),(43,134156593750204),(44,136351992594552),(46,15503908953),(47,71032915284515950502764574),(49,132504104640665),(50,30226576990133590732374044),(51,34759827313132582266470431),(56,14351814606019314769930),(61,338961118715223423477104695797023345164306),(63,96723068571136747075199008),(64,1728663),(65,1080944732324888602),(68,9150643512037700993088),(69,20106601917395091675491291283084017689),(72,1349350269887736214376938461898709597021224982),(73,94909347827387610566189106),(74,38219828395957838098881975046828662806),(76,1080990367291809825),(77,8855306451825036828784),(79,1121528813870317745),(81,123623216840922668328017949),(85,16174653495),(87,328052308252839988871399135960322678136854),(88,132506923311292),(89,596758129821416697577467207712),(90,14942272545964605792262),(92,4868231427504917901842192254836758),(94,14942272559708702466054),(95,136905372664000),(98,4766908503915195264610581161967647),(100,132504104665245),(102,4340886311299181682536833895104542),(103,30226576990133590396829724),(105,16644530296),(107,1384481),(108,132506990665904),(109,14362878139),(110,67103316034431699727360147),(111,9076798002144061472919),(112,4462429723612572668230359314784288),(113,185597008749640286934885949793137348518734030342193174),(115,1121525514597146738),(116,1004408280489803840),(120,708167595791415050852201144351),(122,1085496716839944380),(123,1277985),(124,19647258430245742634549270),(125,1349350269887736214376939605601358411091664922),(126,120960977551514),(127,4422025862299828705672540457263126),(129,8892389116448794665075),(130,12952805409),(132,14966521945),(133,9187482970184066965658),(134,8338914727845095194738),(135,8892389100503392747690),(136,14362001441),(137,11584848044704326213661),(138,10201079841),(139,1245217),(140,1121528814138835117),(141,34155733486830477442940945),(146,15772385499),(148,1288061931168718877),(149,1368210),(150,1400978),(151,1466514),(152,1859730),(153,2040023),(154,14905419600110310195234),(155,1384594),(156,1417362),(157,1482898),(158,9187537017229832315061),(160,136903963377778),(162,36573843362474465589395478),(163,614064202836095017817093685273),(164,194620672491619),(168,1121518917392867442),(169,1324114368224616454),(172,10552596076480952533023),(174,38882373333029080283479604536747155478),(175,1598832848935682120),(177,127008425828554),(178,122607828803737),(179,270361),(180,277330306866150144393750085666),(181,614091105900306089423310078128),(182,11437499272096353927190),(183,180358712950253584062535043097193764333258606083571742),(184,289712427268423716297037643828),(186,846825948315337126360306606102),(187,299616248301339463385859964953),(193,1040450273326333975),(196,8670879544584770527347),(198,128655344107691),(200,614085663852018425245582229529),(201,9187347843502608105568),(202,134705946517685),(204,15503646784),(205,102816216883354),(207,2765619107595204950145381918234197714673066010),(208,1108012515215155369),(210,1805998431794724936),(211,1121499673187950706),(213,14966693974),(214,574474001922593828808655323251),(216,136355213959288),(220,5030589768856344906682912821477401),(222,7490247391470645756065),(229,1085487369917145244),(230,93702598165047054264844328),(231,72544035543942852433494184),(234,20106906153539146450547647743141347350),(235,136903963148402),(237,11289920813158069854226),(238,794657),(240,131957100380224),(241,100617462112370),(243,102816485367922),(244,99517816004722),(246,102816619585650),(247,100617327632498),(248,102816350888050),(249,837769598330101906),(250,29319661219429147404869654),(251,819754100241612915),(252,127005874872384),(253,284745856294081232413839851546),(255,1824012830304206920),(256,1058456975187476648),(257,2486829846768382497948481142746049358124490774),(258,842266599142613106),(260,127005875413142),(261,1747451636638908488),(264,284745856257174233466464870422),(265,8523418181985845526698),(268,1108000969470681202),(269,8117553799512148385973),(270,103371201177185291808202822),(271,16108011550),(273,1058452027854946472),(274,129362183934674533876162586),(279,1837523629186318408),(280,96722109214379864847237176),(281,9187496484833320444018),(282,9150449853955188408377),(283,2398328957551801262106),(284,1121515066619011186),(287,1769969634775760968),(289,7785070982491178999825),(296,123617129618052973334986786),(298,11806208973589042167833),(300,131953677172794),(304,71032915140395255606796314),(307,511804786755282129721090455014657052999714),(308,12618009843414642122777),(309,8191340775256626905288),(319,1751918947952836614),(321,136904903016550),(322,299616249518986732075724759071),(323,1121523866068074662),(324,1950091076392181789),(330,126456722931745),(333,986392234793762971),(335,106113409425438),(344,1032476752812825342963425402906),(347,247606446115881701997610811420),(348,846825948315481241548315213846),(349,8228072115122340020338),(350,34759975013195857382342687),(352,842272646657925267),(357,15089702383366206349318),(359,930967483754975380807849967688),(364,27506087995559712257204246),(367,132506655146153),(371,9187559541273403990130),(372,15705055328),(373,4868308198224948165136321855356958),(374,136902150144030),(380,41376643411997154751520124616684331030),(381,1058472368484516013),(382,539789007449265794708884676630),(383,18136064199188913963876374),(384,5050916745813859676669563930845298),(385,75264118777704949516443762),(387,1950108670390173727),(388,15052993577442286829597),(391,126458467852378),(393,131956832157786),(394,708176663915698833779585720342),(395,14228750536),(397,103375185313602399407587400),(400,1085494518957662409),(402,616564870211069025591485923532),(406,14315123814493300858897),(410,299616248522722925113529073690),(411,132506990485703),(413,614091105900306089425726292136),(417,132506722107561),(419,15237447501882203758617),(420,334868258183208656722465986525190942883866),(421,1085494518286459016),(423,284758249185828961997027688479),(426,129207784661197),(431,1099003116198985896),(434,14564114486),(435,240186967199498103152007438358),(436,8892371093253386535065),(438,3166841946426044148029137236295895989476368410),(439,616564870247944482845639983200),(445,12281847872),(453,47688082829932397421023843468236267546),(455,1040437075159490590),(457,213862125977699),(460,75264709050997310018199666),(464,136903694672053),(467,326709956585003475765550050731639445913631),(468,8892384600202501554345),(469,1058472916428152946),(470,14966857915),(472,8191340769209044123762),(474,126034796857414182844719159),(475,1058467972921352306),(477,14315123814493904920648),(478,120410684416114),(479,981904030141407347),(480,1108007018663657586),(483,132504104444057),(484,3247018808625517027353),(485,5030641767175100402923142334816370),(487,503637843795665278203456558679590902759458),(491,1040451924875460755),(492,1059729870828753391250112397338),(495,16174653597),(496,39881261899389527615064919489227513878),(499,14362001467),(503,106393515609127175525695520),(509,1017936123883069554),(510,6491138682434297600114784385359897),(511,119311441690777),(512,14832853192),(515,1121528813870399654),(516,972895731106496662),(518,842273747243294867),(526,846816881224260179240432631863),(527,136904970133618),(530,132503634911401),(531,136903762043084),(532,127558852731046),(533,136904701657289),(538,1445687918126686237),(540,136354006220952),(541,9187564043223227007144),(552,1020135437826175645975857856537),(553,779206302714044447),(554,72543777406637004004171890),(555,129207382008010),(570,1117025213437550707),(573,117110606110834),(574,67103316034431699526033555),(575,73753145970629599435251826),(576,539799892283084789997877297183),(581,1108013067185963177),(586,1589867979603378208),(587,15705333875),(588,129208120270962),(589,15705358563),(590,74962403881174953736159346),(591,9150670550679036493991),(594,1666451723256750181),(595,581900130225687301397571428378),(596,36574175444400187866800160),(597,132506923507916),(598,26297162157928485549760538),(602,614076294639919340379128987678),(603,134155117068476),(605,10588976087196683132960),(606,1112509519048122522),(608,1585388571379564576),(610,3579060201952221806617),(612,1400686012351053880),(614,15503966322),(619,1080992565643894807),(620,128653330358300),(622,13282160193960348811304),(625,12987588791863825842208),(629,7784917850759610236959),(630,132506923376811),(631,72846414748459278966325424),(632,1080992019110232232),(633,65894353213216138428104759),(634,1080993118688862322),(637,13651113095330942828587),(640,132506923557037),(641,7626953570371634206016490975977494),(644,15200626076826783178769),(647,9187564045425673109709),(648,72846267133972093150511302),(651,1085477473977016477),(654,13758734493),(659,213862528663654),(662,100615582834774),(664,1589820698388586525),(665,1482785),(666,1121523313359126711),(667,47688224791941319975341748846529298454),(668,132504574402717),(672,1058472919313989746),(679,1121523315775037609),(680,68312389427989571186147442),(681,105563317084184),(682,12986944724889504055321),(683,55009666959171736945557530),(685,136905372819660),(686,1099002568859426930),(687,1108019663919792242),(688,1108019662846050418),(689,15705358432),(690,8043645209524696244251),(691,4462429720892452689616495507144726),(695,118207768879200),(696,235847391895578),(697,16712114290),(698,136905641074802),(699,136905640812658),(700,16443416690),(704,9187586551876387512472),(706,16712130674),(709,1058466323385000083),(710,9187586549676558671986),(711,16577650802),(712,16577388658),(716,9150697576126098096243),(723,132503769145517),(726,1121523315305422962),(727,15772410029),(728,132506923434189),(729,1121531011081502834),(733,1121502420288798744),(734,86446239720617418101612566),(735,8892389116448995672233),(738,96722957958226299228446752),(743,128653061922840),(744,132504910004400),(749,14315123789751604543522),(751,1121523863517569138),(752,12987016787981905428497),(754,3449143),(756,8892389116447989096562),(757,3547451),(760,130307631538349),(764,567610097522479465506875767785882801881110),(766,3449113),(767,3547417),(768,3416349),(770,3383583),(774,3514655),(775,3547423),(776,14499591230488700059682),(777,14647165183078376472610),(778,6862873374452841963543),(780,217710819360870),(781,1116992773347090489),(785,3914940843157395123115444261830678),(786,132506923434160),(788,3186995),(790,117659959230487),(791,41377211416037469320923458104017076246),(794,3547447),(795,8539466439748039542110470267093014),(796,3383611),(797,3416379),(800,132506923581659),(801,16443154546),(807,3547457),(808,3187043),(809,16174915760),(810,136903291977842),(817,999899733798363233),(819,32040223946946570214768650),(820,1116998272919207993),(823,14832697501),(824,3383639),(826,284755528881373903497283764246),(831,3383643),(832,2842911),(833,131956831862838),(834,3514715),(838,11806461196059701379097),(839,15436234854),(844,11437373169657520209951),(846,7121294492848562176054),(847,3252579),(851,3088695),(852,129207314882764),(853,12766061183063787266077),(855,16107323504),(857,16644194424),(860,136903761952921),(861,6789158511833712345236),(862,3416435),(863,3449203),(868,106115020095641),(869,9187442420744721891414),(870,12550824050),(873,9150670557277515841651),(874,11806208973589243494429),(879,15532703502249109282872),(882,1103499570611110003),(884,86441553801710807428620317),(887,136355146301553),(889,1085494517749383337),(890,130304208887976),(896,136355549888632),(901,10201743384),(910,810742502202212376),(914,15436898419),(917,128655075106870),(925,98968060395688),(929,136355147202680),(932,1196062),(945,14899667058),(948,12215009334),(950,837768498281513018),(952,12886097984),(954,15704399968),(955,132506923385019),(960,15503728827),(961,999919527893991578),(962,1040451924674535578),(964,1108009767442727026),(966,8634076145474074149062),(968,1099010266179010764),(969,9187564043225643262066),(971,16174973137),(979,121510599155912),(987,1445703312832987167),(991,98967859069096),(995,842273746773524594),(1006,299616249703454172812820086813),(1012,842273747646120104),(1025,1058473471284658290),(1029,8043591158639566749789),(1033,129757070663794),(1036,986406526230118514),(1043,67404514350056843261575318),(1047,8043622688235273388188),(1049,8191340768108660023410),(1051,98967590625448),(1059,8191345281052122964082),(1061,616564265785057199026815279219),(1062,15435964432),(1063,8228076619823291138216),(1065,2398346975798534291481),(1066,1117019161626460249),(1068,10551947470165694996502),(1069,8191340768109532520602),(1070,103366643605651),(1071,26296202859679909463449626),(1073,1072112597870639041122626953241),(1074,3449209),(1075,36574175444400737622622240),(1076,127005875388566),(1077,837722313356206107),(1078,129758144315565),(1079,74355800919345115539062899),(1080,127005875372202),(1081,188568391901206),(1082,36574286124867380446691360),(1083,9150666050926558773278),(1086,8486484160886587252763),(1087,2892063),(1089,15237424986082553323551),(1090,1080990361252012113),(1091,131947905556510),(1092,1121520564580032626),(1093,594245071879327059109264850984),(1094,8681480432176133911903036615426074),(1095,129205234262170),(1096,846779546565165170),(1097,8855419025868775497821),(1098,86441553801713007995387935),(1099,708131022280062442320593084447),(1100,1117012564825276509),(1102,129204092354590),(1103,846779544618819698),(1104,136903963091101),(1106,16108011627),(1107,1288079525166710815),(1108,10551974509357860085791),(1109,532513),(1113,1288082823433150489),(1114,73752813929218680276041842),(1115,16375980203),(1117,132506923630800),(1120,33798563564536544944477934455751495146680673959970),(1121,132506923581642),(1123,2398346971950310744086),(1124,869297544836251801),(1125,74962256307208068395270259),(1126,102816283861146),(1127,15503966423),(1128,14362493014),(1129,3514721),(1130,2892097),(1133,284753715308100463677694885914),(1135,1196128),(1136,127008023118026),(1138,14698520730),(1139,136905037152437),(1140,3383607),(1141,36574286084320138514333728),(1143,129206173704365),(1144,2810167),(1145,16926990787607296603275286),(1146,1058466322378703002),(1147,3449175),(1148,299616249482075199291347124249),(1149,26599578080260235488083990),(1150,74356981650585119456821362),(1152,117659959255191),(1153,106114483224733),(1154,12953428128),(1155,1098993770350174322),(1156,1080966725443477616),(1158,1117010367546597430),(1159,299616249703454172813558284317),(1160,1121530462063755417),(1161,1116998272918749241),(1162,1035930730847666349),(1164,1121508469750571122),(1168,846779546565009522),(1169,1085496715766096032),(1172,129758144315579),(1173,132504104698040),(1175,1121511768487010418),(1176,3416411),(1179,9113529304619264761879),(1180,11806974655895244832800),(1182,15503655095),(1184,1108018014988058793),(1185,16108044318),(1187,8486484121853924925523),(1188,14698602610),(1189,8486340029205837258813),(1191,29319808829438021958082586),(1192,2398328957551801262102),(1193,981870487116439579),(1194,132506923524305),(1195,9150670557827942449320),(1197,1035930179346415643),(1198,12987016787981636984849),(1199,120410886217843),(1200,132505715417264),(1201,129206173802669),(1202,72846304004942242701181104),(1203,98967590600871),(1204,15705358366),(1205,135797337276502),(1206,102816753819802),(1207,571983612040409045366091284506),(1209,176473763995674),(1210,1058472919582457970),(1213,136904701657257),(1217,8892172917275649982630),(1218,6936818044912748806259),(1220,132506923581610),(1221,73752813929218680074698866),(1223,134156593750236),(1224,864791192133902366),(1225,1058472919582482546),(1227,132506923581627),(1229,8228090130621636223126),(1230,8634067121780332781722),(1231,1080992566047318130),(1232,8191345281055680061587),(1233,15839494325),(1234,11585073225236054728730),(1235,1117021913157574771),(1237,792356585627846976845457915936),(1238,132506722107441),(1239,842273197487636595),(1240,7852499005),(1241,1693481561116835896),(1243,12618117929806504124441),(1245,1108018014988288201),(1246,9076798002144061497494),(1248,132505581207753),(1249,131954281717937),(1250,9150670557827942711496),(1251,7084401006900703273116),(1253,13872496542762007986201),(1256,106115020226720),(1258,129207582990509),(1263,1058467972921270426),(1264,132504104575091),(1265,129207314809030),(1267,29319808829440772280672285),(1268,3579078226246335963158),(1270,10551929440923711389721),(1271,8338910223695779127410),(1272,122607828902041),(1273,27808651491856696322809878),(1275,170976205856790),(1276,2066283061724913590294),(1277,36573216069578322816008223),(1278,1121528813870252208),(1279,29319698144468883111936022),(1280,869298094524833945),(1281,1121528812595151024),(1282,1121530463204991160),(1283,132505111232617),(1285,8855419042361449373723),(1287,29319698112917294823981078),(1288,3579064711049474465818),(1290,596758433233301074223644999712),(1291,127008023134358),(1292,29319845736440270149648410),(1293,16712081601),(1294,120958427046002),(1295,1085495068377948360),(1297,3247018815222586794006),(1298,26599578080272879938953242),(1304,16711925874),(1306,122059347337287),(1307,1544764912113598486),(1309,118211795632242),(1310,129754922918058),(1311,10551929453568162258970),(1313,4503237210804313755287719671758870),(1314,9076635854963142369395),(1315,8523413677836462268531),(1316,1107989424464371878),(1318,1121530463808970968),(1319,254557299680069944554070136137445647056927),(1320,6937123884340047380452213776637977),(1321,846779546565058674),(1322,12765561280205473407007),(1323,11806461178467179749408),(1325,132503232209073),(1327,132506923581515),(1328,132506923270320),(1332,1121525511442636914),(1334,102816283967515),(1335,1058448729051603058),(1336,9187564043225642999922),(1337,106114684551229),(1338,1950094376806318112),(1339,27808651527870649867649046),(1340,8892398124748231852202),(1342,134155184070813),(1343,12618009843415447429145),(1345,103673506144330821719752736),(1346,15503966391),(1348,710650428004830577800832614425),(1349,132504104689824),(1350,16106971232),(1351,57126209480705971616743455),(1352,8633941017687734616121),(1353,132506923532469),(1354,26296534919090934823247901),(1355,132506654687401),(1356,15503917271),(1358,74355800923858063028699251),(1361,990912328974688403),(1364,1103481976277581939),(1366,16108044518),(1368,1085496717980950733),(1371,1819510327235371014),(1372,8117414171978700767347),(1373,1761394),(1374,106115422830746),(1376,120409074057373),(1378,6899902032168378056819),(1379,29319845686869884500394006),(1380,132506923507913),(1382,12765583798204147130397),(1383,16711999710),(1384,128658297061440),(1385,134156593627341),(1386,136903963025522),(1387,132506923581645),(1389,129207381868717),(1391,136904768413877),(1394,12550643826),(1395,3579060207452397232153),(1396,9076640358011872919699),(1398,129207381631133),(1399,120959232548978),(1400,968379483269816384),(1405,1932097572362125344),(1408,16175161570),(1409,842273747042017394),(1412,12654984380961251581974),(1413,9150404801458388541468),(1414,127558852821207),(1418,12987052816778924843040),(1419,7545972555181855351556413193879634),(1422,284752808613717738307371589657),(1426,1058466321841143872),(1429,1288077325875019807),(1431,846825948315760485068392259672),(1433,1058467972183072966),(1434,8671005664617938157773),(1439,129205166882930),(1442,238046415151126),(1443,12987052816778589241376),(1445,1892567),(1446,16175161549),(1447,950359589014364275),(1448,136353804386393),(1449,127008022683795),(1450,1117024664487215319),(1451,1121499123901980838),(1452,1121523315305160857),(1453,2015451),(1455,129754990026866),(1456,12618090910408166268950),(1457,131957100593242),(1458,1080992566382862450),(1459,34759975017706602023346198),(1460,34759975017706602023346201),(1464,1085489570618482889),(1465,1121531561642492085),(1466,136903963148469),(1468,1085488469898657973),(1469,1117012560395837527),(1471,1121523315305357481),(1472,9187564037178396377293),(1474,16711925943),(1478,57128644878783260614418486),(1479,102816485187731),(1480,129205167079578),(1481,131957100298294),(1482,106115020071065),(1483,4464548965583463874585),(1486,102816485294234),(1487,128658296979510),(1488,819754099772031030),(1489,102816552427635),(1490,129758144315569),(1491,1044962122311188657),(1492,1035911484024758359),(1493,135805188907062),(1494,6899902037666875465782),(1496,127008761372838),(1497,127005405561001),(1498,103366643761299),(1499,1121528813870252205),(1500,869296444452053046),(1501,1288079523354763293),(1503,12214255649),(1504,9003069580891253350514),(1509,8892384600202501554342),(1510,4990044759108075033841701747089430),(1513,1466519),(1518,127005942538390),(1519,127008761438374),(1520,121510732496924),(1522,981904030141407387),(1524,15237960912789815353375),(1525,1098998170074448028),(1527,136905372598441),(1528,11437499272096421175334),(1531,1080970025991839904),(1536,27808651527885493341773846),(1537,129207314825370),(1539,129207784546474),(1540,12617969311018801094687),(1541,1572897),(1544,132506923581613),(1545,3209985700644520198175),(1546,1053946229137211558),(1547,11812552850),(1548,102816149643419),(1549,15839232093),(1550,103366643810474),(1554,98967590600734),(1556,864790096045736000),(1558,102816283992218),(1559,8191340768108727459987),(1563,12416532649),(1564,12886179873),(1566,132506923434153),(1567,124807254859944),(1568,136904701427881),(1569,136355616964781),(1571,15772434605),(1572,837755298839748666),(1573,6715317457704702402614),(1574,132506923630768),(1578,1099010266178748588),(1582,129207784521915),(1586,16712081624),(1587,292764215704543257),(1588,1121528813870080173),(1591,132503232192542),(1593,128655142739998),(1597,128655344214185),(1598,106115422945456),(1602,247606446115877201146695401500),(1604,1121531562716274869),(1610,132506721845329),(1612,131957100331066),(1613,12953518253),(1614,869293696008650782),(1615,75264709168094750700929176),(1618,129208119345182),(1622,119311374590104),(1625,63169953157563434016129046),(1634,1121523862846480534),(1635,1116991675178483832),(1636,103371201321300480420937750),(1641,132506923581616),(1644,132505916514461),(1645,106394622747093496196890656),(1646,12416622685),(1647,124806650757288),(1650,1035927981665894568),(1652,981888085410529436),(1654,120410617757850),(1657,34155733468797935313698833),(1658,1121518917258748057),(1659,1099003118413635752),(1661,127005942538418),(1664,986391134543888539),(1667,11437499272096421175318),(1670,102816485359770),(1671,1053941280395296874),(1672,1004403333560213654),(1673,103366643785875),(1676,981886983817388059),(1677,10552519497145680920607),(1678,15772262570),(1680,12886147105),(1682,128658297012282),(1684,963870386016215063),(1687,98967590600800),(1690,846816881224440323224990384150),(1691,963872585039691799),(1693,1035926881885814886),(1699,11843201538727830872090),(1704,132506923212893),(1706,128658297241686),(1709,103916399558752),(1711,4888645089583699638254480300376096),(1713,1860004240370647062),(1714,1117023007769755754),(1715,12618469225971206258775),(1721,106114214789273),(1722,1121530463808970936),(1728,1053967119858139305),(1730,135252279746706),(1731,15705358482),(1734,120958292951208),(1735,8043600154838469697559),(1738,596758430023418982762189094944),(1740,132502963724445),(1741,299610809352780439751368302624),(1742,106114483200153),(1744,1085489020929548464),(1745,136901815607389),(1746,124807523049625),(1747,206716307021912),(1749,8043744286519219970071),(1750,136901748498525),(1751,127008761372843),(1753,8043618185727237677083),(1758,102814874558560),(1759,14966013982),(1760,999919527893639322),(1761,100615582834718),(1763,113643491624268673533354039),(1765,851283145185796126),(1766,74960116241692341310070841),(1767,1080962878159519856),(1768,539769061058762446553242501160),(1776,1116998272918429726),(1777,69823805015474982675021977),(1778,10551974491763392094230),(1779,9150666030035837517881),(1783,16108011666),(1786,36573585121568230725640221),(1788,75264709168090900665401496),(1789,75264709032968617924665496),(1791,981883686357368922),(1793,132506990543017),(1794,9150566947541339070491),(1797,1085494519024713895),(1801,12654876294568583880726),(1802,284753715345052498618726211606),(1806,1117024663345430617),(1808,129205234147421),(1809,27808651491859996669722653),(1811,981886983817895994),(1812,1058470170803470504),(1814,4464575984432851640345),(1815,131956831944768),(1817,1035927976699158551),(1821,75264229494199840073744536),(1823,129205167120538),(1824,29319808829438023770046493),(1826,132506923376816),(1830,12550856883),(1831,9150666051479267631272),(1832,117659757904023),(1834,1117010367815032890),(1835,128658296766492),(1836,128658297274458),(1838,106115490054317),(1840,131956831895610),(1842,16108011616),(1843,1080990366487117992),(1844,1053944579198648486),(1845,132506923622569),(1847,194065950040086),(1848,1288077324331507737),(1849,129207313866835),(1850,55917283778202527154577440),(1851,124807120396443),(1852,119857236893723),(1854,1058465771817492636),(1855,136354877866097),(1856,136355549855864),(1857,10588976090494949449784),(1858,614084150370228957743799328797),(1860,284755528844466903997535723542),(1861,864793943195000865),(1862,96723215973969593341706272),(1866,65289078511559944478818440),(1867,11806758473767282212896),(1868,708176664100139236426242064415),(1873,102816619405466),(1874,126451421028401),(1876,132503433461929),(1878,1117025214511497389),(1883,131954281152545),(1885,1049465169229775018),(1886,16711925975),(1889,15503646777),(1890,11806956639297712128032),(1891,1012665177679264893948108488729),(1892,9187564045425672847533),(1893,129207784693947),(1894,127248039242166956353658935),(1904,131954281111616),(1905,8228090131172130373779),(1906,127008761233591),(1909,8228072115124017766550),(1911,215419400557778545337688121373),(1912,284752505349182113926925770781),(1914,15827824379233628250182),(1915,12765664862997775466522),(1918,132502694854686),(1924,225331384312115152915699851293),(1926,86443951878440389670305818),(1928,3357676757270472687647),(1929,74962477695182193261224102),(1930,132506990543021),(1934,127008761372849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456242 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a4461850d1abd 0xf43a7816f0e4a 0x1d3c0a3825b0ec2 0x80c036803d1a6e) (w 0x4240c884850372 0x14341be8a1482df 0xc6433d82b88407 0x80c24b8ee5168a)) (q (w 0x265c72c420f8212 0x1d54408820f0e4a 0x42412d886703aa 0x1c944cb8e2e841f) (w 0xf4107819915a2 0x5bc0dc81090322 0x31cc5748748841f 0xdd446142178ba6))) (q (q (w 0x96c101821684af 0x1b43a781470ec2 0x64401e820f00d2 0x51e0b781b90212) (w 0x51c4038b690ead 0x51e24181090322 0x36c0e886690035 0x216405087c9119a)) (q (w 0x279c3078745147e 0x2cbc3b2806f0cf6 0x4408488150f62 0x114200dc485028e) (w 0xc641bc821d0ce2 0x80c24b8e59179a 0x174c0ea87a11022 0x186c43384850022)))) (q (q (q (w 0x5be242862d0212 0x23e405d80db0f31 0x94c334874b0f42 0x1dac01b41918022) (w 0x110c05d84a301fe 0x19d474488f9028a 0x19c3dc40ff8746 0x2d8207fc0ff0f42)) (q (w 0x1d2c3aa874d1612 0x3a2401b41b981fe 0x1f3c3b7879b0fa6 0x6e414680db0e9e) (w 0x424316816f0322 0x6c24281470022 0x18b4439841c8037 0x42400d87570f46))) (q (q (w 0x298200dc485028e 0x6a0a3c9e10d3a 0x294a00dc1670906 0x3b1c046416f8592) (w 0x17dc149805b055a 0x18a40d2822f03b6 0xeec1ce83a506c2 0xca41fa8255091a)) (q (w 0x17f447b86470d22 0x18142628a0f0c76 0xc5405d86070c12 0x1e5441a82210f92) (w 0x1b44f4803d0fbe 0x1d140b78765102a 0x20143b2806d13d2 0x25202dc815090a))))) (q (q (q (q (w 0xf40cc874f00da 0x17a20c8c485001e 0x126403680b904ae 0x20410c41b9994a) (w 0x24f463d828b0412 0x2e20edc03d0ba6 0x76a05cc76100da 0x219c242800f0372)) (q (w 0x76a0dcc25b0212 0x1b40fa83870bd2 0x3c0dc87551022 0x96c0848867090a) (w 0x1a6c327868c8373 0xe5c07a85550552 0x96c2868a15070e 0x349403680ae841f))) (q (q (w 0x3c05c820f12d2 0x2e612d8867090a 0x2e4408820f1cb1 0x219c242800f0372) (w 0x16c0c8825b0212 0x241a05cc01b0212 0x28640c8c5690736 0x2a623380a910ea)) (q (w 0x96c054816f0e69 0xf43e687f50ea6 0x26dc0c889ca8153 0x7b4431867b0db2) (w 0xaa4490419184b6 0x83c2338217172e 0x644018816f0e52 0x121405481910eaa)))) (q (q (q (w 0x2c0c0c58ad08153 0x2e405480e90332 0x42400d805b007a 0x24f463d828a80b7) (w 0x2a60f681e3007a 0x200a02dc48300b5 0x182418c88651366 0x1b405d885911f6)) (q (w 0x1fdc0dcc7570173 0x1f44411825b090a 0x23ea117c807007a 0x1b405d88591d06) (w 0x12143fb881b0eae 0x95411781da84ab 0x96c00d81090f76 0x201c01e87d11046))) (q (q (w 0x6443ab422f80b6 0x12143fb801b045e 0xf402d87d11046 0xf4690405b8906) (w 0x12645e6405b80b6 0x12e42a0883e8323 0x289447983190296 0x8be40a87650176)) (q (w 0x3a340a581b71cd1 0x2ec055864d11e6 0x14843b288490042 0x1f24037822f108a) (w 0x6c08488150f62 0x16c30d84850022 0x95e0688036845f 0x1dac3de84f30e9a)))))) (q (q (q (q (q (w 0x282c0cf425b8f32 0x44107825f8ec2 0x2042149c2db090a 0x219c00d8293041e) (w 0x4242428011045e 0x1302149c05b0c36 0x121429c8a1d002e 0xabc5cb40178212)) (q (w 0x23f400b872908ce 0x2ac04583191282 0x2bc3a5875912d2 0x174c21c825b04be) (w 0x44117886705b6 0x6c149861b0212 0x5e02d84850c5a 0xa3c2fe8003172d))) (q (q (w 0x89c134864b002a 0x19c405b83fd0452 0x2a242288a3f11d2 0x1ee45b181f5070e) (w 0x1dec40487550f42 0x44084862d002e 0x8bc02d861b090a 0xe6c1a340178526)) (q (w 0x121424680e30d22 0x17344ae8d64815f 0x123423082d30e06 0x27a430287450d22) (w 0x1d9440a84f710b2 0x1ec43ef87c900de 0x13720fac4850022 0xb3c356852b0962)))) (q (q (q (w 0x12341ce846503fe 0x23dc348832907ea 0x18142628a0f10ca 0x1d2c42c80bb0c12) (w 0x9743d287a10f32 0x1b7c3d4422f84a6 0x2ec05c8609098a 0x1e843cc874b10b2)) (q (w 0x21946d340b9845e 0x216405d86090122 0xa3e1be862484bb 0x32943ae8e2d0115) (w 0x8bc12d825d0eb2 0xa045c0110172 0x23c114848d001a 0x2dc2ff86350d22))) (q (q (w 0x2894573867b0ce2 0x174c0c8400384d2 0x34716880c801b 0x1d543dc80030632) (w 0x2e4045877b1012 0x44084862d045e 0xccc0b8400d890a 0x12346d389cb041a)) (q (w 0x1a44367808d011e 0x27fc33d86710bfe 0x7d2046c06f04d2 0x16c00d8109001a) (w 0x28744b3400d802e 0x14f45e584610a36 0xc641c3848d1282 0x1d145128a0f0d22))))) (q (q (q (q (w 0x212441f81c90c0a 0x149442c89e90176 0x1f2442287650a42 0x174c40a87b10fbe) (w 0x1692047c4850022 0x7244328387140e 0x216405d8609141e 0x1e643cd874b1726)) (q (w 0x336466f40b78f42 0x1ca45e6894115de 0xc643a7894312d2 0x96c046825d08ce) (w 0x4411780b70ba6 0x23f2046c461090a 0x12142e980ab15de 0x396400183191282))) (q (q (w 0x1d543e787b916c6 0x1184046877b1012 0x23c11780b7015e 0x6c08485d30c5a) (w 0x5c242805b0022 0x193449c4003801a 0x186c3d887650042 0x4410787ac801b)) (q (w 0xc200bc867090a 0x191c302820f1656 0x5c24280111272 0xc00d8109001a) (w 0x1cb2006c05b0c36 0x1e843a589e915ca 0x1214316801b0212 0x3c3200bc05b0006)))) (q (q (q (w 0xc2046ca8915ca 0x1104046808f833e 0xb6c0708567070e 0x44233846110ce) (w 0x121400880af090a 0xca40518308811b 0xe1c13487371512 0x11840708a8315ca)) (q (w 0x1d545b188090ef6 0x34c00b80af011a 0x4400d81090c5a 0x16c30d8003090a) (w 0x36c3e7400d801a 0x121406d87de811b 0x3a412b874e8147 0x36c129876f0fa6))) (q (q (w 0x28c00b8485051a 0x23400680030036 0xe2428003001a 0x201c3dd81b904a9) (w 0x1e8c12984850022 0xaa423d8796801b 0x2a544298a890e72 0x1f443ab88590176)) (q (w 0x207429082e9103e 0x1bc40387bb001a 0x121400887a304a6 0x5e3db8938801b) (w 0x1e8c24280110eae 0x2a2201dc4850076 0x201c39c86e906fa 0x36f4527408d8eae))))))) (q (q (q (q (q (q (w 0x207c3e88757011a 0xec40e852105d2 0x208c3d18253001a 0x4400d81090006) (w 0x59c241848500b6 0x284751870e8007 0x19ec30780eb10b2 0x1c9c0ea8b610c36)) (q (w 0x27a438284850e2a 0x6e001800d8212 0x135429588bb0e45 0x12341ce8465059e) (w 0x1a44194838707ea 0x23ec507886511ee 0x216405d86090c0a 0x89c2b484c88077))) (q (q (w 0x233415281d108fe 0x1c3433480910142 0xec38782c902de 0x1c54393871b0036) (w 0x27a43828711090a 0x6e00181090e2e 0x11845768a451b19 0x2ec7208a190e0a)) (q (w 0xe8c08485d30e1e 0x16e24280030e2a 0x8f402d81eb1b09 0x1c1c03485d3048a) (w 0x16e242862d0006 0x16c43382030e45 0xc38887270212 0x119c157834880b7)))) (q (q (q (w 0x7bc385408d8ba6 0x1a42e98245047a 0x24624280030c5a 0x3d434d82a914e9) (w 0x28541c383970922 0x24443387230a1a 0x1c44393810900b6 0x1c6408a801b0006)) (q (w 0xc38b87070e22 0x23dc28183f48037 0x182402dc8650bca 0x6e241801a8123) (w 0xec14282b10c0d 0x1c1c31688950176 0x1c5408484830e2e 0x1c6401e870d0e4e))) (q (q (w 0x121400d80db0e1e 0x1c1a00dc1170006 0x1c5c08a8719001a 0x2f72006c0030906) (w 0x1c7c16f81830516 0x18b429085250e46 0x121421c800d00d2 0x6c24b87110e42)) (q (w 0x5bc0ed400d8006 0x2b94387403b8036 0xec386866904ba 0x1c9c08489e90e0a) (w 0x1c4408a8719001a 0x1c7c38384830e2e 0xc00d87210a4a 0x18b405488688077))))) (q (q (q (q (w 0x149438f803b00d2 0xc00d8721090a 0x914064400d801a 0x127c4f38bcd0e0a) (w 0x2d6c5ef87170e32 0x1494391871f0392 0x1c5408485d30a42 0x125c38687210e4e)) (q (w 0xc31687070036 0xee006803d090a 0x1c3c178824504b9 0xec39380db05a6) (w 0x18b429087230392 0x42438c89e70e0a 0x1c5c24287150e0e 0x6c39085d316b6))) (q (q (w 0xc006803d0e1a 0xaa407c4003822e 0x1eec24c836f0176 0x1a6c24688071036) (w 0x327c2ae8245168a 0x174c2b98ad508c2 0x360018109090a 0x35d400dc5750f2d)) (q (w 0x394467d403b976e 0x12142e983988147 0x2be2308ad48153 0x174c2b982c71bf1) (w 0x2de1408003090a 0x2a4c524815b09e1 0x2b7c64f8df9068a 0x174c4278b730afe)))) (q (q (q (w 0x21ba05cc003090a 0x174c4b38009010a 0x28c10440c9890a 0x32413280b88147) (w 0x3a2472c40b98006 0x1e4416a84df1cae 0x2b7c64f8df9195a 0x12142e9857f0742)) (q (w 0x2e400182650212 0x1214007806d0192 0x174c1378a448173 0x201c70987ba8193) (w 0x1b408480b91992 0xc0648485001e 0x396470a8d248173 0x42449e8725188e))) (q (q (w 0x2e4242800f00da 0x2edc29788108193 0x2d84664849112a2 0x2d1433d869b06fa) (w 0x91424280030212 0x3c03680f58332 0x4647304115890a 0x204208cc7251a4a)) (q (w 0x203460881678a46 0x46470a816f9cb2 0x42406481150e4a 0x1214007806d0006) (w 0x340cc40b98172 0x174c05488fd095e 0x326242800302a2 0x45669285011cc1)))))) (q (q (q (q (q (w 0xc08480af0919 0x206c2808a8c815f 0x21fc05741198ac6 0x59a057c06d10b2) (w 0x2bc72c880d0a02 0x2a447e81150232 0x32400181510ba6 0x2e4242800f00da)) (q (w 0x9344fb8d06815f 0x2da43e787a10f72 0x6dc50140b980da 0x86432683db05ca) (w 0x29c46ba8021195a 0x1eec3d98c99049a 0x15dc2e984850f32 0x1582010c003083e))) (q (q (w 0xfd41cd858d025e 0x8442c860911ee 0x1214007806d0212 0x8600185770ba6) (w 0x35d410c839b1445 0x174c0108b630193 0x2e420f857700da 0x424242800f015e)) (q (w 0x2543e840218006 0xd941268226812b 0x8642b085b903a2 0x179447b83f50736) (w 0xc2bb81090ba6 0x4643048e708233 0x2e40368021012a 0x424242800f015e)))) (q (q (q (w 0x25620f8c988043 0x1ec290800d0fb1 0x182447b83f5074a 0x2d8c5c988590176) (w 0x121400780030212 0x10ac1a985b2801b 0x3424c89931316 0x23f4257803b012a)) (q (w 0xc0a882810ba6 0x23f40368303090a 0x54401082810ba6 0x121400780af0172) (w 0x28a006c0030212 0xc242802184ca 0x2404288268147 0x1214051854f015f))) (q (q (w 0x103404240a38006 0x3d607a893c8173 0x132c24b88ef1d91 0x3d208cc37906ea) (w 0x28e05181ab00da 0x1b2c0c58ee311a1 0x158a07ac4851aaa 0x38fc72b8e591d12)) (q (w 0x8f404280450582 0x4242e9826503be 0x213a022c003090a 0x2ba042cb5702aa) (w 0x3d4022808504de 0x3d40368003090a 0x5ba022c0a30006 0x1140d5872516d2))))) (q (q (q (q (w 0x11600681090146 0x191c69a8a511271 0x2cac304860511ee 0xc084813d06ca) (w 0x1146948011001a 0x794028406d890a 0x4b41df843707ca 0xc2428b9d0216)) (q (w 0x137c5b08b62810b 0xc64304884b11ee 0x21405088fb13da 0x42403684970856) (w 0x21c69480110006 0x1b6242800d008a 0x3102042c2c9105d 0x62c4c280850706))) (q (q (w 0x25ec5b48dfe810b 0x4240368085092e 0x114008800d0006 0x2da472c406d890a) (w 0x4400681091d96 0x1b43928485008a 0x116022800d1746 0x2a443480b911f9)) (q (w 0x54424285d303da 0x38ec2db406d8006 0x284085896d07b6 0xfd433d860f13da) (w 0x174c2bb892f0736 0x34a400880030212 0x2dc47e4087890a 0x174c03680870147)))) (q (q (q (w 0xc0228151001a 0x29bc47e406d890a 0x174c4f780a90936 0x21e242800302a2) (w 0x126c5c88be50279 0x12140f3892f1112 0x12142e980870146 0xc0228151001a)) (q (w 0x1d32006c48300da 0x19ec31a8dad1a0e 0x18b41268a7f0cea 0xe8c3ab80210e96) (w 0x21b44a140218ea6 0x17c41c0837d176e 0x116001854f184a 0x341c1138c850451))) (q (q (w 0x193c31a82e105ca 0x93453f8e890cf6 0x84022874b0c5a 0x1d3c6df87570746) (w 0x12143a987590e8e 0x8600680030212 0x148c3b08c1100a9 0x84392875d12d2)) (q (w 0x21c2010c00d0006 0x1a6c32782e5036e 0x118464f848d048a 0x174c2b98ad5116e) (w 0x1160018109090a 0x15dc2428ad30601 0x85464f406d96ea 0x12142e9806d00ae)))))))) (q (q (q (q (q (q (q (w 0x1d5a036c0030aee 0x1540014045808a 0xa0401d40878062 0xc40438143008a) (w 0xc010848302a2 0xbea022c00d0e9e 0x140404340a38386 0x8402289690062)) (q (w 0x37ea006cd21001a 0x16f43b682d304ea 0x36c00185d31c2a 0x4245b0867b0c1e) (w 0x86242803d0022 0x18b401082eb0ead 0xc50d8485007a 0x10dc249842a8043))) (q (q (w 0x16dc2b4857d0a8e 0x845bf827b09ce 0xe8c5b086730d7a 0x4400181090ba6) (w 0x86242803d0c5a 0xc24285d30b01 0x1f144ae86ec808b 0x19c43488e150f76)) (q (w 0x121401e801116c2 0x250c7108674810f 0x8416880870eae 0xf431680110212) (w 0x121406d80031436 0x7140e08dfe8043 0x1d543d087b905f2 0xc06d80450042)))) (q (q (q (w 0x3401e84850c5a 0x148404181308043 0x23f40c980350176 0x114018898b1932) (w 0x286c2b980db083e 0x544242803d0ba6 0xdf45db40878006 0x3205bc003015f)) (q (w 0x2d8a05cc021010e 0x3d62ef841f09be 0x2dc0aac41f16c5 0x54405c80f511fa) (w 0xc24285d30042 0x1140064021801a 0x862418020816f 0x1e8205cca1b0005))) (q (q (w 0x71410f8e1505f2 0x4247658e611cce 0x18b439280110006 0x2e45568485007a) (w 0x59e0e082fa81eb 0xf405c8aad01ea 0x120c010800d016e 0xc50d800c816f)) (q (w 0x61c0e08ce48173 0x2e407ac03d155a 0x174c0a8804511fa 0x840068003090a) (w 0x3608b8483016e 0xa010c03d02cd 0x368c33a404595be 0x174c64480450c5a))))) (q (q (q (q (w 0x1c5c24287150006 0x1c12022c109001a 0x9423084671142 0x11426f87230a42) (w 0x1c5425787090006 0x4240068717090a 0xd9c1c38bee808b 0xc084854f0c5a)) (q (w 0x3438384850e2a 0x1c7408c8bb6816f 0xc2e984df016e 0x385438740b7801a) (w 0x1c742a7862d010a 0x1184233870515da 0x1c8c2908721004a 0x1c5c1d18045016e))) (q (q (w 0x1c6438480030212 0x121438a85530e22 0x116257800d0e0e 0x12140348cc50c59) (w 0x120c02240b78006 0x1c8456b855a808b 0x1c7c39280030a4a 0x1c8a05cc00d008a)) (q (w 0x11438f80b90a46 0x8b42b04045801a 0x13442ba879307b6 0x2edc14083790f2e) (w 0x342e9871d0076 0x32201dc00309be 0x1c1c01d8577016e 0x121438a81090ba6)))) (q (q (q (w 0x1140a8800d0aa6 0x173a01dc00309be 0x1c8c0228003083e 0x1c8a01dc00d0076) (w 0x1494390852300da 0x3401d871f008a 0x1c8c280872080db 0x1b438e85230a4a)) (q (w 0x1c7c001804502a2 0xee241800d0076 0x1c5470a80db0e1d 0x1142418716808b) (w 0x121438381170c5a 0xec01e800d0212 0x114043803a808b 0x16ea022c00d0e2e))) (q (q (w 0x34022871f0a46 0xe24180030076 0xa006c0911655 0x21ac403403b99ea) (w 0x341c16e8022808b 0x1b632385c48047 0x1712043c5131345 0x14b44cd40918c96)) (q (w 0x2de0018485001e 0x174c54e826d0ed9 0xe0408740b98006 0x2e628080b90316) (w 0x39543e48e751539 0x29b2064c4850ba6 0x3240c582611c9a 0x6644f880b904b2)))))) (q (q (q (q (q (w 0x2f7a05cc00302b6 0x56c05c80c9892e 0x1e6403b81d48173 0x39543e487b3046a) (w 0x42624280110f72 0x1e843b38d510049 0x32087c41709ee 0x23dc69a400d80ee)) (q (w 0x1dc595800d0c12 0x11845c68ab8801b 0x343d08767004a 0x4240c58059082e) (w 0x4424184af09ee 0x29da006c4850172 0x343405080c11132 0x6140968cc703ca))) (q (q (w 0x105c03b83a300b2 0x44241890d16f6 0x312c50c4119890a 0x79468680a10182) (w 0x42416f81190ed2 0x1e841d1800d092e 0x121405c80110906 0x120c08482df175a)) (q (w 0x59e05c800d092e 0x5be47b805b02e9 0x284230899d1739 0x182434a80eb091a) (w 0x5bc69a41758586 0x1824595418391ee 0x4640b380770306 0x125c242801105be)))) (q (q (q (w 0x120c05c8109001a 0x387420b86ee8213 0x135c1d18a230233 0x44006810916c6) (w 0x3624184850172 0x27c413683810401 0x2e6001893d0a02 0x21b2084c15b0192)) (q (w 0x3c4c66f83810be2 0xc49e89f104da 0x393a0b3c5d302b6 0x4240b38497148e) (w 0xeec53b4109851a 0x1dc1d180bb106a 0x24345bd8417082a 0x43c3d8419187ce))) (q (q (w 0x205404887ce821f 0xf9c03b8e150306 0x64e0e385be8123 0x1cb42308cd91742) (w 0x43c1d18e41004a 0x64404887a10ece 0x120c25784f70a4e 0x34084848507ce)) (q (w 0x18dc30441998a52 0x6ae0ec83a3112a 0xf9c4868b7b00ee 0x174c4dd41b9890a) (w 0x390429c872c83ab 0x8c20edc7a10746 0x1f3c325824f0a72 0x1dc70a8183102a))))) (q (q (q (q (w 0x12141f3828d03b6 0x70c6cc872c83b7 0x1e845d083a31c82 0x2f7a0efc48507ce) (w 0x93c0e18bcd093e 0x385440a87cf1bfe 0x7540ed81df00ee 0x66424b82df0372)) (q (w 0x12141f384830ba6 0xd3a0ccc00d0212 0x6e40ec83a30926 0x12141f3890d16f6) (w 0x77e67986ea83b7 0x6842e384ff1765 0x8742a383190ad2 0x124c2e988f70d7e))) (q (q (w 0x36cc0ef87ac8343 0x12a440841df851a 0x1dc70a88150f9e 0x120c27b81db03be) (w 0x34084848507ce 0x38545b141df8332 0x6640ef811909ae 0x121400683e70212)) (q (w 0x2e40b3400d8906 0x385205cc15b0192 0x13dc00b87bb03b6 0x1fdc3d18077100e) (w 0x118453b40c9890a 0x356c29c8b7912a6 0x1dc40383a3100e 0x42624287f70f46)))) (q (q (q (w 0x4246978a8f0b4d 0x4263d184850fee 0x4243dd81b91c29 0x148440f82df03aa) (w 0x1dc0648497103a 0x1f4405c87a31226 0x343fb8823100e 0x24f2006c483090a)) (q (w 0x32600180b984e2 0x27e04f837d13f9 0x10c435c87970a1d 0x18ba04fc003013e) (w 0x124c2e9814b097e 0x61c4ea81b48213 0x59c0848c4682cf 0xe8c03b803b0eda))) (q (q (w 0x4424187b90f32 0xc2078b59090a 0x59e1c089628213 0x21609e8985010a) (w 0x120c20781090316 0x19443638b168213 0xe3435e83bb034a 0x119423183670ce6)) (q (w 0xe8c01280771812 0x1ef43b587990f8a 0x26120c3c7b30f72 0x1d9c09e8025171a) (w 0x121400887a106ca 0x11b20ccc18b09ee 0x3744171868b056a 0x92c1b0852f034a))))))) (q (q (q (q (q (q (w 0xe7c1948811048e 0x34d449c848d0922 0x1294604821d16c2 0x1af447b86470d22) (w 0x2cac30386090c0a 0x4240c3819900ee 0x442cd8483095e 0x27c27b84850192)) (q (w 0x4261c08188813f 0x23dc604840f0109 0xe8c0c58b2b0c12 0x27c40387bb0f46) (w 0x3406480110906 0x16bc5d04085890a 0xc5ac80c90076 0x18242498636813f))) (q (q (w 0x1dc1d18895069e 0x1834595418783b2 0x3241b2809e8313 0x66633788a0813f) (w 0x91c12588c105c5 0x18fc3608d070046 0x20240c4864d0c66 0x7640c387cf0ef6)) (q (w 0x120c257809f00ee 0x121406480110b36 0x8e006808509ee 0x2161b28c651725) (w 0x27e01d8ba31a1d 0x284484889314ed 0x11c0208e948313 0x344c616801f058a)))) (q (q (q (w 0x62408586af1b9e 0x319464c809f0a42 0x125c4bd842b0906 0xe8c011808500ee) (w 0xc00680c90022 0x103c511401f890a 0x21403b83a3003e 0x3406480110046)) (q (w 0x23dc10e401f890a 0x132c20781750632 0x31a426f8c650876 0x120c00f87b916c6) (w 0x1dc24b897b0ba6 0x3240088023010a 0x6b200fc485001a 0x25946448a250142))) (q (q (w 0x103c2188d2f0632 0x137c6328c690996 0x1eec40e8521103e 0x442e98085003e) (w 0x25ec21584850192 0x340018023092e 0x135c0d58b62803f 0x125c24280111726)) (q (w 0x76451b821c810b 0x103c1b2831900ee 0x101c63284cb0296 0x125c00f808509be) (w 0x3406480110046 0x3624184850ba6 0x1d840c98a931849 0x1ca4576838f10ce))))) (q (q (q (q (w 0x13dc012846108ce 0x36fc3a78747095e 0x1d5c2428753082e 0x370c10b401f801a) (w 0x1a52011c74d0006 0xc6458a84cb1d9a 0x27e2e9890f08ce 0x169c6128b8f0275)) (q (w 0x1d2c04f87291b96 0x12143a9874d0046 0x125c4a182df1b7e 0x27e29c8c6e8047) (w 0x13542d286a717e1 0x132c6f0874b0217 0x2f7c24f814b18e6 0x8c7208729013e))) (q (q (w 0x7c24b894303aa 0x1d3c2e98765082e 0x1d4c6df83a30eae 0x14d200fc485001a) (w 0x424612402384e2 0x1d340118b59027a 0x347435c40238006 0x8e001889d0046)) (q (w 0x2d6401d85af1849 0xee006801f0006 0xaa40d0863d0521 0x6046128c1b0a0a) (w 0x2b6c68e80870a26 0x1ae4012835308c2 0x1d2c0ec803b081e 0xc27b80230192)))) (q (q (q (w 0x1d5c3a38483095e 0x343a98dbf0746 0x2e02011c01f090a 0x10c435c8a1f0f2e) (w 0x250c2158c6509be 0x3400f8023092e 0x42006cc0b0006 0x5b200fc485016e)) (q (w 0xe04461402380ee 0x291201dc00d0e4a 0x21e00185d304da 0x3b2c04383811c51) (w 0x387204fc00313e2 0x1d8205bc4171cfe 0x1d3c3b28de110ce 0x4262fc86068193))) (q (q (w 0x2ec341889500ee 0x311c00f83a3013e 0x87c00687250076 0x385200fc00d0076) (w 0x7c730409f80ee 0x120c189800d0076 0x1c94765800d0076 0x3634775401f801a)) (q (w 0x385450c806908c2 0x2ec69d80030077 0x105c1d0883e827b 0x1f0469d813d081e) (w 0x3c3ae880d128e 0x105c01d413d890a 0x2ec1d18d0f0006 0x14e4720873e8077)))))) (q (q (q (q (q (w 0x2b7c05f84e9081e 0x343c1d1803b108a 0x14944b48d251cb2 0x3c00f800d027a) (w 0xee2418087090a 0x310c05f86530d71 0x34001803b0386 0xee00f800d0ac6)) (q (w 0x70c2d381a901b1 0x266c03e8d86810f 0x3401d80870006 0x71c1d4403b803e) (w 0x38cc03b872a810f 0x2fc3a140d992d2 0x245209ec40f082e 0x4f42b1416d8386))) (q (q (w 0xec008800d003e 0x3641d18a23090a 0x442418e5912d2 0x7c242800d0076) (w 0x302c006801f155a 0x7e2928294801b 0xee006803d028d 0x188c09ecc4914ed)) (q (w 0x441d1803b00ee 0x3464242800d007a 0x36ac31187b88077 0x120c68c803b0f42) (w 0xf1c0e481930446 0x3401e8003090a 0x19fc34884e28077 0x441d18467159a)))) (q (q (q (w 0x3401e87a3090a 0x36946f18ba0828f 0x1cb45ca8d9d023a 0xf40018799028e) (w 0x346409e4147801a 0x36946f1876c827b 0x4f45ca8d9d023a 0xc0a38077030e)) (q (w 0x3401e80110746 0xeb4006413d890a 0x103c67a81da828f 0x7043488dff07de) (w 0x16f43118605038a 0x36ac40380031a32 0xf43d087b9090a 0x378c6ff4175801a))) (q (q (w 0x2e546ce811d1b4a 0x51c09e881102ea 0xec27b800d0006 0x24005403b8906) (w 0x14cc07b8d9d0017 0x4f600180f31ae6 0xa01dc00d0076 0x61e006817580c6)) (q (w 0x7240c389e10f7d 0xec24b82df001a 0xf40428c98830f 0x51c0c3803b001a) (w 0xee006813d0906 0x21600681c9051d 0x6744ab827d1cb9 0xf467287bf0dea))))) (q (q (q (q (w 0x21a0a3c0030392 0x2140ba814706fa 0x2ab2042c00d0076 0xa5c0c083810a16) (w 0x28fc0ec86070c76 0x4468c8e610d06 0xec392800d007a 0x399a0a3c485010a)) (q (w 0x2e546ce811d1ae6 0xc01d800d028e 0x1efa01dc483010a 0xea042cce5033a) (w 0x1214006813d01b6 0x105c67a87648077 0x1ca41d18e41081e 0x443ab87550e9a))) (q (q (w 0x2e5401d8485007a 0x32720a3c003001a 0x1a143b2822516b2 0x3904566840f082e) (w 0x1d3439483a31cf2 0x1d5c3aa874b053e 0x1214006803d0022 0x51e0a380030076)) (q (w 0x1d3439487dd0ec9 0x4450d87570eaa 0xec242800d007a 0xa7c0a3803b043e) (w 0x120c001803b001a 0x121406d800d027a 0x78c11d400d801a 0xc2e9815b04c6)))) (q (q (q (w 0x103c11c403b801a 0x13cc39787c913ce 0xc3dd87b90f32 0x4f6242800f001a) (w 0x1cb4233838b01e1 0x121400787a50ece 0x105c12e40f19a32 0x51e03b8b0b0e8a)) (q (w 0x2b1c093883506d9 0x279c025824f05c6 0x51c54a82af08ce 0x181c30286010c8e) (w 0x340788077147e 0x3c668c8485001e 0xc13b85771ae9 0x93c54a4147801a))) (q (q (w 0x61e3d08737102a 0x1e8c4898a950e71 0x1214007818701e2 0xb8c15482e681e3) (w 0x18147348647036e 0x145028a3f097e 0x15dc20f814706ca 0x4f407882770472)) (q (w 0x3c00181430076 0x3468c80e9090a 0x1f242988b14830f 0x2e43dd8485001e) (w 0xc3dc8e270e5e 0x70c2f8853c8313 0x24f413688fd06fa 0x3400184850ba6))))))))) (q (q (q (q (q (q (q (q (w 0x6867618866833b 0x3c3a08745082e 0x69600680e9090a 0xe240d4c8350ccd) (w 0x105470e802709fa 0x27cc56384170822 0x25bc03489e905fe 0x3c0d282af08ce)) (q (w 0x62468c80e9090a 0x6960068187033a 0x25bc32380691ac5 0x6ae39c82af1d8a) (w 0x204440a8b7b0341 0x6ac242800f034a 0x34640c38189033a 0xc05c800d01d2))) (q (q (w 0x1e6427987c88173 0x12140d0c0f10313 0x69605c800d01d2 0x25403b8cb3176d) (w 0x343dd87991c4e 0x25668c8485001e 0x222a0d5c4d90e81 0x104420a83630a5e)) (q (w 0x119c4f380d5158e 0x2a4451f86070c02 0xabc123824b05c6 0x181432381ab152a) (w 0x2e4c0aa84d7147e 0x63c20f8095015e 0x2e40d2815111fa 0x121400785d3030e)))) (q (q (q (w 0x25668c800d01d2 0x78c04086430ac1 0x3400185d30576 0x1db40348d108103) (w 0x1cbc72a811513d2 0x121400187bb0f72 0x3560b280028173 0x174c06a8c4311f9)) (q (w 0x1d0206ac00d090a 0x6a208ac73d0a46 0xd6c1ce8417004e 0x27a44f982ff065e) (w 0x5562338ac714ee 0x23430684171d31 0x174c0aa8069111a 0xc4c1578485001e))) (q (q (w 0x399468c8115114a 0xc0a046c0b901aa 0x54447e8485001a 0x174c040808d04e2) (w 0x2362428003001a 0x13c424d87970b61 0x10c435c85b7000a 0x9dc11c85770866)) (q (w 0xc09f813d01e2 0x3a404a808d0ba6 0x2340d040b9801a 0x121400680e9012a) (w 0x39840518d2481e3 0x395c15782fc8147 0x339417d818101b2 0x4f44e381a6827b))))) (q (q (q (q (w 0x3c40a888fd0146 0x174c04a808d0172 0x340748485001e 0x7bc03e8868811b) (w 0x3424288fd0272 0x2562e980030076 0xc04a826d1279 0xc03e8dee812b)) (q (w 0x8f40f78dee8147 0x28e051800d0ba6 0x37bc0248ea5046d 0x1260518245001a) (w 0x12450580bb061d 0x25404080d51cc2 0x25404080d51c5e 0x28e13883028093))) (q (q (w 0x174c0a888fd0006 0x12400680a9090a 0x39bc58a4049812a 0x1dc0068a1d08c2) (w 0x38c5f48690812b 0x3c04a87c88153 0x71c73440b9890a 0xf7c3b681570326)) (q (w 0x3954254825f0172 0x1eec3cc87b30f92 0x2340248485001e 0x382c26840b9801a) (w 0x157418f839709c2 0x174c50e86430a72 0x2f044cf40e3801a 0x3450e82d50c86)))) (q (q (q (w 0x3c625d889481d3 0x2502071c0e301d1 0x23f2074c5d30706 0x12142e980e907be) (w 0x55c5ef4139801a 0x12646238ba1027b 0x23f20aac00d1726 0x174c24c8c47027a)) (q (w 0x1f6209ec00d090a 0x67c29088450952 0x4e40aa813d0232 0x2ec0068485001e) (w 0x4f43ba416581c6 0x38c0b28139103e 0x2e604680490172 0x12a440880950271))) (q (q (w 0x1f3c40387a1102a 0x1214007808d0172 0x110458a40958092 0x2d1433d869b1812) (w 0x8d472a807701f6 0x1eec3cc87bd0f92 0x2e6242800f001a 0x126c27f850d039d)) (q (w 0xb54321855d16be 0x3409f8143143a 0x262c2bc879681c7 0x71c1478d81010e) (w 0x342428c4311fa 0x12a441f40878ba6 0x67c3418e2f0a46 0x2340718087016e)))))) (q (q (q (q (q (w 0x254242800f001a 0x38e02480b90176 0x148c302806d103d 0x206c4118563112a) (w 0x2e407187d10f46 0x2540248485001e 0xca41e6806480db 0xfdc6048491162a)) (q (w 0x2dec5a2867b0d36 0x201c3d08dab102a 0x1214007806d1012 0x196024808d01a2) (w 0x174c0a380af11f9 0x1b60068151090a 0x281425f89c31cd1 0x15dc13b841f000a))) (q (q (w 0x3403681430472 0x1ae42d640058006 0xc56a851d0cde 0x121400288fd001a) (w 0x23403281510ba6 0x10cc0cc4005801a 0x25600680030472 0x126c78a801b1315)) (q (w 0x70c67282fb0dea 0x126c45a401b801a 0x1214181857314d2 0x1404a88fd001a) (w 0x234024806502a2 0x302c00684850ba6 0xabc23384b4800b 0x14fa024c7570e9e)))) (q (q (q (w 0x13841cb848d092a 0x1ca450e853908c2 0xec6f080c90092 0x1d9420b874f001a) (w 0x370c4b7403b8eae 0x1ca473c82af0092 0x1963aa874f0006 0x34652819d1285)) (q (w 0x23409c80c8811b 0x1d343aa803b00ca 0x12140078765082e 0x35201dc0050eae) (w 0x19600680310102 0x190c16a805712d1 0x1940248729010e 0x1d54006803b0062))) (q (q (w 0x14242800f0e9a 0x1b4018403b9816 0x196006803b000a 0x10cc2db8efd09e1) (w 0x50c11c857704ee 0x5442cd80030ba6 0x12140514081801a 0x5440018081184a)) (q (w 0x6c018408d801a 0x1940408c25011a 0x3401d8151000a 0x2bbc3218bc0800b) (w 0x5d400dc00d16ca 0x72c3df403b800a 0xc1e381c901d2 0x2d8a032c03b000a))))) (q (q (q (q (w 0x5540d5811913ce 0xf4242800f0103 0xec032813d05d2 0x35cc47e4065800a) (w 0x194046cd9d023a 0x3424285d30076 0x4ba01dc0050006 0x2fac1e0806583d2)) (q (w 0x174c57782cd0c86 0x140018b95001a 0xec01e8086812b 0x1a0a043c095000a) (w 0x121405b811513ce 0x21c01d800f0626 0x39942428005007a 0x25404680870076))) (q (q (w 0xc00684850ba6 0x72c612403b800a 0xc14f80e902ea 0x21c1478968810f) (w 0x3401d80310392 0x326c47e403b800a 0x3424285d30036 0x9f4006815100da)) (q (w 0x6e00180050076 0x1b601d8a1b0009 0x8e42ef843309e1 0x6c03680f511fa) (w 0xec0a884850ba6 0x160018005001a 0x6e32182d500ad 0x1f1c109807d0259)))) (q (q (q (w 0x12140ad89ef03da 0x33da001c00d0006 0xb0c32184990796 0xee006848507f6) (w 0x20bc0c282c719d1 0x15e00280e90076 0xee002813f0075 0x42036c1210d75)) (q (w 0xc27a84850102 0x13d44a1800d000a 0x3402b803b000a 0xee002800d15ca) (w 0xe42b9835f0465 0x115201cc00d02a2 0x14242800d028e 0xee002803b0072))) (q (q (w 0x2e442b0804d0195 0xfec0f3849b032a 0x126a03ec00d0ba6 0x12144f7889102ce) (w 0x32a040c185001a 0x33940cd81a31a26 0x174c47e81850102 0x1f603e800d090a)) (q (w 0x24a402685c10ac1 0x33a409b8b3f0d9a 0x174c24d818b0702 0x380a026c07d001a) (w 0x1e242af87970b82 0x174c09b81f1113e 0x3b2c0298aad001a 0x342e9807d009a))))))) (q (q (q (q (q (q (w 0x2cfa01dc03b000a 0x2b92029c49b1cee 0xee002803b001a 0x148440f814700ad) (w 0x141fd8499103a 0x244a02bc03b001a 0x1f440c28e970072 0xe601d80050006)) (q (w 0x207c17281bf0ded 0x20bc0a880e91226 0x181432380570072 0x1fdc39c8c390dd2) (w 0x1d5c40387d1090a 0x1400680030f46 0x340028ae50076 0xe676585628007))) (q (q (w 0xec0018005009a 0x1340298038809b 0xec002800d0006 0xe2418005075a) (w 0x1d8a002cda71069 0xc542400d8006 0x1dc55d800e8073 0x2b243d381628077)) (q (w 0x3a026ca990206 0x359c1c2405380ba 0x18241a6838711ee 0x2ec4538f111422) (w 0x175202bc0030746 0x39540b7405d8006 0x1e642e280770c96 0x1f600787b30f92)))) (q (q (q (w 0x2e842308aed0e59 0x243408780251c82 0xd3c09381d90f46 0x39ac30c869f0292) (w 0xe8c27b8529095e 0x134007807d009a 0xffc387407d8072 0x2f34277806b072a)) (q (w 0x2a641918f1d081e 0x2063cc87c90b26 0xe1c26a89ad05c9 0x16c1b381450c96) (w 0x1dc3e487bb1caa 0x20400783a3001e 0xe43d98799046a 0x1c9a040c07d092e))) (q (q (w 0x208c50783ff00d6 0x2bec1ec4087881e 0x103c1ff87190e22 0xe1c1ca808702ee) (w 0x3c741b284ef03b2 0x14da043c4971532 0x211444b81d900ee 0x2ec41187df0f62)) (q (w 0x93c2ab408d8746 0x256486841703b2 0x25404f80570f45 0x105c04f40958176) (w 0x2543cd87d10147 0x2ec043800f011a 0x1f601c807d0102 0x1bca040c0030999))))) (q (q (q (q (w 0x1f42664087838e 0x2dec007407d8006 0x1e843dc804d0122 0x42a026c07d0072) (w 0x2ec4586840f0296 0xcc4133408d9532 0x201c5bd8dc7168e 0xab440a824f0ef6)) (q (w 0x191c3678a5705ca 0x1a6431988e911a6 0x13424b808d001e 0x20541278529095e) (w 0xe43d081d90f9e 0xc266807d0f72 0x2a6472a404d9816 0x2a64007407d881e))) (q (q (w 0x219c048c40f082e 0x18640dd8612812b 0xaac27b86ff046e 0x379c19a83a7055a) (w 0x1e3c4168a0b1092 0x13425787ad0f8a 0x219c3dd40af8072 0x2e603e87c9046a)) (q (w 0x7641e783070d85 0x32c12582368197 0x6fc0fd82ad0556 0x642065c0bb095e) (w 0xe8c04f834f0726 0x1ec40ec8823001e 0x1ec4065870281ab 0x2e429088350f2a)))) (q (q (q (w 0x15a065c039015e 0xd9454c800f121a 0x38e05c824f1226 0x12a4029c05310cd) (w 0x8da074c6eb0dee 0x2ec07180e9037e 0xe405780cb0172 0x12a41278052815f)) (q (w 0x205440888070f42 0x302c01c804d015e 0x2a642078a1080a7 0xffc1c38b32815f) (w 0x3c54c8323015e 0x1c4429087d90146 0x1f441bd879b02ee 0xc3d985650f9e))) (q (q (w 0x181c2ce83b48173 0x3c04f889510be 0x1f6c60580b88197 0x20402680530fbe) (w 0x14e2008124809b 0x30c22f839b0189 0x3c03b804b0e8a 0x1acc22b846102c6)) (q (w 0x1f243d8882303b2 0x16a05cc00306ae 0x4a4396405b80ee 0x183c02d879908f2) (w 0x105c58a869b0d2a 0xd5c2308163001e 0x2f82071c35708ae 0x115c0b1800f1dde)))))) (q (q (q (q (q (w 0x1eec3d1891303b2 0xd5c01c80b901c6 0xeac60140b9809a 0x2e44ba812d077a) (w 0x2ba05cc04d06ae 0x10b447a83870142 0xd5c54c832311c2 0x283c51a8a24815f)) (q (w 0x105c03b8a430142 0x1e6c04480af001e 0x2e43e887df0072 0x302c001804d06ae) (w 0x1f2458a87ba815f 0xd94127808c8173 0x2d4c3c140e39532 0xc845d8812b0772))) (q (q (w 0x2e9c29f40e98006 0x1e5c18b878509c2 0xc0618dc10766 0x125c23a86b301eb) (w 0x3c03b804b0e8a 0x208c3d881d901d2 0x2bc01c84970f92 0x18545e640e9809a)) (q (w 0x164c54c832307fe 0x2e44d885a281f7 0x192c34a86d914ae 0x3c03b805b168a) (w 0x1f424b847501f6 0x2bc01c8799046a 0x1da205cc0e9009a 0x125c157872d01ea)))) (q (q (q (w 0x10d417140fb88ea 0xc5c10d8b788207 0x14fc28d84e11b9a 0x11841c380870a7a) (w 0x1a6a043cb15168e 0x40c0db80870512 0x93c3b480f50e5a 0x244c127836501f6)) (q (w 0xe405c80e3001e 0x11d4057849701d2 0x1dc0ae4087809a 0x40e40e87ab082e) (w 0x44c33085450635 0xcc41b080cf047e 0x234c2d28b15168e 0x15ac31c867110ca))) (q (q (w 0x23ac323864b0c9a 0x12bc3d280fb05c2 0x38c0078417087e 0x38c0078067092e) (w 0x1b9403f40cf892e 0x11e407a8dc10c8e 0x1a6439c80a111d2 0x1e8c0ec8ef10aae)) (q (w 0x21c067800301c6 0x2e4071800f08ea 0x125c074804d0072 0x10c357407f815e) (w 0x93c0818521010f 0x2d5464c800f0e02 0x125c01c807f1726 0x1fe605804d015e))))) (q (q (q (q (w 0x2341eb8af10cd1 0xc2205cc79b0fbe 0x269458a82b304a2 0x1814194863b0d22) (w 0x37945128a0f0c0e 0x1dc20b80a71de2 0x3a623a80f4819f 0x4c22c831909d5)) (q (w 0xc188835108ee 0x33c074873081eb 0x1e6c3b880b9001e 0x1dbc026849703f2) (w 0x2bc3ef87b30fa6 0x3b84605807f0fa2 0x1334057807f0fb2 0x2064007404d8006))) (q (q (w 0x105c0548b1480ff 0x1c3e440a980ee 0x112205cc0030f76 0x33e3dc8d191c4e) (w 0x33c07dc1af0165 0x1e642e286470cfe 0xd344c487c90172 0x13439288c306ae)) (q (w 0x205400388068173 0x17542cb800f057a 0x1c944618357069a 0x119c711410b8006) (w 0xc341bb89c4821f 0x1c94461850d0da6 0x44c276866e8227 0x43c39687251312)))) (q (q (q (w 0x26240c087a30f42 0x1c944618357069a 0x43c3a241138216 0x191c2e289ab102a) (w 0x45668c82970c72 0x102418683731389 0x1a4230839b0da6 0x1a140758a550896)) (q (w 0xa5c007863f0c1a 0x26240c080bb11b6 0x2b5c28684ab069a 0x49e0ec87251186) (w 0x45409380fb1029 0x2e4085811303b2 0x230c0c0834d06ae 0x2e602687251312))) (q (q (w 0x349207dc9c104d5 0x1d0a085c0b9009a 0x1340038113809a 0x158c5cf80030172) (w 0xf6208ac0b9009a 0x229c11b860d036e 0x4ae0ec80bb049e 0x9c14b41399cb2)) (q (w 0x13409c8112804f 0x45608581150172 0x1a07dc00301f5 0xee46c340078006) (w 0x2840538e571b82 0x26b411b41398006 0x11e42e68a7906ee 0xcd415482af1cae)))))))) (q (q (q (w 0x40c00780fb0272 0xa5a081cb9f049e 0x4f631d86bd09f6 0x168c2d0842102d1) (w 0x4f432486d105ca 0x252c23c85cb0ad2 0xcd415482ab055a 0x14943c3824f03b2)) (q (w 0x1dc20b8566827b 0x370400784790736 0x4f4050813912b6 0x2e7c12781030a4a) (w 0x134621818d000e 0x45408984750a52 0x158c00180b90216 0x398205cc04d0172))) (q (q (w 0xc4a081c0b9009a 0x399400386830256 0x2e402681031d02 0x42e0df811a8207) (w 0x115c1dc80dd0801 0x12a442a800f1bde 0x93c043852310ce 0xd5474080070d06)) (q (w 0x399400183570e4a 0x2ab405c804d0206 0x1f4205cc04d0172 0x1f3c093879b000e) (w 0x1c9456888c306ae 0x2e43ef87b3009a 0x2e605c804d1c5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,326710122738502948880034163708071736770591),(1,223),(2,206724829847640),(3,126456119107681),(4,98967590600851),(5,98967590600737),(6,1499250),(7,14362820694),(8,14362787926),(9,1085489570215706822),(11,581888338956221946707763789855),(12,132505983983792),(13,1085496714960543858),(15,126456722972705),(16,129208052883629),(17,93695994163116321102151711),(18,19109802627395240610011181250072821792),(19,11584893080700599877643),(20,69288159443515199456957103638206169105),(21,1761313),(23,1058466321506164903),(24,16107061278),(26,128655813328993),(27,164713282907300581937537245383196120678425),(28,1892535),(29,837732206544936983),(30,1581239),(33,131956093378672),(34,981886979790856219),(36,5030513005690182342897127492141085),(37,29318849468124207614500886),(38,1117019714067316767),(41,15772377288),(42,136905372303390),(43,284755528844466903999347687455),(44,136351992594552),(45,1042382087327481035551121268767),(46,246),(47,71032915284515950502764574),(49,132504104640665),(50,12148170866),(51,34759827313132582266470431),(54,58035228500011835074986132),(56,14351814606019314769930),(61,338961118715223423477104695797023345164306),(62,1117019713663868986),(63,8080511658487937122390),(64,1892466),(65,1080944732324888602),(66,8486353554303605932200),(67,16107921520),(68,9150643512037700993088),(69,21468236370836890775962536204581819426448972390422),(70,571996610391298864027663794231),(71,337599988720117791765793691190697963216922),(72,1040433776624935001),(73,94909347827387610566189106),(74,571984517665078793186300067872),(76,1080990367291809825),(77,8855306451825036828784),(79,284753715345052498620269723679),(81,2454456317570696583682623694700575),(84,2765610944472538609040421039524200396334825503),(85,16174653495),(87,9150643533478849101855),(88,132506923311292),(89,596758129821416697577467207712),(90,14942272545964605792262),(91,74962256289207957966233687),(92,9150449853950691901471),(94,14942272559708702466054),(95,136905372664000),(98,4766908503915195264610581161967647),(100,614090802119094926869317025822),(101,291312613089681639774820795995570206662682),(102,4340886311299181682536833895104542),(103,104580127014836858540998687),(105,16644530296),(106,22655706451168249397000554553648774457600665452575),(107,1384481),(108,1053968768856416279),(109,14362878139),(111,9076798002144061472919),(112,4462429723612572668230359314784288),(113,571996610391573586907226447931),(115,1121525514597146738),(116,614091105789594093734400778355),(120,2454411750218125035474440857845791),(122,4888602994180500795222758441353247),(123,1277985),(124,19647258430245742634549270),(125,1085487921149608138),(126,120960977551514),(127,19915034025682685633074108308614576469651168108566),(130,12952805409),(132,390663266723591464505920971921363331923990),(133,4169401060404111015953),(134,8338914727845095194738),(135,29319808766378283138105373),(136,14362001441),(139,1245217),(140,74962256307222356475715671),(146,15772385499),(148,1288061931168718877),(150,1400978),(151,1466514),(152,1859730),(153,2040023),(154,14905419600110310195234),(155,1384594),(156,70730646936136232967856155),(157,1482898),(160,136903963377778),(164,194620672491619),(169,1324114368224616454),(172,10552596076480952533023),(175,1598832848935682120),(181,614091105900306089423310078128),(182,1085493966584332461),(184,289712427268423716297037643828),(187,299616248301339463385859964953),(193,69955653855569445169670854628402978838),(196,74961444560395733250048058),(198,128655344107691),(213,131957100085276),(216,136355213959288),(222,7490247391470645756065),(230,93702598165047054264844328),(235,136903963148402),(238,794657),(240,131957100380224),(248,102816350888050),(249,837769598330101906),(251,819754100241612915),(255,1824012830304206920),(258,842266599142613106),(261,1747451636638908488),(264,284745856257174233466464870422),(270,103371201177185291808202822),(271,16108011550),(274,129362183934674533876162586),(283,2398328957551801262106),(289,7785070982491178999825),(302,164715609056293214607369159134857245483030),(308,12618009843414642122777),(319,1751918947952836614),(321,136904903016550),(323,1121523866068074662),(330,126456722931745),(333,986392234793762971),(335,106113409425438),(347,247606446115881701997610811420),(357,15089702383366206349318),(359,930967483754975380807849967688),(364,27506087995559712257204246),(367,132506655146153),(372,15705055328),(373,4868308198224948165136321855356958),(374,136902150144030),(383,18136064199188913963876374),(393,131956832157786),(395,14228750536),(397,103375185313602399407587400),(402,616564870211069025591485923532),(406,14315123814493300858897),(410,299616248522722925113529073690),(411,132506990485703),(413,614091105900306089425726292136),(417,132506722107561),(421,1085494518286459016),(423,284758249185828961997027688479),(434,14564114486),(436,8892371093253386535065),(453,47688082829932397421023843468236267546),(472,8191340769209044123762),(475,1058467972921352306),(478,120410684416114),(483,132504104444057),(484,3247018808625517027353),(496,39881261899389527615064919489227513878),(511,119311441690777),(512,14832853192),(516,972895731106496662),(530,132503634911401),(531,136903762043084),(532,127558852731046),(540,136354006220952),(541,9187564043223227007144),(553,779206302714044447),(555,129207382008010),(574,67103316034431699526033555),(576,539799892283084789997877297183),(581,1108013067185963177),(587,15705333875),(589,15705358563),(590,74962403881174953736159346),(595,581900130225687301397571428378),(596,36574175444400187866800160),(598,26297162157928485549760538),(603,134155117068476),(606,1112509519048122522),(614,15503966322),(644,15200626076826783178769),(648,72846267133972093150511302),(651,1085477473977016477),(659,213862528663654),(665,1482785),(668,132504574402717),(680,68312389427989571186147442),(685,136905372819660),(689,15705358432),(690,8043645209524696244251),(691,4462429720892452689616495507144726),(695,118207768879200),(696,235847391895578),(697,16712114290),(700,16443416690),(706,16712130674),(709,1058466323385000083),(711,16577650802),(712,16577388658),(716,9150697576126098096243),(738,96722957958226299228446752),(744,132504910004400),(749,14315123789751604543522),(752,12987016787981905428497),(754,3449143),(757,3547451),(770,3383583),(774,3514655),(775,3547423),(776,14499591230488700059682),(785,3914940843157395123115444261830678),(786,132506923434160),(790,117659959230487),(794,3547447),(796,3383611),(797,3416379),(800,132506923581659),(810,136903291977842),(817,999899733798363233),(819,32040223946946570214768650),(820,1116998272919207993),(823,14832697501),(824,3383639),(832,2842911),(833,131956831862838),(839,15436234854),(844,11437373169657520209951),(852,129207314882764),(853,12766061183063787266077),(855,16107323504),(857,16644194424),(860,136903761952921),(862,3416435),(868,106115020095641),(870,12550824050),(874,11806208973589243494429),(884,86441553801710807428620317),(896,136355549888632),(910,810742502202212376),(914,15436898419),(925,98968060395688),(929,136355147202680),(932,1196062),(945,14899667058),(950,837768498281513018),(955,132506923385019),(960,15503728827),(966,8634076145474074149062),(971,16174973137),(991,98967859069096),(1012,842273747646120104),(1029,8043591158639566749789),(1033,129757070663794),(1047,8043622688235273388188),(1049,8191340768108660023410),(1051,98967590625448),(1059,8191345281052122964082),(1062,15435964432),(1066,1117019161626460249),(1069,8191340768109532520602),(1070,103366643605651),(1074,3449209),(1075,36574175444400737622622240),(1083,9150666050926558773278),(1086,8486484160886587252763),(1087,2892063),(1089,15237424986082553323551),(1090,1080990361252012113),(1091,131947905556510),(1095,129205234262170),(1098,86441553801713007995387935),(1108,10551974509357860085791),(1109,532513),(1113,1288082823433150489),(1121,132506923581642),(1123,2398346971950310744086),(1124,869297544836251801),(1125,74962256307208068395270259),(1126,102816283861146),(1127,15503966423),(1129,3514721),(1130,2892097),(1135,1196128),(1138,14698520730),(1139,136905037152437),(1140,3383607),(1141,36574286084320138514333728),(1144,2810167),(1147,3449175),(1152,117659959255191),(1153,106114483224733),(1154,12953428128),(1158,1117010367546597430),(1160,1121530462063755417),(1161,1116998272918749241),(1164,1121508469750571122),(1169,1085496715766096032),(1173,132504104698040),(1176,3416411),(1179,9113529304619264761879),(1180,11806974655895244832800),(1185,16108044318),(1187,8486484121853924925523),(1188,14698602610),(1191,29319808829438021958082586),(1194,132506923524305),(1197,1035930179346415643),(1199,120410886217843),(1200,132505715417264),(1203,98967590600871),(1204,15705358366),(1205,135797337276502),(1209,176473763995674),(1213,136904701657257),(1217,8892172917275649982630),(1218,6936818044912748806259),(1220,132506923581610),(1223,134156593750236),(1224,864791192133902366),(1232,8191345281055680061587),(1234,11585073225236054728730),(1235,1117021913157574771),(1239,842273197487636595),(1246,9076798002144061497494),(1248,132505581207753),(1256,106115020226720),(1263,1058467972921270426),(1265,129207314809030),(1267,29319808829440772280672285),(1276,2066283061724913590294),(1277,36573216069578322816008223),(1280,869298094524833945),(1281,1121528812595151024),(1285,8855419042361449373723),(1287,29319698112917294823981078),(1288,3579064711049474465818),(1290,596758433233301074223644999712),(1291,127008023134358),(1293,16712081601),(1294,120958427046002),(1295,1085495068377948360),(1297,3247018815222586794006),(1298,26599578080272879938953242),(1304,16711925874),(1309,118211795632242),(1310,129754922918058),(1311,10551929453568162258970),(1313,4503237210804313755287719671758870),(1318,1121530463808970968),(1323,11806461178467179749408),(1325,132503232209073),(1327,132506923581515),(1337,106114684551229),(1342,134155184070813),(1349,132504104689824),(1354,26296534919090934823247901),(1355,132506654687401),(1356,15503917271),(1361,990912328974688403),(1364,1103481976277581939),(1366,16108044518),(1368,1085496717980950733),(1371,1819510327235371014),(1373,1761394),(1374,106115422830746),(1376,120409074057373),(1378,6899902032168378056819),(1383,16711999710),(1384,128658297061440),(1385,134156593627341),(1394,12550643826),(1408,16175161570),(1418,12987052816778924843040),(1422,284752808613717738307371589657),(1426,1058466321841143872),(1429,1288077325875019807),(1434,8671005664617938157773),(1442,238046415151126),(1443,12987052816778589241376),(1445,1892567),(1446,16175161549),(1447,950359589014364275),(1448,136353804386393),(1450,1117024664487215319),(1456,12618090910408166268950),(1457,131957100593242),(1459,34759975017706602023346198),(1464,1085489570618482889),(1469,1117012560395837527),(1474,16711925943),(1480,129205167079578),(1481,131957100298294),(1482,106115020071065),(1486,102816485294234),(1487,128658296979510),(1488,819754099772031030),(1490,129758144315569),(1492,1035911484024758359),(1493,135805188907062),(1497,127005405561001),(1498,103366643761299),(1500,869296444452053046),(1501,1288079523354763293),(1503,12214255649),(1509,8892384600202501554342),(1513,1466519),(1528,11437499272096421175334),(1531,1080970025991839904),(1536,27808651527885493341773846),(1537,129207314825370),(1539,129207784546474),(1540,12617969311018801094687),(1541,1572897),(1545,3209985700644520198175),(1546,1053946229137211558),(1547,11812552850),(1548,102816149643419),(1550,103366643810474),(1554,98967590600734),(1556,864790096045736000),(1559,8191340768108727459987),(1563,12416532649),(1564,12886179873),(1566,132506923434153),(1567,124807254859944),(1569,136355616964781),(1574,132506923630768),(1578,1099010266178748588),(1582,129207784521915),(1586,16712081624),(1587,292764215704543257),(1591,132503232192542),(1597,128655344214185),(1598,106115422945456),(1604,1121531562716274869),(1610,132506721845329),(1612,131957100331066),(1635,1116991675178483832),(1641,132506923581616),(1645,106394622747093496196890656),(1646,12416622685),(1647,124806650757288),(1654,120410617757850),(1664,986391134543888539),(1667,11437499272096421175318),(1670,102816485359770),(1673,103366643785875),(1676,981886983817388059),(1677,10552519497145680920607),(1678,15772262570),(1680,12886147105),(1682,128658297012282),(1693,1035926881885814886),(1699,11843201538727830872090),(1721,106114214789273),(1722,1121530463808970936),(1731,15705358482),(1735,8043600154838469697559),(1738,596758430023418982762189094944),(1741,299610809352780439751368302624),(1742,106114483200153),(1744,1085489020929548464),(1751,127008761372843),(1753,8043618185727237677083),(1758,102814874558560),(1766,74960116241692341310070841),(1776,1116998272918429726),(1779,9150666030035837517881),(1786,36573585121568230725640221),(1791,981883686357368922),(1794,9150566947541339070491),(1802,284753715345052498618726211606),(1806,1117024663345430617),(1814,4464575984432851640345),(1815,131956831944768),(1824,29319808829438023770046493),(1826,132506923376816),(1834,1117010367815032890),(1835,128658296766492),(1836,128658297274458),(1840,131956831895610),(1842,16108011616),(1844,1053944579198648486),(1849,129207313866835),(1852,119857236893723),(1854,1058465771817492636),(1856,136355549855864),(1858,614084150370228957743799328797),(1861,864793943195000865),(1867,11806758473767282212896),(1874,126451421028401),(1876,132503433461929),(1878,1117025214511497389),(1883,131954281152545),(1885,1049465169229775018),(1886,16711925975),(1889,15503646777),(1914,15827824379233628250182),(1915,12765664862997775466522),(1918,132502694854686),(1924,225331384312115152915699851293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456242 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc2c886630481 0x277c72283b081bb 0x1dc03f41038006 0x24dc2ea407f80d2) (w 0x1714323860501d6 0xeda089c0030f32 0x118409241158006 0x71c3b6411b962a)) (q (w 0x1d8c3cc801b0166 0x2e9408141258006 0x2840928d1906ae 0x143462187630226) (w 0x349473087c90172 0x263a081c003009a 0x39143cb866f0af2 0x331c089c1c7187a))) (q (q (w 0xcdc00941258036 0x3a141ab80531026 0x143475681250e8a 0x4e0018e810e86) (w 0x496233838b1775 0x37fa093c0b91575 0x36cc00d80b3038e 0x1cb2095c0bb1a32)) (q (w 0x4963d28767024a 0x49400d81131b99 0x44e12789130f42 0x2854092c3871421) (w 0x351c2e2413d882e 0x4ac089813d0f46 0x2e4081800d0a1a 0x49c007804d1886)))) (q (q (q (w 0x105c127825c8227 0x158c72c8b9f01b2 0x34093800f0226 0x44e02680b90206) (w 0x3c05b84a9011d 0x2e40098e651576 0x40c05d804d0d06 0x4c00681130626)) (q (w 0x23e02680b90206 0x14c4aa83370a21 0xc1ab81150a1a 0xe6c2b4849c8227) (w 0x28742b385a303e6 0x118472b86d9108e 0x105c0548a95168a 0x434127800f01b2))) (q (q (w 0xc24d8007173e 0x40c00981130ac6 0x2a605c808f009a 0x1a0c122815901b9) (w 0x183c04384a910ce 0x399408d84170d36 0x2a45568115001e 0x23c02681030026)) (q (w 0x26f418b40138172 0xef4359408f87fe 0x28452140a99806 0x167a06cc00301d6) (w 0xca42588b1502e2 0x283c43286910492 0x1824302825d144a 0x3c44a841700ee))))) (q (q (q (q (w 0x2e43b1879b024e 0x1f5c3ef87b30fa6 0x4c2b287cf009a 0x37600987d10006) (w 0x37400980b91649 0x2e40268ad08173 0x2b3a009cc0b0026 0xc5c240b98006)) (q (w 0x40e349848e81bb 0x44e07384270281 0x1cb206cc87f01b1 0x3bc094862d078e) (w 0x130c2ea4127807a 0x12441c3853f1796 0x72409386050d22 0xc01e890d1726))) (q (q (w 0xc9c1cd831a824f 0x1cb442d8c030cca 0x4a403a80a10596 0x183c33880ef01da) (w 0xd5c08d869b0d22 0x1d9c00784af024e 0xc01e890d0f62 0xd840ff8ab680eb)) (q (w 0x12341cf8329002a 0x288c00283f70922 0x72460a892a800b 0x52c00780050232) (w 0x288c739848c8233 0x1784293832c824f 0x115c2308703091e 0x46c41a81270822)))) (q (q (q (w 0x58408c84f706ae 0x179447b86910046 0x1824302824510ca 0x1dc2578b2b1826) (w 0x1d603a81d9001e 0xba208cc03d0f45 0xacc308412780ea 0x30c30f89a50e72)) (q (w 0x5467681530142 0x1dc51183f70736 0x48c47b86070c76 0x18242f2802302c2) (w 0x205c0ec8c131656 0x124c0498cec802b 0xd5c2a585490736 0x237c2ce80148127))) (q (q (w 0x76460982071046 0x181c31d86bd0126 0xd5c0ec84af1656 0x3c03a8119024e) (w 0xd601a881c802b 0x167a00ac0150101 0x52c26a822b0a8a 0x2d1c1c38bcb0a7e)) (q (w 0x181443285e50d22 0x1dc5958a230c12 0x72401e8799082e 0x36203ac7bb1932) (w 0x24e1ab811b082e 0x1e6403b80750f76 0x1f24040800f007a 0x5600188cf002a)))))) (q (q (q (q (q (w 0x1a4401181610009 0x181443285e511ee 0x1dc59589f90c12 0x2ee4179400583b2) (w 0x1cb44d382d3023a 0xe8c70a8e410c5a 0xf45c9890d0f42 0x204405188488047)) (q (w 0x2dec20b80d480eb 0x8c03a8521000a 0x12bc467803d001e 0x1bb2011c003002a) (w 0xe8c60486710a12 0xf43cc87b9001e 0x8c03e87c5119e 0xc2668003002a))) (q (q (w 0x243402b87a08047 0x15e007803d0f32 0xf1c38b825301fd 0x381468c80bb082e) (w 0x1dc01e81c90c46 0x3c00a802300ae 0x1ee403e8b668047 0x3c02b80770046)) (q (w 0xda421e4023802a 0x258450b83db0f2e 0x2d2c01140579532 0x3462011c003099a) (w 0x7640654075878e 0x326438080bb16aa 0x57a03ecb63092e 0x12840a4835d07a2)))) (q (q (q (w 0xd3c16c8c010656 0x2ec1d1809f095a 0x28e0ec8077100e 0xe6c38c856f142d) (w 0x114411834f02ee 0x3c5aa8493100e 0x13dc25781d90146 0x54011811900fa)) (q (w 0x188a03ec0230f76 0x15a051c077008a 0x201c05d862300d2 0x8c08c80a3001e) (w 0x1eec03e81c9002a 0x2b3c00184cd0046 0xe9460040158006 0x14cc005402380f6))) (q (q (w 0x3cc17b81c50382 0x1a608282e880af 0xd5c22b847901ed 0x201a034c01500d2) (w 0x35cc005407b820a 0x2e0798903172a 0x2d4434c88f116c1 0x1ec02b800b048a)) (q (w 0x764015811100ee 0x2e07b803d177e 0x5400581050f75 0x9f408b400b80d2) (w 0x2e00a800b00ae 0x207200ac27319bd 0x2c266406983ba 0x35cc69d400b8006))))) (q (q (q (q (w 0x1ee5ca8d9d023a 0x9ec13a84530e39 0x1f602b82db04fa 0x3a051c00b1559) (w 0x1a3c230858b018a 0xd5c601845d0736 0x206c3d4895b10fa 0x284051800b007a)) (q (w 0x21c18940c38006 0x2c05d80c30a46 0x1c940ec84a6810f 0x1dc04940c386ae) (w 0x28c47408949001e 0xf400586830186 0x220c34840c58006 0x2214285848f069a))) (q (q (w 0x15c431f82970302 0x399403d873d08ce 0x148c38f81d90e4a 0x1a0c75e8e8102ee) (w 0x1d0203dc003007a 0x604500850b0d56 0x24c44d282970552 0x3b2065c1d90c76)) (q (w 0x1c9418980cb0c0e 0x3a040bb87230136 0x8401e86831d7a 0xc4c732807b0006) (w 0xd74013866680f7 0xb64600863b0942 0x181c2088415069e 0x1dc51f809f0746)))) (q (q (q (w 0x13dc0ec807b001e 0x314189803d0d06 0x2c05180871cca 0xb3c2588884804f) (w 0x1194231832910ca 0x3c45128a0f0c12 0x3c05b8077147e 0x9c5188e811576)) (q (w 0x399434180c50626 0x28c005803d010e 0x2c73281050006 0x396409c800e804f) (w 0x1203dc00b0176 0xf1c03d8ba91436 0xd405385251cae 0x892002c00b004e))) (q (q (w 0x724002807b8ae2 0x2c01e8b9f004e 0x1fc03a8d8e800b 0xec203ac0a1007a) (w 0x3d40b5853f072e 0x3964086800f1462 0x28405380bb1cae 0x724005849b007a)) (q (w 0x1fe0018005004e 0x286c0b58c9519b5 0x3ac30286911576 0xf403f85250076) (w 0x9c0e480350016 0x2c01e8b9f000a 0x2ac41ab80fa800b 0x11741ee8a0280ff))))))) (q (q (q (q (q (q (w 0x1fc1ab8c030b32 0x72401e8ab10baa 0x1c940508027010f 0x2c204dc0030016) (w 0x26c68c80a385a6 0x2a204dc005004e 0x38b41e440a98126 0x20545bd83c70e2e)) (q (w 0x3c0548d1910fa 0x175403a8a310b1e 0x1405080bb0136 0x1d6001800b004e) (w 0x9c03dc1c900f5 0x60417f409b80ea 0x2c462682a91d76 0x17542c7800f00ee))) (q (q (w 0xf403a809b0153 0x9c0e480050016 0x28c39640758006 0x9c002803d014e) (w 0x724669409b80ea 0x2c3928005004e 0x7240928624816f 0x1754518858f121a)) (q (w 0xf403a809b016e 0x160018027000a 0x21a03ac00b0ac5 0x28402280030e4a) (w 0x9c00280750016 0xf403d87a2810f 0x1ee0438027000a 0x1bda03ac00500e9)))) (q (q (q (w 0x208c0078c030486 0xf1c51889490e32 0x11439c80750006 0x1401380a1014e) (w 0x724054404580f6 0x2c002803d0f46 0x1ec03a8027008a 0x31ec04240058006)) (q (w 0x72402b82f513a2 0x9c079800b007a 0x35c3df4045800a 0x3cc0e4802113a2) (w 0x9c00580450043 0x2c6924005800a 0x2c7304027800a 0xec3cc4045800a))) (q (q (w 0x1c3a01dc005007a 0x1ee40c4808b078e 0x1f240078e550126 0x11401d8a311576) (w 0x9c00287bb007a 0x84022403b8006 0x86013800b0076 0x346a01dc0a501d9)) (q (w 0x297c067405780fe 0x181c498864100eb 0x9c010872500ae 0x1c3c1e38077001e) (w 0x11401e879900d6 0x1d202bc0050016 0x8439280050146 0x190401380450016))))) (q (q (q (q (w 0x8439286071262 0x3bc0058045004e 0x143dd810500ae 0x37c001808e800b) (w 0xc18b831d07fe 0x17ac53982908017 0x17c34d8181035e 0x1d9400787490236)) (q (w 0x148c3ae8acf119e 0x143ab874d0ec2 0xcdc4f140218006 0x9e4aa80530a1a) (w 0x9c01881d90041 0x1efa010c0050e9a 0x7240c689d11766 0x1164b489430156))) (q (q (w 0x202a010c0050042 0x94364829f1ae6 0x3c4438417019a 0x2b3c46789050eca) (w 0xc43b085230eba 0x1d543ab8747007a 0x9600184f7000a 0xbdc4e884250f7d)) (q (w 0x8401280ab0392 0x961c381028043 0x8600280210089 0x84022c0050e95) (w 0xf40224021807a 0xbc413c8014808b 0x1a6c2f582910552 0x3c3b289a70236)))) (q (q (q (w 0x6043a68b4b159e 0xc002874900be 0x47c1c28341099e 0x100418f81af0366) (w 0x1d2422b805f08f2 0x1d5c01085230eba 0xd5c002874d03b2 0x5600287610006)) (q (w 0x3904394811d05d5 0x3c3b283a3082e 0x1d3401e88cf159e 0x148c3ae8003000a) (w 0x1d5c3b080150eaa 0x2152007c021000a 0x250a00ac40f1532 0xc2007c00f000a))) (q (q (w 0x92007c00f000a 0xaa431284670052 0x2c40e487291cf2 0x9c3aa86e70146) (w 0x143a6800f09ee 0xc60028969004b 0x2cd201ec00308f9 0xc41940538006)) (q (w 0x17e0018b7080af 0x268203ac0030f19 0xc617407b8006 0x216001832480ff) (w 0x28c2043c0030675 0xd2c28b40038006 0x125c046801d0872 0x39a4040815712ce)))))) (q (q (q (q (q (w 0xb4c38382530392 0xc40128021023a 0x1477e874d1436 0x47a00ec00f0156) (w 0x39a40ab896700c6 0x94010801d0392 0x3e00780ab0062 0x1d5a00ac01516a1)) (q (w 0x1d5a007c00f000a 0x114007800503ba 0x14009821e800b 0xab405e8134801f) (w 0xa5c0fe814f029a 0x18e46378bf10522 0x1ca432380b311d2 0x1d54605810f0b8a))) (q (q (w 0x1d5c3ac8747004e 0xd340c081d90e9e 0x1d3439288c30a0e 0x4c6f0875d0eca) (w 0x3c2868221000a 0x6c63780b2803b 0x119c15780288037 0x1b9c00d87291cf2)) (q (w 0x1d5460585c50c92 0x1d5c3a684f7004e 0x3c00e80050e9e 0x6e00280130eca) (w 0x2d1a00ec0051c5d 0x3f2010c4171b2a 0xd5c06184790142 0x251c08480ea804b)))) (q (q (q (w 0x1cf4012887d101a 0x6c099801100ee 0x41f040278442 0x9c2918741004a) (w 0x39840ec80770096 0x88400d81330022 0x934488871e8003 0x148c426810b048a)) (q (w 0x9404186ae804b 0x44c18984610176 0x42b98e61022a 0x115a012c01b1cca) (w 0x75a013c35708f2 0x300407c84610552 0xe6c013831310fa 0x304c39e81d10caa))) (q (q (w 0x1dc730801b152a 0x14c1b580e68053 0x93448c871e8063 0xa600d8029048a) (w 0xaa43548a0b01f1 0x8a022c1d70282 0x118423c83131416 0x398454a8741008a)) (q (w 0xc4110801100ee 0x246439140238036 0x148c0118245049a 0x9400880310052) (w 0x884732821f0002 0x3ada000c01d0036 0x1400082950a46 0x765a6855a8003))))) (q (q (q (q (w 0x322000c0010036 0x6e3b28757082e 0x3243ab40238022 0x8a012ca99081e) (w 0x141108001015e 0x40578221004a 0x8e0028c0b000a 0x14342e288d50041)) (q (w 0x945a58010804b 0x1d3c11087651322 0x40578c0b0eae 0x8a2011c023000a) (w 0x2e4011402591e2 0x8e55680018002 0xa629084a91039 0x4002804d1285))) (q (q (w 0x8e01180b90046 0xc603485211d6d 0x11600280130e9d 0x12e00280130e99) (w 0x9fc2d283310415 0xf54056886501c2 0x192c03c846108d6 0x8446cd833511d6)) (q (w 0x3a439482af0daa 0x378401187490066 0x4404887590e8e 0x114000849701c6) (w 0x12c00280130eca 0xe5c29c40338442 0xb7c2618c250a7e 0x2ac0008e6900ba)))) (q (q (q (w 0x4c00084970046 0x4c0008969000a 0x146403a404d800a 0x12440108319070e) (w 0x193433888d3043a 0x1340db82e50c8e 0xcc3aa80490e52 0x38c04880111816)) (q (w 0x1d5c6f0876512d2 0x11400280130442 0x12c00084970046 0x404089688043) (w 0x8601080050026 0x15fc5f882451ae9 0x25ec143843b0296 0xce26f80ab092e))) (q (q (w 0x1ac008842f0e41 0x7641108d070d32 0x4409c8e58808b 0x183403380ed1152) (w 0x1456880450c66 0x14940018c651a4a 0x8c01080010506 0x8405580550442)) (q (w 0x27c02a40458046 0x1ae4008895f101e 0x1141268721085e 0x1494632840f0006) (w 0x2b4414185631a4a 0x2ac0008221000a 0x9a2022c0210046 0x1eec387806f004a)))))))) (q (q (q (q (q (q (q (w 0x18cc77a8716804b 0x440128033163a 0x287c4738519084e 0xce41228277096e) (w 0x32245268d75081e 0x52c18c843b0afe 0x125c14384cb0916 0x161c05580010442)) (q (w 0x204011802109be 0xa0a012c0450047 0x8400080690a4a 0x287c5694001804a) (w 0x8c00040218616 0x1d9400387568003 0x1400980010e96 0x1d5c76180948047))) (q (q (w 0x1d2c3b087650e9e 0x3c00280130002 0x3740008682801f 0x2e40074025801e) (w 0x14605400f804a 0xd94632400f801e 0x3c00280130002 0x8a000c0010e96)) (q (w 0x158a002c00101ba 0x3e30286910922 0x600280390001 0x2aec06d4005851a) (w 0x4c462e40138002 0x8e000835700ae 0x1d846f380171001 0x416d87ad1576)))) (q (q (q (w 0x31743928022804b 0x3152011c00106ae 0x8c55640339552 0x116080807c8047) (w 0x2024c1e50001 0x62c000404b8586 0x14e3668000809b 0x202bc0c70001)) (q (w 0xa8400040638182 0x1ae152800080cf 0x2037c2a30001 0xa9c00040758592) (w 0x1f60c2800080f3 0x2041c2bf0001 0xa64000408b83e2 0x23e1638000811b))) (q (q (w 0x2048c8c90001 0x814000407b80f6 0x2565da80008127 0x204dcabd0001) (w 0x2fdc000409f98fa 0x29660e80008147 0x2053c7e90001 0x1fc00040a990ba)) (q (w 0x2ae686800080ff 0x2056cd130001 0x1415b40af9a02 0x2ce6de80008163) (w 0x205bce8b0001 0x3a5c00040bb9832 0x3064178000817b 0x2061c9850001))))) (q (q (q (q (w 0x223c00040c59cfa 0x3265c88000818f 0x2065ca3d0001 0x1ddc00040cd9246) (w 0x35649c8000819f 0x206bcaa30001 0x30fc00040d99582 0x38614d800081bf)) (q (w 0x2071c9830001 0x317400040e7958a 0x3be2a8800081d3 0x2078c1bd0001) (w 0x29f400040f5935e 0x36e06d800081f3 0x207dc1b10001 0x34c00040fd973a))) (q (q (w 0x16602c800081a7 0x207fcae50001 0x2a2c000410182da 0x41600282ec8207) (w 0x2084c7810001 0x2334000402f805e 0x1600280368217 0x20da000c0170001)) (q (w 0x36461c40178156 0x35c0e38da0806f 0x17402585990012 0x1bc011812d0202) (w 0x2ae02b812c80df 0xef4096406f80de 0x13424d806f01de 0xdfc204406f8156)))) (q (q (q (w 0x166402e40198032 0x1fc03d8a5b0032 0x4b45e9804f0092 0x14c037808d0046) (w 0x1c94580401980de 0x37c4c4406f8046 0x1e407081c700f7 0x296c60b407f80ce)) (q (w 0x1bc03f80650116 0xd0a037c0190046 0x246768ebb06ee 0x3f403c804f14b6) (w 0x8da027c10101ce 0x31bc6148ba1049e 0x1fe0e381c9036e 0x28408080590096))) (q (q (w 0x8c00c804f015e 0x35c097806681af 0x64011804f00ae 0x36602b8d8681af) (w 0x4dc39d40df80f2 0x35c06f80650116 0x8c080801900de 0x3340138c388033)) (q (w 0x7a013c0f30046 0x3cc01380690206 0x8a00cc0230032 0x280a00ec019003a) (w 0x239405f84bd035e 0x1614027805d1436 0x364011801900ba 0xbc0714019803a)))))) (q (q (q (q (q (w 0x19a00ec04d0192 0x2bc0e180a700f6 0x760268ea9003a 0x7e06980070ac5) (w 0x6401180dd003a 0x120443387228033 0x22443b866918ce 0x102401e840f06ca)) (q (w 0x11c605805d0b32 0x1d40e8837f169e 0x3f4073809b0552 0x3ec06380c90a16) (w 0x76392804d180e 0x2ab2011c0491195 0x2ab200ec019003a 0x4bc03c4027809a))) (q (q (w 0x7600e80270126 0x20c06180f10145 0x93c4b980d4805f 0xbc10f86831c5e) (w 0x1c9402c80a10a16 0x7600e8027155a 0x5400580531475 0x219c291801112d6)) (q (w 0x38bc12780250002 0x16468e821f0d06 0x2ab4013801d0026 0xac06d80988003) (w 0x1d02000ce650002 0xe8c4638f091d4a 0x1a0c1898e2f00ee 0x1ac1548075043e)))) (q (q (q (w 0x1c94026850b069a 0x2cac3408ef68017 0x87c00886830626 0x142c1a6800b0142) (w 0x36c0088725009a 0xc02e8589155a 0x1d3a001c0190002 0x38ba005c8ab020a)) (q (w 0xc0058045020e 0x30f2000ce650002 0x33c0658cdf06ee 0x40402689890a1a) (w 0x1438f40038002 0x20fc3c38825101a 0x149406887a90eba 0x27c1228091023e))) (q (q (w 0xba40818a1b006a 0xc08080190392 0x19bc07240058002 0x2e3078bbb0e7e) (w 0x18400580a101d9 0x2e30782a90e42 0x188403980b501d9 0x183c12781cd044e)) (q (w 0x1c407540138c6a 0x2c42ed80a10076 0x4c0e881d300a2 0x1c7c37d80610376) (w 0x2c2928787104a 0x183c15480a9032e 0x52005c60f1166 0xfa404e87210a4a))))) (q (q (q (q (w 0x5fc2d085690b96 0x14fc26a808702fa 0x12341c3840f0846 0x2ec0724013891e) (w 0x119c2e58e5707d6 0x1b64009c01308c2 0xc5c1d7800b0d36 0xb409689c10152)) (q (w 0xaa40db85d106b2 0x2e1278a5705ca 0x7603a8bbb1cad 0x2a44e08013062d) (w 0x17440968359005a 0x2194469801d035e 0x191c325864d0c0a 0x404568824f0016))) (q (q (w 0x1d0c72c805d0b32 0x19c04a812e8017 0x191c302801d0027 0x164568824f017a) (w 0x25a45cf8e590016 0x400180050032 0x1d0c6fa8e56800b 0x2e7c4b480ff1cb2)) (q (w 0x640028abb0022 0x1ba472b40058006 0x2141c3800f1cb2 0x287c010801101f2) (w 0xd9402f85a90b56 0x1546328589081e 0x2c00285628017 0xc080801900ba)))) (q (q (q (w 0x40c60540038002 0x4001800581e6 0x13400380588003 0x1c945808e648007) (w 0x400680010006 0x406e8001003e 0x2404780ac8003 0x5e40b981b48007)) (q (w 0x148401a81e0800f 0x445c987010052 0x32424b800116aa 0x2408480368013) (w 0x6aa004c0010086 0x207c70e89e70216 0x1c045b181e10052 0x44084801b1726))) (q (q (w 0x2e064849716aa 0x2400581090061 0x20409680c90002 0x42400040098002) (w 0x2600480788017 0x134046807d0065 0x134046807d0046 0x25c690400d8012)) (q (w 0x40068080801f 0x22431688c6801b 0x4400d8121012e 0x1c0db8a170033) (w 0x1d40018bb3186e 0x31c154800b0002 0x11c02080fd169e 0xe004800d01ce))))))) (q (q (q (q (w 0x250c5c989fb03c1 0x4402c806b0552 0x2c006800116aa 0x1cea001c003092e) (w 0x2400ec0f501fa 0x11c007401f801a 0x30dc00381f70082 0xc079801f027e)) (q (w 0x20400680090016 0xb7c00b40038002 0xc026849700fa 0x20dc09680490002) (w 0x1f4001800105be 0x1e2004c04d092e 0x40048a97003a 0xe00080810006))) (q (q (w 0x78402d80291c39 0x445c98a3f0c12 0x6c24b8b550013 0x125c5aa80110142) (w 0x40848003009a 0x6a005c04d0e02 0x4438081090012 0x4b403180f68013)) (q (w 0xa005c0030016 0x3374223400d8156 0x545bd806d0746 0x181c30481831262) (w 0x253a007ca3f00ee 0x1cb45d587a30746 0x44257800f0f42 0xe8c20b894e801f)))) (q (q (q (w 0x1d943aa87290eae 0x284084805d001e 0x240403e82df106e 0x18c0068daf0022) (w 0x13424b812d007e 0x1400180010016 0x1600080810016 0xd5c02b813101d1)) (q (w 0x4ec03a80c28017 0xfc00c400d80c6 0x30dc0038137036e 0xaa402580c11766) (w 0x3d4084800d0016 0x1400080031202 0x55c5d9817b0852 0x31407a804b0182))) (q (q (w 0xc000800b001a 0x2d540044007800a 0xc0508007092e 0x12c3df40078002) (w 0x12c0094009814a 0x28407a800900fe 0xc02c8001152e 0x2ca002c005000e)) (q (w 0x408480f7016e 0x40408003000a 0x405c80010072 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h71 h87 h95 h97 h103 h112 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u87 (R u71 Z336 71) 87) 103)
  have u69 := (R u103 (R u87 (R u71 Z342 71) 87) 103)
  have u67 := (R u103 (R u87 (R u71 Z345 71) 87) 103)
  have u79 := (R u103 (R u87 (R u71 Z346 71) 87) 103)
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
  have good : Claims4 f s2456242 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1297 18),Z2212,Z3452⟩,⟨Z548,Z1441,(R u127 Z2420 127),Z3735⟩,⟨Z784,(R u34 Z1714 34),Z2736,(R Z3915 u72 72)⟩,⟨Z1023,(R u103 (R u71 Z1999 71) 103),(R u126 Z3010 126),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4138 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1341,Z2240,Z3505⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1780,(R u63 (R u55 Z2808 55) 63),Z3935⟩,⟨(R u82 Z1109 82),Z2070,(R (R Z3093 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1392 u95 95),Z2283,Z3596⟩,⟨Z650,Z1532,Z2628,Z3840⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R Z2911 u128 128),Z3957⟩,⟨(R u87 Z1210 87),(R Z2112 u97 97),(R u126 Z3221 126),Z4059⟩⟩,⟨⟨Z489,Z1421,Z2329,Z3644⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),Z2679,Z3881⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R Z2961 u125 125),(R Z3977 u79 79)⟩,⟨Z1264,(R u98 Z2154 98),Z3327,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1305 18),Z2220,Z3463⟩,⟨(R (R Z564 u67 67) u79 79),Z1445,Z2448,Z3745⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨Z1058,Z2025,(R u127 Z3050 127),Z4006⟩⟩,⟨⟨⟨Z262,Z4143,Z262,Z262⟩,(R (R Z1366 u31 31) u59 59),Z2253,Z3553⟩,⟨Z622,Z1500,(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2859,(R Z3940 u79 79)⟩,⟨(R u82 Z1120 82),Z2089,Z3100,Z4044⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1398,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨(R (R Z665 u69 69) u79 79),(R u126 Z1536 126),Z2635,Z3848⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨(R u87 Z1217 87),Z2117,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4063⟩⟩,⟨⟨Z512,Z1426,Z2342,Z3666⟩,⟨(R (R Z746 u7 7) u47 47),Z1644,Z2690,(R Z3899 u72 72)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2965,Z3984⟩,⟨Z1271,(R u98 Z2161 98),Z3337,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1319 82),Z2224,Z3488⟩,⟨Z598,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3758⟩,⟨Z792,(R u98 Z1739 98),Z2783,Z3925⟩,⟨(R u18 Z1077 18),Z2031,(R u127 Z3057 127),Z4010⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4147,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1371,Z2265,Z3575⟩,⟨Z628,Z1506,(R u55 Z2600 55),Z3820⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2897,Z3946⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2096,Z3113,Z4048⟩⟩,⟨⟨Z455,Z1403,Z2309,Z3620⟩,⟨Z671,(R u126 Z1541 126),(R Z2645 u119 119),Z3859⟩,⟨(R Z938 u23 23),(R u103 Z1880 103),Z2941,(R Z3967 u79 79)⟩,⟨Z1235,(R u34 Z2128 34),(R (R u126 Z3229 126) u128 128),(R Z4070 u112 112)⟩⟩,⟨⟨Z524,Z1430,(R u126 Z2361 126),Z3716⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2696,(R Z3904 u72 72)⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R Z2991 u62 62),Z3988⟩,⟨Z1280,Z2174,Z3355,Z4097⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4134 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1329 82),Z2230,Z3495⟩,⟨Z613,Z1478,Z2525,Z3763⟩,⟨Z796,Z1746,(R u126 Z2793 126),(R Z3931 u112 112)⟩,⟨(R u18 Z1088 18),(R (R Z2063 u72 72) u112 112),Z3068,Z4034⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1388 u95 95),(R Z2272 u112 112),Z3589⟩,⟨Z633,Z1527,(R u55 Z2613 55),Z3830⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),(R Z3952 u112 112)⟩,⟨Z1197,Z2103,(R Z3120 u128 128),Z4055⟩⟩,⟨⟨(R Z483 u2 2),Z1412,Z2324,Z3637⟩,⟨Z700,Z1547,Z2655,Z3864⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),Z2952,(R Z3973 u79 79)⟩,⟨Z1248,(R u34 Z2137 34),Z3318,Z4074⟩⟩,⟨⟨Z532,Z1437,(R u126 Z2365 126),Z3722⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),(R u55 Z2712 55),(R Z3911 u72 72)⟩,⟨(R u82 Z1008 82),(R u103 Z1989 103),(R u126 Z2997 126),Z3996⟩,⟨Z1286,(R (R Z2196 u47 47) u59 59),Z3427,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4121,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1299 18),Z2217,Z3458⟩,⟨Z554,Z1442,(R u127 (R u103 Z2422 103) 127),Z3737⟩,⟨Z785,(R u34 Z1715 34),Z2745,(R Z3916 u72 72)⟩,⟨(R Z1046 u23 23),(R u103 (R u71 Z2002 71) 103),Z3015,Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4139 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1362 u31 31),Z2242,Z3521⟩,⟨Z619,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1789 103),(R u63 (R u55 Z2811 55) 63),Z3936⟩,⟨(R u82 Z1113 82),Z2076,(R (R Z3094 u59 59) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1393 u95 95),Z2285,Z3602⟩,⟨Z651,(R u126 Z1533 126),Z2629,Z3841⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2912,Z3958⟩,⟨(R u87 Z1212 87),(R Z2114 u97 97),(R u126 Z3222 126),Z4060⟩⟩,⟨⟨Z495,Z1423,Z2330,Z3649⟩,⟨Z721,(R (R Z1630 u31 31) u64 64),Z2680,(R Z3895 u72 72)⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z2962,(R Z3978 u79 79)⟩,⟨Z1265,(R u98 Z2157 98),Z3328,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4126,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u18 Z1306 18),Z2221,Z3464⟩,⟨Z565,Z1446,(R (R Z2456 u47 47) u64 64),Z3746⟩,⟨Z789,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3921⟩,⟨(R u87 Z1064 87),Z2026,(R u127 Z3051 127),Z4007⟩⟩,⟨⟨⟨Z293,Z4144,Z293,Z293⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3559⟩,⟨Z625,Z1501,(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),(R u55 Z2865 55),Z3942⟩,⟨(R u82 Z1121 82),Z2091,Z3105,Z4045⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1399,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨(R (R Z666 u69 69) u79 79),Z1538,(R Z2641 u119 119),Z3849⟩,⟨Z917,Z1850,(R (R Z2935 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨Z1223,(R u34 Z2119 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4065⟩⟩,⟨⟨Z518,Z1427,Z2344,Z3670⟩,⟨(R (R Z747 u31 31) u47 47),Z1646,Z2691,(R Z3901 u72 72)⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2968,Z3985⟩,⟨Z1273,(R u98 Z2163 98),Z3339,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1323 82),Z2227,Z3489⟩,⟨Z608,(R (R Z1470 u31 31) u61 61),Z2488,Z3759⟩,⟨Z793,(R u98 Z1740 98),(R u126 Z2787 126),Z3926⟩,⟨(R u18 Z1081 18),(R Z2034 u39 39),(R u127 Z3061 127),Z4012⟩⟩,⟨⟨⟨Z406,Z4148,Z406,Z406⟩,Z1375,Z2269,Z3578⟩,⟨Z630,Z1508,(R u55 Z2601 55),Z3821⟩,⟨(R u18 Z890 18),(R u34 Z1812 34),Z2898,Z3947⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2097,Z3117,Z4050⟩⟩,⟨⟨Z459,Z1404,Z2311,Z3632⟩,⟨Z694,(R u126 Z1542 126),(R Z2646 u119 119),Z3860⟩,⟨(R Z940 u23 23),(R u103 Z1881 103),Z2942,(R Z3970 u79 79)⟩,⟨Z1239,(R u34 Z2132 34),(R u127 Z3258 127),Z4071⟩⟩,⟨⟨Z529,Z1432,Z2362,Z3718⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),Z2697,(R Z3907 u72 72)⟩,⟨(R u82 Z999 82),(R u103 Z1985 103),(R u126 Z2992 126),Z3989⟩,⟨Z1282,(R (R Z2191 u47 47) u59 59),Z3395,Z4099⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4135 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1331 82),Z2232,Z3496⟩,⟨Z614,Z1481,(R Z2537 u97 97),Z3764⟩,⟨Z797,(R Z1769 u39 39),(R u126 Z2794 126),Z3932⟩,⟨(R u82 Z1103 82),Z2064,Z3071,Z4035⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1389 u95 95),(R Z2274 u112 112),Z3591⟩,⟨Z634,Z1528,(R Z2618 u59 59),Z3833⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3954⟩,⟨Z1199,Z2106,(R Z3122 u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z484 u2 2),Z1413,(R Z2325 u125 125),Z3639⟩,⟨Z701,Z1606,Z2656,Z3866⟩,⟨(R u87 Z961 87),(R u34 Z1906 34),Z2953,(R Z3974 u79 79)⟩,⟨Z1259,(R u98 Z2145 98),Z3323,Z4075⟩⟩,⟨⟨Z533,Z1438,(R u126 Z2374 126),Z3724⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R u55 Z2713 55),(R Z3912 u72 72)⟩,⟨(R u82 Z1009 82),(R u103 (R u71 Z1991 71) 103),(R u126 Z2998 126),Z3997⟩,⟨Z1287,Z2200,Z3432,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4122,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1302 18),Z2218,Z3460⟩,⟨(R (R Z560 u67 67) u79 79),Z1443,(R u127 (R u103 Z2425 103) 127),Z3739⟩,⟨Z786,(R u34 Z1716 34),(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R u87 Z1051 87),(R (R u103 Z2005 103) u119 119),(R u127 Z3045 127),Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3524⟩,⟨Z620,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2817 55) 63),Z3937⟩,⟨(R u82 Z1114 82),Z2077,(R (R Z3096 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z654,Z1534,Z2630,Z3842⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2922,Z3959⟩,⟨(R u87 Z1213 87),(R Z2115 u97 97),(R u126 Z3223 126),Z4061⟩⟩,⟨⟨Z497,Z1424,Z2331,Z3651⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),Z2681,(R Z3896 u72 72)⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R Z2963 u125 125),(R Z3979 u79 79)⟩,⟨Z1267,(R u98 Z2158 98),Z3333,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4127,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1308 18),Z2222,Z3465⟩,⟨Z588,Z1447,(R (R Z2458 u47 47) u64 64),Z3749⟩,⟨Z790,(R u98 Z1736 98),(R u126 Z2781 126),Z3923⟩,⟨(R Z1074 u69 69),Z2028,(R u127 Z3055 127),Z4008⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4145,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,Z1369,Z2258,Z3572⟩,⟨Z626,Z1502,(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u55 Z2866 55),Z3944⟩,⟨(R u87 Z1156 87),Z2093,Z3111,Z4046⟩⟩,⟨⟨(R u65 Z450 65),Z1400,Z2303,Z3618⟩,⟨(R (R Z668 u69 69) u79 79),(R u126 Z1539 126),(R Z2642 u119 119),Z3854⟩,⟨Z926,Z1852,(R (R Z2938 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨Z1226,(R u34 Z2122 34),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4068⟩⟩,⟨⟨Z519,Z1428,(R Z2354 u62 62),Z3690⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1649,Z2692,(R Z3902 u72 72)⟩,⟨(R u18 Z986 18),(R u98 Z1943 98),Z2969,Z3986⟩,⟨Z1274,Z2166,Z3341,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),Z2228,Z3491⟩,⟨Z610,(R (R Z1471 u31 31) u61 61),Z2499,Z3760⟩,⟨Z794,(R u98 Z1742 98),(R u126 Z2788 126),Z3929⟩,⟨(R u18 Z1082 18),(R u103 Z2040 103),(R u127 Z3062 127),Z4013⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1377,(R Z2270 u112 112),Z3579⟩,⟨Z631,Z1514,(R u55 Z2606 55),Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z2901,Z3950⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2100,(R Z3118 u128 128),Z4051⟩⟩,⟨⟨Z460,Z1406,Z2315,Z3633⟩,⟨Z695,(R u126 Z1545 126),Z2647,Z3861⟩,⟨(R u87 Z948 87),Z1886,Z2947,(R Z3971 u79 79)⟩,⟨Z1242,(R u34 Z2134 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4072⟩⟩,⟨⟨Z530,Z1433,(R u126 Z2363 126),Z3719⟩,⟨Z778,(R (R Z1656 u95 95) u128 128),Z2699,(R Z3908 u72 72)⟩,⟨(R u82 Z1000 82),(R u103 Z1986 103),Z2994,Z3991⟩,⟨Z1283,(R (R Z2193 u47 47) u59 59),Z3412,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z4136 u112 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u82 Z1332 82),Z2233,Z3498⟩,⟨Z615,Z1490,(R Z2538 u97 97),Z3765⟩,⟨Z815,(R u103 Z1777 103),(R u126 Z2799 126),Z3933⟩,⟨(R u82 Z1107 82),Z2065,Z3087,Z4036⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1390 u95 95),(R Z2275 u112 112),Z3593⟩,⟨Z637,Z1529,Z2623,Z3835⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z3955⟩,⟨Z1200,Z2109,(R Z3123 u128 128),Z4057⟩⟩,⟨⟨Z486,Z1414,(R Z2326 u125 125),Z3641⟩,⟨Z713,Z1617,Z2670,Z3868⟩,⟨(R Z967 u67 67),(R u34 Z1910 34),(R Z2959 u125 125),(R Z3975 u79 79)⟩,⟨Z1260,(R u98 Z2148 98),Z3324,Z4076⟩⟩,⟨⟨Z541,Z1439,(R u126 Z2375 126),Z3730⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),(R u55 Z2716 55),(R Z3913 u72 72)⟩,⟨(R u82 Z1011 82),(R u103 (R u71 Z1993 71) 103),(R u126 Z3003 126),Z3998⟩,⟨Z1288,Z2203,Z3434,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4124 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1303 18),Z2219,Z3462⟩,⟨(R (R Z563 u67 67) u79 79),Z1444,Z2446,Z3741⟩,⟨Z787,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R u87 Z1053 87),Z2011,(R u127 Z3049 127),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3525⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3938⟩,⟨(R u82 Z1115 82),Z2088,Z3099,Z4043⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1395,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z663,(R u126 Z1535 126),Z2634,Z3847⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨(R u87 Z1215 87),(R Z2116 u97 97),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4062⟩⟩,⟨⟨Z498,Z1425,Z2333,Z3661⟩,⟨Z723,Z1643,Z2682,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),(R Z2964 u125 125),Z3983⟩,⟨Z1268,(R u98 Z2160 98),Z3335,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1316 82),Z2223,Z3467⟩,⟨Z590,Z1453,(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨Z791,(R u98 Z1737 98),Z2782,Z3924⟩,⟨Z1076,Z2029,(R u127 Z3056 127),Z4009⟩⟩,⟨⟨⟨(R Z374 u7 7),Z4146,(R Z374 u7 7),(R Z374 u7 7)⟩,Z1370,Z2259,Z3574⟩,⟨Z627,Z1503,Z2594,Z3818⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R u55 Z2869 55),Z3945⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2094,Z3112,Z4047⟩⟩,⟨⟨(R u65 Z452 65),Z1401,Z2304,Z3619⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,(R Z2643 u119 119),Z3858⟩,⟨Z937,(R Z1875 u39 39),Z2940,(R Z3966 u79 79)⟩,⟨(R Z1234 u72 72),(R u34 Z2125 34),(R u126 (R Z3228 u125 125) 126),Z4069⟩⟩,⟨⟨Z522,Z1429,(R Z2355 u62 62),Z3697⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R Z1653 u95 95),Z2693,(R Z3903 u72 72)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R Z2990 u62 62),Z3987⟩,⟨Z1277,Z2170,Z3352,Z4095⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4133 u112 112),Z141,Z141⟩,(R u82 Z1328 82),Z2229,Z3493⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),Z2511,Z3762⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3930⟩,⟨(R u18 Z1087 18),(R u103 Z2043 103),(R u127 Z3063 127),Z4014⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4150,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1382,(R Z2271 u112 112),Z3582⟩,⟨Z632,(R Z1525 u62 62),(R u55 Z2607 55),Z3824⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2904,Z3951⟩,⟨Z1182,Z2102,(R Z3119 u128 128),Z4054⟩⟩,⟨⟨Z472,Z1411,(R Z2323 u125 125),Z3635⟩,⟨Z697,(R u126 Z1546 126),Z2652,Z3863⟩,⟨(R u87 Z950 87),(R u103 Z1892 103),Z2948,(R (R Z3972 u79 79) u112 112)⟩,⟨Z1247,(R u34 Z2135 34),Z3317,Z4073⟩⟩,⟨⟨Z531,Z1436,Z2364,Z3721⟩,⟨Z779,(R (R Z1657 u95 95) u128 128),Z2700,(R (R Z3909 u72 72) u112 112)⟩,⟨(R u82 Z1007 82),(R u103 (R u71 Z1988 71) 103),Z2995,Z3995⟩,⟨Z1285,(R (R Z2195 u47 47) u59 59),Z3417,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z4137 u112 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1337,Z2236,Z3500⟩,⟨Z617,(R Z1494 u95 95),(R Z2539 u97 97),Z3767⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u103 Z1778 103),Z2802,Z3934⟩,⟨(R u82 Z1108 82),Z2067,(R (R Z3092 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1391,Z2276,Z3595⟩,⟨Z638,(R u126 Z1530 126),Z2624,Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨Z1202,(R Z2111 u97 97),(R u126 Z3220 126),Z4058⟩⟩,⟨⟨Z488,Z1420,(R Z2328 u125 125),Z3642⟩,⟨Z718,(R Z1627 u31 31),Z2678,Z3875⟩,⟨(R u18 Z971 18),(R u34 Z1912 34),(R Z2960 u125 125),(R Z3976 u79 79)⟩,⟨Z1262,(R u98 Z2151 98),Z3325,Z4077⟩⟩,⟨⟨Z542,Z1440,(R Z2377 u112 112),Z3733⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),Z2733,(R Z3914 u72 72)⟩,⟨(R u82 Z1012 82),(R u103 (R u71 Z1997 71) 103),(R u126 Z3004 126),(R Z3999 u112 112)⟩,⟨(R u18 Z1293 18),Z2211,Z3439,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
