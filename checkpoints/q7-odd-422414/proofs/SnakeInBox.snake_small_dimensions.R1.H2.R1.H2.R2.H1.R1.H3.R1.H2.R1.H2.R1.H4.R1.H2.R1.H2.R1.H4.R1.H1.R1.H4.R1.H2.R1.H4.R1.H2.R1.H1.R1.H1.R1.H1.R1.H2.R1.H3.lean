import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123156980039726) (lf 141838208024582) (lf 141838208024582)) (lf 15637881001) (lf 5302214667) (lf 132506789224625)) (node (lf 81605370723237347941498886) (lf 91882494582086001678942224) (lf 132506252353737) (lf 3260675)) (node (lf 47832447049751) (lf 828762948696850582) (lf 66526963769417) (lf 3522881)) (node (lf 35736342749201) (lf 96718788228421268288241712) (lf 1892455) (lf 3228021))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 14832771277) (lf 66528305913909)) (node (lf 6420178585566483398790) (lf 132504104607889) (lf 118211795902611) (lf 3522845)) (node (lf 1269787) (lf 136902151184567) (lf 1558297154291384394) (lf 3244369)) (node (lf 123708011454609) (lf 1745101) (lf 66527500755017) (lf 3473791))) (node (node (lf 13624254603) (lf 8707709976289488486540) (lf 113813078204559) (lf 136905641238745)) (node (lf 1204243) (lf 12081062034) (lf 14832836821) (lf 3326247)) (node (lf 86871821664394) (lf 1548349) (lf 14832738461) (lf 3440993)) (node (lf 56628540203047) (lf 127008023109831) (lf 1117024664621220008) (lf 1294366))) (node (node (lf 918828891648401546) (lf 792729753094504590) (lf 53331750363153) (lf 15906611389)) (node (lf 14161240211) (lf 12416622741) (lf 119311441748119) (lf 3326265)) (node (lf 86441664369572614550798350) (lf 532543) (lf 53332287299617) (lf 3506539)) (node (lf 1035923583082487942) (lf 14564270279) (lf 15906480301) (lf 123155772080156)))) (node (node (node (node (lf 9799024774) (lf 105565330604086) (lf 9799024774) (lf 9799024774)) (lf 3154485291) (lf 1679437) (lf 132506722107568)) (node (lf 87420906365063) (lf 106114751783081) (lf 8855446076609906966728) (lf 3350935)) (node (lf 100615985488019) (lf 100617260679318) (lf 123709622509769) (lf 3227973)) (node (lf 53328528777233) (lf 106115557171377) (lf 1612345848116297766) (lf 3252619))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 15906480269) (lf 16443416757)) (node (lf 97316511015053) (lf 8855301943827497320592) (lf 14363025554) (lf 3473695)) (node (lf 2080595987) (lf 864792845495992488) (lf 1810525) (lf 3473751)) (node (lf 1008911880453079184) (lf 56630151028807) (lf 13282196222757367775272) (lf 85771570872336))) (node (node (lf 11476885643) (lf 26941189316623) (lf 114363102445710) (lf 136905574121688)) (node (lf 5570224147) (lf 4094074931) (lf 14832803989) (lf 3440943)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 6510338127) (lf 3539297)) (node (lf 10847144907794660253702) (lf 963883583378350214) (lf 6644391979) (lf 1687630))) (node (node (lf 25839664226315) (lf 1450033) (lf 123709085573325) (lf 778303)) (node (lf 1243039680132456466) (lf 16443154581) (lf 972895731106496662) (lf 3473723)) (node (lf 88521357615247) (lf 516151) (lf 106390194929471084095471648) (lf 3309933)) (node (lf 3825541159) (lf 15638077641) (lf 62129722695761) (lf 95668115193886)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 3154468875) (lf 6241787981) (lf 6644457523)) (node (lf 113811198713999) (lf 132504104607919) (lf 1728595) (lf 3547567)) (node (lf 118208171532423) (lf 66524816023607) (lf 136904298930377) (lf 3211591)) (node (lf 106113677910173) (lf 869298094524989600) (lf 15571148998) (lf 3506553))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 44535523139599) (lf 66528306077753)) (node (lf 114910844559503) (lf 3691421747) (lf 7852433491) (lf 3195173)) (node (lf 253979) (lf 4094058523) (lf 6241820701) (lf 3359067)) (node (lf 1482921) (lf 56630151012359) (lf 132506789404841) (lf 105562780467216))) (node (node (lf 24740957921293) (lf 11142112670088899641358) (lf 44535523155985) (lf 2007277)) (node (lf 10134659219) (lf 7852204085) (lf 48934106587159) (lf 3211569)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 778271) (lf 3457383)) (node (lf 100616656707719) (lf 1646665) (lf 199018181902378) (lf 1966192))) (node (node (lf 43433863553039) (lf 26941189333009) (lf 132505178595529) (lf 8658034753)) (node (lf 116560313360530) (lf 31339772796951) (lf 118211594469526) (lf 3244349)) (node (lf 87971601793174) (lf 4228309023) (lf 123709890896033) (lf 3441009)) (node (lf 11879653543) (lf 15638012041) (lf 70926083956785) (lf 117658348077086)))) (node (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 11678351531) (lf 14027432139) (lf 203416228479026)) (node (lf 96217938911367) (lf 132503030833297) (lf 712787) (lf 3277077)) (node (lf 963857191810515078) (lf 11511308765289750364200) (lf 1117015867454554312) (lf 3440975)) (node (lf 123708011454623) (lf 106115221553312) (lf 1908841) (lf 3359103))) (node (node (node (lf 5033385995) (lf 136354475212896) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 12322848423588720590862) (lf 13872528070710125199448)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 14564368595) (lf 3326245)) (node (lf 87421711769739) (lf 1414164371881738282) (lf 15101305037) (lf 3490139)) (node (lf 30239724216359) (lf 118211393167559) (lf 136905372803241) (lf 126453501706256))) (node (node (lf 112710479126669) (lf 97318524477583) (lf 53331750412305) (lf 1941693)) (node (lf 10403111059) (lf 12685058227) (lf 12617996333166656897046) (lf 3473719)) (node (lf 18144022454287) (lf 12953559197) (lf 1843297) (lf 3342697)) (node (lf 127005338427527) (lf 5973352521) (lf 1639371844329504812) (lf 100066027552796))) (node (node (lf 25840603750407) (lf 62126769446957) (lf 132505178595473) (lf 3162371)) (node (lf 47830836371475) (lf 11437260579116744491030) (lf 53332287348809) (lf 3408193)) (node (lf 1318945) (lf 35738222010401) (lf 123709823778976) (lf 3391859)) (node (lf 12416589993) (lf 5302231115) (lf 13577380161131920359472) (lf 136350046027806))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 614411) (lf 132506990739664)) (node (lf 87420906365067) (lf 106114751783085) (lf 123709085524113) (lf 3285391)) (node (lf 47832446984199) (lf 101167352135846) (lf 12691900403601495457864) (lf 3547567)) (node (lf 53328528793617) (lf 96718788228421268288241696) (lf 57731273252903) (lf 3277173))) (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 15906513101) (lf 1675405039931916340)) (node (lf 7600770206283894702214) (lf 7084346957107568115856) (lf 14363033811) (lf 3359007)) (node (lf 2080612379) (lf 136901614297257) (lf 1558297154291384346) (lf 3359063)) (node (lf 864779649745649808) (lf 14228750536) (lf 66527500754985) (lf 3506559))) (node (node (lf 10403045515) (lf 1433647) (lf 114363102478534) (lf 136905641238713)) (node (lf 5570207763) (lf 12215279762) (lf 16443449557) (lf 3391789)) (node (lf 1286173) (lf 4362575925) (lf 1008927826794610844) (lf 3473761)) (node (lf 56628003266567) (lf 118211393151111) (lf 7315677259) (lf 1425454))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 62127843385361) (lf 134156258083004)) (node (lf 14161436819) (lf 16443187381) (lf 119311441649815) (lf 3359035)) (node (lf 86441664369572614550765582) (lf 4362592311) (lf 106390194929471084095537232) (lf 3539307)) (node (lf 1035927981128999046) (lf 15638012103) (lf 131957301805228) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 113261912113206) (lf 1105927) (lf 1105927)) (lf 368683) (lf 5436448843) (lf 1085497268139327664)) (node (lf 113809185431687) (lf 97318524493969) (lf 8265082710607389065360) (lf 3449251)) (node (lf 118208171532435) (lf 1515577) (lf 136904298930391) (lf 3293509)) (node (lf 53330676293661) (lf 106115557171361) (lf 1612345848116068390) (lf 3375481))) (node (node (node (lf 92368641532038) (lf 136353267253326) (lf 92368641532038) (lf 92368641532038)) (lf 7315267629) (lf 8707854109071898132620) (lf 136355885252788)) (node (lf 88520417992841) (lf 8855301943827497287824) (lf 1744981) (lf 3490079)) (node (lf 2080595987) (lf 1116994424628740264) (lf 6510321749) (lf 3490135)) (node (lf 1008911880453062800) (lf 56630687899719) (lf 13282196226605859799080) (lf 86871082516496))) (node (node (lf 13624369291) (lf 25841409253391) (lf 113813011087502) (lf 136905574121656)) (node (lf 3422773267) (lf 7852171315) (lf 16443416725) (lf 3457327)) (node (lf 8117288054694580748428) (lf 4094009373) (lf 6510338079) (lf 3359079)) (node (lf 10847144912192706764806) (lf 1035941177416278150) (lf 199018853187658) (lf 1753174))) (node (node (lf 17043571204103) (lf 35737416622125) (lf 132505178595533) (lf 210015311609918)) (node (lf 117110136348821) (lf 9002857885867424759956) (lf 118761685926038) (lf 3506491)) (node (lf 88521357582479) (lf 516143) (lf 106390194929471083827036192) (lf 3342701)) (node (lf 3825606697) (lf 14027399305) (lf 62129722695729) (lf 100066161770526)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 352267) (lf 7315529805) (lf 203417436569682)) (node (lf 96217938911371) (lf 132503030849681) (lf 5839167571) (lf 3383707)) (node (lf 118209782210711) (lf 66524816023605) (lf 9150593986187843240136) (lf 3342663)) (node (lf 123705863954589) (lf 106115490054320) (lf 15571148966) (lf 3187075))) (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 43435743043599) (lf 66528305946681)) (node (lf 114910844690577) (lf 3557187603) (lf 6241853525) (lf 3227941)) (node (lf 221203) (lf 4093992987) (lf 6241755165) (lf 3391835)) (node (lf 1482925) (lf 56630687883271) (lf 136904835915977) (lf 113259361976336))) (node (node (lf 86321394720907) (lf 11142112669538808283150) (lf 53331750412361) (lf 2007261)) (node (lf 10403094675) (lf 7852236853) (lf 48934106488855) (lf 3391797)) (node (lf 8117414157133615890572) (lf 12953559221) (lf 6376054863) (lf 3506535)) (node (lf 127005875314855) (lf 5436416071) (lf 1941613) (lf 2031736))) (node (node (lf 25840603750411) (lf 35737416622097) (lf 114912858284177) (lf 8657969249)) (node (lf 116560313417877) (lf 11437260579666835947558) (lf 1777753) (lf 3309885)) (node (lf 87971601793166) (lf 4228243487) (lf 123709622460577) (lf 3457393)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 123155906297886)))) (node (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 11544125578) (lf 14832738507) (lf 2007157)) (node (lf 113810124955783) (lf 106114751733905) (lf 5839151123) (lf 3162391)) (node (lf 963870386419851410) (lf 106115288719541) (lf 6241804363) (lf 3457359)) (node (lf 106113677893777) (lf 178126521466952) (lf 66528037642343) (lf 3383707))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (lf 11879686285) (lf 12322848423038629232654) (lf 13872528070710125199416)) (node (lf 7674638256168252850316) (lf 450611) (lf 14832804051) (lf 3162407)) (node (lf 86871888846994) (lf 1414164371881738266) (lf 123709890863261) (lf 3539291)) (node (lf 56628003282983) (lf 127007486189767) (lf 132506789159081) (lf 131951059927056))) (node (node (lf 112711552868493) (lf 96218744414351) (lf 62127843434513) (lf 1810621)) (node (lf 12013723795) (lf 12148170901) (lf 12617996333166656798742) (lf 3506487)) (node (lf 18144022421519) (lf 12685058205) (lf 53332555800657) (lf 3391851)) (node (lf 127005875298439) (lf 7047094345) (lf 16175177933) (lf 105563585773596))) (node (node (lf 43432789794823) (lf 35737416572945) (lf 132506252353741) (lf 3187075)) (node (lf 47832446984211) (lf 101717107957911) (lf 66526963769431) (lf 3440961)) (node (lf 18144022470673) (lf 35738221944865) (lf 123709555343520) (lf 3424627)) (node (lf 11879653513) (lf 630859) (lf 132507057856721) (lf 100067235512366))))) (node (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 113813212455051) (lf 132506990739632)) (node (lf 96216999387275) (lf 97318524526737) (lf 132505178546321) (lf 3293443)) (node (lf 10256632915856606773254) (lf 101167352135830) (lf 123709622509781) (lf 3178821)) (node (lf 53330676293663) (lf 96718788228421268288176160) (lf 56631493189671) (lf 3309941))) (node (node (node (lf 11208417415) (lf 123159127523406) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 14027432077) (lf 16712114389)) (node (lf 7600842263877932630150) (lf 8855301943827497320616) (lf 117661972979858) (lf 3408159)) (node (lf 2080612379) (lf 136902151184565) (lf 1558297154291318810) (lf 3408215)) (node (lf 1008894837821505680) (lf 1630279) (lf 66528037642313) (lf 3539327))) (node (node (lf 11476787339) (lf 26941189349415) (lf 936862535504150670) (lf 136905641107641)) (node (lf 1812127763) (lf 1482805) (lf 14564368533) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 4362575917) (lf 794719) (lf 3490145)) (node (lf 56628540137479) (lf 127007486173319) (lf 7315677227) (lf 1490998))) (node (node (lf 1171471) (lf 96768768655502) (lf 62128917192721) (lf 1056863)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 118211661586583) (lf 3391803)) (node (lf 86441664369572064459407374) (lf 4362592303) (lf 106389051217826615441096736) (lf 3178861)) (node (lf 1384489) (lf 13490512009) (lf 1974385) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 3154468875) (lf 6241755211) (lf 7852548179)) (node (lf 96217938927759) (lf 132503030849705) (lf 8855378520966094717072) (lf 3482023)) (node (lf 118209782145171) (lf 35737953558581) (lf 136903762043081) (lf 3342661)) (node (lf 53330676293649) (lf 106115557105825) (lf 1612345298024710182) (lf 3424633))) (node (node (node (lf 109962438189190) (lf 123159664394326) (lf 109962438189190) (lf 109962438189190)) (lf 7315365933) (lf 1695823) (lf 2039929)) (node (lf 97317584773263) (lf 8855301943827363070096) (lf 5973385299) (lf 3522847)) (node (lf 2080595979) (lf 1116998273120764072) (lf 6510321741) (lf 3539287)) (node (lf 160532187676712) (lf 56630687948871) (lf 136905372803303) (lf 95667175669776))) (node (node (lf 13624500363) (lf 11142112670088899674150) (lf 1712209) (lf 136905573990584)) (node (lf 5570256915) (lf 4094107701) (lf 9003002018649834406036) (lf 3506479)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 778327) (lf 3408231)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 199018853187626) (lf 1835104))) (node (node (lf 25840603766799) (lf 26941189365777) (lf 114912858316945) (lf 8658034801)) (node (lf 98966516703378) (lf 1499191) (lf 972895731106496662) (lf 3522875)) (node (lf 720663361889681550) (lf 516127) (lf 123709890961617) (lf 3285391)) (node (lf 7046832169) (lf 15638143177) (lf 70926084153393) (lf 105563719991326)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 5436448781) (lf 203417436569650)) (node (lf 113810124955787) (lf 106114751766673) (lf 696403) (lf 3162383)) (node (lf 118209782145159) (lf 66524816023593) (lf 1008925627905638600) (lf 3359055)) (node (lf 106113677910161) (lf 106115490054304) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 5033287691) (lf 126458870415456) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 12322848423588720623686) (lf 70926621024313)) (node (lf 6493974569610265067656) (lf 434227) (lf 5973385237) (lf 3260709)) (node (lf 221195) (lf 3422904347) (lf 15101305045) (lf 3440987)) (node (lf 12081004712) (lf 12027664488512367419398) (lf 136904835915945) (lf 117657408552976))) (node (node (lf 95117487743115) (lf 97318524510375) (lf 44535523123217) (lf 2007229)) (node (lf 12013707411) (lf 93091568025198314593337364) (lf 47834326425623) (lf 3408183)) (node (lf 1302559) (lf 106115557073053) (lf 6376054815) (lf 3539303)) (node (lf 100617059360903) (lf 5973286983) (lf 7584194637) (lf 86871887822876))) (node (node (lf 43432789794827) (lf 62126769446959) (lf 132506252353743) (lf 8657969217)) (node (lf 1237015) (lf 11437260579666835947542) (lf 53332287348821) (lf 3350935)) (node (lf 87971601760398) (lf 1581121) (lf 123709823844560) (lf 3482023)) (node (lf 11342766217) (lf 1663051) (lf 13577380161132188991536) (lf 126454441230366)))) (node (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 11678343306) (lf 15906480331) (lf 8121131093)) (node (lf 113811198697607) (lf 132504104607913) (lf 5839151123) (lf 3277079)) (node (lf 963870385950048390) (lf 136901614297269) (lf 6241804315) (lf 3490127)) (node (lf 123705863938193) (lf 1679561) (lf 62129454243913) (lf 3408255))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 114912858300615) (lf 13872528070710125068344)) (node (lf 7674638256168252850312) (lf 417811) (lf 16443416787) (lf 3211559)) (node (lf 86871888846986) (lf 1414164371881672730) (lf 15101304989) (lf 3318163)) (node (lf 56628540153895) (lf 113812943986823) (lf 1080992019110232232) (lf 136349106503696))) (node (node (lf 112711552966797) (lf 792729753094504590) (lf 62128917192781) (lf 16443613405)) (node (lf 14161207443) (lf 16443154611) (lf 12617996332616565440534) (lf 3522871)) (node (lf 17044242358287) (lf 12684992669) (lf 53332555800609) (lf 3441003)) (node (lf 819750800968704134) (lf 7047159881) (lf 16175177901) (lf 113260167282716))) (node (node (lf 43433863536647) (lf 62126769446953) (lf 123709085556881) (lf 3195139)) (node (lf 30238650327047) (lf 101717107859607) (lf 66526426882121) (lf 3473729)) (node (lf 35736342749213) (lf 35737953509409) (lf 1013430876934635680) (lf 3506547)) (node (lf 15637815465) (lf 647243) (lf 132507057856689) (lf 105564793733166))))) (node (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 3154485291) (lf 13691871370) (lf 132506990543024)) (node (lf 113809185431691) (lf 132503030849709) (lf 132506252353681) (lf 3326211)) (node (lf 10256777044238822162438) (lf 101167352037526) (lf 136903762043093) (lf 3195205)) (node (lf 35736342732817) (lf 96718788228421268019740704) (lf 1612345848116297798) (lf 3342709))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 15906611405) (lf 16712114357)) (node (lf 1187857) (lf 8855234388183685070992) (lf 14228807826) (lf 3440927)) (node (lf 237595) (lf 136902151184553) (lf 1558297153620230170) (lf 3424599)) (node (lf 1008911880453079196) (lf 47834058006599) (lf 66528037642281) (lf 1179664))) (node (node (lf 13624270987) (lf 26941189349391) (lf 114363102478478) (lf 136904835801273)) (node (lf 3422740499) (lf 3825639475) (lf 16443482325) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 4362575901) (lf 6510338135) (lf 3514795)) (node (lf 10846928735012546469894) (lf 127008023044231) (lf 7315480619) (lf 1572928))) (node (node (lf 17043571204107) (lf 96218677297294) (lf 101553901283135817486237712) (lf 1056831)) (node (lf 46732801122323) (lf 16443220149) (lf 118761685926086) (lf 3440955)) (node (lf 88521357615255) (lf 4362592287) (lf 106390194929471084095537184) (lf 3244397)) (node (lf 3288670247) (lf 14564335817) (lf 70926084186217) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 385067) (lf 7315497035) (lf 7852417075)) (node (lf 113810124972175) (lf 106114751783057) (lf 8855446076609772716176) (lf 3514795)) (node (lf 100615985488007) (lf 35737953558569) (lf 136904298930389) (lf 3162439)) (node (lf 88521357631633) (lf 106115288670369) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (lf 90673421238059478307651596) (lf 44535523139655) (lf 66528306077785)) (node (lf 114909770817679) (lf 1466419) (lf 6241820755) (lf 3178789)) (node (lf 2080595979) (lf 4094058539) (lf 6510321693) (lf 3211609)) (node (lf 1417385) (lf 47834057990151) (lf 132506789404873) (lf 100065222246416))) (node (node (lf 15944059559947) (lf 11142112670088899674126) (lf 53331750412365) (lf 136904768684216)) (node (lf 5570453523) (lf 3825639445) (lf 1761367) (lf 3522863)) (node (lf 8117414157133615939724) (lf 11658630518499183001628) (lf 778319) (lf 3424615)) (node (lf 127005338443943) (lf 1035945575865442438) (lf 199018852991018) (lf 1884262))) (node (node (lf 43432789811215) (lf 35737416622121) (lf 123709085573321) (lf 8658034785)) (node (lf 116558702747794) (lf 31339772796967) (lf 118761685827734) (lf 3178813)) (node (lf 720663361889681550) (lf 4228309039) (lf 123709890961569) (lf 3375473)) (node (lf 7046897705) (lf 14564270217) (lf 62129454063665) (lf 113260301500446)))) (node (node (node (node (lf 4765048839) (lf 113262583201856) (lf 4765048839) (lf 4765048839)) (lf 95669055742090) (lf 7315628109) (lf 203417436438578)) (node (lf 113811198697611) (lf 132504104607917) (lf 5704933395) (lf 3244303)) (node (lf 819742003734659206) (lf 11511056563710617616424) (lf 1117012018962530504) (lf 3408207)) (node (lf 123705863954577) (lf 106115489988768) (lf 15503769766) (lf 3416479))) (node (node (node (lf 2885902347) (lf 131956428636256) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 12322848423588720623630) (lf 66527500640313)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 7852499029) (lf 3309861)) (node (lf 87421711769747) (lf 11584834534455200006170) (lf 123709890928797) (lf 3473755)) (node (lf 1368103) (lf 12027736546106405347334) (lf 136905372803273) (lf 123154966773776))) (node (node (lf 95118293082253) (lf 97318524510351) (lf 62128917192783) (lf 1941725)) (node (lf 14161191059) (lf 12416622771) (lf 12617996333166656897094) (lf 3424567)) (node (lf 18144022454295) (lf 12953559213) (lf 6375989279) (lf 3309929)) (node (lf 127005875364007) (lf 7047028807) (lf 7584194605) (lf 95667980976156))) (node (node (lf 43433863536651) (lf 62125695688721) (lf 123709085573265) (lf 8657838145)) (node (lf 30238650327059) (lf 11437260579666835849238) (lf 66526426882133) (lf 3375425)) (node (lf 87421510402190) (lf 35738222010417) (lf 123709823844512) (lf 3506545)) (node (lf 15637749927) (lf 5302231115) (lf 13577380161132188794928) (lf 131951999451166)))) (node (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 13758980237) (lf 8121131061)) (node (lf 113811198828687) (lf 132503030800529) (lf 679955) (lf 3490077)) (node (lf 963870386419851398) (lf 106115288719529) (lf 5570650139) (lf 3539279)) (node (lf 123708011454621) (lf 1745097) (lf 62129454243881) (lf 3441023))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 114912858267791) (lf 13872528070709319761976)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 14295916693) (lf 3309863)) (node (lf 85772310036618) (lf 1414164371210584090) (lf 14832803997) (lf 3375457)) (node (lf 30239724199943) (lf 127008023060679) (lf 1117020816129196200) (lf 1277980))) (node (node (lf 918820095555379338) (lf 96768768688294) (lf 62128917192777) (lf 16443613373)) (node (lf 12013756563) (lf 12685090997) (lf 119311441748167) (lf 3211577)) (node (lf 86441664369572614550798358) (lf 864795044384964764) (lf 70925010313297) (lf 3457387)) (node (lf 1035927981531660455) (lf 14027399367) (lf 132507057627309) (lf 117658213859356))) (node (node (lf 43433863667727) (lf 62126769446929) (lf 132505178579089) (lf 3227907)) (node (lf 47830836371463) (lf 100617327796375) (lf 66526963769429) (lf 3506497)) (node (lf 53328528793629) (lf 96716463925156082222497824) (lf 843875) (lf 3178869)) (node (lf 12416524425) (lf 5302214667) (lf 132507057660081) (lf 113261375242286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21063db82771001 0x210e13b827f0ff9 0x210c3d682750f61 0x115c2a484348f5b) (w 0x21161f383a29087 0x211e22583df088d 0x93a424c7ad0bf1 0x1e6c3a5484b80da)) (q (w 0x1a8e3cd86a28e97 0x1d3c426c78f0d91 0x20d42cd8838909f 0x214e2cd87ce90a3) (w 0x57a42ac79b0ded 0x6141b388578262 0x1c0242cc7f90a8a 0x1e3c3c647018d22))) (q (q (w 0x1e343c7877090b7 0x217e13f838690bb 0x1b12430c3e70a31 0xd8c3fd48638f36) (w 0x1e3c3a0486586ca 0x152c2b5478d8f1a 0x166c31c4867830a 0x21ae00f800890d3)) (q (w 0x1a4e34987990cd5 0x1cfc436c79b0f31 0x21c62b5886f8cd6 0x1b8a439c74b0f15) (w 0x11943dc46e38f36 0x1a343a848759076 0x1ee243cc58d10ef 0x21b43c5487b80da)))) (q (q (q (w 0x21f6434866b10db 0xc12362c8550d89 0xfa42e0487f8616 0x220e0fb85c09103) (w 0x22442c01f0891 0x10644224887808e 0x1dba445c4491113 0xe8a446c7990f36)) (q (w 0x1ab2239c46d08e6 0x4c40b0888f8d22 0x932448c66b0f4a 0x9d41c348938382) (w 0x225e3d1866a912b 0x1ab433586910f49 0x1b2c3ba86a88d5b 0x226e1a387e49133))) (q (q (w 0x78a44ec3a50891 0x227e131826703e2 0xc22450c0f50609 0xdac3fe48a3836e) (w 0x229e0988160914b 0x222c22548a9830a 0x21262cd88489117 0x1fa4455c20f049d)) (q (w 0x6140c087b6915b 0x22c631b85f8915f 0x1cfc3b783870ad6 0x65c0ba48b38dee) (w 0x22de0898176916b 0x16fa45cc31105e5 0x181245dc3e30b1e 0xb245ec6090846))))) (q (q (q (q (w 0xf9c277401b8036 0x11ac1d148bf87be 0x582460c3df0796 0x1b8c37b48c39132) (w 0x231e0cc8174918b 0x1a0e34186b50359 0x12e444446998d32 0x22260eb85928d6b)) (q (w 0x1ff4404881d0b5a 0x15ea464c821103e 0x16dc32448cb88ea 0x233e04f8172919b) (w 0x23463fd809f1015 0x1d12469c3610709 0x1bfe37f88d58e8e 0xe6238dc7750e35))) (q (q (w 0x12042bd48d7853a 0x1fcc33b87ec91b3 0x237633b87cc91b7 0x1d1c38e48df8f8e) (w 0x6d2471c6cd11c3 0x8e414e88e586a6 0x23a61cc839511cf 0x1cc2345c68b0dad)) (q (w 0x23ae39f87318f36 0x1b92476c68f0dd5 0x23c635288ef8f2e 0x22476c8ed0e71) (w 0x23d609b88f38272 0x1c32074c69901d1 0x1ae41cd86998d12 0x14d423783a291ef)))) (q (q (q (w 0x15dc2bd88f98a72 0x23f61e0844291f7 0xe8a3cfc79f0cd5 0x1faa47fc5390a6a) (w 0x1a3436549018576 0x241604a80089207 0x241e412809f1001 0x4ee09e80070275)) (q (w 0x205c09ec4690745 0x242e34786da9213 0x1c9a486c6ab05ee 0x136c35387278f1e) (w 0x1c8e3cd8722921f 0x1fb2488c68b0d4d 0x1e82489c36106da 0x245633586cb0eea))) (q (q (w 0x1a44367491784a2 0x246639387188d9f 0xd5c48dc283072d 0x247e0eb8308923b) (w 0x203c40684fb1029 0x248e391873e9243 0x192a492c68f0d55 0xc4441c492783fa)) (q (w 0x1ac2494c80f1036 0x24ae0d686df0f2a 0x24b634787450ad1 0x6d2497c2890369) (w 0x27c13149318506 0x94434786cc9267 0x1c141cd46ab8d56 0x24de1ab8396926b)))))) (q (q (q (q (q (w 0x1a260d686890d71 0x1ae61cd82cf0e1a 0x24c249cc09302e5 0x1ac40d6493b8512) (w 0x1bfe37f83848d63 0x205a49ec09302ed 0xdbc3fe4905920a 0x250604f8176927f)) (q (w 0x1f424a1c2910725 0x23bc36a49458522 0x25260248008928f 0x1c524a5c5470ad1) (w 0x1e6e39f87158f36 0x120447f494d8872 0x25463cb8732929f 0x19c43fc47258e4a))) (q (q (w 0x11ec2ba49538fda 0x18942db88ff0746 0x255e326864f12ab 0x20ca4acc3c10891) (w 0x19d4410495b8ce2 0x10e43f7495d8cda 0x258638d86a892bf 0x19cc41c49638872)) (q (w 0x19bc41049658cda 0x19c441c49679036 0x20524b3c9670cee 0x24da4b4c80f0cde) (w 0x1ca249bc1b51276 0x136c4b5c58b10ee 0x25be04b844892db 0xe5a36bc84d0dad)))) (q (q (q (w 0x6d4426c357052e 0x23a418f831b12e3 0x22ee0fb88ba91d3 0x1aa438e816312bd) (w 0x1b2c366868d0d1e 0x110c02380a08d1f 0x106c1d146cb8892 0xc0a38ec5790886)) (q (w 0xdb43f4495f85b2 0x1e3c38c497386d6 0x75c4af893a92eb 0x15442a687f092bf) (w 0x25e60eb826692ef 0x112422383cd009a 0x21543cc497b812e 0x1f8a3ccc66b070a))) (q (q (w 0xd943f44855868e 0xdcc3fe47e98fda 0x162a3f4c7e906ce 0x24ac18c47fd8b36) (w 0x94444c81629257 0x2304304497d86e6 0x15041ae815092ff 0x260e25084ea9303)) (q (w 0x181c30283e90b7d 0x261e16e82c0930b 0x26260e6828904c9 0x262e3fa81230fc5) (w 0x58a3d1c7470f45 0x19bc41f498d8d5a 0x18224b2c965106e 0x123a4c7c3e707da))))) (q (q (q (q (w 0x112422583e70832 0x264e34687729323 0x26561cf83a1091d 0x17cc42ec85d0c7d) (w 0x6cc195499790a2 0x9cc1c34999835e 0x26763c7877a9337 0x106420346e78dce)) (q (w 0x2686224844b133f 0xa8a4d1c5d30c09 0x7cc0ef49a583f2 0x269e3c5863e83bf) (w 0x4444d4c10b0011 0x26b622684489357 0xe0a4d7c2310369 0x231419d49b18dee))) (q (q (w 0x1e4c33c49b38706 0x6b400086af136b 0x8461048211136f 0x1de24dcc61d0c79) (w 0x27c3e149bb8f2e 0x26fe1078252937b 0xc024e0c09f0f81 0x24e1c1b7055e)) (q (w 0xf3233cc67b0cf2 0x424004467b87be 0x11224e3c10f138b 0x19ec22349c9804e) (w 0x86a4e5c44b0cf7 0x1e5c36349cd8462 0x992372c6e5139f 0x1f4a4e8c267139a)))) (q (q (q (w 0x231419e49d38622 0x201e107880693ab 0x13a24ebc5450f99 0x11c41d144e9874a) (w 0x276e06c800893b3 0x1632348c6910dd9 0x26c0ba46ed8382 0x277e34686d893bb)) (q (w 0x1bf24f0c59b0c7d 0xd1c4d9468d8d1a 0x1dca37ec6690cca 0x21742fc468d8d1a) (w 0x21764a382f28ee7 0x1fb237ec2bb0df9 0x7c40f049e38622 0x279e04c800893cb))) (q (q (w 0x85c024804502e5 0x18be317861293d3 0x1de24f5c4c30c55 0x1b43db4779939e) (w 0x27b63ba875e939f 0x27be119823904c5 0x1d424f8c1f104c5 0xaec19d475193be)) (q (w 0x27ce10785ce93bf 0x1b543adc7970eb5 0x27de18f839293eb 0x178a4fcc4710891) (w 0x1e3c3ae49fb8bfe 0x184c2e5877b8ef6 0x27fe3bd85d093fb 0xbca500c6910671))))))) (q (q (q (q (q (q (w 0x9a43044a038382 0x281e2ee81b4940b 0x15d2504c19902e1 0x199442f4a0b88ea) (w 0x6643e0485f8cd2 0x201413987ba941b 0x283e1218275100b 0x2782402c7ad1009)) (q (w 0xabc18249e18cca 0xee428283a29423 0xf2a509c4f109d6 0x13c42758a1587c2) (w 0x28660708008942f 0x286e28483b909dd 0xc123c7c78f0e9d 0xf042254a1d8582))) (q (q (w 0x205c2378908943f 0x288602481729213 0x288e012802909e1 0x13ac512c4c10745) (w 0x111a513c421117e 0x26c4824a29813e 0x6cc1564905902e 0x1ad635a84ee9457)) (q (w 0x180c30381fd0b7d 0x28be26183a2945b 0x28c628285090745 0x15e2519c3c309e1) (w 0x14441d14a358326 0x28e61578308946f 0x13ba51dc1af0659 0x12ec1d14a3d9462)))) (q (q (q (w 0xaac0d782a8947f 0xaae2bf881c8553 0xbda520c1f90651 0x1922521c58b0ea2) (w 0x8042de4a458c36 0x193a523c6490c9a 0xab40fc8a4983fa 0x292e1328267042a)) (q (w 0x4f2526c9ed0b9d 0x27c2254a4f88de 0x294e0f981e094a3 0xe5a52ac309060a) (w 0x1f2252bc39905be 0x26d43824a598a9e 0x26da382c39b0002 0x20aa158c2b10572))) (q (q (w 0x286427542b98a9e 0xe540fc832a936b 0x12041d14a19872e 0x2976041817294b7) (w 0x297e2bd84210aed 0x29861ce83a10a2e 0x298e2a7854d1045 0x231a532c5990c95)) (q (w 0xe8a533c17301b2 0x23dc0d64a698906 0xe6411c839491ef 0x15e41f3857694d7) (w 0x29be49d839894db 0x1f2a538c1270fbd 0x7043e74a738a9a 0x29de06e811c94eb))))) (q (q (q (q (w 0x159a53cc3e10791 0x11942b546ff8dfe 0x29f63a3877694f7 0x29fe02180210011) (w 0x2a0632482010c99 0x2a0e27883e109d5 0x1fee3fd806d0f5d 0xc12542c31b1275)) (q (w 0x1e5c3524a87857e 0x68423e85789513 0x19ac436863c9517 0x21be437856690db) (w 0x1484546c9510f39 0xffc3824a8f8cd6 0x142c27543f787ee 0xbd4488816287ff))) (q (q (w 0x2a4e11f81b49523 0x15d42bb819d0919 0x186254ac3a1073e 0x133254bc5d1066a) (w 0x181254cc4e509c6 0xf940164a9b853a 0x7fe0ff801d803a 0x15aa1f2c5ad0c11)) (q (w 0x57a54ec4db1246 0x1cca54fc13106da 0x143c51b47339512 0x296e23d8a5a946f) (w 0x14843af87750e6d 0x6d23afc3fd0ba2 0x73c0048775842a 0x177c1d14a8983b2)))) (q (q (q (w 0x57a550c98f0c0a 0x1efa551c36d0246 0xb2552c7a702f6 0x2fe05f80bb0032) (w 0x99a553c3c109e1 0x8436549f193e2 0x10c2234aa98892 0x23ac2b34aab8096)) (q (w 0x1d1c3be4aad8a46 0x1d123bec7390c26 0x1cbc281474594fa 0x140e1cd87070f2a) (w 0xbd2397c90b0e55 0xc9c0da490b9222 0x2abe22b85f294fb 0x164a487c90f02bd))) (q (q (w 0x15aa558c1d30b62 0xd641ca4ab388a6 0x19ac3d1872a956b 0x19aa55bc4db0f47) (w 0x1c341cd479d8f3a 0x2ae62fd86488e1b 0x2ada395c7470e55 0x5da55bc10106e2)) (q (w 0x1a443d24abb823a 0x2afe335833f157b 0x1e9436ec7030db9 0x13aa560c66b05ea) (w 0x110a561c4e7004e 0x11d4562c4470046 0x2b2636e82f8958f 0x2b2e56183cb09cd)))))) (q (q (q (q (q (w 0x2b362218ac50799 0x15d2567c50b148d 0x940f04ad18a16 0x161a569c303060a) (w 0x23ac2b44ad58f1e 0x2b66080815e95af 0x19aa56dcab90ae9 0x166c2c3488d911a)) (q (w 0x2b7e0fc830695bb 0x193a570c0dd0609 0x2b8e2da859303e6 0x16d4572c1d30b25) (w 0x1c26384839a95cf 0x16442c980290791 0xf161e2859695d3 0x220e2c888830b2d))) (q (q (w 0x1122575c5ad0c91 0x4c419f4aed8042 0x2bc60fb85bc95df 0x13aa579c1310a49) (w 0x1c2c1cd4af58a32 0xe6c34c86c08e17 0x66452f4699838e 0x1e363c686388d83)) (q (w 0x6d257bc50b1595 0x25342b54af98b72 0x1ce63a38738929b 0x54255ecabd0cd5) (w 0x271c0ba4afb80c2 0x2af655e833a95fb 0xe4a3a7c9750e9d 0x2a3429149758682)))) (q (q (q (w 0x13042bd4a8d8cd6 0xeb421a4aff8af2 0x210e1d688429603 0x139a581c0db0011) (w 0x16b43014b058782 0x1fa60d087e8960f 0x2c260b8804302e9 0x10e2585c06f02c1)) (q (w 0x258c0b04b0d874a 0xc84326496380de 0x6e0fa801a961f 0x21a20fac3751009) (w 0x19dc43348058cda 0x21a602e898090cf 0x22e24c0c551153d 0x19cc53d48b986c6))) (q (q (w 0x2a7e1b88ad894f7 0x257a454c54b1151 0x14dc54a495f8712 0x22b64b988ac952b) (w 0x2a72548c3711521 0x19dc37f45478a8e 0x2a762a28aac8dff 0x22ca4b1c55712c5)) (q (w 0x24c52548b38ce2 0x1a1634280009497 0x2343c6870001 0x19fc000467d8cfa) (w 0x634080008cff 0x6b2340c6af0359 0x1adc0d646af8d66 0x8be361822e835b))))) (q (q (q (q (w 0xe6a16ac6d305a9 0x1e94335439b8e0e 0x19ae3d0866a8d67 0xb52117c797045d) (w 0x1d1c34f42d58f2e 0x1a8638186a08d3f 0x1a5235bc7930e1d 0x1e4c34d46958f26)) (q (w 0x1aee3c986ba8d37 0x1ac233ec7950cf9 0x1e541cd46b18f2a 0x1b0e3c487808737) (w 0x1aba33fc7890cfd 0x1e2438446af8f12 0x63b680008da7 0x1c2a342c73d0d09))) (q (q (w 0x1bd437047038e7a 0x1a1e37a86868dc3 0x2a7a37ac42313f5 0xdb445447078aaa) (w 0x1c2e33688488e13 0x2ada387c00312f5 0x13dc381473d8aaa 0xbac0da474789fa)) (q (w 0x113423e870a8edb 0x1e261d284428f03 0x1c5a3c9c3fd1601 0x8e40da479592a2) (w 0x1e861a383828f2f 0x29523d2c4270c0d 0x1bda424c00501ba 0x1a342fb48a98d26)))) (q (q (q (w 0x27ee14e81b492f7 0x58254fc5db1459 0x11c2034aad92c2 0x2b662248443156f) (w 0x19aa3f4c1970fd1 0x3e43434b0193da 0x22589c0ff1623 0xec0a54b1583b6)) (q (w 0xe5a58bc13902e6 0x25443ce4b1986aa 0x34417280f09637 0x52e0b8814b029e) (w 0x11f4172c19d0af1 0x25ec1c24b1d8a76 0x2c7e454838692f7 0x4fa556caad086d))) (q (q (w 0x116c5564b21800a 0x1940b04aad80de 0x2c9608780089647 0x172a43fc2af10fd) (w 0xc2c4ba4b278eb6 0x2ca60f8830292eb 0x57a595c3c709e1 0x1c62596c897124a)) (q (w 0xfda597c613133a 0x1e542904b31893e 0x2cce18583948f2b 0x148459ac7390ea5) (w 0x2cde1fe83ad0b0e 0xe0a53ec32514f9 0xf342244b399152 0x101c59dc0470006)))))))) (q (q (q (q (q (q (q (w 0x6d259fcacd167b 0x3d42774b41852a 0x22404180089687 0x228615788a0968b) (w 0xe9e1d783a707ed 0x1da23abc7030ead 0x27b43944b478e06 0xeb42bf84d70b96)) (q (w 0x5d25a4c49907fa 0x2b140044b4b8112 0xe5411c82a6969b 0xb7c0da4b4f8732) (w 0x1a1c38983b696a3 0x2d4e2d68ae88e27 0x17e25aac49109d5 0x2122346c3870d1a))) (q (q (w 0x2d5e253884981c6 0x14825acc99d0e69 0x34c078477d8efa 0x13c25adc153029e) (w 0x16643014b5d8046 0x1bfe0c586fe96bf 0xe8a547c3fd151d 0x1daa5b0c53f0a82)) (q (w 0x12442734b638d12 0x3742534b65874a 0x16425b3c4ef09ce 0xa841cb4b698b5e) (w 0x2db61df859096d7 0x2dbe1f183df0c05 0x2dc630383e90c09 0x2dce208840d0869)))) (q (q (q (w 0x10d401a800d0d0d 0x3740044b758872 0x2de61ad81b496ef 0x1462595c1151655) (w 0xe942774b7b87c2 0x105c20685ca96fb 0x2e06344875896ff 0x7225c1c2dd0369)) (q (w 0xf8c2c946bf8d7e 0x1a1435f4b858b2e 0x2d7e5af85868d7f 0x13ba37fc3470dfd) (w 0x1bdc1c34b87878e 0x2e2e06f83049713 0x135a5c6ca5b0af1 0x14142bb4b8f875a))) (q (q (w 0xf7c5b34b91971a 0xefc5b34b93873e 0x9a44d14b95873e 0x2e1e0888b869347) (w 0x185a5cbc11109dd 0x24b444b4b99857a 0x2e6e3ab85a8925b 0x7725cec3210725)) (q (w 0x2e7e2c985910052 0xc2418382d70581 0x2e8e08781db1743 0x2e961df850d09dd) (w 0x2e9e18584f30c99 0x5dc27780651619 0x2ea62db83a2961b 0x2eae28685070745))))) (q (q (q (q (w 0x2db25d6c5b30b21 0xf845744b6d8b66 0x10844224baf8b22 0xc7432548458982) (w 0x19405c4bb18c4e 0x1e7c4ce86129767 0x2ede191864e976b 0x6000869d020d)) (q (w 0x189c0da410780f6 0x106420d8ad08d3b 0x2cc624a8b309773 0x2eee2b388eb0a49) (w 0x1e8c5c7c499171d 0x2ef61d085148f47 0x3c40a84bbf873a 0x2f0e00181169783))) (q (q (w 0x2f16047818f02e5 0x16f25e3c0e30011 0xf042c84bc983fa 0x110c1f08acc9797) (w 0x2f3e2bf8586979b 0x1ac43684bd1874a 0x221427742818502 0x189452346d18786)) (q (w 0x12f41d14885873e 0x22c043800897a7 0x16e42d681e08117 0x1864165862297ab) (w 0x18941d142cb8c26 0x2f66443844897af 0x136426b8015076d 0xe7c1dc8b6697b7)))) (q (q (q (w 0x2f7e022844697bb 0xe6c00b87110769 0xe6c3884be18b12 0x2f8e1ab88e48e23) (w 0x2f9613c827d0d11 0x6f62d181bd0b11 0x7722d1c10102c5 0x66c1ca4be78042)) (q (w 0x2fae190839497d3 0x14925f6c41b1449 0x110a5f7c8970e72 0x4342754bf187c6) (w 0x2fd620e860297e7 0x2fde23585ad11fa 0x18224ecc46b13b1 0x2adc2244bf983f2))) (q (q (w 0x144a55bc3c111fa 0x5ca289c39d0742 0x110a5fdc44b0096 0x221e3688449110e) (w 0x28fa5fec2d90f2d 0x1c0c3c24bff8836 0x17cc3a2856a9803 0x300e27d856a8e8b)) (q (w 0xf12602c2130ba1 0x12e425341db83b6 0xf9c4ca8518878b 0x13bc06e8b04980f) (w 0x3645534c098782 0xfb44414c0b81c2 0x1e342b54c0d8b22 0x2eb61dd8bac8f1b)))))) (q (q (q (q (q (w 0xe8a607c1f103b9 0xe842f14c118846 0x18fc2f783869827 0x235442d86f70ad6) (w 0x17be44b879f0d26 0x135a60ac49909b1 0x166c2fc4c178932 0x306e08481709833)) (q (w 0xc0a60ec3e115b1 0xe7460e4c1f855e 0x308e5f183949843 0x23fa612c6270c99) (w 0x15ec2bc8c278a22 0xff43ca87929853 0x30ae47087608f2b 0xcf24fdc29713f5))) (q (q (w 0x109c3014c2d8d22 0x1d442c34c2f8746 0x30c62ee8a7c8ea3 0x28da619c5ad0b21) (w 0x1a143c24c3588d2 0x30e63208602986f 0x5d25a0c29b1681 0x107c0304c3b811e)) (q (w 0x30fe0938522987b 0x13ba620c02516ed 0x30c0744c438786 0x7ac11484b5059e) (w 0x234c0a381450a46 0x1c0435087310706 0x30e1a387490e7e 0x8a420a84b50d71)))) (q (q (q (w 0x3a60a3814503d6 0x222a0a2c28f04c9 0x28cc1e184ef0972 0xb3e2ce870c8453) (w 0x1056094812d0d0d 0x12d6135826f0d01 0x1ae629d85370745 0x104c2ec4c458aea)) (q (w 0x1bfe29786fe988f 0x3126135826f0359 0x303e0108259181d 0x6d2625c52f1539) (w 0x98a626c35106aa 0x2740044c4f850e 0x86c12f4c51812e 0x31560e7859298a7))) (q (q (w 0x5ca62bc85b0c71 0x27c2244c598326 0x149c39284d698b7 0x317e23b857898bb) (w 0xe5258cc2951631 0x19dc44b4c6186a2 0x7ec00e4c6386ce 0x162a0fdc0b70176)) (q (w 0x166c439c63f10e6 0x53c069815298cb 0x319e0fb81e281a7 0x181a634c1cf04bd) (w 0x15440b04c6b8472 0x99a637c12518db 0x21dc5af4c71836e 0x1d743c7858896bf))))) (q (q (q (q (w 0x31d615d861498e7 0x31062738c4109dd 0x31de0d782871309 0x31ca63cc6cf049d) (w 0x27544694c73836e 0x31ee1e284ee93ab 0x227c0f181af0435 0x227c0248c7d93a2)) (q (w 0x267e4cf844898ff 0xc840d54c8194a2 0x321611b81b49907 0x2742643c38f0355) (w 0x1ad42244c898092 0x322e11189b68d6b 0x323614182890d39 0x320a647c1d7060d))) (q (q (w 0x107c0ff85190172 0x101c4e683050742 0x107e1dc843d18fa 0x1340f183c114a1) (w 0x27c132826303e6 0xf04026889e939b 0x2fea63ec449088e 0x7dc0ee4bfb812a)) (q (w 0x111a0eec5910b2e 0x320e4608a2d083a 0x32461a3818711a5 0xf0c51984b909dd) (w 0x325623c87b69927 0x325e13a8273106e 0xce242ec85d0675 0x42c0b846e58dca)))) (q (q (q (w 0x326e1e085969933 0x287264ec3c103b9 0x2e840f081b103e6 0x70c0dd89b6943b) (w 0x328615d8616993f 0x185a388c7110769 0x1b3c1264ca39376 0x329e15d82f2994b)) (q (w 0xf0450f86b5154d 0x12e426f888a8d6b 0x1b16362824c89bf 0x13ba654c1910f8d) (w 0x942655c3ed07c6 0xe2c1944cad80e2 0x32be3268a8105be 0x13c427580231429))) (q (q (w 0x28740108ba0942b 0x1b9637282529963 0x23da659c4f316f9 0x165a65ac61d0c3e) (w 0x47265bc0210046 0x5da65cc003000e 0x6dc60f4cbb938e 0x1b3c348824d0672)) (q (w 0xc0c0878b02983f 0xef44fc4cbd860e 0x32fe2d6859293f3 0xf32660c1b70499) (w 0x130c3254cc388e2 0x15ec29b8a4e998b 0x33262bf85cc998f 0x181a665c3bb11fd))))))) (q (q (q (q (q (q (w 0x6dc51c4a939526 0x333e20d8406999b 0x82402885d7045d 0xf8c1e64209869a) (w 0xd3612081b4845f 0x26da668c3e10799 0x1852027c04f00a2 0x16dc30140518afe)) (q (w 0x33562cb85bc99a7 0x335e038807f0f55 0x335c3f7806d0f65 0x336e1d6843899b3) (w 0x17e266ec4570f65 0x24fc4044cdf88b6 0x115c3a2486590ca 0x70448b47458ce6))) (q (q (w 0x24fe08084d8922f 0x206c3f681830f61 0x280e50187c299c3 0x338e3f781230fb9) (w 0x33963fb81230fc9 0x2aba673c4650f4d 0x28043594aaf8ce6 0x14bc56b85249403)) (q (w 0x5d2674c6690cce 0x29fc12f4ceb8132 0x126454e4a7f84c6 0x33b625d84a6953b) (w 0x33be1fe845919d1 0x33ba4f3c09313cd 0x27c0f04cef824e 0x75c4524cf18042)))) (q (q (q (w 0x33d61b4880899e7 0x2e141e44cf399e6 0x20741d6881899ef 0x7e40f9825e99f3) (w 0x33f61d2859699f7 0xc22644cc8904cd 0x177463b4cff81be 0x116423288289a03)) (q (w 0x8c41cb8cf29a07 0xd8410b8a550466 0x37c184816904b6 0x1f0a10bc1130012) (w 0x2654514423186d6 0x231c4c28519083e 0x9540ba81f30642 0x44c18481d70796))) (q (q (w 0xcb220fc23707c2 0x107c679c1ab0a16 0x44c184817503e6 0x11b45d5441f8366) (w 0x107c0ca80b9065a 0x7fc0f981b3046a 0x75c1e5825502ea 0x7fe1f081130612)) (q (w 0x86a11ac31b0369 0x13ac09b823103fe 0x37c10b80e109e2 0x320a0ffc1130012) (w 0xa4c6438a130a0a 0x13c427583e10796 0x85c632881e842f 0x20740da831d1042))))) (q (q (q (q (w 0x4dc185866706c2 0x13ac27981f3036e 0x75c07084f1074a 0x5d41c780df0612) (w 0xa1467942178226 0x98c1c782170366 0x37c18481f3026e 0x7fc00480e109d6)) (q (w 0x15aa0ffc11302ea 0x19a43338a7b19ba 0x7fe0ff8230842f 0x107e50a81d70149) (w 0x8c2632caa719e1 0x7cc6328a1503ae 0x38406f830903fe 0x312a0ffc1130012))) (q (q (w 0xd843e34c658cce 0x321e25c85189907 0x1f943ee859b0e89 0x319466ec7e70fc6) (w 0x115c4154cf18cd2 0x1cfc2c585690b36 0x148c39b873110ee 0x341629786690cce)) (q (w 0xe3c02482630461 0x7fc02181751906 0x28a450b41ff8226 0x342608981d71a0f) (w 0x1922452c3611149 0x32ac2ba8d0b8ca6 0x343627783cb1726 0x33ce19681ab19e6)))) (q (q (q (w 0x1822687ccab0b7d 0x11644a64d1194b6 0x1efa4a6c6690cce 0x15a46548d138a5e) (w 0x116458687150e7e 0x5c40bc86690cce 0x1d3c5864ca98226 0x20dc2cd845b0b16)) (q (w 0x206c19086091072 0xe943348ca9106a 0x38c18481b709de 0x32a63e4811309d6) (w 0x1ea43dd81271a09 0x1ee40c883210c12 0x32ac65487b10f6e 0x75c12c83cb1726))) (q (q (w 0x38c1d28309036e 0x5e427584ef0922 0x2404f808d02e2 0xd8408988b70126) (w 0x12440938c649953 0x130c26086629a0b 0xf8412f8519046e 0x6d468284f1083e)) (q (w 0xc7c1c7838b0f52 0x1edc0c883210636 0x2340b881790f62 0x44c45b8093013e) (w 0x7fc65484f306c2 0x130411b86629a0b 0x27ac28c81b504be 0xc8418f838f0716)))))) (q (q (q (q (q (w 0xe941f0894d102e 0xc2416b80e309e2 0x3456279817903ae 0x174c678812719b9) (w 0x182402f81b50482 0x19a40c8831b0716 0x21841ce87c702f2 0xd840b885191a1e)) (q (w 0x7cc250849109e6 0x22dc50a80e30612 0x21a41d14cdd8226 0xc7428681ab036a) (w 0x96c12c8cdd0642 0x38c06b830903e6 0x19468a8a150942 0x27c046811302e2))) (q (q (w 0x35e1b088b70126 0x20dc2e9845b132d 0x96c02f86090482 0x14644308309073a) (w 0x285468784a101c6 0x2094279830b0cce 0xc6c0da83211072 0x122c303425b863e)) (q (w 0x164c28c85c10742 0x38c11b84f107c2 0x96c0eb830904be 0xc7c1c7838b036a) (w 0x206c0c883210636 0x5c46548d0501ae 0x24c004809f011a 0xd8408981ff116e)))) (q (q (q (w 0xcb4100859281af 0x96e0eb830905ae 0x1c5428cc3fd086d 0x116c2cd863f0f16) (w 0x9646878d11103e 0x2074071830903e6 0x142c410825b142a 0x19a433384f30a0a)) (q (w 0x27c40b80650616 0x66445b808d0f62 0x21861b0811302e2 0x166c39b88770b15) (w 0x3444294881f0a46 0x49c1b086690aea 0x208418e8cf2932f 0xf2c5c98cab132e))) (q (q (w 0x7cc0eb8259103a 0x38c1d28309036e 0x13ac27784910942 0x64c0cc87db10c2) (w 0x24c004836101ae 0x5c445b808d013e 0x35e118811303fe 0xcb40ea82d70611)) (q (w 0x26413241ff914a 0x7e40f988a510c3 0x21843e14997863e 0x265c0ff838f06d6) (w 0x8c2430c0d70226 0x35c43081750132 0x75411848618226 0x2742430c0d710c2))))) (q (q (q (q (w 0xc8445281d50132 0x35e06b800310c2 0x33d2430c38f0651 0xda43e2499786c2) (w 0x10d206bc0d71953 0x4dc64c4cdd87fa 0x15e421281529933 0x2640bb4cf18a76)) (q (w 0x2a041944cf38222 0x34160ea830899eb 0x1f1a688c1d504cd 0x2940bb4d1586ca) (w 0x2bd268ccb031a2f 0x2bd61ce83a1094e 0x150a68dc31f0469 0x7e44d74d1d8982))) (q (q (w 0x34862bf88109a3f 0xe5a691c3710f81 0xc9c1cc4d2584ae 0x13ac56181169a4f) (w 0x34a623e8a68822f 0x34ae00f802504c9 0x2bc2696c2870369 0x34be325864d07da)) (q (w 0x15a2698c3a10915 0x11410d4d3388ae 0x7cc0d78cfb04ca 0x166c2fa4cfb83f2) (w 0x10d269bc2751a6b 0x181269cc4d71232 0x238421b4d3b8b5a 0x34f62a783fd112e)))) (q (q (q (w 0x94269fca5b0ae9 0x2b6c331468f8d1e 0xb7c3254adb91fe 0x14926a0c6270cc6) (w 0x12141d14d4387fa 0x351625e8a4e890b 0x129c5b380050795 0x8041f685c09a8f)) (q (w 0x83c2e64d498c8e 0x35362da85929a97 0xe8a6a7c8e304a1 0x12c0a04d518b66) (w 0x11dc04884469aa7 0xf3420d8ad89aab 0xd743314d57959a 0x21e43354d5996c2))) (q (q (w 0x49c5f748798afe 0x126461f4bef86d6 0x35760148c409ab7 0x9761cc82fd04b9) (w 0x9726afc9c7118d 0xd4c1ca425d842a 0xc843274d618636 0x35966b081b49ac7)) (q (w 0x359e1ca83990472 0x6d4463828304b9 0xc6c49b425d8126 0x32a46b3cd671ad3) (w 0xe6417387969ad7 0x35b6190864d072a 0x1f4c6b7c4fb0f99 0x35ce18f83989ae3))))))))) (q (q (q (q (q (q (q (q (w 0x32a46b58d758512 0x42467f8c1a9ad7 0xd846b587c699ff 0x35de07182c09ad7) (w 0x26ec0284d7985ba 0x205c1d6858b0e9a 0x261c06f8177013e 0xabc0db81d7103a)) (q (w 0x244c1b08305060e 0xbfc13340518c36 0x43c0848009042a 0x194c3264d7b9226) (w 0x16f430082629afb 0x35f42ba4d7f87d2 0x35ec18181d71afe 0x240b581b5042a))) (q (q (w 0x1664028810f0212 0x244c40c864d0c9e 0x146326862706c2 0x7342dc8a4b1979) (w 0x244c0cb864f00a2 0xe7c1d0848c80a3 0x126459787929af7 0x1134484857f0cd2)) (q (w 0x186c32986250aea 0x24261b0881d1032 0xfd41fe8a51102d 0x16243a987390a4e) (w 0x19a42bf81270932 0x8bc597c91306c2 0x206448486490b32 0x244c0c987db1042)))) (q (q (q (w 0x24261b0881d036e 0x12409f81910281 0x1f2a6bec0e114fe 0x360e1908d819ae2) (w 0x12409f80df060a 0x5a40b3826309d6 0x35f427981910332 0x2b5c61f4d7d8f82)) (q (w 0x1f9c41c852f08ca 0xf2a56bc6690cce 0x129c1cf89951452 0x35c43e584eb09de) (w 0x4fc4c3804b161e 0xc140eb81d501be 0x6440cc8167060e 0xe3c14884f30f82))) (q (q (w 0xdb46548d6b1afa 0x1e9a0b3c0a71906 0xdb46be8167051e 0x59e6418d6b1952) (w 0x360a6b8c2dd0605 0x3842754d7d81ae 0x361608680089b07 0x2b2a6c3c4eb1586)) (q (w 0x1f026c4c4e707c6 0x24c5e34d8b86da 0x22dc67984eb060a 0x19541c94bc78226) (w 0x2c3c0bb830704b2 0x1954498839299e7 0xd5c0da49318c4e 0xc0c0e689309b1b))))) (q (q (q (q (w 0x2c3c6798109130e 0x59c6be8bc71b02 0x32a46418d6b0332 0xd5c1c9416789e6) (w 0x11412f49318506 0xc0c06d82c0930f 0x11342ba4bc7860e 0x35f62f186629ad7)) (q (w 0x149a6c7c3a10a6a 0x59c3e04b6596ca 0x59e1b587c306da 0x99263ec09718f9) (w 0x121c66c4987930e 0x7dc1324d9188ea 0x35fc2244d9383fa 0x8f43314d7f845e))) (q (q (w 0x284c25e82ad13de 0x11a42b88a4f118e 0x27c0ba80b308ea 0xe7420388469427) (w 0x1494475894a9b2b 0x294422483f5089a 0x36024a5c54d013e 0x1fca6cbc4f30c9e)) (q (w 0x22be45787ab031a 0x366640984571015 0x366e2bc8505149d 0x1a1a6ceca310af5) (w 0x1bd26cfc70d00e6 0x38467646f5847a 0x30f60208c3c99db 0x1f2a457c8af19c1)))) (q (q (q (w 0x15445794ce19ade 0x35be2388cd295e7 0x305249fc555127d 0x4546824c158a9a) (w 0x1e4e2a787929a0b 0x2e4a585c5571615 0x15444534b9387ce 0x2e3e2a78b8e914f)) (q (w 0x168a610c3e71841 0x152c63145558aaa 0x1d162a487448b47 0x34da631c6731a65) (w 0x145d14d338cda 0x1e8e2a787a29747 0x273237fc3610dfd 0xc63e49cd8006))) (q (q (w 0x33be0c48cee98fb 0x1d7a43ec66d10f9 0x155c556475f8a9e 0x31762a68c5c955b) (w 0x1e3269bc5531a71 0x8420f478d8cde 0x2cde2a98b36883f 0x30a60fc36b183d)) (q (w 0x1408f40c382ce 0xdb4453411b8236 0x229e2a68c16823f 0x155260bc50d17b9) (w 0x1524631455586e2 0x1bfe2a286fe98c7 0x1e52547c54f151d 0x27c64047958aa6)))))) (q (q (q (q (q (w 0x2d262a98b489903 0x30a69cc9f11afd 0xd1c3cc40c3824e 0x368611b85e29aff) (w 0x368e33f86970101 0x2d726d2c04b080d 0x7545d04b5d803e 0x36a601281749b4f)) (q (w 0x6d26d5c22d11ed 0x19641a986051b26 0x49c54e4dad93de 0x162254ec1670cce) (w 0xc5904daf8afe 0x23da6d8c1771643 0xc6c5034db38baa 0xe4a6dacca9063e))) (q (q (w 0x11343038db50cb2 0x7340498c529b6b 0xd4c1c94db79312 0x6d46ddc31b1b73) (w 0x36de2ee8db71b7b 0x36fe3d484590fb9 0x1346e0c2370435 0x27c51482631b87)) (q (w 0x97c4c38dc09b8b 0x371e18d83929b83 0x20626e4ca37161d 0x59c18280d71692) (w 0xafc4898ca906c2 0x205c65480090212 0x20626e5c91306c2 0x12445b83cf165e)))) (q (q (q (w 0x6dc489809304c6 0x32a40eb881d03aa 0x16fa1e7c361114a 0x1824614857b131e) (w 0x372c1e787da965f 0x37142e98b2f0326 0x207430485991226 0x17740e681b503ae)) (q (w 0x11343038dc103aa 0xd846da88a51952 0x2e41f8801a879f 0x234131821b007e) (w 0xf3c40d84590f62 0x37146e085dd102e 0x11341b086070c12 0x6e6da88a51226))) (q (q (w 0x9921e7c109150d 0x1e4a543c065036e 0x1d4c40b8b2f91c2 0x166411785891902) (w 0x15fc302881d099e 0x9940db8007000a 0x75c10d8237103a 0x6c1b0826504c6)) (q (w 0x32a44898007114a 0x16646e086049b6b 0x15fc2c68587036e 0x19421c87190f1e) (w 0x27c40b83ad0036 0xd8445289131b6a 0x37161b0881d0cd2 0x75c67bccf70b2d))))) (q (q (q (q (w 0x133c6da809f1b8a 0x32a44898005114a 0x5dc04f8a169b6b 0x32f407180df03ae) (w 0x36d440c80d7060a 0xd8400280070212 0x36d645289131952 0x1e4a6e2c1771225)) (q (w 0x3d426d87290e36 0x59c33483ad1b8a 0x20640eb881d0036 0x7540048049116e) (w 0x279c654826304ca 0xd8448988a51b6a 0x28a46618a508037 0x330c00d88169987))) (q (q (w 0x24024804d116e 0x99413181d703aa 0x244c4528db513ce 0xe4a00dcca906c2) (w 0x99400d82fd1b5a 0x33bc3f14cc39952 0xc126d6c8350f72 0x6d41c98db585b2)) (q (w 0x98c10a8cc31a36 0x330e00d8ca91312 0x8dc4f78b9d1309 0x9940eb898904c6) (w 0x32a46618cba9b8b 0xf3c0da4cc38462 0x26240048d1b1b97 0x9940ea801b1b8a)))) (q (q (q (w 0x330c13180491952 0x240718a169313 0xb02661c0d7060a 0x124450b4dc581be) (w 0x26264c482309b9b 0x2f1c160800503c1 0x36d26e8c2d91b9f 0xc6c52b839302d6)) (q (w 0x36d600d89891952 0x122c6618bbd19e5 0xe640cc816902d6 0x2dc40eb85bf0642) (w 0x8cc11f825f0c0a 0x26404f8ca91526 0x6d44c4808d0126 0x165a549c01b1b6a))) (q (q (w 0x31dc1e48bbd83ae 0x35c1908db716e2 0x36d40da8a930726 0x26404f801b1952) (w 0x5ac1834a939312 0x2a4c18f81cd0732 0x8c400d89891952 0x262621f85968037)) (q (w 0x13ba00dc01b1b15 0x7344c24a938796 0x7c1834c7783ae 0xc1c1818b0319e7) (w 0x36de13289871b6b 0x34ba6e9c1371835 0xb746e24dd583ae 0x28826e2c177060a))))))) (q (q (q (q (q (q (w 0x4242a3800902f2 0x32a40b3866701ea 0x151e1b088191226 0x3204510cd950799) (w 0x37665d881b49baf 0x37540e682e71b19 0xc845ce82311b6e 0x36de654801b1906)) (q (w 0xc1a54ec52f1539 0x252453f4ddb9baa 0xc1418380df03aa 0x25ac5c7494981ae) (w 0x12453f496b875a 0x25b6334896c9bbb 0x17062c98b850b81 0x6c1838ddf863e))) (q (q (w 0x37866548c831b6e 0x7c5818ddf0605 0x32a413289871bc2 0x377e6418db70036) (w 0x116c21c83ad1059 0x5e410b87b7120e 0xb0406f8a09072e 0x59c1b5866905f6)) (q (w 0x320c654831b00ca 0x271c184421781ae 0x1e4438a88d5042e 0x199c2cd863f0f16) (w 0x85e1858ca902ce 0x28241cb81911b59 0x209c084830901be 0x320c65482170012)))) (q (q (q (w 0x253210bcdb70fa6 0x28241cb883702f2 0x4241d6830901be 0x2441488311076) (w 0x27c06b82170f76 0x8cc6c5808d0132 0x320c00d8ca902ce 0x99403289871bbe)) (q (w 0x320c6548d1b04be 0x261c1328ca91b6a 0x1ac436f8316842f 0x17e416881eb0456) (w 0x1eaa17dc63f0be6 0x306a18bc7f30342 0x5ca36fc1091716 0xe6464147918272))) (q (q (w 0x320c0e68d68929b 0x25366548217129a 0x21ca6b4c3571a35 0x28942bd48738cce) (w 0x20b26daca610af2 0x25044a48ddf914e 0x243a981090e56 0x98c1d2804d0b16)) (q (w 0x20944838c5b1452 0x214441a87b708b6 0x6dc6db816706d6 0x32a410b81d703aa) (w 0x253464181950332 0x14bc2b34de1889a 0xe942c5875311aa 0x1ecc3d4859b18b6))))) (q (q (q (q (w 0x21d422b84650f7a 0x59c33486671bc2 0x75c0db8db70036 0x6440bc8ca9042e) (w 0x11344a68c83032a 0x25044a48a209bc3 0x1346f1c0090212 0x27c62d8a2904c6)) (q (w 0x378441b87bb1a06 0x75c0ea801b089a 0x6540cc8ca9042e 0x19ea6f0c94d1906) (w 0x14bc674894b07ea 0x250409089491062 0x19ee0848667013e 0x19ec4a5ccef1051))) (q (q (w 0x32a410b81d703aa 0x6543dd81910fca 0x6c6418199106e 0x19ee6f0894d02f2) (w 0x252e3dd894b106d 0x112c42388b70799 0x98c677c04d0092 0x19ec00480931296)) (q (w 0x75c0ea801b0fca 0x6440cc8ca9042e 0x6e4a68c83032a 0x27c1318cef1bc5) (w 0x32a410b81d503ae 0x27c1318cef1902 0x32a410b81d703aa 0x4240038cc28cf7)))) (q (q (q (w 0x32062cd8dae9297 0x320c0cc8a9d0f99 0x252c3e5894d02f2 0x32a410b81d703aa) (w 0x31ec50b494b8cf6 0x330e0eb81d50226 0x1d044c9885b05f5 0x199c2b5878d0e86)) (q (w 0xda41b081670cd2 0xe7c25342fb8b36 0x44c50b8cc30796 0xda60eb81d5105a) (w 0x24c0898949116d 0x75c0ea8009105e 0x2b5a3a0cca9042e 0x1ef40898a170922))) (q (q (w 0xda43a082fb1066 0x85c0eb81d51b6e 0x6440cc81791952 0x37844a68c83032a) (w 0xbee4a5867b0036 0x214441a896b1049 0x6dc0b382fb153a 0x85c0bc8db703ae)) (q (w 0x66433d801b1952 0x6443df894d1906 0x15d200dc94d1906 0xe7c1d084bb091a) (w 0xbee01a8684842f 0x1f0c1b6801b0f81 0x35a41cb401b86d6 0x1af40e343698732)))))) (q (q (q (q (q (w 0x1d060c88ab48cf7 0x31822d4cb810b51 0x26c4fc478d8322 0x5d40258b249293) (w 0x754004494b82e6 0x14bc5dd494d997a 0x63c3ed896b824e 0x199c1e7894b02f2)) (q (w 0x23465481670cd2 0xa2c14281b51226 0xfd41b0801b0462 0x250417e8266956b) (w 0x2c965148aab009a 0x244c654810f03fd 0x20742cd887283ff 0x424184825b036e))) (q (q (w 0x32a40b381ff0012 0x208418589130462 0xc7416b8b2506c2 0xa140da808d1952) (w 0x316c1d2801b0516 0x28a455a89130462 0xd8448987b1102e 0x25ac3d441ff8462)) (q (w 0x372c4a581790322 0x32a40b386690cce 0x1ecc04f82890506 0x8c400d828f0f56) (w 0x2bf212dc3f506da 0x28a412d838f164a 0xa3c3d587b3013e 0xdb4232845703fe)))) (q (q (q (w 0x1134118801b1952 0x279c12c8cfe83ff 0x1edc3d881991abe 0x240cc8cfe84b7) (w 0x21ce04c890704b2 0xe3c4b5cdcb1299 0xa2443989c702ea 0x18b448448738506)) (q (w 0xf340d983e1065a 0x7cc06b81d7055a 0x1406f83050612 0x5d44a08193027e) (w 0x206c04f8c5b138e 0x96c22d8873102e 0x6c654836106d6 0x7fc22685e50462))) (q (q (w 0x206c0cb8afc84b7 0xd8412d828f011a 0x7fc118801b1952 0xb41f7857a84b7) (w 0x116c3d8828b016e 0x12c01e8a29102e 0x24c001844d02e6 0x166c327882086d7)) (q (w 0x34e40db83e112da 0x3d440c870f103a 0x250445b897904ce 0x2c9455583a5009a) (w 0x116c40b8c5b1452 0x206c1b581970f62 0x6c654836102ce 0x24c00181ff089a))))) (q (q (q (q (w 0xb9c325436b8462 0x6646b0825c90e7 0x96c1b582891952 0x214212ec01b0462) (w 0x6dc1f0896d1ac6 0x20b43878d39106a 0x22dc4bc826701ea 0x2aac1d2804d1282)) (q (w 0x116c4128c5b1452 0xdac147825d0f6e 0x59c12d80030126 0x1134118801b1952) (w 0x116c41241ff83fe 0x23445a425b8f6e 0xdb40ff87c084bb 0x192c16e830483ff))) (q (q (w 0xdb662b877086d7 0x1dc6118893b0035 0x59c333836d0bf1 0xdb60ff801b04d2) (w 0x9a40b386670ee5 0x20723b9c1ff0036 0x2a143e34909950a 0x8c400d8ca906c2)) (q (w 0x2a160848b8a92db 0x2ad64a689c71282 0x4e450980b30355 0x44c45b81751556) (w 0x27c0018cef13e2 0x26443274a13956a 0x362c118809f0bca 0x193a57ec01b0166)))) (q (q (q (w 0x10f621e8afd0ae6 0x2b6459d83e10c9d 0x34e44a58405087a 0x1c6778a131396) (w 0x205c04f8ab50006 0x362c118801b1952 0x126469b443d86c2 0xff40ff8167075a)) (q (w 0x285c6bc8dd49297 0x44c182830703aa 0x362c2f282311952 0x284c4a588189427) (w 0xd842c0843d085a 0x75c2168cf6887b 0x1424a5c2311952 0xe942a3881b0ae6))) (q (q (w 0x205c514844b02e6 0x25e402680491296 0x32f408781130126 0x10f440e81d7191e) (w 0x7fc1188ca906c2 0x4240bb40519b16 0xd840288820887b 0x25ac654405192da)) (q (w 0xa24141896d1b16 0x151e00d823100a2 0x145417381990729 0x44c6b1864b0986) (w 0x25ae60a882c9297 0x284e0bc81990ad6 0x1ddc1ca872311aa 0x16f42fc895f0ede)))))))) (q (q (q (q (q (q (q (w 0x19a4333894b0b32 0x3d40ff826902ce 0xa0c0da8d8b0226 0x1444b6801b0512) (w 0x252e65482310bca 0x264c2fc85991761 0x199c2b5874312bf 0x7fc13481670cd2)) (q (w 0xa0c14481b51952 0x1440bc801b0462 0x25ac4af8728956b 0x59c3338199156a) (w 0x44c07a81ff04d2 0xa2414181b51952 0x362c028801b0462 0xe541f6887292bf))) (q (q (w 0x6d44a5895f1ada 0xa24141896d1952 0x1f4c00d823100a2 0x342460384ea9297) (w 0x49c674883307ea 0x2b5c3f384910932 0x7fc2f281790322 0xa3c3de83070006)) (q (w 0x362c04988c71072 0x6c11880510a8e 0xe544b68ca91296 0xa2414181b505b2) (w 0xc14118801b00a2 0x151e4b68ca91296 0xc142a38b831ba9 0xa0c144894b060e)))) (q (q (q (w 0x6c654896d00a2 0x36ba028c5e50462 0x20d42fc876f0e96 0x6c134866710a2) (w 0x151e028862d03fe 0x12443318a271a11 0x1f8c54e8c65105e 0x17e42fb859b0ba6)) (q (w 0x151c2b587431326 0x5e40bb81210096 0x6dc16e82d9072a 0x1e346478307060a) (w 0x59c33486670636 0x7fc00d82691952 0x24c463800300a2 0xa0c0da8d8b0462))) (q (q (w 0x151e00d82310512 0x1dc418d83cf1299 0x8c46c58ca90a8e 0x1d0e1fe85268a8f) (w 0x16222a3c5471905 0x13643a581b70c1a 0x151c07a876f0e46 0x1441b681670cd2)) (q (w 0x32a411881d70f9e 0x8c40eb805110a6 0x214c2fc436d9952 0x7fc134866706da) (w 0x8c400d81d700a2 0x151c08987cb1952 0xe521b6cd8b1952 0x59c33482d91426))))) (q (q (q (q (w 0x362c2a3811301ea 0x23543b787231906 0x6c13485f90eee 0xc2c181866703fe) (w 0xdb465480510ee6 0x320c1448283036a 0x36b20b3c01b0462 0xa3c3c683950332)) (q (w 0xa2414181b505b2 0x6c48483031906 0x99c677882706c2 0x43c004809306da) (w 0x362c11885470212 0x1440b3859b1952 0x320c144836d0b82 0x6c2f280510c5a))) (q (q (w 0x265428a40518462 0x33dc3008a2882cf 0xff42e841ff8b26 0x151e226879286db) (w 0x320a3b8c1390355 0x14400d8231128a 0x14625e84ea8037 0x9944c3801f0145)) (q (w 0xfc61f8802c8463 0x1f023b9c0910171 0xa744fb477786e6 0x2426013811890a7) (w 0xbaa02fc05f0481 0xa241c9494581de 0xfa45f8494b864e 0x166c31d494d8b7a)))) (q (q (q (w 0x25ae14781a492bf 0xc1a4b6c29304c5 0x2f943864995804e 0x284e285811893ef) (w 0x2254ec4e30231 0x289255ac0db1a56 0x289627584f107c2 0x193256bcd051b09)) (q (w 0x33ca57ec6250982 0xf9c3274b258042 0x2c940044b8187d2 0x2e2e4dd86149707) (w 0x2cda5ddc2770f55 0x4341824bf18932 0x315e1448c68980f 0x323a632c3ad0fdd))) (q (q (w 0x1340ff4c698226 0x27c4bc826513a2 0x7fe5d181d719ee 0x221a654c2bb05e9) (w 0x221e27784e701ba 0x330e44b88e10875 0x1932674cc090011 0x5ac2774cef8652)) (q (w 0xee428488fb0892 0x29cc2a887c111fe 0x29644eb88f913ae 0x33ce037889091f3) (w 0x341641381c11015 0x932684c29d0725 0x49c19f4d2b841e 0x36bc3f1820f0576)))))) (q (q (q (q (q (w 0x1b1c36488ef0f1e 0x16226afc36f1a56 0x6c2bf8d2b109e 0x327a6afcd5f1022) (w 0x22ac0a380690696 0x13c00d86cf0d42 0x1c42027c1bb0386 0x126424a83fd08c2)) (q (w 0x30fc29285650b0e 0x13c39d87490eaa 0x2044093857f0386 0x275c40787d90f5e) (w 0x1c42238826809f 0x1ba448188ab00ca 0x84415d8127067e 0x6fc0dc87e30f72))) (q (q (w 0x357c027836f0382 0x51e15f8302809f 0x84616189450369 0x3040da82c5009d) (w 0x1f0c27981790422 0x6d45ea8146809f 0x32f40d24211800a 0x1a86355811e8acb)) (q (w 0x1a82355c57f17e1 0x5dc00d87c119b2 0x2c942b281b7004a 0x5e41508269158a) (w 0x13c108813f0012 0x18042cc852904d2 0x10245b08bed0b5a 0x2bf432585b70746)))) (q (q (q (w 0x1f0c68482a1052e 0xe54331864d0ade 0x692027c9430726 0x84650e85150226) (w 0x6d410882c31289 0x2d840278003000e 0x19342db85ad0ade 0xe543318afd0c96)) (q (w 0x34241c982a1052e 0x17f4325404f9286 0x1852027c393009e 0xaec2bf8d4b0ef6) (w 0x15962d68b9e8423 0x1a8630a87790499 0xa5c684869d009d 0x1d565f1804f8726))) (q (q (w 0x16e4325865f1535 0x2092027c755009e 0x1954325465f87fa 0x1de6618804e8eab) (w 0x191c3bdc8ff0aed 0xe241c586050b6e 0x191c56d4945809e 0x180a57ec6430b6e)) (q (w 0x2fc632486630ada 0x194c302838f0aed 0x251457e8bf10c8a 0x197469f4945809e) (w 0x176c51b86490c4a 0xe2c2be4afd928a 0x16dc2fd8adb11fe 0x176c51b8afd0c86))))) (q (q (q (q (w 0xbca4a2c04f128a 0x15fc0e08d4b13ea 0x1d5a4fac2bb06de 0x7b42d5840f0962) (w 0x174430c861507ae 0x27d412685890b1a 0x21dc481857f041e 0x1b544dd86d913da)) (q (w 0xdbc0e082bb05e6 0x1d5e53e804e8dab 0x2bc245809f0349 0x140f18d5904ca) (w 0x240f1898695b7 0x6dc102825e95fb 0x148c5ac861897e3 0x126415d857f024e))) (q (q (w 0x275c3e287bf0f96 0x35641d184bb1586 0x14a45b887cf15fa 0x2b0a57ec6070842) (w 0x2b6c57e4a3f947e 0x198c3e18421072e 0x181c32185ad0c8e 0xc9c190860516e2)) (q (w 0xd5c14b8945009e 0x17a561c7790eae 0x4043e5405f843a 0x2b6e36a87ce843b) (w 0x203440584990f29 0x12ec5658adb1022 0x17940cd84790a86 0x1e56210844d0a52)))) (q (q (q (w 0x6c3e281c11485 0xbd44a3833e901b 0x20443f182bb024e 0x2036107801b101a) (w 0x112c2738da51575 0x203407a84ea928f 0x2544a383a5079a 0x69402f8003000e)) (q (w 0x150c25d82430916 0x191c6ac87950842 0x181c1cb85990b5a 0x18b4329860516e2) (w 0x251402783210616 0x1de43ab8357052e 0x190c30241a59586 0xa5c1ab81a50cc6))) (q (q (w 0x13e02787790eae 0xa5c0d2c2e30369 0x150e54d86050cc6 0x20f23abc66f1259) (w 0xc6c5cf88150daa 0x1de618585e5036a 0x27d46a589691601 0x1f3c3cac57f13ae)) (q (w 0x1f0c1858b9f0036 0x6243d34235846a 0x1bd42bc82348313 0x174c0fc838f0522) (w 0x25163378870901b 0x1f123cac7951069 0x7cc2c987cf13ea 0xc2c3e18235063e))))))) (q (q (q (q (q (q (w 0x251e00d8ca6846b 0x275c0bc801b10e1 0x1aca521c7d30cde 0x1f1400d89470dba) (w 0x33744154abb8cde 0x2b0e2c88bcb074a 0x78c56dc0031ab9 0x251c36c871b1586)) (q (w 0x13cc6c08abb102a 0x6dc4eb830b1486 0x209432f84349487 0x10d62c88bcb074a) (w 0x13cc6c08adb03c6 0x275c21a4abb93ae 0x2b0e10d8262886b 0x377a56dc0030042))) (q (q (w 0x78c2c88435074a 0x1c6c3958abb15b6 0x203c4a386d90db6 0x33ec6e081b71486) (w 0x174c18582351a36 0x49c09887d4846b 0x153c2a887ee886b 0x290c66e87c89487)) (q (w 0x149c1fe87c89577 0x1c5c4a884351486 0xb8426684911576 0x7cc1d2832b0746) (w 0x78a55dc5930b22 0x77e0f981df15b6 0x2bf63548903137d 0x27d63f589f50fe9)))) (q (q (q (w 0x1f12580cafd023e 0x329e4fa8c31843a 0x202c3d7843512c5 0x329c27783a514ea) (w 0x202a653c9f501ea 0xaec5484d098a32 0x58c354871b1a12 0x290c58089f5194e)) (q (w 0x77c6e087c31b22 0x11342e9830b1576 0x346c243848108ea 0x6640cf85730036) (w 0xe5c2268179046a 0x176c328880d0c12 0x77e02785430bba 0xe2411ac6590c09))) (q (q (w 0x203644c811e8a87 0x346a44cc01b049e 0x77c32b8605052e 0x7044a349f58a86) (w 0x1acc36e87c50f9e 0x1f0c00d87790cde 0x1de6185855913ae 0x70412686d7128d)) (q (w 0x203c41a820f0daf 0x253c4008a918036 0xa5c4fa8b9f0ef2 0x181430182690522) (w 0x150c0ef86571536 0x2a420efc04f0616 0x150e00d87951346 0x8d60ef82350725))))) (q (q (q (q (w 0x1e3c33586350b11 0x93431ac6c91206 0x20d42bf81c10a86 0x6c41c880f13ae) (w 0x1f0c1218b9f041e 0x1de62a887c08a87 0x6643cac8e50729 0xa5c14e81df0ef2)) (q (w 0x18d469548e5846a 0x10d419f46358382 0xe544778199033e 0xaec12683530d8e) (w 0x15fc31a8807036a 0x226231ac7cf0382 0x5e40cc87eb0ff6 0x27ec1078353072a))) (q (q (w 0x1fee14882a104d2 0x2264403c06d0f4d 0x268c36b87f49347 0x1b5e0bc8199041e) (w 0x268e12788e3086d 0x18d415086d70f29 0xa7414b82910f86 0x13c0ef823504d2)) (q (w 0x1f0c00d88e50ff6 0x77c0278b9f0a86 0x8d4148829d04d2 0x174c1fa85ce8a87) (w 0x336430184470c6b 0x27b445580651b22 0x10d419f86e91206 0x1f0c1508269041e)))) (q (q (q (w 0x6640cf82350522 0x2b4c1578dd1072a 0x77c11a829d0522 0x23bc107833e8daf) (w 0x67c21a8d2b0d8e 0xa443e18593036e 0xa5c3ca823504d2 0x1e560ef8235053a)) (q (w 0xc1423a84e3175d 0x196c16086030aee 0xe5436f83530cb2 0x1fee2c881df0332) (w 0x1a3a472c8e70469 0x11d46c8868f9486 0x13143b648e7889a 0x15d41f084e30a2e))) (q (q (w 0x239c30186570ca2 0x3d4472839502f2 0x1fec3ca82af060a 0x164c2c881b7074a) (w 0xa5c134804f0dae 0x8d414e82910f86 0x226236bc01b03be 0x1b5c3e6476d80da)) (q (w 0x305441145438a86 0x43c08989cb1b2e 0xff42c9830701ea 0x149403281b707ea) (w 0x1cac39c88ab049a 0x275c37486eb1206 0x20ca36bc20f0036 0x23542b3866f09b6)))))) (q (q (q (q (q (w 0xe9436486cd0e4e 0x16440bc8d97049a 0xe5407a8113036e 0xd04182830315a6) (w 0x1b5c19f833d055e 0x83c00d855913ae 0x1b3c66083028daf 0x19bc55f86b3055e)) (q (w 0x275c36b852f0fce 0x1b5e107801b0ab2 0x1b5e36b81270f7d 0x7043cacca50d65) (w 0x1f9c3ec87e30cde 0x25a23fdc55913ae 0x23bc335833f0576 0x15644eb86c71206))) (q (q (w 0x70441e48338036 0x33243e748e5902a 0xd2c34287690bb2 0x100c291833d019e) (w 0x1ce4477875b07f6 0x225c3ce8bef157e 0x93400788e50cde 0x14bc09388331156)) (q (w 0x83c36b8b9f0ff6 0x6c2ac89d70bca 0x1f0c14e8269009e 0x1d0411a82910a86) (w 0x33430c40cf83be 0x8b41578c9f157e 0x1fac6a58c1f0606 0xb143fa81c10afe)))) (q (q (q (w 0x1a40db89fb0b26 0x83c455824d00da 0x1d6c3cf899d04d2 0x6c35986cf0f3a) (w 0x1eba36bc55913ae 0x6dc15782bb0606 0x83c098824d067e 0x23bc36786d70f56)) (q (w 0xa84134879d0d66 0x19bc00d855913ae 0x83c0c1876c8daf 0x9a436b87bd0ff2) (w 0x150c3e180cf0542 0x13c0ef82350522 0x77e0ca8396819f 0xe1211ac01b1579))) (q (q (w 0xc84181454384ea 0x1da631389668daf 0x32823fdc07f1049 0xd9c3e048338932) (w 0x11401d834c91cb 0x283c3d6881e869b 0x19d4338883e91cf 0x27d61888b1e92d3)) (q (w 0x32f24fdc28f072d 0xa541cb4a0f930e 0x28ee0d98a3a9537 0x2aee098806d02c1) (w 0x1db255ec19902e5 0x1b43f8476d841e 0xa1414581b49603 0x2ace2808ab2963f))))) (q (q (q (q (w 0x16a2650c5a50e19 0x3c0e545a983de 0x7220e5c24d049e 0x364c2e04ca58026) (w 0x36044364ca78b26 0x1a0435d81ca997b 0x357603284488397 0x7226afc08d02e5)) (q (w 0xe426b4c6810d76 0x27b42e64d6d8682 0x361604b82629af3 0x29726c9ccb719ed) (w 0x4b433c4dad8272 0x37462d6864a9b6f 0x181a6a6c1cf1a99 0x30b43594ddf890e))) (q (q (w 0x152c0c28b38985b 0x378623b857a9673 0x378e51683e30c05 0xbe26f2c27f19bd) (w 0x4726f3c0f5036e 0x3f433c4de981b2 0x98610282609bd7 0x319a6f6c45d13ed)) (q (w 0x6c3494c678042 0x37c652785749bdf 0x188a6f9c52f187d 0x1aec3404df58962) (w 0x2e3428785768d77 0x32f64eb8cbc9bef 0x277a6fcc4c502a5 0x32e409f49df8036)))) (q (q (q (w 0x19743244dfb81b2 0x15e437a86629bfb 0x3806336895e9bff 0x24b2356c6ad1615) (w 0x16aa701c01b0a5e 0x16ae2c4858d07ae 0x181c4c784270745 0x38160dc89b6884f)) (q (w 0x381e07b80fd136d 0x1a046dbc1291b6d 0x37ae07b8dea9c13 0x382e57f84270af1) (w 0x6d4706c3250729 0x2802626cc4d1c1f 0x942500c01b041e 0x2172708c8c700ca))) (q (q (w 0x28dc2bd485d8036 0x14dc29d8a4f1c27 0x15ec29d8a369c2b 0x382c4654e178af2) (w 0x176c1d148cb88ea 0x386631289d89c17 0x37d630a8df50c31 0x386e03c80730d09)) (q (w 0x38760cb84870af1 0x317a172c48705c9 0x13042134e1f8342 0x388e23a86089c43) (w 0x1052712c6450aed 0x83c0e54e2780f6 0x18242ef8ba89c53 0x11fc24245df8c0e)))))))))) (q (q (q (q (w 0xce25d4c5df090b 0x1dd41314e2b841e 0xc0c4c38ab48eeb 0x186255ac1d7191e) (w 0x261c6294e2d8afe 0x14a41a0866298a7 0x16f41f6864c9c5f 0x2b92718cbb10c4e)) (q (w 0x2d8c2ec4ae58402 0x38ce20785d896c7 0x38d60a984cb0c55 0x176271bc3f50889) (w 0x37d271cc40f0ed6 0x327c34482bd0f0e 0x48451c833e9c77 0x93403281b702da))) (q (q (w 0x1a44107801b1156 0x1d6c2e8416d8d9e 0xc0a51cc57f0f3a 0x15ea71ec2d905be) (w 0x109e2bc8aff084e 0x27ca71fc07f023d 0x7345e349f387fa 0x390e52d8b069c83)) (q (w 0x33061078cc10b25 0x28da722ca370aed 0x120c47f4e4788fa 0x392e1d285949c93) (w 0x15a427d84591055 0x9943e14e4d8ace 0x1940db82491c9f 0x9ec1c3424984d2)))) (w 0x728c30f04f7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173083187703512645638),(13,63),(14,13356040329),(39,16712081601),(40,1103500670391722134),(47,4787153802823830214726680507973770),(69,113809252556943),(95,62871522110316105037914252),(97,874024356830108408168115863581),(103,16175136961),(105,8117414157133615882380),(107,118209916428351),(116,386576056749472643801173466243810168381466),(131,212949565034410780403521675274),(139,7969961829223346978962),(141,117659959279767),(143,157232310509582),(157,10604478619),(158,1013426478418354376),(162,869290946491195534),(163,828762948898177171),(165,66498742218955219549765772),(179,72543814295621553272455312),(182,130872972202277947478245423),(196,79171347030045),(210,134702590951592),(214,222104838832168),(222,13208413748962376736809),(229,50180425800181033961131493015947657256),(237,127007486042247),(238,1040440377788973190),(239,869298093987979409),(250,1080959577744744497),(253,7674741838959682371724),(255,8892371092701952991391),(260,1032476147316704190745953935377),(264,522476937315541039),(267,72543851184605551442641040),(270,117651435413527),(276,968387729405624455),(279,1049465171377447046),(280,62266173752288553118916752),(282,576512433376870426),(292,3288653839),(301,8265069165717538734161),(302,1013406134097330321),(304,792729752825872427),(317,792320313167227027617246085137),(320,33851841631294956146851856),(340,1080969475564880016),(341,126456722907200),(344,2029371555880986820614),(348,136353267253343),(357,13726043988679308509266),(359,15053052128636160344140),(362,126034796609696959604080660),(370,1085491220019650705),(381,1823999081979174918),(395,7121168378859754864656),(422,71333560143779537324466315),(436,106115154444448),(437,9187523484988258820246),(438,199018181943338),(461,216059672625224),(467,3210111814629904146450),(482,14564352146),(487,828762948898119827),(498,1121528813870252208),(504,128104380047494),(507,3099408829990284967942),(511,1121520016703504534),(522,224852208476166),(527,4361238061868040971532107659731082),(531,1085491219214500000),(538,10604478491),(542,824246153319178382),(569,116562259992721),(578,132505379938449),(602,1747432393037717551),(623,977399330801049742),(628,972895731106103367),(641,4427619445341766123592),(649,1117015867454570701),(652,1504253957957607438),(673,792320314938127972792055226400),(675,1504317181419774031),(682,10551929453568162258958),(690,9187564043223361241256),(721,235301998436383),(724,36271648864101102483046444),(725,891425031574052344718489354278),(736,1117024664486740134),(751,9187564032779745624237),(759,21270102383924464616588045829473239072),(791,13651135607830917881938),(794,199027511091242),(815,123159127523403),(821,233105055793214),(828,213856219643910),(829,14462490573459618586630),(830,216055242899462),(831,218254266155014),(832,213308745809960),(833,220455571390504),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,2596428235151315392007591835336736),(839,280418924218536144620065417015387203223566),(840,3547451),(841,227057741840446),(842,3186959),(844,207996898847090930422877839366),(845,3186967),(846,136905640738984),(847,3514653),(848,287231710084410253704163573798),(849,3383583),(853,468430992270090319),(854,316941062728683098577054154769),(855,218256548134952),(856,216057524879400),(857,237503102304318),(858,1040449725315334286),(859,3187015),(860,123709890822301),(861,162181455118376),(863,30829305680793252013359110),(864,1013428677173059743),(865,3252597),(866,11843088944889862635558),(869,62871780463815627174445190),(871,3547439),(872,972895730972352647),(873,218258695880776),(874,4427723037477165260847),(875,1121502422369714342),(878,3547447),(879,828762947488833683),(880,3350841),(881,3383611),(882,18740564038521420064800782),(883,3039547),(886,13208332681418425950255),(890,15906513073),(894,28714386544808842991214618),(895,436897546729029661),(896,3547457),(897,222656742391880),(898,3099395317538511470598),(899,10551929453568162258970),(900,1288082824104239118),(901,911181903773496907051444265040),(902,224306009833544),(903,64685206127272410331078795),(904,25995004526041467670028294),(905,30830486416546749686562822),(906,3383631),(909,3481935),(910,68009899709672679297040544),(913,3383639),(914,2842967),(915,3449175),(917,3514711),(919,2810167),(920,3383643),(921,2842911),(924,3514715),(926,4722762847470307696671),(928,106115221414045),(929,1558297153620271130),(930,34156139369260888915304480),(931,1824024375511933004),(933,3383655),(935,2941263),(936,1400676665629884486),(938,136904768463032),(939,36573585135081780064796704),(941,3416427),(943,441403346520760362),(948,1103505066894467201),(950,216198622784774161),(952,67706930173310499835478155),(953,62871780364736984255660168),(954,6641620596288398672011),(955,10603716655),(956,1294431),(957,123709555277984),(958,4280086029547319476298),(960,7464483870335431241857682461565031),(964,114363102478407),(966,869295895300268189),(967,3449191),(968,720663362090942603),(969,1504258906229702735),(970,38689094494803559316799526),(971,103915929870504),(972,38689094508322055652769824),(973,2892111),(974,228707009282110),(975,230906032537662),(976,96718788228421268019609629),(977,4722830402015615115326),(978,1085489020191482032),(982,864786795631353905),(1012,1013405584475693119),(1021,8265069139324829949967),(1022,13208413754460270542886),(1026,13872496542763753201752),(1027,79167991570447),(1030,166578159345678),(1049,203417436479543),(1056,8264925050529462878257),(1057,100949475365906288218857546),(1058,14832836817),(1059,113813011112078),(1060,1035943925054292115),(1061,91276186993368266130579473),(1062,132504104575136),(1063,2941231),(1064,9150621011627119288416),(1065,1085473625686335657),(1066,1035913683047817277),(1067,10551960982613844549654),(1068,86447346399141264261390358),(1069,3449209),(1070,2213861520664204460058),(1071,96718234961208694821617681),(1072,6826115061372641673377),(1073,3383599),(1074,105565331505215),(1075,12986944725439260139551),(1076,923333041904107668),(1077,83022926962826),(1078,38690090862203211029659704),(1079,38689205319407381657403424),(1080,38689205319405182097276960),(1081,1121523863249158325),(1082,8855473062466563088465),(1083,3481959),(1084,4722830405313009008678),(1085,8486150848330982481935),(1086,36574286196931022201487422),(1087,100615380738099),(1088,1117024664621293736),(1089,1117024664487002310),(1090,1121528264047395029),(1091,972895730972352710),(1092,127558852468911),(1093,977397681265098894),(1094,202868486029374),(1095,3547423),(1096,4722789855321626238990),(1097,91277699689437103546294314),(1098,792320314938127972791786790944),(1099,235304079048766),(1100,1771099123350495289358),(1101,1080949679992610877),(1102,114363101986887),(1103,8486322025257252274310),(1104,101167351095319),(1105,100617260548135),(1106,12886327359),(1107,188022394642502),(1108,176480206962750),(1109,1360121175547961358),(1110,11142617133720371707918),(1111,1008911880251637793),(1112,911162559004888571988586995760),(1113,68457696234288978104637167672406442016),(1114,1013397337400287374),(1115,968374535870169230),(1116,11437526296992653131814),(1117,136355079839911),(1118,132506722082992),(1119,118211527385238),(1120,8892366588004559020166),(1121,91579599102934788543299598),(1122,2629947),(1123,1013416029701980302),(1124,58032867064539128332206126),(1125,1085491219147391136),(1126,1121530463808848073),(1127,932341340871843994),(1128,6715330993791345016878),(1129,11806492703664571285536),(1130,3514721),(1131,1085473625417785504),(1132,1085491219751575712),(1133,1008911880251514910),(1134,15033442369),(1135,15033958529),(1136,3514703),(1137,2744623),(1138,10603733055),(1139,8855301942176215605295),(1140,132504104657056),(1141,2892123),(1142,2842939),(1143,3416379),(1144,2580767),(1145,716158662817759366),(1146,87421711769734),(1147,3099395317540793450536),(1148,1810527),(1149,123709555335328),(1150,1040449725382910154),(1151,15101305032),(1152,100066161745950),(1153,3481903),(1154,7084265876919165763648),(1155,8264857495984155508782),(1156,963879732268687506),(1157,10588710352276196573206),(1158,10588710352276196474902),(1159,1906764406486890646808698917437462),(1160,2547999),(1161,12886196287),(1162,166584602312766),(1163,316943783365179566349508534286),(1164,2810191),(1165,869298093920985248),(1166,106114617548960),(1167,1040432131183337622),(1168,9150593984536427307062),(1169,2892119),(1170,3514655),(1171,1121530459983323305),(1172,9150593972441799458873),(1173,4427475312559356477480),(1174,38689205319407381120532512),(1175,869293696008708268),(1176,106115221545133),(1177,932341891634380959),(1178,213310893555784),(1179,869293695874433184),(1180,788217906391629963),(1181,106114953126063),(1182,788217356300238987),(1183,12617969311018801094687),(1184,932341340804694166),(1185,1085473625686343855),(1186,36573585135079581041541152),(1187,170428060852262),(1188,1085481323139948679),(1189,1121502422705234089),(1190,8855486620551492485288),(1191,132506252452049),(1192,3416411),(1193,1116998271308406814),(1194,9187582063122851832024),(1195,1121528813467664568),(1196,1040449725382910094),(1197,1117010363989803073),(1198,136352327802993),(1199,113643749955257346237980728),(1200,2744607),(1201,198094285153421644000561152017),(1202,136355549806721),(1203,136354475802753),(1204,136355549028417),(1205,67706967138865037788299420),(1206,1085463728873414798),(1207,936862535235526795),(1208,1085473625149341856),(1209,11678236735),(1210,106114683740217),(1211,14362591327),(1212,1040432130981970062),(1213,2596428236360241211622221278478368),(1214,232747236229651964539936358414),(1215,72846340956976084891861126),(1216,157232310509590),(1217,972895731307430035),(1218,9150670557827942449320),(1219,96768768655499),(1220,1040446426780582031),(1221,1035914786183626779),(1222,38689094494794762149871630),(1223,132505715417264),(1224,72543814295617704243101838),(1225,3481969),(1226,896317493198766215),(1227,12886392895),(1228,136351858475181),(1229,792320313167227027617648738321),(1230,3449203),(1231,932356736584630410),(1232,113812742193290),(1233,1906744597028558015456429025345550),(1234,7084382987553988771984),(1235,15200693644016407478328),(1236,968361341193633926),(1237,118208171532426),(1238,113812742193233),(1239,98967926169768),(1240,124524082079557739306483744),(1241,316932297389292600005572689946),(1242,7969961798984629567622),(1243,1918659564040838266886),(1244,13872528070708245995576),(1245,3416435),(1246,113810124955694),(1247,1360121175480778766),(1248,113811198697502),(1249,828762946816860199),(1250,824246153117778054),(1251,100615985488010),(1252,936862532081139847),(1253,8486466158039661658246),(1254,532376785629993634439898587275),(1255,8264789916147932979215),(1256,96218408665226),(1257,136343804387383),(1258,316932297389292595606989307930),(1259,1835103),(1260,132505379938511),(1261,85222285721734),(1262,932333094467453063),(1263,172627352543258),(1264,113643491664804369251631160),(1265,7084261359569871495198),(1266,1035925232752582790),(1267,96217938935951),(1268,783720904639381663),(1269,136355885293748),(1270,3481963),(1271,103915594293390),(1272,96218677321870),(1273,199018853031983),(1274,316949223531381346828437291040),(1275,34155253799430815851380785),(1276,1085481323139809415),(1277,869298093920878737),(1278,522476936980217930),(1279,203965984227370),(1280,576512433376870447),(1281,93698170950976262201860146),(1282,132506722107441),(1283,132507057422504),(1284,1013416029702013078),(1285,1085491220020134095),(1286,123708011454494),(1287,6789226074625692450975),(1288,101167351906355),(1289,75263934283211826116313222),(1290,8486470663288824971407),(1291,8486470663288824971398),(1292,9150454358654328406176),(1293,1013428127551529110),(1294,8486326528305781686406),(1295,1040449725315760270),(1296,69521130766659259036942470),(1297,118211594215559),(1298,995413729243398294),(1299,995413729243439254),(1300,936862535503962271),(1301,8855301946026721869968),(1302,9150670557827942711496),(1303,134704738697416),(1304,123709622509772),(1305,968389382498336903),(1306,1013430876397363357),(1307,136904298930380),(1308,4722830405313277444138),(1309,136352328261805),(1310,1013428127350177942),(1311,8154433776310325674119),(1312,864792845495992497),(1313,13825720415),(1314,136904768684149),(1315,9187577558973267247304),(1316,1121515066820534441),(1317,5050914267817201515230301978230923),(1318,233653469265962),(1319,123709286916303),(1320,932356186829086879),(1321,1035929630799093894),(1322,8486326530506415587462),(1323,106115020226720),(1324,1687647),(1325,132506252378321),(1326,720663361889640587),(1327,123709555318944),(1328,1117016417008984224),(1329,14362984543),(1330,136905573728361),(1331,8301904115868982468750),(1332,1013426478418329745),(1333,106115221528736),(1334,123709823721632),(1335,869295895233290400),(1336,117658213859355),(1337,1753183),(1338,126447528566823),(1339,963886330949066886),(1340,977398780709625990),(1341,106389641527148872540094481),(1342,136902151184556),(1343,792729753094414482),(1344,136905573990569),(1345,118211594494102),(1346,828762947421692051),(1347,96768767614991),(1348,8523206506205483950226),(1349,1013430876196315281),(1350,4722789871817656352794),(1351,576511335341875262),(1352,69521499588894111922782255),(1353,69521204589668203077222534),(1354,8855450584058294812829),(1355,13652220971491749609499),(1356,73752592532275843088703636),(1357,869298093786661009),(1358,8006783231187345358982),(1359,9150670554527931408584),(1360,8892375597952793968813),(1361,10551960966121103007766),(1362,85771570913311),(1363,1040449725517127830),(1364,62871780463815627778539664),(1365,114363102093451),(1366,279798327893830694733579763729),(1367,13577312604388730871887),(1368,132506654793897),(1369,871548477747684348346489184288),(1370,1040432681274704047),(1371,1040449725382910156),(1372,9187577559523492823249),(1373,86441664369580860955156497),(1374,1013416029702013070),(1375,4722789855322834288666),(1376,38689094494807957900247062),(1377,792729753228525706),(1378,114363102478471),(1379,1085491219147604103),(1380,15975159621249294188566),(1381,8486475169637500305608),(1382,8486466158589753508040),(1383,75264635363109005894017224),(1384,1121520017039089872),(1385,8486331036855090659496),(1386,1896072624640639046),(1387,7932924208295196156042),(1388,114363102494918),(1389,792729753228730503),(1390,13208413754460270772294),(1391,824256049930616982),(1392,950360688727310483),(1393,136904701575337),(1394,127006009647273),(1395,136904701305001),(1396,1044962121505947848),(1397,1121530463808970968),(1398,936862535235461255),(1399,1414164371210584095),(1400,1080992019110232231),(1401,190221686226975),(1402,9150593985087727124626),(1403,75264118786712700272099528),(1404,1121528814004240556),(1405,4462635249165255837419295248351370),(1406,1292567181070221326),(1407,123709354016928),(1408,7895918079570966880271),(1409,98416425255046),(1410,1040450275608510671),(1411,1121528814205984976),(1412,87971601760395),(1413,86441110967250403264249873),(1414,6774859662702258768415708425093199),(1415,1121530462130938039),(1416,15089828482505968271366),(1417,1842020078430904330),(1418,1040432130444902538),(1419,8117288055794293702795),(1420,869289846577012881),(1421,190773858123838),(1422,123708816728209),(1423,98967926202513),(1424,10470252679),(1425,86443472294623518904279066),(1426,101167351849095),(1427,229255422951498),(1428,828762948696940713),(1429,1040449725516931207),(1430,38689094494794762149904406),(1431,1932100870829899855),(1432,373842204814802950),(1433,106115489857593),(1434,2941275),(1435,31435871780662889566322767),(1436,38689205188786497910145055),(1437,69521130771167260804972683),(1438,69521130771167260872106184),(1439,8486466158589753524424),(1440,106114953126033),(1441,118761685827607),(1442,87420973490319),(1443,200666509836360),(1444,486445390511136847),(1445,720663361621205127),(1446,936862535503724682),(1447,72542670448848202592682128),(1448,103916265373864),(1449,9187564043225508987080),(1450,118761685434451),(1451,1035944476689227950),(1452,3039579),(1453,66498742345067554189582476),(1454,118211594018951),(1455,128457260727661745998151750),(1456,14832697501),(1457,4132561606655254822952),(1458,104580053358430868036182042),(1459,118761685942470),(1460,132506654941382),(1461,1085473625686147217),(1462,136904701567177),(1463,132506990485703),(1464,132506990485680),(1465,12322848430735546228806),(1466,1012735900909727103666564030482),(1467,116008611299462),(1468,103915392925853),(1469,1117015867454554311),(1470,118761685434439),(1471,199018182058061),(1472,136903225057464),(1473,828762946549178506),(1474,15503794342),(1475,1040450275608092807),(1476,124524082079557739037982752),(1477,229255959822386),(1478,1085491220020101280),(1479,1540287703315832911),(1480,1085491220020125856),(1481,14430118089),(1482,127008090284233),(1483,972895730300870791),(1484,203417436438547),(1485,36271648864107700828045352),(1486,1121502422705299632),(1487,1044962119358202024),(1488,100616455241874),(1489,127005875232903),(1490,1121523315238314134),(1491,136905572950073),(1492,9187564032777598115985),(1493,136903762043084),(1494,136904701501641),(1495,1044962121707339982),(1496,136904768413877),(1497,7674638247921580048399),(1498,4722888954308798857278),(1499,1121523865061089449),(1500,1121520016703463627),(1501,5829819707764255350814),(1502,127006882062511),(1503,123159866687693),(1504,544757697290793402271590924428),(1505,819742003734659211),(1506,932332544577454225),(1507,101167352152230),(1508,1080992019110232241),(1509,127558852731087),(1510,8486479672687237652682),(1511,196819561537606),(1512,196825936887911),(1513,134704336044232),(1514,9187564044322335940742),(1515,136905641001160),(1516,7674777891399758135430),(1517,6937391252185562137352696987500616),(1518,118761685901513),(1519,936862535503929483),(1520,59485062437019035034756677438475403335),(1521,12953559208),(1522,1842034374364004401),(1523,819750800968704143),(1524,869298094524833937),(1525,1121502422705299616),(1526,121510599155912),(1527,4722789871817119359005),(1528,96768767647783),(1529,972895731106373779),(1530,1085495067505434827),(1531,9187564043225576104141),(1532,1085495067505270953),(1533,932353985255563403),(1534,103915862761640),(1535,121510196502728),(1536,205064556347464),(1537,871548477747684348347026112544),(1538,199018181902347),(1539,968375087236792467),(1540,1040450275608486035),(1541,1040449725315375251),(1542,1117024664487141574),(1543,100067437764751),(1544,130306356682952),(1545,131957301878956),(1546,188022394642454),(1547,136903627759817),(1548,111225898316026437949849648),(1549,824246703410593939),(1550,977395482241892553),(1551,130873009199294453656182826),(1552,14564319433),(1553,106115221487776),(1554,136903694680245),(1555,136904298963161),(1556,136904298856608),(1557,2974031),(1558,4722789855323505377306),(1559,8892375600151817486536),(1560,117659958239255),(1561,136905372786886),(1562,1121520016837714127),(1563,205060126621702),(1564,9187582063123053093072),(1565,932333094467453073),(1566,111611974123661),(1567,1558297154291384349),(1568,972895730300936330),(1569,972895730904776839),(1570,1013428677374443677),(1571,1639371844329545772),(1572,1819489987075645487),(1573,38689205292380282576674842),(1574,9187347838004714799261),(1575,1085463729074946190),(1576,113811198722191),(1577,96768768704678),(1578,127558852403369),(1579,1040437628540108969),(1580,1013397337870123150),(1581,936862535235526815),(1582,3247018815225405685786),(1583,1013430876330262673),(1584,869295895300276381),(1585,12987016787981905813536),(1586,7600770183740147687454),(1587,1049465169229701263),(1588,8523364137141049614495),(1589,1085497266528559277),(1590,10551816850933027127310),(1591,10551816850933027151886),(1592,96218677100583),(1593,1634898480936575074),(1594,203417436569655),(1595,74962293209700666021634215),(1596,15975159617400802197518),(1597,968389931650171026),(1598,7933036814229268979851),(1599,8486322025256245641350),(1600,1612355194636263462),(1601,1572927),(1602,130304208887976),(1603,1117015867454546120),(1604,96218408771726),(1605,18438037404183536125165574),(1606,1121531010343116975),(1607,1040432681274695830),(1608,11806492703663765823505),(1609,968391031765778567),(1610,8892339564757392293904),(1611,67707557569739948162424879),(1612,968361891486474387),(1613,127008023109798),(1614,8523364149785366216838),(1615,31131758528153741401669642),(1616,15053088161831360036940),(1617,229255959691314),(1618,10847144907794660253719),(1619,9150666051475844939918),(1620,1396149973103861782),(1621,128107534688406),(1622,91276814245717717129936913),(1623,9187577545776375972001),(1624,8486326528305781686415),(1625,118207567044679),(1626,4464639028780387893288),(1627,15503319175),(1628,117659959222411),(1629,824246153319137418),(1630,614085967227230026411979292728),(1631,136905372786854),(1632,11142878382631873282095),(1633,38689094571379048176926734),(1634,1121523865128444088),(1635,8302030247448095752349),(1636,199018853228586),(1637,1040455223813464263),(1638,100615380688935),(1639,14832722058),(1640,1035947225669755014),(1641,1121528814205796553),(1642,8855486604058213810342),(1643,711647911263723535),(1644,927828394320977935),(1645,100949106390486919353589774),(1646,1504253957957607494),(1647,111225898279992691517685777),(1648,123159664599129),(1649,927828395126538267),(1650,1080950782457413659),(1651,79172421296209),(1652,8523368657784717525126),(1653,788217906391597191),(1654,14832787611),(1655,75264635255001721230229672),(1656,8301958174457740894356),(1657,38689094571372448556769297),(1658,75264635255001721431572660),(1659,1040449175492542598),(1660,8486466149785069477952),(1661,12416573609),(1662,15503507527),(1663,824250002012627091),(1664,1117025214175502509),(1665,1080977166776803345),(1666,8486430115490425069607),(1667,4665486586533057196152111932555398),(1668,100952906816086719020318734),(1669,136904768725208),(1670,616563661100754946977445363846),(1671,9150634525731381903510),(1672,824254950485901447),(1673,10469777501),(1674,12885418031),(1675,510083890325488161882828259462),(1676,510085402036187522577743298694),(1677,106115288719532),(1678,1008927827130155164),(1679,101716906614955),(1680,126456051818550),(1681,10603716663),(1682,7121289985400576934031),(1683,1121502421899878560),(1684,123709286916241),(1685,1360121175547961382),(1686,1085466478122492072),(1687,9187577558973266985127),(1688,8265100726655300206736),(1689,111225640025577860217970735),(1690,111225898316026438285582384),(1691,26599578134329822517215302),(1692,576949579437753854169768378502),(1693,1121528814205984944),(1694,576504738070642702),(1695,1085491220020134100),(1696,1121526065158389941),(1697,1558297154291359770),(1698,1103505617925578959),(1699,69521204589671502350762184),(1700,131957033476281),(1701,199018853187631),(1702,136904701239465),(1703,12359597778953730048014),(1704,1121524415823773900),(1705,111611034689682),(1706,1013423729169260689),(1707,69521389052606440527167622),(1708,1099008064873668765),(1709,1558297154291425309),(1710,114363102445583),(1711,788217906391629969),(1712,106115154485408),(1713,1121523865061171383),(1714,869295344940548256),(1715,869295345141874848),(1716,30829527068746484547903494),(1717,123709823844433),(1718,869295894964731965),(1719,1121528814205788361),(1720,1103483076057931942),(1721,869295345208991904),(1722,869295345141883040),(1723,14161445043),(1724,233653469462570),(1725,1080981022584717456),(1726,9003092092840800911532),(1727,38689094508322054847332381),(1728,136354475982937),(1729,972895727415115923),(1730,932341891634380939),(1731,972895731106373770),(1732,8597218685024632193230),(1733,1294399),(1734,106115557130408),(1735,9003092095590183960748),(1736,8892344068353730928655),(1737,1040449175492542607),(1738,113812943519882),(1739,1044958273215070297),(1740,8855364996965891448886),(1741,8302025744398761451680),(1742,1013428127618662560),(1743,207996898847059396977672445958),(1744,131957301805227),(1745,23575750664013640577925126),(1746,13691871387),(1747,824254949143756935),(1748,752189109372567687),(1749,32946327979816186408239144),(1750,720663362090967179),(1751,196819561537574),(1752,716158112726368391),(1753,34156176172663297475444776),(1754,9150598488137800417440),(1755,213857092198406),(1756,106115221594288),(1757,106115154485424),(1758,869295345209016488),(1759,7600761199081552486428),(1760,130303940485286),(1761,15906463915),(1762,9039733359065101942926),(1763,869298094457921712),(1764,9187577550725185020087),(1765,6789226072426199376019),(1766,8486470661086043488339),(1767,69520023853918002529812648),(1768,1121530463808970936),(1769,824246703410618515),(1770,75264635363083714307678375),(1771,569517103240364572985693126790),(1772,1121523862846406824),(1773,75264635363083714307678358),(1774,792729752087707787),(1775,1085497267669303441),(1776,1013428677307007121),(1777,9150670557827942711495),(1778,111225898279992691517825041),(1779,11437733509854981972018),(1780,963870386218524806),(1781,1751930493697449994),(1782,279803768429039432424491483185),(1783,27717009502),(1784,1013430876934668495),(1785,1558298803693043741),(1786,13726043988679308247090),(1787,1121528813467697312),(1788,66498926925102680015872140),(1789,963870386285666455),(1790,1121526614914212056),(1791,9003024538845316522144),(1792,13872496542763753201720),(1793,4722803383715915628573),(1794,136189122091238943172161781766),(1795,16624648679265192862998538),(1796,1918659564041710821382),(1797,132507057684680),(1798,1121502422705283232),(1799,9187347846801076322464),(1800,6125844831657020425751103998910502),(1801,1121520016233693344),(1802,9187491980133442781341),(1803,1121520016233332893),(1804,1121531013564604623),(1805,1823983689688825871),(1806,1085491220019667089),(1807,1013430876330533009),(1808,1085489020795486384),(1809,1085495068646301872),(1810,9187582054325886066848),(1811,1842015680384425999),(1812,6125540258811161372208434206048296),(1813,1414164371881738287),(1814,203416564023346),(1815,134156257042493),(1816,75264487744095128357609640),(1817,1639371844329496620),(1818,614092314309414180515849937036),(1819,936862535235256395),(1820,1837530227933798444),(1821,61479228949250066016293922292340416522),(1822,103916131229862),(1823,1288072927291637791),(1824,828762948831142057),(1825,9187564045975429062868),(1826,1121520017038999712),(1827,1121520016837714065),(1828,123709890896017),(1829,127558852329543),(1830,58491062362187989412928730210683322385),(1831,96768164479022),(1832,792320313167227027067490271249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242e080890b0e0d 0x1a02729c03f02a1 0x8e469d4e55861a 0x13ec3de423f847e) (w 0x300a726ce4d0ace 0x204a601c7e71b7e 0x1eea72bc8110b5a 0x340e68187b308ae)) (q (w 0x263272cc4590f71 0xfb428a4e5b80de 0x3976326864b0982 0x11e42dc829f0c11) (w 0x39864e987c49cbf 0x392a731c9d30f8d 0x30c43e04e65836e 0x992733c4cf1863))) (q (q (w 0x1e62734c28b039a 0x13442914e6b84ea 0x22342fc4e6d8e72 0x39c60f88b9e9cdf) (w 0x12b420580791b3d 0x148c2928c6f093e 0x21bc4a883d9111e 0x14bc3ce892d0d66)) (q (w 0xe944534d9f824a 0x225c7368b2c9ce7 0x14bc6014e6d90de 0x1c43d84c039c9a) (w 0x1e4c40e4e4d902e 0x10842454e75902e 0x39e633c87649cef 0x206273dc4ff1269)))) (q (q (q (w 0x193a73ec82d0cee 0x4c47364e7f8616 0x3a060988b2c9cdb 0x2f1a741c1270fb9) (w 0xc2c1834e8583a6 0x3a1e1288387036e 0x1492744c5ad0c9d 0x1e7449689510816)) (q (w 0xd041204e8b8a5a 0x3a36312864c8483 0x2f1a747c2730ed9 0xc1e54e9183ee) (w 0x3a561a387a89d27 0x3a5e338827513e9 0x8d2735c6751cd5 0x7043fa4e998576))) (q (q (w 0x149459885229d37 0x202c188882a9663 0x13e422988709d3b 0xaec24c86189d3f) (w 0x19dc0c58d7e9d43 0x4cc09a86849d47 0x33f60db8cfc9d4b 0x1f6a753c4930e09)) (q (w 0x1b9c19f4ea982fe 0x2bba373c6670c32 0x14bc3ed4eab841e 0x3abe2798e729d5b) (w 0x148a758c5db160d 0x3ace24c8c1502ae 0x4bc75ac4030a4d 0x3ae60e08dae9d6f))))) (q (q (q (q (w 0x2ab61fe81251559 0xa9a5ddcbbb0fed 0x1b9275dc1b10366 0x9dc3d946e5841e) (w 0x5fc5514ebd9052 0x9dc09187a89d7f 0x15fc6a54ec199ca 0x2aea762c7e31d87)) (q (w 0xa5c1c94abb8306 0x3b260c287c69d8f 0x1efa765c1850f81 0x3b3e3e08ecd82fe) (w 0x1f24768c4590f4d 0xc746124ed38ad2 0x77e14a81de9dab 0x77a0c4c1890f7d))) (q (q (w 0x3b5e0da81df86ae 0x58276cc07f0f91 0x48c3df4edb900e 0xa6c0cd8d269dbb) (w 0x3b8603f8c6e9dbf 0x3b8e3e484570fa1 0x60c3e04ee58ad2 0xc7c46b41838f4e)) (q (w 0x38f671e8bc691af 0x5240a784c901e1 0x66c14a83908993 0x3ba60cd8b6a9dcf) (w 0x285a5f4c35917d1 0x3bae18384f10052 0x58c0af807f19c5 0x3bbe22b88709ddb)))) (q (q (q (w 0x165a773c3551dcd 0x181a778c2fd09ca 0x3bce55b88fd083a 0x2c62150c4790542) (w 0x1a445774b198336 0x1ddc7764aef841e 0x3bd610787949ddb 0x2aa427784b913b1)) (q (w 0x220a77bcaa70782 0x30361e08c0d172a 0x287258acb151741 0x3be64248ba10052) (w 0xc7c742c1b11d09 0x2c1425e8b669df7 0xf042774efd8782 0x3b1e1ab8ec69dff))) (q (q (w 0x3bda4d3c693134d 0x33a150cc9b0542 0x371c16e86630bfa 0x14bc3ee4ef786a6) (w 0x13ac5bd84f09e03 0x3c0e2cd89a696f7 0xc0c56981f10725 0x3c1e1e0888a9e0b)) (q (w 0x35f60d983531af9 0x1464f580510c55 0x22b2784caa91935 0x3c2e1218bbb19b2) (w 0x29e2786ce910c15 0x1f2253cc02709c6 0x8f41534f0f88ae 0x3c4e3958c149e23)))))) (q (q (q (q (q (w 0x3c5675d82e71739 0x223613b888d19bd 0x39ba78bc02903c1 0x373c5694e6f8b36) (w 0x3c662dc8ad29b9f 0x2fa4134884b0f4d 0x1e9a425c3590726 0xc7c0da8b191576)) (q (w 0x2494367884b0636 0x1f0410788970d66 0x1ddc6cf484b8eee 0x212c3df87c11d9a) (w 0x230e461824e9097 0xb040038a851a31 0x1ea423287e49577 0x3b360f88bc69b3f))) (q (q (w 0x5d278dc10f1695 0x1ad25a2cb450226 0x302c0044f1d812a 0x33fa605c043014a) (w 0xb278fc00503c2 0x2d605a80bb07d6 0x2c5460480e11a2d 0x2ee08984eb1746)) (q (w 0x44c0b88c0b02e9 0x3c7c658817487d7 0x1c44154b158226 0x2540bb4f218f7a) (w 0x369620d8da49e47 0x239a101c20307e1 0xbb473343f18486 0xcee00d833a91cf)))) (q (q (q (w 0xcfa19ec01b0679 0x6c19b433f8036 0xce600d8338866f 0x336a733c01b1155) (w 0x153c66e45538aa6 0x337633a8de499b7 0x3afa2a2c5451be5 0x154475b454b8a96)) (q (w 0x36b60c78dac8aa3 0x22521b5c31d06d5 0x152455948958cea 0x2ace3368d348a93) (w 0x39424cdc3651335 0x12e410b4d3586c6 0x242e1b8890a842f 0x3a5a48bc36f122d))) (q (q (w 0x5ec5564de586de 0x37ce7608bba955b 0x146255fc01b157d 0xd8c4fa45198a9a) (w 0x2ce633b8b3893eb 0x35fa616c01b1859 0x153c6614d7f8036 0x155e2ab86ac9987)) (q (w 0x299a356c54d1d65 0x6c6544a678332 0x22561b288949953 0x350a2a4c66f0a91) (w 0x6c7154d438a9e 0x394600d8eaa9c57 0x2ce24fac67113e9 0xa645d44b3986ce))))) (q (q (q (q (w 0x2cc62a78b309753 0x154a679c54f19e5 0xe7c6984e9788b2 0x2d740118c7a9a63) (w 0x3aae29787a898f7 0x21bc438852f1b3d 0x312e0938c4a9b3f 0x3b12759c01b10dd)) (q (w 0x6c77a4eb78a5e 0x3aec5e381b71d7f 0x3c82760c2690486 0x216c22482510c72) (w 0x163c0b581b70d9e 0xc0c30d86b30f3e 0x198c00d8ad3060a 0x180475985291dee))) (q (q (w 0x33c0da85990bfa 0x90c7608ec7053a 0x212c6c0819502f2 0x3ace1c982690ab2) (w 0x3ada760c01b1b3d 0x1d6c2268f0d0ba6 0x6c437879d10e2 0xe3455885591b02)) (q (w 0x360475983531d82 0x212c0c881950ab2 0xd5c1a981b502f2 0x17743034eb39d66) (w 0x1134762c1b51d6f 0xe3c760801b10e2 0x5e4759831f0636 0x212c6c081950322)))) (q (q (q (w 0xa6c7604eb38ab2 0x3acc1cc884b0e82 0xe541ab8353036a 0xa6c0c44ef59d66) (w 0x3bd40da83990e82 0xe541a983571b02 0x3bd6759884b0ab2 0x8ec71ace350cc5)) (q (w 0xd641cb82a71e22 0x6c43785291b3e 0x15646c08ed70486 0x11345a68d029e1b) (w 0x38d42948da50ac6 0x4e400d86930e7e 0xa9c788823b0992 0x6241ac8dd3072e))) (q (q (w 0x2d366d680088ac7 0x36047868ed70ac5 0x90c77a831f0636 0x158e759884b0ab2) (w 0xc026d2cecd0369 0x23a42b14ef5836e 0x19545ce45639d66 0x2f1c6978eb383e2)) (q (w 0x3c3619081b11d0a 0x9a475f4f25809e 0x6dc0da83570726 0x158c7928321178e) (w 0xd4c75d8dc69d7f 0x90c0ca8ebf1b8f 0x3afe2b1804f1096 0xd4c6d2c3571b49))))))) (q (q (q (q (q (q (w 0x3afc1908beb0732 0xa6c6b945638ac6 0x213446b81b49ae7 0x77c6b981b49d7f) (w 0x6440bc8ec09e4b 0x3462760c84b032a 0x1c06f80e3154e 0x23ac7724d198582)) (q (w 0x3be41e0852f0a8a 0x1efc27784eb0922 0x5e40898ec109e6 0x90c42585630322) (w 0x28546d88a169d83 0x6c418f8e90942b 0x35dc7754db19a1e 0x36c40674d77860a))) (q (q (w 0x212c0898ec11b63 0x321c05d4ee58ac6 0x2ee0898f1d154e 0x22ec57a8d1d09dd) (w 0xc1c6e581b51dee 0x64408983051d8e 0x13c257ac0cf1df6 0xc2445d84ef190e)) (q (w 0x32ac57a831b1a32 0x3b0477280cf1746 0x158c08985590486 0x373a643c84b032a) (w 0x1468c8d2f1d66 0xc8418383050582 0x6540278dc70226 0x212c2b18243190e)))) (q (q (q (w 0x32c418f86de990f 0x2c560898175162a 0x2c545d18f251815 0x44c0b881751ac2) (w 0x10c36f8b829817 0x2e0e089817102ea 0x212c2b18c871815 0x6643e645638486)) (q (w 0x1f32605c5631097 0x31943fa4c878ac6 0x346660587c098cb 0x225c4928edd1db5) (w 0x5e4643819f0342 0x302e68c8c0b0eee 0x36d268cc5291ad5 0x277268eca61091a))) (q (q (w 0x10c05249dd821e 0x3ace78988969b97 0x15da760ccb1118d 0x1f026fcc5371bf2) (w 0x356c3ee4aa5954a 0x151c3e74edb9046 0x28222a3c4f30af6 0x30526e5c8c71b96)) (q (w 0x336445545478a8e 0x3b341cc47778eee 0xe545f18c0b1ac2 0x166c71448ab9816) (w 0x269c30f89030b4e 0x6c10f8cbd0cd6 0x20e441b81b51b02 0x15dc4f58dfe997b))))) (q (q (q (q (w 0x23ec1f08bfa9c53 0x151e2a38eda9dcb 0x151c0048ee511fd 0x3c7c76080f5021e) (w 0x1e744a8853d0a52 0x1e7c393866b0e36 0x32f471482430036 0xe5c176856304d2)) (q (w 0xc2c6058d61063e 0xbf470845479156 0x3b944114e11836e 0x271c53888ff1a86) (w 0x170467f8ba10a8e 0x254429e85291c22 0x6c33589030f3a 0x158c1348cbd1c52))) (q (q (w 0x358418f839705da 0x151e455830b1816 0x23fc47d8a4f1839 0x29843bb8a718a6a) (w 0x6c2a3866b1206 0x32f471481b5052a 0xbb42b1830b04d2 0x3584455831f072e)) (q (w 0x22ac18f8be31816 0x151e6058d611d7e 0xc845f58da50731 0x151e6058d610a8e) (w 0x1dde2bd8c1d1b69 0x20ac455c45b0aa5 0x302e3de883d1e42 0x269a3bbca610eed)))) (q (q (q (w 0x1f8a530cce110a2 0x75c2e04c1d824e 0x15fc2698adc997b 0x33863df87c11546) (w 0x1e9a6d2cab50f85 0x1f34349873f14f6 0xd561aa891a9c23 0x7dc629491b836a)) (q (w 0x3afe518857683ef 0x3b063fb8c810fe9 0x373a5a1c3a51685 0x25ca76dcbc703e2) (w 0x83c60f4ee581ae 0x321e64387c29dd7 0x1eea77bcebb1db5 0x6843fb8ce51616))) (q (q (w 0x390278fc1790332 0x48c19d4e418362 0x3c9e3678e669e4b 0x2d52794cba307d5) (w 0xc6c6304b5589e6 0x36444ac8cd898c3 0x11d4784495980ca 0xc7c7204f098782)) (q (w 0x48c1078abe9e57 0x2b4c3f087f3055e 0x6c45f481a1032a 0x158c1c78edb1dee) (w 0xa544e74ef78f86 0x9a40da87f31cce 0x29c629c8a70939f 0x33644568aa5023d)))))) (q (q (q (q (q (w 0x14f40da829514e2 0x249436789cf1c52 0xc7c1c488970d66 0x358458a8edb12e6) (w 0x151c2b182691dee 0x8a452a49cf8f86 0x2bbc44882af00ca 0x1acc3e1885701ea)) (q (w 0x29c63e08897124a 0x29c466c88911e15 0x1b3c42587cd0342 0x158c1c98ee50d66) (w 0x5e44e787c30a8e 0x20d44288dae9097 0x37cc6164851906e 0x6640d08eeb041e))) (q (q (w 0x1e7c0db878f10a2 0xd6400d8e3d0d66 0x158c42583410716 0xda64e783690f86) (w 0x1f32425cb2915a5 0x6546c0801b1b3e 0x273e3a081790332 0xda44e78d6114dd)) (q (w 0xd041028338939f 0x20dc530883894df 0x36040c8830b1b3e 0x6644e781950036) (w 0xc6c18f893702f2 0x38424e7c369139e 0x5e400d87d11b02 0xd4c147839294c3)))) (q (q (q (w 0x24c472081b514c2 0x356c3df4a6186d2 0x174c33185290f96 0x1ce4134838d1566) (w 0x186c0cf87d10f9e 0xe4c3cf885b100a 0x264c3e88e4117c6 0x201644b87cf0cd6)) (q (w 0x2014538cce10f95 0x67c3e887d30f9e 0x5e44e7836914c2 0x1e7c3c78897124a) (w 0x3c0c3e748058036 0x3604530c7d10fa6 0x1f3c5388a6095df 0x2bbc0cf87d10fa6))) (q (q (w 0x24943c788050616 0x273c00d88970f3e 0x35d40da480582f2 0x35841b4891d139f) (w 0x35844e74805900a 0xc2c49849cf923a 0x298641a81b51e06 0x5e40ca81911b3d)) (q (w 0x21b42d38cb494e3 0x87c498830b134e 0x21c4208845f036a 0x1f9a530ca6110de) (w 0x29ec3de819b0a5e 0x23540bc883910de 0x6dc4284aef912e 0x20140898a71060e))))) (q (q (q (q (w 0x161c00a871090a3 0x166c2bf852b1302 0x115c22f88750f56 0x21bc4388a7b0822) (w 0x1e3c44b88d5124a 0x1e3c42887cd0f3e 0xc6c6dd828f0f3e 0x3cac00d8aef14c2)) (q (w 0x20141b484cf02f2 0x21461b489cf0fa2 0x21d60898bd109dd 0x15fc07a8b7d0b0d) (w 0x13cc3df87c11546 0xe940db87fc94c3 0x3d472d871094e3 0x5c3ab84ef16fe))) (q (q (w 0x162467387a7074a 0x29842bf819b0b0e 0x133c2cd88750f82 0x140427f817909e6) (w 0x1e743ad8897124a 0x1f3c00d879f0f1e 0x1c463e6880510a2 0xe9430c8ccd0b19)) (q (w 0x214627584ef0922 0x350a388c7110fa5 0x49c2978c6311d6 0x1f4438889ce90eb) (w 0x166c5e7471186d2 0xe942b78b6691d7 0x2acc2e988eb0cc6 0xd4c6dd8d8f04d2)))) (q (q (q (w 0xc2c30d8931036a 0x3c0c43e878f1326 0x3cac00d879f0cd6 0x35f449d877494c3) (w 0x293c25084bd0012 0x3cac2ba84eb08d2 0x1dd61148a1b11fe 0x20143888a610f9d)) (q (w 0x6dc4e84a6186d2 0xe94202858d15df 0x1414518888b088e 0x2c5642880650ae6) (w 0x26ec3c780f502c2 0x1e7c596882b124a 0x48c2ab88970f3a 0x1f9c3de857f0036))) (q (q (w 0x2014530883d0ff2 0x67c0cc817906d2 0x99a530c7110342 0x24628844b009a) (w 0x2b7408a810d074a 0x3b042bf8851036e 0x13bc1d288ea9653 0x5e4594898101ea)) (q (w 0x1e744dd8897124a 0x2ca600d879f0f1e 0x10d41fe8b6515b9 0x228a5b2c57f0fde) (w 0xe9425387fd01c6 0x3d427584ef042e 0x1e3c5948b651302 0x225c3cf89250e72)))))))) (q (q (q (q (q (q (q (w 0x67c0cc81790036 0x298427987110342 0x1dd210bc369100a 0x3d441389251646) (w 0x6c5968557112e 0x1dd63fa898b0f72 0x26ec3c780f510a1 0x48c3ce879f165a)) (q (w 0x1fe43f3857f0036 0xda44028775042e 0x6840cf819902f2 0x273c53084f30e22) (w 0x3d458a421786d2 0x3c7c55181611052 0x67c3fb87e519ca 0x15fc00d81790332))) (q (q (w 0x26ec3c78f2b1ace 0x225c3ce879f124a 0x1c4410b883b0036 0x1fca10bc369100a) (w 0xda607a81131302 0x225c49281791b62 0x158c10b85470036 0x35844b847118f86)) (q (w 0x85c38888e88eeb 0x1b2c2cc8bd08e23 0x6840cc8475019e 0x201477687c0900b) (w 0x67c0cc81790f86 0x1fd455187e2900b 0x24943c7880510a3 0x225c3cf80f5022a)))) (q (q (q (w 0x5e43e185471b62 0x85c0cc801b033e 0x1c4610b88e90e22 0x36ec402cf2b0369) (w 0x23a61488d011147 0x3c2a10bc2170e22 0x37cc1274711922a 0x1acc49286cf02c2)) (q (w 0x25cc1078711112e 0x3034388c7c319b2 0x6840cf8179042e 0x1f0c2a38c870332) (w 0x358476b8f28922b 0x85c77d87c30a8e 0xd64714839692e3 0xd5c54d498b8a7a))) (q (q (w 0x273c5528710939f 0x30344b8898b036a 0x151c6b08c871df6 0x1c4610b89150f86) (w 0x85c3888f2b1979 0x149c3078abe8e23 0xc2c32f81270c76 0x64457a80bb0fc2)) (q (w 0x33c2d78599032a 0x225c39c820f0a8e 0x6c41c879f10b6 0x85c38887c30ac6) (w 0xa8471f88248177 0x223c1b480bb0fe6 0x151c2b1801b0d66 0x5e410b87110f86))))) (q (q (q (q (w 0x1d6c5b189f28177 0x1144138826d056a 0x1acc63c8abf0f3a 0x1fbc3d581271a7a) (w 0x1794448820f0faa 0x6844ac8f090036 0x5e405d8199033e 0x85c38887c30a8e)) (q (w 0x85c3888efb0eea 0x38c6988b7a8177 0x43405183090332 0x24057843f0792) (w 0x9944268eb70046 0x36ec0da8597130e 0x16bc05d829103ae 0x85c38880cf1df6))) (q (q (w 0x2ee1d28adc815f 0x261a10bc04d04c5 0x115c2a9426d839a 0x3b2476587ec84e3) (w 0x2e402981a68543 0x63c60d4053817a 0x1b7c5298cfe834f 0x5d4046818886d3)) (q (w 0x38c5d044519ba6 0xda45a645478612 0x39bc3f187b90fea 0x15840c5818d030a) (w 0x1f1a2d7c27502f2 0x2340d5460f815e 0x1b7e75987f08c77 0x3aca362c6c50709)))) (q (q (q (w 0x44c388c7cb1b02 0x1dd607a801b0ab2 0x1f0248ace810fe9 0x3d400d87751d02) (w 0xc541898daa8eeb 0x22cc44a8d3308ba 0x1a4c73586f70ede 0x1dd450e495984ea)) (q (w 0x29743d34775800e 0x5e43e3818d0542 0xa823bac0af0eea 0x294e0bc89719836) (w 0x256427f861d10f9 0x1f0c13a8e6f08be 0x183e00d860f0f9e 0x183c0bc89710011))) (q (q (w 0x11123bac0af0eea 0x3bbc226881717a2 0x1e7c3c7859b128a 0x156c2e185f292b3) (w 0x170e2cd85270a46 0x13cc27d84eb0f95 0x298675487ec92e3 0xa8454dc1390f7d)) (q (w 0x2bc3e3860f0316 0x16bc3e14af58eea 0x9444e1833a8b5f 0xc2c1bc86cf0d22) (w 0x19413a8f030d66 0x2409b87e29387 0x5e409081751386 0x2bd43e089db0316)))))) (q (q (q (q (q (w 0x183c0c287c30b5e 0x2bc00d87750f8e 0x3d438845af8fa2 0x15640498177116e) (w 0x21ba307c5af0036 0x24d2388ceef1e02 0x20422f852b0d2a 0x3bbc4a2886f14f6)) (q (w 0x2ea3bac6930e7e 0x1f2c24884ef0b86 0x1dd427984fb12e2 0x4c407a800d1d16) (w 0x1a4c3b78e81023e 0x1e3c44b8739124a 0x3a8c3f140bb8f3e 0x98c0db82690ffa))) (q (q (w 0x112402683a504ce 0x1e3c3888097088e 0x170e4a2844d0f3e 0x1a243cc822d1565) (w 0xc4c25b870d17ca 0x1dbc781887d062a 0x3448a47118d26 0x1c443fa811f0eea)) (q (w 0x2514437845d08be 0x1f023bac897124a 0x2e824e1c0f51302 0xcea4edc7fd036e) (w 0x22cc0638be50686 0x24d4386855b0cf2 0x4c40068e8b0a46 0x276c3fa8915023e)))) (q (q (q (w 0x25c42778491074a 0x13fc28087cb1386 0x1c3ba84f309f6 0x1ce44928693005e) (w 0x1e3c3598691112e 0x90c05787c70f3e 0x183e2d7801b0c1e 0x2bc2e189591039)) (q (w 0x1e7c3c789da8b87 0x13bc1d287cf0eeb 0x13cc27d87cb0226 0x12c00381390b86) (w 0x117c38845c38086 0x1c464a2886f08ba 0x256607a8b2d0f81 0xbc40e80bb0fd9))) (q (q (w 0x13bc1d287748177 0x13cc27d87cb12b2 0x170c05d87cf0e22 0x16bc121801b015e) (w 0x2ee3078121000e 0x11241d28aef0ff9 0x113440b87b10122 0x1cfc4a28eef14f6)) (q (w 0x170e3cf878f0d26 0x25c42778a710a8d 0x13ec3e5860f821a 0x1e3c00485c309e6) (w 0x183c00445c38f3e 0x1c4427984fb0f96 0x1f3c3cf878f0b86 0x2ec2d7801b015e))))) (q (q (q (q (w 0x170e756886e8177 0x29840c581850fa9 0x5e449c82a0830b 0x2bc529460f8012) (w 0x2ec2d780af0c1e 0x4e40c587be8c1f 0x1d0c40b47118f8e 0x1dd638882a08e87)) (q (w 0x5e400480d908a1 0x2ec30784518eea 0x28522d7c0af0b5e 0x5d40708dd3013e) (w 0x183e3e589c70012 0x2ec05785af0541 0x118404040bb8fa2 0x19fc38686971d3e))) (q (q (w 0x118600680f90d0e 0x27da05dc0bb0fa5 0x8d422f84ad058e 0x15141c1886f1d16) (w 0x14bc75181271c06 0x1ce434986f7068e 0x1a22163c01b112e 0x24c45b45af868a)) (q (w 0x1a5e08489408cff 0x1ce44378b550a45 0x1ec1fb4775912e 0x2cb407a87748ffb) (w 0x8d407a887e8eeb 0x276e00d8b2d1672 0x1f7445380951139 0x25143d1872b089a)))) (q (q (q (w 0x1f7c1b284fb112e 0x1f5e29787d70fc6 0x1f7e1b288a91335 0x129c1cf84b91525) (w 0x3e41d58704913b 0x27de60a88a701fe 0x25b250ac04d17bd 0x12647164a53810a)) (q (w 0x5c431d817694c3 0x29c643c881c8c77 0x22a41c3826912fd 0x27dc3f748a994e2) (w 0x4c43e0497f971e 0x44c4e149f792b2 0x287257aca1d1527 0x1cac60a80f5000e))) (q (q (w 0x2c563e584fb112e 0x2bd244ec89d142d 0x2c540038897124a 0xe944b74af58036) (w 0x25be017887912fe 0x99a230c461023d 0x25fc0db8097142a 0x225c395802f12de)) (q (w 0x1134437852d0a56 0x25bc23087f492df 0x14b460a80f5127a 0x2514492872b0a56) (w 0x90c017889710de 0x1f8a230c7cb09f6 0xb0416d815110f2 0xe1c1a0830b060a))))))) (q (q (q (q (q (q (w 0xe941348a710f32 0x111c22482630082 0x2e8404b8a15036e 0x14bc22689f7113a) (w 0x1c43789450a52 0x1a4c37b84610cfe 0x9ee18a827a85b7 0xd0c34a86890102)) (q (w 0x3449a870d068a 0x4c408f8e8b13b6 0x6dc43c87f5122a 0x22745d083a5085a) (w 0x14044e184ef0f8e 0x1bdc16d84f309fe 0x1c44b8693124a 0x118433f8243005e))) (q (q (w 0x20657a80af0036 0x22da16dc2731ccd 0xe8a230c7ed120a 0xa341364695953e) (w 0x24d434d810484db 0x3054453801507a6 0x271450e80c1120b 0x225c39582ed02aa)) (q (w 0x15ac2b3852d0a56 0x1f2c45286930e7e 0x1b7e74086de922b 0x2e3c4bf85510fdd) (w 0x357408f496f8932 0x11344538905074a 0x3d450e80c112de 0x249417689150dbe)))) (q (q (q (w 0x14b4295856b0e72 0x1f2c349873f0ace 0x1b7e45288970e56 0x2b6248ac0c10011) (w 0x20436f496f9ce6 0x100429346df815e 0x1adc33c8bdb026a 0x229c00a83d3126a)) (q (w 0x2424c80c1182a 0x1ce439587cb0dbe 0x14ac2b58081112e 0x1a4c39f85670a5a) (w 0x1e9a36fc0af114a 0x196457d42db85b6 0x6ac1d08a2d0bba 0x32ec60d808f16f6))) (q (q (w 0x39443e049c3821a 0xabc06a8c211386 0x212452a84eb142e 0x156436f8009021a) (w 0x2ec04086b30d22 0x15ac22685670a52 0x2bc45286930e7e 0x3be44b846df8f86)) (q (w 0x13ec3e58a9309de 0x225c49286df09e6 0x28b236fc0af114a 0x2b64221839d083a) (w 0x19e42a881049387 0x541e989350d36 0xbb424c8c15114e 0x14ac29680090182))))) (q (q (q (q (w 0x21bc438872b0e72 0x1f2c27d801b112e 0x19457749db8102 0x1fb41d2811f10f2) (w 0x2bc00d86971386 0xff454b87429527 0x2a4c50b88170922 0x249408680af0afe)) (q (w 0x1e7c4ce88970e72 0x2a4e00d879d0eb6 0x111c45d8bf5080d 0x1f0408f806513a2) (w 0xe1a577c6971386 0xc2c6878a05940a 0x38c2a38c07039a 0x6c0868aef142e))) (q (q (w 0x2bbc549881c95df 0x21c437b8925089a 0x2400d8693112e 0x1b7c4ed80bb015e) (w 0x11ac34a46df8102 0x6c4544a938742 0x301c0db88bb0616 0x12840718547074a)) (q (w 0x1b7c279897109de 0x2bc4ed8009021a 0x198a040c0bb0102 0xb6616082dd05b2) (w 0x1b7e14681cd04bd 0x2872454c0e315c1 0x33e440b49db9092 0x2bbe4ec844295c3)))) (q (q (q (w 0x1f5c5298a291805 0x12402580bb0f96 0x22723ebc081027e 0x11343eb81131556) (w 0x1a4c43788710e7e 0x20409f801b0b86 0x170e04088f3015e 0x25fc29383fd104d)) (q (w 0x14ac4e587d78932 0xbc6a981210f96 0x1cac04081410086 0x21c420888970e72) (w 0x23ce2e1801b10de 0x354c22389f71139 0x113404081410086 0x23cc2e1801b10e2))) (q (q (w 0x23ce0d581748b87 0x10c024813914a6 0x15640898009143a 0x198a4bfc4fb0f96) (w 0x29fc0da86f506b6 0x2e8450e81cd1a02 0x129c55584bd0092 0x25644b8889d19da)) (q (w 0x4ec27d87cb0242 0x170c4bf801b0282 0x170e05780bb0102 0x10443e5852b1209) (w 0x225c43788710e56 0x6aa482c1550036 0x340404f821b12da 0x133c50b8a550c1e)))))) (q (q (q (q (q (w 0x38406c80df000e 0x15641768905026e 0x3844b880c10176 0x2bc04085c301b2) (w 0xf341ce896e8c1f 0x3ad43eb49059386 0x1cac29589050932 0x104422688970e72)) (q (w 0x25c4090886f10e2 0x364307801b01c2 0x1f2c05d80810b86 0x22ec5028a708c1f) (w 0x301c184830b036e 0x21c437b844d074a 0x25c406f80bb0d26 0x36427880af0036))) (q (q (w 0x2042e180e10c1e 0x12c02189ca8103 0x183e0c687a68b87 0x1f5e0bc87c714ba) (w 0x2245dcd430fdd 0xa840bc8c1b0fae 0x29523ebc081015e 0x1c444e3800901be)) (q (w 0xa843eb8081015e 0xdb2388c081015e 0x114415049058afe 0x1c4404080af0fae) (w 0x3bd2228c7d30103 0x127475347118616 0x25660c9813e8faf 0x38aa4b7c19302e9)))) (q (q (q (w 0xc243718971855e 0x1b141c281b70dee 0xd1c10786690cca 0x1b8e462833c8d8b) (w 0x27424bfc3470f7d 0x209a04ec1d5013a 0x129c51949f78a9e 0x2964502c0051926)) (q (w 0x31ea519ca73022a 0x153c4144a53800a 0x297647c85748a9f 0x15d2538c0470891) (w 0x2bee4eb8af591fe 0x217e1c1885f1d29 0x2bea58ac50917b9 0x2c8e4eb8885149e))) (q (q (w 0xda2594c2630f85 0x275c0cc88c7013e 0x1b143e14b559466 0x44c04781f50f7e) (w 0x5e40c9877914e6 0x275c45b86971836 0x29cc0898b550f8e 0xab456146978ef2)) (q (w 0x27c12e81cd1476 0x37c5428a550612 0x245aa89d70d2e 0x1de453981131466) (w 0x1a5c2858b228d2f 0x1a5e4eb8a73162a 0x129c11e84bd0cc5 0x29fc27582ad0472))))) (q (q (q (q (w 0x28a44f885730ae2 0x12c0248a1d032e 0x25445b88c702ea 0x29cc0898697000e) (w 0x1a5e3bc8a3313ae 0x1b16334866510bd 0x166c2c58cb313c1 0x1bec42d86f70e96)) (q (w 0xae42858d0c8e97 0x298c4eb86c50e96 0x5e40c987c713ee 0xc2c60d8a09036e) (w 0x22a4070830904ba 0x285c44e80e31092 0x1a5c531854f0226 0x38e51989d70ef2))) (q (q (w 0xae628285090d29 0x2bec2a7c4750a16 0x286c34bc9d708ea 0x29cc3bc89d70226) (w 0x1f0a071ca5901c6 0x28ec45446c584a2 0x4240cc84f10546 0x3bcc05680091e12)) (q (w 0x2e4464d8ab103ae 0x142c2848bed1106 0xf04224804719d2 0x38c51989d711fa) (w 0x290a3a5ca5914e6 0x217e3a589d708ea 0x2c146068ef10c99 0x28c42778efd13ef)))) (q (q (q (w 0x11a442f80e30782 0x25dc4eb874b1486 0x11a41e08a3c90bf 0x38c4eb811314b2) (w 0x3a12071c85f0e96 0x38c539474b95ca 0xfae5a283ea81c7 0x217e07a830b1951)) (q (w 0x181a4bbc3110f89 0x3c1c55b841d181e 0x286e60688fd1936 0x1f92519c3b911fd) (w 0x1f1c0c981790dfa 0x28ee4eb87790332 0x2d2a51ec1870f4d 0x2d2a521c0091356))) (q (q (w 0x49c51d4a638222 0x64c07188130fca 0x28ee4eb87790af2 0x187c38182090359) (w 0x200c2d285a71372 0x278431f87e30f72 0x1be437d885b0c7a 0x19a433281f5070e)) (q (w 0x138c63f89408413 0x38c04f8c5b0786 0x8243e945a58ef2 0x1a5c7308a3b0b4a) (w 0x66450d84090f8e 0x28c40bc8193032e 0x2bec2bc84f30a0a 0x1de407189d711fe))))))))) (q (q (q (q (q (q (q (q (w 0x28f43df420994b2 0x8261048a728b4b 0x297231ec003080d 0x1f2c10489d70a12) (w 0x8ec03142098a9a 0x1f0a031c0b7017a 0x7cc1cc40bd98b6 0x1de41e18b968c7f)) (q (w 0x23e45688a728d2f 0x204a104c20913ae 0x1be640587af19ba 0x198a37dc5ad175d) (w 0x6642bb48039572 0x26e63bc89d710b7 0x1f143df81270df9 0x64c0bc80e31cc2))) (q (q (w 0x11a475f89d70ef2 0x23e44eb8a590412 0x1f1c51889b88dfb 0x296423488f90dfa) (w 0x15343e5820913ae 0x296423a87d08dfb 0x2b3a47cc20913ae 0x142c25d84c7160a)) (q (w 0xc2c134868c898f 0x164432689cd0b32 0xf046748efd193a 0x1de407186690cca) (w 0x26e43e38697089a 0x293c263857702f2 0x2964104847508de 0x23e437e89d70a16)))) (q (q (q (w 0x11d42858a4f110a 0x275c37e820914b2 0x826203844a81c7 0x38e2a680e30f95) (w 0x5d22a6c09b02ed 0x25e43e146659352 0x1a5e73188088cd3 0x13ba37ecdc10c0d)) (q (w 0x1ea2011c023003e 0x3a023bcc18102fa 0x4c429148f981c6 0x260439989a981c6) (w 0x13bc01183ca9373 0x1dd24e6c113116e 0x6c44b47758262 0x1f324ebc8d501c6))) (q (q (w 0xa843e641838306 0x205c0c687b28543 0x38c58d418d904a 0x1e36192878c93c3) (w 0x1f3250dc2870f85 0x1ccc6a1460f8c1e 0x1e9621087a48e67 0x4c44d488ed0679)) (q (w 0x28ee5b5818291db 0x1e9a51ec5b9176d 0x120c2bd4a598302 0x29ce11989e894bb) (w 0x1f0a53fc0e31bdd 0x67c70b4ab780fe 0xc9c5248d269587 0x2b960be87be9493))))) (q (q (q (q (w 0x1f0a57dc2891a4d 0x38fc3f94b1b991e 0x205c338882a9647 0x25744b4881e9697) (w 0x4fc74984ee92bb 0x1fca09fc9cd0226 0x61440d87e102fa 0x38c486815e830b)) (q (w 0x38c00d8774921b 0x1fbc22b87f68eeb 0x273630787c692d3 0x207a5aac2df0651) (w 0xcfa5b2c6730cee 0x23c419f4b7b841e 0x1fe433687f696fb 0x29760d08a5c972f))) (q (q (w 0x2ede3e6866f0fa5 0x27ee0bc89fb0305 0x23fa5e8c4350675 0x226c40f4bdf8a12) (w 0x2fd673083869137 0x19cc3e84c038f8e 0x1f1c57287c098f3 0x150e1b2854295cb)) (q (w 0x31ee3dc81c10f5d 0x586071873302c1 0x165a274c49109d1 0x2b2a399c3c703b2) (w 0xbca63fc4bb0982 0x38c3cf868b14ea 0x6045854c878f8a 0x20ec0e088129927)))) (q (q (q (w 0x1e7e071879e9967 0x32d624181970af5 0x1fd2666c3630f8d 0x1eaa670c7e31dc2) (w 0x1a4a673c7d5030e 0x38c546469381c6 0x1edc55687f2951b 0x339a556c7e1106e)) (q (w 0x31fc6a347798ef2 0xabc4d94c7f9596 0x75c64783090616 0x57e071815e9367) (w 0x135a0b1c0e302c5 0x38c2b544d781c6 0x159e07185668ad7 0x14920b2c0e302c9))) (q (q (w 0x38c291452581c6 0x148607185208a47 0x136a2b4c0e30ad1 0x38c26e44db81c6) (w 0x136607184d889bb 0x22ca293c0e30a4d 0x38c21b48b381c6 0x10e60718438886f)) (q (w 0x263221dc0e30875 0x38c4be498d81c6 0x21be071886e92fb 0x2a8a53dc0e314f5) (w 0x38c5604aa381c6 0x21b6071886c9583 0x1e72359c0e30d65 0x38c44b479d81c6)))))) (q (q (q (q (q (w 0x19ae071866a912f 0x2dd23bec0e30ef9 0x38c55f4b7581c6 0x2cb60718b2c957f) (w 0x2c325b9c0e316e5 0x38c0614b0d81c6 0x2f6e0718bda8187 0x2fba438c0e310e1)) (q (w 0x38c61f4bef81c6 0x21e60718878987f 0x35fa5dac0e31769 0x38c4964ce781c6) (w 0x21f6071887c925b 0x268a676c0e31a11 0x38c11a49a381c6 0x27d607189f4846b))) (q (q (w 0x1d5a4a2c0e31289 0x38c500475781c6 0x1e6607187989403 0x28e267cc0e31c05) (w 0x38c3ca4a3981c6 0x33fe0718e6c8f2b 0x3a2a48bc0e3122d 0x38c6164d0981c6)) (q (w 0x34360718ed2985b 0x3792693c0e31d45 0x38c7354d5381c6 0x35760718e989ab7) (w 0x158a461c0e31185 0x38c781456381c6 0x2236071888c9acf 0x215a448c0e31121)))) (q (q (q (w 0x38c4d3485781c6 0x2be07180ae934f 0x1f7a040c0e30101 0x38c3a147df81c6) (w 0x2ee07180ba8e87 0x17ba6bac0e31ddd 0x38c73745ef81c6 0x243e071890e9afb)) (q (w 0x2142163c0e3058d 0x38c228485181c6 0x114600f8d1081c7 0x181c566841d1679) (w 0x1c45944d1188ea 0x1cac26d4b2980ca 0x35fe1d687ce89b7 0x265622480291329))) (q (q (w 0x333a520ca410c15 0x333e6ab8acd0006 0x1372010c02103c5 0x319c1314d578932) (w 0xff421b4c6784be 0x2c0658087b49b3f 0x294a6d5c06f02c5 0x8c6744a53803e)) (q (w 0x37960db897c9b63 0xca25a1cb430871 0x83c4d14def85c6 0x11ec7584e0387fa) (w 0x38a62ee8b069c23 0x28f431281b514b6 0x2ec47088a3715d6 0x12ec5148b569c5b))))) (q (q (q (q (w 0x2d5e08984eb17fe 0x131e23784c7149d 0xe0c18582691b49 0x19325ffc3850a86) (w 0xe626b8c31d1ae2 0xafc60347978f2e 0x260e0868982857f 0x1dbc2b484170bed)) (q (w 0x310a6d2c45d0e7e 0x16dc5e94c43822a 0x10e25e9c64f0c9a 0x14b42b44e5b80fe) (w 0x32ac2de4e6b889e 0x39b60fc8e409957 0x39be00180070231 0x39ce351873f0ad5))) (q (q (w 0x33625780cd0e09 0x322a740c1e90499 0x31401b801303d2 0x58c6368251049e) (w 0x322e166888f0d9e 0x2baa635c5dd18d5 0x212450b4e858c4a 0x3a040e54e8b800a)) (q (w 0xe1c64583848397 0x1b3c7434c8b8e02 0xd0c1c04e818e02 0x83434281ad061a) (w 0x93c0dc81bf040e 0xd8c38086cf04a2 0x83644786b2840f 0x358c057436382ca)))) (q (q (q (w 0x37760038ddc9d0f 0x2afa6adc3651ab5 0x1e6c21c4e93841e 0xe8a3cdc4570ad6) (w 0x164c5d681f3198a 0x25442934cc58b6a 0x114408c4e958e2e 0x18645ac852688a3)) (q (w 0x3a66040882096b3 0x24662a98919171d 0x123a74fc4751c51 0x12645464ea38166) (w 0x3aa61d28e5a9d4f 0x149a759c72b114d 0x19d43e84eb58932 0x1f4a760c7c71d7f))) (q (q (w 0x15fc59b4ed38ce2 0x39e673c85d89daf 0x3b6e38f888f18d9 0x1d6c4dd8a970a4d) (w 0xff42bf871712a2 0x3b9663e87c29dc3 0x3bae3db876d0fe5 0x237a776c76d0fd9)) (q (w 0x2c5447f4eef92ae 0x3bc64b38b159416 0x177432487690369 0x3bde6b785b71deb) (w 0x19dc1bf83470fc1 0x2f3c40e437f8cce 0x1a8c3c786f706fe 0x6143e0811f0d4e))))))) (q (q (q (q (q (q (w 0x1504032809f074a 0x31f433189d116ce 0x6d418e82df03c6 0xc2c13486d1134a) (w 0x180c321859917ee 0x7e477b83a30bb6 0x3bc477789d9162a 0x19dc77687b086ff)) (q (w 0xca2776c8af1dd6 0x198c3e18eed16ae 0xdfc0d98c6b050e 0x180c3218bf704d2) (w 0x7e477b83a30bb6 0x3bc477789d9162a 0x181c2db8e0a86ff 0x3bc44ec837f0c12))) (q (q (w 0x20dc33a881a86ff 0x293c4434b5796ca 0x293c2ba8a3316ae 0x363a1bfc37f16ae) (w 0x27dc1948caf0366 0x23ec312864d1502 0x25744428eff16ae 0x133406880ec910f)) (q (w 0x325c54849f789d6 0x1b544044a338cee 0x3be45198a91903a 0x10fc13187c309ca) (w 0x14bc10788ec9467 0x23b640d87db0fda 0x3bb44768677192d 0x44c17e825f0f86)))) (q (q (q (w 0x124451984ef0652 0x8e4119865b13ee 0x6d42ee8d5918d6 0x17941cf834105be) (w 0xc2c5408b150c5a 0x3bc474286250c9a 0x203a32dc37f110e 0x2a42476c8350daa)) (q (w 0x1f0c476c8ed0cee 0x240f1898713ef 0x17ec0da86d1063a 0x12ec33185dd0bfa) (w 0x2c5431685e50942 0x19341858a810c92 0x221c7788e850c4a 0x15fc3a88ca89467))) (q (q (w 0x2a4640e88090ea3 0x19dc41a8751101d 0xc2c32485991522 0x1a9a3a8c0f50c9a) (w 0x1f6c2a5857f15aa 0x237440d881d08c2 0x6d42ee8d590276 0x1d444c1831d0226)) (q (w 0x13ac27380f5074a 0x19342cc865b1466 0x189474286491502 0xe7c4438ef1162a) (w 0x23721bfc42d06fe 0x31ac15144618a16 0xdfc23087c68a97 0x196e12c859688c3))))) (q (q (q (q (w 0x6cc63589eb0cc5 0x180c2d8865b0546 0xf0478385db0c0e 0x142434a88ff0746) (w 0x259c4ae84750a0a 0x1f1a1bfc37f08c2 0x189432444619da6 0x1d4650a821a8d2b)) (q (w 0x221e41a86771039 0x23762ee82330cc5 0x1f0a548cccb15b1 0x11d446f4ad584be) (w 0x2fde2dc8bf896cb 0x18242ed85b7167d 0x2d4259fc60707ca 0x333c3314b5198d6))) (q (q (w 0x16dc2d685fd0c86 0x3bd43014bf9967e 0x2fdc1bf8b5117f2 0x37f2657c46116ca) (w 0x282c47f8d6f0b6e 0x221a657c461195e 0x193a664c20f1992 0x2d8c1084ccb8bfa)) (q (w 0x19dc407830f061a 0x15fc4ff8ea08423 0x23b410782111012 0x87c14387c31b9e) (w 0x193430d8627036a 0x106c2ba8e7d110e 0xfd459d84070812 0x2c1c3018acd0b72)))) (q (q (q (w 0x2cfc6578ccb1ade 0x18b41bf85e516ca 0x8463e38ebf08c2 0x27de1858cfb13ed) (w 0x27fe4b38bf716a1 0x1f0a5b2cc210421 0xabc19f4caf84ce 0x2b3470883a29997)) (q (w 0x2322667c4750a1e 0x251c121880f0cee 0x18b42f2831d0aca 0x198a464c30b0b02) (w 0x23240da85dd047e 0x229c0db872d0dba 0x30cc1d28cc50b26 0x39f427985ad1ba2))) (q (q (w 0x130c235884506fe 0x237a464c21113b2 0x8445b28461199e 0x198a662cec106fe) (w 0x180c32085b90a96 0xdfc23585db167e 0x4844a0454b8422 0xe946688c5d004e)) (q (w 0x2cf2667c4f318b6 0x259c4ae84751526 0x2cf66628b6506fe 0x12646678b790345) (w 0xa1c14687cb07ea 0x2cf41088cc5167e 0x180c320866306fe 0x30a45b28bed0a96)))))) (q (q (q (q (q (w 0x2cf41088a37083a 0x1f1c33a87d1198a 0x2d94108850f027a 0x31722a5c8df167a) (w 0x6ac24c8173086a 0xe946e889ff02a2 0x11c02584c3098a 0x30f420383a315b2)) (q (w 0x2c1c7148bed0bb6 0x259c5ab8e7d1192 0x2d9410884f306fe 0x23262a58cc507ea) (w 0x64c3f386710fb5 0x254e093813112a6 0xe943e5849918ba 0x11c23a844915fe))) (q (q (w 0xe84287840712ba 0xfd410884f306fe 0x145a4aec8c9198a 0x25745b2821106fe) (w 0x24cc1e781dc967b 0xd6c10d82ad0346 0x23bc71541dd8366 0xabc12883cf8d8e)) (q (w 0x5ac3e180e507e2 0x68c079893302d2 0x6d4119835d0472 0x24331834103ba) (w 0x19046a485b5036e 0x110465b85910b2e 0x2574251866700ca 0x3844202841d06fe)))) (q (q (q (w 0x23246628211146e 0x1f6a072cb3d0a96 0x3172079c7e50cea 0x1fb20b4c499024e) (w 0x4c451a87f70cea 0x12640b48c5d01e6 0x3844072888b074a 0xfd410884f3146e)) (q (w 0x2cf44ae854b198a 0x23242bc837f0f96 0x23245b2813c81cb 0x2fb407240f392ba) (w 0x8445b28cc501e6 0x28dc7088ec081cb 0x2d5a079c4610aea 0x4f6072847908ee))) (q (q (w 0x181c5b780ad0891 0x7764ad881882d3 0x5a66f0816911fd 0x193418e830b11d9) (w 0x259c0da862d160e 0xa6414987c302d2 0x194c303860303fa 0x179409e80e50cae)) (q (w 0x27fc33141699d82 0xa640da87690c9a 0x15d44b38e5f0c0e 0x3b04072813d02d2) (w 0xb8451984cc8423 0xe8c324864d17f2 0x176c32c8651036a 0x397c77b82110bba))))) (q (q (q (q (w 0x3940b4857512ce 0x33220b4cec1027a 0x1f0c5d88b9f13da 0x229c14985fd0e52) (w 0x2eac1d28e7d167e 0x17742ed81b515b2 0x5a4279813d0ba6 0x3b0407289671cbe)) (q (w 0x334431e8bcc8423 0x222a1bfcad91756 0x399c2c38065074a 0x1d8c3ae86cf0f1e) (w 0x10ac05484468883 0xe8422085d107ea 0x1f0c2bf820f06fe 0x9a41498599110e))) (q (q (w 0x8443038603160e 0x3b0409e80e512ce 0x4c448740a982d2 0x9c5d087c11862) (w 0xe946688f17000a 0xa7c14980ad0892 0x199c2a787cb1a22 0x38740b48c2109e6)) (q (w 0x4f42bc81791d82 0x2a407980e50152 0x2b9446140a9827a 0x23c3e08435041e) (w 0xa4c22387c300ca 0x38845f68b6104d2 0x3b040b48c210152 0x2a633380e5027a)))) (q (q (q (w 0x2a440b86771049 0x174c5af872881cb 0x15fc1d68b49171e 0x1b4c22a87b681e7) (w 0x350c29384af0abe 0x6d41628df5066a 0x1d9c14982870d86 0x82c10785d90f86)) (q (w 0x1d6c4dd8cdb06da 0x1d4c3a688e10e72 0x17944b3862d0b0e 0x15fc07283fd16ae) (w 0x127c15e8b58827b 0x84c1058e7882d3 0xcf47178d428423 0x1d843488739066b))) (q (q (w 0x5a4108836d0ec6 0x12dc309444187fa 0x12543ae875f133a 0x19e4108893506da) (w 0xec422081350266 0x2d5c2f2813d0752 0x27f2220c57f01ca 0x267428e82cb096e)) (q (w 0xcd222ac5cb0eba 0x5a209ac1350426 0x115429041338266 0x1e1c38684950a4e) (w 0xea409a81330d0e 0x1ce42c48587002e 0x1d743b086910f1e 0x16e422085cb0ec6)))))))) (q (q (q (q (q (q (q (w 0x181c30185990c82 0x39f45d584090bb6 0x2d5c279857f01e6 0x3941fe89670c5a) (w 0x2eac5d74133910e 0x4cc2d68b070bb6 0x4ce5ab89670152 0x199c0e082bb0d41)) (q (w 0x393433b87b6826b 0x5a607280a900e2 0xcd607286671c05 0x11060998269089a) (w 0x259c69d8919110d 0x127e22680e516ae 0x10dc38b875b13e5 0x174c22680e507fa))) (q (q (w 0x12142838e7d093e 0x2d5c279844112ce 0x190445e449f8266 0x30ac2e844af8cc6) (w 0x15fc1fe820f086e 0x108c69d888701ca 0x2a4220849f0916 0xf9c2268b5712ce)) (q (w 0x30cc44344418266 0x126469b83a5075a 0x141c73e844d09e6 0x4cc24283fd12ce) (w 0x5a424fc0e516ae 0x350469644418882 0x259c2d68d3b1a9a 0x35040da451d96ae)))) (q (q (q (w 0x1804143828d0a97 0x16222afcb5712ce 0x1940db84370e9e 0x23744f7863d84be) (w 0x18f631e82628d43 0x86c1b68c73130d 0xff4350863d040a 0x18142cc86410afe)) (q (w 0x1474443855f095e 0x1f0c24f848b0846 0x113442283e70882 0x259c5ab80e50266) (w 0x2a1c21b40e58152 0x1d843c788e10b12 0xff42bf836d0eba 0x2a451b8b4a8267))) (q (q (w 0x81431e444181ca 0x4ce1fe857f0266 0x20743388a371079 0x1134099449f81ca) (w 0x12be072847b0882 0x12bc24f85ad08c1 0x39423d86050b32 0x34dc1d6849e895f)) (q (w 0x1f2c24c83fd175e 0x13cc0548b4b1462 0x152c072847b089a 0x12bc3008287051a) (w 0x28da257c0e50ada 0x2eba2a5c0e508f6 0x12bc51885fb0152 0x77231ec0e508f6))))) (q (q (q (q (w 0x28c431e849f1692 0x12bc2e984410a96 0x12be072847b09e6 0x3c841398d4f086d) (w 0x152e33386710f7a 0x393421b88e304a5 0x165c0db820f0a96 0x34dc1d283ad093e)) (q (w 0x11041fe81dd0932 0x13cc05485050a1e 0x1f0c243847b089a 0x7760728667095e) (w 0x3942b685731719 0x89419e41dd83ba 0x398434b4441845a 0x20543388808893f))) (q (q (w 0x152e2bf87ce895f 0x1f2231ec0a90f91 0x1bec3e780a901e6 0x2a4230850b0f96) (w 0x3960ee80e509e6 0x3ce0cb8d290af1 0x3b020eec2bb10b9 0x6742bb40e581ca)) (q (w 0x22243e146978a7a 0x65c65a877a8d87 0x1d3e3218bc68e53 0x15da3afc65d1481) (w 0x19223b1c53d0326 0x217657587699b12 0x16b428e8ae3173d 0x194c5b78d3f1596)))) (q (q (q (w 0x2a442e86250ca2 0x350a28ec0e509ce 0x1c6c39c8cdb1a32 0x127c65486d90db6) (w 0x44c28e8967095e 0x139c27583a501ea 0x124476080e50f96 0x23643bd44af8932)) (q (w 0x3944b389530db3 0x190c3af48c99d82 0x3944ab8a5b1a7e 0x255c67a86250c4e) (w 0x194c42e475f81ca 0x1472471c0e50152 0x23243e584eb0226 0x3b040728499095e))) (q (q (w 0x16dc68544af8922 0x394685451d91fe 0x12140b448c992ce 0x1f0c32486251c06) (w 0x181422682690abe 0x39433388c90c06 0x128a464c9671d82 0x128409f490f9a8e)) (q (w 0xd743e18e7d11da 0x18040da81330f26 0xc2c5a882df089a 0xe843128bd30cc6) (w 0x3940548ee1121e 0x166431684af0bca 0x16b444385b90b6e 0x23b64b38ec11192)))))) (q (q (q (q (q (w 0x16b447684bb121d 0x39405488c90b6e 0x3a92464c9671d82 0x1e142c385270762) (w 0x1d84311878f0e72 0x15fc2e589fd0eba 0x6d444384ab058a 0x16dc2dc85ad0746)) (q (w 0x259c3168ec10b32 0x29144fe462387fa 0x259c07283fd0afe 0xe8c1df84a291db) (w 0x23b44438e850b22 0x174c2ee85db0c46 0x12bc76080e51192 0x194457543bf92ce))) (q (q (w 0x9a42268e028947 0x6d414387c302d2 0x189c2d6864f03f2 0x12143338d3b15d6) (w 0x259c74284a3160e 0x1d32464cec101ca 0x10442c3813d164e 0x39f43c983ad166e)) (q (w 0x181c2cc8d891dc2 0x12bc07280a90c06 0x2324443857f07fa 0x39f209ecec1077e) (w 0x2a46c48ee10f26 0xcd23a6c88701ca 0x18943e18ba902d2 0x1924134855f036a)))) (q (q (q (w 0x3943a686051a82 0x4f422689671d82 0x4f61df88c9095e 0x18b407289f70c9d) (w 0x4f42dc8a3d12ce 0x259c46485e501ca 0x1664324413d9d82 0x1df473e861b1dae)) (q (w 0x15fc09e852911c6 0x221c25780e507fa 0x3b044b383bf1192 0xeb442e8e7c827b) (w 0x186c3ae878f0b0e 0x23b44fe85cb0b32 0x4f42e983fd0afe 0x259c1df88c9110e))) (q (q (w 0x12bc76080e50152 0x16dc2fd8af4827b 0xec4018867882d3 0x15d42268cdb086e) (w 0x32c22a85290efe 0x1ce430c85270a42 0x1d743b0899d11c2 0xff4316857f0b96)) (q (w 0x1ce460e85268197 0x10da19ac76307fa 0x149c39b871b1652 0x1ee422685ff183a) (w 0x128c3b18e1d0aea 0x1d842e782051bfa 0x174c1fe80cb066a 0x12bc09e84a302d2))))) (q (q (q (q (w 0x34fa065c0e51d82 0x3b0409e86530d2a 0x5a6072864901ca 0xcd62c38b350a4d) (w 0x4fc07684a90999 0x161c597875281db 0x146209fc57f075a 0x49c59483fd1d2a)) (q (w 0x1f2c09f87e30f72 0xd7c46e80ed1306 0x113430082df0ebe 0x23fc2ba8d3f0cc6) (w 0x1d8c054864d0e52 0x25542d685b70b32 0x12bc09e80cb02d2 0x32e23080e51d82))) (q (q (w 0x3b621b89611615 0x334a09ecedb086d 0x3b0423088ff0cae 0x57426e413f8ae2) (w 0x1c644a887270a4e 0xff41d687930e2e 0x5a45a987b882d3 0x121c3e0806f0932)) (q (w 0x4fc2ba844d0902 0x133c06580e50152 0x39436c8ec108c2 0x19dc3d8413f9d82) (w 0x15fc19a43bf8f6e 0xeb41fe81310932 0xf9430488870b32 0x32c46d84611d82)))) (q (q (q (w 0x221c24c8168866b 0xcd422684851d0a 0x1bc3e183bf0526 0x39409f88db00fe) (w 0x4fe23080cb1d82 0x192444385990265 0x113424286251d0a 0x3b04149846101ca)) (q (w 0x176c248862282d3 0x181c6c485d30bba 0x39405483e50c12 0xa4c0b484611d82) (w 0x1fc03787c3077e 0x32c76088db1cfa 0x1804099413f827e 0x3a1432487b90b32))) (q (q (w 0x1f040378a5b0c4a 0x11342438d910f86 0x39409f851d0aea 0x4ce23080cb1d82) (w 0x237a09fcdfd0c15 0x3b0454086251a7e 0x4fa0b4c46101ca 0x31fc3278b9303f2)) (q (w 0x367a19acae30b72 0x11340b186a90e36 0x19740fc860b1862 0x4cc3338a810c9e) (w 0x32c3e08a3d0b72 0x3b042308169066a 0x237a054c0a901ca 0x39405481790db2))))))) (q (w 0xa640d140a99d82 0x236469f813f0a7a 0x3941cf85b70902 0x3b0423088df0196) (w 0x267 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3173083187703512645638),(13,63),(14,13356040329),(16,1035927981128999055),(17,118761685377159),(39,16712081601),(40,1117027412192166038),(41,4543774792309250200223153719959688),(47,4787153802823830214726680507973770),(49,515044717463179285298995609736),(64,74961887142613322904313953),(69,113809252556943),(78,932345739924816007),(84,105564458721359),(87,136352395354240),(90,53198934889708114599313542),(93,74962256289190918019350625),(94,936862535235395630),(95,62871522110316105037914252),(97,106692426361853992660893725),(101,105563787632719),(102,28110587807869520008265734),(103,16175136961),(105,8117414157133615882380),(107,118209916428351),(113,9150620989088540393569),(114,14564196481),(116,386576056749472643801173466243810168381466),(118,1622788385185755927267226132029454),(121,1013430876665798801),(131,212949565034410780403521675274),(139,7969961829223346978962),(141,117659959279767),(143,157232310509582),(153,905329089828626511),(154,319423592784867597357481844778),(157,10604478619),(158,198094285300995596590237564942),(162,869290946491195534),(163,828762948898177171),(165,66498742218955219549765772),(175,10551816850933027127318),(176,27808208715940888291000334),(177,10551816850933027094542),(178,10551816850382935736334),(179,72543814295621553272455312),(182,130872972202277947478245423),(193,123155906691105),(194,1008911880251736097),(196,85771571437601),(198,8265069192107898028065),(210,134702590951592),(211,6752224489640446550161),(214,222104838832168),(222,13208413748962376736809),(229,50180425800181940729301195231133532202),(237,127007486042247),(238,270246767659106330),(239,106114483216529),(250,1080959577744744497),(251,1049435481946030249),(253,7674741838959682371724),(255,8892371092701952991391),(257,15637487750),(259,1072094762045691440149412593678),(260,932357286340444298),(262,19261292606),(264,4132561606654650630150),(267,914327493124669579),(270,117651435413527),(276,968387729405624455),(279,1049465171377447046),(280,62266173752288553118916752),(282,70372771119130),(287,1121528813870096557),(288,8707655931444491026493),(292,3288653839),(301,8265069165717538734161),(302,1013406134097330321),(304,792729752825872427),(310,1085468127255666827),(312,100949475365906288218857486),(317,792320315233275877970132860945),(320,33851841631294956146851856),(336,123158188507169),(340,1080969475564880016),(341,126456722907200),(344,2029371555880986820614),(348,74962293182702160753385680),(351,968375087236817043),(355,4722875442958214365213),(357,13726043988679308509266),(359,15053052128636160344140),(362,126034796609696959604080660),(364,129757137494162),(365,1360166256665550862),(370,1085491220019650705),(381,1823999081979174918),(395,7121168378859754864656),(411,1414163271698956314),(412,172627352502314),(413,172627352502298),(414,172627352436762),(415,172626681348122),(422,71333560143779537324466315),(426,869290946961080477),(433,4722645723090717425678),(436,69519986919886462005698694),(437,1121523862846480534),(438,199018181943338),(447,9187514495932623872204),(461,216059672625224),(467,3210111814629904146450),(482,14564352146),(487,166580038549551),(498,1121528813870252208),(501,571993284664942018605995933830),(504,1080969473349263407),(507,3099408829990284967942),(511,1121520016703504534),(522,224852208476166),(527,4361238061868040971532107659731082),(531,1085491219214500000),(538,10604478491),(539,1504246261309063182),(540,1504246261309030414),(541,1504245711217672206),(542,824246153319178382),(544,172630640795674),(552,64684283645937042425307282),(560,16644571265),(569,116562259992721),(578,132505379938449),(591,136352328237113),(602,1747432393037717551),(611,75264487721597473333584079),(612,56826155070416369027793036),(619,1540279456911474758),(620,1540279456911474710),(621,1932092624492609558),(622,1540278906820018198),(623,977399330801049742),(628,972895727079022663),(641,4427619445341766123592),(649,1117015867454570701),(656,190221686292554),(657,190221686292506),(658,190221686226970),(659,190221015138330),(673,96718788444595699669393440),(674,190222021836829),(675,116010759012502),(676,12987052816778052313120),(677,1884259),(678,932332544376094855),(679,8892366595151921602767),(680,190221014786059),(681,12322888959833724805134),(682,10551929453568162258958),(683,38688541092472550863355921),(689,869295341987176495),(690,9187564043223361241256),(691,12987084341976316444704),(692,12987084341976316379168),(693,12987084341976047943712),(721,235301998436383),(722,85771571175457),(724,36271648864101102483046444),(725,891425031574052344718489354278),(727,1842007985816502312),(736,1117024664486740134),(737,8486466158036507517062),(751,9187564032779745624237),(759,2596448044912654345107853088849952),(775,123154966519841),(791,13651135607830917881938),(794,199027511091242),(797,67706930236360894685855894),(798,12885958734),(799,869291496448516256),(813,1040440377453437071),(815,123159127523403),(818,7932820615056191471750),(820,1040432130646196270),(821,28455206974),(828,213856219643910),(829,14462490573459618586630),(830,216055242899462),(831,7932924206644854997131),(832,213308745809960),(833,220455571390504),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,2596428235151315392007591835336736),(839,280418924218536144620065417015387203223566),(840,3547451),(841,27717009470),(842,136904768684245),(843,123709554925713),(844,207996898847090930422877839366),(845,3186967),(846,136905640738984),(847,3514653),(848,22290587508572581914658436784565139894686962016330),(849,3383583),(853,468430992270090319),(854,104584701383991391013838879),(855,218256548134952),(856,216057524879400),(857,28992077886),(858,1040449725315334286),(859,3187015),(860,123709890822301),(861,162181455118376),(863,30829305680793252013359110),(864,1013428677173059743),(865,127558852468782),(866,11142617080943813640206),(869,62871780463815627174445190),(871,3547439),(872,972895730972352647),(873,218258695880776),(874,4427723037477165260847),(875,1121502422369714342),(876,132506252411040),(878,3547447),(879,1085468127255675049),(880,3350841),(881,176475643133978),(882,2287666508608571752462),(883,4759701368863879151642),(886,13208332681418425950255),(890,15906513073),(892,911196412064095052748571549750),(893,9187564043225710379214),(894,1085481871218172070),(895,436897546729029661),(896,3547457),(897,222656742391880),(898,3099395317538511470598),(899,10551929453568162258970),(900,1288082824104239118),(901,911181903773496907051444265040),(902,224306009833544),(903,64685206127272410331078795),(904,824256598410469415),(905,30830486416546749686562822),(906,3383631),(909,3481935),(910,68009899709672679297040544),(913,3383639),(914,2842967),(915,3449175),(916,123709554942097),(917,3514711),(919,2810167),(920,3383643),(921,127008022847623),(924,3514715),(926,4722762847470307696671),(928,106115221414045),(929,12766074746088867758106),(930,34156139369260888915304480),(931,1824024375511933004),(933,15503646889),(935,9187582058721449509030),(936,114363102232747),(938,136904768463032),(939,4464548965584470523936),(941,3416427),(945,123709554942109),(948,75264635318065312367788238),(950,216198622784774161),(952,67706930173310499835478155),(953,62871780364736984255660168),(954,7932676465779898843167),(955,9150598488137800474784),(956,711654512695713825),(957,123709555277984),(960,7464483870335431241857682461565031),(964,114363102478407),(966,1121502422235340957),(967,3449191),(968,720663362090942603),(969,1504258906229702735),(970,4722645732437975711782),(971,7121294493948610674848),(972,4722659250934311682080),(973,316946805790526174150630047758),(974,27918336062),(975,28186771518),(976,96718788228421268019609629),(977,4722830402015615115326),(978,132505983885488),(982,864786795631353905),(1003,3210107309380807507974),(1007,4722659247634904252433),(1012,1013405584475693119),(1021,8265069139324829949967),(1022,25390357135280415329894415),(1025,75264635367607107359219900),(1026,869295345477476524),(1027,79167991570447),(1030,166578159345678),(1049,203417436479543),(1056,8264925050529462878257),(1057,100949475365906288218857546),(1058,14832836817),(1059,113813011112078),(1060,1035943925054292115),(1061,8486331036855090684078),(1062,132504104575136),(1063,2941231),(1064,86446682316374402262106134),(1065,1085473625686335657),(1066,1035913683047817277),(1067,1288063580436160534),(1068,86447346399141264261390358),(1069,1013430876934512799),(1071,170436718682167),(1072,6826115061372641673377),(1073,3383599),(1074,105565331505215),(1075,12986944725439260139551),(1076,923333041904107668),(1077,83022926962826),(1078,4722911482202137542712),(1079,4722803382616941117472),(1080,4722803380417380991008),(1081,1121523863249158325),(1082,508960089508675613),(1083,3481959),(1084,576517381850382374),(1085,8486150848330982481935),(1086,4464634545523806371902),(1087,100615380738099),(1088,1117024664621293736),(1089,1117024664487002310),(1090,1121528264047395029),(1092,127558852468911),(1093,977397681265098894),(1094,38689795660246588066226193),(1095,3547423),(1096,576494839311622158),(1097,91277699689437103546294314),(1098,11806425149669892284448),(1099,28723642430),(1100,1771099123350495289358),(1101,1080969474155085885),(1102,8486470661086043586694),(1103,8486322025257252274310),(1104,101167351095319),(1105,869295345209041068),(1106,12886327359),(1107,188022394642502),(1108,116010826260627),(1109,100949475365900790123339790),(1110,11142617133720371707918),(1111,1008911880251637793),(1112,911162559004888571988586995760),(1113,8356652372349728709480075435048992),(1114,1013397337400287374),(1115,968374535870169230),(1116,11437526296992653131814),(1117,12766074727397840896026),(1118,132506722082992),(1119,118211527385238),(1120,8892366588004559020166),(1121,153519073715405641344901922830),(1122,2629947),(1123,1013416029701980302),(1125,1085491219147391136),(1126,1121530463808848073),(1127,932341340871843994),(1128,6715330993791345016878),(1129,11806492703664571285536),(1130,3514721),(1131,1085473625350676640),(1135,15033958529),(1136,3514703),(1138,10603733055),(1139,86867257516055),(1140,9150670554526924595375),(1141,1612355194636263494),(1143,3416379),(1144,2580767),(1145,67706930164301650977751182),(1146,87421711769734),(1147,3099395317540793450536),(1148,576494839311622166),(1149,123709555335328),(1150,1040449725382910154),(1151,15101305032),(1152,100066161745950),(1153,3481903),(1154,199018517487658),(1155,8264857495984155508782),(1156,963879732268687506),(1157,26296202859679909463449626),(1158,153521491862174761384094679062),(1159,8486475167988299972808),(1160,2547999),(1161,12886196287),(1162,9262120979),(1163,4722830383871055749134),(1165,7121253956603356643485),(1166,106114617548960),(1167,1040432131183337622),(1168,9150593984536427307062),(1169,2892119),(1170,3514655),(1171,1121530459983323305),(1172,9150593972441799458873),(1173,4427475312559356477480),(1174,4722803382616404246560),(1175,869293696008708268),(1176,106115221545133),(1177,932341891634380959),(1178,213310893555784),(1179,869293695874433184),(1180,788217906391629963),(1181,106114953126063),(1182,788217356300238987),(1183,12617969311018801094687),(1184,932341340804694166),(1185,1085473625686343855),(1186,4464548963385447268384),(1187,170428060852262),(1188,1085481323139948679),(1189,1121502422705234089),(1190,8855486620551492485288),(1191,132506252452049),(1192,3416411),(1195,1121528813467664568),(1196,8301760000130882355338),(1199,113643749955257346237980728),(1201,198094285153421644000561152017),(1202,136355549806721),(1204,8855364983771751915550),(1205,67706967138865037788299420),(1206,1085463728873414798),(1207,1013397337870090382),(1208,172635338539055),(1209,11678236735),(1210,106114683740217),(1211,100063678832697),(1212,1040432130981970062),(1213,2596428236360241211622221278478368),(1214,14508844000472858901004302),(1215,10469515325),(1216,157232310509590),(1217,972895731307700371),(1218,9150670557827942449320),(1219,96768768655499),(1220,1040446426780582031),(1221,9150598476591048949917),(1222,4722645723640808783886),(1223,132505715417264),(1224,72543814295617704243101838),(1225,3481969),(1226,7674777880953391005831),(1227,12886392895),(1228,136351858475181),(1229,96718788228417968880746513),(1230,3449203),(1231,932356736584630410),(1232,113812742193290),(1233,198094285300995605387404460046),(1234,7084382987553988771984),(1235,4722911475605067776056),(1236,190221686292511),(1237,118208171532426),(1238,113812742193233),(1239,98967926169768),(1240,124524082079557739306483744),(1241,38385170492571267276562906955636801562),(1242,7969961798984629567622),(1243,1918659564040838266886),(1244,414376247842562070),(1245,3416435),(1246,113810124955694),(1247,1360121175480778766),(1248,113811198697502),(1249,9150670554527931424966),(1250,824246153117778054),(1251,100615985488010),(1252,936862532081139847),(1253,8486466158039661658246),(1254,123158188392481),(1255,106114483224721),(1256,96218408665226),(1257,136343804387383),(1258,316932297389292595606989307930),(1259,2891904),(1260,132505379938511),(1261,8486452634044761030790),(1262,932345738918355079),(1263,172627352543258),(1264,23287824446),(1265,7084261359569871495198),(1266,1035925232752582790),(1267,96217938935951),(1268,783720904639381663),(1269,136355885293748),(1270,3481963),(1271,103915594293390),(1272,96218677321870),(1273,199018853031983),(1274,544971292731113504),(1276,1085481323139809415),(1277,8265010643115799986209),(1280,70372771119151),(1281,93698170950976262201860146),(1282,118211392749703),(1283,132507057422504),(1284,1013416029702013078),(1285,1085491220020134095),(1286,123708011454494),(1287,6789226074625692450975),(1288,101167351906355),(1289,75263934283211826116313222),(1290,114363102224523),(1291,8486470663288824971398),(1292,9150454358654328406176),(1293,132503030833198),(1294,8486326528305781686406),(1295,1040449725315760270),(1296,69521130766659259036942470),(1297,118211594215559),(1298,995413729243398294),(1299,995413729243439254),(1300,936862535503962271),(1301,8855301946026721869968),(1302,9150670557827942711496),(1303,134704738697416),(1304,123709622509772),(1306,1013430876397363357),(1307,136904298930380),(1308,576517382118817834),(1309,72846045642424522569400353),(1310,1121528812863414441),(1311,8154433776310325674119),(1313,7932820615056459964554),(1315,9187577558973267247304),(1316,1121515067424448672),(1317,5050914267817201515230301978230923),(1318,233653469265962),(1319,123709286916303),(1320,932356186829086879),(1321,14429577351),(1322,8486326530506415587462),(1323,106115020226720),(1324,79169199546399),(1325,132506252378321),(1326,1013428676904624273),(1327,123709555318944),(1328,203416564064306),(1329,968361891486376071),(1330,136905573728361),(1331,1013416029701955726),(1332,1013426478418329745),(1333,106115221528736),(1334,123709823721632),(1335,172636010537010),(1336,936862535571259531),(1337,851275998561566879),(1338,126447528566823),(1339,963886330949066886),(1340,119310837670039),(1341,12987016787981636993041),(1342,136902151184556),(1343,3383424),(1344,136905573990569),(1345,118211594494102),(1346,828762947421692051),(1348,8523206506205483950226),(1349,1013430876196315281),(1350,576511335341735962),(1351,576511335341875262),(1352,8523409193479966417100),(1353,9150670554527864299720),(1354,8855450584058294812829),(1355,13652220971491749609499),(1356,73752592532275843088703636),(1357,87421577420828),(1358,8006783231187345358982),(1359,9150670554527931408584),(1360,8892375597952793968813),(1361,1288047087694618646),(1362,86871888756769),(1363,1040449725517127830),(1364,62871780463815627778539664),(1365,114363102093451),(1366,594278924532754719190731579454),(1367,13577312604388730871887),(1368,132506654793897),(1369,13577348635934797389872),(1370,1040432681274704047),(1371,95662813470735),(1372,9187577559523492823249),(1373,4178631995601699008750118306447494),(1374,1013416029702013070),(1375,70372099964954),(1376,4722645736836559159318),(1377,1121520016233603229),(1378,114363102478471),(1379,1085491219147604103),(1380,15975159621249294188566),(1381,8486475169637500305608),(1382,8486466158589753508040),(1383,75264635363109005894017224),(1384,1121520017039089872),(1385,8486331036855090659496),(1386,96768433111086),(1387,7932924208295196156042),(1388,114363102494918),(1389,792729753228730503),(1390,13208413754460270772294),(1391,824256049930616982),(1392,8486466157489234174016),(1393,136904701575337),(1394,105563720744993),(1395,136904701305001),(1396,1044962121505947848),(1397,1121530463808970968),(1398,936862535235461255),(1399,1085484072322023622),(1400,1080992019110232231),(1401,190221686226975),(1402,123709555343560),(1403,75264118786712700272099528),(1404,1121528814004240556),(1405,1121502421832769696),(1406,1292567181070221326),(1407,123709354016928),(1408,7895918111459421577231),(1409,98416425255046),(1410,1040450275608510671),(1412,87971601760395),(1413,86441110967250403264249873),(1414,827009236169709322316370542671),(1415,1121530462130938039),(1416,15089828482505968271366),(1417,1842020078430904330),(1418,1085491219751690447),(1419,8117288055794293702795),(1420,106114483200145),(1421,1040432681274490926),(1422,123708816728209),(1423,98967926202513),(1424,10470252679),(1425,86446460955412530855272480),(1426,101167351849095),(1429,1040449725516931207),(1430,4722645723640808816662),(1432,12765561273608269152262),(1433,106115489857593),(1436,436884902009831455),(1437,69521130771167260804972683),(1439,9187564033879257505968),(1440,106114953126033),(1441,100953275899579284265820174),(1442,7932924198398517723281),(1443,200666509836360),(1446,716158662213771398),(1447,72542670448848202592682128),(1450,864795044720591016),(1453,66498742345067554189582476),(1454,118211594018951),(1456,14832697501),(1457,4132561606655254822952),(1459,118761685942470),(1460,132506654941382),(1461,1085473625686147217),(1462,136904701567177),(1463,132506990485703),(1464,132506990485680),(1465,1504253408134668358),(1466,123624987840968476690931730),(1467,116008611299462),(1469,172626681389082),(1470,157783274373146),(1471,199018182058061),(1472,136903225057464),(1473,968375087236645023),(1474,15503794342),(1475,1040450275608092807),(1476,124524082079557739037982752),(1477,229255959822386),(1478,1085491220020101280),(1480,1085491220020125856),(1481,14430118089),(1482,127008090284233),(1483,1117024659587473438),(1484,203417436438547),(1485,36271648864107700828045352),(1486,1121502422705299632),(1487,1044962119358202024),(1488,100616455241874),(1489,127005875232903),(1490,1121523315238314134),(1491,136905572950073),(1492,1121528812594897041),(1493,136903762043084),(1494,136904701501641),(1495,1044962121707339982),(1496,136904768413877),(1497,7674638247921580048399),(1498,576524530555174974),(1499,16644833409),(1500,1121520016703463627),(1501,8855148803289835233310),(1502,127006882062511),(1503,123159866687693),(1504,544757697290793402271590924428),(1505,819742003734659211),(1506,932332544577454225),(1507,101167352152230),(1508,1080992019110232241),(1509,127558852731087),(1511,196819561537606),(1512,1414217154882404402),(1513,9187564034978970435768),(1514,9187564044322335940742),(1515,136905641001160),(1516,7674777891399758135430),(1517,846849518089030855946956030024),(1518,118761685901513),(1519,123709890961623),(1520,59485062437019035034756677438475403335),(1521,12953559208),(1522,1842034374364004401),(1523,819750800968704143),(1524,106115221397649),(1525,1121502422705299616),(1526,121510599155912),(1527,576511334804742173),(1528,96768767647783),(1529,972895731106373779),(1530,792356585258650822265140543520),(1531,1121528812326559913),(1532,616566985941897781339550613689),(1533,932353985255563403),(1534,103915862761640),(1535,6490943056779763504144774376947744),(1536,205064556347464),(1537,792356585627828932753825857568),(1538,199018181902347),(1539,968375087236792467),(1540,1040450275608486035),(1541,6774938895399978805198602399047727),(1542,1117024664487125199),(1543,100067437764751),(1544,130306356682952),(1545,131957301878956),(1546,188022394642454),(1547,136903627759817),(1548,111225898316026437949849648),(1549,824246703410593939),(1550,126454307012635),(1551,130873009199294453656182826),(1552,14564319433),(1553,106115221487776),(1554,136903694680245),(1555,136904298963161),(1556,136904298856608),(1558,70372771053594),(1559,8892375600151817486536),(1560,117659959279639),(1562,1121520016837714127),(1563,205060126621702),(1564,9187582063123053093072),(1565,932333094467453073),(1567,190221686292509),(1568,972895730300936330),(1569,972895730905047175),(1570,1013428677374443677),(1571,1639371844329545772),(1572,1819489987075645487),(1573,4722803380417514962973),(1574,9187347838004714799261),(1575,1085463729074946190),(1576,113811198722191),(1577,96768768704678),(1578,127558852403369),(1579,1040437628540108969),(1580,1013397337870123150),(1581,936862535235526815),(1583,1013430876330262673),(1584,869295345544462493),(1585,12987016787981905813536),(1586,8486430102296889712670),(1587,8597218666330316988586),(1588,8523364137141049614495),(1589,132505111339181),(1590,10551816850933027127310),(1591,10551816850933027151886),(1592,96218677100583),(1594,203417436569655),(1595,74962293209700666021634215),(1596,16107184225),(1597,8486322008206566809616),(1598,7933036814229268979851),(1599,8486497688185728516296),(1600,1612355194636263462),(1601,1572927),(1602,130304208887976),(1603,69519949819178848744783919),(1604,96218408771726),(1605,8782600290678562532121020840796174),(1606,1121531010343116975),(1607,1040432681274695830),(1608,11806492703663765823505),(1609,86441110980777694820778001),(1610,8892339564757392293904),(1611,67707557569739948162424879),(1612,968361891486474387),(1613,127008023109798),(1614,8523364149785366216838),(1615,31131758528153741401669642),(1616,15053088161831360036940),(1617,229255959691314),(1618,10847144907794660253719),(1619,9150666051475844939918),(1620,170428060852246),(1621,8855486620552029077654),(1622,91276814245717717129936913),(1623,93469629595694),(1624,8486326528305781686415),(1625,8855473083357954695207),(1627,15503319175),(1628,117659959222411),(1629,824246153319137418),(1630,9150666051476381884584),(1631,136905372786854),(1632,11142878382631873282095),(1633,4722722307926835838990),(1635,8302030247448095752349),(1637,172635338391578),(1638,12885418039),(1640,1035947225669755014),(1641,1121528814205796553),(1642,8855486604058213810342),(1643,711647911263723535),(1644,927828394320977935),(1645,183623811194950),(1646,13577312602188029632529),(1647,111225898279992691517685777),(1648,5801338646820774734514814108164128),(1649,927828395126538267),(1650,1080950782457413659),(1651,576496489652813853),(1652,8523368657784717525126),(1653,788217906391597191),(1654,12323352882822146080782),(1655,75264635255001721230229672),(1656,8301958174457740894356),(1657,4722722301327215681553),(1659,1040449175492542598),(1660,576514083986341917),(1661,12416573609),(1662,15502729255),(1663,38689205310397431878516767),(1664,1117025214175502509),(1665,1080977169931051089),(1666,8486430115490425069607),(1667,4665486586533057196152111932555398),(1668,4722803374368858832922),(1669,136904768725208),(1670,106393072833234457305251872),(1671,9150634525731381903510),(1673,10469777501),(1674,12885418031),(1675,510083890325488161882828259462),(1677,106115288719532),(1678,614090803336724210853124243600),(1679,101716906614955),(1680,126456051818550),(1681,10603716663),(1682,7121289985400576934031),(1683,436884902143983645),(1684,123709286916241),(1685,1360121175547961382),(1687,9187577558973266985127),(1688,1008923428546789520),(1689,111225640025577860217970735),(1690,96718788228417418722279441),(1692,576949579437753854169768378502),(1693,1121528814205984944),(1694,576504738070642702),(1695,1085491220020134100),(1696,1121526065158389941),(1697,190221686267930),(1698,1103505617925578959),(1700,131957033476281),(1701,199018853187631),(1702,136904701239465),(1704,1121524415823773900),(1705,4464621008333423632416),(1706,1013423729169260689),(1707,188022327394326),(1708,1099008064873668765),(1709,508942496047685664),(1710,70372771160090),(1711,788217906391629969),(1712,106115154485408),(1713,1121523865061171383),(1714,869295344940548256),(1715,38690090848697359949873208),(1716,30829527068746484547903494),(1717,123709823844433),(1718,869295894964731965),(1719,1121528814205788361),(1720,1121515066753458342),(1721,869295344739156113),(1722,38689795628726339617931296),(1723,69521167655635563243274390),(1724,233653469462570),(1725,1080981022584717456),(1726,38690090848697359413002288),(1727,126449676312647),(1728,136354475982937),(1729,972895727415115923),(1730,932341891634380939),(1731,972895731106373770),(1733,1294399),(1734,106115557130408),(1735,9003092095590183960748),(1736,8892344068353730928655),(1737,1040449175492542607),(1738,113812943519882),(1739,1044958273215070297),(1740,8855364996965891448886),(1741,8302025744398761451680),(1742,1013428127618662560),(1743,183623811194894),(1744,131957301805227),(1745,23575750664013640577925126),(1746,124524082295749764014538784),(1747,824254949143756935),(1748,752189109372567687),(1749,86441110967250403264217105),(1750,87421711687819),(1751,196819561537574),(1752,8523368657784717566090),(1753,34156176172663297475444776),(1754,9150598488137800417440),(1755,213857092198406),(1756,106115221594288),(1757,106115154485424),(1758,869295345209016488),(1759,7600761199081552486428),(1760,130303940485286),(1761,15906463915),(1762,9039733359065101942926),(1763,8855306450726129352848),(1764,9187577550725185020087),(1765,557135284479358203315394576518),(1766,8486470661086043488339),(1767,8486331036855224877224),(1768,1121530463808970936),(1769,824246703410618515),(1770,75264635363083714307678375),(1771,569517103240364572985693126790),(1772,1121523862846406824),(1773,75264635363083714307678358),(1774,96768768565387),(1775,1085497267669303441),(1776,1013428677307007121),(1777,9150670557827942711495),(1778,50474424068028620913950734),(1779,11437733509854981972018),(1780,963870386218524806),(1781,1751930493697449994),(1782,279803768429039432424491483185),(1783,1103487474238668968),(1784,1013430876934668495),(1785,72541379050645752696397851),(1786,13726043988679308247090),(1787,1121528813467697312),(1788,8301994203254759858316),(1789,963870386285666455),(1791,9003024538845316522144),(1792,13872496542763753201720),(1793,2951834870252172599310),(1794,136189122091238943172161781766),(1795,16624648679265192862998538),(1796,1918659564041710821382),(1798,1121502422705283232),(1799,9187347846801076322464),(1800,1121528813870391501),(1801,1121520016233693344),(1802,9187491980133442781341),(1803,1121520016233332893),(1804,1121531013564604623),(1805,1823983689688825871),(1806,1085491220019667089),(1807,1013430876330533009),(1808,1085489020795486384),(1809,1085495068646301872),(1810,9187582054325886066848),(1811,1842015680384425999),(1812,1121528813870252205),(1813,172627352502319),(1814,9187564043776405807287),(1816,75264487744095128357609640),(1817,1639371844329496620),(1818,614089594226320047600206848140),(1819,936862535235256395),(1820,1837530227933798444),(1821,61479228949250066016293922292340416522),(1822,103916198355110),(1823,1288072927291637791),(1824,101167352111273),(1825,9187564045975429062868),(1826,1121520017038999712),(1827,1121520016837714065),(1828,123709890896017),(1829,127558852329543),(1830,7600923328665922953231),(1831,96768164479022),(1832,172626681389087),(1833,66497856824778177679360139),(1834,14314966166514163875880),(1835,9187527987483609186358),(1836,8486150848334338334799),(1837,12322785372643577421855),(1838,9187577550176570228920),(1840,136351656190009),(1841,136352327213111),(1842,127558851551271),(1843,166029477404686),(1844,824254950418817166),(1845,12987084341975443939360),(1846,100617193644201),(1847,117658348609675),(1848,8560329681782592356519),(1849,10589007612393806233632),(1850,100953792367942524675424320),(1851,8265136755452319170704),(1853,14315218390085811142728),(1855,136904768684089),(1856,71948177324236739686803869238558982158),(1857,113260167282715),(1858,1121528813870317781),(1859,1044953873759264896),(1860,1121528813870317752),(1861,69521167655635012883234963),(1862,136903694917816),(1863,292759816450072593),(1864,1049439880529477801),(1865,70372100005914),(1867,100949106403997718168084494),(1868,614087779804550414239657631808),(1869,8486213872887242481694),(1870,9150512902143969075257),(1871,9187564043226247192749),(1872,203416228519991),(1873,72543814259587258091184289),(1874,27179311110),(1875,576511335677280282),(1876,12323321301549594304543),(1877,702640713217318928),(1878,864776896872423488),(1879,188031052603479),(1880,1121528813870252237),(1881,235851150450758),(1882,190221350682650),(1883,132505111232685),(1884,1612345848115945519),(1885,1080963428250927248),(1886,8855364976073895190575),(1888,16107700353),(1889,199018853228591),(1890,1085481871486615720),(1891,132504104665261),(1892,105559626096671),(1893,86867928686625),(1894,828762948831158441),(1895,86871888371745),(1896,79171347423311),(1898,136903694672053),(1900,113252852031503),(1902,10469236763),(1903,1121502421430018193),(1905,131955220553809),(1906,7933036814229268684846),(1907,869295894763380881),(1908,1085473625686122641),(1909,67705675718117652122951712),(1913,8892371093253386789040),(1916,8486452642841458229398),(1917,127006546518185),(1918,1103508916796055759),(1919,1040450275608486038),(1922,69520355917831526730317998),(1923,8523373161384681005198),(1925,91282754745888277596069918),(1926,1121528261564096681),(1927,113257281757265),(1928,8855504605810728960144),(1929,235851150450710),(1930,616568195125877223662843969680),(1931,1035937327380496551),(1932,616566985941969825737838313646),(1933,824246703410520199),(1934,8523364149783822516363),(1936,9150512881256066572303),(1937,932332544376094859),(1938,1414163271698866205),(1939,238047489024014),(1941,106115154436265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a09fc6251a7d 0x121c2bb80cb06ba 0x39446f85751d82 0x32c09f86628197) (w 0x177446f846101ca 0x237c09988ff1d82 0x6d416f89568197 0x4ce69f86250cc6)) (q (w 0x17ec0da86270c91 0xe8a099c5750266 0x14e429a8a5b19a6 0x23341d1413f8266) (w 0x14d429c813f0cba 0x2a446f80cb0266 0x2a60728ec108c2 0x10da065ce851c85))) (q (q (w 0x14a438d8575089a 0xff463681610d52 0x295406f817681cb 0x4240038005014a) (w 0x2a6054863c8267 0x266c37b88631981 0x9a414387ff06ca 0x32c69d87b3031a)) (q (w 0x205c0da85dd1752 0x2b8c2d68e850152 0x3a241858aeb0c4e 0x276471481b48197) (w 0x3a1457186270196 0x1a4c5c440cb95d6 0x17745fb869c827f 0x5a6301864f0c92)))) (q (q (q (w 0x6360b485b9140d 0x33ba19acaf902d1 0x101445b83a30c4a 0x25455584471676) (w 0x23fc457813e877f 0x2a418586430cc6 0x194c21544558b6e 0x118631283a3080a)) (q (w 0x9a423084550c99 0x181c641823b0532 0xcd46358009077e 0x5a42db85b9031a) (w 0x161c1d286ca88ab 0x20742bf879f0f1e 0x2464183bf08aa 0x16e42db85990152))) (q (q (w 0xcd4143829902d2 0x2fe21dfc18d0c0e 0x27945e3884917e6 0x16e419444558c0e) (w 0x15fc15d88108653 0x1244309861708c3 0x349c3f644a389d6 0x21a442b87d50fe6)) (q (w 0x42c06c80d1115e 0x112411784a301ea 0x255c30d86250746 0x26742db83290c9a) (w 0x19444b89250f3e 0x1f0c33589031cce 0xa1c1df845510ca 0xcd463581690532))))) (q (q (q (q (w 0x2a40c6860704d2 0xca643d87f4845f 0x2f3c3e743bf979e 0x399c0328449074a) (w 0x1e7c335878f1206 0x166405488650f86 0x181c143826902d2 0x212a22ac18d066a)) (q (w 0x1b441438c6b17f2 0x1422a82c10c0e 0x5a40c68335045e 0x21c0c18890831b) (w 0x2242043c0a900ca 0x21c0298183077e 0x2aac3c78f230f82 0x2a6425080090f3e))) (q (q (w 0x282c26687c3074a 0x195c37e8b3f15b2 0x265c17085990152 0x16dc2ed83a30bfa) (w 0x193418e85b903c6 0x5a40c682030c4e 0x4fc3ba881a810f 0x265c3e08ae50152)) (q (w 0x31f404f89d0845f 0xe943c78bce8583 0x23c224879f0f9e 0x2d8411782c10546) (w 0x181c33182690a52 0x2c5436881e3010e 0x16e42cc80a917f2 0xc744cb830b0366)))) (q (q (q (w 0x634313864d05be 0xcf2043c1690b6e 0x32c043416991e2 0x206c4eb8568810f) (w 0x1bda0c6c8af0152 0xb061c1822f94fe 0x244c45780a9031a 0x11e423a844d0682)) (q (w 0x3a344ec418d810e 0x636043818d0616 0x2a440d87a10fc1 0xc2c1dfc92d066b) (w 0x2764312864d045e 0x11d4457844d0152 0x200a22ac91308f2 0x11c44ec8b610c4a))) (q (q (w 0x21c0c684550947 0x1a4c4d8881a831b 0xc2c59c87c688ab 0x22bc05487c108aa) (w 0xd04489847908ea 0x3864401864d0616 0x636043818d0a52 0x11560c4860f1035)) (q (w 0x200c2518529077e 0x1934540830b16aa 0x2a43498e190dee 0x265c23a8479089a) (w 0xbf46ac88f2877f 0x128e04f8265036a 0x2f5401480030411 0x140878ba0895f)))))) (q (q (q (q (q (w 0x272c4c18008899b 0x170c0b94519880e 0x28746ac81130356 0x133428c8007036a) (w 0xc743248a3d095e 0x35640d544af8c9a 0x271465881b506d2 0x128c25780950136)) (q (w 0x11c423a847913b2 0x180455c8a3d08d6 0xefc326831d0c92 0x32c043818d1c32) (w 0x1a32065c7c9010f 0xf7c2c843bf84ea 0x264c33544a395d2 0x146674e8816895f))) (q (q (w 0x19ac09f89931161 0x157e39584dc8a3b 0x1e722dcc275027d 0x273c6b245cf9946) (w 0x5922ffc1a11ae6 0x10cc26e461780fe 0x2c6a219c52702ca 0x2c04636462381ea)) (q (w 0x2934335463d8fe2 0x1a762d886088cbb 0x1fbc3f988750fed 0xb7c43946fd8faa) (w 0x6c40d982a48e2f 0x19246f7864e8e9b 0x1d764f6866a8ea7 0x86131802104bd)))) (q (q (q (w 0x33723afc4570ad5 0x14bc29247618b32 0xbbe17785aa8eeb 0x11222d5c8e1112d) (w 0x2664763477d981e 0x19761fe865c8fff 0x2022401c1991861 0x12643a146f98df2)) (q (w 0x21261fe85268e87 0x218e3f7885d8932 0x24fc65486331065 0x1c9c39d86dd0202) (w 0x1cd624c8735133a 0x19aa432cb6f11fd 0xd438248739206 0x30fc57980c9095a))) (q (q (w 0x31b400687391a12 0x48c5968897124a 0x12b6496886f07b2 0x26da43acadd1039) (w 0xcf4019800d0416 0x225c4928b2d18da 0x21ee00d879d11de 0x221e27a84f90e19)) (q (w 0x1e4a076c06f01d9 0x347c1ca48b18b56 0x49c3ba48c9872e 0xd1c05487988eeb) (w 0x225a0c3c375030e 0x23361d684db89b6 0x111c22483e117d9 0x236e53580a891b3))))) (q (q (q (q (w 0x7cc05580190055 0x193c1f985950892 0x14442d983bb0af6 0x340c1fe80ec8033) (w 0x1e82015c7bb1052 0x2ae0aa88e502fa 0xfce05489130f39 0x1fb23aec75d0ba1)) (q (w 0x237648980a9027e 0x94246fcaf30fa9 0x3b2440d487390e6 0x287c300821691c7) (w 0x24c0898c7d1796 0x239656486b2842f 0x2612195c32b0725 0x24a2476c1af0bba))) (q (q (w 0x1b8a478c30b0726 0x2afa19ac335068e 0x9d412646e38576 0xd147048c6c91e7) (w 0x223c07e830d061e 0x1acc4c6813f0f32 0x1a0248cc3750152 0x5746f5833b0686)) (q (w 0x2b046db8e5482bb 0x1a44158815d165a 0x5761ba80a90d66 0xd14187807500f6) (w 0x1bdc1c283871232 0xac61ba80a90d26 0x7ac179832f0705 0x254e1ba80a903ce)))) (q (q (q (w 0x29b2244ca950911 0x1b446149558326 0x10ee03f843a92b7 0x1fca4aec8451c41) (w 0x337c3d549618e8a 0x298441149678fee 0x15fc41a4985904e 0x26c64a883f29337)) (q (w 0x1f0c3e68c790ac5 0x2c740ce8e44938b 0xeb46ab49d78d72 0x23ec61a8c2893ef) (w 0x293c61a888493fb 0x281e29c840693ff 0x1f44257c4af0bf1 0x11242b989909467))) (q (q (w 0x2a468a88969323 0x2916297892c9483 0x1fda526c4bd094d 0x2934326496192c2) (w 0x143c7464a6b878a 0x2a1e509864c9503 0x2a56681825b106d 0x1fd42bf8b8b07e5)) (q (w 0x2ae6134813e9533 0x15600180550169 0x23e2564c3fd0279 0x33644be48f98036) (w 0x6746948e1695f3 0x143c5344b078a6e 0x2c7458385770af2 0x2d12583c19d14d3))))))) (q (q (q (q (q (q (w 0xa143e14b15832e 0x2c9e22d84389637 0x33dc0018cb713a1 0xa3c1cc4b2983ae) (w 0x296c28a4b2f8342 0x3a241f284c3131e 0x348c1b14b359ba2 0x29f41c9436382aa)) (q (w 0x233c06c8174966f 0xc2e140d9813e 0x37740598aaa8b87 0x2a7654e89909673) (w 0x334259ec1d70f85 0x24c40da4b4989c6 0xc1c18282dd039a 0x2d2e05783211bb6))) (q (q (w 0x2d460da81cd18a5 0xe4c71e86551ba9 0x59a5a9c0af0642 0x2454e8a150332) (w 0x99c4c880270782 0x9c04f811882cf 0x16f42cb8c9b02ce 0x2fac6b88bb107da)) (q (w 0x1b5c71e8bc701b6 0x375206dc0af0642 0x2bc19080db191a 0x1f245a98289051e) (w 0x106422440db9696 0x163c4c842898896 0x2bc1908b0f0c96 0x2c044be87f08833)))) (q (q (q (w 0xeec28a819909b6 0x130c4c88f07074a 0x5e407a87c309e6 0x11242268a3289b7) (w 0x136c74385990b1e 0x8e414a8beb0832 0x9a442581f1036a 0xbfc0db80af0642)) (q (w 0x2a8c0cc87f689b7 0x26460bc87e5106e 0x136c1c981d31b19 0x34ba519c0af0642) (w 0xe4c51986558caa 0x136e057832109b6 0xc8478a8419169d 0x2cb220cc1b1015e))) (q (q (w 0x28ce18b87e10246 0x2a760bc81a10336 0x11342574aa3814e 0x9a42cc858f0892) (w 0x2bc5f58a570e2e 0x2c040ca8aa29603 0x23646f04aa38ac6 0x20dc0d084771c3e)) (q (w 0x6c40f084191546 0x3d43e1856309b6 0x6845194419804a 0x28ce107879489b7) (w 0xbfc19086551e09 0x21044be87f285ff 0x3514582497d906e 0x284c5438e6f11fa))))) (q (q (q (q (w 0x284003804712fa 0x74c5a7817902d6 0x940db80f50642 0x158c17f897d80ca) (w 0x2b45f542ff8f86 0x5e426d4a13973a 0x136e05380f50ac6 0x110c5f685790f99)) (q (w 0x163c26d8a570162 0x1c5c1a88b0f07da 0x158c0d881e105ce 0x284c04780250f86) (w 0x2c6057841905fe 0x136a1a8cd730f2d 0x284c05883510336 0xc8420c82ff011e))) (q (q (w 0x2faa058c7c3015e 0xc840ca819b9c7a 0x2a74190819a85ff 0x3d42b180a705fe) (w 0x3aec5e3419b815e 0x66c0578321173a 0xc8471e87c30162 0x94a058c0b1015e)) (q (w 0x66e3748903100e 0xcda17fc3cf1a55 0x2eec1078df30336 0xd645f5419b85fe) (w 0x9a451942ff833e 0x1f0c0cd8341173a 0xc1c18282af036e 0x2bc17f83210162)))) (q (q (q (w 0xe640f88b4e8337 0xf3c0cc819a879f 0x2bc19083070bfe 0x2bfc38e40b18162) (w 0x2ff20cdc1a108ee 0xc845f583991ae6 0x158c05887cc8833 0x83c46140b18f86)) (q (w 0x6643f78ce319b2 0x20940bc819f09b7 0x1f0c0588ebd0ac6 0x38f238ec01b01b6) (w 0xc8438e8beb079e 0x1fba1e7c0af01b6 0x3a9a38ec19915f2 0x2a2c41185291d06))) (q (q (w 0xb9c5878dc90a16 0x35cc11c81b518c2 0xf3c0d08beb0732 0x1f0c2b180b1104a) (w 0x6c057832101b6 0x35841a88bea8163 0x19cc41281a101b7 0x66a173c3211052)) (q (w 0x212c28887170b1e 0x2fac1cc8de106a2 0x1b5c1908b2f0342 0x36e19080da8337) (w 0xbac26280d101dd 0x3463138353184a 0xd5c0da81cd1389 0x2fa40688b410726)))))) (q (q (q (q (q (w 0x1b5c18282e70336 0x2592077c0b10642 0xa545ce419b8bfe 0x19cc3e642e786ae) (w 0x3bc20c81a10fa2 0x1c72077c0b10336 0x66e0bc88251d7a 0xbae3e8866d0fa5)) (q (w 0x262a1a8c0b11e1a 0x1dda1e7c19f18c2 0x27ac6ff856d17be 0x10661cb88fb1ac2) (w 0x114236bc2eb0161 0x59c64d809f04ae 0x37541f681470b7a 0x2ec46dd8c251bb6))) (q (q (w 0xc846e38d610c4e 0x2fb4422844282cf 0x332a12bc6410cc6 0x1b1c093830511de) (w 0xa2412687e112fa 0x3bac1d1820f0322 0x6dc0bc87c30642 0x2c3c32986251be2)) (q (w 0x371c5e3858f04ae 0x2e741348bad0642 0x18f430884d684af 0x83c2e88435067e) (w 0x23bc3ad8727124a 0x1b1c36486cd07ea 0x66461a8d2b0856 0x1454279817905fe)))) (q (q (q (w 0x194c31283a50746 0x192c6b18bcb0b22 0x9a4788823b04ae 0x2eb40da8357173a) (w 0x1f0c5e38dcf036e 0x95e1908b4f1b8e 0x209475e82ff09b5 0x1f0c5a7817904ae)) (q (w 0xc841a880ef0036 0x2c43e886730dae 0xfb453c8cd48163 0x2ec46128ddb1baa) (w 0x24c40da82578c4e 0x59c5e342ff8642 0x6d20b3c32103ae 0x24c417f81671c62))) (q (q (w 0xc841a880ef0162 0x138c36540b18dae 0x31bc3df40ef8232 0x78478b8aec82cf) (w 0xbfe5db80ae83c3 0x48c4ad4351809e 0x6c474880ce8857 0xd461a880b08887)) (q (w 0xc7c18d84751d89 0xe3c1c4841888a3 0x23fa20cc04f08a2 0x11d447d85791842) (w 0xafc08a80ee88a3 0x27ac16e8517060a 0x33c2fe86630986 0x181a077c04f071a))))) (q (q (q (q (w 0x282c07783930cb2 0x68420c847511fe 0x1ed2077c4510332 0x22b21c6c7f10eda) (w 0x130e367888f023e 0x130c21a873b0a45 0xe363e1838d0932 0x1a445bd44db80ca)) (q (w 0xfd421a85250e76 0xc0415784db088e 0x46623a87c30232 0x46400380a11b29) (w 0xee430489e504d2 0x2b641f183bb077a 0xe746108a0b0a52 0x5e40d0819901de))) (q (q (w 0x11d41e7841908a2 0x1f24058804f06a2 0x2cb445082348143 0x75c4c4826481df) (w 0xc7c0da88ed1d6e 0x466148831b0642 0xa4408c89311b79 0x6c40d78b508233)) (q (w 0x2843e482910232 0xbac05740a18162 0x4662c78af08163 0x1f42180cec90f99) (w 0xc6e3598701112a 0xc7e40e8a611031 0xd461d1898f1a7d 0x15aa1ddc4fb0acd)))) (q (q (q (w 0x2eac04343bd89f6 0x7440f04087885a 0x1fb40bd87b0879f 0x32a20cc7790fb6) (w 0x11bc00c44db809e 0x69e09b81a68033 0x150a291ca9b138d 0x14f451a45438cea)) (q (w 0x1b261b788928c7b 0x1d7a36bc01b18dd 0x6c37247178ce6 0x20633780808dcb) (w 0x369234ac50f0d29 0x6c3d0471d8ce6 0x1de61b288f28ebf 0x15213dc67104f5))) (q (q (w 0x2cec5664055835e 0x1e5e00d8d268ce3 0x215a3d0c3731185 0x141b4437386e6) (w 0xdc61b8890c86d3 0x3a62411c01b1c05 0x6c0c3484b8152 0x215e04f8dd6830f)) (q (w 0x1a32449c01b19fd 0x19b46be468d8cea 0x22b633a8bfe9143 0x17ba244c39f0911) (w 0x19d41df45ef8cee 0x34619280d0877f 0x322a33ac01b1365 0xd94740436786ce)))))))) (q (q (q (q (q (q (q (w 0xb1e0c582c69187 0x111a256c01b0959 0xe12479c477011e 0x2d221c2c3750152) (w 0x18b4040490d804e 0x256e3368d668103 0x38c23cdc6730f35 0x19cc6ba4965863a)) (q (w 0x26260868e8a92fb 0xefa244c3a10911 0x19dc163436586ca 0xefe49987c2858f) (w 0x1faa4c5c0f509b1 0x3c1c620498f93c6 0x326c65b83c10006 0x304422349b3993a))) (q (q (w 0x67c2bb4847908e 0x110e22181b4938b 0x1f424f1c3b1136d 0x19b43dd45f18be2) (w 0x35fc26b4a138f7a 0x149c308836c946b 0x283650682fe8c23 0x1c0a543c19f0f7d)) (q (w 0x3792298c5330a62 0x18a428b470381ea 0x14a42ba866307da 0x1c0c181438d871a) (w 0x21945b34703860a 0x1c0c16c856f0a6a 0x6640bc838d057e 0x283417f81a1033e)))) (q (q (q (w 0x17f430082690f86 0x3b1c0da80cf0726 0x3d40b1438d90a6 0x1c7c67b84eb111e) (w 0x296c1d284bd0872 0x1134333842d0b2e 0x6dc57e81668e07 0x198c02f80030e06)) (q (w 0x3adc2b9857108f6 0xe3c68d85dd11da 0x5e405087c3071a 0x283417f81a1033e) (w 0x294c051405f8cce 0x75c4c382651652 0x10b402f829111d2 0xbfc0d081990142))) (q (q (w 0xd5c1c5844280bf 0x19b43e8805f06a6 0x1e9a02fc0af0fa6 0x2834050805f00de) (w 0x1f0a02fc2ff0342 0x27bc1cb40af989e 0x17c42642ff8506 0xe3446b8d64871b)) (q (w 0xec264405f80be 0x1f9c33687e4871b 0x17e02f80b08887 0x6bc058c9311b9d) (w 0x160402f83210366 0x28422d87a688f7 0x25940da44c98342 0x1c0e2c0805f0ae7))))) (q (q (q (q (w 0x6c402f83211d99 0x21961908bc690a7 0x17b412848d780be 0x6dc0e6858b0f86) (w 0x1e3c38181b111ae 0x154c38f87190d9e 0x2841d686670992 0x6d2264c6730f9a)) (q (w 0xe64381cd6110a6 0x17c19084c90e33 0x7343e1447b88f6 0x6dc0da82510993) (w 0x3bec3e748e98cce 0x304c3314a0d836a 0xc840d08e5d0a2a 0x29e42cb451580be))) (q (q (w 0x371c6ed8dd51537 0xd4c4b285b30a2a 0x6c43138bb1184a 0xc84050842d141a) (w 0xc8438c84cf00be 0x10da23dc47b00be 0x284216825b0cbe 0x59c3e0425b8ce6)) (q (w 0x2494470825b0332 0x2f1c0db82510d9a 0x24c41c987c304d2 0x50c33382e706ae) (w 0x11ec46d81790366 0x4620b3c05f0642 0x2e8c55d411987c6 0x10b40d989311aee)))) (q (q (q (w 0xc8408983050142 0x75c2b9425b80be 0x6540f8825b054e 0x17c1908113060e) (w 0x7340998a1c84b7 0xd5c0da8efb03a2 0xc1c12d8b9d1b76 0x28421681950226)) (q (w 0x162a099c05f0642 0xad415e802f13c6 0x23a400485ed0442 0xc0c41a8025036e) (w 0x79477d8c07060a 0xcec19e81b5055e 0x2e746dd834106ae 0x19cc02f83210142))) (q (q (w 0x399c4b58800839b 0x240c0e682690266 0x1a9c35488ef0f1e 0x1fcc36b81230d4a) (w 0x5e4339882d0266 0x2d9a0e6c14302ce 0x193c76a8bc70232 0x17c1908a810a16)) (q (w 0x7340b387cb0233 0x17c6dd886482cf 0xe6446d8702839b 0x17c190816703a3) (w 0x17c19081d082cf 0x335c0cc87b683cb 0x24c417387c300e2 0x96e02f83210142)))))) (q (q (q (q (q (w 0x6840e68cd90991 0x214c050842d0332 0x200473487b685cf 0x4cc3f9807f00de) (w 0x19405082e7105a 0x1bf41478ab68607 0x10b44168133155a 0x6d46dd81790142)) (q (w 0x4ce333825b0606 0x4643f8806f0f69 0x28409981990342 0x1f0a08cc67303ca) (w 0xb9c66c81b504ae 0x28421681990342 0x228a099c05f0642 0x1bc40087b7051e))) (q (q (w 0x33da12bc0a100fe 0x15cc0eb8c8f021e 0x1edc03888011e56 0x4cc12b87f3032a) (w 0xc84050842d04b6 0x46426781d100be 0x59c339805f0642 0x1c43dd41198286)) (q (w 0xc8449888048267 0x4643e8416780be 0x19cc3e681e5150e 0x6cc5e341198fa2) (w 0x25920e8c05f0642 0x10b40d88c251536 0x17c19083070142 0x24ec54d8d7083cb)))) (q (q (q (w 0x25cc0eb8c8f156a 0x17c19080a1085a 0x2e7432a81cc84af 0x6d20e6c05f0642) (w 0xc8442989650162 0x7360e680b180be 0x68412b8cd910e5 0x73408c842d0332)) (q (w 0x95e05087c304d2 0x6dc12b80db169d 0x36e429805f0642 0x36c0e885ff054d) (w 0x7940da40db90a6 0x36c0e8c93103ae 0x73402f832110a6 0xd5c77d81b481b7))) (q (q (w 0x73406d8b9d1b76 0x210465640db80be 0x1fc36b41cd8f6e 0x7340538195062e) (w 0x19ac44b8903124a 0x6dc41b87e10036 0x4643e188d70ac6 0x36c1cc817906b2)) (q (w 0x17c1908dbb173a 0x36e6dd81670142 0x214c02f832103a1 0x2262058c0db0162) (w 0x65418b807f041e 0x35846e38179014e 0x158c05080db04d2 0x28608c80b10f86))))) (q (q (q (q (w 0x28446b81b71465 0x46405887c30036 0x22aa050c0db04d2 0x4c407640a78b56) (w 0x2c600d842d0cbe 0x17e02f804f0141 0x1eda050c2730f4d 0x2c43db40db84e6)) (q (w 0x3b624c85ce8163 0x1f1a0b3cb231049 0x3b3c3e641cd80be 0x4ec01e815283a3) (w 0x94276413b8282 0x1fba0f2c3c70b2e 0x4c442442578262 0x4c40b4811e84b7))) (q (q (w 0xb9e0f88ade82d3 0x20920a0c0430281 0x28a058c7f30162 0x31b2181c005000e) (w 0x53c0c2420d841a 0x263c3fc414f82f2 0x207c188883e8643 0x14bc256447b9026)) (q (w 0x1fcc5648824895b 0x13b6107836c8993 0x14563fb827f0f55 0x1ec22b1ce7318d9) (w 0x15ce054881719e6 0x1fb22ffc27f0f31 0x1fca32ac9130ae6 0x1fc41446fd8ff6)))) (q (q (q (w 0x5040a847038fee 0x4ec0a641418076 0x5361d684d68277 0x285226bc18f1e35) (w 0x4043fa471988ea 0xc946dc47b59022 0x211461747f1851e 0x115c40b47fb8982)) (q (w 0x28dc3274801903e 0x20b60fa8798900b 0x21063ea834717a1 0x1222074c3d901d1) (w 0x28ba1eccd29090e 0x122629e869714da 0x3674518847707b1 0x30e433143d9963a))) (q (q (w 0x212632b86028d2f 0x12ec5278a7111f9 0x1f12429c3c1160a 0x3894331486580be) (w 0xfa430085bc90e7 0xab44eb835e9133 0x190c331838905be 0x30940da42df83fa)) (q (w 0x16b40fe88ff05be 0x1db43f742df8b66 0x130c38f84390f66 0x1b0414187c319b2) (w 0x2cc0bc844d04d2 0x15ca1afc5750aee 0x193c18588dd027e 0x362c05482691132))))))) (q (q (q (q (q (q (w 0x75c3a788888713 0x18ac23481af0712 0xe2615481b30742 0x1fdc41482b1103d) (w 0x19ac4c986f90bf2 0x362c1c487530b32 0x5e422681af04d2 0x11a40d983a10c56)) (q (w 0x207a1c4c0b30152 0x17e43f287bb030e 0x1664054866b1326 0x2ca2261c9970ea6) (w 0x6bc44c864318d2 0x4fc38d8e748ae7 0x1d3e3e5801b0cd6 0x2224185890f15ee))) (q (q (w 0x1d8c26185730c9e 0x9a405482a90712 0x2cc0bc844d035e 0xe84315839d0aee) (w 0x15d423481b30cc6 0x66a1c4c239047a 0x165c61881b71046 0xe9444c8cd916ce)) (q (w 0xa0c1af864f0f86 0xe2402f838f0d82 0x15641d084690c56 0x198c0d781b304d2) (w 0x15d42bb80b3089a 0x22020cdc239047a 0xd7e0d783e917ae 0x1c04054801b1805)))) (q (q (q (w 0x2e7c14180a90d66 0x1a540bc81af04d2 0x6c331819b06be 0x8e411e85750aee) (w 0x130e00189a08713 0x2a400d81791805 0xa0c05486b30e02 0x66c1af869504d2)) (q (w 0x15d42bb801b0cc6 0x21422b9c239047a 0x5e44c887d31142 0x2e5c0368a128ea7) (w 0x249448188971cce 0x13ac618476d8d52 0x6643b6875301ea 0x15cc3e182a9138a))) (q (q (w 0x113413485590712 0x66c1af8695097a 0x15dc059801b0cc6 0xe2611c823d0aea) (w 0xe2431588611009 0xd7c2bb81af0366 0x8f433185750336 0xc2c3a743898472)) (q (w 0xe8c52788051726 0x2a422681b30c56 0x20744af88208ae7 0x1a4c3c5813f103e) (w 0x3064410474f8152 0x1d4e054881f103a 0x17dc2cf859d1b65 0x1754650459d8bf2))))) (q (q (q (q (w 0x16740f7883d0d12 0xb343e885f90bee 0x264c3a787530f32 0x12ac34a801b0cd6) (w 0x2a415488890ae6 0x66c1af838900be 0x198c30d821f04d2 0x15dc0598179089a)) (q (w 0x66e11c823d0aea 0x373c7338bf51c99 0x1acc38086cf065a 0x22940bc81af0366) (w 0x1a3a10fc7c30152 0x14407a811319b2 0x2ba45cf83a5036e 0x1f0c10f85910b26))) (q (q (w 0x120423a8695114a 0x34fc3008287052e 0x6bc0d982690336 0x2cc0bc844d0cc6) (w 0x8e411e85750aee 0x14e429a8d508337 0x2b64741421f8336 0x1b9a11ec01b1d4e)) (q (w 0x10d410789b91202 0x66414187c31862 0x133c11e80a90232 0x209a08cc1790932) (w 0x15ec08c857f15b2 0x66c29c853d0a52 0x1ee414287e88233 0x8f6134879d19be)))) (q (q (q (w 0x6641418ce10f85 0x5e411e86670152 0x223c4c9857b1076 0x148439d873712a2) (w 0x14f408c83fd0d56 0xf8c2db88990b32 0x6bc294821f11fe 0x1f2a08cc4990336)) (q (w 0xf8c08c821f96ce 0x342c0cd853511fe 0x27846a141198336 0x8f61d688ea8337) (w 0xa163ee8347102d 0x1d0a14bc49904b5 0x30b2154c0a913c2 0x25d44ef435f841e))) (q (q (w 0x1a2c35288ef1952 0xd6450c43898d4e 0x1e8c3e7457380be 0xe0c2a1847a8d1f) (w 0x5f43f246958152 0x298441d417d8fee 0x24641a746ab9062 0x99c13486f100ca)) (q (w 0x6dc0f4825f0d5e 0xb34102820b0f86 0xcfc7288ca905f2 0x1a9c477868b17a2) (w 0x4c400d89810d4a 0x33a2357c2bb0faa 0x1b4447e8449008e 0x1b465f08586808f)))))) (q (q (q (q (q (w 0x126460a8725187d 0x49c1a38c2c8dcf 0x1c960bc81708de3 0x21bc438852f1b7d) (w 0x1d0e1ea870c8e6f 0x104e20584130b95 0x1d3e0f781e90b11 0x1db669d842307c9)) (q (w 0x1efc3e6818b0f8d 0x201627d88708fd3 0x99c44f80290985 0x83c36444c3813e) (w 0x21465558f229063 0xbda430cb5d0011 0x7c42b24881893e 0xfc244cccbf1a76))) (q (q (w 0x1f1a451c47708ea 0x1cd44d448ab94b2 0x277415047358932 0x149a46bc05f02f2) (w 0x23a624c88db8262 0x43c2a648eb87ea 0x244e03683669203 0x244a48cc0731621)) (q (w 0x30d42bb491384e6 0x257e70b89319c2a 0x1fd24b5ca610f71 0x1b43fb497394c2) (w 0xef441a47bb8f76 0x1f021dec82f107a 0x7d409f482f9156 0x26465348ae492eb)))) (q (q (q (w 0xc6a04ec0030139 0xc6e3e1805f0152 0xabc74949b98616 0x43c48083050242) (w 0x17c054809d0f86 0x2cb448c836693af 0x1f4438e87c10e1a 0x1a4c35984f509f2)) (q (w 0x21c422689949233 0x265602f80a90036 0x1c743e08415110d 0x105634987d11232) (w 0xddc20a8b251329 0x734005805f0152 0x6c04e87c30f96 0x356c3e8441593ae))) (q (q (w 0xc6c3e684151233 0x6c04e87c3039a 0x6c04e81cd1372 0x26560028da6882b) (w 0x11244dcc47513fd 0x275e0ed801f004e 0x180c16c830b1e31 0x2fb413485db070e)) (q (w 0x63459f8511146e 0x10b400d8ac708ea 0x7340ed805f0152 0xc124f0c09d000a) (w 0x28dc5f6841d05b2 0x237a16cc0050a22 0xb642ba85290a7a 0xc2c1a38ac507ea))))) (q (q (q (q (w 0x278418d891913fe 0x290435987390e02 0x7340ed805f0152 0x275c00d809d0f86) (w 0x5e44af8ae485b3 0xb6602f82d90637 0x240220ec50b1885 0xc16c89dd12b2)) (q (w 0x61a16cc41d000a 0x7c4e4441d84fe 0xc8c0f08ba091bf 0x237c04e800503b6) (w 0x7841e7830683c3 0x76e04e81db11be 0x1e9a0f0c7df0f6d 0x11e402f80a90fbe))) (q (q (w 0x2743e181cd03b6 0x32a1e7c2d911ae 0x32e02f842d09e6 0x386433185fb0c95) (w 0x1e643f0834116c2 0x6c3db8c97030e 0x32c438847108f2 0x1f0c46b83cf0616)) (q (w 0x76c22681cd013a 0xb6402f80a90036 0x76e08a8a048197 0x32e06582d9082a) (w 0x9021e7c1150451 0x9061c3838304d2 0x32e16c88d70195 0x2f4c25e840515dd)))) (q (q (q (w 0x6c451542d989ce 0x345428e8944882b 0x1aca3efc27506ea 0x239c35749019186) (w 0x5e402f81990fb2 0xff40938eb48d5f 0x326c300877c91cf 0x8a23bec3c11796)) (q (w 0x326c64e8be7004a 0x8a614483a2804b 0x199248cc50b0af5 0x1996046818f1b5a) (w 0x33da114c3c10451 0x374a4acc1d71746 0x65c6af49c98326 0x5dc0c88b2093af))) (q (q (w 0x32624f0c11102ea 0x18fc0f149e38322 0xa3c046819504ca 0x32e231fc00500be) (w 0x17c08e4a0581ae 0x319a463ca67118e 0x2092506c233047e 0x1ac6db419b8336)) (q (w 0x1ae00d816302be 0x363a0b1c19d07b1 0x34a42448df900ae 0xf6629e8579163a) (w 0x298c6d68c990011 0x15dc5458a368913 0x286670688c89427 0x2d8a0a4c2e10291))))))))) (q (q (q (q (q (q (q (q (w 0xd2c4f982530372 0x1d6c48185330692 0x1a94354816102d2 0x49c1078e3f00fe) (w 0x6e61a08b3282c3 0x32429343499582 0x225c39c812b165a 0x27ce09c89388697)) (q (w 0x7da46cc8d90af5 0x3e421941f7835e 0x2dcc44344338936 0x128a24dc4d316ea) (w 0x247a515ce290b5a 0x62c52242d785ae 0x112c02689a08317 0x272c0268d94923f))) (q (q (w 0x28fc6744a2f879a 0x36742bb848d10a6 0x1bd416f48539462 0x196c28584490232) (w 0xb7e1e08bcb181a 0x5ca32dc39d153d 0x49c3ed438d871a 0x28fe1f88e669467)) (q (w 0x1b4c15b84970c31 0x2d8c3b287670cf2 0x7b42f582b78bb2 0xf5c01a80110456) (w 0x1b3c6d782530f2a 0x26ec33588770d66 0x15fc3ae840f0f3a 0x125e12c87c287af)))) (q (q (q (w 0x19ac43b878915b9 0x1f24527801b0cda 0x176628587d30a0a 0x1674134824515a9) (w 0x81411281b707a6 0x1d742c48add0b96 0x1dbc43b89ed0da2 0x19ac30f861d07ea)) (q (w 0x166c43e85d90d26 0x15fc54987d10cda 0x142427984cf0f9e 0x28c4204850b0fa6) (w 0x1f1a2c4c7c90036 0x17c3e180a91202 0x964086826902f2 0x247798b91181e))) (q (q (w 0x142c5298c0d1936 0x19420d84050036 0x293c2c488fd1e0e 0x43651887c90a0a) (w 0x1e9a12cca590f81 0x10ec03887c1116a 0x1c6c66d441b80ca 0x116c441866b074a)) (q (w 0x1f0a21dc5e50cda 0xa443df87c102c2 0x181c0bc819f0332 0x1f4452d85db1722) (w 0x2a2c3e287a70876 0x1f4c2828a3100be 0x23fc00d810d0a16 0x186c33141618a12))))) (q (q (q (q (w 0x166446986390682 0x181c301817904d2 0x162652d85db1722 0xd1c0558675093d) (w 0x1efc21a8ae50f82 0x106c58e80f30f86 0xe9453c87a71986 0x16243e888830876)) (q (w 0x225c380878b11c2 0x28c427986b314fe 0x10b428587d30a0a 0x23fc08683fd0036) (w 0x5843e380a90a12 0x5860b187a681e7 0x173220dc9d10f85 0x1c3434485d70416))) (q (q (w 0x18744f68add0752 0x19ac3c782d10e9e 0x6c3cf89a710fa 0x1f44336859b0afe) (w 0x434518840909e6 0x142c3e980f30f9e 0x142c07982b8821b 0x436282810d14b6)) (q (w 0x11d4023c3c1008d 0xb462d58cda8573 0x23fc5b383e31091 0x10ee0868d3f14b6) (w 0x6643d38dab0f81 0x223c3ce80a90342 0x14260bc873b12a2 0x1b640bc813101c9)))) (q (q (q (w 0x1e9c3e0806f0036 0x282c3e48575090e 0x1626086843b0a6a 0x14d4505839f1595) (w 0xada2cec10d0876 0xcc13d85cb044a 0x27b41d483b10a66 0x2a3c69e8701133a)) (q (w 0x1acc3cf866b05a2 0x8961fe857f0eba 0xea429887850595 0xb445478225133a) (w 0x1674248801b0f3e 0x1efc05487c70afe 0x1e9c2c487630332 0x15d43e4844d090e))) (q (q (w 0x10ec25585351416 0x1b640bc85e50f9e 0x22043e24225821a 0x165c07a8113036e) (w 0x1acc1d286dd09de 0x34f215bc0a905a2 0x3a1415b87c100de 0x1f245ca88ff1a7e)) (q (w 0x2a408682250572 0x10d403780e4856f 0x5e44e281990f82 0x1e9c15c87c90db2) (w 0x2e5447f8575090e 0x113415b810d044a 0x23fc2ba84870f4e 0x6c112810d172a)))))) (q (q (q (q (q (w 0x1efc0c387a681cb 0x43413a87630e52 0x8963e380e50fa2 0x31643d3841d0f7d) (w 0x1f4411287c313ae 0x3572112c7c701ca 0x48409c87bf068e 0x1f1c05487c5044a)) (q (w 0x11342e3897a844b 0x149c61f85290aea 0xd1c37b89d50e62 0x12443df827f1922) (w 0x48409c87a702f2 0x22dc58a817509d6 0x1f1c05482250226 0x3943e8801b000e))) (q (q (w 0x230c38f4225821a 0x44c0b88b0d02f2 0x9447328b26856f 0x12bc481871b0b32) (w 0x1f1448b87cf0cd6 0x1f0c0fa845b056e 0x24c02187a70f92 0x8940328083012a)) (q (w 0x6c07287d1021a 0x81a112c7c70152 0x1f3c3598b87122a 0xade3e380a9122e) (w 0x5c46d881970149 0x8c27784eb1df2 0x6c08682b70f8a 0x90c03282251356)))) (q (q (q (w 0x64c0c387be856f 0x1f0c4eb81710f4e 0x8944d587c7056e 0x1f4413f8177056f) (w 0x8944d587c701ca 0x5bc13a82b68573 0x1e9c12e81970f86 0x1f1c07287d10572)) (q (w 0x26d215bc2251356 0x65c0ba89ab0112 0xadc11289ab021a 0x1efc1178c908573) (w 0x26ac05481750326 0xae43d3827f044a 0x8be3e380e50fa2 0xadc11780231369))) (q (q (w 0x8e08682251356 0x3bc112c1631db9 0x1f44469827f0f4e 0x1f1c054801b01ca) (w 0x35aa117c0230f82 0xddc3df85f90a7a 0x3943e8810d068e 0x357215bc7c70152)) (q (w 0x9fc3e287a7044a 0x166415b88d3045e 0x1f44086830b0c9e 0x8c3e087c701ca) (w 0x2a453f876f0dee 0x1efc13f8160844b 0x3943e880ab027e 0x1f043e380a90036))))) (q (q (q (q (w 0x244c31140ab8046 0x1f3c0b187a700d6 0xd142cd87bf0d02 0xc5411782b7068e) (w 0x8943e9849f0626 0x3943e880ab0616 0x1bdc01187c10f8e 0x1acc4478a7f0ede)) (q (w 0x15da035c0a90036 0x5e457280ab8a7a 0x8c086806b02c3 0x58e15e800080d7) (w 0x8960378b431b55 0x48c4b183a516cd 0x1efc3d38d7b0f82 0x27140bc81a10332))) (q (q (w 0x1f2400d810d0aee 0x8be035844d01ca 0xade2108b930919 0x8bc15b8a5d11fd) (w 0x8be072806b021a 0x254427384911351 0x1b5c4b186a5074a 0x1f0422d806f0246)) (q (w 0x6840cc87bf0f4e 0x15ec561852902f2 0x4343e4822f0aea 0x1ac00d80e50fa2) (w 0x8bc5ee88fe845f 0x27fc15cc10d0aea 0x32a220ec0e5045e 0x29ac353830b0d16)))) (q (q (q (w 0x3bfc58280f51302 0x6643e0841d1812 0xae4263857702f2 0x1f14072810d045e) (w 0x1f02117c06b00be 0x3d40bc819911f2 0x11a423b8eff10a6 0x1f44336810d08de)) (q (w 0x1ac11787d301ca 0x35ec0d0877a8573 0x1ac072810d073e 0x22fc6f38594883b) (w 0x1f021efc3df07d2 0x297c3608179044a 0x34a43d383df091a 0x223c36e88e1083a))) (q (q (w 0x43415d86b3112e 0x8bc3e9866d0036 0x1134035805f0f8a 0x3943e882b90f92) (w 0xf7e08688fa8573 0x15dc15c8b9318fd 0x821efc3df021a 0x1b8c032820513e2)) (q (w 0x9dc09186d70f86 0x6643df87a70f82 0xf7c0bc819f0342 0x1dbc44785f904d2) (w 0x1f3c2cd8a7f0d66 0x19b400d844d0572 0x8bc3e980e50fa2 0xae6035805f0f8a))))))) (q (q (q (q (q (q (w 0x23fc03283b90891 0x6c359888f0dae 0x15d411787d30cda 0x1efc0cc87c102f2) (w 0xae4035857b033e 0xee607287d1021a 0x48c1dc85570f91 0x6643df87a70f82)) (q (w 0x15ec0bc819f0342 0x8bc3e9866d0572 0x3943e8801b00d6 0x33cc3d3410d821a) (w 0x67c0ce87c10152 0x8be0bc801b0c7a 0x1e74054805f1005 0x1efc47389510a12))) (q (q (w 0x1f2c00d8db5045e 0x1f4215cc7c9021a 0x1ce475a43b9819e 0x49c1dc80a9112e) (w 0x1f2c00d822f0f7e 0x15e2117c3fd021a 0xfb43e8822f1092 0x1a3a117c7c90572)) (q (w 0x13c51b80a91c22 0x6c08687cb045e 0x8be27987d10f92 0x1a444a38bf10671) (w 0x10e215cc2bb0dba 0x14841fb807d075e 0x13e42b084f50aba 0x14ac29689348773)))) (q (q (q (w 0xdd424487e887bf 0x5e430787cd1d96 0x107424c87ca883b 0x1ce41dc84d8883b) (w 0x225c06088e10e56 0x1f2c07a80890012 0x6c244817102e6 0x19dc0bc8d5f0f86)) (q (w 0xee67658dad1d96 0x12240ba898b0f95 0x225c546872b0aba 0x5e4765801b0cee) (w 0x4e409b80090112 0x107476583b90242 0x183c3e683750fd2 0xa2402c81fa8773))) (q (q (w 0x9c0bc820908da 0x2f140ba81370012 0xee43e4808f1b5a 0x1f3476583750fd2) (w 0x1f420fdc1790c1e 0x19bc33987d3009e 0x295c67d81b48413 0x227c3e143b98732)) (q (w 0xaec1a48d5c883b 0x3d402f801b0f8a 0x20c0b981750242 0x298c3e682090012) (w 0x1f241fe8bee8693 0x5d4046808f0f86 0x3b3c29783490216 0x1f1c10481790f7e))))) (q (q (q (q (w 0x31321a4c7cd03f6 0x24b221dcedf1632 0x11a677187d10ce6 0x11b64098673101d) (w 0x1f32104c2090f99 0x65461d44c790de 0x14264b087ee89cf 0x14c653d8eab0acd)) (q (w 0x1f643d7820f0855 0x385a215c01b0f86 0x2e42299c53714b6 0x29229bc6d917be) (w 0x282455e8cb9003e 0x37a46e5455780be 0x155e02f85571642 0x2a22aec3ed1091))) (q (q (w 0x824054456190ca 0x1b244278eb88413 0x30c22caca650b13 0x1676054805f0a6e) (w 0x16ae29c85db0cc5 0x47a2e3c10d0f95 0x38da2ecc13116fa 0x11d42234623874a)) (q (w 0x2dba336c3f50c73 0x14e447f8ad90cae 0x2a2337c94f0f92 0x16c40124673819e) (w 0x282c054805f0a9e 0x223c1b987c08a9f 0x2b641d28d570e5a 0x1f2c61885170742)))) (q (q (q (w 0x5e40cc83ed0a9e 0x1f2422884751416 0x90c02f866f0ce6 0x1ffa2a7c0a9009e) (w 0x822337c04f00be 0xe240af454f8a9e 0xf8c23889c28ce7 0x17c19543e38b7e)) (q (w 0x6641cb432b8152 0x8bc2ba44718152 0x33c32b85fb0ceb 0x153c21680a90bca) (w 0x6845b546778412 0x1804195468f8152 0x296c33180cf0c52 0x1204054804f11fe))) (q (q (w 0x23fa240c2090cee 0x22ea314c57b07da 0x16740b246a5886a 0x1a9408f813102f2) (w 0x1b1c3668951124a 0x83c3338cd9049e 0x14f4294854f085a 0x664314459d8412)) (q (w 0x9a4067868f0b3a 0x120410480a90c0e 0x179424086750cee 0x2f8c104854f085a) (w 0x16ec30544818152 0x14d433088ff14b6 0x2a4240829d0412 0x364418b85788b3b)))))) (q (q (q (q (q (w 0x1564054807f00e2 0x23bc21a833c862f 0x3a6c3f545bb8d8e 0xc5c2dd825302d2) (w 0x16c41cc81790332 0x17c33380cf0402 0xa74104854f041e 0x2a41ac83410902)) (q (w 0x80406741698b3a 0x5a4054829d0726 0xaec2ec41698902 0x9dc2154201841e) (w 0x2a402f88130f5e 0x32ca14ec1690486 0x94c1278c7b04ee 0x83c054805f0cce))) (q (q (w 0x27f466c431782d2 0xc2c30d85948857 0x17342f386d5026a 0x15fc2c486c70eb6) (w 0x164a09ac62d0d92 0x15bc33144819ce2 0x4643238641072a 0x12042da8f11054e)) (q (w 0x155a2a7c0a900be 0x15b4285842b11b2 0x198c08c853d0ade 0x90c0548f11054e) (w 0x249a2b6c06502d2 0x15b6054856d064e 0x2a40cc81350651 0x191408c82a68653)))) (q (q (q (w 0x15b4194839503f2 0x153c0548269041e 0x15b612181690412 0xa9c4398c270231) (w 0x2a41c781f91e22 0x4d436b87f483f3 0x5e40cc819f0f7e 0x1b3449281f9072a)) (q (w 0x199c2a7856d049e 0x90c0b48269041e 0x383a153c0a90412 0xa9c0d082950536) (w 0x336214ac0a90412 0x242c10087cb004a 0x17c12182bb0246 0xc2c3df87c10152))) (q (q (w 0x4d2012c0a9064e 0x5a410787f51776 0xa9e48585c68403 0x9dc09a438f8246) (w 0xe3c3f287e30f52 0x83c15d80250402 0xe4c185817902d2 0xe5c0cf81a108e2)) (q (w 0x9610480a9052a 0x6846148e491425 0x50c0bd829c826b 0x5ee054805f0f5e) (w 0xe5c0d0c1f90729 0x90c0bd87d9033e 0x17c0b4846d026a 0x11c20fcc0250152))))) (q (q (q (q (w 0x7e43f581990342 0x17c012846d026a 0x960b482430152 0x202c22680711045) (w 0x9dc0cc89fd1852 0x4d40bd87af0fd6 0x17c23688130fb2 0x2a4012835902d2)) (q (w 0x15dc285855682f7 0x68415b85568343 0x27f461480a906b2 0x1fbc1fe89a28343) (w 0x11340d08bbb0856 0x90c33389fd1852 0x6860128169041e 0x6d410085b50ea9))) (q (q (w 0xd4c1ab81990716 0x7e60bd80a9004a 0x93c2cb8ea91d79 0x6dc481871b062e) (w 0xaec19c86e50dd2 0x8060b4820f0cce 0x336410085f1049d 0x240c0aa81690cce)) (q (w 0x83c15d83390dd2 0xdcc4d98c308403 0x554121805f1502 0x17b475c87b8852b) (w 0xc5c3dd806d0652 0x27f40bc838b052a 0x240c43b89250402 0xaec19c86e90dd6)))) (q (q (q (w 0x5ec1a08169041e 0x960aa80a9004a 0x82401281f90341 0x9409a80a8804b) (w 0x4042e340258412 0x5a401282ea82f7 0xe4c67d832a804b 0x5a605480250f86)) (q (w 0x1f141b880e50439 0x396054805f0262 0x1b6c3e58c311e25 0x3943f589471462) (w 0x33c2fd857509e6 0x37040db82eb0b56 0x17c0b482e30cc6 0x5e41c9830b08e2))) (q (q (w 0x2a401287c3072e 0x195c30340e58412 0x39405483970ae2 0xbaa072c2eb0412) (w 0x943e180e50522 0x30543e540e58152 0x30920b4c4f30a16 0x7e60da81a1864a)) (q (w 0x57c353872702d2 0x252c0a18125154a 0x5ec147828302aa 0x199c01287c301ca) (w 0x252c0fc41258152 0x2a401287c301ca 0xe540cf86ae82d3 0x142c3e581b5064a)))))))) (q (q (q (q (q (q (w 0xa0c4a5812502d2 0x2a401287c301ca 0x2602092c2090ac2 0x10d40bc817b0712) (w 0x4941cb8209033e 0x1f042b081550152 0x1f0c48e8199024b 0x5a610480a9004a)) (q (w 0x5a409281991c1d 0x943e1894b0412 0x1f0a072c0a901ca 0xd4c1ab8025125e) (w 0x392092c0a901ca 0x1d520b4c0a917c6 0x5a419380e503ee 0x2a401287c3024a))) (q (q (w 0x1f0c0fb80ce83f3 0x2a40928169004a 0x5ec09186728403 0x6641008443172e) (w 0x7e4072835902f2 0x39609280a90cce 0x5a40728cfb0731 0x49405480250f86)) (q (w 0x2372012c5610412 0xc84054c7ed0a2a 0x49629c8a9081cb 0x207c44d817d0f31) (w 0x1fc1064169804a 0xd540e841f9804a 0x8060aa817911c6 0x60a104c1fb0f8d)))) (q (q (q (w 0x15640bc8ecf0876 0x8760128896841b 0x1f0a141c025095d 0x4ac2194295977a) (w 0xbae43a881e853b 0x239218bc3a7086d 0xdbc37182bb0496 0x4cc4144329804a)) (q (w 0xcae01283868267 0x15aa1a9c0250701 0x942b3436f804a 0xe0601285f686e3) (w 0x17d21c3c0250be5 0x942b44389804a 0xe0e01283828717 0x234a1c7c0250bf1))) (q (q (w 0x944c643a7804a 0x10ce012886e8857 0x1cf221bc0251581 0x94349443b804a) (w 0x11b6012886c8887 0x1e7a238c0250d65 0x943ce44af804a 0x153e012866a8a2b)) (q (w 0x2afa2abc025151d 0x945964561804a 0x15a601287a28acf 0x29fa061c0250185) (w 0x94438456b804a 0x15be0128bee8adb 0x2ed22b8c02510f1 0x9466f4589804a))))) (q (q (q (q (w 0x16760128ce68b2b 0x8d22d5c0251259 0x946614235804a 0x171e0128a008b77) (w 0x33e22ecc0250f31 0x9451c45e7804a 0x17c601287948bdb 0x34222f9c0251125)) (q (w 0x9461645f5804a 0x17e60128d348bef 0x3572314c0251a19 0x944464661804a) (w 0x19ae0128c4a8ccf 0x2ea339c025134d 0x9447c40bb804a 0x38e01280e28ceb))) (q (q (w 0xd9a33bc0251cd5 0x947534367804a 0x4fe012813e8d1f 0x81a349c0251185) (w 0x943714207804a 0x1a9e012887a8d4b 0x1472357c0250ebd 0x94466451d804a)) (q (w 0x1b06012875c8d67 0x12b232ec0250cb9 0x9445844ad804a 0xeee01283ba8d8f) (w 0x3ba1b1c02506c5 0x944b340ef804a 0x173e01285ce8d93 0x158a053c025014d)))) (q (q (q (w 0x9469e4563804a 0x1b5601287368d9b 0x1bc236dc0251059 0x942ff46e3804a) (w 0xb0601282c08bff 0x3a4a372c025190d 0x9444846e9804a 0x1bc60128ab88dd7)) (q (w 0x7821afc02506bd 0x940cd41e1804a 0xef601283bc8337 0x25d22dcc0250b71) (w 0x943ef4731804a 0x3b601280ec8e6f 0xd2a120c0250481 0x940c5434b804a))) (q (q (w 0x1cee01288048317 0xb421ebc02507ad 0x9426342d1804a 0x960128530898f) (w 0xe12298c7ad0d89 0x1a041a283370442 0x1c04187830d05e2 0x1a8433142218d22)) (q (w 0x122c2cc86430f4a 0x181441a899b089a 0x177469d860716e2 0x15c2178c65f050e) (w 0x107c00d87cb075a 0xc1c4548835036e 0x90c483809f191e 0x26404980090212)))))) (q (q (q (q (q (w 0xe160bc813e866f 0x17c40d810902ea 0x5dc542830b0036 0xcd43f0441f8212) (w 0x2a1409b82050616 0x5dc13181790242 0x42420f826902ea 0xcd600d805f1036)) (q (w 0x4fc13f82f1106d 0x6c18587b71036 0xc8c18e860f036a 0x23404f8907066e) (w 0x17c40d8243066a 0x23c09b845485e3 0xcd60bc817502e2 0x27ca19bc09913c1))) (q (q (w 0x1a2c257441f8322 0x1842362c2f90d43 0x4e449e461187fa 0x1d7635089468e7b) (w 0x287c004804d1265 0x33343ae475f813e 0xb7c2474763836e 0x85c5fd8b930166)) (q (w 0x3c7462d82890ebe 0x24c00380030782 0x1241c28938842f 0x1d8c4c3826704d2) (w 0x4fa16fcccd0126 0x115c14143859cc2 0x265c03587d10f9a 0x16643e483750cfe)))) (q (q (q (w 0x3d415d86c4891f 0x1e5c3e6467f999a 0x8c6ee82690f7e 0x6dc33f81770e7a) (w 0x8e1ba80930b26 0x326c1348049091d 0xbe40db898704ce 0x8c15d85ad0d42)) (q (w 0x1ccc24f80090126 0xd841ba810b01ea 0xb7c00440238226 0xdd408587330046) (w 0x24e0248e528047 0xb7e2a7857f1af1 0x1972247c01b104e 0x123c10285d30036))) (q (q (w 0x2b2a247c5d3040a 0x35c465e467f921e 0x2e842718c850bfa 0x22245de874b04ca) (w 0x864022800703ae 0x1d743e246a1846e 0x8dc10c89430616 0x205a362c01b0cb2)) (q (w 0x6dc00d86c50cba 0x1b160e682050ba6 0x17f66e085fd0b25 0x1f22399c0eb02a1) (w 0x1b141b0875d8cba 0x8642fe82050ba6 0x2c22fec48f046e 0x203a362ca950daa))))) (q (q (q (q (w 0x1b564058e570e8a 0x265a3a2c65d1015 0x75c12a875d166e 0x86424782050ba6) (w 0x3423aec659046e 0x362c4cb893d083e 0x24f42b680b081a3 0x2a540bc84f309c6)) (q (w 0x19643f88a190342 0x108c32b8ad10b2e 0xb0c06885fd1b42 0x1d7467b86a1000e) (w 0x123c6a68c850006 0x107e02482370432 0x142436a81310d49 0x142427981168a13))) (q (q (w 0x4fc40b4117829e 0x138c326830b0cba 0x45c49c893d02f2 0x2b4416180d1083e) (w 0x164c67b82690d42 0x32143ae8dc10b2e 0x160410285d31a9a 0xfc0248003091e)) (q (w 0x195c32c82370432 0xe8425384230ca2 0x34600385fd1b42 0x19744058519128d) (w 0xc2c4a38744822f 0x11c436e81170726 0x265c06b8392822f 0x9541e481171b16)))) (q (q (w 0x329c44181b703ae 0x17f46d0839d01a2 0xc24782050ba6 0x196411b8219008a) (w 0x24f4502839281a3 0x45a161cd8b132e 0x8142e9839314fa 0x9540db88890cb2)) (w 0x8dc10c848f0b26 0x727 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3173083187703512645638),(12,1121523315909451977),(13,63),(14,13356040329),(16,8486322025807343861928),(17,69823398970913886044692535),(18,106391228158818840012849184),(21,4868288379698048492103010839945242),(35,1040450275608494287),(39,16712081601),(40,1117027412192166038),(41,4543774792309250200223153719959688),(42,6494033124651959435403),(47,1581239),(49,515044717463179285298995609736),(53,15101255872),(64,1035928528602734689),(67,9187564034428946186432),(69,113809252556943),(73,8117414163180929843339),(78,113811735830663),(80,79169199677487),(83,34155954825249060804501518),(84,72542633438249964670287902),(85,123709554950301),(87,1085462629361762350),(88,67707446668625514523656224),(90,53198934889708114599313542),(93,9150666050926625734753),(94,936862535235395630),(95,62871522110316105037914252),(97,13023815696137291300893),(101,136903090692231),(102,28110587807869520008265734),(103,16175136961),(104,1067466372861223016),(105,8117414157133615882380),(107,118209916428351),(108,932341340871843987),(109,8264789916149141086255),(113,1117019163707097185),(114,614090802119094960408179769374),(116,47189460052425859396275059923991371802),(118,63777513390130),(119,55617339489860084125917210),(121,127008694280407),(131,212949565034410780403521675274),(134,1843415),(139,5030547669828028771235490452291622),(140,1121520016770343085),(141,117659959279767),(143,157232310509582),(146,1040455223813472463),(153,8855364976076176875535),(154,136904298733713),(157,66497856775239131735425170),(158,198094285300995596590237564942),(159,292768064398032928),(160,544750442628967482334200848523),(162,869290946491195534),(163,828762948898177171),(164,56826339632434347766923404),(165,66498742218955219549765772),(166,12618036865563303231567),(167,554663635604325655665584472097),(174,10801235111334571852200966382459895814),(175,10551816850933027127318),(176,1013428676300357665),(177,3173083203097010978822),(178,10551816850382935736334),(179,86446461171619398970368032),(180,72542633438256565498396720),(182,130872972202277947478245423),(189,123698749366295),(190,8855148809891133005857),(193,123155906691105),(194,1008911880251736097),(195,35737349365777),(196,85771571437601),(197,436893148682633245),(198,75264524574545525981036622),(205,8265069139327850102810),(208,136903694753973),(210,134702590951592),(211,824246153520504977),(214,222104838832168),(220,106113609998393),(222,13208413748962376736809),(229,50180425800181940729301195231133532202),(230,1499200),(232,123155906789409),(237,118211393020039),(238,270246767659106330),(239,106114483216529),(240,67705158993093764248363040),(242,1040450275608510599),(250,1080959577744744497),(251,128104917229737),(252,2914864812663677116442),(253,15032918049),(255,8892371092701952991391),(256,8264929570068720001055),(257,15637487750),(259,130868618297737561342361614),(260,15033958433),(262,1121502420691329057),(264,4132561606654650630150),(267,8523364149784896331915),(270,3506238),(271,118761484501078),(272,8783244019498990970400763078197271),(274,55501070128021961757398629006233034769),(276,8523364152535823220878),(279,1013429227130306672),(280,62266173752288553118916752),(282,4026941466),(286,13208413754460270682191),(287,1121528813870096557),(288,6490955433159391457010331972730912),(292,3288653839),(299,113260301500443),(300,86871082803233),(301,190221015179295),(302,1013406134097330321),(304,792729752825872427),(310,1085468127255666827),(312,100949475365906288218857486),(317,96718529974004235079254033),(320,33851841631294956146851856),(321,508963937866727472),(322,927847086824210493),(324,113813212414094),(330,127006882062382),(331,190221350723615),(334,856757880894989667788946399251),(336,123158188507169),(339,68004143636384615990812698),(340,7600923297329841684506),(341,126456722907200),(344,23878683293371925130379295),(347,8855432569109761081488),(348,15975673097578183327799),(351,968375087236817043),(352,292768064666533920),(353,56826228929460153508519999),(355,62128917061661),(357,13726043988679308509266),(359,15053052128636160344140),(360,43985767284798),(362,126034796609696959604080660),(363,8523229028602338467990),(364,5050926654774266365506549070626955),(365,1360166256665550862),(367,59380540620842),(370,1085491220019650705),(371,100617193595030),(373,886437612163876186140134916160),(375,59822521210098784730594229708680224808),(376,75263897236610637752328288),(381,1823999081979174918),(383,869290946961080462),(384,123158187483167),(385,927828394523099279),(395,826970243478623977606033326094),(397,9187491972435854737441),(399,13651626560119993008178),(400,9150449851754554531870),(404,247723819773640719),(405,11806208975238511067168),(410,67707483715244299234992161),(411,968380034502090887),(412,172627352502314),(413,172627352502298),(414,172627352436762),(415,172626681348122),(420,1008924524501147681),(421,333300459433615379),(422,71333560143779537324466315),(424,8892344074404670046384),(425,11806208975238779568176),(426,869290946961080477),(431,4026916890),(433,247715023680618510),(434,34155991687204313848209440),(435,130868618266211813188427790),(436,8486326528306452881555),(437,1121523862846480534),(438,199018181943338),(439,1585320401054597152),(440,1585320401323098144),(441,1288055334098952214),(447,9187514495932623872204),(448,1657386792527724592),(449,11806208975238779568160),(450,9150404751430408077344),(451,1657386792527921232),(452,1657386792527921200),(453,1585320401323032608),(454,465519862336859903924739653771),(455,1657386792259289136),(457,8744801639314528493630),(461,216059672625224),(467,1441187618913386528),(476,869291496851210400),(477,12987052816778924843040),(478,871584749544235018415329902624),(479,932341891298746414),(482,14564352146),(487,968387731620216967),(491,32947028933567490736603174),(492,8855450568661574852753),(495,213311766110280),(497,9150670556178675261608),(498,1121528813870252208),(501,571993284664942018605995933830),(504,1080969473349263407),(505,27918860446),(507,3099408829990284967942),(511,1121520016703504534),(521,199018181959757),(522,1080969475833340048),(524,864778000343892001),(525,91268995694638),(526,8486322022506594091054),(531,1085491219214500000),(533,279240771163570190),(537,436899747295903776),(538,10604478491),(539,279253966913945622),(540,1504246261309030414),(541,396364600662482975),(542,824246153319178382),(544,172630640795674),(545,3383358),(552,132506252337312),(554,1008911880117420065),(560,126456051818547),(564,8855364950236311568416),(566,544999332492329016),(568,3539006),(569,116562259992721),(573,9150666030035837517881),(576,1044962119358226606),(578,132505379938449),(580,968361891486474385),(583,130307564617899),(587,97317987409966),(589,6774564996098088503714114319867922),(591,136352328237113),(593,1044962121505972430),(598,53328461684765),(599,3440702),(602,1747432393037717551),(609,8486434619096563007647),(611,1008856899971956768),(612,4543769830270271761599504559849486),(614,100616455315591),(619,824246153520488583),(620,1540279456911474710),(621,136905372663886),(622,1540278906820018198),(623,977399330801049742),(627,932351236409311377),(628,972895727079022663),(630,199018181943343),(641,4427619445341766123592),(649,1117015867454570701),(650,3407934),(652,9150512907648506642489),(654,299615644945346908628552384544),(656,190221686292554),(657,824246153386319900),(658,190221686226970),(659,190221015138330),(664,747773818587826706363290271758),(665,9187564039927443488925),(667,132506252402848),(673,11806425149670160719904),(674,190222021836829),(675,116010759012502),(676,12987052816778052313120),(677,1884259),(678,932332544376094855),(679,3473470),(680,190221014786059),(681,12322888959833724805134),(682,10551929453568162258958),(683,50583038451774),(686,1085489020795486409),(687,1932092074401251350),(688,3355787290),(689,240186966941153587736965496846),(690,9187564043223361241256),(691,279240771163602966),(692,463919145969901630),(693,413),(694,436897547735777312),(695,50582501318685),(696,56629546958886),(697,1116998822540869789),(708,63778251751486),(714,13577312602188029493265),(718,35737349390365),(721,235301998436383),(722,85771571175457),(724,36271648864101102483046444),(725,436899746759032864),(727,1842007985816502312),(732,4169256928722756689952),(733,355825057190625294),(736,1117024664486740134),(737,1035945575932190859),(739,4026941487),(743,63777177845810),(748,292768064666468384),(751,9187564032779745624237),(755,53331682918429),(758,56629815394346),(759,299615645240530842604924239904),(760,279249568330498086),(761,436899747228549151),(762,436891499213619226),(763,4026875930),(764,11806208971389213605905),(767,4169256928723025002513),(775,123154966519841),(776,13357000998270917754906),(779,86441110967258649601458198),(785,936862531476611143),(788,12987435648586110173216),(791,13651135607830917881938),(794,199027511091242),(796,1085491219147604110),(797,67706930236360894685855894),(798,123709018071197),(799,8486371564852415193233),(810,7600923336367873196064),(813,1117025214175772877),(815,123159127523403),(816,4026982426),(818,7932888169051608719494),(819,4169432578454475628561),(820,1040432130646196270),(821,436897547869749277),(822,1085491219147112523),(823,16174817453),(824,8486466158589753491595),(825,544992735422562360),(826,2147737622),(827,1585320400450592800),(828,213856219643910),(829,14462490573459618586630),(830,216055242899462),(831,8486475169637634523336),(832,213308745809960),(833,220455571390504),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,279805883901577742343670726688),(839,50583373856794),(840,3547451),(841,1072111387911702669827462397966),(842,53174150463247594541649066376441487392),(843,75264524664624667032158396),(844,207996898847090930422877839366),(845,3186967),(846,1085494517749383337),(847,3514653),(849,3383583),(850,3691331610),(851,18135805935764682775412754),(853,13651671604913836523570),(854,104584701383991391013838879),(855,1441187618644819997),(856,216057524879400),(857,3800425643785434152982),(858,1040449725315334286),(859,3187015),(860,123709890822301),(861,162181455118376),(863,30829305680793252013359110),(864,53881036324906),(865,127558852468782),(866,4868332964279510336031902445060128),(867,463918595744325694),(868,911196410293036462894704099358),(869,62871780463815627174445190),(870,43985767219214),(871,3547439),(872,7261360160768925175141195976376392),(873,218258695880776),(875,1288047087694618638),(876,132506252411040),(877,72541969292369486036828192),(878,3547447),(879,1085468127255675049),(880,3350841),(881,4362420253),(882,8486321963127194140719),(883,414379550068416534),(884,3355828250),(885,34087008198670),(886,13208332681418425950255),(888,797172872333688864),(890,15906513073),(892,911196412064140109638250856502),(893,9187564043225710379214),(894,8265069173412978876431),(895,436897546729029661),(896,3547457),(897,8855364983772758269967),(898,3099395317538511470598),(899,10551929453568162258970),(900,1288082824104239118),(901,911181903773496907051444265040),(902,224306009833544),(903,64685206127272410331078795),(904,824256598410469415),(905,30830486416546749686562822),(906,3383631),(907,12987016787981637378080),(908,1085491219147350155),(909,3481935),(910,15200626076826045120544),(913,3383639),(914,87421510402081),(915,3449175),(916,123709554942097),(917,3514711),(919,2810167),(920,72541969292369486036795424),(921,66498779238556251163148428),(922,544986138285629471),(923,36574175444396339576037408),(924,3514715),(925,4464548962835691454496),(926,788217356501565579),(928,106115221414045),(929,1837517581872365639),(931,1824024375511933004),(933,15503646889),(934,1080969475833340078),(935,1612345298024603689),(936,114363102232747),(937,911198831170329078187952701488),(938,136904768463032),(939,4464548965584470523936),(941,3416427),(943,571993285550394749589646360710),(944,13577853039091116417041),(948,75264635318065312367788238),(950,1121528813870227632),(952,67706930173310499835478155),(953,62871780364736984255660168),(954,190222021771293),(955,9150598488137800474784),(956,11142342363015744405542),(958,8892371093253319475377),(960,7464483870335431241857682461565031),(966,1121502422235340957),(967,3449191),(968,720663362090942603),(969,1504258906229702735),(971,53330676416541),(973,34155733468823776454246414),(976,14508844018487257410519054),(986,8486322015906839584791),(1003,3210107309380807507974),(1012,123158188490785),(1021,1085495068377948360),(1022,25390357135280415329894415),(1023,1117025211692531885),(1024,8855365002463449587776),(1027,79167991570447),(1030,166578159345678),(1047,105563720646689),(1048,1360143716006101039),(1049,203417436479543),(1056,11585266932796992405534),(1057,100949475365906288218857546),(1058,14832836817),(1059,1067469673812541582),(1060,132506722214096),(1061,74961887183172657987985472),(1062,132504104575136),(1064,936862532618076299),(1066,1035913683047817277),(1067,69521130766646066038259846),(1068,86447346399141264261390358),(1069,1013430876934512799),(1070,190221350723610),(1071,170436718682167),(1072,968389378404638858),(1073,12766074727397505351706),(1074,1581110),(1075,12986944725439260139551),(1076,923333041904107668),(1077,83022926962826),(1081,75264340147644332089221280),(1083,3481959),(1086,4464634545523806371902),(1087,100615380738099),(1090,1121528264047395029),(1091,1837521980254511180),(1092,127558852468911),(1093,977397681265098894),(1095,3547423),(1098,11806425149669892284448),(1100,9187564045975428710574),(1101,1080969474155085885),(1102,8486470661086043586694),(1103,8486322025257252274310),(1104,4464621029225822404656),(1105,8301976199303757439023),(1106,12886327359),(1107,188022394642502),(1108,116010826260627),(1109,105562780213279),(1110,792351447360743394244156686368),(1111,1008911880251637793),(1113,8356652372349728709480075435048992),(1115,968374535870169230),(1116,11437526296992653131814),(1118,132506722082992),(1119,118211527385238),(1120,8892366588004559020166),(1122,2629947),(1123,8301998709603099066502),(1124,869298094256513184),(1125,1085491219147391136),(1127,932341340871843994),(1128,6715330993791345016878),(1130,3514721),(1131,1008920128266493985),(1132,8302030243050049241230),(1133,190221015138335),(1135,114363102060679),(1136,3514703),(1139,190221350723613),(1140,190221350682655),(1141,190229135417375),(1142,1117025214175510701),(1143,3416379),(1144,74961665804228828026634297),(1145,1013423729169129617),(1146,87421711769734),(1147,3099395317540793450536),(1149,123709555335328),(1151,15101305032),(1153,3481903),(1154,199018517487658),(1156,963879732268687506),(1158,126458401448087),(1160,2547999),(1164,1121520016703488160),(1165,7121253956603356643485),(1166,106114617548960),(1167,113812742430862),(1168,9150593984536427307062),(1169,2892119),(1170,3514655),(1172,9150593972441799458873),(1173,4427475312559356477480),(1176,9187491973536373014685),(1178,213310893555784),(1179,869293695874433184),(1180,788217906391629963),(1181,106114953126063),(1182,788217356300238987),(1183,12617969311018801094687),(1184,932341340804694166),(1186,4464548963385447268384),(1187,170428060852262),(1188,1085481323139948679),(1190,8855486620551492485288),(1191,132506252452049),(1192,3416411),(1193,6491138615640223684161342368194592),(1194,1013430875927601309),(1195,1121528813467664568),(1196,8523359645636050149535),(1197,4464621029226359275576),(1198,132505983983792),(1199,1121520016166224029),(1202,9187559539074045223080),(1204,8855364983771751915550),(1205,13651626521630039490576),(1206,1085463728873414798),(1207,1013397337870090382),(1208,172635338539055),(1209,13651626529326620885022),(1211,100063678832697),(1212,1040432130981970062),(1214,4169401058206027333664),(1215,10469515325),(1216,157232310509590),(1217,972895731307700371),(1218,13651626560120932646962),(1219,96768768655499),(1220,8486470661088258408595),(1223,7084369466306188484638),(1224,75263934170622935413432353),(1225,3481969),(1226,100617059221639),(1227,12886392895),(1228,136351858475181),(1229,126458870390880),(1230,3449203),(1231,932356736584630410),(1232,113812742193290),(1234,7084382987553988771984),(1236,190221686292511),(1237,118208171532426),(1238,113812742193233),(1239,98967926169768),(1240,23288348830),(1243,1918659564040838266886),(1244,1121522766153654479),(1245,3416435),(1246,113810124955694),(1247,1360121175480778766),(1248,113811198697502),(1249,9150670554527931424966),(1250,1013430876934512797),(1251,100615985488010),(1252,1013410532143898771),(1253,8486466158039661658246),(1254,123158188392481),(1255,106114483224721),(1256,96218408665226),(1257,136343804387383),(1259,1013406134097363089),(1260,132505379938511),(1261,8486452634044761030790),(1262,932345738918355079),(1263,172627352543258),(1264,968380033428209799),(1265,968380033428332691),(1266,1035925232752582790),(1267,96217938935951),(1268,783720904639381663),(1269,136355885293748),(1270,3481963),(1271,103915594293390),(1273,788217906391654539),(1274,544971292731113504),(1275,1540287703248658454),(1276,1085481323139809415),(1277,8265010643115799986209),(1278,136904298848416),(1281,93698170950976262201860146),(1283,123709890846858),(1285,1085491220020134095),(1286,616566985941785177053134708909),(1287,6789226074625692450975),(1288,101167351906355),(1290,114363102224523),(1291,8486470663288824971398),(1293,132503030833198),(1294,8486326528305781686406),(1295,1040449725315760270),(1296,69521130766659259036942470),(1297,118211594215559),(1298,995413729243398294),(1299,995413729243439254),(1300,936862535503962271),(1301,9187564043225508987053),(1302,9150670557827942711496),(1303,69521130766659260983132294),(1304,123709622509772),(1305,105563585773595),(1306,12618608822715979284559),(1307,136904298930380),(1309,72846045642424522569400353),(1310,1121528812863414441),(1311,11142914389993918423054),(1312,28724166703),(1313,7932820615056459964554),(1315,9187577558973267247304),(1316,1121515067424448672),(1317,5050914267817201515230301978230923),(1318,16443400338),(1319,123709286916303),(1320,932356186829086879),(1321,14429577351),(1322,8486326530506415587462),(1323,106115020226720),(1325,132506252378321),(1326,1013428676904624273),(1328,203416564064306),(1329,968361891486376071),(1333,136903359135890),(1334,123709823721632),(1335,172636010537010),(1337,851275998561566879),(1338,126447528566823),(1339,963886330949066886),(1340,119310837670039),(1341,12987016787981636993041),(1342,136902151184556),(1344,136904298897592),(1345,118211594494102),(1346,828762947421692051),(1348,8523206506205483950226),(1349,1013430876196315281),(1353,9150670554527864299720),(1354,1080987069696835665),(1355,13652220971491749609499),(1356,8486367051904052510750),(1360,8892375597952793968813),(1362,86871888756769),(1363,1040449725517127830),(1364,62871780463815627778539664),(1367,13577312604388730871887),(1368,132506654793897),(1369,13577348635934797389872),(1374,1013416029702013070),(1377,1121520016233603229),(1378,114363102478471),(1382,8486466158589753508040),(1383,75264635363109005894017224),(1385,8486331036855090659496),(1387,7932924208295196156042),(1388,114363102494918),(1389,792729753228730503),(1390,13208413754460270772294),(1392,8486466157489234174016),(1393,136904701575337),(1394,105563720744993),(1395,136904701305001),(1397,1121530463808970968),(1401,190221686226975),(1402,123709555343560),(1405,1121502421832769696),(1409,98416425255046),(1410,1040450275608510671),(1411,136904298438801),(1412,87971601760395),(1413,86441110967250403264249873),(1414,827009236169709322316370542671),(1417,1842020078430904330),(1419,8117288055794293702795),(1421,97318390079534),(1422,123708816728209),(1423,98967926202513),(1424,10470252679),(1425,86446460955412530855272480),(1426,101167351849095),(1427,12322933991431280402446),(1429,1040449725516931207),(1432,12765561273608269152262),(1434,9187564043225508806832),(1436,7637740264971633303691),(1438,127005875298350),(1439,9187564033879257505968),(1442,7932924198398517723281),(1443,200666509836360),(1446,716158662213771398),(1448,824257699667894444),(1453,66498742345067554189582476),(1456,14832697501),(1457,4132561606655254822952),(1459,118761685942470),(1460,132506654941382),(1462,136904701567177),(1463,132506990485703),(1464,132506990485680),(1465,1504253408134668358),(1466,123624987840968476690931730),(1467,116008611299462),(1471,199018182058061),(1472,136903225057464),(1473,968375087236645023),(1474,15503794342),(1478,1085491220020101280),(1481,14430118089),(1484,203417436438547),(1485,36271648864107700828045352),(1487,1044962119358202024),(1488,100616455241874),(1489,127005875232903),(1490,1121523315238314134),(1491,136905572950073),(1493,136903762043084),(1494,136904701501641),(1495,1044962121707339982),(1496,136904768413877),(1497,7674638247921580048399),(1500,1121520016703463627),(1503,123159866687693),(1504,544757697290793402271590924428),(1505,819742003734659211),(1506,932332544577454225),(1507,101167352152230),(1508,1080992019110232241),(1509,127558852731087),(1511,196819561537606),(1516,7674777891399758135430),(1517,846849518089030855946956030024),(1519,123709890961623),(1522,1842034374364004401),(1524,106115221397649),(1526,121510599155912),(1533,932353985255563403),(1536,205064556347464),(1538,199018181902347),(1541,6774938895399978805198602399047727),(1542,1117024664487125199),(1543,100067437764751),(1546,188022394642454),(1547,136903627759817),(1549,824246703410593939),(1550,126454307012635),(1551,130873009199294453656182826),(1552,14564319433),(1553,106115221487776),(1556,136904298856608),(1563,205060126621702),(1570,1013428677374443677),(1571,1639371844329545772),(1572,1819489987075645487),(1575,1085463729074946190),(1576,113811198722191),(1577,96768768704678),(1578,127558852403369),(1579,1040437628540108969),(1580,1013397337870123150),(1583,1013430876330262673),(1585,12987016787981905813536),(1586,8486430102296889712670),(1588,8523364137141049614495),(1590,10551816850933027127310),(1592,96218677100583),(1594,203417436569655),(1595,74962293209700666021634215),(1600,1612355194636263462),(1604,96218408771726),(1607,1040432681274695830),(1609,86441110980777694820778001),(1610,8892339564757392293904),(1611,67707557569739948162424879),(1612,968361891486474387),(1613,127008023109798),(1614,8523364149785366216838),(1615,31131758528153741401669642),(1618,10847144907794660253719),(1620,170428060852246),(1621,8855486620552029077654),(1623,93469629595694),(1624,8486326528305781686415),(1625,8855473083357954695207),(1628,117659959222411),(1629,824246153319137418),(1630,9150666051476381884584),(1631,136905372786854),(1635,8302030247448095752349),(1638,12885418039),(1640,1035947225669755014),(1641,1121528814205796553),(1644,927828394320977935),(1645,183623811194950),(1646,13577312602188029632529),(1650,1080950782457413659),(1653,788217906391597191),(1654,12323352882822146080782),(1656,8301958174457740894356),(1659,1040449175492542598),(1661,12416573609),(1662,15502729255),(1664,1117025214175502509),(1665,1080977169931051089),(1666,8486430115490425069607),(1667,4665486586533057196152111932555398),(1671,9150634525731381903510),(1673,10469777501),(1674,12885418031),(1675,510083890325488161882828259462),(1678,614090803336724210853124243600),(1679,101716906614955),(1680,126456051818550),(1681,10603716663),(1682,7121289985400576934031),(1684,123709286916241),(1687,9187577558973266985127),(1688,1008923428546789520),(1689,111225640025577860217970735),(1692,576949579437753854169768378502),(1693,1121528814205984944),(1695,1085491220020134100),(1696,1121526065158389941),(1700,131957033476281),(1701,199018853187631),(1702,136904701239465),(1705,4464621008333423632416),(1706,1013423729169260689),(1707,188022327394326),(1708,1099008064873668765),(1709,508942496047685664),(1716,30829527068746484547903494),(1718,869295894964731965),(1719,1121528814205788361),(1720,1121515066753458342),(1725,1080981022584717456),(1727,126449676312647),(1728,136354475982937),(1729,972895727415115923),(1730,932341891634380939),(1731,972895731106373770),(1733,1294399),(1737,1040449175492542607),(1739,1044958273215070297),(1740,8855364996965891448886),(1741,8302025744398761451680),(1742,1013428127618662560),(1743,183623811194894),(1744,131957301805227),(1745,23575750664013640577925126),(1748,752189109372567687),(1750,87421711687819),(1751,196819561537574),(1754,9150598488137800417440),(1755,213857092198406),(1760,130303940485286),(1761,15906463915),(1762,9039733359065101942926),(1766,8486470661086043488339),(1767,8486331036855224877224),(1768,1121530463808970936),(1769,824246703410618515),(1770,75264635363083714307678375),(1772,1121523862846406824),(1775,1085497267669303441),(1776,1013428677307007121),(1777,9150670557827942711495),(1781,1751930493697449994),(1782,279803768429039432424491483185),(1786,13726043988679308247090),(1787,1121528813467697312),(1789,963870386285666455),(1791,9003024538845316522144),(1792,13872496542763753201720),(1794,136189122091238943172161781766),(1795,16624648679265192862998538),(1796,1918659564041710821382),(1801,1121520016233693344),(1803,1121520016233332893),(1804,1121531013564604623),(1805,1823983689688825871),(1806,1085491220019667089),(1807,1013430876330533009),(1809,1085495068646301872),(1811,1842015680384425999),(1812,1121528813870252205),(1813,172627352502319),(1814,9187564043776405807287),(1817,1639371844329496620),(1818,614089594226320047600206848140),(1820,1837530227933798444),(1821,61479228949250066016293922292340416522),(1822,103916198355110),(1823,1288072927291637791),(1824,101167352111273),(1827,1121520016837714065),(1829,127558852329543),(1830,7600923328665922953231),(1831,96768164479022),(1832,172626681389087),(1836,8486150848334338334799),(1837,12322785372643577421855),(1840,136351656190009),(1841,136352327213111),(1843,166029477404686),(1846,100617193644201),(1847,117658348609675),(1851,8265136755452319170704),(1853,14315218390085811142728),(1855,136904768684089),(1858,1121528813870317781),(1860,1121528813870317752),(1863,292759816450072593),(1867,100949106403997718168084494),(1871,9187564043226247192749),(1872,203416228519991),(1873,72543814259587258091184289),(1874,27179311110),(1878,864776896872423488),(1879,188031052603479),(1880,1121528813870252237),(1881,235851150450758),(1882,190221350682650),(1883,132505111232685),(1884,1612345848115945519),(1889,199018853228591),(1895,86871888371745),(1896,79171347423311),(1898,136903694672053),(1900,113252852031503),(1905,131955220553809),(1906,7933036814229268684846),(1907,869295894763380881),(1908,1085473625686122641),(1913,8892371093253386789040),(1916,8486452642841458229398),(1918,1103508916796055759),(1919,1040450275608486038),(1925,91282754745888277596069918),(1927,113257281757265),(1933,824246703410520199),(1936,9150512881256066572303),(1938,1414163271698866205),(1939,238047489024014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c029814f0d89 0x745d5893d0bb6 0x13cc5d7850b14f2 0xb8404981170c92) (w 0x11401f82050ba6 0x31542c886510cae 0xe4c0038a89036e 0x22242c982550586)) (q (w 0x8dc10c8659091e 0x14e06885990092 0xb0c029864b022d 0x22242c981b704aa) (w 0x196432880d10b32 0x8dc10285d30432 0x8dc10d8049091e 0x19ac061838a80a7))) (q (q (w 0x20e441087e70a5e 0xeec49188a68127 0x772061c52f09f6 0x206c4078127068e) (w 0x229a061c0c311e2 0x13ec45c80d18e5e 0x1f643f087db0576 0x24e24c80930186)) (q (w 0x1f1439686dd128d 0x3744279830b114e 0x1ccc22a809309b6 0x287c0eb8a890f96) (w 0x194432b8659085a 0x1c6401f8049000e 0xe9423c844d108e 0x33c6e180450896)))) (q (q (q (w 0x1bd44c381b70bf6 0x86410d8053142a 0x15c43f1403f846e 0xfc2b887ce8127) (w 0x1bd41d28987036e 0x370c0228a150896 0x6c11b821b0432 0x108c3a8403f80a6)) (q (w 0x8dc029803f1b42 0x38ac16985ce807f 0x1162388691056a 0x1f2a061c1fd03ed) (w 0x12441d284d509e2 0x6c44b240cf81ea 0x53e4228662822f 0x1cac0eec01b0439))) (q (q (w 0x165c0fbc3a5114e 0x16f20fec7cb09e6 0x3b210cc3ed0186 0x2f1c00d858908c2) (w 0x8de24c861b0c4e 0x87439584991469 0x1944d6425589e6 0x25aa161ce670506)) (q (w 0x9d413b831f09ce 0x25cc12a89850586 0x348415d893f0d56 0x11c436784af133a) (w 0x136407a88a7074a 0x13cc24c821d0e56 0x100c64f42558f96 0x352c2f685d704ef))))) (q (q (q (q (w 0x83c15e82b51b5e 0x3a8430c88131022 0x27b43c7849904aa 0x1f2c257899d0a9e) (w 0x1f0c0d88bc70036 0x16641f682190b7a 0x1f2c0fe82370c96 0xc2c15d86e483fb)) (q (w 0xaf413b42378f86 0x352c53085ed0bae 0x348410780451b5e 0x126411b88131022) (w 0x26742a789ed0f1e 0x9563e187cb095e 0x83c6a5858307ad 0x27b411b88111a42))) (q (q (w 0x229c12a87c30a9e 0x1f2c279821d0e56 0x251c2c287ce846f 0x2674345830b1d42) (w 0x87439588a7095e 0x130a12ac7cb09e6 0x202c12188d1123e 0x2dfc25b870484ef)) (q (w 0x9dc3f589a90aa2 0x29841d58589057a 0x1ce44088d210ad2 0x153c4f684af133a) (w 0x13644538015074a 0x95410e872b0932 0x563e584f3046e 0xc24157854b0c31)))) (q (q (q (w 0x5424c84d901ea 0x874257872b133a 0x35242c987cb09e6 0x362a00ac01b03fa) (w 0x117c6f640d781ae 0x18fc44e41fd8a56 0x9211bc33709ce 0x6d448e81790322)) (q (w 0x10dc50180f5046e 0x235418584f30576 0x35c257868b043a 0x6d40ef87ae804b) (w 0x24745014025804a 0x1f140da81790576 0xc2c279802514f6 0x12bc345821d11aa))) (q (q (w 0x1f1c193832501ae 0x1f3c00a87d1039a 0x289c5f68d06804b 0x3d43318491066e) (w 0xd5c2f086191406 0x203c0da82bb1952 0xe8c02f8327064a 0x1434012881b1336)) (q (w 0x191418585070a16 0x35c257899d0d16 0x3562012c7cf002a 0x3b0c3e141df8bc2) (w 0x14a433185d31b82 0x10cc11bc2690682 0x1f340fd813f0582 0x153c4f687cf004a)))))) (q (q (q (q (q (w 0x1914185850b09e6 0x8da012c01501ae 0x4fc160843313da 0xc2c27987cd0a9e) (w 0xdd415080d70c8a 0x8de00a850b004a 0x15b4219834303f9 0x20ec41a813f0582)) (q (w 0x13cc1ba82a1046e 0x5406b830b0a16 0x77c0da41fd804a 0x14bc11bc3a30f7e) (w 0xc9c19287cd0866 0x143427987c701ae 0x142c0fe86450a0e 0x273c53e40d7802a))) (q (q (w 0x35c0bc82a10306 0x9600a850b004a 0xe541cc8bc90ea9 0x6d402e83a281af) (w 0x1d54329862716b6 0x7f60bc85bd0c96 0x2c5c3e38a430c1d 0x5e41508c990ca6)) (q (w 0x183c5318b4c84ab 0x202213bc1791932 0x9dc184c81d1d72 0x192c2cc82190f86) (w 0x7f40d880f104aa 0x12bc3f4878f1932 0x35c1508b830036 0x141c285850d02f2)))) (q (q (q (w 0x162428d84c681af 0xb0a0fecd8b0c36 0x2f1c4058cb304ea 0x161c75c81b1074a) (w 0x192c2cc85bd1b5e 0x15fc360836d03fa 0x142c28684f3041e 0x1e3c00a802501ae)) (q (w 0x362c23886cf095e 0x9561f9875b0f9e 0x29ec1d180590f4d 0x1f343e8821d11aa) (w 0x1d54329862716b6 0x9543e182190c96 0x141c01280d70f8e 0x13cc00a850d0a16))) (q (q (w 0x344c21942559b16 0x35c6c582550f9a 0x13cc00a850b004a 0xe4e24487a684ab) (w 0xe4c1e4ca7b0fa1 0x344c279821d11aa 0x1f341b084f30866 0x9406b87c704aa)) (q (w 0x2f1a12ac0150a16 0x29ec3d34361822e 0x107e10e88d50727 0x204c211c57f18e9) (w 0x1f3c689818f083e 0x107e257899d0866 0x107c4cd8c75101d 0x107e4cb84af133a))))) (q (q (q (q (w 0x25f422f85e90da1 0x348440981fd0b96 0x104429587cf0846 0x107c3e6856d0866) (w 0x142c26784f30c36 0x1e3c12a801501ae 0x153c4f684af133a 0x7f60128361132e)) (q (w 0x12bc12ac78f1d71 0xe941618d04883f 0x2f3c6d7897d04ea 0x1f3c20f8813101e) (w 0x166410c87c30612 0x1e3c36781fd0c96 0x13cc4cb84af08e2 0xd8400a80d70a16))) (q (q (w 0x2fa43d341fd804a 0x10cc29787bf0792 0x8663e6821d11aa 0x35c0fe801b09e6) (w 0x9600a850b004a 0x35e409897d1015 0x308a0fec01b0431 0xb420fec1fd02f2)) (q (w 0x7ee0fd88171002 0x7ec40d82770fd1 0x2fa0fdc9970542 0x2fe0c78665054a) (w 0x814133874d0171 0x1bac11b86a500ca 0x77c05f89690262 0x340c2978d1300b2)))) (q (q (q (w 0x265c2b68433089a 0x265c0fd87cd01ae 0xf1c1d1830703fa 0x19041d2801d14f2) (w 0x165c64d85b51a92 0x142c28380250b26 0x5627980150a1a 0x1ba2012c2bb086d)) (q (w 0x14e428940b98576 0x35e093868e817f 0x7ee60a8727095d 0x31b40fec0351d69) (w 0xf4c1ef8679025e 0x3e407f89450866 0x87439c892503f6 0xa2c04682648433))) (q (q (w 0x1cfc1b741cf839e 0x9de1348e66846f 0xa2e0cf8d9b1389 0x1ae429d846f1b39) (w 0x15da145c19f0516 0x1c5411242c3998e 0x16b437c42258d46 0x3417d43618b32)) (q (w 0x67c4988ac285f7 0xf1e22186f686df 0x193c3d8830b0481 0x182c14c89af0476) (w 0x6cc2d5844d08b2 0x11c438085b7035e 0x182c73f86f08483 0x19821e4c5b70bba))))))) (q (q (q (q (q (q (w 0x2134104441f8242 0x181a211c1790db2 0x356422a847f0532 0x17740d9862b0746) (w 0x198a230c179109a 0xd741f683e71092 0x6cc4f585dd1ab2 0x2fc2ae83a287cf)) (q (w 0x19ca05fc8450982 0x198c11c86050b32 0x13cc4f587d3017e 0x33342ee81b30846) (w 0x82205fc179109a 0x8e60bc853706ae 0xd5e05f81790a6d 0x14fc5b08b6f16cd))) (q (q (w 0x8ec22a83e71c6a 0x17740bc81b30532 0x241a680548477 0x1560d781b30216) (w 0x61402b80d30275 0x3bf40f28d3100aa 0x27ac26584bd00a2 0x1460bc81b30cc6)) (q (w 0x6140f2805509d5 0x14fc4ae84bb08aa 0x2dc4476846100a2 0x5e42ee823b1d6e) (w 0x2fc11c8357109a 0x2134731405182f2 0x30a2028c05102f2 0x1560bc8df7129e)))) (q (q (q (w 0x154028804f0411 0x1a5c69f405180a2 0x14f4331862514b6 0x20d202ac35d0bba) (w 0x11c42b686cf1062 0x9a414387c3173e 0x190434b8aa1089a 0x1440d782ed09e6)) (q (w 0x198c312804f199a 0x2e4c33f40578bba 0x34e15d80ec817f 0x2fe21680bf0f96) (w 0x6bc69d82870ac9 0x19fc41987ca8277 0x2fc2578cd3133a 0x15c26d842d0276))) (q (q (w 0xbb4331861b0c4a 0xd742ee804f199a 0x90440d405780aa 0x136c02785dd0792) (w 0x13c666805116c2 0x2fe02b852900aa 0xb443c983a5043d 0x153c2d5871b106a)) (q (w 0x61626d853f0a52 0x11340c2865315d5 0x13c6668051017e 0x131a05fc05700aa) (w 0x15c29480bf09e6 0x1440278ccd00aa 0x2da202bc3e700ab 0x2fe2ee8b6116de))))) (q (q (q (q (w 0xaec6668e63086d 0x34a0c2c4eb01ea 0x198c30d866f199a 0x34e2ee835d017e) (w 0x19bc06981850f95 0x6cc31584bd00ae 0xd7405f866300aa 0x20c441e40578bba)) (q (w 0x27d4418881c817f 0x9a423886cf017e 0x15c68088ed0f86 0x154028866f199a) (w 0xbb402787fe80ab 0x33344bf82c080af 0x127c028805500ae 0x15c3e3805705da))) (q (q (w 0x2fe10a8d8480a3 0x1a944f689051839 0x53a069cccd0a9e 0x81406984db0c82) (w 0x1540d78021141a 0xbb4028813b00ae 0x862ee86050c0e 0x2e425782551839)) (q (w 0x18142cc80210f86 0x4ec02b8ccd00aa 0x8617685dd00a2 0x83c60e81c10be1) (w 0x9a414387c30172 0x15c66680550042 0xbb42ee80510276 0x1d641778df48043)))) (q (q (q (w 0xc3c34186890f06 0x49c3f34051861a 0xbd465282f280ab 0x176c235860680af) (w 0x4ee37587ea81a7 0x5e40e883591475 0x4c405c414f8542 0x6144fd87c2830b)) (q (w 0x6161ac805f0f8a 0x1f2c30c84911449 0x2e143fa89730afe 0xbcc21b81b701ea) (w 0xe8c15d86dd133a 0xc2c0c28471095e 0x1f146918179072a 0xd642a0853f00be))) (q (q (w 0x79627d895a830b 0x1f9a10fc32906c5 0x30a427986e70e6a 0x2a940bc848314ba) (w 0x74402f87c502f6 0x23fc0aa8ae50f96 0x4340aa81d10a52 0xa820e8c15503a2)) (q (w 0x5540e8853d030a 0x48407a8170830b 0xaec00d868f086e 0x17c3a087c50616) (w 0x1f2c0bc87c10412 0x74629e81850a52 0x129c43089e10011 0x8e60e8853f13c6)))))) (q (q (q (q (q (w 0x1e4401d81490719 0x278c3a082390272 0x1f041ac81d102f2 0x52629e8209030a) (w 0x187429083f70f91 0x11b439c80fb0206 0x61624c821d03f6 0x2dc65c803d02dd)) (q (w 0x23c0c2416f80c6 0xf4466682ed02de 0x15ec279862d1b6a 0x384c73087d307de) (w 0x82457281790af6 0x5be17687cb0b4a 0x5ca0c2c1210d1d 0x18e03180b7007a))) (q (q (w 0x2445281851835 0x3c6c0318083011a 0x5e43e5816f0f8a 0x2b9439483ef1a52) (w 0x1ca451885a50412 0x14e43e385a511fe 0x14a457282090a6a 0x35c3e540638292)) (q (w 0x14a400d810d0f7e 0x6c06b40838292 0x14a43df83490f96 0x1f3205bc1490106) (w 0x52404180b70312 0xd3c113824e8107 0x1bcc2e38333059a 0x56409481bf0d0a)))) (q (q (q (w 0x87c21b82f9025a 0x11c436e86cf0576 0x5240ab86e88293 0x12dc2c441498576) (w 0xeac2c3416f8926 0x12645ed418587b6 0xbca0e8c3df0d6e 0x1a941bc820518e2)) (q (w 0x23bc257868b13be 0x35a113c2bb0a2a 0x35e3df87cd0a5e 0x203a11cc91d0f85) (w 0x764133423b9066 0x9cc0c341d98132 0x3a240d28aea8483 0xe0a0d2c28d050e))) (q (q (w 0xf1c1a942558622 0xa662268386851b 0x202077c30b01dd 0x13ec2f742ef813a) (w 0x4544ca43298622 0xd3604a886a822b 0x22e06e808b0895 0x96400d80650855)) (q (w 0x22c02f80f50f8e 0x26c2045c44b0f82 0x124446d435780be 0x1f0404583f506ae) (w 0xd5e06e84a88117 0x24221e3c55f0439 0x22e06e808b09ca 0xf2640d873b1041))))) (q (q (q (q (w 0x46a1edc8591041 0x3745e1411b8116 0x7c4d0408b8116 0x22c08d84e50012) (w 0x85c44f401f81ba 0x13940048a51009a 0x7c04f80dd0222 0x1d4a045c0dd0952)) (q (w 0x291c1c284430ede 0x37400d811d193a 0x7c08883568237 0x11bc22681790236) (w 0x216c45184bd08ea 0x7c52784b90976 0x2fea045c08b0f86 0x22c2bb411b89ca))) (q (q (w 0x22e52784b90976 0x13942bd816b0891 0x85e045801f09c2 0x22c10b88df14ed) (w 0x85e08984a88117 0x22e00f80dd0116 0x85e00f80dd042d 0x1f3211bc723046d)) (q (w 0x113411b43578116 0x4746c088df09b2 0x37424880f50f96 0x1efa11bc2170116) (w 0xe2c1a0852f02a2 0x110c37b873f0706 0x12ec203804b0082 0x11344ec846b097e)))) (q (q (q (w 0x44406e8bd90036 0x10600f823709ca 0x10421684e109b5 0x9c4cf404186ae) (w 0x47608e8cb90136 0x85c00f80dd0082 0x7c06e811c8083 0xb64004411d842e)) (q (w 0x44427084e50c9a 0x104185849f023a 0x1f1c10b801f01ba 0x7c0888b768083) (w 0x127c06e8a6a82a3 0x3d417b82378616 0x8dc2dc42d994ea 0x1a2c16c88091026))) (q (q (w 0x85c00d841d095e 0x7c0a880950222 0x1d7c7518938846f 0x11c5e58c9d07d2) (w 0x85c04580dd046e 0x7c0a884e10222 0x5440258405009a 0x32e420340418082)) (q (w 0x1292023c2170082 0x37402080470742 0x1f8409385268083 0x13842728b66808f) (w 0x344c023411d823a 0x6c10e87390a42 0x25402581730322 0x124408e83a1080e)))))))) (q (q (q (q (q (q (q (w 0x7c02083f50116 0x139426e87ca8083 0x11e24880f5074a 0x1cac023834d0895) (w 0x7c06e801b043a 0x9c4d040418082 0x11e00f8b770136 0x5e410b811b1971)) (q (w 0x7e00f80470082 0x1061a0812106bd 0xee2023c3170871 0x7c77f404b86aa) (w 0x22e5d5801f960a 0x15d206ec50b003d 0xd1c792411b824a 0x7c282888a823b))) (q (q (w 0x4bc63641518782 0x186c5d3412f80ea 0x85e2e7843703f6 0x2d3211bc18f0911) (w 0x206216cc1a709ae 0x324c3dc42a98552 0x60409f4317904e 0x13a430c418184fe)) (q (w 0x2240bb434d8b0e 0x63c64c8b448113 0xd5e62987c286ab 0xe941e0843b0f95) (w 0x9d41378b628707 0x69c68b43858456 0x42409b8007000a 0xfa65458a3087cf)))) (q (q (q (w 0x345422186f70d29 0x20a428c85b887db 0x11c403f836687df 0xdd424f85b8883b) (w 0x1f403b86788847 0x1dc197825280ef 0x27d406382c9096a 0x20fc23d82f705e6)) (q (w 0xfbc21188131966 0x153c48184af0d16 0x1ad203bc37507da 0x44389407d81ea) (w 0xf1c27c80310256 0x12640fd842b0ace 0xc45b987048257 0xfdc2dd85210a4e))) (q (q (w 0x6c24c84fd09ee 0x6c07782c084a7 0xb2600d847081df 0x37ac1ef42f3911e) (w 0x10cc4928453025e 0xfb600d821d0ada 0x156c1ef83d505a1 0x51c5e343ef8036)) (q (w 0xbd4488815e828f 0x91c36b415f8036 0x8740b485f7124a 0x5f444d87e50fee) (w 0xce20b4c01b103e 0x29bc1c8417d8682 0x367c414424784be 0x874470804687ef))))) (q (q (q (q (w 0x15e2023c44d0036 0x119a10ecd9d0a72 0x37ac390812f00ce 0x6c29583df0da6) (w 0x94600d82508847 0x932127c01b049d 0x6c195424d8036 0xd4e00d83528657)) (q (w 0x592221c01b18d9 0x6c17a41658036 0xbde00d82f685eb 0xbe222ac01b1165) (w 0x6c21542f98036 0x10ce00d84328857 0x11b221bc01b086d 0x6c25744618036))) (q (q (w 0x11b600d851488cf 0x155a237c01b0a9d 0x6c2b344718036 0x11fe00d8b0a88f7) (w 0x15b2241c01b0ad1 0x6c2b844898036 0x129600d85aa891f 0x2512253c01b10f9)) (q (w 0x6c3ab44a98036 0x12d600d85d8895f 0x17c225bc01b0bd9 0x6c2fa44b98036) (w 0x12f600d895a8977 0x19ca25fc01b0ccd 0x6c34644c18036 0x132e00d897c898f)))) (q (q (q (w 0x228226ac01b0bdd 0x6c34744d98036 0x72e00d81ca89bb 0x4fa270c01b1159) (w 0x6c4df413f8036 0xae00d802a89c7 0x14720aec01b02b9 0x6c13d44e78036)) (q (w 0x13a600d86b284f7 0x254a158c01b0561 0x6c36044fd8036 0x142600d86c68a0b) (w 0x173a09ec01b0279 0x6c053450d8036 0x144e00d8562814f 0x132228ac01b0d99))) (q (q (w 0x6c23444c98036 0x147600d86da88d3 0xb02290c01b0bfd 0x6c37542c18036) (w 0x66e00d819a8a6b 0x1cc229bc01b0b71 0x6c07645398036 0xa0e00d828281db)) (q (w 0x62a1a5c01b0695 0x6c1eb418b8036 0x7e600d81f887af 0xb42110c01b0441) (w 0x6c29842d18036 0x14ee00d873a8a63 0x324a14ec01b0539 0x6c049453f8036)))))) (q (q (q (q (q (w 0xf2600d83c88127 0x952194c01b0651 0x6c0f242558036 0x89600d822483cb) (w 0xf1a09dc01b0275 0x6c01243c78036 0x7ee00d81fa804b 0x185a113c01b044d)) (q (w 0x6c06b45418036 0xb7e00d82de81af 0xa32022c01b0089 0x6c02b428d8036) (w 0x86600d821880af 0x5ba0a4c01b0291 0x6c097416f8036 0x85e00d8216825f))) (q (q (w 0xc5a154c01b0551 0x6c0c043178036 0x107600d841c8303 0x4aa03bc01b00ed) (w 0x13c043401b8036 0x4ae2998df6810f 0x12b2299cadb18a5 0x1c0a0417f82fe)) (q (w 0xe36003838c8283 0x93a256c2bd0dd1 0x110c1d383338666 0xb2449287010d9e) (w 0x39b4156454b9482 0x16743df42ad80be 0x6be0d781e28a9f 0x93a0f1c6cf0591)))) (q (q (q (w 0x11ba2abc27300e2 0x126a2aecdaf10ee 0x17545cd449b81f6 0x157e1c7838103de) (w 0x30120b4cce502d1 0xacc16a44018802 0xd0c189862101ce 0x1af433e839b0d62)) (q (w 0xdc19d40e7838e 0x267402842b38672 0x4fc2bf834510ee 0x27d425a846f08ce) (w 0x84c27e815c85ab 0x1a9429a86f70dba 0x20ec16a856b0592 0x8240bc8a568677))) (q (q (w 0x13f66d480088737 0x1a4465483790671 0xaec23382c90d16 0x159e29484dc8ac7) (w 0x27422b4c0f513ed 0xb7a0d7c21b035e 0xd04692456d8ba6 0xaec0908339157a)) (q (w 0x15c60cc82050d4a 0x16a22c2c2bb1025 0xcac38b82cd07ba 0x162637b873f074e) (w 0x368a16bc2d7191d 0x231412a45a98066 0x140438245ab93be 0xe2c2058035092a))))) (q (q (q (q (w 0x110c579854506e2 0x14bc492873911aa 0x9d41f288288717 0xa7c34e440b84d2) (w 0x110c03d8b30853f 0x16de308833e8a8b 0x11ec22184230a89 0x151633c83de8847)) (q (w 0x4bc08f81071301 0x37ac73d83ec820f 0x16e60ee8925025e 0x113c22984570845) (w 0x108e0ee8739124a 0xd0c1a281e70501 0xa0612a89f51172 0x10a40308ee90bc5))) (q (q (w 0xb8c58b81530cc6 0xd642b9899905c2 0x17c0bc80830e82 0x19840dc843680c3) (w 0x1e444d540838576 0x5220a9c17902ea 0x52602f87c506ea 0x6e602f89991dcd)) (q (w 0xa6c1ac8179072d 0x3b3c10681b9036a 0xe6a0dcc5590306 0x60c0a487c3051e) (w 0x15640dc8ecf0286 0xd240c441498f82 0xd641c641b98ab2 0x1e3452980090086)))) (q (q (q (w 0x5e40a98c9900c2 0x1f32021c1490372 0x2f7c1f44061821a 0x10c03041498e52) (w 0x54e79382c88087 0x13c20dcca731191 0x822106c4ef078a 0x99a021c043021a)) (q (w 0xe8a14dc2651a3e 0x181c1f842e19506 0xde401242e384d2 0x2443e140258cc2) (w 0xd6658f87c28693 0x28c21c6c2930f85 0x1bf4264439b88fa 0x9d41b382c887d3))) (q (q (w 0x13bc26f84f08853 0x24d435b83b6889f 0x3c008848e876f 0xdc01c850488a7) (w 0xe615d82f8806f 0x7ae0f581e90499 0x93607c84d316e9 0xe9a23ec3450395)) (q (w 0x86475944c9868a 0x127c21b42198b46 0x229c1e981d089bf 0x77421984890e56) (w 0x15ce2a8867883a3 0x32f220fc341083d 0x40401c45a38e96 0x86627d82188073))))))) (q (q (q (q (q (q (w 0x1fe419084d50fed 0x2c4c44345bb8fda 0x6e0e8801b0976 0x77400d87390aa1) (w 0x209c265883a8b7b 0x3e407f85728b9f 0x1fe424c85f307be 0x1f2c27c84fb07b6)) (q (w 0x26ec2c286aa87b7 0x117c244457388da 0xfe45ba82ce8b0b 0x115c2c3849d0926) (w 0xeb40a68c151086 0x1e3c0ee872b11c2 0x15f2167c57f08ce 0xf1c27981570ace))) (q (q (w 0x7743958179114e 0x7f429a41578932 0x1ce440781310036 0x4c438341fd83ba) (w 0x1f2c0ee892503fa 0xfe614d8c8e83fb 0x20fc41e84570a11 0x1aec02b44939056)) (q (w 0x127671f881680af 0xfe60eb82d707f1 0x14922b3c17f0fb1 0x203a2bec4a50862) (w 0x7e43e145678ace 0x3d403283f88bb3 0x774492847b0886 0xfba2f1c1310bc3)))) (q (q (q (w 0x20541f6c3ed1bd6 0xfbe0ee8925025e 0xfbc2a485b90f89 0x110c46a86770afa) (w 0xfbe23d81dd124a 0x20e440782bb0501 0x4c423f83ef1036 0x5541f989510bca)) (q (w 0x1b7438081dd124a 0x16e62f182430592 0x17a602182970f95 0x5541f989510b72) (w 0x17b603f85348b73 0x25442f485b90f86 0x1f122dcc15507e6 0x1941fc85e982f6))) (q (q (w 0x14d40fc87c301ea 0x17be09885b90cea 0x1ab22f4c5e90ce9 0x2544395852909e6) (w 0xfcc0ee85790af6 0x10c3e588ab090e 0x16e40aa85ef02f2 0xc0e1818ba08b73)) (q (w 0xa9a2f7c1e700ad 0x1f22f8c7c50576 0xc5409f407d80ca 0xd1470d81ad1892) (w 0x39441af82bd056a 0xb2429a87c30d22 0x205c12b882b0bc2 0x111a2fac5b902aa))))) (q (q (q (q (w 0x3ad41fa801b192a 0x1cc03686b50f96 0x14d44a880f500ca 0x16040aa83f30cea) (w 0x178c3e185b90262 0x2b455445f78bea 0x54464d83c11de6 0x19b475a415188ea)) (q (w 0xfcc29a895100ca 0x114409881510f96 0x5542fa85e30bee 0x79c109815c82a3) (w 0x1a944a380fd068a 0x19d429a85ab13ea 0x95c415880b0a32 0xb2436e8155102e))) (q (q (w 0x17d624487cc8a33 0x1df42798ef3089a 0x17de2c081fd003e 0x176c3038c0f0b2d) (w 0x1f141c18ad90892 0x17dc23a811b09e6 0x5462dc81510a32 0x19d403ec07d0a69)) (q (w 0x6dc03284e28707 0x17ee2cb84490bef 0x1f240bc8451029d 0x53e0a881550b72) (w 0x54609885e30bb1 0x9f470345b98f92 0x19d41a283430066 0x8d42b082b10a6a)))) (q (q (q (w 0x4c440a883f0576 0x17660a787d08067 0x178e27783a505a1 0x14ec27980f50f96) (w 0x176422b84cb0cea 0x16e43e4814f0066 0x1d413e815c8bfb 0xd1407e853513ea)) (q (w 0x20dc15d85ab02be 0x209440789291072 0x16e40a781310bfa 0xf660ce83d882bf) (w 0x57e0af85b90bd1 0x115613f846508a9 0x1cc35a801b0f95 0x17843e180f500ca))) (q (q (w 0x10b42c085350cea 0x16ae41c801b8262 0xd140e5c20f0395 0x22542a182750626) (w 0x178438086cf0f86 0x4c417685810592 0x13ec00f87ca8a87 0x150c3e845b989e6)) (q (w 0x16ae0af814f0b56 0x17f629e819d18bd 0xd1c3de83d90fcd 0x1f0c270806d0682) (w 0xb2429a85e10e02 0x16ac3e881310a86 0xe0c0fe4543829e 0x150c0af842d0b02)))))) (q (q (q (q (q (w 0xaec24f82a682bf 0x17c44bb88150262 0x57e0af85430262 0xf5400884f7076d) (w 0x15041e381fb02ca 0x149c20682c9111e 0x137424c81dd0e72 0x440ad8e668023)) (q (w 0x1f4c2d187c304ea 0x4c40a782c90d9e 0x57c02187cb0bb2 0x4c401240118b02) (w 0x1f1402187cb0202 0x463e3815f0022 0x53e22b8589071d 0x57e1fc8e6f13a1))) (q (q (w 0x596407892109a9 0x3e438685af0d4d 0x19d425d852b08be 0xc4c18a85f30a76) (w 0x57a153c1311252 0xfe2048c09103ae 0x152a0afc1d70606 0x1dbc0a7430399b2)) (q (w 0x32430e8b98829f 0x36dc33c870d08f6 0xd144dd86810d12 0x117422f807900e6) (w 0x356c1f98313062a 0x55429b87370852 0xede2d187c28707 0xd141a1827d00ad)))) (q (q (q (w 0x1d403d815c80af 0xac4215827904fa 0x1bdc264814e878f 0x10362728546829f) (w 0x11764bc804d13a1 0x10a21c1c3831051 0x15c12a44c98dfa 0x1356105833880af)) (q (w 0x75c272c1470011 0x13260aa84c889ef 0x10ae2158e2708f5 0x20ac41f807f0851) (w 0x5e462f882e8853 0x162632f8eb48a87 0x2022d1c9950f85 0x265477c45ab822a))) (q (q (w 0x16be27784eb01c6 0x12442d7825b1049 0x16be0ee873909d6 0x141e28a231741) (w 0x1ec108400581c6 0x14d41b6834b0b96 0x197c412819b16fe 0x16bc002899b0262)) (q (w 0x24942f2898101ea 0xf4c2a2400583ba 0x1cac29a88a700e6 0xdb6244843303ba) (w 0xf6c07189950f86 0x77439c892502aa 0x19d407c80ff01ea 0x16221e9c0110f96))))) (q (q (q (q (w 0x1ce41e985458262 0x1d6c00287cb03ba 0x16008815507e6 0x202c1e9c13107dd) (w 0x77439c8005101e 0x77439c83d2800b 0x11fc14043d385da 0xf4c09888391646)) (q (w 0x1bdc17682bb0a32 0x1a2c0ee89250ad6 0x14140c15508ce 0xd2c10840058bca) (w 0x14d400685050b96 0x133c28142118cea 0x12ac2c383db07ba 0x11344ec83a50912))) (q (q (w 0x8441fa84470896 0x249439c878f0eb6 0x119c1f984bb00ca 0x4c429a81dd0afe) (w 0x17940088155107a 0xf0c29d87ca87a7 0x101c223844b089a 0xf0e00189f91526)) (q (w 0x24941e18065023d 0x20404e87c31482 0xf0e002801107a6 0x172c57984170421) (w 0x9ec2d0869887bb 0x12ac24785871d1e 0x11e44ec83a50f6e 0xfd41fd84470896)))) (q (q (q (w 0x343c7875b07ba 0xfcc39c870100ca 0xb2429a867508ce 0x266c41c883503ba) (w 0x18ba1eec5e502aa 0x12bc25485870a36 0x111c225844d074a 0x26743ad821107ea)) (q (w 0x119c1f984bb0f1e 0x4c4690813b00ca 0xf741e983c31022 0x142f2801102aa) (w 0x19413087c28423 0x4c429a8e510d4a 0x6dc16486910576 0x27d434582691172))) (q (q (w 0x141e982bb08ce 0x9ec6d142618422 0x82c10986f702ba 0x2e42b5845301ee) (w 0x20d429a86750d4a 0x84413081311072 0x16002842d0022 0x1f0c07a89950175)) (q (w 0x5542148859102a 0xe0a108c1dd124a 0x1f2a130c13103f2 0xcc41542198432) (w 0xe0e08a80ba8067 0x9f407e83431ad1 0xf1c12a88b904f2 0x209c40882bb13ea))))))))) (q (q (q (q (q (q (q (q (w 0x119c345856b0dee 0x16ac13087c28787 0x4417682110432 0xa044094211800a) (w 0x37ac2154219800a 0xec449a870d01ce 0x9f4200858716fe 0x13fc2cd857f04f2)) (q (w 0x318c1e18c8109ce 0x152410c84570996 0x84403b85190066 0x119c3c7856b0e7e) (w 0x140aa83f30eb6 0x3e41b640338022 0x1f0c3e583db03f6 0x2ec005809d03b6))) (q (q (w 0x5540ee8739124a 0x2e0198011000a 0x84c6d185f902b9 0x3dc05c86a50416) (w 0x2054098853501fa 0x15ac37b815510b2 0x368a03bc1dd124a 0x112c01783f50696)) (q (w 0x19421682431342 0x1cc1538162805f 0xbc3e185371ca2 0x19d456e8453074a) (w 0x5544088d210276 0xb2434884670f1e 0x2c03b87d108aa 0x442b58033085a)))) (q (q (q (w 0x16a4221402f800a 0x3f407b8e090d4a 0xbd413c827d0686 0x27d41888d5304aa) (w 0x1f4422a802f0576 0xcc216800b00ee 0x774492856b0dee 0x2e00284670d16)) (q (w 0xd2c33c84951269 0x100412d83a916fe 0x1ce4412819b0cbe 0x247c133402f83ba) (w 0x1de15e8c9e8067 0x394403985d70686 0x1f0a0b1cd331ab6 0x6dc01781630066))) (q (q (w 0x32041d2801700ca 0x20d441b8add0a6a 0x2c4cd81311072 0x119c3c7856b0ede) (w 0xfcc3ad82c90d22 0x16008800502aa 0x27d41888d5300ad 0x1bdc41d88110576)) (q (w 0x2e233868b0ad6 0x1412017c2ef0f85 0x37d419785cd1c66 0xd14344876b0f0e) (w 0xce233899d0686 0x15e105822b0b99 0xcc0f681e70ab9 0x58e2bf82c1027e))))) (q (q (q (q (w 0x11ec22182fb0a09 0x37d415e8331065e 0xd1434481ad0f0e 0x26740ee89250686) (w 0x5ec654419b88ce 0x18dc00984e883cf 0xeb42478587038e 0x33444e140138afe)) (q (w 0x1f2423a809d1416 0x14f43e586bd0026 0x1efc03587c50d62 0x90c3e784670f1e) (w 0x67422840138022 0x1b43df87c90f4e 0x4c3e1854b00fe 0x14188831506ee))) (q (q (w 0x4e1a28343068e 0x98c24381410145 0x16fc01f86091c46 0x14f41a8839f01d6) (w 0xfe63b85db0362 0x1f145a8853318a6 0x1a2c0aa81e70f7e 0x340409f826908ce)) (q (w 0x352c71c850480db 0x28e2bf820f0d12 0x28c3dc40eb8fc6 0x9bc075853d05ca) (w 0x4fc03687c304e6 0xd1c1a183450026 0x17943e980050682 0x440aa83f30eb6)))) (q (q (q (w 0x47415e86a68027 0xb2434887bf0246 0x1b616083150626 0x14cc629835b007d) (w 0x440aa8d0116a2 0xfe00287c504d2 0xb9401f80a10f85 0x12d412a806d0a7a)) (q (w 0x142b586f70026 0x174c14c40138fa6 0x1d1c30d84a6807f 0x14f42e985d50cc6) (w 0x1efc55987cb035a 0x1b63e8806b0f9e 0x15ac3b7831506ee 0xd141a183470682))) (q (q (w 0x5e00b867a8147 0x32042bf86b10b0e 0x21542cd889504fa 0xf643dc40eb9136) (w 0x15d401f8662823b 0x12f470084f30c36 0x1f440c0811d0b36 0x1bdc0f380eb0a7a)) (q (w 0x1a2c2b5878b0ede 0xd0c1a084670f1e 0xfe051813f068a 0x9d4358801715b9) (w 0x1f3c2bf8c8100ae 0x95418983150fa2 0x1401f82c1096a 0x15ac37b80130fa6)))))) (q (q (q (q (q (w 0xfcc3ad84670f1e 0xe1a002c01102aa 0x1f1a009c4130baa 0xad43534005800a) (w 0x5e23d8235018e 0x77439c852f0af9 0x119413f84c6807f 0x9f413c815c8147)) (q (w 0x882075c2b100ea 0xb240c080671bd6 0x2743e1406788f6 0x27dc07f8252813b) (w 0x249424183ad053a 0x77439c872b11c2 0x48e1808004823b 0x55c259815b008d))) (q (q (w 0x13744fb829d0906 0x1f2c41e882b075a 0x77439c872b124a 0x443e740478086) (w 0x11c02187cb023a 0x4400281230262 0x5542a140478f92 0x10c3e584dd0a52)) (q (w 0x48c00280470262 0x12f41be838e800b 0x2ac2bc84f3089a 0x11e2cd81790a7a) (w 0xe8a08ec4f30be9 0x942091cbab1d0a 0xa1c3e18cd9101a 0x9a40f88d41036a)))) (q (q (q (w 0x1db475885db0842 0x16b40aa8b6d0246 0x48e0028cbf036e 0xf9474481a51349) (w 0x16b42518a2b0df6 0x48e00281230283 0x6d41498bb10ac9 0x16b471483e5053e)) (q (w 0x128c2838e8482af 0x55e2d68157090a 0x1dba091c0050246 0xd843d7880b044a) (w 0xae098802a82b7 0xe3c13f82d10f65 0xe940cec56b0ede 0x19d20d2c59916ce))) (q (q (w 0x676244819d09a6 0x1432686250349 0x3b540eb829a834b 0x6c40ae815a8363) (w 0x4f4032807500f6 0x9e43d983fd0262 0x131c05181f504fa 0x6743e581a50616)) (q (w 0x28e01580050b32 0x6044708cdb0f65 0xc2c5b383a503ba 0x2604126870c827b) (w 0x13d427c87b30cee 0x60439f892511c2 0x1f2c2b581dd0912 0x19241858625027a))))) (q (q (q (q (w 0x2c401580a30c9e 0x140918a9502aa 0x4c429f87b68057 0x7742448925104a) (w 0x48c54a802b09e6 0x10340428d868057 0x4c421188288147 0x3b8a09ecf0f0163)) (q (w 0x34075415b8246 0x57640783c70a6a 0x2f1a0adc15b00c1 0x6760eb8d930536) (w 0x17cc71f855b03a1 0x6720d2c1dd124a 0x115c058419d9daa 0x1f0c0ce81fd1b32))) (q (q (w 0x2c63e58581034a 0x1f2c0ee87390a8a 0x48c002815b034b 0x79e0eb8014838f) (w 0x83c1018bb30f41 0x6d415f83c51656 0x1f740ef8059054a 0x95c2058bab0dfe)) (q (w 0x16cc226815502a2 0x191c32084f30b6a 0x18400281e70f86 0x1660e3802b0246) (w 0x1643e2813d0f99 0x132441b40598246 0x323c3e1836d00c3 0x40407f80f90f8a)))) (q (q (q (w 0x1643e581fb01ea 0x140e384f30c8e 0x57441b40598246 0xdb40b3413d904a) (w 0x3fc07c81a509e6 0x55444487c306e6 0x3fe3e581dd124a 0x1924058861b0475)) (q (w 0x3fc3e58467133a 0x1f1408081fa8163 0x1f2c07f80b109e6 0x48c002805902b6) (w 0xa6c051859680b3 0xfda051c1d7178e 0x1894326830b06ca 0x1c6c21c83a516ce))) (q (q (w 0x1f2403f8e3f0d52 0x1c7c447811e8163 0xe943e4807f1cb6 0x1664324862516ce) (w 0x3b5405187c30162 0x4c438185128147 0x3b641b340b182aa 0x219c3a480b104ea)) (q (w 0x4c41f440b189e6 0x28c0f387c30162 0x95c2de40a382aa 0x122426984d11cb6) (w 0x24941b988e102aa 0x18603087cb03ba 0x1843e181e70339 0x992030c5810146))))))) (q (q (q (q (q (q (w 0x3d413484ef0b1e 0x14d433a828300ca 0x30452640a38b32 0x133c07a800109d6) (w 0x110c03a807b01d6 0x4c40ee847b124a 0x1643e880a30c92 0x63e48123000a)) (q (w 0x107412b80b91015 0x1f4400087c304ea 0xac02c806102aa 0x16408e80050246) (w 0x23a43fe85348003 0x1ce43958925053a 0x122427c84f503ba 0x43e581fd027a))) (q (q (w 0x1604002805900c2 0xcaa000c02b0246 0x1f2a015c30f04fa 0x23a429389951b9a) (w 0x1ce407a84310f86 0x77433a853503f2 0xcc00b40598262 0x1e3c3ad81630e9e)) (q (w 0x209c23383f30afe 0x186002862d02aa 0x8143218a110ac1 0x177462786630c0a) (w 0x3bc0da8341050e 0x13cc2948ed5147a 0x129407a80650f86 0x19d429a81f90912)))) (q (q (q (w 0x1794098806100b2 0xc7415f4059800a 0x166000805880eb 0x3d444e80c1020d) (w 0x133c0ee8675124a 0x1d3c09f407b85da 0x15fc3c7819b04fa 0x209c414846701de)) (q (w 0x4c4316811500f6 0x15fc0cd407b800a 0x1f0c2f687c88147 0x1ee02c800100f6) (w 0x221c2e783ab114d 0x3407c86870e1a 0x14d425d852b006a 0x4c42f988e90cea))) (q (q (w 0x1f2c0ee872b0e72 0x1f3402c800100f6 0x4bc1f6857c806b 0x19d429a80610f8a) (w 0x77439c89250262 0x3ac19d40598bca 0x1a443e289df068a 0x19d400681310592)) (q (w 0x28c4ef40618a6a 0x209c414880b0056 0x1bdc316813100c2 0x16416486910ad6) (w 0x1f3401a8001000a 0xd60ab81408003 0x390202cc40d0b2d 0x167c0cd40618646))))) (q (q (q (q (w 0x15c028407b8b0e 0x28e16a857f02c6 0x1afa058c05f0bd1 0xb141a740c183d2) (w 0x98c01f86ef1276 0x81411187cd1bd6 0x1a9433080650f86 0x4c429a812f1c7e)) (q (w 0x1f240ee892506ea 0xfe43280b10cea 0x32a409480c105f1 0x1f43e540b18576) (w 0xfe33a803f0202 0x1f600f85070451 0x12a01fc03f10c9 0x4c4041404b833e))) (q (q (w 0x10c3e5810102f2 0xfe02f803f0f8a 0x5e41cc828f0305 0xc9410081b48183) (w 0x5f41c840eb864e 0xe47338269048a 0x1a2c36786910616 0x119c164843702b2)) (q (w 0x4040bc82bb043e 0x10c3e5805f0f8a 0x6dc2cc8e4a81ff 0x41e1288595164e) (w 0x4762bc8a6d0919 0x91a091c1590665 0x6dc07f87c30522 0x1a2c348830b0072)))) (q (q (q (w 0x5e423382c9086e 0xaec02187cb0202 0x1f22097c05f0f8a 0xc2c6b6413d8a82) (w 0x6dc10282f7067a 0xd8c032826504c6 0x119c345810102f2 0x10c3e582c90d22)) (q (w 0x4f20a8c05f0f8a 0x1a14379413d8262 0x31c15a834f02b3 0xd7c220807900e6) (w 0xb7c0a186751ca2 0x20442b381310276 0x1a44107815506ea 0xfc02f80ff0592))) (q (q (w 0x31c15d8e50818f 0x31e3e182c90d22 0x1dfc6fa838b069d 0x18546f582d30dde) (w 0x1a942bf82230426 0x119c4ce86610576 0x11ec07e80f703ba 0x219409887cf01ff)) (q (w 0x4ee3e6803f06ea 0x3aa0a1c1010105 0x1f4c0aa80c106ea 0x554060830b03ca) (w 0x1f3c3e880430f96 0xfc063813b0f9a 0x31e28085848183 0x306060812f0275)))))) (q (q (q (q (q (w 0x2194098847b02f6 0x2494080813c81d7 0x11dc3bb412f83ba 0xc44f413b833e) (w 0x4f602f89a1123e 0x19409e88070f85 0xe9409d813106c6 0x5ec27987cb0876)) (q (w 0x67c1b782c30516 0xfc060805f0f8a 0x11141fa8524807f 0x13cc294843b074a) (w 0x5e423b8de11c3e 0x404098836300ca 0x77439c87cb0f8a 0x2a94060805f0086))) (q (q (w 0xfe0aa803f01d6 0x1f0c147813102a1 0x10c3e5803f025e 0xfe02f87c501d6) (w 0x10c3e581310285 0x17c3e2819f01d6 0xfc55240c18182 0xfe0aa80c101d6)) (q (w 0x13f464440c18f82 0x366467809f01b2 0xd040b8885f0729 0xaec05c8e2b0242) (w 0xb2434886dd01d7 0x1bb209dc7c3025f 0x3d4041413d87ae 0x27c0a1c12102ea)))) (q (q (q (w 0x360c0b8409f919e 0xe5420f817082a3 0x251c17c830b01ea 0x27c09d415b8576) (w 0x12406c409f8182 0xe5a024c8cf0986 0x19413481730082 0xb2436784e30972)) (q (w 0x27c4324041841e 0x11428f833e813f 0x1161648691056a 0x6b464f8ea50959) (w 0x17442eb8403008a 0x11b43ad8d2105be 0x57640881c30376 0x132a088c11119d5))) (q (q (w 0x6cc4f441679b02 0x2340a241718372 0x187c2eb8688828b 0x18542598aaf0e1a) (w 0x166c06381bd16fe 0xaec2bf84cb18c6 0x1fbc3fa87f70ff2 0x15ac3b781dd11aa)) (q (w 0x1d6c233899d0f1e 0x31c368417b88da 0x15fc2cd852d0a56 0x1e3c41388291056) (w 0x42c0a840c788ce 0xcdc26584f30012 0x42e3e8803f02f6 0x24e407a81210105))))) (q (q (q (q (w 0x11a4063810b1612 0x1b7426780eb0f86 0xfc0bd82c90d22 0x261416785ce8217) (w 0x15cc24982bb09f6 0x267402f810b0f96 0x1f5a085c09f08ce 0x1f2c13884f908a6)) (q (w 0x186430d84910ed2 0x13cc2008b7f0c2a 0xaec2658c630afe 0x23843f787f50fee) (w 0x119c4ce81dd11aa 0x3320a8c46d0eb6 0x1024041845f006e 0x2eac07a84890866))) (q (q (w 0x12443b48a1709e6 0x185430c81110c36 0x56c2bf87c3038a 0x209c41482bb01d6) (w 0x267416486910dba 0xde01f815108ce 0x13cc52481a1126d 0x3ac3e187d10996)) (q (w 0xb2434886dd006e 0xfc04f810b02a2 0x267415d8984806f 0x154c2af40cd88ce) (w 0xe640b9826900ca 0x32a4041830b0242 0x318c25984f90936 0x235447084cb08ae)))) (q (q (q (w 0x1dbc16486dd03ba 0x1f2c06687d10ad6 0x42c3168151006e 0x352a01bc09f007e) (w 0xdc3e64083827a 0x164c06185c0806f 0x3ac0ad87c3036e 0x30e16486910dba)) (q (w 0xe3c134891d18a5 0x32240b940cd9052 0x2a54066843900ca 0x165c0a28599074a) (w 0x56c3e181b70b26 0x1b740ee88e101d6 0x15ac3b782c90d22 0xde01b809f0182))) (q (q (w 0x97a04fc2910771 0xa4404f83970466 0x3ac0ad87c3036e 0x30416486dd0d22) (w 0x8dc54a4037806e 0x1060e08040819b 0xde02f80370f89 0x42e279801f0f9d)) (q (w 0x2e41fa8a290f85 0x179c0938775089a 0x6440ee87390f7e 0x3602088c0370182) (w 0x14bc314410b8216 0x77446a81110f7e 0x30401b8191032a 0x3d41a640378f9a)))))))) (q (q (q (q (q (q (w 0x1b742bf82bb1952 0x119c4ce878f0592 0x664024813a8223 0x11c209dc05f0182) (w 0x28d427985770a52 0x4343e587c90932 0x77439580c10332 0x116c284413b8276)) (q (w 0x51609d8036827b 0x142c0a482b70aed 0x99a0a4c1991232 0x26140db8d9f00ca) (w 0x1f0c15d815b0ae2 0x30a40a4844d025e 0x1b740ee88e113fa 0x119c4ce82c90d22))) (q (q (w 0x1f0a0a4c0c10332 0xadc42d417b851e 0x5f60cc850b1232 0x60e57d878d1235) (w 0x64655e8b21118d 0x5c20c1c1830f85 0x1f0a0b8c1990ae2 0x2643e1419583aa)) (q (w 0x29612180a48133 0x1f0a0cfc2430545 0x25c3e1408d811a 0x21604287c2812f) (w 0x1f0a0d0c2430e15 0x90c36541a5842a 0x6e638787c28367 0x1f0a0e1c9ef0f85)))) (q (q (q (w 0x90c3c041c79496 0x75e1218a1c83ab 0x32c20efc24314a9 0x34043e141e58486) (w 0x7a64f387c283cf 0x1f0a0f6cd550f85 0x31443e141f1930e 0x7f64a087c283eb)) (q (w 0x1f0a100c96d0f85 0x37543e142038ee6 0x84612e87c28417 0x1f0a109c8570f85) (w 0x7fc3e142159a72 0x86663487c283ff 0x2b4a10fca0f0f85 0x90c2b242218486))) (q (q (w 0x89656b87c28447 0x373a114ccfb0f85 0x90c4ed422b8486 0x8ee12183688467) (w 0x1f0a123c6df0f85 0x90c1f5424d9272 0x95e13687c284a7 0x1f0a12dc24313c9)) (q (w 0x35343e1425d8c76 0x986121898884bf 0x1f0a131c8cf0f85 0x2ce43e1426598aa) (w 0x9b65a887c284cf 0x1472138c2ff0f85 0x90c44c427d8486 0xa1e12185388503))))) (q (q (q (q (w 0x1f0a145c4c30f85 0x27cc3e1428f92b2 0xa4e4eb87c28523 0x1f0a14cc2430901) (w 0x90c298429d8572 0x89e11387c2853f 0x1f0a151c9c10f85 0x73c3e140238046)) (q (w 0x2fe05f87c2839f 0x1f0a0ecc1d90f85 0x1cf43e142a585e2 0xac664487c2854f) (w 0x1f0a121c24307cd 0xa6c3e142ad855a 0xade62b87c28537 0x1f0a0d7c1af0f85))) (q (q (w 0xb5c3e142b999d6 0xb0e1c187c2857f 0x1f0a04fc09f0f85 0x1843e1415f82be) (w 0x6760ce87c280c3 0x1f0a0d8c1b10f85 0x11743e1404b8096 0x8c611887c2858b)) (q (w 0x1f0a167c3f90f85 0x3643e142d389ee 0x12602487c281b3 0x1f0a08ac1150f85) (w 0x10c3e540918122 0x85e24c821685af 0x367c032814302e5 0x27c3e4857308ae)))) (q (q (q (w 0x23843e680430472 0x5e4060804903ba 0x1f3a0a1c05f006e 0x3040bc81430082) (w 0x9c40da4041806e 0x73c0bd808d14ae 0x8e404f80c28287 0xdc02080c102f2)) (q (w 0x30c0c181888187 0x5e43e680c10286 0x4ba020c041006e 0xdc02080c102f2) (w 0x229a01bc05f0f8a 0x13cc3e5815b19fa 0x27f422888fb181a 0x1b740ee872b0332))) (q (q (w 0xdc0a280c10592 0x3643c881908083 0x3ac01b8199137a 0x1a4436e804302f2) (w 0x10606080410592 0x367a02fc13b006d 0x1702061c45b00e2 0x6dc075805f056e)) (q (w 0x1a4436e815b02e2 0xdc06081990592 0x664075809e80bf 0x1b7402f80210182) (w 0x17e01b82c90d22 0x10401f81e31e15 0x12c21a8526813f 0x1b2417c8269019e)))))) (q (q (q (q (q (w 0x16442cb8599036e 0xb4439c86dd074a 0xff40ee82c90ede 0x116c04f856b0576) (w 0xfc3f787f70f56 0x33da01fc0370082 0x5c40db80eb03b2 0xb2436e869102b6)) (q (w 0x52401f819902fa 0x17c01b8041026a 0xde432805f009e 0xfe01b80050f81) (w 0x5d2020c0370f8d 0xdc104404b81ea 0x17e46c8578809f 0x305c5d588850745))) (q (q (w 0x20bc58e8ae4813f 0x89a060c161146e 0x33e4de82630242 0x257a075c0f50e49) (w 0xdc150412f8326 0x1fcc27d85ba826b 0x16ec3f9413b8ff2 0xd141a185ee8287)) (q (w 0x1b74160813f128e 0xaca0a2c2bb0592 0x1af433e86b1068a 0x169c30f89470392) (w 0x23bc36e810301f6 0xb2421b84c108c2 0x52615d803707e6 0xb5c0a484f302c1)))) (q (q (q (w 0xdc3f682ed131e 0x33e0bc80ce8293 0x16941088dfb0525 0x9a41a9415b8086) (w 0x81a0b0c701053a 0x8d4352837b0496 0x3ec4a387250242 0xb2421b86dd01ea)) (q (w 0xbe20b8c2bb05ae 0xe22081c103037e 0x3ac10b417b84ea 0xa44004417d8242) (w 0x62601b831a8307 0x442012c1210049 0x1fdc3e584f30b36 0x1fd4190813b0286))) (q (q (w 0xbb401b80050ff2 0x4440a887f28223 0x206c09880fe8277 0x5a07fc037103a) (w 0x18b42bf819b0262 0x5e2b586f70056 0x19c07b80fd0b51 0x4c44c087090d4a)) (q (w 0x1982033c2c9111e 0xb54098816306ee 0x3de236875b1076 0x10b403380171069) (w 0x1f0431680ff01ee 0x407f40178222 0xa8400b80370276 0x2cc0e34017806e))))) (q (q (q (w 0x6dc77281f1093e 0x32a417c8a2f035e 0x7f407a890d004e 0x81448f86a50242) (w 0xdc4de80490516 0xaec16486dd05da 0x2e005883c804f 0x32413c8343136d)) (q (w 0x32a409f82c1038a 0xac16486dd128e 0xb42024c56b0dee 0x12431985030752) (w 0x31c38b84570802 0x1864258856b0e7e 0xaec233899d0c2a 0x15fc236875b16fe))) (q (q (w 0x124a033c2ed0016 0x23da033c0670652 0x6f430f854900ae 0x19c41f82d51052) (w 0x15ac39f846916fe 0x12c4236875b0f1e 0x2c2bf86150c32 0xaec233899d05da)) (w 0xaf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8265069192102596050975),(2,16644571167),(5,74962256289190366115536928),(8,136354945564703),(9,13578434003444725203021),(10,136905305563302),(11,8855473106450785951790),(12,1121523315909451977),(13,8523328107788502302751),(14,13356040329),(15,127008090284239),(16,16174653495),(17,69823398898851888188809262),(18,698093680061587478),(19,8855473097105004224558),(21,11806425149669825126432),(23,8486434619642694344750),(25,109412214398158669301129256),(26,9187564043225508987072),(27,193),(28,1396163716931960863),(31,2031774),(32,64),(33,1761313),(34,41235243196458),(35,911191876784215842045863403553),(36,279805581780803299830032236554),(37,87971601694743),(39,1835041),(40,61484056204829929571723992932211417132),(41,15906488491),(42,136349911810075),(43,614090803521155562860756525088),(44,1040449725584040102),(47,1013424279260496014),(48,136901479964718),(49,14832631841),(53,15101255872),(54,4103663825821747655370449037074466671224487964),(58,1121514516997644435),(59,31131758546169789514309642),(61,59485386980333005847124384605360357407),(62,9187518998432672448654),(64,1035928528602734689),(65,896376791103941490525476306982),(66,79724190720046),(67,1121528812796502220),(68,716157013214765191),(69,1121523315238363340),(70,87420906364974),(72,69823362221554121311395886),(73,1035913680900112412),(75,113809051181102),(76,87420772081710),(78,113811735502894),(79,9187559539076192919756),(80,79169199677487),(81,7505387930142849250726298847207456),(82,7600707155339020124207),(83,4169428079254035374094),(84,72542633438249964670287902),(85,123709554950301),(87,1085462629361762350),(88,6287799533524459308782093082902534),(90,53198934889708114599313542),(91,14832246817),(92,3691372570),(93,9150666050926625734753),(94,936862535235395630),(95,932341891499909166),(96,1121520015159574561),(97,1504264403250700305),(101,136903090692231),(102,72543814286609952615407697),(103,7637668154594325544993),(104,170979964411974),(105,132505044361392),(107,15033663575),(108,932333094467354670),(109,8264789916149141086255),(110,1121523315909517519),(113,1117019163707097185),(114,614090802119094960408179769374),(115,4649870083188351113623204548976740013044744198),(116,47189460052425859396275059923991371802),(117,87421509443607),(118,7785340978),(119,6751801097940971544602),(121,127008694280407),(129,11437373169107428827143),(131,61151262878699353175269125449089949710),(133,1117015866782564441),(134,1843415),(138,118209782013998),(139,1121528264047124661),(140,1121520016770343085),(141,1040455223477928143),(142,72543851202616101191286928),(143,157232310509582),(145,91276150099880118107496475),(146,1040455223813472463),(149,1121528813467205789),(151,1121520016166215837),(153,8855364976076176875535),(154,15033679905),(158,508963388580814865),(159,35737886392352),(160,75264524642103369622093968),(162,3763428555802544554016),(163,101167352037523),(164,4563933386448215492455592204967966),(165,66498742218955219549765772),(166,12618036865563303231567),(167,8356649896469834682729153180336160),(169,3221610510),(171,1121528813870235793),(172,174273801043974),(173,68008792684323828375339041),(174,69519949751620455683670055),(175,69823066965548806469451822),(176,15975173134797358161966),(177,109412214398161418080157728),(178,41210611658976957437749214670743846944),(179,74961665921284479885369376),(180,8855301933380928405551),(182,130872972202277947478245423),(183,53882311598165),(184,5866357380205433446433),(189,13577312604388730609711),(190,75261498727469513269583899),(191,6509813789),(192,508942495779119121),(193,5903674262249270198318),(194,13208332681419567013961),(195,35737349365777),(196,1121520016166207521),(197,53331683188765),(198,75264524574545525981036622),(202,100616522227758),(205,36271390443044835881648159),(206,75264155639667901020430382),(207,7084346956007787855919),(208,911181902666588675438723858479),(210,95119232557102),(211,824246153520504977),(214,222104838832168),(216,75264155639651956557987886),(217,62871780463806830141816879),(220,64685206127272410330783790),(225,103915459821614),(229,747746613439941906456316862508),(230,1499200),(232,3763572688584954200096),(234,7464483870335431241828544866476079),(235,8486326515111373619247),(237,118211393020039),(238,428),(239,8486326530504804843567),(240,67705158993093764248363040),(241,303),(242,8486326515111373692975),(243,1117025214175485998),(244,87420973473838),(245,1360118426701742121),(246,1013423729169014830),(248,96768164454446),(250,113809252540462),(251,13355384919),(252,355810211233259546),(253,5906292758),(254,932332544376094766),(255,8892371092701952860206),(256,1085460978416599086),(257,62871780364720491245666350),(260,15033958433),(261,75264635363083714307612718),(262,118210788769938),(264,1013397337400287278),(265,69521130766637268535918638),(266,576949579437753851419110195246),(267,1121444139662458902),(268,8523364137141049483310),(270,123709488234656),(271,6789226074625088413742),(272,8486331036855090610223),(273,9187564043223361191983),(274,7932924208293585436718),(276,12416524334),(277,8486331036855224827951),(279,1013429227130306672),(280,62266173711751757956251694),(281,8486452634043150286895),(282,4026941466),(283,118208171581585),(285,8486326520609804279855),(286,13208413754460270682191),(287,1121528813870096557),(288,35737282256913),(289,7600882804521855770671),(291,1085468126920122414),(292,3288653839),(294,720663361889591342),(295,1360113478899417102),(296,1360113478899384334),(297,571993284664878967660584419375),(298,11806461178467179749408),(299,1085468126852767790),(300,86871082803233),(301,1035925232282550319),(302,67706930164301651246235694),(303,136904701190190),(304,8486470661088258187311),(305,932333094467485742),(306,127558852354094),(307,7637677211277644095534),(310,824257699667869742),(315,166038134448142),(317,11806461178465904492561),(318,8855085709465080946720),(320,9187564045975428710447),(321,62129386946608),(322,927847086824210493),(323,8855085709464812511264),(324,113813212414094),(326,35738154893360),(327,8523359645636050018350),(328,720663362090917934),(329,1013397337668722734),(330,127006882062382),(331,190221350723615),(332,1044962119358226479),(333,833264898251276334),(335,91280983579209279060885518),(336,123158188507169),(337,113809050419230),(338,75263897236601840853581870),(339,716158662482157614),(340,963883582840373274),(341,126456722907200),(342,8855261411430716538926),(344,91269868142638),(348,720663361621123118),(351,1040432131384459310),(352,35738154893344),(353,74962256289208513493475374),(354,8523310093394624233518),(355,62128917061661),(356,432),(357,13726043988679308509266),(359,1040432129304018990),(360,5369356358),(361,8523224524999825080366),(363,704545),(364,100615985537169),(365,1360166256665550862),(367,7248601130),(368,968390482211733654),(369,8707800057076181770287),(371,100617193595030),(373,886437612163876186140134916160),(377,287),(380,1396146124410372118),(385,4178651795085212523190142992908319),(388,108207347222574408523055151),(395,708171223306572491213976625178),(397,9187491972435854737441),(399,13651626560119993008178),(405,1441187618644951072),(410,67707483715244299234992161),(412,172627352502314),(414,172627352436762),(420,113809185431598),(425,1441187618913452080),(426,968374535870193809),(427,96768567328814),(428,98967925956654),(431,4026916890),(437,1121523862846480534),(440,1585320401323098144),(447,9187514495932623872204),(448,1657386792527724592),(450,4021732517377980375087),(454,132503030603822),(455,1657386792259289136),(457,12987156408366782939168),(461,1013429227600093329),(467,1441187618913386528),(475,1117024664486862894),(477,12987052816778924843040),(478,871584749544235018415329902624),(479,932341891298746414),(484,74961665822190993291083808),(487,968387731620216967),(495,213311766110280),(497,9150670556178675261608),(498,1121528813870252208),(504,1080969473349263407),(505,27918860446),(511,1121520016703504534),(512,199018181943307),(522,1080969475833340048),(524,864778000343892001),(525,91268995694638),(531,1085491219214500000),(537,53332488683552),(538,10604478491),(542,824246153319178382),(551,968387732626915470),(552,132506252337312),(563,420),(566,416),(567,424),(569,116562259992721),(574,50180425807610790001522565350305423402),(577,56630755123279),(580,53332220182560),(583,6912786470),(587,97317987409966),(590,86445797025730670308360223),(594,53332488618016),(596,544988887132012576),(602,35738154827808),(603,6912819242),(604,26391433527334),(606,544997684231733304),(607,508963937799495697),(614,100616455315591),(618,172627352502317),(619,824246153520488583),(620,544997684231667760),(621,136905372663886),(622,6174728218),(623,9150449851747642261526),(624,96722588789153246367678496),(625,166029410222094),(626,828762947891314822),(627,36574175408367542557081632),(630,199018181943343),(642,6577274922),(644,56630687957071),(646,7785300018),(650,5369356302),(656,508942496047562769),(657,824246153386319900),(666,2147737614),(667,508942495779250208),(669,544988887064903712),(675,116010759012502),(676,12987052816778052313120),(677,58030837634430405412380686),(678,932332544376094855),(679,85766269435936),(680,190221014786059),(682,10551929453568162258958),(683,11142189240628413808657),(689,292764215167688726),(692,1540314092601532495),(693,413),(694,15905644586),(695,50582501318685),(697,1080990368768901232),(718,35737349390365),(721,100615381377070),(722,85771571175457),(731,13357001127465413066778),(732,1040445321497026649),(736,1117024664486740134),(737,1035945575932190859),(739,4026941487),(743,72544035606949261717733408),(751,9187564032779745624237),(753,972895727078998095),(761,436899747228549151),(763,166037464145967),(765,11142873866397594206255),(766,123708950945937),(785,936862531476611143),(794,199027511091242),(796,1085491219147604110),(798,123709018071197),(810,7600923336367873196064),(813,1117025214175772877),(816,4026982426),(820,1040432130646196270),(824,8486466158589753491595),(826,2147737622),(827,1585320400450592800),(832,213308745809960),(833,220455571390504),(840,3547451),(841,1072111387911702669827462397966),(845,3186967),(847,3514653),(850,3691331610),(855,1441187618644819997),(859,3187015),(860,123709890822301),(865,127558852468782),(868,911196410293036462894704099358),(871,3547439),(875,1288047087694618638),(876,132506252411040),(878,3547447),(880,3350841),(881,4362420253),(884,3355828250),(896,3547457),(899,10551929453568162258970),(902,224306009833544),(904,824256598410469415),(907,12987016787981637378080),(909,3481935),(910,15200626076826045120544),(916,123709554942097),(917,3514711),(923,36574175444396339576037408),(924,3514715),(929,1837517581872365639),(933,15503646889),(935,1612345298024603689),(941,3416427),(944,13577853039091116417041),(948,75264635318065312367788238),(952,67706930173310499835478155),(956,11142342363015744405542),(967,3449191),(971,53330676416541),(973,34155733468823776454246414),(986,8486322015906839584791),(1021,1085495068377948360),(1047,105563720646689),(1048,1360143716006101039),(1049,203417436479543),(1056,11585266932796992405534),(1060,132506722214096),(1061,74961887183172657987985472),(1064,936862532618076299),(1066,1035913683047817277),(1070,190221350723610),(1073,12766074727397505351706),(1076,923333041904107668),(1081,75264340147644332089221280),(1083,3481959),(1087,100615380738099),(1091,1837521980254511180),(1093,977397681265098894),(1095,3547423),(1101,1080969474155085885),(1102,8486470661086043586694),(1105,8301976199303757439023),(1107,188022394642502),(1108,116010826260627),(1111,1008911880251637793),(1115,968374535870169230),(1116,11437526296992653131814),(1118,132506722082992),(1119,118211527385238),(1120,8892366588004559020166),(1125,1085491219147391136),(1130,3514721),(1131,1008920128266493985),(1136,3514703),(1139,190221350723613),(1141,190229135417375),(1143,3416379),(1145,1013423729169129617),(1146,87421711769734),(1151,15101305032),(1153,3481903),(1154,199018517487658),(1158,126458401448087),(1168,9150593984536427307062),(1170,3514655),(1172,9150593972441799458873),(1173,4427475312559356477480),(1187,170428060852262),(1188,1085481323139948679),(1190,8855486620551492485288),(1194,1013430875927601309),(1195,1121528813467664568),(1205,13651626521630039490576),(1207,1013397337870090382),(1208,172635338539055),(1209,13651626529326620885022),(1215,10469515325),(1217,972895731307700371),(1218,13651626560120932646962),(1224,75263934170622935413432353),(1225,3481969),(1229,126458870390880),(1230,3449203),(1232,113812742193290),(1244,1121522766153654479),(1245,3416435),(1246,113810124955694),(1249,9150670554527931424966),(1251,100615985488010),(1252,1013410532143898771),(1253,8486466158039661658246),(1254,123158188392481),(1257,136343804387383),(1262,932345738918355079),(1270,3481963),(1274,544971292731113504),(1275,1540287703248658454),(1278,136904298848416),(1283,123709890846858),(1285,1085491220020134095),(1290,114363102224523),(1291,8486470663288824971398),(1293,132503030833198),(1296,69521130766659259036942470),(1302,9150670557827942711496),(1305,105563585773595),(1307,136904298930380),(1310,1121528812863414441),(1311,11142914389993918423054),(1312,28724166703),(1319,123709286916303),(1325,132506252378321),(1328,203416564064306),(1333,136903359135890),(1344,136904298897592),(1346,828762947421692051),(1353,9150670554527864299720),(1354,1080987069696835665),(1355,13652220971491749609499),(1356,8486367051904052510750),(1363,1040449725517127830),(1368,132506654793897),(1369,13577348635934797389872),(1378,114363102478471),(1382,8486466158589753508040),(1383,75264635363109005894017224),(1388,114363102494918),(1390,13208413754460270772294),(1392,8486466157489234174016),(1393,136904701575337),(1394,105563720744993),(1395,136904701305001),(1397,1121530463808970968),(1402,123709555343560),(1409,98416425255046),(1411,136904298438801),(1414,827009236169709322316370542671),(1419,8117288055794293702795),(1421,97318390079534),(1424,10470252679),(1426,101167351849095),(1427,12322933991431280402446),(1434,9187564043225508806832),(1438,127005875298350),(1439,9187564033879257505968),(1443,200666509836360),(1453,66498742345067554189582476),(1456,14832697501),(1462,136904701567177),(1465,1504253408134668358),(1471,199018182058061),(1472,136903225057464),(1474,15503794342),(1478,1085491220020101280),(1488,100616455241874),(1489,127005875232903),(1490,1121523315238314134),(1493,136903762043084),(1494,136904701501641),(1496,136904768413877),(1500,1121520016703463627),(1503,123159866687693),(1504,544757697290793402271590924428),(1506,932332544577454225),(1507,101167352152230),(1522,1842034374364004401),(1536,205064556347464),(1541,6774938895399978805198602399047727),(1542,1117024664487125199),(1546,188022394642454),(1547,136903627759817),(1550,126454307012635),(1551,130873009199294453656182826),(1552,14564319433),(1556,136904298856608),(1563,205060126621702),(1570,1013428677374443677),(1571,1639371844329545772),(1580,1013397337870123150),(1583,1013430876330262673),(1585,12987016787981905813536),(1586,8486430102296889712670),(1600,1612355194636263462),(1611,67707557569739948162424879),(1613,127008023109798),(1615,31131758528153741401669642),(1621,8855486620552029077654),(1623,93469629595694),(1629,824246153319137418),(1631,136905372786854),(1640,1035947225669755014),(1644,927828394320977935),(1646,13577312602188029632529),(1654,12323352882822146080782),(1656,8301958174457740894356),(1671,9150634525731381903510),(1678,614090803336724210853124243600),(1687,9187577558973266985127),(1688,1008923428546789520),(1696,1121526065158389941),(1701,199018853187631),(1707,188022327394326),(1709,508942496047685664),(1719,1121528814205788361),(1720,1121515066753458342),(1725,1080981022584717456),(1727,126449676312647),(1739,1044958273215070297),(1743,183623811194894),(1750,87421711687819),(1762,9039733359065101942926),(1768,1121530463808970936),(1769,824246703410618515),(1772,1121523862846406824),(1775,1085497267669303441),(1777,9150670557827942711495),(1786,13726043988679308247090),(1791,9003024538845316522144),(1794,136189122091238943172161781766),(1803,1121520016233332893),(1804,1121531013564604623),(1806,1085491220019667089),(1809,1085495068646301872),(1812,1121528813870252205),(1814,9187564043776405807287),(1821,61479228949250066016293922292340416522),(1822,103916198355110),(1827,1121520016837714065),(1830,7600923328665922953231),(1831,96768164479022),(1836,8486150848334338334799),(1840,136351656190009),(1843,166029477404686),(1847,117658348609675),(1851,8265136755452319170704),(1867,100949106403997718168084494),(1871,9187564043226247192749),(1872,203416228519991),(1874,27179311110),(1878,864776896872423488),(1879,188031052603479),(1882,190221350682650),(1896,79171347423311),(1898,136903694672053),(1933,824246703410520199),(1936,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394391 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc41284010091 0x15fc30c80571252 0x119c4ce82ed0016 0x15e15d846d0eb6) (w 0x13cc3ee80cd0911 0x26744c28769058e 0x13e4600406788ce 0x1da418687cb1bea)) (q (w 0x10042798b7f0092 0x186c033871718c6 0x186430a84910962 0x1d6c2b5873f0afe) (w 0x119c4ce82bb08da 0x14ac3a140678c5a 0x318c5f2867705a2 0x209c0a7830d08ae))) (q (q (w 0x1cfc03381450b9e 0x20ea033c62d0ad6 0x11b43ad878f0146 0x1f32051c467133a) (w 0x15c31680a300ce 0x5c01b80270f8e 0x5cc07a8024802f 0x5a012c17902ea)) (q (w 0x20ea00bc0370412 0x305c56740578afe 0x1854530861b0f96 0x1fb4155800500cf) (w 0x119c4ce8037103a 0x3942fe88408147 0x19c1768037000a 0x9c05187cf0afe)))) (q (q (q (w 0x119c4ce82c90d22 0x1da2013c2bb002e 0xe6c10e40678a16 0xed2051c1970e52) (w 0x1240e283d50802 0xc446408add097a 0x1a0c35b87831bea 0x11b43ad878f0d02)) (q (w 0x18642b586f70056 0xaec233899d0afe 0x1f4a024c3450686 0x31e2b586f704aa) (w 0x2c0638a610091 0xaec233899d05da 0x19c53087ca8017 0x186430a84910c36))) (q (q (w 0xaec233899d0afe 0x9c3e3800b0f9e 0x2e3e88037002e 0x9e01b82bb063d) (w 0x33c4b980c10009 0x9c16b80370576 0x126233899d0086 0x2346cf845b12d5)) (q (w 0x25cc012c02500ca 0x7744708037000a 0x2674021802705ae 0x302033c2bb08ce) (w 0xaec4c28067004a 0xdc2b980270092 0x26740ee88e105da 0xb5c021801708ce))))) (q (q (q (q (w 0x17ac6a5400b8016 0x207c15583091062 0x251a00bc2ed103a 0x171c0e0883106ee) (w 0x6fc75240258576 0xae0158779035a 0xd0c1a280251076 0x5c10780b90b8e)) (q (w 0x15ac37b80370576 0x1e3c16486dd0d9e 0x2c236875b08ce 0x1b3c01b801680cf) (w 0x1d6c233878f0592 0x1ed200bc00b08da 0x942b1812101d6 0x19c16b820f0172))) (q (q (w 0xb2436e86cf05da 0xaa2005c0170016 0x3c05840179466 0x4042aa8707025a) (w 0x274c0a2400f8072 0xd241c940398b02 0x1f427987cd0fa2 0x200fcb6d003e)) (q (w 0x1cfc00f87c1006e 0x2c02080390ad6 0x1f2c00787c080cf 0x1b744478067001f) (w 0x19e00585810592 0x2c635285c91d69 0x85c07a81fd0242 0x1cfc00f87cb1d42)))) (q (q (q (w 0xaec0ee87390ad6 0x178a00fc467133a 0x1cfc22b871709e6 0x1f442b587c90f9a) (w 0x2092011c01f0046 0x1c5c3e640c983a2 0x193427980c90fa2 0x8c3e588330c36)) (q (w 0x15ac39f8067003e 0x5141858467133a 0x2c02080390b02 0xdc035800e803f) (w 0x7c16486dd111e 0x46a007c00b0b02 0xe8c3e582891d5e 0x2eb406e89bd149e))) (q (q (w 0x1f2466e87a68047 0x192c10885990fa2 0x20cc10b861b01ea 0x3c011806b0f96) (w 0xc2c01c801f1502 0x1cac4ce82bb028a 0x15ac0ee84670ede 0x1040058581006e)) (q (w 0x1fe200fc135001f 0x3043e880110292 0x2c2c08037003e 0x2344e6400b801e) (w 0x77439c80b08023 0x119c4ce82d71d42 0x48407584de803f 0x8e15d82ed003e)))))) (q (q (q (q (q (w 0x2c011817d003d 0x3c16b80370576 0x15ac37b802a8017 0x2e410782c90d9e) (w 0xaec2e383450686 0x3e00580410fa2 0xd0c1a280fb1c09 0x171c01885630ef2)) (q (w 0x1b3c733820f0172 0xb2436e82bb0206 0x1fda00fc27505ae 0x4841bd812301d6) (w 0x83c05c85c70ac6 0x1b3c02082bb003e 0x2e007800b0592 0x3e0c9829101b1))) (q (q (w 0x169468e853d12a9 0xd5a00fc04302f2 0x27d4015c1b704d2 0x1440b140319172) (w 0xd14018883d0afe 0x10401085e5018e 0x1d6c3c782c90dba 0xaec233899d08da)) (q (w 0x8c02080390016 0x56a011c037007e 0x3a94352403185da 0x251c0df8245035a) (w 0x9ac16486dd0686 0xb0401189f504de 0xe63e980410622 0xfc020831102e1)))) (q (q (q (w 0x8e3e980230072 0x2b8c0f98bab1669 0xa0411182990bb6 0x14201cc5ad0b26) (w 0xac09f405189aa 0xb2436e8021128e 0xcc028402b8016 0x1e3c16486910afe)) (q (w 0x267415d846d0eb6 0x17943e7830f08ce 0xac00580230c5a 0xc2c6e8402b8082) (w 0x6d40db8627128e 0x16b4010825f0b26 0xb2436e802b00a3 0x20a015c0230016))) (q (q (w 0x2074155820f0382 0x119c236875b0f1e 0x1b74367802480cf 0xdc03387cf0592) (w 0xbb401580390056 0x142012c0230016 0x176c5d587cb01a2 0x13cc1f087fb1a82)) (q (w 0xe940da862715d6 0xbb401c859104ca 0x2c01185ad0042 0xe602780248057) (w 0xd5c29e83411bfd 0x5c40db803102c2 0xb2436e8021128e 0x9c15d80ed0c36))))) (q (q (q (q (w 0x3040218467133a 0xe416b8023006e 0x2e01281790016 0x19431e844d1b3d) (w 0x1246578031130a 0x6dc10281dd11c2 0x1a4419c80eb05f2 0x2c1bc86610242)) (q (w 0x119c4ce80270576 0xe401b80c10086 0x8c01282c90dba 0x841258e668043) (w 0xce409080eb05f2 0x2c1be83790cc2 0x1a444ce80270576 0xb2423386cf0dba))) (q (q (w 0x8c01b80c10086 0x2e01580250072 0x177a010c1930255 0xe3421340239436) (w 0x65420d4025890e 0x7f44de81370012 0x1fe401787f2804f 0xdc002800b0fd6)) (q (w 0x9e15380268057 0x1f32017c00b0f89 0xbc04e80318176 0x205473081648073) (w 0xedc60688091026 0xe601c80370016 0x14ac2a88c370595 0x26742f9849901f2)))) (q (q (q (w 0x80a024c67508ce 0x2d6c0d484731636 0xe8402e801d00a3 0x305c04f844f16c2) (w 0x1f6c02481c30f96 0x5fc07a800d00ca 0xaac0da86750a6a 0x18b401b87ed1036)) (q (w 0x1ce4017811700c2 0x142006c03903ba 0x761d08b6100ba 0x21542bf807b1135) (w 0x113c01683a5003a 0x18b401b8c17013e 0x3d4233878f0196 0x1940da81c30cea))) (q (q (w 0x3bc03081170a6a 0x3401c802f0262 0x1f2c47589ca8093 0x32c29a80650092) (w 0xe40ee8739005e 0x27c016801c8093 0x1840658037182e 0x3ad200ec35d022e)) (q (w 0x26740ee8739152e 0x1264236875b08ce 0x192c18580a880a3 0xfd44e5894d0692) (w 0x1264309861b00a2 0xb1c3ea801d0f96 0x1fd43f981b50afe 0x267400680490fee))))))) (q (q (q (q (q (q (w 0x184065803708ce 0x360178039022e 0x80a00ec74f0335 0x6ac58d847300b6) (w 0x5d401383a1005a 0xdc089809f182e 0x26f408b81b50196 0x365c0fd402780c2)) (q (w 0x32bc10a80f505fa 0x272c2e1804d03fa 0x32c01387cb0426 0xbc01c800d137a) (w 0x9e05f826c801b 0x1941a485350151 0x3b545e3830b0362 0x2cf401c8037002a))) (q (q (w 0x106a016c00d005e 0x2cf464d82cf1cde 0x285405982ac8073 0x393c20d81a504c6) (w 0xbc59e86690562 0x36006802d137a 0xb6045839d00f9 0x5e406c85c30499)) (q (w 0xdc15080498086 0x244457405b801a 0xdc00587c50086 0x44158826280bb) (w 0x1f1402d8b3d00ba 0x2c01b800d02f2 0x101c08c8026801b 0x2ee41e64011946e)))) (q (q (q (w 0x11242238011073a 0x3408b89b9036a 0x2bd2008c061013a 0x9e2858c171372) (w 0x184c0a3861b0415 0x2a40fa857f0616 0x119c29a899d0fea 0xdc01387cb0932)) (q (w 0x441a48065001a 0x3202dc02f007e 0x139c44d405d821a 0x7ec22684b500aa) (w 0xe9405e80411d6a 0xefc07a82691aae 0xfd42e1804d03fa 0x1743e589cb0426))) (q (q (w 0x274006800f006e 0x440ee87390e56 0x3e017805b137a 0x1062008ca211341) (w 0x1563fb87ed008e 0x15423b834900bd 0x1fe43fa856b0ede 0x5e4024831b000a)) (q (w 0x3e0068037001e 0x15600783b7005d 0x191c62281a30af5 0xd2404b843f05a6) (w 0xdc01c82950d86 0x15400c802f013a 0xab200cc00f001a 0x393c16281a503da))))) (q (q (q (q (w 0x644de8caf0836 0x3c006802f167a 0x172c2e98de2801b 0x11d431c844907ea) (w 0xcbc3188a98801f 0x174c1d3832b05be 0x388c301858704d2 0x91c4e183e3074a)) (q (w 0x1fb43fc81e70436 0x1e3c2b586f708ea 0x1d6c007809708ce 0xac3fa857f08da) (w 0xdc002800d005e 0x2bc10a8dd88033 0x2744e58011009a 0x1d40044011801a))) (q (q (w 0x8c22381b5080a 0x44043850708d6 0x1fca008c09d001a 0x1134179811f0912) (w 0x4403284f306fe 0x10b40068037031a 0xe6017801900c2 0x180c24b864709c9)) (q (w 0x176c069846b009b 0x27400880970072 0xdc0c6802f00c2 0xe62168019001a) (w 0x2cfc33885db0099 0x11d4013837f0022 0xdc0c68c210072 0x184006809d085a)))) (q (q (q (w 0x1efa00cc02f0032 0x99c3b840398dae 0x26f40898175116e 0x4dc10081aa809b) (w 0x5d402680090436 0x3401b8113116e 0x142026c09d137a 0x272c1fa80e31336)) (q (w 0x26f4026809d0f96 0x282a026c00d03ce 0xf8c48686030cae 0x196c203825710a2) (w 0x13423a8639017a 0x644de802f001a 0x18400884da809b 0x10b400c89bd009a))) (q (q (w 0xa8a008c02f001a 0x2cf420d8037000a 0x6e200cc011005e 0x64026c1f10c02) (w 0x343618c9b170a 0x32fc0178011167a 0xbc0088b3d001a 0x6623a805e8023)) (q (w 0x15646b80810fe5 0xac3f6802504b1 0x440bc800d0092 0x1f02015c037000a) (w 0x1b0c5c2804d01b2 0xdc002802b167a 0x1f140218179001a 0xa82015c00b0022)))))) (q (q (q (q (q (w 0xac01b80490636 0x2cf465f40118022 0x1f14006802b0022 0x135c590400d8016) (w 0x75a008c10f0112 0x44c45b81df01be 0x12dc22686228057 0x9d426c8add041e)) (q (w 0x20dc41c88351336 0x119c3c780371036 0x11340d04049801a 0xfd41d288f3088a) (w 0xaac10784b705d6 0xdc40f881d1042 0x119c3c7856b0ede 0xfc42a7404d801a))) (q (q (w 0xdc0ba896f032e 0xd1418a806c80b7 0x14dc2ce83410686 0x1dbc01b82751ab6) (w 0x12402687d10ad6 0xfc006802f0176 0x1f9c47a8c5880bb 0x17441f82750b3a)) (q (w 0xfc0068049009a 0x28fa026c02f0176 0x13402ec065011e 0xb24367803f006e) (w 0x1c443bc404d801a 0x2d1c623405f8a6e 0x15c16f816f030a 0xd14157805f1076)))) (q (q (q (w 0x1044107833d0dd2 0x1f2c02483bb0a76 0x77446a805b03b6 0x1e3c16486910d9e) (w 0x48404d800d08ce 0x104017810f0a9a 0x17a024c03f009a 0x20fc10786e9055e)) (q (w 0x153409080410092 0xb24367804d021e 0x126017803f001a 0x1fd402a804715c9) (w 0x1dbc3fb87f90fda 0xd1c29140478ad6 0x5d40b9812106be 0x14023804102f2))) (q (q (w 0xbc0248037001a 0x11c16486cf00ba 0x34002802f0092 0x3a41b84047806e) (w 0x1abc29781270316 0x235434f83470f2e 0x1262b586f703ba 0x13656286351459)) (q (w 0x11b43ad82ab001d 0x399c2b682e2801f 0x83c0078065011e 0x206c16484750d9e) (w 0x3401b881d1096 0x3e01f802f008e 0xac4e583f5096d 0x214202dc835041e))))) (q (q (q (q (w 0x282c5038d5701ea 0xe9401587cb19a2 0x16c23a86390892 0x38c0ee872b008e) (w 0x17e006803f005e 0x93a033c0db02a5 0x1ae10787bd04e6 0x17c032808f05b5)) (q (w 0x3c01f82c90d9e 0x14ec3e9400f801a 0x83c026405f889a 0xf3c3e5894900be) (w 0x3c023803f0136 0xbc006846d0eb6 0xd1403b84b880bf 0x83c37480690626))) (q (q (w 0x1edc03381e1096a 0x11d423c8c97077a 0x43c2a68121089a 0xfc04d83cf039a) (w 0x77446a800f008e 0x1a602f800d005e 0x2a4c03484071589 0xc023803f1292)) (q (w 0x11d40264069801e 0x17c034820f1072 0x344a4846d0eb6 0x3e0078047007e) (w 0x277400481090669 0x19413b404d82f2 0x1fe402a80191196 0x5e40238037000a)))) (q (q (q (w 0x1f1400682c90d9e 0x5ca002c00b001e 0x13200cc0950b86 0x1f14002801908a2) (w 0x11c00781790086 0x11f2002c00b006e 0x356c29b86cf0686 0x17ea007c2750592)) (q (w 0x1f2c367844d0782 0x10b40e882c90912 0x142dc8581001a 0x19445b87ca8033) (w 0x2f14085806b03a2 0xb243f386cf11ea 0xdc00c88210092 0x2e8c2c0800d085a))) (q (q (w 0x1f34017803f000a 0x10e107800e8033 0x2c01b881b106e 0x65c0928c5e808f) (w 0x83c25c83f11146 0x17040db800d006e 0x136002803f0e96 0x2b6202ac02f0032)) (q (w 0x1f2c28b83a103ee 0x46c2798c2101e6 0x1400c805508ea 0xdc0268208800b) (w 0x114400580050f8a 0xdc00281790412 0xd3c03c8158800b 0x14d420185d7057a)))))))) (q (q (q (q (q (q (q (w 0xd7c374804502fe 0xaac098850505be 0x20743f6820f1036 0x660068037103e) (w 0x1cc64f820f0971 0xaf409486e8809b 0x1340e54055801a 0x14dc2a582cd068a)) (q (w 0x2c01b82751ab6 0x13616486cf001a 0x58c0f5819b0679 0x20ec10780570262) (w 0x1d6c3678055009a 0xdc1f982c911de 0x6400680050c5a 0x26ec2018e3a809b))) (q (q (w 0x141416683450376 0x4fc25a84b907e6 0x1fd42bf8275041e 0xdc00c804d0fee) (w 0x6600680050c5a 0x342c0801b008d 0x1fda00dc02f0032 0x160400d87ed0086)) (q (w 0x3400580370032 0x15fc0f5819a8033 0x6e16486cf041e 0x1b3c1a183450396) (w 0x2c1648d5b0a6e 0x10413a80050c5a 0x1862026c7d1001a 0x12644dd8c9f057a)))) (q (q (q (w 0x12e42eb8403008a 0xb7c25b87cb07e6 0x143fa80270afe 0x1fb43fb82750032) (w 0x134006820f006e 0x642c0800e8033 0x1fdc01b87ed0016 0x3e026800d041e)) (q (w 0x3c0028189026a 0x190471e8662801f 0x176c12d86030c8e 0x14a4226837f01a6) (w 0xbc06584330912 0xdc0c684f3001a 0x662168005001e 0x4c40b1801b06bd))) (q (q (w 0x1d6c0208019106a 0x342f2862d07e6 0x66002800f006e 0x38a411f8e190cc5) (w 0x2b9c00dc1b50bba 0x6345d88c210ff6 0x64026c5ad085a 0xdc002802f001e)) (q (w 0x2b40d940198f82 0x2cfc51b8cd10512 0x10b40c68451004e 0x32c007801908ea) (w 0x3401b8005005e 0x140178037009a 0x35bc566400f801e 0xb7c25b85d307ea))))) (q (q (q (q (w 0x62409a800e8033 0x22007c005001e 0x12e2026cdad034e 0x204c107827502ba) (w 0x3400580371012 0x3b401587ca80ab 0x138c30d832f00ca 0x2f1c0db8d2f0ef2)) (q (w 0x3c29b8d5b0616 0x1b3c02a81170196 0x17e002800d0592 0xc2c0198385183d) (w 0x58c3a7840f008a 0x83c02b82df0a0a 0x1d6c020805f1076 0xb24233846d0f1e))) (q (q (w 0x1402a800d0c5a 0x194542843c8067 0x11629b86930616 0x7aa02ac113154d) (w 0xc640bd86130b8a 0x193437085990c36 0x74427988870c9e 0x29ac02a87cb0932)) (q (w 0x356c38e830b059a 0x10b400582750a6e 0x1604007862d001a 0xb24367856b0ede) (w 0x1f440028467133a 0x11c0208033005e 0x11e0198581001a 0x4dc3e58ead09b9)))) (q (q (q (w 0xdc21e802d0242 0x172016c00f000a 0x3401b802d03c6 0x114164402d801e) (w 0x206a022c2750212 0xcc01b8045005a 0x11c3e8802f001a 0x9cc349402d801e)) (q (w 0x21a4173819e808b 0x35406f80d30356 0x8cc170808f0476 0x141c01581d703be) (w 0x32c00680370226 0x3c002842d09b6 0x11345df837e8057 0x136c279802b0912))) (q (q (w 0xb4002802f085a 0x2ec43fd801a8057 0x308401585ad15ce 0xbc016842d09b6) (w 0x23c033401b800a 0x32c007805b00ca 0xdc40d8005005e 0xf92015c00d0036)) (q (w 0x12e2023c269192e 0xac0238cbf036e 0xb400d881b041e 0x6e002800d006e) (w 0x207410780270031 0x11d4002800d006e 0x5ac13486928033 0x33444458b3f00ca)))))) (q (q (q (q (q (w 0x136c22880270a1e 0x32c23a800d0592 0xbc007842d0032 0x6600d8033000a) (w 0x65c13e80431135 0x2c01b812f13fa 0x3400780410b02 0x9e002801b0032)) (q (w 0x2b9c0cf88491c39 0x3400580370f8a 0xf9474f85ad001e 0x1400c801b08ea) (w 0x5e44fe400d804e 0xdc002800d0412 0x10400087c0800b 0x892006c005006e))) (q (q (w 0x45402c84eb1606 0x40e6400f967a 0x60178005006e 0x13cc1d2879b0f91) (w 0x19427584f10fa2 0x44c59e82cf0a8e 0x1f2200cc0050586 0x640b3801b800a)) (q (w 0x663e8800d005e 0x1c341aa8b730f65 0xd1c13f8be50126 0xb0409f83d1056a) (w 0xc2c1d283cb0a1a 0x192432784ef0c36 0x129447084f30966 0x285c24881dd0912)))) (q (q (q (w 0x23454a8113000a 0x6dc44e80e1116e 0x10450b8cab0a8e 0x454002801900c2) (w 0x9e017800d0226 0x1b0c02c864709d5 0x44c0138b3d0432 0x6600c802f001a)) (q (w 0x1f2c14785090f9d 0x6400d8457000a 0x2272006c02f001a 0x4540898ba1167a) (w 0x343e84019800a 0xd14495400d8f9a 0x1cdc14181ef059a 0x6c22b85371ab6))) (q (q (w 0x3402082750016 0x10a006c7cd0fa2 0x9242c540278016 0x29c3b78877071e) (w 0x15ac237859b08b6 0x207441087b115c2 0x1f2c0028037102e 0xb6086800c8057)) (q (w 0x207401585690421 0x1cac0028037102e 0x39a015c7cb03ba 0x8b423184030766) (w 0xe3c0288add0026 0x15fc6408ab3096a 0x2c3d9827f04f6 0x27b44c9846d000a))))) (q (q (q (q (w 0x21dc2cd82c90e02 0x11bc43b823d08de 0x1944b787e68027 0x1ef413f80a7030e) (w 0x84400280131056 0x35fc3e440138f9e 0x10e07a80339aae 0xb43e5802b0026)) (q (w 0x1400681dd0e56 0x12d2009c7d1007e 0x9fc0c0857f003a 0x7623788770f66) (w 0x45c18581b7178d 0xdc0548c65091e 0x25fc077402b800a 0x11e0068b07086a))) (q (q (w 0x11c583843510c5 0x1f2c006802f0082 0x1401681dd0e72 0xa5c00e40518026) (w 0x77439c862d000a 0xdc02886550056 0x4c01687cb005e 0x11c18b401d800a)) (q (w 0x743fa881d0262 0xdc01782c9111e 0x763e88013000a 0xf405a811706b1) (w 0x65c08781090012 0x341088293011a 0xae0098061003a 0x151c1d281b7091d)))) (q (q (q (w 0x142c08983ff09de 0x205c09e87b0805b 0x168a01ec005006e 0x27240c14047821e) (w 0xa1429040518326 0x15600280370f66 0x49c357887f0469 0x192a02bc7a9068e)) (q (w 0x1942cc830b1b8a 0x9fc0538cdd027e 0x15ac3b786f700ae 0x14402a856900aa) (w 0xb43e5803d008e 0x774395802f0056 0x1f3c00e800d0026 0x43c4b740138fa2))) (q (q (w 0x272414881e90012 0x43c15c401d8326 0x1fb2015c2910012 0xb60028037093a) (w 0x1401b83f10605 0xa146ad403d8026 0x2c1c21a816903f2 0xb40068037007a)) (q (w 0xfc00281dd124a 0x160c593403d8026 0x1eac3648057853e 0xd1c3ea8b0719b2) (w 0x1fbc3fb82751ab6 0x2494016803d0fea 0x7744c989030e36 0x3401b803f08de))))))) (q (q (q (q (q (q (w 0x12fa016c013000a 0xf63d88e4d00ae 0x36b43e8897f1ab5 0x65c78d823b0012) (w 0x4c017802d0082 0xa45d04057801a 0x44c130820d113a 0x7540e54029800a)) (q (w 0x2c29e863d023a 0xfc44c98537059a 0x142378903006e 0x64c0098d5b068a) (w 0x15202cc00d005a 0x302c02c87a90186 0x1c6c1a380290f96 0x4c002846f1ab6))) (q (q (w 0x54a02cc02d005e 0xfc402c805b8266 0x1401b804100ae 0x160c25f40598026) (w 0x205c01e881c80bb 0xf60028037103e 0x10945ad82e90c95 0xe8c35c859919e2)) (q (w 0x11346bd8b810506 0x215202fc1931c2e 0x1c4593825100ba 0xd1c02f87a900aa) (w 0xdc1f8802d001a 0x9f41a082870616 0x11bc481871b007a 0x14009805900ae)))) (q (q (q (w 0xdc02b83f100b6 0xedc009c013000a 0x21414d402d805e 0x35c40ce8bc7001e) (w 0x4c59e8005002a 0x4fc1858bc6801f 0x57c1188269082a 0x73459e8005006e)) (q (w 0xbc0078013005e 0x13340284015805a 0x1d843614051967a 0x264c02880550f52) (w 0x1bdc270834708de 0xb400781cd0ad6 0x4c0178015001a 0x28c154400d8fa2))) (q (q (w 0xdc00282d91466 0x1ec47268106801f 0x4c2c08026802b 0x363e8800d0082) (w 0x32009c07f0071 0xc2013c0370542 0xdc4e6402d9e36 0x5e40168031801a)) (q (w 0x3401f800b0f8a 0x1ca427981fa805b 0x84407a803985ae 0x156016803f001a) (w 0x5e401c80f502d9 0x34164800b0f8a 0xfc016804104ea 0x1694020403980aa))))) (q (q (q (q (w 0x2c3e28055803a 0xe4016800d007e 0x1f242cd84be805b 0x1c6c60587cf0f4e) (w 0x3400282d708de 0x32016c02d0072 0x2341584039809e 0x1b8a02bc293167a)) (q (w 0x3c3df8059841e 0x15c0bc8f1b009a 0x343e2802d0072 0xc4007c03f0016) (w 0xdc00a88168063 0x1c6c00f8015800a 0x1423789931206 0xb4018805507e2))) (q (q (w 0x3400587c5007e 0x3e3e88037001e 0x5e401b8991004d 0x20ba00fc00d001e) (w 0x7e00f800d006e 0x5e43948e471851 0x34007801f009e 0x43c5928174804f)) (q (w 0x10940a581390012 0x27245c0848d0d72 0x1f12016ce171af6 0xc6027800b003a) (w 0xd0467880630239 0xdc1f8803d06a6 0xb418e80f10616 0x35ec00587c51392)))) (q (q (q (w 0x7c02781791c2e 0x11bc38d8903004e 0x3c006856b0dee 0x3400f8031000a) (w 0xd0403188728063 0xe0400a85d3051a 0x11bc3b789030e36 0x1f4402883f10ad6)) (q (w 0xc2c70b844d006e 0x7c0278027005a 0x5e400587c5001e 0x3e0188005001a) (w 0x3c00ac5a50f8d 0x360068037004e 0x8041c680531bbd 0x47c032806f0f4e))) (q (q (w 0xb2444780050036 0x282007c001001a 0x1fc009854b160e 0x1043e48a41124a) (w 0x401f8005006e 0x1f12000c7c1001e 0x342d6800b0d86 0x4e2d68e2c801f)) (q (w 0x5e4572812b0541 0x3401b803f0002 0x26410d8cae8003 0x1f32001c003032a) (w 0x340f3800301c6 0x241200fc001005e 0x204423789ed041e 0x9e002800b1016)))))) (q (q (q (q (q (w 0xb63d982410fb9 0xd1c357887f0671 0x83c01685570f52 0x1a44367856b0dee) (w 0x1aa018c0050592 0x1401b88211e42 0x9c00880e28073 0x20944cd84ec8023)) (q (w 0xf6002846f13da 0x14ec3e484831cb1 0xf4008803909f6 0xa43e582c90d9e) (w 0x4002801f004e 0x86415f832c8023 0x2ac4147801f8226 0x40028037005e))) (q (q (w 0x2e82013c00d0022 0x1b3c08988b70bee 0x1f2c768853a807b 0x3ad40628104807f) (w 0xf7c1d7842f0d36 0x14ec1dd88a703f6 0x1ce439587cb1242 0x15ac39f854903ba)) (q (w 0x2054002880b101e 0x116467640518016 0x14411b87af00e2 0x11bc024871b0fb2) (w 0xdc404880f1016 0x40aa80050016 0xff42b74051804e 0xdc40b8ead0fb6)))) (q (q (q (w 0x1243df4053800a 0x134013805300ab 0x402880111746 0x206c02c87e080af) (w 0x9c01b804d00ae 0x400880511746 0x4e40898b0c809b 0x1c6c00487cb09e6)) (q (w 0x11bc12183c90952 0x20843d8805308b2 0x9c0028037102e 0x400880511746) (w 0xfc3e44053809a 0x2409c8039007a 0x2e8c01380050486 0x134000801100a2))) (q (q (w 0x14c02a82c90d9e 0x1edc03880668023 0x134008881b104a 0x460028037004e) (w 0x15ec2f28005045d 0x40068197090e 0x374c01540278022 0x4400e80008057)) (q (w 0x125c6878608803b 0x38465d822914b6 0x1c45484a10a8e 0x140898019142e) (w 0x1efa01cc00d0002 0xc01c87cb11ce 0x77439c801b03ce 0x44017801d001a))))) (q (q (q (q (w 0x16c400f40038002 0xdc00186c303fe 0xe000802f001a 0x145460a80650095) (w 0x18f4055844d09e6 0x1cac00281930f92 0xbc01487cb03ba 0x7600180010022)) (q (w 0xb410785570f4d 0x9c002801d0082 0x7616486cf0006 0x2ac5c684c5162d) (w 0x90c004853d003f 0xc00680050326 0x44017801d1746 0x83c2db40118002))) (q (q (w 0x1401b88171466 0x155c37187a8803b 0xb410782c90d9e 0x27b439c8011003a) (w 0xb2423781dd0d22 0xe0018027000a 0x4005802b0f89 0x169200ec1790023)) (q (w 0x74020804f004a 0x760018179001a 0x25ba013c04f0005 0x1cac01980f503ca) (w 0x90c16b80371482 0x1f140138001000a 0xae00e800b0006 0x5e401b8063003d)))) (q (q (q (w 0x2e8c004800d0002 0x400282430056 0x2c00187c5004e 0x2dc70e401d803a) (w 0x401b8015001a 0xe013801d0006 0x5e401b8f1b0029 0x2e000800b0f8a)) (q (w 0x1f243d38e970f9d 0x13bc32388bc803b 0x8c46088bf0916 0x151c0da8cbb092e) (w 0x1d409b88a90942 0x44c00c82a7142e 0x11c030800f000a 0xc0068021005e))) (q (q (w 0x7e0008011031e 0x4dc0bb80650039 0x144e38009054a 0xbc0238011031e) (w 0x3c237871b0f96 0xc000800d0042 0x10c1534011803e 0x1f2c0ee872b0022)) (q (w 0x40078005003e 0x39dc5e040118006 0x6d4714823f1a62 0x74c0bb836b0076) (w 0x2e8409c85ad174a 0x8dc089800903ae 0x7e0028243001a 0x6c3d380710039))))))))) (q (q (q (q (q (w 0x11bc38d80091b5a 0x20d200ec7cb000a 0x1cac00e882513ee 0x90c0eb81dd01ea) (w 0x7600f87cb000a 0x740048dad0281 0x340108037003e 0x1401782430006)) (q (w 0x112004c0110002 0x10400d87a700e2 0x2408784d70592 0x840278011005e) (w 0x260018001001a 0x6450b80e104b9 0x11c00280370226 0x1f2c2ac80d68023))) (q (q (w 0x2401785590022 0x266c2c6401d8002 0x9a4185821f036e 0x11bc25a82c110ee) (w 0x20d43e58347075a 0x4440d88250fc2 0xbc0028037009e 0x4600e80010012)) (q (w 0x260c0da8a5b0045 0x3400c850b00ea 0xc000802f00c2 0x1401b80168033) (w 0x11bc4f68162802f 0x3b4306814c803b 0x6dc15784f30b1a 0xc2c183830512ae)))) (q (q (q (w 0x18b42f283ad003a 0x11bc43b81dd0e56 0x7460e885c803b 0x24017800d002e) (w 0x6c0ee87390f96 0x6e00880190006 0x1b6417e816b0535 0x30542798ed512ae)) (q (w 0x774395801b01ea 0xc0068001005e 0x6600880190f96 0x640bc80250029) (w 0x2400680370022 0x1f72007c003001e 0x4600288250092 0x193411082dd0455))) (q (q (w 0x1f8a00ac00d147a 0x15ac37b86af02c6 0x24a00cc46f13da 0x7ea00dc7e3075a) (w 0x5418384f301ea 0x661858018803b 0x7e316800d0bca 0x3d41a389710609)) (q (w 0x13cc0db81fb0036 0xb243488015003a 0xa43e58011003e 0xc00780090082) (w 0xc2008c001005e 0x7ec47f80f51c3a 0x1f2c00884f30a22 0xbc0008029002e))))) (q (q (q (w 0xc004800f001a 0x4400c80148023 0x5c316800d0bca 0x3c01780010052) (w 0x10a008c0030012 0x2c0ee81d70e56 0x440bc82d70476 0x240008005005e)) (q (w 0x1c052400b801e 0xdc0d5825302ea 0x140ab8113000a 0x2c017800d1746) (w 0x40018009001e 0x1401b80348003 0x4c0004005801a 0x2c017800d000a))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h55 h59 h61 h76 h95 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3924 u12 12) u76 76) u93 93)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4025,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1011 82),(R u53 Z1868 53),Z2904⟩,⟨Z323,Z1205,Z2054,Z3323⟩,⟨Z531,(R Z1388 u95 95),Z2240,Z3619⟩,⟨Z785,Z1628,Z2594,Z3845⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2981⟩,⟨Z347,Z1228,Z2094,Z3458⟩,⟨Z618,Z1427,(R (R u45 Z2297 45) u61 61),Z3691⟩,⟨Z823,(R u98 Z1739 98),Z2655,Z3884⟩⟩,⟨⟨(R u65 Z227 65),Z1126,Z1997,Z3111⟩,⟨Z406,(R (R (R Z1286 u81 81) u93 93) u121 121),(R u98 Z2154 98),Z3506⟩,⟨(R (R Z670 u93 93) u109 109),Z1500,(R u126 Z2375 126),Z3760⟩,⟨Z935,Z1789,(R Z2699 u114 114),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1178 u119 119),Z2029,(R u126 Z3223 126)⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2200,Z3587⟩,⟨Z748,(R u63 (R u29 Z1557 29) 63),Z2453,Z3808⟩,⟨(R Z966 u81 81),(R u98 Z1827 98),(R u126 Z2799 126),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4035,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u53 Z1027 53),Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨Z331,Z1213,Z2058,Z3328⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),Z2254,Z3635⟩,⟨Z792,Z1643,(R (R Z2616 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R u98 Z1950 98),(R u126 Z3010 126)⟩,⟨Z382,Z1232,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3464⟩,⟨(R u29 Z630 29),(R Z1441 u76 76),Z2329,Z3721⟩,⟨(R Z828 u76 76),Z1752,(R Z2671 u50 50),Z3896⟩⟩,⟨⟨(R u65 Z237 65),Z1135,(R (R Z2009 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),(R u98 Z2161 98),Z3539⟩,⟨Z718,(R u29 Z1506 29),(R u63 Z2390 63),Z3764⟩,⟨(R Z940 u17 17),(R Z1794 u97 97),(R u53 Z2719 53),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z303,Z1182,Z2039,(R u63 Z3246 63)⟩,⟨(R (R Z483 u2 2) u12 12),(R u82 Z1334 82),(R Z2218 u111 111),Z3594⟩,⟨Z752,(R u63 (R u29 Z1566 29) 63),Z2459,Z3816⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z2871,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u53 Z1039 53),(R u34 Z1916 34),(R u57 Z2932 57)⟩,⟨Z336,Z1217,Z2064,Z3339⟩,⟨Z556,Z1401,Z2266,Z3644⟩,⟨Z806,(R Z1653 u95 95),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3863⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z1962,Z3086⟩,⟨Z389,(R u29 Z1236 29),(R u34 Z2125 34),Z3489⟩,⟨(R u45 (R u29 Z634 29) 45),(R u29 Z1453 29),(R u45 Z2336 45),Z3733⟩,⟨(R u82 Z907 82),Z1765,Z2680,Z3903⟩⟩,⟨⟨Z261,(R Z1154 u55 55),Z2015,(R u126 (R u125 Z3208 125) 126)⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),Z2174,Z3546⟩,⟨Z722,Z1538,(R u63 (R u45 Z2398 45) 63),Z3789⟩,⟨Z951,Z1799,(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨Z310,Z1188,Z2043,(R u63 Z3271 63)⟩,⟨(R (R Z509 u66 66) u76 76),Z1344,(R (R Z2222 u111 111) u123 123),Z3601⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1572 63),Z2476,Z3828⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),Z2879,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1071 u81 81) u93 93) u117 117),(R u98 Z1932 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z343,Z1224,(R u57 (R u45 Z2076 45) 57),Z3417⟩,⟨(R Z560 u76 76),(R Z1418 u12 12),(R Z2275 u76 76),Z3683⟩,⟨Z813,(R (R Z1657 u95 95) u128 128),Z2647,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4139,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),(R Z1983 u55 55),(R Z3092 u59 59)⟩,⟨Z402,(R u29 Z1247 29),(R u98 Z2145 98),Z3496⟩,⟨Z646,(R (R u29 Z1469 29) u61 61),(R u126 Z2369 126),Z3739⟩,⟨Z922,Z1777,Z2691,Z3912⟩⟩,⟨⟨Z288,Z1161,Z2020,(R u126 (R u125 Z3212 125) 126)⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R Z2193 u59 59),Z3577⟩,⟨Z726,(R u126 Z1542 126),Z2435,Z3800⟩,⟨Z962,(R u34 Z1810 34),(R (R Z2779 u50 50) u62 62),Z3944⟩⟩,⟨⟨Z317,Z1197,Z2047,Z3317⟩,⟨Z525,(R Z1367 u59 59),Z2228,Z3615⟩,⟨Z777,Z1618,(R (R Z2485 u111 111) u128 128),Z3835⟩,⟨(R u82 Z1007 82),(R u53 Z1855 53),(R Z2884 u55 55),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u53 (R u45 Z1872 45) 53),(R (R Z2906 u119 119) u128 128)⟩,⟨Z328,Z1210,Z2055,Z3324⟩,⟨Z532,(R (R Z1389 u95 95) u123 123),(R Z2247 u12 12),Z3620⟩,⟨Z786,Z1629,Z2604,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R (R Z2991 u50 50) u62 62)⟩,⟨Z348,Z1229,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3460⟩,⟨(R u29 Z621 29),Z1429,(R (R u45 Z2299 45) u61 61),Z3716⟩,⟨(R Z824 u76 76),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3885⟩⟩,⟨⟨(R u65 Z231 65),Z1129,(R (R Z2005 u111 111) u119 119),Z3112⟩,⟨(R u1 Z415 1),(R (R (R Z1287 u81 81) u93 93) u121 121),(R u98 Z2157 98),Z3528⟩,⟨Z671,(R u29 Z1501 29),(R Z2377 u109 109),Z3761⟩,⟨Z936,Z1790,(R u53 Z2706 53),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),Z2030,(R (R u126 Z3229 126) u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2205,Z3589⟩,⟨Z749,(R u63 Z1560 63),Z2456,Z3809⟩,⟨(R Z967 u81 81),(R u98 Z1828 98),(R (R Z2802 u114 114) u117 117),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u53 (R u29 Z1032 29) 53),(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨Z333,Z1214,Z2059,Z3333⟩,⟨Z551,Z1394,Z2255,Z3639⟩,⟨Z793,Z1644,(R (R Z2619 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4112,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z1089 18),Z1955,(R (R Z3015 u114 114) u121 121)⟩,⟨Z384,Z1233,Z2117,Z3465⟩,⟨(R u45 Z631 45),(R Z1444 u76 76),(R u45 Z2330 45),Z3722⟩,⟨(R Z829 u76 76),Z1754,(R Z2673 u50 50),Z3897⟩⟩,⟨⟨(R u65 Z238 65),Z1141,(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R u98 Z2163 98),Z3540⟩,⟨Z719,(R u29 Z1508 29),(R u63 Z2392 63),Z3784⟩,⟨(R Z941 u17 17),(R Z1795 u97 97),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨Z305,Z1184,Z2040,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z504,Z1337,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z755,(R u63 (R u29 Z1568 29) 63),Z2460,Z3817⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z2872,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u53 (R u29 Z1043 29) 53),(R u34 Z1917 34),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨Z340,Z1218,(R u57 Z2067 57),Z3341⟩,⟨Z557,Z1407,Z2270,Z3651⟩,⟨Z807,(R (R Z1654 u95 95) u128 128),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z1971,Z3087⟩,⟨Z399,(R u29 Z1241 29),(R u34 Z2128 34),Z3491⟩,⟨(R u45 (R u29 Z637 29) 45),(R u29 Z1455 29),(R u45 Z2338 45),Z3735⟩,⟨(R u82 Z910 82),Z1766,Z2681,Z3906⟩⟩,⟨⟨Z275,(R Z1155 u55 55),Z2016,(R u126 (R u125 Z3209 125) 126)⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),Z2179,Z3564⟩,⟨Z723,(R u126 Z1539 126),(R u63 Z2399 63),Z3791⟩,⟨Z952,(R u34 Z1800 34),Z2753,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨Z314,Z1190,Z2044,(R u63 Z3272 63)⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1363 u59 59),Z2223,Z3603⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1573 63),Z2479,Z3829⟩,⟨(R u82 Z998 82),Z1850,(R Z2880 u55 55),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1074 u81 81) u93 93) u117 117),(R u98 Z1936 98),Z2965⟩,⟨Z344,Z1225,(R u45 Z2077 45),Z3422⟩,⟨(R Z561 u76 76),Z1421,(R u45 Z2281 45),Z3684⟩,⟨Z817,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4154,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1114 82),(R Z1984 u55 55),(R Z3093 u59 59)⟩,⟨Z403,(R u57 (R u29 Z1248 29) 57),(R u98 Z2148 98),Z3498⟩,⟨(R (R Z667 u93 93) u109 109),(R (R u29 Z1470 29) u61 61),Z2370,Z3741⟩,⟨Z924,Z1778,Z2692,Z3914⟩⟩,⟨⟨Z289,Z1167,Z2021,(R u126 (R u125 Z3213 125) 126)⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),(R Z2195 u59 59),Z3578⟩,⟨Z729,(R u126 Z1545 126),Z2446,Z3803⟩,⟨Z963,(R u34 Z1811 34),(R u126 Z2793 126),Z3946⟩⟩,⟨⟨Z318,Z1199,Z2051,Z3318⟩,⟨Z528,Z1370,Z2229,Z3616⟩,⟨Z779,Z1620,(R (R Z2486 u111 111) u128 128),Z3837⟩,⟨(R u82 Z1008 82),(R u53 (R u45 Z1860 45) 53),Z2897,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1882,(R (R Z2907 u119 119) u128 128)⟩,⟨Z329,Z1211,Z2056,Z3325⟩,⟨(R Z533 u12 12),(R (R Z1390 u95 95) u123 123),Z2250,Z3632⟩,⟨Z787,Z1630,Z2610,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R u126 Z3003 126)⟩,⟨Z349,Z1230,(R (R Z2112 u97 97) u109 109),Z3462⟩,⟨(R u45 Z622 45),Z1433,(R (R u45 Z2300 45) u61 61),Z3718⟩,⟨(R Z825 u76 76),Z1746,Z2664,Z3886⟩⟩,⟨⟨(R u65 Z232 65),Z1130,(R Z2006 u111 111),Z3113⟩,⟨(R u1 Z417 1),Z1288,(R u98 Z2158 98),Z3536⟩,⟨Z694,(R u29 Z1502 29),(R u63 (R u45 Z2385 45) 63),Z3762⟩,⟨Z937,Z1791,(R u53 Z2707 53),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),Z2031,(R u63 Z3235 63)⟩,⟨Z455,(R u82 Z1331 82),Z2211,Z3591⟩,⟨Z750,(R u63 Z1562 63),Z2457,Z3810⟩,⟨Z970,(R u98 Z1829 98),Z2859,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1037 29),(R u34 Z1910 34),(R u57 Z2920 57)⟩,⟨Z334,Z1215,Z2060,Z3335⟩,⟨Z554,Z1395,Z2257,Z3641⟩,⟨Z797,Z1646,(R (R Z2620 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4115,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1094 18),Z1958,Z3071⟩,⟨Z387,Z1234,(R u34 Z2119 34),Z3467⟩,⟨(R u29 Z632 29),(R Z1446 u76 76),(R u45 Z2331 45),Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1763,Z2678,Z3900⟩⟩,⟨⟨(R u65 Z239 65),(R Z1151 u55 55),Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),Z2166,Z3542⟩,⟨Z720,Z1514,(R u63 (R u45 Z2394 45) 63),Z3786⟩,⟨Z948,(R Z1796 u97 97),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z308,Z1185,Z2041,(R u63 Z3269 63)⟩,⟨(R (R Z506 u66 66) u76 76),Z1341,(R Z2220 u123 123),Z3596⟩,⟨(R Z771 u95 95),(R u63 (R u29 Z1569 29) 63),Z2472,Z3823⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),Z2877,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,(R u34 Z1918 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z341,Z1222,(R u57 (R u45 Z2070 45) 57),Z3382⟩,⟨Z558,Z1412,(R Z2271 u76 76),Z3680⟩,⟨Z811,(R (R Z1655 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4135,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),(R Z1979 u55 55),Z3089⟩,⟨Z400,(R u57 (R u29 Z1242 29) 57),(R u34 Z2132 34),Z3493⟩,⟨(R u45 (R u29 Z638 29) 45),(R u29 Z1464 29),(R u126 Z2367 126),Z3737⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1768 u33 33),Z2682,Z3907⟩⟩,⟨⟨Z276,Z1156,Z2018,(R u126 (R u125 Z3210 125) 126)⟩,⟨(R u65 Z440 65),Z1311,Z2185,Z3574⟩,⟨Z724,Z1540,(R u63 Z2401 63),Z3792⟩,⟨Z960,(R u34 Z1801 34),(R u53 Z2756 53),Z3940⟩⟩,⟨⟨Z315,Z1191,Z2045,(R u63 Z3273 63)⟩,⟨Z512,(R Z1364 u59 59),Z2224,Z3613⟩,⟨(R (R Z775 u95 95) u111 111),Z1606,(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨(R u82 Z999 82),Z1852,(R Z2881 u55 55),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1075 u81 81) u93 93) u117 117),(R u98 Z1937 98),(R u57 Z2968 57)⟩,⟨Z345,Z1226,(R u57 Z2080 57),Z3427⟩,⟨(R Z562 u76 76),Z1424,(R u45 Z2283 45),Z3686⟩,⟨Z818,(R u98 Z1735 98),Z2653,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),Z1985,(R Z3094 u59 59)⟩,⟨Z404,(R u57 (R u29 Z1254 29) 57),(R u98 Z2151 98),Z3500⟩,⟨(R (R Z668 u93 93) u109 109),(R (R u29 Z1471 29) u61 61),(R u126 Z2371 126),Z3756⟩,⟨Z926,Z1779,(R Z2696 u114 114),Z3916⟩⟩,⟨⟨Z293,(R Z1176 u95 95),Z2025,(R u126 Z3220 126)⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),(R Z2196 u59 59),Z3579⟩,⟨Z735,(R u126 Z1546 126),Z2448,Z3805⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),(R u126 Z2794 126),Z3949⟩⟩,⟨⟨Z319,Z1200,Z2052,Z3319⟩,⟨Z529,Z1375,Z2231,Z3617⟩,⟨Z780,Z1623,(R Z2487 u128 128),Z3840⟩,⟨(R u82 Z1009 82),(R u53 (R u45 Z1866 45) 53),Z2898,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1025 29),(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z2909 u119 119) u128 128)⟩,⟨Z330,Z1212,Z2057,Z3327⟩,⟨(R Z536 u12 12),(R (R Z1392 u95 95) u123 123),Z2252,Z3633⟩,⟨Z791,Z1631,(R (R Z2615 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u126 Z3004 126)⟩,⟨Z353,Z1231,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3463⟩,⟨(R u45 (R u29 Z628 29) 45),Z1438,(R (R u45 Z2302 45) u61 61),Z3719⟩,⟨(R Z826 u76 76),Z1751,Z2665,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z233 65),Z1132,(R (R Z2008 u111 111) u119 119),Z3117⟩,⟨(R u1 Z420 1),(R u18 Z1290 18),(R u98 Z2160 98),Z3538⟩,⟨Z695,(R u29 Z1503 29),(R u63 Z2388 63),Z3763⟩,⟨(R Z938 u17 17),Z1792,(R u53 Z2710 53),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z302,(R (R Z1181 u95 95) u119 119),Z2034,(R u63 Z3236 63)⟩,⟨Z469,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨Z751,(R u63 Z1563 63),Z2458,Z3813⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2870,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u53 (R u29 Z1038 29) 53),(R u34 Z1911 34),(R u57 Z2922 57)⟩,⟨Z335,Z1216,Z2063,Z3337⟩,⟨Z555,Z1399,Z2261,Z3642⟩,⟨Z805,Z1649,Z2630,Z3861⟩⟩,⟨⟨⟨Z194,Z4118,Z194,Z194⟩,Z1100,Z1959,Z3085⟩,⟨Z388,Z1235,(R u34 Z2122 34),Z3488⟩,⟨(R u45 Z633 45),(R u29 Z1452 29),(R u45 Z2333 45),Z3726⟩,⟨(R u82 Z906 82),Z1764,Z2679,Z3901⟩⟩,⟨⟨Z249,(R Z1153 u55 55),Z2013,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z426 1),(R u18 Z1302 18),Z2170,Z3543⟩,⟨Z721,(R Z1526 u62 62),(R u63 (R u45 Z2396 45) 63),Z3787⟩,⟨Z950,(R Z1798 u97 97),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨Z309,Z1187,Z2042,(R u63 Z3270 63)⟩,⟨(R (R Z507 u66 66) u76 76),Z1343,(R (R Z2221 u111 111) u123 123),Z3598⟩,⟨(R Z772 u111 111),(R u63 Z1571 63),Z2474,Z3826⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),Z2878,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1070 u81 81) u93 93),(R u34 Z1922 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z342,Z1223,(R u57 Z2074 57),Z3385⟩,⟨(R Z559 u76 76),(R Z1415 u12 12),(R Z2273 u76 76),Z3682⟩,⟨Z812,(R (R Z1656 u95 95) u128 128),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4137,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R Z1982 u55 55),Z3091⟩,⟨Z401,(R u57 Z1245 57),(R u34 Z2134 34),Z3495⟩,⟨Z645,(R u29 Z1468 29),Z2368,Z3738⟩,⟨Z917,(R Z1769 u33 33),Z2690,Z3909⟩⟩,⟨⟨Z287,Z1158,Z2019,(R u126 (R u125 Z3211 125) 126)⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R Z2191 u59 59),Z3575⟩,⟨Z725,(R u126 Z1541 126),(R u63 Z2402 63),Z3799⟩,⟨Z961,(R u34 Z1802 34),(R u53 Z2757 53),Z3943⟩⟩,⟨⟨Z316,Z1192,Z2046,(R u63 Z3274 63)⟩,⟨Z524,(R Z1366 u59 59),Z2226,Z3614⟩,⟨(R (R Z776 u95 95) u111 111),Z1617,(R (R Z2484 u111 111) u128 128),Z3831⟩,⟨(R u82 Z1000 82),(R u45 Z1854 45),(R Z2883 u55 55),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u98 Z1938 98),(R u57 Z2969 57)⟩,⟨Z346,Z1227,(R u57 (R u45 Z2083 45) 57),Z3456⟩,⟨(R Z563 u76 76),Z1425,(R u45 Z2294 45),Z3688⟩,⟨Z819,(R u98 Z1736 98),Z2654,Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),Z1991,(R Z3096 u59 59)⟩,⟨Z405,Z1264,(R u98 Z2152 98),Z3505⟩,⟨(R (R Z669 u93 93) u109 109),(R (R u29 Z1473 29) u61 61),(R u126 Z2374 126),Z3758⟩,⟨Z934,Z1780,(R Z2697 u114 114),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1177 u95 95) u119 119),Z2028,(R u126 Z3221 126)⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2198,Z3582⟩,⟨Z747,(R Z1547 u93 93),Z2449,Z3806⟩,⟨(R Z965 u81 81),(R u98 Z1826 98),Z2795,Z3950⟩⟩,⟨⟨Z320,Z1202,Z2053,Z3321⟩,⟨Z530,Z1381,Z2235,Z3618⟩,⟨Z781,Z1627,(R u57 (R u53 Z2499 53) 57),Z3842⟩,⟨(R u82 Z1010 82),(R u45 Z1867 45),Z2901,Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
