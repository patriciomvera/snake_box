import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2208577 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 132505178579089) (lf 1135043461982863540)) (node (node (lf 918828891648401546) (lf 16912449594) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174686377) (lf 66526426882073) (lf 3391773)) (node (lf 1677910023) (lf 1414163272303001626) (lf 1892455) (lf 3277139)) (node (lf 2214813711) (lf 13490512009) (lf 139104127639757) (lf 3473785))) (node (node (node (lf 79187223900077411688054791) (lf 1335397) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831877675) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 79724190736521) (lf 136353804124246) (lf 79724190736521) (lf 79724190736521)) (lf 98968060313746) (lf 120410684874907) (lf 3359023)) (node (lf 1253401) (lf 139100905971869) (lf 62129454243881) (lf 3408225)) (node (lf 6509830161) (lf 129206375243915) (lf 62129454063665) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 14362001454) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 1744981) (lf 16980476092)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 6510338135) (lf 3424567)) (node (lf 1946378259) (lf 696393) (lf 132506789159081) (lf 3211625)) (node (lf 1368227) (lf 15906513101) (lf 1666395641519816786) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 15435874358) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 12617996333166656897094) (lf 3326211)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 31339772715033) (lf 15101198496) (lf 3309885)) (node (lf 119857170497674) (lf 15503909063) (lf 1062978719843958954) (lf 3482023)) (node (lf 56628003282983) (lf 62127843418129) (lf 68727329415253) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 1335342) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 132506252353681) (lf 2039929)) (node (node (lf 25839664226315) (lf 15435874371) (lf 25839664226315) (lf 25839664226315)) (lf 1466419) (lf 53332287234073) (lf 3473695)) (node (lf 3691175955) (lf 33539064504349) (lf 1612345848116297766) (lf 3408215)) (node (lf 6375530511) (lf 1044949476249747592) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 133605361361107) (lf 68727329366109)) (node (node (lf 114910844559503) (lf 126458467762266) (lf 114910844559503) (lf 114910844559503)) (lf 3825639475) (lf 14698496154) (lf 3506479)) (node (lf 84628054252200188107210760) (lf 1548465) (lf 66528037642313) (lf 3514795)) (node (lf 10805813393) (lf 129207314768011) (lf 13577380161131920359472) (lf 9664053264))) (node (node (node (lf 1138699) (lf 15435874350) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 6241853525) (lf 8658067577)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 778327) (lf 3178809)) (node (lf 50031738724379) (lf 1745101) (lf 1117020816129196200) (lf 3441003)) (node (lf 827433) (lf 14027415751) (lf 134706483716307) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 16643981366) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 118211661586583) (lf 3514795)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 12416622745) (lf 63229100089443) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 1035945575462789254) (lf 68727060930667) (lf 3391859)) (node (lf 56628003266567) (lf 62128917192721) (lf 112434676543674628493180980) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 1335354) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 63227757764691) (lf 13872528070710125199448)) (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (lf 63225475784723) (lf 51133398278219) (lf 3195173)) (node (lf 5838659591) (lf 68723570860061) (lf 127558852821190) (lf 3178841)) (node (lf 1288081172622131214) (lf 58829979607051) (lf 1080994218401956012) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 94569476931722) (lf 120410953375891) (lf 14020102025498824900700)) (node (node (lf 114910844690577) (lf 136354072559706) (lf 114910844690577) (lf 114910844690577)) (lf 7852204085) (lf 68725987057755) (lf 3244337)) (node (lf 101715094462601) (lf 1450145) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 123705863905425) (lf 6241755211) (lf 132506789224625) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 16643981358) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 14295916693) (lf 8658034785)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 53332555735073) (lf 3359035)) (node (lf 6107127819) (lf 56630687883271) (lf 59930564976683) (lf 3244397)) (node (lf 1417379) (lf 13960298694) (lf 134156727894194) (lf 10201096216))) (node (node (node (lf 86321394720907) (lf 14630469690) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 14430027926) (lf 3178761)) (node (lf 99516339658901) (lf 16711622809) (lf 133606435250403) (lf 3342661)) (node (lf 103914386137229) (lf 7047028807) (lf 68727060930637) (lf 3277173)) (node (lf 127004935774343) (lf 15101206729) (lf 136905641320629) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 63225878437907) (lf 12765570287955625001034) (lf 3326245)) (node (lf 83573018345606) (lf 16980091061) (lf 127008761233574) (lf 3490139)) (node (lf 2214830097) (lf 15772262603) (lf 70926084186217) (lf 3441023))) (node (node (node (lf 9740205152083657170950) (lf 16912769148) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 981902380739747986) (lf 139104664527037)) (node (node (lf 7674638256168252850316) (lf 128657893703776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 68725987057749) (lf 3326259)) (node (lf 828750302635278484) (lf 614467) (lf 136904835915977) (lf 3424615)) (node (lf 319523) (lf 7315628109) (lf 132506722107568) (lf 126453501706256))) (node (node (node (lf 10403029131) (lf 14362001462) (lf 10403029131) (lf 10403029131)) (lf 26941189349391) (lf 48934106587207) (lf 3195139)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 106390194929471084095471648) (lf 3506491)) (node (lf 120407060603019) (lf 15503794375) (lf 1630361895557480490) (lf 3375473)) (node (lf 1482925) (lf 13557612686) (lf 2007157) (lf 10201374744))) (node (node (node (lf 112710479093899) (lf 15704342586) (lf 112710479093899) (lf 112710479093899)) (lf 11879686289) (lf 53332287348809) (lf 3490065)) (node (lf 954862087519248530) (lf 33539064487963) (lf 827491) (lf 3162443)) (node (lf 846764701413228684) (lf 5973286921) (lf 110016824881924623227781164) (lf 3375481)) (node (lf 3288670247) (lf 15101206673) (lf 139104933028053) (lf 10469810204))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 132506252353737) (lf 1117027414004367540)) (node (node (lf 918828892453707914) (lf 14362001475) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 66526963769429) (lf 3359007)) (node (lf 3691192343) (lf 1414163272302936090) (lf 57731273482279) (lf 3293523)) (node (lf 2214780943) (lf 15638077641) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 120410953392339) (lf 16712007864)) (node (node (lf 97316511015053) (lf 138552827412566) (lf 97316511015053) (lf 97316511015053)) (lf 133052988022946) (lf 14698561738) (lf 3408175)) (node (lf 31338296188951) (lf 139100905906333) (lf 66527500755017) (lf 3440993)) (node (lf 18143888220177) (lf 15772377291) (lf 13577380161132188991568) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 14630469678) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 5973385299) (lf 139104597409980)) (node (node (lf 3422740499) (lf 15435874405) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 794719) (lf 3473719)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 136904835670185) (lf 3309929)) (node (lf 1400995) (lf 14027432077) (lf 1666395641519816754) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 15704342582) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 12617996333166656897046) (lf 3350935)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 66524279136297) (lf 15101198496) (lf 3350935)) (node (lf 1286173) (lf 14430036103) (lf 129758144315562) (lf 3506545)) (node (lf 56628540153895) (lf 62128917192777) (lf 68727597867093) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 442403) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 8855446076609772716176) (lf 66528306077785)) (node (node (lf 1140973575) (lf 15704342595) (lf 1140973575) (lf 1140973575)) (lf 32439284441139) (lf 66526963769369) (lf 3490079)) (node (lf 5838659603) (lf 68723570860085) (lf 1612345848116068390) (lf 3424599)) (node (lf 1288047087359016974) (lf 1663051) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 120410819158163) (lf 68727329366077)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 4094074931) (lf 120410617757850) (lf 3522863)) (node (lf 84122774184073) (lf 1548449) (lf 66528037642281) (lf 3539297)) (node (lf 123705863938193) (lf 1053962173263995018) (lf 132507057856721) (lf 9664118800))) (node (node (node (lf 1812062219) (lf 15704342574) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 7852466261) (lf 8658067569)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 1843297) (lf 3211577)) (node (lf 3959644179) (lf 14228750536) (lf 1117024664621220008) (lf 3457387)) (node (lf 434221) (lf 14027415695) (lf 134706483716275) (lf 10200924184))) (node (node (node (lf 7453250302387237781643) (lf 16912449590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 14430126278) (lf 3547567)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 16711622837) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 86322065875085) (lf 1646665) (lf 62129722712141) (lf 3424627)) (node (lf 56628540137479) (lf 15101206733) (lf 112434676557187076642734132) (lf 10469359644)))) (node (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 63227623530515) (lf 13872528070710125199416)) (node (node (lf 9961448974183116652550) (lf 119861129461846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 32439284424723) (lf 51133398278171) (lf 3227941)) (node (lf 5838921751) (lf 11658900734477227950124) (lf 127558852821158) (lf 3211609)) (node (lf 1288081172219478030) (lf 12175256454401242972170) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 128654337392778) (lf 133605092909203) (lf 14020102025498824900668)) (node (node (lf 6493974569610265067656) (lf 138553095848026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 53332555816989) (lf 3326257)) (node (lf 101715094446217) (lf 12685090977) (lf 136905372803303) (lf 3342691)) (node (lf 15100813465) (lf 7315497035) (lf 132506990739664) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 16912449582) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 16443416725) (lf 8657969249)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 53332287299617) (lf 3391803)) (node (lf 6107389979) (lf 12027664485213765386246) (lf 1630362445917470794) (lf 3309933)) (node (lf 1482915) (lf 114362766901390) (lf 134156727763122) (lf 117657945423896))) (node (node (node (lf 95117487743115) (lf 15033172026) (lf 95117487743115) (lf 95117487743115)) (lf 62125695672337) (lf 118211594469526) (lf 3326223)) (node (lf 117108525703317) (lf 136901614182553) (lf 128658297348258) (lf 3162439)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 68727060930605) (lf 3309941)) (node (lf 92370185240710) (lf 16174948553) (lf 139104664576213) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 63228026183699) (lf 16712106216)) (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 12765570287955625000986) (lf 3211559)) (node (lf 117657945956498) (lf 12684992669) (lf 1908841) (lf 3539291)) (node (lf 6509830173) (lf 13758980235) (lf 62129722695761) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 442414) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 1089988771796639890) (lf 16980541676)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170901) (lf 68725987057741) (lf 3424565)) (node (lf 828750302635278472) (lf 680003) (lf 136904835915945) (lf 3457383)) (node (lf 352291) (lf 14027432139) (lf 1990771) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 14630469686) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 48934106587159) (lf 3227907)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 1515577) (lf 106390194929471083827036192) (lf 3522875)) (node (lf 85772310036618) (lf 13490512007) (lf 130307900334283) (lf 3408241)) (node (lf 98967590600866) (lf 1712209) (lf 68727597867123) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 16107044922) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 66526963769431) (lf 3424531)) (node (lf 1237015) (lf 33539064422427) (lf 860261) (lf 3244363)) (node (lf 846763051944411276) (lf 7047028745) (lf 139104396091627) (lf 3408249)) (node (lf 3825541159) (lf 16174948497) (lf 139104933028021) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 123709085524113) (lf 1135041812513849524)) (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 16174686353) (lf 53332287332377) (lf 3408159)) (node (lf 5838675991) (lf 1414162721943142426) (lf 57731273252903) (lf 3342675)) (node (lf 1812127759) (lf 14027399305) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 123159932829786) (lf 114908697059465) (lf 114908697059465)) (lf 1089970077883973778) (lf 120410617757850) (lf 3440943)) (node (lf 48932092911641) (lf 1135011022027194524) (lf 66527500754985) (lf 3473761)) (node (lf 88521223381137) (lf 14698504331) (lf 13577380161132188991536) (lf 9663963152))) (node (node (node (lf 900812294115631238) (lf 15033172014) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 6241820755) (lf 1056863)) (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 6376087639) (lf 3506487)) (node (lf 6107144219) (lf 1679561) (lf 1117024664621465768) (lf 3342697)) (node (lf 1466531) (lf 15906480269) (lf 1666395641519685682) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 16107044918) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 12617996333166656798742) (lf 3449251)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136281) (lf 15101198496) (lf 3547567)) (node (lf 51131384602653) (lf 15503777927) (lf 129207784521898) (lf 3539313)) (node (lf 30239724199943) (lf 53331750363153) (lf 68727597867061) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 1335350) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 1728595) (lf 66528306077753)) (node (node (lf 3154255887) (lf 16107044931) (lf 3154255887) (lf 3154255887)) (lf 63225610018867) (lf 103972048106303450790821912) (lf 3522847)) (node (lf 47832446984211) (lf 33539064438813) (lf 1612345298024710182) (lf 3473751)) (node (lf 1288081172622163990) (lf 58829979623499) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 133604958691475) (lf 68727329235005)) (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 7852171315) (lf 53332555817045) (lf 3178801)) (node (lf 101715094462613) (lf 1515697) (lf 108807456308923179341512744) (lf 3162467)) (node (lf 15100813469) (lf 1679437) (lf 132507057856689) (lf 9664151568))) (node (node (node (lf 2885804043) (lf 16107044910) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 7852499029) (lf 8658067553)) (node (node (lf 82814444134824463330082835) (lf 16912449637) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772796967) (lf 53332555800657) (lf 3277113)) (node (lf 6107127827) (lf 1630279) (lf 1925227) (lf 3539307)) (node (lf 10773348927599370633250) (lf 14027382927) (lf 134706483585203) (lf 10200989720))) (node (node (node (lf 1155085) (lf 548922) (lf 1155085) (lf 1155085)) (lf 26941189333009) (lf 118211594469526) (lf 3383707)) (node (lf 99516339626131) (lf 12416524441) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 103914386186389) (lf 5436416071) (lf 62129722712109) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 16174948557) (lf 139104933028083) (lf 10469425180)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 63228026216531) (lf 13872528070710125068344)) (node (node (lf 9731956875) (lf 123159664394326) (lf 9731956875) (lf 9731956875)) (lf 63225878470707) (lf 51133398212635) (lf 3260709)) (node (lf 118207768879251) (lf 11658900734476825231388) (lf 1044962122311188646) (lf 3359067)) (node (lf 1318945) (lf 12175328511995280900106) (lf 1135039063399170220) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 16644333688) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 133605361344659) (lf 14020102025498824769596)) (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025198314593337364) (lf 68725718605901) (lf 3162419)) (node (lf 6789122479188201341064) (lf 103366442483872) (lf 132506789404873) (lf 3359079)) (node (lf 15100813457) (lf 6241787981) (lf 132506990739632) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 475190) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 134154714497172) (lf 3162371)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 106390194929471084095537232) (lf 3440955)) (node (lf 50031738707979) (lf 12027736542807803314182) (lf 1630362445917470762) (lf 3342701)) (node (lf 1417385) (lf 13960298638) (lf 1099011914909499570) (lf 119856968712216))) (node (node (node (lf 112709673787531) (lf 827450) (lf 112709673787531) (lf 112709673787531)) (lf 11215841098488869093392) (lf 53332287348821) (lf 3375377)) (node (lf 117110136348821) (lf 1116994424494424216) (lf 133056343859362) (lf 3211591)) (node (lf 720662262378037388) (lf 7047094345) (lf 68726792233005) (lf 3342709)) (node (lf 126455045701766) (lf 14027399313) (lf 139104664576181) (lf 119857237147676)))) (node (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 82209907429036952849072140) (lf 131955757547606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3309863)) (node (lf 117657945956486) (lf 16980091053) (lf 66528037642343) (lf 3318163)) (node (lf 2214797329) (lf 129207314784459) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 475182) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 1089990970819895442) (lf 139104597409980)) (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 68725987057693) (lf 3359031)) (node (lf 828750302635262088) (lf 811075) (lf 136905372803273) (lf 3539303)) (node (lf 417827) (lf 15906480331) (lf 64329148424243) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 15033172022) (lf 13624254603) (lf 13624254603)) (lf 25841409253391) (lf 48934106488855) (lf 3260675)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 31339772813337) (lf 1843408) (lf 3178813)) (node (lf 119857237680274) (lf 127008023060679) (lf 129758144512202) (lf 3441009)) (node (lf 1368103) (lf 62128917192781) (lf 66528306159701) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 16241279034) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 53332287348761) (lf 3375385)) (node (lf 1677910035) (lf 32439015923739) (lf 893029) (lf 3342667)) (node (lf 846764701413179532) (lf 14027399367) (lf 132507057873101) (lf 3424633)) (node (lf 2751782921) (lf 132506252353741) (lf 136905641074869) (lf 128653330300956))))) (node (node (node (node (node (lf 1335431) (lf 376867) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 132505178546321) (lf 1135043461982617780)) (node (node (lf 1140973579) (lf 15033172035) (lf 1140973579) (lf 1140973579)) (lf 1080961228892078224) (lf 66526963769417) (lf 3440927)) (node (lf 47832447000599) (lf 1548349) (lf 1612345848116297798) (lf 3359063)) (node (lf 6375563279) (lf 15638012041) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 13355786375) (lf 15704342563) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 118211795902611) (lf 2072701)) (node (node (lf 114909770817679) (lf 14630559834) (lf 114909770817679) (lf 114909770817679)) (lf 1482805) (lf 14698561690) (lf 3457327)) (node (lf 84628054252200188107210772) (lf 1548473) (lf 57731273269289) (lf 3490145)) (node (lf 10805813401) (lf 15772246155) (lf 13577380161132188794928) (lf 10939924496))) (node (node (node (lf 900812294652502150) (lf 827438) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 7852433491) (lf 25636634718)) (node (node (lf 3422773267) (lf 16107044965) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 778331) (lf 3522871)) (node (lf 32437539397651) (lf 1745097) (lf 1080992019110232232) (lf 3391851)) (node (lf 1859747) (lf 1062963875027697804) (lf 1666395090623021106) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 16241279030) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 46731190542357) (lf 136355683172466) (lf 46731190542357) (lf 46731190542357)) (lf 11511308765289616048152) (lf 1859683) (lf 3178821)) (node (lf 85835946946058649289785356) (lf 127008023044231) (lf 1941613) (lf 3359091)) (node (lf 56628540203047) (lf 62127843385361) (lf 112434528969722038816768052) (lf 10469269532)))) (node (node (node (node (lf 89070240874630) (lf 475171) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 50033618231379) (lf 66528305946681)) (node (node (lf 3154239499) (lf 16241279043) (lf 3154239499) (lf 3154239499)) (lf 63225878454323) (lf 1794139) (lf 3178789)) (node (lf 3691175943) (lf 68723570860077) (lf 128108608643271) (lf 3490135)) (node (lf 1288081172622163982) (lf 58829040082955) (lf 1135039063399416012) (lf 3506557))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 133605361377491) (lf 68726792364093)) (node (node (lf 114910844559497) (lf 133055537627226) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 53332555817037) (lf 3211569)) (node (lf 101715631349911) (lf 1515681) (lf 108807751456828358694338600) (lf 3260771)) (node (lf 10805780625) (lf 5436448843) (lf 132507057660081) (lf 9664225296))) (node (node (node (lf 5033287691) (lf 16241279022) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 16443416787) (lf 8658034801)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 53332555800609) (lf 3309881)) (node (lf 3959644171) (lf 56630687899719) (lf 59930565173323) (lf 3178861)) (node (lf 1384611) (lf 13624729743) (lf 134156727894226) (lf 10201022488))) (node (node (node (lf 42333143965709) (lf 14362001466) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 14430126230) (lf 3424519)) (node (lf 117108525670547) (lf 16711622825) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 103914386186381) (lf 5973286983) (lf 68726792478765) (lf 3539315)) (node (lf 88859811120682653817520134) (lf 14027432081) (lf 136905641320661) (lf 10469457948)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 50033618214931) (lf 13872528070709319761976)) (node (node (lf 9731956871) (lf 14362124374) (lf 9731956871) (lf 9731956871)) (lf 63225610002451) (lf 50033349713947) (lf 3309861)) (node (lf 118207768879239) (lf 12685058205) (lf 127558852591782) (lf 3391835)) (node (lf 2214830105) (lf 14698520779) (lf 1974385) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 1089990970954121427) (lf 14020102025498287898684)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 68725718605853) (lf 3309875)) (node (lf 720660063086346376) (lf 581699) (lf 132506789404841) (lf 3408231)) (node (lf 1335331) (lf 7315529805) (lf 132506990543024) (lf 9664503824))) (node (node (node (lf 9597722763) (lf 548918) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 1761367) (lf 3187075)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 106390194929471084095537184) (lf 3473723)) (node (lf 120407060603027) (lf 14430052551) (lf 1630362445917274154) (lf 3285391)) (node (lf 1482921) (lf 13960265870) (lf 133605831098546) (lf 123155503644696))) (node (node (node (lf 95118293049483) (lf 15435874362) (lf 95118293049483) (lf 95118293049483)) (lf 11216124826914660876304) (lf 66526426882133) (lf 3457297)) (node (lf 954862087250813074) (lf 33539064487979) (lf 133056612294818) (lf 3342663)) (node (lf 846764701413228692) (lf 7047159881) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 1384489) (lf 16175079633) (lf 134706483601589) (lf 123155772080156)))) (node (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 102158438002440724053245970) (lf 16712106168)) (node (node (lf 82209907429036952849072136) (lf 133055269191766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602810945683) (lf 12765570287405265141786) (lf 3309867)) (node (lf 117657878806662) (lf 16980091037) (lf 62129454243913) (lf 3375457)) (node (lf 6509830169) (lf 120410282221707) (lf 70926084153393) (lf 3539327))) (node (node (node (lf 110511187370119) (lf 548910) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 1089990970954113170) (lf 16980541628)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 6510338139) (lf 3408183)) (node (lf 1269787) (lf 630857) (lf 136905372803241) (lf 3178857)) (node (lf 811043) (lf 13758980237) (lf 63228563054643) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 827446) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 47834326425623) (lf 3293443)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 66524279136309) (lf 1843360) (lf 3277117)) (node (lf 119857237680266) (lf 118210990497927) (lf 129758144512170) (lf 3457393)) (node (lf 30239724216359) (lf 53331750395921) (lf 66528306159669) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 16643981370) (lf 112711552966797) (lf 112711552966797)) (lf 11879653521) (lf 66526426882121) (lf 3375389)) (node (lf 30238247673875) (lf 1414163272303001642) (lf 958565) (lf 3162451)) (node (lf 2214813719) (lf 15638012103) (lf 132507057873069) (lf 3449251)) (node (lf 7046766631) (lf 123709085556881) (lf 139104664330421) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2112476c42f08d5 0x15da477c7b504e2 0xdf41ea48f189fa 0x23413048f387b2) (w 0x23de3ca873491eb 0x1a92341c7950d05 0x23ee39c88f98efe 0x23f645b851d117d)) (q (w 0xf5247fc0610131 0x1dfc3be490187de 0x1df43bf875c9207 0x241e0a98872920b) (w 0x1a82484c4f10a21 0x1dfc39146a18f2a 0x18423bec4db0efa 0x54c43b490b8a3a))) (q (q (w 0x1a0c38f490d9152 0x191a488c191121f 0x1e4a489c66d0f26 0x245e38f89158f2a) (w 0x246e26d89198c8e 0x141c48ec8f70ef1 0x1b4248fc51d1216 0x199c39d46d18f2a)) (q (w 0x1de2491c50d1243 0x24963238915922a 0x152a493c3a30945 0xa41eb4929841a) (w 0x24b63ca87589257 0x24be1f783f50695 0x1a32498c39b0695 0x24d60c789338cd6)))) (q (q (q (w 0x15dc37587770ea1 0x1ca433c45778686 0x24de0f3825e8cf3 0x191a49cc6a10eb1) (w 0x19ac3cf493b8f3a 0x1a2249ec68d0c8e 0xf6249fc6a70ec2 0xd341eb4941869a)) (q (w 0x25161fa83d69287 0x63a4a3c11708e1 0x131c452494982a6 0x894130494b8986) (w 0x21fc23d891a929b 0x1ee24a7c86f10e6 0x22a24a8c7b106c2 0xf5a4a9c89306c2))) (q (q (w 0x1e1435a495587f2 0x255e16186068d6b 0x19242f2830b0c65 0x256e1be847092b3) (w 0x24b62d1892d0e69 0x25761be83ed0695 0x6424afc93f031d 0xa824b0c19f0206)) (q (w 0x91c31e4963856e 0x15ec2d94965848a 0x1fd41d187fc92cf 0x25ae18f817892d3) (w 0x22024b6c1b309bd 0x1e34390496f863e 0xfdc27149718f16 0x25d640b800e92e7))))) (q (q (q (q (w 0x1e224bbc2db0279 0x1ca4393466d8cda 0x25ee33286c092f3 0x3a4bec90f09b1) (w 0x1c524bfc15702b2 0x260e38f89818f2a 0x1b4a4c2c6690db1 0x262634289878f1a)) (q (w 0x21c24c2c9850e31 0x3a4bfc81112fe 0x20e4007481b9036 0x263640f800e9317) (w 0x1bc2408c811001d 0x263e34c83430cc6 0x191a4c8c36107a1 0xe5c25449938f32))) (q (q (w 0x265e33386a6932b 0x5724ccc2db05ad 0xd2a0aec15f0012 0x1e5435e415f87d6) (w 0x266e14483008d7b 0xb5c4cec6690d89 0x1dfc385499f8d16 0x11944d0c6870e17)) (q (w 0x26963ca87069347 0x25ec34349a78ef2 0x16a433587649353 0x2036406800e9357) (w 0x1a9c4d6c7610f35 0x26be13186a78c8e 0x21a24d8c66b0d55 0x26ce42e885908f6)))) (q (q (q (w 0x1e2a4dac9a50e3d 0x19a434549b78f1a 0x1b2c3c386908d17 0x1c9c26c4691839a) (w 0x205c0ed46698cd2 0x205e37383428d97 0x1a6241cc83903b5 0x187a331c1cd0cc6)) (q (w 0x130443746998bda 0x37400749b990e6 0x26f64c386be9377 0x157a4dfc5ed0ba1) (w 0x130426c49c189e2 0x27163c687169387 0x26a40c549c78e12 0x272e1ab83d69393))) (q (q (w 0x186a4e6c7390a15 0x19944e649cf8bda 0x227429988988ccb 0x193432488be939b) (w 0x193c32988be93a3 0x2174328886893a7 0x1b0647c86c093ab 0x192c3ef48f984c6)) (q (w 0x132442049d78fca 0xf44031809893b3 0x131c44949db87ae 0xe9425149dd8992) (w 0x278626388b093bf 0x3a4f1c51d0a15 0x130c44a49e59012 0x130c45b49e78992)))))) (q (q (q (q (q (w 0x22f427488b893d3 0xaec07c49eb8986 0x207e261881e93db 0x27be45b865111a9) (w 0x27c6131893f0321 0x11ba4aec95d0b71 0x8342dc49f3884e 0xe0c2a449f58412)) (q (w 0x1fea4fbc5b70b6a 0x1e724fcc8770286 0x24f40c8479d8e52 0x22ec32888e293f7) (w 0x199c3af49d393a6 0x19c2b184f693fb 0x210423d885093ff 0x230425b88a49403))) (q (q (w 0x14d41c44a038fee 0x9442b14a0587e6 0xf042ca4a07848a 0xd1c1a4840a9413) (w 0x28361b283d69417 0x283e18882250605 0x28460ea81d905e9 0x2ca509c77f0ed5)) (q (w 0x1d9a50ac05b00c2 0x159c2da4a178f2a 0x286e1b183d69433 0x22a250ec42308d9) (w 0x1afa50fc85b03ce 0x1d9a510c7690f1a 0xd8c1ec466d8cda 0x288e1ed83d68ecf)))) (q (q (q (w 0x184c31889b70ef5 0x289e3608264944b 0x1a3c514c7850ca9 0x89c515c1cd0002) (w 0x146c3094227843e 0x28be2458614945b 0xb52518c78d0ed1 0x992510c5c31442)) (q (w 0x19540004a33844a 0xdf41b446558cae 0x1d6e4db875a8caf 0x18ca51ac03107ad) (w 0x176c2e24a378bb2 0xf6432b83d49473 0x28ee3c686a28caf 0x89442846d38da6))) (q (q (w 0x1841184a3d90fe 0x29061f9834a947f 0x992521c2950609 0x19ac36d4a4583ce) (w 0x28be1728a2e8cd7 0x1e2227ac1c709e9 0x199c3614a478da2 0x29261d183d88ccf)) (q (w 0x292e03080630ac9 0x157a526c51d0c2d 0xe8c4a54a4f8af6 0x294e2ec863a94a3) (w 0x176452ac3070c7d 0x29662bd863a94af 0x217252dc4c30fad 0xa542e34a5d8986))))) (q (q (q (q (w 0x207e40f800e94bf 0xb9408189c905a9 0x11b608a846c9393 0x73437f87850d1d) (w 0x1da651d876894c3 0x298e2e0856714a5 0x22e2532c4c31089 0x1d843a54a678986)) (q (w 0x18ea534c6d70e97 0x1cea535c641058e 0xa5418046678cce 0x155c534830294db) (w 0x29c63c6874694df 0x29a42aa4a738d7e 0x113c21d4a698606 0x29de13f80b294eb))) (q (q (w 0x19022d7c5af0b21 0x1dfc3a44a798ace 0x19ac17f47498ed6 0x24e649c82608ed7) (w 0x16ca3a3ca3b0e8d 0x1e1437f4a3b8ace 0x1be253dc6e70dff 0xe4c37386f98f0a)) (q (w 0xfdc26e4a7d8686 0x2a061d184aa94ff 0x2932541c5f90c7d 0x15a431b4a4d8c8a) (w 0x2a1e1ac83d6950b 0x2a2626e83c908e1 0x169a545c42f0955 0x1dfc39c4a8d8ad2)))) (q (q (q (w 0x2a461b083d8951f 0xd2a549c35707a1 0x84c2a44a95872e 0x11ca54bc5b30b6e) (w 0x12842374a9986c6 0xb5c360825e9537 0x2a761fb85b68d83 0x186c31182c30c09)) (q (w 0x2a861e4846a953f 0xb5a531ca630aa5 0x186a551c50b0cce 0x146c3114aa58bb2) (w 0x187c10b8546954f 0x7cc2894aa98c36 0x57e1f8815e9557 0x15742b282471411))) (q (q (w 0x2abe1fb83d0955b 0x3a355c9ab0d55 0x28a437347c98f92 0xd4373c3430002) (w 0x4a407380e5006e 0x28aa073c1a3024e 0x3a093c28b0526 0x100c1a54129839e)) (q (w 0x73e1128a688347 0x732201c6d31485 0x1314421498f931e 0xfa426d49ab9082) (w 0x1d8e39487629453 0x129a521c42f08dd 0x85c30f4ab18852 0x2343d54ab38c36))))))) (q (q (q (q (q (q (w 0x156c2c84ab59076 0x18ec2e783bd04a2 0x243c26b4ab78c7e 0x4140c64ab9831a) (w 0x1e343424abb8992 0x191c48a8614957b 0x135a55fc5db122b 0x27143cb4ac19232)) (q (w 0x12c432384991587 0x145a562c4bf0c9a 0x173a563c38306fa 0x26241814ac989e2) (w 0x2b36128863a9597 0x2b3e16a89a90321 0x18ec15f825103b5 0x171a568c61f1566))) (q (q (w 0x16d2569c55905fa 0x15a42a94ad58502 0x9c1c0804695af 0x16e256dc21515b3) (w 0x54c0c64add8a66 0x2af655e871695bf 0x2b8620b840f0dcd 0x6320d1c3fd0345)) (q (w 0x11f44d14ae38286 0x1f124d1cabb020a 0x1272572c7a10332 0x17c1ea4ae78962) (w 0x1ca43b64ae980ce 0x1bf2575c7190b82 0x41ca86610dc6 0x2bbe2c0855c95db)))) (q (q (q (w 0x1d8c3934af18732 0x147c1f185a28ec7 0x2bd6217884295e7 0x17bc0ed857f0a95) (w 0x26743874af78bee 0x3cc3f5499d85aa 0x2bee4d482d495f3 0x15ec4294afd831a)) (q (w 0x2c062bf81da95ff 0x187c5598aa9056e 0x192457f884c9607 0x12cc5604aff8c9e) (w 0x2c1e29b8512960b 0x1c3a584c19f0f95 0x1e7623286470f3a 0x191a585c93d15bd))) (q (q (w 0x12f45604b0d8f2e 0x2c46585883c961f 0x1e5a589c4b11581 0x191c58ac78b0f1a) (w 0x12c458cc631162f 0x2c6e2ec85f310a6 0x1f2a378c6f10685 0x2c7609181950272)) (q (w 0x185426b846505b6 0x1e343bd87210e12 0x214c25886310f16 0x2c7e2ec85f308a6) (w 0x18ca590c03b0269 0x7c45834b238f12 0x144a583c1db0b2a 0x75457b85110066))))) (q (q (q (q (w 0x173c2fb85f3160e 0x2c42583c34909e2 0x1cea588c4c7033e 0x26b62838647135a) (w 0x2c9e4268b258a3a 0x2c065598b011551 0x364594c9630c3d 0x17bc2e98b2b88de)) (q (w 0x159c25f8b1a965b 0x168c1ed84dc9637 0x141c39a87950eb2 0x1474123856509ce) (w 0x211453f884d0b2a 0x17cc235834d1636 0x1cd642483490ace 0x1474283891d0c2d))) (q (q (w 0x115248ec849109a 0x202458dc2a10576 0x1cd42e9846f01b2 0x210c4048b2d10a2) (w 0x2cb63cd86468e6b 0x2c9c4244b2f8ec2 0x24b64968506964f 0x2aa4598c5ab0c35)) (q (w 0x2cce1b483d10bde 0x12c426a89710c61 0x25c62ec85f310a6 0xb6c3b086c305a9) (w 0x168c09a875f0226 0x102c28e80a7014a 0x2961ed8849109a 0x1ea425881a11581)))) (q (q (q (w 0x2942bd83fb10a6 0x29614484cb0ace 0x1f2a053c0d9023d 0x3c0698b11014a) (w 0x246a052c1131012 0x29404a87a90342 0x210441d80a707b6 0xd242e98a0110a2)) (q (w 0x159c1ed8a0112e2 0x2ccc1b483d107b2 0x29e0a9883c814b 0x20ec04281130326) (w 0x1d7c3b086891082 0x2abc426851d0b46 0x2ccc42880a5108a 0xda41ec83d107b6))) (q (q (w 0x21242b387351356 0x1ca438740a59086 0x1cd6089879c8e1f 0x2c5431b479d9076) (w 0x139c4d649718c8e 0x165428e82470aca 0x26b62f98349109a 0x12dc57ccaf908a9)) (q (w 0x12044b687ca9623 0xa840048230962b 0x2cd6335879e9667 0x29259bc647060a) (w 0xe9c00740a58946 0x2cee23780d91673 0x2c7c282845f05b1 0x36430884991076)))))) (q (q (q (q (q (w 0x3c3bd86bf0e2a 0x1e241d3878d0f2a 0x202425886310f16 0xa242ec838b0ace) (w 0x214c2f788510bae 0x14162ad85cf0be6 0x21343bdc9251215 0x2cfe4248a7f167b)) (q (w 0x21125a0c8090541 0x21442ec8505167e 0x173c42188490bde 0x1e2431845058ab6) (w 0x1fac3c984b70f2a 0x944129817b0c8e 0x29fc007859501ba 0x214c2b38809074e))) (q (q (w 0x26ac2828a01108a 0x17642eb83491086 0x173c2f785f308a6 0x129a282c8410ab6) (w 0x2cec28283a91376 0x2942ad88090bae 0x242c48285a2814b 0x1416424884d0a3a)) (q (w 0x1e7c363c6e50d8d 0xb94482c64705aa 0xc42374b3f820e 0xf6c1e84b4388d6) (w 0x29fc4d68505069a 0x21442ec88490ace 0xb41e845058bde 0x246426a49ad87aa)))) (q (q (q (w 0x26b45a3c3db168b 0x7641504b498962 0x20244d683f70b2a 0x211428285d3000a) (w 0x26ac31383491692 0x141605288431686 0x174c2f788091651 0x2d0c0028a010bde)) (q (w 0x2c544284b49814a 0x2c525a5c5ef162b 0x20245a585d31652 0x2945a18841000a) (w 0x14162828b49108a 0xd8c58ac02907b1 0xae41504a999532 0x145a4c8090c7e))) (q (q (w 0x214c05285f30ba6 0x17dc5a045058a0a 0x2d062ad85cf0bae 0x128c05280050a0a) (w 0x29605280051682 0x14162d1876309a9 0xa823b1caf71555 0x17dc404846f01b2)) (q (w 0x29427885cf0bae 0x13c40ea876295ef 0x2d0636382d88ec7 0x2c7c31880fb0f22) (w 0x20ec4228a010962 0x144c1a681dd14fe 0x16540ed85370a22 0x2bdc42089ab0ec6))))) (q (q (q (q (w 0x2c1c1a485671086 0xa242fb85d91012 0x214c2f788510bae 0x29427885cf0be6) (w 0x128c03389ba8ec7 0x2c1c2eb87631562 0x29640480a509e2 0x173c2e984f11605)) (q (w 0x29457f88510bde 0x176458c40a59012 0x214c32585cf0ec7 0x2aa459288508f23) (w 0x213432583d1069a 0xd3423549bb9092 0xf444d6836895ef 0x1364487818e960f))) (q (q (w 0x1ea40a983e90342 0x26b4042800f012a 0x20f425f880907aa 0x12fc2e589ba921f) (w 0x1d8c2e949bb89ce 0xef42b387911376 0x15f4426864b0782 0x160442984b1097e)) (q (w 0x13723c8c0a50696 0x2c7e1a589bb8782 0x1e463c88845014a 0x141a592c0650461) (w 0x128c4214b4b951e 0xd2c1de8791169b 0xaf45994791814a 0x13c42e785d70aca)))) (q (q (q (w 0xd2c1de85850f22 0x1d8a052c809014a 0x21342b38aa90ca6 0x12fc2c088530962) (w 0x1e462278aa88ec7 0x2943b18b338696 0x2c1c219890e8ec7 0x214c25883c10ca6)) (q (w 0x1d7a5a7c0a50b02 0x2d462d18b2f965e 0x2d3e4268b4f1089 0x136c16d80fb1639) (w 0x1c34392861708c6 0x168c3af87610f02 0x280458383db0e1b 0xd2c21284511082))) (q (q (w 0x1d8c428851d169e 0x10342b3884d0ca6 0x211425f8849014a 0x187c1758b008e4b) (w 0x44c231475f9012 0x20ec3ca87070ec7 0xf6c26a871f0e0f 0x12c432684bf1603)) (q (w 0x1d7c5008b07163b 0xd2c212844f1082 0x1c942bd857d10a6 0x1c9642280a5081a) (w 0x17a23afc7910149 0x13bc48f891d0562 0xf5c3988773069a 0x1ea437780970e3a)))))))) (q (q (q (q (q (q (q (w 0xf8c1f483dd0686 0x211c403883f07b6 0x1c3442686531092 0x14741d3800f158a) (w 0x194c3af88511402 0x15342dd8809109a 0xe2c25f840d0ace 0x2104228842d0882)) (q (w 0x2941de834b084a 0x6843d4470d9092 0xf5c00780970ebf 0x135c230834d074e) (w 0x1c245818a01163a 0x1c5c3ca878d0e3e 0x193425884990e2a 0x1744386857b10a6))) (q (q (w 0x10b4212844f1082 0xe2c2ad83bd0696 0x103440484bf0e4a 0x632386c845014a) (w 0xf0458347258226 0x10bc214834b077a 0x1c36052870d1086 0x2cca3c8c425163d)) (q (w 0x2476052870d1376 0xd2c2278b3109b9 0x1c34052891d0afa 0x247e4dd870c923b) (w 0x2d42581c4dd0e19 0x159c426851d07b6 0x10a421289ab1606 0x2bfc052891f0696)))) (q (q (q (w 0x29fc424891d10a2 0x5d43f5470d8e1a 0x1dca48ec1950336 0xd0c2f486ef0e3a) (w 0x2c0e28e8506923f 0x14ec289820b0c45 0xd2c2c281da963f 0x187c5a7c44f0be2)) (q (w 0x15925a9c4f1163e 0xef42c280090462 0x18fa5aac34b0872 0x12a2568c5ed15a2) (w 0xef42c28565164a 0x210c27884290696 0x1bae3758342964b 0x2d3c2e880e112c5))) (q (q (w 0x1c342788b1f16a6 0x24725a7c809014a 0x1c5426b849b027e 0x1e243c687950e42) (w 0x181c16486310f16 0x214c25884bf0bb2 0x3844c884388f17 0x123c206878b0ba2)) (q (w 0x1d6c318478b89e2 0x26445004b538b46 0x16041e083c50f16 0x2942b3834b077a) (w 0x2ce23c5cb4f0e1a 0x159428885130066 0x2ce60ea82470a96 0x1444289836503e5))))) (q (q (q (q (w 0x75c1504b578a96 0x113c2e884f116ae 0x294404878b085a 0x1e2e5a7870d09e2) (w 0x24a628889290a31 0x294404878b1649 0x1e44052478b8e1a 0x2944048b548f23)) (q (w 0x1e2c4228791091e 0x137a3c5c70d09e2 0x2d242ca47918656 0x10b42278b390ba2) (w 0x294404878b0692 0x2c945a7870d09e2 0x1e2e38680a51012 0xf52592c5330c35))) (q (q (w 0x3c1d38565147e 0xac1eb4b3989e2 0x2ce41b285191693 0x280458e4b3989e2) (w 0x202453f8b39108a 0x21042bd88530afe 0x10942278843164a 0x15f41a5842d0852)) (q (w 0x1c34052840d0f16 0xd2c227861a8f17 0x192c426857d0a66 0x2bfc4288ad110a6) (w 0x294404870d0f16 0x1c360d987ca814b 0xc123c5c83b05ca 0xe642ae4ad182a6)))) (q (q (q (w 0x17b431d4aff814a 0x214c2588b44963b 0x1841ea83db163a 0x2ce61cc8563097e) (w 0x146c2cd8aa50c61 0xf6c1e8834d0a0e 0x1c7c3c4873909aa 0x1e4c3cc87950efe)) (q (w 0x213442484b10c8e 0x25941184aa5897e 0x2ce455288530bda 0x25961cc85631012) (w 0xf54552c08513f5 0x2c2259cc3db09a6 0x2d16404800f022a 0x2448783ef0ebd))) (q (q (w 0x1c7c59c84d9168a 0x12c432387930f2a 0x243e07d8399097e 0x243c42985ed1551) (w 0xe6454c896508de 0x2bfc273884d014a 0xe74251490f8696 0x243c59cc84312cb)) (q (w 0x57c26e490f8696 0x243e4878845169f 0x192c5aacb1d10a5 0xfbc3af89c296af) (w 0x1c7c1cc8b0707b6 0x12c432387930f2a 0x2ce442084c10696 0xe6458344c18696)))))) (q (q (q (q (q (w 0x21141a5815f1387 0x2d5c48784c116b3 0x2945aa80a5109a 0x243e2ec86308983) (w 0x141a5aac1530939 0x1e643bf873915ee 0xe642ae84e70c8e 0x193c25f80a50696)) (q (w 0x1ce642288510a3a 0x8c42e981d90c0d 0x129c032800f01ba 0x2a642b187391086) (w 0xd2c05288090732 0x1bbc1a147998c4e 0x21343cc88488ddf 0x131c32347998982))) (q (q (w 0x1d843cd8b4d16b7 0x139c1a685070e76 0xe641f5855d07a2 0x2124426851d0c9e) (w 0x1e6e27385ce8e77 0xaf43034b5d8bb2 0x1e625afc5cf0bae 0x21441a580a50e76)) (q (w 0x2d1c583473b8982 0x193c50084b10732 0x2d6442084c510a2 0x1cec260884d0696) (w 0x1ce239dc34b1672 0x1ce6424884d0982 0xf1c1ea80570461 0xe641f58563140e)))) (q (q (q (w 0x29440487390c82 0x1ce639d88530696 0xc7c0d08b050fd5 0x2c1c1f787a90c82) (w 0x294500864f0732 0x26ac4218851109a 0x1ce45ac885312ca 0xd2c39d89651086)) (q (w 0x8fc2bb44c18982 0x16dc1218a3e8aef 0xe641f6856307aa 0x14340ff85308e73) (w 0x1ce426041ff8a0e 0x130640480a50696 0x1f2a39cc33109c5 0x1cee245846f022a))) (q (q (w 0xd0a3cccb47152d 0x2024595496594f6 0x2c162f78aa894f7 0x1ea2595c0a715cd) (w 0x187a59cc1a1050a 0x2c142f785b7065a 0x2b4441e4b59814a 0x2caa5b0c2890436)) (q (w 0x1c545b085630716 0x1c7c39487950db2 0x1ea40d084d90e4e 0x2c145ac83db07f6) (w 0x12c4052848f1356 0x1c9e39487188e2b 0x2c74429864d0e29 0x16da38ac845014a))))) (q (q (q (q (w 0x2aa430f83f7065a 0x174c0528a7b0e2a 0x2ca238ac4c10bde 0x137a53dc4ab01ba) (w 0xe8c53d4b29865e 0x2cd43234a7b9012 0x1c5453d88429657 0x1c5626085ef0ba6)) (q (w 0x157253dc11305a9 0x2cf259acb431676 0x8c40ea824313ee 0x20242ae855f074e) (w 0x2cd4500884910a2 0x1c5405288090b96 0x2b7c41e4b358bb2 0x1cac372868d1677))) (q (q (w 0x1ea425881a109b2 0x2c9c54b83db07f6 0x11bc23580fb069a 0x2cf4424468d90a2) (w 0x1a345008799167b 0x176438a8851014a 0x13042f988530962 0x1a3659a85d709ce)) (q (w 0x1a343ccc9271085 0x15742738b268d1b 0x11ac1a683c914fe 0x12043864b3589ba) (w 0x29fc5accb3d0e1b 0x211426f8b351082 0x1c5442880a50d1a 0x131c421468d8bb2)))) (q (q (q (w 0x13741e484a3166b 0x2d8e23584c3108a 0x2d8e5b189271355 0x2cfc41d468d8d1a) (w 0x2d960a4883c967f 0x2be25b3c0f308a9 0xe2c588849d16ca 0x1b6c38b8b610ac6)) (q (w 0x1e7c3cb86e50f1a 0xa2459f86470f96 0x1a3442884c10ba6 0x1b6e42080a50e2a) (w 0x214a372cb2b0601 0x29436d8af98c76 0x36458d46db8d1a 0x130440486db08de))) (q (q (w 0x2d8c3cc868d0ba6 0x1b6e2f9863a8d1b 0x20ea3ccc64910a6 0x245c26c4b118226) (w 0x1a3248bc4b116b6 0x130438a88510f32 0x2b0c24d44c1814a 0x146c2da468d8c8e)) (q (w 0x7542a58aaa8e2b 0x17bc49483650462 0x8c23ccc0690b9e 0x29fc3cc4aab848a) (w 0xeec26e47999012 0x15743cc834b1587 0x29426089c109e2 0x1c640a98ae68f33))))))) (q (q (q (q (q (q (w 0x2d8441e86d90e52 0xd842354719897e 0xe8c38c88428e53 0x175c4e085f310a6) (w 0x13c42ae838b0b9e 0x1e6442284c1014a 0x190438c88529637 0x2c6c1a5839d1086)) (q (w 0x2aac1c58799108a 0x13c42eb855d00d2 0x202405284c11382 0x2d5c32788508983) (w 0x126c5b287ea8e33 0x168c5ac8629035a 0x147426e84df07b6 0x1e4c3ca8759109a))) (q (q (w 0x191c3cb878d0e2e 0x2ccc428884914fe 0x26ac420840d14fe 0x113c31d88531086) (w 0x1c5e26080a50696 0x13ca3c9c0d313d9 0x71415244f3838e 0x7ce0e081f2854b)) (q (w 0x13da0fac1c103e9 0x70c11844f7838e 0xa8e0e282a28463 0x8ca150c1c50541) (w 0x7144b142338386 0x8ae0dd822a8f2b 0x14b23cbc64f1215 0x13fc2f4452d89f6)))) (q (q (q (w 0xe5619c83948bd3 0x8b21c9c3390725 0x13ec297422d8376 0x14c627d85308a5f) (w 0x179a2f5c4ff0bd5 0x6f414e45e789fe 0xa6e0de829a853b 0x10822bcc4fd0af1)) (q (w 0xcec20e44218676 0x107e19d841e883b 0x7b20f7c1b903dd 0xcdc1aa41ed8372) (w 0xd4e19b835286ab 0x13aa276c1bf09d9 0x6fc27744eb837e 0x1e66261896089df))) (q (q (w 0x2812404c11513e5 0x1944517490b86b2 0x258e2638ade92c3 0x28a24f6c4bf15cd) (w 0x70c51f49f38ca6 0x28a619c8aec940b 0x89a4ffc1c713fd 0x12fc58942278376)) (q (w 0x268e26189a2945f 0x141251fc33b15c1 0x130c48b45058ca6 0x197e32f8000922f) (w 0x2330c6610001 0x196c00046598cb2 0x632e80008cb7 0x332010c66f0041))))) (q (q (q (q (w 0x1a3c0e640cd8cf6 0x19be34981cc8cbb 0x73233dc6950399 0x1aec15a41cd8d2e) (w 0x1a3e3748342856b 0x191a1a1c6ed0685 0x1e3434046478f3e 0x863bf80208d03)) (q (w 0xad2066c77f0199 0x1d8433b42b58efe 0x1a4e3c2872c8cef 0x196234ac7850de5) (w 0x1e1c34746598f0e 0x196e3bb865a8d1f 0x1baa337c7770cdd 0x1d5c39746978eee))) (q (q (w 0x63ab80008d77 0xd0a33dc7570cf5 0x1c7438143438eae 0x197e38e865e8dd3) (w 0x19ca375c71d0ddd 0x1b8c35946738dc6 0x1ae637186b88d67 0x3a330c6e30cc1)) (q (w 0x74c00741c18382 0x71e0e3800e83a7 0x3a0dbc1b7001d 0x71400741c38386) (w 0x7460e8800e838b 0x3a371c813001d 0x209400746ed9042 0x1bce418800e8ddf)))) (q (q (q (w 0x3a381c82d001d 0x20d4007471d8fd2 0x1cbe414800e8e5b 0x76a007c7a7001d) (w 0x2c0ed4007800e 0x3600681da8017 0x13aa0edc33d09d9 0xcf427744eb867a)) (q (w 0x76e27c81da89db 0x13b2275c4f909d5 0xf042d744ed89f2 0x16be264872489df) (w 0x28ba392c06513fd 0x67c4d147578c9a 0x1cd626487348ec3 0x253a3bbc64d122d))) (q (q (w 0x29fc426477f9372 0x10a438b864b0f0b 0x113c31d8853084a 0x1c5e05284c10696) (w 0x1c5c3c3c3eb09b9 0xf5403089e48e2f 0x1e7e1a683d08f1b 0x24a43d3c7950c3d)) (q (w 0x70c2e88a7f06ca 0x1a41a5842d089e 0x157426089c11586 0x1c5e38b80a509e2) (w 0x168c2b3856915f1 0x214438b884b0a3a 0x16e23f4c84d1666 0x164c12681d50a92)))))) (q (q (q (q (q (w 0x1c5c27985ce9027 0x1d6426389129043 0x213428e85690b46 0x137432483db14fe) (w 0x17cc2f7885310a2 0x210c1a588491042 0x1fa2410c7171096 0x113c59689fd07ee)) (q (w 0x1fa61ed88490696 0x214c412c32b0c7d 0x6b43f548298c92 0x2cca418c4b7105b) (w 0x1fa4414885114fe 0x26ac22784dd09be 0x1fa61a58821084a 0x29fc26f89d916b1))) (q (q (w 0x7143248b431082 0x17bc1d2885310a2 0x37425185d90be6 0x10a455885d70b9e) (w 0x1c5c279834b0fd2 0x2c00381c48fd3 0x10e407085d09043 0x245e2c3863a906b)) (q (w 0x263a4a7c587152d 0x1fa24d1c5230a4a 0x2cbc2d347e98f0e 0x1c3c08284629373) (w 0x1ada4ffc7cb1276 0xe6c4f24a2f8cbe 0x2b7e1cb8b069557 0xf041fe87191099)))) (q (q (q (w 0x113c2eb4ae189ba 0x19244284ae78ba2 0x2bb62f985ef10a6 0xeaa589c5af1075) (w 0x2c6e1eb83d100c6 0x115415d80d30541 0x9342c942bb8ba6 0xd2a595c5b30b72)) (q (w 0x1d2c59642bb8576 0x212c4268ad7167f 0x2d6615c82a096af 0x20c63c488310c61) (w 0x244c1c58b4d969a 0x214c426856916ae 0x17642f984df14fe 0xd2c42584e70576))) (q (q (w 0x244c5a642bb8e2e 0x213449485690792 0x137426f885314fe 0x173c2ec85f30bde) (w 0x1fa41a5884b0576 0x44c07342bb8e2e 0x1e2c3e587eb0902 0x6cc0d688511076)) (q (w 0xe442d1851b0c36 0x211c5ab8569071a 0xf6c26f8807107e 0x1d6433e884d09ba) (w 0x1642073c84b1226 0x18ec33ec63f04a2 0x198c2f28850969b 0x146c10182730c36))))) (q (q (q (q (w 0x76c2d185a70e66 0x244c07387591062 0xf6c26f8807108e 0x2134425856909ba) (w 0xfe45a687a910a6 0x210c42084dd14fe 0xaec2148425089e 0x1fa41a585010b76)) (q (w 0x1ca44ec40e78e2e 0x10a421289aa84e7 0xd2c3f480e704e6 0x444085866081cf) (w 0x24a215dc19104e7 0x17bc5924831869a 0x2d6e21287289357 0x1e6a5b0c36513c9))) (q (q (w 0x24f40c7479b881a 0x76c330873296c7 0x1d6e3ad863296d3 0x21041a687351075) (w 0x2db649e818c96d7 0x27925b7c6610e09 0x2dc6005800d000e 0x39a5b9c40d0ba5)) (q (w 0x2140c740e78f0e 0x21342b489708f0f 0x15a442649719096 0x2dde588846296eb) (w 0xe4a4dcc5691371 0x1f2a5bcc55500aa 0x129a55dc1b31576 0x20a426f4b7b881a)))) (q (q (q (w 0x163c38c482995da 0x2bb438b884d169a 0x21422c7c0e70696 0xd2c2c789ab1052) (w 0x39c57087e901ce 0x1a144db863481cf 0x66441e818d0622 0xbac1778b708b1f)) (q (w 0x1c6617286128e2f 0x18c001836907ad 0x20a62bf85b68fd3 0x2d4a2dec5bd0c69) (w 0x6b426f4ae18ace 0x40c14a8afc95db 0x1f2c41d878b107a 0x137c5b281950366))) (q (q (w 0x213c42884df105a 0x91c2ca40e781ce 0x20b62ae878b8aca 0x11ac39483c909ea) (w 0x267614a899c95fb 0x2d4e27385d90b81 0x27925b2c6eb0e85 0xe8c2544b7d80c6)) (q (w 0x1194042894296ff 0x2d0c06b89e49287 0x129c0338b8188de 0x2e162118b838946) (w 0x24cc55d4b878696 0x654253813f0c8e 0x10340d989fe9577 0x2e1c420870d1576))))))))) (q (q (q (q (q (q (q (q (w 0xa5441d470d89be 0x279255dc83d13ff 0x2e262508ae9135a 0x39c421870d10a1) (w 0x4140cb8b6c81cf 0x27665c289d88e1b 0x39e1a580e7166a 0x1fac5c5c31f02ed)) (q (w 0x15cc2b8898e971b 0x2e3e2b485a2931f 0x2dc25c8c32f0c45 0x18ec31f8583057e) (w 0x17e45c9cab30c3e 0x1764081858e972b 0x187c41d84b7028a 0x6b419787cb0fd6))) (q (q (w 0x1bdc1aa458f8366 0x163c4294b978cc2 0x13745ca83f90f52 0xfe42c787a89733) (w 0x39c26f884309ba 0x2e6e2fc8b4c8b1f 0x137c5cc858f10a6 0xd2c0738a7f1086)) (q (w 0x2e66197861e8b1f 0x2a9a5cec927089e 0x2e7e1ed85a3065e 0x214c5d0c5f90c75) (w 0x1d645cf85670ad2 0x21345ce884b1226 0x163c26e84df14fe 0x20b2073c0e70696)))) (q (q (q (w 0x1034237458f8746 0x2cd44ec834a905b 0x176c57c40e781ce 0xb1c32049d98bb2) (w 0x2bae575849895f3 0x5f40bc80d101ed 0x2e7e0168472973b 0x11aa5d1c31f0fd5)) (q (w 0x2e8c3204ba5881a 0x161c42184b3174f 0x154c11d85789753 0xc7c3204bab8ab2) (w 0x1fac5d7c587175b 0xc7c31f4bb18966 0x2ed61a585f31767 0x107a5dbc31916e1))) (q (q (w 0x172452c441f92ca 0x2eee2b38bac9773 0x126a296c2050a59 0x66c5d34bbd814e) (w 0x12625dfc567174f 0x10342ae8bc18716 0x2d9a5e1c4c109e2 0x4ea5b3c5f3084a)) (q (w 0x198c3aa4bc58432 0x2f2613e8b70978f 0x18c2569cad3093d 0x176c58c4bcb936e) (w 0x2f362b380a5109e 0x14ac2d482010c25 0x2f4620a8b76979f 0x11c423580db0879))))) (q (q (q (q (w 0x14425eac35d17a7 0x28ea5ebc35d0a6a 0xd1c5ea4a3b8a36 0x2aee55d85c297ab) (w 0x14425ecc02f03e5 0xe0c2da4bdb86ba 0x90c1184bdd8b6e 0x2f8614285b897bf)) (q (w 0x15725f1c4f116bd 0xac42f44be589e2 0x10942e74be78c2e 0x2f9c3084be98be6) (w 0x2fae2ec8bb297cf 0x11925f6c5f50ba1 0xc6431f4bef9622 0x118c167883a97e3))) (q (q (w 0x3142104bf38b8a 0xd0a5fac46108ca 0x103438084c106d6 0x20fc423846117ea) (w 0x10a42604bf5909e 0x14b430a4bf78696 0x14b634787410c22 0x173a3a0c15713c9)) (q (w 0x32c20e4bf9881a 0x15725fdc5c30b82 0x27925fec57d073a 0x128c254843102b2) (w 0x300618b800a97ff 0x128c253839f1701 0x2e0e2178b829807 0x2e8e31f819b1745)))) (q (q (q (w 0x2c265a281171611 0x6325a2c43113c9 0xee42bb4c0581f6 0x14742bbc5a30b52) (w 0x30261a68470980f 0x302e1dc83b10aa5 0xcd25e4c5371791 0x161c5d34c0d850a)) (q (w 0x30461ae846a981f 0x304e5f183470981 0x2fea608cc110981 0x8240f94c1592ca) (w 0x2fec0658b6e982f 0x182c0f585c10b86 0x20ec283850d0092 0x11ac5a1834d13ca))) (q (q (w 0x11ec403883f0e76 0xd142ca4b6f8906 0x2f942b280a5048e 0xaf41504c1989e2) (w 0x30762ec85d09837 0x136c0ca819b1719 0x14641bf8512971b 0x30861b38470983f)) (q (w 0x27924bec97d0319 0x10ea611c117022a 0x18d2612c4a901be 0x68c2704c27962e) (w 0x174c09f899a9853 0x16743094c2b894e 0x30be2068460985b 0x168a618c7050841)))))) (q (q (q (q (q (w 0x139c2e04c338ae2 0xd1c1be8bd2986b 0xd1429a8b2a986f 0x30ee07d882c9873) (w 0x30f6253840d0b89 0x2ef261fc38b0951 0x3e2620cb0d138a 0x310e09d813d019e)) (q (w 0x24ea622cc3b0935 0x2d9429746698cd2 0xddc25c84bb188f 0x169c26c84db0406) (w 0x24ec4fe89790b46 0xcc0f94c49965a 0x10341c58a628067 0x1442531c4a70952))) (q (q (w 0x1f2a019c5130066 0xd742384c4b85e2 0x313e16d861e989b 0x14cc592844f153d) (w 0x314e58f803298a3 0xd2a62ac57d0ab9 0x316654f8c578a7a 0x161462dc0650461)) (q (w 0x14422c2c55d0aca 0x14e45ed4c5d8a72 0xd1c29e8a9e97b7 0x31862be85b298bf) (w 0x924631c20f16e1 0x19042da85fb0c46 0x31962bd8a590a66 0x128a5a9cb530c35)))) (q (q (q (w 0x281c3204c25984a 0xbcc5b84c678b06 0x146c30d86230bf6 0x11f423c87cb0aee) (w 0x211c26c84db0892 0xd2a2bbc627107e 0x1592634c6410b02 0x316e2548c6718b6)) (q (w 0x314a633c2f10c45 0x146c6334c6b8a66 0x168c637c7cb18db 0x244c6248759033e) (w 0x1404304883f108e 0x2d165a2846a9893 0x169c1bb8203188d 0x55c2534c478b46))) (q (q (w 0xe7c4f2843118e3 0x4fc5894c7397fe 0x31d61ce8aee9627 0x146c29e85a31099) (w 0xd1c1c18a9e98ef 0x264c50985c098f3 0x168c28d851098f7 0x3116622818c98fb)) (q (w 0x181263fc51b0a15 0xc8c3204c81858e 0x1c5c3114c838b06 0x321e1778622990b) (w 0x2dc2644c0410275 0x146c6424c8b8bf6 0x32162b385830b46 0x39a641cc830fd5))))) (q (q (q (q (w 0x1572073c3470692 0x68c4b34c8d89ea 0xc841918b70991f 0x8a420d86609923) (w 0x12b4378883d15a6 0x201c41f8847095e 0x27fc2e14c938ab2 0x27fe41e861b0bb2)) (q (w 0x190a641c4b31905 0x67c26b46439922 0x31860d18c60992b 0x135459c83db0b6d) (w 0x13c46294c9789ae 0x18fc64887ea9933 0x162c5b84c9b8966 0x327e2b3863c993b))) (q (q (w 0x328615f831d16e1 0xd062f383410a5d 0x128a651c1030319 0x11f46254ca5877a) (w 0x32a65c18842994f 0x318a655c07b0165 0x318e2d985b90afe 0x1d642d18ca1193d)) (q (w 0x32b62c4863c993f 0x173a650c7171942 0x6d42714835906a 0x2f6e2788bda995f) (w 0x20f23cfc38b0f3d 0x32ce0428cb19292 0x2604230879f0931 0xd246124cb5934a)))) (q (q (q (w 0x14cc2878cb78b1e 0x32e61d18b0707a2 0x187265dc57d0695 0xd345f74cbd8bb2) (w 0x12ac09f818e97df 0x269465fc461081a 0x135c395871f1266 0xd842884cc1810a)) (q (w 0x29f602a8a7c9987 0x118424c83db0f3d 0x1c7c387872709aa 0x1054662c9131276) (w 0x33261cb8c24998f 0x1bdc19fc33f06a9 0x14c06086611452 0x118424c849b003a))) (q (q (w 0x1c7c4d2898108c6 0x21465f4ccb89aa 0x32fe1e883d5069a 0x33361ea80851291) (w 0xe2c667c15313d9 0x1c7c4998981199a 0x8c2666c4d70e56 0x15740308cd1848e)) (q (w 0xf544c884f50aca 0x2b14584882c99a7 0x3356669838b074e 0x212466bc4e90a0d) (w 0xf444c88cd9869a 0x1ca466c846a99b7 0xe2c5628cd9881a 0x333441e4cdd99b6))))))) (q (q (q (q (q (q (w 0x337e0538c44999b 0x146c66e884b19aa 0x2a3c49d87270d16 0x187a66ec84f1326) (w 0x1c5c5b88ce18bfa 0x24ac2384ce384f6 0x3374429492b86c6 0x24142df850699bb)) (q (w 0xe2c41d859b158a 0x212c2ae8cd50eee 0xb6c2d9884d0ad2 0x1ca427a88490c46) (w 0x11bc07d846b069a 0x264c5478a9f089e 0x244c3c486310ace 0x337430d85d9109e))) (q (q (w 0x17e455445bf90a6 0x16042bd834b19ab 0x26441ab84f50aba 0x2e541a54cdd87a2) (w 0x1264206846b06ae 0x339666e838b0732 0x336c1c58cd90931 0x21242748aba99b3)) (q (w 0x146c30d8cc30bb2 0x339442584f719b2 0x2a3c49d87270b7e 0x16fe42789931426) (w 0x20ea55dc34719a9 0x2541ec4cd583d6 0x2b14611838b19cb 0x10345e984711416)))) (q (q (q (w 0x211439483610a66 0x113c1a54ce7891e 0xfbc5998afc99d3 0x13640d087a907f6) (w 0x2bf61ed89130e3e 0x30dc57e8ce718cd 0x1c7c26c819f0f96 0x123c2df83db1226)) (q (w 0x123257ec853108a 0xd4c22086950e22 0x7c1a6836f17a6 0x13a4388c5090a0e) (w 0x213c28d8ce71092 0x1f2c22b848f0c12 0x264c5478afd1096 0x1f2c4298c6709aa))) (q (q (w 0xf6c38f84d9033e 0x2bf642289130b7e 0x2cce1b08b9517a5 0x2f4c1a583c915dd) (w 0x2acc6504aef986e 0x17e455d8c378c3e 0x2cce59984f515de 0x14ec2388bd90a31)) (q (w 0x1c42650c3611986 0x21242748c6d08ae 0x2ccc42584f71942 0x67c3e58609109e) (w 0x2a3c26a84d915fa 0xf6c48989930e3e 0x16fe422848f0b7e 0x1c4604b809513c9))))) (q (q (q (q (w 0xf642b0802911fd 0x11c420684990716 0xf242ae4afd88d6 0x1c7c4c08b3395fa) (w 0x2f2a673c3db09b2 0x136467387210ace 0x1be41ca4bcb87b6 0x5fc2334ce7902e)) (q (w 0x187a675c3d1069a 0x33be2ec8ced85e2 0x33ce4298cf18c62 0x168c2ae851b16a5) (w 0x15ec6464b53990a 0x33cc5a9884d18ca 0x153467383b3075e 0x213c20a883f108e))) (q (q (w 0xaea5a9c0530716 0x20fc1ea8ceb010a 0x2e3c4264c65900e 0x2e3e629851b0a66) (w 0x195428d83510a0d 0x171c2ec80c70c36 0x17aa642c4e90b82 0x32362e085c7055a)) (q (w 0xfcc675c5f90695 0x311c42683ed164a 0x2e3c4298c8d0a9e 0x31941ed8c851092) (w 0x205c37883430ee2 0x2d4c42584f7071a 0x1824403883f108e 0x1e243ac847508f2)))) (q (q (q (w 0x2a3c387868b1226 0x11f43e589931426 0x126c029838b198e 0x105449d87270932) (w 0x33bc2e04b53909e 0x311e23e8c94971f 0x8c2632c5830c79 0x2d4c4204c85874e)) (q (w 0x13622dfc8450b7e 0x1c443d481a11222 0xf441ec83db010a 0x3282488c0fb0746) (w 0x10c4238891109ee 0x2d4e420872906c2 0x249a64acb951849 0x186c54f8ca1889e))) (q (q (w 0xf441ac8c951972 0x143c1ec4cb98746 0x282c2c7861b0e22 0x31441a4844f0856) (w 0x32e464a8927184a 0x210c5a984570746 0x33c2628c8450b7e 0x314c299884d0ad2)) (q (w 0x1e2423e8c958f96 0x325265cc84b1226 0x1e2465c8ac1033e 0x1c4264ac84b1226) (w 0xf5461284a30856 0x2e6e5cd834a9973 0x2e6c664c3491991 0x13dc62985390a66)))))) (q (q (q (q (q (w 0x33bc64a885299df 0x2d4c22b8c5109ee 0x2d4e2df8843108a 0x2e1a502ca0507a9) (w 0x281462d83c118f2 0xe8c2ae8565048e 0x18c45958b74970f 0x186c54f85d90692)) (q (w 0x2d125bac8531096 0x336c28383a5069a 0xd2a5a2c92b09d2 0x103423583571806) (w 0x2dd42ec85f90b82 0x13a45a2851b0c36 0x1982601c84f1096 0x171c41d8049052e))) (q (q (w 0xd4c2068b090dee 0xdbc00f846b08e2 0x20fc2838509069a 0x27fa628c841100e) (w 0x136426a8c510a36 0x32565848ac093ff 0x284c4ff83db1805 0x264c38f8789151e)) (q (w 0x2e1c42584e91226 0x27fe42788431082 0xe8c58383471849 0xd2c6508b30970f) (w 0x316c1e08c791412 0x15742b28247170e 0x16da5c3c4f50746 0x159c601c34b19c6)))) (q (q (q (w 0x2d5c2a98c5f0a7e 0xd341e8838b072e 0x214c5ba851b0a0e 0x2a3c489878909d2) (w 0x212c5868a711326 0x2e841a54b75909e 0x198402881929743 0x104420c845f0de2)) (q (w 0x15ac67685d90b82 0x159c5d0853d109a 0xe5c04285530ab2 0xd3c1e883d70716) (w 0x146c283834d06a2 0x13a4403883f108e 0x284c547893b0d16 0x1f2c5868a711326))) (q (q (w 0x319c489871f188e 0x1c7c5ba8c470f96 0x2e1c427884b1226 0x212427a89ff08ae) (w 0x31b42834b759086 0x67c3e58b8f08b2 0x2dd41ed84d909aa 0x264c38f8a8f1426)) (q (w 0x2e1c42584e91226 0x212427a89ff08ae 0x21142df884316a6 0x2df41eb45bf909e) (w 0x27fe1b089911256 0x32da5a9c7290862 0x4fc3c34b758746 0x2e3e07d8190970f))))) (q (q (q (q (w 0x118c230801d06a9 0x27fc06d84709743 0x331a4ffc72906c2 0x27fc62fc8411402) (w 0x32de42785bf108a 0x2baa5c7c085171d 0xf641c5855b13b2 0x282c21384e70e22)) (q (w 0x2f542068bd31252 0x213c428872906c2 0x105466549d99086 0xf6c4ec88411402) (w 0x201c41f8501196e 0x210c2a685bf108a 0x1cec64a49d9909e 0x12644f2840d08de))) (q (q (w 0x24ac669838b074e 0x11c2575c93b0e4e 0xf241d38c959612 0x13642d185670aba) (w 0x24ec4bc8aeb07b6 0x147462f8b2d13fa 0x21344ec884909ea 0x213c2df8851108a)) (q (w 0x30d457e49d99086 0x264c5e687271426 0x296442985db1276 0x2f4c20683fb089e) (w 0xd843948bd513fe 0x2f4a575c84f1086 0xf5257ec34706ae 0xe9c2b28c3580c2)))) (q (q (q (w 0x1cec5848ccc996f 0x32dc4f2842708de 0x15f42bd834b10a6 0x13d4428892b152e) (w 0x2f2e2ed8bca8e77 0x2f2c429857b1665 0x68426c871f1302 0x1cec1ed83fb0f52)) (q (w 0x214457584f515fa 0x276462f884f1086 0x213c2df88451086 0xd5c5e6855c8e77) (w 0xe8c5a983d109ea 0x11c4218891093b3 0x1572488c3610e52 0x212427a851d15c2))) (q (q (w 0x176c4ec83db1222 0x21341d18851109e 0x244427a8c5a93b3 0x27661d189d910a6) (w 0x33040d08cb90f51 0x21041e883d5069a 0x2b861d18a01168e 0x21144ec88450b7e)) (q (w 0x21124ecc73b0b7e 0xe8c50249119222 0xfec3af84d8940b 0x1e3c4bc8a0507b6) (w 0x15ec42985db0c62 0x15742b285670afe 0x2144422891109ea 0x1cec1d1884f0b7e)))))))) (q (q (q (q (q (q (q (w 0x211439d8ae113b2 0x1c44505473b8b7e 0xd843948bd3084e 0x11c461187ca8f1f) (w 0xe6462a49118916 0x32dc49589e493b3 0x2b8606f8b88940b 0x2bae1d189270952)) (q (w 0x4fc23087871281 0xe8c49384a9081a 0xf5c01581f29283 0x14645a9c20d1667) (w 0x1cec27b8cc306c2 0x26040d08cde9713 0x1354395871f1266 0x1ea41ed8843108a))) (q (q (w 0x16fc1b0892907f6 0x13dc6618b890706 0xc0f94b898e76 0xd845994bcb9222) (w 0x108c3944b33841a 0xe0c49483ed0696 0x8345e58b891666 0x21141b08cc30a32)) (q (w 0x1cec27b85bf10a2 0x14645a985109713 0x24ec3878bef16a7 0x2fbe2b38c96979b) (w 0x2f3627b8bcd1081 0x2f3262ac5db0c69 0x21145c48a01168e 0xd4a5c4c73b0b7e)))) (q (q (q (w 0x1424347801f0dea 0x14741f183dd0bba 0x211c4268b27167a 0x264c5478849107e) (w 0x2c242068472979b 0xf5c1c580630932 0x2ce42dc4c5f87a2 0x33061a685070a36)) (q (w 0x2f34663c84918be 0x1c7c2748ac109aa 0x2a3c49d87271226 0x115c42888491326) (w 0x213428e8cd89997 0x264c547893b0e4e 0x3336421884f1092 0x103424b8c0508dd))) (q (q (w 0x182c2b385c10aa6 0x33346638cd9152e 0x13a44218ccb15fa 0x2a3c49d87270d16) (w 0x2c3453889931426 0x125e42788511092 0x32561e883a51929 0x2b0426a8bcd1982)) (q (w 0x2a3c489871f09d2 0x115c42888491326 0x17043058b44979b 0x123c5e68b6f081a) (w 0x284c54784e9092e 0x213c42888491326 0x2d161fd875e892f 0x1364628851d109a))))) (q (q (q (q (w 0x115c24b83db09aa 0x2a3c489871f09d2 0x214442489931426 0x8dc2aa4497909e) (w 0x7ec0e6856d0b4a 0x177c30b85090dd6 0x14741f183dd0bba 0x20fc423884d167a)) (q (w 0x1de43ac84e9100e 0x29c44c98a8f1226 0x154a5b7c849161a 0x212c1e8838b17de) (w 0x1b9a5e6c4d507b6 0x154c2aa83af00aa 0x146c29185b30ace 0x141c20884190036))) (q (q (w 0xd34286846108ca 0x13541ed8b6f179a 0x211c24b88411402 0x1c7c2748807107e) (w 0x2a3c49d870f1226 0x21245868a711326 0x156427884b10a2 0x15224bc68f0de9)) (q (w 0x16fc422873b1712 0x16fe18e8bb680ab 0x78e29281e30a11 0x64239dc2cd0c25) (w 0x2945e14b898226 0x2f0e1c583d4976f 0x10cc5628bcd8e22 0x317c1ab84c1081a)))) (q (q (q (w 0x31461ab84c097df 0x2fbc4218c95085e 0x214c02a893b0e4e 0xfa43d483db09ae) (w 0x2134422891909aa 0x331e1ac84c09983 0x332e260842d0695 0x33361b2835913ca)) (q (w 0xf5c29c8ccb0e21 0x32dc1cc8ccd1212 0xf5a665c4f11832 0xdfc3f580e90e22) (w 0xbc4633819b027a 0x1f2c669c043032a 0x1ea41ed8c4719b3 0xd6c4f24c4787d2))) (q (q (w 0x103462384c099b7 0x311e26a84d7198a 0xe8c0cf8cd9160d 0x33044208c471086) (w 0xfa43d48ccb09ae 0x246426a83db109a 0x1692623c055108a 0x1262660c51b04ce)) (q (w 0xd023cdcad70f36 0x8f433187450eea 0xacc2d185a70406 0x1bac3b985e68683) (w 0x1c445e1879a95af 0x173c21784331086 0x1c9c53886310bb2 0x244c49d8b0d0f12)))))) (q (q (q (q (q (w 0x212c2b489ff09e6 0x111c3b14ccb909a 0x1c3c31882b315ae 0x25c4489893b0f12) (w 0x15a441f88471076 0x332c420884d1096 0xfa41ee83e30f52 0x311c48c84d507b6)) (q (w 0x1542dd884510a6 0x2f92623c851109a 0x2fa4052834b0732 0x334a665c4f117b6) (w 0x17b45c94cd387ea 0x1c7c4c08bbc9727 0x2bd6394840d15ea 0xfbc1fa8b5b0695))) (q (q (w 0x2d6e0d089ff0f52 0xd525dec3c115c1 0x17b45d14cd98032 0x2c7266fc91909ae) (w 0x19f62f683970cfa 0x21144288cdf188d 0xf6c4ff4c4780aa 0x337e422891909aa)) (q (w 0x2104609840d1989 0xd3408884649827 0xe441e8866119c7 0x1764378879b0716) (w 0x18c41ed83dd07c6 0x1c3c3938a7109aa 0x103c20b871f0f12 0x3314489893b161a)))) (q (q (q (w 0x211c609884b0ad2 0x214c4268807107e 0xe8c60c479b9082 0x76c5bc8b569827) (w 0x178c40b86930df2 0x135431883dd07c6 0x2c3438f878914e2 0x304c42585691226)) (q (w 0x140466f879b1086 0x21342dd883f108e 0x15462388530c12 0x80413a46f9908a) (w 0x25c42b485a5047a 0x1bc45f786b31096 0xfa41ee83e30f52 0x1c9c26a861707b6))) (q (q (w 0x178c38f87590ef2 0x1d5c59e89131276 0x212428e883f108e 0x10bc493479b909a) (w 0x173c2ec8b3c96f3 0x210c2178b7909e6 0x15462388530f36 0x16923cdc6f9108a)) (q (w 0x263c0e68637047a 0xf8c28486eb03f6 0x135430b84e707ba 0x1de43c48a8f0b9e) (w 0x17642f2871f0eb2 0x244c4c9840d081e 0x20fc4238cc5167a 0x2134424851d100e))))) (q (q (q (q (w 0xf441a68bf499e3 0x1c3c26a83db07ba 0x244c49d85e30e3e 0x210c1d1884d167a) (w 0x33ce21a871097eb 0x198a5fac5bb17e9 0x169430b823d0402 0x1de41ee83e30de2)) (q (w 0x14142f285e30eb2 0x15a459e891312e2 0x21046788bf51096 0x1be4424851d0f36) (w 0x201c41f884710a6 0x311c4268055108a 0x10cc1c18a048a0b 0x13c460889091252))) (q (q (w 0x20c423046f986c2 0x173c41a840d068e 0x24241ac8bb68f37 0x1e6c2ec86110a36) (w 0x1c8c4d289811206 0x123c30488410e3e 0x2bfc666479b89e2 0xf6c65b8b5306b2)) (q (w 0x1e6e278879b09aa 0xe441e88ce3147d 0x2f9c2cd85530716 0xd0c349877103b6) (w 0xf6c1ee83e3102e 0x1de43878a7109aa 0x24ec586840f0e3e 0x1e6c4258cc51226)))) (q (q (q (w 0x16ec403883f108e 0x21042808627109a 0x24241c183d08723 0xe8c63a8bf706b2) (w 0x31c43f5479b89e2 0x20c638884350336 0x10a42e980dd094d 0xe5c1a589e50be6)) (q (w 0xf541b28359074a 0xfa43d4883107ae 0x246426b84d507b6 0x211466f83911086) (w 0x1542828c47109a 0x139c5fc849a8723 0x317c1a68b2702a6 0x2cf449d85d90e4e))) (q (q (w 0x135c26a83db107a 0x1272282cca91232 0x20f40a9893b0e4e 0x2c9a41ac3d10716) (w 0x1034502cb3d16ba 0xf6c41a834d198a 0x1414420891909aa 0x28143878c2e906b)) (q (w 0x20c41eb834d1276 0x13541ed83e90f52 0x2104426891909ae 0xe4441a88430a0a) (w 0xe4602a8845188e 0xd0415983dd15ad 0x2d6c26c43418c62 0x2b12282c9ff07b6))))))) (q (q (q (q (q (w 0x242429c84c1081a 0xe641d38843199a 0x214c60c8c130716 0x1d643c48340906b) (w 0x212c2b489711226 0x201c41f8847106a 0x11e4280884d0b76 0x2464282884108ea)) (q (w 0x2b5a1a0c85110a6 0xf5241ac2b30896 0x1c444f28909874e 0xfa449587a915af) (w 0x17bc2e74aff87b6 0x18c25aec42516b7 0x11aa41ac637106a 0x24bc5f74bb798a2))) (q (q (w 0x109457f84d90ebe 0x24ec3938bb70866 0x21144208b791086 0x2bfe429884d00aa) (w 0xe8c5f7cac51085 0xd3422c83d10716 0x166c39884ed0a0e 0xf6c1ee88350dd6)) (q (w 0x11e42a6883f108e 0xd6c56b4bf588ea 0x2fe638883f507ae 0x2fe42608b050871) (w 0x334c3d44c11891e 0xfbc5834c198342 0x10b4562834b0716 0x304460c84c1081a)))) (q (q (q (w 0x2fda608c1a10f52 0x1c445fc83d507de 0x30642604bf78746 0x30444218bf7086a) (w 0x2fd426c81a10f52 0x244c4c98789151e 0x2124428884d0b76 0x2bfc23e87cb08ae)) (q (w 0xe4442983411232 0x19ea5fac84500aa 0x169c3b88521047a 0xacc1ee85e70b46) (w 0x2bcc31888350896 0x244c4b887590f12 0x21245fa884b0ad2 0x20fc42388530682))) (q (q (w 0x1542dd8845100e 0x2e4c1a0c391109a 0x14122f3c85100aa 0x141602a884515ea) (w 0x14144208ca70c3d 0xd042f68391108a 0x210a282c85100aa 0xf4c1c5867d0932)) (q (w 0x1c9c1f487a90e22 0x2134489893b193e 0x1744070840d0bda 0x13cc1bf83830b9e) (w 0x146c2f385051552 0x17b430f861b1566 0x15442288510682 0x103462088428683))))) (q (q (q (q (w 0x28041b0872911da 0x246457f45058c12 0x21141c8834108f6 0x7400c81908bcf) (w 0x1bd40fc850b06a6 0x1794375868f039a 0x18c426983dd047a 0x1a2c54785a30b4a)) (q (w 0x264c4b887590f12 0x212c2b489131276 0x20fc42388530bce 0x120c23d8487100e) (w 0xe4428288490a3a 0xd04426884500aa 0x19f61cc89008bcf 0x24065fc87110696))) (q (q (w 0x147426c8bbf0b45 0x1d6438f884d1092 0x7ac04949719226 0x20ec024850b0322) (w 0x11ac07d8c23069a 0x2f3424c409388de 0x19cc049840d0866 0xfa41ee87a90de2)) (q (w 0x211c4b883db09a6 0x120c424851d107e 0x1c9c345884d090e 0x1f2c4c98a8f1276) (w 0x14143048a010916 0x28042f38b831086 0x21141c883410c12 0xfec5f0409380aa)))) (q (q (q (w 0xe461cc83d08683 0x330a282c3ed1481 0x14cc59287290b92 0xfcc29e8b2a8bcf) (w 0x24ac3c646738696 0x2941a5856307da 0x1e365db8433084a 0x1e344b8c3f31525)) (q (w 0x1c7c4c084990716 0x24043d481a109ae 0x210c20684250866 0x24064228b79176e) (w 0x2c24520c43308dd 0x2792549c0950e22 0xf541cd8b091482 0x1ea43398af59526))) (q (q (w 0xf6c49581a116ba 0x2b04489871f09aa 0x21142f3890109e6 0x3262480c09300aa) (w 0xd144e14aff8a66 0x188c2f88c629387 0x2946014b098c36 0x270c584853d0a7e)) (w 0x103438349c395fe 0xfcc26a84c10e3e 0x1c1e42089c307b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(16,127242025229758921382625287),(25,127558852821160),(42,8929233008367007137838),(73,8855446032072168931374),(82,1094505017351143470),(83,6107283483),(102,127242468005662085500534803),(115,123709353361454),(147,16616688732438838669006218255830958086),(148,92918531571846),(174,14631010459),(175,15101231313),(209,132506252378321),(219,80273610948643),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(230,14905419600110310195234),(231,32644945174212514352062490),(232,95117554827398),(233,99515601338502),(237,194621209362531),(241,13208413748962376736809),(246,10847144907794660253702),(247,10847144912192706764806),(249,11275657350),(250,15436406918),(255,7302553858654636807934968194465862),(275,2170465435547780508135207559380998),(277,10994736874783114616842),(278,10994736881380184383498),(280,11544125578),(281,15704875146),(313,15089828501748160061450),(333,11289920813158069854226),(334,11289920815357093109778),(336,12081062034),(337,16241819827),(338,133052988022930),(346,127243722429311588778786836),(349,8296213658008971232580548394336266),(415,1468229558783762438),(416,16175136913),(417,14794739153262386675778),(425,1468220762355195910),(426,1468229558448218118),(456,129206576586950),(457,1486237360156401674),(458,1486246156249423882),(513,11179244855064420237338),(526,12470404365078758055954),(527,2312442308819152052944432278290450),(528,12470512453668838203410),(566,968389381894381715),(587,12064621030353373036610),(608,1094503916161794094),(629,194620672491619),(630,194621209395299),(631,1067481768574460076),(633,15705358563),(634,16242229475),(635,16242262243),(642,16174973137),(662,4192714342002547144192284552566689011404963906),(663,13282196222757367775272),(664,13282196226605859799080),(699,275402448356743901533041382232716495310527731452985376),(700,13429788193594314162220),(706,1058470171004977307),(711,9298240006267967594700),(727,1288077325875019802),(734,940873120095320660024565923891),(735,139100905865262),(755,1121529914053157079),(756,13724936101522781667380),(757,13724936103172250435636),(801,9335151509359759171630),(803,28992077918),(810,14351864145614343323654),(811,1035945575596540038),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,1896072624640409638),(819,2941239),(820,4722803383716721328160),(821,3547451),(822,3121523),(823,14647165183078376472610),(825,9298280541963685626060),(827,3481873),(828,3514641),(829,14794739135668052885538),(830,129206374768782),(832,3416349),(833,3383583),(837,3514655),(838,4722789871818260496410),(839,14499591248083033849922),(840,11548112178695171801122),(841,3187043),(842,3187015),(843,14647165200672710262850),(844,139104933011640),(848,3383599),(851,20335034462),(853,11179303431549678649392),(857,3350833),(858,3186995),(860,3350835),(861,3285347),(862,3383607),(864,16926990832651539952484374),(867,3547447),(869,963869287847886934),(872,3383611),(873,2580783),(877,139104530301141),(881,80273610948675),(882,4722789854223926706202),(883,2028448957264014187361744988487686),(884,3318099),(885,14942313105852063088706),(886,80273610948709),(887,1035908187906162790),(888,15052993570294320398402),(889,1089951383434608754),(892,74962367014719950362959918),(895,3187027),(897,1080944184179867760),(899,338961617642269287409931415808364870565934),(901,3449175),(902,4722789869065320218649),(903,3514711),(904,80274080784430),(906,132506990280809),(907,136901614207022),(908,113643749955257345633607705),(910,702641815480746012),(914,1090000867430719627),(915,3514715),(916,15503909074),(918,1116972981198831736),(919,1053922586415644778),(922,576509136654090295),(924,15101198513),(925,930969599633468175430514532391),(928,8080381054647694049326),(931,2973999),(932,3039595),(933,3481963),(939,563003285842886688),(941,13614273655877214765116),(943,79171347136545),(944,436896997308579865),(945,12617996333166656897079),(947,118211057139847),(948,3039535),(949,1950091627960090666),(955,563003285842821152),(957,38690090862213657397018712),(958,113945981302062516168949792),(959,74961665921292725081554976),(962,15100411950),(963,1288108114817843226),(965,76171182140359338062610634),(966,73451135930696373856960558),(967,4908937405126292431119973402927150),(968,1843389),(969,116560246309013),(970,12416606354),(971,13872496542763753201752),(972,1288082823433101326),(973,9335147005214604353582),(974,4722789869618968707118),(975,13959258183),(979,136905573687442),(996,684627416971264024),(1012,8486466158589485056139),(1028,118211795427475),(1030,80273610948662),(1032,80273610948666),(1033,5111781311226231937892173995409608),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1008886590141939807),(1040,810746350761476242),(1042,16980541601),(1044,1085496716772638893),(1046,14429634643),(1048,73450323868593574707052577),(1050,4237315833064303522959802078134545244209348674),(1052,1135006073687965820),(1142,133605361377478),(1143,1008885488952279089),(1144,13429788191944845393964),(1145,13557637262),(1146,1360113478899417105),(1147,3383655),(1148,1400645875545718798),(1149,2941231),(1150,9150621011627119288416),(1151,94017909022854),(1152,5111783781967563641094971503345710),(1153,3449209),(1154,4722789852024635015190),(1155,123151745507355),(1156,129206576070795),(1157,132506654941320),(1158,126458467762203),(1159,14020628948305098670172),(1160,64987068336502782663794734),(1161,27717009502),(1162,4722911482202540408888),(1163,139104597450957),(1164,23690477662),(1165,4722803383716452892704),(1166,5682263784419716612129),(1167,2515308503280075497729613917339700),(1168,3481959),(1169,1914086473058533414),(1170,25301090398),(1171,15772377298),(1172,9150666051479267770566),(1173,14430109831),(1174,316946806196426614562297086022),(1175,14228791441),(1176,116561857282187),(1177,3547423),(1178,1950110317845626894),(1179,11142297321521979711530),(1180,1661854653933240334),(1181,28723642462),(1182,19261292638),(1183,2482463),(1184,846837433738258608661828657184),(1185,103370831845972206933950479),(1186,110514207334542),(1187,118210788794503),(1188,10551960998558575099918),(1189,15034171487),(1190,11142315338119512449038),(1191,76473708761179823231574216),(1192,896295497529737232),(1193,981894127019573334),(1194,123708346867854),(1195,1135043461982617785),(1196,14020088512500382261301),(1197,118211527385238),(1198,1085495067773821104),(1199,1364642366287462414),(1200,13872496542762679066649),(1201,1288079525166710806),(1202,12507342888122402275394),(1203,1139543212648366288),(1204,914316493377454108),(1205,1139498677192310924),(1206,1843353),(1207,103914385932346),(1208,132505581207753),(1209,16175079584),(1210,963850593868234838),(1211,720660062952030265),(1212,3514721),(1213,3449143),(1214,316941969976585266137389023254),(1215,707150362641645626),(1216,3383643),(1217,2892123),(1218,2842939),(1219,3416379),(1220,2580767),(1221,1134987379708313724),(1222,1008886590141939808),(1223,20771479616325677961960456857401491490),(1224,127008023118026),(1225,28186771550),(1226,14698520730),(1227,3481903),(1228,1396217593001721878),(1229,1414228693312036890),(1230,12654984380961251581974),(1231,1292563883072208918),(1232,2810143),(1233,20106703344301110340738612848971055138),(1234,3383639),(1235,3088727),(1236,2547999),(1237,1121529914053157077),(1238,13960298631),(1239,4722789847626051534862),(1240,3547439),(1241,1117015867252219958),(1242,2892119),(1243,3416445),(1244,38690238422652149052342320),(1245,15906644173),(1246,2580791),(1247,1139547611231699122),(1248,1094504467595583658),(1249,75264598474127206143098926),(1250,3416411),(1251,2842967),(1252,36572035410388215885144078),(1253,118211460276366),(1254,9187528005075795230806),(1255,139104933011688),(1256,136354475286653),(1257,136355549806721),(1258,136354475286582),(1259,1135039057694302232),(1260,132506923581645),(1261,114362498023558),(1262,14631485535),(1263,14698561675),(1264,136354072559711),(1265,13208413754460270542886),(1266,80273610948654),(1267,15034138719),(1268,126458870415455),(1269,8929278097140443013215),(1270,12765709902292852490266),(1271,1117019166458519654),(1272,28411527860064937077555214),(1273,106389641527148872540094481),(1274,132505111175335),(1275,9150670557827942449320),(1276,126454307012635),(1277,576512431497592846),(1278,3481969),(1279,127008023117870),(1280,1117010361842343982),(1281,9298167939323382202461),(1282,40380168719787587440071051389103030318),(1283,129206173802669),(1284,1135039063399211180),(1285,1080987070167130256),(1286,127007552815239),(1287,94905289007684416478355482),(1288,136351858401432),(1289,3449203),(1290,6494024117452704669832),(1291,3383667),(1292,132506721845357),(1293,118211459793031),(1294,986406530189934742),(1295,1035947767102824487),(1296,35063091961344752762634262),(1297,13288718417),(1298,316950433453554850310979813432),(1299,1400645325454360590),(1300,32039338462675541940060166),(1301,2028404384168011861222355525255174),(1302,13873000952519625441336),(1303,11326598117525976858630),(1304,3416435),(1305,11142315338119445266446),(1306,114359343890567),(1307,14020628948305098670140),(1308,13651153631026661179442),(1309,132505110683753),(1310,136347495784491),(1311,2028466291749516060052333485178886),(1312,133605092409491),(1313,133605361377430),(1314,11142297321521912561678),(1315,3121467),(1316,129207314727054),(1317,129207784038539),(1318,113643491664804369251631160),(1319,1139543212648317098),(1320,129207650312287),(1321,16980476021),(1322,16980541501),(1323,16979501117),(1324,139104597450987),(1325,123155503636504),(1326,15033163830),(1327,13651108582383788974135),(1328,12507342870528068485154),(1329,916185046192895401651203825762),(1330,15033163822),(1331,128657893703775),(1332,32644945174212514352021530),(1333,16980476085),(1334,11585073225236054728730),(1335,32644945066126123295129626),(1336,3416427),(1337,2974007),(1338,1103514963975757970),(1339,6235720152578331345032),(1340,16980082797),(1341,1396163716999209010),(1342,247615211787412703327658983467),(1343,1974497),(1344,129207314825370),(1345,139104932765884),(1346,114852675792884724251983932),(1347,127007553298574),(1348,123709488193686),(1349,1094495120404332698),(1350,111225898334040836727767088),(1351,3449191),(1352,127008023068814),(1353,73450176294640985030639649),(1354,120410751983816),(1355,9150670557827942711496),(1356,118211594502279),(1357,986406529518493846),(1358,132506990682288),(1359,1135044011537268948),(1360,118211594559691),(1361,31435871654542306642804758),(1362,644085121766653974),(1363,16711614569),(1364,1121530463741853896),(1365,923349533840162862),(1366,9298240006267967512778),(1367,132506252296390),(1368,133605361361050),(1369,16712106153),(1370,9664118799),(1371,9335151513212882141387),(1372,316941969976585270535435534358),(1373,1139547611030405333),(1374,2842911),(1375,38690238458685344117882936),(1376,4722803383716721393696),(1377,15101173963),(1378,563003285842837578),(1379,127007620407462),(1380,1099011915513651410),(1381,1292566082363932698),(1382,139104597024941),(1383,28411823044005510519111694),(1384,1414180314733232170),(1385,503678057627796674783938580335646133010491),(1386,132506990739625),(1387,8670906543640063033390),(1388,109412682498185),(1389,109413823348873),(1390,1121528813870252208),(1391,8486488679886492377288),(1392,986404330830782510),(1393,10551960980964577091606),(1394,702645114417455128),(1395,133605831123122),(1396,13959913611),(1397,129207314808878),(1398,1843357),(1399,626470808561476752184499142865),(1400,139103993348301),(1401,111225898279994892151955529),(1402,4929157910775955064663946444521505),(1403,14430126151),(1404,139104664518837),(1405,1292563883072307222),(1406,133055538454729),(1407,1121529914053189863),(1408,4239340549133175703875514645757998),(1409,13208413754460270772294),(1410,9187573055373639852232),(1411,1035945575999684808),(1412,75264598474127207351058478),(1413,4722789871266356789270),(1414,27918336094),(1415,38690238350587407785787421),(1416,5838848023),(1417,1288114711417962528),(1418,111063963197575),(1419,25569525854),(1420,4722929496601989464156),(1421,1053962173532438726),(1422,139104933011692),(1423,136904701657257),(1424,55616491349509745386070151),(1425,15200693646216236204092),(1426,136905574195431),(1427,594280736814521845436060844078),(1428,1843385),(1429,9298244509318241714380),(1430,28455207006),(1431,24764219486),(1432,1121530463809020113),(1433,1049465721200443559),(1434,14630510638),(1435,4722789853673566847002),(1436,1085464823485284385),(1437,10551960998557702684694),(1438,594280736814521855331665641518),(1439,24361566302),(1440,1950088878576943126),(1441,14430126215),(1442,1085482415671328801),(1443,7711315536895518933080),(1444,114362498211975),(1445,1896072624640639046),(1446,1139544862251368652),(1447,1843412),(1448,4722875449008146071632),(1449,127008761315526),(1450,12765570287955624935483),(1451,594281945740359474463745065006),(1452,12685041810),(1453,1121529913046376658),(1454,1121529913046393045),(1455,9298276039463033012434),(1456,1040440925128572974),(1457,576512431497625614),(1458,13318999627365622546498),(1459,9335146994218279608473),(1460,282281160218219458583758716934),(1461,963879730254905390),(1462,576512431497625622),(1463,326709290145427786773671837932463720112174),(1464,98967590600750),(1465,134156727500883),(1466,76171255940846431783051478),(1467,12617996333166656897070),(1468,133606435152087),(1469,14698102867),(1470,914310998302703662),(1471,15772377242),(1472,968389379008577582),(1473,133605361377326),(1474,120410953392174),(1475,1288114715176452128),(1476,10551960996359283408910),(1477,1139498677192310932),(1478,58491163645496289358411018971757805614),(1479,1288112516153196576),(1480,16712007841),(1482,1139547610694721582),(1483,252561531298705554139634548742),(1484,16712106145),(1485,9335174029561348849864),(1486,64080005226082965445083276),(1487,968389378673074311),(1488,846849518089057878094811643976),(1489,1139544852653260833),(1490,14430027859),(1491,1139540454606749729),(1492,76473450403166248522981422),(1493,901329760961728956335557017674),(1494,16980476061),(1495,139104395829405),(1496,76473450344560079470813230),(1497,16980541597),(1498,1139544310079357085),(1499,1094503916497420334),(1500,9335147008513407738067),(1501,16979828845),(1502,8744743095268956921902),(1504,12766061181414587195474),(1505,13959807051),(1506,8597011493599558443158),(1507,13466573562360965169186),(1508,72846377854950238275641390),(1509,532374064919642618781915357230),(1511,931042135440921994812029796393),(1512,103367400751576146292432942),(1513,1089990971021230278),(1514,1089998118048161993),(1515,1085494518957662409),(1516,11275657367),(1517,9187573052624927908041),(1518,132506990485680),(1519,11879669898),(1520,132506722107537),(1521,76171477315286115515269330),(1522,1094504467595583690),(1523,7627107077052457967525339046019156),(1524,1139544311555875029),(1525,16979828853),(1526,1139544311555596466),(1527,8043343419422603296814),(1528,16980541621),(1529,61483731676373657192992461322138886190),(1531,8966176086141596475438),(1533,916177787583101432530488442964),(1534,1085496717980950733),(1535,8080642289265879859246),(1536,851274898848587915),(1538,1288112512864354330),(1539,33615965075103633936962293803352315611877976113218),(1540,14429634631),(1541,1630361895557636173),(1542,1085470876638642321),(1543,9335137981513681190945),(1545,76171292834334579537698862),(1546,503637179181652529255754080857739783372866),(1547,11879637126),(1549,16443138194),(1550,133605830836341),(1551,127008761258150),(1552,127008022642823),(1554,1089991520709935306),(1555,4722929496601049923644),(1556,132506252378272),(1557,94909679945351480543248443),(1558,930969599633468180381940777009),(1560,15053056623988175429650),(1561,111225898334040836526440525),(1562,114362766680203),(1563,1139547611298930734),(1564,9298244509318174605513),(1565,14429085719),(1566,13651576987533643243570),(1567,14698102859),(1569,64079857652130375701569672),(1570,856740953314108936859907522586),(1572,41376906922374383238369836852895678510),(1573,136901613174808),(1574,127008023060630),(1575,16712106041),(1577,136904768807138),(1578,114852675792889122835365948),(1579,1121528814004502732),(1580,9298280542513911201996),(1581,1139539913509396682),(1582,1121523315976511686),(1584,8892389116998885998797),(1586,1139544861915447469),(1587,16712007833),(1588,1139539912569716924),(1589,136905372786914),(1590,16711360617),(1591,136896244465688),(1592,120410617389203),(1593,8080642290915147300910),(1594,1139539913509396685),(1595,911199133143398925241626001454),(1596,1135044011537080521),(1597,4722888963654916227154),(1598,911193692718942731579859763280),(1599,1612416766616059942),(1600,1135041812513849533),(1601,76473228839516006880337966),(1602,129206240772267),(1603,16712007849),(1604,6789163015433339715729),(1605,9335174032305966874670),(1606,921139219441970303187357958226),(1607,9335137998015416770772),(1608,1139514620849135662),(1609,276899940508696327518024208211173748053474071068131334),(1610,66196621660710223076507681),(1611,7140004938915669703168771859611694),(1613,76473560858391335515414574),(1614,8892398109351713505326),(1616,134705946779861),(1617,10551960978765553811481),(1618,130306826453197),(1621,53199119357155448965939336),(1622,1139544862318100653),(1623,15101198481),(1624,10551960998557702684686),(1625,10552181676591731294240),(1626,1022601340060746334840560476242),(1627,129207784571019),(1628,73148092724474032877084718),(1629,1085497818096500936),(1630,136904768422005),(1631,6937292252347705901721620409147424),(1632,13577853074278777233516),(1633,127558852821207),(1635,8966176092742961651758),(1636,133055605555405),(1637,76473745663677920228073518),(1638,73450914551747043317071918),(1639,12765709902292852490299),(1640,15906201738),(1642,56627936157703),(1643,13208386729564038815814),(1644,1468229558448218127),(1645,905332936307458094),(1646,76473745659174319526904010),(1648,136903493353653),(1650,111063963148427),(1651,262473514573386303199385239562),(1652,134704336044232),(1653,1139547611365736648),(1654,16712106137),(1655,76473745659173770844922070),(1657,8966104024149444911150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208577,get4 s2208577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cac2f8820f1939 0x2c9431185b30b72 0xef464b420f8a66 0x173a5c9c345160e) (w 0x2c1c3f483ab0852 0x2efe33983470bde 0x13cc489871f1726 0x24045a38707041e)) (q (w 0x1c1e0498055108a 0x279429e83a70f19 0x2edc219892b1612 0x24065db84250a0a) (w 0x153c206842f17dd 0xd345c7850708de 0x107a2a7c3d107aa 0x279424c80bf0886))) (q (q (w 0xe2c1cb839b1086 0x159c2d9851b0a9e 0x211c26c8373106a 0x24ac22b85bb107e) (w 0x1a2c48987890e3e 0x264c547893b0e4e 0x240442585e71092 0x1ea205fc3ad10a2)) (q (w 0x24ac05f81a115ea 0x107e5ae8672817f 0x24042798853017e 0x107a05fc8510bce) (w 0x240427980bf07da 0x198205fc8510bce 0x142c41d815103d6 0x16cc20b84590a36)))) (q (q (q (w 0xe2c1de8499093a 0x2b7c58386f11086 0x20fc4238345075a 0x210423a8479100e) (w 0x1c9c5478bbf1092 0x83c279893b1326 0x7ae42880bf1386 0x33b2107c0c70ca9)) (q (w 0xfb41f9834b0bde 0x210423e87cb03d6 0x1544228707017e 0x30da05fc09310a2) (w 0x15442880bf0bda 0xac28c40bf8126 0x109426041eb93ca 0x44c4b1441f8696))) (q (q (w 0x179e58889628a9f 0x210a383cb13094d 0x179e41e87070bce 0x1ca44ff84250a09) (w 0x24061ab8b1a906b 0xe6420f49c3868a 0x2df41e8478d8f1a 0xfcc1ab892b07ae)) (q (w 0x1e365db84330f1a 0x42402483ad0dcd 0xb544f2834b0036 0xa24070842505a6) (w 0x183c2e885cf1076 0x2a5c2b386310bb2 0x1824403883f108e 0x2c344db899312f6))))) (q (q (q (q (w 0x121c24183db1256 0x1c7c27984d709b2 0x6e41a878d1226 0xf54307c3bd1025) (w 0x1ea41fd8a93152e 0x20d4304801b0342 0x2c6a00dc8530f1a 0xd141f9835711da)) (q (w 0xf5a00dc78d0036 0xd2c666842d03d6 0x130427889d9196e 0x2c0405281eb952e) (w 0x280442084c1081a 0x24cc2f3478d8c12 0x32fa2f3c4d70e56 0x32d44218429152a))) (q (q (w 0x24cc4d285e7081a 0x179e26b872b0e3e 0x164c0ab82531239 0x1fac1de80e91636) (w 0x1c44142819b0b6e 0x1192409c3d707a2 0xd3438f89a50226 0x173c4db890e91db)) (q (w 0x119428785670e12 0xd345888be1192e 0x6843d4885311da 0xc1c19a48ed9076) (w 0x159c30b863705b6 0x2f841428c970a36 0x26944db87230ef2 0x103423087090e16)))) (q (q (q (w 0x1f2c409834d11da 0x6540d0819f0f52 0x182450088410bce 0x2a5a2f3c8530f1a) (w 0x18242f38b070c1e 0x14dc56a45e78f1a 0x4fc5bd88428c1f 0x16bc41e854f08c6)) (q (w 0x1cac499883b1622 0x1354391c71f134a 0xfec3d481a107b6 0x182450088410bce) (w 0x2c444a181908bcf 0x63c05388428f1b 0xf5c1e880850746 0x24cc1f9878c814f))) (q (q (w 0x135c38f89a50e56 0x179c3048a011082 0x2af40c948138036 0x20f4476c153093a) (w 0xe2c1d188431622 0x243e1eb83d1010a 0x243c1bf8b3912b9 0x2c6a487c3f3068e)) (q (w 0xdfc5af83d719e6 0x242c4878b2b09e6 0x67c3d487cb0086 0xfcc1a383450342) (w 0x6c42085e71026 0x18240498055108a 0x32cc421401b817e 0x24cc5c78473085e)))))) (q (q (q (q (q (w 0x18c48884d70e56 0xd2a239c3d707a2 0x179e2c384f317d2 0x11cc1b08a97014a) (w 0x1ca427944738c12 0xd2c20f842517d2 0x7aa20fc47307da 0x1c8c26b41eb8af6)) (q (w 0x182420f88411402 0x1c44219846c883f 0x179c54b447387ae 0xfec0f5847306c2) (w 0x20c46078b1a8bcf 0x2f22391c3fb07ae 0x16cc2db8a970bea 0x204e1fd8587122e))) (q (q (w 0x2dc4485c2b90c7d 0x16cc2dc85890506 0x17cc2e985cf0a1e 0xf544e28bc0921f) (w 0x118438888430e12 0x1c26206842d0852 0x1c242e7890f09e5 0xd34409834b0be6)) (q (w 0x179c4208a010e46 0x1f2c3d483fb03d6 0x182420f819f0342 0x24cc5c7847083d7) (w 0x18c48884d70e56 0xfcc1ab83d707a2 0xa7c2e9441f83d6 0xac5b889e50bea)))) (q (q (q (w 0x16cc28b858913ea 0x26943c645e78a6a 0x135c395871f1266 0x182420f88411402) (w 0x2f7220fc1eb07e6 0x20c458d82850af6 0x1c261f9834507ae 0x1ea4384837f17c1)) (q (w 0x7ac1f9841f0342 0x211404980bf0036 0xfb4339401b80aa 0x24e375877280ab) (w 0x27f42aa8af314f9 0x2c345968b5714e2 0x15a441f884709d2 0x27ea05fc84b109a))) (q (q (w 0x264c385846519b2 0x155c027818e83d7 0x7aa20fc229029e 0x1bc440b869504e6) (w 0x12ec25c84cd07c6 0x9ce2998cc283d7 0xe5c283851b1655 0x1c261eb83d5069a)) (q (w 0x1c8e30883db0ef9 0x330c28c85371795 0x16142c7477d86c2 0xf640148c2109ea) (w 0xe8c2548bff06c6 0xbc639834a8b0b 0x27fc23885190706 0x21241b08cc3170a))))) (q (q (q (q (w 0x12e42c284f7017e 0x210c25e87eb0976 0x211400d88530962 0xd941ec458f909e) (w 0x56450589e50e22 0x12a461284f501be 0x2bac49383a316ea 0x7ac20f883c9027)) (q (w 0x201c41f884709b6 0x1c7c2b488450036 0x29c449d868b1226 0x312450041eb961a) (w 0x15a442481eb099a 0x2104409884b017e 0x12ec25c884d0b1e 0x12f43f584b11086))) (q (q (w 0x214c42788450036 0x24cc4d2894083d7 0x211426d872b0e3e 0x8c220fcaeb07b6) (w 0x13d42ae85650afe 0x210420f8a01164a 0xd2c0ac84231942 0xe8c1f683f30952)) (q (w 0x12f43f58aeb124e 0x211400d84b11086 0x2ccc2ed87228b1f 0x9cc28c851b10a2) (w 0x19ca391c3611986 0x12a425383970846 0x1c24042818f027e 0x2fec1ba8964921f)))) (q (q (q (w 0x243c42885db0c22 0x28c454784db07b6 0x264c38f87790d16 0x13a4489893b161a) (w 0x20fc42387231092 0x12c442184bb0972 0x212c42988450036 0x1df442847239082)) (q (w 0x2e1402a427384e6 0x121c60a4055921e 0x2a3c02a88510bb6 0x2c344c9868b1462) (w 0x9cc42484e91276 0x20fc42388410e46 0x12c442184bb0972 0x212c42988450036))) (q (q (w 0x9ce27b8c6a80ab 0x136c30883750a59 0x129a296c71f0ef2 0xd9420689df0e82) (w 0x185428d851117e6 0x10ac25347238c22 0xd2c0c789e5027e 0x146429a80850056)) (q (w 0x31c23a0c51107ae 0xd9423089e5081a 0xe941cb8741069a 0x25e426d83db197e) (w 0x12f43f587230f06 0x269434184b11086 0x14042ed852d142e 0x6c25c84bb0b2e))))))) (q (q (q (q (q (q (w 0x2144423883f108a 0x163c27b805504e6 0x9ce42781eb10a6 0x141c32a8375102d) (w 0x63c088845f009a 0x1034253813f16da 0x18a42e185c10196 0x32fc1c585590aa6)) (q (w 0x28c454784db07b6 0x1c7c345870f14e2 0x244c49d8b0d1326 0x211c139884909d2) (w 0x12ec25c8807107e 0x211400d84b11086 0x163c27b80551096 0x32e42781eb10a6))) (q (q (w 0x83a139c5330065 0x171c4fd8b6d0096 0x7fc22c845d06a2 0x2c344c98a31151e) (w 0x1d0c635884909d2 0x280423c88170dd6 0x15422b80cb08f6 0x165c2c7884b09ee)) (q (w 0x201c41f884703d6 0x211400d84bb0972 0x2e0c02ac853109e 0x6c42984b11086) (w 0x10d463840cb908a 0x14d45a4851683d7 0x27941a5836507e6 0x129c1d283970852)))) (q (q (q (w 0x1034383420f8952 0x24ec345870f16ee 0x12c442180cb1082 0x116600d884510a6) (w 0x15a43ac8c7718cd 0x19cc1a5884d1226 0xe8c1cb84291096 0x117642984a9094e)) (q (w 0xc14181830b0535 0x42c0c78661009a 0x2db434589870226 0x4435c893b161a) (w 0x4fc0ac883d13ca 0x11f437887cb08ba 0x11642668a0108f2 0x16ec065884103d6))) (q (q (w 0x12ec42187eb00aa 0x214c25884bd0972 0x2114403883f108e 0x3ec59d40558036) (w 0xd84395893308e2 0x32cc1eb40cb9086 0x11c406d872888b3 0x32c420445d86c2)) (q (w 0x21449e8cb08197 0x32c26d83db07ae 0x2114421884106c2 0x16d410485168197) (w 0x15ec3208c910a6e 0x2b5c3888a1a88bf 0x2cf42ec84548a5b 0x109c0778b9510a2))))) (q (q (q (q (w 0xf5c1cc83570696 0x1542968cb307aa 0x1a2c00d84b30fd6 0x1ea426d83db1276) (w 0x2134489871f13e6 0x7c28340ef908a 0x154c649859b0a12 0x13a45b78c8d0922)) (q (w 0x24ec39388490c4e 0x2a3c5868a3114e2 0xf8c37587731326 0x12b441f8847109a) (w 0x109e00d8845095e 0x136c21380ef1095 0x211402a89130e3e 0x32142af40ef9082))) (q (q (w 0x15ec64184278aba 0x106c00f86608b1f 0x8a428485070eaa 0x20f428d857915a6) (w 0x154c2ac85b30476 0xf4458d838b0b0e 0x12bc3138807107e 0x212c27485971086)) (q (w 0x12543c383d48453 0x16cc2b385530716 0x8a41a685070a36 0x28c454784db07b6) (w 0x1c7c345872714e2 0x244c49d8b0d1326 0x3bc2c7884b09d2 0x213c065884909ea)))) (q (q (q (w 0x6c02a88451086 0x21441d389108197 0x117c3c78b9507b2 0x21141b089ff17a6) (w 0x13342438c0681df 0x2bbc1cc8cdc88bf 0x21445ca8afd0696 0x2134489875908be)) (q (w 0x3bc42484f50b1e 0x189c41f88470a9a 0x210c25987eb095a 0x2f62077c01b108a) (w 0x14642888471041a 0x3354649445f86c2 0x186c2ec85c10922 0x1434428851b06ee))) (q (q (w 0x6c4228b270a0e 0x29c449d872709d2 0x264c5478b0d1462 0x2e9464646739092) (w 0xd4c00f85090a3a 0x205c37586950ee6 0x2134339834d06de 0x154313883f108e)) (q (w 0x211400d84ad095e 0x2c3451884e91082 0x19ce4248993151e 0x17e45598b310c85) (w 0x6440458c928c87 0x11c407d8c05092a 0xd2c3218851090e 0xfec1f683f30f52)))))) (q (q (q (q (q (w 0x210c25987eb0452 0x2eaa045c84b09d2 0x7fc30585c10922 0xddc37587430ea6) (w 0x165c045834d0a0e 0x29c45188a8f0ce6 0x2c344c9868b0e4e 0x117c42484e91276)) (q (w 0x32c077884b09ee 0x189c41f88471082 0x213c25684af00aa 0x22e422801b1086) (w 0x2e82065c7790c21 0x1db2077c8170d2a 0xd3422c41ff8e1e 0x1c3c26d846107b6))) (q (q (w 0x244c49d871f0d16 0x213c0458415108a 0x16245b842299086 0x326c1a586410bfe) (w 0x1fac29b85351922 0xbcc31144598966 0x322c64d42f38a76 0x29e42d1445f9906)) (q (w 0x146c42689130eb2 0x117c27b8c530a66 0x12cc3f582f31922 0x15da22fc8450036) (w 0x2134489871f0eb2 0x1542a68c830b1e 0x3232248c01b108a 0x212c2748b0d1462)))) (q (q (q (w 0x117c42484f50922 0x11f437587cb0ee6 0x133423d8a0108f2 0x22c22b84150452) (w 0x211c42184af095a 0x189c00d8845107e 0x3082045c84f00aa 0xf6402f89e50052)) (q (w 0x249c1d184310952 0x17c1ec422986c2 0xbc1cb899513ca 0x2e1422e84710696) (w 0x330c28c8b330706 0x22c1b0822909ee 0x30945ca8a008453 0x22c42283a3083e))) (q (q (w 0x117e114884100aa 0x1e32248c35918b9 0x1a2c38784db07b6 0x2114489893b0e3e) (w 0x28022bbc2291082 0x8a422f857719de 0x8a60458055108a 0x146c2cd85b31099)) (q (w 0xf5c2b3834d0a0e 0x136c5c3855307b6 0x1c7c3458a71151e 0x244c49d8b0d1326) (w 0x249c1c5884b09d2 0x22c42284a3094e 0x117e42782291092 0x2b822bbc3a318b5))))) (q (q (q (q (w 0x28c426d8a6307b6 0x244c586871f14e2 0x21142bb884b09d2 0x212427a808b00aa) (w 0x117e22f884f0452 0x13d402a85770115 0x11f463745778452 0xd344208a010a0e)) (q (w 0x2b8457483d71702 0x277c5c0464389d2 0x1ae61e0834a8ce7 0xf642ec837d0c76) (w 0x19cc20684a10b82 0x116c5b64673970a 0x11e43758773191a 0x190c339884108f6))) (q (q (w 0x189c422883f108e 0x264c547845f0892 0x298c5c3813f1816 0x28c402a84e914e2) (w 0x24ec345801b161a 0x8a442485771096 0x1be2045c08b109e 0x331c1eb42299996)) (q (w 0xf8c0778cb3081a 0x1a2c38784db07b6 0x211c489893b0e3e 0x140425684af107e) (w 0x22c278858f109a 0x3be422801b00aa 0xaf4288820d16e1 0x175c2e78359183e)))) (q (q (q (w 0x29222fc4f10982 0x12462788b1d0922 0x163c11480ef1081 0x2114421801b09e2) (w 0x163a077c0550116 0x1ea41f4884d1772 0xf6c5db84330a5a 0x17b450288508a5b)) (q (w 0xf541eb8ab7069a 0xf6c02a808b1966 0x32422bbc84509b6 0x15ec32085b30a82) (w 0x15404584c10aee 0xf6c00d84b30fd6 0x29a321c84509b6 0x190c2068461069a))) (q (q (w 0x136c1ed852d1082 0x24ec38f868b0e1e 0x22c422801b1226 0xfcc4b340a780aa) (w 0x172464884c10a82 0x163c2bd8a590c82 0x29a260c4b30fd6 0x154a053c84301de)) (q (w 0xf540ed838b1776 0xf8c40b8cb30d26 0x25e453884db07b6 0x213449d8b0d0d16) (w 0x22c2dd883f108e 0x1fac25684af00aa 0x212c422801b0966 0x2c6c1ac8bb481df)))))))) (q (q (q (q (q (q (q (w 0x3bc5d884b30fd6 0x210c04580a70a02 0x14b6422801b00aa 0x2ec429683f31769) (w 0x154045850101de 0x6c42184b30fd6 0xf42077c0a7108a 0x2aac1a5452d877a)) (q (w 0x2fa4219835706c6 0xf541a684611082 0x15dc2068cb307ae 0x136c1ed80550116) (w 0x2c7454b4577908a 0x270c2c7c34b0b0e 0xeaa321c4f317d2 0x2c1c2c787e90692))) (q (q (w 0x1e34420458f8c86 0x136c1ed85770c86 0x24ec345870f12f2 0x15404580ef09e6) (w 0x29e42180a7108a 0x17642f68b3d10a1 0x12441148a0081df 0x18ec0ea85908453)) (q (w 0x2b1c66185c903e6 0xeac1a580030706 0xf62248c4250776 0x11c407d8491154a) (w 0x8a41b089ff0e52 0x211402a808b014e 0x17b45598c9a8453 0x280441a82288923)))) (q (q (q (w 0x15404588430922 0x8a642280a70036 0x244c3ac8bbb0b45 0x1fac02a884d0a3a) (w 0x211442484cd0966 0x141432145778036 0x1f2c5b385770982 0x2144500848b0452)) (q (w 0x1fac04580550922 0x211400d88430966 0x2e0c04540a7814e 0x2ef46524229814e) (w 0x18fc1288591132a 0x1e6c2f68b1d0923 0x1e6c248863a8aef 0x265457084a28923))) (q (q (w 0x24f45c34643872e 0x1ea43888435094e 0xd641eb891913e6 0x22c42286430696) (w 0xf6c48d4673814e 0x213424885f30ce6 0x29c0458055108a 0x174c06e8b588923)) (q (w 0xfcc5704673894e 0x10a421a834b041e 0x18ec31f85870ce6 0xe942e485e6841f) (w 0x14d41e883d70a22 0x17cc321834b06b2 0x124410785f30a0a 0x83e04580a700aa))))) (q (q (q (q (w 0x28042f68b250aed 0x22c02a8845041e 0x2d62107c229014e 0x18fc2e785d1086a) (w 0x154045841f09e6 0x83c05382291082 0x29c10780ee814f 0x1e32107c0550116)) (q (w 0x210449d868b0e1e 0x17cc10785050452 0x29e0458055014e 0x187a107c35b07ad) (w 0x280423e85ed1896 0x1b9441e441f9082 0xa242c88995027e 0x18fc2e8830704a2))) (q (q (w 0x107c05344918c76 0x211402a808b0452 0x22e1b08c9480ab 0x146c0458b6b0a21) (w 0x15a448987590b46 0x212c26884cf109a 0x6c258884315d6 0x31c2053c84500aa)) (q (w 0x2794114c34b0856 0x1ea465c83a5072e 0x22c5a981a106ca 0x29c61c8aeb09ee) (w 0x12f43f58aeb09ee 0x214c258884300aa 0x204a045c8450036 0x1cd442040a78b0a)))) (q (q (q (w 0x146c2888cc3069a 0x15a448987590b46 0x20ec053884b09ee 0x1fac02a84d1099e) (w 0x6c2588843097a 0x107e4268853108a 0x1c442a98157187d 0x29c42db87090ace)) (q (w 0x264c5868b39151e 0x212c42480bf09d2 0x12ec25c8aeb0116 0x1fac0d087a9109e) (w 0x214c2588843097a 0x22e42280550036 0x107c42480a7017d 0x6843d4808b07f6))) (q (q (w 0x210c25d84b900aa 0x214c25e87eb0962 0x22e42788450036 0xf541eb83a516c1) (w 0x1d642738c7c814f 0xe2c1e4891316ae 0xfd41a584290946 0x1ea438880a707de)) (q (w 0x7ac02a84d10342 0x212c2b484bd0fd6 0x6c25888431826 0x214c426808b108a) (w 0x107e388875e817f 0x107c0538b45017d 0x12f43f5808b03d6 0x6c42984b11086)))))) (q (q (q (q (q (w 0x4da05fc84500aa 0x9c018834b01e6 0xe941cb89e506b6 0x1f2c0ca83d507ae) (w 0x22c0f5841f033e 0x12c442184bd0fd6 0x211402a801b10a6 0x8dc359827486b7)) (q (w 0x2bcc2ab85210de2 0x1d6453885a30b4e 0x128c1c58913161a 0x212c1a585690852) (w 0x1ea45fb83ef07ea 0x12e4268883f108e 0x22c0f580550976 0x12c442184bd0fd6))) (q (q (w 0xd6c00d884510a6 0x211402a81a1109a 0x2ea05fc0bf1092 0x279401382759672) (w 0xfec1ea83d7074a 0x6843d48195017e 0x1fac04581eb083e 0x214c2588843097a)) (q (w 0x22e42280550036 0x58205fc41508c5 0xc7c0bb817d00e2 0x6540cf87cb01e6) (w 0x2d41088c9086b7 0x1c40bc841f8172 0x1054230457795d2 0xefc20f86408b0b)))) (q (q (q (w 0x2794404834b077a 0x1614420835706c6 0xf541eb834d0aee 0x35c0508136883f) (w 0x3a418f8b8d02fa 0x67c3e5841f0e22 0x1fac26884cf032a 0x154045801b0966)) (q (w 0x24ec4bc870f108a 0x1f2c404835a883f 0x2f44420435b833e 0x1c3c02a84cf06b6) (w 0xfbc1fa834b1276 0x211425987eb083e 0x210c427801b0116 0x211402a875f06b7))) (q (q (w 0xfd45b3834a883f 0x11ce1b0847307de 0x133c1eb834d0f39 0x67c3e584731082) (w 0x6c045884500aa 0x294191859088e7 0xd2c2f9863b0c7e 0x1642052c3ef07ea)) (q (w 0x37c1e2825308be 0xc7c320817702fa 0x1f2c239871101d2 0x29402a8195033e) (w 0x22c42284b30fd6 0x3bc5d9445f8036 0x12cc3f584cf08be 0x22c42280550036))))) (q (q (q (q (w 0x210c02a841f0ebe 0x11642c7441f908a 0x2ea458d8be106fe 0x1ea41fd835b0982) (w 0x154421841f0342 0xd6e04588450036 0xf5c1ac8229014d 0x2e6c0ab8cda8453)) (q (w 0x284c538885114c6 0x13a44c98b0d164e 0x212c1a682291092 0x2bac32183d70aee) (w 0x22c1ad8055032a 0x32841298590883f 0xc7c5d38ba302fa 0x1f2c1a580f3032a))) (q (q (w 0x107c1f783f5033e 0x211402a808b06b6 0x55c0748b8a883f 0x65420f84598e22) (w 0x1540cf87cb0116 0x124220fc84506b6 0x29c5fb84f301de 0x213c0f58831014a)) (q (w 0x66c3f584cf083e 0x6c02a808b06b6 0x28ec2a9401b908a 0x2c345478a710a0e) (w 0xd3442484e91326 0xf541eb82290716 0x1162052caeb1096 0x1fac0cf87cb032a)))) (q (q (q (w 0xec13a40a78336 0x29442781eb13ca 0xfec32180a70aee 0x67c3e581950036) (w 0x22c1ad819b0fd6 0x21143af884500aa 0xc5c0b9401b80aa 0x6c0738b4e80ab)) (q (w 0x22e1ab846a8037 0x187a052c9250c2d 0x161c67540a78bf6 0x14fc2df86410c7e) (w 0x17ec31240e78a7a 0x1624140871716e2 0x214407385b30b72 0x214c329884d0ca2))) (q (q (w 0x40c56740e78c9a 0x8a62fa863e81df 0xc0a13ac5f50c79 0x162438b435b8cd6) (w 0xd2c2fc8c36883f 0x21121f9c3ed07e6 0xfcc429445989ba 0x194c32680e7109a)) (q (w 0x2e6a1f9c45901cf 0x21343258853172a 0xfac0af83f107ee 0x39e073884507e6) (w 0x194432787851089 0x6e00d80e710a2 0x263a073c4e70a11 0x2021f9c5e50bc6))))))) (q (q (q (q (q (q (w 0x52424d4459877e 0xbc06d81c088bf 0x216c1d1886288e7 0x13062b188628923) (w 0x263a2a9c4f10ac9 0xf522bbc5290a56 0x53c330458f87f6 0x54432f45b38296)) (q (w 0x86431145bf829a 0x20322f3cad915b6 0x305a312c00d0016 0x1c312402b8056) (w 0x190e0278a288c4b 0x19ce25480df0945 0x1382049c09317cd 0xc5c31246b387f2))) (q (q (w 0x3440be46f98636 0x93432040d182f2 0x13c43c547078492 0x182c318470997ca) (w 0x5dc12780808c17 0x2ba4406424f82ea 0xbb4312463181ae 0xd641a5471185d2)) (q (w 0x10c406b846e8e2f 0x2992391c9e71296 0x2641ea4741844a 0x73e18881ce8e87) (w 0xc445078a471509 0xd8c04b83d68ebf 0x1df623589e68edb 0x32da3c1c2950b85)))) (q (q (q (w 0xd5c40f834b0782 0x29442ae89e706c6 0x1e1e2b385a68f0b 0x1e2e235847308e1) (w 0x199e16b86670a19 0x207c4a58723094d 0x1c8e4f3877d06c6 0x1c8e39189df1295)) (q (w 0x12a2355c6ab04c5 0x89449c477d874a 0x17c254478d951a 0xf64014878f903e) (w 0x1c8c218879b88e2 0x29923cec9e71296 0xc0a0e7c569039e 0x17043b7866b0e82))) (q (q (w 0x18ec32085d9060e 0x1c8c21788bd081a 0x230426189e71296 0x56443987f7039e) (w 0x299c4f584a9027e 0x27a427a881f0f0a 0x22ec3ce836106c6 0x10bc21883ed0782)) (q (w 0x279c39184230696 0xf520e7c4c31296 0x10c40e7892b0f1e 0x73e4f3894b0e46) (w 0x10c40e783570f35 0x73e4a589e70e46 0xb6c1728623117d 0x171c3b786c705aa))))) (q (q (q (q (w 0x22f42068873052a 0x10c440f894714b6 0xe0c2388a5d01f6 0x1e2c56389e913d6) (w 0x108c1cb834b06ae 0x1c8c21784c3074a 0x73c52889e71296 0x73c1d2881f1256)) (q (w 0x279c4a587230862 0x1c8e06c81c4839f 0x1d062eb8c1b0b9d 0x175a3c2c42f0bad) (w 0x1e3e21785cf057a 0x175a11cc2391455 0x1e3e217878f0542 0x144428c820d03e5))) (q (q (w 0x1e7636983028f37 0x1ea643982251171 0x984369c6d305fd 0x100e20182608fd3) (w 0x1fae2b28cd10ab9 0x1462403c2951021 0xd34286481386c2 0xd761ae834a903f)) (q (w 0x28aa418c3610f35 0x1eb241ac1e903c2 0xa542e2483d84e2 0x17643ad85a49087) (w 0x1d6e311861f0a36 0x125e19b849706a5 0x97a423ca310b89 0xa5416948499362)))) (q (q (q (w 0x21361b084709097 0x213e19e84f91455 0x11c2428c3610a2d 0x79c275485386fe) (w 0x1cde5388736921f 0x992199c3330c3d 0x146c2d246d38da6 0xd144ad89009223)) (q (w 0x245e0f388b69203 0xbfa48cc37f07ad 0x73a48ec28b0616 0x13a42e1492589be) (w 0x173c07087a69273 0x25062f687a78ba2 0x250e2af83bd0ac9 0x1ffa48bc91710b9))) (q (q (w 0x135a4a5c87b0286 0x15fc2af4965897a 0x26960898ace931f 0x191a310c3830c41) (w 0x1c379476b8ed6 0x1c40849c38016 0x255a4f2c00d0016 0x164a4f3c5d115ce)) (q (w 0x27a62da85b90782 0x144a4f5c4f10a31 0x190430049ff89e2 0x12c425988049403) (w 0x22c424587d4940b 0x28ee42985489437 0x1fba528c1a30b71 0x16d252dc8730966)))))) (q (q (q (q (q (w 0x1ccc0ed4a5d8af6 0x1a532c66314c7 0x22ca533c2eb05de 0x29f650287f5097a) (w 0x2182546c5ed0c79 0xf0c0414a9389d2 0x2dca552c0b30176 0x29f45014aab8bb2)) (q (w 0xffc202834a9407 0xde4009803887ff 0xde628e85a48027 0x144c288837d13e9) (w 0x10c09b44058a82 0x82c10483348a23 0x15ec57c8a5893eb 0x2ade29985b494fb))) (q (q (w 0x171a567c06702b5 0xf6c3344ad39426 0x2b6e29f8c8695af 0x1872570c2eb0c3d) (w 0x101c1a54aeb85de 0x192c2b48b50880f 0x2bd6112855495df 0x2be60ea854b0065)) (q (w 0xca57ec0090541 0x13c44a04b018412 0x2c4626e81ce9613 0x2c4e2be85350695) (w 0x17a235ac6b50cb9 0x19c0b04b278eea 0x230432888ea9663 0x248c59649d193a2)))) (q (q (q (w 0xe0c2a5492389d2 0x11ec24087d69667 0x1f8c23e88be9673 0x122c3e94b399672) (w 0x3841524b3b912a 0x2282152c2bd0b9a 0x18ca2e6cb391676 0x11f43ee466d8cda)) (q (w 0x11f445e4b399172 0x15dc2d34b3b8fc2 0x2cf659689fd0b52 0x190402c83c50101) (w 0x306a5a2c17702fa 0x109423785cf01b2 0x14fc4f44b4795ce 0x2d460cb8ca29693))) (q (q (w 0x299c005800d0e5d 0x188a533c2ef05d6 0x1125a9c46b06fe 0x2ac09e4b578702) (w 0x8c057863096bb 0x2d740b98139027a 0x9ec31240af866a 0xefc1ea46318502)) (q (w 0x2d7e0428ab5016a 0xf5a5b0c5810c81 0x2ad45af827f15b2 0x1fb25afc331010a) (w 0xfbc55a4b6b8286 0x86c11284c096df 0x16a43b289b104c2 0xeec1e0885d0ca6))))) (q (q (q (q (w 0x20ec5b783db09be 0x189413c840a8983 0x13041a585fd09be 0x99c1c185b110ca) (w 0x146c30f88550662 0x130619686230426 0x16a40a189350ec9 0x5f40d083e90fda)) (q (w 0x9e41258ab50f56 0x99c2fe84530c4a 0x5e43f64b738ca6 0x63c5bac13f0286) (w 0x92c2d487651266 0x1eac14381a107d2 0x21943298267156a 0x157c65b82308497))) (q (q (w 0x1d642d2856910c6 0x21ac2ca84f51226 0x194c31285fb0be2 0x9e41254b7790ca) (w 0xd2c29c8b770497 0xca4133886516e6 0x84c28d861f10aa 0x21740e7832d0c46)) (q (w 0x2dce19884c109c6 0x18c429e85fd0695 0xcb4311861f16e6 0x8740a588348bfb) (w 0x984131818f0446 0x2cb449d89970d16 0x21840d0886b0c9a 0x2ad43d582a70bf6)))) (q (q (q (w 0x215c14286310a66 0x20ec133885f1016 0x50c0bb87ec96e7 0x1fb25bbc18f027e) (w 0x4e405780fb15c6 0x17f41948b7716be 0x84c0ec82870592 0x138c0e7885d16e6)) (q (w 0x187c31183310982 0x24f22fec855065a 0x2bc3e64b7d8ca6 0x17f40cd819f0fda) (w 0x764164828716fa 0x2dcc43282130652 0x130427181cf10ba 0xcb430f86230662))) (q (q (w 0x92c31240af90aa 0x73c42e8b73015e 0x146c10984c109c6 0xcb4198861f0c46) (w 0x2dd2057c8550652 0x1a2c04e818f00da 0xfa4036c93b0cf2 0x2763278ab50f56)) (q (w 0x92e13c827f0c49 0x18c443282670139 0x137c42e409d8496 0xca4198809d0983) (w 0x276057886910aa 0x2742fec1a10981 0x27612587ab0662 0x1c3642c870d0f99))))))))) (q (q (q (q (q (q (q (q (w 0x4f25b9c0230089 0x2141ea4b7581e2 0xa242ec82ca96fb 0x5a4180863501c6) (w 0xc443408987136e 0x4e45ae8b729703 0x75c0788b7502fa 0x1d0e4d687429707)) (q (w 0x34407a8a951661 0x2ba43a1845902fa 0x2d7c5b1445983b2 0x4fc0cf80f50696) (w 0x13844ea885d0f9a 0xcc4492809d015e 0x1bc40478660952b 0xf8c07e8101031e))) (q (q (w 0x246c5b68933076a 0x11040cf86471582 0x2a540be807d0696 0x4fc22c828510ca) (w 0x20ec42f880b10ae 0x2e0c3e6848b13aa 0xcb41948925013a 0x21a419884e110ba)) (q (w 0x1e43a14101815e 0x3d41a583bf00fa 0xca4080817702f2 0x1e61988925013a) (w 0x249409c846f0e19 0x283c62284908203 0x1b444c08b7d1366 0x1c8433f818f09ae)))) (q (q (q (w 0xc445c081690d0a 0xb2431f886b097a 0x20ec194832d01c6 0x2bc4ea8925013a) (w 0x21740cd88550286 0x1f3222cc33109c2 0x135c07d848b0272 0x2e043428721031a)) (q (w 0x12460cd8143097a 0x2df449d868b16ed 0x18fc2ff834b077a 0x1164248886b0c82) (w 0xcb403c87ed0336 0x27443488550652 0x13844ea885d124a 0x40203cc0af0662))) (q (q (w 0x16441ab83a3086e 0x2ad45be828507ae 0x6340c780fb010a 0x1e41a3834503b2) (w 0x17d4320819b0286 0x2754248886b0c7e 0x249404e84e110ba 0xcc419680af10d2)) (q (w 0x249449e88550652 0x2bc19884e113aa 0xd5c3b088588203 0x1f3421bc3d7069a) (w 0x16404080a316ba 0x1fb40bb817d027e 0x764194832d0202 0x138442e8925013a))))) (q (q (q (q (w 0x40603c83450662 0x275421b808516c5 0x1f340cf80af00f2 0x27422c87ed01e2) (w 0x138442e8101124a 0x28c10744378662 0x12a402e81d30102 0x4fc0a9817910b6)) (q (w 0x11643f680ed086e 0xca403c83450202 0x249404e81d910aa 0x17fc1a540798662) (w 0x76450483c10c7e 0x40619885fc81db 0x4041fb89d500d9 0xca413387ab050e))) (q (q (w 0x7640eb80af10aa 0xf6c1988925013a 0x2cf4435406d80f2 0xd2c4ea86410882) (w 0xfbc080c86501da 0x1b414283f507f2 0x99c42f880b10ae 0xa9c05788690652)) (q (w 0xf6c1988925013a 0xfe4080406d80f2 0x2ad45b7828507ea 0xa9c03c83db00da) (w 0x2bc4348925013a 0x202c42b83310652 0x4f2036c26710be 0x13ba03cc549070e)))) (q (q (q (w 0x7f4009409d849a 0x2be2638b548027 0x3152080c00d1041 0x192c54241fd8c92) (w 0x10de2648762841f 0x252205fc4c5017d 0x13245c44459898e 0x13860df884e8923)) (q (w 0x1d7a277c33919cd 0x7545a4467f8c96 0x1c86327877a8e1b 0x2b7a3a1c649157d) (w 0x193c5e7475f868a 0x15de27d85768ec3 0x20d21f9c4fd07e5 0x13ec4d147638372))) (q (q (w 0xaee26482ba8ef7 0x1d6a3bfc9d30efd 0x1408e475b8c96 0x194c579411b8236) (w 0x16162628584823b 0x1e32410c4c711d9 0x193c603478d8c96 0x20ee0d7811a906b)) (q (w 0x213e460819b1009 0x23b657386070ba1 0x142249ec029173d 0xd142c9494989d2) (w 0x2a1639984ec9347 0x152254ac51b13d1 0x307c2a545499346 0x147447549a38a26)))))) (q (q (q (q (q (w 0x1a45ef4abf91ae 0x28fa56fc9c117ca 0x250c2ca4a3f869e 0x14744734af38abe) (w 0x147446e4b3191a6 0x343964b3d919e 0x195a5a4c0070016 0x1e1a5aac003074e)) (q (w 0x2fc44a478793fa 0x228a5aec8bd114a 0x17525afc89f0bb6 0x113c23745d58bb2) (w 0x11e1c3804696c7 0x17025b7c3c50105 0x28046564b77882a 0x176c4e14a018b12))) (q (q (w 0x2c006872d1316 0x340e34b7d800e 0x7025c0c0070016 0x113c30241c1801a) (w 0x2e0e28e86128c0b 0x187a5c2c42f1685 0xe0c3114b878bf2 0x7fe0ff85c49713)) (q (w 0x2e2e579824d0abd 0x7f22a4c54913d1 0x18d258bc649162e 0x1e24555c49b1556) (w 0x2e3649d89130e4e 0x2e3e177853b0c45 0x170a5c9c29505a9 0xbac5c0466d8cda)))) (q (q (q (w 0x1f52575c61d15d6 0x343e44b95898e 0x18fa5cfc0070016 0x1c3974acd959a) (w 0x70a5d1c00d0016 0x16d25d2c00d000e 0x188a5d3c61d0c72 0x161c3204ba98a7e)) (q (w 0x2ec62fc834b1757 0x18f42c38b870695 0x2ec6311853d1762 0x11645dac1430fe9) (w 0x1d242e14bb7831e 0x1d2614a84e915ea 0x1da62e1876904bd 0x2ee62e1851b1979))) (q (q (w 0x79c4908a130a12 0x1bbc36b86d509d2 0xa54112827305fe 0xc1c5278ba316e2) (w 0x26fc4e181c313ca 0x2c0038b810202 0x2ec418c831d001a 0x2ec418c831d0c4a)) (q (w 0x2ef650986869777 0xc0411281430ff9 0x2edc342898705fe 0x29be1128a6e977f) (w 0x2ed25e0c4010695 0x14fc5d34bb582a6 0x2e9e5d88bbb0502 0xb4a5d8c6190c79))))) (q (q (q (q (w 0x29ce0f38af514e6 0x18fa5ddc327174d 0x2eee5dd8ba70c32 0x29ca20fc41f174d) (w 0x2794539c29509d2 0x2eec20f80330dde 0x1c5d189bf0de6 0x2e040058101001a)) (q (w 0x159c2bd85890c4a 0x2e9c17782eb05b6 0xecc2238b64883f 0x170c1b882030a62) (w 0x142428685590b8e 0x13a41128a7304be 0x1b0c3a58921132e 0xa5416986bf1462))) (q (q (w 0x293c5334a7383ce 0x26fc4e189e514e6 0x70c37686e30dde 0xb6c3048597038a) (w 0xbac1778b810c4a 0xbbc1758007174e 0xbac177800b174e 0xbbc175800d174e)) (q (w 0xbbc5c08273174e 0xbac5b88ba705d6 0x32b2371cba705de 0x9ec5d385b50c32) (w 0x107e20f86e3063a 0x1b8e08981030fa5 0x218a533c1e71545 0x11ba551c855044a)))) (q (q (q (w 0x1c4c64b6581f6 0x2025b8c00b001a 0x2e9e0be817700b2 0x1fba5ddc6511235) (w 0x41442c4bc9828a 0x1ed2371c6e30f9a 0x3a5e5c19d033e 0x1c3774bcd8016)) (q (w 0x270a5e7c00b001a 0x79c4f849c3801a 0x1eb443b8103011a 0xe2c2ab4bd18f9e) (w 0x191a5efc56717b3 0xfec2dc48499092 0x2fbe3258b2c97c3 0x8e25f9c11305ad))) (q (q (w 0x8e6131825f009a 0xb4c5fac2db0669 0x264c0c7897b032a 0x2d425fbc30705f6) (w 0x1c8c2374bf98286 0x2ffe14982d88e47 0xf142ca4c038182 0x7ec15881cc980b)) (q (w 0x45c0e14c0789fe 0x1c3c5ae4c0b822a 0x303e0ef826296bb 0x212a421c4151085) (w 0x1de436386130a06 0x233a608c9130c8e 0x98c4a6886303ce 0x30562b48af49827))))))) (q (q (q (q (q (q (w 0x305e129824d0171 0x30660a9808d031d 0xd2c1bf87390b71 0x1baa39cc1a3155e) (w 0x18ac3094aaf8972 0x306e1ee8c328c57 0x1bc23bdc4bb0ef5 0x2aba611c4bb0972)) (q (w 0x17945324aaf8976 0x8ec4784a658bb6 0x23c62d485a507ba 0x198a305c60b09a9) (w 0x25d2617c2e305be 0x307c1a549758752 0x14740f385089867 0x227c5af8782986f))) (q (q (w 0x311604b8a0c9883 0x10725e1c0851785 0x1d2c2aa4c4782a6 0x312e1d186729893) (w 0x11ca530ca610839 0xe8c4d64c51874a 0x2541d283d4935b 0x31560a7865498a7)) (q (w 0x2fba62dc5330c39 0x191a62ec5691892 0x333c449435b86b6 0x1ce262fc38b0746) (w 0x1ce61fb8b07068e 0x158a50cc51b1431 0x318e2be8b078732 0x31ae2be839d0ac5)))) (q (q (q (w 0x1392637c3a313b9 0x1b921ffcae707fe 0x139644989dd02a6 0x31c62eb8ae70871) (w 0x2aae4db89c51555 0x1fca639c31b0d95 0x31f60a18c7795da 0x31ca3afc3eb0ebd)) (q (w 0x26240c94c73862e 0x17c45704c838606 0x3216087865495c3 0x130c0a984b112f9) (w 0x1764516497d8c9a 0x321e17c8904945b 0x4fc0a984a91125 0x323610186129917))) (q (q (w 0x17aa648c4b308bd 0x4fc61e45eb888e 0x139458686e51462 0x5560aa8b36987b) (w 0x14742b38a530c25 0x17b431f4a5386f2 0x325618e86ca9927 0x294264bc9cd0c45)) (q (w 0x226444e89cd1356 0x1e9c2b38a369933 0xdc42984a379382 0x1b92298c5090a1a) (w 0x191c36382931806 0x326e28d8be09807 0x78a64ec56715e9 0x197c32e873109da))))) (q (q (q (q (w 0x13c451b4c9f8caa 0x326e1428c9a946f 0x28aa2d6c5ad0065 0x4240878ca385c6) (w 0x329e6458302994b 0x256428485e30ef5 0x139c0f386330c6e 0x158c2b288990ace)) (q (w 0x329c10d821d0aa6 0x193440a888318be 0x64c0878c9e8ef7 0x328a4acc28b05fa) (w 0xb64169810f05be 0x1a2c0f38c0312b2 0x2a3c32386c71276 0x256610e82231326))) (q (q (w 0x2284420877b10b1 0x191c335893b0e4e 0x264c54789130f12 0x228c44a864d039e) (w 0x139c581889c8ef7 0xf643f583fb069a 0x2343d88b5507aa 0x22640f38265010a)) (q (w 0x5ea581c84110b2 0x1d04254843908a2 0x1fac004806500b6 0xb4a64fc4f10aa6) (w 0x88c17b82d9194a 0x327c44c8b0303ce 0x205444b888318be 0xc3c183884110b2)))) (q (q (q (w 0x228c18887f30616 0x77c1694b0390de 0x2c0c3bd4ca385c6 0x26c449d87271142) (w 0x264c54786470d8e 0x228c44a864d039e 0xc5c476477b90de 0xb5c0d482db066a)) (q (w 0x99c04681850f62 0x13cc0f3825f04ca 0x141461c4b039132 0x139c44e8ae70696) (w 0xe5c2ab85590ad2 0xbfc1448ca70716 0xc0c0a988931146 0x2c0c61cc89b044a))) (q (q (w 0xbfc0a182890fe6 0x2c0e44d82250606 0xb6c169828913cd 0x2343d881a9066a) (w 0x79c12f826504ce 0x16da652c89909e6 0x159c31781a115ae 0x305457a889d04ee)) (q (w 0x19bc39986b103b6 0x99413381df0cc6 0x26c440a8897129a 0x89448e8b0d14e2) (w 0xc3c32686470cd6 0x2bd4101862a8c5f 0x279c32a84e70cba 0xb6c16982890526)))))) (q (q (q (q (q (w 0x89412f8267066a 0x2cda315c30f060e 0x18aa4f3c14b0526 0x1ec432e81a903be) (w 0x23c048808d0caa 0x329428089e70c5e 0xc1c188830f0fe6 0x226c112891d1606)) (q (w 0x225c44185bb0ef6 0x22844208859102a 0x191c33586c71362 0x2c3453889130ef2) (w 0x73c45188950c9a 0x61416c462b90de 0x77c270462f84ca 0x53c187862f03ca))) (q (q (w 0x24744f38b3705fe 0x191c33586c71362 0x42408784e08ef7 0x79c60882d905c6) (w 0x2b5e14a86470d8e 0x30bc33181df1095 0xc2c56b84eb0e66 0x205444b854d187a)) (q (w 0x87411186470d8e 0x226a56bc2950ef6 0xa543bd8ad7044a 0x18ac44f8b5f1882) (w 0x216445089931426 0x19340e7886f1082 0x12a2315c8a3112a 0x54c449813f18be)))) (q (q (q (w 0x1422581c8a30ef7 0x1ccc32e84ed0406 0x23c04886610caa 0x30460f3825f04ca) (w 0x30f64378c5f193d 0x99464fc2d10325 0x304461e8898994b 0xc1c188830f0fe6)) (q (w 0x220c2a68b030606 0x16ec4208815112e 0x26c449d872713ce 0x19ac48e8993151e) (w 0x228c42c864d0c8e 0x15bc13b4b0390de 0x18cc35782010ad2 0x6142ec865905ae))) (q (q (w 0x9942e88091011a 0x14040f384f304be 0x1abc61c88988d5f 0xc0c17f814f0512) (w 0x228c32688151106 0xbc437146af9136 0x6a4100833505ae 0x23432a87b10cba)) (q (w 0x994133808f0122 0x205444b888304be 0x327c59b4c1190b2 0x197432a814f011e) (w 0x1fcc60881e503be 0x1abc1838311061e 0x1e24538891d1606 0x1a2c4d886c70cd6))))) (q (q (q (q (w 0x191c4898b0d13ce 0x205444b88831276 0x1934437884110b2 0x52c62a46af9146) (w 0x1fcc0fb8c7293cf 0x6540cd8127066a 0xbf40c9818f021e 0x73c40a88971106)) (q (w 0x16742984b03912a 0xac427686330a12 0x197c39f865d0e62 0xb4c08782010caa) (w 0x99c1788b0305b2 0x220c3cc82630fa6 0x8943048815112e 0x24ec345821d0446))) (q (q (w 0x1e2432386c71362 0x300c4c98a8f1226 0x225432681cf03ce 0x143429383529607) (w 0x1bd409384ed0a12 0x197c32c83010e62 0x300c58180910ef6 0x220c51b889903ce)) (q (w 0x16ec42c8815112e 0x226c10e82230436 0x19ac49d8727044a 0x2a3c48987890c8e) (w 0x225432681cf1326 0x19741338c0e8a4f 0x6541788655066a 0x63c3e98109021e)))) (q (q (q (w 0x225c44187990326 0x8142844b03902a 0x22642b2823909ce 0xb4c61e8c5f0212) (w 0x964048825d05b2 0xbec17b87f31606 0x149c18383110616 0x1c9c4d886c7151e)) (q (w 0x24ec32389930d16 0x216440a88971106 0x88c10d88a30c9a 0x1abc112889b043a) (w 0x210443781cf112a 0x77c4f3865c8a4f 0x2474317830f03ca 0x1b1c4d88b3705fe))) (q (q (w 0x29b2357c6470cd6 0x19ac49d87270ef6 0x1abc112889b0c8e 0x225c40a864d052a) (w 0x16542b1477b9106 0xcd414282790cfa 0x212c62f81a905b6 0x214046825d0f62)) (q (w 0xc2c17d87f31606 0x226c3bd83070622 0x86c1128223043a 0x1c9c4d886c70d5e) (w 0xa5449d86470d16 0x19343158527113e 0x225c44181cf112a 0x228c4208859102a)))))))) (q (q (q (q (q (w 0x282465b452790de 0x2f9460f87eb15f2 0x22640ee84f114fe 0x210442c8a4504ca) (w 0x2c3463786d7132e 0x228c4508649130e 0xfe43d8462b8a4e 0x18ac042808d07aa)) (q (w 0x261c586884118de 0x149c45188a10c92 0x15a454e889c8c57 0x6d4614477b8ace) (w 0x9a4214889d0f62 0x176453285cf04d6 0x1dec534863309ce 0x984132826703be))) (q (q (w 0x192440a8897148a 0x1b443c486d7132e 0x6d43594a458606 0x234534c7b114cb) (w 0x18ac44d8a451607 0xc0c4c38b0d13ba 0x149c63e884110b2 0x228c450864910de)) (q (w 0x29161888c768c57 0x149c451886f0c56 0x98c13687b08c57 0x65427883ff024e) (w 0x63c44c810f05a2 0x225c44189590326 0x87411185bb102a 0x24ec34582251136)))) (q (q (q (w 0x1b9414486471362 0x31f442c8b030c92 0x25660848c8487ff 0x25640c9825d05b1) (w 0xc2c17b8ca30cba 0x191c34586c707fe 0x205444b88831276 0x88c3248c7d10b2)) (q (w 0x32bc3d843ff843a 0x168c1bc83db04e2 0x147428488f70eb2 0x159c0f38739113a) (w 0x158c44c875f09ce 0x277463785530aca 0x86c112889b07fe 0x216445086490c56))) (q (q (w 0x21bc29388a31082 0x99c0f38c9886f3 0x2c0c1ffc26104ca 0x261c4cb8b0d0c96) (w 0x26c4652462b8dae 0x303e49d86470d16 0x17c4109827b0d95 0xbc430f8c67066a)) (q (w 0x1aa434581930dc6 0x303c325889d07fe 0x1acc3d84c0f90b2 0x1fcc0d68c0f011a) (w 0xc1418183070622 0x18ae63e88590c56 0xffe130827107fd 0x1e72359c1ad1249))))) (q (q (q (q (w 0x2343f983ff0622 0x18ac53287b10d66 0x14221ffcc7d10b2 0x1e76398862b89da) (w 0x2264633865f0a36 0x28dc371810f05a2 0x1a2c3c48a8f0326 0x220c49d89131326)) (q (w 0x226c2dd8859102a 0x1d142768530946f 0x9b464c86630e66 0x205444b826304ce) (w 0x49a607c6090b76 0x87411181e503be 0x24cc4ac81929823 0x303c136873d0cba))) (q (q (w 0x98c40a88971106 0x1ec42048cae981f 0x192c44e8c11181e 0x220c1458293146e) (w 0x31f442c8815112e 0x89410e82230436 0x68c13d88288813 0x17c42f7853f0d96)) (q (w 0x1b8c178861f18ce 0x1b6444e868b0326 0x31f437283010c96 0x146c3ce89cc9053) (w 0x1b8c0878c670cbe 0x192c547868b0326 0x102451b86a50d52 0x220c41482931822)))) (q (q (q (w 0x16ec42c8815112e 0x226c111821b18fa 0xde41ff8a45044a 0x210443788a30a4e) (w 0x9c4594875a8813 0x159c1888739113a 0x158c3d887f30ebe 0x31bc53286b30aa6)) (q (w 0x226c581840913ba 0xde41ff821b044a 0x21bc29388a31082 0x249c3bd889a86f3) (w 0x1e242e28633081a 0x99c36a86d11426 0x192414a87e905fe 0x1abc4ee8b03148a))) (q (w 0x225c441864916be 0x227c14a88a3102a 0xbc43718b9287ff 0x9940f38c9705b6) (w 0x1b5c36a899712f6 0x31f41828b0310b2 0x204c859052a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1188999232510689289),(13,770094),(16,127242025229758921382625287),(21,11879637135),(25,127558852821160),(35,1049431082355728518),(42,6678442016945235722380),(54,1450038),(60,614088687900872197106937569428),(69,14430126281),(73,4192714342501109059612010883309064809450373186),(78,130307833077937),(82,4722911475605470642232),(83,139104932528309),(87,1558296054712582203),(95,12618090910408166268950),(101,15200693644017212915800),(102,127242468005662085500534803),(104,846764701413171340),(115,1612413468148555814),(118,8855504623404659998901),(119,28411823044005510519136270),(128,98968060395688),(141,14362542231),(142,13577312604388663763017),(147,16616688732438838669006218255830958086),(148,92918531571846),(170,38689094625413996025823243),(174,14631010459),(175,15101231313),(209,132506252378321),(219,80273610948643),(224,6641602578041531351174),(225,94018043199622),(226,98416089710726),(227,124804368777350),(230,14905419600110310195234),(231,1835103),(232,95117554827398),(233,99515601338502),(237,194621209362531),(241,13208413748962376736809),(245,133605360902291),(246,10847144907794660253702),(247,10847144912192706764806),(249,11275657350),(250,15436406918),(254,14020088512500852293692),(255,1544798451580682290),(263,14020088508102268911676),(275,2170465435547780508135207559380998),(276,139104529907893),(277,10994736874783114616842),(278,10994736881380184383498),(280,11544125578),(281,15704875146),(284,3367548648892260790728930442054176270729756678),(293,98967925956662),(295,61661120465599488792330378),(313,1121528813870399656),(314,1139544312226742453),(333,11289920813158069854226),(334,11289920815357093109778),(336,12081062034),(337,16241819827),(338,16443400371),(346,127243722429311588778786836),(349,1012721393541574235948188811274),(377,136904701190297),(409,136905573769377),(415,1468229558783762438),(416,16175136913),(417,14794739153262386675778),(425,1468220762355195910),(426,1468229558448218118),(429,4722789854223926640666),(430,1040449725651321031),(444,138554774306902),(456,129206576586950),(457,1486237360156401674),(458,1486246156249423882),(505,2535600817311215543840439949131810),(511,41875590767486633374982431844044496938),(513,284744042720834825738631987214),(514,1085494518957547689),(515,1085484072456257681),(516,5050877129008718961656625445068842),(526,12470404365078758055954),(527,16980582641),(528,12470512453668838203410),(531,129758144512172),(539,1540279456911474743),(556,1288079525166710798),(558,15503909011),(559,104575551798932480008347677),(566,968389381894381715),(569,116009685147786),(584,1288077325875019790),(587,30226318708690562383929350),(608,10738204726),(624,29922832695026112912244742),(626,65894352951968873040011314),(629,194620672491619),(630,194621209395299),(631,32040223946946570214768650),(633,15705358563),(634,16242229475),(635,16242262243),(642,16174973137),(648,7416311777694326096017),(659,138553499238486),(662,130306088214726),(663,13282196222757367775272),(664,891425031574052344718489354278),(676,5111781311226231937892171847663784),(679,10551947485560669921312),(681,1094503917571096746),(699,2535600816102142132265419658395682),(700,13429788193594314162220),(706,12618090910408166268998),(711,132504708325518),(726,8892398123648451748008),(727,1288077325875019802),(729,15089733922307694616582),(734,940873120095320660024565923891),(735,14942272563556993163270),(742,1117015867252736089),(746,1094498968359288949),(755,136902553567369),(756,13724936101522781667380),(757,13724936103172250427444),(766,87964554371089),(770,1135041812513841332),(773,517287686348098951613963343134660257087568),(775,132506990731433),(784,1121530461661241528),(786,98967590600758),(789,108211921663782136115421222),(791,767614100285683728870908674075),(792,132503232192566),(801,32039338462675541940101126),(803,28992077918),(810,14351864145614343323654),(811,1035945575596540038),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,1896072624640409638),(819,31133455732197912253612054),(820,4722803383716721328160),(821,3547451),(822,316950433269082905973854011442),(823,14647165183078376472610),(825,14698496147),(827,3481873),(828,3514641),(829,14794739135668052885538),(830,129206374768782),(831,309519165923766777377276010522),(832,3416349),(833,3383583),(837,3514655),(838,4722789871818260496410),(839,14499591248083033849922),(840,11548112178695171801122),(841,3187043),(842,3187015),(843,14647165200672710262850),(844,139104933011640),(848,3383599),(851,20335034462),(853,316946806048744545341571121166),(855,174245343079428345645767602044337928880162),(857,15100780639),(858,11326751249810657181730),(860,130306356682952),(861,3285347),(862,3383607),(864,16926990832651539952484374),(867,3547447),(869,963869287847886934),(872,3383611),(873,18136064235225958058344462),(877,139104530301141),(881,14362542103),(882,4722789854223926706202),(883,2028448957264014187361744988487686),(884,3318099),(885,14942313105852063088706),(886,80273610948709),(887,1035908187906162790),(888,15052993570294320398402),(889,1089951383434608754),(892,103915124400182),(895,3187027),(897,1080944184179867760),(899,16979992749),(900,76171292834334579537576138),(901,3449175),(902,9298280541963685331113),(903,3514711),(904,101716369547318),(906,132506990280809),(907,127007821758663),(908,113643749955257345633607705),(910,702641815480746012),(912,4464634545523806421080),(913,968389380619190406),(914,1090000867430719627),(915,3514715),(916,15503909074),(918,1116972981198831736),(919,1053922586415644778),(922,576509136654090295),(923,2974055),(925,930969599633468175430514532391),(928,133605831098514),(929,4612231017210527285304),(931,2973999),(932,287236849716500806075570118703),(933,3481963),(939,563003285842886688),(944,113652604392412726822567977),(945,2089335797133173826439968242941962),(947,118211057139847),(948,287236849347309189185243791398),(949,4722789854223926706218),(950,118211459817607),(955,563003285842821152),(958,14698102923),(959,74962256262186359060906016),(961,13651113095330338922551),(962,1094498968963571890),(963,15680799886141133815856),(965,118210788909194),(966,309519165923712734181814820878),(967,1094498968963571858),(968,1843389),(969,116560246309013),(970,12416606354),(971,13872496542763753201752),(972,1288082823433101326),(973,127008761233542),(975,13959258183),(979,136905574211810),(980,1053965464549842987),(996,684627416971264024),(1012,18136064235226508149735438),(1013,129207784521866),(1027,5387070839946763231283),(1028,118211795427475),(1030,80273610948662),(1032,80273610948666),(1033,127008761372838),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1612398074918617126),(1040,3394610777814538043406),(1042,16980541601),(1046,14429634643),(1048,127008761372806),(1050,4103505916690493054526937070523963172245274690),(1052,1135006073687965820),(1053,117658549936273),(1054,648580472641036335),(1057,111829918476942290041921591),(1059,1878064824006098994),(1060,4722789847626051567654),(1061,11437499272096421175334),(1062,15503909014),(1063,1135030261869674529),(1064,127558852731046),(1065,128107534688406),(1142,9298276039463032750258),(1143,1008885488952279089),(1144,61151870920151990288516444850930188331),(1145,13557637262),(1146,1360113478899417105),(1147,3383655),(1148,1400645875545718798),(1149,2941231),(1150,9150621011627119288416),(1151,94017909022854),(1152,1053962174002176150),(1153,3449209),(1154,4722789852024635015190),(1155,123151745507355),(1156,129206576070795),(1157,139104596959411),(1158,126458467762203),(1159,13060772240176380764199),(1160,13577853047339735679024),(1161,27717009502),(1162,4722911482202540408888),(1163,1035951066040360999),(1164,128107064926350),(1165,4722803383716452892704),(1166,11585118260682304167978),(1167,2515308503280075497729613917339700),(1168,3481959),(1169,38689869460746878073749542),(1170,1310815),(1171,15772377298),(1172,9150666051479267770566),(1173,14430109831),(1174,316946806196426614562297086022),(1175,14228791441),(1176,116561857282187),(1177,3547423),(1178,1950110317845626894),(1179,11142297321521979711530),(1180,13651113095330943262770),(1181,28723642462),(1182,118211594018951),(1183,2482463),(1184,139104933011682),(1185,129207784546474),(1186,110514207334542),(1187,118210788794503),(1188,13208386729564038815782),(1189,131951865233435),(1190,11142315338119512449038),(1191,76473708761179823231574216),(1192,896295497529737232),(1193,981894127019573334),(1194,123708346867854),(1195,1135043461982617785),(1196,14351864157160289263626),(1197,118211527385238),(1198,1085495067773821104),(1199,1364642366287462414),(1200,13872496542762679066649),(1201,1288079525166710806),(1202,871548477895258300936769241117),(1203,1139543212648366288),(1204,914316493377454108),(1205,1139498677192310924),(1206,1843353),(1207,103914385932346),(1208,132505581207753),(1209,16175079584),(1210,71032472540145679284093014),(1211,720660062952030265),(1212,3514721),(1213,3449143),(1214,37782510941179011878092822),(1215,707150362641645626),(1216,3383643),(1217,2892123),(1218,2842939),(1219,3416379),(1220,2580767),(1221,1134987379708313724),(1222,1008886590141939808),(1223,1085496717980573866),(1224,127008023118026),(1225,28186771550),(1226,14698520730),(1227,3481903),(1228,1396217593001721878),(1229,1414228693312036890),(1230,12654984380961251581974),(1231,1292563883072208918),(1232,2810143),(1233,9150666051479267508390),(1234,28412966746644430125793294),(1235,3088727),(1236,2547999),(1237,1121529914053157077),(1238,129207314808967),(1239,4722789847626051534862),(1240,3547439),(1241,1117015867252219958),(1242,2892119),(1243,3416445),(1244,38690238422652149052342320),(1245,15906644173),(1246,2580791),(1247,1139547611231699122),(1248,1094504467595583658),(1249,1089970077414260850),(1250,3416411),(1251,2842967),(1252,36572035410388215885144078),(1253,118211460276366),(1254,9187528005075795230806),(1255,139104933011688),(1256,138555109933185),(1257,136355549806721),(1258,136354475286582),(1259,1135039057694302232),(1260,132506923581645),(1261,114362498023558),(1262,14631485535),(1263,14698561675),(1264,136354072559711),(1265,13208413754460270542886),(1266,98967590600762),(1267,14351864159359312551942),(1268,9298244509318241452204),(1269,1094503917571063974),(1270,12765709902292852490266),(1271,1117019166458519654),(1272,28411527860064937077555214),(1273,106389641527148872540094481),(1274,103365435777184),(1275,9150670557827942449320),(1276,126454307012635),(1277,576512431497592846),(1278,3481969),(1279,1094503917638443174),(1280,76473708765689468830515373),(1281,1135030266030686301),(1282,1134992874514653275),(1283,129206173802669),(1284,1135039063399211180),(1285,1080987070167130256),(1286,127007552815239),(1287,94905289007684416478355482),(1288,136351858401432),(1289,3449203),(1290,6494024117452704669832),(1291,3383667),(1292,132502963200105),(1293,9150566928848098377817),(1294,986406530189934742),(1295,1035947767102824487),(1296,35063091961344752762634262),(1297,13288718417),(1298,316950433453554850310979813432),(1299,1400645325454360590),(1300,32039338462675541940060166),(1301,2028404384168011861222355525255174),(1302,13873055053439984148536),(1303,11326598117525976858630),(1304,3416435),(1305,11142315338119445266446),(1306,114359343890567),(1308,13651153631026661179442),(1309,9150634525731381903510),(1310,136347495784491),(1311,17115838912022541379696567684838801414),(1312,133605092409491),(1313,133605361377430),(1314,8301998672214804111419),(1315,3121467),(1316,129207314727054),(1317,129207784038539),(1318,113643491664804369251631160),(1319,1139543212648317098),(1320,1085495068646342832),(1321,7627097211311223121392341415821360),(1322,16980541501),(1323,16979501117),(1324,139104597450987),(1325,1008892084679827514),(1326,1139543212648366256),(1327,13651108582383788974135),(1328,16617175577126854323326785609787523090),(1329,224308023312483),(1330,1843345),(1331,31435871654542306642878486),(1332,123709420126224),(1333,16980476085),(1334,11585073225236054728730),(1335,32644945066126123295170586),(1336,3416427),(1337,163354646046384696539016463816118745096239),(1338,1103514963975757970),(1339,6235720152578331345032),(1340,16980082797),(1341,1396163716999209010),(1342,139104396075189),(1343,1974497),(1344,129207314825370),(1345,139104932765884),(1346,224308023345251),(1347,127007553298574),(1348,123709488193686),(1349,1094495120404332698),(1350,1139547611231781052),(1351,3449191),(1352,127008023068814),(1353,1035891143395270710),(1354,9298244509314483322985),(1355,9150670557827942711496),(1356,118211594502279),(1357,986406529518493846),(1358,132506990682288),(1359,1135044011537268948),(1360,118211594559691),(1361,128646484713515),(1362,435806883542358030672054009992),(1363,16711614569),(1364,1121530463741853896),(1365,69290938346567771454956415572857290778),(1366,9298240006267967512778),(1367,122408351372412926619615298),(1368,133605361361050),(1369,16712106153),(1370,9664118799),(1371,1121528814205984944),(1372,316941969976585270535435534358),(1373,1139547611030405333),(1374,2842911),(1375,9298276032309361516649),(1376,4722803383716721393696),(1377,15101173963),(1378,563003285842837578),(1379,127007620407462),(1380,1099011915513651410),(1381,1292566082363932698),(1382,16980541613),(1383,111610900471954),(1384,1414180314733232170),(1385,1896078671618916402),(1386,132506990739625),(1387,21468191652279222893206196797374023370485052923951),(1388,109412682498185),(1389,16712081577),(1390,1121528813870252208),(1391,1094504467595583665),(1392,16712097973),(1393,10551960980964577091606),(1394,702645114417455128),(1395,133605831123122),(1396,13959913611),(1397,1121530463204958380),(1398,1843357),(1399,4612194984016132948048),(1400,139103993348301),(1401,9298240006267967209642),(1402,13355929156955920621615),(1403,14430126151),(1404,9150666051479267770541),(1405,1292563883072307222),(1406,12081062027),(1407,1121529914053189863),(1408,1044962122311016615),(1409,1013427569674280975),(1410,9187573055373639852232),(1411,129758144340138),(1412,1139547611231772903),(1413,4722789871266356789270),(1414,27918336094),(1415,38690238350587407785787421),(1416,1704031),(1417,8892398125847945208020),(1418,111063963197575),(1419,4612231017210527318076),(1420,4722929496601989464156),(1421,1053962173532438726),(1422,139104933011692),(1423,136904701657257),(1424,55616491349509745386070151),(1425,15200693646216236204092),(1426,136905574195431),(1427,15053101674829869383732),(1429,9298244509318241714380),(1430,28455207006),(1431,24764219486),(1432,9150675058121249792105),(1433,1117024664621293736),(1434,14630510638),(1435,4722789853673566847002),(1436,8634085116382599127127),(1437,8929233021562488823895),(1438,9150639029324163661929),(1439,24361566302),(1440,1950088878576943126),(1441,14430126215),(1442,76471494841104117466824848),(1443,133605831139541),(1444,1116991675178483832),(1445,1896072624640639046),(1446,1139544862251368652),(1447,1843412),(1448,10551960978765352484889),(1449,1121514518809747640),(1450,1058472370631721099),(1451,896308694488260742),(1452,12685041810),(1453,1121529913046376658),(1454,1062225701984066208323351543830),(1455,9298249001915302977622),(1456,139103993176252),(1457,134704604553366),(1458,14430126103),(1459,9335146994218279608473),(1460,282281160218219458583758716934),(1461,85765866831899),(1462,576512431497625622),(1463,1067447680156934282),(1464,1008905284121591904),(1465,900812294585450633),(1466,6789217058629136621704),(1467,13651113095330339184727),(1468,133606435152087),(1469,14698102867),(1470,76171477310752275358351477),(1471,15772377242),(1472,124806650757288),(1473,113643749955257346237980728),(1474,133605361377415),(1475,139104932765880),(1476,136903225057464),(1477,9298240006267967250602),(1478,4929066279031579845472555744329754),(1479,16711999657),(1480,16712007841),(1481,11437499272096421175318),(1482,119856968753176),(1483,252561531298705554139634548742),(1484,16712106145),(1485,9335174029561348849864),(1486,64080005226082965445083276),(1487,810742502202212376),(1488,846849518089057878094811643976),(1489,1053941280395296874),(1490,810742502403670154),(1491,61662153550824910076674192),(1492,136905372401833),(1493,139104395829436),(1494,16980476061),(1495,139104395829405),(1496,9335174027362258354361),(1497,16980541597),(1498,119857236893723),(1499,86446239585475346231984142),(1500,111834825621627466419028018),(1501,4464548966684519170080),(1502,3039519),(1503,38884340828268089574263395282218909710),(1504,1085484072456224913),(1505,13959258127),(1506,8597011493599558443158),(1507,13466573562360965169186),(1508,85768014348315),(1509,123154966257689),(1510,54408008319304680359378960),(1511,1035926881885814886),(1512,4665330586136624708362962993537056),(1513,1089990971021230278),(1514,1089998118048161993),(1515,1085494518957662409),(1516,1630414672786972714),(1517,9187573052624927908041),(1518,132506990485680),(1519,1630433370859986986),(1520,132506721845393),(1521,76171477315286115515269330),(1522,1094504467595583690),(1523,7627107077052457967525339046019156),(1524,1139544311555875029),(1525,16979828853),(1526,1139544311555596466),(1527,233104854622302),(1528,16980541621),(1529,1396163716999208998),(1530,103365905481785),(1531,389312273369842050784399613063461024874510),(1532,10551960980966120595481),(1533,916177787583101432530488442964),(1534,1085496717980950733),(1535,11437247068317056942099),(1536,851274898848587915),(1537,38689094485802407912849427),(1538,1135039063398908045),(1539,14905496164052754554914),(1540,14429634631),(1541,968367938397724810),(1542,1085470876638642321),(1544,2028404386284037923464322595741730),(1545,91282533492991351870316558),(1546,109412398870107956040917039),(1547,8744693534779314937998),(1548,86441664500191848225308689),(1549,111225898334040836526579789),(1550,133605830836341),(1551,127008761258150),(1552,127008022642823),(1553,123315045737123898500644930),(1554,1089991520709935306),(1555,4722929496601049923644),(1557,94909679945351480543248443),(1558,930969599633468180381940777009),(1559,123617129618052973334986786),(1560,15053056623988175429650),(1561,1040455772965273766),(1562,114362766680203),(1563,108203325476538538166509615),(1565,14429085719),(1567,14698102859),(1568,7505115548278825726657081645686839),(1569,64079857652130375701569672),(1570,127007552839815),(1571,102157404975764845696868370),(1572,1914089222441812010),(1573,15772377235),(1574,127008023060630),(1575,16712106041),(1576,986404330495336599),(1577,120410483073163),(1579,1121528814004502732),(1580,9298280542513911201996),(1581,1121530463808970936),(1582,4612194984015730294826),(1584,8892389116998885998797),(1585,132506923409578),(1586,1139544861915447469),(1587,16712007833),(1588,1139539912569716924),(1589,1085496717511073962),(1590,16711360617),(1591,129206979223647),(1592,8966135553199758000274),(1594,1139539913509396685),(1596,1135044011537080521),(1597,4722888963654916227154),(1598,1013427569674379291),(1599,1612416766616059942),(1600,1135041812513849533),(1601,28411970635968100255842318),(1603,316941062064586814320378339350),(1604,6789163015433339715729),(1605,963881376703537179),(1606,113643749955257342412333097),(1607,9335137998015416770772),(1608,104575662488404121520398365),(1609,139104933011644),(1610,9335016375533220200534),(1613,16174424169),(1614,13356510121307851415599),(1616,134705946779861),(1617,11437526291494759424041),(1621,53199119357155448965939336),(1627,129207784571019),(1629,1085497818096500936),(1630,136904768422005),(1632,13577853074278777233516),(1633,127558852821207),(1636,133055605555405),(1643,13208386729564038815814),(1648,136903493353653),(1650,111063963148427),(1652,134704336044232),(1653,1139547611365736648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4404682710fd1 0x1acc53287f30f62 0x2284204864b0d5e 0x205444b888307fe) (w 0x216444f82951146 0x2b5c5098c4087ff 0x228c324889f1326 0x2914336440996be)) (q (w 0x158c2b2856709ce 0x19245af840918de 0x102644f82951146 0x63c39cc19509bd) (w 0x261c52283008eb7 0x228c63e875b0d0a 0x2164581889f052a 0x9c42d2475b9082))) (q (q (w 0x186c4fe851b139a 0x140453685d90dae 0x139c27a83110cda 0x15943f987b10ace) (w 0x1acc532856318fa 0x22843ad864518de 0x86c112889b0812 0xde444f829507fe)) (q (w 0x210442c886f0a4e 0x8943b543799146 0x198454281e287ff 0x25020f1c293024e) (w 0x187428d850909ce 0x264c54781e70bda 0x297444e440990b2 0x170c2f585c68a4f)))) (q (q (q (w 0x19b63ba84eb0bd7 0x1ace32e86630d26 0x13c42e88a2d0a25 0x197c11181548eb7) (w 0x171c2ee80c5083a 0x1ba45868a310b86 0x14c53c855682ab 0x1ba60a187f28bbb)) (q (w 0x69c374475f863e 0x1f4c3af876b866a 0x61416b82db05ca 0xc0c12f826504ce) (w 0x149a3cec1e70ef7 0x142c133851b0a3a 0x7600a801d04c6 0x2274131826714b9))) (q (q (w 0x143428d851d0032 0x30bc39984ed0a12 0x8740f1801d05ae 0x220c44d879d0446) (w 0x78e0f38815112e 0x28aa293c2250ef5 0x88c10e82df003a 0xbfc65182d305b2)) (q (w 0x79c40a88971106 0x7414a81e2803b 0x1b1c54785271136 0x264c60189871362) (w 0x760f38b0d0c8e 0x1daa3bdc3191929 0x99c16b875f05b6 0xc0c132825f030a))))) (q (q (q (q (w 0x7c421a89748ebf 0x1b2c24f8c1f1126 0x250c2c1838b0696 0x86c17e89c10aa6) (w 0x17644b087d30ebe 0x175c2e88ae7081a 0x24ec393828917da 0x226c27889931206)) (q (w 0x2c344c389b10a4e 0x7444c86470d8e 0x256432e41f18ca2 0x88c10e852785be) (w 0xbfc65182d305b2 0x205444b888303e2 0x191c3638b0d130e 0x29e457a41f18ca2))) (q (q (w 0x197c3afc73103b6 0x226c374831f0bba 0xb34608875b0606 0x225c44182890526) (w 0x77444c85bb102a 0x169444e46e983ca 0x144c52785670a36 0x95c3b5c4f11382)) (q (w 0xffc17f889b0436 0x22640f881dd0dd2 0x2c345388987003a 0x244c3ac89931206) (w 0x149c16c41f18ca2 0x205444b88831096 0x170a293c2951946 0x1cc40e684eb0bbe)))) (q (q (q (w 0x1ba40a5865e8dd3 0x88c10e852703ca 0x29b41ff82ff1946 0x1b1c0f8889f052a) (w 0x2c3432389871462 0x205444b8883003a 0xde4420885910de 0x22544508651039e)) (q (w 0x2f7436d8bc083e3 0x22743d8857b0b6e 0x149e133826b04d2 0x147444e828114b9) (w 0x15ec13a479d8a36 0x1e7444e877b0d96 0x1dc42f4479d8a3a 0x185c27684830d76))) (q (q (w 0x1aee32885090c26 0x1e7444e827b14b9 0x1aea3b8c51b0a3a 0x1e6a35dc903151e) (w 0x1faa3cec01106b2 0x49c02487e98746 0x220c12f85270f3a 0x21644378815112e)) (q (w 0xa24573834b1082 0x149e278837918ea 0x2a344df858309e5 0xb4c3bd86cb0512) (w 0x102416d82eb05de 0x191c36381e70a02 0xe8c2b2440990b2 0xbfc44d821b09ca)))))) (q (q (q (q (q (w 0x227c27a829507fe 0x140458689870812 0x107c44e865310b2 0x1e7629d8aea8813) (w 0x2a32414c31d0ef6 0x139c4148af50ace 0x2fc415049758bda 0x1d2c4ba85cf01c2)) (q (w 0x17b414482ff0dae 0xde4584889b044a 0x25d24e6c84110de 0x226c4e689bf167e) (w 0x107c44e86531612 0x73c44a84091132 0x7c4437884106f2 0xac42238a60939b))) (q (q (w 0x159427385c30b8e 0x9bc272848f0746 0x300c16c818504c6 0x1b9440a88971096) (w 0x191c36389b11462 0x87410d83ff1136 0x194c586898705fe 0x146c57544e5852a)) (q (w 0x18f43a9858311e2 0x176406488290cbe 0x220c27385c30b8e 0x22743298627102a) (w 0x24423a9c89b083e 0x1d4c2af85130ace 0x13940ee81e504ae 0x226c17f821b0446)))) (q (q (q (w 0x1b944c38a310eb2 0xa54586891307fe 0x102444c89cd113e 0x21040e7885910de) (w 0x7c420f889d0ca6 0x197a0f8c89506f2 0x734204c091011e 0x97c11e8c2e89cb)) (q (w 0x1ccc14582f70d76 0x2a3c0f3850909da 0x8f410e825e8d77 0x15343b886ba8ea7) (w 0x16ec3138815112e 0x194460e86128d77 0x9da414c8951142 0x19bc09386b10112))) (q (q (w 0x54414851d0a4a 0x205444b888305ae 0xa2c14488a103ce 0x220c17184e48113) (w 0x224272c815112e 0x99412f86bb09e6 0x1404145829305ee 0x1d4c48188951142)) (q (w 0x1dc4315408983ce 0x992292c5bb0a9a 0x894315cb37030a 0x30bc39985251136) (w 0x1d4c04482d305b2 0x264c4d886c7151e 0x225c45086510c8e 0x79c44a81cf102a))))) (q (q (q (q (w 0xc1c1bc886f1926 0x226420885903e2 0x149632389b10c55 0x1974292822312b1) (w 0x18ae16c8ca305be 0x26c436387531096 0x220c45086510c8e 0x19be14a8815112e)) (q (w 0xf8c3a7869506a5 0x194c28585a911e2 0x1b3407f82e68d63 0x1ac4290867b0472) (w 0xabc0f38263002a 0x99c12c8bf681ff 0xb64292822501fe 0x2a3c3ac87531096))) (q (q (w 0x244c34589b10d8e 0x194c49d86471326 0x19bc304841f113a 0x79c044889f052a) (w 0x21bc40a88971106 0xde4313884110b2 0x2260f88895039e 0x49c449804f093d)) (q (w 0x103430982030a4e 0x13c42e885d70bb2 0x1c9c40a88971106 0xa244c989031276) (w 0x1b1c16b801504be 0x26c4420826510b2 0x323207fc86f0c8e 0x13c31e81270bb2)))) (q (q (q (w 0x149e57a85590ace 0x1ac60ed84090e61 0x5407f889b0a4e 0x99412f84e505ae) (w 0xa2c14982f905ee 0xc1c40a88971106 0x240c3638b0d14e2 0x191c4d887531326)) (q (w 0x19bc44f88a10ca2 0x22540f880891132 0x21bc42c8841039e 0x18ac16940ff86f2) (w 0x225c441875301fe 0x7c44208859102a 0x194432386c71362 0x21bc0e788951142))) (q (q (w 0x2bd40278b6881ff 0x8f4120894d0aae 0x25342ec8c2c89cb 0xecc027863d0af2) (w 0x76c57a85590ace 0x197433186930eaa 0x1d6c44d84e5024e 0xa2c14982f7059a)) (q (w 0x205444b88830512 0x77444c83070c4e 0xbde2dd81df03ca 0xd2c293c5f30c7d) (w 0x307c0a9889318ea 0x16742bc462b89e2 0x19842ec87550c26 0x159c1d980530c7a))))))) (q (q (q (q (q (q (w 0x298c3138af50ab2 0x3044a684e50cc2 0x205444182d5030a 0x139231ec3070bba) (w 0x139640a88830296 0x51e36f81470629 0x19be32e867b0caa 0x177431e82df09ca)) (q (w 0x220c59b862b1136 0xc1c3138815112e 0x26c45868a711132 0x264c48186470d8e) (w 0x1dac44d44e58b76 0x139410d822504ae 0x2c34538889905ee 0x264c48186471362))) (q (q (w 0x7940ee89130eb2 0x2dfc44942f783be 0xa5459b813f02a6 0x120c62344e58ca2) (w 0x197415989150b8a 0x198432a823d0e0a 0x2e4c0c280c1129a 0x28c440a88971106)) (q (w 0x191c36389b1161a 0x322a060c2950ca2 0x19bc12085570716 0x226c2ee80c105be) (w 0x225c4418b3709ca 0x29c41838627102a 0x227c14a8651161a 0x1ccc2ef86628183)))) (q (q (q (w 0x55406284eb0b8a 0x64c5868a310dd2 0xbec12e86e90cbe 0x3041128223043a) (w 0x77c17b889f052a 0x1a2c51880ff03ca 0x2284328893b161a 0x21bc40a88971106)) (q (w 0x73c1bc884110b2 0x30604481f1112a 0x2c244df89751135 0x21641448295113e) (w 0x7c41838c9281ff 0x19b20aac0c106f2 0x25643a742f78e66 0x198c100820511e2))) (q (q (w 0x1494112822305ee 0x1d4c16982d9055e 0x28c440a88971106 0x191c36389b1161a) (w 0x139632989130eb2 0x1b8c17881af0669 0x98413382710f62 0x220c2d94525830a)) (q (w 0xdd429745df902a 0x8f412085a70b4a 0x19ec0a384e08a5f 0xbdc2f585dd0a5e) (w 0xabc2ef87450eea 0x225c59b8525190e 0xc1c3138859102a 0x28c420f889d0c12))))) (q (q (q (q (w 0x244c3ac86471362 0x22645868a7101fe 0xabc0628b92828f 0x171427587330cc2) (w 0x87435982b30b86 0x77c0a382250446 0x55444f84e503ca 0x29c451886c701fe)) (q (w 0x225c4418b0d0c8e 0x189c42c886f102a 0x182444c81f1039e 0x227432988410112) (w 0x22541bc80c1083e 0x3062bd85b68113 0x3fe40a88830811 0x51e27885f31865))) (q (q (w 0x1a8c4c38c7d0605 0xc0c0c282d682ab 0x2c3432389870d8e 0x30436d81a283e3) (w 0x3fc0e642f78af6 0xbdc44e826b04de 0x554132825f04ce 0xa4c1458815112e)) (q (w 0x277207fc295113e 0x1de41a5891318ea 0x13c43ad8c1f15ce 0x227c0ee81e71132) (w 0x27d40d986e289cb 0x17442c186390d96 0x13c43ad89c117da 0x1b1c481889905ae)))) (q (q (q (w 0x227c3238993003a 0x1b2a00ec85909ca 0x9ec140877b04ea 0x294a13ac57b05ee) (w 0x78a17bc7590ef2 0x1a8435e86d111ee 0x227417b81e3852a 0xa5444f889b04ea)) (q (w 0x2264637855285ef 0x112c5934525913e 0x9bc52686130cc6 0x1dc40f182f70ef2) (w 0x7413a889d0a4a 0x139407f821b043a 0x189c40a88971136 0xa5444f828b0512))) (q (q (w 0x26f416b401d90b2 0x7c40c381890606 0x3fe112815504ca 0x1ec4046819d0315) (w 0x1f4c36c868b14ca 0xb4463e896d0606 0x216400e822501fe 0x5545818264803b)) (q (w 0x2c0c64140ff844a 0x89407f82d118fa 0x193c44e82751136 0xa5444f801d0c8a) (w 0x17cc5a7401d90b2 0x62a07fc89f0c7e 0xc1c07f4155811a 0x228442c8295003a)))))) (q (q (q (q (q (w 0xb944b687d2803b 0x210442c886f003a 0x76450808906f2 0x1ec4046819d1391) (w 0x31f44b68a650fa6 0x7442088a110b2 0x324a00ec08910de 0xde434c82ef0ef6)) (q (w 0x2c0c0c540ff803a 0x1b14492868b032a 0x25b43718b93120a 0x61e63e8859052a) (w 0x1a2c37181550f61 0x1b644b68a65032a 0xa543728a6d124a 0x1aca0aacc7d10b2))) (q (q (w 0x89410e82d903ce 0x1a1c2018a3112f6 0x674138818b0d0a 0xb845348295011a) (w 0xabc4b687d30dc6 0x205444b818702aa 0x107c44e86090c4e 0x29a20aacc7d10b2)) (q (w 0x1f4c371818d033a 0x29b436c868b12da 0x5543228c7d10b2 0x1a2c5818192830f) (w 0x253435941898d8a 0x9c41868a31132e 0x1fcc3428689011a 0x6d40d6818d0f62)))) (q (q (q (w 0x137c40a8897032a 0xb6415782e103ce 0x1f4c37181891726 0x554322818712da) (w 0x2274304862718fa 0x227c42c8295083e 0x2104437801d01fe 0x98200ec08906f2)) (q (w 0x54c5554089927e 0x19425440ff8962 0x266c07f41558aca 0x1c4c24640ff82a6) (w 0x9342b141878d1e 0x162c62b41898486 0x101a0c5c5b70b72 0x7c60c581e38802))) (q (q (w 0x2e2126c22505fd 0x16040a3427580f6 0x185c22585e8828f 0x2f1c2bc42f78c26) (w 0x100e1c583d286f3 0xd2a01bc037013d 0x2e2426e44078a82 0x12365e185568897)) (q (w 0x5f2272c1b109bd 0x176c402452580f6 0x154e517829c8a5f 0x177647584b11161) (w 0x9922efc53717c1 0x119a2f4c191127e 0x154a2f5c3370676 0x16ba2a9c1bd018e))))) (q (q (q (q (w 0x5ea315c11315f6 0x12c431a417b80b6 0x9441248ab68c7b 0x19be04687a28cdb) (w 0x1a3e430853310c9 0x2ae2350c3870089 0x192c45d46bb828a 0x1b2e2588c268d7b)) (q (w 0xfec29f82830b71 0x1b4622b86e28a7f 0x126a389c00b1749 0x16a23a9c72708b6) (w 0x79c4d74755965e 0x24ec3a98b6c8eb7 0x12cc35d47539582 0x1c3c24984628d77))) (q (q (w 0x124e49d8ac116da 0x1dae3e184b10f65 0x1d4a3b8c4530f25 0xa24372475382a6) (w 0x1dee29986228eeb 0x1e4e449811310b5 0x9d23e9c14d0dcd 0xebc24e427584fa)) (q (w 0x12bc5868669138a 0x205603d8178875f 0x2f32414c0410165 0x402420c007001a) (w 0x140b04859857a 0xfec13a48938006 0x22560a9885484eb 0x4d2450c3231029)))) (q (q (q (w 0xc840bb48f181e2 0x28f446e432181e2 0x249607881389223 0xb62141c2830bbd) (w 0x1c405a45df944e 0x25d614a86e4816b 0x1c724cdc0410269 0x26be0058007001a)) (q (w 0x2c003800d0e05 0xa5420a85c6937b 0x16d412889e8939b 0x237c25888aa944f) (w 0x28b64a1834a9457 0xb9a517c9ed0629 0x17c430e46918d22 0x28f620886e6946f))) (q (q (w 0x28fe2318a3f08c9 0x1c4a522c22515a1 0x66c3f742438486 0x294e0f38948949b) (w 0x237252ec31d1401 0x298646f88d9083e 0x29a643c8c190f75 0x2e0253cc27b1701)) (q (w 0x1e8a542c31d0632 0x268a55cc19b0342 0x4046384ad183e6 0x2bae0d087ac95af) (w 0x2c0e329864d11c9 0x2c9e43d822511b1 0xa1e0eb81d9050d 0x21ea369c2250da5)))))))) (q (q (q (q (q (q (q (w 0x66c571483d907a 0x2cbe0cc87f69653 0x9c43d681430f45 0x29a44554b3f9296) (w 0x2d3e0d0897c94d3 0x41623e81050925 0x124e0068b8115ad 0x3400580071035)) (q (w 0x67c0cd87c495af 0x2da62bd860e96bf 0x2e96458815310fd 0x1eb2245c48b10fd) (w 0x122c3e74bc1811a 0x9e414289bc8917 0x6840cf87a09787 0x7be0fc81ee978f))) (q (q (w 0x2f360d482790669 0x2b5a5f6c3171385 0x26fa5f8c31b062e 0x11340494bf78202) (w 0x11360ec8a5c8127 0x2d5252ec57b084d 0x28242b14c039496 0x2f3618d8bcc9413)) (q (w 0x303e44081531165 0x2343d981530f59 0x300260cc191031a 0x89446f4c018636) (w 0xe9c6724c1d9102 0x2f546288990984f 0x330c4948b330e52 0x2f4a599c9a306c2)))) (q (q (q (w 0x2f561b08729089e 0x70600580070381 0x21c2614c31d18c9 0xe241a54a5b94b6) (w 0x2d8e5b18602985b 0x27a2619c1a902ed 0x7541408c398a6e 0xf741f18092987b)) (q (w 0x2eec56087210ef2 0xcd2049c51d1226 0x21c25ddc1a71802 0x311e3f78c41828a) (w 0x1fd23aac51d0ea9 0x2c62628cae312c6 0x70c2b24c558ad2 0x257e4af826098af))) (q (q (w 0x22763ef847d1139 0x21ba59ccb391135 0x11a62fc7cf08fa 0x94c5b740478432) (w 0x30161298c0496df 0x2f0a603c1b9180d 0x12fc6484bc384fe 0x130e2618b2898cb)) (q (w 0x306a226c41f0899 0x7645004b298c96 0x269626489a49403 0x137a608c1bd1821) (w 0x13f41bc4c1b834a 0x49e0de812686f3 0x1aea365c64d0d95 0x194430546bb897e))))) (q (q (q (q (w 0x13162628a3e8c17 0x18f207fc4bf01fd 0x17cc5a6463d8c9a 0x26e632589b8947f) (w 0x1b2a0f8c27d03e1 0x66c35d427d897e 0x3fe32680fe897f 0x22e2123c2470e25)) (q (w 0x12043d046bb8ad2 0x328430146cb8f82 0x9c43dd4c6f8c7e 0x1e8a638c225164e) (w 0x65c40247a3833a 0x31d60cb87fe98e7 0x2b8a63bc31716e1 0xc5c19a4c7d832e))) (q (q (w 0x2b940cb87a2990b 0x24ec3458bb68f47 0x17ae2f5888295cb 0x21ca643c25115e5) (w 0x27da437c86f08f6 0x2cbc3da45498a92 0xf9c3754ab99572 0x230423d88a287cf)) (q (w 0x2cbe63a87de9147 0x125a63ac8ef1175 0x1fda645c509003e 0x1bdc1a94c8d832e) (w 0xf861f083e69923 0x204c426820d1665 0x10bc251420d9986 0xc440a1830087cf)))) (q (q (q (w 0x325613887be9667 0x27ca437c86f10fd 0x9fc19a49f38342 0x2bce0e18af2992f) (w 0x4d2484c0951211 0x174a64cc0e9034a 0x6940b94c9f884a 0x1c9c416849a994b)) (q (w 0x329e5b680fb1276 0x32a60de81bf0b8d 0xd2a61ac0691869 0x914500494f929e) (w 0x23b2500ca5d149e 0x70c0e981c5149e 0xef454b41c5838e 0x32b658d83d1068a))) (q (q (w 0x2972657c36d0a15 0x242a658ca4f048a 0xb245b1490b857a 0x32d628283d09967) (w 0x32e6033805f0cad 0x32fe06e80df0bad 0x314a51ec4191479 0xd9427a4c5387f6)) (q (w 0xc1d18a490fd6 0x331e26388a8998b 0x206a665c4c71165 0x131c4564ccd898e) (w 0x327e2f98c9e999f 0x11ba668c06307ad 0x33560af8cd3884a 0x22aa550caa10945)))))) (q (q (q (q (q (w 0x131c3d94cd9898e 0x337626388ae99b7 0x73c55d815f1621 0x333c1388cda99bf) (w 0x1e1e3c3856299b7 0x11743c581c71025 0x132400e4ce386c2 0x33965508b108993)) (q (w 0x2c44672842302bd 0x216a264c4c9039e 0x1cec49c4ce5898e 0x23dc50b89030a12) (w 0x13a42d187590eba 0x8342b48cc70a3a 0x2c441ed83f7199e 0x73c3228cd909ee))) (q (q (w 0x27842ed8ce513ba 0x2cd239dc4c919ba 0x131c438493983ce 0xa40d98118898f) (w 0xd84238845d039e 0x146c38c4ce793ba 0x1e2c4a38517172a 0xd846728645199a)) (q (w 0x137a38cc9dd08ba 0x1c641d38a9119ce 0x10342e08a170ef2 0x73c106872909ce) (w 0x13244f08cdd13ba 0xb940d98b948b83 0x2cd238ccce5039e 0x1e044fe85a919b6)))) (q (q (q (w 0x191426f87190c26 0xfe42e08cc70a3a 0x332c2ed873b07b6 0xfdc66789e119ba) (w 0x170626481cf1622 0x187c017812f0231 0x2f5422e881308e2 0x199a097c9dd06c2)) (q (w 0x146c31182db1272 0x11ac07d834d125a 0x2aa4274844f08de 0x13dc2b4812f198e) (w 0x339466e864519b2 0x333c1ed8c791996 0x199e0e789dd02be 0x1cee4ee8bd51731))) (q (q (w 0x1b04361821b0f0d 0x19140f38cdb05ae 0x1b066638ccf19ca 0x113c23583c91559) (w 0x199c39d84f51552 0x31e426f8a7f02be 0x27740e785c109ba 0x24e428445c18992)) (q (w 0x1764309877911ee 0x1c646728645169a 0x13a42e083eb09be 0x331c28e8cdd19b2) (w 0x278427b89dd041a 0x73c58883f7199e 0x4bc66f420d8992 0x2c441fb84df041a))))) (q (q (q (q (w 0x13240e785c109ee 0x137c5ea8824825f 0x13240e785c113ba 0x176452a82fe841b) (w 0x240c2638613052a 0x168c3b2875d0cd6 0x15742b285670436 0xf6c6728cdd0c8a)) (q (w 0x147427a84df0e32 0x333c4f0820d198e 0x17040978b1107ee 0x2092097c4c9039e) (w 0x4bc1e4846b089e 0x277458884df02be 0x4be26481cf0b82 0x137c097873b19bd))) (q (q (w 0x13242e08b1107ee 0x1b4416a412f839e 0x8363a6801d0d8e 0xfdc1f58a3f02bd) (w 0x184c14485d4898f 0x137a2e0c64505aa 0x240c2e085d58e32 0x168c3b2875d0d8e)) (q (w 0x2c142b489e10a3a 0x1ca46658cc709e6 0x333c2128a3f01f6 0xfc41f5815f19aa) (w 0x336458883db07ee 0x277467281cf0c8a 0x27821f5c12f0992 0x10943948b050baa)))) (q (q (q (w 0xfdc1f889dd02be 0x13240e7812f1622 0xfc43608b3487e3 0x3ec23587290792) (w 0xfe40af8cd5084a 0xfac58883db07ee 0x73c09784c913ba 0x73e13d8712825f)) (q (w 0xf260e381d115e5 0x218c3f68a0f10a9 0x144c104870c87d7 0x158a139c2730a66) (w 0x192447243f1980a 0xa423844c98c9e 0x192c471402d805a 0x54c24d45c18c92))) (q (q (w 0x258c55e85d5825e 0x2f1c5e587d68c8b 0x4bc3ba8b8c8ccf 0x79c35382648d83) (w 0x4bc65346a7825e 0x52436046d182a6 0x3643ca41498622 0x3fe4c380fe8d83)) (q (w 0x22ea264c4c911d5 0xd7c4a346bb8d76 0x1cee09789128e33 0x11bc3a080d90bad) (w 0x4bc4cf818c8ebb 0x3a408a81368ecb 0x1e064c483048eeb 0x1e1e46e864f11b1))))))) (q (q (q (q (q (q (w 0x1e2e458864f1159 0x20965b886511691 0x89448886511171 0x234247bc12f0036) (w 0x2dd2489c8d50c9e 0xc02496c2a10f2a 0x1e74279493982a6 0x13262e084c8928f)) (q (w 0x267e3dc81e70f55 0x23024eec1d51871 0x139c3f549e18d76 0x23440f3886493fb) (w 0x2c0c35e88c0941f 0x285e0cf87ce8d7b 0x1a3251fc12d02e5 0xa040e7468d825e))) (q (q (w 0x2ab65c08bf6839f 0x291e1808a4703f9 0x6420c6c12f0319 0x4bc2304191825e) (w 0x136e09784da88c3 0x63a26bc12f09ad 0x4bc0c9418f825e 0x1276097849c8327)) (q (w 0x126224dc12f0935 0x4bc26c4499825e 0x135609784d489b3 0x119a232c12f08c9) (w 0x4bc2314467825e 0x127e097849e88c7 0x27c24fdc12f13f5 0x4bc56049f1825e)))) (q (q (q (w 0x1d0e09787429583 0x2412571c12f15c5 0x4bc48a4905825e 0x191e0978646922b) (w 0x2c324c9c12f1325 0x4bc49d4af3825e 0x2c0e0978b2c9277 0x2db2586c12f166d)) (q (w 0x4bc00d4b11825e 0x2cb60978ba08037 0x117a48dc12f1235 0x4bc577445f825e) (w 0x248e097892295df 0x19a259ac12f18f5 0x4bc3904669825e 0x2cde0978b508e43))) (q (q (w 0x2eda58cc12f1631 0x4bc5e84b4d825e 0x2c5e0978b1696a3 0x2e32372c12f0dc9) (w 0x4bc5fc4b6d825e 0x2e560978bee971b 0x31725ccc12f177d 0x4bc1ff4ba1825e)) (q (w 0x26e609789b887ff 0x1aba555c12f1555 0x4bc64146af825e 0x182e097860a976f) (w 0x1d4a424c12f1091 0x4bc3ad4753825e 0xebe09783ae8eb7 0x24d21adc12f06b5))))) (q (q (q (q (w 0x4bc0824935825e 0x3be09780ee820b 0x24a4bac12f12e9 0x4bc5344093825e) (w 0x257e097895e94d3 0x17a25dfc12f18a9 0x4bc57245e9825e 0x2f1e0978c5095cb)) (q (w 0x31f25e8c12f1831 0x4bc4b24bef825e 0x29609780a492cb 0x17aa587c12f161d) (w 0x4bc3aa45eb825e 0x2c2e0978b0a8eab 0x23a2097c12f13e5 0x194c32688e1083e))) (q (q (w 0x2fde0f389f093e7 0x11925fcc2eb19c1 0x16c2b14c058e1e 0x21521e3c3a1078e) (w 0x79c2ef4b5196a2 0x62e13d818a9833 0x6262bf81890b6d 0x13ca4d0c9a108cd)) (q (w 0x258c5e44c398afe 0x2343d8418d831a 0x2f260168ce28f63 0x127a628c07102e9) (w 0x12243784c559876 0xf5a242c5b3090a 0xef41a54489812a 0x13641dc85a698bb)))) (q (q (q (w 0xee61ee871f0eb2 0x188c30f853d19d1 0x27e1f4809e98f3 0x63a2a3c8530a8d) (w 0x2240c848538286 0x1b9a63dc08d0113 0x952064c4450192 0x1cec38f4c7d80e6)) (q (w 0x320e328847b09aa 0xc5c0b78a771385 0x9fc4e14a778636 0x4b407880b3179a) (w 0xc5c0be412b8256 0x4ac13c827f1386 0x4c45dd4ca78fc2 0x17c65380b30082))) (q (q (w 0x2eee3df87e100e2 0x4f4653c2e91385 0x2cc13c8cc784fe 0x1ec6634ccb8256) (w 0x329a663c80102d6 0x331c19a8ca785da 0x8c53b8ccb00f6 0x35c5dd86f30052)) (q (w 0x29de40087bf0fc2 0x5c44e180410279 0x1ec6538335062e 0x2ac5ba89c29777) (w 0x1ec6538bbb04fe 0x9fc4144bbb9002 0x5cc18d83171386 0x4ae4008bbb0256)))))) (q (q (q (q (q (w 0x4f406780950de5 0x1a2c49d40cf8052 0x33a5ddc1931053 0xcd418b89c30082) (w 0x3c402a40cf994e 0x33c051827f1386 0xc6c51f8bcc80ab 0x29dc095805500f6)) (q (w 0x66c3f087bf1002 0x1560ca819f0342 0x28e03d831b02f1 0x329c0788c891385) (w 0x1045f640cf8146 0x329c067813502e6 0x325c4e140cf8146 0x28fe65380f102e2))) (q (q (w 0x1040558c851385 0x329c0678a3f026a 0x1efc40080a38146 0x1540ca81a10336) (w 0x17c04b86f2819f 0x5f409980e90166 0x9e403d831b179a 0x5b44cd89c2947f)) (q (w 0x270a53bcca7062e 0x29dc19a827f124a 0x1efc4008a3f194e 0x1540ca81a10336) (w 0x67c3f04055819e 0x2b40be405580aa 0x249609f8192819f 0x15602a87391179)))) (q (q (q (w 0x2d251fcc1104c5 0x75c2a540b5812a 0x2fb61128b0c94ef 0x23d2082c6530209) (w 0x27cc47348f584e2 0x8f433149f38ca2 0x325e20a868c990b 0x18aa653c57b0c81)) (q (w 0x253a663c2950286 0xd241fe8c610a6e 0x101c64743fd868a 0x323e20a849e98c3) (w 0x127a665c2bf0c7d 0x248466b4abd957a 0x2dc02e8b6e999b 0x26a45c94b6f87aa))) (q (q (w 0x79c14a87689353 0x90411d83028ed3 0x90614a82d88477 0x1162667c4e90ed1) (w 0x63a66bc153157a 0x1d6c42a4cd9811a 0x21c2609cc1310ee 0x19020c6cbc7031a)) (q (w 0x2f1e2c48a4f048a 0x52266dc0eb0279 0x12dc5554149896e 0x2aae3878466896f) (w 0x1562423c84715e5 0x16da66ec1bb037e 0x14dc2dc4cdf87f6 0x28de1758a3699c3))))) (q (q (q (q (w 0x2c8a672c74b1605 0x2c8e2b4864b0e76 0xe2673c25b05ad 0x27c355820706f6) (w 0x98c354867907d2 0x1c5a01cc65304e2 0x24bc1ea83d7072e 0x4bc009809e840f)) (q (w 0x18fc2fc815e8027 0x17ec31f409f89ba 0x145401583d686f7 0x14564cb8b028057) (w 0x98c1328c711079 0x110c02786e68cf3 0xebc22f80af018a 0x1a2c0c780150e4e))) (q (q (w 0xdcc0a18b111276 0x1bc222fc6691582 0x24ea373c47508f2 0x176c58c4717980a) (w 0xf7c1f28816980b 0x128c56784a687bf 0x2b3e1d9837887cb 0x1242672cce50ab1)) (q (w 0x21ea674c86700aa 0x191a676c8ad02a6 0xa545864cef9682 0x2e344c48b32961b) (w 0x192c49d4cf1852a 0x26764ce846499e7 0x50c4c4c9890325 0x2a844574b339666)))) (q (q (q (w 0x2aa4474844f0eee 0xfe449788bd1576 0x2a8602a83db07ea 0x31564b1815318a9) (w 0x2dc05c81af008d 0x17414280b797c2 0x2f861eb836307aa 0x6a440480470175)) (q (w 0xef412980830696 0xa142dc8cdf016e 0xd5c1b183d50de6 0x1b42023cbe107ae) (w 0x200445e86530966 0x20e02a81a9036a 0x22f413386531091 0x79c04184e30172))) (q (q (w 0x236c457822510ce 0xf5465b83a500ba 0x234c00d887d09ea 0x11c47083d706c2) (w 0x179c19680ba8107 0xd2c40486231722 0xe5c62a88ae816f 0x142c473851b016e)) (q (w 0x2714547893313c6 0xe2c57989930c8e 0x20c379887d069a 0x238443381e706c6) (w 0x1541ea8357008e 0xf5c1b088d30036 0x194c26e88bc8107 0x11e02388e10106))))))))) (q (q (q (q (q (q (q (q (w 0x6c04682710eb5 0x137445e865310ce 0xd8446980470f7e 0x110c618408387ae) (w 0x23c0a584670cc2 0x1cd42a781130122 0x219c00d8ce90b5e 0x264c323870b1266)) (q (w 0x21f402a882f111e 0x20c44f83d7069a 0x119c22184208107 0x19944c940b788ca) (w 0x1dec28d88d303ce 0x2cea05cc2f118ce 0x6c43380b914fe 0x1f844b688bc8173))) (q (q (w 0x2e4473848108f6 0x27cc53f88bc8173 0x9142af40b98172 0x213444f43638c82) (w 0x54c5bf88ae8843 0x44c210454f827e 0x13d4500442181f6 0x192c53f88e08bcf)) (q (w 0x137c197844a8ccb 0x23427287be8897 0x50c5c6818f0fc2 0x6c433887d00aa) (w 0x2002368c6471266 0x236a368c6d115da 0x99c65385b7193a 0x1a4c04781db12be)))) (q (q (q (w 0xc1c186865d024e 0x77c0f28c110606 0xb5416b828b03ce 0x107c1fb88e705ca) (w 0x15441788c9111e 0x261c0a181030036 0x1a1c4bd868514e2 0x219c4b687e1171a)) (q (w 0x27a500caed1002 0x57c2fc84df0666 0x238432788e709ba 0x1b4433288e91402) (w 0xf04675433390fa 0x190431f8b890ccb 0x18fa368c32b065e 0x1f82332c6410cca))) (q (q (w 0x2e3410c80fb0276 0x188c40089c30986 0xc9c18f831d0632 0x32542d34a0190ce) (w 0x1904332856707ea 0x1d641ed86d11402 0x6c32389330e76 0x40c67343f593e6)) (q (w 0x188c3f082db0f32 0x168c2d3851b18ce 0x199600d89f310ce 0x270c3cc8085182d) (w 0x1b4617882ef0fc2 0x1b4419a8cc10c45 0x219c33283e90f7e 0x2002368c56713e6))))) (q (q (q (q (w 0x6bc0d487e1171a 0x199436883e90f7e 0x190431f85670bf6 0xcac50043e990ce) (w 0x24cc39d875907d2 0xfd44f986470d8e 0x24c1b7835287d3 0x2cc437b81e70a16)) (q (w 0x23c426866111a6 0x43c089818f113e 0x130c0a180fb0212 0x15441788c9111e) (w 0x264c54786471266 0x256c07643f591ce 0x3ec44f808316c6 0x190402a8b110b5e))) (q (q (w 0xfd4400831f0c7e 0x191c499886707d2 0xccc45e89f311c2 0x3b6474887d0036) (w 0x3b409f812b0145 0x69c042808d0f7e 0x18fc2ec89610fc2 0x239c39d8779063e)) (q (w 0x23a41f483f51002 0xccc45e89f311c2 0x3b643e88670036 0x4fc44f8cb302ed) (w 0x27ec0c78ce901f6 0x25843f081a701da 0x200418f863f0bb2 0x23a41f488e707ea)))) (q (q (q (w 0x1de443e886700aa 0x238432389330e76 0xccc45e89f30036 0x9c4009803881db) (w 0x19c40d380a30f7e 0x50c4f387e11002 0x1e6407d810f027e 0x20bc44789fb031e)) (q (w 0x1c7c33a886700aa 0x6c32389330e76 0x15a45ec401393e6 0x22bc46d84a9044a) (w 0xe609f81530a9e 0x14241ed8aef09d9 0x2a84598873103ce 0x227c20488d30106))) (q (q (w 0x2c442d781090842 0x21404687bf0072 0x29c454780ed0026 0x191c57989931266) (w 0x154417888f11c2 0x27cc43e801b10ce 0x1cd2009c333117a 0xf5c44f834d0172)) (q (w 0x2343df83fb008e 0x27cc00d8867010a 0xe60098333117a 0x12a41d2892b0de5) (w 0x11bc21184310a0a 0x27ec07d8113113e 0x15409f8153115e 0x11c414818e808f)))))) (q (q (q (q (q (w 0x22f44f980130072 0x21f402a88670666 0xe61d181548027 0x1442023c1031615) (w 0x84c4b34055834a 0xe8c47940838182 0x2e6046895e8147 0x2a1a058c0b1019d)) (q (w 0x2344f840c1925e 0x3b60d780bc819f 0x4ae08989a10921 0x1f6a0aac1ff08c5) (w 0x118a0ffc8b7033e 0xcce4c9870b16f6 0x22ea1f4cabb02bd 0x113c21e43f5913a))) (q (q (w 0x10c610c8c428843 0x1382288c4210c3d 0x214c402454f840a 0x20a422c46659102) (w 0x23bc33380ce88b3 0x194443946718f6a 0x1d4a33ac91111ee 0xc65c46d18962)) (q (w 0xf641dd83d68de7 0x26f43278b488ea7 0x2d2432488388f7f 0x23436587b08fc3) (w 0x1ed432887c08d97 0x2e60a180b88f63 0x1e5a203c40714a1 0x11ec26b480188f6)))) (q (q (q (w 0x20be23d84da9053 0x219e2f984290ba5 0xcd243ec48913b5 0x173a447c27f05da) (w 0x6bc447489d8bda 0x227e3268964911f 0x2c121dcc6530771 0xd1c06048af868e)) (q (w 0x21f6001887c8183 0x2c3a45ec64b177d 0x193c3aa48d38c9a 0x32619d80c88eab) (w 0x301246dc33b1479 0x67c08248e18c92 0xbb41748006820b 0x23a6497876c91cf))) (q (q (w 0x23ce47986b907a9 0x99247bc5c908d5 0x21fa3a3c5570e8e 0x252c32788030286) (w 0x1f0432787bc9223 0x259610d85e892c3 0x1f024b3c58b0b6d 0x8a24e1c7c30c92)) (q (w 0x192444042298632 0x193c3ff49f390fe 0x2ed46204a019006 0x21ec327887e947b) (w 0x54c4c4893894a3 0x201432587fe9273 0x17c03184a89313 0x2a8636085d2950f))))) (q (q (q (q (w 0x2bbe5af8c8d0fad 0x216a582c90b0201 0x2412587c7d50206 0x1f5c45f82e50206) (w 0x57402c817c9663 0x69c0bb415d82c2 0x2cc442e4b3b860e 0x2ed45658b4c9663)) (q (w 0x1f5c0238872969b 0x8c25c4c8a510ba 0x17c0b04afd95fa 0x1f5c0818b10977f) (w 0xaa42a94bd990ba 0x30160a988a497c3 0xd6a22fc4b308bd 0x94458e44b382a6))) (q (q (w 0x45464c4c179926 0x5760ae81769863 0x91e2ae82470ac9 0x6a620c34d0a15) (w 0x2c7c1234c5583ce 0x17c43d3424789e2 0x32562f7834a991b 0xd5c2828cd112e1)) (q (w 0x326601d8caa92e3 0x16dc28d85671449 0xba419a4a258b72 0x4ec1608136993b) (w 0x5140a987ee9967 0x2ed65da8c46828b 0xd6a623c5ed1565 0xa046704cb7844a)))) (q (q (q (w 0x29b452b88429973 0x3182421ca31130e 0x216a2bdc57b0db6 0x9c447146db912a) (w 0x295e046801a912b 0x338a630ca7f1311 0x24ac4c883d700c6 0x141e64585069323)) (q (w 0x332a645c2e50fd9 0x322c3e24cc18586 0x4360868bfe9917 0x2ffe10281fb0a11) (w 0x2b721b1c58306c5 0x2ab2665cab70782 0x324c34c8c47057e 0x32fe2788cbe988f))) (q (q (w 0x1c8e212872315cd 0x2c6253ccc3d14f1 0x13a443b4cd18c9a 0x2a4c4314ce790f2) (w 0x33a623d891a9527 0x8b2675c225126d 0x10bc49e422d8d3e 0x305e60b8c4699eb)) (q (w 0x311e3728c1106b5 0x320a350c2190d41 0x10a44934cf78962 0x10540a9849e99f3) (w 0x23245bb889699f7 0x225e27f84f9114e 0x2d72464c08d0f79 0x22da5aec93b1236))))))) (q (q (q (q (q (q (w 0x20be44c88d5105e 0x28d244cc3990fd5 0x14146564a358052 0xe9c61a856296ef) (w 0x19443268a60995b 0x1d461a806a94c3 0x1d604a8ae90736 0xe1e1c382190a95)) (q (w 0x238267ec3fb1469 0x1cec38f84d50b36 0x198c18787ee99ff 0x1fe42cd8633055e) (w 0x32122cdc2050fce 0x321631985a7055e 0x15cc2bb82a90dd1 0x2abc2cd8c850ad2))) (q (q (w 0x184410285291846 0x1fc43f387f90e42 0x1de43ac84b90bb6 0x264c509873b0f12) (w 0x30bc3f642058c9e 0x1d8464285730b37 0x81424384cd1846 0x1cec3ac87790f12)) (q (w 0x193c3f887e70ff2 0xc3c2cd42058bb6 0x166e3f387f90fde 0x10723b0c7431005) (w 0x1fb451c82d5018a 0x26e411e86630556 0x284c5fd84eb1646 0x14ac32389930d8e)))) (q (q (q (w 0x1cec3bc86131706 0x2abc40b87310dfe 0x11ec24384cd1846 0x12e425d82050ec2) (w 0x1fc43f387f9140a 0x200c2ed86270c9e 0xaac37442058fee 0x184c5c1852b0aee)) (q (w 0x166c2b985db0c9e 0x284c2b886f10dd6 0x1fe44c98b1711c2 0x22f432787f10fce) (w 0x121c39d87790bb6 0x1fdc401864f0906 0x33fc065452b840a 0x1fdc102852b0e76))) (q (q (w 0x25b440185db0c9e 0xb5c0ee88508197 0x1fec32386c70206 0x1de4309851b1706) (w 0x1fcc2ed864f0e76 0x322c3a187c50902 0x32e3f688030196 0x1ac2102cc870abd)) (q (w 0x14ae112894d126e 0x1a4c20486a703b5 0x9ac137865d039a 0x14ae1128c150a56) (w 0x77410d8c1f1459 0xdf447b8bd68ae3 0xd2c5ed8b2b0696 0x332c4d58b25139e))))) (q (q (q (q (w 0x2c0428945778a66 0x1ac63a9834a8b37 0x187a374c3611321 0x10942f7846f1542) (w 0x8c23a1c34b0dff 0xfb463183990312 0x17442198b588313 0x1d8664985ed113a)) (q (w 0x1262358c3610d61 0xc6c00647f39306 0x143c3ae48e1862e 0x6ac26f48f788d6) (w 0x227e23d889e8357 0x40c59b82e515f5 0x273e0cc8cd89307 0x1a244cb8a3f0171))) (q (q (w 0xe43f44a0590a6 0x27ec3a5848c8fd3 0x31424f448d9606 0x24ec393814d1622) (w 0x28b61c589ec818b 0x171a51fc1530325 0x195434b82910826 0x15e41bc874f0ea2)) (q (w 0x6411f82030b3a 0x9944248371009e 0x248432389b11292 0xecc5798a311606) (w 0x30aa11fc4e919ca 0x104e2ec8291885e 0x4a148c2910025 0xd1c4b844138826)))) (q (q (q (w 0x192c18886e48af3 0x22bc3f28013052a 0x57c3e687df07d2 0x137457687c50286) (w 0x2e4a1f4c7cf14fe 0x4c34382db12f6 0x108c212818d0a22 0x1174426872901f6)) (q (w 0x137c576819507d2 0x1f3c3e684dd02be 0x65458587d487d3 0x1ca426f80fb0846) (w 0x193c3e7815f109a 0xfa43f18a7f0fbe 0x1e84138801a82bf 0x1d642d484df036a))) (q (q (w 0x57c3ed851d0e76 0x29fc3ef864f07b6 0x6a0afc3e90fc6 0x193c323893319b2) (w 0x1e840ca83e90fc6 0x6b43e28143036a 0x1f7c0af87cf09c6 0x27ac009415f94fe)) (q (w 0x12b4257881687d3 0x137611286ae88bb 0xea4035821b0d5d 0x1f443ec84dd0fba) (w 0x2b4c4c943a98f8e 0x1f741d48a4b09ce 0x25ac3f2864d09ba 0x11bc009840d052a)))))) (q (q (q (q (q (w 0x1c40ac81191486 0x1f443e380030012 0x1f3c3e587cd0fb2 0xea649e8cc480e3) (w 0x103425089fd0b8d 0x2dfc0ab87c90752 0x4c14a89931426 0x193403887cf0f9a)) (q (w 0xd3452443a98fca 0x13c43ed81e70a1a 0x1467a878f09ce 0x1658189210f9a) (w 0x193400281eb0f91 0x1c43e583a90fca 0x15641c583e6800b 0xa54009878509ce))) (q (q (w 0x2c0c26e874b0512 0xa4c2954071844a 0x26c43a582950516 0xea63238b0309ba) (w 0x1f72295c7850025 0x1f94002864d00e2 0x1f343ec87d10f8e 0x4a002c7cf0f96)) (q (w 0x12a41f3813f161a 0x2c0c3a585570716 0x1f8c20f87de80e3 0x1c22cec6510ca6) (w 0x139c3f44071844a 0xa544c98a130b86 0x1c43ee8b790026 0x18fc2b385d90b3a)))) (q (q (q (w 0x199c002831f0c82 0x1f5c3e587cf15de 0x1f92002c1950f9a 0x1972038c64d0b3a) (w 0x3fc009459d855e 0x194c48b867081ff 0x283c2ef45a98036 0x6c2d488c910ca)) (q (w 0x2194329885c8b53 0x1c603887d68ce3 0x1a5e3e081a1117d 0x2292165c2eb0595) (w 0x136a3a7c8ad0ca6 0x120445847518ca2 0x119423384150faa 0x215411280b88903))) (q (q (w 0x6c3f687ab10c6 0x27ec0a18bc08f0b 0x19be4fd866f1622 0x107c59386530f51) (w 0x1eea33ac01b0cea 0x4a3d4c08d14ca 0x307435987c98d32 0x1a1451881e70c12)) (q (w 0x19744f3825d0326 0x7940dd821d03be 0x89444588c51822 0x2c9a3e5c01b1546) (w 0x193432588b914fe 0x1f2e00d82250f96 0x22e2457c65314c1 0x24f646c88af14fe))))) (q (q (q (q (w 0x3bc16d82dd0f95 0x1ea40818a0513e2 0x1f743fe87bb18e2 0x6540d981ad036a) (w 0x21e444588c510c6 0x22e449e85970f0e 0x22bc45c84df115e 0x21cc3268c1c8f53)) (q (w 0x19d63d482250cea 0x192c3de47cb89be 0xa34113493d8f86 0xb540ef81e5052e) (w 0x192c432497185ae 0x193441c49fd90d6 0x192c4664a6196e2 0x9c45fb4aa1918e))) (q (q (w 0x2abe04688e511ae 0x2bee432864f10d1 0x11141f080370dd5 0xc4c0b3816900de) (w 0x1b7c0728141019a 0xb740e6867b044e 0x87c11281bb01de 0x7940ef86870c96)) (q (w 0x19dc342868113e2 0x23408181910d12 0x1be60b8012806f 0x25ec01b82cd12e2) (w 0x2340c889f10d0e 0x1eb441e8c1d0206 0x6d432587cf0fde 0x2c9c52881b3035a)))) (q (q (q (w 0x2a8c43a886d0cea 0x1f2c0ca87a9044a 0xdc53f8674806f 0x22dc32688d6806f) (w 0x1f9432487e28283 0x1f0c32687b482cf 0x87e45788b882d3 0xb3649b88fb14a5)) (q (w 0xc4e42e864d10d5 0xf86166851b0c39 0x298417582bd0c3d 0x2c1413d828113a2) (w 0x21a233ac27b0502 0x19d233bc86b0c92 0x192c3f2467594fe 0x19ee4c48197165e))) (q (q (w 0x19d435e833109bd 0x280405c89608d03 0x1b7e0ca81ad036a 0x274a05cc1990171) (w 0xa8c64987a989be 0x1a04198863f057a 0x272447143318cea 0x2584138808d0fbe)) (q (w 0x6b40da86df1222 0x2bec26f81950366 0x101c42c467594a2 0x68c2db85890b0e) (w 0x18fc14485f30cea 0x242c19880370546 0xdec60b82a28347 0x8342aa41a38346)))))))) (q (q (q (q (q (q (q (w 0x1a6427382db05e2 0x3842b3846f0b9e 0xa842f68a8d01b2 0x274c338837b0546) (w 0x16e2106c21f0512 0x162442c85410a0a 0x18fc2f9834b17ba 0x68c01b820d0662)) (q (w 0x68c01b820d1756 0x68c48582a28347 0x155c1a684028347 0x146c2b3814114ce) (w 0xd0466f874b15ba 0xb540b486c307f6 0x3bc0818085011a 0x83618989d10d7a))) (q (q (w 0x8345e58c3315dd 0xbc406e80d300e2 0xa2401b82db0f2a 0xcc40d189d1043e) (w 0x316c2e584f6841b 0xa94237440784e6 0x3ec089801d0c3e 0x83420381411832)) (q (w 0x274435e8289006e 0x155a106c1a30626 0xe2c0f3850b0e6e 0x159c28d8141069a) (w 0xd0456e83d707aa 0x2340b483fb19be 0x2744189820d010a 0xcc401b86bd043e)))) (q (q (q (w 0xbc456c420d8346 0x2ec19a83d7042a 0x23449e81b507f2 0xa9653f80850992) (w 0x9c441e8b3311c9 0x57c37144078112 0x24f420385cb8206 0x6cc0d681b518c2)) (q (w 0x19ea340c9fd032a 0x11bc00e89a502ee 0xbc406e80e101a6 0xcd416d87950d82) (w 0x29fc26489fd0d02 0xcc40d1820d054a 0x101a0d1c289006e 0x68a106c93d0332))) (q (q (w 0x192c46842a58f22 0xa04006433191ae 0x2340cc895e880f 0x18e422a894e8cf7) (w 0x33842dc85b70a82 0x209407080d3080e 0xae418e841f16b2 0x2982203c2a50346)) (q (w 0xa1429f8cdf04a2 0x15064e8808d02d2 0x101c04683fb0f61 0x68c15c8541083e) (w 0x194443f4407854a 0x124400e465190e6 0x1b643458b991486 0x68c183803705fe))))) (q (q (q (q (w 0xbb44cd47378512 0x1cdc0ca8aef1572 0x275406c80d30ca2 0x107c5ac82a3104a) (w 0x68c15c831f063a 0x502069c407054a 0x1b4c19281e70cda 0x19b618989d1060e)) (q (w 0x1cde439864d1101 0xc6c0a08c3d14c1 0x1cdc369866d03ce 0xa2420380d30626) (w 0x87c0d182b9060e 0x1e745c040d3854a 0x3842f6889d09e6 0x1af418e8b590546))) (q (q (w 0xa9406982b913a6 0x28dc27b40d38346 0xd2a070c53304e6 0x68e0ee8ac71356) (w 0x1b1c335862f0609 0x28642aa42a39362 0xa8c39e874d1292 0x4c2748737052a)) (q (w 0xc4c0f3821f006e 0x2984282818a8547 0x1744573870d0be2 0x140427989d101a6) (w 0x1fda151c2a3054b 0x27c2203c8050c9a 0x193603886670206 0x17642f88ccf0025)))) (q (q (q (w 0x101c32680f10596 0x298404687370172 0xa04142827b02d2 0xdc0f382a304ce) (w 0xc4c4e8821f01a6 0x1b1c0d18bf28547 0x743bd874d05b6 0x332c2b385770aaa)) (q (w 0x16d42dc84e709ee 0x14cc13980e114f2 0xc6c3868a6081c3 0x79c2a085e915de) (w 0x274407081410546 0x1c40818037043e 0x2b2c5c641a38626 0xc5c39b84070286))) (q (q (w 0x199a139c3070626 0x15040d185e9050a 0x79c038810304e6 0xc4c07081410546) (w 0x68e01b821f13a2 0x68c17882c70c3d 0xc4c07081410546 0x68e01b821f13a2)) (q (w 0x289c009851b1291 0x1a945478329054a 0xa8c0d1854104ca 0x2744070814103ce) (w 0x29fc01b8313043e 0x235c32488d481c3 0x66456588528347 0xf52139c08d0286)))))) (q (q (q (q (q (w 0x175c00942a387ee 0xc642ff863e854b 0x16242c388250696 0x92441242cb883e) (w 0x107c32085b714d6 0x16e427b802a8493 0x209429a83590452 0x32e412485890596)) (q (w 0x13a4009402b883e 0x20942b382290aaa 0x107c140827b0492 0x142c3cf87468493) (w 0x16e42db851b0ace 0x1a945388a8f0492 0x27bc0f382650d46 0x275410f80370056))) (q (q (w 0x92653f80e1083e 0x7418f8ab90921 0xb2e2f98be90c7e 0x2b542a0ca6b1049) (w 0x155428d8567089a 0xb2c00984e914a6 0x1aa45388a8f0d16 0x79c13286a30d4a)) (q (w 0x87c01b84f313de 0x107c3d8808d13aa 0x1502165ca7f01c2 0x2d122a0c41f0c1e) (w 0x2ae4333831f01e6 0x7742894577832a 0x44c32882950bbe 0x15042d58cc3003a)))) (q (q (q (w 0xdc00984f7089a 0x92428282cb13aa 0x38420f87b1011a 0x15dc5a642cb94fe) (w 0x18fc5668307063e 0xb2c2f9865110ce 0x34c01b82490a0a 0x38420f87b1011a)) (q (w 0xac4f742cb94fe 0x18fc00985d90e92 0xfec4ea821f0452 0xa1466f86510ace) (w 0x38418c841f14fe 0x6a45b7402b8596 0x86412480850176 0xfec2c4802b104a))) (q (q (w 0xb2c142834119be 0xae53f80e1083e 0x38618e83191049 0x2bd42ac838f06f1) (w 0x79c0f281db0cbe 0x194c43942498526 0x194c3fb42cb90f6 0x192c43d43798ffe)) (q (w 0x6b44c4866510a6 0x1a2c1c7c6bd032a 0xac01b82650d52 0x150609382fe889b) (w 0x15de4de865316e1 0x9844cf8271141d 0x161e015803704ca 0xdc0da827312c1))))) (q (q (q (q (w 0x24f22d5c02b13a6 0xc641bd45ff811a 0x1ed432988c886f7 0x17641f04649811a) (w 0x1664539876905b6 0x29c42ac85550672 0x13a416686a309f6 0x2342166c609126e)) (q (w 0x19021f0c8b70ca6 0x14ec1a585770b1a 0x17a40ee8513183e 0x2a0c0d486490b52) (w 0x654015837b006e 0x2e340a187808b33 0x484081859906f2 0x4c14a84f7006e))) (q (q (w 0x214a2ccc02b0596 0xde432481430f02 0x166403881a7035e 0x4c14a8037032a) (w 0x15da2ccc02b0596 0xf842cd853b0e0e 0xdec01b8267059a 0xac165801309ee)) (q (w 0x25ac1298640859b 0x2e341828379027e 0x1b1435f868b130e 0x15dc03881031726) (w 0xcd416d82ef05e2 0x4c14a8599059a 0xac165837b006e 0x26ec5cd42cd9926)))) (q (q (q (w 0xb341bdc6410896 0xac1bd42cd8056 0x1e12166c2cd043e 0x1eac13881630332) (w 0x1fb21bdc02b10ca 0x19c4532837b15da 0xdea166c2cd0056 0xac33887ed14ca)) (q (w 0x2ab21bdc2cd063e 0x112e4df85ed128e 0x294a29dc7910599 0x2c7c1f084e91772) (w 0x1b5c36a89211426 0x4c27b829505fe 0xb2c2bb82ef0896 0xac0698037043e))) (q (q (w 0xb3418c831d060e 0x137a069c53b06f6 0x274c52880370dbe 0x273a10fc0d30056) (w 0x1ea2166c587127e 0xb321bdc0d30056 0x6b44b08a01011a 0x19d417c837b036a)) (q (w 0x274c52880370a02 0x1552166c0d30056 0x1a4c0ed8559159e 0x231c342865d14e2) (w 0x9c44e783091056 0x6b44b08b3f1402 0x1e1c3138037036a 0xac4e981f714a2))))))) (q (q (w 0x274c26f823d01a6 0xb3601580d3059a 0xdec0d685ab1401 0x29444e9821f059a) (w 0x92210fc0d30056 0xb9407782650d26 0x29c44cb81cd0cba 0x231c44688e30fbe)) (q (w 0x9c434286891056 0x19ec4e7830904da 0x28042d58911011a 0x6cc0da81ad12c2) (w 0x1efc11a837b032a 0x2bec4e98627006e 0x8a40698a510f0e 0x3be10f802b0026))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,8265127751547974066200),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1982578),(13,46),(14,1753174),(16,127242025229758921382625287),(21,132506855677999),(22,14429577351),(25,127558852821160),(27,128651517878315),(28,129207784661131),(35,4722776342875020197913),(42,7416298266895443984529),(54,1450038),(55,16980582514),(56,123155503915032),(58,114362967793803),(60,614088687900872197106937569428),(65,1139543212648169641),(68,1771099123350495215630),(69,14430126281),(73,174245177351909006016041879820547385737248),(78,130307833077937),(79,139104932864188),(81,129207314751630),(82,576527279736946744),(83,139104932528309),(87,1558296054712582203),(88,7711585796857854591121),(90,7674566196924947456136),(91,846853145309220564801958363154),(92,2176931999321182937105),(95,12618090910408166268950),(96,127007083077774),(98,576510785048805395),(100,2028471242300489109506482273075206),(101,9150287690829002579996),(102,127242468005662085500534803),(103,1771099121151471960081),(104,846764701413171340),(105,1139547610626924591),(112,9335169517162608263297),(115,1612413468148555814),(118,7674638252319962136712),(119,1139539357243162671),(127,126035128894307208792604731),(128,98968060395688),(130,508960090314432537),(134,11437373171306787553299),(141,14362542231),(142,13577312604388663763017),(147,2028404386284037923462673126735878),(148,92918531571846),(149,3210102802481504583694),(151,1585329197751664657),(160,1135033564968001638),(162,10469728283),(163,76473598089726430331855014),(164,8965694149300729634845),(170,35063091916325800731099158),(174,8043627180838777684114),(175,123709487775768),(179,1135043455740813336),(180,1135030261064409104),(189,6936745973573070520459),(195,2434136767347830231678982132613144),(196,132506923409546),(197,1121528812595183789),(198,1288149350664634390),(199,157232310468622),(200,157232310435854),(201,157231907782670),(209,1135043460975304806),(213,15100780689),(219,80273610948643),(224,98967590600871),(225,94018043199622),(226,74962367019223544285446278),(227,124804368777350),(230,14905419600110310195234),(231,132503232192683),(232,95117554827398),(233,99515601338502),(237,194621209362531),(241,132505379938449),(245,133605360902291),(246,10847144907794660253702),(247,10847144912193310744582),(248,1121528812594897041),(249,11275657350),(250,15436406918),(254,14020088512500852293692),(255,1035951069798907937),(258,9298240006267967348906),(259,1040451924674093198),(262,41875550002095447414129860346103644174),(263,14020088508102268911676),(275,2170465435547780508135207559380998),(276,16980533429),(277,10994736874783114616842),(278,14905446625006609326090),(280,11544125578),(281,15704875146),(284,3367548648892260790728930442054176270729756678),(285,1414190210337841178),(287,11693395901397533929811390012770551132068507861026),(288,11437499272096353927190),(289,98967926169768),(291,9187573052624927801524),(293,98967925956662),(294,11585037196439035723823),(295,61661120465599488792330378),(313,2213875027064503115793),(314,8892109854235006476430),(318,563013731606028348),(321,132506654679185),(323,131953543487632),(328,94909679837262884020650043),(333,11289920813158069854226),(334,11289920815357093109778),(336,12081062034),(337,132506252296334),(338,124258908258418),(346,127243722429311588778786836),(349,1012721393541574235948188811274),(357,131956428775482),(377,136904701190297),(379,7627107077052457967525339045756980),(393,138553498542134),(400,9334867740801054752921),(408,1135039062928793702),(409,8080367529002049134614),(415,1468229558783762438),(416,16175136913),(417,14794739153262386675778),(425,1468220762355195910),(426,1468229558448218118),(429,576493741612023834),(430,1040449725651321031),(433,139103993348269),(444,1080987066341269532),(451,136355549880457),(455,10552672649220161806350),(456,129206576586950),(457,1486237360156401674),(458,1486246156249423882),(468,21270183513565901759080624585122897954),(471,4722803382066446860314),(476,15200626076826045120544),(483,1062978718636023947),(484,9298240006262598221958),(495,117269494288329120636485649),(496,1080990369439555686),(498,120410617381010),(499,133605361377482),(500,1058472919313989746),(501,94909310618605151255388186),(504,9298240006266356580493),(505,2535600817311215543840439949131810),(506,8855446079355061403737),(510,76473708761182573151494313),(511,4722848401019082522671),(513,114362498007115),(514,1085494518957547689),(515,1135030261869715484),(516,14942159963120948363279),(521,94908757481990923963826235),(526,12470404365078758055954),(527,16980582641),(528,1103514964244193426),(531,129758144512172),(536,576944138164639343426764243097),(539,1540279456911474743),(550,76170960437098595737714702),(556,576510784042172430),(558,117269494288334069109948482),(559,2596396046595079620666413895909405),(560,1540279456911474758),(561,1540279456911474710),(562,1540279456911376406),(563,1540278906820018198),(566,968389381894381715),(569,116009685147786),(576,846825948315481241548315213846),(578,16617317561419301641935026824428068870),(580,114362498031755),(581,1116976276981882938),(582,62868865472891173176868886),(584,1288077325875019790),(585,8966099522201434030248),(587,30226318708690562383929350),(588,1558296054712647754),(589,1558296054712647706),(590,1558296054712582170),(591,1558295504352788506),(601,576510784109502506),(603,8458366497383761163933457907425306),(607,4722803382067185033238),(608,10738204726),(609,1288082823701569558),(610,465523393786755840861655188370248951742470),(611,1139544312092827857),(612,138555110064257),(618,12987084341976316444752),(619,12987084341976316444704),(620,12987084341976316379168),(621,12987084341976047943712),(622,21270183498708504413061611276277768226),(624,29922832695026112912244742),(626,15100747921),(629,194620672491619),(630,194621209395299),(631,32040223946946570214768650),(633,15705358563),(634,16242229475),(635,16242262243),(642,16174973137),(643,7261360160768999016161786257309768),(648,9187568539678109270162),(650,2482304),(658,6936754982421794029713),(659,139104530112700),(661,1017933926738837618),(662,130306088214726),(663,9297861641219789971484),(664,891425031574052344718489354278),(671,136905372278929),(672,427411269541433626037819477481425268195334),(675,8855486620552029077654),(676,623996742093032377854448730280),(679,259997331267128355574866067462),(681,282270278373146871828672757766),(696,8671010170416453214247),(699,8855446060664706367617),(700,132505581199499),(701,76473524293741836055969961),(706,12618090910408166268998),(711,132504708325518),(718,117269494126184688160931874),(726,8892398123648451748008),(727,1288077325875019802),(729,15089733922307694616582),(734,940873120095320660024565923891),(735,14942272563556993163270),(736,136355549028477),(741,123705259122711),(742,1117015867252736089),(746,1558296054712647739),(750,9298276025712023183453),(751,16624574905800796888285198),(755,9335169527061703123174),(756,1734183115005916004366),(757,188030850195478),(766,87964554371089),(767,9298239956233677561871),(770,1135041812513841332),(773,7708187196958688130282974519984208),(775,132506990731433),(784,1121530461661241528),(786,98967590600758),(789,3209985700644520198170),(791,767614100285683728870908674075),(792,132503232192566),(798,14020088509750865256508),(801,32039338462675541940101126),(802,3394610782212584636438),(803,3539072),(804,8855446040870610395151),(810,14351864145614343323654),(811,1035945575596540038),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(819,123155504037921),(820,576514084792041504),(821,3547451),(823,5756032739715620012054),(824,131956428775478),(825,14698496147),(827,138555109154870),(828,91282754871981364071415822),(830,129206374768782),(831,309519165923766777377276010522),(832,5111761499347095715273127332495374),(833,3383583),(837,3514655),(838,576511335945879578),(839,1121524407836917814),(840,297135834677144667480610062360),(841,3187043),(842,3187015),(843,1117015862554853409),(844,139104933011640),(848,128102769434758),(851,4722830383870988599310),(853,316946806048744545341571121166),(855,21270183481367067735327128900281384994),(856,1040449725651288206),(857,4125806661722910743014263376384913609589063714),(858,11326751249810657181730),(860,130306356682952),(861,8855491120847081283680),(862,138554573062273),(864,12416606359),(867,3547447),(869,74961296707196870690463759),(872,38690238350585758451458080),(877,14630174747),(881,14362542103),(882,576493741612089370),(883,123314123386405015691821122),(884,15503909072),(885,14942313105852063088706),(886,80273610948709),(887,1035908187906162790),(888,15052993570294320398402),(889,126458199761035),(892,103915124400182),(895,136905506873557),(897,1080944184179867760),(899,16979992749),(900,76171292834334579537576138),(901,3449175),(902,9298280541963685331113),(903,3514711),(904,101716369547318),(905,98967590625448),(906,132506990280809),(907,576509136654090262),(908,118210990121095),(910,702641815480746012),(912,544999334170386520),(913,8966135551550423122054),(914,1090000867430719627),(915,3514715),(916,15503909074),(918,1116972981198831736),(919,1053922586415644778),(922,576509136654090295),(923,138553498542138),(924,1843233),(925,3383424),(928,133605831098514),(929,1121529912308105416),(935,1080987070502019162),(936,12987052816778656350240),(937,13758939278),(938,544997684231667760),(939,563003285842886688),(941,4722830383871055749134),(942,133605831139538),(943,8194989824935212046459914814971951),(944,1139547611231699159),(945,2089335797133173826439968242941962),(946,2066283055127843782678),(947,118211057139847),(949,9298140877039728304144),(950,118211459817607),(952,134702188167317),(954,7932820613957418115208),(955,563003285842821152),(957,136905372786872),(958,14698102923),(959,74962256262186359060906016),(961,13651113095330338922551),(965,1117024663614005338),(966,309519165923712734181814820878),(967,1094498968963571858),(969,119861129461783),(970,12416606354),(971,13872496542763753201752),(972,1288082823433101326),(973,127008761233542),(977,85772108693537),(979,136905574211810),(980,136355549282433),(991,9150666023438097121409),(996,139104932528242),(1001,16617195854582279560451134473835200518),(1008,9298276004824792498305),(1012,15772434651),(1013,129207784521866),(1017,1589821252104241226),(1024,113643491678320666228826199),(1027,5387070839946763231283),(1028,118211795427475),(1030,80273610948662),(1032,80273610948666),(1033,127008761372838),(1034,6936754982421794078865),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1612398074918617126),(1040,3394610777814538043406),(1044,106390195037559124419862560),(1046,14429634643),(1047,7140022268266373270872677690245152),(1048,127008761372806),(1050,4103505916690493054526937070523963172245274690),(1052,1135006073687965820),(1053,117658549936273),(1054,1080943079298834479),(1056,810742502202146832),(1057,1032518461565258786913173037082),(1059,576524531696025650),(1060,576487143736950822),(1061,11437499272096421175334),(1062,15503909014),(1063,1135030261869674529),(1064,127558852731046),(1065,1288061931168702478),(1075,1139544311086096562),(1079,1117015867252219962),(1086,13960265867),(1095,103365435662481),(1097,14631002247),(1098,9150665990444492906513),(1099,1666464917665529957),(1100,129207784546442),(1102,1139547611231699154),(1103,106390084357094681826557981),(1104,9334831712004035788945),(1105,9298167937122211668057),(1118,563013732679901276),(1124,1080943082922696719),(1129,563003285641101341),(1133,2332724718724998253256490438705158),(1136,103915124400275),(1139,101716369547399),(1140,118211728253063),(1142,9298276039463032750258),(1143,1008885488952279089),(1144,55617266144289887205113992),(1145,130306356625550),(1146,1360149213027319825),(1147,1094502818059575506),(1148,1400645875545718798),(1150,9150621011627119288416),(1151,94017909022854),(1152,1053962174002176150),(1153,3449209),(1154,576491542320398358),(1155,123151745507355),(1156,129206576095371),(1158,126458467762203),(1159,13060772240176380764199),(1160,1117024659453255707),(1161,1117024664419311718),(1162,576527280542253112),(1163,1035951066040360999),(1164,128107064926350),(1165,576514084523606048),(1166,11585118260682304167978),(1167,2515308503280075497729613917339700),(1168,3481959),(1169,4722884455657577693222),(1170,157240564826126),(1171,15772377298),(1172,9150666051479267770566),(1173,14430109831),(1174,6604655040650330390664),(1175,14228791441),(1176,116561857282187),(1177,3547423),(1178,238046415110158),(1179,11142297321521979711530),(1180,3357577669831729266702),(1181,3506304),(1182,1135039057157431312),(1184,139104933011682),(1185,129207784546474),(1186,110514207334542),(1188,13208386729564038815782),(1189,131951865233435),(1190,11142315338119512449038),(1191,76473708761179823500034248),(1192,896295497529737232),(1193,981894127019573334),(1194,123708346867854),(1195,1135043461982617785),(1196,14351864157160289263626),(1197,118211527385238),(1198,1085495067773821104),(1200,1117024658647949328),(1201,1288079525166710806),(1202,6308998163284021657614),(1203,1085481873164337325),(1204,914316493377454108),(1205,1139498677192310924),(1206,1843353),(1207,103914385932346),(1209,16175079584),(1210,4722884429816101527578),(1211,720660062952030265),(1212,3514721),(1213,3449143),(1214,37782510941179011878092822),(1215,707150362641645626),(1216,3383643),(1217,4464359791306953932825),(1218,2842939),(1219,3416379),(1220,1135039057962737692),(1221,1134987379708313724),(1222,1008886590141939808),(1223,1085496717980573866),(1224,127008023118022),(1225,3440768),(1226,14698520730),(1227,3481903),(1228,1396217593001721878),(1230,284752808613717738307371589654),(1231,1035907082286850064),(1232,1292580927314640918),(1233,9150666051479267508390),(1234,3209985700644520198158),(1235,3088727),(1236,10588949044705781800982),(1238,129207314808967),(1239,810742502202245148),(1240,3547439),(1241,1117015867252219958),(1242,2892119),(1243,3416445),(1244,563012083009585200),(1245,15906644173),(1246,1080962878159519856),(1247,1139547611231699122),(1248,1094504467595583658),(1249,1135043455203942416),(1250,3416411),(1251,2842967),(1252,36572035410388215885144078),(1253,118211460276366),(1254,111829881506892948957519927),(1255,1288055333897584657),(1256,138555109933185),(1257,136355549806721),(1259,1135039057694302232),(1260,132506923581645),(1261,114362498023558),(1262,9298244509318174343337),(1263,14698561675),(1264,9298240005718076661856),(1265,13208413754460270542886),(1266,98967590600762),(1267,14351864159359312551942),(1268,9298244509318241452204),(1269,1094503917571063974),(1270,12765709902292852490266),(1272,1771099121151471960078),(1273,138555109154874),(1274,103365435777184),(1275,9150670557827942449320),(1276,126454307012635),(1277,70370891841550),(1278,138554572283958),(1279,1094503917638443174),(1280,1117024659453255708),(1281,1135030266030686301),(1282,136123914096138966376646545428456040177678),(1283,129206173802669),(1284,76171182131337843545833642),(1285,1080987070167130256),(1286,127007552815239),(1287,1080990361922691111),(1288,136351858401432),(1289,3449203),(1290,6494024117452704669832),(1291,83569393745953),(1293,9150566928848098377817),(1294,986406530189934742),(1295,1035947767102824487),(1296,35063091961344752762634262),(1297,13288718417),(1298,4888575750733854282908680588066872),(1300,32039338462675541940060166),(1301,9298212975316300472413),(1302,12766061198457352970266),(1303,57495520299320238845096499909224529946),(1304,3416435),(1305,11142315338119445266446),(1306,13959880839),(1308,13651153631026661179442),(1309,9150634525731381903510),(1310,119857236647963),(1311,1288079525166628878),(1312,133605092409491),(1313,133605361377430),(1314,11585037213481465954351),(1315,309521584070553912365539541018),(1316,129207314727054),(1317,129207784038539),(1318,85768417001505),(1319,1139543212648317098),(1320,136355549028410),(1321,108203104088588605979025455),(1322,16980541501),(1323,139279),(1324,139104597450987),(1325,1008926173768163386),(1326,1139543212648317100),(1327,13651108582383788974135),(1328,9298167918433735606401),(1329,224308023312483),(1330,1843345),(1332,86446830160536372779540512),(1334,11585073225236054728730),(1335,32644945066126123295170586),(1336,3416427),(1338,1103514963975757970),(1339,1117024664621220021),(1340,76171219020334487643259057),(1341,1396163716999209010),(1342,139104396075189),(1343,1974497),(1344,129207314825370),(1345,139104932765884),(1346,139103456174248),(1347,14698012811),(1348,123709488193686),(1349,1094495120404332698),(1351,3449191),(1352,127008023068814),(1353,1053968764360220726),(1354,9298244509314483322985),(1355,9150670557827942711496),(1356,118211594502279),(1357,986406529518493846),(1358,132506990682288),(1359,1135044011537268948),(1360,138554572284005),(1361,128646484713515),(1362,435806883542358030672054009992),(1363,16711614569),(1364,1121530463741853896),(1365,1932092074401251350),(1366,9335174031206992150696),(1367,5111761500856887597461936594403345),(1368,133605361361050),(1369,16712106153),(1370,9664118799),(1371,1121528814205984944),(1372,123155772473377),(1373,1139547611030405333),(1374,1292583126337929242),(1375,9298276032309361516649),(1376,576514084792107040),(1377,15101173963),(1378,563003285842837578),(1379,127007620407462),(1380,1099011915513651410),(1384,9150666051479267508358),(1385,1896078671618916402),(1387,981883686357368922),(1389,16712081577),(1391,1094504467595583665),(1392,16712097973),(1393,1288061931168702486),(1394,8043483048051938164750),(1395,133605831123122),(1396,13959913611),(1397,79171347234849),(1398,1843357),(1399,123155772538913),(1400,139103993348301),(1401,3408000),(1402,13355929156955920621615),(1403,14430126151),(1404,9150666051479267770541),(1405,136355549028406),(1406,98968060395691),(1407,1121529914053189863),(1409,3473536),(1411,129758144340138),(1412,1139547611231772903),(1413,576510784042172438),(1414,4722884429266077171738),(1415,119856968712215),(1416,70370891874326),(1417,8892398125847945208020),(1418,111063963197575),(1419,563016481593065532),(1420,576529479565672540),(1421,1053962173532438726),(1422,139104933011692),(1424,55616491349509745386070151),(1425,563013732679901244),(1428,13577366650333038387277),(1430,103375185313602399407587400),(1431,1080949682677350433),(1432,9150593950447943024690),(1434,576524531696156754),(1436,8634085150470546735193),(1437,707149814161375293),(1438,9150639029324163661929),(1440,1950088878576943126),(1441,14430126215),(1443,133605831139541),(1444,1116991675178483832),(1445,1896072624640639046),(1447,37782510941179011878010897),(1448,69518843086589820649463840),(1449,1121514518809747640),(1450,1058472370631721099),(1451,896308694488260742),(1452,12685041810),(1453,1121529913046376658),(1454,4908897787115657044928363512463382),(1455,85772108308513),(1456,139103993176252),(1457,9150688575523980214422),(1458,14430126103),(1459,9335146994218279608473),(1460,1139543212648358057),(1461,85765866831899),(1462,601692661014597148005957599258),(1464,1008905284121591904),(1465,900812294585450633),(1466,6789217058629136621704),(1467,74962293200719308109021382),(1469,14698102867),(1470,76171477310752275358351477),(1471,15772377242),(1472,124806650757288),(1474,133605361377415),(1475,139104932765880),(1476,8265123213312120324128),(1477,9298240006267967250602),(1478,1288061932712206361),(1479,16711999657),(1480,16712007841),(1481,11437499272096421175318),(1482,28455182449),(1483,252561531298705554139634548742),(1486,64080005226082965445083276),(1487,810742502202212376),(1488,563012083009732650),(1489,1053941280395296874),(1490,136354072559643),(1491,61662153550824910076674192),(1492,136905372401833),(1494,16980476061),(1495,139104395829405),(1496,9335174027362258354361),(1497,16980541597),(1498,14631010331),(1499,2213875024314650247182),(1501,70370489188366),(1502,3039519),(1503,119857170497679),(1504,79168729899023),(1505,98967925956720),(1506,8597011493599558443158),(1507,1139543212648317101),(1508,127008022585482),(1509,123154966257689),(1510,101166680875153),(1511,1035926881885814886),(1512,10552519474048621871126),(1513,1089990971021230278),(1514,1103514965116666071),(1516,8264825962540426330138),(1518,132506990485680),(1519,1630433370859986986),(1520,282270278373169389826809610246),(1521,76171477315286115515269330),(1522,1094504467595583690),(1523,7627107077052457967525339046019156),(1524,1139544311555875029),(1525,16979828853),(1526,4722848400468722704410),(1527,1288061930967343126),(1528,981888633891168346),(1529,1396163716999208998),(1530,103365905481785),(1531,31131869213123432084062222),(1532,16711852213),(1534,1085496717980950733),(1535,1612345298024603689),(1536,103915124400267),(1537,1058472371437617291),(1538,1008926169741352987),(1539,1819518574713471015),(1540,14429634631),(1541,968367938397724810),(1542,1085470876638642321),(1543,138553095847963),(1545,91282533493029285021474830),(1546,109412398870107956040917039),(1547,16980582643),(1548,31131869222130632009891854),(1549,123705595469969),(1550,1135035757279698987),(1551,127008761258150),(1552,127008022642823),(1553,123315045737123898500644930),(1554,1089991520709935306),(1555,129205905006731),(1556,139104597401773),(1558,8560244127685135614088),(1559,123617129618052973334986786),(1560,64986551913254707258335368),(1561,846763051944411281),(1562,13960044683),(1563,108203325476538538166509615),(1564,1085497817761079469),(1565,14429085719),(1566,1135039612953878697),(1567,14698102859),(1568,1612398074985766950),(1569,64079857652130375701569672),(1570,127007552839815),(1571,2596396037224760788993072257359898),(1572,1914089222441812010),(1573,15772377235),(1574,127008023060630),(1575,16712106041),(1576,5903665253400882323595),(1577,132505849176203),(1578,6912663591),(1579,8670987639219748421766),(1580,9298280542513911201996),(1582,130306356633800),(1583,963853889651286074),(1585,132506923409578),(1586,12765583798204147130397),(1587,16712007833),(1588,1139539912569716924),(1589,1085496717511073962),(1590,16711360617),(1591,76473708765686172376072372),(1593,1134992876326101017),(1594,1080987065535692849),(1595,8264992619920727711840),(1596,1121528812528042168),(1597,1771099123350495215633),(1598,71333560125763489681776779),(1599,1612416766616059942),(1600,1135041812513849533),(1601,544988887400505424),(1604,6789163015433339715729),(1606,136905506963637),(1607,12765664862997775466522),(1608,1837515931799576582),(1609,139104933011644),(1610,1121531013698781384),(1611,4722884447410435317786),(1612,435807185773817442327222927495),(1613,16174424169),(1614,846776247560437913),(1615,1139544310817661106),(1616,134705946779861),(1617,11437526291494759424041),(1618,56825306493165181198278796),(1619,139104396075196),(1620,203417369329699),(1621,53199119357155448965939336),(1622,129758144364683),(1623,13208337187767570735142),(1624,1139543212648317117),(1625,815239503753166984),(1626,132505379881158),(1627,4722848401019082498074),(1629,1085497818096500936),(1630,136904768422005),(1631,1094503917570711699),(1632,16980058293),(1634,1090000317137928327),(1635,34759827313132582266470429),(1636,133055605555405),(1638,15680250435441118732358),(1640,563013732344275036),(1641,133605092925590),(1642,1094498418939273366),(1643,3357676757270472687630),(1644,1288055334098911249),(1645,7859141725702904242312),(1646,199018785882147),(1647,132506990280849),(1649,127008022544518),(1650,576519582752784426),(1651,1053968764360220730),(1652,4722911471756710117408),(1653,91277847448039477437923375),(1654,131956025983003),(1655,576490992228941846),(1656,4612203964823819755545),(1657,28723617905),(1659,4612231007314721300560),(1660,133606435152085),(1661,12765664862997775466555),(1662,132501285773447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208577 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273c10fca6512c1 0x244418286d90d16 0x294414a89d3006e 0x34c5008afb01de) (w 0x2bb44e940ef8056 0xc7418c87be8493 0x34c12480ee859b 0xc4413940d38056)) (q (w 0x31ec47a883d11ca 0x1a0434482d1132e 0x6544fe8037071e 0x11340d68989127a) (w 0xac35e81b50bfe 0x137c35e403781a6 0xae01b802b01a6 0xde43d864b1101))) (q (q (w 0x34e0ef82e105ad 0xc0400982af0d65 0x281410e8b0905aa 0x261c518897b0286) (w 0x1a1434387cf0fb6 0x124432581df03ce 0x234138808913e2 0x1f7c4eb801d0dc6)) (q (w 0x57c3e387a10f8a 0x15343e687d10fb2 0x6d40ca86090056 0x22626f8a7f035a) (w 0x153435989350edd 0x2ef45c640ef8056 0xa5427f84f90b86 0x77c47c80d28493)))) (q (q (q (w 0x14e463440ef81de 0xcbc1958b871722 0xb5601584df04e7 0x2f9427387830025) (w 0xdee4dd8ac30aba 0xdec1a5844f0e51 0xdc30f85390bb2 0xdee53f832f1722)) (q (w 0x20dc16e830d0d65 0xa546788cc714da 0x15c416c438f8286 0x49a106c02b041a) (w 0x2edc3cd82230022 0x23942338311069a 0x175c1388269081a 0x17bc1068289140a))) (q (q (w 0xe3c00984f10f4e 0xdc00e85eb0286 0x25ec38580d306f6 0x1a1434389871462) (w 0x17fc4c481030322 0x140416a8aa1127a 0x654304802b0a9a 0x137c53f81ad036a)) (q (w 0xa5401b40d38112 0x1ccc3a2853109da 0xb6416b82a90cc6 0x9b4134897b151e) (w 0x192c4f886871056 0x40c55781e70322 0x2a8449e85ff0662 0x2d4201bc02b0a9a))))) (q (q (q (q (w 0xcac04f420d907a 0x6d453f8089006e 0x34c30484df032a 0xac27a87e8806f) (w 0x39420d80cc813f 0x3360a180fd0532 0x34e184828f0601 0x1d8c04f80cd10b5)) (q (w 0x87442f88570a02 0x98c42a80b90446 0x4c55a87ab04e2 0x27c1398860813f) (w 0x265c60b801301a6 0x1a143438689130e 0x2ad442a88530286 0xdc43289fd0fda))) (q (q (w 0x6b40da81950056 0xde04484df14fe 0x226081819d019d 0x132413382851386) (w 0x25cc264409f8cee 0xfdc26440b9806e 0x68c1a689ea819b 0xd428481f30042)) (q (w 0x49c00984ed0022 0x146c4f98223052a 0x198c39980cd0b72 0xb5c17288911196) (w 0x6ec4bd8a8f05b2 0x9b413485e90d0e 0x234081809f0322 0x6540da89c30112)))) (q (q (q (w 0x132433b81670172 0xa9c01b802b0a9a 0x22417288948043 0x24444b081030eca) (w 0x6d40d68ca715f6 0xd60158335032a 0xc6401a82c30c7d 0x2e632787de813f)) (q (w 0xac04f87e3194e 0x1f7a04fc319006e 0xdc3f1864f14fa 0x29f401540cd8056) (w 0x299414340e58042 0x86010809f01ca 0x1aca04fc4f1084d 0xc1410e82491306))) (q (q (w 0x2b8c34289871462 0x2bb45008911032e 0x13c40818013052a 0x79c4898a511346) (w 0x170457d80cd03be 0x7740dc8a7f0992 0xdc2a682a70042 0x160c32040218056)) (q (w 0xb3401580210f7e 0x2e0452e40cd806e 0xc7465340e58056 0x8401580cd01ca) (w 0x9ec2bf8a9c819b 0x8406684c90fc2 0x1322010c0370056 0xd2066c03714fe)))))) (q (q (q (q (q (w 0x8406681dd0416 0x2f5431f4035806e 0x75c1b089eb18de 0xac01b8021019a) (w 0x1e2c0a9884281cb 0x2b2207ec01318de 0xd340a38467081a 0x3f427889eb084e)) (q (w 0x1c2c01a80e5003a 0x6740c886850d0e 0x29440ea81d70206 0x84066808d16d2) (w 0x1f8a01ac02b006e 0xd410f40b98172 0x3345b48afb0172 0xd601b802b0042))) (q (q (w 0x6e410e830901dd 0x2344e482491272 0x1e8c081808918f6 0x189c57681531402) (w 0x258413380b90a02 0x2bec5288013052a 0x84c4ff8c6f0f16 0xd413f81d70412)) (q (w 0x840668b69006e 0xcac3d440358056 0x3345b48037006a 0x142201ac02b0042) (w 0x1a4c4f884ed0b3e 0x874093865d0122 0x79c015854d0446 0x9ac0934089852a)))) (q (q (q (w 0x99449b8091011e 0x224446588330112 0xb7417282d911c6 0x1d944bd8a8f132e) (w 0x65c0a186870d12 0x40c52881e7171a 0x2bb4500408995f6 0x244c01081f70112)) (q (w 0x179a044c035006e 0x2e2072c3fd0af6 0x33401a80e50112 0x25b401580370042) (w 0x2b8427a84268043 0x325427a403583b2 0x914503898f0776 0x298413d85b7066a))) (q (q (w 0x107c30f8021006a 0xde3bd8adb0056 0x2265308bf90695 0x14f401b857f0afa) (w 0xac010841f15b6 0x15dc1098334806f 0x1af401585830c72 0x10c42bb40b98042)) (q (w 0x2e4320831d063e 0xdc35e85fb0bf2 0xbc40108c670c3e 0xd2c2a18576806f) (w 0x139c2af89430b06 0x28c418285c30436 0x4c3428295130e 0x1a642fc814310a6))))) (q (q (q (q (w 0xb2c3248379014e 0xac01086710d7a 0xdc0d381af032a 0xbc430f85d918ce) (w 0x250c4c780888173 0x142413284e70436 0x1a1c3448a8f132e 0x504046885303ce)) (q (w 0xc4c39b8169080e 0x107c56d877b0a7a 0x69c633851b0172 0xbc401b8195035e) (w 0xa9201bc02b0042 0xa2414a84e718f2 0x1d9416c850905b6 0x16d40a0851b03ce))) (q (q (w 0xac13d857f156e 0x2a3c4bd814315de 0x1cdc2038bef0d0e 0x1c420f83130206) (w 0x3162044c021006e 0x2e620f8ae117f2 0x8404683fb02d1 0x2484073898e819b)) (q (w 0xb6460c86c30436 0x572072c1e70056 0x10b42288429065e 0x4c2f785d30c3e) (w 0x3340728289052a 0xc6c1a581410a36 0x2f7455b85b70b6a 0x298413d857f0112)))) (q (q (q (w 0x1cdc56d802b0172 0x1c420f83130206 0x158a044c021006e 0xeec0668bcb12ca) (w 0xd4530818b03e2 0x40c56d850103ce 0xdc038841f0626 0x2242be83490042)) (q (w 0x14cc54f40b98056 0xd2405c814115fe 0x84015841f0112 0xb6c2738a208113) (w 0x186c31180330bb2 0xc9c5d840b9971e 0x15dc18e8b60819b 0x2e3c2c080cd014e))) (q (q (w 0x4c16582950172 0x40c35e802b1612 0x224338803700e2 0x30a42bb40a78042) (w 0x14e41a585f917f2 0x4c14a80b9014e 0x1af40158b09171e 0x22433881030596)) (q (w 0x29e010803700e2 0x187c55982eb0aed 0x8435e802b1852 0x1054493874e8173) (w 0x1714206846b003a 0x139c1a689410026 0x248451885090a16 0xac16c86c30d7e))))))) (q (q (q (q (q (q (w 0x79c01b80710206 0x176433880a707c2 0x8404486bd0172 0xd8c2bb40378a36) (w 0xa5401b862305de 0x17ec2f6801309ea 0x1af416580a70172 0x8401580890ce2)) (q (w 0x6546068666806f 0x2261428cde80e3 0xac5b480e1194d 0x8401b89d313a2) (w 0x274465389d2814f 0x32c40158021006e 0xdc4e889d30056 0x17cc28240b98042))) (q (q (w 0x2744542808314b2 0x8401b89d30056 0x329c05380b909ea 0x8401b89d313a2) (w 0x4a010c01b0056 0x1e242de402b9482 0x8439d86e50d1a 0x152c10b813c806f)) (q (w 0x8bc0b04083870e 0x29e068825502f2 0xafc0be83c3174d 0x2dcc09c40b98582) (w 0x75c5ba80f1070a 0x6f40dc85de819b 0x2cf446c40e18376 0x2f8c2fb8ac881cb)))) (q (q (q (w 0xa5412e8cee81cf 0x4a077c021161a 0x31fc31140fd9382 0x51e21780128283) (w 0x4a0b3c29f0025 0x17d400941698be2 0x68e2e880128317 0x4a0d6c5cf0025)) (q (w 0x13c400941f18ba6 0x84e2dd86028413 0x4a10fc5bb09ed 0x16ec21e42498b92) (w 0xa1e01084da84e7 0x185214cc02109ad 0x8430b429f8042 0xb2e0108610857f))) (q (q (w 0x4a166c0210c25 0x10a400942d5884a 0xc162dd843a85bb 0x4a189c5bb087d) (w 0x10cc009432b886a 0xcc601085a6865f 0x18da1bcc0210b45 0x842d2437b8042)) (q (w 0xf860108632871f 0x13521fec02109b1 0x8431a44078042 0x10962dd86008837) (w 0x27ea214c5ef0025 0x16ec392442d8042 0x10c65458012885f 0x13d2219c5bb14e9))))) (q (q (q (q (w 0x8456044358b76 0x10f655880128877 0x1cd221fc0211209 0x2f8c009444b8042) (w 0x119e2dd8bd2889b 0x1cea264cbe90025 0x8448a44d58042 0x13665b3801289af)) (q (w 0x264a26dc0210c8d 0x8457944f18042 0x13de010893a89eb 0x2f9a299c0211605) (w 0x2b9c00945398042 0x152e0108b108a77 0x30922aecbe50025 0x7ac00945718b76))) (q (q (w 0x15de3c7801283d7 0x4a2bdc0211235 0x16ec64045838e12 0x166601089228b0f) (w 0x4a2cdc0211669 0x23b4009459f937e 0x16965c280128b47 0x2df22d3c0210cd1)) (q (w 0x2d1c00945a98b76 0x16d60108b188b57 0x1b922dec7410025 0x2db400945c18042) (w 0x290c00945c58042 0xffe01083fe8b93 0x4a2e7cc930025 0x2c2400945d195be)))) (q (q (q (w 0x175e57f80128ba7 0x1aba17bc02105ed 0x8442445df8042 0x12fe01084be8bcf) (w 0xeba2f4c0210eb5 0x841ad43af8042 0x17b6010897486b7 0x2d8a049c0210125)) (q (w 0x8457245ef8b76 0x17ce56480128be3 0x4a052c0210149 0x8458545f5993e) (w 0x7160e280128bef 0x33122fdccd50025 0x8435345ff8b76 0x180e3ae80128c03))) (q (q (w 0x1a321f3c3e70025 0x840a446118042 0x8435541498026 0x18560108c968c27) (w 0x304a249c4930025 0x227400946178042 0x18d657080128c67 0x1452302c5bb0c09)) (q (w 0x8458645158042 0x11e01080468c6f 0x339231cc9ff0025 0x8422f46478042) (w 0x1926010882888bf 0x2eea199c0210665 0x8438b464b8042 0x193e01086d08c9b)))))) (q (q (q (q (q (w 0x12da288c5bb0a21 0x332225bc0130042 0x8442346518b76 0x199643380128ca7) (w 0x4a210c5bb0841 0x2ab4009466996b6 0x91e12380128cdb 0x4a114c2290025)) (q (w 0x845124671991a 0x19de0108bec8ceb 0x116233dc0211661 0x845c444598042) (w 0x1a260108bd88d03 0x4a259c0210965 0x149c009468d8ec2 0x1a660108cb68a4f))) (q (q (w 0x4a351c021188d 0x8441746a5997e 0x1aa62dd88968d4f 0x4a355c6ff0025) (w 0x334c00946af8e46 0x131e26380128d67 0x2d7235eccf90025 0x4a2ddc0210b76)) (q (w 0x8424646bf91ee 0x31601080c4891b 0x8fa361c02119d1 0x1d0c009423f8042) (w 0x137601084dc8da3 0x19ba1d4c0210751 0x27c00940218042 0x19be58e8012813f)))) (q (q (q (w 0x5ea009c0e70025 0x13a462440e780ca 0x11ec458417b8a66 0x333429946d3914a) (w 0x1b561a688ab12a6 0x1b5e43c859910ed 0x1b66068816102f1 0x1b7e45f8c651005)) (q (w 0x25222e5c1b30b95 0x21451146e58a3a 0x21dc52988548dff 0xa5421f470990f2) (w 0x1c8e0cd87fc8e2f 0x1c42392c2950ced 0x1eaa292c31f0a4a 0x1b419a473589ca))) (q (q (w 0x1cee55a842c8e6f 0x2fc39ec70b09e1 0x13e0278c8e8e83 0x67c3e682f10e6d) (w 0x12a413e885a8e87 0x3cc076834b0776 0x150c2ec816d02e2 0x1043118ab3027a)) (q (w 0x1fb418f86f910d6 0xbc419a83070336 0x4b44ad427d832a 0xcd41e085250696) (w 0x8a426c824b0c82 0x114c1094543863e 0x1cdc31f82e90a4a 0x1eac18f85430e86))))) (q (q (q (q (w 0x67c0d087ed0f9a 0x65439c885d0336 0x1cd639a885c8a87 0x135a3a2c19b0332) (w 0x18fc2a185d91366 0x92c099807b01da 0xb6c17485250e22 0xc7c3a1873710d2)) (q (w 0x3b6272885d032a 0x3b607687450fd9 0x3b43e6819f0981 0x6542fe40ed832a) (w 0x3b607684c18f56 0x66c0cc87350f99 0x92a0cbc7ed032e 0x1b405d452581e2))) (q (q (w 0x5c419a406d832a 0x4f42a1c197032a 0x4f22fec0ad032a 0x2cc2928735832a) (w 0x65c0ca806d0bfa 0x654014813a80db 0x54c58b85c48a4b 0x18c254885b0962)) (q (w 0x2d644348525101a 0x9f4183816d10aa 0x3b443580e9066a 0x306c42e806d0152) (w 0x2032031c195032e 0x1b602f80d70052 0x18e0ca80630279 0x2f2054c0ff09e9)))) (q (q (q (w 0x1cd403181950a86 0x65c39a80f10496 0x65c03d871080c7 0x1b40b9427d80c6) (w 0xbb412586f90166 0x4b40cb819505d2 0x2f2031c27d00c6 0x32cc125806d925e)) (q (w 0x18c09b80f304fa 0x65a031c197032a 0x5ce03180410df2 0x3c4099824b0669) (w 0xcd2125c197032a 0x5f403d80ab0e22 0x65403181730496 0x7c2031c4c1032e))) (q (q (w 0x67c42e41738512 0x18e03187cd0e72 0x152a0cbc0850859 0x2134371424b827e) (w 0x116442a427d81f6 0x136a292c0630983 0x17160c785439266 0x173a260c4c110b5)) (q (w 0x18a42d345fd863e 0x16262c486408e6b 0x2342f44743863a 0x1b7e36f88b08e8b) (w 0x101a2bac57506f5 0xec09e440787ba 0xbb4005474791ce 0x66c38e474985d2)))))))) (q (q (q (q (q (q (q (w 0x684007471d931a 0x27d40f9474b931a 0x1d3e077864a8e9b 0x10fc3a0829510e1) (w 0x1fd40cd88a48eb7 0x77c13782628ebb 0x1d860c189590cba 0xc3418482230e9e)) (q (w 0x136c2f686371362 0x22ec4398143108a 0x66c40e88b5110e 0x8f4130430981da) (w 0x1d9617d82af062a 0x1da62758c070b85 0x1d9417f83ff043a 0x79432f87310dc2))) (q (q (w 0x53c0c0814b03ce 0xa543a7843f05b2 0x136c33586c71362 0x170a3b2c4f11426) (w 0xabc159884b121e 0x88c32f87610e62 0x19dc2f68637043a 0x1d94087810902fe)) (q (w 0x13c44d886c71426 0x6c159c29509b6 0x1fe43f887ef0ffe 0x3b431383090fce) (w 0x3e406a82a481db 0x3e622982c90ee2 0x15dc29580d90b91 0x35e06b85c88593)))) (q (q (q (w 0x129c03385a5101a 0x5ca184c14707ce 0x105459641738bb2 0x55c0ac880c88a7) (w 0x3e607c81388a57 0x1d422bbca1309e1 0xf409a45a5936a 0x1d964db84f4807b)) (q (w 0x15a40bd420f841e 0x1d1613887448edf 0x1dc604280fb1249 0xafa39ec73d08c5) (w 0xff215fc463134e 0x24c465a47818fe6 0x24bc1e947838af2 0x54c55e4095812a))) (q (q (w 0x1ecc3d68bd107a7 0xf4e1e989628f0b 0x87c56382dd0695 0x14645248a350ea6) (w 0x19c0ba47878052 0xf4c439478b80ba 0x2aac27b478f914a 0x1e760d28c508f23)) (q (w 0x1eea3cfc96d0235 0x1e863d587b914a6 0x46c3d3c2f118f1 0x28d418283470816) (w 0xc401487530f3e 0x2aa23d4c0db023e 0x10cc1a387a907f6 0x36c08f8a35060a))))) (q (q (q (q (w 0xd2c1c18c668f53 0x1d4c08d87a905ba 0x47c0148031146a 0x228c47547a981b6) (w 0x11ec2d284628f63 0x10b22d2c8dd1172 0x1f163e087bf94ae 0x3ec23d87bf0f69)) (q (w 0x103407d87c50e7a 0x1cf63d4879f003a 0xc7c04087070669 0x24b42d1408192d6) (w 0x3cc09683050102 0x65455c824f01e2 0x8c001811b0e7a 0xf6425087530f3e))) (q (q (w 0xa40188a4909e6 0x2063d480db023e 0x4f416d8b9310dd 0x1dfa182c9b3032a) (w 0x1a9c27485c7052a 0x118c4d983050b4a 0x1c7c38786c71426 0x135427b84db09e2)) (q (w 0xfec497845105ba 0x103407d87a90102 0x2924011811b003a 0xc451a83db0f3e) (w 0x20606d811f0052 0x202127c24f1571 0x47c018802f0f0e 0x9c4067408181b6)))) (q (q (q (w 0x1e7c2058a34819f 0x10e41a48347023e 0x1772182c0db0102 0x1c7c23183fd08f6) (w 0x1e3c34386830e16 0x654127440b97a2 0x93c3d3840a849f 0xd2400e840d02c2)) (q (w 0x10e42278a5908a2 0x29fc1ec838b0036 0x46c07d8a3507b6 0x20418280290006) (w 0x58606d811f0062 0xc400183ab07b1 0xe2c3c0424f8052 0xc451a83d907b6))) (q (q (w 0x58412743058052 0x20421c8349023e 0x30a43a3416181b6 0xeac22784511076) (w 0xf6400184390692 0x46c0b080290062 0x93e06d811f0102 0x11fc25a81510fa5)) (q (w 0x1c9c2318499093e 0x22ec4608cf30e1e 0x22fc40e8887116a 0x69409e440b914a) (w 0xafc25f82db100a 0x2b1455f88eb0f62 0x20ec4bb82be834b 0x22a4458847b0a3a)))))) (q (q (q (q (q (w 0x69600e80fb034a 0x22b44718cf711c9 0x7407d840b034a 0xeac1f4824f1552) (w 0x28d41ec83db0716 0xbc0088003081a 0xc4c01480230062 0x11442208349068e)) (q (w 0x139467e8439089e 0x47c08d808102c2 0x19b42a2408181b6 0x10c1c4898b149e) (w 0x74c1c5834b158a 0x70c09481c703a2 0xe4408c898d1036 0x23a4374848907a2))) (q (q (w 0x11a406d840d125e 0x30b2021c08105aa 0x15944a185450796 0x70c09481c7038a) (w 0x58651f883c8237 0x6961318331141d 0x10b40e2c1a10f65 0x1a2c4d881a502c2)) (q (w 0x135427b84db0eb2 0x33a0b0c5630ace 0x1ecc4568a1f0342 0x6c1ed8160819f) (w 0xe9c3c1806107a2 0x46e04282d50236 0x158a0b0c2090f35 0x23fc1d383850d72)))) (q (q (q (w 0x184a0d2c09913b6 0x22ec47e891711de 0x6943c183db0236 0x3ec00d809913b6) (w 0x58402182d501b6 0x2140408469022e 0xd2c17886208237 0x292c2b182490782)) (q (w 0x2644ed88ff074e 0x10c234811b05aa 0x204208dc081022e 0xe9c40d874b0bee) (w 0x3ec08b811b07b2 0x10c040846901b6 0x1a042fb80ce8237 0xc12067c667041a))) (q (q (w 0x33c00d41618962 0xbc1f4804301f6 0x24ac16a84690a0a 0x20406d811b0232) (w 0x335c0b088808087 0x2e4c16d8510819f 0x33c42d88711436 0x2344bd871f050e)) (q (w 0x1e3c3c286870d06 0x24ac1ed80fb17a2 0x11a401483d90716 0x20406d81190cce) (w 0x282c52c801b081a 0x36c21081191256 0x204234804308ce 0x46e0d38174819f))))) (q (q (q (q (w 0x6965018bb50935 0x8361fe864510e5 0x1e3c439849514d9 0x29b4440424f90ba) (w 0x93c258886b181e 0x69c0ae8307041a 0x261c4e2871f034a 0x276c342868307b6)) (q (w 0x114400d840d17a2 0x65c1ec420d88ce 0x836106881b074e 0x46a127c19707ad) (w 0xe9c1ec805f00ae 0x276a15fcab90e96 0xafc1068a591416 0x108407d80cf022e))) (q (q (w 0x10c233845101b6 0xde2067c08108d2 0x14743ac80851446 0x1cb426a842d0ace) (w 0x296455d87030abe 0x1914408420d838e 0x2f3c106898b0962 0x74c671898d1036)) (q (w 0x45c605812903a2 0x36c210840d01f6 0x204234804308ce 0x1f542428870841b) (w 0x12ec4428819114e 0x169c2bd8c0f02c2 0x1e3c00880fb0a96 0x33c3b683db01f6)))) (q (q (q (w 0x11a401483d90716 0x20406d820d0232 0x156c31d4161881a 0x15ea15fcabb1026) (w 0x122a182c8a51436 0xe2c07d857b07a6 0x1e3c014830507b2 0xf641c58161057e)) (q (w 0x1db401483db07f6 0x103407d820d0232 0x10c23380db0842 0x11cc067808108d2) (w 0xca418f8aa482c3 0x8c0148c290c7e 0x1c72011c1950232 0x8e01181171766))) (q (q (w 0xf5c40880851041 0xf242b283fb0716 0x206c4c584b1038e 0x3ec08b8c0b131a) (w 0x11a406781610046 0x36c04080430842 0x8360a985ec8047 0x57215fc19f0fa9)) (q (w 0x2d7c0ca820d060e 0x8c2288a17057e 0x119c0b0806301b6 0x836040804308d2) (w 0x54c5368985093d 0x2bbc0ae8873060e 0xf641c5820d114a 0x18c01181190052))))))) (q (q (q (q (q (q (w 0x36c2068161032a 0x11a4021846708a2 0x11a40678c270102 0x2a1c52440238102) (w 0x70c0e385648087 0x29241d180290086 0x20423480db0046 0x13a440385c68047)) (q (w 0xa4397880d0dde 0x3a021c0db081a 0x203438186ef0e8a 0x284c02183d8801f) (w 0x87c239881309e2 0x2042348023028e 0x166c65e87c0819f 0x1e8427486e50a36))) (q (q (w 0x13c454787450f76 0x6840c8416183ce 0x6463de88bb1192 0x1b1c0f3899902c1) (w 0x234216416189b6 0x8363dc88b70342 0x8340b080630e75 0x20c427b868b0322)) (q (w 0x33c00180950036 0x11a420680fb196a 0x2040a3821f0846 0x199c39d40958046) (w 0x8340c8811702c2 0x103407d801b001e 0x204c27b868b01b6 0x87c04a83a508e6)))) (q (q (q (w 0x3e04081470046 0x28d41eb874b032d 0x36c07d800f0a0a 0x2541d2842308d2) (w 0x10c1eb400f8102 0x3c49784f11426 0x11cc409842308d2 0x8c10f8095074a)) (q (w 0x1ac2007c081028e 0x26442398bc9158e 0x20c40fa404388d2 0x204011821f005e) (w 0x2f443ce818c812b 0x1e2c02b83d8819f 0x3bc52d416182ea 0x2ed43ae81930936))) (q (q (w 0x33c0ca806302c2 0x17c03383d8819f 0x13dc3458727019e 0x3ec00181190036) (w 0x119c22880db081a 0x33e040800f08d2 0x13a4278829515a5 0x203439786ef1022)) (q (w 0x103406783ab162a 0x11a4233834901b6 0x20404a8813001e 0x6a04ac023043e) (w 0x307447a40cf97a2 0x3ec127416191ca 0x6c2a18bd082eb 0x3ec0ba892f032f))))) (q (q (q (q (w 0x11a404a82d5001e 0xea43e141758102 0x1ebc3db87a50f76 0x1e3443941f58f5a) (w 0x2340b082711172 0xcd20b0c1f50342 0x574320812d013a 0x5840c8409d863e)) (q (w 0x136c4d884f70d16 0x24bc55c809d0036 0x8c00780fb07b6 0x11a404a82d50f06) (w 0x36c00181190102 0x21f40ba8063032a 0x1eca04ec08108d2 0x199a0b0c7ad0baa))) (q (q (w 0x65a0c8c74b022e 0x2740c8800f01f6 0x28d2007c0db0102 0x11a41eb41918a0a) (w 0x25416a800f125e 0x894408400f8102 0xa439786ef0c02 0x36c00d800f010a)) (q (w 0xb5404e80430046 0x5d40318081012a 0x138c0d88098801f 0x36c00780290232) (w 0x8c1fc80988047 0x82011c00f0052 0x6c26f819515da 0x3ec01183d707f2)))) (q (q (q (w 0x8e007808108d2 0x8c001896d0231 0x10e2007c00f01b6 0x21fa011c349072e) (w 0x3dc07340438dbe 0xe940ac84aa8103 0x22e007808a812b 0x192a04cc00f08d5)) (q (w 0x146c36a870902a6 0x26c430b82670b72 0x292c27884db151e 0x2761e68085086a) (w 0xd2c06dc0f30235 0x180c2798c6301cf 0x18402f8057013a 0x15e394809508ae))) (q (q (w 0xf844598a3f1101 0x13dc26a868b0f12 0x1ee45a788d680c3 0x27645b88a910ee) (w 0x287c0f38ab50a49 0x2742788a8f0a1a 0x6c30184d909ce 0xa54575887281ef)) (q (w 0x2f4403181e705b2 0x25ec27b868b041a 0xfec07b811b89e2 0x15c1ea83db0a0a) (w 0x1ca404a801b15da 0x54c3a74057869a 0x3de43088a910ee 0x319c43d89e310fd)))))) (q (q (q (q (q (w 0x142c16c851b052a 0x17dc42a417583ce 0x3dc0ba806310b6 0x3ec2788a8f12f6) (w 0x254394834d0036 0xc08f8119001e 0xc5c06d860681ef 0x36e5ac81f1063e)) (q (w 0x158c042856700c1 0x25f4435406180d6 0x18c42e885b10aa 0x2745a584f080d7) (w 0x18461a8a1507b6 0x36c633851b0432 0x281c0058307034e 0x7c42ec831f062e))) (q (q (w 0x16c1f8406196b2 0x2ba40328a0880b7 0xca418f805b00c2 0x3cc0be4061940e) (w 0x17c032856311e6 0x13cc02d817900b6 0x16e00787290c06 0x18402d84d918d1)) (q (w 0x3dc30184e709e6 0x2bb40d380fb00ae 0x3c04a808b0e52 0x47c08c8099069a) (w 0x3dc23540578006 0x15c1d384f30c06 0xc08f800f0e52 0x16c2bc80e680b7)))) (q (q (q (w 0x15c033839b00ba 0x15e001811f0232 0x47c4098bf7179d 0x7045c0874b011a) (w 0x18c400d8841000e 0x3ec133828504f6 0x17636384da80b7 0x2f3c0f3806185ae)) (q (w 0x7045c0811f1026 0xb6c07d80070e22 0x45c0e8406785d2 0x16f421284548117) (w 0x26661c89f6812b 0x1ac38b886f0eb5 0x1ae00e83e91492 0xb3443486970b5d))) (q (q (w 0x240c0bb85d9027e 0x13dc27881f10d16 0x145c28d806b043e 0x744b980950132) (w 0x28d40c883db04ea 0x47c01780310052 0xc6c2c486c10116 0x25cc02d801b00ce)) (q (w 0x4b417882e9001e 0xb6c02b80fb034e 0x27dc2be85488063 0x19e13d896680b7) (w 0x16e4fb858b00b5 0x1ae1a4839d0ae1 0x1fc19a82f11739 0xd40e787130636))))) (q (q (q (q (w 0x2b6c583857d0692 0x141454b40358afa 0x15f41a48345006a 0x2e041cc8560806b) (w 0x2562be860f0e26 0xc42ae8c2100d5 0xeec053822f03a2 0xcd412a80d1173a)) (q (w 0x9ec18d807f00ce 0xd43078349012a 0x100405c40678afa 0xc5c0ec85b7066a) (w 0x158c217823080d7 0xf0c2d881790066 0x7642be860f0776 0xefc36c4095862e))) (q (q (w 0x15f41188c6b0ac6 0xc5c0ec857d078e 0x1ac0ec809f012a 0xd62be803500ce) (w 0xc6c0bc80650465 0x8cc004808080cf 0x162c12a8067034e 0x29e45c0831b00fe)) (q (w 0x13cc1a48baf187a 0x1ae0a185ec80cf 0x6bc3fb81430d11 0x191a040c1950352) (w 0xce400d8095844a 0x213204ec86d067a 0x5da04fc729001e 0xcf452f40a782ae)))) (q (q (q (w 0x271c2f540b98676 0x220c0a98113093e 0xce43f4809f110a 0x27444582090676) (w 0x36e3a18a5c813b 0x21b404e85770171 0x2e64908532813b 0xcdc41f81e70a1a)) (q (w 0x27604e8889067a 0x215a073c2090fd1 0x8242de409d813a 0x8240eb803281ef) (w 0x176462741198542 0x16da0bac653087e 0x40c2a5419183c6 0x19cc0ad41978fae))) (q (q (w 0xe8c218415b8952 0x70606484628363 0xb645f9804b17c1 0x24cc36385af0922) (w 0x12b448f41cf813a 0x72106c09d095e 0x8661a683610896 0x67446081ab0f85)) (q (w 0xd2a0cecc73033e 0x2f1c57c422f989a 0x16043378427068a 0x8c610484c9045e) (w 0x2419786af0899 0x29dc08c42338412 0x75c56841198542 0x8bc1a281190b46))))))))) (q (q (q (q (q (q (q (q (w 0x8cc10485bd05aa 0x1acc11741199842 0x8bc2be8118845f 0x8cc0e180690aba) (w 0x82411789431842 0xe84338824680d3 0x8c40348209045e 0x7cc0ea8afc80d3)) (q (w 0x1afc152863902ce 0x308403481c3065e 0x1a6104822f1286 0x46624e83db0805) (w 0x12c0a68019172d 0x10b42a5879108f2 0x59e04e84150e82 0x4e009818b0be5))) (q (q (w 0x68a037c06f1455 0x2e4284418b8bb2 0x70e23d87508173 0x2422117c47d050d) (w 0xd9c1f44231925e 0x1ef2119cc21005e 0x66c0cc88bb09ca 0x2532123c7ff165e)) (q (w 0xc1c17f424f8a2a 0x154400f826484e3 0xecc37884ef0cc2 0x454237401f813a) (w 0x89e04e8226860b 0x2189c09d0cb5 0x27432f4001813a 0xcde04e86608663)))) (q (q (q (w 0x20d215dc09d0575 0x2741a14339813a 0xcf604e86ea8677 0x1bc21a1c09d102d) (w 0x27432a4345813a 0xd9e04e865886c3 0xfca1c2c09d0b7d 0x2742d94389813a)) (q (w 0xe6604e87628723 0x308a11cc09d0471 0x2742ef439b813a 0xe9e04e84088743) (w 0x49a1d5c09d12b1 0x2744f34127813a 0xefe04e85528777 0x61a049c09d0125))) (q (q (w 0x2743734187813a 0xf0e04e83de8783 0x1a8a1e3c09d08bd 0x2741d443c9813a) (w 0x8fe04e823e8753 0x11721e5c09d0a81 0x27426e43cd813a 0xf4e04e876087a3)) (q (w 0x18204ec09d0565 0xace432801b141e 0x5ce26b8173087d 0x15a1efc1631479) (w 0x66c1e340578012 0xbee17d8260878f 0xfc608989a10b5d 0x22da0fac1f50f79))))) (q (q (q (q (w 0x1e8a1f9c7b50e8a 0x103409543fd92da 0x2d5421a83e68257 0x1df402f83a50072) (w 0x267c2cc87b88803 0x13dc3458cd90f76 0x2ae432b834d0592 0xc62983d90546)) (q (w 0x17c0ac813f074a 0x6c20084f30efa 0x1eec39287ac8007 0x1a2c0c78cd9156a) (w 0x63a151c01b09ee 0x100e3458113156a 0xa8c204c2c90de5 0x1004279877d027e))) (q (q (w 0x100427984088817 0x15ac1c944098efa 0xcdc57a86470dfa 0x218c4328aa310aa) (w 0x44c085880b1526 0x1902210c4f514e2 0xc0c4358567060e 0x2a8c1f5885515ea)) (q (w 0x56409f8a9310c6 0x13d453884db0cd6 0xc0e00d84010efa 0xcdc28f8c910b31) (w 0x21dc407870903ce 0x23721f5c72510f6 0x223c65185470c46 0x96416d83070472)))) (q (q (q (w 0x212c14a85ed01a6 0x1ff43ee81e70c6e 0x209c46288cf10f2 0xc0c084810307d6) (w 0x63c00a8421003a 0x1b1c3358a8f01f6 0x13c42a5868b1362 0x102c20484f709b6)) (q (w 0x56409f8049091e 0x1df420080030036 0x102e379877c8607 0x79c1f5829705b1) (w 0x192c43b88790122 0x2a3c26d86c70e9e 0x34c1e9442189e2 0x231443c87fd04d6))) (q (q (w 0x60c1f58617104e 0x115c2108109021e 0x26c43358a8f0816 0x91c20484db09e2) (w 0x1004001830300c6 0x56409f801b0092 0xfe443940038efa 0x2343f787ad0336)) (q (w 0xf5409f864b01de 0x18c089801b02b2 0xe940018a91003a 0x277a077c77d00be) (w 0x2ae4103824785ba 0xc3be805f02b2 0xc0c1fc83fc8607 0x1df402f83d502b2)))))) (q (q (q (q (q (w 0x152a077c0ef074a 0x4fc10384f70806 0xe940018a91003a 0x91c077877d00be) (w 0x215452a835a848f 0x103421983f11546 0x4fc00d80090946 0x7407783d9069a)) (q (w 0x17c1d280031522 0xd6a004c77d048e 0x1fb442a886b0622 0x152a123c01b1546) (w 0x4fc00482470226 0x2a4400e80ef02b2 0x1df402f83a50006 0xc0e20689268013))) (q (q (w 0xf641a6813f07e2 0x24548801d01de 0xc3be805f074a 0xfe455a85c487d7) (w 0x1b0c30d886887e3 0x32841f583f110ba 0xe42b1850f11e6 0x741ed80ef0012)) (q (w 0xc54883d907aa 0x1df409f806500be 0x312c62b4003874a 0x19cc00181c70006) (w 0xe62918cae8013 0x9e441c88e711e1 0xec03e80b304fe 0x230442781a10f86)))) (q (q (q (w 0xd2c26f8065832a 0x1acc0ca898b0e32 0x3be015819d0fca 0x3bc015802d1315) (w 0xfae04e888081df 0x262c02088e101a1 0x65403280b307e3 0x1f0c03e819f0fca)) (q (w 0x19642788c10342 0xa1447283eb0035 0xfae4358837119a 0x19405e809707e1) (w 0x3bc0ca892f07d6 0x213c03e819b0692 0x6843e1819f0fca 0x262a032c7391182))) (q (q (w 0x3cc06a834b06be 0x9c404898a81ab 0x35402a81370696 0x654427847108de) (w 0x1f940ca84df00ca 0x2bb44604055833a 0x1f0c0cc81a1100a 0x30244f1405580aa)) (q (w 0x15f4656818880cb 0xed406440d587da 0x10ec025801906da 0x67c3cc85af045e) (w 0x118c34584d50e3e 0x3be27b870f020e 0x179c3ac8503071d 0x144180410789aa))))) (q (q (q (q (w 0x8ec1bd418985fe 0xe8c0044199861e 0x6843de4009935a 0x8242d685d0833b) (w 0x1ec191817c845f 0x8fe11f817a8647 0x60405f84cf0c29 0x3cc1a540bf8306)) (q (w 0x212c09182d88307 0x2e72091c6c7052a 0x88c1e9435f8d56 0x17b431b89b10616) (w 0x18c04e874f09b6 0xfae2bf8cde87a7 0x1c943ee83d30fbe 0x9e400d87cf02a6))) (q (q (w 0x1f1c3ec8063046a 0x1c21f8c1630faa 0x2b6c5cf82eb062e 0xf4c18785ec87f3) (w 0xcd21e9c063013a 0xf4a177c27f05de 0x6c3e783fd82a6 0x1f641f883f90fbe)) (q (w 0x58c33387d50f8e 0x145af863507e3 0x1f921fcc4cb033e 0xc1c18f87cf0152) (w 0xfe45cf82ef0153 0xfc433387d5032a 0x132c0cf800516be 0xc6c03d835e85df)))) (q (q (q (w 0x6541f882ef03b2 0x2d7c2658667000a 0x28445e641d9833e 0x9fc054833485df) (w 0x111c30840a98faa 0x6424b81810f2e 0xe426984d107ba 0x14743aa850b0bd2)) (q (w 0x2a3c26a877903ce 0x27c3ed403989e2 0x1f543ec84570072 0x1f7c19a801b04ce) (w 0x2a45cf831700e2 0x65400280630fc6 0x2d7c33381d905de 0x192a054c19f0996))) (q (q (w 0x4a4042832f16ca 0x24bc10a80b50176 0x8562068610816b 0x23a405a8cc105e9) (w 0x149c3e78153065a 0x143ea8195063e 0x7645af84cb0cce 0x7c21f8c0a9033e)) (q (w 0x30da15bc2c3056e 0x1f7c3ed82c389ce 0x2d41a088510b56 0x1d3415b8b9f042e) (w 0xcb41c5840d1532 0x1f3c0a980af0baa 0x2a43338b5f05de 0x1f541f887e50962))))))) (q (q (q (q (q (q (w 0x1c9c00d84cb000a 0x6542788a8f09ee 0x18c0cf81d90fc6 0x291a054c0a9064e) (w 0x1f940a982950962 0x2be183831f0f9e 0x285a05ac3d30035 0x1c43ef801b07fa)) (q (w 0x58c26587c70fb2 0x1c60318b5f015e 0x58c3e387d90169 0x1f540a980a916be) (w 0x2d60cf84cb000a 0x12c42ed83fb0ce9 0x1c943ee8ca70fca 0x2d43ef82850036))) (q (q (w 0x2d7c057866702a6 0x2a403882db00c6 0x143ea81d90fc6 0x1650b819f0996) (w 0x1972038c15f0fad 0x88c2e1836109fe 0x2a60dd8295043a 0x88c09340af89c2)) (q (w 0x19ac180835b043a 0x245c16b40b589b6 0xcbc0a3815c82bf 0xb044398717056e) (w 0x57e104815e83b3 0x1c5c26d81a30d8e 0xc5c0ec83348583 0x22fc17782e516e2)))) (q (q (q (w 0x31da0ecc0710206 0xd7a177c335179a 0xc9c5b8807b0e2e 0x76417782db05d6) (w 0x1c4081819510e6 0x245a0ecc063000a 0x136c36382d710a2 0x82c00d80710206)) (q (w 0x13ca175c2db042e 0xa2445d85a313ba 0x22d440e867b0752 0xc0646088b903ae) (w 0x18c38683a91175 0x230445c88b5103a 0x19ec14a8300865b 0xcd4439831f065a))) (q (q (w 0x14031819505d6 0x168a175c1d90036 0xa2414a86c702be 0x22fc33d84db05ca) (w 0x17641f0415f8206 0xcb621381a30ace 0x22dc48b8aa70a11 0x2a3c19684e70412)) (q (w 0x230426a84f10f12 0x7560ea8289052a 0x245c1afcb4109b5 0x57c0ea8b8f07e3) (w 0x1403881030036 0xc7c18381d700c6 0x144398195066a 0x1820afc2eb03b2))))) (q (q (q (q (w 0x1c5c31c8061922e 0xb6c10b820b10e6 0x40c0ec82eb02be 0x6c002807100c6) (w 0x18400d415f8356 0x8a41d488c080c3 0x18411981d59172 0x21cc38b88b5103a)) (q (w 0x2dc4142801b1176 0x19720ecc27904fe 0xf4c1d083bb043a 0x82e031809d052a) (w 0xb9417088bf0c6a 0x20740b1801103b2 0xa9c08188bb116a 0x9e40d5887316e2))) (q (q (w 0x6c0af828504fe 0x766031800500e2 0x82c26d81e50245 0xb9417088bf0c6a) (w 0x22d440e807100c6 0x21cc153801b1176 0x20740ea4123800a 0x75643988bb116a)) (q (w 0x4c034846907d1 0x1c5c31a806103aa 0x21cc0ec81f30246 0x9e40d58b710206) (w 0x58c0af828504fe 0x6c002807100c6 0xce1048032800b 0x16002873915dd)))) (q (q (q (w 0x199a030c3670de9 0x160ca800509be 0x32e40280cb0ffd 0x48e08b80570251) (w 0x4ea0afc3ab0c95 0x1041768c310246 0xd2a0d5c195000a 0x2cc05d807d12b6)) (q (w 0x5740798133025a 0xc8c00641d5866a 0xd5c1a541d981d2 0x2efc238817900fa) (w 0x5740ea80f3025a 0xc7c19a82e903b2 0xba403d883883b3 0x20e20f9c33502f2))) (q (q (w 0x15210bc3170636 0x1565df805f022a 0x15403d80d103a9 0xcd40f982e91072) (w 0x140d581d9042e 0x17c0ea4055832a 0x1ec0bc86d901a2 0xcd41748ad700bf)) (q (w 0xc6c02f41f397e2 0x12c417782e916e2 0x1439c805503e6 0x74202ac1ab032a) (w 0x4cc036402d805a 0x1b60be805f81e6 0x4dc07d89a90ee1 0xb2403680a102d6)))))) (q (q (q (q (q (w 0xb6c0168b8113ca 0x5640ab833505d2 0xc454d87ea80db 0xf4c39287030e5e) (w 0xb2437681b70036 0x18c5c088e713ca 0x4fc00282e902c6 0x742050c15902ae)) (q (w 0x56403680a11932 0x1540d5806302ae 0x1b60028195066a 0x4b41a5835708e1) (w 0x5e4619807d01e6 0x654002833500da 0xa542d4865280db 0x1f620686050c3e))) (q (q (w 0x1f4253813f0bd9 0x2e044f282c9064e 0xc1c18f83170636 0x6ac031805500da) (w 0x161c650872e80ab 0xbc400d861f07a2 0x1c0db86ed052a 0x1b458b8b4880db)) (q (w 0x85c5c089e50592 0xc5c18d8c0111c2 0x18c0028307063e 0x194a036c0550356) (w 0xa542ed843f1876 0xc42f7407d93ca 0x20e404e87030c7e 0x1bb40db801b00fa)))) (q (q (q (w 0x27940038b490592 0x58c03187491702 0xba417882db0356 0x140ca806d066a) (w 0xec0168caa80fb 0x5640bc402d83a2 0x1403e807b005a 0x29a016c19500da)) (q (w 0x14036802d01d2 0x37c237402d832a 0x3a4006807b194a 0x20545c0406d822a) (w 0x7640ea85a3177e 0x574079846f04e6 0xba4036879505e2 0x854301407d866a))) (q (q (w 0x26f40a9801b07a6 0x20440e386ed036e 0x15c018881b03a2 0xba4036807d022e) (w 0x6540028163066a 0x1b601680550356 0x16f201bc153006d 0x27945c08037001e)) (q (w 0x29b40c5863c806f 0x1c6c4c0866b0f12 0x27940a98b810baa 0x85c5b88037105a) (w 0xc6c4708bf116b2 0x1b4183831f062e 0x1ce40318055005a 0x45c590402d8356))))) (q (q (q (q (w 0x3c408a8138806f 0x74c02b813880ab 0xba4078803700aa 0x189c5c5872e806f) (w 0x18c164809d0752 0x2e0412189e502c6 0x3400581b70dda 0x8541524055800e)) (q (w 0x2e0441c84b102a6 0x20c45e7406d8202 0x1b43368b490072 0x15456b815307a6) (w 0x345b886ed036e 0x2f0c5c0800b000e 0x58c22b803713ca 0x65403180050e72))) (q (q (w 0x9e414282670356 0x2dc2006c02d0036 0x7c2016c9af0336 0x17041448295065e) (w 0x50c31383110c0e 0x1d0c076802a8073 0x202408a80391182 0x9e419a82f100c6)) (q (w 0x66c4398005032a 0xdf42c6834a8057 0x1cc50a80bd04aa 0x11bc23581d10262) (w 0x1a6445c40399686 0x1844124816506c6 0x10340a3875d0c7e 0x1d0c07685f50072)))) (q (q (q (w 0x21cc0a1801b000a 0x9e419a87950336 0x51c1f24055832a 0x170414a8149114a) (w 0xac02a884f0622 0x18c0cd88730286 0x1ce4006888f005a 0x285463e402b800a)) (q (w 0x182c098808b0ace 0xb3435984d3099e 0x7c42ec895709ae 0x1c7c31382db032a) (w 0x15626a87890ef2 0x152036cb651725 0x18c03683050f2a 0x9e419a82f105b6))) (q (q (w 0x136c3638005032a 0x14bc14a865280ab 0x51c0d2875c80db 0x154206806d00e7) (w 0x18c31384f70e4e 0xcd417888030fee 0xb40ca87ef04f2 0x3439c8005111e)) (q (w 0x133c26b40558056 0x2ed430885d900db 0x10340a3875d0c7e 0x1b042fa80388143) (w 0x3b4050846f022a 0xb6c02a88050e86 0xcd417888030fee 0x223c016819504f2)))))))) (q (q (q (q (q (q (w 0xac0068739000a 0x19407d82d68057 0x3ac5ac403983ce 0x156621813d0bea) (w 0x10d2032c3250082 0xc92050ca5d16d2 0x1ce4006802b01da 0x4b639188b88203)) (q (w 0x4b43928a4d10e5 0x3ac22883e5176a 0xc940508c43027a 0x10417681010036) (w 0x140318195005a 0x2860158739001a 0x1fe414a83d10035 0x18c0cd8a4d0fce))) (q (q (w 0x1fdc03588728203 0x18c096810100d7 0x94413c8cde8203 0x2ed2098c02b0142) (w 0x18141e9880907ca 0xbc430f801b0b0e 0x1f9c3fc80cb0ffe 0x34002819b149a)) (q (w 0x4c401580a1063a 0x3439c806300d6 0xb2035c02b060e 0x14006806b00ca) (w 0xac39c8327032a 0x280c1c583e680cb 0x4b44f0867f14de 0x28642788bb0fee)))) (q (q (q (w 0xe7447e8b530da1 0x24844528509028e 0x22dc48b8b950292 0x281c10280fd09ce) (w 0x914128884f0142 0x6c1938065063a 0x1fdc45d88730286 0xac1838739001a)) (q (w 0x2bdc286406580d6 0x1d74164814709ce 0x13d40f3892101fe 0x3f43fd801b172a) (w 0x3f60cd87ff00c6 0x2c8c33584131405 0x3f409684db041e 0xc741228251109e))) (q (q (w 0x1ffc52683070e72 0xbb402a40fd8336 0xb601683250082 0x140ca806501fa) (w 0x1ac0158739001a 0xac1288cde80ab 0x1ac0168055050a 0x3400281950056)) (q (w 0x1d941bd402b8e72 0x280c0f185b70ace 0xb60f8814705aa 0x16e403c8b130201) (w 0x187c01681e30b6e 0xb1c16282b9109e 0x1ce400681d7060e 0xba414283350632))))) (q (q (q (q (w 0x1560158195000a 0x196501842308a9 0x2c5c45f819b1005 0x187c016805500ca) (w 0xb1c16282b9109e 0xa1419a83070632 0xba439c800d032a 0x1d72016c0050056)) (q (w 0x7c427a814701fe 0x213c0cd8a4d0196 0x7c40a388a480ab 0x50c27a85ed096e) (w 0x18c02a87f710e6 0x15639c884f060e 0x152032c19b0ffd 0xc6416382b90c3e))) (q (q (w 0xba40068195066a 0x15601680050056 0x1ca032c0651175 0xb0c3fd406b881a) (w 0x1ac00981ad00e7 0xea43938a8f0e46 0x32c40184f709e2 0xb403280630c3e)) (q (w 0x1fe43f38a4d0036 0x1401582e90336 0x1e60068739109e 0x1ac00980730549) (w 0xea43938a8f0e46 0x32c40184f709e2 0x1f9c526806500c6 0x4e427819b0ff2)))) (q (q (q (w 0x194c09f8b7b1769 0x4c0b4829507a6 0x18c03c85d9057a 0x6c39c802d00ca) (w 0x66c3fc87e7149a 0x8a2009c02b001a 0xac009806b81da 0x4e39c800d005a)) (q (w 0x6c43b380d703a5 0x229404280030746 0xf240a489b104c6 0xc442f680a109b6) (w 0x21cc0a1806b109e 0x18c00988b50fee 0x3401682670056 0x3602a801b0e72))) (q (q (w 0x79432e83bb02bd 0x98c111821d03be 0x4e26d89b104c2 0x24ac08a805703a5) (w 0x3c417480cd0272 0x1439c800d1572 0xf4003402b832a 0x1d2a016c11711ce)) (q (w 0x2ae4002811500ae 0xcd201ec739001a 0x15617681350422 0x1543ba8b5708d9) (w 0x224c01e874b01be 0x6540bb817d00b2 0x1ce40068ab9000a 0x2384176813880ab)))))) (q (q (q (w 0x15418d802d007a 0xac39c800d1572 0x192a02cc195000a 0x1ed405a808d021e) (w 0x1d2409c406b90e6 0xb401e80590e96 0x3455c80550636 0x654002802b0e72)) (q (w 0x5640ab874a80ab 0xc9c09c40599572 0x65418d802d007a 0x1ce40068ab9000a) (w 0x28741a540738056 0x1fc09b803f004e 0x5f402c8117005a 0x65402a807302ee))) (q (q (w 0x1ce40068ab9000a 0x16c1a5402d8056 0xcd41768c210e32 0x141433a4055822e) (w 0x2ae4002802d01e6 0x2dc202cc739001a 0xa0413d88410342 0x1c005874a80b7)) (q (w 0xb341608a94800f 0x1354035877902fe 0xc1c43988b500c6 0x1c0fb82ed066a) (w 0x65402d82a10036 0xb4079860701d2 0x1ce40068ab9000a 0x5c02b0c12)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,1794187),(2,14429650977),(3,67706487500997273905659937),(4,15772377296),(5,5111763972205265529374215957315617),(6,14429593633),(7,1728663),(9,247605841542291432440259166222),(13,46),(14,1753174),(15,3367560904707155478972887819321393563117404170),(16,702640709861376022),(17,963886332492996754),(21,14429888545),(22,14429618209),(24,72844606683779739640062098),(25,1058473471284412530),(26,1085496716571181213),(27,7932915191199128821905),(28,7261870225915882372859095769604143),(30,118207634522145),(33,104581233990652157318070354),(35,409860005374984217),(39,104576326557677773400432651),(42,41875712501558642131358900887225573511),(43,10537328779),(44,4888593081894293579750938019037217),(45,8892339548812460818465),(46,311),(47,458091013175318998247556653196),(48,1472695771055865862),(49,442401),(50,1080987066341130273),(51,8892384610649137119389),(52,1058472920454709362),(53,4543616308175975899957454203846682),(54,4464634536727041998881),(55,75264266329084560239501405),(56,118207701319704),(58,114362967793803),(62,36225824068722396351962589126143950993),(64,1008894836948598843),(65,74962256302711064495333524),(68,16175169681),(69,7932879158553416450186),(73,2515318406800869481699318296150048),(74,481939041164943407),(76,74962293182703257513205928),(78,20605366691575290173057595742850654236),(79,1892567),(81,129207314751630),(82,66527433523256),(83,8080520668986196787347),(84,503637012683250568798615480422418822086662),(87,4125794401421121043079227024865435404541706246),(88,7711585796857854591121),(90,247606143921333798935885725702),(91,846853145309220564801958363154),(92,57181517660198),(95,103367400765086945106993167),(96,127007083077774),(98,50032745381907),(100,2028471242300489109506482273075206),(103,1288149349859328022),(104,846764701413171340),(105,11585073224685896048666),(106,16175161549),(109,139104396075234),(112,247723820377620494),(114,9150666053128802877545),(115,129208120205426),(119,247617327555220518914127839257),(123,1058472920119132274),(124,606658930347767042086611894386),(130,508960090314432537),(131,34156139364758386114945066),(134,11437373171306787553299),(140,104579388946880343323582490),(141,69521499751050090746601494),(142,13577312604388663763017),(145,7932861146354064482450),(147,247605841542286926641138581510),(148,92918531571846),(149,7784917850759610236942),(150,1053965468576858145),(151,1585329197751664657),(160,13208990254245236752422),(162,10469728283),(163,120410953375858),(170,35063091916325800731099158),(173,120410080510090),(176,12766128762896788373520),(179,284757040223115861967535079446),(185,63473070155292609173970966),(186,9186996507748172447766),(189,517973337956999210),(193,918844285683703957),(195,297135835857889432578000748568),(196,1414163272303001611),(198,1288149350664634390),(199,157232310468622),(200,1085497266796888209),(201,157231907782670),(203,8264825944945488822298),(204,114859537981668596111482906),(206,1080943082923106337),(209,134155586650226),(224,3813563557349565451057300626683036591835922438),(225,12987052816778589241376),(226,981863890114265121),(227,124804368777350),(230,14905419600110310195234),(231,8782565635006407006921444038983686),(234,36225824068722396056801170948415955086),(237,194621209362531),(245,120407060537458),(246,10847144907794660253702),(247,10847144912193310744582),(248,134154512908402),(250,76171182126798499924533264),(254,14020088512500852293692),(255,1035951069798907937),(258,9298240006267967348906),(259,1040451924674093198),(260,129208120270962),(261,156548666157459208137429632056290038743046),(262,2515308503280075556285756197109812),(265,1117027411990839411),(268,127006948393015),(271,15705333875),(275,264949393471234821048244518918),(276,16980025458),(277,10994736874783114616842),(278,14905446625006609326090),(279,8892389116445908598898),(280,129206844530827),(284,411077715827796721407849408258558233034758),(285,1414190210337841178),(287,20605366676720917908702815054700265506),(288,11437499272096353927190),(291,1135035759427239962),(293,10402136086),(294,11585037196439035723823),(295,481917598943272974),(312,1414234190802993194),(314,8892109854235006476430),(318,15503392791),(321,132506654679185),(323,1585320401054597152),(328,94909679837262884020650043),(332,1585320401323098144),(333,11289920813158069854226),(334,11289920815357093109778),(335,1693419988130136120),(336,12081062034),(337,1053921485359677466),(338,124258908258418),(345,1080990361922764822),(346,127243722429311588778786836),(347,115461137539186),(349,123623216985037856403734538),(351,981868288160776225),(356,124259512541298),(357,1693419988130267224),(358,1693419988130267192),(366,120410819158130),(375,554652754681563242751472050272),(377,136904701190297),(379,931043344219167655751412285492),(381,91276150149420264703877134),(384,2810231494007306659055239979231822954172440623),(385,15772377171),(388,120410952581174),(393,1787947744971800582),(400,9334867740801054752921),(405,120410684416114),(406,940905462587521425004127207484),(407,118211661160562),(408,1823976541990764550),(409,986372986695770134),(411,1841990940500246534),(412,500916249596007452945182747866694723174472),(413,1805998431794724936),(414,1824012830304206920),(415,1468229558783762438),(416,16175136913),(417,1747451636638908488),(418,1837523629186318408),(425,1468220762355195910),(426,1468229558448218118),(429,32989308600346),(430,1040449725651321031),(431,30239925518358),(432,1751918947952836614),(435,1769933346462318598),(444,1657386792527921232),(445,1711436585126035516),(450,1824007879146037254),(451,136355549880457),(452,309521584144435491191459741730),(455,1657386792527921200),(456,1842004685469474822),(457,1486237360156401674),(458,1486246156249423882),(460,255045873156951779398740230154),(461,15053106169082507141192),(464,309515235143798960622326333474),(467,1823983689890152463),(468,309519165923802806174831992866),(469,1751930493898776586),(471,436899196801646618),(476,15200626076826045120544),(477,1751932692922064902),(479,34456525915544701768908806),(480,15052993577442018517068),(481,14315123814493300858897),(483,3689785713937504026653),(485,52174227224088951577941800193437548550),(486,14315123814493904920648),(488,309517352276634317415055220770),(495,14629969947),(496,1711436585663037500),(500,1058472919313989746),(501,1085496714625130641),(504,69521499201562003577888790),(505,69521499417766674615951407),(506,8855446079355061403737),(511,481918149437308975),(514,1085494518957547689),(515,12987016787981905887309),(525,1711436585662906428),(526,12470404365078758055954),(527,16980582641),(531,129758144512172),(532,136905641074802),(534,2147663886),(538,15436898419),(539,1540279456911474743),(541,53332488683552),(542,120410818691186),(543,30790016974870),(549,48384350666807),(553,846849518568709254457613541448),(556,50031738748942),(560,1540279456911474758),(561,1540279456911474710),(562,1540279456911376406),(576,846825948315481241548315213846),(582,7674331982249620406294),(584,1288077325875019790),(585,8043744285425212391538),(588,1558296054712647754),(591,1558295504352788506),(601,50031806079018),(608,119850391568398),(609,1288082823701569558),(610,465523393786755840861655188370248951742470),(611,1139539363686391922),(612,1139534964968824946),(618,413),(619,66528238829624),(621,432),(629,194620672491619),(630,194621209395299),(631,32040223946946570214768650),(632,420),(633,15705358563),(634,416),(635,428),(642,16174973137),(643,7261360160768999016161786257309768),(659,139102516641906),(661,986374640459890742),(662,130306088214726),(664,891425031574052344718489354278),(668,931043344219167655751412547668),(669,124259109585010),(671,136905372278929),(673,287),(675,8855486620552029077654),(677,2147696662),(679,259997331267128355574866067462),(698,14020088496555383291949),(701,53332220182560),(705,76171182131349938308202610),(706,12618090910408166268998),(711,132504708325518),(717,63779392733266),(718,117269494126184688160931874),(719,1139547610090455154),(721,9298276030114096889970),(723,53332488618016),(727,1288077325875019802),(730,68727262249052),(733,554663031952743786333545431062),(734,124258907996274),(736,32989308665882),(740,120410952876146),(741,123705863102487),(742,1117015867252736089),(743,139104932561010),(745,1139547610694869106),(746,1558296054712647739),(747,1121528814138876018),(755,26391433527334),(756,463901001410535438),(758,517946946456313882),(760,981870484633419790),(761,1099007517198532722),(763,50031738748950),(765,1013428127685329010),(766,139104932307058),(767,1058466318485872755),(768,463901001343385614),(769,124259244064882),(770,1135041810433212531),(776,50583642456090),(778,517964540790104090),(779,11142887389280432676878),(786,98967590600758),(789,3209985700644520198170),(791,767614100285683728870908674075),(793,1139547610090717298),(794,16711590002),(795,517946396431958042),(796,1058473471284396146),(801,32039338462675541940101126),(803,58830449360938),(804,12987052816778924843040),(805,1745010702),(806,48384350666774),(807,4612122917624860860448),(808,120410886217843),(809,63779392602162),(814,14315123789751604543522),(817,15089887040847405711394),(818,1139531116543623282),(819,123155504037921),(820,1121520566325100658),(821,3547451),(827,481917599077490714),(828,91282754871981364071415822),(829,1117015863091527730),(830,129206374768782),(833,3383583),(837,3514655),(838,1139547610090758258),(839,1121524407836917814),(840,297135834677144667480610062360),(841,3187043),(842,3187015),(843,1117015862554853409),(844,481918149437284378),(848,128102769434758),(850,1058472916428152946),(852,1666451723256750181),(857,118211795402866),(858,11326751249810657181730),(861,8855491120847081283680),(862,129207314849906),(865,544988887064903712),(867,3547447),(869,74961296707196870690463759),(873,9150593986729276547159),(875,8634112117636982063142),(877,14630174747),(881,14362542103),(882,108203325485551235583762470),(892,103915124400182),(895,13288218639),(900,108207494967626950399967279),(901,3449175),(902,9298280541963685331113),(903,3514711),(904,101716369547318),(906,132506990280809),(912,544999334170386520),(913,1053928081825996833),(914,4243233054552609906714),(915,3514715),(919,1053922586415644778),(922,4612212999513684181024),(923,103366442352694),(924,1843233),(928,517963990832963606),(929,16980517037),(930,508963386433069073),(931,6346400621419037859975),(933,8264798949741574537249),(934,103365301502086),(935,4243016879570935824406),(939,563003285842886688),(942,1008926173768138785),(943,8194989824935212046459914814971951),(946,381),(948,67133519155187911042231414372339908647),(949,9298140877039728304144),(951,4612203994514123972650),(955,563003285842821152),(957,136905372786872),(968,47834259308566),(969,119861129461783),(970,12416606354),(973,127008761233542),(996,139104932528242),(1012,15772434651),(1013,129207784521866),(1024,113643491678320666228826199),(1030,80273610948662),(1032,80273610948666),(1039,1612398074918617126),(1061,11437499272096421175334),(1062,15503909014),(1063,1135030261869674529),(1065,1288061931168702478),(1079,1117015867252219962),(1095,103365435662481),(1100,129207784546442),(1103,106390084357094681826557981),(1104,9334831712004035788945),(1118,563013732679901276),(1129,563003285641101341),(1133,2332724718724998253256490438705158),(1136,103915124400275),(1139,101716369547399),(1140,118211728253063),(1143,1008885488952279089),(1145,130306356625550),(1146,1360149213027319825),(1152,1053962174002176150),(1155,123151745507355),(1158,126458467762203),(1163,1035951066040360999),(1164,128107064926350),(1166,11585118260682304167978),(1172,9150666051479267770566),(1175,14228791441),(1177,3547423),(1179,11142297321521979711530),(1186,110514207334542),(1188,13208386729564038815782),(1189,131951865233435),(1190,11142315338119512449038),(1191,76473708761179823500034248),(1192,896295497529737232),(1194,123708346867854),(1198,1085495067773821104),(1204,914316493377454108),(1206,1843353),(1207,103914385932346),(1212,3514721),(1213,3449143),(1215,707150362641645626),(1219,3416379),(1226,14698520730),(1230,284752808613717738307371589654),(1231,1035907082286850064),(1233,9150666051479267508390),(1234,3209985700644520198158),(1240,3547439),(1241,1117015867252219958),(1243,3416445),(1244,563012083009585200),(1253,118211460276366),(1254,111829881506892948957519927),(1260,132506923581645),(1265,13208413754460270542886),(1266,98967590600762),(1268,9298244509318241452204),(1270,12765709902292852490266),(1274,103365435777184),(1276,126454307012635),(1286,127007552815239),(1287,1080990361922691111),(1289,3449203),(1291,83569393745953),(1295,1035947767102824487),(1297,13288718417),(1300,32039338462675541940060166),(1301,9298212975316300472413),(1302,12766061198457352970266),(1303,57495520299320238845096499909224529946),(1304,3416435),(1305,11142315338119445266446),(1308,13651153631026661179442),(1309,9150634525731381903510),(1314,11585037213481465954351),(1316,129207314727054),(1318,85768417001505),(1329,224308023312483),(1330,1843345),(1332,86446830160536372779540512),(1334,11585073225236054728730),(1336,3416427),(1341,1396163716999209010),(1343,1974497),(1344,129207314825370),(1345,139104932765884),(1348,123709488193686),(1351,3449191),(1353,1053968764360220726),(1361,128646484713515),(1364,1121530463741853896),(1370,9664118799),(1372,123155772473377),(1373,1139547611030405333),(1387,981883686357368922),(1389,16712081577),(1393,1288061931168702486),(1398,1843357),(1399,123155772538913),(1400,139103993348301),(1402,13355929156955920621615),(1415,119856968712215),(1421,1053962173532438726),(1428,13577366650333038387277),(1430,103375185313602399407587400),(1436,8634085150470546735193),(1437,707149814161375293),(1441,14430126215),(1461,85765866831899),(1466,6789217058629136621704),(1467,74962293200719308109021382),(1469,14698102867),(1471,15772377242),(1472,124806650757288),(1479,16711999657),(1481,11437499272096421175318),(1488,563012083009732650),(1489,1053941280395296874),(1490,136354072559643),(1492,136905372401833),(1494,16980476061),(1498,14631010331),(1504,79168729899023),(1506,8597011493599558443158),(1510,101166680875153),(1512,10552519474048621871126),(1518,132506990485680),(1519,1630433370859986986),(1525,16979828853),(1528,981888633891168346),(1529,1396163716999208998),(1530,103365905481785),(1532,16711852213),(1534,1085496717980950733),(1535,1612345298024603689),(1537,1058472371437617291),(1538,1008926169741352987),(1540,14429634631),(1543,138553095847963),(1546,109412398870107956040917039),(1551,127008761258150),(1559,123617129618052973334986786),(1565,14429085719),(1567,14698102859),(1568,1612398074985766950),(1570,127007552839815),(1578,6912663591),(1582,130306356633800),(1583,963853889651286074),(1587,16712007833),(1590,16711360617),(1594,1080987065535692849),(1596,1121528812528042168),(1599,1612416766616059942),(1601,544988887400505424),(1604,6789163015433339715729),(1613,16174424169),(1614,846776247560437913),(1617,11437526291494759424041),(1620,203417369329699),(1621,53199119357155448965939336),(1626,132505379881158),(1629,1085497818096500936),(1640,563013732344275036),(1644,1288055334098911249),(1645,7859141725702904242312),(1646,199018785882147),(1647,132506990280849),(1651,1053968764360220730),(1653,91277847448039477437923375),(1654,131956025983003),(1661,12765664862997775466555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2208577 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc1d584b50685 0x564166864b114a 0x5e43bc8449027e 0x12403b84d509ae) (w 0x2c18d80550e96 0x207445a87b5011a 0x3cc0ca805900da 0x16c00d802d01d2)) (q (w 0x1ce40068ab90056 0x189c0318609000a 0xa44602806a8017 0x136c009866b04da) (w 0x1ed40468873103a 0x6843b540498036 0x18b402481f1028e 0xb407482a100c6))) (q (q (w 0x1ce40068ab9000a 0x15627f86270056 0x2f741a5803500cd 0x11c42c5835c806b) (w 0xbb40188b810132 0x159c1bd8307066a 0x13543c485a3006a 0x65402d82a101e6)) (q (w 0x2ae4002802d01d2 0x18240158739001a 0x1794018c0550c4e 0x189c303800b0bb6) (w 0x2ae4002802d01e6 0xac3048739001a 0x181c2ed80308017 0x1824002802d01e6)))) (q (q (q (w 0xac313800b05be 0x18c39c800d1572 0x159c38a82ca8063 0xc420d83e1099e) (w 0xc1c26a87790f12 0x16c00582db066a 0x65439c800d0056 0x5fc12b82d88063)) (q (w 0x1ac00983a10d8e 0x21cc45a881d09b6 0x12414a87b5011a 0xc1c01888b510e6) (w 0xb6c17182df066a 0x3cc31386070016 0x16c00d8195005a 0x1ce40068ab90056))) (q (q (w 0x2e0318609000a 0x1d0c19a82ed000d 0x16c55c8195063e 0x23040d087c28063) (w 0xcd418d8006806b 0x2c34b82f11752 0x65402d8031006a 0x1401680e90056)) (q (w 0x2e39c800d1572 0x319c17881231789 0x11c401386a08063 0x15c04540498276) (w 0x319c01880070092 0x3a4015819505e2 0x3455c8005005a 0x45c01e40078e72))))) (q (q (q (q (w 0x1dac0b0402b800a 0xf61cf84a88063 0x1c9c018c1a10061 0x6a024c62709ee) (w 0x22940a988b500d6 0x5b401e804910e6 0x7dc1088335060e 0x10341c0834b008a)) (q (w 0x18c079846f08e2 0x1d2c0ca802b0276 0x2ae4002802d01d2 0x11c201ec739001a) (w 0x65409d803d004e 0xad2002c02b000a 0xb7c14585e50616 0x22d4439801309e2))) (q (q (w 0x4e3da808d103a 0x2a3c01c81a112a1 0x115c26d84f10d8e 0x18c238819d0d2e) (w 0x2c16d802b000e 0x1ce400680050036 0x6c4778012800b 0x18c003869701c6)) (q (w 0x3400580051176 0x21ca002c02d0e72 0x58c0318069013a 0x22d440e802b1572) (w 0x1400d800b1176 0x21ca009c739001a 0x234013c8b9049e 0xb63da801b11de)))) (q (q (q (w 0x18c016801307e5 0x1ce400588bb001a 0x1c844a840138036 0x11c42068161099e) (w 0x13dc39385c908de 0x1a5c22b863f0bb2 0x1eb404e802b000e 0x1e94005819d0f6e)) (q (w 0x6c03181630342 0xd455c831f0026 0x1639c800d000a 0x1a42003c92f07a9) (w 0x4fc31b400b83f6 0x134411e837a801b 0xcf41bc838f039a 0x4e2f18b290712))) (q (q (w 0xf8c641862906f1 0xb8c16f82cb0026 0x2944db87590ef2 0x4e23d84f509aa) (w 0x47a015c0e90279 0x2cc015813b0052 0xbb413f8041000a 0x65418d83171746)) (q (w 0xa40b8813c8053 0xc6c5d182ed0082 0x2dd2014c195062e 0x2e8c17483350156) (w 0xa4447819500f6 0x1d1c08f81388057 0x2f345d180f1179a 0xa44478005032a)))))) (q (q (q (q (q (w 0xac0ca817c805b 0x2e8c13c805f0052 0x223c0ca802d05d2 0xac068802b0052) (w 0x1f72014c1950052 0x1eea014c029033e 0xa639180290342 0xb32015c2f10ef5)) (q (w 0x1cd41cd8573185e 0x394243833906f2 0xa4462882711ba 0xb622488d9119e) (w 0x61c22185d510f1 0x16d41b983b70e4e 0x23143ab877709ee 0x22ac03781210052))) (q (q (w 0x237c04f84f30592 0x176430484570f92 0x184201cc2f10c3e 0x1ff201ec54b1876) (w 0x454571872f00ae 0x10342378b4301f6 0x1a2c43c82950ca6 0x187c2ec803909ee)) (q (w 0xe6431802905e2 0x2d0c08a80570e5d 0x2fac46f404188de 0x1042068a390ca6) (w 0x21e414a84f51462 0x328c115404190c6 0xeac198865d0d3e 0x17b4069804d061a)))) (q (q (q (w 0x50c08781090c6e 0x11614a84c310a6 0x21e402280410ff9 0x218c01488c5104e) (w 0x136c33586c71266 0x28aa020c03911ba 0x116014843b0592 0x1ff4042831f03a9)) (q (w 0xa1419783c708b2 0x29a430188ab035e 0x231441388790592 0x1a2c020801b0052) (w 0xf2024c4f309ee 0xb244558a2b02a6 0x104014804910f2 0x13b4283404989e6))) (q (q (w 0x121c24183430d26 0x231446f80451652 0x236427988dd08ae 0x2a3c26a875901ca) (w 0xb2022c8cf09e2 0x189c049803d099a 0x135402287590ef2 0x21e416488ab02a6)) (q (w 0x13cc467804911b2 0x23744318029118a 0xb604f80410072 0x44c01485f710f1) (w 0x22ac431802d1136 0x44c014854a8073 0x106431802d1136 0xf14109841f0b21))))) (q (q (q (q (w 0x190431f80f304a6 0xc7c190817702f2 0x4fc0a187fd034e 0x2a022c8790082) (w 0x66416c86490616 0x26dc4bd871f14da 0x1a143438683130e 0xa5408985af0c56)) (q (w 0xc3c2ba833a8017 0x12617386910d9a 0x12415782b10835 0x7ec23a84790093) (w 0x2e4c16c86490532 0x1a0c4db897b0e3e 0x13614a86850d0e 0x10442f0847502a9))) (q (q (w 0xa423c843a80ab 0xd7a02bc02d1136 0x1d9402b804903f6 0x11446f80550242) (w 0x226c0898879052a 0x209c4628863005a 0xb6400b833080ab 0x1cac18786c7039a)) (q (w 0x192417182df03fa 0x134248876500aa 0x484005814b029e 0x21e414a804511be) (w 0x218c016889b0226 0x10fc41388c50052 0x218c0898879052a 0x6a005c02d1136)))) (q (q (q (w 0x209c1e083910122 0x136016889b118a 0xa1c1b680190191 0x44c4ce843700ab) (w 0x1c3c31589a50096 0xa5453d86c512f2 0x209c4d2862b009a 0x21e414a8029118a)) (q (w 0x12ec016889b10c6 0x15e02288df0016 0x218c014804d0b5d 0x150c026c02d1136) (w 0x237c00584bb10f2 0xd345114059808a 0x1c2c38f8465050e 0x21401486870d06))) (q (q (w 0x10dc02a846480b7 0x53c27b870f12f2 0xa402c805b0b5e 0x209c016889b0226) (w 0x12ec4318879118a 0x15602288df0016 0xf04232836d050d 0x6a02cc4bb0736)) (q (w 0x198a02dc86303ca 0xe44536830f0616 0xb640fd805900b6 0x261c4bd870b0e3e) (w 0x124434286870d06 0x237c005805700aa 0x209c43c8295008a 0x226c0898029118a))))))) (q (q (q (q (q (q (w 0x152a005c863005a 0x441b5839b0722 0xe94011872f0696 0x3cc07484a70952) (w 0xa4462882702ee 0x218c016889b0226 0x12f43fe8879034e 0xfc09d40118072)) (q (w 0xe94011872f0696 0x129c25482dd001e 0xbb425e87fd03d6 0x4418d83171746) (w 0x12f43fe81a7005a 0xd52008c0390016 0x42011c3430d2a 0x226c08980290496))) (q (q (w 0xcca008c863005a 0x44c020803f827e 0x237423d803910c6 0x237c005831f0b9e) (w 0x46016889b0022 0x443fe81430081 0xedc026401190f2 0x10b42d38cd10d16)) (q (w 0x44c014887909ee 0x176446f801110c6 0x11ec46e82f10c3e 0x16ba020c02d1136) (w 0xa643958933007e 0xb444d81130052 0x46008803910c6 0x237417887c90081)))) (q (q (q (w 0x2c016889b08f6 0x3bc225400b8022 0xa402388788023 0x22ac431800b0fba) (w 0xb6c1a68140805b 0x3ec00782d708d6 0xa5408182d88073 0x136c36388790592)) (q (w 0x13cc46781e7005a 0x2c3ee8863013e 0x209c008402d8036 0x226c3ee8863118a) (w 0x132c005802d1672 0x460a6854a8017 0xb602880530c8d 0x10610081fb04bd))) (q (q (w 0x6402583b50381 0x10b421d870f06da 0x229427b864d0a96 0x1d0440c88a70b76) (w 0x114c34a83cc808b 0x15ec387858506da 0x22e2023c4f70876 0xcc434e404d8016)) (q (w 0x241c452405383da 0x15e089824080ab 0xf040858111066d 0x11e0238167075e) (w 0x99202cc3e30af5 0x116202dc1bb0372 0x215436d8047009e 0x32a427b872710ba))))) (q (q (q (q (w 0x11e20a84f51462 0x44c2d7816700a9 0x28c43548ca9008e 0x105427b84f50d16) (w 0xf1c3f64047803a 0x217c405885d10aa 0x742a581130f26 0x11ec049404f976a)) (q (w 0x217c049886880bf 0x1474009406790c2 0x13b419b873280d3 0x1b61d488aa80d7) (w 0x21543f683c710b5 0x2174037c85f1016 0x1de04f801c80e7 0x1e614d83a70d6d))) (q (q (w 0x2da03fc2ab0186 0x27c437408b869a 0x6423b80228127 0x1e443a0819306de) (w 0x127c1d884db1266 0x185420a84f70e4e 0x307c0c180828033 0x2262011c2090c72)) (q (w 0x24a203ac3ef00ea 0x192c10c8085128a 0xb7435280f68107 0x2140954099887a) (w 0x32d41ea84a5069a 0x2861a4839707da 0x152a052c5c90039 0xbf416c403f807e)))) (q (q (q (w 0x11ec089803e8157 0x1972064c09f003a 0x32e0a983bb114e 0x33ec08583b10c85) (w 0x155200ac0150c2a 0x292066c2210ade 0x2172068c0fb0226 0x272c1a540d395da)) (q (w 0xd5c4a740d7925e 0x13cc264850516ee 0xd5c359834a81bf 0x37e06f847101aa) (w 0x19f4071c6b301ad 0x3b607d87b901cb 0x260e183db0011 0xf8201ec4b10079))) (q (q (w 0xf52077c4ff09fa 0x320a078c5fb1512 0x52c1cc40fd8232 0x2e8441b40ff829e) (w 0x4060dd81bf104e 0x63208ac5cb09bd 0x6e4029411795da 0x11ec01f405383f6)) (q (w 0x52c02982d8807f 0x2bd2029c2951726 0x46643988c10d76 0x2ed208fc11300ed) (w 0x11ec022412195da 0x48400e854b00aa 0x47c2a58ba5013e 0x10b437f857a8247)))))) (q (q (q (q (q (w 0x2cea098c2190257 0xffc33d87f701e6 0x22e414a8143040e 0x4fc5bf88730f6a) (w 0x137c0d986ca8267 0x2dec21b413594ca 0x23409f8133026a 0x10b42a5870f010a)) (q (w 0x48c04f801d09ee 0xb9a099c01b023e 0x1041d382af0d9e 0x52c112883307fe) (w 0x11ec23e82951726 0x4c4265801d10de 0x26c409f8b7f0016 0x136c216854b12f6))) (q (q (w 0x47c091809f09e2 0xf02091c1330036 0xe44456825b0772 0xb6c00b877b00a6) (w 0x21c440c8b9300ae 0x2bb4023804500aa 0x12c04f801d0d52 0x47c216854b031a)) (q (w 0x13dc34584d50a02 0x48c2788a1312f6 0xc1c5418206802f 0xf441ff87b51182) (w 0x22d400d8295011a 0x2140268873103a 0x2994010801a808b 0xb9a029c11f15da)))) (q (q (q (w 0x7ec15783610d92 0x52c02b83ff0372 0x129a099c2951726 0xbc4103861f089e) (w 0x2340998c5f0f5a 0x4c423e801b0122 0x74029804d008a 0x12c09f8b7f013e)) (q (w 0x47c216854b010a 0x1824278897b002e 0x25b402340178246 0x21c3d5404590b6) (w 0xdd409c88db035e 0x176414f82cb05b6 0x118421580eb08aa 0xe5c1a683590696))) (q (q (w 0x28341ea83d7101a 0xc405885f010a 0x7bc519404787b6 0xd9c34d801b129a) (w 0xed4023818f029e 0x1b0c004864910c6 0x1144b6885d1366 0x3ec088810b04fa)) (q (w 0x1de438f880b0a02 0x1c3c345885509aa 0x7426d89b109ee 0x11e00b8869013e) (w 0x14e326834d0255 0x1fb4576885d1366 0x1a2c42a804715c6 0x5c04f801d09ee))))) (q (q (q (q (w 0x1be40d38736808f 0x3ae2fc8206810f 0x4bc46987ab10d6 0x2ad407582468217) (w 0x21442a87ed0286 0x116c2cd84e70fd2 0x1fb442980850216 0x1a3c42e85d9010e)) (q (w 0x319c022896d0c3e 0x1c7c280827d05e2 0x13dc345885509aa 0x11c5c7809f003a) (w 0xbc40434045802e 0x1f3423e8052810f 0x1fb4576885d010e 0x11c5c7804515c6))) (q (q (w 0x27c00e84f70d16 0xd2a00bc01710aa 0x103416e8b2d06d6 0x12a425386f7072e) (w 0x21aa022c13f0722 0x1fb406e889f0cca 0xcac0f5834b094e 0xf5c406839706b2)) (q (w 0x63c0428a0d07aa 0x1b0c23d83db008a 0x135438f880b0a02 0xc27b870f0d16) (w 0x11e4b6885c808b 0xd6462e4045808a 0xf5c18f86410a4e 0x193c1ed886b07aa)))) (q (q (q (w 0x21400b806f0d86 0x11c42a885b08b2 0x21a442a8017008a 0x213400e86e30222) (w 0xfc069404581f6 0x152c36d81430fda 0x11e4348855003a 0xc24029c5f710b5)) (q (w 0x215400b8045008e 0x1fb41798086808b 0x13dc345885510a6 0x10a430f4087808a) (w 0x2141038ab481a7 0xbc4069808701bb 0x21e3718017008a 0x69c435831f0e6d))) (q (q (w 0x216c42a806f0c9e 0x21c4b6885d00df 0x11400e86e305e2 0x4fc21e4045813e) (w 0x5c216854b01ba 0x11442a8053008a 0x1f0421e8206808b 0x214046813f0192)) (q (w 0x5c02284910b5e 0x21e00d8543003a 0x1ccc45c81db0129 0x12a41c88b7f0716) (w 0x12442d78091027e 0x140400d8543103a 0x21c00e8017008a 0xfdc26381f4812b)))))))) (q (q (q (q (q (q (q (w 0x2dfc10c83d712aa 0x2140468135027e 0x7402284910b5e 0x3262a180170036) (w 0x21c064809510e5 0x11ec0984087813e 0x32602280958226 0x32445281210a95)) (q (w 0x44c04385f71162 0x72064c045003a 0x32443f8045012a 0x152c5768144812b) (w 0x324438809510e6 0x21c022801d0226 0xcdc5314087813e 0x29c41128cdd0c8e))) (q (q (w 0x2bb44b4409589ea 0x52c0a18095009a 0x139c33440c98716 0x974103864705ba) (w 0x3240e787ad10f2 0x4fc2548b7f0716 0x2140258091011a 0x44c216854b09b6)) (q (w 0x6c24780450a02 0x1de03b8017010e 0x3261788bcd019d 0x2792067c7d515ae) (w 0x33c0a98c5f0192 0x4c423e8635171e 0x2ed43458aed00aa 0x74089854b09ee)))) (q (q (q (w 0x1dc0438045002e 0x10140194017813e 0x1a940bb40458a6a 0x3da03bc3270f2a) (w 0x4e2007c00f01b2 0x14ec0d380f300ee 0x3c29d40778412 0xa4013407780ee)) (q (w 0x336c2e64027929a 0x8641a583870252 0x307c28989a306ca 0x2e4c0ee82db0a32) (w 0x87c089819500ae 0x1400e84f112f6 0x4fc041408780c6 0x68420687ad094e))) (q (q (w 0x21c0498873086e 0x1c3c10f81130ca2 0x18c002801d09ee 0x5a041c003002e) (w 0x20e04180878e72 0x8643c884150da5 0x146204fc113069a 0x87c064c05703ba)) (q (w 0x21c40498740819f 0x44c04f80cf01bb 0x1400e84f112f6 0x1202075c01700c6) (w 0x44c085c34d12da 0x1400e84f70e1e 0x48400c411f80c6 0x33c00cc87f10e2))))) (q (q (q (q (w 0x20c35480eb023e 0x1404278897b1426 0x1400e80630226 0x2a40064083802e) (w 0x103420c82b11502 0x171c2e181e503be 0x10fc4bd8a1300ae 0x36089829509e2)) (q (w 0x29245bf809712fd 0x29340d087ad0432 0x123c031809310e6 0x18c002801d001a) (w 0x2a604b85fe8127 0x1fa427387390125 0x20e041801b002e 0x74278897b0191))) (q (q (w 0x24e00b8063000a 0x2294158819b0415 0x139c4e685c3115a 0x6e40f281df0126) (w 0x44c14a80571726 0x13c450986a912f6 0x5c0318005003a 0x44c04f80dd0193)) (q (w 0x5c002801d00c6 0x13dc387810a813f 0x1d3c1ef820a819f 0x27342e188ad0562) (w 0x77c067809309ce 0x15c5c981b903ca 0x1aa44bd8113052a 0x1400e84f11426)))) (q (q (q (w 0x6404f801700c6 0x13c450986a9013e 0x7403181130a02 0x6c0418017000a) (w 0x53c09281328033 0x13428c87250432 0x44c5c98609043e 0x25ec02b81e503ba)) (q (w 0x18c002801d09e2 0x1fa4273800c8107 0x18c002801d0106 0x5da006c01b002e) (w 0x20440748b8f11c2 0x20e00b819506ca 0x1e6c01780250275 0x25fc04140258a32))) (q (q (w 0x5c0ca802506ca 0xbe1788003091e 0xe8c25480a912fd 0x6843d6802f043e) (w 0x344398a17149a 0x137c00c848f002e 0x272006c017032a 0x66c26784790092)) (q (w 0x49420a88ad114a 0x6e40ef87910886 0x15c5c9834d0432 0x182400d81130192) (w 0x1aa44bd84d50f12 0x3400c84f11426 0x5c0318005003a 0x7c28d8378805f)))))) (q (q (q (q (q (w 0x1264311829702a2 0x1e440ba82f10c96 0x134c267847908ea 0x1d0420a8a17017e) (w 0x203c438887b10e6 0x284c4d886a9005e 0x136c3ac870f0e4e 0x44c26a84f709e2)) (q (w 0x5c002801d00c6 0x137c00680190036 0xcd2006c017032a 0x66133825704e2) (w 0x87419887330ed1 0x62417f814b0722 0x284c14a85ed049a 0x6e426d866b09e2))) (q (q (w 0x60417d401f83ca 0x7e00c801f0e9e 0x19ac16d80570036 0x136c21f897b1362) (w 0x74089819509e2 0xbe0318295000a 0x2b5c5f88c9d057d 0x1260ca815300aa)) (q (w 0xbe280802f002d 0x204407488e1014d 0xc1fd8283188a 0x1eb450b81950107) (w 0x21cc526800d0342 0x21ba049c017005e 0x1d04438402b8056 0x7403181130126)))) (q (q (q (w 0xbc4398a170056 0x3600b8005001a 0x19ac4d88195003d 0x44c21f82db09b6) (w 0x13c44bd8057052a 0x7e0318005003a 0x3600b87390019 0xd3404b81c70f35)) (q (w 0x103416e8791040e 0xbe00181eb094e 0x32ac0b788e70669 0xbd2049c03b0166) (w 0x10a404a800b0602 0x10fc29381f10526 0xb6c19382b70f2a 0x27601488b88017))) (q (q (w 0x2c19a83070d32 0x128c0e3838b0126 0x81c16e80990b7a 0x192c0428091011e) (w 0x14040f5802f027e 0x740318113032a 0x6c0018017000a 0x3d4058400b801a)) (q (w 0x16f40e38b81188a 0x21410382dd03d6 0x9fc13c8329004e 0x136c00589b104ce) (w 0x39c00d8003002e 0x167453d400b801a 0x79409383cb0776 0x28cc3fc81f904d6))))) (q (q (q (q (w 0x50c0a780e104c2 0x13c44bd81130302 0x7426d866b1362 0x213a04fc225000a) (w 0x14ec33284e7182a 0x19dc0428289040e 0x194096809f0c96 0x29c400d81130016)) (q (w 0x7400680e709ea 0x2e00b8063000a 0xa4032cc3f0129 0x9c33c8c7503ca) (w 0x4fc0c0814f0296 0xa626d89b10036 0x23cc04fc38b0129 0xc7c32085270526))) (q (q (w 0x1eec0fa8677014f 0x214048808f011a 0x2c55c80290c96 0x44c280801b01ce) (w 0x5c002801d00c6 0x229c036400b801a 0x54c6768c0f01c2 0x1400e81130302)) (q (w 0x13f41d983c08053 0xf6408c8af50432 0x254398838b03b6 0x6f414983a7066e) (w 0x13d453885010cee 0x192c0478091010a 0xb6c53d406d8226 0x9ac0f28335024e)))) (q (q (q (w 0x229c18f826704de 0x33b401480271466 0x6540c08153029e 0x136c4d884f112f6) (w 0x2740318005003a 0xa4c04f80068053 0x244047831f0a4e 0x192c0368677010a)) (q (w 0x18c08985010052 0x6c0058005003a 0x27e00b809d001a 0xa4c18383a70ebd) (w 0x12cc325806d037a 0x27c3ae8bb5148a 0x44c280809d044a 0x19ac006801b0016))) (q (q (w 0x7427a8a7109b6 0x27e00b8063000a 0x2a604b83cf0f35 0x30203bc20900ed) (w 0x8c41a587eb0152 0xe3c1fa407580ea 0x1dc5e684270ace 0x3e42f940778412)) (q (w 0x1e4403b840d15de 0xfa428d834d0432 0xb6c0ee80190c72 0xa240078a7b05b2) (w 0x27c10480750a76 0x136c3ac897b0cd6 0x44c0ca84d509e2 0x5c002801d00c6))))))) (q (q (q (q (q (q (w 0x29a007c00d0036 0x19dc0428091011e 0x274014864b00da 0x7403181130a02) (w 0x3400d800b000a 0x6600b800f1572 0x1b60a981c500a9 0xe2c51483ad0b05)) (q (w 0xd401889ed082e 0xc62a68005003a 0xd2c01983831419 0x8c29389f50e9a) (w 0xc42e98af1063e 0x2343d987a50f6a 0x192c0428091011e 0x44c0ca84f70e4e))) (q (q (w 0x6c002801d00c6 0x82400b8ab90cce 0x3c00c806d001a 0x192005c00b002e) (w 0x53c0a58a3303ca 0x26c4007c13f0302 0xa45da401989b6 0x274280800e8047)) (q (w 0xf62007c4db1362 0x41c587010116 0x23c0de8293012a 0x192c33b80850122) (w 0xa627b870f0226 0x6c280848f001e 0x1400e809d001a 0x49a007c01700c6)))) (q (q (q (w 0x7e40f28049046a 0x28cc453828507a2 0x1b460780e1004e 0x6040a9814f176a) (w 0x136c4d8809d0226 0x9e0318005003a 0x8643db83c10f69 0xe341ea83d907f6)) (q (w 0xa4c04a83370716 0x244047808d037a 0x192c33b8029010a 0x9a014c1130a02) (w 0xa1414180490e86 0x3c0148bb500da 0x340318005003a 0x5c04e801b0016))) (q (q (w 0x9e1048044801f 0x82404c8bfd0695 0x54c18385c08053 0x86411786d3066a) (w 0x77431c83e90a6e 0xa2421f82d905b6 0x175c4ec834b0a76 0x13c44bd8113032a)) (q (w 0x3410480270052 0x1400e800f0016 0x5f2005c01700c6 0x2b407989b912de) (w 0x24c1ed892f04ce 0xbc4bf8c45012e 0x44c0ca848f10f2 0x34002801d00c6))))) (q (q (q (q (w 0x6843d68a17149a 0x3e00b800b10e6 0x10dc306840d02e5 0x44c43f886f0026) (w 0x1c3c439880f10ea 0x4e002801d09ee 0xcd428d8267071d 0xc1c00982f10c3a)) (q (w 0x12c42da837b0bb2 0x285c00681950ad2 0x1e243ac800b10e6 0x4e00b806309aa) (w 0x1d341c382190a2d 0x21bc4978c45017a 0x2f3413c807b05e2 0x8a444785270926))) (q (q (w 0x21c4009888112de 0x140ca887b001e 0x6843d6800d00c6 0x21e44398a4d142e) (w 0x2c6a007c0170016 0xd341fd8cdf0a5a 0xac14280830896 0x740318195001e)) (q (w 0x1eb450b8a4d000a 0x2c00b88730342 0x4e416d843e801f 0xa9407480d90512) (w 0x92009c20901ee 0x10dc1a6886f05e2 0x1c3c009840d0f22 0x18c089819509ee)))) (q (q (q (w 0x285c1048005003a 0x2c00b8873149a 0x2e043800d001e 0x21945518ba110d5) (w 0x235a006ca9310c6 0x6e40f388c307a2 0x3414a87250c5e 0x26c4278897b044a)) (q (w 0x2eb40ad400d89b6 0x5ec2ac85670716 0x29c411288611526 0xc005800d09ea) (w 0x1ee44508590801f 0x26543fd88f5175a 0x4fc0a18a0f03ce 0x3c14a87250c5e))) (q (q (w 0x26c4278897b044a 0x4e005800d09b6 0x1ee2007c00f0099 0x79c3fd88f50352) (w 0x1c943178143141e 0x894009800f052a 0x26c4278897b009a 0x15a007c00b09b6)) (q (w 0x74031801f03ce 0xcc43704013800a 0x23c061828f062a 0x291434c823b0122) (w 0x13040bd81630bee 0x202c039885b0db6 0x136c335822510c2 0x2c278897b0026)))))) (q (q (q (q (q (w 0x291450f862e802f 0x3c00b82950e4a 0x26c4335800d0c4e 0x2c27884db12f6) (w 0x1b8a006c04d044a 0x14ac2a580970126 0x3e0d484a9027e 0x99c0078b6b048d)) (q (w 0x30542ab81070716 0x34164886b0ad2 0x1eac43084f514e2 0x134112886511ea) (w 0x13cc26d89b10036 0xcac150400f8016 0x17c43486330b3e 0x219400786270452))) (q (q (w 0x74430885f10ba 0x13cc00d800d0592 0xea446b400f8016 0x3bc46640179186) (w 0x9ac16c82f9024e 0x5c67581e704de 0xb9a00fc14f0202 0x10448e86cf08fa)) (q (w 0x23941d38333007e 0x7c41588bb0566 0x13543c4804d044a 0x19ac4d884f112f6) (w 0x52c09f811309b6 0x1a2c24880910b5e 0x12a200fc01b09ee 0x49a012cbad17be)))) (q (q (q (w 0x252c013c26f04d6 0x1fe467581e705b2 0x24400f80250ff6 0x1244571813f029e) (w 0x89400781130b5e 0x34164801d009a 0x25ec27b868b0036 0x29c426d89b109e2)) (q (w 0x3e00584f309ea 0x38400fc01711a1 0xb5a014c2250c02 0x33ac0f3826717ea) (w 0x6f4183801f0057 0xa40c086770d32 0x136c4d884f112f6 0x6200fc063032a))) (q (q (w 0x6611281810c02 0x25405b833f0725 0xac38086fb0dea 0xc1c000831306ce) (w 0x24404781bd0526 0x6432586770d32 0x3c0ca80630226 0x136c387897b1362)) (q (w 0xb2400e84f709e2 0x13400584f3091e 0x1a62000c01b001a 0x13042fb867700fe) (w 0x13436d885b1016 0x3e000801b001a 0x303c40c88a70751 0x142200cc15319da))))) (q (q (q (q (w 0x5c01384fb09f2 0x179c0de84f1151e 0xf44564017844a 0x23c00b88bb11ca) (w 0x63c00e810f05a2 0x642d7854b0cee 0x9a00bc4f70d16 0x1804453862f0122)) (q (w 0x53c6768ceb03ce 0x25ec112890d02a6 0x6626d89b109e2 0xbdc27d8203024d) (w 0x8f418a81630086 0x179c3708773081a 0x23c1d3859f054a 0xa2414582d1059e))) (q (q (w 0x63c084810f037a 0x642a586770d32 0x1a2c39380170c4e 0x3c26a84f70ef2) (w 0x134112800b09e6 0x3e000801b001a 0x66c57a856d0629 0x1b8445b88d103b6)) (q (w 0x189c1d3802b0e62 0xc1c4bd89b114e2 0x192c0de828b0526 0x13c426d84f5003e) (w 0x8c08986770d32 0x654002801d00c6 0x6c0068001001e 0x1072000c04d0016)))) (q (q (q (w 0x362e385c3088e 0x3e43289b300cd 0x5e454803d11ad 0x2c21a87e90001) (w 0xcd418f82048033 0xb6c0d785e904ce 0x1ecc0c28b0f0436 0x1d1416c862f1096)) (q (w 0x24346768bb5143e 0x13c44bd801b02a6 0x2c21a84db1362 0x151c311401f852a) (w 0x2c30482e703ee 0x8e16d810301f6 0xee41e38395145d 0xa647188cb1162))) (q (q (w 0x8c0148ca3015d 0x1b2436e86fb055e 0x9641b083131096 0x740dd821d04ba) (w 0x18dc084810f011e 0x152c0c785af0bda 0x153414a8019003e 0x1a2c26a801b0002)) (q (w 0x284c4bd84f70e4e 0x9c49b401989e2 0x4fc5bf402985fa 0x16bc07d80a4805f) (w 0x13dc345802f0a96 0x14246368ba48063 0xb4c06584ed05be 0xbf410e826f0e66))))))))) (q (q (q (q (q (q (q (w 0x2c3c30085e90722 0x2a3c4bd8185021e 0x2c50f890d09e2 0xa2019c1531032) (w 0xcc21682d90122 0x24346768a1f114e 0x13c44bd8153029e 0xa600584db1362)) (q (w 0x207a019c1bf00d5 0x3b401ac47103ce 0x214047801d0066 0x16bc07d8109021e) (w 0xa466c854b031e 0x42a680190062 0x2a3c27b868b0036 0xbba00cc00b09e2))) (q (q (w 0x1fdc2f482671912 0x1ed40408143030a 0xb6c45b88bb0e8a 0x40c03880fb1096) (w 0x15c00e829507e2 0x13c44bd801b122e 0x328c45f40318016 0xeac36780230cba)) (q (w 0x23c1d382af043a 0xc40c785ed0c6e 0x212c1f8801d0212 0x13dc345829500ae) (w 0x207445a84f112f6 0x2c00d8019122e 0x153401780288047 0x214072801c8053)))) (q (q (q (w 0x152c0c785af01f6 0x1d143da80230052 0x1a2c00c88b71176 0x2c00d800109ee) (w 0x8e3f486da8033 0x11bc55d86051551 0x162018c34717f2 0x31419b4041890e)) (q (w 0x21a4020834509de 0x7406b84410062 0x1fa442d83af002a 0x214048808f0cfa) (w 0x152c0c787ab01f6 0x1a2c393802319b2 0x6c2a6843509ee 0x2194405885f0016))) (q (q (w 0x4fc5bf86da802b 0xbc406980068087 0x63c43487ab010a 0x1c7c345800919b2) (w 0x1b8c26a84f70746 0x1e00d8309003a 0x19f418f852701ad 0xf40428ab510d6)) (q (w 0x216c42e807308b2 0x5402180070013 0x11600c800110ba 0x193c43585fd001d) (w 0x216c022801d009e 0x217400a8043000e 0x152c00580010032 0x3e00080190086))))) (q (q (q (q (w 0x4e00d805d0025 0x29241a683030f21 0x79c0558600802b 0xbe01780008033) (w 0xbc32580850029 0x1400e81130002 0x6200ac00f00c6 0x1400e81130302)) (q (w 0x116009800e805f 0x60448680190035 0x54031801d0226 0x3c00284f112f6) (w 0x1a400e40198016 0x24641a54049800a 0xbc40698c67125e 0xf342948538809f))) (q (q (w 0xe9c1b084b10ee6 0xd3420b840f01fa 0x235423d844b08c6 0x22a43dc867d009e) (w 0x230c41188d103fe 0x1c3c26a87790342 0x24404284f70e4e 0x74089864b011e)) (q (w 0x8e202bc063000a 0x2d40938059847a 0xcc05c8bff09f6 0xb5c08681bd0516) (w 0x23c02b81e705b2 0x64325801b0122 0x25ec54789b1008a 0x42a684f109b6)))) (q (q (q (w 0x1400e81130016 0x66007801500c6 0xcc10e8bff024d 0x9c14982d70bce) (w 0xfc448b8091011e 0x192c4bd8a8f0036 0x22ec02a84f1008a 0x5400c88b5116e)) (q (w 0x44c00580010a9a 0x3c0318005003a 0x28c35e834a8003 0xf4401288d6801f) (w 0x287c0f388c313f2 0x4fc0a9862f0372 0x25ec1128725052a 0x29c426d89b109e2))) (q (q (w 0x22a200ac00b09ea 0x660c280d10c02 0x1f0425382db18f1 0x7401f839705ae) (w 0x23416484a9133e 0x54c00c842d17a2 0x1a2c11284f3027e 0x2c278897b09ee)) (q (w 0x2572013c01b002a 0x99c359834d18fe 0x3ec00e85e708e2 0x152c2d782d10f72) (w 0x894013867719b2 0x13c454784f70d16 0x9e00d80150016 0xfec66f85670919)))))) (q (q (q (q (q (w 0x2c11281530032 0xc5201fc285002a 0x142a022c3c7007a 0x80c02288a91812) (w 0x1b7411e82770392 0xeac2f382c90d5a 0xb4407d801d011e 0x16bc0c781bd0516)) (q (w 0xfc33b86990a96 0x2a3c00a80270136 0x165c27b84f10d16 0x6c112800b09e6) (w 0x252464d8ab4804f 0xe4a01fc01b1466 0x54c0a783910dfa 0x21840bd83b31016))) (q (q (w 0xa8a022c00b044a 0xfc0f480450112 0x191c2b38a8f1362 0x2a4c0bd84f109b6) (w 0x9c430801b044a 0xf042bd403f8016 0x106c25c84bb0786 0xeec18583ff055a)) (q (w 0xaec134811101fe 0x2ad430b842d1466 0x217c430801b0f56 0x13543c4814f1016) (w 0x136c4d884f70d16 0xc3c14d83fe808b 0x1ab435b82770396 0x28cc1dd833103c2)))) (q (q (q (w 0x21840c281110c2e 0x740a5814f1016 0x21ac26d89b10612 0x2c27a8a71004a) (w 0x89409f81430fda 0x18d431240578db6 0x11c042853f04ea 0x26c0d48057085a)) (q (w 0x29c4012886b008a 0x1fb4184801d09ea 0x165c09f81430db6 0x9c00d82250016) (w 0x1e40c74045807e 0x152c34580c30556 0x11427b86770d32 0x6c013880b007e))) (q (q (w 0x10ea013c001009a 0x194c20e8443088a 0x87410081cd0562 0x79c30085e91096) (w 0x1c1400684f909d6 0x16c1c883310e66 0x54c14a810f030a 0x284c4bd814b029e)) (q (w 0x3626d89b109e2 0x6c16c87e9143d 0xfc089800c807f 0x15340a984f112f6) (w 0x3614a84350036 0xd34285854f0a19 0xabc3f48471002e 0x8740c7825d1096))))) (q (q (q (q (w 0x1a2c4bd8a8f0446 0x13dc27886370bda 0x42407d801b086a 0x36c089801d021e) (w 0x9c0068001086a 0x9c006854b0016 0xb7c298400d8016 0x2a3c1698bff039a)) (q (w 0x87439f84f112f6 0xeac198803305fa 0x206445488a70032 0x54c0a780d1143e) (w 0x5a00cc10f0212 0x5e2788a8f006a 0x7407d841f0b92 0x63c04780330226))) (q (q (w 0x6c00584f70d16 0xd62a68109021e 0xd42e480df002d 0x1a2c0c7808f0066) (w 0x42407d854d09ee 0x2c089801d021e 0x2c00c80178036 0x6600d854d0b2e)) (q (w 0x1ecc01acc9b0a11 0xcc5bf890d143e 0x10b45478091011a 0x4fc2a6800b09e2) (w 0x6c0a9814f0296 0x4013800d0032 0x400680190a96 0x10d4011400d804e)))) (q (q (q (w 0x216c51683d48033 0x1eac04287e907f6 0x1c9c00c8cd9031e 0x36c27b886b0d16) (w 0x10a00cc01b086a 0x22011c027001a 0x400680190612 0x2601180270016)) (q (w 0x1eac388828507d5 0x1b8c0038cd900de 0x7427b854b0d16 0x3400c80230012) (w 0x400580270036 0x13400a801a800f 0x1fa402a400990ba 0x1c004800b086a))) (q (q (w 0xa1444782ee801b 0x1fdc3da82db034e 0xc1c1888cd91096 0x17040cb868b12f6) (w 0x245c46084f709e2 0x24006801b01b6 0x21740008435052a 0x164a004c00b000e)) (q (w 0x99c0508cdf179a 0x33ac01287b505b6 0x234112891717e6 0x744bd89b114e2) (w 0x136c27a842d0036 0x13cc02682c909e2 0x1fdc00588b70002 0x2402a80d10286))))))) (q (q (q (q (q (q (w 0x2dfc003885d027e 0x36003813f00aa 0x68c51d86190669 0x99c44780810682) (w 0x7414483070f6a 0x19dc34c8cd919d6 0x1a2c4d880fb0226 0x136c0cb854b0036)) (q (w 0x4279804d09ee 0x2c00388b710ba 0x38a00ac00d0012 0x63c00e87b5010a) (w 0x3ec08980d519b2 0x6c27b854b0d16 0x2174004800d002a 0x4c003c001000e))) (q (q (w 0x9dc0ed80cc8013 0xe4446b86ad0e66 0x77c0f280250776 0x98451989f9121a) (w 0x4fc0c0802f01c2 0x894031801d0226 0x136c4d884f112f6 0x2c00284f514e2)) (q (w 0x1ee41c5858e801b 0x244047802b012a 0x192c1498307010a 0x26c400686770d32) (w 0x6c27884db12f6 0x6540008597009a 0x1400e81130016 0x2400381a100c6)))) (q (q (q (w 0x64429e8cba801b 0xa1417880d30c46 0x118c2068a808027 0x1ee400988d508f6) (w 0x25ec01781ff121a 0x44c27b84f10e1e 0x6840318005003a 0x24006800b0036)) (q (w 0x4e003813f0002 0x2ec1bf803b06d1 0xa141fd834107ae 0x140ca81ff0f72) (w 0x73402c80b4802b 0x2ffc05c83a709f6 0xb5c01981bd0516 0x540f3810d05b2))) (q (q (w 0x26c40428091011e 0x136c325897b151e 0x1400e811309e2 0x6c009801580c6) (w 0x684004800d0a9a 0x2600380010016 0xbc015830706b5 0x6c4bd89b1044a)) (q (w 0x65402684f109b6 0x18c002801d0226 0x174017400d916e 0x2445b80630036) (w 0x52009c00b000e 0xfc43258295011a 0x342a680130036 0x7403181130012))))) (q (q (q (q (w 0x40058007000a 0x42403083528003 0x8fa003c113021e 0xa3411340098ede) (w 0x10b416c8091052e 0x1f3a006c4f112f6 0x24006810318ce 0x1b9428d852110fe)) (q (w 0x203c43a87090dae 0x79c2788a8f10f2 0x36005887710aa 0x4742d080070a15) (w 0x1f2009c5690eee 0x99c009896f111e 0x6145da81510bd2 0x1d6443c8873101e))) (q (q (w 0x79c2788a8f09aa 0x40c3e781af01f6 0x21c443b87450f5a 0x2154089801d0592) (w 0x4006800b09e6 0x278c346887e8027 0xf44408471069a 0x7416488710026)) (q (w 0x13cc43980fb0226 0x21dc0f384f1151e 0x6c00688550016 0xefa009c00110f6) (w 0x24404780158552 0x152c21682d905ae 0x79c00680130033 0x25ec42a88770036)))) (q (q (q (w 0x443d800b09e2 0x8a444789e4801b 0x22f2009c88112de 0x10342ec8437099e) (w 0x2f3400982a50346 0x2fcc16c82db0512 0x13dc387887909e6 0x21ec00584f112f6)) (q (w 0x2154002801d0226 0x6843d68a17149a 0x31540008873001a 0x4005885510ee) (w 0x241a882268027 0x1b5c2908297051a 0x21d40f3870905b2 0x21e442a8877101e))) (q (q (w 0x6c2788a8f12f6 0x1400e81130026 0x442a887b001a 0xd3465a40098016) (w 0xd2c28d83bd0a16 0x141448085b90b6e 0xa145e08616801b 0x2c26d89b104ce)) (q (w 0xb24359800c8027 0x13cc07d8113003a 0x21540f384f1151e 0x24009800b10ee) (w 0x21dc0f380190002 0x4278897b10aa 0x5416b400d8016 0x36006801a8027)))))) (q (q (q (q (q (w 0xd04003802d0545 0x146c6738879101e 0x21540f386d706e2 0x13c4547870910ee) (w 0x400680090016 0xd043d640078036 0x2c384808d0a36 0x34003842d0036)) (q (w 0x2400084f1151e 0x146c38485a2800f 0xc7c4f289e90e1a 0xb6c5e68335062e) (w 0x79c16c82d70512 0x44c3d6801b050a 0x1400e81a1149a 0x2a3c0048007032a))) (q (q (w 0x21dc27984f112f6 0x443988550016 0x8c44748810800f 0x1d143d6846f065e) (w 0x74359887b10ee 0x6c07d88550226 0x260058001000e 0x79c048801305b1)) (q (w 0x10b4006c01b0096 0x13c44bd80090a96 0x442a800b10ee 0x8dc1c2822c8013) (w 0x18042f4887100a2 0x6c00b818501a2 0x2c43b880f021e 0x1534000887310aa)))) (q (q (q (w 0x32004c009000e 0x13c42a5842d12f6 0x442a800b10ee 0x9bc35a40098012) (w 0x18042f4829d046e 0x101a006c181018e 0x2004262834f041a 0x21bc438804913c6)) (q (w 0x19f4027800f10fe 0x192c042808f0122 0xb6416b82a9001a 0x21dc407887503ce) (w 0x740898a17000e 0x6843d68855000a 0x1c7c43d88730012 0x13dc38784d50ef2))) (q (q (w 0x42788a8f12f6 0xd2006c01b0016 0xc1c4b7832d09ce 0xa2416d8bcd066a) (w 0x25ec54782d905ae 0x79c26a84f10f12 0x1eb400682850036 0x740d08a4d0226)) (q (w 0x21dc0048195000a 0x443988550016 0xcc41164009800e 0x18042f48051046e) (w 0x36084810f030a 0xebc43f80410685 0x35c43884410062 0x23c33e83ab0fd2))))) (q (q (q (w 0x1eb4006818f010a 0x21dc40788750e8a 0x10d4003854d10e6 0x13dc345887b0012) (w 0x44c00e80fb0016 0x3e00d800110aa 0x72009c0390061 0x27941ee80370782)) (q (w 0xf34447843b0b4e 0x159c2ca811d063e 0x1d6443d8875084e 0x565e681a909aa) (w 0x7443f801301ad 0x543e7810505ca 0x19f41b0833705b6 0x79c08d809105ae))) (q (w 0x21c40c680110036 0x215443b880f16fe 0x2421a800710e6 0x25ec27b868b10f6) (w 0x21409f84f1151e 0x3c2a5842d0096 0x7c00b0002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1835067),(1,1794187),(2,1761313),(3,1917152),(4,1835122),(5,231),(6,262474420308425731350481559575),(7,16107962400),(13,46),(14,1753174),(15,72544220128440338616868891),(16,702640709861376022),(20,594282247455008282839110385691),(41,981817157983928342),(109,139104396075234),(120,1013428123725840498),(138,15099944983),(139,1288153203116081174),(173,120410080510090),(199,157232310468622),(416,16175136913),(471,436899196801646618),(496,1711436585663037500),(531,129758144512172),(534,2147663886),(538,15436898419),(556,50031738748942),(588,1558296054712647754),(618,413),(621,432),(632,420),(635,428),(677,2147696662),(760,981870484633419790),(837,3514655),(881,14362542103),(915,3514715),(924,1843233),(928,517963990832963606),(1012,15772434651),(1013,129207784521866),(1146,1360149213027319825),(1206,1843353),(1213,3449143),(1240,3547439),(1266,98967590600762),(1270,12765709902292852490266),(1300,32039338462675541940060166),(1318,85768417001505),(1330,1843345),(1343,1974497),(1351,3449191),(1361,128646484713515),(1370,9664118799),(1389,16712081577),(1398,1843357),(1471,15772377242),(1510,101166680875153),(1537,1058472371437617291),(1568,1612398074985766950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2208577 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1d0420a84cf0931 0x1fa43f588710716 0x2421a80071806 0x44c00584f70e4e) (w 0x3c42a8005003a 0x28a2007c00110e6 0x63c1d789ed011e 0x36c00688711102)) (q (w 0x21dc407801b0fd2 0x10d4003854d10e6 0x1c9c345800f0012 0x424087800b09ee) (w 0xf5a006c00110aa 0xd041fd851b1882 0x6c0f3808d0f5a 0x2a3c006842d010a))) (q (q (w 0x2154005887709e2 0x21fa006c00f0002 0xf844f285db15b6 0x109c18383170ace) (w 0xb5c16d8bcd066a 0x1354278878912f6 0x36c14281e71102 0x293408987ad0036)) (q (w 0x654002801d0342 0x2421a800f001a 0x21540058877000e 0x454000c00110e6) (w 0x45a003c855000b 0x1c2a5813f16fe 0x1e27b868b0002 0x2bb42f88a651569)))) (q (q (q (w 0x7c002854a8013 0x2c21a87e90012 0x56a004c0070002 0xe000800315da) (w 0x2400380290a95 0xe8c001400b8036 0x3c404284588007 0x1442d896d0dc6)) (q (w 0x24003800101f6 0x2c02940098006 0x29fc00380030012 0xe00087390002) (w 0x2003caed0001 0x23d43d5400989be 0x8400288651546 0x26c40038009036a))) (w 0x6c001800109b6 0x453f80010e72 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h95 h96 h97 h103 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2208577 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z2053,(R Z3013 u114 114)⟩,⟨⟨(R Z296 u66 66),(R Z4064 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1226 96),Z2233,Z3452⟩,⟨(R u15 Z517 15),(R (R Z1470 u31 31) u61 61),Z2594,Z3703⟩,⟨(R u15 Z726 15),(R u98 Z1829 98),Z2787,Z3862⟩⟩,⟨⟨⟨Z113,Z4003,Z113,Z113⟩,Z1032,Z2089,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z380,Z4122,Z380,Z380⟩,(R (R Z1282 u91 91) u93 93),Z2320,Z3536⟩,⟨Z565,Z1545,Z2654,Z3759⟩,⟨(R u15 Z786 15),Z1888,Z2878,Z3895⟩⟩,⟨⟨⟨Z184,(R Z4023 u87 87),Z184,Z184⟩,(R u18 Z1094 18),Z2117,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4140,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),(R u63 Z2388 63),Z3575⟩,⟨(R u15 Z619 15),(R u34 Z1720 34),Z2692,Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4044 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2191 u59 59),Z3327⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1402,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3603⟩,⟨(R (R Z670 u79 79) u93 93),(R u103 Z1789 103),(R Z2749 u119 119),Z3830⟩,⟨Z924,Z2027,Z2971,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3982 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z2057,Z3071⟩,⟨⟨Z303,Z4091,Z303,Z303⟩,Z1235,Z2241,Z3464⟩,⟨(R u15 Z524 15),Z1506,(R (R Z2616 u55 55) u59 59),Z3718⟩,⟨(R u15 Z742 15),(R Z1850 u108 108),Z2794,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,Z2096,Z3194⟩,⟨⟨Z389,Z4127,Z389,Z389⟩,(R u18 Z1290 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3542⟩,⟨Z590,(R u96 (R u95 Z1634 95) 96),Z2664,Z3763⟩,⟨(R u96 Z817 96),Z1898,(R Z2884 u55 55),(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z194,(R Z4028 u87 87),Z194,Z194⟩,(R u82 Z1113 82),(R u34 Z2128 34),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R u63 (R u15 Z2401 15) 63),Z3581⟩,⟨Z628,(R u98 Z1739 98),(R Z2697 u114 114),Z3805⟩,⟨(R u18 Z893 18),(R u103 Z1985 103),Z2946,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4048 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,Z2211,Z3337⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R u96 Z1432 96),Z2499,Z3633⟩,⟨Z694,(R Z1796 u97 97),Z2755,Z3835⟩,⟨Z936,Z2031,Z2990,Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3986 u93 93),Z88,Z88⟩,(R u82 Z1008 82),Z2067,(R Z3092 u59 59)⟩,⟨⟨(R u15 Z317 15),Z4099,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1245,Z2281,Z3489⟩,⟨(R u15 Z530 15),Z1510,(R (R Z2641 u119 119) u123 123),Z3725⟩,⟨(R (R u15 Z749 15) u31 31),Z1872,(R Z2802 u114 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1070 u87 87) u93 93),Z2103,(R Z3198 u61 61)⟩,⟨⟨Z399,Z4131,Z399,Z399⟩,(R u18 Z1303 18),Z2332,Z3547⟩,⟨Z599,(R u96 (R u95 Z1640 95) 96),Z2673,Z3773⟩,⟨Z821,(R u34 Z1910 34),Z2904,Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u98 Z2152 98),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,Z2450,Z3589⟩,⟨(R u15 Z633 15),Z1766,Z2710,Z3813⟩,⟨(R u82 Z902 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨Z275,(R Z4055 u93 93),Z275,Z275⟩,Z1192,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3351⟩,⟨Z497,(R u96 Z1439 96),Z2525,Z3641⟩,⟨Z714,(R u34 Z1802 34),Z2767,Z3847⟩,⟨Z953,(R u103 Z2042 103),Z2995,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),Z2080,Z3112⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4118,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1254,(R Z2297 u61 61),Z3496⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1539 96),(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨(R u15 Z779 15),(R u103 Z1881 103),Z2870,Z3883⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4016,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),(R Z2112 u97 97),Z3221⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R u82 Z1319 82),Z2341,Z3561⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),Z2681,Z3787⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4039 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1132,Z2172,Z3319⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),Z2459,Z3595⟩,⟨Z653,(R u103 Z1778 103),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u82 Z910 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z2965,Z3932⟩⟩,⟨⟨⟨Z282,(R Z4060 u93 93),Z282,Z282⟩,(R u96 Z1222 96),Z2228,Z3397⟩,⟨(R Z510 u66 66),Z1453,(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨(R Z721 u110 110),(R u34 Z1814 34),Z2779,Z3858⟩,⟨(R u18 Z971 18),(R u103 Z2046 103),Z3003,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z2054,(R Z3015 u114 114)⟩,⟨⟨(R Z298 u66 66),Z4081,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2235,Z3460⟩,⟨(R u15 Z518 15),(R (R Z1471 u31 31) u61 61),Z2598,Z3704⟩,⟨(R u15 Z729 15),(R u98 Z1837 98),Z2788,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z2091,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z382,Z4123,Z382,Z382⟩,(R (R Z1283 u91 91) u93 93),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3538⟩,⟨Z571,Z1546,Z2655,Z3760⟩,⟨Z788,(R u103 Z1892 103),(R Z2880 u55 55),Z3896⟩⟩,⟨⟨⟨Z185,(R Z4024 u87 87),Z185,Z185⟩,(R u82 Z1103 82),(R u34 Z2119 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R u63 (R u15 Z2392 15) 63),Z3577⟩,⟨(R u15 Z621 15),(R u34 (R Z1729 u2 2) 34),Z2693,Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4045 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2193 u59 59),Z3328⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1403,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3613⟩,⟨Z671,(R u103 Z1790 103),(R (R Z2750 u119 119) u125 125),Z3831⟩,⟨Z926,Z2028,Z2977,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3983 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z2063,Z3085⟩,⟨⟨(R u15 Z305 15),Z4093,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1236,Z2242,Z3465⟩,⟨(R u15 Z525 15),Z1507,(R (R Z2619 u55 55) u59 59),Z3719⟩,⟨(R (R u15 Z745 15) u31 31),Z1852,Z2795,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z2097,Z3195⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨Z593,(R u96 (R u95 Z1635 95) 96),Z2665,Z3764⟩,⟨Z818,(R Z1903 u97 97),Z2897,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4029 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),(R u34 Z2131 34),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,Z2435,Z3582⟩,⟨(R u15 Z630 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3806⟩,⟨(R u18 Z894 18),(R u103 Z1988 103),Z2947,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z244,(R Z4049 u91 91),Z244,Z244⟩,Z1186,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3339⟩,⟨⟨Z489,Z4167,Z489,Z489⟩,(R u96 Z1433 96),Z2511,Z3635⟩,⟨Z702,Z1799,Z2756,Z3837⟩,⟨Z937,(R u103 Z2039 103),Z2991,(R Z3943 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z2074,(R Z3093 u59 59)⟩,⟨⟨(R Z323 u39 39),Z4114,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1247,Z2283,Z3491⟩,⟨(R u15 Z531 15),(R Z1522 u32 32),(R (R Z2642 u119 119) u123 123),Z3726⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1874 u39 39),(R Z2804 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1075 u87 87) u93 93),Z2106,(R Z3199 u61 61)⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R u18 Z1306 18),Z2333,Z3551⟩,⟨Z605,(R u96 Z1644 96),Z2678,Z3774⟩,⟨(R u96 Z822 96),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4033 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R u98 Z2163 98),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2453,Z3591⟩,⟨(R u15 Z634 15),(R Z1768 u39 39),(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨(R u82 Z903 82),(R (R u103 Z2006 103) u111 111),(R (R Z2961 u123 123) u125 125),Z3929⟩⟩,⟨⟨⟨Z276,(R Z4056 u93 93),Z276,Z276⟩,Z1198,(R (R Z2222 u111 111) u123 123),Z3390⟩,⟨Z498,Z1440,(R (R Z2537 u97 97) u114 114),Z3642⟩,⟨Z718,(R u34 Z1810 34),Z2768,Z3848⟩,⟨(R (R Z964 u87 87) u91 91),(R u103 Z2043 103),Z2997,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2083,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,Z1259,(R Z2299 u61 61),Z3500⟩,⟨(R (R Z561 u79 79) u91 91),(R u96 Z1540 96),Z2647,Z3741⟩,⟨(R u15 Z781 15),(R u103 Z1882 103),Z2871,Z3884⟩⟩,⟨⟨⟨Z172,(R (R Z4017 u87 87) u91 91),Z172,Z172⟩,(R u18 Z1083 18),(R Z2114 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R u82 Z1322 82),Z2343,Z3566⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1668 1) 34),Z2682,Z3789⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z2912,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4040 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,Z2174,Z3321⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1394,Z2460,Z3596⟩,⟨(R (R Z665 u79 79) u93 93),(R u103 Z1779 103),Z2732,Z3827⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2011,Z2966,Z3934⟩⟩,⟨⟨⟨Z287,(R Z4061 u93 93),Z287,Z287⟩,(R u96 Z1223 96),Z2229,Z3405⟩,⟨Z512,Z1455,(R u34 (R u18 Z2557 18) 34),Z3665⟩,⟨(R Z722 u110 110),(R u34 Z1815 34),Z2781,Z3859⟩,⟨(R u18 Z972 18),(R u103 Z2047 103),Z3004,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z2055,(R Z3016 u114 114)⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,(R u96 Z1228 96),Z2236,Z3462⟩,⟨(R u15 Z519 15),(R (R Z1473 u31 31) u61 61),Z2604,Z3706⟩,⟨(R u15 Z735 15),(R u98 Z1838 98),Z2789,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z2093,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,(R Z1286 u93 93),(R (R Z2324 u110 110) u111 111),Z3539⟩,⟨Z584,(R Z1551 u93 93),Z2656,Z3761⟩,⟨Z814,(R u103 Z1893 103),(R Z2881 u55 55),Z3898⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u87 87),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R u34 Z2122 34),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R u63 Z2394 63),Z3578⟩,⟨(R u15 Z622 15),(R u98 Z1735 98),(R Z2695 u114 114),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4046 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2195 u59 59),Z3333⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,Z1404,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3620⟩,⟨Z687,(R u103 Z1791 103),(R (R Z2752 u119 119) u125 125),Z3832⟩,⟨Z934,Z2029,Z2978,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3984 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z2064,Z3086⟩,⟨⟨(R u15 Z308 15),Z4095,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1239,Z2247,Z3467⟩,⟨Z528,Z1508,(R (R Z2620 u55 55) u59 59),Z3721⟩,⟨(R (R u15 Z747 15) u31 31),Z1860,Z2799,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,Z2100,Z3196⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,(R u18 Z1297 18),Z2330,Z3545⟩,⟨Z594,(R u96 (R u95 Z1637 95) 96),Z2670,Z3765⟩,⟨(R u96 Z819 96),Z1905,Z2898,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4030 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),(R u34 Z2134 34),(R u63 Z3267 63)⟩,⟨⟨Z429,Z4151,Z429,Z429⟩,Z1343,Z2446,Z3585⟩,⟨(R u15 Z631 15),Z1746,Z2700,Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1991 103),Z2948,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4051 u93 93),Z247,Z247⟩,Z1188,(R (R Z2218 u108 108) u111 111),Z3341⟩,⟨Z491,(R u96 Z1437 96),Z2512,Z3637⟩,⟨Z703,(R u34 Z1800 34),Z2757,Z3840⟩,⟨Z940,(R u103 Z2040 103),Z2992,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),Z2076,(R Z3094 u59 59)⟩,⟨⟨(R u103 Z330 103),Z4115,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1248,Z2285,Z3493⟩,⟨Z542,(R Z1526 u32 32),(R Z2643 u119 119),Z3733⟩,⟨Z777,(R Z1875 u39 39),(R Z2805 u114 114),Z3881⟩⟩,⟨⟨⟨Z146,Z4014,Z146,Z146⟩,Z1076,Z2109,(R Z3200 u61 61)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,Z1311,Z2337,Z3553⟩,⟨Z612,(R (R u96 Z1658 96) u128 128),Z2679,Z3784⟩,⟨(R u96 Z823 96),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4034 u91 91) u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R (R Z2166 u108 108) u110 110),Z3317⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2456,Z3593⟩,⟨Z638,(R Z1769 u39 39),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u82 Z906 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z2962 u123 123),Z3930⟩⟩,⟨⟨⟨Z277,(R Z4057 u93 93),Z277,Z277⟩,(R Z1203 u32 32),Z2224,Z3392⟩,⟨Z504,(R Z1444 u91 91),(R (R Z2538 u97 97) u114 114),Z3644⟩,⟨(R Z719 u110 110),(R u34 Z1811 34),Z2773,Z3849⟩,⟨(R (R Z969 u87 87) u91 91),(R u103 Z2044 103),Z2998,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z377,Z4120,Z377,Z377⟩,Z1260,(R Z2300 u61 61),Z3505⟩,⟨(R (R Z563 u79 79) u91 91),(R u96 Z1541 96),Z2652,Z3756⟩,⟨(R u15 Z782 15),Z1886,Z2872,Z3885⟩⟩,⟨⟨⟨Z175,(R (R Z4018 u87 87) u93 93),Z175,Z175⟩,(R u18 Z1087 18),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R u82 Z1323 82),Z2345,Z3572⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1669 1) 34),Z2690,Z3792⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2922,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4041 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1141,Z2179,Z3323⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1397,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3598⟩,⟨(R (R Z667 u79 79) u93 93),Z1780,(R (R Z2747 u119 119) u125 125),Z3828⟩,⟨Z917,Z2025,Z2968,Z3935⟩⟩,⟨⟨⟨Z288,(R Z4062 u93 93),Z288,Z288⟩,Z1224,Z2230,Z3432⟩,⟨(R u15 Z513 15),Z1464,(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨(R Z723 u110 110),(R u98 Z1826 98),Z2782,Z3860⟩,⟨(R u18 Z973 18),Z2051,Z3007,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3981 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z986 18),Z2056,(R Z3017 u114 114)⟩,⟨⟨(R u15 Z302 15),Z4085,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1231 u87 87),Z2240,Z3463⟩,⟨Z522,Z1500,(R (R Z2615 u55 55) u59 59),Z3716⟩,⟨(R u15 Z739 15),(R u98 Z1841 98),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z2094,Z3177⟩,⟨⟨Z388,Z4125,Z388,Z388⟩,Z1288,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3540⟩,⟨Z588,(R u96 (R u95 Z1633 95) 96),Z2657,Z3762⟩,⟨(R u96 Z815 96),(R u103 Z1894 103),(R Z2883 u55 55),Z3899⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4026 u87 87),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4145,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u63 (R u15 Z2398 15) 63),Z3579⟩,⟨Z624,(R u98 Z1736 98),(R Z2696 u114 114),Z3803⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1955 u110 110),(R (R Z2938 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4047 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,(R Z2196 u59 59),Z3335⟩,⟨⟨Z472,Z4165,Z472,Z472⟩,(R Z1420 u32 32),Z2488,Z3632⟩,⟨Z692,Z1792,Z2753,Z3833⟩,⟨Z935,Z2030,Z2989,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3985 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),Z2065,Z3087⟩,⟨⟨(R u15 Z314 15),Z4097,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1242,Z2276,Z3488⟩,⟨(R u15 Z529 15),Z1509,Z2623,Z3722⟩,⟨(R (R u15 Z748 15) u31 31),Z1862,(R Z2800 u114 114),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,Z2102,Z3197⟩,⟨⟨Z398,Z4130,Z398,Z398⟩,(R u18 Z1299 18),Z2331,Z3546⟩,⟨Z597,(R u96 (R u95 Z1638 95) 96),Z2671,Z3771⟩,⟨(R u96 Z820 96),(R u34 Z1906 34),Z2901,Z3904⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4031 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,Z2448,Z3586⟩,⟨(R u15 Z632 15),Z1754,Z2706,Z3810⟩,⟨(R u82 Z901 82),(R u103 Z1997 103),(R (R Z2959 u123 123) u125 125),(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z262,(R Z4054 u93 93),Z262,Z262⟩,Z1189,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3343⟩,⟨Z492,(R u96 Z1438 96),Z2513,Z3639⟩,⟨Z705,(R u34 Z1801 34),Z2762,Z3841⟩,⟨Z941,(R u103 Z2041 103),Z2994,(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),Z2077,(R Z3096 u59 59)⟩,⟨⟨(R u103 Z333 103),Z4116,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1251,Z2294,Z3495⟩,⟨Z547,(R u96 Z1538 96),(R (R Z2645 u119 119) u123 123),Z3735⟩,⟨(R u15 Z778 15),(R u103 Z1880 103),Z2859,Z3882⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,(R u18 Z1077 18),(R Z2111 u97 97),(R Z3201 u61 61)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R u82 Z1316 82),Z2339,Z3560⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),Z2680,Z3786⟩,⟨Z830,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4036 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,Z2170,Z3318⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2458,Z3594⟩,⟨Z651,(R u103 Z1777 103),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3931⟩⟩,⟨⟨⟨Z281,(R Z4059 u93 93),Z281,Z281⟩,(R Z1208 u32 32),Z2226,Z3395⟩,⟨(R Z509 u66 66),Z1452,(R (R Z2539 u97 97) u114 114),Z3651⟩,⟨(R Z720 u110 110),(R u34 Z1813 34),Z2778,Z3854⟩,⟨Z970,(R u103 Z2045 103),Z3001,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z2088,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z378,Z4121,Z378,Z378⟩,Z1271,(R Z2302 u61 61),Z3524⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 Z1542 96),Z2653,Z3758⟩,⟨(R u15 Z784 15),Z1887,Z2877,Z3886⟩⟩,⟨⟨⟨Z176,(R Z4020 u87 87),Z176,Z176⟩,(R u18 Z1089 18),(R Z2116 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u82 Z1325 82),(R u63 Z2385 63),Z3574⟩,⟨Z618,(R u34 Z1719 34),Z2691,Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2932,Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4042 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),Z2185,Z3325⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1398,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3602⟩,⟨(R (R Z668 u79 79) u93 93),Z1781,(R (R Z2748 u119 119) u125 125),Z3829⟩,⟨Z922,Z2026,Z2969,Z3936⟩⟩,⟨⟨⟨Z293,(R Z4063 u93 93),Z293,Z293⟩,(R u96 Z1225 96),Z2231,Z3451⟩,⟨Z515,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R u15 Z725 15),(R u98 Z1828 98),Z2783,Z3861⟩,⟨(R u18 Z974 18),Z2052,Z3010,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
