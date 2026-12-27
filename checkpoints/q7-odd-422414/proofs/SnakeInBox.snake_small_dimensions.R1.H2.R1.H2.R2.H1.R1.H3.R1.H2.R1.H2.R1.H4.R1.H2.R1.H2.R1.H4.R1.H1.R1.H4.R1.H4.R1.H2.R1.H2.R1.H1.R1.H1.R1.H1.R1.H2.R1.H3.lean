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
private def s2209193 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14228750536) (lf 132507057873101) (lf 141838208024582)) (node (lf 7674566190327676371080) (lf 114912858267791) (lf 139104664527037) (lf 7674566190327676371080)) (node (lf 10551960966120767406094) (lf 12617996333166656897046) (lf 3424599) (lf 10551960966120767406094)) (node (lf 3288702993) (lf 12986944728738332016672) (lf 113259898847256) (lf 3288702993))) (node (node (lf 84122371432583) (lf 1035945575462789254) (lf 132507057856689) (lf 84122371432583)) (node (lf 14161436819) (lf 132505178595533) (lf 3482023) (lf 14161436819)) (node (lf 123705863938193) (lf 66526426882073) (lf 3309923) (lf 123705863938193)) (node (lf 12081062034) (lf 57731273482279) (lf 136349911810076) (lf 12081062034))) (node (node (lf 7453250302387237781643) (lf 12175256455500821782538) (lf 68727597867123) (lf 7453250302387237781643)) (node (lf 83573018345606) (lf 8855378520966094717072) (lf 3178789) (lf 83573018345606)) (node (lf 11275657350) (lf 15101288653) (lf 3309941) (lf 11275657350)) (node (lf 16711622837) (lf 136905372803303) (lf 128656685744206) (lf 16711622837))) (node (node (lf 5301723143) (lf 14027432139) (lf 66528306077785) (lf 5301723143)) (node (lf 6107127827) (lf 981902380739747986) (lf 3260741) (lf 6107127827)) (node (lf 7315267629) (lf 1008926177527169180) (lf 3506559) (lf 7315267629)) (node (lf 12685058205) (lf 1630361895557480490) (lf 131956428636256) (lf 12685058205)))) (node (node (node (lf 9799024774) (lf 56630687948871) (lf 139104396091565) (lf 9799024774)) (node (lf 1543675923) (lf 114363102445710) (lf 8658067577) (lf 1543675923)) (node (lf 1288081172219478030) (lf 14430126278) (lf 3473755) (lf 1288081172219478030)) (node (lf 11879686289) (lf 12987084341976047943712) (lf 128653061865496) (lf 11879686289))) (node (node (lf 900812294115631238) (lf 14027399367) (lf 132506990739632) (lf 900812294115631238)) (node (lf 99516339658901) (lf 114912858284177) (lf 3326221) (lf 99516339658901)) (node (lf 15100813465) (lf 53332287234073) (lf 3391851) (lf 15100813465)) (node (lf 3557187605) (lf 1612345298024710182) (lf 1785946) (lf 3557187605))) (node (node (lf 112710479093899) (lf 129207314784459) (lf 139104933028083) (lf 112710479093899)) (node (lf 101715094462601) (lf 63228026216531) (lf 3522863) (lf 101715094462601)) (node (lf 15637815465) (lf 14698586269) (lf 3449251) (lf 15637815465)) (node (lf 136901614182553) (lf 136904835915945) (lf 138552290541646) (lf 136901614182553))) (node (node (lf 79174434898054) (lf 1712333) (lf 136905641238713) (lf 79174434898054)) (node (lf 120407060603019) (lf 5973385299) (lf 3162443) (lf 120407060603019)) (node (lf 15906218155) (lf 1135030265628426396) (lf 1179664) (lf 15906218155)) (node (lf 16980091037) (lf 1062978719843958954) (lf 133056342933606) (lf 16980091037)))) (node (node (node (lf 10134560903) (lf 118211393167559) (lf 1974385) (lf 10134560903)) (node (lf 5570453523) (lf 44535523155985) (lf 8658034785) (lf 5570453523)) (node (lf 6509830173) (lf 53332287348821) (lf 3375457) (lf 6509830173)) (node (lf 16174686377) (lf 63229100089443) (lf 1277980) (lf 16174686377))) (node (node (lf 1812062219) (lf 14027399305) (lf 64329148424243) (lf 1812062219)) (node (lf 1237015) (lf 132506252353741) (lf 3391773) (lf 1237015)) (node (lf 160532187676712) (lf 1558297154224275482) (lf 3285391) (lf 160532187676712)) (node (lf 16443154611) (lf 1044962122311188646) (lf 1966192) (lf 16443154611))) (node (node (lf 918828892453707914) (lf 129207314768011) (lf 139104664576181) (lf 918828892453707914)) (node (lf 828746454143238280) (lf 12470512453668838203410) (lf 3391803) (lf 828746454143238280)) (node (lf 1400875) (lf 16980386005) (lf 3391869) (lf 1400875)) (node (lf 172627352436762) (lf 136904835670185) (lf 123159932829786) (lf 172627352436762))) (node (node (lf 82209907429036952849072140) (lf 1695823) (lf 136905574121656) (lf 82209907429036952849072140)) (node (lf 10478020867438799962132) (lf 16443416787) (lf 3440975) (lf 10478020867438799962132)) (node (lf 15906218125) (lf 6376087639) (lf 126453501706256) (lf 15906218125)) (node (lf 1515697) (lf 1941613) (lf 133056611369066) (lf 1515697)))) (node (node (node (lf 13355835527) (lf 127008023109831) (lf 13577312604388730732592) (lf 13355835527)) (node (lf 12013723795) (lf 62127843434513) (lf 3195139) (lf 12013723795)) (node (lf 88521223381137) (lf 66526963769431) (lf 3490145) (lf 88521223381137)) (node (lf 1466419) (lf 133606435250403) (lf 126454307012636) (lf 1466419))) (node (node (lf 13624270987) (lf 50033081294923) (lf 134156727894194) (lf 13624270987)) (node (lf 5838659591) (lf 123709085524113) (lf 3440927) (lf 5838659591)) (node (lf 12081004712) (lf 14698569883) (lf 3506545) (lf 12081004712)) (node (lf 16443154581) (lf 66528037642343) (lf 117661569302606) (lf 16443154581))) (node (node (lf 5301739535) (lf 5436448843) (lf 1135043461982863572) (lf 5301739535)) (node (lf 237595) (lf 133605361361107) (lf 3326269) (lf 237595)) (node (lf 11544125578) (lf 16980385949) (lf 3383707) (lf 11544125578)) (node (lf 8389107765) (lf 59930564976683) (lf 136354072559706) (lf 8389107765))) (node (node (lf 97316510998665) (lf 12322848423588720623686) (lf 1711438235534524476) (lf 97316510998665)) (node (lf 12684861589) (lf 1761367) (lf 3162451) (lf 12684861589)) (node (lf 166029477363726) (lf 778327) (lf 136349106503696) (lf 166029477363726)) (node (lf 178126521466952) (lf 68727060930605) (lf 138554572243056) (lf 178126521466952))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 132507057873069) (lf 1138823)) (node (lf 7674638256168252850316) (lf 114363102478534) (lf 16980549821) (lf 7674638256168252850316)) (node (lf 1288081172622163990) (lf 12617996333166656798742) (lf 3490135) (lf 1288081172622163990)) (node (lf 7583703057) (lf 12987084341976450662432) (lf 117657945423896) (lf 7583703057))) (node (node (lf 92919001391241) (lf 1646665) (lf 132507057660081) (lf 92919001391241)) (node (lf 1220629) (lf 114912858316945) (lf 3514795) (lf 1220629)) (node (lf 15100813469) (lf 66526963769429) (lf 3342691) (lf 15100813469)) (node (lf 16241811602) (lf 57731273252903) (lf 138548935098396) (lf 16241811602))) (node (node (lf 9887797121271134789642) (lf 12175328513094859710474) (lf 68727597867093) (lf 9887797121271134789642)) (node (lf 117657878806662) (lf 8855446076609906966672) (lf 3326245) (lf 117657878806662)) (node (lf 11879653543) (lf 16980386011) (lf 3252619) (lf 11879653543)) (node (lf 12416524441) (lf 132506789404873) (lf 131955220676686) (lf 12416524441))) (node (node (lf 647183) (lf 1679563) (lf 13872528070710125199448) (lf 647183)) (node (lf 221195) (lf 1089988771796639890) (lf 3293509) (lf 221195)) (node (lf 7315365933) (lf 1135030266031145116) (lf 3539327) (lf 7315365933)) (node (lf 16980091061) (lf 130307900137643) (lf 136354475212896) (lf 16980091061)))) (node (node (node (lf 1543626759) (lf 47834057990151) (lf 1080994218401956012) (lf 1543626759)) (node (lf 3422740499) (lf 113813011087502) (lf 8658067569) (lf 3422740499)) (node (lf 1318945) (lf 14430126230) (lf 3490139) (lf 1318945)) (node (lf 16174686381) (lf 15101206689) (lf 131951596797976) (lf 16174686381))) (node (node (lf 900812294652502150) (lf 15638012103) (lf 132506990543024) (lf 900812294652502150)) (node (lf 117108525703317) (lf 132506252353743) (lf 3457297) (lf 117108525703317)) (node (lf 15100813457) (lf 66526963769369) (lf 3457387) (lf 15100813457)) (node (lf 7852171315) (lf 128108608643271) (lf 1835104) (lf 7852171315))) (node (node (lf 95118293082253) (lf 129207314800843) (lf 136905641320661) (lf 95118293082253)) (node (lf 101715094446217) (lf 50033618214931) (lf 3178801) (lf 101715094446217)) (node (lf 12416524425) (lf 16980336845) (lf 3187075) (lf 12416524425)) (node (lf 4093992987) (lf 136905372803273) (lf 123159664394326) (lf 4093992987))) (node (node (lf 113259362508938) (lf 15906513101) (lf 16712106216) (lf 113259362508938)) (node (lf 85772310036618) (lf 7852466261) (lf 3342667) (lf 85772310036618)) (node (lf 11879686285) (lf 6510338139) (lf 113259361976336) (lf 11879686285)) (node (lf 1548473) (lf 129758144315562) (lf 136354877866086) (lf 1548473)))) (node (node (node (lf 13355786375) (lf 127007486189767) (lf 70926084153425) (lf 13355786375)) (node (lf 82814444134824463330082835) (lf 53331750412361) (lf 8657969249) (lf 82814444134824463330082835)) (node (lf 2214797329) (lf 66526426882133) (lf 3408225) (lf 2214797329)) (node (lf 132503030800529) (lf 194620672491619) (lf 113260167282716) (lf 132503030800529))) (node (node (lf 5033287691) (lf 15638012041) (lf 1666395641519816786) (lf 5033287691)) (node (lf 1677910035) (lf 123709085556881) (lf 3490077) (lf 1677910035)) (node (lf 1417385) (lf 1558297154224209946) (lf 3375473) (lf 1417385)) (node (lf 12416622741) (lf 127558852591782) (lf 1982578) (lf 12416622741))) (node (node (lf 1171471) (lf 981897982156300426) (lf 139104933028053) (lf 1171471)) (node (lf 828750302635278472) (lf 120410953392339) (lf 3506491) (lf 828750302635278472)) (node (lf 368683) (lf 15101239453) (lf 3416479) (lf 368683)) (node (lf 172626681348122) (lf 1080992019110232232) (lf 126458467762266) (lf 172626681348122))) (node (node (lf 79724190736521) (lf 44535523139655) (lf 16712007864) (lf 79724190736521)) (node (lf 10478020867438799962124) (lf 14295916693) (lf 3457359) (lf 10478020867438799962124)) (node (lf 8707709976289488486540) (lf 6376087631) (lf 128652524994576) (lf 8707709976289488486540)) (node (lf 1515681) (lf 68727060930667) (lf 136355146301546) (lf 1515681)))) (node (node (node (lf 11208417415) (lf 118211393151111) (lf 13577380161132188794928) (lf 11208417415)) (node (lf 14161207443) (lf 62128917192777) (lf 3293443) (lf 14161207443)) (node (lf 10805813401) (lf 53332287348761) (lf 3514795) (lf 10805813401)) (node (lf 7717953587) (lf 15705358563) (lf 128653330300956) (lf 7717953587))) (node (node (lf 11476885643) (lf 58829174317131) (lf 134156727763122) (lf 11476885643)) (node (lf 10256777027746147745798) (lf 132505178546321) (lf 3473695) (lf 10256777027746147745798)) (node (lf 1368103) (lf 14698504347) (lf 3539313) (lf 1368103)) (node (lf 9002857885867424759956) (lf 66528037642313) (lf 119860592590926) (lf 9002857885867424759956))) (node (node (lf 122891) (lf 7315497035) (lf 1135041812513849524) (lf 122891)) (node (lf 6107144219) (lf 133605361377491) (lf 3350935) (lf 6107144219)) (node (lf 4094009387) (lf 16980287645) (lf 3408255) (lf 4094009387)) (node (lf 8389107757) (lf 1630362445917470794) (lf 138553095848026) (lf 8389107757))) (node (node (lf 114910844559501) (lf 12322848423588720623630) (lf 1711438235534458940) (lf 114910844559501)) (node (lf 6936696433977169445004) (lf 48934106587159) (lf 3277139) (lf 6936696433977169445004)) (node (lf 166029477330958) (lf 778319) (lf 138548129792016) (lf 166029477330958)) (node (lf 1679561) (lf 13429734148749316948012) (lf 138554706460786) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 47834058006599) (lf 139104127639725) (lf 1204359)) (node (lf 7674638256168252850312) (lf 936862535504150670) (lf 139104597409980) (lf 7674638256168252850312)) (node (lf 1288081172622163982) (lf 12617996332616565440534) (lf 3359067) (lf 1288081172622163982)) (node (lf 62125695639569) (lf 12987084341976450596896) (lf 119856968712216) (lf 62125695639569))) (node (node (lf 110511187435657) (lf 7047028807) (lf 132506789224625) (lf 110511187435657)) (node (lf 15944596496403) (lf 123709085573321) (lf 3547567) (lf 15944596496403)) (node (lf 10805780625) (lf 53332287332377) (lf 3424615) (lf 10805780625)) (node (lf 1482805) (lf 1612345848116297798) (lf 1687630) (lf 1482805))) (node (node (lf 86321394720907) (lf 120410416455883) (lf 68727597867061) (lf 86321394720907)) (node (lf 84122774184073) (lf 8855446076609906933904) (lf 3359023) (lf 84122774184073)) (node (lf 12416524455) (lf 15101288605) (lf 3375481) (lf 12416524455)) (node (lf 16711622825) (lf 132506789404841) (lf 133054732320846) (lf 16711622825))) (node (node (lf 113809185431691) (lf 15906480331) (lf 13872528070710125068344) (lf 113809185431691)) (node (lf 745499) (lf 1089990970819895442) (lf 3342661) (lf 745499)) (node (lf 11879686315) (lf 1135030266031079580) (lf 83572547584016) (lf 11879686315)) (node (lf 12684992669) (lf 129758144512202) (lf 138553498501216) (lf 12684992669)))) (node (node (node (lf 4764852231) (lf 56630151012359) (lf 1135037413930401964) (lf 4764852231)) (node (lf 5570224147) (lf 1712209) (lf 8658067553) (lf 5570224147)) (node (lf 2214830105) (lf 118211594469526) (lf 3539291) (lf 2214830105)) (node (lf 132503030833297) (lf 15101198496) (lf 133051108442136) (lf 132503030833297))) (node (node (lf 1138699) (lf 13490512009) (lf 132506722107568) (lf 1138699)) (node (lf 954862087250813074) (lf 123709085573265) (lf 3424531) (lf 954862087250813074)) (node (lf 434217) (lf 1794139) (lf 3244397) (lf 434217)) (node (lf 7852236853) (lf 127558852821190) (lf 1884262) (lf 7852236853))) (node (node (lf 112710479126669) (lf 120410416439435) (lf 136905641320629) (lf 112710479126669)) (node (lf 720660063086346376) (lf 63228026183699) (lf 3309875) (lf 720660063086346376)) (node (lf 15637881001) (lf 14698520733) (lf 3219847) (lf 15637881001)) (node (lf 172627352502314) (lf 136905372803241) (lf 133055269191766) (lf 172627352502314))) (node (node (lf 113259362508934) (lf 1941709) (lf 136905574121656) (lf 113259362508934)) (node (lf 119857170497674) (lf 7852433429) (lf 3359055) (lf 119857170497674)) (node (lf 15906250925) (lf 6510338127) (lf 119856431841296) (lf 15906250925)) (node (lf 1548465) (lf 1062978719843958954) (lf 138553901154406) (lf 1548465)))) (node (node (node (lf 10134610055) (lf 113812943986823) (lf 13577380161132188991568) (lf 10134610055)) (node (lf 10134659219) (lf 62128917192783) (lf 3162371) (lf 10134659219)) (node (lf 6509830169) (lf 48934106603545) (lf 3440993) (lf 6509830169)) (node (lf 16174686353) (lf 194621209362531) (lf 119857237147676) (lf 16174686353))) (node (node (lf 10403045515) (lf 1044949476249747592) (lf 134706483716307) (lf 10403045515)) (node (lf 5838675991) (lf 132505178579089) (lf 3359007) (lf 5838675991)) (node (lf 1482921) (lf 12765570287405265141786) (lf 3457393) (lf 1482921)) (node (lf 16443187381) (lf 127008761233574) (lf 2031736) (lf 16443187381))) (node (node (lf 139279) (lf 1053962173263995018) (lf 139104933028021) (lf 139279)) (node (lf 828750302635262088) (lf 133605092925651) (lf 3522875) (lf 828750302635262088)) (node (lf 352267) (lf 16980385997) (lf 3539325) (lf 352267)) (node (lf 1548349) (lf 1117020816129196200) (lf 128657491050586) (lf 1548349))) (node (node (lf 97316511015049) (lf 44535523139599) (lf 2072701) (lf 97316511015049)) (node (lf 103914386186381) (lf 2007253) (lf 3490127) (lf 103914386186381)) (node (lf 3288686631) (lf 778331) (lf 131951059927056) (lf 3288686631)) (node (lf 1450145) (lf 62129722712141) (lf 138554169589866) (lf 1450145)))) (node (node (node (lf 13355901063) (lf 963883583378350214) (lf 13577380161131920359472) (lf 13355901063)) (node (lf 12013756563) (lf 62128917192721) (lf 3326211) (lf 12013756563)) (node (lf 123705863938201) (lf 66526426882121) (lf 3539297) (lf 123705863938201)) (node (lf 7717937171) (lf 16242229475) (lf 131951865233436) (lf 7717937171))) (node (node (lf 13624369291) (lf 58829979639883) (lf 133605831098546) (lf 13624369291)) (node (lf 118207768879251) (lf 132506252353681) (lf 3490079) (lf 118207768879251)) (node (lf 6912548903) (lf 120410617757850) (lf 3391859) (lf 6912548903)) (node (lf 1515577) (lf 66528037642281) (lf 123159127523406) (lf 1515577))) (node (node (lf 5301723147) (lf 5167996941) (lf 1135043461982617780) (lf 5301723147)) (node (lf 6107144219) (lf 133605092909203) (lf 3178821) (lf 6107144219)) (node (lf 3020251149) (lf 16980222109) (lf 3441023) (lf 3020251149)) (node (lf 8389107741) (lf 1630362445917470762) (lf 126458870415456) (lf 8389107741))) (node (node (lf 114910844559497) (lf 12322848423588720590862) (lf 1711436585663037500) (lf 114910844559497)) (node (lf 2214813719) (lf 48934106488855) (lf 3342675) (lf 2214813719)) (node (lf 166029074677774) (lf 1843297) (lf 85772107743256) (lf 166029074677774)) (node (lf 1745097) (lf 13429788191944845393964) (lf 138555109113976) (lf 1745097))))) (node (node (node (node (lf 1204363) (lf 56630151028807) (lf 139104396091597) (lf 1204363)) (node (lf 7674638256168252833928) (lf 114363102478478) (lf 25636634718) (lf 7674638256168252833928)) (node (lf 1288081172622131214) (lf 118211661586583) (lf 3391835) (lf 1288081172622131214)) (node (lf 11216124826914660876304) (lf 106390194929471083827036192) (lf 123155503644696) (lf 11216124826914660876304))) (node (node (lf 110512261243017) (lf 5973352521) (lf 132506990739664) (lf 110512261243017)) (node (lf 86321931657363) (lf 132505178595529) (lf 3383707) (lf 86321931657363)) (node (lf 123705863905425) (lf 66526963769417) (lf 3309929) (lf 123705863905425)) (node (lf 4094074931) (lf 1612345848116297766) (lf 1753174) (lf 4094074931))) (node (node (lf 95118293049483) (lf 129206509478091) (lf 13724918087124272185396) (lf 95118293049483)) (node (lf 101715094462613) (lf 1728595) (lf 3457327) (lf 101715094462613)) (node (lf 15637749927) (lf 16980336853) (lf 3424633) (lf 15637749927)) (node (lf 16711622809) (lf 136904835915977) (lf 136353267253326) (lf 16711622809))) (node (node (lf 113809185431687) (lf 13758980237) (lf 13872528070709319761976) (lf 113809185431687)) (node (lf 120407060603027) (lf 1744981) (lf 3342663) (lf 120407060603027)) (node (lf 11611234445) (lf 1135026967093543068) (lf 85771570872336) (lf 11611234445)) (node (lf 16980091053) (lf 129758144512170) (lf 131956831289446) (lf 16980091053)))) (node (node (node (lf 4764917767) (lf 12027736546106405347334) (lf 1135039063399170220) (lf 4764917767)) (node (lf 5570256915) (lf 53331750412365) (lf 8658034801) (lf 5570256915)) (node (lf 2214830097) (lf 14430027926) (lf 3318163) (lf 2214830097)) (node (lf 11879653521) (lf 1859683) (lf 136349643374616) (lf 11879653521))) (node (node (lf 1006739467) (lf 15638077641) (lf 1990771) (lf 1006739467)) (node (lf 954862087519248530) (lf 132505178595473) (lf 3211543) (lf 954862087519248530)) (node (lf 434221) (lf 1558297154224275530) (lf 3309933) (lf 434221)) (node (lf 12416622771) (lf 127558852821158) (lf 1917034) (lf 12416622771))) (node (node (lf 112711552966797) (lf 129206509461643) (lf 139104664576213) (lf 112711552966797)) (node (lf 828750302635278484) (lf 12470512451469814947858) (lf 3359035) (lf 828750302635278484)) (node (lf 15637749897) (lf 16980336797) (lf 3375485) (lf 15637749897)) (node (lf 172627352502298) (lf 132506789159081) (lf 136353804124246) (lf 172627352502298))) (node (node (lf 1187857) (lf 1679501) (lf 16712106168) (lf 1187857)) (node (lf 1286173) (lf 1745107) (lf 3408207) (lf 1286173)) (node (lf 15906349229) (lf 794719) (lf 123154966773776) (lf 15906349229)) (node (lf 1548449) (lf 129207784521898) (lf 131957099724906) (lf 1548449)))) (node (node (node (lf 11208351879) (lf 127008023060679) (lf 13577380161132188991536) (lf 11208351879)) (node (lf 10403111059) (lf 53331750412305) (lf 3187075) (lf 10403111059)) (node (lf 6509830161) (lf 53332287348809) (lf 3473761) (lf 6509830161)) (node (lf 1080961228892078224) (lf 194621209395299) (lf 123155772080156) (lf 1080961228892078224))) (node (node (lf 11476787339) (lf 1663051) (lf 134156727894226) (lf 11476787339)) (node (lf 5838659603) (lf 132506252353737) (lf 3408159) (lf 5838659603)) (node (lf 1482925) (lf 14698569931) (lf 3482023) (lf 1482925)) (node (lf 16443220149) (lf 1908841) (lf 2064508) (lf 16443220149))) (node (node (lf 5301739535) (lf 1679437) (lf 136905641074869) (lf 5301739535)) (node (lf 1269787) (lf 118211795902611) (lf 3309885) (lf 1269787)) (node (lf 876587) (lf 15101173917) (lf 3359103) (lf 876587)) (node (lf 4094074909) (lf 1925227) (lf 131956025983066) (lf 4094074909))) (node (node (lf 114910844559503) (lf 44535523106831) (lf 1711438235534524524) (lf 114910844559503)) (node (lf 103914386137229) (lf 1745045) (lf 3539279) (lf 103914386137229)) (node (lf 166029477363750) (lf 6376054863) (lf 133050571571216) (lf 166029477363750)) (node (lf 103366442483872) (lf 68727060930637) (lf 136355548954736) (lf 103366442483872)))) (node (node (node (lf 13356032135) (lf 1035941177416278150) (lf 132507057856721) (lf 13356032135)) (node (lf 14161240211) (lf 123709085573325) (lf 3350935) (lf 14161240211)) (node (lf 10805813393) (lf 48934106505241) (lf 3162467) (lf 10805813393)) (node (lf 1378164161628233746) (lf 1892455) (lf 133051376877596) (lf 1378164161628233746))) (node (node (lf 13624500363) (lf 50033081278475) (lf 2007157) (lf 13624500363)) (node (lf 118207768879239) (lf 8265082710607389065360) (lf 3522847) (lf 118207768879239)) (node (lf 6912532487) (lf 15101288661) (lf 3424627) (lf 6912532487)) (node (lf 12416622745) (lf 13282196226605859799080) (lf 126457662455886) (lf 12416622745))) (node (node (lf 122887) (lf 5436448781) (lf 2039929) (lf 122887)) (node (lf 221203) (lf 133605361344659) (lf 3227973) (lf 221203)) (node (lf 7315234859) (lf 1135030266031145164) (lf 3473791) (lf 7315234859)) (node (lf 11658900734476825231388) (lf 1630362445917274154) (lf 128657893703776) (lf 11658900734476825231388))) (node (node (lf 6493974569610265067656) (lf 12322848423038629232654) (lf 16980549869) (lf 6493974569610265067656)) (node (lf 1812127759) (lf 12617996333166656897094) (lf 3359063) (lf 1812127759)) (node (lf 1450033) (lf 12987084341976450662480) (lf 1245208) (lf 1450033)) (node (lf 1745101) (lf 139104396091627) (lf 1745101) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e22ffc2db0611 0xa1a300c29506da 0x5e2301c28b0452 0x156425a460580aa) (w 0x181e1518286896b 0xeb2304c5490a8d 0x1564262460b8732 0x151c2a48514898b)) (q (w 0x183625a85108a8f 0x129e2538557090d 0x14442abc5590aad 0x18461c3860f890e) (w 0x1512267c559099d 0x184e24385578aae 0x14ca30ac0150511 0xaa410046178ab2))) (q (q (w 0x129425f46198546 0x137c2a1852c8c37 0x14ca1fec1f907fa 0x158424344c5898a) (w 0x121c252856289bf 0x14dc25d44bf897e 0x394082452d898e 0x15860ab81788a87)) (q (w 0xc3a30ec1b508b9 0xa84100461f8452 0x412310c229043e 0x6bc0d0452d8a5a) (w 0x18961ff84268c47 0x11aa313c2ab0719 0x70c06a46298796 0x18b628d85188c57)))) (q (q (q (w 0xe32279c53709e5 0x146c27a462f856e 0x1836306838489eb 0x134a282c5590a09) (w 0x154c26846318946 0x142a319c4b709a3 0x14142a746318c62 0x7e424f84e48c6b)) (q (w 0xa9410046378986 0x18ee1aa83510c73 0xd0431c463d871a 0x15762ae84868c73) (w 0x18fe1aa83510401 0x802263c4a1098d 0x1524280429f853e 0xc0c320c4b90a03))) (q (q (w 0x13fe2ac84fe8c87 0x802264c4a50991 0xc642da45598696 0x1442322c5ab0b4e) (w 0x154c2a8464789fe 0x192e0e380d48c93 0xe1225ec4a30979 0x16da251c4a30a32)) (q (w 0x402326c5a50c7a 0x13740fc41018c86 0x4c424f84c28c87 0x130e224846e893f) (w 0x18fa327c4490871 0x154c2834651856e 0x195610882888ca7 0x195e2db86510b61))))) (q (q (q (q (w 0x12ea32cc44908d5 0x197613e865b89e6 0x197e24684890bc5 0x198624784930bc5) (w 0x198e2d584910b69 0xa24141803900d1 0x199e2a484f08ccb 0xc2a310c6210859)) (q (w 0x51c21642d785ae 0x12fc08346698286 0x178424885f68cd7 0x128429a46618cc2) (w 0x7740ab81d08943 0x14fe2a4853e8cdb 0x1252337c28d0511 0x426086718a96))) (q (q (w 0x154c29e44c18262 0x19ce0ab817c8a7b 0x125624b84950001 0xe2224bc2290441) (w 0x125c14343898656 0xa9c10044978516 0x129625284d48ceb 0xfba26ac4cf0a9d)) (q (w 0x119a33bc0370072 0x185c27646798772 0x185e1b785aa89db 0x14aa33dc3470ab1) (w 0x55c1ef467d8a6e 0x14a62a985288cff 0x5e2340c4a50399 0x152c27c44c5898a)))) (q (q (q (w 0x13a2341c4dd09f3 0xcfc31c44e98a96 0x1a16125833c8c73 0xc3a343c3f308f5) (w 0xbbc10046898422 0x1a26344830b0d17 0x106a346c2db0679 0x1524292468f87e6)) (q (w 0x1a4e10c828a8d23 0xa0a34ac3410401 0x5241ea46978422 0x116a34cc4270856) (w 0x6d62358473036a 0x11aa34ac33f0d29 0xf4a34dc3b7087e 0xf4e235846f029a))) (q (q (w 0xa0a14fc2a5053d 0x19c426e469d8556 0x117226ec1f90002 0x3ea241c483036e) (w 0x802338c04703ca 0x8bc100469f856e 0x1a8e134838c8d43 0xd92098c6370261)) (q (w 0xe1a1b1c36303fe 0x146c29c4365853a 0x18de16d830a8a73 0x11ba352c2f5086d) (w 0x15a20a6c46b029a 0x2d408146a780aa 0x154c25b46a986f2 0x121c2ab84648d57)))))) (q (q (q (q (q (w 0x183c1c145578882 0x1abe329855a8d5b 0x1372358c487065e 0xeca359c239047e) (w 0x10da35ac22f0452 0x18cc0e846b78732 0x103235cc0d90d52 0x64421446bb84da)) (q (w 0xf6e1f983da8d7b 0x4e009822d0055 0x40a015c3c10859 0x1a9c08346bf81ca) (w 0x141e35585068d83 0x1aae07283330d7e 0xcca34fc2b10d3d 0x1aea361c23d01b6))) (q (q (w 0x1aee216842702da 0x14ae29585370a11 0x15f2362c0d90205 0xa1a363c565021e) (w 0x13aa364c03d006a 0x4121849d09b6 0x146629c85188d97 0x105229cc1990875)) (q (w 0xa4c1c346cd852a 0x1b3e25f86be870f 0x156a368c55b090d 0x121c2a8c5510aa6) (w 0x7e2369c4770ab7 0x26406044e589ca 0x1b5e094863c8dab 0x14dc2afc55f090d)))) (q (q (q (w 0x1b6e094838c8db3 0x1b761d283b708d5 0x11ea281c51b0a05 0x158a2a8c4870aa2) (w 0x121c0e986df894a 0x15460ee85508dc3 0x1b8e184801d0615 0x1b9614380190505)) (q (w 0x3aa373c60f06fd 0x73a075c0050006 0xaac37246e983ba 0x1b8c10f83088dcb) (w 0x1bb613682008dd7 0x105429ac6d90a69 0x1bbe1dc83a48db3 0xf241d7814508e5))) (q (q (w 0xebc00f821c8de3 0x11aa379c3ad043b 0x3940e946f58782 0x54411b83ea8def) (w 0x1bee07283328df3 0x1172271c4e303f1 0x1bf621b843d0362 0xe320b0c16107f9)) (q (w 0x1bfe21583fd83ea 0x142a341c68303f1 0x1b7c243450b8a36 0xfc12946df839e) (w 0x1492380c3e707ca 0x1abc19845258cce 0x8641844667890e 0x1c0e1e084268d5f))))) (q (q (q (q (w 0x412382c0570209 0x120a32ec0570cba 0x2f416b448385ea 0x192e094864a85af) (w 0xcca35fc3750d7d 0x124c1b2470786d6 0x1c261b586ac86cb 0x232ec37b0cb9)) (q (w 0x1274000449b8936 0x624c8000893b 0x7e2049c4ad0125 0x158c24341f989c2) (w 0x12662a984b0890f 0x12aa049c5490125 0x146c25944ab8a6e 0x12c62a5851e895b))) (q (q (w 0x7e2000c54d0001 0x143c24d41f98a62 0x12ce28784e28937 0x1362254c4db0951) (w 0x136c24e44d989b6 0x136e1ba86aa893b 0x1c22270c10d0d71 0xc4c25944e3891a)) (q (w 0x194c3684313863a 0x143e311846e863b 0x1a2a28dc1f50855 0xf54216451f84c6) (w 0xf56206816d0266 0x10e2298c0dd0dd1 0x10aa29bc2e10142 0x101c34c454984da)))) (q (q (q (w 0x153629a841a8a97 0x1a922a9c5070209 0x196c082456385de 0xa0c01c82548d17) (w 0x5b420640398512 0x1272352c427085a 0x41c355c0b9016e 0x11ec31a83328d73)) (q (w 0x1bd2374c1dd01ba 0x12fc08147098896 0x13f624e84fc8e17 0x9ea386c2c70875) (w 0x1a2e02b82990d16 0x1a2a354c0db0d51 0xf0435d468b8226 0x15361f9854c8e1f))) (q (q (w 0x1c461e081f50859 0xcc2389c10f0cb9 0xfc438047158c6a 0x1c5638a84788e2f) (w 0x11e429884310661 0x14c60b4840e8863 0x5c004471987de 0x82c10286b28e37)) (q (w 0xe3c21f8432840b 0xfec259852e8417 0x82402b810087f7 0xfe41fb81308203) (w 0x14be0f9847287f3 0x139c107471d8782 0x7cc237420f893a 0xc2a38fc2f109cf))))))) (q (q (q (q (q (q (w 0x3742184721858e 0x1c8e06d83308863 0x1ac2167c683059d 0x6542154683847a) (w 0xd6c1ae82008d63 0x1c9e163832e8e4b 0xc3c184809b05c9 0xeb2395c2170e53)) (q (w 0x7f4395472d8786 0x1cbe00d81408e57 0x1cc61158229084d 0x1cce215822f0851) (w 0x1bf239ac1950859 0xe641f247378732 0x113c16a84368e73 0xcc005849c8e77))) (q (q (w 0xb4213cc27d04f2 0x1cf617f8303011a 0xf921c9c5210725 0x4e2124c4010492) (w 0x85c184452183c2 0x1d06074868c8e7f 0xeba3a1c1b10341 0x1c023a2c3b50456)) (q (w 0x1d1e1cc873904c6 0x40a3a4c7310611 0xffc3a4474b8c1a 0x1c0421a84848e93) (w 0x1d3e2ad84788e9b 0x1ca2393c2370e4d 0x1d4e0fe87518452 0x1cba3aac0b10e41)))) (q (q (q (w 0x85c1d9830f0cd2 0x1d4c1c643b38786 0x35404a80ae8cd3 0x1d54198409581a6) (w 0xd341a482008ea7 0xfbc13685308eaf 0x128c26f453187ca 0xeb400f81408947)) (q (w 0x1bc6378801f875e 0x1d660da83cb0401 0x6d23adc03b02b1 0x1d761e086f505ea) (w 0x1d7e0fe83cb0369 0x109a3b0c0f901a9 0x71c23947638802 0x6c0a281408ecb))) (q (q (w 0x10ca00dc30f0762 0x40a1d8c55d0a7e 0x1a6c20a44338ea6 0x192428b84a108ee) (w 0x6dc22d453f8a26 0x1a6e0e28472836f 0x1d8a3a9c69f0c49 0xe6437847638d3e)) (q (w 0x1d9e28c83848de3 0x6be0d7809d0341 0xd7a3b4c2690401 0x1baa3b5c1fb03fa) (w 0x12c03f476d858e 0x1dc620484848edf 0xe3229bc537086d 0x77421847738256))))) (q (q (q (q (w 0x1dd612382008863 0x11ba0b4c16902b1 0x1854187477788ae 0x114c1e9421b8436) (w 0x13a4121461583fa 0x71c23742438c86 0x1016202848489d3 0x19ea3bcc2f50401)) (q (w 0x106a3bdc3090422 0xa1a3bec3850a32 0x93c1f7877f806e 0x1e0e00b81408f03) (w 0xd823c2c44108f1 0x1504223478783fa 0x142c19944478966 0xbac223454189be))) (q (q (w 0x112c21b41ad835a 0x11ec0d6847685d7 0x14cc2308414835b 0xfcc2ad84a708ee) (w 0x11861238606882b 0x1bc2150c2a10ce9 0x9941ea46078782 0x1af21eac699050e)) (q (w 0x141c0844675878a 0x1e261ff87328de3 0xeb418781470e5d 0x7260e484728e5f) (w 0x9ac100478b8792 0xc0616483008f1b 0xc22318c63103a1 0x1e3e1088283066e)))) (q (q (q (w 0xc223c8c42f0ebd 0x11aa3c9c2db0422 0x184c233479588fe 0x9a43bc848488cf) (w 0x1e5e17a846a8c27 0x1a7a3ccc4a503a1 0xfac2d7479b867e 0x1e7e21d85b28f3b)) (q (w 0x11ea3d0c39907dd 0xef41fc47a383ba 0x11043cf43bb8776 0x38c24e43bd887e) (w 0xd4c10043f981be 0x1cd42b447a586ae 0x1e9e0ca85688e6b 0x22290c1e50a41))) (q (q (w 0x1c623d4c06700ca 0x2238cc7390732 0x4e2364c0970d92 0x4123d5c1bf0386) (w 0x8023d6c0db06ea 0x1ec61a587af8426 0x1a1a3d9c069050d 0x13560ee866d09aa)) (q (w 0x131634781570989 0x1a3e19e82ef0ed1 0x1d0e21e8743086d 0x10f23b4c2db0879) (w 0x6c616d84370362 0xb6c0d881a10879 0xed40a381408363 0x5a41f24147875a)))))) (q (q (q (q (q (w 0x8a4347416987de 0x8021dac28b050e 0x4f426047b5842e 0x9b41b044c1827e) (w 0x13240bb47b7890a 0x86610c830e82ef 0xa22171c2ef05c5 0x1a9615386a50456)) (q (w 0xa7a1d7c3c1075d 0x1eee1c687b986a6 0x8823dec2130c7d 0xf2c21342218456) (w 0x10dc050850e8f7f 0x9941f740a18872 0xa6432e426587ce 0x18c02a856a8a1f))) (q (q (w 0x1f0e031866a8f83 0x16723e2c0d90b25 0xa5413d47c781b2 0x1b3624986cc8f93) (w 0xb92340c681090d 0x10323e5c33905de 0x1036214842d04d6 0x170a3e6c2ef05c1)) (q (w 0x16123e7c297053a 0x10b23e8c5d90656 0x148c1ca47d38d3e 0x71409c4395893e) (w 0x1a8c1b3449f8382 0x1f5622484848a47 0x102a3ebc3910b59 0x10fc386440b84da)))) (q (q (q (w 0x7ec0fe83668e1b 0x102e20584848fb3 0xace15982b90401 0xb0e16181fb0589) (w 0x1a6a162c2950709 0x704237469b879a 0x1b4429483dc8fb7 0x8f419947dd82ae)) (q (w 0xaee15d82008fbf 0x87a3f0c5250749 0x1f8e1728729000a 0x1b6624583f30db1) (w 0x5623f2c15707b9 0x50c00f47e7807e 0x50e0028146803f 0xa1a3f4c3c70401))) (q (q (w 0x12442fe47eb8496 0x15023f6c65f0bca 0xc842c3454181ba 0xc6c2f143218632) (w 0x160a190c3210b1e 0xb02195c5cb0656 0x173a2c1c1fd03fe 0x16e2190c3210656)) (q (w 0x1baa195c5810636 0xe322c7c3090456 0xeec20d45cb8462 0xaf43e043bb883a) (w 0x7ec35245cf8556 0xc2411584728bc7 0xe8e1d1817a8d4b 0x1b9a3f7c6450705))))) (q (q (q (q (w 0x1b9e14a836d0926 0x1b2203cc07901a9 0x33c06a801100fa 0x1fc60fb807901f6) (w 0x6443f9c18b0271 0x169413382868feb 0x14c03186a70102 0x63c009828884cf)) (q (w 0x18c35382670b4a 0x1692133c1f500a6 0x16423fbc5b1052a 0xa8c2d247f981b2) (w 0x1e72151c0630d4e 0x13240bc815102ae 0x16ac249841d0a76 0xa34351826104d6))) (q (q (w 0x10942d887790546 0x11bc0fa817f045e 0x9860f88473076e 0x16bc1f3878102b1) (w 0x105c14a83f30b4a 0xe742538533083a 0x115422685b7081e 0x9ae2d884930272)) (q (w 0x45c14e87670839 0x9ac151c1890ad2 0x124c17a8201078e 0xedc237817f0b62) (w 0x185c0f884730292 0x7d4130838d0b56 0xf2c22b820084d7 0x11cc237826b0fea)))) (q (q (q (w 0x37c260426b83e2 0x4140aa8153081f 0x131c25e817902f6 0x16dc246855f09be) (w 0x69422a85ad022e 0x1fd41e086a70ad2 0x1642212c17f032a 0x3642d484578eae)) (q (w 0x164229dc1050a86 0x33c3f880b10d8a 0x14ec03182670b4a 0x6e413581fb03da) (w 0x10940a48137032e 0x9841c686170b56 0x7c4237847303ea 0x1d9e24984be84cf))) (q (q (w 0x35c3bcc0630211 0x1fc407d80b10b4a 0x16442bf804d019e 0x1d9c1338111022a) (w 0x7b409b81b9032e 0x10942d8814904d6 0x9841c686170b56 0x7c4237847303ea)) (q (w 0x1341518138809b 0x16ac21285b10926 0x524130838d0c2e 0x5fc2378473076e) (w 0x128a026c1f103ea 0x6e62478569053a 0x9860c4818f0271 0x9843fa81b90b61)))))))) (q (q (q (q (q (q (q (w 0x16a41a285908373 0x12fc082854301b2 0x16c424781b90b56 0x1a9c02685b50fea) (w 0x2c406941b984c2 0x3941c681090462 0xd5c1a985a90402 0x164426f84bd068a)) (q (w 0x44c08785ab0afe 0x7c40fa81b9022e 0x16d43fa85b1091e 0x9842b486a7009a) (w 0x99e31c838c8373 0xdec1ba85a50b52 0x44014426b8c2e 0x4606a80cf00fa))) (q (q (w 0x9a43ec836705ee 0x1a7c159819680fb 0x10cc35485a68547 0x134c08684bd0a16) (w 0x1f406c81cf0afe 0x16440cc81dd0b52 0xd4c0dd85b7067e 0xa8c17a82f706a2)) (q (w 0x4d40f681f107fa 0x7d413581b9026e 0x6541dd85b080fb 0x186c250853b0d4e) (w 0x4541c4851d0a2e 0x442bf42a382fe 0x7f417382f70546 0x2a406a4011851a)))) (q (q (q (w 0x2d430f85a68547 0x18c2d243bb8162 0x1b0408382a907fb 0xe2428e861b0776) (w 0x8c4151857f022a 0x16dc008820106d2 0x69409a85b503e2 0x16ac0fa826b0372)) (q (w 0xa34026807d0cc6 0xd3c2c8401184d2 0x39406c85a9034b 0xeec069857e86d3) (w 0x16421c4c2310162 0x454088857f0546 0x9ac11883890e96 0x4443be4389851a))) (q (q (w 0xfc421185910b62 0xda41c486130e4a 0x7c40bf828d0022 0x7d413581b903da) (w 0x13403e86630b56 0x8dc14385a48023 0x414199805300c6 0x1474288861b0a0a)) (q (w 0x169428f828686d3 0x2c402980630616 0x16c21c4c103020a 0xe1416282970f4e) (w 0x191425f83888777 0x7d413583690706 0x13403e86630b56 0x10fc0dd43698022))))) (q (q (q (q (w 0x73c23c80a30332 0x1264268864901e2 0xe243f740a383ba 0x16dc05184b70a26) (w 0x16a43ab867b0b22 0x6e40f681f106d2 0x198c2d581f504d6 0x28e008804d00fa)) (q (w 0xc3c332809b0f51 0x84410d82890612 0xe0c1dd86450b4a 0x198c2d581f504d6) (w 0x86e008804d00fa 0x169c06980b50afd 0x16941448211045a 0x414058805300c6))) (q (q (w 0x86c28e861b0206 0x7d413581f10146 0x183c10d40118022 0x3642d485910eae) (w 0x7d4135801101ca 0x46026807d0cc6 0x2c4051c4bf0211 0x3ec03180d7019e)) (q (w 0x2a43f880790b4a 0x4442b4857f0b22 0x198c0088117022a 0x7b40f8807d0b56) (w 0x7d413581b9009a 0x13617a846e8023 0x1bea03cc09f0f95 0x12243c2407d86ea)))) (q (q (q (w 0x7b624586868373 0x1b0a0f8c3710601 0xdd4391421b86e6 0xc061bd870484d7) (w 0xb121b4c3750a85 0x122c26a42c58926 0xeee24485568713 0x402211c3790d71)) (q (w 0x122c29f410186ee 0x1ac001806c884b 0x1b61b687c880d7 0x1a0a162c36d0589) (w 0xdec345443386e6 0x131624584c489ab 0x87630583990439 0xed2289c391074d))) (q (q (w 0xa5c2bd45178496 0x8f4374451d8b92 0x1496292827c8a77 0xf9e1f387e707c9) (w 0x14fe2b782990b79 0x93e001824f092d 0x116a295c52b07c1 0x11042da454385e2)) (q (w 0x183e16d86e28aaf 0x11ca332c45308dd 0x8541424683845e 0x12242ad81b88d0f) (w 0xcc438684788373 0x137c253850b0a9e 0x7141e484728ab7 0xec01f868c8793)))))) (q (q (q (q (q (w 0x11b424084288d17 0x1aa61e684728903 0x1ae620386130855 0x802360c4530402) (w 0x1b0424284070cca 0x11b2203c4730796 0x1652210c4850842 0x4141b4846d81b2)) (q (w 0x108621084068ccb 0x1aa421084550271 0x4e2203c4070316 0x101c210c1e303ce) (w 0x55c06c859a88ab 0x12dc26881cd039e 0x8f42e841cd8cca 0x39423646a98b7a))) (q (q (w 0x6441e6848088db 0x18fa203c40708aa 0x8f426d44558796 0x70420481388903) (w 0x101a0e2c407038a 0x11a43b844db893e 0x79c0c584070852 0x16ba0e2c1c509b6)) (q (w 0x2d42d3440782ae 0x4542b744698afe 0x5dc24344db8226 0x1b06157842c82ef) (w 0x157a361c2290bfd 0x15842d746e98916 0x1c161f987e48df7 0xcca386c20904f9)))) (q (q (q (w 0x15408246318c62 0x48c1c6476781ca 0xe1e19383868ee3 0xe5622084450729) (w 0xa1a1eec67d07b9 0x12523bec065049a 0x92c372449581c6 0xfcc1ee86e88dcb)) (q (w 0x1e163cc84868f03 0xaca3ccc2ad0719 0xcca3cec38d06a6 0x1c521ecc47b07b2) (w 0x42223dc2c7087e 0x1f6a38ac1d10c66 0x89c26e47a7889a 0xbc17680890016))) (q (q (w 0xe0c1c2847904be 0x3cc07881050206 0x12b425e862d0a9e 0x3640e784d3099e) (w 0xbe246836f03ba 0xefa044c61b0601 0x8961d383a9044a 0x97e0ca83b70d81)) (q (w 0x1e62176c0df0929 0xaf43b943a78256 0xefe193837e8753 0x126a24ac1570d01) (w 0x10aa267c05f00b6 0x4a4234468187fe 0x1dce317863e8d83 0x78c0d047c98252))))) (q (q (q (q (w 0x19dc01d83b48f97 0x8f403e43ef87de 0xaee15a82ba8cef 0xda23edc04b0105) (w 0xf3c10047e780c6 0x19fe11e867e8fdf 0x1fc62d683c10b61 0x15d2119c2330051)) (q (w 0x1f3e3e7856b052a 0x17823fdc2c904d5 0x64c21647fd8916 0x41a0c9c2af079a) (w 0xbec19847ff80c6 0x14d420e48018a16 0x137c400870a8a6b 0x87c18648018d5a))) (q (q (w 0x20060728800861b 0x164a401c1990dbd 0x11ca402c5bb01ba 0x6343ed48078782) (w 0x194c12c8332831b 0x3b212cc6d10946 0x632076c003000a 0xbd41af47db855e)) (q (w 0x2ee25780ba9013 0x16c2257c0a9019d 0xa4c1df480b858a 0x17041f985c2877f) (w 0x10a40b7840c901b 0x10a60ab86f682df 0x14ae0ab852b00f9 0xb240f880fd0661)))) (q (q (q (w 0x11de31a847681fb 0x17d42f781c50be5 0x1bde3b385728c6b 0x165403181110cc9) (w 0x45c2b347678b76 0x78c205480f8222 0x364336440b826e 0x124c24685f89023)) (q (w 0x20560ab85ee9027 0x65a40bc1a10875 0x15aa40cc135026e 0xc0240dc5c30306) (w 0x444362481d81b2 0x20860878596903f 0x1f1c0c180d90acd 0x209612880089047))) (q (q (w 0x15f237bc6f70ba9 0x15922bec1150222 0x2b22b2c117022a 0x7da056c0fb05ee) (w 0x5a217bc11f0312 0x1f1438541698496 0xffc1f347c58f86 0x20a614a8610904f)) (q (w 0x13c0b8825307d9 0x79417b416782ce 0xbde134835e82e3 0x40c02a80e50ad9) (w 0xe242c94103820e 0xfb60ab85f48713 0x119a202c1e70809 0xf1420644678772))))))) (q (q (q (q (q (q (w 0x7da099c1330322 0xfaa206c11b0a42 0x5fc0fb482b87e2 0x14d61dc8534905b) (w 0x20be36286bf0b29 0x5e2418c3f30da5 0x7b42eb41798a5a 0xdde1bb870c8a5b)) (q (w 0x207a386c36b0e45 0xdb41c3481f86de 0xefe24883be870f 0x1d2a419c1190f39) (w 0x444017436f86de 0x1d2e246874e805f 0x1ab23a7c37b0f85 0xdc407e47c3891a))) (q (q (w 0xdc6248838681fb 0x1f7a1b6c36d077d 0x122c2a6437386e6 0xdae1b5874a870f) (w 0x1c8a1dfc0790615 0x60c2b9454d8a0e 0x168a3a5c157102a 0x44c2b347df81ba)) (q (w 0x15408787ac8acf 0x1eb62bd85db0b46 0x159a41ac10d0b39 0x19922b3c6c7021a) (w 0x1992363c4df097a 0x20842b748378c36 0x20d42c5480f901e 0x179c0c185709043)))) (q (q (q (w 0x1f1c18085748ae3 0x73a3e3c10b0256 0x143a41ac1dd01b2 0x1cfc100450f81b2) (w 0x167c40885f08e7f 0x20462e7838c8be3 0x1b1a41cc1990851 0x48c3e3483b8f82)) (q (w 0xd9608b8364907b 0x16ea2acc2110ab1 0xb5421d483f8d9e 0x210e08c80fa9083) (w 0x137c28587210661 0x1dfa390c70b0162 0x152c100403f807e 0x1dfe15082828a97))) (q (q (w 0xf601e8035092d 0x1df224bc56306bd 0x113c420477d855e 0x211616a830a9083) (w 0xc1c19e4847853e 0xdee1bd85a49093 0x16a21bcc3790b4d 0x7d4310437586ea)) (q (w 0xd043c782008c43 0xcfe30b837b067e 0xcfc1bd86390c2d 0x8ac310433f86f2) (w 0xcfe19f83748683 0x9b41f4803f02b1 0x116c100813704c6 0x5ac028403f85ea))))) (q (q (q (q (w 0x1642028c081010a 0x1baa040c5af0cda 0xc220b5c70905aa 0x12242fc43758452) (w 0xdcc2ed4379891e 0x176a1bdc5f50b92 0x14b42ea445b8fbe 0x6400a830e8a5b)) (q (w 0x16541b9859a8033 0x194c0e881dd0b26 0x11b441784b709a2 0x122c2fb4617867e) (w 0xfcc29d45f78912 0x20842c485810b0a 0x15b229dc33f021a 0xcfc367866b00ae))) (q (q (w 0xcc22c0c33f107e 0x15ea310c33f01ca 0x18823c7c27b00ae 0x1dc23efc6bf0a0e) (w 0x161a410c3530d3e 0x18c226dc56509b6 0x159619f823d01ca 0xcfc06e81dd0c61)) (q (w 0x1542417c23d0b0f 0x17dc2eb859507e6 0x72c0f64551867e 0x142c2a783df06e6) (w 0x1ba426f84a70cfa 0x72e19f83f30916 0x156a0f6c6770bad 0xd9a2adc33f1006)))) (q (q (q (w 0x1d1c1cc826d0ac6 0xe3415e856c8cef 0x1c5408588108dd3 0xb1c18580b10c2e) (w 0x55c269850b0e46 0x20142e081dd0cda 0xcfc2e485bb0b26 0x15960ab856489a7)) (q (w 0x18c33686330cc9 0x1b4230bc33f08da 0x194c2c385a10912 0x39411e837302ae) (w 0x12242ad4587867e 0x161c2cd85f303ba 0x186c3f3458781ca 0x1bac16383310a1a))) (q (q (w 0x1a7c291870f0216 0x134c072858702d6 0x1ba20b5c33f0fb2 0x165430b810b021e) (w 0x5ae269816b0baa 0x143430d83a90f59 0x17d42ed845b06e6 0x146a0b5c4d302d6)) (q (w 0x148c1b3838b04da 0x5ac33b86eb05de 0x1bd20b5c8210fb2 0x2f43a143a9889a) (w 0x134e184830b0756 0x125a283c50706e5 0x125e3a3839904da 0x1b44329876d0c41)))))) (q (q (q (q (q (w 0x161e24b876b0a37 0xbda2a4c2690a91 0xdca17bc70f0e12 0x16f42ef866d863a) (w 0x39419f87208dd3 0x1ba619f86e88e1f 0x1b8619f81570dc1 0xbbc17a843b0332)) (q (w 0x15ac0ca854906be 0x188c21d456b8b82 0x7dc1af82d705ea 0x15cc2c481950a92) (w 0x7543108373058e 0x394368855b0ca6 0x45408b856b067e 0x394387810b0dd2))) (q (q (w 0x9a413686988ad7 0x15ae0b5856a8ae7 0x6542b780570ac1 0xd7c2a485bd02fe) (w 0xe6c28685630992 0x177c35482f700fa 0x5ac2b5848d0cbe 0x15ae17786ea8ac3)) (q (w 0x1dac2b7c57306be 0x161c2b04589892e 0x16aa2b0c33f02d6 0x15860b58561091a) (w 0xc3600280990619 0x15241af82ef09a5 0x1f4435d856d032a 0x128c356828d052e)))) (q (q (q (w 0x205a269c33f0ba2 0x6fc17782f505ae 0x6542a481f706be 0x45408b85850ada) (w 0x4cc29084d30216 0x4ce2dd85d106c6 0xe6c2b1857306bd 0x1522099c76b0266)) (q (w 0x45c25144d3832a 0xd7c269856d052e 0x4cc17b839b0ac6 0x162419f85bb0ba2) (w 0x5ac2b085d1091a 0x15b41f886b08267 0xa3c1498297035a 0x192425186ad051a))) (q (q (w 0x6b619f848d0da2 0x71c269880908dd 0x45408b85850ada 0x16ec099845f035a) (w 0x5ac21785610ba2 0x1fb418e837a8267 0xc3431141ad867e 0x6b424b856e8527)) (q (w 0x4cc2ed80e50ed6 0x14743c741ad82d6 0x13cc2b1835f09a6 0xbdc11e85090736) (w 0x17242f285f506f6 0x89217bc33f0bb6 0x10c096807102ea 0x74c0e7815b03be))))) (q (q (q (q (w 0x12c42938091072e 0x12cc35984a909b2 0x8e417484e50c86 0x1f43108381047e) (w 0x194c34884ab0a22 0x12e425d84b509a2 0xc041068207096e 0x14742bd865d00ae)) (q (w 0x10e19f80e50b92 0xbd421d829308dd 0x45c021407185de 0x1c41af84d30af6) (w 0xbdc1eb84970bda 0x176c07281ad08be 0x3bc3b581330bca 0x10bc208816b06c6))) (q (q (w 0x4b611e81ca8087 0x156a099c59d0b36 0x18820adc1dd01ba 0x5ae1148309058e) (w 0x48c1c682b30582 0x56c099835306ae 0x17dc36886530b4a 0x1f92099c33f0086)) (q (w 0x18841638437071e 0x20342e086d3087e 0x17dc36885290ca6 0x4b40f6415b867e) (w 0xb3c0468778825b 0x1f431083230472 0x17cc373836d01ca 0x56c09685df0bde)))) (q (q (q (w 0x137c30d86530c5a 0x10bc17c84870da2 0x19fa096c33f0bee 0x4cc096415b8cfa) (w 0x8ec1ed412d8086 0x6141dc8131072a 0x15b40ed86d9070e 0x88c15c852d051a)) (q (w 0x19242228443071a 0x20c409187a50a52 0x175c2fb85510da2 0x4c619f85d50bb2) (w 0xcfc14a84150dcd 0x17642ea81310ba2 0x17dc09685bb0bae 0x1c9c38c412d8086))) (q (q (w 0x1882098c33f0e6e 0xb1c099c6d10ca6 0x1f6433b851a830b 0xcfc09680430bee) (w 0x194c0b58200835b 0x6820b5c33f0da2 0x5ac1c641cb85ba 0x6b41a983570246)) (q (w 0x4b42c380430bee 0x16a419f80430bee 0xd5c3f4846a825b 0xe242e0416b86a6) (w 0x205441741ad8b86 0x188a0f6c5ef0b3a 0xc2c352843d0132 0x1bac23d83d2840f))))))))) (q (q (q (q (q (q (q (q (w 0x83619f87d901ca 0x88e1f9847706e5 0x42c058861f0719 0x10d400d42258212) (w 0x6e1e382170d06 0x8e63ec80710a45 0x148c0e682ef0a71 0x11bc27481f30a76)) (q (w 0x42c41b41cd867e 0xbd423c85230aaa 0x18c2cd81cd087e 0xcfc07281ad0aca) (w 0xfcc0ad8508839b 0x7740f6859b06e6 0x19dc07281cd035a 0xe320adc12d0086))) (q (q (w 0x1e940b5873f0036 0x6e1a983570246 0x10da0adc12d02b6 0x10e20b5c46b0756) (w 0x14341c784a51072 0x39411e83730a56 0xcfc072866c835b 0x56c24b85a50b5e)) (q (w 0x10e40e081ca82b7 0x166a0e5c46f086e 0x7742c9859d0446 0x81a0e6c0e5041a) (w 0x10fc0e687a5030a 0x56c096839b0396 0x1dc20e6c33f0086 0xf4c23587d9045e)))) (q (q (q (w 0x8340ee8590840f 0x836021812d02b6 0x127c0b381e50159 0x10d4060800301da) (w 0x187c0e3830905ba 0x1e941c686830452 0x81c226820d0246 0x56c0968043039a)) (q (w 0x3b619f8132815b 0x2b43b586eb058e 0x19dc0f640ad82b6 0x17842e1812d0036) (w 0x10c056848d0916 0x20f4163854c8267 0x1f6411c859d0dd6 0x56e19f80430b86))) (q (q (w 0x162c16381130fbd 0x71c2ba83090162 0x1a0c15982290c3e 0x56c09187a5071a) (w 0x1784099820705ea 0x10c056848d0916 0x5ac18440ad825a 0x185a099c2ef05ea)) (q (w 0x19dc29185d50216 0x16ec00d81330b2a 0x222099c12d015a 0x11e42b6855508da) (w 0x8e40ee810b0256 0x1752044c5bb0b2a 0x10d441886d30e2e 0x1e941c682290612))))) (q (q (q (q (w 0x10fc04483570246 0x175c2458133040e 0xcfc0968043015a 0x13140e3882c8113) (w 0xa5408a80630b0a 0xb1408583c90a42 0x125c2ea83f3084a 0x174414a8363025a)) (q (w 0x2b42eb85bb0112 0x20c42ea41338086 0x122c37584350a62 0xf4c21f80ad0bae) (w 0x1c41af82630086 0x224096876b0266 0x4c42fa4071867e 0xcfc36884330ca6))) (q (q (w 0x148c09587ac8113 0x19f41f0838f0ac6 0x8f428685090c36 0x116c2fa837b07da) (w 0x2b62ed85c90cee 0x17f4163848f0111 0xd4c1ab801b0e7e 0x10c2fc85db015a)) (q (w 0x1b200dc0710b92 0x1f428484f300c6 0x179424b85f5047a 0x10c2fc85db0036) (w 0x15ea00dc0710b92 0x42c095861b0602 0xbbc39185230a1a 0x168c22d86eb058e)))) (q (q (q (w 0xcfc2ed85c90fb2 0x2261bc85fc80db 0x39402b86f10c41 0x15ec18480b1058e) (w 0xe3415982290c3e 0x1b41a981230f4a 0x6c03885db0b92 0x204c0c2406d867e)) (q (w 0x1b43b585e50dd6 0x1c402185db0036 0x1c8c2cd401b867e 0x1b44329833f0866) (w 0xae41c64043867e 0x1c619f84a680db 0x80c2ce86010b2d 0xb1c1b9830901ba))) (q (q (w 0x137c021865309ea 0x2b619f823d0da2 0x16f42dd870d0b25 0x177c354807c825b) (w 0x1d0c04c843c8263 0x1cfc1cd81338616 0x194c31082c702b7 0xd6c1ae833f0da2)) (q (w 0x23436241678036 0x5ae19f8593059e 0xba40b582750cc9 0xe141c18259044e) (w 0x18b409886210666 0x1b4426f8653097a 0xd82098c33f01ca 0x1d1c1cc826d0e76)))))) (q (q (q (q (q (w 0x6160fd878682d7 0x1bac2b982ef06c1 0xc7439141cd8c7e 0x10720f6c33f0b2e) (w 0xee419186cd02c2 0x16641b682950dce 0x1c8c09685a10b3a 0x137c28885330a16)) (q (w 0x58619f837d094e 0x177c2e881ad0b79 0x170c0d685ee840f 0x124425f420d8bae) (w 0x88e19f85d90ece 0x81c111842f0261 0x171c0d686348263 0x78c0fb42398922))) (q (q (w 0x210416b86230342 0x15f40ca854906c2 0x8e4098810b101e 0x11d417c82070446) (w 0x1a7c1d9423b8822 0x6c11d83510c7e 0x124411c85d88477 0x1f2c3db4239840e)) (q (w 0xb7421c873b0c7e 0x6c11d839b086e 0x1bdc0ab81d2847f 0xcc4286861b094a) (w 0x74a13ac33f01ca 0x55c23686650c66 0x4ac3e082750baa 0x8fc0c2862f0216)))) (q (q (q (w 0x10e421b8199058e 0x74e19f823b0736 0x19842ef80ad0b79 0x10ec05e81a08477) (w 0x8c31540bd8616 0xbbc05787b70842 0x203c2be80bd05ba 0xbe410381310216)) (q (w 0x74c205863f0cc2 0x123c2e140af8036 0x123c2f741318b8e 0x123c2eb42078be6) (w 0x2f436a423f8bb2 0x2f618586e30876 0x16ec23680630145 0x1762051c33f01da))) (q (q (w 0x123c0988207035a 0x85c18780b10146 0xb740d084390736 0x102c10680bd058e) (w 0x10dc39f839a8147 0x2ba05ec1fd03f6 0x28e00d81d30146 0x137c28586210b51)) (q (w 0x104411c80af867e 0x2f4163835908ea 0x6b6051801b0e4a 0x28c1ac866102cd) (w 0x17520b3c01b035a 0x10e41c781670fba 0x6b420586610342 0xfc439280bd05ba))))) (q (q (q (q (w 0x28c1ac81e9090a 0x1522051c33f0036 0x184c34c86750fe6 0x120c23f844f0402) (w 0x2f600d80a308a2 0x1f0407285530661 0x4cc16385a9067e 0xecc085812b0736)) (q (w 0x2f40c2869f0c5e 0x2f600d80a3089e 0x4b619f831d0259 0xcfc2c981110f89) (w 0x12f440f859a82cf 0x59c19f84df015a 0x1742056c6610476 0xc2c05880ad0446))) (q (q (w 0x10e3308042815b 0x16542eb81110589 0x1c428880430ba2 0x198405682c7025a) (w 0x10e05e801b0c7e 0x4ac3e3848f0af1 0xc04058861f071a 0x18c13d40ad8902)) (q (w 0x2b4085838d051a 0x1434284861b09e6 0x8fc310823d01ca 0xb1c0578131040e) (w 0x61419f81fb02b6 0x28c22780bd0086 0x198c05740438036 0x2be33080ae815b)))) (q (q (q (w 0x113c0ad82c70159 0x6c021835d06b2 0x7d43c440438146 0xffc3a381cd0c5e) (w 0x28c0c281cc8147 0x20ea051c3ff0e8e 0x8a41c6810b0256 0x1d12056c33f0612)) (q (w 0x2f61cc82170e5e 0x16542b6810f0d8d 0x4b619f85bb00c6 0x4b2036c12b00d9) (w 0x1b405682c701da 0x17ac24785e6815b 0xe9420985b081db 0x12ec34884f304fa))) (q (q (w 0x80c1c781090972 0xc2c18481330162 0x8941b4412d867e 0xb1c310850d0c36) (w 0x8fc07280ed025a 0x1b43e080ad0262 0x10c051863f017a 0x7b2056c33f0036)) (q (w 0x1832076c66102c2 0x175c14a87670222 0x3b42dd85d10b2a 0xb1c177836104ae) (w 0x6140b586610dd6 0xf5c23a80a3015a 0x28e19f801b0086 0xffc3a687490401))))))) (q (q (q (q (q (q (w 0x170c37785be815b 0x39408480630b8e 0x137c2ae84bd0d22 0x149437740ed867e) (w 0x175c2e98063052a 0x3b42dd85d90ba2 0x4cc0588203071e 0x2b4330830b0612)) (q (w 0x7a410080bd06b2 0x6c051835d06b6 0x2ba05ec33f0086 0x7a405680bd058e) (w 0x28c1ac835d06b6 0xc22021c01b0086 0xf1c1d5820105de 0x10143ea839b04da))) (q (q (w 0x72c0e081390842 0x1124261846b029a 0x22200dc01b0086 0x9ac2c940438bee) (w 0xcfc28381048113 0x204c3fe85e48147 0x2be19f8666815b 0x6c375856b0fc5)) (q (w 0x3b619f8106817b 0xe0a083c33f05fd 0xcfc082412d867e 0x42619f8108820b) (w 0xe12098c33f065d 0xcfc1bf4133867e 0x58619f830282b7 0xcd20b3c33f0609)))) (q (q (q (w 0xcfc13d416b867e 0x6b619f827c830b 0x19aa0e5c33f04fd 0xcfc35641cd867e) (w 0x7b619f83ba83a7 0x121a103c33f0d89 0xcfc2ae420d867e 0x89619f86d08447)) (q (w 0x157a11cc33f09bd 0xcfc13c423b867e 0x95e19f873c847f 0x10c213ac33f0e15) (w 0xcfc3084279867e 0x9f619f854084f7 0x128a13fc33f0761 0xcfc3694293867e))) (q (q (w 0xb5e19f8664859f 0x1b7a0dcc33f0371 0xcfc31842dd867e 0xbfe19f878085ef) (w 0x1252180c33f07b1 0xcfc3e14303867e 0x5de19f8176860b 0x962186c33f1001)) (q (w 0xcfc3c24259867e 0x5e619f8178863b 0x1b1a197c33f08cd 0xcfc0814331867e) (w 0xcce19f87c48207 0x14d219ac33f1051 0xcfc3674353867e 0xd7e19f87fe86af))))) (q (q (q (q (w 0x139a19fc33f06c9 0xd86313820105ea 0x189c1b081f50a91 0xf2c3ca875e86c3) (w 0xd8615583610f7e 0x15dc08087110bd1 0x2d41b085c50256 0x17a2080c1290b1a)) (q (w 0x11f21b1c2090eba 0x6a40ae844707f6 0xb4410d80f101e6 0xa4404881f909f6) (w 0xc541b1865d02ce 0x3642708101063e 0x117c208883503ba 0x192432984d10932))) (q (q (w 0x3b425c8501096e 0x15c094858d016a 0xd842e2812b0aee 0x2f202bc1c50bf6) (w 0x17343af875d0d2a 0x24408580568123 0x15e1c68361038a 0x15e02b87710b3d)) (q (w 0x1dda048c2b70f49 0x100c37c40b58382 0x13cc2f881d1030a 0x41425b84bb09a2) (w 0x4e40ee810f01b2 0x17142cf869b016a 0xaf42bb828d06c2 0x17ec02b80910d3e)))) (q (q (q (w 0xaf42bb8059038a 0x15e1b085c500ae 0x11aa048c50302c1 0x18ba076c44908aa) (w 0xe6a078c3cb0a5e 0x10ac1e085630806 0x48c1c5852f06ce 0x3b60c5854901da)) (q (w 0x16b41bb82090fc1 0x10ac14685cf0b4a 0xe6c2d383b70806 0x1c242b1846b071e) (w 0x189c00d818b0896 0x1a6c3d3813901da 0x62c2a4820100ae 0x1e9c078869b0272))) (q (q (w 0x15e078869500ae 0x1a52076c1b708dd 0x15c21781c50ebe 0xac420f870081e3) (w 0x16ec16480888203 0x3c42d440898b72 0x1bd410583ac82bb 0x14f428081670406)) (q (w 0x11a435f84b70972 0x42c09482f90782 0x16620d4c0570592 0xbe4044820904d6) (w 0x8dc09840898592 0x59c10180890d3a 0x12dc25c86530a02 0x3c416481a90d7e)))))) (q (q (q (q (q (w 0x11a4085812300ae 0x22609482f902ba 0x147c3d941318b4e 0x1a7c0028007017a) (w 0x11bc1e082f105ca 0x7143af812b08e6 0x3c4098830b03e6 0xb9205ec057085e)) (q (w 0x10bc078809b0e3e 0x87a098c0bd00ae 0x1b8c184875f0e3a 0x169c02b842f038a) (w 0x139a0aec1310112 0xa1c1318255007e 0x1b8c060800700d2 0x4c405e812b0252))) (q (q (w 0xe7407881230fb2 0x7140ae82ab0eba 0x2242d38057085e 0xc9419484e4807f) (w 0x2f603181ac8113 0x412098c28f0265 0x2cc24e415d81b2 0x1c0c0b6802a8353)) (q (w 0x56c038851082db 0x7da0dbc4910632 0x12f411c41c18f56 0x18120fcc10903e7) (w 0x13b40c2420b8306 0x87e16480ae8437 0xac43b183c50a95 0x1d4a12ac1fb03fe)))) (q (q (q (w 0xb240b542918fde 0xa6614c87128563 0x742178c7bd0071 0x7220afc16302be) (w 0x1540824163879a 0xbe61ff86128393 0xc5637982290759 0x59a18fc48b0b91)) (q (w 0xabc21541678a06 0xca631787a4864b 0x1eba1b0c67d0475 0x18641438289048a) (w 0x4ce14e8132848b 0xca21b1c06d0c7d 0x27c170411d823a 0x16421b2c2ef0672))) (q (q (w 0x4ac0918569103a 0xb7c38d43678216 0xdb6347833d0d6a 0x1a421d82f50c31) (w 0xdb419c8009013a 0x3aa19cc2830516 0xce400b86b50eae 0x5e141828b06da)) (q (w 0x5f2075c4c70475 0x3ac0bec17b0e96 0x5040a284710cc2 0xa9c11786b50276) (w 0x1e84347833d086a 0x19401a81470c72 0xa0c00b8003006e 0x137200bc28b00a6))))) (q (q (q (q (w 0x1f404682e90066 0x2c285825904d6 0x9d411c84bd020a 0xa4c0e9822701b2) (w 0xc4418b84e480fb 0x123c33c85ac8277 0x24411c41418b6a 0x16d2113c2090123)) (q (w 0x1104167426b8372 0xc46146838c854f 0x8e219cc36107c1 0x7bc3b943618916) (w 0xdb60f9810483df 0x106a1bcc24b07dd 0x1540bc421b8436 0xaec150806a82f3))) (q (q (w 0x72e03181ca86f7 0x72a1bfc125010d 0x17821c0c35f0cb6 0xda21c1c7cf0a7e) (w 0xc01e436983e6 0xc7e18f85c2807b 0x171a0bcc0d902f1 0x1fbc3e943858912)) (q (w 0xe2618c812c870f 0x63e0c781c303ed 0x63a1c5c449086d 0x124c099418f824a) (w 0xe560fe856a8267 0xd4a1cbc1fb0ae5 0x123c1974353891e 0xa9e24482a6865f)))) (q (q (q (w 0x40219ac4930669 0x1e3414341018556 0x12242bc43ad8c06 0x123c2ce43b18af6) (w 0x49401443b38b42 0x16ea068c0d1019e 0xb8c19e43bb81ca 0xf36013809485c7)) (q (w 0x41a1ecc2510e81 0xe8c0d643db8c8e 0x13b420e43a38f82 0x7da1dcc3b906ee) (w 0x65c09c81e3037e 0xf3431f43ed8ace 0xd441ac81350386 0x2562e58094826b))) (q (q (w 0x18fc1a1801b0cd1 0xecc1dc85a0879b 0xece087859d0b32 0x15a41d9810f0b25) (w 0x50432b43b38f82 0x16a4084862105f6 0x208c30d86530c12 0x13dc27784f1071a)) (q (w 0xecc40d857106ee 0x71c1e685a70622 0x4dc31f8095037a 0x18f43e0813507da) (w 0xd441ac84750ace 0xb243ef40958686 0x6cc06641098b52 0xf1c31f40d381a6)))))))) (q (q (q (q (q (q (q (w 0x506224814c826b 0xa42188c1570639 0x3942d4429186a2 0x5060a0813886ef) (w 0x164402a81f302b9 0x2b6056806f101e 0x9ea0f9c7d70b5d 0x1b434a43b38632)) (q (w 0x8ce0a782328773 0x13e027826d02e5 0x1baa0b9c01b0ea1 0x1e5c291437586ea) (w 0x486090879c878f 0x5a21e6c79b0719 0x2340b5416986f2 0x8e428580e104ea))) (q (q (w 0x5ae11b8706811b 0xc5217cc78905f1 0x2220b6c16d0782 0xbe434040898352) (w 0x6e60ee81b88353 0x1a5217cc1350cb1 0xb7218ac01b0d86 0xe6a16ec48b03ba)) (q (w 0x11240a080a1080a 0x19fa050c7a705f2 0x75433e848507e2 0x8f41b982f70a12) (w 0x1da42d9414182ae 0x16c424985aa85ef 0xbc61a182f085f3 0x15a42d7815702f1)))) (q (q (q (w 0xe142e443ed8b22 0x15ec2458574870b 0x16dc24585b087df 0x16c424785b487f7) (w 0x16ac24685b68807 0x104e0e28662880b 0x10562db84890b69 0x43c0bc441d807e)) (q (w 0x107e0fd86b882f3 0xf52212c03f0719 0x109403183850bc6 0x4a1eac0530b9e) (w 0x7dc144814b038e 0xfbc09582ad010a 0x10c0318055063e 0x4ac313401380a6))) (q (q (w 0x18c02a83850762 0x4c2e783d50056 0x13421780ec8027 0x10140f5841500ae) (w 0x10e20e84048057 0x169419485670145 0x3941c68627057a 0x71c07885a90b5e)) (q (w 0x4c02181f7082a 0xa1a009c4050056 0x44009402b8556 0xbc410a83408027) (w 0xd441a1863d0072 0x169400983550c7e 0x4a01cc0130ca2 0xe601c80438826))))) (q (q (q (q (w 0x15621587330c25 0x4c07281410b5d 0xd0c23f85a90072 0x184a01cc0430026) (w 0x10c01c8013056e 0x108402180390dfe 0x7bc02140398026 0xd441c340a38026)) (q (w 0xe40518191083e 0xfb2009c0130086 0x15a40c180ef021e 0x164201cc0130b62) (w 0xbe41b1803906b2 0x114420540398026 0xe3402686a08087 0x28e0e387650d46))) (q (q (w 0x4e009803907f5 0x16cc2d384690211 0x18fc11480a10e52 0x160c1ac85670686) (w 0xfec1c683630c7a 0xe3408083c68073 0xca4217875d073a 0xe40e2805701e2)) (q (w 0x4d429740398026 0x8dc415841880af 0x135414c82730746 0x4c1ce81690b4a) (w 0x60c0bc815101b2 0x24a076c5ad0ad2 0x2cc0ce80a5059a 0x66c0e7409381b2)))) (q (q (q (w 0x24c2d440a583ae 0x54c1cf84c101da 0x60c0bd817902aa 0x24e2d986a70ad2) (w 0x29404980570b59 0x131c27980a10b66 0x12e425d84d10942 0x1a9c0ae80d9096e)) (q (w 0x42c2d883fb0b22 0xe401f81230256 0xfe20a80398afe 0x78c00981a90805) (w 0x7d431740578072 0x24e01f80570c7e 0x15c04983631031 0x1d1c2d94057807e))) (q (q (w 0x2861cc83e68127 0x100a052c2bd0719 0x79c0d440b38072 0x4c05981390316) (w 0x15e01c841500ae 0xfc05982550521 0x4e009803900ae 0x28c20a84030f92)) (q (w 0xf9a009c0130252 0xe609b87a7073a 0x101201fc01305f1 0xfe009803f038a) (w 0x7143d380b50eb1 0x181c1e081b480af 0x2ce0ca83248147 0x4e009803f0cc5)))))) (q (q (q (q (q (w 0xfe3cc83b90035 0x3b6009806306d9 0x9fa078c0130e9d 0x40600982c90882) (w 0x42600983f7059d 0x18c05e82050309 0x2f616d85b280c7 0x116209ac3990b65)) (q (w 0x10d42d94141885e 0x54621782e48297 0x1192096c0130259 0x4c23141538026) (w 0x5e616a85b282ab 0x16ca0bdc2d90b65 0x4c20d418585be 0x6a60098416833b))) (q (q (w 0x11e20adc01302b5 0x10bc0d141b58026 0x73e22585b28347 0x16ca0e6c0130399) (w 0x10bc1ce41d78d1a 0x74e00981d283c7 0x1ca20f5c6fd0b65 0x182c2d941ef885e)) (q (w 0x1c6009807083eb 0x88a102c0130419 0x4c112420d8026 0x88e0098238842b) (w 0x16ca112c0130475 0x4c13a42398ac6 0x95600982788477 0x1caa139c7390b65)))) (q (q (q (w 0x17fc2d94275885e 0xa4629b85b284f3 0x16ca14cc7930b65 0x4c13d41b18362) (w 0xade38c85b284f7 0x9f203cc42f00f1 0x4c13f427d8026 0xaf632785b284ff)) (q (w 0x16ca10ec21d0b65 0x4c14942cd8c1e 0xb3e009836e8527 0x16ca16ac7430b65) (w 0x18dc2d942d98d16 0xb7e009830085b7 0x16ca172c0130605 0x4c0bb42f18f42))) (q (q (w 0xbe6009830c82ef 0xc7212cc01304b1 0x4c19843018026 0xc3635b85b28607) (w 0xcca18ec0130f45 0x4c1ab431f8026 0xca642385b2864b 0x16ca00dc01b0b65)) (q (w 0x4c05743318752 0xcce0098580815f 0x87a098c0130261 0xe2c2d9421f8026) (w 0xd563d385b28683 0x3aa1abc42f0a85 0x4c11340eb8026 0x86e009821a844f))))) (q (q (q (q (w 0x16ca19cc0130671 0x4c03e4017802e 0xdb6009838880fb 0x2420fcc01303f1) (w 0x10bc1df40918026 0xbae17585b286df 0x1b82171c42f05c5 0x4c1b443858026)) (q (w 0xe1e1ec85b286d3 0x16ca188c0130621 0x4c0464389908a 0x4e00983b2811b) (w 0x16ca18ac3150b65 0x2842d940438086 0xfe01f85b28143 0x3740ee82df03a1))) (q (q (w 0x8941c883dc81bb 0x896029866e83a3 0x16c216fc6a702b9 0xd8c2b4438b866a) (w 0xe6600881f68723 0x8321cec6a70399 0xac20f8c1f10a02 0x71c1cc40338066)) (q (w 0x16a2158c1150afe 0xf4421f875706d6 0x14842db8473029a 0x754088859103d2) (w 0x53608581c703ee 0xd6c392861902e5 0x45c2c88569069e 0x2520b9c5ab0222)))) (q (q (q (w 0x1dcc18a836304ea 0x5cc1a1863f0c76 0x4342c840958216 0x15fc08a85ab06b2) (w 0x43c1c885aa82e7 0x45c2d543158222 0xc542c8835906d7 0x191419785ac8723)) (q (w 0x1e0c04a85b10d6a 0x12c3b7837f06f6 0x6f40df87ab04c2 0xac40c783990b6a) (w 0xe442b4802503d2 0xd6c39283590b56 0x42c0b983150b22 0x164408885aa812b))) (q (q (w 0x1340ea826a82e7 0x2542db810b0732 0x71c0dc85b4809b 0xfc1c682b3009a) (w 0xfe04a85b70216 0x88c16584f500c5 0x16942d480db015e 0xacc15683b905ce)) (q (w 0x15a401f85a7051a 0xe34086857f021e 0xfe2c8810b02e6 0x212026c0a904c1) (w 0x7da008c10b0022 0x18e01f810b01ee 0x1ee03d810b01aa 0x134042c10b01a9))))))) (q (q (q (q (q (q (w 0x42c008807b00fe 0x3e40fb4011807e 0x42c01f801100ee 0x13600a80088023) (w 0x35203bc035012e 0x21a008c10b0022 0x214008810b00c6 0xfc04280a904c2)) (q (w 0xfc02587aa8023 0x1dc07d40638022 0x70c130852100fe 0x31c01f810b037e) (w 0x1b9a03bc0630022 0x440e380190c8a 0x16c415985ab00fe 0x21c30c85a50576))) (q (q (w 0x2ac03180d304c2 0xfc0858077019a 0x187c0db85a68033 0x2401b804f0402) (w 0xa3415985ab0032 0x16d4290808700fe 0x71c0e187ab04c2 0x33406980ab014e)) (q (w 0x42c008806300ee 0xdc0274011807e 0x2ac05382010012 0x148401f810b01f6) (w 0x7844214019807e 0xfc00c81390152 0x1e7c17a845c8033 0x151427f850501fa)))) (q (q (q (w 0xef42d3864502a6 0x16a40de81bf0616 0x39c04e852103ee 0xd40048097013e) (w 0x16dc08585b50032 0x84012803f012a 0x4403980750046 0x4403a85ab029a)) (q (w 0xfa00cc03f1066 0x148401f404f9066 0xe62031c0110046 0x44031810b0192) (w 0x56c2a3815280e7 0x20c185828d0c8a 0x33c0de87ab0312 0x2542db80790aae))) (q (q (w 0x16ac15885b50032 0xfc07d8073009e 0x1e7a027c10b00c6 0x9a410082f5035e) (w 0x42c3d581890106 0xfc07d836501a2 0x98c14340758216 0x6c1c482010c32)) (q (w 0x8c010804f00ea 0xfc3ab80630032 0x660398011004a 0x6402587ab019d) (w 0x66039803f0216 0x2a4065826103ed 0x18c00c803f0216 0x8f410d40118022))))) (q (q (q (q (w 0xc4c1c9401987e6 0x7b42d381010212 0x16bc0fa82750aae 0x60c1a980190b5a) (w 0x192c0de85b500b2 0x8a411885a901aa 0xb0c1608345045e 0x2542db810b0b62)) (q (w 0xa340088569007e 0xdaa00cc5a504d2 0x15a401f8019023a 0xdac2b440198022) (w 0x4401f80190f72 0x6436d836a8033 0x1e7a00cc0110ad2 0x18742d382e1043e))) (q (q (w 0x71c063830f01ca 0xd141cc82290b52 0x6841c680f90f4a 0x2a405580950216) (w 0x45c2d58019014e 0x4601f80110ad2 0x1e9415c81130ad1 0x15fc01f810b071a)) (q (w 0x4542d540198022 0x46008857f0032 0x1eea00cc0530399 0x86423440258246) (w 0x186c102403f8162 0x13e1b485a88097 0x48400887c106d1 0x16601283450b52)))) (q (q (q (w 0x79c204818b00a9 0x18e398872c80ab 0x6c417b809905b5 0x1b2414682ce80e7) (w 0xe6c2d5868501ae 0x4414c86af0d2a 0x2c41668073017a 0x202c2d5407585b6)) (q (w 0xc742db83430c4a 0x12dc25a86490a22 0x16441f5820707e2 0x25c004838705b2) (w 0x2c416680110676 0xdd42c785a505b6 0x2f403a8073026a 0x75c11b838080ef))) (q (q (w 0x9e4101801100ee 0x1d42d282db0162 0x155430d820680eb 0xb6c0588011036a) (w 0x16dc3ab859103ba 0x1cc1cd82170cf6 0x664017407784f2 0x2f403b843f0f3e)) (q (w 0x1a542d587570b22 0xe6c10b867b0b6e 0xbe03a827900e6 0xee42c8850f0ad1) (w 0xa4a03ac01100b2 0x4e203bc2950022 0xebc0b68807028a 0x1904082407b8662)))))) (q (q (q (q (q (w 0x127427c805d04ae 0x2e4272864307f2 0x441b6405d816e 0x802041c02f0b4e) (w 0x9241ff834700c6 0x7f410e4063826a 0x18c0aa81eb076e 0x41c163830d087e)) (q (w 0x144428a84ff0c12 0x1ec2da86450106 0x9c401785a7026a 0xa3c02e406386fa) (w 0x16d4322801306e2 0xbc2d3832d0022 0x176111862d06fa 0xbac0e7838f0db9))) (q (q (w 0x1a44173817b00ba 0x1f040d6405d841a 0x109c138828d056a 0x10041c783a5076e) (w 0xdb42da407b8492 0x18b401785a70022 0xf2c3b240838446 0x17403d82010106)) (q (w 0x88c10684f50d22 0x16c403185ad08d2 0xf3202ec02f00ee 0xbc23480638252) (w 0x1dc03a85b080ef 0x3b202ec05d0b56 0x1d602c859101b2 0x16c400883350b56)))) (q (q (q (w 0x17401785a705fa 0x5ec0a182d480ef 0x1dc12483c30402 0x8242d6813503ea) (w 0xbc2d3805d0406 0x39c074800880bb 0x16941c585aa80ef 0xcac2de407b8022)) (q (w 0x19430c82848107 0x21e0b38222810b 0x5400e83370515 0x26c3e6809b0186) (w 0x25609a8146803b 0xa2204bc3250b51 0xbbc0f740198032 0x13604d804c8133))) (q (q (w 0x27600e83070516 0x27404280110739 0x7416983070162 0x2fc26d839c810b) (w 0x93404d80b10012 0xa2204ec01d010a 0xc1c04e8619009a 0x74042824d05a6)) (q (w 0x1341838098809b 0x2c400c4085803a 0x186402581028033 0x5e402680b10032) (w 0x4400e8307010a 0xe3409380688033 0x26c00c80150182 0x1341568068809b))))) (q (q (q (q (w 0x147a00ac019002a 0x54144828b054a 0x5600c801d060e 0x4a41c682ef053d) (w 0x26c00a80030182 0xa4c2d540158032 0x934074833c8033 0x12f40088102803b)) (q (w 0x4404b404d8446 0x7600a801d0162 0x6b2042c7c103f1 0x21411183bb09ea) (w 0x21618482030f82 0x54406a80230706 0x6c3d287ab0272 0xd3407d81e103ca))) (q (q (w 0x46c0fd81ff0092 0x2c417780848093 0x2c406180490402 0x1d5c00180c1003a) (w 0x9c01187a50706 0x12600180c1003a 0x68c1a781410375 0x54400d408584f2)) (q (w 0x11c02281968133 0x124206852101f6 0xc060811b0192 0x35433887aa808b) (w 0xc060811b008a 0x12607586fa808b 0x1f04020804d04a2 0x11c0b2817100d6)))) (q (q (q (w 0x10608d81f702fe 0x12600188250091 0x1d5c16188490469 0x5fc0628049068a) (w 0x2a409c8149031e 0x12608d80c703ee 0x1f0402480b10099 0x2c40208139031e)) (q (w 0x2a4063801d0186 0x10600180c1008a 0x1262d881750415 0x10602280f90081) (w 0x7e2022c0b103f1 0x7402080d707fa 0x8c15f40418162 0x10b42008761004e))) (w 0x7a408e86bd02de 0x46c0e1819103ee 0x47 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(8,33),(9,544988887064903712),(10,14161666199),(11,8523382164185218072690),(12,15033040928),(13,119861197521010),(14,113809990803595),(15,1044962122311016615),(17,8892375591902594179225),(18,15101190301),(21,1085491219147604110),(23,14698602610),(25,104576326557677773400432651),(28,1121526065359798453),(30,1035945575932190859),(31,127007485788183),(32,1080950232366334091),(33,1139542662825025650),(34,10133651470),(36,1360219032149876753),(37,287),(39,14629994510),(40,515044717463179285298995609736),(42,16980517037),(43,136905372565685),(44,1843357),(46,1058466316606365719),(49,132506252435609),(54,15101141137),(56,413),(57,124259512541298),(58,15100141600),(59,120407060603014),(60,14161240179),(61,131956429406296),(62,53332421115933),(64,1414258936324792346),(65,8265105228602035347534),(66,337596499963198579038219370133512210514066),(67,47834259308566),(68,29319734988387194905903110),(70,50032745381907),(72,48384350666774),(73,8707921675711564857458),(74,1058472919313727602),(75,14629994518),(76,8043748806619643363474),(80,1062978720179257458),(81,9298280541963752890580),(82,132506251952273),(86,1135039062526361617),(87,6107578394),(89,132506990534801),(90,16711852213),(93,14462634676551925514246),(110,114860719424487788259270685),(118,5301862426),(120,5301862422),(130,157232310468622),(131,1540279456911474758),(144,15100780689),(150,193520556769312),(152,1585320400450592800),(153,1585329197751205905),(154,129208120270962),(157,1837521980254511180),(165,134705409843314),(174,157232310493198),(175,172630640795674),(176,1540279456911376406),(177,136905372278937),(180,129207784661199),(181,1558357078010716186),(187,3221569574),(190,11142914413083662532622),(194,120410684416114),(198,72845455256526777952116878),(201,1121528812259319953),(206,1657386792527724592),(210,16980336668),(212,1657386792527921200),(218,208915598835772),(224,846773498512933017),(226,16980582641),(228,157232310468625),(229,183623744045126),(230,2147663886),(231,136905641074802),(232,517973337956999210),(233,6510280736),(235,986406529451376754),(241,15436898419),(247,981902930495455347),(248,517963990832963606),(249,128658296430691),(258,432),(259,157232310493206),(261,166033839439889),(262,420),(263,30830486416546749686562822),(266,416),(268,127008023109782),(271,63228026216474),(272,1049465171377447046),(273,428),(274,113812741693455),(275,463919145969901590),(281,128102769434758),(284,15168348274),(285,2147696662),(287,123624987840968476690931730),(289,32039633624114613744893962),(290,8523382166934332252302),(292,1085496717980950733),(295,8671005660219421343883),(298,114860719424487788796141597),(300,436899196801646618),(303,132505043869801),(306,129207784546474),(307,123709756661920),(313,1062978720179503218),(317,53332220182560),(318,6107512861),(319,63779392733266),(328,9003029041347177382002),(329,6510215200),(335,123709286916303),(336,132505379938511),(337,6789217058629136621704),(339,68727597850732),(345,123709286916241),(347,76171182131349938308202610),(349,132505379938449),(350,1139547610090455154),(354,1585329197751590944),(362,124258907996274),(363,1288149350664634382),(366,563012079183962138),(367,157239826710557),(369,8080637785666051260531),(370,7181140018),(374,26105569286),(376,1058472919582457970),(380,53332421566496),(383,563012083009732650),(384,4026875930),(385,119857236672526),(386,68725987016736),(392,7181139994),(399,113260166905878),(400,1117015867252736089),(402,6107168790),(404,8302003222002040750194),(409,981897978128367638),(412,58830449360938),(415,1585329197751664657),(416,1139547610090717298),(426,16711590002),(427,1135041810433212531),(431,157235464634390),(432,28723617905),(433,16980385937),(435,157245263585359),(436,6107168782),(438,1585333595798167584),(439,118207903088755),(440,12987052816778052313120),(441,1558304301049831450),(443,1785883),(444,1058470171944542347),(450,7181058074),(458,126458267345102),(459,136355616964813),(460,12617973920),(467,15101190289),(470,1067469673812541582),(474,986402131404865678),(476,15101288593),(484,16711999657),(486,132506252435616),(489,1121530463741853896),(493,1589819052812550214),(499,129758144512172),(508,27447746566),(510,1687567),(515,1916971),(518,828759099734991001),(519,3800263490556664176650),(529,15090724729618744590346),(532,172630506954802),(555,14698479644),(560,1058459725644046478),(564,14362542103),(566,14631010331),(589,222652312666118),(590,224851335921670),(594,3547451),(598,3514653),(599,6789217058629136621718),(606,3514655),(612,3547439),(615,27179237391),(625,563003285842886688),(626,224306009833544),(628,16712106137),(634,3514703),(638,186368428949510),(641,3514711),(645,3514715),(649,13208386729564038815782),(651,1058466322848104590),(652,3023201),(656,12684951709),(660,3416427),(676,16174915760),(684,9335038907827156017351),(691,85772108693537),(769,113813011112078),(778,1139547611030405333),(780,116562259992721),(783,118211527385238),(788,136905574195401),(790,3514721),(796,123709756678351),(802,136354475982937),(806,123705796558926),(810,968388282987126926),(825,166033436753934),(826,132506990731433),(829,16980336840),(833,136903225057464),(834,1058466323049865370),(835,7674777890850203615367),(836,118211393192086),(840,3449191),(841,1040449725315760270),(842,15101288648),(843,968388282987135177),(849,15101173920),(851,1179663),(853,224855966539786),(855,127008023134415),(864,123709420740631),(869,32039412254177976394006534),(875,139103322103961),(877,15101198489),(882,8892389113150192607367),(885,1035946125889749192),(886,15906537672),(893,166041959661582),(897,1121528814205984976),(898,1630371792169033826),(922,132506722107408),(930,127008761258150),(938,14429085719),(939,14698479773),(941,11544125595),(946,16712007833),(951,53199119357155448965939336),(954,1058462474557808840),(957,1139531116678103247),(958,1085487920612253835),(959,1085484072322023622),(965,136904701190297),(968,1135044011469906035),(972,123708950970513),(980,113809252556943),(981,12416549017),(984,9335092953221707718855),(986,1040449725651321031),(990,1139537714418933959),(992,13825605647),(1001,1085495068646342832),(1005,72845418363038630533013646),(1010,199018853261410),(1013,1058466322915647630),(1016,136904834941030),(1018,16174710961),(1019,131955220553809),(1020,1277979),(1021,1558308699096408093),(1027,136905372786872),(1031,123155772473377),(1039,157236672569366),(1043,1139543212648317100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209193,get4 s2209193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x80437582f301a9 0xf141e7814f0a92 0x46c0e181910046 0xc11982a28047) (w 0xc01482a2804f 0xc2404280988053 0xa40fe80d5045a 0x4e4054802708e6)) (q (w 0x46c20681950316 0x1f0402240278a42 0x3ec06b803500fe 0x3243d5818b008e) (w 0x8c2908027018e 0x30408d801d0082 0x16a200ec0030186 0x442d585b709c6))) (q (q (w 0x48c35140238642 0xe5c01c87f4804f 0x4e2014c4010a92 0x152201cc4010cea) (w 0xe601480390316 0x8e0ff81ef0045 0x8c1d5875b07d1 0x4dc0df81b301f6)) (q (w 0x74257404183c2 0xeac0ac8023000e 0x98c02083e707d6 0x109c1ae834d04de) (w 0xe409b80a104d2 0x762008029004e 0xa400e81c50145 0x13f4168401d83fe)))) (q (q (q (w 0x89c04382e9011e 0x8ec01880610412 0x5410c4023839a 0x15441340278d5e) (w 0x4d400282d48053 0x10609a82388073 0x10417080270035 0x1604a80050072)) (q (w 0x94c00382e105a9 0xbc41008213042e 0x8e4002813504ca 0x6c1484039826a) (w 0x4d43de823908fe 0x84c3ba401b800a 0xd4413980458126 0x1200dc0050036))) (q (q (w 0x4d411c8273008a 0x11e02086ed008b 0x8ac15b801f0fa5 0x1409a81fb0e8a) (w 0xe402283e30036 0x83a002c0470082 0xc5c01880e1001a 0x7c40e6823b010e)) (q (w 0x974365400d8592 0xacc14f82c08037 0xe343518683039e 0x7e09481c709d2) (w 0x5f2018c11100f9 0x1dea01cc05300ca 0x4cc2b4404180f2 0xa12022c5b10b56))))) (q (q (q (q (w 0xbbc00a85590c3e 0x9341da4015867a 0x13631c86da808f 0x441c686c10399) (w 0x1a5c31c804700a6 0x15612686950c72 0x934141828d0031 0x11200cc01100aa)) (q (w 0x154008804700ca 0x1522035c2230c5a 0x81426486fb02fe 0x64108820100d6) (w 0x14c01381e306f2 0xb4c12681d7008e 0xe402485688033 0x6419e403980ca))) (q (q (w 0x19140834019849a 0x1262d382230a06 0x12438180ad0ad1 0x84c3ab820104da) (w 0x19400b82030502 0x1c1718055008e 0xcf417782c70032 0x8842164049849a)) (q (w 0x5fc01c82a10efe 0xc10284c90df6 0xbbc00c804700a6 0x12201cc24d067a) (w 0xb8c01c80170f62 0xcf41778019000e 0xf6c1b64017849a 0x88423585b50c8a)))) (q (q (q (w 0x52c2d3877f0406 0x5c01b82f106f2 0xb8c19e82c705de 0x4402a8019000e) (w 0xe001824d008e 0xa740c185190339 0xc2b485b1008a 0x5c01b83eb07e2)) (q (w 0x11c032801100aa 0xe02a85ab049a 0xde412781e3005d 0x15a2003c003006a) (w 0x5e11184bd0392 0x9343be802b101e 0xc01a80e901ae 0xe6c039803c8033))) (q (q (w 0x902015c003000e 0x1f9419c84eb07ea 0x16bc2d88407093a 0x85429480b703e6) (w 0x20402085b6806f 0x81425280e901ae 0xdc2d380070006 0x8ec25e81050016)) (q (w 0xcb4138802b0446 0x1c00c80d7005a 0x19ea003c0110006 0xc01a824d0c06) (w 0x16dc0ee83008033 0x64015c4070b22 0x6600180e901ae 0x16d2016c2ad002d)))))) (q (q (q (q (q (w 0xb42d5801308d6 0xfac1d583ad05ea 0xa34008801906f2 0x1a4c14582870b4e) (w 0x35c01d8035000e 0x582001c24d0006 0xe840d4400784ee 0x4e03881770a66)) (q (w 0x2ea00cc28f0525 0x186414340018002 0x8ec3aa80ae805b 0x2dc17e823e806b) (w 0x7342818006806f 0x16f2003c27b0446 0x177201cc22703a6 0xe601c85bf000e))) (q (q (w 0x3412c86ab0275 0xa6c13d400d83a6 0x16a43fd85908077 0xcc1b4403d80b2) (w 0x142c2d58377001a 0x74a006c5a70446 0x1742d240338632 0x17ac01185c68083)) (q (w 0x4ea011c0390632 0xc42d44037806e 0x1332018c5ab0b22 0x22c01cc19f099e) (w 0xd2415d4047834e 0x4ea024c119031a 0x18428883f90262 0x73400380710476)))) (q (q (q (w 0x1394191812c800f 0xc7a02ac13106e2 0x1642d54061868a 0x186432a820080cb) (w 0xa1c123868880d7 0x38c20740798652 0xe543c8820080fb 0x74a040c1e30492)) (q (w 0x8dc0e540858276 0x1c0988036810f 0x14442d2807b0fee 0x1e11184f500e2) (w 0x1f0201bc3630b6d 0x12f403dc15d0772 0x23e02c82230b22 0xda03ac0750b49))) (q (q (w 0x3b201bc7c104aa 0x2562d2809386ee 0x1fdc14b83c10e69 0x1ed204cc5a5051a) (w 0x26e185830f05a6 0xff40ae834d0b21 0x2c411184bd0136 0x26c1b685a68137)) (q (w 0x16ac0388511012a 0x169407885b500ea 0x26c04c82928137 0x11b204cc0750b56) (w 0x89413d409b804a 0xf4006409d839a 0x169c111850b0b52 0x1341b685aa801b))))) (q (q (q (q (w 0x9c41cf803f001a 0x9c2d380710a22 0x27201ec5b50132 0x1914048c0910406) (w 0x81c2c880590b56 0x169c11184bd007a 0xe6201ec099004e 0x91204ec5210236)) (q (w 0x15a42db809f88a6 0xaa050c33f060a 0x164406c86a7013e 0x9fc1c7816900a6) (w 0x57402980a105f6 0x16ac21f809d0b22 0x34026846f0fe2 0xe7c01f81c70eca))) (q (q (w 0x12f4038851104e2 0x26401385a70446 0x272006c03d0792 0xc6c048403f838e) (w 0x1642d5803f0afe 0xf2400682070b22 0x169c11184bd007a 0x16aa006c099004e)) (q (w 0x16ba01ec033009a 0x142c885b701ba 0xcc2d580250dae 0x142c252803d0b52) (w 0x1c411182050a9e 0x11a42da800d0132 0x26405882190b4e 0x16440198064800b)))) (q (q (q (w 0x16d42d3823b01b2 0xf40178096807b 0xfa002c00d000a 0x12f40ae85910f16) (w 0x11ba01fc0050446 0x9143534065839e 0x19401f809180a6 0x2640068005038e)) (q (w 0xbe42d4403f88d2 0x71c403801e813b 0x7c04e85aa803f 0x342d38469007e) (w 0x1604c8027000a 0x24406c81fd08ad 0x1404c81cd0476 0x160088005012e))) (q (q (w 0x1fc3b780f50381 0xbfc2db400d8042 0x7cc2d785b1080e 0x1441168284803f) (w 0x19ec1a580530c32 0xd3c2c8815d068e 0xf8410582370ad2 0x12f40ab81f30b62)) (q (w 0x14a410284c90446 0xc002801f042a 0x14c1b780148043 0x57433d80b108d2) (w 0xd3c0928591103e 0xf8410582370ad2 0x55c0f985ab0b62 0x8142648223097a))))))) (q (q (q (q (q (q (w 0x1400f82150a52 0x69200ac5af0042 0x12f400a83fd02ba 0x56002801f0446) (w 0x66c0ef849b09ad 0x57c02f805b0116 0x3bc19284290622 0x16a41bb804f03a2)) (q (w 0x12940ab85ad0062 0x540028011040a 0x1400f84750022 0x1ea434340158b5e) (w 0x1d5c0c282a90012 0x11a2004c003067a 0x1dc11d8067001a 0x3608f800901ae))) (q (q (w 0x5fc00687f90055 0x1c141ef8013046e 0x169c00385b707e6 0x854294801500e6) (w 0x82c2b485ab0b5a 0x13242d781570b62 0x1e002839b040a 0xd0415e81850341)) (q (w 0x1c02180330b6a 0x5403985a70b56 0x1e00880050736 0xc941c280470621) (w 0x16bc1bb85a9009e 0x1e0088007002a 0xddc0b482c50b49 0x18541ab83d2801b)))) (q (q (q (w 0x4e0fe80b50616 0x127200ac3270075 0x542728243011a 0x1ac17380130b6a) (w 0x16a412c821f0b4e 0x17c02d846102d2 0x16942b480b100a6 0x3b40e4823b020a)) (q (w 0x88c28884bd001a 0x141eb81e300e2 0x24022400d8b62 0x10407840098496) (w 0x1c428880090b4a 0x35c06c83770b22 0x71c032802c8013 0x4142da856900a6))) (q (q (w 0x144425e836d0392 0x169403882230496 0xbc02e85a708d2 0x5601a85a88027) (w 0x16ac00680090026 0xbe42d3401f800e 0x2400985a9003e 0x8ec00385ab001a)) (q (w 0x1c2d5800d0012 0x97c35340078022 0x26339851307fa 0x4b404280890001) (w 0xfe4275824101e2 0x144407280e301be 0x16b40e8825b00e2 0x1692000c00502ae))))) (q (q (q (q (w 0x407680170166 0x1a442648009027e 0x834102833907e2 0x16b40ab81f303a2) (w 0x6ac0da4001800a 0x60403e81d905ca 0x15a435386fb0ce6 0x1324038854f0b5a)) (q (w 0x67c1724009840a 0x13340c3812f03b6 0xbb424d813d0996 0x3fc05c86fb0ce6) (w 0x169c06f80e30b5a 0x16dc10284c9005e 0x3642c88005069e 0xd5409c400d86ee))) (q (q (w 0x169402981930fb6 0x341af81cd007a 0x16dc004806f023e 0xbc11184bd069e) (w 0x104406c83770b22 0x412004c001000a 0x12f404581a70072 0x88c1c283110476)) (q (w 0x1c2d780010012 0x15c02481388003 0x20c08f8163003a 0x74c3e0831f0046) (w 0x169c07880050a2e 0xf92004c1cd00a6 0xfe41f8800f010e 0x212006c055054e)))) (q (q (q (w 0x16d404085a70846 0xff40788019001a 0x38c1bb81690b4a 0xa42db80710a22) (w 0x88c27a84bd03c6 0x16a40b58286801b 0x15a40298169055e 0x3b40e481050b4a)) (q (w 0x88c25e850b001a 0x18a42da400d83c6 0x1a141b6814b0eae 0x1c4020851102d2) (w 0x164401785a70012 0x35c06c80e506ee 0x40028007001a 0x3401780148013))) (q (q (w 0x240008005000e 0x8ec009809c801f 0x34004800f0b4e 0x16ac00380050002) (w 0x1e04d80018022 0x16418183a70d4d 0x400281e302d2 0xbc0268468800b)) (q (w 0x36411d40098002 0x400480590b22 0x16c00d4009800a 0x12b404580f30016) (w 0xb740ee836904fa 0x9c4094864d06c2 0x2e02c85910b62 0x11a403c805306d1)))))) (q (q (q (q (w 0x2c42d483770016 0x2400283d70002 0x1642002c009012e 0x26000805900f6) (w 0x16a42c880370605 0x142c252800900b2 0x88c102854f097a 0x26002800100e2)) (q (w 0x1400480410129 0x2e03080008013 0x8ec199812108d9 0x14004800b0002) (w 0x1a540368068800b 0xaac00186e50fd6 0x169402583668007 0x40028003079a))) (q (q (w 0x16a400380348007 0xaac36d800308d2 0x1c11d8001000a 0xc04940058006) (w 0xe00880050b4a 0x2002c0250001 0x82c2b4400784ce 0x1c09585b1080e)) (q (w 0xc00082050992 0x1c03a8000800f 0xb7c2c840078022 0x12f4133812b068a) (w 0x4ac2b380010446 0x1c031834504ce 0xd1400040098002 0x4004808e8017)))) (q (q (w 0x42c05285668013 0x1c031800b0012 0x1e6400040078002 0x12f435382d68013) (w 0x1c004800b8446 0x4ac0054009800a 0x1c00280090002 0x16400040058022)) (q (w 0x88c28583728003 0xc2d785a90b4a 0x1c000846d000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h55 h59 h61 h95 h96 h97 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u23 := (R (R (R Z4017 u27 27) u87 87) u91 91)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have good : Claims4 f s2209193 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z401,Z1991,Z3221,Z401⟩,⟨(R u15 Z746 15),(R Z2193 u59 59),Z3719,(R u15 Z746 15)⟩,⟨(R u23 Z1185 23),(R Z2457 u46 46),Z3928,(R u23 Z1185 23)⟩⟩,⟨⟨Z172,(R Z1796 u97 97),Z2898,Z172⟩,⟨(R u65 Z452 65),Z2040,Z3335,(R u65 Z452 65)⟩,⟨Z818,Z2233,Z3773,Z818⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2598,Z3959,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z244,(R Z1874 u33 33),Z2966,Z244⟩,⟨(R (R Z559 u79 79) u91 91),Z2060,Z3488,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u110 Z2357 110),Z3848,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u96 Z1433 96),Z2678,Z4109,(R u96 Z1433 96)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1932 98),Z3085,(R u15 Z318 15)⟩,⟨(R u15 Z631 15),(R Z2112 u97 97),Z3637,(R u15 Z631 15)⟩,⟨(R u18 Z1089 18),(R u110 Z2377 110),Z3885,(R u18 Z1089 18)⟩,⟨(R u96 Z1538 96),(R (R Z2726 u55 55) u61 61),Z4137,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1763,Z2794,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z408 1),(R (R Z2009 u111 111) u119 119),(R u63 Z3265 63),(R u1 Z408 1)⟩,⟨(R (R u15 Z750 15) u31 31),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3738,(R (R u15 Z750 15) u31 31)⟩,⟨(R u96 Z1222 96),(R Z2461 u46 46),Z3935,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),(R Z190 u66 66)⟩,⟨Z497,Z2044,Z3380,Z497⟩,⟨(R u96 Z822 96),Z2241,Z3803,(R u96 Z822 96)⟩,⟨(R u18 Z1296 18),(R (R Z2620 u55 55) u59 59),(R (R Z4040 u27 27) u91 91),(R u18 Z1296 18)⟩⟩,⟨⟨Z282,Z1886,Z2992,Z282⟩,⟨Z599,Z2076,Z3543,Z599⟩,⟨(R u82 Z1009 82),(R u110 Z2362 110),Z3861,(R u82 Z1009 82)⟩,⟨Z1440,Z2682,Z4113,Z1440⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u110 (R u98 Z1942 98) 110),Z3112,(R (R Z347 u79 79) u87 87)⟩,⟨Z653,(R u34 Z2119 34),Z3661,Z653⟩,⟨(R u82 Z1109 82),(R u110 Z2381 110),(R (R Z3901 u27 27) u91 91),(R u82 Z1109 82)⟩,⟨(R u96 Z1542 96),(R Z2749 u119 119),Z4155,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1777,Z2859,(R u65 Z116 65)⟩,⟨(R u1 Z426 1),Z2015,(R u63 Z3270 63),(R u1 Z426 1)⟩,⟨(R u15 Z781 15),Z2224,Z3758,(R u15 Z781 15)⟩,⟨(R u96 Z1226 96),Z2499,(R (R Z3944 u27 27) u91 91),(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1838 98),Z2922,(R u1 Z205 1)⟩,⟨Z512,Z2051,Z3452,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2299 u46 46) u61 61),Z3823,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),(R (R Z4046 u27 27) u91 91),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1898,Z2998,(R Z298 u66 66)⟩,⟨(R Z615 u108 108),(R Z2089 u33 33),Z3591,(R Z615 u108 108)⟩,⟨Z1023,(R u110 Z2367 110),Z3874,Z1023⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2693,Z4124,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z377,Z1958,(R (R Z3121 u108 108) u123 123),Z377⟩,⟨(R Z694 u46 46),(R u98 Z2151 98),Z3683,(R Z694 u46 46)⟩,⟨(R u82 Z1121 82),(R u63 Z2394 63),Z3912,(R u82 Z1121 82)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z2753,Z4159,(R u96 (R u95 Z1637 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1789,(R Z2882 u55 55),(R u65 Z127 65)⟩,⟨(R u65 Z446 65),Z2021,Z3319,(R u65 Z446 65)⟩,⟨Z814,Z2229,Z3762,Z814⟩,⟨Z1235,Z2525,Z3955,Z1235⟩⟩,⟨⟨(R u65 Z233 65),Z1854,(R (R Z2960 u123 123) u125 125),(R u65 Z233 65)⟩,⟨(R u15 Z530 15),Z2055,Z3463,(R u15 Z530 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u110 Z2309 110),Z3831,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1334 82),Z2652,Z4103,(R u82 Z1334 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u34 Z1906 34),(R Z3012 u114 114),(R u23 Z310 23)⟩,⟨(R u29 (R u15 Z621 15) 29),Z2096,Z3604,(R u29 (R u15 Z621 15) 29)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R u110 Z2371 110),Z3881,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u29 Z1507 29),Z2710,Z4131,(R u29 Z1507 29)⟩⟩,⟨⟨Z391,(R Z1979 u55 55),(R (R Z3200 u46 46) u61 61),Z391⟩,⟨(R u110 Z716 110),Z2170,Z3697,(R u110 Z716 110)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u63 (R u15 Z2401 15) 63),Z3916,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2768,Z4164,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,Z2783,(R u65 Z24 65)⟩,⟨Z403,(R (R Z2005 u111 111) u119 119),(R u110 Z3222 110),Z403⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2195 u59 59),Z3722,(R (R u15 Z747 15) u31 31)⟩,⟨(R u23 Z1192 23),(R Z2458 u46 46),Z3929,(R u23 Z1192 23)⟩⟩,⟨⟨Z184,Z1799,Z2901,Z184⟩,⟨Z459,Z2041,Z3337,Z459⟩,⟨(R u96 Z819 96),Z2235,Z3774,(R u96 Z819 96)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2604,Z3960,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1875 u33 33),Z2977,(R Z272 u2 2)⟩,⟨(R (R Z564 u79 79) u91 91),Z2061,Z3496,(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 Z997 82),(R u110 Z2358 110),Z3854,(R u82 Z997 82)⟩,⟨(R u96 Z1437 96),Z2679,Z4110,(R u96 Z1437 96)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u110 (R u98 Z1936 98) 110),(R Z3092 u59 59),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u29 (R u15 Z632 15) 29),(R Z2114 u97 97),Z3639,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u18 Z1094 18),(R u110 Z2378 110),Z3886,(R u18 Z1094 18)⟩,⟨(R u96 Z1539 96),Z2736,Z4139,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1764,(R Z2802 u114 114),(R u1 Z99 1)⟩,⟨(R u1 Z420 1),(R (R Z2010 u111 111) u119 119),(R u63 Z3266 63),(R u1 Z420 1)⟩,⟨Z777,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3739,Z777⟩,⟨(R u96 Z1223 96),(R u110 Z2476 110),Z3936,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z191 u66 66)⟩,⟨Z498,Z2045,Z3395,Z498⟩,⟨(R u96 Z823 96),Z2242,Z3806,(R u96 Z823 96)⟩,⟨(R u18 Z1297 18),Z2623,(R (R Z4041 u27 27) u91 91),(R u18 Z1297 18)⟩⟩,⟨⟨Z287,Z1892,Z2994,Z287⟩,⟨Z605,Z2077,Z3545,Z605⟩,⟨(R u82 Z1010 82),(R u110 Z2363 110),Z3866,(R u82 Z1010 82)⟩,⟨(R u29 Z1455 29),Z2690,Z4115,(R u29 Z1455 29)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z2131 34),Z3670,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1114 82),(R u63 Z2385 63),Z3906,(R u82 Z1114 82)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z2750 u119 119) u125 125),Z4156,(R u96 (R u95 Z1633 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1778,Z2876,(R u65 Z118 65)⟩,⟨Z429,Z2016,(R u63 Z3272 63),Z429⟩,⟨(R u15 Z782 15),Z2226,Z3759,(R u15 Z782 15)⟩,⟨Z1227,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3949,Z1227⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),(R u1 Z207 1)⟩,⟨(R u15 Z513 15),Z2052,Z3456,(R u15 Z513 15)⟩,⟨(R u82 Z906 82),(R (R Z2300 u46 46) u61 61),Z3826,(R u82 Z906 82)⟩,⟨(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),(R (R Z4047 u27 27) u91 91),(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R Z1900 u97 97),Z3003,Z300⟩,⟨(R Z616 u108 108),Z2091,Z3595,(R Z616 u108 108)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R u110 Z2368 110),Z3875,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2696 u114 114),Z4127,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z380,Z1959,(R (R (R Z3122 u108 108) u123 123) u128 128),Z380⟩,⟨(R Z695 u46 46),(R u98 Z2152 98),Z3684,(R Z695 u46 46)⟩,⟨Z1126,(R u63 Z2396 63),Z3913,Z1126⟩,⟨(R u96 (R u95 Z1638 95) 96),Z2755,Z4160,(R u96 (R u95 Z1638 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1790,(R Z2883 u55 55),(R u65 Z128 65)⟩,⟨(R u65 Z447 65),Z2028,Z3325,(R u65 Z447 65)⟩,⟨(R u96 Z815 96),Z2230,Z3763,(R u96 Z815 96)⟩,⟨(R u29 Z1242 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3956,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z237 65),Z1855,(R (R Z2961 u123 123) u125 125),(R u65 Z237 65)⟩,⟨(R Z536 u27 27),Z2056,Z3464,(R Z536 u27 27)⟩,⟨Z917,(R u110 Z2311 110),Z3832,Z917⟩,⟨Z1337,Z2664,Z4104,Z1337⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u34 Z1911 34),(R Z3016 u114 114),(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z622 15),Z2102,Z3613,(R u15 Z622 15)⟩,⟨(R u18 Z1081 18),(R u110 Z2374 110),Z3882,(R u18 Z1081 18)⟩,⟨(R u29 Z1509 29),(R (R Z2721 u55 55) u61 61),Z4132,(R u29 Z1509 29)⟩⟩,⟨⟨Z395,(R Z1982 u55 55),(R (R Z3201 u46 46) u61 61),Z395⟩,⟨Z718,Z2174,Z3703,Z718⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u63 (R u15 Z2402 15) 63),Z3917,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u98 Z1735 98),(R Z2776 u50 50),Z4166,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1751,Z2788,(R u65 Z25 65)⟩,⟨Z404,(R Z2006 u111 111),(R (R Z3225 u125 125) u128 128),Z404⟩,⟨(R (R u15 Z748 15) u31 31),(R Z2196 u59 59),Z3733,(R (R u15 Z748 15) u31 31)⟩,⟨Z1201,(R Z2459 u46 46),Z3930,Z1201⟩⟩,⟨⟨Z185,(R u34 Z1802 34),Z2904,Z185⟩,⟨Z460,Z2042,Z3339,Z460⟩,⟨(R u96 Z820 96),Z2236,Z3787,(R u96 Z820 96)⟩,⟨Z1288,(R (R Z2615 u55 55) u59 59),(R (R Z4038 u27 27) u91 91),Z1288⟩⟩,⟨⟨Z275,Z1880,Z2978,Z275⟩,⟨Z593,Z2062,Z3536,Z593⟩,⟨(R u82 Z998 82),(R u110 Z2359 110),Z3858,(R u82 Z998 82)⟩,⟨(R u96 Z1438 96),Z2680,Z4111,(R u96 Z1438 96)⟩⟩,⟨⟨Z330,(R u98 Z1937 98),(R Z3094 u59 59),Z330⟩,⟨(R u29 (R u15 Z634 15) 29),(R Z2115 u97 97),Z3641,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u82 Z1103 82),(R u110 Z2379 110),Z3895,(R u82 Z1103 82)⟩,⟨(R u96 Z1540 96),(R (R Z2747 u119 119) u125 125),Z4140,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1765,(R Z2804 u114 114),(R u1 Z101 1)⟩,⟨(R u1 Z421 1),Z2011,(R u63 Z3267 63),(R u1 Z421 1)⟩,⟨(R u15 Z778 15),(R (R Z2220 u108 108) u123 123),Z3741,(R u15 Z778 15)⟩,⟨Z1224,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3937,Z1224⟩⟩,⟨⟨Z194,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),Z194⟩,⟨(R Z509 u66 66),Z2046,Z3405,(R Z509 u66 66)⟩,⟨(R u18 Z891 18),Z2276,Z3813,(R u18 Z891 18)⟩,⟨(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),(R (R Z4044 u27 27) u91 91),(R u18 Z1306 18)⟩⟩,⟨⟨Z288,Z1893,Z2995,Z288⟩,⟨(R Z613 u108 108),Z2083,Z3560,(R Z613 u108 108)⟩,⟨(R u82 Z1011 82),(R u110 Z2364 110),Z3868,(R u82 Z1011 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2691,Z4121,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u110 (R u98 Z1948 98) 110),(R (R Z3119 u123 123) u128 128),(R (R Z351 u79 79) u87 87)⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z2137 34),Z3680,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1115 82),(R u63 Z2390 63),Z3908,(R u82 Z1115 82)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z2751 u125 125),Z4157,(R u96 (R u95 Z1634 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1779,(R Z2880 u55 55),(R u65 Z125 65)⟩,⟨(R u65 Z434 65),Z2019,Z3317,(R u65 Z434 65)⟩,⟨(R u15 Z784 15),Z2227,Z3760,(R u15 Z784 15)⟩,⟨(R u96 Z1228 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3951,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1850 u108 108),Z2946,(R u65 Z231 65)⟩,⟨(R u15 Z519 15),Z2053,Z3460,(R u15 Z519 15)⟩,⟨(R u82 Z907 82),(R Z2302 u61 61),Z3829,(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),(R (R Z4048 u27 27) u91 91),(R u82 Z1329 82)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R Z1903 u97 97),Z3004,(R u23 (R u15 Z308 15) 23)⟩,⟨(R Z617 u108 108),Z2093,Z3596,(R Z617 u108 108)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u110 Z2369 110),Z3879,(R u29 (R u23 Z1037 23) 29)⟩,⟨Z1500,(R Z2697 u114 114),Z4128,Z1500⟩⟩,⟨⟨Z385,Z1962,Z3177,Z385⟩,⟨Z705,(R u110 (R u98 Z2160 98) 110),Z3686,Z705⟩,⟨(R u23 Z1130 23),(R u63 (R u15 Z2398 15) 63),Z3914,(R u23 Z1130 23)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2756,Z4161,(R u96 (R u95 Z1640 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1794 u97 97),(R Z2884 u55 55),(R u65 Z129 65)⟩,⟨(R u65 Z449 65),Z2031,Z3327,(R u65 Z449 65)⟩,⟨Z816,Z2231,Z3764,Z816⟩,⟨(R u29 Z1254 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3957,(R u29 Z1254 29)⟩⟩,⟨⟨(R u65 Z238 65),Z1866,(R (R Z2964 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z542,Z2057,Z3465,Z542⟩,⟨(R u23 Z924 23),(R (R Z2328 u111 111) u125 125),Z3835,(R u23 Z924 23)⟩,⟨Z1394,Z2665,Z4105,Z1394⟩⟩,⟨⟨(R u15 Z315 15),(R u34 Z1912 34),(R Z3017 u114 114),(R u15 Z315 15)⟩,⟨(R u29 Z628 29),Z2106,Z3632,(R u29 Z628 29)⟩,⟨(R u18 Z1082 18),(R u110 Z2375 110),Z3883,(R u18 Z1082 18)⟩,⟨(R u29 Z1510 29),(R (R Z2722 u55 55) u61 61),Z4135,(R u29 Z1510 29)⟩⟩,⟨⟨Z398,(R Z1983 u55 55),(R (R Z3202 u46 46) u61 61),Z398⟩,⟨(R u15 Z725 15),Z2179,Z3706,(R u15 Z725 15)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2435,Z3918,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u98 Z1736 98),(R Z2778 u50 50),Z4167,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1752,Z2793,(R u65 Z28 65)⟩,⟨Z405,(R (R Z2008 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z405⟩,⟨(R (R u15 Z749 15) u31 31),Z2211,Z3735,(R (R u15 Z749 15) u31 31)⟩,⟨(R Z1208 u32 32),Z2460,Z3931,(R Z1208 u32 32)⟩⟩,⟨⟨Z187,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z187⟩,⟨Z486,Z2043,Z3341,Z486⟩,⟨Z821,Z2240,Z3799,Z821⟩,⟨(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),(R (R Z4039 u27 27) u91 91),(R u18 Z1293 18)⟩⟩,⟨⟨Z281,Z1881,(R Z2989 u50 50),Z281⟩,⟨Z594,Z2064,Z3540,Z594⟩,⟨(R u82 Z1000 82),(R u110 Z2361 110),Z3860,(R u82 Z1000 82)⟩,⟨(R u96 Z1439 96),Z2681,Z4112,(R u96 Z1439 96)⟩⟩,⟨⟨Z333,(R u98 Z1938 98),(R Z3096 u59 59),Z333⟩,⟨Z651,Z2117,Z3651,Z651⟩,⟨(R u82 Z1108 82),(R u110 Z2380 110),Z3896,(R u82 Z1108 82)⟩,⟨(R u96 Z1541 96),(R (R Z2748 u119 119) u125 125),Z4154,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1769 u33 33),(R Z2805 u114 114),(R u1 Z103 1)⟩,⟨(R u1 Z424 1),Z2013,(R u63 Z3269 63),(R u1 Z424 1)⟩,⟨(R u15 Z779 15),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3756,(R u15 Z779 15)⟩,⟨(R u96 Z1225 96),Z2488,Z3938,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1837 98),Z2912,(R u1 Z195 1)⟩,⟨(R Z510 u66 66),Z2047,Z3424,(R Z510 u66 66)⟩,⟨(R u18 Z894 18),(R (R Z2297 u46 46) u61 61),Z3816,(R u18 Z894 18)⟩,⟨(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),(R (R Z4045 u27 27) u91 91),(R u82 Z1316 82)⟩⟩,⟨⟨Z293,Z1894,Z2997,Z293⟩,⟨(R Z614 u108 108),(R Z2088 u33 33),Z3589,(R Z614 u108 108)⟩,⟨(R u82 Z1012 82),(R u110 Z2365 110),Z3873,(R u82 Z1012 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2692,Z4122,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z353,(R u110 (R u98 Z1949 98) 110),(R (R (R Z3120 u108 108) u123 123) u128 128),Z353⟩,⟨Z671,(R u110 (R u98 Z2148 98) 110),Z3682,Z671⟩,⟨(R u82 Z1120 82),(R u63 (R u15 Z2392 15) 63),Z3909,(R u82 Z1120 82)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z2752 u119 119) u125 125),Z4158,(R u96 (R u95 Z1635 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1780,(R Z2881 u55 55),(R u65 Z126 65)⟩,⟨(R u65 Z443 65),Z2020,Z3318,(R u65 Z443 65)⟩,⟨(R u15 Z786 15),Z2228,Z3761,(R u15 Z786 15)⟩,⟨(R Z1231 u87 87),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3952,(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1852,(R (R Z2959 u123 123) u125 125),(R u65 Z232 65)⟩,⟨(R u15 Z525 15),Z2054,Z3462,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),(R u110 Z2307 110),Z3830,(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),Z2647,(R (R Z4049 u27 27) u91 91),(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z309 15),Z1905,Z3007,(R u15 Z309 15)⟩,⟨Z618,Z2094,Z3603,Z618⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u110 Z2370 110),Z3880,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u29 Z1506 29),Z2700,Z4129,(R u29 Z1506 29)⟩⟩,⟨⟨Z389,Z1965,(R (R Z3198 u46 46) u61 61),Z389⟩,⟨Z714,(R u110 (R u98 Z2161 98) 110),Z3688,Z714⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 Z2399 63),Z3915,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2767,Z4163,(R (R u96 Z1658 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1795 u97 97),Z2897,(R u65 Z130 65)⟩,⟨(R u65 Z450 65),Z2039,Z3328,(R u65 Z450 65)⟩,⟨(R u96 Z817 96),Z2232,Z3765,(R u96 Z817 96)⟩,⟨(R (R Z1259 u17 17) u27 27),Z2594,Z3958,(R (R Z1259 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z239 65),Z1867,Z2965,(R u65 Z239 65)⟩,⟨Z547,Z2059,Z3467,Z547⟩,⟨(R u23 Z936 23),(R u110 Z2356 110),Z3837,(R u23 Z936 23)⟩,⟨(R u96 Z1432 96),(R Z2673 u50 50),Z4108,(R u96 Z1432 96)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u34 Z1918 34),Z3071,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2109,Z3635,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u18 Z1083 18),(R u110 Z2376 110),Z3884,(R u18 Z1083 18)⟩,⟨(R Z1526 u32 32),(R (R Z2724 u55 55) u61 61),Z4136,(R Z1526 u32 32)⟩⟩,⟨⟨Z400,(R Z1984 u55 55),(R u110 Z3220 110),Z400⟩,⟨(R u15 Z735 15),(R Z2191 u59 59),Z3716,(R u15 Z735 15)⟩,⟨Z1182,(R Z2456 u46 46),(R (R Z3923 u27 27) u91 91),Z1182⟩,⟨(R u98 Z1739 98),Z2781,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
