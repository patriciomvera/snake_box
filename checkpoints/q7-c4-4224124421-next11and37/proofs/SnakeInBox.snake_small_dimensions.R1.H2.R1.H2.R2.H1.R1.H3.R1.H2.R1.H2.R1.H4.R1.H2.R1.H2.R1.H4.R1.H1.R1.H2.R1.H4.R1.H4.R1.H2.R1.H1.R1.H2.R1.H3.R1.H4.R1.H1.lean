import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 119857237147676) (lf 548871) (lf 548871)) (lf 11879653513) (lf 13490512009) (lf 1990771)) (node (node (lf 114908697043081) (lf 15369355310) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446929) (lf 132506252353741) (lf 3227907)) (node (node (lf 84626873552489231146975240) (lf 13825253454) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691405335) (lf 53332287234073) (lf 3260741)) (node (lf 53330676293661) (lf 139101174472885) (lf 1941733) (lf 3211639))) (node (node (node (lf 11208302727) (lf 14362001438) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 120410416439435) (lf 16309182643)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 50033618214931) (lf 3375389)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719541) (lf 68725987057755) (lf 3162451)) (node (lf 1008894837687255184) (lf 106115557171361) (lf 16175145129) (lf 9663922192))) (node (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 15906513101) (lf 205616325509174)) (node (node (lf 10182981059645553156114) (lf 12885450816) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213615283) (lf 5973385299) (lf 3309863)) (node (node (lf 51131384569883) (lf 16242221170) (lf 51131384569883) (lf 51131384569883)) (lf 7084382990303170461848) (lf 139103322218701) (lf 3408225)) (node (lf 1482915) (lf 598083) (lf 1062978719843958954) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 16107044899) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 62127843434569) (lf 1925307)) (node (node (lf 47832447000599) (lf 14631329882) (lf 47832447000599) (lf 47832447000599)) (lf 7852171285) (lf 5973401683) (lf 3506491)) (node (lf 1318945) (lf 35738222026781) (lf 123709890896033) (lf 3506539)) (node (lf 12282290311) (lf 13893181639) (lf 9298240007368016167116) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 1044949476249747592) (lf 64329148424243)) (node (node (lf 792721505079361672) (lf 138550143057966) (lf 792721505079361672) (lf 792721505079361672)) (lf 106114751783081) (lf 123709085524113) (lf 3350935)) (node (node (lf 84122774184073) (lf 133054732320846) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 50033349713947) (lf 3211591)) (node (lf 53330676293649) (lf 139100905971869) (lf 15637995687) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1875998) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 1679437) (lf 68727329415221)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 133605092925651) (lf 3359007)) (node (node (lf 32437673615379) (lf 138553095848026) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719513) (lf 68725718605853) (lf 3359063)) (node (lf 417827) (lf 106115490054304) (lf 16175145129) (lf 100065222246416))) (node (node (node (lf 614411) (lf 13825064995) (lf 614411) (lf 614411)) (lf 12685025453) (lf 8707854109071898132620) (lf 1999032)) (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 5973385237) (lf 3359023)) (node (node (lf 103914386137229) (lf 133056611369066) (lf 103914386137229) (lf 103914386137229)) (lf 1414163272303001626) (lf 139103053652125) (lf 3539297)) (node (lf 1876141) (lf 1646787) (lf 68726792478797) (lf 10200793112))) (node (node (node (lf 918828892453707914) (lf 16912449571) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745444006) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 1876163) (lf 100615582834835) (lf 100615582834835)) (lf 16443154611) (lf 5839151127) (lf 3326269)) (node (lf 53328528793629) (lf 68723570860061) (lf 15101198496) (lf 3342701)) (node (lf 2751782921) (lf 118211393151111) (lf 1974385) (lf 131951596797976)))) (node (node (node (node (lf 1597579) (lf 1335326) (lf 1597579) (lf 1597579)) (lf 32438747488267) (lf 58829979639883) (lf 16443662563)) (node (node (lf 936845490254913672) (lf 13087719478) (lf 936845490254913672) (lf 936845490254913672)) (lf 132504104607919) (lf 8265082710607389065360) (lf 3383707)) (node (node (lf 101715094446217) (lf 14362124374) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 1558295504352788506) (lf 3195211)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 127558517047462) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 16912449566) (lf 92918464454791) (lf 92918464454791)) (lf 4094009387) (lf 5436448781) (lf 16443662517)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 120410953375891) (lf 3490079)) (node (node (lf 50031738740763) (lf 131956428636256) (lf 50031738740763) (lf 50031738740763)) (lf 12416639129) (lf 123709890978005) (lf 3211609)) (node (lf 1466531) (lf 581699) (lf 1630362445917470762) (lf 13087408144))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 114363102478534) (lf 2072819)) (node (node (lf 954862087519248530) (lf 131954281152576) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 14832804051) (lf 3522863)) (node (node (lf 8117288054694580748428) (lf 138554706460786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107379) (lf 9298154428528259072156) (lf 3342691)) (node (lf 10846928731713944436742) (lf 1876169) (lf 110016824868412175078228012) (lf 100065759117336))) (node (node (node (lf 5301985297) (lf 105564793733166) (lf 5301985297) (lf 5301985297)) (lf 35737416622121) (lf 132505178595533) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 118211594469526) (lf 3440961)) (node (lf 35736342749201) (lf 95509714816837451367415836) (lf 16309379299) (lf 3457393)) (node (lf 7046832169) (lf 1646665) (lf 1657386792259289136) (lf 10940022812)))) (node (node (node (node (lf 73735) (lf 12885426206) (lf 73735) (lf 73735)) (lf 96218878664843) (lf 99740291233316286277107722) (lf 134706483716275)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 50033618231379) (lf 3277077)) (node (node (lf 828750302635278472) (lf 133055269191766) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558569) (lf 990912328639266970) (lf 3359055)) (node (lf 123705863905425) (lf 1441187618913452064) (lf 62129453998121) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 128655343566906) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 8929188018558074372242) (lf 3260709)) (node (node (lf 120407060603019) (lf 15705350250) (lf 120407060603019) (lf 120407060603019)) (lf 106115288604825) (lf 121510733455517) (lf 3490139)) (node (lf 434217) (lf 1630403) (lf 130307900334251) (lf 123154966773776))) (node (node (node (lf 95117487743115) (lf 1335397) (lf 95117487743115) (lf 95117487743115)) (lf 3288719399) (lf 13893189830) (lf 1990891)) (node (node (lf 17044108140551) (lf 13826023502) (lf 17044108140551) (lf 17044108140551)) (lf 3825639445) (lf 14832803989) (lf 3408183)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 1585320401323098144) (lf 3342697)) (node (lf 12282306727) (lf 1630279) (lf 139104396091597) (lf 13087473688))) (node (node (node (lf 5301854215) (lf 117659421818926) (lf 5301854215) (lf 5301854215)) (lf 62125695688721) (lf 114912858284177) (lf 1139544861982818492)) (node (node (lf 963853893275631750) (lf 16913031292) (lf 963853893275631750) (lf 963853893275631750)) (lf 1499191) (lf 53332287348821) (lf 3547567)) (node (lf 35736342732825) (lf 139101174472891) (lf 893029) (lf 3277173)) (node (lf 12416524455) (lf 7047094345) (lf 132506990739632) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 15638077641) (lf 7852679267)) (node (node (lf 114910844559501) (lf 128654538260526) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783085) (lf 123709085556881) (lf 3260675)) (node (node (lf 84628054252200188107210772) (lf 15369617486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437233557518980268054) (lf 12691760790363645214744) (lf 3293509)) (node (lf 35736342700049) (lf 106115557073053) (lf 2007269) (lf 3252619))) (node (node (node (lf 13355786375) (lf 14630469662) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 129206509461643) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 133053121708086) (lf 5570453523) (lf 5570453523)) (lf 7084346957107568115856) (lf 63228026183699) (lf 3391773)) (node (node (lf 32437673631771) (lf 128657491050586) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 53332555816989) (lf 3277139)) (node (lf 1008911880453062808) (lf 106115288670369) (lf 1908937) (lf 9663963152))) (node (node (node (lf 106507) (lf 548899) (lf 106507) (lf 106507)) (lf 12684992683) (lf 14027432077) (lf 16443580601)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 102816619585683) (lf 6241820755) (lf 3326247)) (node (node (lf 85837127663781805736280084) (lf 16912449637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 123709890863261) (lf 3473761)) (node (lf 1417385) (lf 630857) (lf 1941613) (lf 133050571571216))) (node (node (node (lf 112710479126669) (lf 16107462768) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 62128917192783) (lf 1794235)) (node (node (lf 47830836371475) (lf 15033172035) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 5973401671) (lf 3522875)) (node (lf 18144022470681) (lf 68723839311931) (lf 15101296848) (lf 3539307)) (node (lf 6715398561535624495238) (lf 14430052551) (lf 9298240007368016167084) (lf 10201374744)))) (node (node (node (node (lf 1597575) (lf 133051376877596) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 1663051) (lf 7718330451)) (node (node (lf 936836693155217544) (lf 102266795671606) (lf 936836693155217544) (lf 936836693155217544)) (lf 97318524493969) (lf 132505178546321) (lf 3482023)) (node (node (lf 101715094462613) (lf 138552290541646) (lf 101715094462613) (lf 101715094462613)) (lf 100617327796375) (lf 1558296054712647754) (lf 3293511)) (node (lf 88521223381137) (lf 139100905906333) (lf 15235342503) (lf 3187075))) (node (node (node (lf 891803995751907463) (lf 15704342558) (lf 891803995751907463) (lf 891803995751907463)) (lf 8633913991695749628042) (lf 5436448843) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 118211795902611) (lf 3408159)) (node (node (lf 50029859659795) (lf 15033213024) (lf 50029859659795) (lf 50029859659795)) (lf 12953526455) (lf 68725987057749) (lf 3424599)) (node (lf 811043) (lf 106115489988768) (lf 1925227) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 1695823) (lf 16376463544)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 8929043885775664726162) (lf 7852499029) (lf 3408175)) (node (node (lf 121506572181645) (lf 138554169589866) (lf 121506572181645) (lf 121506572181645)) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3162467)) (node (lf 1026919682631073954) (lf 1679555) (lf 68726792478765) (lf 10200834072))) (node (node (node (lf 2080514055) (lf 16912769148) (lf 2080514055) (lf 2080514055)) (lf 1450033) (lf 62128917192777) (lf 1711436585663037532)) (node (node (lf 118207768879251) (lf 15704342595) (lf 118207768879251) (lf 118207768879251)) (lf 12685090997) (lf 12617969311018801217558) (lf 3350935)) (node (lf 18144022437905) (lf 68723839311925) (lf 123709823778976) (lf 3285391)) (node (lf 7046766631) (lf 13893165191) (lf 1657386792527921232) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 11677319198) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 50033081278475) (lf 16443662547)) (node (node (lf 7674638256168252833928) (lf 113261912113206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 8855378520966094717072) (lf 3326217)) (node (node (lf 6789122479188201341064) (lf 15369683030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617260679318) (lf 121510733439179) (lf 3244363)) (node (lf 123705863938193) (lf 1581121) (lf 15570878630) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 11677319203) (lf 110510650499207) (lf 110510650499207)) (lf 3020251149) (lf 7315628109) (lf 16980549845)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 133605092909203) (lf 3522847)) (node (node (lf 102814874558611) (lf 133055940280416) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 123709890977997) (lf 3359067)) (node (lf 1859747) (lf 614467) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 114363102478534) (lf 2072811)) (node (node (lf 1237015) (lf 133053792796736) (lf 1237015) (lf 1237015)) (lf 3557187605) (lf 16443416787) (lf 3162419)) (node (lf 8117414157133615939732) (lf 12685107371) (lf 1843297) (lf 3178857)) (node (lf 100617059377319) (lf 1745101) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 3154370571) (lf 11677491246) (lf 3154370571) (lf 3154370571)) (lf 62125695688745) (lf 114912858316945) (lf 16980549853)) (node (node (lf 118209782145171) (lf 16241279043) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 14430126230) (lf 3473729)) (node (lf 53328528793617) (lf 106115557187765) (lf 8929278099347788546210) (lf 3482023)) (node (lf 7046897705) (lf 5973286983) (lf 132507057660081) (lf 95667980976156)))) (node (node (node (node (lf 188423) (lf 548894) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 129206509478091) (lf 134706483585203)) (node (node (lf 3422724115) (lf 12214640694) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 47834460741651) (lf 3211543)) (node (node (lf 828750302635262088) (lf 138552827412566) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953558553) (lf 1810525) (lf 3408207)) (node (lf 123708011454617) (lf 1441187618913386528) (lf 1621353596925313064) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 15906480331) (lf 942167)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617462112403) (lf 8929206032956583854226) (lf 3309861)) (node (node (lf 981886983818403986) (lf 16107044965) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 121510733389981) (lf 3539291)) (node (lf 10773348927599370633250) (lf 1663171) (lf 15906726091) (lf 9664503824))) (node (node (node (lf 112709673787531) (lf 1876131) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899417126) (lf 1712209) (lf 1990875)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 16443416725) (lf 3359035)) (node (lf 2214846491) (lf 1548349) (lf 1585320401323032608) (lf 3359083)) (node (lf 100617059360903) (lf 12027628456416746422278) (lf 139104396091565) (lf 113259898847256))) (node (node (node (lf 5301985311) (lf 119858445107246) (lf 5301985311) (lf 5301985311)) (lf 62126769446957) (lf 132506252353743) (lf 3162371)) (node (node (lf 963870385950048390) (lf 117661569302606) (lf 963870385950048390) (lf 963870385950048390)) (lf 3825655859) (lf 53332287348809) (lf 3178821)) (node (lf 53328528777241) (lf 103916399665309) (lf 958565) (lf 3309941)) (node (lf 11342766217) (lf 7047159881) (lf 132506990543024) (lf 13087506460))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 14027399305) (lf 7852679251)) (node (node (lf 114910844559497) (lf 131953073193006) (lf 114910844559497) (lf 114910844559497)) (lf 97318524526737) (lf 132505178579089) (lf 3293443)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 1794139) (lf 3342661)) (node (lf 53328528744465) (lf 139101174472877) (lf 15638225095) (lf 3309943))) (node (node (node (lf 11208417415) (lf 15033171998) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 8634004080183119200394) (lf 2007157)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 102158438002440724053245970) (lf 3490077)) (node (node (lf 50029859676187) (lf 131956025983066) (lf 50029859676187) (lf 50029859676187)) (lf 12416639157) (lf 68725718605909) (lf 3293523)) (node (lf 319523) (lf 869298094524989600) (lf 1908905) (lf 10939924496))) (node (node (node (lf 221195) (lf 1335363) (lf 221195) (lf 221195)) (lf 11611234445) (lf 15906611405) (lf 1999080)) (node (node (lf 117108257235091) (lf 113262583201856) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 7852433491) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064422427) (lf 139103322218653) (lf 3490145)) (node (lf 1482921) (lf 696393) (lf 68727060930667) (lf 138548129792016))) (node (node (node (lf 112711552868493) (lf 16241279011) (lf 112711552868493) (lf 112711552868493)) (lf 11812593834) (lf 53331750412305) (lf 1135040162709586106)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 5973401623) (lf 3277117)) (node (lf 18144022470673) (lf 68723570860085) (lf 15101296800) (lf 3244397)) (node (lf 1384489) (lf 118210990497927) (lf 8855504637150434525356) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 50033081294923) (lf 7718330419)) (node (node (lf 936845489248239752) (lf 105565330604086) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 132506252353681) (lf 3514795)) (node (node (lf 101715631349911) (lf 119861129461846) (lf 101715631349911) (lf 101715631349911)) (lf 101167352135846) (lf 1558296054712647706) (lf 3342663)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 15571108038) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 16107044894) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 6241755211) (lf 16980549875)) (node (node (lf 14161191059) (lf 113262180548666) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 133605361361107) (lf 3440927)) (node (node (lf 32437673615371) (lf 15369764960) (lf 32437673615371) (lf 32437673615371)) (lf 101717107875993) (lf 68725987057741) (lf 3473751)) (node (lf 1368227) (lf 106115221553312) (lf 59930564976683) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 5436465227) (lf 1900728)) (node (node (lf 810733705035423890) (lf 15369502784) (lf 810733705035423890) (lf 810733705035423890)) (lf 8929061900174174208146) (lf 6241820693) (lf 3457327)) (node (node (lf 121508719730837) (lf 133057014022256) (lf 121508719730837) (lf 121508719730837)) (lf 1414162721943142426) (lf 9298167940976811344028) (lf 3195235)) (node (lf 1368103) (lf 1679561) (lf 68727060930637) (lf 10939990040))) (node (node (node (lf 3154370577) (lf 100067235512366) (lf 3154370577) (lf 3154370577)) (lf 35737416622125) (lf 62128917192721) (lf 1711436585663037500)) (node (node (lf 100615582834823) (lf 15705071722) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 118211661586583) (lf 3375425)) (node (lf 35736342749209) (lf 68723839311917) (lf 1859683) (lf 3375473)) (node (lf 3825606697) (lf 14430036103) (lf 1657386792527921200) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 12214255646) (lf 1597587) (lf 1597587)) (lf 90068884532266470469812234) (lf 99739700883462732043010058) (lf 16443662515)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 8855446076609772716176) (lf 3244303)) (node (node (lf 720660063086346376) (lf 128657222615126) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 121510733439131) (lf 3293515)) (node (lf 123708011454621) (lf 35738221944865) (lf 15168225446) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 11678277678) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 6241755149) (lf 16980549813)) (node (node (lf 12013756563) (lf 12483076154) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 8929206034056162730178) (lf 3178789)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 12953526453) (lf 139103322218715) (lf 3391835)) (node (lf 368675) (lf 680003) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 909820593553113227) (lf 15033172003) (lf 909820593553113227) (lf 909820593553113227)) (lf 8707709976289488486540) (lf 13960339658) (lf 2072795)) (node (node (lf 17044108140563) (lf 138551351017536) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 14295916693) (lf 3309875)) (node (lf 8117414157133615939724) (lf 12550824107) (lf 53332287299617) (lf 3211625)) (node (lf 96218610196615) (lf 1876173) (lf 132507057873101) (lf 105563317338136))) (node (node (node (lf 5301854219) (lf 13087653934) (lf 5301854219) (lf 5301854219)) (lf 35737416622097) (lf 123709085573321) (lf 16980549821)) (node (node (lf 118209782145159) (lf 16241942642) (lf 118209782145159) (lf 118209782145159)) (lf 16443154581) (lf 14430027926) (lf 3506497)) (node (lf 53330676293663) (lf 106115557187757) (lf 827491) (lf 3506545)) (node (lf 7046766601) (lf 7047028807) (lf 132506789224625) (lf 100066027552796)))) (node (node (node (node (lf 319495) (lf 1597470) (lf 319495) (lf 319495)) (lf 102815948431499) (lf 113813212455051) (lf 16309313747)) (node (node (lf 3422740499) (lf 15369420854) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 63228026200147) (lf 3424537)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 53332555817045) (lf 3457359)) (node (lf 123708011454609) (lf 1441187618644951072) (lf 1974505) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234829) (lf 13758980237) (lf 942135)) (node (node (lf 1220629) (lf 133053390143546) (lf 1220629) (lf 1220629)) (lf 133602945179827) (lf 8929206034056095482002) (lf 3326245)) (node (node (lf 981886983818403978) (lf 16108003440) (lf 981886983818403978) (lf 981886983818403978)) (lf 12953526425) (lf 139103322218709) (lf 3318163)) (node (lf 1384611) (lf 1728707) (lf 15772442827) (lf 15369109520))) (node (node (node (lf 95118293049483) (lf 15704342563) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510375) (lf 53331750412365) (lf 1990843)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 1098999269653364884) (lf 3391803)) (node (lf 2080595991) (lf 35738222026805) (lf 1585320401054597152) (lf 3391851)) (node (lf 12282355879) (lf 12027664485213765386246) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 9961593097067841011718) (lf 123156980039726) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 62125695672337) (lf 123709085573265) (lf 3187075)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 3825655831) (lf 53332287348761) (lf 3195205)) (node (lf 35736342732817) (lf 103916399599773) (lf 1876195) (lf 3342709)) (node (lf 15637749927) (lf 14027399367) (lf 132506722107568) (lf 113260167282716))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 15638012041) (lf 7852679219)) (node (node (lf 114910844690577) (lf 133052584837166) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849709) (lf 132506252353737) (lf 3326211)) (node (node (lf 84628054252200188107194376) (lf 131955220676686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107957911) (lf 51133398278171) (lf 3162439)) (node (lf 53330676293657) (lf 139101174472861) (lf 15638225063) (lf 3342711))) (node (node (node (lf 13355901063) (lf 827422) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 8634058123378647646346) (lf 68727329415253)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 120410953392339) (lf 3522845)) (node (node (lf 50031738724379) (lf 133055537627226) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 51133398229021) (lf 3342675)) (node (lf 352291) (lf 106115490054320) (lf 16175145161) (lf 95667175669776))) (node (node (node (lf 352267) (lf 1597603) (lf 352267) (lf 352267)) (lf 15906218155) (lf 14832738445) (lf 16376463544)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (lf 133602945163411) (lf 7852466261) (lf 3375405)) (node (node (lf 103914386186389) (lf 131957099724906) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001642) (lf 139103053717661) (lf 3514795)) (node (lf 1482925) (lf 11953940565911115726914) (lf 62129722712141) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 16241680498) (lf 112711552966797) (lf 112711552966797)) (lf 11812593830) (lf 62127843434513) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 1597541) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12148170901) (lf 5839151175) (lf 3309885)) (node (lf 35736342749213) (lf 68723570860077) (lf 123709823778976) (lf 3309933)) (node (lf 3825541159) (lf 14430101703) (lf 9298226494919463764140) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 286750) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 58829979623499) (lf 7718199347)) (node (node (lf 936845490254913676) (lf 12214362166) (lf 936845490254913676) (lf 936845490254913676)) (lf 106114751783057) (lf 8855446076609906966728) (lf 3547567)) (node (node (lf 101715094462601) (lf 123159664394326) (lf 101715094462601) (lf 101715094462601)) (lf 101167352135830) (lf 1558296054712582170) (lf 3162443)) (node (lf 123705863938201) (lf 9298023808194401697964) (lf 15571108006) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 16241279006) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 7315497035) (lf 16443662549)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 133605361377491) (lf 3473695)) (node (node (lf 50029859659787) (lf 128657893703776) (lf 50029859659787) (lf 50029859659787)) (lf 12416639145) (lf 68725987057693) (lf 3539287)) (node (lf 1400995) (lf 1597507) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 1504246261309063238) (lf 16376463544)) (node (node (lf 954862087250813074) (lf 128655746220096) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 7852433429) (lf 3506479)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648939) (lf 9298167940976811278492) (lf 3309923)) (node (lf 30239724216359) (lf 1745097) (lf 68727060930605) (lf 95667712540696))) (node (node (node (lf 5301854225) (lf 102266258800686) (lf 5301854225) (lf 5301854225)) (lf 62125695688749) (lf 123709085573325) (lf 1711436585662906428)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 14430126278) (lf 3408193)) (node (lf 53328528793625) (lf 68723839311901) (lf 13060808269526108487714) (lf 3408241)) (node (lf 3288670217) (lf 7896134315035445444742) (lf 1657386792527724592) (lf 10469228572)))) (node (node (node (node (lf 873787397950750854) (lf 12482723870) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082665643) (lf 99740291179273090748661770) (lf 134706483716307)) (node (node (lf 1543675923) (lf 119858981978166) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 1728595) (lf 3424531)) (node (node (lf 828750302635278484) (lf 131955757547606) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953558581) (lf 14698569931) (lf 3342667)) (node (lf 106113677861009) (lf 1441187618913452080) (lf 1908841) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 12214255651) (lf 110511187370119) (lf 110511187370119)) (lf 3288702989) (lf 14027432139) (lf 16443416757)) (node (node (lf 14161240211) (lf 15369453626) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 8043744303020015894674) (lf 3195173)) (node (node (lf 102814874558603) (lf 15704342629) (lf 102814874558603) (lf 102814874558603)) (lf 12416622745) (lf 123709890977949) (lf 3473755)) (node (lf 368681) (lf 811075) (lf 15906726115) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 15033720928) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 13960339654) (lf 2072763)) (node (node (lf 47830433718291) (lf 13825065027) (lf 47830433718291) (lf 47830433718291)) (lf 4094107701) (lf 16443482325) (lf 3326259)) (node (lf 8117414155484147122316) (lf 12550824091) (lf 1585320401323098192) (lf 3309929)) (node (lf 11745435815) (lf 1026937276964864194) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 3154370567) (lf 113261375242286) (lf 3154370567) (lf 3154370567)) (lf 62126769446959) (lf 132505178595529) (lf 139104664527037)) (node (node (lf 819738705199775878) (lf 16912449603) (lf 819738705199775878) (lf 819738705199775878)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3522881)) (node (lf 18143888220177) (lf 106115557187741) (lf 860261) (lf 3539313)) (node (lf 11879653543) (lf 5973352521) (lf 132506990739664) (lf 102265050841116)))) (node (node (node (node (lf 581639) (lf 13825064990) (lf 581639) (lf 581639)) (lf 129204227498123) (lf 129207314800843) (lf 16309313715)) (node (node (lf 3422773267) (lf 128655075131446) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 63228026216531) (lf 3522841)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 53332555817037) (lf 3539279)) (node (lf 864779649611399312) (lf 106115557171377) (lf 16175145161) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 12885426211) (lf 900812294652502150) (lf 900812294652502150)) (lf 90673421238059478307651596) (lf 14832771277) (lf 712759)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 102816485367955) (lf 1744981) (lf 3162407)) (node (node (lf 981886983751221386) (lf 16241279077) (lf 981886983751221386) (lf 981886983751221386)) (lf 12416524441) (lf 123709890928797) (lf 3375457)) (node (lf 1417379) (lf 1859779) (lf 15772442795) (lf 128652524994576))) (node (node (node (lf 112710479093899) (lf 15704809578) (lf 112710479093899) (lf 112710479093899)) (lf 96768768688294) (lf 62127843434573) (lf 1925339)) (node (node (lf 47830433718279) (lf 14630469699) (lf 47830433718279) (lf 47830433718279)) (lf 7852236853) (lf 1761367) (lf 3473723)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 12986944727638820388896) (lf 3457387)) (node (lf 11745419399) (lf 118211393167559) (lf 139104127393965) (lf 119856968712216))) (node (node (node (lf 1187857) (lf 11677769774) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 132505178595473) (lf 3195139)) (node (node (lf 48932092846103) (lf 123159127523406) (lf 48932092846103) (lf 48932092846103)) (lf 3691405351) (lf 53332287332377) (lf 3227973)) (node (lf 53328528777233) (lf 106115557138589) (lf 1908965) (lf 3162487)) (node (lf 12416589993) (lf 15638012103) (lf 1085497268139327664) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17424a9c4af09dd 0xa0443849558af2 0x9dc3d6495784f2 0x113a4abc9570f4e) (w 0x116c22a495988c6 0x11641fe845492b7 0x257e3cd86a892bb 0x258e0af89618dda)) (q (w 0x57a4b2c79b0dd9 0x11cc22a49678262 0x1bde34786f692d3 0x4c4459496b873a) (w 0x25be3cd86c892db 0x1cfa4b8c1750ab9 0x1e6c36d497392be 0x1e824bac73f0db7))) (q (q (w 0x1aea4bbc82d08da 0x25e60dd87030e7a 0xc3a364c9650d91 0x10dc22b497b862a) (w 0x25fe3cd876c92fb 0x2606239847907ad 0x1aca4c1c41d07ad 0x1e0c3b246b38d1e)) (q (w 0x17461e385d10dfe 0xe7237fc22304d1 0x148c404476584ee 0xd844044985924a) (w 0x2626069830e930f 0x262e23681850ab9 0x1ee24c6c42108b1 0x24324c7c17502e2)))) (q (q (q (w 0x1e2c369499187ce 0x1b4e0dd82b70d6a 0xfa4c9c363072d 0xa1c13240218042) (w 0x265e17182c8932b 0xd1c4ccc6db0dd9 0x266e0ba83630732 0x1c024cec1dd0b1d)) (q (w 0x1a661e386990ed6 0x267e3c887930e81 0x268646e884f002d 0x1d124d1c6910f1d) (w 0x269e37a89a58e8e 0x1dcc38e49a98ab6 0x160c19e864e8e3b 0xa741d6464f8afe))) (q (q (w 0x26b624385689357 0x156a4d1c9a30d51 0x1e4c37749af92e6 0x1e6c39949b18f22) (w 0x1b824dac73f1367 0x1e4c36e49b78d1a 0x1ce24dcc6ab0dbb 0x214c00b49b7936e)) (q (w 0x26cc3c7485391c2 0x21ac47c80169377 0x230c4208016937b 0x215c47280169083) (w 0x22ac41e801690af 0x14f423a83d6907b 0x26fe2b285690a82 0xf5a4e0c3e708a1))))) (q (q (q (q (w 0x9822a0c5410a7a 0x269c1cd49c383ba 0x1b3634586cc938b 0x4ee09e800d0275) (w 0x5a09ec46f07ad 0x1caa42dc3d710b6 0x1e6c394472b8f12 0x1aa64bf86a88e53)) (q (w 0x271e463863f1119 0x272640a863f1041 0x20e64488839002d 0x992368c68f0da1) (w 0xa0c1d549cb8432 0x22924e7c385139b 0x77418949d18c7e 0x2756394873e93a7))) (q (q (w 0x1ac23c8c7930f21 0x1d142ad46b18d1a 0x213c0e5468d8d1a 0x1bec1e3484f9226) (w 0x251443581ca93af 0x6ec34486bc90d7 0xf1c16c89788d13 0x1af6316864885b3)) (q (w 0xc4a4bcc4b109e5 0x13da4ecc1ad0362 0x234a4edc3b9077a 0xe9a4eec8c70c76) (w 0x1b7436c49df8522 0x27860ee82668db3 0x1e6c38c49e38522 0x279e3c9873493cb)))) (q (q (q (w 0x115a4f4c59d129d 0xf7c22b49eb87ce 0x27be24f850c93db 0x245a4f8c62d0c89) (w 0xc5432449f38b3a 0xbcc10181ca93eb 0x27de12486490c9a 0xc324fcc2970755)) (q (w 0x193c4fb81ad0362 0xca40cd83a9075a 0x13640a680d08c9f 0x1520a6c0a705e2) (w 0xbc621c85330276 0x14c4fbc1dd04d1 0x20324fec45513f7 0x22f24ffc36306c2))) (q (q (w 0x2222500c80b06c2 0x1652501c7f306de 0x2802502c3b9077e 0x27fc3ff86510c76) (w 0x5a503c3610686 0x5a41ac83510ea 0x5a4ecc9db13b2 0x992425c8d91096)) (q (w 0xe2c0ab4a098442 0x17742fb4a0b8a92 0x283e25584f2941b 0x284617486150599) (w 0x284e2bf85830c8d 0x285607482c3061d 0x247250bc68b0ee1 0x286640189350a52)))))) (q (q (q (q (q (w 0x286e1e783d30929 0xd2a3adc79b0eb5 0xe7250ec3690426 0x9ac1334a1f84ea) (w 0x288e2e185f89443 0xa8a512c4a709e1 0x26c41cc42a383fe 0x10261038408944f)) (q (w 0x179a514c2eb0721 0x85c1324a2b8b02 0xe644cc8348945b 0x28c63c5867a945f) (w 0x28ce0dd80030d6a 0x19ee33e867b0005 0x115a33ec7910edd 0x1b3412d4a35804e))) (q (q (w 0x8a61208228946f 0xd2a51cc9990731 0xe441d34a3b9332 0x28fe23b83d6947b) (w 0x19c2347c68f0dc5 0x1b6c3c746e38b86 0x290e21184589483 0x1c62522c41f08b1)) (q (w 0x1a2c379471992fe 0x25fe10682688d17 0x1dc2523c22304c9 0x3ac278468b8d16) (w 0x292603687b88ee3 0x1b7c525c7730ebd 0x293e1268264949b 0x2946121824904c9)))) (q (q (q (w 0x16ca529c2b30691 0x29341a54a558426 0x1e4c3ae4a4d8b66 0x295e14d80888ebb) (w 0x1c822f9c5f30bc9 0x1c3a390c6fb0f16 0x105437d870f8f16 0x11ec2b14a59878e)) (q (w 0x221413a87c094b7 0x297e12b827714bb 0x19c252ec95714b9 0x165c3224a618b8a) (w 0x29961f0845694c7 0x17ba533c3df09e9 0xf9c22c4a698b8a 0x29b629983d694d7))) (q (q (w 0xaaa537c3690ff1 0x13441eb4a71838e 0x1934177863894e7 0x14c45364a758c8a) (w 0xaa40e182a694db 0xaa60288454854f 0x29de2cb86250c89 0xc5453cc5970c99)) (q (w 0x29f6112826894f7 0x5a09ec4750279 0xeaa3e6c7d90f9a 0x19c253fc3ad05d6) (w 0x1bea348c6910f1e 0x28c61e380031462 0x2a0615782b11465 0x2a0e02e8383029d))))) (q (q (q (q (w 0x2a1627984d10ac9 0xf5a0dec1bd002d 0x160c53a4a87890e 0x10fc2b24a898c8a) (w 0x9241d44a8b8ad2 0x27142ac4a8d875a 0x15341e9854e938b 0x153e236855c8a9b)) (q (w 0x1dd2547c05108b1 0x12bc2794a918e8e 0x191410386489527 0x10fc223808c952b) (w 0x2a661478264952f 0x57c54dc9730ab1 0x2a7e06e815e953b 0x28c2550c7930d55))) (q (q (w 0x164a206c40d0826 0xd2a209c40307fa 0x48c54f8aa39372 0x2a9e1b78398954b) (w 0x158c2b281930925 0x179a554c3d3079e 0x1a4439945e7888a 0x1372555c50b0d23)) (q (w 0xa742fc4aad89da 0x2ac62e285ae955f 0x2ace0118401007d 0xea255ac59d0bf9) (w 0x2a8439a4ab7831a 0x4c428789670e6b 0x128424c8a309543 0x2a1e2408a868943)))) (q (q (q (w 0x2ae620881250a1d 0x17f42fb824d0bcd 0x1d7c3b987368bcf 0x1dce4b9855c8ebf) (w 0x188a55dc12302bd 0x1f1a55ec6450b0a 0x13da55fc79d02ca 0x14842874ac187ce)) (q (w 0x2b1620584549587 0x2b1e28689b50ab1 0x105c34386eb0e2d 0x2a443a247178006) (w 0x2a4603787a68e8b 0x17aa3b9c77302bd 0x16842c74ac988c6 0x5bc3e74acb83b2))) (q (q (w 0x1c1638283c6959b 0x15a2567c9b10ce1 0x1bc4094ad18332 0x25cc0af4ad38f4e) (w 0x2b5623d845692e7 0x2b5e277802709e5 0xd2256cc3310c91 0x115443b4adb86d2)) (q (w 0x17ac3a2855695bb 0x2b8638c85ea95bf 0xe9a571c46312b2 0xcbc3264ae5853a) (w 0x2ba623185ee95cf 0x158a575c9b50ab5 0x1bea222c4450882 0x1bee1e3874b0f16))))))) (q (q (q (q (q (q (w 0x1932576c3270619 0x2bbe2d2858f03f2 0x163a578c1751025 0x2bd62d28af383b2) (w 0x2bde2f5867d0cd5 0x16342c7802907dd 0x2bee1f5859495f3 0x115257ec59d0c89)) (q (w 0x134c3224aff8846 0x2c0e22d8ac49603 0x204a582c73f0ab5 0x4c41a64acd959a) (w 0x2c262418ad2960f 0xf1a585c1310a1d 0x1c841e347038e06 0x1ce63a387388e43))) (q (q (w 0x1cca4bac9750699 0x13724b2c39912ca 0xf9c2774b0d8196 0x2c46520866e961f) (w 0x1e9a589c59d0bed 0x1bc58ac871033a 0x1e6c3c7866f1406 0x1fcc092850d0e66)) (q (w 0xcac32447339112 0x860fd80208f37 0x78a166c1b10599 0xef425b41e3835a) (w 0x18e62c18638896f 0xfba2b9c1b30ae5 0x6c416543ef8772 0x12ee1de84ba8597)))) (q (q (q (w 0x12d2113c1af044d 0xef425c44b5877a 0x12f61de84bc8973 0x8aa164c1b10591) (w 0xeec213422b835e 0x17962c085e4884f 0x1782212c3bb0849 0x16042f145e18b02)) (q (w 0x265e0d889968bc7 0x2972508c1b11421 0x6bc1144a5d8726 0xf761d883dc8453) (w 0x105a20cc3b30831 0xecc20a44178766 0x8560d38214882b 0x18aa2cdc5770b35))) (q (q (w 0x6a415b462b8af6 0x12961da84a4856f 0xf6a0e8c1a503a1 0x6ac2b743db8762) (w 0x15be0758a0e8357 0x17ca505c0671415 0x6a436945f38b02 0x2aa629f8aa88da7)) (q (w 0xbc238bc3b30e2d 0xecc20642f18a86 0x12861da84a0881b 0xa342c6850005) (w 0x19fc00146878d0e 0x1a0634080028cff 0x292001c6830005 0x1ad40dd40a58d2e))))) (q (q (q (q (w 0x1a5e35b81ba8d07 0x6ea35ac6b90375 0x1b1c11f41bb8d76 0x1ade37e83c6847f) (w 0x19021e3c701078d 0x1e1432046b98f02 0x1b1e3c386408d77 0x1a8a320c77f0c81)) (q (w 0x1e2434e46a38f26 0x2963c480a48d3b 0x1a7a352c7470d49 0x1be4353469f8df2) (w 0x1be63c5874a8d4f 0x1afa37ec78b0e0d 0x1e2c36246bf8f16 0x19063c586408d8b))) (q (q (w 0x1c42380c78d0e99 0x1e3433f47078f1a 0x1a5e3c686968cff 0x1a0235bc78d0d6d) (w 0x1dac00146818f06 0x1ad63b586b48007 0x1c2a1e3c76b078d 0x1cf438a470b8e7a)) (q (w 0x1c5639e87248e23 0x1c0a342c73d0d09 0x1bac34947038e7a 0x1b0e37586c28d27) (w 0x1ba236bc6eb0dad 0x1bac34346e98dd6 0x6b60d680168d0f 0x5a0e0c1c1002d)))) (q (q (q (w 0x6bc00b41b38366 0x6c60d88016835f 0x5a0dfc1bf002d 0x216400b46eb908a) (w 0x1cf640880168e4b 0x5a3a3c867002d 0x1fc400b474b90c6 0x1dae42f80168e9b)) (q (w 0x72a00bc7a5002d 0x3c0e540098012 0x4e00981ca801f 0x6aa0e5c8470395) (w 0x15ca0d5c575076e 0xefc0d945738afa 0x15d61d786ea8367 0x72a375c8e70e49))) (q (q (w 0x11042f941cb91d2 0x1c9640e873c8be7 0x1d2a39ec8f50e8d 0x1fec3a6474791e2) (w 0x1d36476876a8e97 0xbc200bc7b1002d 0x58c55242f1888e 0x1dfe21c85628ed7)) (q (w 0xd223c0c9e70e35 0x49c56d47838dba 0x1e1e18389968f0b 0x1e2600780090361) (w 0x17ba3c5c3610731 0x2b4a3c6c39b0d16 0x1a1436a4793833a 0x73418847a5856e)))))) (q (q (q (q (q (w 0x1e0e3c186aa8fe3 0x28aa408cac50a1d 0x21162fb85fd049a 0x116c23e89570bdd) (w 0x21661b68688908f 0x49c33889bb0a1d 0x1fca42fc3690a52 0x22142e2885f1552)) (q (w 0x21ec43b841110de 0x197432888890cb6 0x220c43a888107ae 0x37455048638cb2) (w 0x1fcc40987cf0a52 0x219e0b081950336 0xeaa473c62f15f9 0x239c43148e98706))) (q (q (w 0x218e43a888107ae 0x1924228832b108d 0x18fc156886d157a 0x1e543478a170f0a) (w 0x22142e286710f32 0x102c587887906d2 0x135c28d88e71106 0x14fc3f9888909a2)) (q (w 0x9ac1cd8870954b 0x15a42fd816110ce 0x1cec44286f708f6 0x217c28785c30b8a) (w 0xda40938879154a 0x14fc26887f3161e 0x219e44488830a36 0x49c54f89a30ce1)))) (q (q (q (w 0x204c3e783690a52 0x5840ca819b0fe6 0xd8c345839a954b 0x21c44ab8847157b) (w 0x12a45874ac588fa 0x2b14552887915b7 0x296c0b088850b8a 0x220c43385630aca)) (q (w 0xf5c32c88631112 0x21bc32888751102 0x218e32d887b0cba 0x17ba433c5291571) (w 0x10e422a4aa5942e 0x1bc1b78b14962f 0x2ae44d9878f0ce2 0x146c54585c51026))) (q (q (w 0x158a58ac5430fe6 0x1a4455c4b199612 0x199c3f98a030a52 0x280e567839a8d23) (w 0x159a58dc1e10621 0x2c762a184830326 0x21c258fc67d0cd9 0x2b72348c8130d22)) (q (w 0x1b4a56ec40b0822 0x1a1c3934b2183da 0x4c00488348e4f 0x2b4c43b4b23801e) (w 0x218c241846f164b 0x2ca60928a9e964f 0x204a56ecadd1105 0x16742f34b2b8262))))) (q (q (q (q (w 0x25ee156897a965b 0x17f42e1826b1405 0x217a501c59d0bee 0x2cb43f988850b8a) (w 0x222444188810a86 0x21bc5938add0ac6 0x218c32c86510cba 0x3cc07a883490c7)) (q (w 0x2c9e32d887a95bb 0xd6c1d5486390c6 0x1032598c26b165f 0xf64227440d8946) (w 0x2cd637b83989667 0x143259bc9bb0a19 0x10445554b398e72 0x18ec43c4b3b8b8a))) (q (q (w 0x2cfe39a850c967b 0xda40938b370cdd 0x218c59e8886966f 0x1e14304850c9683) (w 0x25841cc4b438cde 0x21c40bc8b4582be 0xcc419588130f9e 0xda4093863d10da)) (q (w 0x2d1e069831510de 0x1c662f58719089d 0x1e9c348c19d0d21 0x1c6422d84670ad2) (w 0x198444185c50822 0x22145878877168e 0x19243f98863110e 0xf6427986450b2e)))) (q (q (q (w 0x13445a08afd09de 0x21ec29f853d1112 0x22041eb84d70a62 0xab44c44b4190ea) (w 0x2d1e38187569313 0x2cda5a4c19315a5 0x9241524b378a52 0x19b25a5c3ad0752)) (q (w 0x17142f54b4d8f22 0x18145888784969f 0x1e125a8c5290c1e 0x1434303873b0d1e) (w 0x1a42399cb510e66 0x22142498aa90b8a 0xf5c5a0856310ee 0x13ca348c8751102))) (q (q (w 0x1ccc4374b53892e 0x14a4092836f0cc2 0x1fcc441881310e2 0x124c5548691033a) (w 0x158c43b8863110e 0x21d444083d70aca 0x2c92348c6671682 0x2d042b18691091a)) (q (w 0x1cce31286488d23 0xc242794b25862a 0x19345abc58f16ab 0xd24307851096b3) (w 0xe6437686db1366 0x204c438812506c2 0x124c554819d0fe6 0x158c0b08863110e)))))))) (q (q (q (q (q (q (q (w 0x195c4378b410aca 0x21dc32988830822 0x22243198649062a 0x21d444083d70d22) (w 0x1a44444863315fa 0x1a4643a888107ae 0x14a42cb862515ed 0xcac3f9864d0c92)) (q (w 0xcac3994b5b832a 0x2d444368b3716bb 0x6543f983690c7a 0x165c5808b0e96bf) (w 0x285c31d85f110f2 0x255c1b1839b0de6 0x2c060b08b5f10e2 0x2d0e29481271685))) (q (q (w 0x21b2580cb011109 0x2d6e5ad8b618c7a 0x19245b1c4d3161d 0x18ec18a887916cb) (w 0x211c3bb86f7073a 0x17145ad887112ae 0x2c0443786611106 0x221423e845b02c2)) (q (w 0x2c061958b60908f 0x2d6e1ce868b0be1 0x165c580887112ae 0x18cc3248645062a) (w 0x11f444288471112 0x218c443869114b6 0x158c22d856502c2 0x21d444083d71682)))) (q (q (q (w 0xd24303866c8d23 0x57c35586dd0f22 0x21e425384f301a6 0x21c4091836f0c76) (w 0x17140ce87f31026 0x221c44284931552 0x21bc0b0856310c6 0x22041eb85650cc6)) (q (w 0x19544448b4110ea 0x1a4443d865f1106 0x129c2ce8b58908f 0x18f431d886d10f2) (w 0x22041eb8887108e 0x1a4443d865f0ae6 0x17aa423c87510c6 0xda42cb8625163e))) (q (q (w 0x2c043f9864d0c92 0x22142e28ac5032a 0x21bc444884714b6 0x197c33186551106) (w 0x58422d869110f6 0x218c44385650ac6 0x14a428646919682 0xca455b4847824a)) (q (w 0x2c060b78812958b 0x1292591c8811645 0x7c1ee47218e42 0x1c325acc9591683) (w 0x128c022801f0d0e 0x142c287895916b2 0x151c2a483d696b3 0x152610481188a8f))))) (q (q (q (q (w 0x2c8a5a0cb41089d 0x17143354b618532 0xf6424b84ee96cf 0x12ea5b5c50b16d3) (w 0x2db627a84ef0166 0x2dbe1f1859f0b19 0x78a5b8c4970a19 0x16325b9c02501e2)) (q (w 0x2842524b7587c6 0xffc1fe85f696ef 0x129438a874e96f3 0x142c2d780a10356) (w 0x1e3c4d9875b1586 0xe7443847158cd6 0x142a5bdc26b0542 0x1e9a5bbcac316ee))) (q (q (w 0x155423285fb16f6 0x1bdc38e8b4108b6 0x1c8c5bb873b0e6e 0x172435b83c70e12) (w 0x1044439887f0e2a 0x155615085fc878f 0x1c2425283c51681 0x284001867f0e46)) (q (w 0x143c2858045003e 0x1cfc4f289b3089e 0x3c427a401f8aae 0x2dde0c883aa8b93) (w 0x10625bdc37f001d 0x1d6220cc44f0092 0xe41054b7d8d12 0x16541ff858e96ff)))) (q (q (q (w 0x34c359815e9703 0x2e161f684f49707 0x15425c3c9af02bd 0x46a5a4c5631692) (w 0x5361d48119029a 0x158c24384810d21 0xf3c1fe8b6c8903 0xf3c1f18b6c890f)) (q (w 0x2e2e2cf88449713 0x34c5a94b8d879a 0x2b4e2448ad2971f 0x14325c8c2c50619) (w 0x2cfc0af4b93971e 0x288e1358a22967f 0xf5a5cac3150731 0x221a29cc53b0a72))) (q (q (w 0x1894323453b8c76 0x1e441cc866f062a 0x156c3a487410dee 0x280e2ce8a0308b6) (w 0xe9a5a3cb470b35 0x93c0474b978656 0x2e6e4cf86709733 0x2e7629783690ab6)) (q (w 0x163c2c6802903c5 0xc4417182cc973f 0xf8c27a4ba18626 0x2e9618a839c9747) (w 0x17dc0ff8b610921 0x169c1eb4b618bf2 0x2ea62d1858c974f 0x2e125bac5a316e9)))))) (q (q (q (q (q (w 0x197c43d4bab81ea 0x2e9637b8ba4975b 0x29d25d7c33d0759 0x167457e8bb189ae) (w 0xf3c2d38a749767 0x17562ea85f6976b 0xea25dbc5a314e9 0xcf43264bb9867a)) (q (w 0x2e7c2538b549777 0x29d457c864d0b1e 0x2ef62ce8bb515de 0x21c41d481911521) (w 0x1894336835b06c6 0x2a463b787910c92 0x21c45dfc3630731 0x1bdc54883150656))) (q (q (w 0x1d5c2cd4a918eee 0xfec0f88b469783 0x21bc54885eb0bde 0x14ac29687f30cc6) (w 0x21fc2ad855d0a5e 0x118c31e886d10e6 0xc42548c8871112 0x19345a3c4f50b12)) (q (w 0x2f161988bc381e2 0x2d5a5e3c16f0f9e 0x165c53a864d094e 0x2a443a18a170bd6) (w 0x21e431e886d178e 0x2ef444284630c76 0x221c43a88810896 0x21d45de88850b8a)))) (q (q (q (w 0x2a46444844b1102 0x2a425abc3630735 0x21ec44188750ae6 0x2a465d6881310fa) (w 0x940fc830903c5 0x2a425d6c4f50b22 0x191a548c87b0caa 0x1b025dec635064a)) (q (w 0x2eb43264bc98d0a 0x100c53a4bcb87c6 0x2c243484bcd879e 0x2a442b18881179a) (w 0x14cc5db86909613 0x2a4443d8b090a62 0x14d458c4b099102 0x2f3e548887b1612))) (q (q (w 0x158c5e78ad30d21 0x2a4443d8b090a6a 0x2b4e2cb858c9523 0x2562584cb9302bd) (w 0x125c28484ef07b2 0x3cc16183128a13 0x19ac53b85ea9727 0x1d043c88743142e)) (q (w 0x2f3e192864894ef 0x16dc2eb8aef1645 0x193431b83d316c2 0x22042ce8afd14ea) (w 0x1acc4d98b088b6f 0x2f1c2ad87490e7e 0x204c098863d10da 0x2e242db888508c6))))) (q (q (q (q (w 0x1414225853b10f2 0x2a444448521110e 0x16de330886f10fa 0x16da584c5a515cd) (w 0x7fc32645b78ca6 0x2f462e985a90bf2 0x1a425e9c0390231 0x2c625eac3cf07a6)) (q (w 0x10dc3bf4b198a36 0x2f664db850c97af 0x204c0928b510696 0x116c2b185430fe6) (w 0x17c25edc8871522 0x2acc54b4abd957a 0x255c24181990ac6 0xd8c5ed8abd04d6))) (q (q (w 0x21bc1068b5f10e2 0x161458c86610b82 0x165c44488870b4a 0x16744428a8b02c2) (w 0xffc348844517ae 0x29d4548850516da 0x14ec43c8bd51102 0x2ac229dc6530b6e)) (q (w 0x2bdc3b686030eb6 0x221423185c50bd6 0x104444385970b3a 0x16de54885211106) (w 0x17f43cb845b0d19 0x170c2f0824d0cd6 0x1e5e53b855a8d1b 0x2ace2318a978b8a)))) (q (q (q (w 0x61c3468b61110a 0xcac59187cf10e2 0x189431b8b090662 0x193443683cf07a6) (w 0x220431e8a750c8a 0x148444188870896 0x21f444485b71522 0xe2c59145b78a76)) (q (w 0x1742f2468d8712 0x12ac1e9883502ae 0x13bc5b68bab09aa 0x16bc3058511023a) (w 0xf643b689b30eb6 0x14142e18ae30bd6 0x18ec43c88830822 0x118c443863d10da))) (q (q (w 0x3cc5084b19910a 0x2db42c48311061a 0x195c33c86330c86 0x148c3f9868d1632) (w 0x21e42cb85050a36 0x167431e886d0c76 0x2d62346c8870b4a 0x1db41f989e51366)) (q (w 0x104457185eb15be 0x2f1c4094adf88c6 0x2c6638e87430ab6 0x142628785090a15) (w 0x1c2435b84bf16d9 0x1d042ab83f31682 0x25641ec850913ce 0x1a3456f85c71632))))))) (q (q (q (q (q (q (w 0x21b42ce888508c6 0x165c31d863d10f2 0x1414419887310fe 0x14ec4418411110e) (w 0x1a362db887d1522 0x17dc2c6845b1665 0x2dc0568a0a8e13 0x163c18484f30976)) (q (w 0x2c245918b8907ae 0x21e443686330c6a 0x18ec31e86450c9a 0x221c44085230fe6) (w 0x14ec2b98a910a0a 0x1a342db887d10ea 0x1c2422d8b18815b 0x2c2459185df0bee))) (q (q (w 0x191431983d70c6a 0x1422384c8751102 0x156c58c873f1366 0x61c384888508c6) (w 0xcc419587cf10e2 0x18f443c886d1712 0x221c282864d0c76 0x220c20888750ae6)) (q (w 0x16dc43e8a910a76 0x1c62056c0ad0d1a 0x2db42b183d908b6 0x171431d8879162a) (w 0x1a442cb859d110a 0x221c4408bb714ea 0x14ec44184110a0a 0x22240568bd51522)))) (q (q (q (w 0x17c43c989568a13 0xf6422789e50eda 0x15945b6845b0906 0x150431d88790ac6) (w 0x16742d188850d22 0x221c44088750b2e 0x14ec44184110a0a 0x14240568bd51522)) (q (w 0x255c4b5871e8b6f 0x116c2418885089e 0x2a2c2b1848102c2 0x1a442a0887107b2) (w 0x21b45c4832b175a 0xc5431d863d10f2 0x221c44085b70c9a 0x104443a85730a0a))) (q (q (w 0x2b4548853b1106 0x127420640ad8a12 0x12061b189c4881b 0x175224ec1610115) (w 0x19640564509950e 0x16de3188bce8a77 0x2e7a2eaca270cdd 0x168c322468d95de)) (q (w 0x1e4e2ce88848e13 0x18c43a48ba50c8d 0xa7c0c38b230ab2 0x17f4438826b0532) (w 0x119444287a70aaa 0x21cc00f845b08c6 0x255e05686011066 0x17fa4b2c36312c9))))) (q (q (q (q (w 0x280a2ffc5dd0532 0x139c285496b86c6 0x1cfc4f289b312b2 0x204a505c4630aae) (w 0x1db44d9850f02b6 0x171453b85eb0ab6 0x1e4c290841108c6 0x156a0adc5971106)) (q (w 0x130428547938e8a 0x155c3c787151366 0x118c2e28a770cd6 0x155e26f85210822) (w 0x17dc19f85dd1645 0x255c22d87cf108a 0x18044198873003e 0x14844418411015a))) (q (q (w 0x170c1e3401f9112 0x180428084ff0e2a 0xf1e2908411015a 0x1d6c1ce8a230b5d) (w 0x1c563a4873f0dee 0x119442285ff0f4d 0x5d438a855b08b6 0x2c8c438856d1026)) (q (w 0xcc419f833d173e 0x104400f83c70f9e 0xc5431884df0a42 0x18942ab88850c9a) (w 0x220c444815b0c8a 0x1c6200fc0ad0c02 0x118c2e28a0b09c6 0x10442cb859d110a)))) (q (q (q (w 0x1974437415b8a42 0x21c40c385d506c6 0xc54198832b0f9e 0x2b4322864d0c4a) (w 0x18fc436815b0a42 0x220c444801f10f2 0x56e1ad8b34803f 0x21f40568651003d)) (q (w 0xf142cd401f8a76 0x1a5c3bc87550c56 0x57a1e2c2350d6a 0x1bec0d543c781b6) (w 0x14ee0768b1a89c7 0x1d822abc13902a1 0x7c59345ff934a 0x118c5a7401f815a))) (q (q (w 0x1bee03080888d2f 0x218c1e68b490ad1 0x168c43147158a0a 0xe9a38cc0ad003e) (w 0xff42c6481386ea 0x2f54308871512af 0x2b443187190c8a 0x15c45ba4715803e)) (q (w 0x1c5638a887a8e33 0x1c5638a865b0159 0x218c38a862d0e11 0x115200fc0ad003e) (w 0xda45a140ad8836 0x1c261f3858c8837 0xc242ca8a430ae5 0x13d42698add0c92)))))) (q (q (q (q (q (w 0x21b458783e716da 0x21d431d863d10f2 0x18dc3244715910e 0x288e26983d69417) (w 0x169427a8b730b29 0x105a513c3e70e12 0xf5a20bc9d70e1e 0x141438a470f8c66)) (q (w 0x20d2282c01f10ee 0xf9c5d584b1131a 0x18f443c886d161e 0x20d600f88770c76) (w 0x1a3632683310d19 0x141441ac83510f5 0x1d142f74505910e 0xf3c1ef8b6c9523))) (q (q (w 0x2ee06280ba95bb 0x31613d827f0d11 0x115a56fc6590a09 0x9ac2f64b1587fe) (w 0x191c1d385971633 0x17bc0f883c49637 0x27aa1e2c2df0bd6 0x21fc1e28b2788b6)) (q (w 0x1d0c50b86011066 0x1d043c8866b0ce2 0xea2599c8830b8a 0x1fcc1958b358322) (w 0x21bc1b1836910e2 0x1e9c3f9c35b0cba 0x18fc1e2886d08da 0x20cc43f8b3310f2)))) (q (q (q (w 0x285c300801f10ee 0x1e44338866b0e86 0xf1644185c50e82 0xcac1d448339112) (w 0x1e3c4d9881090ff 0x18fc43687f30ce2 0x21ec32e886f1656 0x1fce00f88770cb6)) (q (w 0x1dee381877b0c55 0x92410186311645 0xeb45dd86490752 0x2bc43e78871067a) (w 0x20cc2ac81611602 0x2214282887d15be 0xf12408c5050ca2 0x2b342ad43c58cb2))) (q (q (w 0x27ac30e845b144e 0x1fcc3d34833961e 0x165c57b845b08da 0xcc4324864d0c4a) (w 0x220c2e2863f10da 0x21e427e87cf0cb2 0x21dc44283c51066 0x1dea1e2c889003e)) (q (w 0x13ca16fc2df098e 0x19aa263c4b301e6 0x21f216fc67105be 0x19444088505078a) (w 0x10ec2fb43c58a0a 0x1e9e2388a3e8877 0x2bf458786170e11 0x11dc5c547cf8b3a))))) (q (q (q (q (w 0x1f3c1e2447787ae 0x1f3e00f88770a0a 0x11dc59184711419 0x239c58485b70cb2) (w 0x21d431f886d0b3a 0x21dc3e788791102 0xf161e28505003e 0xf123e7c1ff0bf9)) (q (w 0xb221e2c5050ca2 0xbcc1d442c985ca 0x10ee21d88448a0b 0x29ca3f9c5a1155d) (w 0x1d142ae48118872 0xf1429088349067 0x1674384483590fa 0x222441a888690df))) (q (q (w 0x220e0f08afa906b 0x20d2442c3eb08ad 0x2224290887b0cb6 0x290a1e2c3c510fa) (w 0x2cc587483587ce 0x192243dc3e709ea 0x1c5443b487d8612 0xcfc3264715803e)) (q (w 0x195438a48898b4a 0xf845d44a0d878a 0xf143288a0c944f 0x28363a285f0878b) (w 0x158a51fc46d0a9e 0xf145ea8aaf827a 0x21d4440801f10ee 0x2f5409e8a64959b)))) (q (q (q (w 0x21d4440801f10ee 0x2b342a183c50d22 0x2c5c2a84acd878a 0x26de4db834a95bf) (w 0x2f5409e8adf0ac5 0x7c43b88751102 0x27b2566cacd078a 0x7c43b8bd5027a)) (q (w 0x14cc34888751102 0x4f42b18b3d078a 0x21dc43a888117aa 0x1a461e28acd003e) (w 0x1a44443865b1599 0x27b6156830c8d23 0x218c3168b150c89 0x22045ea813d0e2a))) (q (q (w 0xf1400f887710ea 0x7e34886550d22 0x19e21e2c6350c91 0x135c1eb46918c6a) (w 0x218e32d8a748e2b 0x153a43ac33b0c99 0x17c22a7c46d1522 0x22063268a170b2e)) (q (w 0x2a4601280b30359 0x13d2566c1df04cd 0x148424043e987d2 0x10c426482d88903) (w 0x5140a181ed046e 0xb66038886c846f 0x2b7e29089a916ad 0x992578c3690ce1))))))))) (q (q (q (q (q (q (q (q (w 0x2d5a57dc34b041a 0x1a2c5344b01959e 0x2c5e03d8892962b 0x2cae094812d0d0d) (w 0xdac1cc82db0cdd 0xd8c51d8b5685b7 0x4ac09786849667 0x150c29f83d6967b)) (q (w 0xe625a4c5631687 0x1ea25acc35d063a 0x3c41c4b5f80de 0x2d86004889d0026) (w 0x224a569c56d15a5 0xa4c1324b7380de 0x99c11482689717 0x2ea614982668453))) (q (q (w 0x109a5d6c1d70b1d 0x26d42854bb7886e 0x2d8644e8b60978f 0xeb25e7c47d0acd) (w 0xea25eac29b0672 0x23a25ebc37f0666 0xdfc1d448e9852a 0xe0c1bf8b6097b7)) (q (w 0x554054815897bb 0x2f7e0eb82608153 0x2d825f0c1271439 0x1fba5f1c3330672) (w 0x9ac131417f82fe 0x28745208a6097cb 0x2ec43224a4186d2 0x13bc54884f49763)))) (q (q (q (w 0x2fa651d839a97cf 0x115a5f5c0b10361 0x2c545ab4bb7976e 0x109428c4b158502) (w 0x2fbe0ee831097db 0x9a25f8c43f0a31 0x78a5f9c1af035a 0x78e2c6859503fa)) (q (w 0x45a5fac1870fbd 0xf9c2ca4bf78186 0x2fee1f183d697f3 0x157a5fec3e703c5) (w 0x29022afca690e8a 0x9e43d54bff8a5e 0x189458f85ec9803 0x2c7e32686490b2e))) (q (q (w 0x1c22601c6d104b5 0x13d2602c57d0afe 0x1b2412d4c0787ce 0x30261ff84f48d93) (w 0xd02605c0710f71 0x192454a82eb0742 0x2a56592866e8743 0x27b2606c27516ad)) (q (w 0x1a3c12d8347039a 0x16742c749ed8da2 0x9ac0e6825a981f 0x304e29f813c9823) (w 0x16f42134c158ad2 0x1f04037882c8b7b 0x30660378816982f 0x1e8260dc8ad0f56))))) (q (q (q (q (w 0x1eca60ec07100f6 0x307460fc81f00da 0x308e23385f09843 0x1eb2612c07b1049) (w 0x309e465881902e6 0x22b440f81230ff9 0x20b409188089853 0x18fc4874c2b9176)) (q (w 0x225c31f890c985b 0x27464e8891a985f 0x7a616cc2d1131 0x9dc4624c319842) (w 0x231403d88189867 0x1f0c14788d2986b 0x3c004873c986f 0xa0c0044c399282))) (q (q (w 0xa0c3c44c3b8512 0x2441e4c3d8512 0x98261fc8b7001e 0x3c00481af035a) (w 0x4c61f4c418396 0xd6432e82ca987f 0x31060098c408597 0x145628a84d10975)) (q (w 0x1c92621c1db04d1 0x4c4148009001e 0x4c4204c459052 0x311e4668009001e) (w 0x17e42fe84411455 0xae1f5802a9457 0x1652624cb8107dd 0x7e41304c4b8ae2)))) (q (q (q (w 0x134425b4c4d83fe 0x314601b8114989f 0x314e134821b0451 0x7fc0fcc1f904cd) (w 0x1194236890698ab 0x1484291880c98af 0x1e4e3c985f098b3 0xc4a62dca870bf9)) (q (w 0x10442274c5d85c6 0x31860ed831298bf 0x1912631c4ab07ad 0x14bc4944c658b12) (w 0x154262ccc591002 0x89a633c5651516 0x18bc09e4c698cc2 0xd6405882ca98d7))) (q (q (w 0x31b635f87528597 0x9a20eac1d504cd 0x7546224c6f83be 0x31c62cb858e83ab) (w 0x1bfa626c3531899 0xf3c2a84c73804a 0x316450c43cd879a 0x31661e685649433)) (q (w 0xeb2638c56d18e1 0x17144154c758676 0x13cc56b80f698ef 0x8840ea81ae98f3) (w 0x756132881d042e 0x198432e85730b1d 0x120c24483d698f7 0xa341438c4498fb)))))) (q (q (q (q (q (w 0x32061e9849098ff 0x208431f83311029 0x3216231855a9907 0x321e14c829f1889) (w 0xe9a644c03b0229 0x2a1c5c6437986f2 0x30821e4c3cf0792 0x16742fc4b8d8f4e)) (q (w 0x2f660938bd89917 0x2052646c58509dd 0x32464178c8f8c7a 0x191a649ca870ac5) (w 0x18ec4174c9585d6 0x18d464a8678992f 0x32662088822992b 0xf5a64dc4110a1d))) (q (q (w 0x135c6334c9d8916 0x6e415b4c9f8aca 0x1a1436086d503a2 0xd1c1a5801d013e) (w 0x1bb44b786db04b6 0xd2a360c213072e 0x1bb436ac6db008a 0x1b0610983970d82)) (q (w 0x16c236ac2130da9 0x14844114ca18426 0x32962d2858e9947 0x1152653c051027d) (w 0xcac4094ca988fa 0x151c1c586789957 0x32be195830c995b 0x1932014c02917cd)))) (q (q (q (w 0xc9c1d64cb18656 0x186c05c82cc9967 0xf4c249461b85d2 0x29d42b18cb5879e) (w 0x10444a54a759762 0x1f6c27e88fa996f 0x32ee174830c9973 0x1e6c279861b061d)) (q (w 0x268265fc32b197b 0x13f449949d993b2 0xe141d34cc18fd6 0x2c41664cc38506) (w 0x19e2662c311061a 0x331e1e9853d0bca 0x17ce2b185f30cf1 0x3112664c4050079))) (q (q (w 0x992665c38306fe 0xa5c6224ccd844a 0x12346104ccf853a 0xcd46224cd188f6) (w 0x19644174cd38676 0x335e2d48a2a99ab 0x19321e3c163078d 0x74266cc4ef07fe)) (q (w 0x1d5435f86b70002 0x15dc0f5859b0ea6 0x336e1bb83a88003 0x100401e4cdd867a) (w 0x1e840c4882499bf 0xa5c5b0498f931e 0x118c4494ce1853a 0x1340344ce39142))))) (q (q (q (q (w 0xa5414d8b6080d3 0x2a1c63e82a499cb 0x33a6064811a99cf 0x2f4156862505ed) (w 0x1e440a183490cde 0x2f61b486a30dba 0x1572675cb730f51 0xefc2b94ced88c6)) (q (w 0x2a461de8a908ae7 0x2f8a28ac0b70a29 0x263c6134be38652 0x2f5e0c68bd6931f) (w 0x2042613c19717a9 0x63466e4811877a 0x1e26009878899bb 0x2ed2630c0f518c1))) (q (q (w 0x58c5944bb587a2 0x1c861da87209653 0x105a3bdc57b0ef5 0x72465644178766) (w 0x335e0e18cd6995b 0x218a3c4c1cb0f11 0xda45a848638caa 0x24d40b4880c96a3)) (q (w 0x30fe45b8c3e99df 0x1562678c1db1741 0xe9a679c52f134a 0xe9a67ac3210702) (w 0x104442f4cf78642 0x15fc2c085f899f3 0x33f63c88a6099f7 0x72c0d64cff8e82)))) (q (q (q (w 0x16fc2b94d01801e 0x20940ce87a09a07 0x341e52883aa9a0b 0x191a5becb7d0b35) (w 0x119c47f4d0985e6 0x332c1d44d0b8f72 0x343e15e85729a1b 0xea42b086530be5)) (q (w 0x77418645f38702 0x3c0098bf29a23 0xa240e58c3b1a27 0x31242ca4c3b8506) (w 0x345657a82aa9893 0x243a68bc5c50a9d 0x346e4998d198c76 0x98268ec4110a21))) (q (q (w 0x26ec3374d1f8436 0x101c01f4d21908e 0x2bc63483589a47 0x3c41874c69801a) (w 0x349e61d83aa9a4b 0x2400780130365 0xae43c4457d8afa 0x34ae00981ac9a53)) (q (w 0x204a696c1cb001e 0x134c31c4d2f8506 0x33fe67f8c849a63 0x29a206cc0d90d0d) (w 0x34a233eca610cfa 0xd62699c2950536 0x1d145344d358266 0x34e606287049a6f))))))) (q (q (q (q (q (q (w 0x27da69dc21704d1 0x100c3264d3d8442 0xb1415c86389a7f 0xd64057830e9a83) (w 0x9e43d04d438586 0x351e0e982669a8b 0x34a26a4c0f3061d 0x352e187831103b2)) (q (w 0x20821a7c34f074d 0x19644154d4d8c76 0x19326a8c82f1a9f 0x355619d8d538b4a) (w 0x355e192832f0af9 0x1f32289c51308a5 0x243f2800f0026 0x243a64d598fca))) (q (q (w 0x356e49c8013001e 0x35760098009035d 0x4c00780091095 0xaec1864d5f9206) (w 0x358e09188009ac3 0x33826b2c59d0c8d 0x16745cf4ce1861a 0x6b431e8ce0973f)) (q (w 0x2461c82970396 0x18d43c48013001e 0x2b946b285830c5a 0x30e2572c3a7052e) (w 0x284c00986510c7a 0x33865728381070a 0x6b4670830d16c1 0x3c3c480130012)))) (q (q (q (w 0xe041c281cb1426 0x48c4034ce195ca 0x191c33b87f29acf 0x19de6708ae50b52) (w 0x29323f9c62d0c8d 0x104448e4a4d8426 0x4c46b14ae591fe 0x358e31e8b6099c3)) (q (w 0x4c004873d0656 0x176c2c08651001e 0x35a633b833b066a 0x2e7a6b5c4111541) (w 0xcec2be832b04ae 0x31026b6c677066a 0x35b4591829119f6 0x2c8e33b833b066a))) (q (q (w 0x2b5a6b6c20d04c1 0x2422539c00b14e6 0x1f7256bc7c300e2 0xd32072c0e501b6) (w 0x84c44f46d98db2 0xa5c6454d6f9116 0x225a591cd691646 0x18f444c4d698c7a)) (q (w 0x4c00488569ae3 0x2c0144d73801e 0x4c43f74029800a 0x4943fb4d75824e) (w 0x205c06e88ae9aef 0x37444a4d798fa6 0x1ee26bdc0e50fa2 0x5a6bec16b02de))))) (q (q (q (q (w 0x24b46b94d7f801e 0x35ce1c083a8925b 0x205a61cc0131871 0x20aa6c0c7ab00da) (w 0x84c6c1c7bf00da 0x7342c74d8584b6 0x1b44174d8784b6 0x11fc2fe4d898f86)) (q (w 0x36361fe89529b17 0x23fa6c7c123078d 0x9dc1cd4d91984a 0xc6c0b683989b27) (w 0x365e0f5859a9b2b 0x1419b832501ed 0x18c2a54d99801a 0x1df26cdc153029e))) (q (q (w 0xb5415b862b0dae 0x18f431f8918856f 0x160c2bf864485ab 0x252c4c988ce8daf) (w 0x15943398c9e8efb 0x264e56789928ce7 0xeaa567c5c51941 0x14a46904c9f851e)) (q (w 0xa541d54d2186de 0x367e4db850e9b3b 0x94e129824d011d 0x20826d0c51b02a9) (w 0x21e46d1c7b500da 0x21661b588589b4b 0x85612d80470429 0x369e142828b109d)))) (q (q (q (w 0x36a6296852b0e09 0x2df26d5c6011989 0x740e84dad83e6 0x11ac2714daf84b6) (w 0x29a4296852b0c06 0x1e4450b8a610cda 0x138e1cd86ef0de6 0x11ac2f583fb0ab9)) (q (w 0x138e2e284e29b63 0x14b4295846314b1 0x29845348db10a42 0x1bd43c88a17134a) (w 0x17141cd86ef0de6 0x1afe35f8dae94b3 0x34c0af4db38d06 0x36de22b88fa9b6b))) (q (q (w 0x17426dcc1dd0dfd 0x14842ad45d18866 0x2d365a686ee9b77 0x3292096c12d0cf5) (w 0x48c3ff4ca583ae 0x322c1238a2a9b7b 0xa34143884e9b7f 0x370e13582649b83)) (q (w 0x22526e2c47d0ad1 0x14fc63e4dc785aa 0x1ffc6e4c5690aca 0x5c40b38dcb8f6a) (w 0x33f448b4dcd82c2 0x14841cc8a030dde 0x37341cc4cfd82ea 0x259a6e7c8dd1226)))))) (q (q (q (q (q (w 0x1b6c1a483011b9a 0x243c6e786ed12be 0x225446e891319fa 0x243a67ec13106c6) (w 0x5d40b881671b96 0x372e46e891302c2 0xbf417d878312cd 0x24540988cfd1b96)) (q (w 0x225432d8659121a 0xb5441088c706c6 0x308a3c1c8af112a 0x16b42874cfd8502) (w 0x83454c45ad8ce2 0x2f5c0c68d269b9b 0x239c5434d279af6 0x37461c1884e9b9f))) (q (q (w 0x349e4898d2712cd 0x213a6e9c2b10699 0xeac1d683830672 0x99a6eac18d17ae) (w 0x1cfc6424dd783ae 0x376e17983909bb3 0x1ed433ec46d0cf9 0x9ac148828f122e)) (q (w 0x377e3478afa9bbb 0x245c6f0c62515f9 0x377c3cc8a610cde 0x377609885211bba) (w 0x213c2e28335163d 0xa441448283122e 0x11ec55a4de384d6 0x29fc63a8dd09bcb)))) (q (q (q (w 0x245a6f3c1950756 0x14a447d8a611bca 0x1e646f387ff10ce 0x243c6f18ddf0e76) (w 0x243409889151bba 0x245a6eec6590cb6 0xb7c2e185c51626 0x156c20783f708b6)) (q (w 0x236c2908ac30ab2 0xcd4427440f9222 0xeac1d482890506 0x1cfc207890f032a) (w 0x1aac4af89e70f22 0xd6c1b487ff1a4e 0x243448a81311bba 0x22bc300865b0cb2))) (q (q (w 0x28a2207c8210f06 0xeac6ea83ad14a2 0xa24141884e9453 0x3742528cdd517ae) (w 0x103c16a4d2786fe 0x2f5c3ff440f912a 0x213c0b581650fba 0xa2414782830f6a)) (q (w 0x5843338a289ba3 0x208420787831ba2 0x1ffc0fc8d269453 0xeb451487dd02c6) (w 0x1e0c4108dd10756 0x19220fcc40f02c2 0x36ea207c631066a 0x31f42b4478388da))))) (q (q (q (q (w 0x36ee03c867a9453 0x28c26e8c2fd0731 0x133c04b801b07ee 0x156c33784310086) (w 0x5140a1815f0ab2 0x1a9435889a50f1e 0x14bc1a486e10db6 0x2dda021c3690246)) (q (w 0x14845c34097851e 0x196c48644318262 0x2bee36d8afa8d4b 0x7e60fc86511235) (w 0x34e25bbc24b029d 0x7e46e34d3988d2 0x3756091834883f3 0x37761cc82fb0691))) (q (q (w 0x2b3a6f1c385109d 0x138e13b836309c6 0x84c12d82ff1335 0xc546e38659122a) (w 0x1bb44b78879112a 0x20840ba826b16ae 0x27cc3264de5918e 0x96c17f83469bcf)) (q (w 0x37ae32c89149bd3 0xb546f384e389c6 0x2d5c376875b1bca 0x225448888db04d6) (w 0x20840ba891b10f2 0x37843364de5918e 0x378648b8c8b0b86 0x1bbc3ad879109c6)))) (q (q (q (w 0xc541cc8dc70dda 0xd8c43c891111b6 0x37b6463882102ea 0x138a6f7c07b11f5) (w 0x2d5c37682d50eb6 0x37946f68de704ee 0x244446d890f02ea 0x246c4638879112a)) (q (w 0x84c6f544e39042 0x25bc36d8de91bcb 0x2d5c37682d51bdb 0x246c1b18879112a) (w 0x20844638dcb04d6 0x316a6f8c1f9115e 0x244c48b89f311ce 0x37b43764c5b91ba))) (q (q (w 0xb5462d827716ae 0x37c46e58363112a 0x21e448d8821118e 0x138e0fc88af09c6) (w 0x316e4b786db1bd1 0x6446f6c06d0f69 0x245c4f98d8a9be3 0x1d3c38884149be7)) (q (w 0x6ac21685210e23 0x1e3c56785b314c2 0xd1c36f86db1496 0x171413782731502) (w 0x244446d826b1be6 0x6aa137c8fb109a 0x16cc21a85210e22 0x172c11f86711942)))))))) (q (q (q (q (q (q (q (w 0x11ac5be423f8f1e 0x171453485ed059e 0xa6c14a8917109e 0x10d642689110542) (w 0x17145678c710bd9 0x292c11f84351be6 0x37a40e681cf0dbe 0x1db447d860104b6)) (q (w 0x4c4352423f98b6 0x8fc36586dd0696 0x1ec03687b504de 0x196448a807300ee) (w 0x22bc48d81f910f2 0x8fe44a860109c6 0x17b2094c1290259 0x1b64181412d8b8a))) (q (q (w 0x35ec3418a810252 0x37cc18a833d04e6 0x236c12d826b074a 0x9be44a884d1222) (w 0x292c21a8acf1be5 0x6ac1a686df142e 0x96434186f90252 0x244446d82ff039e)) (q (w 0x1ec47d8077109a 0x37ca0e7c06d0f6a 0x374a12cc9170542 0x1d3c3a886851656) (w 0x1d7412c8acf0356 0x73c13786cb0dba 0x1b447d87b50322 0x2454039807700f6)))) (q (q (q (w 0xd9c1b287ff0cb2 0x236c11f835b06d2 0x7e443c8895109a 0x180427188af1236) (w 0x7e443c88af1bca 0x208444a82d5121e 0x8fe0ce8dc4839f 0x1ec03688fb0f6a)) (q (w 0x138c0e788791042 0xcd41d441cf83f2 0x966290866e83f3 0x73a137c13d0ad1) (w 0x18cc3d341cf8ca2 0x22540e782d484e7 0xbfe1c08de2839f 0xc0e03b80730d09))) (q (q (w 0x17bc2f683f90b35 0x20821b3c2350476 0x1c43da44359af6 0x172e19e864889c7) (w 0x27da271c4e311f5 0xa1413346d9841a 0x16b62d6834a8df3 0x1bbc36d89b30f22)) (q (w 0x2c0c2ad47118dda 0x377c39d87491616 0x4c43888b5704d6 0x196c48a890d0a42) (w 0x22bc48d83630cb2 0x37aa581c90f02ea 0x316e09885210e22 0x245439d84111615))))) (q (q (q (q (w 0x22bc09886591bbe 0x148462d8b5704d6 0x5d4457891b06c6 0x1a9458188fb121e) (w 0xc94197884e9607 0x1adc398850298e3 0x1cc658188208a07 0x102c3c789b31615)) (q (w 0x17ec2e184550ce2 0x303413587b508fe 0xd8c2908c5b16ae 0x21e4352890f02ea) (w 0x22bc48d88210e62 0x1b5452c85b29607 0x1bb43ad82130b8a 0x29661b182770736))) (q (q (w 0x9dc1cd8c5b0d49 0x246c1b18b03122e 0x243c4108175115e 0x379a352c73110f2) (w 0xe645ab831504ee 0x17f42ee8ba69607 0x121464e45dd8bf6 0x37ba2eec5dd174f)) (q (w 0x208439888790d4a 0x1cc610983468d4b 0x73c1438c711bcd 0x1e446f04c0d8bd2) (w 0x17a462dc3630dde 0xe6418a8de6993b 0x246c1b18c0d193a 0x30362f48879115e)))) (q (q (q (w 0x1e0c64ec65f1219 0x270c48782850f6a 0xe6410d86f5134a 0x246c1b1831518e2) (w 0x245c0e78879115e 0x1b641a349c3981a 0x1b6c0ee830d055a 0x246c1b1839b0dda)) (q (w 0x27826e9c1cf115e 0x270c6e98ddf84d6 0x26724e1c1cf10f2 0x285c2f68dd38b2e) (w 0x22bc1b1839b0de6 0x1a942b98879039e 0x246c4e189150b8a 0x21e46ef8c0d122e))) (q (q (w 0xa646f646a5839e 0x1a940e78c711387 0x245c6f388c71042 0x37862eb8c8a981b) (w 0x30346f381cf18e2 0x11a438b4c0d922e 0xd2403b8073013a 0x259c56f8b0b190a)) (q (w 0x1b6c4af85210262 0x1bd44d286ed1366 0x32741b182770736 0x22bc487891b0b56) (w 0x231c3528c0d109a 0x270c62d4c0d9042 0x73c18a8c710732 0x245c457891b06c6)))))) (q (q (q (q (q (w 0x245452c86a51bce 0x244446d8821181a 0x1a9448d890f115e 0x5d441046a5918e) (w 0x243c46386a51387 0x4c436c834a8d4b 0x259c4c483488db3 0xe6c376895f0db6)) (q (w 0x27cc5de49898262 0x27840e789171b82 0x2682606c6a5039e 0x374c2f84c5b81d2) (w 0x1bcc2368573142e 0x369c1ce87b50ca2 0x77413381cf04d6 0x32760e78315064a))) (q (q (w 0x77435e83c51989 0x21e46068653193a 0x1a94463890f039e 0x81e1038af28d7b) (w 0x17c2579c6530d49 0x1bdc5ca4c0d88c6 0x328401887630416 0x170c20983ef0ada)) (q (w 0x17f46c5858f0b26 0xc62d081d90bf2 0x82e2cf848b0bf9 0x1a1c2b986010d8d) (w 0x73400e809f0b1e 0x1b5412d834b068e 0xe6c376896f0db6 0xc442743ef8426)))) (q (q (q (w 0x9d464587b50bb6 0x213446d83ef04d6 0x16745de82f9115e 0x32b2018c915039e) (w 0x2c4c5bc8af904e6 0x2bd42c6884f0bb6 0xd843ff86510ae6 0x16745de86530062)) (q (w 0x73c45788dd1226 0x2bd41e2884e84e7 0x73c63886510ae6 0x16d409884148917) (w 0x1a54389860d00fa 0x11b434286810d76 0x7404f85c708c6 0xd2c1a385ed0be2))) (q (q (w 0x1d6c36a8a1704b6 0x1bcc2cb896f0db6 0x9dc1cd83ef0dda 0xc54326407d8426) (w 0x96c4b786ed073a 0x245c13b858f039a 0x118c6db441584e6 0x25bc3b685f108b6)) (q (w 0x33140e6858904b6 0x165c2d18cad0c86 0x73c48788dd082a 0x71c139891704ee) (w 0x36c46d644158ca2 0x1bb43b6839d0bda 0x164e367896f134a 0x17b43bb8ba51989))))) (q (q (q (q (w 0x96c0e6858f0b2e 0x15cc20a85c30b26 0xd841ae87ff0ca2 0x122c0e3822d00fa) (w 0x9dc57989150426 0x236c35e8273122e 0xbe4457884d1222 0x1a94463890f039e)) (q (w 0xcc42d1864c80fb 0x243c4e1807c84e7 0xbac186407d918e 0x377c5ab441585ca) (w 0x243436c88208917 0x122c37686db0cbe 0x231c457891b06c6 0x12342714593839e))) (q (q (w 0x175c28d8b1314b6 0x189418a8c710baa 0x1f42ce86450c9a 0x231c457891b06c6) (w 0x138e2c98879039e 0x167e23e81930ad1 0x1b403d87b511f6 0x1a163ff88210d03)) (q (w 0x1b6c32f890d0836 0x246437787911366 0x9dc5ab86ed0cb2 0x21e4271891700fa) (w 0x22bc463891b0b26 0x37042e2891689c7 0x262415b83250cda 0x259c1a4826b013a)))) (q (q (q (w 0x1b6c57d87910a4a 0x1bb4377871112be 0x4c40e7836305f2 0x22bc48d848b115e) (w 0x73c2718915118e 0x138c33288210c02 0x14a437142b7921a 0x1a0424687ff0bf6)) (q (w 0x9d43c789170f6a 0x2ccc36d826b04ee 0x20841b181310696 0x243415b88790426) (w 0x246c03e88c7115e 0x99a15bc4e3122a 0x165c4f985c51632 0x1bcc50b81dd133a))) (q (q (w 0x15cc0e789151236 0x21e432d848b09c6 0x73c46388af1236 0x9ac1f7448b856e) (w 0x170c48b89f31916 0x181c306866d159e 0x1b6c3ad8791068e 0x213446d86ed0dde)) (q (w 0x84c0e7836305f2 0x24645818915115e 0x231c457891b06c6 0xadc245865b09c6) (w 0x2e821f7c653056f 0x259c0698229001a 0x73c32881dd1042 0x243432988af12be))))))) (q (q (q (q (q (q (w 0x281c1a5448b856e 0x84c36d81310d02 0x122c43c890d1042 0x194c48a88af118e) (w 0xadc32a807d056e 0x73c6ef839a8917 0x170c3488cc489c7 0x377c1ce85ed062a)) (q (w 0x7744ce859713e6 0xd6c1b087ff0a8a 0x1db403e88c709c6 0xadc3288573115e) (w 0x73c24586ed07de 0x9dc018891689c7 0xd8434240318736 0xadc03e88c70062))) (q (q (w 0xfbc45784e310f2 0x2952018c48b0dda 0x74c662407d8822 0xade1098d8683a7) (w 0x15921f7c4890a81 0x372c410448b8332 0xc601884e3918e 0x149629f8a870ad1)) (q (w 0x213a2c9c06102b1 0xc841938d271b3a 0x349a2fdc1cf0062 0x17ec1d483ad0536) (w 0xbfc6ce45fb8062 0xc41908327109e 0xa6c17f460d839e 0xc430683a9075a)))) (q (q (q (w 0x1a0603788c48c1b 0x1dea342c2851459 0x1ec485469188d2 0x1a9603d87fc8d2b) (w 0x7a35ec06f11fd 0x13a44b946d584ce 0x2cfa36ccac70ab2 0x1b6636c84e109ca)) (q (w 0x992371cbef003d 0x18ec4514711850a 0xdbc3fe47138c7e 0x25ce03d890490f3) (w 0x322a4e1c07b003d 0x202a503c2510492 0x1ec3f74a2d8c76 0x2bce31f889894ab))) (q (q (w 0x1f0257dc6bd1049 0x1b43e24b0380da 0x2de617486489633 0xf25cac06d0f3d) (w 0x118c3e04407880e 0x1f0a5d2cc570f66 0x31c64848c5780de 0x242254ec1251539)) (q (w 0x1ec4844c9d80de 0x349e26b8d409943 0x17f26c3c63f1141 0x20526d3c5a9053e) (w 0x1ec4834b17962e 0x35ec07087c89b5b 0x167432640e189be 0x370603d87da9b6f))))) (q (q (q (q (w 0x35726a3c28b1a8d 0x1f0a6aec1cb001e 0xcdc3244dcb80da 0x49436c4de38c6a) (w 0x379e34585ec9bcb 0x37a6073867f0d35 0x30e254ec5231539 0x300c3a44c399282)) (q (w 0x1ec4164c03839a 0x2ba613b8ae89bd7 0x3c6f9c1ad0619 0x1ec4254df58012) (w 0x2ba43a28c849bef 0x32143a28ac895d3 0x37ee13b8c349bf3 0x28362318a0d1909))) (q (q (w 0x1eda6fec4111585 0x20c26ffc7c50a42 0xdbc4a74ca39946 0x4944924e019012) (w 0x1b43db4e039012 0x1b6609886d89c0b 0x205a703c63f0fe9 0x382e4568e0980f6)) (q (w 0x1fda706c06d0f55 0x382400f4e0f9bca 0x1edc6ff86d89c13 0x23f409387fc9c23) (w 0x38560ec8cc49c27 0x385e1df83b90b19 0x202a70cc4a109d5 0x18ec6f2c9271bca)))) (q (q (q (w 0x3b40f0802a9c37 0x1840aa402b805e 0x240098d7e9c3b 0x387e297880a9aff) (w 0x38860028007027d 0x22a711c1311115 0x18c0a84e258076 0x38a631986489c4f)) (q (w 0x193270ec38b1c39 0x2a46534e2b8b52 0x148436c40a98892 0x37d63c48df49c5b) (w 0x2f4a6f9c1b11be5 0x1a6c0734bd3865a 0x1b743768ddc81cf 0x55234dc6ab12be))) (q (q (w 0x3a439240a98152 0x143c206850c9bbb 0x38ae19f8e2a881b 0x38be19b86310c91) (w 0x38c6450863f122d 0x38ce1be837b1889 0x38d648285c5120d 0x213a71bc9a71909)) (q (w 0x32c08d4e3986f6 0x24009874a9c77 0x28b43ff4e3d801e 0x240098746945b) (w 0x9445154e3f801e 0x14844914e418bf2 0x18c46b24e439296 0x391e31886469c8b)))))) (q (q (q (q (q (w 0x1fe2724c63b118d 0x84c5834e4b82d2 0x39360b48a9c960f 0x36da727c5d91625) (w 0x9442fc4e518662 0x17e64dd866a84a3 0x3572729c1371081 0x18f439e4e558482)) (q (w 0x2d84004800f0026 0x396603d882a9caf 0x324272dc07b1045 0x2bec3dc4e5d80f6) (w 0x397e03687be95f7 0x23f2730ce591209 0x5cc3cf4e639cb6 0x37ac4834e6582d2))) (q (q (w 0x35166a2882c9bd7 0x20c2704ce091159 0x84c4a34cef99de 0x4c6fa4e679176) (w 0x71c1524df58396 0x5fc3d04e69838a 0x300445d417f9cca 0x39ae0788dee9803)) (q (w 0x20c2736c1691575 0x242c737c7c500de 0x39ce0b288029ce3 0x9e43d581230f3d) (w 0x36f44574e759856 0x39de3c78a609b7b 0x371a73cc3751b39 0x2c0c41647138e26)))) (q (q (q (w 0x383e36c8e0e9b8f 0x1f5273dc0d31cd9 0x1f2273ec17502de 0x372a0c3c175030e) (w 0x3a066f68e7f8c76 0x214a741c06d0f39 0x3a16009800f0012 0x3a1e0b781690f8d)) (q (w 0x3a1c3e4817b0fdd 0x38fe49e8e3e82f7 0xf12742c9211d09 0x1ef46bf4e89864a) (w 0x1ff4297890a9d17 0x1b454f879c9d1b 0x32c2706ce0d0262 0x1ec65c4e8f8b3a))) (q (q (w 0x1fb427e891a9973 0xa541508e3e9d23 0xa6c0c88c749d27 0x3a5e0c883ac9d2b) (w 0x1f2274cc2031961 0x1e720c2c173030a 0x3a6e0c287a102de 0x242a4d5c3271355)) (q (w 0x10546624e9d9c6a 0x3a8653088b89d3f 0x3a8e4858e350ce1 0x2f418786ab1b69) (w 0x2a6c4b340bd8246 0x284c3c44a9b8a42 0xe0c1bf8c389d4b 0x20bc73f81910752))))) (q (q (q (q (w 0x28b2753c63b0cb6 0x14bc26f8ea70cb6 0x25240d58ace9d4f 0x2534595865f0ea2) (w 0x1d4645e88f310ca 0x3a9a567c65b105d 0x6445464ea78656 0x3a3c32d87509d53)) (q (w 0x1acc54f80770c76 0x156439f875b0e92 0x18ec56747519d4e 0x332c43f47518ea2) (w 0x1d440b0817b02de 0x196c4a8475181fa 0x1d463a88acf8c76 0x3a9e1c1837f1d09))) (q (q (w 0x644135854f1bfd 0x1714753887f172e 0x249c49286591c86 0x3aae2a985211432) (w 0x3ab649286d91175 0x20040c88ea710fd 0x384636c8e6d1c22 0xd6c45e86591d41)) (q (w 0x1eac707819110fe 0x1b47568e111162 0x1d243a086b30f22 0x3747478eab0ab2) (w 0x38460b787510c76 0xd6c1868c11172d 0x84c583834b055a 0x1abc72186dd0d9a)))) (q (q (q (w 0x259c09886590d56 0x22fc49489510db2 0x1d4431d832b1c22 0x23f23a8c0dd02de) (w 0x28f254dc8ad1536 0x345a51ec29b1d2a 0x196c73f4c1184f2 0xc9c0e181c5147a)) (q (w 0x13f433387510cce 0x390c60889249a2f 0x304633385211bfe 0x1d243598e0d1c09) (w 0x39fc32c8c110ab2 0x28f427e816f01fa 0x70c1938d171d1e 0x13f43338751038a))) (q (q (w 0x2cd61c38b34947b 0x249c73f8a9d145a 0x137c0b7832b0ca2 0x195431d80dd09fa) (w 0x2c1a3a8c4fd0ea2 0x252c35582ad0dba 0x76432c8967061a 0x22fc56789511252)) (q (w 0xc9c31d80dd02de 0x30460e28e14959f 0x1d441938acf0ca2 0x64473f4751947a) (w 0x14846f2837710fe 0x19744a88663124e 0x195c3a8863b02de 0xe0c3ff47518ea2)))))))))) (q (q (q (q (w 0x22bc14b8043074e 0x246c42688db1222 0x1ec6144a3d909e 0x6442fd4acf82be) (w 0xe9c14d81a08bf7 0x70c0e283910752 0x382c4b38e629a2f 0xe9c12581569bcb)) (q (w 0x38460d08e0d8706 0x2dda21cc43900a9 0x1e6a5bbc3830746 0x16246584e158c26) (w 0x385465784ef1cc7 0x39b630a879a9c2b 0x9441d34e159c2a 0x3a5c68b4e7f852e))) (q (q (w 0x14043904d178536 0x14342ac80a309fe 0x1b744f3873f160e 0x10c4355895f0856) (w 0x14840b789671542 0x1e0c3da4ea18262 0x1b8448b8ea9134a 0x10c5838a3d0ffe)) (q (w 0xc3c15682bd0f12 0x196448a8ea101a6 0x236c4888913115e 0x5bc486891b109a) (w 0x4c449449138c02 0xdfc6804a3d917e 0x340675481910752 0x1d4432d8e151225)))) (q (w 0x3a8608e81569227 0x244a474c19111d1 0x76457649138656 0x3a9e14e8cd695db) (w 0x1eaa576ce6d15d9 0x57c03687b70262 0x244e57689129cdb 0x2bb607980f50365))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1425454),(16,109962371203209),(20,14429773959),(21,932345738448478343),(24,117660630597718),(33,20771215915279992755492794126762762269),(52,918845935957803149),(62,109411771653779054783848495),(75,869298093920854161),(82,127242468005662085500534803),(84,39216688545572550453213186462837874828),(86,129206576603341),(93,64383048328715367900954771),(94,255922915880577923153822560825965732421661),(98,123616834470152191827386402),(108,1012654900665982928595003260938),(112,819738700904062999),(114,963853886832238615),(115,118477903405421912725274630),(148,117570471193471488694116358),(150,13577366650333239771184),(157,119859250954395),(158,8412728724089973891266),(166,8154330176473512747144),(173,1950162546862784544),(189,85772108308513),(191,85771571437601),(194,83569393541137),(195,83569393803297),(213,23757471843),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(229,107214464712872),(231,117660227911766),(232,1324087979945549830),(233,73146875104243433854066857),(234,6899893028269067485214),(241,1017922379652120710),(252,106115490029728),(259,124257230577833),(261,132504641470609),(266,747805852612901954708832616486),(275,1053937981860438154),(276,1053944579131490442),(277,1053944579064422538),(283,212523165492200682788326650029407069528578917757329434),(287,123708951240849),(296,1085495066230128813),(297,1067467472507240593),(300,14020088509750865256508),(311,8412728724089839567008),(313,13490380953),(337,7084382987553988771984),(339,1080969475564880016),(340,114363102093451),(347,91282459688027047539900463),(356,851282596369686674),(357,56826413423925238221193367),(358,1089973376486105234),(362,16242098231),(364,819750794995089425),(365,114859759342597481028821024),(367,63140865383266934065693321275441217602),(376,8302030241399372595339),(383,9335016377732847435862),(385,14942159963120948469778),(423,7121285486749288890539),(435,13578424996242584346664),(444,1139516821147680944),(464,1098982225142358168),(482,16980050101),(483,10551785325185745502233),(484,9298244509317973418185),(486,1135028616763613340),(493,1468216364308684806),(494,1468220762355195910),(500,118211392749703),(503,76472970819354333076275345),(515,1049431081818857606),(516,7674750867052342616200),(518,57491443542417847953778846112267059206),(519,16309035189),(521,14027399334),(522,103916131229862),(523,262473514573395310948597170186),(524,827043686533867342118183862342),(525,940939013525403965817992208413),(530,1053955576194228362),(531,1053962173263995018),(536,309514329630138465305336471574),(538,963870386016665623),(540,8154384211972057038987),(541,9298244509318241714379),(546,15906644173),(571,623994626214566603730171035842),(576,309514329630174497402702397472),(579,1089990971021205705),(581,123709823328401),(590,936828446482432033),(592,2028466291749516060052333485178886),(594,12470512451469814947858),(602,1089990970954121427),(603,981902380739747986),(604,1089988771796639890),(605,1089990970819895442),(606,1089990970954113170),(611,133605092679827),(625,117660629778465),(641,247614909629780805311978291224),(642,1103488023927365792),(644,596758131887771846590951170242),(649,8154447284910453022918),(650,133055739748507),(658,72846193360510444545245341),(668,8412710713539151020189),(669,101167351931015),(672,9335079445721964413122),(675,9335079443521531822237),(676,8597011493599558443158),(678,1135030266232520860),(679,34156139337730741036646417),(682,1085495067505336465),(683,66499000473371151367766155),(687,2535581007247682056356713288040480),(695,118211795427475),(697,16242262243),(698,80273610948675),(702,124806650757288),(713,66497856833787026402869393),(717,197919140020264),(719,123708950945937),(726,63145348290970494991996903881989120026),(731,16308953269),(734,1022436975872401546),(740,118210789040281),(741,16376144025),(744,2515288693821595332952751874785324),(746,37783211921949166198521888),(750,72846193301948804774600849),(752,1135039063399416012),(753,1135039063399415980),(754,1080994218401956012),(755,76171219020335037466517712),(761,5132053812472832844474402318196908),(764,1562817797959811164),(765,7896075760540889260118),(767,2974049),(774,9335016373882610393174),(781,134704335896755),(789,1675403390463148084),(796,1135041812513849524),(800,213862662717494),(807,123708011634841),(825,1103505618394939548),(827,139104395731128),(829,14351864145614343323654),(830,309519165923789313518227292177),(831,14499438098204019736582),(832,927847080649809937),(833,14315123789751604543522),(834,102816082665617),(835,15089733908562725388294),(836,15089887040847405711394),(837,3023169),(838,127558516850841),(839,3547451),(840,2373324208111935957114982991675444),(841,3350793),(842,1135020364116910111),(843,111225787599529900205940815),(844,10219946622982417875010),(845,86742825904327642453377050),(846,3449113),(847,3547417),(849,3416349),(850,927827288299659292),(851,3547421),(852,3023135),(856,3514655),(857,3547423),(858,14794739135668052885538),(859,14499591248083033849922),(860,215511930159158),(861,222108999925814),(862,1008919572671356945),(863,117579178034163979120885800),(864,155186539079191546771280519075977541050402),(865,3350823),(866,3186987),(867,224308023181366),(868,1445681871819456550),(870,3481903),(872,3547439),(873,282280554095039643588122443794),(874,11812519982),(875,229),(876,29319845736439718850330655),(877,3383611),(878,3416379),(881,101167351906350),(884,3350845),(885,80273610948709),(891,3547457),(892,96218878623889),(893,6494033124652764766344),(894,3187015),(895,129205167055014),(896,3219811),(897,14942313105852063088706),(898,15052993570294320398402),(899,3219787),(900,127558517186767),(901,3318087),(903,9335156008563756302530),(904,96218878656657),(905,16242098358),(906,9039931538342447481026),(907,262466865186225991416331452422),(908,133606435119305),(910,3481935),(912,282280555275775397087943393298),(914,80273610948638),(915,12507189738243388162054),(916,3383639),(917,3449175),(920,11585037196439035723823),(921,1507445),(922,2842911),(924,3514715),(926,1089951383434608754),(930,3023201),(931,1080944184179867760),(933,702641815480746012),(934,1053922586415644778),(936,58337422741633831140581401),(941,3383659),(942,3416427),(943,2974043),(946,11806425149669892284448),(949,26296350451642499535708185),(952,968389381894381715),(953,29319698112917294823981078),(957,35365286459720864111280180),(958,792357796103220073476047437872),(959,123709018448075),(960,2842959),(961,106390084321065885076029457),(962,11585118278274758623261),(963,837771247530205330),(964,1026919683100868776),(965,11806208973589243494429),(966,34156139261156903793066016),(968,3416445),(969,34155991763780352531103776),(971,37783101313559912312864800),(973,16376144055),(978,2312358119223893354409706884513798),(979,8892357580805304344770),(998,684627416971264024),(999,1085495067505270953),(1016,101167351906343),(1017,139104530268344),(1032,1026942225236975816),(1033,869297544769175725),(1049,1661881594719895584),(1050,129207046365323),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1058,9298244509318241714380),(1059,12765709898993713274909),(1061,927821796849270862),(1063,963869287847886934),(1065,981864992377716826),(1067,1008886590141939808),(1068,123617277192009961460531234),(1069,64080595611984007657504902),(1071,4612172457219889520669),(1073,127558651437268),(1075,104576695564619044209549341),(1077,1135006073687965820),(1079,132506319511759),(1082,15570837673),(1084,7600761188634916823101),(1085,14430101651),(1086,134152700878999),(1087,106115490046112),(1088,1914131004286173232),(1089,124258706972807),(1090,13960339591),(1092,1384601),(1139,16309428437),(1140,106114483200145),(1161,5111768917316847451061647208341529),(1174,1008905284121591904),(1193,133605361377478),(1194,13429788191944845393964),(1195,127558517137609),(1196,12322934001327489499206),(1197,13893189713),(1198,13893189833),(1199,3383583),(1200,2629919),(1201,1445673074652561430),(1202,12802603372845937917984),(1203,10551947470165694996502),(1204,113813212446865),(1205,72842392754699580916326432),(1206,8264979067335235330075),(1207,3383599),(1208,12986944725439260139551),(1209,1053955569616281631),(1210,1589803107410591770),(1211,1080943081916342302),(1212,120410952876179),(1213,100615380738099),(1214,113813212455110),(1215,11745411115),(1216,8412670175645416308881),(1217,68916594069877852527411339),(1218,8855419025868775497821),(1219,8855139778499468304443),(1220,3732416480631746550397719739105311),(1221,12987016787981636935697),(1222,120410416398475),(1223,123158188392481),(1224,981898531575644246),(1225,309517654212968340240143417392),(1226,132502896615594),(1227,837771247731761298),(1228,2629947),(1229,309514328670813196232205615135),(1230,127558516924591),(1231,3121505),(1232,963850593868234838),(1233,3121439),(1234,3514721),(1235,2892097),(1236,1445708812874547232),(1237,1085473625350676640),(1238,132506252288160),(1239,1292586425543950368),(1240,3121473),(1241,3383643),(1242,2892123),(1243,1562782060006162458),(1244,2580767),(1245,3121499),(1246,1134987379708313724),(1247,9335079445721024839840),(1248,118211460325578),(1249,11677589535),(1250,29319845722916825407553568),(1251,117660630564928),(1252,14362787870),(1253,96768768712843),(1254,869298093920985248),(1255,1139516820342284448),(1256,138552827887740),(1257,100617260753046),(1258,2892119),(1259,14315123807345938333762),(1260,6752183951195412414550),(1261,14430003350),(1262,133055269830720),(1263,1085473625686343855),(1264,12282364079),(1265,132504104657071),(1266,3383631),(1267,3416411),(1268,138554102481008),(1269,14430109903),(1270,1072111691360620170398830813226),(1271,12765664863547799822362),(1272,16980533480),(1273,128107466850390),(1274,1998905),(1275,12282355882),(1276,1085473625686253728),(1277,111612712575115),(1278,936862534228893835),(1279,1134992872366907451),(1280,8929061886975671803965),(1281,72842392754699580916334624),(1282,1597606),(1283,16174784685),(1284,102816149790859),(1285,14295695541),(1286,34155991763780352463994912),(1287,118211795402899),(1288,134702658117778),(1289,1876152),(1290,842274297670213779),(1291,3481969),(1292,1135030266030686301),(1293,1080987070167130256),(1294,94905289007684416478355482),(1295,11806208971939372072977),(1296,11745411121),(1297,9039931532844889342146),(1298,986406530189934742),(1299,15168299209),(1300,8412728724088966873233),(1301,9298244509318241452204),(1302,133055269535772),(1303,19647258443769736931311642),(1304,2028448957264014187361744988487686),(1305,2028404384168011861222355525255174),(1306,114363102060679),(1307,1914056233065988134),(1308,1418669620776599584),(1309,1445688469694529562),(1310,9298140900131283918875),(1311,34155991763778151360233489),(1312,309519165923766777377276010522),(1313,129206509420683),(1314,129207314800838),(1315,129205167063215),(1316,1008885487811026975),(1317,3481963),(1318,32644945066126123295170586),(1319,130303873360042),(1320,7896075754493575372886),(1321,11585073225236054728730),(1322,85767208951836),(1323,7121204408759574691976),(1324,20771479611373918284407259527203119136),(1325,132506252443855),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1329,1998953),(1330,13960339657),(1331,118211393167510),(1332,13577366650333239574576),(1333,14430101706),(1334,8412728729038447247554),(1335,7084252354570109820987),(1336,8855301946026721869968),(1337,8412710711340396249223),(1338,623994928667400459467789811856),(1339,13023964328122020233296),(1340,1507433),(1341,860217),(1342,129204361674891),(1343,106115020226720),(1344,16616688732438838669006218255830958086),(1345,58337054090517623562469515),(1346,1013428127953846422),(1347,8892357587952331268290),(1348,138554707345620),(1349,15101173920),(1350,106115221528736),(1351,113812742299787),(1352,116009685147786),(1353,133605361377430),(1354,1711436584052031545),(1355,37783101309056312685494304),(1356,106114617524369),(1357,36225641522068786905825204900550926358),(1358,29319808829410534100279318),(1359,10551929440923711389721),(1360,27808651491856696322809878),(1361,1292566082363932698),(1362,1914091971287842864),(1363,11806479192865420607517),(1364,1080987619922919581),(1365,37782916774058281973399612),(1366,73752592532275843088703636),(1367,8412728728488221728962),(1368,13356005721448725102666),(1369,37783101309056312685486112),(1370,16174940336),(1371,869298094524833945),(1372,104576031414278396255133725),(1373,10551803340134145040406),(1374,309519165813032273038830600224),(1375,5756068777307792465944),(1376,118211594543254),(1377,12765709902292852490266),(1378,869298094457725081),(1379,29319845736440270149648410),(1380,13577312604388730871887),(1381,132506319249577),(1382,11812593799),(1383,708163969013839053447290413078),(1384,123709018022033),(1385,13288415331),(1386,132506252337350),(1387,1089984369185931311),(1388,16376062105),(1389,133605092925647),(1390,1089990971021189321),(1391,309514329630138468605683433504),(1392,1508768004824694864),(1393,34156139369260888311283782),(1394,8265123242997524987979),(1395,15570755753),(1396,279807093454708262015361998880),(1397,1562802403186180128),(1398,1022435325195247754),(1399,1851561),(1400,14020088505352482938909),(1401,123157516910679),(1402,15168102569),(1403,37783212016548400826384464),(1404,8560307181378587918530),(1405,123159127916640),(1406,1999089),(1407,129206576603275),(1408,309517654212968340240143351840),(1409,1080943082922696735),(1410,1855536378965262368),(1411,94904624852840169098043423),(1412,1499305),(1413,12765561280205473407007),(1414,9003002017000365203609),(1415,14430126287),(1416,1418702609883824188),(1417,16175169744),(1418,309519165923712737481087778833),(1419,113261911916591),(1420,1134986279256449055),(1421,111230178284951948858630252),(1422,123708816728209),(1423,6788964831208191524912),(1424,2312442300053332916468614301057042),(1425,16980517057),(1426,958521),(1427,14430101585),(1428,10551947485558790660121),(1429,123615100291544634567647238),(1430,9298244509317973385424),(1431,106114684551229),(1432,106113609998385),(1433,37781330205425513064038426),(1434,1139516820946133137),(1435,4612208486017445355549),(1436,1932094823784398874),(1437,309519165923766794971811274812),(1438,122407096840658888262115334),(1439,27808651527870649867649046),(1440,100957333602311148436799560),(1441,8412728729037172129949),(1442,19647258430245742634549270),(1443,1049456923026841750),(1444,8412728721890346549405),(1445,72542670448848202592682128),(1446,1445724207648178236),(1447,13577366650333239771216),(1448,4612203982417885093917),(1449,14429634643),(1450,968389381022212263),(1451,11806479192865622065184),(1452,11806208973589042167833),(1453,34155991687204313848217632),(1454,12953510005),(1455,819734302320672799),(1456,819754099772031030),(1457,134704604553423),(1458,118211795869880),(1459,14020088509751939129436),(1460,14429085767),(1461,12766115223510536765511),(1462,1089990971021230278),(1463,132506319511753),(1464,1558361475721682970),(1465,927841582420582417),(1466,15168364745),(1467,58337496888945382551404692),(1468,12349513907),(1469,68915893012521213693763723),(1470,31737992437986521172475938),(1471,70124486732194071539032209),(1472,15168250022),(1473,1950141653927059482),(1474,14429634695),(1475,29319845686869884500394006),(1476,133055538454729),(1477,132502896590993),(1478,72846193301957052319531055),(1479,14429085719),(1480,1094477526137757862),(1481,968376736504135827),(1482,702640709861367836),(1483,106115490046128),(1484,7674696811761380884625),(1485,1589839395187032124),(1486,37782916796570231252451357),(1487,1085491767225467048),(1488,8929061901822569136274),(1489,14430052502),(1490,1080977169931051089),(1491,8892357580805304238225),(1492,132502896558225),(1493,14429905031),(1494,127558516859049),(1495,106114684551321),(1496,1135040162575450333),(1497,1135040163179430109),(1498,138554707419337),(1499,8634058125027915120778),(1500,106115489857689),(1501,15570837657),(1502,139103791669429),(1503,11806479192865622130720),(1504,222108395831336),(1505,118209849516185),(1506,14429905049),(1507,1589821252104241226),(1508,10883876259756947619846),(1509,1044959372793946286),(1510,1135040162306859209),(1511,1013430876330262673),(1512,139104396075177),(1513,6752269527285920612497),(1514,869287647553724561),(1515,106115020071065),(1516,11621863147636018077725),(1517,869295895300276381),(1518,7121294492848293650486),(1519,96768768688297),(1520,94905289007702009469853725),(1521,869296444452053046),(1522,96218677297201),(1523,968382784556294282),(1524,19647258443765338347929626),(1525,873796744135131270),(1526,579422437386256546727319519370),(1527,101167352111254),(1528,8080619775119255486618),(1529,873794544776331398),(1530,8043465016613079097377),(1531,6789122481387425939603),(1532,124259244040358),(1533,8412683688093364576450),(1534,8338896709048270700678),(1535,309519165923789295375412863002),(1536,8855274904080005603375),(1537,1589862480904314922),(1538,15369691343),(1539,14430101654),(1540,128107534688406),(1541,1008885487811289135),(1542,13577312602189237706800),(1543,16175087782),(1544,1089973376754573481),(1545,68917073748277462763585693),(1546,68917073748276362379264157),(1547,131951059927119),(1548,102259883458577),(1549,113262181089338),(1550,9664323631),(1551,113259361976367),(1552,13825605679),(1553,13577312602188029493265),(1554,123151745409071),(1555,106114214731921),(1556,927843788289327131),(1557,1080966175620202523),(1558,123159665098848),(1559,119861130215514),(1560,13825851536),(1561,7600923311624432263215),(1562,113262583087151),(1563,8929021365024385925136),(1564,1089970077414260850),(1565,1026926829993599151),(1566,564559297937638673671957897362),(1567,837768498281513018),(1568,8412526042313250930856),(1569,100617059385479),(1570,98967590600734),(1571,864790096045736000),(1572,1017931177355690118),(1573,133606434980006),(1574,851283146326794409),(1575,995415378779332754),(1576,7416311777694326096007),(1577,837765749569536138),(1578,12416573609),(1579,1089950282311917599),(1580,9298172442926029996188),(1581,64684283546847403920375894),(1582,833266548525547670),(1583,12322906976431257542726),(1584,968374537145409671),(1585,68916704768357243050016915),(1586,16376193191),(1587,9298172442926768193692),(1588,56826413405907541311021203),(1589,74055672595960283918885058),(1590,2957607),(1591,11745443975),(1592,1089984369185931295),(1593,1058448728514551943),(1594,106114684625056),(1595,1053911039865626654),(1596,968389380820631698),(1597,127556369473702),(1598,8412728724089973784721),(1599,1085466478122491934),(1600,8265100726655300206736),(1601,117660160565278),(1602,12987016787981905813536),(1603,1085466478122246174),(1604,7416311777694326096017),(1605,16175169712),(1606,128108340109522),(1607,12214755358),(1608,16241836062),(1609,8892357587952868163778),(1610,1139540463667871925),(1611,16241057822),(1612,981843547941068830),(1613,12765628834750780792858),(1614,1089984367171985425),(1615,869298093920878737),(1616,1089984367172116511),(1617,1135026959375114270),(1618,15168037033),(1619,981896331680506002),(1620,123708951314577),(1621,869297544702066861),(1622,76473561164692741804105885),(1623,106115154460838),(1624,15570837687),(1625,869295345208991904),(1626,1080981022584717456),(1627,9298212923638247186507),(1628,64685132092541504829382687),(1629,1103483076057931942),(1630,7932969248690120614038),(1631,968380035240485014),(1632,8929233021562488823895),(1633,1139516820946280621),(1634,8929061902373466046630),(1635,626471413208890032881357258924),(1636,941344690761965702),(1637,869298643206905886),(1638,129204428857483),(1639,1085473625149415454),(1640,132506252353583),(1641,106115288629278),(1642,15771516958),(1643,1135039612953428137),(1644,118211594494136),(1645,869297544769044637),(1646,106115422724249),(1647,896308694488260742),(1648,981870484633411611),(1649,8855364996965891448886),(1650,7121262966551994310710),(1651,4624946526731039330177480918401192),(1652,6789217058629136621704),(1653,927841588460568607),(1654,12987016787981637378080),(1655,1135030261869674529),(1656,73146875099735434166681735),(1657,15827869418528436387869),(1658,1139516820879220912),(1659,869298094457921712),(1660,37782916841612276182507549),(1661,16175112368),(1662,13577312602188029632529),(1663,309519165923789313519502458912),(1664,4624867290104531573915252033724550),(1665,16242204843),(1666,869283245211238416),(1667,869291496851218592),(1668,127556033904821),(1669,8265069165717538734161),(1670,7121271967153038532638),(1671,1053967119656853683),(1672,101167352135855),(1673,68915929865478614002499718),(1674,72543887969990812848455824),(1675,623989486767011060931932389521),(1676,123159664549984),(1677,133055941099616),(1678,12765628834200420999194),(1679,1058442681200779430),(1680,37783211917454912755327005),(1681,1049431082355728518),(1682,968375087236792473),(1683,9298262516566905512115),(1684,8412557571359201657000),(1685,564559297457987292910505246854),(1686,8412526040113757872262),(1687,869297544769167533),(1688,1135041812513841332),(1689,68915893003520062491336849),(1690,6936818042713054355603),(1691,13023964328121953026096),(1692,153824247165813226898073070772647151149090),(1693,102816082665638),(1694,102816619552907),(1695,14027399352),(1696,9298262511619103187123),(1697,6936818046012461760659),(1698,1080943078694838302),(1699,100617059377297),(1700,968375087236792467),(1701,8412557571909225906326),(1702,14362239006),(1703,16308322334),(1704,7651278878),(1705,1507497),(1706,1581225),(1707,124806986391724),(1708,810742502202212376),(1709,1053941280395296874),(1710,1026919682631098536),(1711,927840490828922958),(1712,828762948898177171),(1713,819754099772031091),(1714,16376537272),(1715,8633778846316015902747),(1716,119858982183002),(1717,264946977058585753522872246294),(1718,96768768655403),(1719,8633913996085943459883),(1720,123157517066336),(1721,1139516820946329760),(1722,85768014356507),(1723,6862891406993494630427),(1724,963872585039691799),(1725,963870386016215063),(1726,1008885483583037465),(1727,8412526040113757683728),(1728,102264245534767),(1729,128652524994607),(1730,91282533105681783916453926),(1731,131953610063959),(1732,133050571571247),(1733,1085495067438088337),(1734,1094495120404390089),(1735,10551803352778528759833),(1736,123159127523375),(1737,11806425149670160719904),(1738,11806208974138932191257),(1739,197919140020263),(1740,101716973510795),(1741,41875225666782005104206695762565955729),(1742,869298093786661009),(1743,27808651491857247890653210),(1744,6936696433977169379421),(1745,117657408553007),(1746,117659422294102),(1747,132505111175313),(1748,123315045737123898500644930),(1749,6863017558368784269427),(1750,1080977167783157791),(1751,91284746309640615218200616),(1752,111234162421339913628229664),(1753,50180385215554181418736295569766285346),(1754,1288112508703596570),(1755,1974456),(1756,129205167120559),(1757,117570950840342602533978122),(1758,7896044218846057586715),(1759,9298244509318241452203),(1760,927825089276403736),(1761,11745443889),(1762,123708950970513),(1763,131951059927087),(1764,8412728714191080497297),(1765,1089950282311655455),(1766,106114617319467),(1767,8966203112692465148098),(1768,11806208974138932199447),(1769,124257096294505),(1770,11584825526706189361181),(1771,11812593833),(1772,15200626076827052007456),(1773,9298262498974652268700),(1774,6752197464743073595422),(1775,12282355761),(1776,132506923172013),(1777,16980025497),(1778,708167596529302768272017711126),(1779,1445717610041507888),(1780,1744450650320982378149293051691014),(1781,131955220676655),(1782,963849490866233375),(1783,963883575726694431),(1784,64684652517760970174881823),(1785,7158165463545855164550),(1786,8412544060560386654376),(1787,7600716159789226647583),(1788,34156139369260889183739936),(1789,927847083938291759),(1790,104576695564622343550132250),(1791,9298140877039728304144),(1792,9298239962829606625341),(1793,8855419025868774957083),(1794,981863889644150815),(1795,100066027823132),(1796,113262181335098),(1797,113262180384815),(1798,66498041350774506225090708),(1799,460560846300209164299276648479),(1800,37222846489990919943957538852339613840),(1801,8043708243427744768027),(1802,133605092761783),(1803,1900739),(1804,3813563557017258452111071658619218261641871366),(1805,599228871227114101085806264351),(1806,76472675437228434505547921),(1807,8928926761944420720733),(1808,119859250946183),(1809,6863008500583537827867),(1810,7674750846159474008204),(1811,66498483964537087903039633),(1812,16980287672),(1813,16174620825),(1814,37782510941182860168790047),(1815,16308936857),(1816,131955758121072),(1817,851283145185796126),(1818,8855491110951476633678),(1819,11843318655411913613344),(1820,64684505060910222651138134),(1821,7859141725703172726920),(1822,8412526040113757782044),(1823,1080962878159519856),(1824,9298244509318241558704),(1825,9298212975316300472413),(1826,133606837518517),(1827,133606233538741),(1828,117660630016064),(1829,7084252339176946802719),(1830,3579078226246335963158),(1831,139104395854029),(1832,16174735513),(1833,58035339130936131205513280),(1834,1026919682966642856),(1835,8929251052458102587560),(1836,128649974636591),(1837,119852807872559),(1838,133053121421359),(1839,1053921484755820575),(1840,128656685744175),(1841,109414360473767),(1842,702640713216827423),(1843,8855491099955487432747),(1844,1080963428250927248),(1845,62266431907618142080589855),(1846,708167595791243854139286085654),(1847,138548129792079),(1848,138552290705532),(1849,8264843959342521901073),(1850,594267439663627308493114171419),(1851,15200680128819680215100),(1852,869297544030847121),(1853,10552217707035870093341),(1854,864774697848676383),(1855,1085495066498629805),(1856,1089988767231893535),(1857,684626311351885848),(1858,981883686357368922),(1859,702645111263338527),(1860,16980041909),(1861,810742502202146832),(1862,9298086840441269624910),(1863,16174817463),(1864,9298122867041077305433),(1865,7121253957702868148336),(1866,106114214764689),(1867,869295894964707473),(1868,106115154452649),(1869,83572548182049),(1870,9298240005716868702286),(1871,8929075414271926919334),(1872,8117414155483744403483),(1873,940910601039015841510602686524),(1874,828761299496566952),(1875,1135039612953567401),(1876,869295894763380881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea489c65d1225 0x1934231858908a2 0x2a842058db7122e 0x2434218852108b6) (w 0x33da755c91b115e 0x2d2c15281a106fe 0x13fc20b4cf7838e 0x2a6c218846908d6)) (q (w 0x240448589071542 0x1ec0b788ad11fa 0x308254dc5531432 0x37dc0208a9b1a02) (w 0x2a6e1958a131d1e 0xeec218845b1381 0x20f40d689bd10a6 0x3aac6a48a9b106a))) (q (q (w 0x1d440b785ab0cbe 0x1ff254dc32b195e 0x241c7468c291482 0x398403d88ad1216) (w 0x3a3c6108d011853 0xcac5098def1a92 0x2ffa730ccaf004a 0x1ed42fd87ff1b7a)) (q (w 0x2454747891700da 0x6b26dec91b115e 0x115c24a83cb131a 0x48c5204e8d804a) (w 0x1d343a58eab8a5e 0x3ab641e89bd0e8e 0x3404756842114d5 0x352474783e71d1a)))) (q (q (q (w 0x19947308a271b7a 0x32bc0128a9b0ae6 0x34c48987510aa6 0x308254dc32b1426) (w 0xba43cd4dbd88ae 0x2a6c05882cd1cc3 0xe0c5bd4a9b9226 0x192426b863896f7)) (q (w 0xb3405a80ab1c1a 0x2d2c67b81a11d4a 0xc3a055c32b061e 0x1ffa05ac32b1cc2) (w 0x236c48888af0086 0x2e427b891b109a 0x3a9416685891d52 0x3a3c05580b51962))) (q (q (w 0xab4188855304ae 0x2a6c055c32b061e 0x3f40b787511226 0x22fc109894a816b) (w 0xc9c4898c109537 0x34cc65540b5816a 0x49447e4e0d9a52 0x1acc0af807b0ffa)) (q (w 0x198c50c85590e92 0x3cc7068caf1a02 0x34c6108def01ea 0x34061958a130aa6) (w 0x9ac3da8a3f122d 0x16247068cab09ea 0xc3c6a583110b2e 0x37be1958a131962))))) (q (q (q (q (w 0x1ffc1bb8df110fd 0x3a826f8c90d153a 0x1dcc067843f0886 0x116c50d849506ee) (w 0x2d2c67b84570342 0x2d941eb40cf8aa6 0x115c22c84730776 0x37c41f380f3019e)) (q (w 0x34c6808a270cc6 0x284c33085731bde 0x5bc07e82570656 0x3a3c05a89130ea2) (w 0x16245b640cf9aaa 0x3c657863716cb 0x19246588a131a52 0x4dc0ab4d018656))) (q (q (w 0x92c26b84db0342 0x32ac31c887f052a 0x37dc68081c706ea 0x198c65c8bab01e6) (w 0x32ae19586490aa6 0x35045a584db1c21 0x352c70683571a4e 0x284c3248cab061e)) (q (w 0x3f42a982570656 0x3a3c06780b51226 0x4bc03b86869957 0x1acc382815f0256) (w 0x19ac57b879908d2 0x243448b85c50a42 0x213446d8911122a 0x134c5b6484d9236)))) (q (q (q (w 0x115a488c3e7161e 0x2bdc188845b0b12 0x21342e2852101a6 0x246c48a890d122e) (w 0x165c31286631222 0xcac65886490cc2 0x244c0b78cab109b 0x33c28084ff016a)) (q (w 0x15ca05ace8f0ea2 0x355405a40cf8cc2 0x72c0048d2a816b 0x2c8c05a4913801e) (w 0x23f454e87fc9957 0x2d24c2c98508c6 0x19544c24d018ca2 0x257c39f85590aba))) (q (q (w 0x34c6108b35159e 0x32ac05a816f0656 0x1b459a87b4930b 0x32ae4868a9d0ffe) (w 0x3cc5878e290975 0xcac32a80d31956 0x2d43a8816f130a 0x9ac51b49859a02)) (q (w 0x2c1c5cb82130dbe 0x22bc17f8915121a 0x304432a8653197a 0xc440e6830f055a) (w 0x34043a889850656 0x2db465c42ff816a 0x18cc32a8cc50b12 0x3f465886490c6a)))))) (q (q (q (q (q (w 0xa546f649858656 0x244433a884f172e 0x304432a86490c6a 0x1d4417f89850656) (w 0x2d432b8d01016a 0xbfe67986e0816b 0x9ac6a28e970fdd 0x20b42e28a69173a)) (q (w 0x1d462cb8cb08ceb 0x332c5cb826b0be2 0x197c411841b0fde 0x20ac32c882f1822) (w 0x20c440b832b0cea 0x2d440f882d08c6 0x1a3c4d98a170f22 0x1d2439f87430e82))) (q (q (w 0x21fc74a8cca930b 0x20b44c28c84946f 0x2d440f8cb10b3a 0x28de0c88a36930b) (w 0x261429787ef1842 0x1e824c2c0b51062 0x5ec0c28cab946e 0x2d407e8985030b)) (q (w 0x1fbc2368caa930b 0x1a3c50b8be10cea 0x328c2ac87490e86 0x196432d882b1046) (w 0x19d6416832b1062 0x35143d08751147d 0x208a3a8c0b5105a 0x106c4158a3f8cbe)))) (q (q (q (w 0x1a3c4d9879114c2 0x15643a4873f0e82 0x28dc3f7852f06d2 0x205c33a882f0ea2) (w 0x2d4747882d1062 0x35142a787a08ceb 0x11cc7464751905a 0x145c65783d71382)) (q (w 0x2c3c50884f5094e 0x168c70a83e71222 0xcac3248cb110f6 0x19d427e88211d1e) (w 0x20a407e8553030a 0x145e4c280b5103a 0x33dc4c58c031989 0x154c12b8d450f42))) (q (q (w 0x25d233ac82d01fa 0x148c56385590c1e 0x19d459a87ef1aea 0x19dc0c286551046) (w 0x205c329882b0426 0x194460880b5105e 0x61619580fd0a2e 0x18d43198b651989)) (q (w 0x32c432488210caa 0x2d4328818509fa 0x2c6a0c2c32b0a2e 0x19ac530862506b6) (w 0x1d0c3a08a170f22 0x28dc3f7852f0ab2 0x20b42e287510b8a 0x198441588311d1e))))) (q (q (q (q (w 0x328a28bc0b5030a 0x1894418866b0cc6 0x207c33189108ceb 0x19d43ca8a170d2e) (w 0x165c2ce882d0b8a 0x13f44108cb10c92 0x20c4330882b0a2e 0x2d605a81850cba)) (q (w 0x2d40b08cdb02f5 0x195c195818501fa 0x38b442740b5830a 0x18c4742886b187e) (w 0x359432d8ea71cfe 0x61632c8e150b3a 0x1f1c15e852f0179 0x21fc14a81911ab2))) (q (q (w 0xdfc6ac40bd972e 0x2f475587c71d52 0x1f9c3f4806d0f3a 0x2f605a87d30fda) (w 0x153c3d58eab0f3d 0x397c58c85178b8a 0x21fc13581971606 0x38fa2a7cab7172e)) (q (w 0x287233acbd70706 0x19d4615880905fe 0xbfe4a788bb128e 0x19d65eb83831ab5) (w 0x1d2418786b31cf5 0x14bc0218559055a 0x217449b8675100e 0x19d645c894b11d6)))) (q (q (q (w 0x19de00981ad195d 0x3c0e587890012 0x1e7a3a8cbd70706 0x9e473a87ab17fe) (w 0x65c28bcb190a2e 0x16dc1c88249175e 0x153c17f86750ea2 0x61432c8a13017a)) (q (w 0x32bc30a8646817b 0x5ea0c2c1d90b4a 0xe4230acd5906fe 0x92430a87510b6e) (w 0x284c0b0887f075a 0x61405e885d830a 0x345c30a40bd816a 0xeb412485530f3a))) (q (q (w 0x35fa0c2c1610752 0x5cc73287bd17ae 0x2ac5c187488c2b 0x4c40c286d90ab2) (w 0x1fb43ef852100da 0x1e7a055c0b50fa6 0x1ebc3dd87a30086 0xab403687c50f56)) (q (w 0x1acc73680d3061e 0x63450c85590e92 0x6162a982571696 0xe443d1c2f30f35) (w 0x21fc1d687510492 0x2ac5098185032e 0x2f4608865f1d1e 0xb946928a2c830b))))))) (q (q (q (q (q (q (w 0xeb43a882491c7a 0x6140b0816910fe 0x2f46088a130156 0x2f6c6ac40ab8cbe) (w 0x1e743e38ea90322 0x1fa43f3806d1d56 0x2ada0c2c7d30fda 0x19923a8ca130ea2)) (q (w 0x3a46148ead131a 0x784323830f0b12 0xe4420a82f305ca 0x145c0cb83ad052a) (w 0x1d442a7867505fe 0x2d40558e8f030a 0x2c7a17fc0bd1822 0x201c2e2835b04d6))) (q (q (w 0x33bc1d483ad1012 0x1d4417f816102d2 0x2ac74781850aa6 0x2ae05a80bd1822) (w 0x3aa40c885051ab1 0x196460886491d06 0x181c3bd40bd816a 0x50c33784c905c2)) (q (w 0x11a423586a30f22 0x34c0af8b870d56 0xda402182ad061e 0x3a1c3e3852f0246) (w 0x1f4c3f687e9017a 0x2d43f187cb0fae 0x1d42055ce8f0156 0x2e5a05ec6591822)))) (q (q (q (w 0x36f2170ce6905e6 0x331431c85891436 0x196412b82ff85c2 0x3a3c2a986491962) (w 0x21fc1248dda8993 0x1324282c197175e 0x2ae05580bd0c92 0x154c50c8e0f1c09)) (q (w 0x35540c287510cb6 0x2d442e80ab1d1e 0xe4205ece151bda 0x2ebc43f84c9852a) (w 0x1d442db80bd032e 0x2ac7478d55030a 0x154c17f40bd816a 0x3a3c658864904ae))) (q (q (w 0x6143a88505017a 0x3a3c05a8d550c92 0x11b453440ab8156 0x27b441687a10eee) (w 0x332c1358ccf0536 0x2f5c55b83ad06b6 0x2d43e4818d0426 0x205c32c882b1062)) (q (w 0x351433e40bd8156 0x14bc3d08e8f105a 0x2ebc2db84c8830b 0x20ac0c2819710fe) (w 0x205c3f783690cb2 0x2d43e480bd1062 0x2f0c6a640bd8156 0x1f2405e8185905e))))) (q (q (q (q (w 0x3a0a055c0ab016a 0xcac05540bd91d2 0xc9c05e8d588157 0x1b43e440bd8642) (w 0x2b1405a8b350f3a 0x1f2405e80ab070e 0x2ac05a8387158a 0xbfe32880aa817b)) (q (w 0x3564264c6350f35 0xea41d381a1052a 0x304405e80ab0aa6 0x35620d0c2ff016a) (w 0x30440d083850702 0xcac05a82ff0156 0xe0414d8e3c8343 0xea41d68a8d100a))) (q (q (w 0x14160b081691cca 0x386c31d8523124d 0x37b40cb860c8a2f 0x19545e18a2d0a2e) (w 0x18ec650454f8652 0x2aec4b388008c1b 0x68417f854e8c73 0x2ac28280ab017a)) (q (w 0x2f60d08329017a 0x2f0c4108651192d 0x2f405581a10652 0x2f605a8dc08157) (w 0x2f433189110c91 0x2ac32e832b0fba 0x19743f5863b016a 0x283205ec0b50156)))) (q (q (q (w 0x32c4409859704d6 0x39ac47d852f1a96 0x28b4306891b122e 0xca45e180ab19ba) (w 0x37bc0698a9c8343 0x2134260850c85ff 0x2bdc3c783f71366 0x19242cb86250cd6)) (q (w 0x171409282ff1962 0x246c48b8915121a 0x198c57a8a190a2e 0x15cc2a98a2d0342) (w 0x2f0c0558cdd0cc2 0x19745098e8f0652 0x2f605580bd0652 0x584743837710fd))) (q (q (w 0xdd474c8e3c8343 0x284c43f8baf06e6 0x5a40d0832919ba 0x2f605580bd02c2) (w 0x6860ec82030b1d 0x2aa17fc8051c79 0x61205ec0bd0cae 0x2d43e483290cba)) (q (w 0x37ca055c0bd0156 0x37ca05ac3bb0846 0x245a05ec3bb0842 0x24920c2c7e909fa) (w 0x13f4457432994c2 0x17145ce44c18fa6 0x178422082528a0b 0x9441d542538bc6)))))) (q (q (q (q (q (w 0x101401f4251852e 0x27e228bc089011e 0x824691454f8706 0x38617c80e08bc3) (w 0xc22f1c29b1d25 0x1b5c43145fb8bf6 0xf261e883c88c1b 0x31a21eac3d50a11)) (q (w 0xf445e645098162 0x191e2bb8b7c87a3 0x37222bcc5790ba1 0x39d46a245d18316) (w 0x17ce0e385f28ceb 0xd9a021c1690085 0x6a45404367836e 0x17760e485dc8353))) (q (q (w 0x264a1e5c3cb07a9 0xa642ee43d586c6 0x19f61e78c808bbb 0x89a123c2471ab9) (w 0xa6c65947518482 0xc861908d728fc7 0x1f6a409c5c5125d 0x2aea426c79d00de)) (q (w 0xda43b5485d81ba 0x22be64b882090c7 0x23ee457819d1d01 0x1fda49bc1271019) (w 0x1e7a4bac8b10a52 0x2afc3e4498582d6 0x20c40b1880c9317 0x20b40b18808901b)))) (q (q (q (w 0x27e61bf892c9327 0x287624585311451 0x26164c581631309 0x19da51bc0ab1a35) (w 0x72c7528009001e 0xcac50983731d32 0xbcc6b246778492 0x49c5204a818656)) (q (w 0x2afe16181b0953b 0x2022562c06f0f89 0x2c0e3f4882d10ba 0x209258cc9e1003d) (w 0x5fe0bf87b91ce6 0x77458dc61f0619 0x245c58188ba966b 0x2cbe1478b2e9607))) (q (q (w 0x1fa24e6c3831399 0x20343f649939326 0x2d960ce8c20901b 0x1efa5bec1631005) (w 0x1bc4834b8380de 0xeb40ce87c4973b 0x1f025e1c26b04f2 0x67460b4bcd80de)) (q (w 0x74e0e281d297b7 0x30425f0c19d1839 0xda46ea4327864e 0x208c2948a9c97ff) (w 0x2a7640b882b0fde 0x2a164ed8a8518f9 0x2b5254eca9d1059 0xf241eb4ad587ce))))) (q (q (q (q (w 0x300e32f85310a66 0x116260bc13706b1 0x1e8260ec3b90776 0x26144c587ef02ee) (w 0x1af635e87b882ef 0x1e724c2c06f0f55 0x30a63e4898b80de 0x326a615c2890759)) (q (w 0x49c2918c85136a 0x35d4670882298d3 0x325e1c28d9c9903 0x3572655c2c31a91) (w 0xae461e4cb3842e 0x77418689e10586 0x25e607989789973 0x32f613282450a2d))) (q (q (w 0x61e73e81871031 0x1152667cdfb04b5 0x2e45d04cdb80a6 0x118c62f4cef8626) (w 0x1fe40998e5299e7 0x316a67bc81902d2 0x1b241cd4c5b81e2 0x20ce41985f08d93)) (q (w 0x3406061818b0225 0x38740a983890025 0x30c01c803b0a8e 0x346e72588189a2f) (w 0x143c28684c5082d 0x6040ba87ee9a47 0x5d440f41819a36 0x5d43924d1b918a)))) (q (q (q (w 0x60467b81331a53 0x34a6694884099ef 0x55a695c78118bd 0x1e9c22b4d4989b6) (w 0x35fe1b0834a9ae7 0x291a228c7a708a1 0x4dc67b4d9d84d6 0x25ec1a44cf78302)) (q (w 0x25ee37a86e10732 0x32ca6dec2ad0e61 0x32ce133826903fe 0x272e61d89cb001d) (w 0x299c00a8c6309e5 0xef41dc84ee94cf 0x37061e8849298c7 0x16062bf85810bed))) (q (q (w 0x1ff4456852915e1 0x1a3c1a545f791fa 0x2f9c0d98bf895e3 0x17b26edc3e710f6) (w 0x38d42fb4ded84ee 0x18842c483128bef 0x14626f7c4f309ea 0x15ca6f8c229009e)) (q (w 0x81c6084df7906a 0x340578bec9823 0x35b61358d6c97db 0x10d26fdc28116b5) (w 0x119c58a40e181c2 0x119e1f284f0886b 0x2982289c5130ac5 0xa41144e0586de)))))))) (q (q (q (q (q (q (q (w 0x318c5fd4e0d800a 0x18942ea4bfb92a6 0x17563268645062a 0x12a432489970c45) (w 0x33f445049978c5e 0x22fa67ec8930f52 0x1fdc45c88bb1c0a 0x335e0fb8cd69c1f)) (q (w 0x38465cf859d0b1e 0x167431b83410c99 0x188a70dcafd15de 0x2c3a71ec4d109ae) (w 0x109c22c4e4b89a2 0x24f447883d69ca7 0x1a2e34583969cbf 0x367a730c9f7003d))) (q (q (w 0x1eac208821306c6 0x1ecc3df87b70f8a 0x9ac132801f04ea 0x34ae6958c9a9ccb) (w 0x39a645888ad1172 0x227c3fa8a411141 0x326c4944e6b914a 0x13ba739c94b1216)) (q (w 0x100c1fe86450c26 0x24de49b89289ceb 0x248a51cca390695 0x39ee28683298652) (w 0x39fe3c889e71ce6 0x7a740c58917cd 0x16045964e838452 0x1584596c6510cb2)))) (q (q (q (w 0x1c8c0f686b49d0f 0x2d5c16d822f0af6 0xe6433784c5094a 0x2ccc1098972898b) (w 0x399c18d8a388e47 0x297c13b81990fd2 0x2a746708e6b0e46 0x17547408229003e)) (q (w 0x3742391c9ff02c2 0x104439d8aa10dee 0x242c49489371ce6 0x1c8c41888a51296) (w 0x33e2391c16113fe 0x231446a89378b8a 0x23443fc88c9119e 0x200464d880692e7))) (q (q (w 0x279c1a583690ffa 0x338431c86ab0dba 0x1fbc49b882c9473 0x2a76411881f1056) (w 0x994069820d1471 0x193425983a309e6 0x8a40148e81035a 0x30c40b0865d0cb2)) (q (w 0x6747388659153a 0x1964328872312e6 0x28c26247238cba 0xd2c73f8349034e) (w 0x1bb43c886dd13fe 0x1f4a051c6ab12be 0x1cec0cc86b3078e 0x1bc55c84c58f56))))) (q (q (q (q (w 0x22b445c87f7024a 0x1c8c40b888b1162 0x197432c851b1d0e 0x2d5c1068e648e47) (w 0x257c36e86ed0696 0xbc42a84cf98d56 0x1e3c73d42f1841a 0xd2c37086db0e72)) (q (w 0x125c2c4897f1ba3 0x7c06984f309ea 0x338467c8c210c72 0x37424bfc9ff153a) (w 0xbc624b84d105e2 0x17544bf819918f2 0x584328851b13fe 0x2a74670800d0cba))) (q (q (w 0x99c618497f8cb2 0x192432285890746 0x31e407b861309ea 0x34002819b033a) (w 0x33e44bf897299f3 0x1fb24bfc6590ca2 0x2a843e280db0332 0x242c494841100de)) (q (w 0x25fc41888a51296 0x58432c86510a36 0x219c09284c492ff 0x22e445f87f700de) (w 0x205c44588b1115a 0x19443918e8712fe 0x214a262c65d0cb2 0x1c943a6884b1ad6)))) (q (q (q (w 0xc4a391c0d301ea 0x13cc4ec86210052 0x131c32c84df0e46 0x242c6b589288e47) (w 0x13ca425c8311296 0x28c31c80d305e2 0x180428d84df13fe 0x2a74670865d0ca2)) (q (w 0x38544b942f18cb2 0x1c8c32c865105e2 0x274a178c51b02c2 0x1a54279801f0c42) (w 0x24a42088aa101a6 0xbc4418894b1216 0x194432c851b1d0e 0x37ba178c4c502c2))) (q (q (w 0x179c32e88171b6a 0x15840b086590ca2 0x19aa2f3c65d116e 0x383c2e288a716ba) (w 0x1acc3c785e71176 0x49455c873b1366 0x22b445c88bf0fee 0x131417888171162)) (q (w 0x194432e86590a36 0x5c40b3879e85e3 0x1ec54c801e898b 0x8343c889730bee) (w 0x18e451c86ab0146 0x28e4258a9d19c2 0x1f9c3ed89370fbd 0x179e54e81631326)))))) (q (q (q (q (q (w 0x16144cb80b11c79 0x13cc277865d0c8a 0xbc4633867309a2 0x49473445f78ca2) (w 0x188640b88b10fee 0x1ff44008d2b100d 0x203454e8ce10bce 0x3c447384930146)) (q (w 0xf6406986210bee 0x116c26884ef09e6 0xbc42b48a8b18ce 0x180428d84df079a) (w 0x28e32e86590ca2 0xbc62c083c91685 0x28c32c86510ac2 0xf3636b8a868793))) (q (q (w 0x28c29f83c90ad2 0x1e8421a88188793 0x160640f882b105a 0x24844818d6b1271) (w 0x17de03787b68bcf 0x18c41a08c551861 0x18861ff864d0c8a 0x1401482291861)) (q (w 0x188427784b301ee 0x146c06985e71686 0x64c2c0818f0cba 0xf240b080a3032a) (w 0xffc5a140298cb2 0x13d430986d70c8a 0xa6051802909e6 0x2d0a1e4c1310a19)))) (q (q (q (w 0x15a473a85e78dae 0x2b12014c0a30052 0x31f456246218326 0x20c448586210ad2) (w 0x19440148621928a 0x2612014c0a30a7e 0x39d42b446958326 0x205c4568b430d2a)) (q (w 0x19740148723916e 0x1cd41e440298146 0x1bc3de480d92ce 0x2a1c24689031052) (w 0x2332178c53f05e2 0x240c49c87bd086a 0x2322425cb491cbe 0x248c3db8925086a))) (q (q (w 0xf5418a8988886b 0x1ecc46283630502 0xf5671a890711fa 0x251c3df82810ef9) (w 0x257c20886ed119e 0x34c18a89671542 0x30223bec4f319b2 0x184c406864501a6)) (q (w 0x1964328877d092e 0x160442583d5086a 0x5842b081950326 0xa42a1853f0a36) (w 0x194432c80a305e2 0xf5673a84928053 0xf5421ac6d718f9 0x150c29f80290ad2))))) (q (q (q (q (w 0x194432c80a305e2 0x28c29f86510c42 0xa632e80a30e46 0x27944d98b6b18bd) (w 0xa1c61840a38822 0x1f846be882485e3 0x185449643d59d36 0x158668d88fe8a87)) (q (w 0x16064978175119d 0x34aa30ac1751191 0x135c57e46218262 0x1944596843f0a96) (w 0x28c58247238052 0x23140c487b28efb 0x28c73b418991fe 0xbf404e86d29097))) (q (q (w 0xd240f6827b05a2 0x1a3c5ab839912ce 0x3a8c3cc86f70d66 0x23f4462813106c6) (w 0x27640f8901120e 0xd8c58589bb14c1 0x24744978ae5104a 0x234249bc8cb1262)) (q (w 0x1cec17e86f7177e 0x20b44508d6b1616 0x24e6208877d08c6 0x24924a2c5c514ed) (w 0x25ea49cc9391566 0x2c2c1b180d30e72 0x20b446881311ad6 0x25ee208877d08c6)))) (q (q (q (w 0x32142e283631735 0x24e44bd89251192 0x34c5a98e7e9273 0x118c6428b870e82) (w 0x233c4a3813106c6 0x27449c882b1246 0x196449b86510c02 0x20b4231884a813b)) (q (w 0x191a425c36302ea 0x8bc0f883f506ca 0x29a434b85b314c2 0x188450b8a4b0f1e) (w 0x118c2e287371366 0x2064468883f1616 0x208a117c4111096 0x160441546158c2a))) (q (q (w 0x158430a822f0b03 0x196428d8937013a 0x20c204ec0290e46 0x2354231877d02ea) (w 0x252c4858929129e 0x196428d809d126a 0x27639186510052 0x156c3be89451249)) (q (w 0x26cc24b83c8845f 0x156c069873f09e6 0xdfc0fc483f8862 0x6446aa8d5f1097) (w 0x23f441f8ba511d2 0x7a49bc8ff103e 0x1ee403d85b31b9a 0x2c2c39b806f1496))))))) (q (q (q (q (q (q (w 0x24bc57288250b8a 0x23a49cc931123a 0x152c00f8447051e 0x34c27984d100f6) (w 0x2e9441681911ad6 0x146c3be845b08c6 0x118c11744478a9a 0x8be28d8447124a)) (q (w 0x248c4a38463107d 0x24dc49c822f1056 0x19442a686590a36 0xe419c814c845f) (w 0x2f5c4748d5f029b 0x5bc0b987db0f66 0x111e0b088ff103e 0x1e3c2f78b3114c1))) (q (q (w 0x7a41fc5c50eda 0x1f45308d0b165e 0x26cc525878f107e 0x20942e28b0b0e6e) (w 0x24c448e892f15ca 0x2f5c2f18bae926f 0x5bc0b987e90f82 0x20fa2f1c161105a)) (q (w 0x5842f184630146 0x23a45ea8e848bc7 0x5cc3ef87b717ae 0x5842f1882302de) (w 0x23a40a68d5a8bc7 0x5cc3f387bf17ae 0x24dc2f1882b02de 0x146c1178161088e)))) (q (q (q (w 0x536328854d0cb2 0x2f5c4748bd510d5 0x5bc0b987ed0f8a 0x118c3be81611062) (w 0x252c4858929129e 0x1c8c04e814d126a 0xa42a686590a36 0xe54453409d8ca2)) (q (w 0x1e3c41f8a6914c2 0x1df405181610eda 0x22fc39188bb08c6 0x22cc45888ad1172) (w 0x194428d8029013a 0x2efa014c65d0cb2 0x58c40c409d9362 0x7a051c7f90faa))) (q (q (w 0x5b43e3414d8426 0x49c1b48d9e845f 0x2fd446443958822 0x23241b18328888f) (w 0x1536143801e8653 0xa22f1c16d1185 0x36c4b1402998c6 0x1bc3d647239b2a)) (q (w 0x20fe3188afc8efb 0x247214ec29d18e9 0x26645df46158c2a 0x26dc1e449378692) (w 0x29fc49649398262 0x258e2d48ae6928b 0x2b4a4bdc4890ad1 0x317c2d7869707b2))))) (q (q (q (q (w 0x1e544f2875b142e 0x29842e284630f1e 0x2c43c345af8822 0x17142fc8c9a8f0f) (w 0x25fe1988d248bf3 0x261653089bb1935 0x20b24cbcaf10f31 0x396c00f49b798ee)) (q (w 0x28e60ce8e6e9377 0x24c2117c167045d 0xa2463a48139026 0x2ace2e2807c953b) (w 0x2ae647e84631249 0x2ac2562c3391855 0x12245684ad38822 0x200c0b3882495a3))) (q (q (w 0x82a0c0c1811196 0x3ac08a4af18526 0x9ac58c4b058186 0x207c231882c9617) (w 0x2cbe112801e965b 0x5a598c9b31bb1 0x6744bd4b5d82ca 0x2dae135839692f7)) (q (w 0x7a4c3c98711a1 0x5e43f74b9b984a 0x28e051822f0f92 0xf1a117c8791215) (w 0x4943914879824a 0x2fd64d88d9297ab 0x2e12604ce350cd5 0x246894c2b81de)))) (q (q (q (w 0x1cdc5258ad298ef 0xfb40ef859499b3 0x20ac569882c83bf 0x204c49a43ed9062) (w 0x2fd65fa8a6099f3 0x2bb2689c221035d 0x5f43d04d1b844a 0x370c1ce417d8fde)) (q (w 0x22640ba88149a4b 0x326664c882a9a57 0x5f26bec137029d 0x2e245a1417d898a) (w 0xc541568a2e898b 0x367e0ee8bef0626 0x9a26e6c06d110d 0x2b5c4434dd18b12))) (q (q (w 0x3766132801e95af 0x282a43ac5a910e9 0x1ec4434a0b866a 0x2052707c9091bdf) (w 0x3a92070cd7b01c2 0x5ac3d64d7b857a 0x236403d881c9c2b 0xcec19a8c409c7b)) (q (w 0x57c4b38d769cb7 0x31c6638882e9aef 0x191a72fcb9d0f81 0x17c42f78e658476) (w 0x49425389269cd3 0x11e42398b8707ae 0x13d407b888508b6 0x23d44a08b0f10f6)))))) (q (q (q (q (q (w 0xf9c3f58c9101b6 0x249a23cc2f905aa 0x39ce45e8e6b8cc6 0x118c5c38123024a) (w 0x1fac06d84791212 0x65c4998c911016 0x58417c819d0322 0x165421b85bc88f3)) (q (w 0xf9c1f4802508ae 0x2fe221bc00505aa 0x23d420f857317ce 0x1421b841f87ce) (w 0x27d45ad443785aa 0x165c0f180531b86 0x2bf44a685730e12 0x108c22b845b1222))) (q (q (w 0xf9c21b88f51bb6 0x202a6e1c2f905aa 0x370c0b0816702a2 0x23d46ed804d00a2) (w 0x2b744a08811086e 0x2c3c1f38b6d09aa 0x376c210882f05aa 0x370e21b82d511ea)) (q (w 0x376a20fc421083d 0x282c4e54e7591ea 0x15cc1eb81e3194a 0x2b7473a8423083a) (w 0x10dc6e188d3083e 0xb541f388f51282 0x78e16a8a6b05f2 0x328221bc2f31cad)))) (q (q (q (w 0x397448449cb83c6 0x10da6e1c2f903c6 0x35545d783a90506 0x10de19e864905f2) (w 0x39d63e1806f1921 0x370c00f8437032e 0x78c48482f91282 0x31c60f18c70886f)) (q (w 0x1acc1cd814102bd 0x2d6c3bb82fd0dee 0x370e23185f1141a 0x14bc493865512a1) (w 0xdbc3374e778a46 0x48408f8dba9cf7 0xbf418b815f0d06 0x280410b8254823f))) (q (q (w 0x19408f839906b6 0x18cc31a83d71cae 0x17ac2e18e7b12a2 0x1bdc3598a170f22) (w 0x32143a487430e82 0x9ac13d827f1cee 0x202c49984631b86 0x31c40c581991922)) (q (w 0x23cc49f88f51282 0x234c0f1890910ca 0x25344448161086e 0x165c32486251b6e) (w 0x19617c864d0b46 0x2aec18082fd145d 0x202c50081230d36 0x62c73a4121917a))))) (q (q (q (q (w 0x9560f1890905f2 0x198449388671291 0x26cc32b89510cc6 0x48410b8d250dda) (w 0x10dc46981e31212 0x250417c88891cae 0x95441785eb9016 0x5840328315066e)) (q (w 0x19472e888680cb 0x1960f1890905f2 0xc6429789af023d 0x36dc1778d30823f) (w 0x90c131425595fa 0x44404449af82b2 0x53c0ad8748945f 0x26bc28d85150ab6))) (q (q (w 0xa043e18061145e 0x165c2c48b5b04d6 0x118c03285eb0c8a 0x10dc469807b003e) (w 0x395c18a81e31212 0x25344a082f9067e 0x34c417c8c9104aa 0x1be401e415b8cce)) (q (w 0x192c10485891cae 0x2504698815b0232 0x13d41f18b8500ca 0x199c279807b003e) (w 0x242417c8c9105aa 0xbd4324415b83c6 0x1940ad8337022e 0xe6471b894c82b7)))) (q (q (q (w 0xbd60f189091406 0xd8c4058c171179 0x155a28ac35b06de 0x1484405892700ba) (w 0x35f22abc51b0a5e 0xd8c40588bd00ba 0x155c17a835b06de 0xcdc19f810b1cae)) (q (w 0x234c17c8941062a 0x3ac39e8065086e 0x155e16a815b01de 0x4dc28a8b790595) (w 0xd8c40588bd0442 0xd62165c35b06de 0x14561bd822116f2 0x1940a7805718ad))) (q (q (w 0x1cf40f189091922 0xb540ad80ef01d6 0x15c0a845eb85f2 0x168c01e85390df3) (w 0x249c2f582f30c96 0x250428a88bd0862 0x3ac39e80d311ea 0x7c231815b01de)) (q (w 0x32446db894d00f6 0x7140f1890905f2 0x155c0328ce90192 0x1484493451585aa) (w 0x145408e8139170e 0x3ac39e80d31922 0x2534231815b01de 0xbe416a85571b6e))))))))) (q (q (q (q (q (q (q (q (w 0x2a9228ac1e31212 0x47c3a185cf04f6 0x24fc29782f5190a 0x2424231886511e6) (w 0x33344a4411f83c6 0x1e441cd8a6104d6 0x32143a487410dee 0x253403d801f0596)) (q (w 0x78c4848c911b6e 0x3bc075873d0aae 0xb5421b88d302b6 0xa2c72b42f585f2) (w 0x5440848089050a 0x249c09c8c5700ae 0x145417a851b0a42 0x7c165811f1016))) (q (q (w 0x155c6db894d00f6 0x56c07580ef0e7a 0xb540f189091282 0x3244032843711a6) (w 0x8846e8411f85f2 0x48400f84ef0e7a 0x2d0c03d84d10ade 0x2ec41e88a7307ae)) (q (w 0x24cc2b285691516 0x25043338c91023e 0x78c48482f911ea 0x19421b88d305aa) (w 0x150429a8486823f 0x23d44a085650ad2 0x2dd4329857282b7 0x194c2b98b9e8597)))) (q (q (q (w 0xf5c2ef8c8b050e 0x2bf431a86331cae 0xbd617c88f51282 0x279c0af8b8f0a21) (w 0x317c38f871b0d66 0x249c1ec81310822 0x195c32a8b6d117a 0x14560f1890905aa)) (q (w 0x32b432483371cad 0xbe444488f51282 0x18cc28a89488aaf 0x195c09085570ca6) (w 0x2534231843711a6 0x56c499888905ea 0xb54032811f12a2 0x293a032c1e31212))) (q (q (w 0x1ec00f8065048e 0x378c72b81e31212 0xbe408f89511112 0x47c4a882cb1282) (w 0x202a032c82f05aa 0x59c49987c30ba2 0x194648817502e2 0x23d44a0843711a6)) (q (w 0x14dc262406585f2 0x56e47a8941023f 0x56c2b2819318ad 0x56e16a81e31212) (w 0x2544493836f17a9 0x48440586570cc6 0x1943f5816d02b6 0xd042dc8bde8243))))) (q (q (q (q (w 0x36dc70d86370ae6 0x17f422083d715fa 0x167457882931916 0x1941c988f51282) (w 0xbe464889cb003e 0xb405f810082b7 0x1c1434980c50d0e 0x1d403c84ff0a02)) (q (w 0x1bd434e89a512e2 0x5b418d80db0de2 0x1c12165c27f08c6 0x28ca17ac4ff0a02) (w 0x1d403c82dd0132 0x15743a4869f0206 0x22f221bc0db0ee6 0x13161ae89510cae))) (q (q (w 0x2f0228ac0c510b2 0x14041a0870303ca 0x25c4177843309fe 0x193432285ef190a) (w 0x1bd42cb8a17134a 0xe4c1ce8b5b0de6 0x36520f2c46302da 0x219416582f50a2a)) (q (w 0x48449981e504fe 0x242403287eb0636 0x24fc47982f903c6 0x36a42e687968597) (w 0x10bc564451590b2 0x1d0c4f28a171682 0x2d02217c4630e7e 0x3214216843315c2)))) (q (q (q (w 0x1c343ac859b085e 0x1454262442f88c6 0x10bc06284631b2a 0x219431f816d04fe) (w 0x484499894d03ca 0x242403287eb0636 0x24fc47982f903c6 0xb404c8100898b)) (q (w 0x57c03a80790d0e 0x1bb4378895f0d3a 0xb2c2178693098a 0x36c31f88650a02) (w 0x24cc0f2827f02da 0x1943f5831b0242 0x23cc17c81e31212 0x3652016c94d127e))) (q (q (w 0x157421b87490dee 0x79413d827f005a 0x1fc0ad894d08c6 0x242443288f3127e) (w 0x1fac0b6831b03c6 0x3244090893300ca 0xbbc1a0402d85f2 0x24240168c568203)) (q (w 0xb617c8c9103c6 0x2e7a090c1e31939 0x91c2eb85731716 0x12141eb8a0b1cae) (w 0xa842aa820b1916 0x167443a81210f86 0x48617c88f51282 0x129402480790e4d)))))) (q (q (q (q (q (w 0x1aac4f3850d0a1e 0x3dc0928095078e 0x146c5368a73124e 0x12fc54285651016) (w 0x123c1eb819d1552 0x219447988f51282 0x78c484863f05aa 0x234c09080650fd6)) (q (w 0x12617c8c91005a 0x7c61b8acd0a2d 0x11e20adc7c300f6 0x56c0f2c1911c3e) (w 0x12424184431266 0x1940f1890907a2 0x1f0c6488121129a 0xb446982f91aaa))) (q (q (w 0x32f472d404992a2 0x7c61b83ad159a 0x1f0c469894100f6 0xeb45cc8e5a82b7) (w 0x234c4a08c37193e 0x82e4e5801f0f86 0x82c0ce81e51265 0x4844a689510092)) (q (w 0xbe4648802d11a6 0x195449340498f86 0x11e4499880b0a46 0x4844a6819d0322) (w 0xbe4648802d11a6 0x24246aa804902b6 0xb4469806503c6 0x1bc3e182f91922)))) (q (q (q (w 0xbe464881e31212 0x198466b8c7a805b 0x2d5457c40498b3a 0xa6456b41218b1e) (w 0x15cc2eb8c8b050e 0xbbc61c8a5b0242 0x258c12a8bb51766 0x23d44a0864d15fa)) (q (w 0x4862ce802d1146 0x30e454385db1625 0x2ef457e89630c66 0x23d44a0859d0242) (w 0x67a090c02d1146 0x3c423e89110f36 0x29ac6038457083e 0x56e01688a307ce))) (q (q (w 0x158c5a4853715b9 0x2d6a0f1c8f51282 0x19140f2c3150b2e 0x2c3c269820b8c92) (w 0xa040f1845b027a 0x6540c988d30f86 0x23d44a0816102b6 0x4f20adc121129a)) (q (w 0x56c2b285691c96 0x37ea0adc8f51282 0x165c0b288d3062a 0x2ec4405879b0c92) (w 0x26fc3e1853f09ae 0x116c23e813d0aca 0xb445188f51282 0x78e2b48121129a))))) (q (q (q (q (w 0x91e13582791631 0x27dc45e820d10c5 0x228c47a89411972 0x25446e68919005a) (w 0xcac3e1882f0fd6 0x17ca13cc02d1146 0x8a466289fd0c6a 0x1b400f81dd04ce)) (q (w 0x1f0c13c86570ca6 0x228c327832b033a 0x20bc0ad81e3005a 0x22f4500898884f3) (w 0x228c32a8657124e 0x2aec45e42a1805a 0x1bb44fb895f06aa 0xa844a8836f0736))) (q (q (w 0x2784069830d04d6 0xb44518bef03ba 0x217473942a19016 0x6646c442cb9652) (w 0x1bb44af82cb0fd6 0x78c0b082a1110e 0x234c417815b1232 0x2542150c80b04f2)) (q (w 0xdbc50083c78cae 0xb2c3f543d19016 0x1bb4150895f0662 0x78c0b0802d1146) (w 0x202c417815b1232 0xe6c6c98b0a82b7 0x234c1e8815b0543 0xb4451880b04f2)))) (q (q (q (w 0x78c0b08121129a 0x340c68a415b905e 0x7744fb82670482 0x64c3e1806d003e) (w 0x228c0f1815b032a 0x32844178121005a 0x32ec3244121905e 0x78e0ee815b864a)) (q (w 0xb44518121003e 0x278412089f684f3 0x2c241e8cc390597 0x7c01688a304f2) (w 0x15cc2ca41218242 0x7841f582798cc2 0x1ec4f58908883f 0x10de0798a0e885f))) (q (q (w 0x228c055827711a5 0x11e60908933005a 0x68e04680610345 0x12160af88810d5d) (w 0x24cc252c521078d 0x7cc73244bf8242 0xe6c2f785f105ae 0x1d0c37b8a17073a)) (q (w 0x234c25f855b0e92 0x49445e880b19ba 0x5cc43284850262 0x36dc4a6846d048e) (w 0x24cc01688a30662 0x108439e44bf8242 0x2fc2262c455110a 0x12e42098495017a))))))) (q (q (q (q (q (q (w 0xb445184c51436 0x2fac0278c9d0242 0x27dc5f7830d01da 0x249c036801f03ba) (w 0x36dc47a87c3097e 0x2f601688a30662 0x2fac62482250ae5 0x27dc5f7830d01da)) (q (w 0x242403d801f03ba 0x125601688a311ea 0x19242c48a110619 0xb445186630c9a) (w 0x25a225cc42108b2 0x18cc70e83d700a2 0x192458482731872 0x202c4a8818b1bc6))) (q (q (w 0x250428d85230a42 0xcc4090893311ea 0x331225fc02d1146 0x4b44a8451582b6) (w 0x221c3198a1708f2 0x25244fb83d70e6e 0x2d4029841d0a16 0x228c47a89410816)) (q (w 0x17c205ac73d005a 0x1cdc4438a1708f2 0x105c10f850b13ee 0x2bdc2e285cd1292) (w 0x18dc3198c3912a2 0x115422d847307ae 0x9cc2cb8625016a 0x250432686491612)))) (q (q (q (w 0x36dc4a6893f11ea 0x12fc020844b0662 0xb4451802b0e7a 0xac39e84b9124e) (w 0xb4451833109c2 0x330427c84e5017a 0x137c090893309f6 0x137c4178495105e)) (q (w 0x228c0908cc10662 0x10cc2f7402b805a 0x11a439f876d0ab6 0x202c0c58bf6816b) (w 0x275c05a895f1576 0x24fc03b80730cf6 0x22f404a886511e6 0x36dc4a68479142a))) (q (q (w 0x221c05588d302ea 0x228c19880e917de 0x372c0908933005a 0xac0748bef110e) (w 0x330427c84e50662 0x24cc01688a309f6 0xfa2015c82f0242 0x169c51140b581ea)) (q (w 0x34c205ec64d0c92 0x4b618784f305d2 0x25040ee8cb90a29 0x24cc055801f11ea) (w 0x228c469832b0242 0x3cc39e421f805a 0x340c2ca43e981ea 0xc345f580271886))))) (q (q (q (q (w 0xb445188f503ba 0x8840ad82cc882f 0x340ee830d13ee 0x2fbc01688a3082e) (w 0x1a1a20bc02d1146 0xb0c69a443381aa 0xcbc19283d088e7 0xf4601688a3082e)) (q (w 0x359220bc1ff03a5 0x383a24ac3251976 0x3407c44b987a2 0x5d441744bf800a) (w 0x87c090893309c3 0x155e1e88dee8a2f 0xf444438d8b1941 0xc946db45b9905e))) (q (q (w 0x16e414c829f1872 0xa6601688a30b3a 0xfd418180a109d5 0x7cc11d8e690376) (w 0xfd616b88330bde 0xc0c1ed849b09d5 0xf6e03b870b0e06 0x13141ec8e19124d)) (q (w 0xc7c3f580e908ae 0xf6c3ab83670376 0x1cc1fa846b08d2 0xe6c0af82d700ee) (w 0x1acc3948a17073a 0x1d2439f87430dee 0x228c43288f3127e 0x242423c821f005a)))) (q (q (q (w 0x145c417802b00f6 0x24cc1e8888701a6 0x284518449b8242 0xf6422b40a18986) (w 0x131449344c39212 0x96a2dcc0950256 0x6ec1a285cd83ce 0x1d546d4836706e2)) (q (w 0x19fc34383030dca 0xb5c0a085b90006 0x1b4450b839d0736 0x13ac397872d0dee) (w 0x1dc03980a10986 0x2194479893f02be 0x1ec4848479043e 0x15641e8888701a6))) (q (q (w 0x126c2ae846908d6 0x24cc28b882f0056 0x39341b840038242 0x25542628213124e) (w 0x17b412d80e90cd2 0xc7c0f981e70fd6 0x1d5c3b383670376 0x23cc49f83db0dce)) (q (w 0x242401688a310ca 0x11ac2ac80d300f6 0xac24d855d08d2 0x1cac0908933105e) (w 0x1abc3668a170d5a 0x1bb41cd839d05ae 0x221c23c800312be 0xe10f851707a2)))))) (q (q (q (q (q (w 0x285c1ce83f50735 0x1cfc3a186f70e52 0x116c2ae87730e92 0xa644a684790006) (w 0x23cc49f89190056 0x87c090893310ca 0x145c06983d1110e 0x2cf42424003905e)) (q (w 0x15cc5fc83090d76 0x29ac2108423124e 0x145c069886511e6 0xb445183e909be) (w 0x20bc03d890900ee 0xf44443894d08f2 0x2424001845b08fe 0x20bc1e8888700f6))) (q (q (w 0x20bc1e88887085e 0x221c4178dcb0006 0x301c48c400387a2 0x1a0c33d80e30143) (w 0xc43288f3127e 0x5063f8825a81c7 0x221c01688a30462 0x228a0f3c00307a2)) (q (w 0xc7c3f5802d1ca2 0xa6610f86f7073a 0x1a0c3b985b90cf5 0x11fc0f3829901c6) (w 0x1dc03d80731212 0xc5416b806d0f86 0x23cc49f839d0736 0xf44443821f10ca)))) (q (q (q (w 0x15743a486d10dee 0x362a1a2c1211266 0x9d43e1826b0b3a 0x9d610f83d1110e) (w 0xf4444383451942 0x4a459e8e72868b 0x38c34181bb02be 0x79c03b80730532)) (q (w 0x27141ce831505ae 0x1bdc36886b304ea 0x23cc49f85590e92 0x87c090893310ca) (w 0x38e25c83d1110e 0x87c1ce83151b6d 0x15cc57a8c388533 0x16742e985db177a))) (q (q (w 0xcbc61c43db9626 0x19b43128d65064a 0x249c33188bd06c6 0x170c12689510a42) (w 0x1e445898ab507b6 0xb445182990dde 0x116c10f81211266 0x9d441780e3068a)) (q (w 0x301a071c82f0972 0x38c01589190006 0x68e0d1809081c7 0x7642d0832d16fd) (w 0xa662ab882e84eb 0x3282196c63315f9 0xf44443882f01c6 0x2c4c1268ab481c7))))) (q (q (q (q (w 0x84c5ab8954868b 0xae01580a087b7 0xd0c10a85c5078d 0x1fc41e8888708f2) (w 0x1b143b483db117a 0x39a434186890786 0xb5c0f9823b1b66 0xe741cd85ef062a)) (q (w 0x1d0c37b86d1142e 0x24fc419855d0e92 0x24cc01688a310ca 0x11e4001821f0242) (w 0xf4444380e3129a 0x25242e289508143 0x38c4a68aff0cae 0x8ee0f98646842b))) (q (q (w 0xb0c39e82150bda 0x79c188830f03c2 0xc432831505ae 0x116c1e8888708f2) (w 0x284231890908d6 0x38c4a681211266 0x249a0f3c02d1146 0x24cc6a184c5094a)) (q (w 0x85601688a30242 0x35c06f84cd1461 0xcc43f58105020e 0x8346038919042a) (w 0x7d40f5825b008e 0x228c43288f3127e 0x116c23c8003005a 0x118c484846908d6)))) (q (q (q (w 0x1564378869d0142 0x25343b286f5134a 0x87c1e8888701c6 0xf1a06fc1211266) (w 0x219406f864706d6 0x25341ad80a108d6 0x484499821f01c6 0xf0e33483c683eb)) (q (w 0x166c11886bf0ea5 0xf0c2f680df03ea 0x1d9437a89a50ab2 0x11e410f802d03ce) (w 0x28423583d1110e 0x38c4a681211266 0x83410a40df86b6 0xc5418881cd04b6))) (q (q (w 0x1bdc4d2839d0ab2 0x87c06f87770eea 0xf4444384790006 0x284231890908b6) (w 0x38c4a681211266 0x37e01688a306b6 0x352c0f9822d0c8d 0xf0c18a82d70bda)) (q (w 0x1bb43b68559073a 0x37c367896f134a 0xb445188651282 0x221c23c8003043e) (w 0x24cc050846b07a2 0x37e071894d0242 0x194c4a48b07105d 0xc3c49382ad117a)))))))) (q (q (q (q (q (w 0x1bb41ce83150caa 0x228c365896f0dba 0x11e4001821f005a 0xf4444380e3129a) (w 0x2524109814083cf 0xc01688a30ca6 0x22f41e8888708f2 0x133434c80c08283)) (q (w 0x414083891901ae 0x36cc12d81e9180e 0x194c34e89490426 0xcc43b287eb0de2) (w 0x24fc0f38141062a 0xb4451886511e6 0xf4444384790006 0x118c484846908d6))) (q (q (w 0x253409089330142 0xd741af836101c6 0x37c45e836312a2 0x17346d940a1843e) (w 0x35e32989488183 0x1b441ce83150281 0x2842ac87490dee 0x37c45e836312a2)) (q (w 0xf444438479043e 0x38c4a681211266 0x120432f89268143 0x48449980d712a2) (w 0x38c4a68479043e 0xf4444382131292 0x27c00e87a481af 0xd2c1a386c9008a)))) (q (q (q (w 0xb443288f301ae 0x364c37686db08f2 0x221c071894d043e 0x745e440df87a2) (w 0x1b246d78045013e 0x6e406b834b068e 0xb443288f301be 0x1bb436d896f08f2)) (q (w 0x38c4a6821f1b26 0x39aa022c3d1110e 0x22f432b89510a42 0x24cc05089c5008a) (w 0x253423c821f0242 0x1161e8888701c6 0x11414c802b1211 0x2640af40038006))) (q (q (w 0xa015c0d50206 0x484499821f09c2 0x11604181588007 0x364a04ccc7d011d) (w 0x1484285409f86de 0x35e0b587d48143 0x219a06fcbb708b1 0x3d442040e399b2)) (q (w 0x4861be8472820f 0x14420a0c1dd0b29 0x71c66341b98e6a 0x35720f3c3410742) (w 0x1520f4c33f066e 0x167470b41f399b6 0x8560c9856483eb 0x190c662421f8a8a))))) (q (q (q (q (w 0xa6663188dc8463 0x2a1a19fc6330c89 0x2be21d0cb130b06 0x5a1e1c59d1c2e) (w 0x15ca1e3c011002a 0x16a44f88aef17a2 0x2bf419683a087a3 0x15cc15b89048743)) (q (w 0x25bc32b8653115a 0xa1c43b8a1f0dda 0x322c3d9818904d6 0x357c2ed85dd0742) (w 0x167470b832d118a 0x2bf4316863507a2 0x216a0c4cdb7062a 0x3c00485d9144e))) (q (q (w 0xd14589857d0026 0x160c31a81890f4e 0xcb42ce8e1707a2 0x35dc458418995fa) (w 0x5b439142b78c72 0xfa613b8b5a87b7 0x1c421fac95715f1 0x5b454f442f8436)) (q (w 0x11e6274815e88e7 0x2082240c1dd003d 0x1ffc19c87dd02c6 0x243c32787dc890b) (w 0x1ffc0e7816902c6 0x7e224dc5fb1042 0x7e60b0849b06e6 0xeac1d683770909)))) (q (q (q (w 0x39e40fc884f0536 0x12720fcc1610936 0x7e42714485805e 0x231c5288da483f3) (w 0x7e43da882102e2 0x1ffc0b288208937 0x126e0fc87b50936 0x126c3ee816b1041)) (q (w 0x159224dc1f90f6a 0x156224ec9ad1686 0x1bb43b244a58a42 0x130e1be8e388973) (w 0x342262c0c302a1 0x31a441540d189b2 0x205c412882d1046 0x227a266c7ef103e))) (q (w 0x342226cc9150c7e 0xcd472344e185d6 0x225432e82d489c7 0x40432641cf839e) (w 0xcd41d341018c8a 0x122c568854085ab 0xa2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874194599633979097127),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1425454),(16,109962371203209),(20,1094496220117393614),(21,708186330525489717430808944659),(22,16241279031),(24,117660630597718),(33,2535548817783202240660741470543901),(34,544756790596415182150296567953),(36,1135039610269163689),(50,133051175551031),(52,918845935957803149),(62,109411771653779054783848495),(75,869298093920854161),(76,564568667813780010593399480460),(78,14056981969858187427872),(79,96718677764131256539545629),(80,12765709902292852555850),(81,105563586494497),(82,127242468005662085500534803),(84,39216688545572550453213186462837874828),(85,106115153797167),(86,129206576603341),(90,118211393020039),(93,64383048328715367900954771),(94,8892357580255212880056),(96,50180385222982426264936842372453842978),(98,123616834470152191827386402),(103,16242204859),(104,995394484165582994),(107,7084234306634415071249),(108,1012654900665982928595003260938),(111,1053962173465280650),(112,117659959230487),(113,309519165923793816569373777949),(114,963853886832238615),(115,118477903405421912725274630),(128,1044940678881411224),(131,64986847178252377344000064),(143,73148424815414103248486557),(144,6899906537418346700947),(148,117570471193471488694116358),(150,76171366630307075359957142),(157,119859250954395),(158,8412728724089973891266),(160,124258102993071),(166,95664692748331),(173,12282405030),(187,85772108693537),(189,85772108308513),(190,85771571175457),(191,123155772473377),(192,123158188490785),(194,8855401009271242760281),(195,105563317608481),(196,139104395722830),(208,124257096310953),(209,554660008826812776828734939272),(212,2028404386284037923462673126735878),(213,23757471843),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(220,1292583126337929242),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(229,107214464712872),(231,14362787926),(232,1324087979945549830),(233,8929061902373466005673),(234,6899893028269067485214),(239,124259243778183),(241,12282405039),(242,70426754796810164681179168),(243,2821376423085825177876739355798879612016271512),(244,1026922431410167961),(249,7674777890847049482379),(250,1974467),(252,117657475661857),(259,124257230577833),(261,9002520058712981635104),(266,123709823361169),(271,139103321694353),(275,1053937981860438154),(276,1053944579131490442),(277,1053944579064422538),(279,9298086840439994327101),(280,74055635724968692414840998),(283,212523165492200682788326650029407069528578917757329434),(285,3874140545991747928098),(287,123708951240849),(291,100612897644561),(296,1085495066498539680),(297,9298240007368015610001),(298,138554707419347),(300,14020088509750865256508),(311,8412728724089839567008),(313,13490380953),(314,8892154899028178575505),(316,133054196048038),(332,1597526),(334,132504104542368),(336,11806740428032691372064),(337,7084382987553988771984),(339,1080969475564880016),(340,114363102093451),(347,86446239720617418101612566),(356,851282596369686674),(357,12282355885),(358,1089973376486105234),(362,106115490029744),(364,819750794995089425),(365,114859759342597481028821024),(367,63140865383266934065693321275441217602),(368,74055561757846763080106128),(376,1085480771773636752),(378,123314123386405014953541657),(383,810742502202245148),(385,14942159963120948469778),(400,1139516820879220896),(403,1089977225179488425),(404,7707909931336695836263705259753531),(406,16980517077),(415,16980443349),(418,16174940333),(423,7121285486749288890539),(435,1657522582549143597),(444,1139516821147680944),(458,309517351981630540618521722909),(464,1139543212715417794),(481,1085491769373212872),(482,16980050101),(483,107212048482320),(484,12765561280206010277919),(485,8892389116998885998797),(486,1085491219483205826),(488,16980517033),(490,123155504037921),(493,2398346975798534291481),(494,1468220762355195910),(500,34155991687204313848209440),(502,896344759624742092240539213854),(503,76472970819354333076275345),(506,8560307181378789294274),(515,1049431081818857606),(516,7674750867052342616200),(518,57491443542417847953778846112267059206),(519,16309035189),(521,14027399334),(522,103916131229862),(523,8929061901823307538601),(524,827043686533867342118183862342),(525,940939013525403965817992208413),(527,1089984921827991687),(530,1053955576194228362),(531,1053962173263995018),(535,129204361732241),(536,309514329630138465305336471574),(537,1012654900665982928595003195398),(538,1013426478418247825),(539,118211795673235),(540,8154384211972057038987),(541,9298244509318241714379),(546,15906644173),(547,8043645190835213647905),(552,72846193301955953345216706),(563,968389382095683719),(569,10551929459065653248025),(571,623994626214566603730171035842),(572,10551929468961325047834),(576,12282290222),(578,7674534665130150518817),(579,1089990971021205705),(581,123709823328401),(586,132503433552038),(589,14362001441),(590,8892357587951122907293),(592,2028466291749516060052333485178886),(594,12987070831177367224352),(602,1089990970954121427),(603,981902380739747986),(604,15200626059232449781792),(605,1089990970819895442),(606,1089990970954113170),(607,117657945956491),(608,7896044216647773003834),(609,7896057746692873887830),(610,66496823744058005826723980),(611,133605092679827),(612,139101174423733),(614,4868357728522676066395152535781406),(620,128657223237738),(624,15570804917),(625,133606233612469),(641,247614909629780805311978291224),(642,309519165923789306921090285597),(644,6936818040514165268627),(649,8302021237500129435846),(650,1089973376754573478),(651,9335079445720152088721),(658,72846193360510444545245341),(668,8412710713539151020189),(669,101167351931015),(672,9335079445721964413122),(673,4543737650481146651058823999266847),(675,9335079443521531822237),(676,8597011493599558443158),(678,132503030833198),(679,1085473624679514269),(682,1085495067505336465),(687,2535581007247682056356713288040480),(688,1008919579114192929),(695,118211795427475),(697,16242262243),(698,80273610948675),(700,307042076882487431396084695084),(702,124806650757288),(704,1053965470992777249),(713,66497856833787026402869393),(717,197919140020264),(719,123708950945937),(726,63145348290970494991996903881989120026),(727,309519165923789313520307920956),(731,16308953269),(734,1022436975872401546),(740,118210789040281),(741,16376144025),(744,8412728714190879137937),(746,8559852250736550707232),(750,1085484071449370769),(752,128103306305670),(753,878307482668359705),(754,1080994218401956012),(755,1013431425616593053),(763,981863889644412959),(764,309520072839559989372977274906),(767,2974049),(774,15571050708),(778,1008926176184057889),(781,134704335896755),(784,264946977058590268120166260767),(789,1675403390463148084),(800,213862662717494),(807,123708011634841),(825,1103505618394939548),(826,72542412068313880431288347),(827,869298644482187441),(829,14351864145614343323654),(830,1008923428546789520),(831,14499438098204019736582),(832,927847080649809937),(833,14315123789751604543522),(834,102816082665617),(835,15089733908562725388294),(836,15089887040847405711394),(837,1661864000654606384),(838,127558516850841),(839,3547451),(840,2373324208111935957114982991675444),(842,68008940267284168001929247),(843,111225787599529900205940815),(845,86742825904327642453377050),(847,3547417),(849,3416349),(850,927827288299659292),(851,3547421),(852,3023135),(856,3514655),(857,3547423),(858,14794739135668052885538),(859,14499591248083033849922),(860,215511930159158),(862,1008919575893114911),(864,155186539079191546771280519075977541050402),(865,3350823),(867,224308023181366),(868,19647258394225192691089440),(870,3481903),(873,282280554095039643588122443794),(874,11812519982),(875,229),(876,29319845736439718850330655),(877,3383611),(878,3416379),(881,101167351906350),(884,3350845),(885,80273610948709),(891,3547457),(892,66496823744058005491163275),(893,6494033124652764766344),(894,3187015),(895,129205167055014),(896,3219811),(897,14942313105852063088706),(898,15052993570294320398402),(899,3219787),(900,127558517186767),(903,9335156008563756302530),(905,16242098358),(906,9039931538342447481026),(907,262466865186225991416331452422),(908,133606435119305),(910,3481935),(912,282280555275775397087943393298),(914,80273610948638),(916,3383639),(920,11585037196439035723823),(921,1507445),(924,3514715),(926,1089951383434608754),(930,3023201),(931,1080944184179867760),(933,702641815480746012),(934,1053922586415644778),(936,1053939631262097546),(941,3383659),(942,3416427),(943,2974043),(946,11806425149669892284448),(949,26296350451642499535708185),(952,968389381894381715),(953,29319698112917294823981078),(957,35365286459720864111280180),(958,864770298594459679),(959,123709018448075),(960,2842959),(961,106390084321065885076029457),(962,11585118278274758623261),(963,102266997989527),(964,1026919683100868776),(965,11806208973589243494429),(966,34156139261156903793066016),(968,3416445),(969,34155991763780352531103776),(973,16376144055),(977,106115557154997),(979,8892357580805304344770),(998,684627416971264024),(999,1085495067505270953),(1009,869295344739156113),(1017,139104530268344),(1030,27808651527885493341773846),(1032,1026942225236975816),(1033,8855491120847081283680),(1049,34155991763778153507848224),(1050,129207046365323),(1052,819735405792378934),(1054,837749804301860922),(1055,16309428405),(1056,864771402066083904),(1058,9298244509318241714380),(1059,12765709898993713274909),(1061,106115020095645),(1062,927825095785963544),(1063,963869287847886934),(1065,981864992377716826),(1067,1008886590141939808),(1070,86441406101644783734988825),(1071,4612172457219889520669),(1075,104576695564619044209549341),(1077,1135006073687965820),(1079,132506319511759),(1082,16174817449),(1084,10551947467966604615705),(1085,14430101651),(1086,134152700878999),(1087,106115490046112),(1089,124258706972807),(1092,1384601),(1111,16242098206),(1139,16309428437),(1140,106114483200145),(1149,8929237559252278845487),(1161,1026919682631073959),(1174,1008905284121591904),(1179,309504657079788838461712367642),(1180,27808651527886044909617183),(1186,67706967134359789363265632),(1193,133605361377478),(1196,12322934001327489499206),(1197,13893189713),(1198,13893189833),(1199,3383583),(1200,2629919),(1201,16174735529),(1202,12802603372845937917984),(1203,10551947470165694996502),(1205,72842392754699580916326432),(1206,8264979067335235330075),(1207,3383599),(1208,12986944725439260139551),(1209,5111761502069282085085689812615227),(1210,8043618171438351753274),(1211,1080943081916342302),(1212,120410953146515),(1213,123708548587665),(1214,113813212455110),(1215,118209782366361),(1216,8412670175645416308881),(1217,68916594069877852527411339),(1218,309519165923766794971609792538),(1219,8855301932278463569979),(1221,684626313499369496),(1222,120410416398475),(1223,123158188392481),(1224,981898531575644246),(1225,1080949682677350433),(1226,132502896615594),(1227,1715904447336759322),(1228,2629947),(1229,309514328670813196232205615135),(1230,127558516924591),(1231,3121505),(1232,963850593868234838),(1233,3121439),(1234,3514721),(1235,2892097),(1236,1445708812874547232),(1237,1085473625350676640),(1238,132506252288160),(1240,3121473),(1241,3383643),(1242,2892123),(1243,1080992561818869790),(1244,2580767),(1245,119858445107279),(1246,1134987379708313724),(1248,118211460325578),(1249,11677589535),(1251,117660630564928),(1252,14362787870),(1254,869290946961080477),(1255,1139516820342284448),(1256,138552827887740),(1257,100617260753046),(1258,2892119),(1259,14315123807345938333762),(1260,6752183951195412414550),(1261,14430003350),(1262,133055269830720),(1263,1085473625686343855),(1264,12282364079),(1265,132504104657071),(1266,3383631),(1267,3416411),(1268,138554102481008),(1269,14430109903),(1270,1072111691360620170398830813226),(1271,12765664863547799822362),(1272,16980533480),(1273,128107466850390),(1274,1998905),(1275,12282355882),(1276,67706967192906584519057504),(1277,111612712575115),(1278,936862534228893835),(1279,1134992872366907451),(1282,1597606),(1283,16174784685),(1284,102816149790859),(1286,34155991763780352463994912),(1288,134702658117778),(1289,1876152),(1290,842274297670213779),(1291,3481969),(1292,1135030266030686301),(1293,1080987070167130256),(1294,68917073739262014017183889),(1296,11745411121),(1298,986406530189934742),(1299,15168299209),(1300,8412728724088966873233),(1301,9298244509318241452204),(1302,133055269535772),(1305,2028404384168011861222355525255174),(1306,114363102060679),(1307,8929233055652651655215),(1308,9298172429179449999439),(1309,1445688469694529562),(1310,9298140900131283918875),(1311,15771320350),(1312,309519165923766777377276010522),(1313,129206509420683),(1314,129207314800838),(1315,129205167063215),(1316,1008885487811026975),(1317,3481963),(1318,32644945066126123295170586),(1321,11585073225236054728730),(1322,85767208951836),(1323,7121204408759574691976),(1324,20771479611373918284407259527203119136),(1325,132506252443855),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1329,1998953),(1330,13960339657),(1331,8412683685344585105555),(1332,13577366650333239574576),(1333,14430101706),(1334,8412728729038447247554),(1335,7084252354570109820987),(1336,8855301946026721869968),(1338,623994928667400459467789811856),(1339,13023964328122020233296),(1340,1507433),(1341,860217),(1342,129204361674891),(1343,106115020226720),(1344,1085473625753444533),(1345,58337054090517623562469515),(1346,68917073721255861844885649),(1348,138554707345620),(1349,15101173920),(1350,106115221528736),(1351,113812742299787),(1352,116009685147786),(1353,133605361377430),(1354,1711436584052031545),(1355,37783101309056312685494304),(1356,106114617524369),(1357,9298212957725321977899),(1358,106114617516192),(1360,27808651491856696322809878),(1361,1292566082363932698),(1363,11806479192865420607517),(1364,1080987619922919581),(1365,37782916774058281973399612),(1366,73752592532275843088703636),(1367,8412728728488221728962),(1368,13356005721448725102666),(1369,896306371543924372040243961903),(1370,16174940336),(1371,869298094524833945),(1372,8855419053355559501905),(1373,10551803340134145040406),(1374,309519165813032273038830600224),(1375,7158178974346951868550),(1376,118211594543254),(1377,12765709902292852490266),(1378,869290946692645017),(1379,29319845736440270149648410),(1381,132506319249577),(1382,11812593799),(1383,708163969013839053447290413078),(1384,123708548259985),(1385,109412398870107956041179215),(1386,132506252402895),(1388,16376062105),(1389,133605092925647),(1391,309514329630138468605683433504),(1393,34156139369260888311283782),(1394,8265123242997524987979),(1395,15570755753),(1396,279807093454708262015361998880),(1397,1562802403186180128),(1398,1022435325195247754),(1401,123157516910679),(1402,15168102569),(1403,37783212016548400826384464),(1405,123159127916640),(1406,1999089),(1408,309517654212968340240143351840),(1409,708174245916458613843268861984),(1410,7932820613957418115208),(1412,1499305),(1413,12281323566),(1414,9003002017000365203609),(1415,14430126287),(1416,1418702609883824188),(1417,16175169744),(1418,309519165923712737481087778833),(1419,113261911916591),(1420,12282363950),(1421,1094499516370313382),(1422,123708816728209),(1423,6788964831208191524912),(1424,2312442300053332916468614301057042),(1425,16980517057),(1426,958521),(1427,14430101585),(1429,123615100291544634567647238),(1430,1080977166776803358),(1431,129204093018158),(1432,12802549347244810297376),(1433,37781330205425513064038426),(1434,1094499516370313391),(1435,4612208486017445355549),(1436,1932094823784398874),(1437,309519165923766794971811274812),(1438,122407096840658888262115334),(1439,27808651527870649867649046),(1441,8412728729037172129949),(1442,19647258430245742634549270),(1443,1049456923026841750),(1444,8412728721890346549405),(1445,72542670448848202592682128),(1446,1445724207648178236),(1447,13577366650333239771216),(1448,4612203982417885093917),(1449,14429634643),(1451,11806479192865622065184),(1452,11806208973589042167833),(1453,34155991687204313848217632),(1454,44131105699797611298676765),(1455,819734302320672799),(1456,819754099772031030),(1457,134704604553423),(1458,1013423178809352239),(1459,14020088509751939129436),(1460,14429085767),(1461,1441249191900184632),(1462,1089990971021230278),(1463,132506319511753),(1464,1558361475721682970),(1465,927841582420582417),(1466,15168364745),(1467,58337496888945382551404692),(1469,8412584596254762442891),(1470,8264843959342521901081),(1472,15168250022),(1473,1053921484756082719),(1475,29319845686869884500394006),(1476,133055538454729),(1477,132502896590993),(1478,72846193301957052319531055),(1480,1094477526137757862),(1481,968376736504135827),(1482,702640709861367836),(1483,106115490046128),(1485,123156980039759),(1486,1080977167783026705),(1487,1085491767225467048),(1488,8929061901822569136274),(1489,14430052502),(1490,1080977169931051089),(1491,8892357580805304238225),(1492,132502896558225),(1493,14429905031),(1494,127558516859049),(1495,106114684551321),(1496,1135040162575450333),(1497,1135040163179430109),(1498,138554707419337),(1500,106115489857689),(1501,15570837657),(1502,139103791669429),(1503,11806479192865622130720),(1505,623989788998456924400863551535),(1506,14429905049),(1507,1589821252104241226),(1509,1044959372793946286),(1510,1080943082922958879),(1511,1013430876330262673),(1513,6752269527285920612497),(1515,106115020071065),(1516,11621863147636018077725),(1517,8855450571410420662351),(1518,7121294492848293650486),(1519,96768768688297),(1520,1013416029835616303),(1521,869296444452053046),(1522,96218677297201),(1523,968382784556294282),(1524,19647258443765338347929626),(1525,873796744135131270),(1526,579422437386256546727319494803),(1527,101167352111254),(1529,873794544776331398),(1530,309519165923766780676683456544),(1532,124259244040358),(1533,8966144560948835942604),(1534,8338896709048270700678),(1535,11585118260681968443421),(1536,8855274904080005603375),(1537,76171218993309590941819074),(1538,15369691343),(1539,14430101654),(1540,940906974040069923420387377230),(1541,1008885487811289135),(1542,13577312602189237706800),(1543,16175087782),(1544,1089995367121346729),(1545,68917073748277462763585693),(1546,68917073748276362379264157),(1548,102259883458577),(1549,113262181089338),(1550,1695939),(1551,113259361976367),(1552,13825605679),(1553,13577312602188029493265),(1554,123151745409071),(1555,106114214731921),(1556,83572548034584),(1557,14429659271),(1558,123159665098848),(1559,119861130215514),(1560,13825851536),(1561,7600923311624432263215),(1562,113262583087151),(1565,1026926829993599151),(1566,564559297937638673671957897362),(1567,837768498281513018),(1568,8412526042313250930856),(1569,100617059385479),(1570,98967590600734),(1571,864790096045736000),(1572,1017931177355690118),(1573,133606434980006),(1574,851283146326794409),(1575,995415378779332754),(1576,7416311777694326096007),(1577,837765749569536138),(1578,12416573609),(1579,1089950282311917599),(1580,9298172442926029996188),(1581,6752197464743073595478),(1582,833266548525547670),(1583,12322906976431257542726),(1584,968374537145409671),(1585,1761475),(1586,16376193191),(1587,9298172442926768193692),(1589,74055672595960283918885058),(1590,2957607),(1591,11745443975),(1593,1058448728514551943),(1594,106114684625056),(1595,8412589094907057373352),(1596,968389380820631698),(1598,8412728724089973784721),(1599,1085466478122491934),(1600,119857236893723),(1601,117660160565278),(1602,12987016787981905813536),(1603,1085466478122246174),(1604,7416311777694326096017),(1605,16175169712),(1606,128108340109522),(1607,12214755358),(1608,16241836062),(1609,8892357587952868163778),(1610,1139540463667871925),(1611,1139516820207960209),(1612,1053962164874338334),(1613,12765628834750780792858),(1615,869298093920878737),(1617,1135026959375114270),(1618,15168037033),(1619,981896331680506002),(1620,123708951314577),(1621,968376736571383955),(1622,76473561164692741804105885),(1623,106115154460838),(1624,15570837687),(1625,8412557572458780418214),(1626,1080981022584717456),(1627,9298212923638247186507),(1631,968380035240485014),(1633,1139516820946280621),(1634,8929061902373466046630),(1636,941344690761965702),(1637,869298643206905886),(1639,91281500304216125042147366),(1640,132506252353583),(1641,106115288629278),(1642,15771516958),(1645,114363102224523),(1646,106115422724249),(1647,896308694488260742),(1648,981870484633411611),(1649,8855364996965891448886),(1650,7121262966551994310710),(1651,4624946526731039330177480918401192),(1652,6789217058629136621704),(1653,927841588460568607),(1654,12987016787981637378080),(1655,8929174493463661822102),(1656,73146875099735434166681735),(1657,100949475383920686996774982),(1658,1139516820879220912),(1659,7084391982655930638369),(1660,9298240005718076661856),(1661,16175112368),(1662,911196412064095052748571549750),(1663,309519165923789313519502458912),(1664,55616380669045303061651592),(1666,869283245211238416),(1667,869291496851218592),(1669,8265069165717538734161),(1670,7121271967153038532638),(1671,1053967119656853683),(1672,101167352135855),(1673,7158178969948368552070),(1675,42041460236456695129922967692427534473),(1676,123159664549984),(1677,71032767692543465094471831),(1678,12765628834200420999194),(1679,1058442681200779430),(1680,37783211917454912755327005),(1681,470970237928200221631537325737655631298570),(1682,11806704430571753766944),(1683,9298262516566905512115),(1684,7084207325725359611937),(1685,1008906376451637281),(1686,8412526040113757872262),(1687,869297544769167533),(1688,1135041812513841332),(1689,68915893003520062491336849),(1691,13023964328121953026096),(1692,153824247165813226898073070772647151149090),(1693,102816082665638),(1694,102816619552907),(1695,14027399352),(1696,9298262511619103187123),(1697,6936818046012461760659),(1698,1080943078694838302),(1699,100617059377297),(1700,74054823978158554413744268),(1701,8412557571909225906326),(1702,14362239006),(1703,16308322334),(1704,7651278878),(1705,1507497),(1706,1581225),(1707,124806986391724),(1708,810742502202212376),(1709,1053941280395296874),(1710,1026919682631098536),(1711,927840490828922958),(1712,828762948898177171),(1713,819754099772031091),(1714,16376537272),(1715,8633778846316015902747),(1716,119858982183002),(1717,264946977058585753522872246294),(1718,96218407903275),(1719,8633913996085943459883),(1720,123157517066336),(1721,8892357580805170053314),(1722,85768014356507),(1724,963872585039691799),(1725,8965946382771606093992),(1727,11584848044703789326362),(1728,102264245534767),(1729,128652524994607),(1730,91282533105681783916453926),(1731,131953610063959),(1734,1094495120404390089),(1735,10551803352778528759833),(1736,123159127523375),(1737,11806425149670160719904),(1739,197919140020263),(1740,101716973510795),(1741,41875225666782005104206695762565955729),(1742,129205167054897),(1743,453138950417373309717425946650),(1744,6936696433977169379421),(1745,117657408553007),(1747,132505111175313),(1749,6863017558368784269427),(1750,1080977167783157791),(1751,91284746309640615218200616),(1752,111234162421339913628229664),(1754,1288112508703596570),(1755,1974456),(1756,129205167120559),(1758,11585361481450796834863),(1759,9298244509318241452203),(1760,76171255940832136789590160),(1762,123708950970513),(1763,131951059927087),(1764,8412728714191080497297),(1767,8966203112692465148098),(1769,124257096294505),(1770,11584825526706189361181),(1771,11812593833),(1772,11812552750),(1773,968387732358381702),(1774,6752197464743073595422),(1775,12282355761),(1776,132506923172013),(1777,16980025497),(1778,708167596529302768272017711126),(1779,1445717610041507888),(1780,1744450650320982378149293051691014),(1781,131955220676655),(1782,13577312604388730609711),(1784,4746628607068213612765908798103718),(1785,7158165463545855164550),(1786,8412544060560386654376),(1787,1089995918823514251),(1788,34156139369260889183739936),(1789,34155991687204313848086545),(1790,104576695564622343550132250),(1791,9298140877039728304144),(1792,9298239962829606625341),(1793,8855419025868774957083),(1794,114852565058373786924490781),(1795,100066027823132),(1796,113262181335098),(1797,113262180384815),(1798,1053960522788364423),(1800,9298244509317838848174),(1801,8043708243427744768027),(1802,7084198277837396107289),(1803,1900739),(1808,119859250946183),(1809,6863008500583537827867),(1810,7674750846159474008204),(1811,66498483964537087903039633),(1812,16980287672),(1813,16174620825),(1814,37782510941182860168790047),(1815,16308936857),(1816,131955758121072),(1817,851283145185796126),(1818,8855491110951476633678),(1821,7859141725703172726920),(1822,13826023471),(1823,1080962878159519856),(1824,9298244509318241558704),(1825,9298212975316300472413),(1826,133606837518517),(1827,133606233538741),(1828,117660630016064),(1831,139104395854029),(1832,16174735513),(1833,8634058125027982229642),(1834,1026919682966642856),(1835,8929251052458102587560),(1836,128649974636591),(1837,8412584594056276205740),(1839,1080977169931173919),(1840,12282314798),(1841,109414360473767),(1843,8855491099955487432747),(1846,708167595791243854139286085654),(1847,138548129792079),(1848,138552290705532),(1852,869297544030847121),(1853,14020088509750529499165),(1854,864774697848676383),(1857,1053944578527281198),(1858,981883686357368922),(1860,16980041909),(1861,810742502202146832),(1863,16174817463),(1864,9298122867041077305433),(1866,106114214764689),(1868,106115154452649),(1870,9298240005716868702286),(1871,8929075414271926919334),(1873,940910601039015841510602686524),(1874,828761299496566952),(1875,1135039612953567401),(1876,869295894763380881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12722abc2231a49 0xa44132449d831e 0x168667e888c8b07 0x1c122dcca6d0ac9) (w 0x1c122e6c4f909f6 0x2232230c46108be 0xb7451945cf962a 0x40c0f78019046a)) (q (w 0x66082839d0056 0x38fa015c1670f15 0xae45f7832f1a76 0x40e0ee831303ba) (w 0x32ca00cc0190731 0x4160818309127a 0x7be192832f1c7d 0x4160f781c70209))) (q (q (w 0x41608281dd1721 0x7be07980f50e8d 0x40c0f7863b122d 0x40e69e8105129a) (w 0x41649281311175 0x96a11ace7d1195 0x19dc1d642dd84ee 0x2ffa2e9c32b10fe)) (q (w 0xacc6c785d79372 0x177e0c58c888567 0x316a22fc45f0e05 0x4cc0a745eb81da) (w 0x11604380448be7 0x1e22019c0330115 0xc2c50245fb850e 0xeb22fec2c30362)))) (q (q (q (w 0x5b411a462d9a66 0x61e0c387e1104a 0x8d60b083d50c5a 0x962316c63b0005) (w 0x29a231ac39b1362 0x9c13c463984ee 0x9e6162830b0bfa 0xd3e61e834f04bd)) (q (w 0x1fbc29489b715ed 0x17f6411882d1062 0x1a210acb430429 0x9141134069887a) (w 0xc1c6db408d811a 0x349c6a48d40844f 0x191e1be805d048b 0x2fd20c2c1851261))) (q (q (w 0x231c48d87ff06de 0x19a631689f3122a 0x12ea33bcd3d04f1 0x19dc00f469389a6) (w 0x15c6e0856a8d33 0x4dc5a1815500be 0x18b424d469d8022 0x168c34e80a301e2)) (q (w 0x9e416286570c9a 0x5841d482271426 0x18b40fc469d860e 0x1a7411a898f01e2) (w 0x284c16281610752 0x91432441f9860e 0x9161838d52846b 0x17f64128b2d0bf9))))) (q (q (q (q (w 0x49460489a302bd 0x1ec47e87fd1216 0x198c3128a190bfa 0x19342cb80d30c92) (w 0x4dc02e82348bfb 0xae412287890bfa 0xc1c509822704f2 0x198432b81f90d32)) (q (w 0x23141178b1e80bb 0x7e603d89071216 0x1ec48586611c69 0x30cc48341f983f2) (w 0x7e60fc807b048b 0xe9c6998dc10ac5 0xf4c6938a13044e 0xb1402e86491a82))) (q (q (w 0x19844db45fd860e 0x20c41b78277163e 0x7e441688190fde 0x17f418382270d32) (w 0xc1c3248d411552 0x17632b805d044e 0x1720fcc6930c91 0x328c412405d86a2)) (q (w 0x2e946858930844f 0x156c13b8d368bfb 0x192469385648d33 0x15c11a469d860e) (w 0x1a740c0898f026e 0xc1c13c83a90cae 0x2fe211ac35102c2 0x28dc00f469d9bee)))) (q (q (q (w 0xb1434e80f90c9e 0x284c1a7805d000a 0xc1c18582790022 0x368a1a7c2c30572) (w 0x286433446bb8c5a 0x192426b86470916 0x16402a841d07ae 0x3e41aa83570d76)) (q (w 0x168c34e86630f12 0xc2c16186610b4a 0x17413c8011000a 0xb1432682351426) (w 0x19dc00f82b9060e 0x7a02cc34f0cae 0xcbc6a5405d8d76 0x8d602c82b90f12))) (q (q (w 0x9e61958a131be9 0x2092162c2950759 0x207451443078156 0xf5a185c1931052) (w 0x122423e890311b2 0x14fc0c98b1d0ad2 0x14fc185801f00f6 0xd5e36b8a28869f)) (q (w 0xd3e0c9834f0ac9 0x257c0928479108d 0x19644db44799366 0x1bbc3c8867108f2) (w 0x2bf4294862d0dda 0x206473d836f0c4a 0x1bb437784790f22 0x36dc41646478a52)))))) (q (q (q (q (q (w 0x19a626f89c90542 0x1ad443082a1106d 0x18943158d650ef2 0x19c411e84cf0af6) (w 0x5140a18e7b05b6 0x49423c86a10f1e 0x14a431d863f0cd2 0xdbc1cd81ed062a)) (q (w 0x2bf4468423d954e 0x189432c88cf0b8a 0x133e29486710cde 0xda4315c65d114d) (w 0x206423c878f099e 0x8f63168647047a 0x2e9c3d386810f59 0x2c4c47388c3119a))) (q (q (w 0x11e62e185c511a2 0x1ce40af84e90a21 0x11e432c88ce899f 0x18b223cc8190c5a) (w 0x1acc26744e98cb2 0x133e2d987630ec2 0x1b44ae82150f59 0x84c46284cf0816)) (q (w 0x4c446188cd00f6 0x11ec58482aa8c8f 0x10444628ca913fa 0x83410c8053099e) (w 0x233c4fb822904ce 0x21c431f888d03ba 0x4c471688cb0c8e 0x13a431588cf0686)))) (q (q (q (w 0x18b43fc881908f2 0x5745634343847a 0x7246e7834482bb 0x133e1fc823a88f3) (w 0x15f2315c65d0c59 0x355c0ec85871c8e 0x222a2c3cd571636 0x18b430f863f061a)) (q (w 0x6402385b08c8f 0x1bdc359869f0eb6 0x13042ac87490e7e 0x22d4454883b0a42) (w 0x116c6fd46698fa6 0x22cc10a8b490f56 0x167445d85c50cd2 0x22dc45585970b46))) (q (q (w 0x18641894677862a 0xcc46bc86770c8a 0x22e431f888b0c8e 0x205c2b6862d0ae2) (w 0xd0c315823d0fee 0x1a7c00c431389be 0x1d2409786f70d66 0x1484260855b170e)) (q (w 0xd1423c845b1166 0x22a441d88ab09be 0x7a00cc7d3116a 0x4be37b876518a6) (w 0x18e45348be5003d 0x22b4106840b12b6 0x1ddc56985b11562 0xc4c25f812f0ec6))))) (q (q (q (q (w 0x35e400c88bb0b8a 0xd0c32383150662 0x15c445c856d102e 0x18ac31f888b0b0e) (w 0x22ca097c4df0c5a 0x1eac2e28669069e 0x35e400c806d1176 0x205c1a183150662)) (q (w 0x161c2b888b90ada 0x137c316823d0fee 0x222c09781dd003e 0x1a6200cc62b0c7e) (w 0x22cc290845708b6 0x7c03687ab0b3e 0x18b42b888b9102e 0x2e32189c01f1c16))) (q (q (w 0xd146b2862f174e 0x7c00c83131176 0x161c09781dd0b16 0x18fc44583430c5a) (w 0x22dc455823d0fee 0xd1461f40198c56 0x167445583f50b6e 0xc94722412f9596)) (q (w 0xd1447387a68627 0x2b2c0978313187e 0x22e2097c8b71156 0x157e2af834f8cb2) (w 0x11ac250815d09d5 0x1dc039855f08d2 0x14842ac873f0e52 0x16341ec88b51076)))) (q (q (q (w 0x22ec4ce801f04ee 0x18b431f888b025e 0x31ac5a4415d89be 0x1a3426044a18c8a) (w 0x267425088b302ba 0x222c45b88171156 0x289c26f862d0c7e 0x18fc165888a82bb)) (q (w 0x12842db8c3e8943 0x18fc4458af50c5a 0x1306198864c8943 0x267400f815d1c15) (w 0x1a420aec63f1116 0x156c33584f909f6 0x167c4598521094a 0xa84036836b0f56))) (q (q (w 0x1dbc37b89a50f22 0x18ec2f687770eea 0x9dc454863f1116 0x17141a7436b9176) (w 0xdac250801e869f 0x4bc45d8817069e 0x222c0ae859709be 0x314a097c62d0c7e)) (q (w 0x38240ee8c49000a 0x5742d28c3f025e 0x222c3fb80190b6e 0x18b431f84df0c56) (w 0xeb200cc343047a 0x23c2097c19d051e 0x56c61e415d83ea 0xcac0ee85148687))))))) (q (q (q (q (q (q (w 0x35ec0ee8cae869f 0x27841448283069e 0x25f422c434f8656 0x289c1eb8e6306d7) (w 0xcac509862f0c22 0x172250c79b183a 0xdac1eb84d3161e 0x1e6c65885a30b12)) (q (w 0x7dc69682950942 0x3074012832b1426 0x18b447d890e8943 0xf5c269862f161e) (w 0x1e6c2d1858906d6 0x7c0558a131962 0x13e619583ad183a 0xb843cd44a18942))) (q (q (w 0x26044f5890e85c3 0x1e6c31886370c5a 0x30741958a13033a 0x14543d1887e8a2b) (w 0x7c25082e10156 0xeb41248d2c85c3 0x9246bd44a18fc6 0x1f8c43f83ad1d3e)) (q (w 0x2aea28accaf0656 0x28443cd455f8bae 0xb861708caf0162 0x1b7c3668bc304b5) (w 0x2a6c45f894f068e 0x14a432d87b68b0f 0x1f043df879f1482 0x3514600867500da)))) (q (q (q (w 0xd246b3882a8b17 0x361436586dd0e62 0x6542c58d810b1b 0x924752458b833a) (w 0x162c1d681f70b63 0xab40e6835b0b0e 0x162e5ca87ee8b0f 0x1fb4418885d1235)) (q (w 0x1ac42c5858d06d2 0x6546c08d850d9e 0x21fc1358161033a 0x13e22c5c64f172e) (w 0x1c0ec8d2d0492 0x162c1728587059a 0xc440e6801f1426 0x32fc195830f055a))) (q (q (w 0x194435d42cd85c2 0xb341708cbf003e 0x325c1908ea489f3 0x13e42c3c19d0fc6) (w 0xb84195830f059a 0x196465f805c859b 0x8fe11f82e1059a 0x1e143708b511671)) (q (w 0x286448e8933024e 0x194c32f8659126a 0x195449a42cd9006 0xd341b48127123a) (w 0x96c36586dd068e 0x200c166892f0426 0xb942d8425b8156 0xcac43f83ad0fc6))))) (q (q (q (q (w 0x7dc14a8ea4859b 0x374603890e868f 0x3a941c289350abe 0x2094401830f055a) (w 0xd1c1d381d91166 0x1f840c881610622 0xb8418782cd032e 0x7c055823f0656)) (q (w 0x2e5c135825a83b3 0xb340c881d905ca 0xc3c1568311039a 0x8fc459832b05c2) (w 0x2094524801f0156 0x76600f80ab047e 0x8fe1a7801f1842 0x1f8c12487a31abd))) (q (q (w 0x8fc0ce887f075a 0x7c05581d911fe 0x21fa0ecc32b069e 0xcac50983210942) (w 0xab4069855e847f 0x96e1958caf0622 0x3592166c36b07ad 0x32bc18880b11422)) (q (w 0x10ea058c1d90656 0x1e9c58984550b76 0x16740ae8d650c6e 0x5761958a130bd2) (w 0xc3c0128a071a59 0xb845038ea485c3 0xb861958a13172e 0x284c17082971225)))) (q (q (q (w 0x764058815d0656 0x76459181d910ea 0x2a0414b8d5e8163 0xcac4d5887f075a) (w 0x2c400f81d916ca 0x57405588fe82bb 0x962058c01f0162 0x278c058415d8c12)) (q (w 0x7f465840b183b2 0xd441b9892d061a 0x3e20ecc32b06ea 0x14240cb808713d6) (w 0x2a3c0d641fd854a 0x32c46a183590b12 0xc3c0f081fd0482 0x3a642e9832b061a))) (q (q (w 0x13dc68c41ad972e 0x32c418881f90b12 0x7640d680590586 0x23fc32e86631266) (w 0xcac00f80ab11ca 0x8d468841ad8162 0x284c0d681d99a5e 0x7620d6c0b10656)) (q (w 0x766058832b1426 0x13bc02c85890619 0x7e4326879b025a 0x198c32b832b1956) (w 0x174c0ce805c825b 0x2c40d6812d03b2 0x16602c831080bb 0x172096c32b195e)))))) (q (q (q (q (q (w 0x17674780b10cba 0xf9c25980f309ed 0x16602c830c8163 0x3ce14d83390749) (w 0x1fe440c81650f59 0x18f401641ad82fa 0x19631e8064805b 0x37720ecc3d30795)) (q (w 0x2c8c0c441fd81da 0x8d623a8a648313 0x9d2079c19701e5 0x7d423c4259853e) (w 0xa7e6318be684eb 0x122161c5290729 0x7d41d040498cae 0x6660cc8dc485c3))) (q (q (w 0x2ec2172c5d30a29 0x264c58143218dae 0xd3e29a8c02868f 0xfd21a8c0b317d9) (w 0x72c63b43959c2e 0x2f61de80bc8743 0x1221d3c57b1a45 0x8fc172404983ea)) (q (w 0xf2e29085ae847f 0xfd619c83330011 0x13ba23cc26b1bb1 0x185c58744a18c2e) (w 0x13e60ca856489ef 0xc1e00f807b060d 0x3682284c2831a0d 0x1456288850b023a)))) (q (q (q (w 0xcac2d287f3064d 0x24d22bdc279064f 0x1944662458b9472 0x1636096832b038e) (w 0xeb412487a304f1 0xeb22d7c87f0656 0x16be2d7832b1d32 0x16c62d78bdb00b9)) (q (w 0x19bc4db8529147d 0x1fbc41883690cda 0x308c3b7879100de 0x193412386250b2e) (w 0x654195805d0f36 0x17460c85b10b5e 0x16542df8228848f 0x77461845b19886))) (q (q (w 0x1f14682825b0b77 0x112c123879f0f56 0x6740b0855300ba 0x162123c5af032a) (w 0x67419582470b76 0x91e02e844b0b5e 0x2f8400f425b8cae 0x8fc5a545af80ba)) (q (w 0xc9c19581e10b5e 0xa9211fc24704b6 0x8fc657858d0b0e 0x91c12d83270656) (w 0x330c2648278847f 0x96c193823f04f3 0x15ea11fc2470656 0x2e5c67a8379070a))))) (q (q (q (q (w 0x8fe1958247047e 0x9e2123c05d060e 0x17212dc3270656 0x96c00f80ab184a) (w 0x16c212dc657047e 0x4b45028beb004e 0xcac0ee8d1117de 0x157c4014247848e)) (q (w 0xab406981911a0a 0xcac657831105ca 0xb940b088b300fe 0x302c02e407f825a) (w 0x7c055893500fe 0x278203fc23f04b6 0x284c657807f0686 0x91c00680110656))) (q (q (w 0x1fc0ee830680ff 0xcac6db805d047e 0x3a4429087de80bb 0x137c2ae855b09fa) (w 0x5ec5be87e080ff 0x4ec02581588157 0x6344e6412d827e 0x2eb41018bde8277)) (q (w 0x8fe342801e827f 0x1eda123cb310a19 0x1eac3d687c515be 0x23f409888ac84b7) (w 0x4c468e4279903e 0xb961418c30854b 0xc1e6108d3b003d 0x8fa193ccb71251)))) (q (q (q (w 0x30c2183c30700f6 0x1bc6ff432b8512 0xde65cd88fe8687 0x96e3dc8ba504b5) (w 0x1e821c2c36307b5 0x132640c882d0502 0x242a27ec0eb1a01 0xdbc45f455f8a42)) (q (w 0x54a2bdc9ff0fee 0x157c47e412d825a 0x161e14685fa8abf 0x17c42f684631d39) (w 0x16be1b18b008b1b 0x34440ee8a7d17d5 0x1c542b145b197de 0x11ec0ec8afd046a))) (q (q (w 0x1740e741d98b3a 0x9dc00f40318062 0x234423188c48b77 0x174e23188ba8b7f) (w 0x19c416d82390d05 0x7b61cd839903da 0x35ca11bc3f7046d 0xa2c622423987be)) (q (w 0xfde6eb83df850a 0xc2c29f80c702a5 0x58464f80a30266 0xc2e1d58186818f) (w 0x20940c3837702f5 0x4bc19d8c448baf 0x38ca2f4c37306ea 0xdec1ef826703ae)))))))) (q (q (q (q (q (q (q (w 0x175e2eb85e90146 0xc2a1fbc1c507ed 0x2b345048725018e 0x31a185c5d702c2) (w 0xc2c14781870bae 0xd64173814e818f 0xb9e09b822100ae 0xae615c82c11921)) (q (w 0x22ba160c30b07be 0x19742f4cc9118c2 0x31c17387250582 0x175c0b0830b07be) (w 0x31c64f80a2818f 0x3112063c1610bae 0x2b141d5837306ea 0x1a404742c1851e))) (q (q (w 0x1a623e8ca90d0a 0x207441484890b71 0x2b4c305882e85cf 0xc2e3c7875b0cba) (w 0x10442948a611556 0xdbc4db82e71046 0x123441686571062 0x20ac40f82c11032)) (q (w 0xc2c59d4373948e 0x2ad4416430b94c2 0x20ac1b785290616 0x20c22dcca471046) (w 0x206441485b90a2e 0xdcc40e881f0582 0x60403487ef0cc6 0x1a60b080c70582)))) (q (q (q (w 0xdce5688a6d0acd 0xdca185c5290615 0x208c173881d1052 0x207c416882b0616) (w 0xb0440c883106de 0x66414985170cc2 0x6040348829103a 0x58406382c10fde)) (q (w 0xb9e06185f280d3 0xf7c62281d500c2 0x17a467b41d59c66 0xcdc17b86371b36) (w 0x20940ea80c90572 0x20a432e86630ba2 0x58406382c1103a 0x195c1fb80691c66))) (q (q (w 0x31e4cb867080d3 0x115c23a8811161d 0x75641483e714d6 0xa4299853117f5) (w 0x2a9a0eac82903aa 0xae640c87ef0146 0x12643a7845f18bd 0x2b4c28581ab09ce)) (q (w 0xae429b88230822 0x1bdc4f289b30eb6 0x18945b387990f1e 0x19343228831062a) (w 0xfc413985a313e2 0x146c30088271036 0x205a139c05d1a9e 0x10442e2885f0cba))))) (q (q (q (q (w 0x2d0c41188310fde 0x20744148a6d0a82 0x5f2139cd4f04e6 0x8f415cc1611b8a) (w 0x2d0c41188310fde 0x207c11a8a6d0a82 0x272402e881904e6 0x207441481d51042)) (q (w 0x2b9c62241d5905a 0x754189859d04ea 0x3c41988b4684e7 0x205c330882a8583) (w 0x26cc3c8841b14c2 0xa8437686ef0db6 0xc8445782c10146 0x9cc4178bb3105a))) (q (q (w 0xdbc53688230a36 0x2d0c3f7805d1032 0x20a440e85411062 0xa427b886e84e7) (w 0x7542ce89c90c8a 0x9cc414881d14da 0x4f44e084b48617 0xdce53684d11022)) (q (w 0x9ce139830b1921 0x5440e8b5d0e95 0x1792185c00b0022 0xa621f8c653088a) (w 0x54328873d0c76 0xfde2a0800b0022 0xaac0e582150719 0x19e41cf82eb0cae)))) (q (q (q (w 0x856101857f0c86 0x31f46738c3b0555 0x158c101857f0396 0xfdc10a83c51c52) (w 0x80e2d1859d0afe 0x158c2b2808705c9 0x2d7c31e8c56842b 0xb94032889285cb)) (q (w 0x67c16580659922 0x2672165c087054e 0x71c2b981dd0462 0x2db43894231854e) (w 0x8c408082690b12 0x9040e182cb031e 0x21c153846f07a6 0x19e42b286550cae))) (q (q (w 0x93432985630ca2 0x158c23782150492 0x724201870e842b 0x158c10a833f0463) (w 0xb2e124824d0cf2 0x19341d180650681 0x70c0e382cb027a 0x159404386510392)) (q (w 0x19e42b182150462 0xa9a032c249049a 0x8c4032805d133a 0x194c2b98679042a) (w 0x158c2b280870ca2 0x30c2032c249049a 0x21c032828708f6 0xa62032c5630aca)))))) (q (q (q (q (q (w 0x19632880650c5a 0x318c2a085351711 0x27aa043c0650392 0x21c01481c3827a) (w 0x14d429e81c918c6 0xbb408a406580ca 0x35d43fb40878232 0x23342a041c9824a)) (q (w 0x1fec2a042159186 0x22c2118c545100a 0x72a0e4cce10392 0x18ec01841cb984e) (w 0x1ff41b088c4854f 0xb9610989048597 0xbb63fd81671185 0xcfe44681710f51))) (q (q (w 0x20221a0ce23112d 0x17ba1c6c82d02ce 0x9dc2f7439f8d16 0xfde198853a8747) (w 0xe642ad82370ab1 0x1a8c376873f0736 0x8de1b086ab12be 0x8cc04d82d31641)) (q (w 0x5140a183990736 0x2ed204dc6a70dee 0x197400141438c02 0x1ea4119c63d028b) (w 0x160c3e042d380ba 0x8341098985003e 0x1eac1618369024e 0x1e72169c52905a6)))) (q (q (q (w 0xbe404d817915b2 0x322a04dc7ad0f76 0x26c3d482fb16d6 0x1e1433786250c0e) (w 0x1f0437b868f0f1e 0x26142e1873b1366 0xb0c093885f1936 0x1eb41b785290822)) (q (w 0x110455a409b85a6 0x28ec01542d39916 0x2c441a5402b86c2 0x11165688a6c8883) (w 0x20b2104c209080d 0x101e46887c102e2 0x35a19fc33f1029 0x233446187ad093a))) (q (q (w 0x1ec43de849c81af 0x35c0b681710f3a 0x117e41a8dda81af 0x23224cc1310a21) (w 0x197420f408d8ea2 0x33e32e80ce883f 0x1472983eb06d5 0x7841f58c4b07d6)) (q (w 0x78620f80310c5a 0xfac32d8a450ae5 0x2d40f043eb9106 0x25844b341e187d6) (w 0x1c67843eb977e 0x12d613b8832883f 0x2334273c1671009 0x15a42b28a8504e6))))) (q (q (q (q (w 0x28c0d6816115a2 0x139c41444f78302 0x3c427b44e7919a 0x6b2298c05d0146) (w 0x14ce05181810332 0x59c3a5453580ba 0x107402d81f28a77 0x14ec420405b8552)) (q (w 0x135c56c8e0683e7 0x145c0b0848b18ce 0x5f405184e70ff6 0x29c20bec3930302) (w 0x2c5440c41c5838a 0x196c0014393905a 0x14f62058a6a8a77 0x18f42b3c6590005))) (q (q (w 0x116c2b185fc8aff 0xff42508b6e8b07 0xf5c38c884507ae 0xb4c4738afd13e2) (w 0x12862ce81f519f6 0x16e6489857d181d 0x16e414386111c21 0x27c436b81ff0cb2)) (q (w 0x16746db8afd107e 0xbe431f81cf0942 0xa2ebc63d0006 0x17a631e85e58ca2) (w 0xf9c38485f508ad 0x17d61b1869a8be7 0x259c18082fd126d 0x14ea2fdc3630bea)))) (q (q (q (w 0x27ac01446098c7a 0x185c56d87a68c2f 0x1e1c31146198052 0x12a431784f30c92) (w 0x16a43e7864c8c57 0x18b606d89668b53 0xe744a782810f89 0x29644204631977e)) (q (w 0x1d1c37585750e9a 0x194449a4647937a 0xf9c60282cc8c9f 0x196e58784a9059b) (w 0x18ae2548c8d0c55 0x19761bf83830025 0x1ae0af806b0251 0x29b2334c1931b91))) (q (q (w 0x46a335c565135a 0xcc4187466f8296 0xd142ce83948ce3 0x19de17189d28ceb) (w 0x37e22c805301bd 0x36fa219c43305e9 0xfc410146818b3a 0x66c2b4420380ca)) (q (w 0x1a2e29b856487e3 0x1ddc37b89f5154d 0x17143368625169e 0x146c2b2816106de) (w 0x19b43128a631c0a 0x2072346c36f0b8a 0xc5463e8aa702ce 0x191436b864d0c5e))))))) (q (q (q (q (q (q (w 0x1bdc50b8b4f0b2e 0x1a3634687990f2a 0x285c1cc8a7b169d 0x38143cc87950dee) (w 0x158c2b4851b02c2 0x3572346c36f0d1a 0x86c13381ff064a 0x1740ee88cd13ee)) (q (w 0x1744ee421b9a22 0xaec0838ba08d23 0x105c4fb82251caa 0x36e40ee805d119a) (w 0x1a444f086590436 0x41e02e88710cb2 0x395402e81e310e1 0x7744668c1104ce))) (q (q (w 0x17443881070ae6 0x395413341e386aa 0x81c0ee88cd064a 0x41c2b981e31a22) (w 0x21c44fb805d10e2 0xaf42c341e380ba 0xaaa103cd1113c2 0x86e02e8c470626)) (q (w 0x86c0d081ff1669 0x99c4fb824103c6 0x86e02e887103ba 0x311c15e83251a21) (w 0x17443882850516 0x21c44f0821b03c6 0x281c1c741e380ba 0x89603787c88437)))) (q (q (q (w 0x8e2120c6690f39 0x254c30c4239879e 0xaec1a78b6c8577 0xaee2b184ef09a2) (w 0x2eca1a7c19d1851 0xaec1f18a6d0c2e 0xaee3ec87e50ac6 0x1f6a1aac2ad1a21)) (q (w 0x12343ce8ad5044a 0xaee32882258576 0x324a2c3c6550449 0x1f945c48541065a) (w 0xaec2c382250fb2 0xaee6c68a6c844b 0x15922c3c5450ac9 0x1f940b080a3023e))) (q (q (w 0xad46f446198fb2 0x6e1a5801b008e 0x11e0918abb17fe 0x2a243228b6314e9) (w 0xa0422d8abd0b2e 0x19a408f879d0ac6 0x257c36d80470f8e 0x1fb41b182a10dda)) (q (w 0x1f643f287d70f96 0x1f5411287e909be 0x186431e87d10f92 0x1b458c40478006) (w 0x1f643f286690f3a 0x3a246ac80650f92 0x6c1a440659612 0x1bb44af86db1576))))) (q (q (q (q (w 0x1f1c1b081230542 0x1f4430c804700ca 0x137c3eb87cb0c7a 0x1f243ea82250fd2) (w 0x90200dc7d30006 0x1f643f280a302e2 0x185a023c7c90faa 0x168c1eb8a6d087e)) (q (w 0xd8c28d85d50c56 0x2abc63e884c80cb 0x1f643f286450c5e 0x9062b1801b0f92) (w 0x2af463e82810f39 0x116c12085970c56 0x19443f680650ac6 0x1f4c3ea87d90fca))) (q (q (w 0x8943f4801b008e 0xd8c54a8bbe8037 0x1f9c6ce801e808f 0x1bb45308d930736) (w 0x57c355895f0f22 0x2a4c29b80d30146 0x1f243ea82250fd2 0x196a032c51b0036)) (q (w 0x1f640328029046a 0xdcc58740658fda 0xdce01687d08483 0x26142eac6610fcd) (w 0x1f945c482410fb6 0x6c11287e90fb2 0x1943f687df0a36 0x3dc639801e80cb)))) (q (q (q (w 0x2984150809f0fce 0x1aac4af87910dda 0x13bc06980b302be 0x1f1c05183e309ea) (w 0x1f94032853714da 0x1f5411287e90fb2 0x1fb428d801b0f92 0x1e4453085d480cb)) (q (w 0x1fa41b982a10dde 0x14dc05187ed0a36 0x90600d87d5044a 0x14fc5b683ff1511) (w 0x1f7c09287c71686 0x1f243ec87e50482 0x198c3ef424180ca 0x6c3e487c7024a))) (q (q (w 0xa423a861686e7 0xdcc1ffc5371686 0x1f643f280650482 0xdbc1ff87c680cb) (w 0x1f943f687d500ca 0xdbc3e3811f0fb2 0x1f643f287ed00ca 0x19600d86570faa)) (q (w 0x6a120c6570035 0x2b6c09e43738cc2 0xffe3ec87e50fb6 0x1f94334868d0f8d) (w 0x1f5411287e90fb2 0x158c22d82410fda 0x262c1b987e700ca 0x1942b187c907fe)))))) (q (q (q (q (q (w 0xc540ee805886e7 0x1bdc036839d003e 0xffe1408a690eee 0x1e3413b8d3d003d) (w 0x1f1c21b836f0f9a 0xffc3ce866918fa 0x2eac33087e70b8a 0x5841b9802d0fa2)) (q (w 0x1f942b1856508b6 0x6c3e487d50fb2 0x9043f682250fd2 0xaec014401b80ca) (w 0x1941a7856480cb 0x1f6c00d87d90fca 0x6c02e87d1005a 0x8941a78568844b))) (q (q (w 0x27ac112c01b0fb6 0x2c3c254802c8483 0x1f941128241027a 0x6c02e87d10fb2) (w 0xb662580028037 0x89628e851f13ad 0x6a120ce951ab1 0x186c27942bb81b6)) (q (w 0x15a41f78564869f 0xaec072436f833a 0xaee31f81ce81cb 0x18f44ee85311119) (w 0x287433943738c02 0x139c461816115b2 0xfbe0c080a3035a 0x371450e80290915)))) (q (q (q (w 0xc1f789c707ff 0x6b4273816106e6 0xdce46181810146 0x6b427381611439) (w 0x18bc32443ef8146 0xffc2b58c8318fa 0x11d60b081d5103a 0x1fec1ff817d0935)) (q (w 0x6b40b384e70146 0x1fec50e81610302 0x139c0b0847502ce 0x5f60c080a3035a) (w 0x11d61a2883f0b71 0x123405184e71c56 0xffa273c1ad0302 0x5f41b943ff8532))) (q (q (w 0x137c1ff417d89ce 0x139e6698d0c87ff 0x34444f082bd07bd 0x14fe1478bae87bf) (w 0xe4a2eacceb1029 0x20c43d088170306 0x73a1c9c7c91032 0x26dc41846178c76)) (q (w 0x1e840b6879c8c33 0x60c0b887c88c37 0xd8c1a4461b8c36 0xa1c68f462b8262) (w 0x19660b485048ca3 0xa339c63d1125 0xaf400144af895e 0x188e3118002857b))))) (q (q (q (q (w 0x15ca2b8c5710005 0x187400145738c02 0x187e30f80028c3b 0x12ea308c6110005) (w 0x12a400144bb8c02 0x12b625680028953 0xa25ec6010979 0x184c00144b38966)) (q (w 0x199630086648c27 0xa317c62f0005 0x180454442c7858e 0x1a463008b6c8d1b) (w 0x2eca34cc8e70005 0x18045c4469b8c02 0x121e30084868d3f 0xa263c4c70005))) (q (q (w 0x180419045b78b6e 0x1a863008e568643 0x74a351c6011459 0x180467741d38c02) (w 0x1ac63008c108d4f 0x952014c0290005 0x180420b42558c02 0x1ad64f88002882f)) (q (w 0x34c2207c40f0005 0x138c00146bb8c02 0xc4e189800289c7 0xa0fcc60103f1) (w 0x180434e427584ea 0x1a4e30086928d3b 0xa058c0b10005 0x193c00141d583aa)))) (q (q (q (w 0x107e300841e8c9f 0xa32dc65b0005 0x180408f44a18942 0x81e1038002823f) (w 0xa032c0650005 0x5f4001447588ea 0x1806717800282fb 0xa1ffc3ff0005)) (q (w 0x1114245400387be 0x11164c388ba87bf 0x2494491821305b9 0x3c41a746bf9162) (w 0xd3e198864912fe 0x24d467c8363073d 0xda42d646c59262 0x3a2d6c1270a52))) (q (q (w 0x1e12367c28b050a 0x97434046d197b2 0x18f467546e1981e 0x1b9e24b82a48dcb) (w 0x392375ca6b054d 0x1afc00f40e58336 0x73402e81dd1192 0x17bc26785ec8d7f)) (q (w 0x20046e487b6899f 0x111c0bc8183123a 0x2324470892102c2 0x17f45ad41798fbe) (w 0x99c13582850406 0x18ec01889910b2e 0x3a1419881790b1e 0x232418a86b1064a))))))))) (q (q (q (q (q (q (q (q (w 0x24942f4889700ba 0x17942b985950cae 0x23f44dd86550ca6 0x15cc2ca863b1322) (w 0x60e32a86530bca 0x7744b784b9003d 0xcc40bc81830d7e 0x24943298657062a)) (q (w 0x17a444b805d1192 0x162434841838caa 0x151c33c86330c9a 0xd8426788010b86) (w 0x364c5ac835b06be 0xd3c3ef81790eca 0x9dc31d803116ea 0x25bc00f86ed0eda))) (q (q (w 0x17942b986bf03ba 0x249447088511242 0x232432b88b10ca6 0x19542f4889700ba) (w 0x56c6d541798306 0x17a444b818302f2 0x5e62f286550cae 0x222a0c1c46b1a71)) (q (w 0x18f444642038c7a 0x22846798892888f 0x164c5f144b9913e 0x145c3d44593870e) (w 0x1f445dc888c8cf3 0x222358c16f02ea 0x5bc40a46bf8292 0x1fd40b188148de3)))) (q (q (q (w 0x1bc444c85450e07 0x19e444c470b8fa2 0x224444e816902ca 0x1c363858679902a) (w 0x1c3e44c81731029 0x1c4638687f50a8a 0xccc5f18ce50df5 0x34ac44683870752)) (q (w 0x151438887a90076 0x1c2c38687f50a8e 0x1c2e0b08891113a 0x2f8c67281110df5) (w 0xe1c1d483330b26 0x1c2c0b08d2b111a 0x446448889d0a2e 0x44608886790fe9))) (q (q (w 0x164e08887030fa1 0x20540b7821f1131 0x44608887d10b26 0x20540b985651131) (w 0x1ea4385821f82c2 0x5a440a41118222 0x122c3d445939132 0x5a40b287d11132)) (q (w 0x19e63fa881502c6 0x172a2c9c5930fe9 0x224444e8c7d09ae 0x58c3e881650f52) (w 0x5842c986790ad2 0x20520b2c8150fea 0x1fd40b2888d02ce 0x164e337856a82cb))))) (q (q (q (q (w 0x34ac4468bd719c9 0x34ac446466f82ca 0x1bee0648ce50cf3 0x22c04885930cdd) (w 0x2232048c16502c2 0x20c0b08d2b075a 0x20c71d8c7c8107 0x5940b08891113a)) (q (w 0x1bec0b0811a8107 0x24404180890ba2 0x5940b08891113a 0x224444e8dc88107) (w 0x34ac048c16502c2 0x2c5c4364593911a 0x22342e88d2a8cdf 0x224444e806117c6))) (q (q (w 0xe3a37dc08302ca 0x3394044438f8492 0x20c2c981610666 0x22442e840838df6) (w 0x19e22c9c89d02ca 0x20c01c816517ba 0x1ac440a40838b26 0x164c04181611132)) (q (w 0x20c10f87a88107 0xcfe041833e843f 0x46c5f1813b05b1 0x5940b08493080a) (w 0x10fc04187a9067e 0x2f8a09dc893043e 0x1244202811b0a9e 0x5940b0813b093a)))) (q (q (q (w 0x2274448833f0106 0x1ea209dc21f087e 0x227409d8c130e1e 0x87c04181651122) (w 0x4ec1f8870e8277 0x4ee04187a9067e 0x9ba10fc0830ba9 0x32c0b08891113a)) (q (w 0x1c3c10f81650276 0x2052041c0830f52 0x1f4404887a902d6 0x1bc444c40918106) (w 0x20e04187d10122 0x24644e88910cd1 0x4ee0ca8c1509f1 0x15920b2c09119d5))) (q (q (w 0x59440a421f982a 0x191414081e482cb 0x2abc26988a10c92 0x224444e8b0f15aa) (w 0x7962b1845b0106 0x9be2cb859d0b41 0x13e444681e516e5 0x73c048811f0f52)) (q (w 0x2054448889d0c76 0xa0629d889683cb 0x173a16cc5e51149 0x2d2427c88a508b6) (w 0x2d0c2b3889f0bca 0x20c448889d046a 0x2443d481e51116 0x24440a8ceb1142)))))) (q (q (q (q (q (w 0x8d629b80288123 0x2d242d485a70201 0x59409d847b093a 0x246448889d0122) (w 0x24604881e50289 0x2c0088d2911c9 0x44631e811082cb 0x3a19fc63f0935)) (q (w 0x5a1f8c3330672 0x4420b9c85702e6 0xcd4496411180ba 0x151408881868923) (w 0x209224ec1110146 0x4440d6454582f6 0x59c08882148a9f 0x1274568823104e6))) (q (q (w 0xe0449641678a9e 0x59c0888180842b 0x364c13b8de68223 0x8c62b3889e82cf) (w 0x20e204bc09719d5 0x44a1c0c1350272 0xbbc2dc4035806a 0xa341438db715fa)) (q (w 0x50e0a183c2850f 0xa362bd8a6f11a9 0x11a1e1c52913dd 0x1cec4d986f70f1e) (w 0x7a023c5290786 0x3d420f43c3933a 0x12761bb83aa883f 0x215a2a7c1930d15)))) (q (q (q (w 0x198c25e45939a52 0x2f450d45a1828a 0x3e205ec6d707a6 0x2f22d3c0b303c2) (w 0x7f44fe83310006 0xe05984bd096e 0x9dc2f689ed0eed 0x20b42cb85c506c6)) (q (w 0x179434c864b1062 0x206400f82130662 0x134c0018d5100ba 0x168440b84b7097a) (w 0x353429d40038166 0x2aba001c5a70006 0x36dc56c81d50c5e 0x169c6a68c830006))) (q (q (w 0x70c001c6d7077a 0x82a05ec6d7077a 0x116c23e861b0992 0x134452d882d0ac6) (w 0x17440c80bd09a6 0x1a7205ec00301e2 0x70e25484d310fa 0xc05980b50e4a)) (q (w 0x7f65e3855a83ab 0x1b5c11c898308a1 0x1b5c4c089ea8417 0x27ac20186b48473) (w 0x51411c89770726 0x108c1eb84bb1056 0x2f4412841d0842 0x75410580f100ba))))) (q (q (q (q (w 0x13b405980b50e4a 0x29ac36b83bd0006 0x260422940038006 0x6e609881b8817b) (w 0x7563db87ab1cda 0x263c30d8e150035 0x1a74209865a8473 0x7540fc81448727)) (q (w 0x10841c9806d0612 0x102c24b83bd1bb6 0x29ac22b805d0472 0x2cc00180b501e2) (w 0x6e44b3423981a6 0xef44fd8bf28373 0x8e400f80b3016a 0xef46ed423994d6))) (q (q (w 0x15a40c34451816a 0xef41c9845688fb 0x26021c9c4510612 0x8e41de84570386) (w 0x2d41c98df30dae 0xf5a05ac0b3077a 0xdac2b98413095a 0x16541de8a45146a)) (q (w 0xb472941c38dae 0x12dc25e83d30473 0x2cc2ca81b30386 0x5421c9ca91016a) (w 0x5844c78057151e 0x542228c05d02fa 0x1142256c04d00a2 0x12f426a81610aca)))) (q (q (q (w 0x11464c68c4f096e 0x35fa264c9fb0725 0x248c45888010426 0x1b744f385111192) (w 0x165615b81c90d56 0x12b40c5806d03a9 0x108c264801f0b2a 0x17424b80d30816)) (q (w 0x313c00184bf08a2 0xe4c2d084b709aa 0xe22c80b3016a 0xa05ac6d70179) (w 0x14ea001c393131a 0x2cc2d080310c76 0x1be205ec00309da 0x134c56c41d58316))) (q (q (w 0x371c00f4393896e 0x3e405e83928847 0xc27680b3004e 0xa342bd88a68007) (w 0x9c01281c2817b 0x3e600180b301f6 0x9c01280050471 0xf4c25e800301f6)) (q (w 0x3e605980f9096e 0x70e3dc8dff0ab5 0x116422d840b03f9 0x117a013c027146a) (w 0x7f607c83bd01de 0xb2013c521004d 0x3dc07c84ed004a 0xb6059800303fa))))))) (q (q (q (q (q (q (w 0x7f62ad880d1165 0x1a8211cc1730e49 0x3bc0de81bf0382 0xb40598003077a) (w 0x2292146c6d701f2 0x35c401383938c7a 0x3dc01684971ad2 0x194c0598003051a)) (q (w 0xa3631e8082804f 0x290c0168003004e 0x13b452280f909da 0x2a445fc402781f2) (w 0x3e42768458805b 0x1144210802c88a3 0x9c07c84af0ae6 0x2a4420982cc805b))) (q (q (w 0x104e1de84ed08ae 0xb34201861d0e11 0x13b422b83bd0952 0xb360018c8f01f2) (w 0x100e49481b9117d 0x114644b81b91115 0x2ff42f980df04c9 0x18f4228445f8ae6)) (q (w 0x3c6cc864888a3 0x945fe81d70d0a 0x2a640c044af8dae 0x7545fe84af08a2) (w 0x1164205805300a2 0x3dc22b845f1436 0x125c069829f004a 0x2cc34982cd0006)))) (q (q (q (w 0x134426a80270ae6 0xb407c84ed0d22 0x5842568180804b 0x15cc0128bf880a3) (w 0x514012c02701f2 0x142c205845888a3 0x7f60fe873f1366 0x7c413e83650d05)) (q (w 0x2d3c5348a6100d6 0x28f43598a170f22 0x17943a487430e82 0x22c4492855b170e) (w 0x247c491891d0f6e 0x26040fe88df10a2 0x82c24b845708b6 0x1ae36b83bd0952))) (q (q (w 0x7c619e86130c91 0x24a46ff8b151192 0x249422b85e51302 0x82c491891d1162) (w 0x3dc03583bd0952 0x9422880b3000a 0x13b4013802d059a 0x1b5c069800301f2)) (q (w 0x6e629e81b883fb 0x22cc29085e5117d 0x1ac24b81fd0372 0xb4166802508a2) (w 0x34c07c84ed004e 0xf5a013c0f9164e 0x2d420e804d1c4a 0x263a016c6d71302))))) (q (q (q (q (w 0x9c0b0802d03e2 0x2cc1de800501ee 0x9425484ed0006 0x94254841301f2) (w 0x4f4289402581f2 0x9e36b83bd094e 0xb6229877f084d 0xb4237842714d5)) (q (w 0x9407c84ed004e 0xdac2de8bf8804f 0x2a440138a4508b2 0x3e2013c0f909da) (w 0x4342b2402d93d6 0x129c25484d103f2 0x3e41de802d027a 0x9c00280f7004a))) (q (q (w 0xe36b80b30006 0xf642ae89d509d5 0x29a43a28782804b 0xb615d8082804f) (w 0x3a013c46d004d 0x13636b88e917ae 0x225c44584311149 0x1ae40a80831132)) (q (w 0x3ec001c003161d 0x30c2059c05d000a 0x8041d640b5958a 0x3dc087818d01f3) (w 0x2dea07dc05d000a 0x12ec014410d8dae 0x3ec0868ab68373 0x17400280f7021e)))) (q (q (q (w 0x46c54183f081f7 0x1407b818d01f6 0x30c207dc6d700ba 0x6341d282831d52) (w 0x17c21c8154821f 0x3c079832a80bf 0x2cc0c683a5021e 0x3dc07d80c90216)) (q (w 0x42e36b805d000a 0x3dc059818d0169 0x42c086805d000a 0x42c086814914ae) (w 0x3dc0c680fb0212 0x30c205ac05d000a 0xe40fd820104be 0x4340a383f10236))) (q (q (w 0x1b5c027818d0706 0x3cc19583a481f7 0x2ada085c18d0672 0x1b5c132828307e2) (w 0x13c05980fb1862 0x17400280f7016a 0x46e36b8668821f 0x3ec085804d021d)) (q (w 0x1407b80b3016a 0x318c0df404d80ba 0x1b5c1eb40b381de 0x3ee36b8540816b) (w 0x4a085c6d70279 0x1b5c00740138dae 0x2636b8008801f 0x1a6a087c6d708ed)))))) (q (q (q (q (q (w 0x1b5c29c413d8dae 0x52636b8546828f 0x31020dfc6d70f11 0x1b5c60a41f18dae) (w 0x7ee36b85d083f3 0x299a0fec6d71ab9 0x1b5c536420b8dae 0x7a636b81e884cb)) (q (w 0xe8213ec6d7174d 0x1b5c72d42bb8dae 0xcae36b8516859b 0x26021b2c6d71ca9) (w 0x1b5c489436b8dae 0xf5e36b83f48743 0x37220ecc6d703b1 0x1b5c2dc43f58dae))) (q (q (w 0x107636b8aae8827 0x19aa213c6d70cb9 0x1b5c1b744398dae 0xf7e36b83de86df) (w 0x47a1ffc6d707fd 0x1b5c04c411f8dae 0x19636b80648133 0x11d2103c6d7040d)) (q (w 0x1b5c29244518dae 0x117e36b86ce88a7 0x4ea236c6d71a2d 0x1b5c10f413b8dae) (w 0xfc636b83f0843f 0x53a143c6d7050d 0x31540f844758192 0x85223bca7f075a)))) (q (q (q (w 0x330c1d683a90512 0xea414489f8842b 0x1242256c9cd075a 0x200c4e684ad18aa) (w 0x24740a288b30b5a 0x26cc3c8863d0a76 0x1ddc3b6876f0d1e 0x24d402e8899125e)) (q (w 0x16b429d891c8923 0x1aac36e89e70f22 0xdd445982b31b1e 0xa0c4e683ab1006) (w 0xcf419d87e1125a 0xace02e8899066a 0x24b42cb863d09c5 0x9ac14482830bda))) (q (q (w 0x33e424882b3075a 0x209402e8899126a 0x24b2159c92f1262 0x8544e783350676) (w 0x142449642158566 0xa4453f83ad18aa 0x1a044ca4215842a 0xace5918291059a)) (q (w 0xacc4ef859d1c81 0x2262148c2911646 0x30b2119c05d0466 0xc60342b380ba) (w 0x200a159c2b30007 0x2b9442f8afb0322 0x193c29d8813123a 0x22cc159863d125e))))) (q (q (q (q (w 0x85402e88990466 0x273423b42158522 0xa4603d88d68467 0xace1da83b30931) (w 0x2861da83b30141 0x282166c2b31035 0x23dc46f8ab10ebe 0x159c2f2853b11d6)) (q (w 0x175c47783b70766 0x159c47540a18c7a 0x113c38d875d1562 0xec4014856308b6) (w 0x175c47783b70766 0x179447b800311ae 0x238c31e863f11b6 0x28631e853b0142))) (q (q (w 0x22a219dc5e511ed 0x1ce40a2881b0566 0xedc1d985b50ec2 0x159c475853b11be) (w 0x1bb44d982cc86eb 0x21cc1098374859b 0x514454856711d6 0x9ac166839686eb)) (q (w 0x7741038267062a 0x514454836306ea 0x284447805d1182 0x179429d88df11ee) (w 0x23ac558833a86eb 0xdd447783b70766 0xacc39b8a4b0ace 0x237c0a288a91036)))) (q (q (q (w 0xcee31d82b38a76 0x236a1bac3611ba9 0xa441cbc33b0006 0x35b42f842919036) (w 0x27943ae876d0b6a 0x235c4ac84630e36 0x236c60783e711de 0xedc1d983b10c76)) (q (w 0x165c0a081dd11c6 0xacc2d58573133a 0xa4443980a1111e 0x23bc5d487ae875b) (w 0x235c4ac806f076b 0x1c7c31d88db0006 0x238c15983b30762 0x28444781dd1036))) (q (q (w 0xed223bc29110e6 0xec4227895908ca 0x8ec60643b18766 0xd7c1ce82cf11de) (w 0x9ac1b28ba90736 0x99c3d788a9082e 0x210c03789f70dfe 0x230440d81750782)) (q (w 0x11dc37b83ad11d6 0x7741d889e50eda 0x174471829110e6 0xb3e15980a1111e) (w 0x18ec3538ac111b5 0xacc5f783150aae 0x174460881b02ea 0xa4443981dd11c6)))))))) (q (q (q (q (q (q (q (w 0xeb447580a1111e 0xb3c46b84770dee 0x2fe434e8aec875b 0x235c1d6833b11b6) (w 0xa4443981dd059e 0xb3e050888f0566 0x14c219dc33b11b5 0xacc1d78565023e)) (q (w 0xb3c0b080a1111e 0xa461488872823f 0x36ac18a8a2116b5 0x15940ad845b02c2) (w 0x165c07d88ef0ac6 0x15cc4ce8b81181e 0x17446083af0ca6 0x223c0ee82cf0566))) (q (q (w 0x236a167c2910142 0x1bdc150863b023e 0x303c4778ab10ec6 0xedc1d988eb0ae6) (w 0x774159805d1182 0xeb6050888f0522 0xcec08f82cd0541 0x284447805d1182)) (q (w 0x16746ab864c823f 0x47c4778c0f0ca2 0xd8c1d6865f11be 0x17446082cf11ee) (w 0x28444781dd1152 0xc1c007411f8522 0x206c2ba8b0902b6 0x236c0ee8b931756)))) (q (q (q (w 0x223c14882b30c76 0xe5c46b811f0142 0x28406a80d88143 0x47e21a856281b3) (w 0x2ea148cdeb003d 0x134427940bb8956 0x2a8c0af42b38a96 0xb602e802c859b)) (q (w 0x1f543d6816b1031 0x178c3ec42cf8c36 0x540b24307903a 0xcee09882cc82cb) (w 0x1a321cbc5e5129d 0xebe55a83ad8cfa 0x36aa1d8c1970a7d 0x81408b43b39ac2))) (q (q (w 0x816061818f160a 0x22821dac9d3003d 0x25e448b43b78c7a 0x1824450853b0c76) (w 0x14844d48bbe8783 0x3ac25984f288ef 0x5410f4491922e 0x241c1fa8bcc8933)) (q (w 0x126641680150932 0x241c06e80b1122d 0x20b41b1806f168a 0x51445d8105072e) (w 0x1fa40b0882d0782 0x1f040ca88d1031e 0x12ae18a84990326 0x51445d81050709))))) (q (q (q (q (w 0xe1645085e5129e 0x1fa441683c10956 0x12640ca88d1031e 0x12b6688801e8957) (w 0x64c3e0882d00da 0xe1416384ab0932 0x63c0ca87e911a2 0x64e41683c10932)) (q (w 0x13ca1c2c18f043d 0x7bc21189d30172 0x18ec48b811b001a 0x64c1db8193002a) (w 0x7c43d8dea8173 0x2b433241038206 0x7bc1e0820b08de 0x18f44508103001a))) (q (q (w 0x1ec6cf801e815b 0x40c45d80ad120e 0x20b4701800d03de 0x2e4700838d0782) (w 0x18f4450805d11a2 0x189456c87e8815b 0x127c59f8d2101ba 0x253c29480ad122e)) (q (w 0x20b47018809124a 0x174468838d0782 0x2b605c863d1142 0xf0400a869f01f5) (w 0x2b6056863b122e 0x228400a8437023e 0x40e31d89170c7a 0x2e40cf80ad0ac9)))) (q (q (q (w 0x40c31e88a100ba 0x2b420e8b9c823f 0x40c3e0811f0ade 0x20b400a863b122e) (w 0x5f411e8396815b 0x2e440483c1124a 0x124a081c0ad0922 0x34fc31784350216)) (q (w 0xcf42e585691516 0x1746c3411f8336 0x40e05684910206 0x251c4838867129d) (w 0x245c2b380030bca 0x21e435589e70c7e 0x1fa4492805d1142 0x57c03a80d88327))) (q (q (w 0x202443383968337 0x159c4a380b9105a 0x241c1e08925015a 0x34c16383b4833f) (w 0x21e40af88a100f6 0x24940cf873b0d66 0xf044168e031012 0x2e44c987e9015a)) (q (w 0x38020cfc103120e 0x380c45083db0bca 0x1b4c1ba41ef91a2 0x83c36e831f063a) (w 0x3743b586ab168a 0x22ec2228917068e 0x7bc17c81450162 0x23440cf8567128e)))))) (q (q (q (q (q (w 0x40c3f489930326 0x380c404893b012a 0x2b41e0882d0172 0x2e60ba8e2c815b) (w 0x40e07482c70ce1 0x257c39f84a5072d 0x245c0c284730327 0x5d408187e9098e)) (q (w 0xf04492805d11a2 0x6160568931105a 0x3ac279419f9c62 0x279c215850e83df) (w 0x2cfc5c386ab0e42 0x13fc280852102be 0x17943f4894f02de 0x25427980d301d6))) (q (q (w 0x24c441689251276 0x67c25984df015a 0x64c0af420b8782 0x1fa20c9c16f01b6) (w 0x12cc105819303de 0x24940c288a1033e 0x2b4498882d0782 0x64e0508686830b)) (q (w 0x1c120cfc0a113ad 0x28435b41ef8142 0xb1e050867a8417 0xb7a1a3c0a10cfd) (w 0x2843bd42df8142 0xe5e0508b3c86eb 0x1b021dac0a11655 0x28452c441d8142)))) (q (q (q (w 0x10e05080428847 0x6a2181c0a10605 0x28409441a98142 0x10ae05085788253) (w 0x140a17ac0a105e9 0x2842e644458142 0x1186050846088df 0x8da0c1c0a10305)) (q (w 0x28411242378142 0x2860508432844b 0xc2219c05d17b9 0x3402644738986) (w 0x1360558544801b 0x1592055c1b9189d 0x35c0d641b988a6 0x108437540d7931e))) (q (q (w 0x105c15544218a76 0xc94326445380ba 0x108633184208923 0x1fd445286591131) (w 0xe42249c89f1116 0xa3c64f8a7f0466 0x20c404f87ee8467 0x77424a44999032)) (q (w 0x167414383ae892b 0x127e61a81e2875f 0x99c18881ff0575 0x76c0028c5318ba) (w 0x160ed86ff0622 0x1bfc00280f5054d 0x1fa2002c56703b6 0x5d40b6893103f6))))) (q (q (q (q (w 0x20b4478838d080e 0xb1c34140f591a2 0xe0c1bf8e8a82db 0x229c0ba881683f7) (w 0x20c40ba88d4871b 0x12ae31f8298880f 0xcea257c1af1072 0x1c9406985eb060e)) (q (w 0xd8c31d805d13b2 0x197c3298853137a 0x1740a088410456 0x6cc106863d1122) (w 0xcee41e81af0772 0x12bc0a085670455 0x6bc1dc81b30676 0x38f41dd8a6a8457))) (q (q (w 0x8ac0a2863b1342 0x6bc1dc8141003e 0x17146fc41af8366 0x540d784ae8367) (w 0xb5c1fd823a835f 0x1cfc1cd839d19da 0xbbc57e422b8dda 0x19dc5f7423b9b6e)) (q (w 0x12be2fb82788677 0x105e20b836513ed 0x1ddc62f842b0bdd 0x259c1b8442b8e3e) (w 0xe6c1ce831d01fe 0x3fe21586f70d66 0x4ac2f886a902bd 0x6dc06c81930b36)))) (q (q (q (w 0x1d541ee80ff036a 0xbd410586fd0dd2 0x1484291851f044a 0x1d4231850109fe) (w 0x26d420640d980f2 0x29435640ff8ab6 0x4c445340a5817e 0xd1c07340bf9192)) (q (w 0x6d602e828c81cf 0x6de1428283131d 0xa0e077802f010d 0xd1e1ea88e919a5) (w 0xd1c1b8ce951a19 0xdc21a3c3d502f6 0xd1a1b8c8e919a6 0x5be2a9816102de))) (q (q (w 0x9040bd81611095 0x154c0b7817b07aa 0x5ec2a983d511d2 0x5ee00d87e082df) (w 0x1914277858904c1 0x2642b284d709a2 0xa3c1c88243049e 0x46c0978c9f05d6)) (q (w 0x58c62682fe8133 0x5ec04c80691cf2 0x58464f82eb02de 0x1592034c11b025e) (w 0x1a42b4848901f6 0x1ec2034cc6302c2 0x7ea04cc81d02d6 0xcd4745412f953a))))))) (w 0x4bc1d583a90512 0x5ec0b089cd02d6 0x4be034817702de 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3874194599633979097127),(1,1761487),(2,129204898619527),(4,98967590600839),(6,106113409409163),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,7084112724291507142688),(13,123709487775768),(15,1425454),(16,109962371203209),(18,492729455333725819393146093590),(19,309519165923789312967666040849),(20,995415378846400626),(21,19647221536763092773609498),(22,14362877985),(24,14362820694),(25,7674750846158937096327),(26,55616823422429918951276679),(33,309515236545769524621889232925),(34,66498631664601462463430801),(35,2535585954171766862924685915693082),(36,16174768297),(38,123155772538913),(40,67707963380147953391984673),(44,102816686727334),(45,936862535705043083),(46,1581239),(47,61964384996721368115658891),(50,68010231782592303374811250),(52,68010010322565531736088609),(53,623989487689348263511924850710),(62,109411771653779054783848495),(63,871585958027008451779867836448),(65,12214255649),(67,815239503753166984),(70,70729835076710823032340616),(72,123707273224246),(75,510089633793168602180895555615),(76,107212047654937),(77,356564514194065579107261063184),(78,14056981969858187427872),(79,96718677764131256539545629),(80,16617317561419300461217300369379508230),(81,105563586494497),(82,710602367484690443780088840211),(84,39216688545572550453213186462837874828),(85,8154442781860782784658),(86,131956496031856),(88,968387731620257906),(89,7932879158553416450186),(90,116561924391106),(92,37782510941182860571664415),(93,64987621918987124745617555),(94,1135012671697158205),(95,8043645209524696244251),(96,50180385222982426264936842372453842978),(98,123616834470152191827386402),(99,37782916774041237999403034),(103,1859771),(104,995394484165582994),(107,1085473072976502815),(108,10322970482954440877665377641899041991668630020121),(111,1053962173465280683),(112,117659959230487),(113,309519165923793816569373777949),(114,8301904116411758010391),(115,212942008510136900825406062598),(121,869298093518168209),(122,131954281152545),(124,869295894494969993),(125,1139534415615557826),(127,1282428977981034861928598644399261375155879942),(128,1044940678881411224),(129,100615582802034),(130,8855419042361449373723),(131,129204897710126),(133,1013426478418354370),(134,869298643206905995),(135,76171219020324040940814530),(136,1139532212229529633),(141,123708078530705),(143,8855450571962324295794),(144,6899906537418346700947),(148,14351832620417824284678),(150,544759510679549847462585991314),(151,68010010322565531735171103),(157,1013423728632537245),(158,138554640146547),(159,124256559382697),(160,124258102993071),(161,9298244504918987227251),(162,1532018),(163,995415927595483293),(164,1139532215182966941),(166,95664692748331),(173,12282405030),(174,940872213031940002235445379123),(178,123158390112289),(179,34156139369243294849949728),(182,247603725516224686323537100806),(183,106113073422369),(185,67705232996282978609143839),(187,85772108693537),(188,16980508762),(189,118207701319704),(190,105563586183201),(191,123155772473377),(192,123158188490785),(193,2292159902540046377447467346436130),(194,1080944732324888602),(195,123158188458017),(196,16980516942),(201,1841990940500246534),(204,123708950913169),(205,1012721393246282214481181491225),(207,1747451636638908488),(208,124257096310953),(209,554660008826812776828734939272),(212,247605841542286926641138581510),(213,23757471843),(214,105563586428961),(215,107213860454534),(216,873796743799586950),(217,309519165923820841466545692704),(218,12952952865),(219,1008903635055517729),(220,1085491218274844829),(221,14905419600110310195234),(222,873791246241448070),(223,98968060395688),(224,873797843311214726),(225,871585958248666644077842006032),(226,1080969475833340048),(228,981886983817388059),(229,7195099482442398113937),(231,14362787926),(232,1324087979945549830),(233,6863017558368448749683),(234,66496713050082214595928203),(236,1085496717913743554),(239,124259243778183),(240,13893034119),(241,12281446446),(242,1013409982253522998),(243,2821376423085825177876739355798879612016271512),(244,101716369694873),(246,64475265903537215234865257122017591328),(247,1837523629186318408),(248,810744701695393960),(249,58034195383254618657267743),(250,1974467),(252,8302030242499421012125),(254,98967590625448),(257,102266796138554),(258,68010010214469245141696659),(259,1085468677548400754),(260,128102769434758),(261,1769969634775760968),(266,1053965471060451424),(269,9298244486225611669684),(271,1013423728632266909),(274,14315123814493904920648),(275,1135030266030170142),(276,1053944579131490442),(277,68457533955205107709237806143256150048),(279,9298086840439994327101),(280,100063209406518),(281,76169447916699839395790993),(282,8302030246898272804978),(283,47688082829932397421023843468236267546),(284,8264798949741574537249),(285,1974453),(286,7084112724291506929693),(287,102815948218414),(290,8855365002462174257199),(291,279803768724232379098615513114),(296,1085495066498539680),(297,9298240007368015610001),(298,138554640064627),(300,1085468126852882577),(301,343044507239979073989135416893476788502544),(306,1013431426891710658),(311,111229772515131321293602870),(313,123709890822174),(314,132506252058738),(316,981897980947316763),(318,1085484072456175761),(320,100063209275446),(321,7932915191198860320903),(323,16174686383),(326,12214755361),(328,131955221184624),(332,1597526),(334,132504104542368),(335,118210788909194),(336,11806740428032691372064),(337,7084382987553988771984),(338,104576031409769848825667615),(339,14362820723),(340,114363102093451),(345,76170591772482038731997334),(347,86446239720617418101612566),(348,1013423726081351713),(349,98967791960232),(350,100617462112370),(352,128107534540953),(353,37782879876059936313393181),(354,869295894763405457),(355,1751918947952836614),(356,851282596369686674),(357,7600923335263932358715),(358,18136064199188913963876374),(359,105563317993505),(361,16174915760),(362,106115490029744),(364,100063880560694),(365,114859759342597481028821024),(366,11142342363015744405542),(367,7707625168855826912316079257256008),(368,139104396083425),(370,8634004010904221769771),(371,56826413324833400894414988),(374,878307490922766367),(376,1085480771773636752),(378,15052993577442018426905),(383,810742502202245148),(385,1823983689890258962),(387,107215269855265),(389,107212853870625),(393,132503433551986),(400,138554036166771),(403,9298212975317508284491),(404,7707909931336695836263705259753531),(405,1139534413803233425),(406,16980517077),(413,100617462079638),(415,14361747489),(416,8043618185727237677083),(417,76170370064709454268063775),(418,16174940333),(423,118209983733913),(424,70730278001249820706267283),(426,101167352111155),(427,1013426477411336337),(434,98967926169768),(435,1657522582549143597),(437,954878033860771985),(439,1139534413803561105),(440,869282699550007326),(441,105563585773601),(442,4317051569790144544820),(444,123159128162400),(448,8080493645739030790198),(450,1013423728632242329),(454,864793389546553377),(455,9298023808194401697969),(457,138550679928947),(458,1044959372726902990),(459,14942272545964605792262),(463,34156139261156903793131568),(464,98967590600871),(465,13577312604387119996975),(467,57491484122092335728539755907505143818),(470,76170886933893068560138355),(471,76171218975284743984250995),(472,106114617385105),(473,6863017558367844589683),(474,15089702383366206349318),(475,131953610088560),(480,131956093378672),(481,127558516924462),(482,16980050101),(483,107212048482320),(484,12765561280206010277919),(485,37783101309056312618377276),(486,1085491219483205826),(488,16980517033),(490,123155504037921),(491,869296444452053127),(493,2398346975798534291481),(495,1013430325701976209),(500,34155991687204313848209440),(501,309512515282083774287235506198),(502,896344759624742092240539213854),(503,8302021228153206439969),(504,869296444452053131),(506,1013416579524960401),(507,12282175623),(511,8302003195060381950066),(513,5111707018196975146580953457221654),(515,1135012667535925281),(516,7674750867052342616200),(519,12953493618),(521,132503232151720),(522,103916131229862),(523,6863013053119688204403),(524,827043686533867342118183862342),(525,940939013525403965817992208413),(526,18943669318712983088976300106284654626),(527,7932937721842857205875),(528,14698537099),(529,2535581007247792759326507889188896),(530,1053955576194228362),(531,869298643206906003),(535,129204361732241),(536,309514329630138465305336471574),(537,869298643206905910),(538,1013426478418247825),(539,118211795673235),(540,1085491219952844960),(541,9298244509318241714379),(544,37783211921946417352228890),(546,30226429398166602210934808),(547,105565331021888),(552,132505111167090),(553,594267440659900176538755268723),(559,810745251450986635),(560,15053052125886106181711),(563,968389382095683719),(566,5131929998821941100668092343787657),(567,15052993577442018517068),(569,963874235381686358),(570,56826191963904516446953612),(571,309514329630138468605683499040),(572,11408908334),(574,936854286347993121),(576,12282290222),(578,7674534665130150518817),(579,981902930294153331),(581,123709823328401),(584,15570755765),(585,41875428505725463853129035966985977887),(586,132503433552047),(588,792357794553531445545344958494),(589,14362001441),(590,869297544232173725),(591,113262584062016),(592,132505580994674),(594,12987070831177367224352),(596,118211795902578),(597,1597495),(598,101167352135726),(599,65894058065304359924916251),(602,279805884528870633537433624608),(603,981902380739747986),(604,6774919089568276229852973167591478),(605,981901281160478835),(607,117657945956491),(608,15570755737),(610,66496823744058005826723980),(611,118209782112370),(614,4868357728522676066395152535781406),(615,911158025053197449290488053794),(620,128657223237738),(624,15570804917),(625,127556302315634),(627,7121217923957510086686),(628,1925207),(635,968379483471134753),(636,123709823656093),(638,64986551913254707258335368),(642,309519165923789306921090285597),(650,856711332602670283501880361034),(664,118209782186017),(665,113812339654689),(666,113811735674913),(669,1794162),(673,4543737650481146651058823999266847),(676,8597011493599558443158),(678,132503030833198),(679,123709756252305),(682,1085495067505336465),(687,9298140911124588765262),(688,1008919579114192929),(691,1925234),(695,118211795427475),(696,15772442738),(697,15705333875),(702,124806650757288),(703,1925175),(704,1053965470992777249),(705,1080984870673580113),(707,139103321718941),(709,9298028296396704841807),(710,7464550728467797728579036809797680),(713,8265006116423945207841),(719,123708950945937),(724,16174940329),(726,940939013525403961419945697309),(727,37782916774043986778521632),(728,8670843514138551246982),(731,12282404978),(733,95665095450673),(735,8855365002463449587776),(740,118210789040281),(745,8855274878243026100282),(747,1974327),(750,1085484071449370769),(751,7416298266895443984529),(752,128103306305670),(754,2072690),(755,1013431425616593053),(756,2072631),(762,86745039536134485736423450),(764,309520072839559989372977274906),(765,309512515282083773737479692314),(766,1080987069696835665),(767,2974049),(768,12147957874),(772,1794103),(774,15571050708),(776,16443531378),(777,16443400306),(778,1008926176184057889),(779,14362787955),(780,1135039063197065246),(783,15235178610),(784,264946977058590268120166260767),(785,1099002567986659442),(789,94905288935630121780789279),(790,86441553675610017862246425),(791,16443416690),(792,792357796324364807038459904032),(794,309520072249192106574746091552),(796,111225787599529898595065903),(800,213862662717494),(803,343044507442738779007729504566237886537760),(808,1085496714558021798),(818,1135035763589070963),(823,113261912899638),(825,113261912416334),(826,1085491769373212845),(832,1135039612953428139),(833,14315123789751604543522),(836,15089887040847405711394),(837,123709756276893),(838,138554036093043),(839,3547451),(840,981902930495455347),(841,1103501769634365555),(842,68008940267284168001929247),(843,111225787599529900205940815),(844,16174981234),(847,119861197480051),(849,117658214096924),(850,927827288299659292),(851,7785363769252576936051),(860,215511930159158),(861,1135041810433212531),(862,1008919575893114911),(863,57128238951367436309504136),(865,3350823),(866,41875550224953368170963243486224515120),(867,224308023181366),(868,19647258394225192691089440),(870,3481903),(872,37782326473739374294351901),(874,11812519982),(876,29319845736439718850330655),(877,3383611),(878,3416379),(880,9298244509317838790827),(881,101167351906350),(882,927841588461068319),(883,104579868404599722252656671),(891,3547457),(896,3219811),(899,3219787),(907,262466865186225991416331452422),(910,3481935),(914,80273610948638),(920,11585037196439035723823),(921,1507445),(931,1080944184179867760),(934,1053922586415644778),(941,3383659),(942,3416427),(946,11806425149669892284448),(952,968389381894381715),(953,29319698112917294823981078),(958,864770298594459679),(960,2842959),(961,106390084321065885076029457),(966,34156139261156903793066016),(968,3416445),(969,34155991763780352531103776),(1052,819735405792378934),(1056,864771402066083904),(1059,12765709898993713274909),(1061,106115020095645),(1063,963869287847886934),(1067,1008886590141939808),(1071,4612172457219889520669),(1075,104576695564619044209549341),(1077,1135006073687965820),(1092,1384601),(1140,106114483200145),(1174,1008905284121591904),(1180,27808651527886044909617183),(1186,67706967134359789363265632),(1199,3383583),(1201,16174735529),(1202,12802603372845937917984),(1203,10551947470165694996502),(1205,72842392754699580916326432),(1206,8264979067335235330075),(1207,3383599),(1208,12986944725439260139551),(1209,5111761502069282085085689812615227),(1210,8043618171438351753274),(1211,1080943081916342302),(1213,123708548587665),(1218,309519165923766794971609792538),(1223,123158188392481),(1226,132502896615594),(1228,2629947),(1229,309514328670813196232205615135),(1230,127558516924591),(1231,3121505),(1232,963850593868234838),(1234,3514721),(1235,2892097),(1241,3383643),(1243,1080992561818869790),(1248,118211460325578),(1249,11677589535),(1251,117660630564928),(1252,14362787870),(1254,869290946961080477),(1256,138552827887740),(1261,14430003350),(1266,3383631),(1267,3416411),(1268,138554102481008),(1269,14430109903),(1275,12282355882),(1282,1597606),(1286,34155991763780352463994912),(1290,842274297670213779),(1291,3481969),(1292,1135030266030686301),(1298,986406530189934742),(1299,15168299209),(1301,9298244509318241452204),(1310,9298140900131283918875),(1311,15771320350),(1318,32644945066126123295170586),(1321,11585073225236054728730),(1322,85767208951836),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1339,13023964328122020233296),(1340,1507433),(1341,860217),(1342,129204361674891),(1349,15101173920),(1350,106115221528736),(1355,37783101309056312685494304),(1357,9298212957725321977899),(1358,106114617516192),(1360,27808651491856696322809878),(1366,73752592532275843088703636),(1368,13356005721448725102666),(1369,896306371543924372040243961903),(1370,16174940336),(1371,869298094524833945),(1372,8855419053355559501905),(1373,10551803340134145040406),(1375,7158178974346951868550),(1377,12765709902292852490266),(1383,708163969013839053447290413078),(1385,109412398870107956041179215),(1388,16376062105),(1391,309514329630138468605683433504),(1393,34156139369260888311283782),(1396,279807093454708262015361998880),(1397,1562802403186180128),(1401,123157516910679),(1403,37783212016548400826384464),(1406,1999089),(1410,7932820613957418115208),(1412,1499305),(1413,12281323566),(1414,9003002017000365203609),(1418,309519165923712737481087778833),(1419,113261911916591),(1420,12282363950),(1425,16980517057),(1426,958521),(1430,1080977166776803358),(1431,129204093018158),(1433,37781330205425513064038426),(1435,4612208486017445355549),(1437,309519165923766794971811274812),(1442,19647258430245742634549270),(1446,1445724207648178236),(1447,13577366650333239771216),(1448,4612203982417885093917),(1449,14429634643),(1451,11806479192865622065184),(1453,34155991687204313848217632),(1455,819734302320672799),(1456,819754099772031030),(1459,14020088509751939129436),(1460,14429085767),(1464,1558361475721682970),(1466,15168364745),(1467,58337496888945382551404692),(1472,15168250022),(1473,1053921484756082719),(1475,29319845686869884500394006),(1477,132502896590993),(1487,1085491767225467048),(1489,14430052502),(1493,14429905031),(1495,106114684551321),(1501,15570837657),(1502,139103791669429),(1503,11806479192865622130720),(1506,14429905049),(1509,1044959372793946286),(1511,1013430876330262673),(1513,6752269527285920612497),(1515,106115020071065),(1524,19647258443765338347929626),(1527,101167352111254),(1530,309519165923766780676683456544),(1539,14430101654),(1543,16175087782),(1549,113262181089338),(1550,1695939),(1551,113259361976367),(1552,13825605679),(1555,106114214731921),(1557,14429659271),(1559,119861130215514),(1560,13825851536),(1562,113262583087151),(1567,837768498281513018),(1570,98967590600734),(1572,1017931177355690118),(1576,7416311777694326096007),(1578,12416573609),(1580,9298172442926029996188),(1583,12322906976431257542726),(1585,1761475),(1586,16376193191),(1590,2957607),(1591,11745443975),(1594,106114684625056),(1596,968389380820631698),(1599,1085466478122491934),(1600,119857236893723),(1602,12987016787981905813536),(1603,1085466478122246174),(1605,16175169712),(1607,12214755358),(1610,1139540463667871925),(1612,1053962164874338334),(1613,12765628834750780792858),(1617,1135026959375114270),(1618,15168037033),(1619,981896331680506002),(1620,123708951314577),(1622,76473561164692741804105885),(1626,1080981022584717456),(1636,941344690761965702),(1637,869298643206905886),(1639,91281500304216125042147366),(1640,132506252353583),(1641,106115288629278),(1642,15771516958),(1645,114363102224523),(1646,106115422724249),(1647,896308694488260742),(1649,8855364996965891448886),(1652,6789217058629136621704),(1653,927841588460568607),(1660,9298240005718076661856),(1663,309519165923789313519502458912),(1671,1053967119656853683),(1673,7158178969948368552070),(1677,71032767692543465094471831),(1678,12765628834200420999194),(1695,14027399352),(1699,100617059377297),(1702,14362239006),(1704,7651278878),(1706,1581225),(1709,1053941280395296874),(1711,927840490828922958),(1713,819754099772031091),(1716,119858982183002),(1717,264946977058585753522872246294),(1719,8633913996085943459883),(1720,123157517066336),(1729,128652524994607),(1736,123159127523375),(1737,11806425149670160719904),(1739,197919140020263),(1740,101716973510795),(1743,453138950417373309717425946650),(1745,117657408553007),(1747,132505111175313),(1749,6863017558368784269427),(1750,1080977167783157791),(1751,91284746309640615218200616),(1752,111234162421339913628229664),(1754,1288112508703596570),(1755,1974456),(1758,11585361481450796834863),(1762,123708950970513),(1769,124257096294505),(1775,12282355761),(1776,132506923172013),(1777,16980025497),(1778,708167596529302768272017711126),(1781,131955220676655),(1782,13577312604388730609711),(1784,4746628607068213612765908798103718),(1785,7158165463545855164550),(1790,104576695564622343550132250),(1796,113262181335098),(1797,113262180384815),(1798,1053960522788364423),(1800,9298244509317838848174),(1801,8043708243427744768027),(1808,119859250946183),(1811,66498483964537087903039633),(1812,16980287672),(1814,37782510941182860168790047),(1818,8855491110951476633678),(1822,13826023471),(1825,9298212975316300472413),(1828,117660630016064),(1831,139104395854029),(1832,16174735513),(1836,128649974636591),(1839,1080977169931173919),(1840,12282314798),(1843,8855491099955487432747),(1847,138548129792079),(1848,138552290705532),(1857,1053944578527281198),(1858,981883686357368922),(1860,16980041909),(1864,9298122867041077305433),(1870,9298240005716868702286),(1873,940910601039015841510602686524),(1875,1135039612953567401),(1876,869295894763380881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae4e68cd30751 0x4bc0b58a9d1995 0x1a60b0806902ee 0x1a431e85670429) (w 0x1a60b7805d0106 0x5bc0b088e91289 0x4bc0b08c74825f 0x4bc631811a825f)) (q (w 0x5407b89da825f 0x5ae02e811b0016 0xa540b5884b1259 0x5bc0b0812f0536) (w 0x15944bd8272825f 0x7c6e286a482d7 0x5840b5816300d2 0x5bc0bd812f009a))) (q (q (w 0x26409d8c20809b 0xf540bb816f02f6 0x136034801f009a 0x1a62f384870469) (w 0x159429b85690276 0xc032409998c6 0xc2c0da85690aca 0xffa032c1610132)) (q (w 0x58402680650c7a 0x72a032c05d0106 0x6f204ccbd711d2 0x44a097c0ef001a) (w 0xce427e812f0d7e 0x26414d80f30072 0x21aa04cc161009a 0x356a079c37f0706)))) (q (q (q (w 0x294c2b38233029a 0xf2449c873b0d1e 0x2eba0a6cc3f0262 0x20a0b1c04d02c2) (w 0x2ada0b5c05d0c12 0x11020b7c04d067a 0x159c3128d5b0426 0x6d40a684970c46)) (q (w 0x5ac74281310a42 0x3cc61f857d125a 0xdfc66584270592 0x5bc1ad8377070e) (w 0x58c1478295003e 0x17404181610132 0x5a4496409980ca 0x132079c2ff188a))) (q (q (w 0x584162414d867a 0x309c079414d829a 0x264032804d029a 0xccc17986488133) (w 0xccc1d4804d0132 0x2660b0804d0132 0x174041863d0c01 0x5cc40e40f3809a)) (q (w 0x5360058011002a 0x3bc1eb80350011 0x3ac0068238806b 0x19404c817f009a) (w 0xce42a18cca82c7 0x12720b4c17f0706 0x5ae01a8e210496 0xce408982010749))))) (q (q (q (q (w 0x2c1466f877082df 0x58c11c80b702de 0x54c0ac804b02d6 0x2640bf804d02c2) (w 0x3e2025c0f300ca 0x12c213816b8672 0x134032809902fe 0xfc407c416f82c2)) (q (w 0xd40b78239021a 0x2640bf804b0706 0x58402680f300ca 0x3e40b4811281f3) (w 0x12c1c1803502c6 0x2640bf804d02c2 0x8e2025c0f300ca 0x3e60bf8139026a))) (q (q (w 0xd40b18169022d 0x5fc02681610706 0x43607980650132 0xdc0118a250169) (w 0x3bc01a8067022a 0x4340a9815901f2 0x5fc02681610096 0x3cc0328099029a)) (q (w 0x12e0778c50806f 0xeac11c8b7707e1 0x5a420084f10962 0x58c07c8117022a) (w 0x1340b081470096 0x19404c814d02fe 0x13d201bc03701e6 0x5ac01e40678802)))) (q (q (q (w 0x264026816100ce 0xcf4089403d82c6 0x1340b08163007a 0x53c66e8e20807b) (w 0xd41c180370496 0x2640bf816101e6 0xeac026803d00ca 0x3cc01e80350706)) (q (w 0x264026816102fe 0x3c11c403580ca 0xf8c05a40378012 0xcf40978548807b) (w 0x8c10440679776 0x2ca011c11909ea 0x19c01b8023001a 0x5340b0833d1776))) (q (q (w 0x13401a80c301e6 0xd6032809902fe 0x2d400483e50811 0xde005806300c2) (w 0x5842428569131d 0xcc2f3404d806a 0x1340c382cf0ad6 0xce005803502c2)) (q (w 0x13601a816108f9 0x15ac2f3814b0095 0x32c01b404b8016 0xbc1418119022a) (w 0x134077804b131e 0xce01a81610066 0x58401985690301 0xe344594033806a)))))) (q (q (q (q (q (w 0x28c08d82ce806f 0x6b42f385648097 0x2c01a8161131e 0x28a026c033080a) (w 0x13401781870236 0x12a017c00b006a 0xd92026c00b006a 0x196133826903fe)) (q (w 0x14dc2f380ab08cd 0x1c065810b0aca 0x3bc08a80330016 0xce0178161009a) (w 0x45401980d10ac9 0x58402680ef010e 0x61a003c02f000e 0x1e00380351856))) (q (q (w 0xbe25881350a31 0x14ec019c34f0519 0x24d2026c035030e 0x5842b24067880e) (w 0xf7a043c04d0a6e 0xd405181ad0022 0x2640f987248133 0x1340038035010e)) (q (w 0x5401a83ee810f 0x58402680870d16 0x87c0348564809b 0x21e0b0856880d3) (w 0xd40be85310519 0x318c0b083f48133 0x81466440b38132 0x1c0b080eb160a)))) (q (q (q (w 0x5c0b8884081a3 0x58403440178e4a 0x34400b8011009a 0x2cc16781ad000e) (w 0x89c28540b3806a 0x104438d89e7054a 0x131425d40ef98be 0x3ce1e9843f0886)) (q (w 0x10dc06581d50b25 0x58407980b50566 0x3c44c78181000e 0x123a079c035030e) (w 0x2dc25d83d304aa 0x3bc2c0856701e6 0x185401b845b0cce 0xee41ec8561009a))) (q (q (w 0x125c01a80b307fa 0x2c1405b846c81e7 0xe2c1c4800e81f3 0x1c6c4f385150217) (w 0x194c2c08c5f0822 0x19c07c859300ae 0x58424b8bd301e6 0x18544c7818108b6)) (q (w 0xee41ec8561009a 0x2cc0c380f1000e 0x61c07884f3006a 0x752079c0350166) (w 0x15fc04140f98196 0x9fc0d4410d81e6 0xbec1078079073e 0x24ac4128cf91262))))) (q (q (q (q (w 0xd8c56183490696 0x20b2089c5d70822 0x44c098850714c2 0x13cc07585930082) (w 0x125c34789e70f22 0x3bc38f871b0bae 0xd8c086858118be 0xdc0c3845b00ce)) (q (w 0x2cc2b0804d0c2a 0x20c00383d9006a 0x17a4041410d81e6 0x13ba079c10d01e6) (w 0x44e31e810d8952 0x61c2e485d70105 0x3664674412f806a 0x1602042c45f010a))) (q (q (w 0x47428884110ace 0x214044810902a2 0x15c2b0818702c2 0x354209ac98f0302) (w 0x52e41682271676 0xb1c107827f0d05 0xabc15885810d8a 0x18ac1a5856705f6)) (q (w 0x4d439d868f00f2 0x24ac498807b003e 0x52c0ba813110aa 0x2ac2f4806706c6) (w 0x13430a845b0d22 0x61c2e480830ac2 0x1c2c9812f0082 0x13bc24b84f5006e)))) (q (q (q (w 0x44c07980350166 0x61c07985c90106 0x13d2055c0350166 0x61c07980ab01d6) (w 0x13ca055c0350166 0x2d421f8151016e 0x58458285df0102 0x6040c380c301d6)) (q (w 0xd40598165131e 0x13cc07884468103 0x3ce01a804d0976 0x188429085e500cd) (w 0xf6407985670b02 0x185401b818708b6 0x206402688cb0ac2 0xd405980810156))) (q (q (w 0x159c59d858081e7 0x224084812d06b6 0x148403d801f010a 0x18540b085e900ce) (w 0x234440c88cb0ac2 0x15c055816504fa 0x60400380810b26 0x61c2e48083131e)) (q (w 0x13401480350166 0x3cc277849709ea 0x20602680f30d22 0x61c31e8e510105) (w 0x18bc5864085806a 0x123c04280290952 0x60404083cf07a6 0x13401a80b3030e))))))) (q (q (q (q (q (q (w 0x21604380818006 0x22a025c3070095 0x2dc71340878212 0x30c2b784f3016a) (w 0xe3c047408981d6 0x2dc0a782eb0157 0x2040b084f3022e 0x18c01a80c301d6)) (q (w 0x15bc00a8149016a 0x540b085df0112 0x2c12044c0c301d6 0x263c10284f519be) (w 0x1c01a81610112 0xd407584f701d6 0xc84160828c8113 0xc014869f0292))) (q (q (w 0x60426f8299009a 0x432059c035010a 0xa4c00f40b7955a 0x11242e18253149a) (w 0xbac08b80b7016a 0x42c007841105e6 0xe401d82490b02 0xd6c045808f0ace)) (q (w 0x544028812d023a 0x137c14c808102c2 0x15840268615006e 0x2242c980570006) (w 0x2144c78181000e 0xce01980b3006a 0x15c0408161010d 0x263c00380890b26)))) (q (q (q (w 0xd404281810066 0x24c0ff811880a3 0x42c05540878072 0x2040b08051010e) (w 0x1c044859300ae 0x60401980c9131e 0x2a2028c035010a 0xec00780b5049a)) (q (w 0x144045808f0072 0x2cc01980c90196 0x6044c7859300ae 0x58426f8299010a) (w 0x2040268007006a 0x2140c340338112 0x514019c0350066 0x3241bd814e8077))) (q (q (w 0x195c02f854a809b 0x5540a780cb0cc6 0xb9c2c98137043a 0x1c0b0806106fa) (w 0x263c0c081870066 0x3c45e94051806a 0x3c01d898f051a 0x61c0c08137009a)) (q (w 0x1440b08033006a 0x4c01c81148077 0x4cc07580c3009a 0x1c0b0803b0b26) (w 0x263c0c081870066 0x2ea01dc051006a 0xe405a8013057e 0x4cc07580c30bbe))))) (q (q (q (q (w 0x15c0318593160a 0x263c0b280510076 0xd40b081870302 0x2072009c033000e) (w 0x15bc1ab403985da 0xee26f829902c2 0xec392811b03e5 0x1c01a84df0532)) (q (w 0x3442b4403b8026 0x58401d81ad002e 0x12c0098007006a 0x1a2003c013006a) (w 0x5842b480990cc6 0x1c00880130066 0x4e0348568800f 0x1362019c5530b01))) (q (q (w 0xce003803300ba 0x241454681971705 0x355430080031ab6 0x227c31e84d9067a) (w 0xed201ac82b00ba 0x182444f403b80f2 0x2704482404b80ba 0x2a8422d84630816)) (q (w 0x20ac4a380db0862 0x22e44a58e430bae 0x18f426c81450bca 0x227c019804b1246) (w 0xce01a87e700ba 0xe6a01ac217003d 0x269c150404b86be 0x146323801e809b)))) (q (q (q (w 0x19202fce2d0031 0x1946d5406183ba 0x165c25a406383ba 0x20634c85dc80d3) (w 0x7a042c033125d 0xcec0324087932a 0x2472044c1dd17de 0x2ccc49a408b92da)) (q (w 0xf043a3408f8116 0x248c72186d88127 0x260048c488133 0x2a644f86e709e5) (w 0x2ae4598dfd1171 0xd52059c0d31b3d 0x1b741f5862b062a 0xd8c05989670d56))) (q (q (w 0x2de00f80b38262 0xc205dc0df13ed 0x2f45a240c38c7e 0xf9c05d40c98392) (w 0x32e003833e8177 0x3460448d1b13ed 0x7a06fc5270e2d 0x3ce03d80eb8112)) (q (w 0x426231822b0be1 0x424062846f0d8d 0x1bb4150835f06ba 0x1abc4af851f142e) (w 0xbe44b38b870ee6 0x222085c4630262 0x3043b2410d81a6 0x11ac2cc84b48183)))))) (q (q (q (q (q (w 0x12fc20a84748227 0x22422f804f00ae 0x774133822913ee 0x1174296855a8113) (w 0x12c3b68108822b 0x50400f404b8dda 0x45e27686a68213 0x14e4fb80530451)) (q (w 0x34c55d41198a32 0x48c2978d9f046e 0xecc6f9412f86c6 0x17d40af413583ba) (w 0x69416e88608293 0xe145e782ce8297 0x247c341414d82c2 0x7ba0a7c1310252))) (q (q (w 0x5741e441518a3e 0x1b6c4d987910c56 0x54e1b186ed0dde 0x170c0aacb4d0731) (w 0x227c68e889282b3 0x2d4c286415d912e 0x58e29086ab13ce 0x2ad41d782a31b6d)) (q (w 0x167432983ad068a 0x369c11d841282d3 0x3784209416b868a 0x32410d8963008a) (w 0xc5417784db00d6 0x13cc6db8afd01a6 0x116c13e813d04aa 0x18f431d803102d6)))) (q (q (q (w 0x1160b481f50ca6 0x3260fa832d0169 0x7dc64a82f10741 0xb4c72785d9087e) (w 0x303c2ce8b750192 0x36dc14382a28193 0x16741ca8675156a 0x5a4064866482d3)) (q (w 0x2e7a064c0450ae6 0x369c2098293177a 0x5a62ce8345156a 0x7d40b4832d04f9) (w 0x15cc064866502d3 0x16a42284045808a 0x307c03781c28193 0xe7400f86f5134a))) (q (q (w 0xc54250826b050e 0x18441ca416b9b6e 0x17942ce8afd02d6 0x5ae02280c908b6) (w 0x7c18985d7162d 0x2ad46d382930826 0x5be0b58045068a 0x5ac0b7869904f9)) (q (w 0x9ba022c1f5008a 0x156c31e8743142e 0x18f46d58cea82d7 0xf1431986910b12) (w 0x3a24030416f8c92 0x2d6c52e86e500c3 0x18ec018816f062a 0x30c20b7ce5f0b2e))))) (q (q (q (q (w 0x5bc2b986e5133a 0x5be02285fd0ca6 0x77413381c5082d 0x2974036825a82e7) (w 0x157a0bac045003e 0x5d40b9816b0686 0x1af40b780450bfa 0x346068899c82d7)) (q (w 0x3440b9c5731339 0x18f4675817501a3 0x5bc31d803102d6 0x7740308daa82d7) (w 0x16246d540619d12 0x32b431986430d22 0x2fa416581a3049a 0x9e46af89050426))) (q (q (w 0x116c2318277115a 0x1784329801f0b46 0x2f142d280611756 0x5ac31e8ce31d12) (w 0x7c6d68c63008a 0x11431e8ce300c2 0x3a24031837882df 0x5be153816f1ae2)) (q (w 0x28416382250ab1 0x257c4d2896701aa 0x1bb437a807300ee 0x240445688490fb6) (w 0x36b4231846b0eca 0x2f1455c8061003e 0x5ce329817280c3 0xc54022806106f2)))) (q (q (q (w 0x318c05a84290c9a 0x5bc32286330d3e 0x5be31e8ce280c3 0xa9c02280611ae2) (w 0x1e4c344815080c3 0x140427f831f063a 0x12d41f48277045a 0x241c42487db1abe)) (q (w 0x2c2403d88fd1202 0x25c20a8cbc51d12 0x257c4d28de50142 0x1bb437a807300ee) (w 0x241c42487db0eca 0x18cc05a842900f6 0x165c3268645062a 0x318c34f81510aee))) (q (q (w 0x18c00f8d91178a 0xd02031c2a71d12 0xad405241518c7a 0xb1c0cd80c50946) (w 0x147c11281ef0142 0x1d403c80ff01b2 0x12e2050c50109fe 0x1c7422283f30ca6)) (q (w 0x2e1c357851d0a3e 0x86413140a592ce 0x13d404a85891072 0x1e405280d301ce) (w 0x30ac6b1828500ea 0x20dc05087d11bc6 0x3662d284df0c7a 0x2a207fc63d1135)))))))) (q (q (q (q (q (q (q (w 0x1cfc06989b30ca6 0x3644b887730c7a 0x80c0a88d6901fe 0x18c10140a980c6) (w 0x13cc04a869281b3 0x39e26f80d301ce 0x1e407380a50ee5 0x137c08080fd00ea)) (q (w 0x18f441b88970c8a 0x75c1458266814b 0x3640a880ff014a 0x18403183b70152) (w 0x18c339804502d6 0x19ca052c04500c2 0x35c4052801f00f6 0xa9c022806100c6))) (q (q (w 0x18e05989c280c3 0x296231894f1176 0x157c1b181530541 0x2a648388ad1216) (w 0x24d2052cab9014a 0x22cc47f891d00c6 0x39e6ef85f081b3 0x39a07ec27f0739)) (q (w 0x285c4e180d10b2e 0x22ec290855b0e86 0x253a068c8b1117e 0x1dca031c92500c6) (w 0x2f143f640e7821a 0x250c43480e70142 0x270c09884df0166 0xec6da8d9e8143)))) (q (q (q (w 0x21445e287df05ea 0x25c408a89c3123e 0x1bb437a895f134a 0x28449483630542) (w 0x23f201dc0d100c6 0xec15340638152 0xee06c80a500c6 0x1cfc27989b316e1)) (q (w 0x10c4018855b01a6 0x35a40988e2d0a42 0x35c40b782030726 0xee02280610076) (w 0xa42030c5d31159 0x2412031c94f0166 0x2cc00f84230ace 0x18c23189011216))) (q (q (w 0x7a050cab900c2 0x382c2b88a0d1ba6 0x2b4c16d88b9018a 0x6ac37b875b0f22) (w 0x1c043a4873f0e82 0x6435c86c70ab6 0x22fc45688bb0a42 0x29617c88b51076)) (q (w 0x1fb44a185010449 0x3c42188773170e 0x1904079813101a6 0x2b7a054c4df05f2) (w 0x270a059c0b30b76 0x42c01884e501ce 0x242c4a188690152 0x29403181310166))))) (q (q (q (q (w 0xfec5a7841880c7 0x296383820b07e6 0x1e40cf812902bd 0x29435c84fb09ca) (w 0x25c42ad81150a56 0x257c4f28a17134a 0xa8437686f30dea 0x23f4494892506c6)) (q (w 0x18c4588851123e 0x179417c80d90142 0x2b0a031c0450076 0x259c22682fd12ca) (w 0x4c4231894f0bea 0xbf404e8ea28143 0x4c42fa89670ace 0x2842af890b06c6))) (q (q (w 0x2766718ab900c2 0x7b2050c31901f9 0xb1c3ab81bb06ce 0x29609582db072e) (w 0x1e405285670155 0x285c3c880750142 0x1d0c3a086f71366 0x14842ad87490e7e)) (q (w 0x22fc45688bb1116 0x8c203ac8b51076 0x22841b18521130a 0x28609888a51126) (w 0x29623b82fd0861 0xc9c2018b69089d 0x259c357871d0ace 0xf6407740a9814a)))) (q (q (q (w 0x252c27984f5092e 0x29405480d30ace 0x29448580a513a2 0x179404e80750142) (w 0x156c4cf832880eb 0xc5c03c814e8143 0xed40f740a5977e 0x1bcc50b80791b62)) (q (w 0x1bdc0524079814a 0x14ac0a480790e92 0x9fc13d80a10a5a 0x159c49185c50f1a) (w 0xd8c492891f10a2 0x319412f40799162 0x5544cd8625041a 0x7c17e830104d6))) (q (q (w 0x171421184f50f1a 0x1e406985671246 0xd8c4928897123e 0x23f44948c2f1162) (w 0xec2f2809d00ea 0x2262022c063008a 0x247404589350bf6 0x179403180451166)) (q (w 0x351c15d403b8076 0x1aec2794045885e 0x2674704406395fa 0x14ec32f859d0ae6) (w 0x1e632f803a80eb 0x13c0d9851b0a31 0x14c1148597022e 0x7744ce814113ee)))))) (q (q (q (q (q (w 0x195445f8e0b003e 0x22b403c88b90ae6 0xa9c01d80751176 0x270a027c03b0a76) (w 0x18a03ac573133a 0x36dc11d80638612 0x197c045c573181e 0x27601d82a70caa)) (q (w 0x132050c6550075 0x146c0a38c85017a 0x4e40a38118809b 0x27a43a3812f1012) (w 0x168c1e088611276 0x14c6f840a583ba 0x45c052804d13ee 0x15cc0ee841f0282))) (q (q (w 0x28403c89c30b46 0x13601d804f013a 0x4400a814100a1 0x1d4026800b0772) (w 0x13c05080790ae6 0x60a026c2a7013a 0x2d3c2c6852b0c52 0x285c2cb8ea30cda)) (q (w 0x1bbc379899d0f22 0x108c2e282a1003e 0x241432a890b06c6 0x241c480865f0ae6) (w 0xec04e804d1092 0x13601d853b009e 0x15ca027c32f03a5 0x31423040518cbe)))) (q (q (q (w 0x189c3148b4f0bda 0x33e44ce866d0b2e 0x215432f892f0ae6 0x1bbc3c888ff1256) (w 0xd8c15086f3142e 0x22cc01d8655126a 0xde4026809d1262 0x13601d853b009a)) (q (w 0x1d6329857302d1 0xcdc64585db16c1 0xf446db82870202 0x56464540798b3a) (w 0xa1c1b183150c4a 0x2764528db715fa 0x15cc70840a58c7a 0x80c32a80a50cbe))) (q (q (w 0x1092052c04d0076 0x14641a880f701f2 0x51c05a84a709e6 0x2efc592866c8153) (w 0x1ddc3b786f70f22 0xd8c34685970d2e 0xe0405483d30b8a 0x77c32f889f0926)) (q (w 0x1ec00f805116ea 0x2284671806f0f52 0xec449888b114a 0x13463180a1014a) (w 0xea028c2a70c7a 0x286028803b8a76 0x2a2c00984d10aa1 0x34c07284f30aca))))) (q (q (q (q (w 0x4a052c4df0532 0xa6405282b7032a 0x25ec132401389be 0x2292052c19d0aca) (w 0x2a6675841b06de 0x2cdc29486070da1 0x22941b78cea8157 0x224427984970156)) (q (w 0xc40f287f5112e 0x2ce02e888b0c76 0x1b744f387910151 0x2cc06982b70d56) (w 0x224444b888b0fea 0x2a602e863d03ca 0x162a009c5e50025 0x1e7c3db87bf0136))) (q (q (w 0x17942b3855300de 0xa42b2819d09f2 0x26e054863f0062 0x242c48285ad0ff9) (w 0x17942b3809b11fa 0x279c36e802909f2 0xc400986ab0f22 0x1fda04dc0a90c7e)) (q (w 0x22b445c88bf10ce 0x1aac4f3809b1162 0xa400985e509f2 0x2a42b3863f0062) (w 0x33ac5c588a08027 0xda4294820d130a 0x7c2f288a50586 0x24444f87f500f6)))) (q (q (q (w 0x225c44983411116 0x17405485670026 0x26e31e853b0027 0x26c44880a519d5) (w 0x2e1a009c05d0026 0x1eda04dc1c91432 0x17f40378e6f0862 0x35ac55c40a5842a)) (q (w 0x7c44748a190136 0x85401980a5051e 0x175c009840f1386 0x2ae2019c5671aaa) (w 0x38d204dc55d094a 0x1cfc2ac82df0ace 0x11ac355895f0f22 0x259c218852108d2))) (q (q (w 0x240447f890b120e 0x175c009803311fa 0x19242c480648067 0x1ec00f86130c8a) (w 0x34c20784f309ea 0x6347548022814b 0xcf43fe8bbb1abe 0x1f6c02186011112)) (q (w 0x240447f88491216 0x34c06d8301014a 0x8e2f280130066 0x12840308a971175) (w 0x103c6aa8c3f052a 0x22b403787ab010a 0x179445f88b10a42 0x8c2b380131166))))))) (q (q (q (q (q (q (w 0x32467140238186 0x179444c806b08b6 0xec43e8403380ba 0x1bc00f819b0f52) (w 0x1794452807b02c6 0x224c44b84df0d8e 0x10e02e88370682 0xc4030ce2d05b1)) (q (w 0x222c44b88990086 0x8c01980d300ba 0xce31e80238026 0x95429082471141) (w 0x12e2021c497114a 0x194c44b815d0f02 0x125c1ec80431646 0x224c44b84f309ea))) (q (q (w 0x15543d4404380ba 0x116c67184650b3a 0x25a035c05d1126 0x1fd421989c300ba) (w 0x34c0358b870a46 0x355431d80310086 0x226444b88930682 0x4c02e80230066)) (q (w 0x13d4253803c8047 0x14ec011403389e6 0xa3c5af403d8c7a 0x174306858904ce) (w 0xcc27a83d30cde 0x10e02e88931122 0xf401180d3054e 0x48c2978b86812f)))) (q (q (q (w 0xd4421e8156814b 0x3441c80a7005e 0x1fd41c08433028e 0x38344528b75014a) (w 0x224432f86550ae6 0x1746aa806b1116 0x226401180430cde 0x25c01e805d0026)) (q (w 0x36011853b054e 0x34009c003054d 0xbe31786488047 0x47a01ec0230a75) (w 0x2262021c33d1b6e 0xf444b804300c2 0x2244011803101c2 0x34c603805d1116))) (q (q (w 0x1844454043801a 0x18602e88970062 0x1fd444f85ad05b1 0x18444c813b0ace) (w 0x1aac36e89e70f22 0x3401e889712ce 0x17444588910046 0x30c00680030086)) (q (w 0xc2006c00d0006 0x1c01640238006 0x14dc28c400d801a 0x4c409188e10ff6) (w 0xb61dd83bd023a 0x1e8441687831061 0x18fc011403d9046 0x9e13580268087))))) (q (q (q (q (w 0x3402e80431029 0xcd427083a880c3 0xa742ce82510826 0x1e8401383aa80d7) (w 0x20c467f837106b6 0x20b44118ca3099a 0x1824042800d103e 0x20942f4857f00c2)) (q (w 0x2052013c06b001a 0x9e013805d001a 0x141422d89eb1659 0x29dc01e4061905a) (w 0x20c4416853b1946 0x1843f7819112ee 0x205c41889b71392 0x9c2f4800d00ba))) (q (q (w 0x20942bf80850c7a 0xf65918027801a 0x138c25082970825 0x167431f863d0062) (w 0x15fc013803d1d4e 0x10e462c8272804f 0x7a01ec1b90aca 0x76c00f40618446)) (q (w 0x216131801e80d7 0x7a04bc269003d 0xa2c00f40a58442 0x2ce12e801e8153) (w 0x7a061c219003d 0x31fc00f40c594fa 0x36662a801e81a3 0x384206dc9cd003d)))) (q (q (q (w 0x329400f40e184ae 0x39e0ef801e81cb 0x7a077c5b1003d 0x95c04640f1827e) (w 0x3ce103801e811b 0x7a07ec651003d 0xa1c00f40ff9a26 0x436370801e8217)) (q (w 0x7a08acc6f003d 0x125400f411788a6 0x196032801e8233 0x7a08fc1b7003d) (w 0x95c5e54005800a 0x4be0b9801e8253 0x7a022c045003d 0x14c00f404f809e))) (q (q (w 0x4d609a801e80a7 0x7a05dc0bb003d 0x1e400f4139883e 0x27604e801e80f3) (w 0x7a044c089003d 0x440d7401f953a 0x1c24d413b8016 0x9e0658026827f)) (q (w 0x159a004c57d0011 0x4c2f241418026 0x5265758c9a828f 0x3402e80271029) (w 0x7c06d84e6804f 0x1fbc1fa87a100e2 0x18244118c9910be 0x217a00fc831136e)))))) (q (q (q (q (q (w 0x18f429d88231932 0x26dc00f81950fde 0x3440b881f1062 0x9c2f4857f0086) (w 0x9d42718412803f 0x2c8c753863d0b3a 0x12ac013857f003e 0x9e5a880aa803f)) (q (w 0x10e3298897114a 0x174006801f1029 0x7e1068478801b 0x161c2b2811102f9) (w 0x3461a40ab82c2 0x5840fc814c81b7 0x22cc02888168223 0xdc0a6c00d114e))) (q (q (w 0x4ec2e0414f801a 0x25aa09dc3bf0776 0x4441b941518a42 0x14ca0a9c00d1186) (w 0x32a400b41558222 0x2c00880150776 0x284459415582aa 0x52a0acc00d114e)) (q (w 0xdb4267414b834e 0xc0ac415d8b8a 0x205c17c863f039e 0x7244ba898482b3) (w 0x22e40068695017a 0x205c45888bf0afe 0x14ec45680290aca 0x18fc0e781590006)))) (q (q (q (w 0x22ec31e82f90bd2 0x14840a441598196 0x16fc29d88c9017e 0x271c40c8003118a) (w 0x15fc467863d05f2 0x3446585e911aa 0x2fc00389c6817f 0x28205fc00d05f2)) (q (w 0x3441881498006 0x2fc006814882c7 0x5a617c863f039e 0xbe431f8003039d) (w 0x33fc29d822682d7 0x5a46a8816b103e 0x17a431e816306c6 0x18fc0e78159017e))) (q (q (w 0x524416416385f2 0x3431f81cf02c6 0xea0a4c0bf05f2 0x2bcc0e788250006) (w 0x18f417c800d0292 0x1df201dc0cb017e 0xc4b988c50236 0x17a44e388190a76)) (q (w 0x15fc17c800d1186 0x2fe01d81590c7a 0xbf41a489990c61 0x2c5441641498602) (w 0x57c0b1c82b0f42 0x320473885f50292 0x34245818f017a 0x15942bf85e9017e))))) (q (q (q (q (w 0xc014856308b6 0x18fc0e781590a76 0x52631e803b05f2 0x257c1ed862d095d) (w 0x6c18d86310dda 0xc73883630292 0xbe431f81cf0a76 0x5642f4863d0076)) (q (w 0x15fc7388163017e 0x158c22d85e9017e 0x56429d80030052 0xec17c863f039e) (w 0x29c63c401b8c7a 0x18bc25484dd09e6 0x158c0a4801b086a 0x318c29d80030052))) (q (q (w 0x18f417c863f039e 0x2d200dc0cb0076 0x207401e403b87c2 0x6e2eb801a807b) (w 0x36aa05fc43b08a9 0xc9409a40cb80ca 0x398436a8b2f06ca 0x4d62408a05009e)) (q (w 0xc018805f0501 0x22640068147114a 0x6c40a801b0026 0x22fc00c88b08293) (w 0x187c0724019801a 0xcc425682bd037e 0x398474180c3097e 0x14ec05d80eb81d6)))) (q (q (q (w 0x4c0a484810ace 0x4fe31d813e8177 0x61c022832301dd 0x120450281e1131e) (w 0x263c0448180808b 0x20c022800702c2 0x2ec022c00d0036 0x229409380468113)) (q (w 0x159c32f8653112e 0x3444680030062 0x22404887f51116 0x7c2d740478036) (w 0x17140938529018e 0x179429d88a5112e 0xd84023889f0026 0x222c45080910fea))) (q (q (w 0x22400d800d111a 0x1409a8566803f 0x12040754005803e 0x36430f84ac808f) (w 0x32a408b82ab0342 0x3a0c36a80530186 0x7c2408005012e 0x552002c089001a)) (q (w 0x160028089001a 0x7e45281510501 0x222c4468005028e 0x14e006801b0026) (w 0x14c44c847b0191 0x14e009801b000a 0x104c2b9854d1bc1 0x1408c804f181e))))))))) (q (q (q (q (q (q (q (w 0x192044c0530902 0x120404480f30232 0x112002c00500a6 0x16006800502aa) (w 0x227c21181471149 0x226c445888d0282 0x6c450800d0106 0x5046b74045800a)) (q (w 0x1fd41b0812317d2 0x9dc02288990122 0x20c445888d1142 0x34002801b102a) (w 0x229405c8896808b 0xc0c4865f0062 0x222c006888d0896 0x62407040538036))) (q (q (w 0x179400f40898ae6 0x1422580530112 0x20c445800d111a 0x22440ec401f8036) (w 0x14e00d801f1132 0x1cc06a831d02d9 0xac136827100ee 0x14c6b78be9059a)) (q (w 0x1b43d481990fa2 0x2443fa83610246 0x2054022801f1132 0x222c41b889b0106) (w 0x1400d800d111a 0x1eb42cf87f8803f 0x26cc1d3402b80da 0x1bb431a846b08d2)))) (q (q (q (w 0xd8c56f80410262 0x1d34721892316ae 0x3922020c92f1296 0x14e00680458006) (w 0xc402f85e511a9 0x14c29d88c90006 0x572029c00d1196 0x64011405f85ae)) (q (w 0x66009853b028e 0x108a011c64710ad 0x2260988a3d123e 0x116422d80dd0049) (w 0x329c1548e910fda 0x135409681570316 0x15c0188497096e 0x115c02d803a804b))) (q (q (w 0x1fa01dc01106d6 0x116c2da80f90bfe 0x116422b840b194e 0x16c2c2864480b7) (w 0x18bc01886230ada 0x1bb4060405b8076 0xd3436f86db0d9a 0x146c012805b055a)) (q (w 0xd741af86d90f8a 0xc4036835b017a 0x2fa443489431252 0x23c0448b330006) (w 0x3402080230426 0x9dc0f0844b0036 0x640a3853b000a 0x7c0a080530026))))) (q (q (q (q (w 0x9604c892e8047 0x1474237811303dd 0x1b640c981bb0a3e 0x1cc181835d06be) (w 0x21a44a1892900ee 0x23c0448b3317d2 0x2c401880250426 0x51c29d8023012a)) (q (w 0x50400f82770032 0x8e0098053000a 0x249400180b90061 0x612012c8bb0842) (w 0x943a38093020a 0x8c49885e5129e 0x7c0f080530026 0x17940018d4c8047))) (q (q (w 0x209441584231062 0x205c4138819105a 0x140a0800d0046 0x360c2cf88068047) (w 0x960118141000a 0x2354464823d0055 0xc42f28005001a 0x8c009853b0006)) (q (w 0x2f42cf87c48057 0x28f454d8be900da 0x92020c005001a 0x5040068923047a) (w 0x4c29d80030062 0xfe42658374804b 0x16cc336842d05a2 0x1cc431c841d02ce)))) (q (q (q (w 0x9410985c517ea 0x1d6c3c88a170296 0x1bbc379896f0db6 0x1041b18b570dda) (w 0x14ec0a085e50036 0x9dc00c80230026 0x2022012c0050056 0x2ccc11e8a5f0b3e)) (q (w 0x399c0828925129e 0x14ec00c802b004a 0x4c2f280030062 0x8c0028141001a) (w 0x7446368d968033 0x1b240f583f9003a 0x26dc1b181670f1a 0x84c00985e51062))) (q (q (w 0x2064416882b04ee 0x6c0068019102e 0x4fc002c0050282 0x61c08185928033) (w 0x3400f81e1000a 0x74017803a803b 0x140c38331131e 0x6600c800d003e)) (q (w 0x4440b88dc5078d 0x3429a801902a6 0x140b0801f03c2 0x6408882b8803b) (w 0x1400e8819103a 0x11fc05f4005801a 0x179434c810e8033 0x1460e80130ace)))))) (q (q (q (q (q (w 0x167423880be803b 0x4c2b385e5003a 0x14444c4005800a 0x6c006888d102a) (w 0x760838013800a 0x1346a681390269 0x740098005001a 0x20540508898803b)) (q (w 0x1400d800d111a 0x7600e8566803f 0x28fa011c00501b6 0x9dc329883115be) (w 0x207c416882508c6 0x53c0098023009a 0x76002801d001a 0x7c011804d19a9))) (q (q (w 0x76002800d003a 0x127a011c5a30251 0x960028013001a 0x190c57185c31959) (w 0x31146d58411099a 0x165c0bc865507b2 0x4bc0848b7502b6 0x20b440f881d0902)) (q (w 0x134412804f1056 0x4c0068005004a 0x1346a6801d0ae6 0x4c0068005004a) (w 0xd8c585878c8057 0x5340158831136e 0x20b4412881f08c6 0x1400e8025009a)))) (q (q (q (w 0x36ba015c013001a 0x436183e9063e 0x6c27f850105ea 0x171c2c8806904ee) (w 0x208c62f807d07b2 0x1f2466781cd0caa 0x2f144b789e50eb6 0x108c4188d4d0096)) (q (w 0x118c015821304ee 0x207c41688251056 0x94026880f104e 0x342b98013029a) (w 0x78a000c005003a 0x7c002800d009a 0x9600085e48027 0xd8c1e5853b1045))) (q (q (w 0x205c00080251062 0x74415800d1032 0x20b44128005103e 0x13461a40258026) (w 0x7e00f8005001a 0x1794418402b804a 0x20b4412882b0846 0xac40b88271032)) (q (w 0x3400e8001004a 0x340f1888c8003 0xb94456401d8036 0xb2c5f44025800a) (w 0x344568e13004a 0xc940324025800a 0x1b6c6de830c8057 0x1b243768315039a))))) (q (q (q (q (w 0x84c13b8d93083a 0xee0028c1a805f 0x1063d98b151209 0x12e00d8005162d) (w 0x3082026c0051c15 0x1406d40518236 0x16e1b08a5480a7 0x9dc01781a50d91)) (q (w 0x197c021402f8426 0x99424185628087 0x222a019cba30066 0x6c04887f50086) (w 0x158c24183508087 0xf7c019826501ee 0x38a431981e680cb 0x3ec2b18565086a))) (q (q (w 0x225c01388a50656 0x3940738b7500ca 0x18ec01880430ae6 0x1fd44458005001a) (w 0x10e00d80010122 0x1c0445281ab01c5 0x1fd426f86b90bca 0x8f416c40658122)) (q (w 0x14ec44b80650062 0x1ea40218567113e 0x224c40a87f500de 0x1400d800d0122) (w 0x56c06540438002 0x1a6021848100cb 0x10d4254862f09b9 0xd3c2db8563019a)))) (q (q (q (w 0x46c0028029098e 0x1a429d8567008e 0x1eda03ec0010086 0x1be0f1806f016e) (w 0x1d6c03783ed1045 0xd8c02082a10dda 0x1c0473881ab0076 0x137c01486b90b06)) (q (w 0x159c0f180050036 0x10c03485e50a76 0x1a42b3804700fa 0x37c28840298086) (w 0x1dc47e87fd0792 0x20c201dc00500f6 0x208c3f780270ca6 0xd2415a860f0076))) (q (q (w 0x69c10886db1366 0x9dc6c98be90dda 0x2f2013cc810b56 0x197c02680270ca6) (w 0x9e029811b001a 0x1bb44af8acf0c31 0x195405e8d930f1a 0x994069856308b6)) (q (w 0x46c002800d0066 0xce01482770002 0x9dc5f482131cb1 0x134640805b0077) (w 0x15cc0118033004a 0x46c0298277004e 0x431d80310052 0x1d9453d85f08047))))))) (q (q (q (q (q (q (w 0x3082013c6ed0eda 0x8e01480050046 0xce00685e50179 0xea020c0230a75) (w 0x940198e0b1902 0x14c13b80050236 0x8c00085670082 0x140148c210052)) (q (w 0x1204032853a8003 0x8e00d80011142 0x2dc4a780650bc9 0x22842408023124a) (w 0x22ec00688d10036 0x46f58001105a 0xd8c47c4001800a 0x23b431d802f0bca))) (q (q (w 0x424631803109d2 0x224446188ab11e2 0x3400083bf0772 0x8e09f80018036) (w 0x96076806b0621 0x2b6424584d706ad 0x2d2014c3f50146 0xcc465a8d3f1516)) (q (w 0x344c782cf0ad2 0x40418161000a 0x314687402f8036 0x2a407481b10012) (w 0x12b40128c49023e 0x142408b190dc6 0x61c198802f000e 0x6c0008083001a)))) (q (q (q (w 0x9601185668013 0x1c186861f1891 0x8c1fb8331000a 0x3400d8083030e) (w 0x14ec30a40078002 0x333c365875d1566 0x16041098007039a 0x142b08037004a)) (q (w 0x8c2f280670012 0xa4000800d01ea 0x20c0b0800d005e 0x4ea003c01b0002) (w 0x17e457b88ed0b86 0x23e4470845b0a36 0x15a42b286250b2e 0x2b6426080ab0a9e))) (q (q (w 0xe41838017005a 0x5840068165103a 0x22ac00d80010106 0x1400888d911e2) (w 0x6003800b002a 0x1e2003c0fd0af9 0x167400d800d025e 0x1c2b940098002)) (q (w 0xf0c08c8481009e 0x403a8c20800f 0x4600f80128017 0x400d809d1115) (w 0x16740038009003a 0x2602580078002 0x258c17085db0825 0x158a009c59d177a))))) (q (q (q (q (w 0x1c09e801599a2 0x400880090026 0x1a641e680c88013 0x2600080110012) (w 0x89a005c0050015 0x20c4412896b0cbe 0x3534045813d002a 0x205400080070016)) (q (w 0x3440c88170036 0x1a0404240078012 0x335424080d10bca 0x544411400b8626) (w 0x2ad424688250a76 0x20c403887a1190e 0x1c189800b0bca 0x205440b8819103e))) (q (q (w 0x1400d800d0012 0x1e09f80058002 0x263c06b80ab0079 0x260b08001001a) (w 0xc4c04082590825 0x1c0be81b9030e 0x140b080830012 0x7d4000801b001a)) (q (w 0x1632b80018002 0x2003c6610001 0xdec0004009857e 0x3603080008017) (w 0x2008c1370001 0xd6400040138266 0x5e3318000802b 0x200dc1450001)))) (q (q (q (w 0xd4000401d86a6 0x8e0528000803f 0x2012c21d0001 0x8fc0004029942a) (w 0xbe0248000805b 0x2018c1210001 0x3fc000403380b2 0xde55f8000806b)) (q (w 0x702000c0cf0001 0x185a009c0110026 0x1624326403989ea 0x185a01cc0390077) (w 0x7f431b80170d22 0x7c006857301ca 0xe405382f70076 0x3940fe801d0012))) (q (q (w 0x26006801f0ae6 0x73c14f85890201 0x8c00481e90c76 0x3940fe801d05aa) (w 0x1b5400f800d0ae6 0xc30b4009806a 0x22642908a0c803b 0x228445288971126)) (q (w 0xaaa011c26b0c7a 0xe608d85e709f2 0x49401dc6030bf1 0x1fd444980e30a52) (w 0xf644f88a5112e 0x2b401c863d191e 0x165c00e80170046 0x24059858f1702)))))) (q (q (q (q (q (w 0x15cc0728035000a 0x185a004c01f001a 0x36006857301ce 0x26006813f0011) (w 0x358c449802d16bd 0x15cc078863d191e 0x3600e8009000e 0x5417482e30c91)) (q (w 0x2e004800d0016 0x18f4647803d1141 0x5c00e80070016 0xec071400b800a) (w 0x225c3fa88930a52 0x323c450889f114a 0x3400980070c7a 0x2c08e801d002e))) (q (q (w 0x6c0048115000a 0xbc04384128013 0x1400d8573021a 0x42c515400b800e) (w 0x1674003800b038e 0xca004c0050012 0x2600484810056 0x2431e801d162d)) (q (w 0x3603d80088017 0x1432009c0510011 0x2d9c0c986050256 0x23f404d855f05ea) (w 0x11a426087db002e 0x1e642c683a30b2e 0x1cc39d87490eee 0x240447f8e9d00ee)))) (q (q (q (w 0x1744628245120a 0x2d9a00ec8491216 0x1e4400b855f0e66 0x1d9418a805f0ede) (w 0x212400e86f70542 0x17412288c51216 0x1ec48288ff0012 0x1400380090016)) (q (w 0x158a00ec0091bd6 0x37b422d85970642 0x46c117401f8c72 0x1bdc03682a10f66) (w 0x241474e801f0eee 0x14006890b118a 0x74003800900ba 0x360048deb0016))) (q (q (w 0x17145748017044d 0x207c41280051062 0x17440c80071056 0x24006882d0016) (w 0x1bdc0098498803b 0x20c42e2801f0eee 0x2064003882b000a 0x24006882d00ba)) (q (w 0x1932006c01d0016 0x303c0a1849100c6 0x1c2b980050b3a 0x112006c00d0016) (w 0x182c423401380ba 0x102c0188ab10d46 0x18e422d8455011a 0x1bcc4d9875b142e))))) (q (q (q (q (w 0x1d94427803f0dda 0x2c2418a83250662 0x1448d8573144e 0x268400b890d122a) (w 0x1a8a00ec1e10c76 0xd6c2398bf50a52 0x1db41d1401f8c76 0x23416e845b12de)) (q (w 0x840578015041a 0xcc1878029039a 0x78401b89a1003a 0x171403687b5144e) (w 0x245400b890d003e 0x18ec48b80051236 0x15cc0098b090006 0xc1400a401d8012))) (q (q (w 0x116c2cb82a90b1e 0x9450b86391bda 0xc943b2800f0de6 0x3e2e28b09062a) (w 0x562e28a791bd9 0x102c5b386031561 0x15c48780550a42 0x27c351811b0022)) (q (w 0x1dbc37b875b0f22 0x2400a87770eda 0x5c48680051236 0x25bc01340118c76) (w 0x83466d82dd08b6 0x3c01981cd0022 0x5c486801f003a 0x245c48d891504ee)))) (q (q (w 0x2403680030f6a 0x1c2b980130c76 0x2c00680051612 0xc00c8da28017) (w 0x24002800b0b3a 0x1600680070c76 0x146a680030019 0xee4001c01b027e)) (q (w 0x1e1dd8002800b 0x2242004ce3d0005 0xc00481090956 0x1422c8001000a) (w 0xe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h79 h95 h108 h115 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3951,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1008 82),(R u98 Z1829 98),Z2912⟩,⟨⟨Z392,Z4027,Z392,Z392⟩,Z1202,Z2051,Z3321⟩,⟨⟨Z586,Z4106,Z586,Z586⟩,(R u59 Z1357 59),Z2241,Z3637⟩,⟨Z793,Z1539,(R u98 (R u82 Z2586 82) 98),Z3852⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3970 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,Z1893,(R u125 Z2957 125)⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,Z2077,Z3451⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,Z1421,Z2332,Z3697⟩,⟨(R Z825 u79 79),Z1644,(R u115 Z2680 115),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z194,Z3988,Z194,Z194⟩,(R u82 Z1103 82),(R u98 Z1943 98),(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨(R Z484 u2 2),Z4065,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1268,(R u34 Z2119 34),Z3505⟩,⟨⟨Z681,Z4148,Z681,Z681⟩,Z1441,Z2369,Z3759⟩,⟨(R u82 Z903 82),(R u34 Z1714 34),(R Z2749 u119 119),Z3914⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2017,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,(R u18 Z1308 18),(R u59 Z2173 59),Z3595⟩,⟨Z777,Z1503,Z2476,Z3808⟩,⟨(R u115 Z963 115),(R u115 Z1778 115),Z2800,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R Z1850 u108 108),Z2922⟩,⟨⟨(R Z400 u71 71),Z4033,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1213,Z2055,Z3328⟩,⟨⟨Z593,Z4111,Z593,Z593⟩,Z1375,Z2294,Z3644⟩,⟨Z797,Z1545,(R u115 Z2630 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z1905,Z2972⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1233,Z2093,Z3460⟩,⟨⟨Z630,Z4132,Z630,Z630⟩,Z1426,Z2339,Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1655 u95 95) u128 128),(R u124 Z2691 124),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3993,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1113 82),Z1955,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,Z1282,(R u34 Z2132 34),Z3536⟩,⟨⟨Z714,Z4159,Z714,Z714⟩,(R (R Z1470 u31 31) u61 61),Z2375,Z3764⟩,⟨(R u82 Z912 82),(R u98 Z1730 98),Z2761,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4015,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2025,Z3197⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R u82 Z1323 82),(R u59 Z2186 59),Z3604⟩,⟨Z781,Z1510,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3817⟩,⟨(R u18 Z973 18),Z1790,Z2859,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3962 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1037,Z1866,(R u125 Z2943 125)⟩,⟨⟨(R Z404 u71 71),Z4037,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1217,Z2059,Z3341⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3663⟩,⟨Z817,Z1551,(R (R u115 Z2644 115) u123 123),Z3874⟩⟩,⟨⟨⟨Z173,(R Z3980 u79 79),Z173,Z173⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R u124 Z2995 124)⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,Z2103,Z3465⟩,⟨⟨Z634,Z4137,Z634,Z634⟩,(R u124 Z1430 124),Z2356,Z3726⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R Z510 u66 66),Z4075,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3543⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,(R u125 Z1480 125),Z2380,Z3774⟩,⟨(R Z941 u51 51),(R u98 Z1737 98),Z2778,Z3923⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4019,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1187,Z2040,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,(R u82 Z1331 82),(R (R Z2218 u108 108) u111 111),Z3616⟩,⟨Z785,Z1525,(R u115 Z2525 115),Z3829⟩,⟨(R u18 Z983 18),Z1799,(R (R Z2884 u55 55) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3966 u79 79),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1052,Z1877,Z2947⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2065,Z3417⟩,⟨⟨(R Z616 u108 108),Z4121,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1399,(R Z2324 u111 111),Z3680⟩,⟨Z821,(R (R Z1629 u31 31) u64 64),Z2666,Z3879⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u18 Z1089 18),(R u98 Z1936 98),Z3016⟩,⟨⟨(R u65 Z452 65),Z4060,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,Z2114,Z3493⟩,⟨⟨Z653,Z4144,Z653,Z653⟩,Z1437,Z2362,Z3739⟩,⟨(R u18 Z891 18),(R u98 (R u65 Z1689 65) 98),Z2733,Z3909⟩⟩,⟨⟨⟨Z276,Z4003,Z276,Z276⟩,(R u7 Z1135 7),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z517,Z4080,Z517,Z517⟩,(R u18 Z1302 18),(R u98 Z2161 98),Z3574⟩,⟨Z723,(R Z1494 u95 95),(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨(R u115 Z952 115),Z1746,Z2793,Z3927⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4023,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1192,Z2044,(R Z3229 u128 128)⟩,⟨⟨(R Z560 u79 79),Z4102,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1341,Z2224,Z3620⟩,⟨Z789,Z1530,(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨(R u82 Z998 82),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1837 98),(R u59 Z2914 59)⟩,⟨⟨Z395,Z4029,Z395,Z395⟩,Z1210,Z2052,Z3323⟩,⟨⟨Z588,Z4107,Z588,Z588⟩,(R Z1362 u31 31),(R Z2247 u60 60),Z3639⟩,⟨Z794,Z1540,(R u98 (R u82 Z2587 82) 98),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z1894,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4047,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1229,Z2083,Z3452⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,Z1423,Z2333,Z3703⟩,⟨(R Z826 u79 79),Z1649,(R u124 (R u115 Z2681 115) 124),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3989,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1107 82),(R u98 Z1944 98),(R u124 Z3112 124)⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,Z1273,(R u34 Z2122 34),Z3506⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1447,Z2370,Z3761⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z2753,Z3915⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,(R (R Z1178 u71 71) u119 119),Z2019,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,(R u82 Z1316 82),(R u59 Z2178 59),Z3596⟩,⟨Z778,Z1504,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3809⟩,⟨Z964,(R u115 Z1780 115),Z2801,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,Z1852,(R u59 Z2926 59)⟩,⟨⟨(R Z401 u71 71),Z4034,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1214,Z2056,Z3335⟩,⟨⟨Z594,Z4113,Z594,Z594⟩,Z1381,(R (R Z2297 u47 47) u61 61),Z3649⟩,⟨Z814,Z1546,(R u115 Z2636 115),Z3866⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3976 u79 79),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1075,(R u34 Z1906 34),(R Z2989 u60 60)⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,Z2094,Z3462⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,(R u124 Z1427 124),Z2341,Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),Z2700,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),Z1958,(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,Z1285,(R u34 Z2134 34),Z3538⟩,⟨⟨Z715,Z4161,Z715,Z715⟩,(R (R Z1471 u31 31) u61 61),Z2376,Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1731 98),Z2762,Z3920⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4016,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,Z2028,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z542,Z4093,Z542,Z542⟩,(R u82 Z1325 82),(R Z2192 u47 47),Z3613⟩,⟨Z782,Z1513,(R (R Z2487 u108 108) u128 128),Z3823⟩,⟨(R u18 Z974 18),(R u115 Z1791 115),(R (R Z2880 u55 55) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3963 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z1867,(R u125 Z2944 125)⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,Z1218,Z2060,Z3359⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3665⟩,⟨Z818,Z1606,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z174,Z3981,Z174,Z174⟩,(R u18 Z1082 18),(R u34 Z1922 34),(R u124 Z3003 124)⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,Z2106,Z3467⟩,⟨⟨Z650,Z4138,Z650,Z650⟩,Z1432,Z2357,Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R (R Z2006 u71 71) u111 111),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,(R u18 Z1296 18),(R u98 Z2151 98),Z3553⟩,⟨Z720,(R u125 Z1482 125),Z2435,Z3793⟩,⟨Z948,(R u98 Z1739 98),Z2781,Z3924⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1189,Z2041,(R u125 Z3209 125)⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,(R u82 Z1332 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3617⟩,⟨Z786,Z1527,Z2539,Z3830⟩,⟨(R u18 Z985 18),(R u34 Z1801 34),Z2901,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3967 u79 79),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,Z1881,Z2948⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2068,Z3424⟩,⟨⟨(R Z617 u108 108),Z4123,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1400,Z2329,Z3682⟩,⟨Z822,(R (R Z1630 u31 31) u64 64),(R (R Z2671 u51 51) u60 60),Z3881⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u18 Z1094 18),(R u98 Z1937 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,Z1264,Z2115,Z3495⟩,⟨⟨(R Z667 u79 79),Z4145,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u124 Z1438 124),Z2364,Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1692 65) 98),(R u125 Z2734 125),Z3910⟩⟩,⟨⟨⟨Z277,Z4004,Z277,Z277⟩,(R (R Z1151 u31 31) u55 55),Z2011,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z518,Z4081,Z518,Z518⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3589⟩,⟨(R u7 Z726 7),Z1500,(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨Z960,(R Z1769 u51 51),Z2794,Z3928⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4024,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1197,Z2045,Z3317⟩,⟨⟨(R Z564 u79 79),Z4103,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u59 Z1345 59),Z2228,Z3632⟩,⟨Z790,Z1532,(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u82 Z999 82),(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),(R u98 Z1838 98),(R u59 Z2915 59)⟩,⟨⟨Z398,Z4030,Z398,Z398⟩,Z1211,Z2053,Z3325⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,Z1369,Z2276,Z3641⟩,⟨Z795,Z1541,(R u115 Z2623 115),Z3856⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3972 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z1901,Z2965⟩,⟨⟨Z429,Z4049,Z429,Z429⟩,Z1231,Z2088,Z3456⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,(R u124 Z1424 124),Z2335,Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),(R u124 (R u115 Z2682 115) 124),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3991,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z489,Z4067,Z489,Z489⟩,Z1274,(R u34 Z2125 34),Z3517⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,Z1455,Z2371,Z3762⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),Z2755,Z3917⟩⟩,⟨⟨⟨Z289,Z4011,Z289,Z289⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2020,(R u125 Z3175 125)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u82 Z1319 82),(R u59 Z2180 59),Z3602⟩,⟨Z779,Z1507,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3813⟩,⟨Z970,Z1781,Z2802,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z1854,(R u59 Z2927 59)⟩,⟨⟨(R Z402 u71 71),Z4035,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1215,Z2057,Z3337⟩,⟨⟨Z597,Z4114,Z597,Z597⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3651⟩,⟨Z815,Z1547,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3977 u79 79),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1076,(R u34 Z1910 34),(R u124 Z2992 124)⟩,⟨⟨(R u65 Z441 65),Z4053,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2096,Z3463⟩,⟨⟨Z632,Z4134,Z632,Z632⟩,Z1428,Z2343,Z3721⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),Z2710,Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),(R u7 Z1962 7),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4072,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1286,(R u34 Z2135 34),Z3540⟩,⟨⟨Z716,Z4162,Z716,Z716⟩,(R (R Z1473 u31 31) u61 61),Z2378,Z3767⟩,⟨Z917,(R u98 Z1735 98),Z2767,Z3921⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4017,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1184,Z2031,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,(R u82 Z1328 82),Z2211,Z3614⟩,⟨Z783,Z1515,Z2488,Z3826⟩,⟨(R u18 Z981 18),(R u115 Z1792 115),(R (R Z2881 u55 55) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3964 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1874,(R u125 Z2945 125)⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,Z1222,Z2063,Z3385⟩,⟨⟨(R Z613 u108 108),Z4119,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1394,Z2309,Z3668⟩,⟨Z819,Z1620,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3877⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,(R u18 Z1087 18),(R u34 Z1923 34),(R u124 Z3004 124)⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,Z2111,Z3488⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,(R u124 Z1433 124),Z2358,Z3735⟩,⟨(R u18 Z886 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3999,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1126,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3560⟩,⟨Z721,(R u125 Z1491 125),Z2453,Z3794⟩,⟨Z949,(R u98 Z1740 98),Z2782,Z3925⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1190,Z2042,(R u125 Z3210 125)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,(R u82 Z1334 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3618⟩,⟨Z787,Z1528,(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨(R u18 Z986 18),(R u34 Z1802 34),Z2904,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3968 u79 79),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1882,(R u125 Z2955 125)⟩,⟨⟨(R u1 Z420 1),Z4043,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,Z2070,Z3434⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1406,Z2330,Z3684⟩,⟨Z823,(R (R Z1631 u31 31) u64 64),(R u124 (R u115 Z2678 115) 124),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1095 18),(R u98 Z1938 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,Z1265,Z2116,Z3496⟩,⟨⟨(R Z668 u79 79),Z4146,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u124 Z1439 124),Z2367,Z3756⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1694 65) 98),(R u125 Z2743 125),Z3911⟩⟩,⟨⟨⟨Z281,Z4007,Z281,Z281⟩,Z1156,Z2013,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,(R u18 Z1305 18),(R Z2166 u108 108),Z3591⟩,⟨(R u7 Z735 7),Z1501,(R (R Z2460 u47 47) u64 64),Z3803⟩,⟨(R u115 Z961 115),(R Z1770 u51 51),Z2795,Z3929⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4025,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1198,Z2046,Z3318⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R u59 Z1351 59),Z2230,Z3633⟩,⟨Z791,Z1534,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u98 Z1841 98),(R u59 Z2916 59)⟩,⟨⟨Z399,Z4031,Z399,Z399⟩,Z1212,Z2054,Z3327⟩,⟨⟨Z591,Z4110,Z591,Z591⟩,Z1370,Z2283,Z3642⟩,⟨Z796,Z1542,(R u115 Z2624 115),Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z1903,Z2971⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1232,Z2091,Z3458⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,Z1425,Z2338,Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),(R u124 Z2690 124),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3992,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,Z1277,(R u34 Z2131 34),Z3527⟩,⟨⟨Z703,Z4158,Z703,Z703⟩,(R (R Z1469 u31 31) u61 61),Z2374,Z3763⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),Z2756,Z3918⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2021,Z3177⟩,⟨⟨Z536,Z4089,Z536,Z536⟩,(R u82 Z1322 82),(R u59 Z2184 59),Z3603⟩,⟨Z780,Z1509,(R (R Z2485 u111 111) u128 128),Z3816⟩,⟨(R u18 Z972 18),(R u115 Z1789 115),Z2804,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3961 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z1860,(R u59 Z2928 59)⟩,⟨⟨(R Z403 u71 71),Z4036,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1216,Z2058,Z3339⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z816,Z1548,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨Z172,(R Z3978 u79 79),Z172,Z172⟩,(R u18 Z1077 18),(R u34 Z1911 34),(R u124 Z2994 124)⟩,⟨⟨(R u65 Z443 65),Z4054,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2102,Z3464⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R u124 Z1429 124),Z2345,Z3724⟩,⟨(R u82 (R u65 Z862 65) 82),Z1659,(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4074,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,(R u34 Z2137 34),Z3542⟩,⟨⟨Z718,Z4164,Z718,Z718⟩,Z1478,Z2379,Z3773⟩,⟨Z922,(R u98 Z1736 98),Z2768,Z3922⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4018,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1186,Z2039,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,(R u82 Z1329 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3615⟩,⟨Z784,Z1516,(R Z2512 u51 51),Z3827⟩,⟨(R u18 Z982 18),Z1794,(R (R Z2883 u55 55) u64 64),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3965 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1051,Z1875,Z2946⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2064,Z3405⟩,⟨⟨(R Z614 u108 108),Z4120,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1395,(R u125 Z2319 125),Z3670⟩,⟨Z820,(R (R Z1628 u31 31) u64 64),Z2647,Z3878⟩⟩,⟨⟨⟨Z176,Z3983,Z176,Z176⟩,(R u18 Z1088 18),(R u98 Z1932 98),(R u124 Z3007 124)⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,Z2112,Z3489⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,(R u124 Z1436 124),Z2359,Z3738⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),(R u125 Z2731 125),Z3908⟩⟩,⟨⟨⟨Z275,Z4000,Z275,Z275⟩,Z1129,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3561⟩,⟨Z722,(R u125 Z1492 125),(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨(R u115 Z950 115),(R u98 (R Z1745 u66 66) 98),Z2783,Z3926⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4022,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1191,Z2043,Z3221⟩,⟨⟨(R Z559 u79 79),Z4101,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨Z788,Z1529,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨(R u82 Z997 82),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3969 u79 79),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1059,Z1892,(R u125 Z2956 125)⟩,⟨⟨(R u1 Z423 1),Z4045,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2076,Z3439⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1411,Z2331,Z3688⟩,⟨(R Z824 u79 79),Z1643,(R u115 Z2679 115),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3987,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1100,(R u98 Z1942 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z462,Z4064,Z462,Z462⟩,Z1267,Z2117,Z3498⟩,⟨⟨(R Z670 u79 79),Z4147,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u124 Z1440 124),Z2368,Z3758⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1695 65) 98),(R u125 Z2744 125),Z3913⟩⟩,⟨⟨⟨Z282,Z4008,Z282,Z282⟩,(R (R Z1176 u71 71) u95 95),Z2014,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,(R u18 Z1306 18),Z2170,Z3594⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,(R Z2461 u64 64),Z3806⟩,⟨(R u115 Z962 115),Z1777,Z2799,Z3930⟩⟩,⟨⟨⟨Z353,Z4026,Z353,Z353⟩,Z1200,Z2047,Z3319⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R u59 Z1356 59),Z2236,Z3635⟩,⟨Z792,Z1538,(R u98 (R u82 Z2583 82) 98),Z3850⟩,⟨(R u82 Z1007 82),(R u98 Z1828 98),(R Z2911 u128 128),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
