import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318323159184) (lf 1810589) (lf 13087408144)) (node (lf 30238650343447) (lf 3959840811) (lf 15906726061) (lf 133051511095326)) (node (lf 10671571094) (lf 5973352521) (lf 3424537) (lf 12483035194)) (node (lf 11879653543) (lf 63227757748243) (lf 3490127) (lf 15704342629))) (node (node (lf 1138699) (lf 7852171315) (lf 8929278099347788546210) (lf 10201071640)) (node (lf 117659959230615) (lf 12685107381) (lf 134706483585203) (lf 14362632278)) (node (lf 53330676293657) (lf 129206509478091) (lf 3326245) (lf 15704342592)) (node (lf 129205167038635) (lf 14564368595) (lf 3490145) (lf 983152))) (node (node (lf 3154370577) (lf 1396146674501828646) (lf 128108608643271) (lf 95667980976156)) (node (lf 10404224881745549475850) (lf 1630403) (lf 1693419988130267192) (lf 11677466670)) (node (lf 434211) (lf 15906480331) (lf 3424567) (lf 15705071722)) (node (lf 7315365933) (lf 118761685926086) (lf 3342701) (lf 7315365933))) (node (node (lf 7674638256168252833928) (lf 35737953558553) (lf 7315742819) (lf 10603487262)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 134156258083004) (lf 13087719478)) (node (lf 88858040197222780681601030) (lf 62127843434573) (lf 3195205) (lf 14362083414)) (node (lf 11812593830) (lf 119311441666201) (lf 3506553) (lf 11812593830)))) (node (node (node (lf 1597579) (lf 63225878470707) (lf 53332287299617) (lf 126453501706256)) (node (lf 47830836371475) (lf 102816351084699) (lf 62129454063665) (lf 12214255651)) (node (lf 35736342749209) (lf 14027399367) (lf 3391773) (lf 128655343566906)) (node (lf 12416589993) (lf 16309199059) (lf 3162451) (lf 16241279077))) (node (node (lf 10403029131) (lf 7852236853) (lf 893029) (lf 117657945423896)) (node (lf 84628054252200188107210772) (lf 12684992669) (lf 134156727763122) (lf 1335397)) (node (lf 88521357598865) (lf 13893197963) (lf 3162411) (lf 13825065027)) (node (lf 129204361715851) (lf 14832836821) (lf 3260771) (lf 129204361715851))) (node (node (lf 5301854219) (lf 101717107957927) (lf 127558852821158) (lf 10469531676)) (node (lf 102814874558603) (lf 696397) (lf 942139) (lf 117659421818926)) (node (lf 1384611) (lf 14027432077) (lf 3211577) (lf 16241942642)) (node (lf 15906218155) (lf 1777753) (lf 3457393) (lf 15906218155))) (node (node (lf 5570224147) (lf 66524816023605) (lf 130307900334283) (lf 102265185058846)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 3227907) (lf 12214640694)) (node (lf 127005338443943) (lf 62127843434513) (lf 3342661) (lf 128657222615126)) (node (lf 62125695688749) (lf 14832787611) (lf 3244411) (lf 62125695688749)))) (node (node (node (lf 319495) (lf 133603213615283) (lf 1585320401054597152) (lf 9664659472)) (node (lf 47832447049751) (lf 102816283967642) (lf 1657386792259289136) (lf 524323)) (node (lf 53330676293663) (lf 14564335817) (lf 3473695) (lf 548928)) (node (lf 15637749897) (lf 5973385299) (lf 3473751) (lf 128658296356966))) (node (node (lf 13624369291) (lf 12148170901) (lf 1941733) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 1441187618913452064) (lf 66528306159669) (lf 15704809578)) (node (lf 319523) (lf 6241755211) (lf 3457327) (lf 786499)) (node (lf 8633913990596238000266) (lf 9003002018649834406036) (lf 3424615) (lf 8633913990596238000266))) (node (node (lf 5301985287) (lf 101167352135846) (lf 1908841) (lf 10469769244)) (node (lf 10671579275) (lf 1679561) (lf 2007261) (lf 126455514972206)) (node (lf 1482921) (lf 1504246261309063238) (lf 3375425) (lf 13825212494)) (node (lf 15906218125) (lf 66526963769431) (lf 3277173) (lf 15906218125))) (node (node (lf 29139004497941) (lf 101717107974297) (lf 1062978719843958954) (lf 113260301500446)) (node (lf 2214846487) (lf 127008023060679) (lf 3350935) (lf 12214730806)) (node (lf 1035923583082487970) (lf 101553310987325458780586000) (lf 3342663) (lf 827488)) (node (lf 62126769446959) (lf 14765605018) (lf 85771570872336) (lf 62126769446959)))) (node (node (node (lf 4765048839) (lf 1089973376486105250) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 118209782161559) (lf 35738222026781) (lf 7852679219) (lf 1597603)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 3195173) (lf 786496)) (node (lf 102816082665643) (lf 7852466261) (lf 3318163) (lf 15704391786))) (node (node (lf 86321394720907) (lf 12685058197) (lf 1612345848116297798) (lf 10201530392)) (node (lf 1269787) (lf 581699) (lf 16443662517) (lf 983075)) (node (lf 1368227) (lf 5436448781) (lf 3277107) (lf 1876163)) (node (lf 7315234859) (lf 1540279456911474710) (lf 3211625) (lf 7315234859))) (node (node (lf 792721505079361672) (lf 100617260679318) (lf 108807456308923179341512744) (lf 128653330300956)) (node (lf 33537051025429) (lf 1026937276964864194) (lf 1810621) (lf 11677925422)) (node (lf 1876149) (lf 13960339658) (lf 3506497) (lf 128656685744206)) (node (lf 1360113478899417126) (lf 66526963769429) (lf 3375481) (lf 1360113478899417126))) (node (node (lf 117108525703317) (lf 1531963) (lf 62129722712141) (lf 15369224222)) (node (lf 87971601793174) (lf 1035945575462789314) (lf 3547567) (lf 12482797626)) (node (lf 3825541159) (lf 114912656949392) (lf 3342667) (lf 917600)) (node (lf 62126769446953) (lf 53332555702301) (lf 100065222246416) (lf 62126769446953))))) (node (node (node (node (lf 155655) (lf 1466419) (lf 14832803997) (lf 113259361976336)) (node (lf 47830836387863) (lf 3959840795) (lf 130307900154029) (lf 10604183582)) (node (lf 1318945) (lf 7047094345) (lf 3490073) (lf 12483076154)) (node (lf 12416524455) (lf 12470512450370236071954) (lf 3539279) (lf 15705350250))) (node (node (lf 221195) (lf 4094107701) (lf 1876069) (lf 10201096216)) (node (lf 117659959279767) (lf 12685107373) (lf 133605898215603) (lf 786467)) (node (lf 53330676293649) (lf 15772262603) (lf 3162407) (lf 917568)) (node (lf 129204227498123) (lf 14832804051) (lf 3514795) (lf 16241328242))) (node (node (lf 5301854225) (lf 1396146674501828630) (lf 128108608643239) (lf 100066027552796)) (node (lf 87421711769739) (lf 1663171) (lf 1693419988130136120) (lf 11677491246)) (node (lf 434217) (lf 13758980237) (lf 3473719) (lf 917571)) (node (lf 7315234829) (lf 118761685926038) (lf 3285391) (lf 7315234829))) (node (node (lf 1812111379) (lf 66524816023607) (lf 7315742795) (lf 10940039198)) (node (lf 103914386186389) (lf 56630687948871) (lf 3162371) (lf 113261912113206)) (node (lf 88859811084653856798556166) (lf 53331750412361) (lf 3227973) (lf 14362124374)) (node (lf 11745444006) (lf 119311374647496) (lf 3539321) (lf 11745444006)))) (node (node (node (lf 13020446858) (lf 92487031319405306755432466) (lf 1585320401323098192) (lf 128652524994576)) (node (lf 47832446984211) (lf 103366643826858) (lf 1657386792527921232) (lf 12215148598)) (node (lf 53328528793625) (lf 14564270279) (lf 3359007) (lf 12483166266)) (node (lf 15637815465) (lf 16309215443) (lf 3342675) (lf 16242221170))) (node (node (lf 11476770955) (lf 7852171285) (lf 958565) (lf 10201333784)) (node (lf 84628054252200188107210760) (lf 851282596235411612) (lf 133605831098546) (lf 1876131)) (node (lf 88521223381137) (lf 129206509461643) (lf 3326251) (lf 13826023502)) (node (lf 129205167022219) (lf 16443449557) (lf 3309923) (lf 129205167022219))) (node (node (lf 5301985291) (lf 101717107957911) (lf 1044962122311188646) (lf 13087506460)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 876603) (lf 11677728814)) (node (lf 1417379) (lf 15906611405) (lf 3359035) (lf 983107)) (node (lf 12685025453) (lf 53332287348821) (lf 3482023) (lf 12685025453))) (node (node (lf 3422773267) (lf 66524816023593) (lf 130307900137643) (lf 10603724830)) (node (lf 8117414157133615939724) (lf 98531217821732469624815622) (lf 3285391) (lf 15369420854)) (node (lf 127005875314855) (lf 62128917192781) (lf 3162439) (lf 14362214486)) (node (lf 35737416622121) (lf 14161633435) (lf 3416479) (lf 35737416622121)))) (node (node (node (lf 581639) (lf 133603213631667) (lf 1859683) (lf 85772107743256)) (node (lf 47832446984199) (lf 1548349) (lf 1990771) (lf 1335360)) (node (lf 35736342732825) (lf 15638077641) (lf 3490079) (lf 1597504)) (node (lf 1400875) (lf 6241820755) (lf 3490135) (lf 15435956326))) (node (node (lf 13624500363) (lf 16443154611) (lf 2007269) (lf 128653061865496)) (node (lf 7969822186296669536392) (lf 1441187618913386528) (lf 66528305913909) (lf 917539)) (node (lf 352291) (lf 7315497035) (lf 3506479) (lf 1597536)) (node (lf 8633913991695749628042) (lf 1761367) (lf 3457383) (lf 8633913991695749628042))) (node (node (lf 5301985311) (lf 101167352135830) (lf 66528037642343) (lf 10469810204)) (node (lf 12550660251) (lf 1745097) (lf 2007229) (lf 128654538260526)) (node (lf 1876137) (lf 114912858300615) (lf 3408193) (lf 13825253454)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 3309941) (lf 8707709976289488486540))) (node (node (lf 46731190542357) (lf 101717107875993) (lf 129758144315562) (lf 117658348077086)) (node (lf 2080595991) (lf 127008023109831) (lf 3449251) (lf 133053121708086)) (node (lf 1035927981128999074) (lf 101553901283135817486237712) (lf 3162443) (lf 1876064)) (node (lf 62125695688721) (lf 14094516378) (lf 86871082516496) (lf 62125695688721)))) (node (node (node (lf 92919001391241) (lf 1482805) (lf 133606435250403) (lf 95667712540696)) (node (lf 118209782210711) (lf 35738221977629) (lf 64329148424243) (lf 13825064995)) (node (lf 53330676293661) (lf 1663051) (lf 3227941) (lf 827456)) (node (lf 96218878664843) (lf 5973385237) (lf 3375457) (lf 133056611369066))) (node (node (lf 95118293082253) (lf 16443220149) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 17044376608787) (lf 614467) (lf 1103514964915290292) (lf 1335416)) (node (lf 1400995) (lf 7315628109) (lf 3309875) (lf 15435874371)) (node (lf 4094042157) (lf 1540279456911376406) (lf 3342697) (lf 4094042157))) (node (node (lf 936836693155217544) (lf 1515577) (lf 108807751456828358694338600) (lf 10469900316)) (node (lf 51131384569883) (lf 1630279) (lf 16443613405) (lf 102266795671606)) (node (lf 1026919682631073954) (lf 13960339654) (lf 3522881) (lf 13825343566)) (node (lf 96768768688294) (lf 66526963769417) (lf 3424633) (lf 96768768688294))) (node (node (lf 116560313417877) (lf 4094124083) (lf 62129722712109) (lf 126454441230366)) (node (lf 87971601793174) (lf 1646665) (lf 3383707) (lf 13087752250)) (node (lf 3825606697) (lf 1728595) (lf 3359055) (lf 16241279072)) (node (lf 62126769446929) (lf 1567303803253391388) (lf 102264245534736) (lf 62126769446929))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 14832738461) (lf 117657408552976)) (node (lf 47832447000599) (lf 11584825526706189451290) (lf 15906480301) (lf 11677319203)) (node (lf 35736342749213) (lf 7047159881) (lf 3522841) (lf 15369453626)) (node (lf 11342766217) (lf 14430150867) (lf 3211601) (lf 917605))) (node (node (lf 352267) (lf 3825639445) (lf 827491) (lf 13087473688)) (node (lf 1253401) (lf 12685107357) (lf 134156727894226) (lf 1335392)) (node (lf 88521357631641) (lf 13758980235) (lf 3211559) (lf 16241279040)) (node (lf 102816082649227) (lf 16443416787) (lf 3539297) (lf 102816082649227))) (node (node (lf 5301985297) (lf 1396146674501730326) (lf 127008828350631) (lf 102265050841116)) (node (lf 102815008792731) (lf 1728707) (lf 1693419987324829752) (lf 13087653934)) (node (lf 434221) (lf 14832771277) (lf 3506487) (lf 1597552)) (node (lf 11879686315) (lf 118761685827734) (lf 3375473) (lf 11879686315))) (node (node (lf 3422724115) (lf 66524279136281) (lf 7315742763) (lf 95668115193886)) (node (lf 121508719730837) (lf 56630687883271) (lf 3187075) (lf 117659958689846)) (node (lf 88859811120682653817520134) (lf 62128917192783) (lf 3260741) (lf 15369683030)) (node (lf 1450033) (lf 119311240331416) (lf 3187075) (lf 1450033)))) (node (node (node (lf 73735) (lf 102816619602099) (lf 1585320401323098144) (lf 9664593936)) (node (lf 30238650327047) (lf 103366643826842) (lf 1657386792527921200) (lf 12482723875)) (node (lf 35736342749201) (lf 15638012103) (lf 3408159) (lf 133053390143546)) (node (lf 12416524425) (lf 1089988771796639938) (lf 3359063) (lf 983141))) (node (node (lf 13624254603) (lf 12416622771) (lf 1876195) (lf 10201374744)) (node (lf 119309428072601) (lf 35738222010417) (lf 2007157) (lf 15436374118)) (node (lf 88521290514576) (lf 15772246155) (lf 3359023) (lf 14362001475)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3342691) (lf 6862972516324592599178))) (node (node (lf 3154370567) (lf 101717107859607) (lf 127558852591782) (lf 113260167282716)) (node (lf 12550643867) (lf 1646787) (lf 207815348928570) (lf 11677769774)) (node (lf 1482915) (lf 8707854109071898132620) (lf 3277117) (lf 1597560)) (node (lf 15906250925) (lf 66526426882133) (lf 3506545) (lf 15906250925))) (node (node (lf 5570256915) (lf 66524816023577) (lf 129758144512202) (lf 10603749406)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 3293443) (lf 126456051843126)) (node (lf 127005875364007) (lf 62128917192777) (lf 3211591) (lf 133055269191766)) (node (lf 62125695688745) (lf 14765670602) (lf 3383707) (lf 62125695688745)))) (node (node (node (lf 2617434119) (lf 837769598330101922) (lf 63229100089443) (lf 86871619387416)) (node (lf 100615985504407) (lf 35738222026805) (lf 7852679267) (lf 1597475)) (node (lf 53328528777241) (lf 15638143177) (lf 3522847) (lf 13825065024)) (node (lf 32438747504683) (lf 7852433491) (lf 3539287) (lf 133056342933606))) (node (node (lf 909820593553113227) (lf 12685090997) (lf 1892455) (lf 10201464856)) (node (lf 7969822190145161576584) (lf 1441187618644951072) (lf 13724904574675183108148) (lf 1335408)) (node (lf 417827) (lf 6241787981) (lf 3522863) (lf 1876035)) (node (lf 1417261) (lf 48934106488855) (lf 3506535) (lf 1417261))) (node (node (lf 9961593097067841011718) (lf 828762948696850582) (lf 66528037642313) (lf 15369207836)) (node (lf 12550627467) (lf 1876169) (lf 1941725) (lf 11677859886)) (node (lf 1482925) (lf 114363102478534) (lf 3440961) (lf 15369617486)) (node (lf 1433647) (lf 66526426882121) (lf 3342709) (lf 1433647))) (node (node (lf 10182981059645284720658) (lf 101717040857256) (lf 129207784521898) (lf 10603986974)) (node (lf 1288047087694594070) (lf 963883583378350274) (lf 3482023) (lf 12214796342)) (node (lf 1384489) (lf 114912858316945) (lf 3244363) (lf 15435874400)) (node (lf 62126769446957) (lf 1810525) (lf 10939924496) (lf 62126769446957)))) (node (node (node (lf 110511187435657) (lf 3825639475) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 100066162573463) (lf 35738221912093) (lf 7718330451) (lf 13825761358)) (node (lf 35736342700049) (lf 12175328511995280900106) (lf 3260709) (lf 1876032)) (node (lf 129204361732267) (lf 7852499029) (lf 3440993) (lf 15704457322))) (node (node (lf 918828891648401546) (lf 1499191) (lf 1612345848116068390) (lf 10469269532)) (node (lf 17044376608779) (lf 680003) (lf 66527500640313) (lf 100067235512366)) (node (lf 1466531) (lf 14027432139) (lf 3326259) (lf 15436636262)) (node (lf 3288702989) (lf 1540278906820018198) (lf 3244397) (lf 3288702989))) (node (node (lf 936845489248239752) (lf 35737953558581) (lf 128108407095464) (lf 133051376877596)) (node (lf 85835946946058649289785356) (lf 47834058006599) (lf 16443482301) (lf 12214337590)) (node (lf 1368103) (lf 13893189830) (lf 3547567) (lf 133054732320846)) (node (lf 96768768688294) (lf 66526963769369) (lf 3449251) (lf 96768768688294))) (node (node (lf 1237015) (lf 4094124075) (lf 13429720636300764741676) (lf 128653464518686)) (node (lf 10738720922) (lf 5436416071) (lf 3211535) (lf 113262180548666)) (node (lf 7046832169) (lf 63227757764691) (lf 3440975) (lf 983136)) (node (lf 97318524526737) (lf 1810645) (lf 9664200720) (lf 97318524526737))))) (node (node (node (node (lf 1335435) (lf 32439284424723) (lf 53332555800657) (lf 9664462864)) (node (lf 30238650327059) (lf 103916399583387) (lf 1067481769849749676) (lf 11678277678)) (node (lf 53328528793629) (lf 7047028745) (lf 3244315) (lf 126456320278586)) (node (lf 15637749927) (lf 133605092925651) (lf 3244369) (lf 1876080))) (node (node (lf 614411) (lf 7852204085) (lf 860261) (lf 113259898847256)) (node (lf 31338296188951) (lf 12685058205) (lf 134156727894194) (lf 1876003)) (node (lf 88521357631633) (lf 15772278987) (lf 3326247) (lf 983104)) (node (lf 129205167055019) (lf 14295916693) (lf 3162467) (lf 129205167055019))) (node (node (lf 3154370571) (lf 1396146124410372118) (lf 127558852821190) (lf 10469507100)) (node (lf 10671595675) (lf 1859779) (lf 942187) (lf 113261375242286)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 3522871) (lf 16241279043)) (node (lf 12684992683) (lf 118211594469526) (lf 3441009) (lf 12684992683))) (node (node (lf 3422740499) (lf 35737953542169) (lf 7181459499) (lf 100066161770526)) (node (lf 6936696433977169445004) (lf 98530627489893313900199942) (lf 3195139) (lf 12214599734)) (node (lf 100617059377319) (lf 53331750412305) (lf 3293509) (lf 126458199326806)) (node (lf 35737416622125) (lf 14832787659) (lf 3219847) (lf 35737416622125)))) (node (node (node (lf 188423) (lf 133602945179827) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 47830836371463) (lf 103366643761306) (lf 1657386792527724592) (lf 12483584058)) (node (lf 53328528793617) (lf 13490512009) (lf 3440927) (lf 12483231802)) (node (lf 15637881001) (lf 1744981) (lf 3424599) (lf 1876088))) (node (node (lf 11476885643) (lf 12685058227) (lf 1908965) (lf 15369175064)) (node (lf 7969714099905612644488) (lf 1441187618913452080) (lf 66528306159701) (lf 15704342563)) (node (lf 1335331) (lf 8634004080183119200394) (lf 3440943) (lf 14362894422)) (node (lf 8633859947400709554314) (lf 14832803989) (lf 3359079) (lf 8633859947400709554314))) (node (node (lf 5301854215) (lf 100617327796375) (lf 127008761233574) (lf 117658213859356)) (node (lf 102815008776331) (lf 1745091) (lf 2007277) (lf 15369355310)) (node (lf 1417385) (lf 1695823) (lf 3350935) (lf 117661569302606)) (node (lf 12684992653) (lf 53332287348809) (lf 3539313) (lf 12684992653))) (node (node (lf 5570453523) (lf 94298575369917379513745432) (lf 129758144512170) (lf 13087522846)) (node (lf 1302559) (lf 127007486189767) (lf 3326211) (lf 128655075131446)) (node (lf 819750800968704162) (lf 62128917192721) (lf 3293511) (lf 14362280022)) (node (lf 35737416622097) (lf 14765670554) (lf 83572547584016) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 1089971177462849698) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 118208171548823) (lf 35738222026797) (lf 7852679251) (lf 1335363)) (node (lf 35736342732817) (lf 15638012041) (lf 3178789) (lf 14362001472)) (node (lf 90068884532266470469812234) (lf 6241853525) (lf 3244381) (lf 15436021862))) (node (node (lf 24740957888523) (lf 12416622741) (lf 57731273252903) (lf 133051108442136)) (node (lf 7969822190145161560200) (lf 1597507) (lf 16443662549) (lf 16241680498)) (node (lf 811043) (lf 7315529805) (lf 3162419) (lf 1597541)) (node (lf 4094009387) (lf 1540279456911474758) (lf 3539303) (lf 4094009387))) (node (node (lf 1187857) (lf 101167352037526) (lf 66528037642281) (lf 126454307012636)) (node (lf 837756402579759242) (lf 1745101) (lf 1941693) (lf 133052584837166)) (node (lf 1876141) (lf 114363102478534) (lf 3473729) (lf 126457662455886)) (node (lf 3288719399) (lf 66526426882073) (lf 3252619) (lf 3288719399))) (node (node (lf 99516339658901) (lf 101716906541208) (lf 1941613) (lf 10604027934)) (node (lf 88521357615255) (lf 1035941177416278210) (lf 3514795) (lf 12482773050)) (node (lf 3288670247) (lf 114912858284177) (lf 3293515) (lf 15704342624)) (node (lf 35737416572945) (lf 53332555767837) (lf 95667175669776) (lf 35737416572945)))) (node (node (node (lf 110512261243017) (lf 4094074931) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 117658348617879) (lf 11658617006051033448476) (lf 134706483716307) (lf 14362001443)) (node (lf 53328528744465) (lf 13893214411) (lf 3309861) (lf 15435874368)) (node (lf 102815948431499) (lf 7852433429) (lf 3473761) (lf 16241279088))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 1612345298024710182) (lf 10940022812)) (node (lf 32437673631771) (lf 811075) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 1859747) (lf 14832738507) (lf 3359031) (lf 15704342595)) (node (lf 7315267629) (lf 118211661586583) (lf 3309933) (lf 7315267629))) (node (node (lf 936845490254913672) (lf 35737953558569) (lf 1925227) (lf 10469965852)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 15906611389) (lf 12214362166)) (node (lf 56628540203047) (lf 1712209) (lf 3178821) (lf 13825409102)) (node (lf 11812593834) (lf 119311441764505) (lf 3473785) (lf 11812593834))) (node (node (lf 17044108140563) (lf 4094124059) (lf 15906726093) (lf 10604118046)) (node (lf 10738720918) (lf 7047028807) (lf 3326229) (lf 117660227125306)) (node (lf 7046897705) (lf 47834460741651) (lf 3457359) (lf 15436914790)) (node (lf 97318524493969) (lf 1810637) (lf 9664225296) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f23d2c38b0781 0x7ec36047a78852 0x7c42fe47a983e6 0xd423d4c7a90bee) (w 0xafc21c47ab86ca 0x4dc21d47ad8572 0xc4416c47af8262 0x1ece1af83588f63)) (q (w 0x1ed61ae830906b1 0x16ba3dbc0410c11 0x1eee2a887b98bda 0x17b428547bd887e) (w 0x3d43dfc5510a17 0x1f0e2ee852e8f83 0x1f163ba84530ef9 0x114c3e3c3dd0c61))) (q (q (w 0x1f2e2f685508f93 0x1efe07a87bf0565 0x1e843bc83dd0c69 0x1f3e1ba83588f9b) (w 0xad42adc4f90ab5 0x1e5c3e387748fa3 0x11b424f83ec8f8f 0x1f562ee85da8fa7)) (q (w 0x1f6626087d78aaa 0xb623edc41b088d 0x17b429647dd87c2 0x1f8628585d88fbf) (w 0x176e2ed85dd0b39 0x1f9626187e38822 0x12fa3f3c1110821 0x142c2cd47e988a6)))) (q (q (q (w 0x1fb62f685d88fd7 0x166a3f7c7d50fd1 0x1ee42ec47f18bda 0x114c3f484390fe7) (w 0x152e2f6854a8feb 0x18263c9836f0c11 0x51c2b385990a3d 0x1fe627a85b28fef)) (q (w 0xfb23dbc7b70cf5 0x1f2c29647fb89a2 0x1f2e3f6853e8a5b 0x133c3fec32708d9) (w 0x200619383ec8fff 0x1ffe26887ff093e 0x200e16182c708d9 0x94a402c2db06b9))) (q (q (w 0x61c22e480784b6 0x202e1c583ec9013 0x20363ff876909a2 0xbb41e0831106b5) (w 0x1ec2407c31f05b2 0x20461ad833d867a 0x1d0425b8433101d 0x203640687ff0ed2)) (q (w 0x2032407c5ed0b89 0x20363ff87690716 0xdd61ba837705b1 0x1d0435883290015) (w 0x166c20847fb8ff6 0x1634088835f09f6 0x3441db867d06b2 0xca41ae83f105b6))))) (q (q (q (q (w 0xf443fd837b0016 0x1ac43a0879d0eee 0x145227dc80d09a2 0x175c2de451589f2) (w 0x51c23e851b0b7b 0x11f42de85628a37 0x69c0f1447d8596 0x1fee0af81d88b7b)) (q (w 0xa2a406c35f06b5 0x7c415a48138426 0x205e14c865a902b 0x94a40cc2db06b5) (w 0x1ffc27d481b80fa 0x13ec3ff872089f7 0x1ffe408835c89f7 0x942408c32906b9))) (q (q (w 0x20760b5844d031e 0x207e088810d0c0d 0xad420884bd0921 0x12f62a8859b0b8a) (w 0x14da410c13d0015 0x26c08045378bca 0x209613182409047 0x209e18483110789)) (q (w 0x122c2d7c80f0b5d 0x20ae2eb85629053 0x3fa416c16d0891 0x25c372482f812e) (w 0x2a418c0fb012a 0x1682419c72f0d42 0x20de2ac88358b46 0x172c2bf4839881e)))) (q (q (q (w 0x16062d185808aff 0x103a41dc4f30a81 0x32c005483d8fd6 0x20fe06686fb0d1e) (w 0x2a41cc8390565 0x2a420c7130d26 0x2a352c6a50e66 0x30c347c6fb0d1e)) (q (w 0x211627885689087 0xfc2423c2f306a9 0x1f72424c3ff063e 0x13d429843df87be) (w 0x1f7600480d68a63 0x2a355c6ab0015 0xb141f6484b81a2 0x17b429f484d8586))) (q (q (w 0x21463eb84c2909f 0x1512429c84f0aa1 0x144c12284f789ee 0x163e2ee858e8a27) (w 0x215e1dd88558a1e 0x176442cc5ed0b19 0x217641d850e90b7 0x1a2e370868b0015)) (q (w 0x15f227cc4f90a69 0x98c3b745358b1e 0x96242fc7170dca 0xffc16c486182da) (w 0x1b941e886f490c7 0x21642cd48658dce 0x1c64131877c90cf 0x33c07e48698dce)))))) (q (q (q (q (q (w 0x82c275853890d7 0x1a840ad44eb8a3a 0x157c16545398eca 0x51c27885208d43) (w 0xb2c11287f689e3 0x14860d281e2844b 0x664145824903c5 0x1fde19483f08493)) (q (w 0x129a436c0d5051d 0x21c6216886f8866 0x21ce146802f0515 0x40243ac8370565) (w 0x694352487781a6 0x4f412c48798d96 0x33c080487b8272 0xb0416283c690fb))) (q (q (w 0x22060d3847290ff 0x782441c41b08dd 0x17b42bd488582da 0xd6a444c59b110f) (w 0x16c421e488b85e6 0x1fe42c844f389e6 0x15063e18540911b 0x8e41d780e500f5)) (q (w 0x8e616082f881cb 0xfb217cc5dd0af9 0x5b40f143af8652 0x1c1c14c86568f87) (w 0x197414c870c911f 0x224e229843c9123 0x225634386c50015 0x21ee43f887b0015)))) (q (q (q (w 0x1a76395869d0015 0x129203dc23100f5 0x77a44bc42d0866 0x4e40b84899834a) (w 0x226e27a85c882e3 0x2401884730841 0x1b241e886d8913b 0xb4c16b8378913f)) (q (w 0x2286015805886f3 0x25c451c12501f5 0x53c0aa8274914b 0x229e1c282d884eb) (w 0xa32454c5d90989 0x77a455c22d046a 0x34c07e48ad8332 0x22c62f284e2915f))) (q (q (w 0x22ce0a380050a2e 0x130a45ac4510981 0x138c00248b787ba 0xc2411c44e389ca) (w 0x9143e584c489cb 0xd7427283588f97 0x6c60e281b089cb 0x18e245cc2930561)) (q (w 0x1b0245dc26104c6 0xfba45ec6bd04c6 0xcc14848bf81a6 0x230e18f835c9183) (w 0x22da462c2650985 0x1f408048b784ca 0x23260af843e918f 0x107e09f842d083d))))) (q (q (q (q (w 0xd72465c4f50a85 0xc423a48cd8656 0xc9c1ae48cf805e 0x234e13182b491a3) (w 0x155a407c80f0af5 0x69c0ef44f589ea 0x13d627a85c891ab 0x1d3246bc2630cd5)) (q (w 0x218a46cc71304c6 0x236e1f6886387fa 0x90a46ec3ab0975 0x238615888df90a6) (w 0x77a471c1cd03bd 0x239e0e388e58396 0x16ca474c18103bd 0x77c36545b39196))) (q (q (w 0xb0c16283f29197 0x16262f2858891d7 0xfca2b9c5e50ae5 0x22e414648ed864e) (w 0x1b540f7860c9173 0x23c60ea81f111df 0x1712477c7a911dd 0x99439348f390b2)) (q (w 0x23de177835a91eb 0xfca425c84b0201 0x17742d848f98716 0x1a4c389884a91f7) (w 0x212e179835c8d27 0xf0c47ec3a905b1 0x15ea47fc345104e 0x11438a457b8fda)))) (q (q (q (w 0x15062a081d88fdb 0x130a480c14f04ed 0xc41ac490387ae 0x10f42d98244920b) (w 0x241e25684c08b67 0xfca484c1a903c5 0xb041ae490b865a 0x243e0c18170921b)) (q (w 0x1864005491184a6 0xb0c48646198c4a 0x14458855e921b 0x52400548b18596) (w 0x244e06880fc8293 0x96248ac413094d 0x84c14849178426 0x1076216841c9233))) (q (q (w 0x104243ac8750819 0x168c2e6491b86de 0x247e1c583c2923b 0x24861ff832307e1) (w 0x1b4a491c3ad0949 0xd52485c4c71216 0xc2c1e14925864e 0x214c15a4927878e)) (q (w 0x51a495c2431253 0x88424c84eb89d6 0x13241c5879e925b 0x3d442a83b8925f) (w 0x24ce3f5840c9263 0xfb405c83f501ea 0xfba49ac38b11f2 0x12aa49bc3f3067e))))))) (q (q (q (q (q (q (w 0xc2422649398426 0xc4197493b8626 0x12ea49ec3ef07da 0xac2250c2330942) (w 0x34c146485190a2 0x25064338410927f 0x20ac2c349438776 0x56a1b8c3710596)) (q (w 0x66e0b4800b0336 0x161e119823b0515 0x3d2415c7eb0821 0x1f8c2624945817e) (w 0xf1a3f1c45307ba 0x23a40f1494785e6 0x252623f846c91d3 0x4a407f494b8642))) (q (q (w 0x168648e85a0929b 0x129a3e7c31f0f9d 0x31407e491d8426 0x254606380fc929f) (w 0x25c4a64953824e 0x255e10184a892ab 0x2566208888906a1 0x255a27bc4f70b25)) (q (w 0x255e2618243095a 0x3d24adc85d0485 0xd94245482b9056 0x24442b80f492bb) (w 0x257e0d5891890af 0x5c24b0c3630821 0x41c32049638302 0x259e2d0848a92cb)))) (q (q (q (w 0x17402f812b007d 0x15a62b482ca807f 0x29c08180b10c35 0x3344b280f4814f) (w 0x12dc25240b18172 0x13124b4c41b12cb 0x1b5422984390fe6 0x1fc429f496b8da2)) (q (w 0xd9441484388a7f 0x168c2c947f188a6 0x20a61fe83ec8b27 0x20a6414846912c9) (w 0x19944b6c10301f9 0x151e2ae854692df 0x102a4b8c35f06a9 0x6b24b9c48b0b42))) (q (q (w 0xbdc1e049758512 0x25e623f82d892ef 0x20a636786c51052 0x25d24bdc365091d) (w 0xd944b94975805e 0x25fe088866492fb 0x122c4c0c8f3076d 0x29a4c1c36505c6)) (q (w 0xee4208825b00fa 0x177c2c8859f098a 0x29e24585c90b96 0x260c363835906be) (w 0xe9c1d086c9113e 0x114c23f82d9070e 0x1b1436786d50db2 0x1b44414837b08ee))))) (q (q (q (q (w 0x89c25a45c98d96 0xb6c20c87f512d6 0x16641ad85ab0ba6 0xdb41b582cb0ace) (w 0x1b3434286c306be 0x1b1c05386d50da2 0x1b6444f84531306 0x11dc22f84930daa)) (q (w 0xe841d3838f06f6 0xd0416c83870d92 0x1b4441486cf0d8a 0x3d2053c6cb0b92) (w 0x17942af438f8122 0x174a2afc2cb0b4e 0xb2c25a85670b32 0x172e22984388b93))) (q (q (w 0x177e2ce858f0771 0x484332882f0c35 0xfc23fac1030222 0xd2c241847512ea) (w 0x106c1c482d90682 0x158e2b182ca8907 0x20be22882f5088d 0x20262238809089d)) (q (w 0x12b425f8359105d 0xd1c1c58483094e 0x106c1c482d90682 0xedc2c685ed0bb2) (w 0x1a1c1c586c9113e 0x1b64414837b0d8a 0x29c20d880905b6 0x8ec14640a78d9e)))) (q (q (q (w 0x29e05386ca8907 0x102a2c6c32b06b1 0xf922f6c3bb10ce 0x20a61e083c70132) (w 0x12922b3c5670595 0x149a417c4ad0826 0x236a422c2cb108a 0x1b3c36282d90646)) (q (w 0x25d60df847c92d7 0xac24c2c5db097d 0x22242074987917a 0x262606a83f29113) (w 0x1fa24c5c0910485 0x1b022bdc7ab0af6 0x25407f4987930e 0x1b442e586d4931b))) (q (q (w 0x13143eb82b0931f 0x190408d89589323 0x1b1c07182e306ca 0x200427086c10636) (w 0xff41d883ed07de 0x227c36880a70daa 0x12dc4b586c90d96 0xbe42d840e392d6)) (q (w 0xbe636a898f0f56 0x1b2c18d86c705c6 0x12941f688010826 0x1b2407183ab0752) (w 0x38e36c896b0da2 0xea41f6832d0015 0x25ac071868712ee 0xff440040e38d8a)))))) (q (q (q (q (q (w 0x1eaa071c96b01c6 0xbcc1e043b185c6 0x1a1e4b480e28b63 0x1b3c343832305b1) (w 0x38c20d846d0d8a 0x98415a40e3814e 0x107e163841e8d0f 0x86220ec13f0839)) (q (w 0x4e40b74219827a 0x12ee21984ba82df 0xbd2210c13f0841 0x4f410b42f58582) (w 0x6b609d81ac842f 0xe320d7c13b035d 0x4e40b9438d858a 0xbde16082f682e7))) (q (q (w 0x6ca09ec13d0429 0x10c424341b38276 0xcbe161832e842b 0x117219ec2c30679) (w 0x10cc46e445d885e 0x6c609d81b0890f 0x1162250c4330941 0x10ac25a4459884e)) (q (w 0xbae15c82ea896b 0x65a18ec2bb0639 0x109c22d41978266 0x82e09a820a88b7) (w 0xe0a0b0c13102c1 0x4c40b24383857a 0x58e098816282cb 0xb9a174c2b905d1)))) (q (q (q (w 0x4dc20b42e78572 0x4de09b8418882f 0x24b220cc87f11fd 0x4ec0cd48dd8856) (w 0x227609f889c8337 0x12276c4ed0009 0x139c00244ef89de 0x16274800489cf)) (q (w 0x51a274c517028d 0x14740a345178a32 0x51e28f81468a33 0xb2a28ec5610595) (w 0x17a426642cb8aca 0x14262f58508899b 0x140a280c5dd0a01 0x157428245038b46))) (q (q (w 0x147e2f285a68a0b 0x148a2aec5e50ad5 0x179429445238bca 0x139e2f384e68a53) (w 0x147228bc5e70a2d 0x175c002451d8bce 0x15862eb8562800b 0x14622b1c5c30b51)) (q (w 0x170c16545198b86 0x15962cc856e8597 0x13b22b5c5990aed 0x16642b344ed8b32) (w 0x13fe2a784fe8acf 0x14aa293c54f0a4d 0x153c29e452b8a9e 0x13be2a784ee8a7b))))) (q (q (q (q (w 0x2a09cc1390015 0x4fc005414d829a 0x4be097800a827f 0x2a09dc13b0015) (w 0x1a5c005414b8296 0x15be354800a8a9f 0x2a2bbc6630015 0x1adc00545998d5a)) (q (w 0x169e35a800a8b47 0x2a2d4c63f0015 0x1ac400545c38d76 0x2e2fa800a8baf) (w 0x56a003c00702b5 0xafc20b415b8d32 0x4de15f8136882f 0x4da20bc425082d))) (q (q (w 0x1ce43554137884a 0x1796163841c8bbb 0x1282210c42d0841 0xb1c09f44a1874a) (w 0x4be34a812e827f 0x15ba2a7c2b70a9d 0x1ce40ad456f8e6e 0x15de337857682b7)) (q (w 0x168a2ccc73d0b31 0x1d142d345a38e92 0x16a632585a88b4f 0x175a2e1c74d0b85) (w 0x180400545d78e82 0x179e09a88dc8017 0x20822f4c02f1139 0xa6415845eb800e)))) (q (q (q (w 0x180601781ae8beb 0xa4414681c7035d 0x198e27a848e8c7f 0x13b429d46958566) (w 0x1a5e0ae82568a77 0x248a34cc32507e1 0xe9425546a98746 0x30c07e46ab894e)) (q (w 0x1ac627785ac8d5b 0x1ad615a87d70989 0x1ade228815d0899 0x80c48a46bb85b6) (w 0x122c40783508e6f 0x237623b846c913b 0xf1247fc0f50cc9 0x16e422c491580fa))) (q (q (w 0x34c1f844598a2e 0x201640283b68b73 0xfb41f780311129 0xd62496c3851247) (w 0x34444a43eb87d6 0x25ae05c83ee92d3 0x12424c9c0b9071d 0x21d24cac2b509ea)) (q (w 0x219c1db49978236 0x266e00982ea9333 0x574224499d8f56 0xb624d0c451133f) (w 0x160a202c403080a 0x48415849a38ab6 0x266e4cd8350934b 0x11b23fac7f50d81)))))))) (q (q (q (q (q (q (q (w 0x89c25a49a78836 0xe1c25249a9898a 0x26a425f4387896e 0x26ae25c84a69353) (w 0xcc41a849ad841e 0x3c27749af866a 0xe0a4d8c351004e 0x26ce1db83bb00d2)) (q (w 0x1a41c189b10b15 0xcba034c3b70776 0xcb41f849b58682 0x38a4dcc0cb136f) (w 0x1b3c36282d90712 0x26ee08d86c081c7 0xfee2b0859707f5 0xfb42b0c32d1129))) (q (q (w 0xd44013831c8b2f 0x1f404b88fe937b 0x124419d897491ff 0x1b544bac4530916) (w 0x1b6436186cd08be 0x248e1c58922937f 0x17da2ddc4f10b75 0xd9c081802b00b6)) (q (w 0xc24205840d112a 0x163c053859d061e 0xf9c1db89a708ea 0x29e16d841b06f6) (w 0x270615888370819 0x218a4e1c02109c5 0x32c47c49c585e2 0x272604c891e938f)))) (q (q (q (w 0x132435f80d51215 0x3544db490b912a 0x273626a84729397 0x274619689cf9396) (w 0x131c36988950356 0x274e36b84c90d7e 0x2ca4eac9b10af1 0x22bc33249d780f6)) (q (w 0x21dc33249d98206 0x19924edc07d0122 0xdec1f780d30162 0x145442c89db0772) (w 0x1f6a058c5a50b36 0xedc24582db08a2 0x166c2cf88591136 0x22544b489b693b7))) (q (q (w 0x11dc2b089a692d3 0x25a433287e713b6 0xdec36a889f0d92 0xcb406883f08ac3) (w 0x1b042b0859692d3 0x165e4e588948ac3 0x274c36a83650ac1 0x113c18684488ac3)) (q (w 0x106c26884a493b7 0x11444be86d493bb 0x29c4d387db08ee 0x15841fa89dd07ce) (w 0x29e4e9889f0d92 0xfc22b0c0d51129 0x84c44a80d51182 0x1f9c4ec841092fb))))) (q (q (q (q (w 0xd944be86bd0162 0x227c36486d50d82 0x29c36984cb0d7e 0x24cc1c740b193a6) (w 0x2e40698665020e 0xa3c019832e9267 0x84c35e893307e6 0xd3c26884d90952)) (q (w 0x1afc4e9889f0d92 0x19041ff83f50996 0x29c36980b10802 0x12a426e828c9267) (w 0x277e26c828c93b3 0x177c20649e18426 0x22f447782b48bbf 0x3ec08181290d82))) (q (q (w 0x214048861b0cca 0x156c42c83b900fa 0xd9420585a50b36 0xfa44f086bd0daa) (w 0x2c41fa893306f6 0x29c36984cb0d7e 0x274c44f86c90db2 0xbe4417857a814f)) (q (w 0x1b441f6831b0daa 0x274c05386d105c6 0x2c636c86c9113e 0x1a41db83950fd1) (w 0x167444388590faa 0xb8c1b2840b0b36 0x20be066828c8af7 0x1b52499c299132d)))) (q (q (q (w 0x2c44cbc3f50af6 0x274c24980a70da2 0x1a1436c86c9113e 0xec436a40b18d86) (w 0x26f24f0c3f10636 0x4dc4d785ab0ad6 0x1b544c783650af6 0x15fc24986850d86)) (q (w 0xdec1db85910ff2 0x27822b5c6d105c6 0x1afc2b085910afe 0xdec1db856b0996) (w 0x274c36c86d105c6 0x1b24053889f0162 0x124c05386d1132e 0x1b6434286c313a6))) (q (q (w 0x582053c89f0d92 0x165c35f40b18a46 0x1b5c26386d30992 0xa3c11782168ac3) (w 0x248c2b0456b8522 0xb244d44561814e 0x13c42e085d50f4e 0x13140df817b044e)) (q (w 0x226c3ea84910fd2 0x102c4b9859f0b3a 0x20f407a41bf88a6 0x199405f81070af7) (w 0xf0c30d807d012e 0xd940df83c907ba 0x100436886410daa 0x1b5c369838b13ba)))))) (q (q (q (q (q (w 0x1a1436684c90996 0x6ac44a459787ea 0x131c36984d508e6 0x1b5c48583e70dae) (w 0x29c2b085970d7e 0x99412145c18db2 0x20f610182130d7a 0x20f4485c4d10951)) (q (w 0x102c30d85a50a8e 0xf1c1e483e100fa 0x20f61b283f50782 0xbe444e84610da5) (w 0x35447c831b065a 0xbc43688453112a 0xd94431883d05b6 0x1afc2e0838b0daa))) (q (q (w 0x1b3c36285610b2e 0x129a053c0a70db2 0xa3a17cc4b90422 0x165e0d585618192) (w 0x170622882db088d 0x24f241ec21310e5 0x29c365489d871a 0x265e1098250814f)) (q (w 0x26a64de85730d41 0x3f2407c80f091d 0x31c4b749af824e 0x5bc224496f8c82) (w 0x95c116821893a7 0x96c15a49dd84b2 0x278e26f828e93c3 0xe3a19ec3a10679)))) (q (q (q (w 0xd143d8496b92d6 0xe341f647b18752 0x2526191894893cb 0x15e24f3c2170515) (w 0x114422349e989de 0x237618d88dc93d7 0x103a4f6c01b0169 0xd041f649ef8b42)) (q (w 0xd1416c434b8696 0x27c6109828c868b 0xc722afc55f026d 0x3c164837f13d2) (w 0x1eac03483b7004e 0x17b42cd888710b2 0x13a22f6c3650816 0xd6228fc1370a3e))) (q (q (w 0x25bc33249e9864e 0x111a4b7c10b022a 0xe8440049f385e6 0x27de19082d893eb) (w 0xd724fcc1c90359 0xc9c42549fb85de 0xedc00b82e893fb 0xea44fa40178772)) (q (w 0x20041bd88048753 0x27d625084e0900b 0x27fe05389fd0d8d 0x114c24587f513dd) (w 0xd7c23b86d10daa 0x27fc20f846d13d2 0x1b1c36c86cb064e 0xfac1f847f5814e))))) (q (q (q (q (w 0x1b1a4f7c3271002 0x2012500c0a713d2 0x1ed44314805864e 0xc9c36786c5100a) (w 0xd7c205859b10b2 0x1b2450080a70d8e 0x1fd636587f5113e 0x22522edc5db0819)) (q (w 0x280e1aa8a018652 0x1b4a502c51d0ad9 0x1b5c3fa8a07898e 0x7d40fc84f08feb) (w 0x1ece19387b29413 0x1b0224dc49b0485 0xcfc47e497f92fe 0x19944b78934867f))) (q (q (w 0x225404d861b0652 0x1f405386c70132 0x280c1af840a926b 0x1f5445e895692df) (w 0x1af42d2859d0a8e 0x251c03e893512de 0x1b6436582f30716 0x24d605386c70fea)) (q (w 0xbbc3ed831306a9 0x106c193894901c6 0x209435b84c481c7 0x80c10986bd117a) (w 0x28041ae46b78d82 0xad235ec0a70d8e 0x22524abc7a9117a 0x218c1bd896f875e)))) (q (q (q (w 0x1af416d82ef076e 0x1b3c362859b10b2 0xd6235ec0a70d8e 0x282e205835f1402) (w 0x1b1c49a86c90d7a 0x6fa35ec6cb014e 0x117c19382db12e2 0x1294209841d131e)) (q (w 0x1ee43ea87e9095a 0x1b34362859b0b3a 0x1b4436a84930d0a 0xbb44318922883b) (w 0x102c1af8a03126b 0xe2c36786c5083a 0x2c24b8c0a70d8e 0x5ec21d84e9047e))) (q (q (w 0x122c248846108f6 0x114c34286cd037e 0x89c16d82e5101a 0x1fa426283b9076e) (w 0x1ee444d87d506f6 0x167c2ce841d10b2 0x124c05386c70b36 0x282c36a86d108a6)) (q (w 0x25c436480a70d8e 0x1fd436586d90d7a 0x6fe06a895e8163 0x1b3c36289350f49) (w 0x1b1c05883c9113e 0x2c63fa86cb014e 0xf8a11fc7d10b49 0x4f2172c2d105ae))))))) (q (q (q (q (q (q (w 0xa4c4c343e3845e 0x11ee2d08410883b 0xf4420846858916 0x1b3616d880c8d7b) (w 0x10442cd88591009 0xfd44f7835f0d96 0x1fd605386c70162 0x2022402c2f31199)) (q (w 0x1042466c447062a 0x230c16c4935930a 0x27cc4458313125a 0x1b1417989ff0842) (w 0x1b1c05883f50d9e 0x227c3fa488b814e 0x281c44586c90d96 0xd7c1f547f58dae))) (q (q (w 0x104423b89669117 0x27bc193835f08da 0x1b6436a8453140e 0xfd436580a70d8e) (w 0x1fd4368841f0162 0xd1c16c48c38dae 0x209c28a88fe92cf 0xfc416c85cf0172)) (q (w 0x27bc1938949137e 0x1b1c1fa86cf0d8a 0x24b430d8a07014e 0x1b6444f83db07ba) (w 0x107c36886d707ea 0xe5c36584070fea 0x248a203c0b11186 0x186e20380b107ea)))) (q (q (q (w 0xc7c42483eb07d9 0x1fd447b82d88feb 0x2c41fa86cf0d8a 0x25ba3fac0a70d8e) (w 0x2c41fa87f50712 0x209e05386c7080e 0xd1c270897d0839 0x38c36984cb0d7e)) (q (w 0x12a41a986b6868f 0xddc4ab435387da 0xd4c1c482d912fa 0x1f5426586bf068e) (w 0x16942ce855b0a8e 0x1b14413835f0822 0x2c41fa86cb0d9e 0x1b5436086d90da6))) (q (q (w 0x29c363840701c6 0x1afc4be88bc868f 0x16743ea84cb0986 0x12dc3fa835f0822) (w 0x1b2c36c8347095a 0x38c36980b107ea 0x227c05386c7080e 0x1242071c61b0d96)) (q (w 0xd1e1b7891b0b42 0x1ed21a9c5f70f52 0xe243e782d91402 0xd4c4b786cf0d8a) (w 0x1b2c36c86d508a6 0x1b1c20380b107ea 0x227c07186d1014e 0x1b02053c6cb0c36))))) (q (q (q (q (w 0x1242058c5f70246 0x254c4bf40e388a6 0x1b2c05389bb0c82 0x29e05386cb0162) (w 0x1e92058c8210519 0x1f443b435385da 0xf61a1803c880f 0x107624a8461026d)) (q (w 0x1bca2fbc3650de1 0xee426386e50716 0x17dc208859b10b2 0x40437786e300fa) (w 0xfc41bd832d0652 0x186e06883f507de 0x1ade01984d9051d 0x1afe1c588f907de))) (q (q (w 0xdec1f786b707e5 0x1b6c35f86e50772 0x1ade26384cb0de6 0x1b6c26c81ab051d) (w 0x1b941c586f30992 0xfcc1f8837b0772 0x1f435b86ef065a 0x166c42c80d10202)) (q (w 0x186e345861b081a 0x104235bc1a908e5 0x1a2a11fc26d047e 0xe6c11246bf81a2) (w 0x37c0bd81bd0672 0x9b437a40df81c2 0x5ee04b861c81c3 0x5ea0dec1a70521)))) (q (q (q (w 0x5ee37a886507ba 0x1b8a112c41b08e9 0x6ac14843398bee 0x4040bd861a8737) (w 0x1afc37380fd0206 0x186e02986e282f7 0x1afe1ee826d1381 0x1b160f381eb09d1)) (q (w 0x99e14a82670561 0xa42363c0d307e5 0x1b4614786cf845e 0x1b4e37580070d15) (w 0xa3a36ac26b09e1 0xe8425247f5819a 0x3cc4a143a18756 0x209e0d3828e81e7))) (q (q (w 0x78a1d0c41b0741 0x6a444fc8e902e6 0x230e43387e6917b 0x6c60f081b103c5) (w 0x103247fc1690891 0x2164454492387ea 0x7c422986b49153 0x13143f9843c8d6b)) (q (w 0x76a496c4530fe7 0x2414345495782d2 0x212417782d892df 0xd44199848a92e3) (w 0x17142da858106c2 0x218c1f743338f72 0x122e2d7843a86c3 0x113c228815d0f95)))))) (q (q (q (q (q (w 0x93c148497d888e 0xe8c1a2497f83c6 0xd6418483f307e2 0x8cc09e434586ba) (w 0x6c24c2c4ab094a 0xf124c3c1e3005e 0xbda19ec35b067a 0xbde1e383c30616)) (q (w 0x12aa4c7c38b0955 0x8ce1c584a50466 0xe2c119813d0955 0x26ee0d2856a8467) (w 0xad44dfc1e503bd 0x27be0b682569383 0x78a4ffc3290689 0x5ba500c13b0272))) (q (q (w 0x280e223844f030e 0x1a9207cc0c301f1 0x27e42364a0781a2 0xc5422649f988ea) (w 0x2836179844e9417 0x280a507c2f105b1 0xc9c23a4a1185e6 0x8641294a138bae)) (q (w 0x27740b881510306 0x14a629484e8942b 0x281615c8a0505cd 0x1dfa50bc2090481) (w 0x2866216842f13e6 0x251a343c1f10d0d 0xcf6179884b067a 0x902296c52d03b1)))) (q (q (q (w 0x181a50dc551109e 0x10041f84a1d808a 0xe8c1f84a1f818e 0xca4510c989071a) (w 0xe8e1d1838c9447 0xd82512c15f0ee9 0x402513c2d90712 0x12b44284a29812a)) (q (w 0x28b6022860c9457 0x14c2f94a2f8eb6 0xd943424a31808a 0x28ce02986748d0b) (w 0xee2512ca250dcd 0x43c2fe4a358122 0x19e251bc7190cd6 0x7c438a4a3980a6))) (q (q (w 0xec4279857c9477 0x14c33544f385c6 0x203c3d54a3d8e2a 0x11d4237831b08ee) (w 0x127421c480f86ca 0xb8c42c87b9076e 0x1e2c00385a2893b 0x1c14003868e947f)) (q (w 0x290606982908e0b 0x15da521c0cf051d 0x922522c679000e 0x69442042498546) (w 0x1c740038840948f 0x176e2ed84c29493 0xa3a525c0cf1081 0x276c17a4a4d91ce))))) (q (q (q (q (w 0x294620d844e949f 0x294e38f82e30e2d 0xa2a52ac41b0891 0x60c0ed4a57846a) (w 0x1ee421d41db8312 0x296e240846e94b3 0x664526419d833a 0x295e1168a56949b)) (q (w 0x29761b3836f0eb5 0x297e38080cf0d49 0x298632f83dd0c25 0xcba531c7f90879) (w 0x4ea197c3f3126e 0x6940698a6591d6 0x29a6069828e94cf 0x1b8a535c2170521))) (q (q (w 0x11442244a6d85c6 0x29c60d3847494df 0xa2a539ca1b055d 0xcc23648e591ca) (w 0xd942074a7588de 0x29e6229848c94ef 0x14d41a84a7b83e2 0xa943fa4535876e)) (q (w 0x29f601880d68feb 0xfba3e8c1e50fa1 0xc2c3ed4a7f819a 0x11fc4d34a81862a) (w 0xe244b243218642 0x19bc177832105b2 0x15da190c41b0cf2 0x1745184965865a)))) (q (q (q (w 0x25e420d83869463 0x25944d386790cde 0x274a4bcc32105ea 0x28c40c08a45135a) (w 0x19c40d4802b0cca 0x259423a89a70392 0xc84187830d0612 0x15dc20d897913b6)) (q (w 0x280c4d68a448057 0x113c0c381a90346 0x15dc01587db0836 0x68e0ea8a028057) (w 0x106c015896508e9 0x1c3c1eb861e8057 0xc4e189845c861f 0xc861e883d70c55))) (q (q (w 0xc8431c83d30ef9 0x1d841ee86288643 0x25961ee86148ccb 0x1dba4bcc0d10271) (w 0x20ca332c3210cca 0xc344bb4a3190f6 0x86412849778782 0x29160d481de8433)) (q (w 0x782541c02b0d01 0x28c2542c18b030e 0x2a1e04d8823019e 0x2082544c2e31285) (w 0x2a2e146828f034a 0x207c2f981230ce9 0xa6408d88388be7 0x10861638420903f))))))))) (q (q (q (q (q (q (q (q (w 0xf241cc2c50271 0x26c419402d805a 0x17ce2f98a36807b 0x17a219fc2c3067d) (w 0x213449e45e9885a 0x25c61608970927b 0x17aa44ec84d1139 0x48435f45eb82b6)) (q (w 0x28de17a87da8d7f 0x10f2546c3270689 0x25e40804a8f85c6 0x2a4e08a86469523) (w 0x2a5622489db08b9 0x1a62544c3651511 0x1a660048a2710c6 0x3ea54bc4a3083d))) (q (q (w 0xcc0d64a99812a 0x58254dc46f08da 0x16ec22d4a9d8a4a 0x181c1b4875088b7) (w 0x16ee19387b486d3 0x2a7e3ca84530f45 0x2a863c884530f39 0x170a551c0071401)) (q (w 0x113a552c78f000e 0xcac2724a4f949e 0x2aa61d283c2954f 0x4fa555c09904a5) (w 0x17aa556c42d000e 0x1c09c45eb841a 0x14642a64aaf82b6 0x153622984c08a33)))) (q (q (q (w 0x13ba558c38b0949 0xfc2559c0bd0176 0xcb44c44ab5819a 0x2ae60b381e2956f) (w 0x23f255dc1ff0bd5 0xf0c1e3887f0616 0x2af60d287c291fb 0x2a5254ec5171539)) (q (w 0x5b41284abf8316 0x2b0e01983589583 0x94c12b816b0bd5 0x2b1e0b58a4e958b) (w 0x1a2564c2e30ce1 0x2143e5406985c6 0x2ab2565c26507ae 0xa32566ca5703b6))) (q (q (w 0x120c48e4acf8542 0xbc01988f88907 0x1e0c00385d695a3 0x1d54003869c95a7) (w 0x1d5c0af86e295ab 0x2b66022869c95af 0x2b6e263840d0ef5 0x2b7630780450eb9)) (q (w 0x2b7e26484c70e11 0x2b8604880810c51 0x1a922d9c15f0b65 0x20c3724ae3800e) (w 0x2b8a570cae10c3a 0x1c2cc4ae38ee6 0x57c3cb4ae58efe 0x23f41f74ae78dea))))) (q (q (q (q (w 0x22c2574c38b126e 0xbf40368393066a 0xee420684110032 0x1a3437f83d10776) (w 0x1e92575c6f90e06 0x1e9218ac30d062a 0x25da184c3090622 0x12a422088210652)) (q (w 0xcfc1d686a90f4a 0x23ac47c831505b2 0xc561c583ef126e 0x1a9219fc0910489) (w 0x1f4c2658777065a 0x132c3bb84cf09a2 0x20821d6c4c90ef6 0x1dec1c584a90e66))) (q (q (w 0xfb21d6c3ad0992 0x2b44196847309aa 0x1dec1d684418716 0xeb626587770992) (w 0xfcc26a802f08e5 0x1a94354c32d07da 0x19d23e9c4cb0eee 0x40c082807d01f6)) (q (w 0x156c2c982b3077a 0x10e40f885b70b6a 0x6a42098299014e 0x1004239846d0ca2) (w 0x1f1438c84d507d2 0xcb43e9837b0ef2 0x1ddc553875105c6 0x1d8435284350996)))) (q (q (q (w 0x79446547d3875a 0x156c2e282b314f6 0xa6421c85b70f72 0x19442098477020a) (w 0x32c23a84730cea 0x1f4c1f8802f01a2 0xcb4553875105c6 0x1f141d687610d4a)) (q (w 0x1df43bb87190ef2 0xa421d6c4350996 0x3540d58475152e 0x150412047d39312) (w 0x64c43c815f03e2 0xa3c37388690406 0x247438c8779094e 0x131c3bd84d109b2))) (q (q (w 0xfc43e987770bca 0xeb4380843501aa 0x29340c08ae28a83 0xa3c11781df03c6) (w 0x57c53948798522 0x232e38c86e710d2 0x107c2638a750eed 0x7c446549778ef6)) (q (w 0x1c644bb82130ef2 0x80c43c86cb09ae 0xcc14782910526 0x1c0421a85410062) (w 0x69c47443ad875a 0x130424a843a8a83 0x21e63ea88fb0d97 0x209421d84ad0e6d)))))) (q (q (q (q (q (w 0x1f5441d88fb0982 0x232e0d08a5a8e6f 0x1d421d6c3ad0d49 0x28cc3a84977943a) (w 0x296e0f882b2943b 0x1752103c207048d 0x1ea4391453d8a7a 0x84c25447a991e2)) (q (w 0x98446f868691e3 0x237e0aa89008d0f 0x8fa480c99d0e9d 0x18a43b0876f0cca) (w 0x1dac53d8716847f 0x29ce193874e933b 0x44454bc98d0ce5 0x9b44d24aed8206))) (q (q (w 0x13143eb82ae934b 0x44454b86288faf 0xdac2af4a978206 0x226c2608491092a) (w 0xabc2aa85570faa 0x1bfa2afc3db07b2 0x16ac0d381370992 0xdac23b856708de)) (q (w 0x155c44d8491091a 0x1da420987630e5a 0x2bc6061883295df 0x20c6339864f1062) (w 0xacc08181110236 0x157c1318aef15e7 0x1cb41ec83db0cca 0x1dbc22987610ec6)))) (q (q (q (w 0x1ff43a74af58ed6 0x1244246836508ee 0x1da420985571136 0x1d843b7876b08a6) (w 0x9b43148af30ffb 0x2bd43eb8af384c6 0x1d843b7876b08a6 0x193c57880fc95eb)) (q (w 0x40c088811b0ce6 0x2bde0d387f495e3 0x147e26482970a3d 0x11d414780311065) (w 0x9a428f86ff034e 0x2bbc57882b504d6 0x1a7c3b183d907b6 0xa4c3b087690826))) (q (q (w 0x1dac3b7845315ea 0xa2c2408aba95df 0x1bfc0d3846f03be 0x9ac42f82690a3e) (w 0x2bc41a382b50c0a 0x2bd41498aef0ffa 0x1a7c3b287630ec2 0x1dac22987690826)) (q (w 0x157c3eb4abb8ede 0x1cb43b08af30abf 0x1dbc3b584530ec6 0x19c00786b08faf) (w 0x20941228137004a 0x13e42a3887903b2 0x3e0af85cf0b8e 0x11dc358ca751065))))) (q (q (q (q (w 0x1b940078a7b10f3 0xad4090862915da 0x1a7c39687610ffa 0x1dac22987690826) (w 0x3e55d86c90ede 0x1ac426a89cb1065 0x9a428f87fd8dfe 0x1d8c3eb800f04d6)) (q (w 0x1da43b784130d3e 0xdac4ba840e801f 0x125409b85ab0ace 0x131426083d907b6) (w 0x15643ea889b106a 0x114c15885550aae 0x16b42788269052a 0x235437f84c9026e))) (q (q (w 0x7e4364876115e2 0x3c0f281f103ea 0x1dbc34f87630e5a 0x65a007c76b0ed2) (w 0x3c38b4137804a 0x65e44c8832801f 0x102615a84090989 0x193a28fca090ba9)) (q (w 0x44408d8673129e 0x1f5e15a85ab8206 0x24e426988731071 0x217c4cb891d0426) (w 0x13d43eb4abb84b6 0x65c3644aed891a 0x2bb4577c1e503e2 0x132c23086ff1576)))) (q (q (q (w 0x104c22987610e2e 0x3c20a876d0ede 0x4dc0ec400f8ed6 0x7f40ff8538826f) (w 0x2a5e0908a96882b 0x2582579c32d08e9 0x11dc53a496187b6 0x20b40b68abe95eb)) (q (w 0x440b24abf910a 0x104c55f416583b2 0x14e257cc00f0ece 0x8144d584f1036a) (w 0x5740b488250406 0x1db422884570892 0x1d8c39684c90abe 0x1dac3b384130d3e))) (q (q (w 0x105c2d686e50ede 0xad42a8884f001e 0x1d845788af910be 0xf6450b84b4836b) (w 0x2a5426284c102ba 0xa54278817508ae 0x213c3ea81b5052e 0x1d8c15a85510aaa)) (q (w 0x1dac3b384130d3e 0x1b943b08af10ede 0x17442d68af910be 0x6d600784170ac6) (w 0x90c2b1c01502c5 0xac42a8884f104a 0x7e45048295040a 0x105c2d68527036a))))))) (q (q (q (q (q (q (w 0x1dac007869f0ec6 0x1d8457881d50ede 0x132c57c885f0dca 0x203c53941b58dfe) (w 0xb6c0ec819308ea 0x104c224844702ba 0x1dac3b0800f0ece 0x1e9e0dc87a6840b)) (q (w 0x9ac0b2819509e1 0x11442af826904c6 0x1d8c39687df040a 0x1bfc3b787610d3e) (w 0x1dac0da86c903e2 0x105c2d685270ed2 0x20c4314480f801e 0x44408d82631063))) (q (q (w 0xacc15789a50206 0x1dbc3b0880f0aa2 0x1dac0da86c903e2 0x17142048490901f) (w 0x14bc3ef87d50aa2 0x2a540ae827d03b2 0x13c40ba826b08ae 0x16b44078297052a)) (q (w 0x104c34f8763082e 0x1dbc3b0800f0ece 0x6d436481f10dfe 0x6d637f84cb0ed6) (w 0x80c412815d0b79 0x135c2a8828b109e 0x1b9442f846f056a 0x1d9c2098abf034e)))) (q (q (q (w 0x1d842d5876f001e 0x157c22882048a5f 0x1dbc3b087630e5a 0x1da429786c90fbe) (w 0x2a52102c76b036a 0x4dc278815d02ea 0x22d4224455f8a56 0x4dc2af815d0452)) (q (w 0x26840ec452b8a56 0x14ac0e081b715da 0xad42aa87d5040a 0x1d9c209869f0ec6) (w 0x1d842d582790ede 0x1b2400784170b5a 0x1dac0da87690a5e 0xcb441042058fbe))) (q (q (w 0x64c26b84750516 0x98c13581650d62 0x104c39787df040a 0x105c2d685270ede) (w 0x1da429786c9001e 0x16344194205836a 0x105e1af83650e9e 0x1dac102852b897a)) (q (w 0x1d840da85ab0ede 0x235436442058ed2 0x1da410281e503e2 0x2392102c1b50ed6) (w 0x2094297c5390406 0x11240ae81690336 0x2bb442782f908a2 0x131c23085510eda))))) (q (q (q (q (w 0x2afc372885f056a 0x1d9c209872f0eca 0x6d42d5876f001e 0x157e3b582050ec2) (w 0x2aec0ae8a6f15d9 0x1184233876d03b2 0x1d9c20987df098e 0x8140da8761001e)) (q (w 0x3e2af86c90ed6 0x118655d84c70ed9 0x104c00785510fae 0x2bbc1028761036a) (w 0x20c2007c1b50ed6 0x40c088811b0242 0xa5c14a86d4836b 0x8160f882b3102a))) (q (q (w 0x119e2248a851529 0x11444108af50919 0x19ca2afc44904a2 0x63c2af46b180a6) (w 0x1c5a2afc449152a 0x694472400f801e 0xcec1ec83fa8dab 0x29dc2088299101f)) (q (w 0x156c41a82df0566 0x221c2e785cd0f56 0x1d3c1b284bd0922 0x69c18d86ff064e) (w 0x1cb423b846f08da 0x1d8457884530ec6 0x16f414b8aea85bf 0x20cc28b80f50042)))) (q (q (q (w 0x1f404a85250ce6 0x57412b862902c2 0x96c136826b0032 0xad42e5843b0446) (w 0x21643dc88350566 0x17142e6855b0a2a 0x1d8c16f848d0b9e 0x8f40ea800f0d3e)) (q (w 0x1d84578876f08a6 0x1f62418cabf0ece 0x2aec48e87d7095a 0x132c26386ff0eda) (w 0x114c3b088310ed2 0x1c5c3b78abf0ece 0x1eac2e084908fb3 0x1d9c193874f06ca))) (q (q (w 0x11dc236831b05be 0x155c44d8551110e 0x1da43b08af1056a 0x170620b848e85bf) (w 0x155c44d876905be 0xb7e3b08af1056a 0xdbc3028415032d 0x66c2978240882b)) (q (w 0x1d9c224815d02d2 0x1054248845108a6 0x131c37f876d05f2 0x213c44d82df0996) (w 0x2bc415a85510aae 0x1b943b7885f0ec2 0x1c5c39787650fb2 0x124421b87668337)))))) (q (q (q (q (q (w 0x5741b287ab0abe 0xc6c19381d90e9e 0x1cbc237846d0326 0x14e216fc8870fbe) (w 0x1d9c107855f02d6 0x1204267899d094e 0x13243b682df08ee 0x10563b787610e5e)) (q (w 0xb7e36482df0ec1 0xb7c297c4770b81 0x6d415985571136 0x1d9a16fc761047a) (w 0x53c0ae815f152a 0x29d40c981ad03b2 0x4f20d6c6c908de 0x1d9c22889d302a2))) (q (q (w 0x133c4ce848d094e 0x13243b681ad08ee 0x1b943b786c90dfe 0x252c01f86048abf) (w 0x1d3c332835f06de 0x11443d584c50922 0x11240c5819105b6 0x57c3b38a95089e)) (q (w 0x68418d81d902ba 0x11bc53a846d0326 0x221c3ef876f0ec2 0x226c2af803f8a5e) (w 0xabc2aa85570faa 0x1c5c16f86e510be 0x66c36487df0ec2 0xb7e07a86728343)))) (q (q (q (w 0x95c314807d012a 0x156c40a825b04da 0x10540ec85cf02ba 0x142c3b7827f04fa) (w 0x1d8411e81b50fbe 0xb6220ac6c90ffa 0xe243b3852f93b6 0x2094252815d02be)) (q (w 0x9ec23f84cf0eda 0x1d9437f81ad0992 0x6b63b786c90e5e 0x155c3ea889b007d) (w 0x217c0d687d70aaa 0x213c0d084150dca 0x66c36487170fbe 0xc9c4fc403f8ec2))) (q (q (w 0x8f40da852a8343 0x17a0d6c76f0ec2 0x11244e98181030a 0x123c3b3845106be) (w 0x1dbc364899d091a 0x40c091860510f2 0x17140d6885f102a 0x1b2438b803f0aa2)) (q (w 0xfe3b487610336 0x5740d6c07d122d 0x64c33981d901ea 0xa34145893f0172) (w 0x1db448e821309a6 0x142c26584c70dfe 0x148c0b244158fbe 0x6d420a452b89d2))))) (q (q (q (q (w 0x10563b086c9047a 0x18143e7838905b1 0x12b41b7874f094a 0xb6c26084910f56) (w 0x11244ed844f08a2 0x118c23281d902ba 0x131c3b6872f0eca 0x20cc4828698889f)) (q (w 0xd94223874f05de 0x2bb4247845106be 0x1dbc3648765089e 0x15543ea84c70eda) (w 0x1bfc3eb85571136 0x10ea223c7610996 0x113e3b3845302be 0x1054372885f088e))) (q (q (w 0x3c3ef88870f72 0x1dbc0cd86c90e2e 0x118437f4415807e 0x1d840da88150996) (w 0x2bc415a44478aa2 0x10542a8844704c6 0x1b243b0876f007e 0x16f201fc7170336)) (q (w 0x24943a7419b82da 0x2a7220ac35f06ca 0xacc134826b052e 0x12442e7855b056a) (w 0x10ec16d8019082a 0x106c3b384530b96 0x1a7c3b184c90eda 0x265a223caf1001e)))) (q (q (q (w 0x10ec151815d159a 0x1d9c20f84531026 0x111c37f81a70336 0x3c11e87610ede) (w 0x111e36487690f72 0x106c24884530ecd 0x1186264876d082e 0x157418d83271201)) (q (w 0x115423b86a11102 0x123c20783f907ee 0x2bdc20b864f0922 0x1d8c396841f086a) (w 0x1d843b784610dfe 0x157e1b28a0488c3 0x641cc83db06d6 0x10ec26084c50922))) (q (q (w 0x106c3b384530b96 0x1f5444d883508c2 0xad42aa85570ab2 0x1d843b7885f15e2) (w 0x3c3b186c9088e 0x1ee4443803f0e2e 0x106c22744478ed2 0x16fc3d38164889f)) (q (w 0xcec2b485670a4e 0x103c22b845507b2 0x20d4248848f0822 0x11862ab85591136) (w 0x4fc293c1ab10d9 0x105c23082b30526 0x107c26484350dfe 0x1da43b1872d0eda)))))))) (q (q (q (q (q (q (q (w 0x1d8411e81b50ede 0xb9c04a86b088c3 0x96c2b883db04ae 0x20d415a82050822) (w 0x12442e785cd0ab6 0x1a7c3b18415047e 0x1d8411e81b50ede 0xa8c439420585b6)) (q (w 0x9c4139813f000e 0x265c12d86b50cca 0x57410286ff0426 0x114c2e5843b0032) (w 0x6d4230841b0ece 0x1f7c0078765047a 0x1dbc3b087690f72 0xfd44e5813e8033))) (q (q (w 0x105c2d58769081e 0x1bfc3eb8559106a 0x1d843b4876d0992 0x64372885f089e) (w 0x1c5c00784470ede 0x3e3b487b9007e 0xacc1498873027d 0x14e20dac2130033)) (q (w 0x81613882730492 0x237c56681a5027d 0x10840b68997040a 0x592102c03f0bca) (w 0x115c22a83d9108a 0x1244208847908ca 0x156444d8835091e 0x1d8c39680190aae)))) (q (q (q (w 0x16ac3b785e5086a 0x1bfc109823d0ec2 0x6622f84210996 0xb7a0b2c44506b5) (w 0x1ed211fc0b901a6 0x18fc4248a270652 0x59448b807d047e 0x641af83650e9e)) (q (w 0x1d9410982050d92 0x10843ef850b0e5e 0x16ac01f845f0bca 0x1c5c00784cb0dfe) (w 0x148409f40198ec2 0x1114408813e82cb 0x15744cd874f02ca 0x118c22a83d90d42))) (q (q (w 0x123c248841108f2 0x179421a87630e5a 0x81626586ff08be 0x1d3c406844502c9) (w 0x117c2f2820506ca 0x132c37f876f0ec2 0x4fc06a869882cb 0x11344cd874f05de)) (q (w 0x764350815d0aba 0x1194228845507b2 0x1244208847908c6 0x1d943b1872d091e) (w 0x117c2f284350842 0x132c37f876f0ec2 0x27fa0b2c1650d92 0xd943a7813f01aa))))) (q (q (q (q (w 0x156444d883502ca 0x6442f82b50aae 0x1d8426586ff0b56 0x1f7c38b872f0eca) (w 0x3e01f800f110e 0x6648288c106b1 0x146a0b2c1b510bd 0x9ac54b82b3052e)) (q (w 0xdac204885f04d2 0x1d9c2298491091a 0x1d8c264876d0836 0x154401f87170d3e) (w 0x1d8400785d90b8a 0x4fa0dac7690ede 0xd7c1b2874f0b1a 0x6d437f85ab097a))) (q (q (w 0xfc38b87610ede 0x1bfa0dac769001e 0x1f5a102c1b50996 0x1d8410285ab02ca) (w 0x108400785510e2e 0x3e01f81b508be 0x20ca01fc33b08f9 0x7c43648769148a)) (q (w 0x59600781e50e2e 0x5920dac4c90ed9 0x65c37f41658996 0x7c436481e502ca) (w 0x1f4a007c717001e 0xca441c4165865a 0x3e007876a832f 0x782102c15d048d)))) (q (q (q (w 0x234271423f82d2 0xb7e29184e88493 0x1f8a173c4cb0ed1 0x21c124440986ca) (w 0x10562e884b48493 0x105e026804709d9 0x14ba0cac19503b1 0x19ca223c41b096e)) (q (w 0x40c4c6444d95c2 0x118620d8a4e889f 0x11e623a802f0689 0x111a23ec41b1359) (w 0xe6425a444788fe 0x9421ccc4c1098a 0x862117c22f046a 0x98c321421982ce))) (q (q (w 0x146e29d820a89db 0x1582291c1ef11a5 0x7f4456452f834a 0x1428380c08a77) (w 0xae415e83bc8183 0x15860f080a68a0f 0x16ae0f2815d03ae 0x1ae09a806b0a35)) (q (w 0x4d612f81f70569 0x146e048895b071d 0x2ca14fc519053d 0xd8c4a145198036) (w 0x29a16ec2dd079e 0xd943064363947a 0x90a2dfca5d0c06 0x14c3af453f8a7e)))))) (q (q (q (q (q (w 0x173602086108b83 0x1746130808511c1 0x1d6a302c61b0ccd 0x38430e469f80a6) (w 0x23d431040e19176 0x21430a461d9176 0x17f2358c3b315c2 0x1c09d46c98fda)) (q (w 0x1042fe46e582b6 0x11b416189f68ec3 0x1d9652c859a8ec7 0x9ac134829d028d) (w 0x1e9e0f888150566 0x1e2a3e7c22100d5 0x131c3ae47d3912e 0x98c2fc47d78eb2))) (q (q (w 0x14c33f47d98c22 0xcc23589b48fc7 0x1fb6263879e88d7 0x11ca3fec1f112f5) (w 0x4e4128480d865a 0x211626385d69063 0x1e0a42fc0530d39 0x131c3ce4879898e)) (q (w 0x16844ae48818f46 0x20dc40a45a194ee 0xfdc2b448ad94ee 0x14c33448b587f2) (w 0x14c37e48bb8dfa 0x234e1af87e69183 0x10ae2158427097d 0xcfa46ac1290d91)))) (q (q (q (w 0x239608882b510a6 0x17ae00385eb159d 0x20c247ac0d50d39 0x61412b48319042) (w 0x252e13989ec9203 0x1aa4adc8351245 0xe402d497b843e 0x26760ae8a4e80b7)) (q (w 0x1a024d0ca770de1 0x48c2f849a5898e 0x216403449b58236 0x57c54749ed910e) (w 0x98c1e884c493ef 0x10f60eb843c93ff 0x1d7a276c4ed0cbd 0x2a92502c6e304c6))) (q (q (w 0x16a2369c6d304c6 0xa9c3824a17800e 0x1c2d342a78552 0x27b41c983b68553) (w 0x17b424885c510b2 0xb8c1e8836508a6 0x289e0c281708bdb 0x1d8a480c9010169)) (q (w 0x22c223fc2d908fe 0x41c323437d86fa 0x22c626486f68ec7 0x1b92527c0c91081) (w 0x132c5694a59838a 0x132c3cd4a5d8e0a 0x1da2537cadf0e1a 0x1d62539c76d098e))))) (q (q (q (q (w 0x1e72547c6fd0996 0x15363c887990a9a 0x2a5e38784cb0f39 0x2a7633e84cb0cd1) (w 0x1bba3f1c7e30eb5 0x2aaa55dc6db0996 0x1a024ebc09913ae 0x41c4a24aab8992)) (q (w 0x19ec2f68682959b 0x1984336867f0ce6 0x48439145ed8ce2 0x42c3104acf8c6a) (w 0x48430a410b8222 0x1042f74aeb8222 0x248e2cd892295db 0x1e4a154c7870551))) (q (q (w 0xf743af4aef85c6 0x2bd60298af18c4e 0x10f24d2c9a50cf9 0x19ec2f682e308a6) (w 0x13243dc86810056 0x10442cd8a9d0996 0x19a4338867f06ca 0x1c3a015c6730d06)) (q (w 0x16fc208443d87ba 0x2bde229871e8bdb 0x1f3221ec43d0c3d 0x10342078af106ca) (w 0x2be602987148f9b 0x230257dc0530ead 0x132c3854afd8992 0x132c3c84aff8f32)))) (q (q (q (w 0x1fac3e64b018e0e 0xfb405c83f501ea 0x11141e34b0387e6 0x128c46683c4960b) (w 0x10d44a382f31432 0x2c1e1af8846928f 0xc4c2d88197108d 0xbcc50c89f3119a)) (q (w 0xf120cbca95086a 0xb9c37f431385e6 0x2336497870a85cf 0xf0c1e3830b07c9) (w 0x1ffe16187fe87cb 0x121e2438aa90975 0xd94208849d0b35 0x1ffe3ff835c893b))) (q (q (w 0xd1a497c3b9001d 0x4ec23a4a1983e6 0x285e32a8a169553 0x2c2616183291061) (w 0x2ba2585c03109c9 0x225e1c580d1112e 0x18623d4c1d50f51 0x10bc18a4b0d812a)) (q (w 0x1ac611e86b0862b 0x2a1a153c2a5054d 0x49c3564a878766 0x120e10684828d5b) (w 0xfa22dc42708b5 0x10cc223403f8852 0x2c3e20d84a4888f 0xd1a588c1c90dc9))))))) (q (q (q (q (q (q (w 0x1c3c2fd81f308a6 0xfc20f9c70b0e0e 0xeb43ba43479612 0x2b26564867a9627) (w 0x17ea58ac2db11a1 0x132430f4b178992 0x187a58dc6371633 0x129258ec6330996)) (q (w 0x1ab43524b1f858a 0x2c8e18786fe9643 0x1cb20c0c181155d 0xf5c31945078a0e) (w 0xf4438047698ed2 0xf443f746ff8dfe 0xb0416788288fdf 0x20a616d8914859f))) (q (q (w 0x86248aca610ca1 0x61c0cb421982a2 0x2b8a0c3c9f3141a 0x65e29c8aa507a2) (w 0x28fa4f9caab0cd1 0x1dea382c7050992 0x1c2a552c7010992 0x2c963cf8aab8992)) (q (w 0x1e843b583d10ef1 0x2ca6264870e964f 0x6d437f4b2b8f46 0x6d65528b2b07a2) (w 0x2cb63808a890df9 0x132c3ac8a890eed 0x1bfc3874a89965a 0x2a5c2658768965b)))) (q (q (q (w 0x132c3bb47699646 0x4ea597c7011647 0x43c48d4b3190e6 0x2cce2658700821f) (w 0xb3a59ac1990dc9 0x2c0a167c2cd058a 0x23e2581c38b065a 0x2b440ef4b37865a)) (q (w 0x2cee13686b49673 0x166442085a70c32 0x21041368618967b 0x42c575866a967f) (w 0x47e08f85fc9683 0x1f5440a8af70989 0x10442d2859d0ab6 0x2d0e090861895ef))) (q (q (w 0x40c07e80cf1496 0x244448b4b459682 0x113c33f49118426 0x2645184b478222) (w 0x2d2e19384e49693 0xfc25a6c6ad0b4d 0xcc48e8b4f89ba 0x257c14682910bca)) (q (w 0xa3c15185ea96a3 0x291e523829096a7 0x2d56152852f1081 0x28025abc24f03c5) (w 0x3541484b59921a 0x1c825aec1a516b7 0x28841968b5f898e 0x84c5a84b618e4a))))) (q (q (q (q (w 0x21045b0cb6116a3 0x2d7a5b1ca4b0136 0xddc1ab4b658356 0xfcc1f883bf10c6) (w 0x1c741b183778652 0x114c50c85fd0e26 0x210404f80d5014e 0x1c7c5b1862107ba)) (q (w 0xcb44f1847286c7 0x131c3908b651396 0xd8c42089110e4a 0x3f21b1c84101aa) (w 0xd8c0818b411496 0x278e5258a2886c7 0x2d822cbc59716bd 0x2d8604c884101aa))) (q (q (w 0x127438a8aa716bd 0x1c9438f84530e2e 0xf7c07280b296bf 0x2ce194884907e2) (w 0x2d4c139801b15f2 0x21045af8b65051e 0x17f45b087130e3a 0x1c9438f84531432)) (q (w 0x278c3358b611222 0x35442040e5814e 0x29a072c0e515f3 0x9cc28c47618ec2) (w 0x2d4c0cf85ea8a33 0x252c09589d68bd7 0xe142f582730036 0xf0c42080d50ec2)))) (q (q (q (w 0xf241e887170132 0x1c744f1866b01ca 0x20842cb87248037 0x191c152828d0426) (w 0x1c4c54c866b020e 0x293c32340e58206 0x4ae525866b020e 0x6e1b1801b01ca)) (q (w 0x1ad450c826d0bdd 0x9b457b40e588a6 0xd8e07286310c12 0x18dc24e8a230c4d) (w 0x114c35a826d0c52 0x288419487568b2f 0x9b457b83650c13 0x26c5a885970c62))) (q (q (w 0x165e00d80a70202 0xdda072c0e50f6d 0x14c31383778012 0x1ad4136862f0c2a) (w 0x14c1bb87568c53 0x394314877f0cf6 0x1382314c09f01cb 0x131c319476188ee)) (q (w 0xfd44e586328f6f 0x252e0f88875098e 0xa4c14781ab0f6d 0x1ad413686371296) (w 0x131c2c687908f6f 0x2bdc1af83650eae 0x1edc318879504da 0x29c2cb86291222)))))) (q (q (q (q (q (w 0x165e0538b3d0036 0x29c2cb80d51679 0x18a61ee8aec8b2f 0x14c578862f06ed) (w 0x26c314c6150c52 0x18c606a83dd0cca 0x2bd4176884905b1 0x18940808615070a)) (q (w 0xf141e183dd0c5e 0x18c406a83c90cca 0x29c2cb83dd0c32 0x2d044a7861285db) (w 0xbb4081811b0242 0xb8c4ac42ed8036 0xca453987d706ca 0x165e510831b065a))) (q (q (w 0x1896176809916a2 0x189433d80530c11 0x28a4053809916a2 0x256c299460985da) (w 0x64c01981d907e2 0x275c19283de8a67 0xbdc1fa838507e2 0x1fd414980b310ea)) (q (w 0x289c0a98533051e 0x165c12b815d02e2 0x29c0f886b504b6 0xbb430489110012) (w 0x1a5c29941718036 0xfd44e587908a67 0xa3c1498875098e 0x1e542f582730a66)))) (q (q (q (w 0x182448881710efe 0xbb4053801b03e2 0x1ad412d883082e3 0x6c0b888eb0b32) (w 0x14ce06a8171814e 0x1e9c206839d0acd 0x1f542a8859b0fd2 0x143c285836b06da)) (q (w 0x21122cbc0f51056 0x168c24e869d1696 0x1f44888a3110f6 0x15dc2d484530b2e) (w 0x16642b7812f0a9e 0x2e429980d3019a 0x4be053801b02e2 0x288402983290e9d))) (q (q (w 0x26404a8b510ce6 0x127643c878a82e3 0x218c139801f13ad 0xe14200849d0bd6) (w 0x6ac510898907e2 0x29ca00fc0090066 0x4b2299ca21065a 0x4b613989010a32)) (q (w 0x17ac218880d0939 0xf0c1c2807b025a 0x7c14887f50a66 0x29c0b889110202) (w 0x4bc1e883c905da 0x1ee04c8832803f 0xbb400f812d9462 0x4b200fc12f07a2))))) (q (q (q (w 0x4bc1e8801f01aa 0x84c4d2401f85da 0xa3c14680b10356 0x2a6431d866f054a) (w 0x44408d810305da 0x18ea096c01b003e 0x15da097c0cf0192 0x3142d44171812a)) (q (w 0x4b4097857705db 0x6c00f811b0222 0x7e26387988037 0x2d443cf8a21065a) (w 0x18341bb869e825b 0x4b404d867f0082 0x7a096c787014e 0x272c3cc412f8356))) (q (q (w 0xa4c35f84c707ea 0x24443cf812f051e 0x6c3918635025a 0x2884194869e825b) (w 0x2545a8867f0a33 0x1a7a299c0a70132 0x24097828f0166 0x146412b8a270f3e)) (q (w 0x17ac13980a71222 0x14cc080867f0f0e 0xaca059c01b025a 0x2cc2d3412d8a5a) (w 0x3542d340b38036 0x6e00d80b3025f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(3,1026919682631073931),(5,9664806928),(7,1753174),(11,846849518089030855946956030024),(12,936862534497353867),(13,8486344547653703901281),(15,15704416368),(21,4340945742698523267503064577474590),(22,111611974123661),(30,824246153117778006),(31,32947139713123221101887532),(45,7674566196924947456136),(52,465561775529117575319551556915063255744546),(53,282270278373146871828672757766),(61,824242854582894678),(83,1425454),(88,873801694353506442),(96,163425615864559321056148537350),(111,212523165492200682788326650029407069528578917757329434),(112,100065759207481),(113,13577348635934461657136),(114,172126073502307271535966722137882379931625110894927904),(121,240186967199489090452979965979),(124,720663362091008139),(133,83569393541151),(135,12987016787981636984849),(143,648571676950536217),(149,842258348979519521),(150,19647258394225192691089440),(151,12550627440),(154,11806208971389213605905),(155,747805852612901954708832616486),(156,13020487818),(157,13020520586),(158,102266796671155),(159,1859722),(163,14905419600110310195234),(164,13020504202),(165,13020536970),(166,13020602506),(173,107214464712872),(176,10846928735012546469894),(177,10847144907794660253702),(178,129208052834443),(183,100067236446375),(184,824242854582894622),(185,126456052383911),(189,12215115830),(192,1026919682966651047),(195,127008761372879),(202,11142099159290017587238),(203,963869287847886937),(205,1058472918575931567),(206,129207784300717),(208,8670987641971212140682),(209,1040455772025569327),(214,1094477526070509591),(215,1053937981860438154),(216,1053944579131490442),(217,1053944579064422538),(218,133055269781593),(222,1058448728716075162),(223,1094503914618151051),(237,101716571013289),(249,569508638434986197484831105056),(258,1396207697397170198),(259,11437247068317056942099),(261,11289920815357093109778),(266,130307833036972),(267,133053122248883),(268,8929061902373466005673),(274,1094503917571096746),(279,103916131229862),(281,1094498968694898870),(284,126458200129735),(287,127005405601961),(292,117570471175457090184601610),(307,11806208973589042167833),(314,12416630957),(335,247606446115881701997610811420),(339,103915124400186),(340,98967590600816),(357,14794739153262386675778),(359,14430003383),(366,3579060206902842753046),(367,10884029392041627942946),(370,14564376781),(371,128657223270486),(372,12027736546106405347334),(373,12027736550504451858438),(374,842260551895695388),(378,117661570236615),(379,1035946125889749142),(380,133605830910133),(388,133605092892873),(391,837753099548024890),(393,1040450275608486038),(394,133606300901530),(398,1486246156249423882),(400,10201276503),(407,1053957775351300234),(409,13245271208861257801798),(412,927841585306673206),(414,1040456872678252694),(415,11437373169657520111647),(418,1026934528051527834),(419,990905729824514202),(421,15906521293),(425,1094493471136932041),(432,1026936177184751770),(433,38218388161639391889522812873825706016),(436,927820695659610193),(440,2028478670243140771177216585777168),(442,8412670175645416308881),(443,68916704750315353461104779),(444,14295900304),(446,156546505898354161178027518096747805097990),(449,1522279351851835410),(451,133605831139541),(454,133055269994707),(455,10551929453568162258970),(460,113652751966364216383176756),(461,1058448728715903115),(464,1094503917571219669),(465,133055739773139),(468,129207180632271),(470,843872),(471,120960373612683),(472,100949475365906288218857546),(495,8412692696941886718105),(497,103916332564659),(498,968390482211307670),(501,116012437069979),(509,30226576963107594317611036),(514,1026942224498704541),(515,12550660119),(516,299615645461932311582263738393),(522,1801504180029521972),(523,14942159963120948469778),(524,8412710711340798976150),(526,194621410746467),(527,16242229475),(528,16242262243),(533,206716307021912),(542,837753100084912186),(544,133606435119243),(547,74055672636498179599646886),(550,7896026205551489368087),(551,100615985504289),(556,2271889873848535090615370251567138),(557,297137347494716228791800496162),(558,15638003880),(560,8966176092743230144678),(563,127008761045158),(565,130305953980587),(572,71032804635584404366311563),(573,1661881594719895584),(574,1094503917570941109),(575,71032804635587153480974530),(577,8966135536155247419546),(579,1103514964042612886),(581,1661885444017373222),(589,93696068076206599713513494),(590,16242262245),(592,16443400371),(602,1675403390463148084),(605,134706416484532),(606,1020099166546597742856454406176),(614,217710953578554),(625,14351864145614343323654),(626,126458200187082),(627,14499438098204019736582),(628,14315123789751604543522),(629,2312442300355490579888528234397714),(630,819740898450939932),(631,15089733908562725388294),(632,15089887040847405711394),(633,279805884750272098667825020966),(634,3023169),(635,2810167),(636,3547439),(637,134706483552362),(639,3350805),(640,3449113),(641,3514649),(642,3547417),(643,188030850195478),(644,3416349),(645,3383583),(649,1292563883072208918),(650,3547423),(651,14499591230488700059682),(653,26296202859679909463449626),(654,14499591248083033849922),(655,112736502093620529255030818),(656,102816082608267),(657,96718529974000387191210001),(659,129205234262155),(660,11031603344631304355874),(661,411078048925814595148352666896638757109794),(663,846779546028187787),(664,3481903),(666,26599578134329822517215302),(667,3186995),(668,963869287847886934),(669,102816082665617),(670,3055923),(671,1589801458478759958),(672,129205167055017),(675,3547447),(677,3383611),(678,13873005512194010202168),(679,1130563),(685,3547457),(686,3187015),(687,18777373921608664497711995048570707974),(688,11812519982),(689,10847144907794660253719),(690,3318087),(691,14942313105852063088706),(692,15052993570294320398402),(693,1089973926376063130),(697,3187019),(699,10604331038),(701,29319845686869884500394006),(703,3481935),(704,3514703),(707,134702725243050),(708,3187027),(710,129206576603275),(711,3449175),(713,3514711),(715,741812407827351583786470832701467325308099484462560264214),(716,15436169318),(720,34156139369260889183739936),(721,16241475698),(723,1130608),(724,10470113308),(725,401447),(727,3023207),(728,1040450275608510671),(729,31435871654542306642878486),(732,120959836577951),(733,15772278985),(734,129205167055014),(735,113259362132049),(736,113257751109663),(737,1130616),(740,289712427268365160154757873716),(741,13208413754460270772294),(742,79172890648607),(744,26296534923593984359268377),(747,15704604778),(749,36574286124867380446691360),(750,1876106),(751,29319845722928921511723030),(754,15705358563),(755,4316799350066922192914),(756,1090000867430719627),(757,8412557571358463312011),(758,12987435648586110140448),(761,10604380193),(762,11806208973589243494429),(763,819708463931842614),(768,1053937981860438171),(770,927841589400092719),(780,10201677848),(781,927841582420713503),(782,10201014327),(788,292669090928791289043370443765837029826584),(799,8633918497494601515146),(817,1445717610041311280),(818,14362542169),(834,34156139369260888915304480),(835,279794095952431733781381193750),(837,12214943798),(839,12483379258),(841,10671538240),(842,34156139261156903793066016),(844,1094500067199631499),(846,13825556558),(847,113257214238751),(848,14315123807345938333762),(850,1130592),(852,15772303499),(853,133605831123122),(854,87421711687819),(856,711652309847171095),(858,299615645461891771489036132384),(859,1062978718233125003),(861,127000640020519),(862,12987052816778589241376),(863,4464548965583463874585),(866,117269494144196338226946082),(867,115462278439071),(868,113259361861679),(869,931039112868091513011654033446),(870,13892198471),(871,851283146058317978),(872,102816485294234),(873,6715425585332478287929),(874,842270998598623371),(882,1026919682631098536),(895,963872582959571002),(898,1089973376486047912),(923,8539496118570289373311757392994342),(944,134155184078957),(945,702614872478982175),(946,1589827849979445286),(948,1053959973032362073),(978,133605160050886),(980,9664077871),(981,12322934001327489499206),(982,196819561537603),(983,196819561537571),(984,1026942225639678146),(985,15772278865),(986,13893189833),(988,3383655),(989,2941249),(990,1445712111812001830),(991,19647258394216945615585302),(992,1445673074652561430),(993,127005875364010),(994,126451421356128),(995,126454038577241),(996,69518842983037269615321177),(997,36573843362457421347078166),(998,12987435652984156684320),(999,289712426013869455805281026054),(1000,1950155949793017888),(1001,15369650290),(1002,3449209),(1003,133056612122702),(1004,819734301381173264),(1005,1094503917638443206),(1006,878304192523108507),(1007,3383599),(1008,3088671),(1009,113260301778991),(1010,36574286124865180886564896),(1011,12986944725439260139551),(1012,13872496542763753201752),(1013,2892063),(1014,16241262699),(1015,127243907148985244444270679),(1016,299615645646426784365235789894),(1017,36573843430029008950460454),(1018,12550750365),(1019,120960171851915),(1020,3481959),(1021,11142297321521979711530),(1022,111225344855148633803726895),(1023,1026940026280861894),(1024,129207381934287),(1025,15839617219),(1026,1058472920455176331),(1027,100617260548153),(1028,1040456873416392902),(1029,133605428486346),(1030,129758144053387),(1031,2454441463197140911797272880627740),(1032,13893157003),(1033,1094478076094898346),(1034,11806425149669892284448),(1035,702623118883528763),(1036,13960339527),(1037,101167352135703),(1038,1040440377856114857),(1039,29319845686888028321480733),(1040,13020586122),(1041,118209782210714),(1042,11437526296992653131814),(1043,1058449279075868826),(1044,118761684787223),(1045,29319698112917294823981078),(1046,1044962122311065775),(1047,103366643826845),(1048,106664977424522),(1049,14362427478),(1050,3514721),(1051,2892097),(1052,14161338506),(1053,3449143),(1054,1094478076094898315),(1055,10537361466),(1056,1130560),(1057,837756952402681914),(1059,1040449725382910154),(1061,127008023109834),(1062,1802435),(1063,3383607),(1064,36574286084320138514333728),(1065,2629943),(1066,2810143),(1067,26599578080272879938953242),(1068,3383639),(1069,3088727),(1070,2547999),(1071,113258959069215),(1072,1040432131183337622),(1073,125359158264002),(1074,117659958714422),(1075,2892119),(1076,12214599737),(1077,102815075917963),(1078,103366643761291),(1079,133606032556210),(1080,16309330098),(1081,103366643826827),(1082,29319845722916825407553568),(1083,12550660246),(1085,118209782136970),(1086,102815008735371),(1087,14430003350),(1088,16242262136),(1089,1094504467595583658),(1090,127005875372207),(1091,3383631),(1092,1508759207657734176),(1093,116012369535057),(1094,2941271),(1095,8486340029205837258813),(1096,8929061886975671803965),(1097,13208413754460270542886),(1098,11678072878),(1099,1094492917622554763),(1100,102816149790859),(1101,3481969),(1102,73148646153821141134328012),(1103,126456052441258),(1104,6494024117452704669832),(1105,716158662750707862),(1106,968361341596418201),(1107,8412683687543608770754),(1108,1544801199621603384),(1109,102816753819802),(1110,279803768724178326555694850080),(1111,12550668447),(1112,12483190848),(1113,2028404384168011861222355525255174),(1114,123314123386407213708361757),(1115,13872496542762679066649),(1116,96720965453179301778620448),(1117,927843788423381039),(1118,1058472368484507787),(1119,120960373448863),(1120,927843781712404511),(1121,12654903332112488210463),(1122,13872496542762075086873),(1123,10671570967),(1124,13208332681418425950255),(1125,129207784399021),(1126,118211661480048),(1127,129207784136843),(1128,15772278982),(1129,12987449133545864831007),(1130,7600783725329784504367),(1131,711635265403674654),(1132,13086695479),(1133,1026936177319018690),(1134,129207783759947),(1135,12416557208),(1136,19647258430258388293386262),(1137,130303873360042),(1138,240186664156269352916145717279),(1139,12685009069),(1140,11745444009),(1141,1597594),(1142,129206710821018),(1143,95667175825457),(1144,1099011913835569335),(1145,3023191),(1146,113262248288334),(1147,127007553347785),(1148,133605092835482),(1149,3449191),(1150,8412710711340798935190),(1151,1044962122311000233),(1153,13872496542762007986201),(1154,114363102093451),(1155,1693488158186733624),(1156,129204361674891),(1157,133605495554226),(1158,1695939),(1159,126456253759655),(1161,10738720907),(1162,85772108242972),(1163,1094477526070509718),(1164,1094477526070542490),(1165,12987016787981636993041),(1166,1099011914909311159),(1167,133605160050838),(1168,15772262554),(1169,1855604549021794336),(1170,129206576603334),(1171,118211594494102),(1172,1400655221998616608),(1173,19647110851799450076315670),(1174,36574175471422335722389542),(1175,1540348726211133462),(1176,26599578134303431016529942),(1177,29319845722916825340444701),(1178,36574286156395326617550880),(1179,14094540954),(1180,1094498968359362743),(1181,127007620407462),(1182,1053963273178300620),(1183,103366643826847),(1184,1544788004408262688),(1185,29319698144468883111936022),(1186,10551803340134145040406),(1187,8966158069548157657238),(1188,15772434637),(1190,87421443293329),(1192,10738720925),(1193,10671595665),(1194,118208171548817),(1195,1040428282691272873),(1196,29319698112943136233275424),(1198,13577312604388730871887),(1199,8966176068551893532811),(1200,12987052816778052313120),(1201,126455716888743),(1202,5829855740962542395422),(1203,8744783628215627874498),(1204,129207381516427),(1205,86446313615642172389064735),(1206,10671570977),(1207,936862534161621046),(1208,8523422699330979029146),(1209,34156139369260889183813712),(1210,500915750973232424705161973518060919259202),(1211,113259362123823),(1212,106663836377243),(1213,282270278483854357868694290438),(1214,571996609764109550677930729494),(1215,6899906538517858304151),(1216,1661876646850478150),(1217,2292179711696996176202508521848911),(1218,1094498968359354550),(1219,1053944579131490459),(1221,11437373169657520209951),(1222,100616052662425),(1223,133605831139506),(1224,36573843362462369485094944),(1225,10552235715936553009183),(1226,34155991687204313848217632),(1227,1094477526137757862),(1228,1589819052812550214),(1229,827042477460455760500823244872),(1230,1040455773099507751),(1231,127558852821031),(1232,106392187177829944342790176),(1233,2744641),(1234,133056611729438),(1235,1094504467595583690),(1236,55497419007051623021921723318199173186),(1237,133605830860978),(1238,133605830877365),(1239,87421711761553),(1240,8296332496021207130562548075782162),(1241,103375628089503363965288518),(1242,702640713217089569),(1243,129207381475467),(1244,129207381500043),(1245,8929066404873044705419),(1246,100957481266335730660638790),(1247,11745443889),(1248,11806704430571753766944),(1249,14352192925980401221638),(1250,8523422704279318225090),(1251,1094492920508293259),(1252,1094493471136735385),(1253,129207381745803),(1254,129207448977578),(1255,1058456975657222283),(1256,129205167014027),(1257,8560329705972183711912),(1258,6775144348107096136484854834585618),(1260,8966113030801762697370),(1261,127008761258150),(1262,1089973376687325334),(1263,121508585685146),(1264,1441253589946597408),(1266,1089992070465749194),(1267,8929070911221921120426),(1268,15772287183),(1269,127008761233513),(1270,68623707732133345900019043124610875426),(1271,1040432681274695830),(1272,1094478076094898330),(1273,133053390503966),(1274,1062970472500002995),(1275,108202698242195238399959087),(1276,8670987639222433071242),(1277,127007486197961),(1278,129208120172751),(1279,113643491624268673533354039),(1280,13020553354),(1281,1040455772025569454),(1282,927841584031473721),(1283,10671579232),(1284,123616834470152191827386402),(1285,1040450824424702118),(1286,1040455773166624934),(1287,69823878766432928203858114),(1288,8523413693780991590574),(1289,1017927326648844394),(1290,8929260061856581927062),(1291,810742502202245148),(1292,34155991763778151293124625),(1293,1445686270402904102),(1294,113260301647919),(1295,13557293213),(1296,8929188013058905292939),(1298,1035927976296177703),(1299,126455515504777),(1301,74051170959814380025741344),(1302,79172354039855),(1303,113259362254895),(1304,100615381401686),(1305,86867861692463),(1306,12617969311018801094687),(1307,73450914556265487358607560),(1308,125904685228079),(1309,927803650880184367),(1310,113260301385775),(1311,1089970077414260850),(1312,102816283967647),(1313,846779545692659851),(1314,129204428857483),(1315,842270998598467648),(1316,98967590600768),(1318,102816082665626),(1320,1094503917571063974),(1321,1035945567341568064),(1322,1094503917638443174),(1323,102816753819818),(1324,1026919682966642856),(1325,11806425149670160719904),(1326,1053944579467083944),(1327,87421577068602),(1328,702645111263797276),(1329,1914087023149891622),(1330,11476877450),(1331,102816082649247),(1332,103366643761311),(1333,8929066404873380380826),(1334,7600878270131204579382),(1335,16242262202),(1336,1058470170803527855),(1337,133056612188246),(1338,129758144512139),(1339,12987016787981905813536),(1340,13577348635934797389872),(1341,111225640025577860217970735),(1342,914332989542072475),(1343,120960373448861),(1344,1094503917571219657),(1345,1058472916629209118),(1346,15637799081),(1347,118210050842783),(1348,4746593934769896496036976192126998),(1349,873801694353678490),(1350,1058471270650757274),(1351,128656686399566),(1352,106663836377238),(1353,702614872478982169),(1354,127008760987814),(1355,15704998008),(1356,824246703410593945),(1357,8707921672960638042284),(1358,128655343992862),(1359,1089997561312190569),(1360,1053968764226060393),(1361,8412589094907057373352),(1362,16241868896),(1363,1058472370632253579),(1364,1058470170803585162),(1365,12483190896),(1366,124806650757288),(1367,1026919682631073959),(1368,134156727894231),(1369,123615100178952994481725446),(1370,120959836577949),(1371,129206710657163),(1372,100617059385513),(1373,128655344189494),(1374,1040434330542137483),(1375,127008761110703),(1376,1040432681274720431),(1377,114363102224523),(1378,69823878640316744065187990),(1379,8523413693231168676009),(1380,8486430102296889712670),(1381,4464580488031405129753),(1382,10551974491763392094230),(1383,83570400698401),(1384,133605092581515),(1385,1053941280395296874),(1386,927840490828922958),(1387,8486430115490425069607),(1388,113258959069201),(1389,12987597757831394820128),(1390,1089984369185931311),(1391,15704998003),(1392,963870386016215063),(1393,98967590600800),(1394,1035926881885814886),(1395,1035927977906790439),(1396,1094500068206264470),(1397,711652310518341665),(1399,1035889492785487943),(1400,927825092632322126),(1401,129207784259723),(1403,4665253824485124728358718654504992),(1404,12550627392),(1405,1035941170838364191),(1406,927843785537609759),(1407,15704998000),(1408,128658297012326),(1409,40380067270600159962862690753558339606),(1410,8523418197380820164758),(1411,1040449725315760209),(1412,113813078081719),(1413,1035945575932190859),(1414,824246153117777944),(1415,1099011915513651410),(1416,1067478468093370536),(1417,1884256),(1418,15772278855),(1419,102264246001680),(1420,102264782872600),(1421,133053390454808),(1422,128655343943704),(1423,134156727894211),(1424,87421711687776),(1425,15704260667),(1426,16241868912),(1427,14362214489),(1428,12483231859),(1429,16241868920),(1430,117660227149882),(1431,15704997984),(1432,873801694353703083),(1433,12483125344),(1434,8412557569709665771688),(1435,1094503916496961675),(1436,1094492918763610251),(1437,299615645461891771488432029721),(1439,83572145725497),(1440,86871619936289),(1441,684623016172724257),(1442,102814538539041),(1443,6752197443299844825121),(1444,968374535467384918),(1445,129208053055695),(1446,87421711687792),(1447,134703731941530),(1448,8966153550553756680331),(1450,102816082534464),(1451,824257149844930711),(1452,13892968586),(1453,102816283967627),(1454,102816284008587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c541b28a531285 0x1bdc2658721154e 0x2ce04d800f00fa 0x26da28cc4c90f29) (w 0x184c4998b1d07ea 0x7c435a826d0c3e 0xfd44db8b008a5b 0x14b438386571266)) (q (w 0x2cc0f883630d5a 0x6c053809b0cca 0x17f41bb8a3c8167 0x188422983dd1432) (w 0x18a21b1c71d0e3e 0x27c1b180e507ba 0x2a72059c0a70166 0x177a015c02b154e))) (q (q (w 0xfcc1f8837b07ea 0x2c041e88a8881cb 0xf44072832d0652 0x1f40598099001e) (w 0x11ec24840b38036 0x2ba45538a3c86c7 0x132c26487210e4a 0x3a1bbc6f70e3a)) (q (w 0xb6c47c840d1332 0xd5c537837b07ea 0xca42c683f307e2 0x1004499864c86af) (w 0x1d6419683f107ea 0xd941ab86fd0996 0x114c0f8836306be 0xf0c1c58a1486af)))) (q (q (q (w 0xf241e8800f08f7 0x21d21abc0a706ae 0x14b61fa8401111e 0x14b41f8832915f5) (w 0xe2c28c453383e2 0xf241e8800f0786 0xd5c383867b0a66 0x29c059810106ee)) (q (w 0x47c31040b38036 0xd5e2658720823f 0x191c20083f1065a 0x1bdc4b6866b020e) (w 0xfc41968a9c86ef 0x44407e863b0802 0x2cc08183770236 0xdde42080b38036))) (q (q (w 0x394265832715a5 0x1a740a4814b029a 0x23ac03e807b0d1e 0x208409c82548a33) (w 0x23ac59f85190a67 0x1ad41b1825b06ca 0x1466053845303e2 0x53403d8ae90e09)) (q (w 0x18642ee81490296 0xf441ee800f059e 0x2cc00d85990a32 0x5c407d451986ee) (w 0x4840b8c6190aee 0xddc28c81030222 0x163438a40b38166 0x9ba1bbc35f06ca))))) (q (q (q (q (w 0x145c20b854900fe 0x89c0f681e9028e 0x24d457b83631056 0x1a4438d871106ee) (w 0x18820f4c71f08a6 0xf441ee800f1392 0x34433581e90792 0x132c26487210e4a)) (q (w 0x1bdc05c80a7047a 0xf441e1800e83d3 0x7a442041ed8792 0x25408a862083d3) (w 0x40c06180ff0c8e 0x41c0658646822b 0x7a60f481150cd6 0x2102113c7630cd5))) (q (q (w 0x165c30941e983d2 0x18b430b86230c2a 0xfb2137c6b504da 0x3d41bd850b1246) (w 0x264007802b1262 0x182a015c07d04de 0x7cc30184cb13d2 0x258c513805c83e7)) (q (w 0xfb4251825480bb 0x1d643ae83f508ea 0x193426584c91266 0x7cc02e83590dfa) (w 0x96c1af83650056 0x114c35a8a1906c6 0xa401881f10172 0x7a406580d1005e)))) (q (q (q (w 0xae05980a70036 0x1e541c58aa715f5 0x19ec29684c907da 0x7c401587071602) (w 0x6c0f480d10062 0x236a015c0b3014e 0x2c74581838b06a6 0x26431786151636)) (q (w 0x3c23d800900fa 0xac1e483d107ba 0x6c059803101a2 0x24c41bd88008057) (w 0x132c03d84010bae 0x186434e80d70aee 0x2e403e8b0d0d1e 0x2c4a6861880bb))) (q (q (w 0x1004426853283e7 0xd9402e81f301ae 0x28641b1825b04da 0x16640f884530d6a) (w 0xf443d405d814e 0x1ee03d8618807b 0x7ce34784c90b45 0x3c03d81ed0716)) (q (w 0xac02e83d107ba 0xae00d80b303d2 0x17606180950c25 0x3fa03dc0cb0c75) (w 0x16a202ec07b00ba 0x48402e8577018e 0xac081811b0222 0xae00d80b303d2)))))) (q (q (q (q (q (w 0xedc55382e30eb5 0xfd4206859b10b2 0xfc40078b2706f6 0x1e7c19688f907e6) (w 0x1c2c26584c90f32 0x17601587930036 0x2a9c18488cd11b5 0x1e64004878713d2)) (q (w 0x1c2c264879f0996 0x34433f869f00f7 0xac053805d0062 0x13441f7401b8036) (w 0x169a059c4a900bb 0x19fa00dc02b0036 0x44432d860d169a 0x1c8c00d811b0246))) (q (q (w 0xcb4072401b8056 0x7a60d2897e8057 0xcb41948a891601 0x19940f4800f01ca) (w 0x404411807d012a 0x10c42f541e98036 0x6942de846f02ce 0x9be55c85ea84ab)) (q (w 0x84c20f8255093a 0xe621bbc1a50522 0xac415a82290a3e 0x95c249825b0982) (w 0x172c0ae842513ba 0xf0e22987af1126 0xcb41f881a91399 0x1bdc2658721082f)))) (q (q (q (w 0xcb41948a88884b 0x105c54e447b81ca 0x10ec20e8a788983 0x14942d6816103ea) (w 0x13bc135826909d2 0x1fa426284e309ce 0x1f543d687af0856 0x167c2ce87b91136)) (q (w 0x2a3a0b0c4530b36 0xfd41f8832d0652 0x9ae208840d06ca 0x11ec047808902c1) (w 0x2c7220ec26b0042 0xf7a23dcb1b0882 0x1254537878b1242 0xf141e3843b0716))) (q (q (w 0xf0c12b82db02ba 0x1074007847b0132 0x1fa4262825b04da 0x240ea823d08a6) (w 0x166c3dc85a50ab6 0x9ae135859d0faa 0x130413584171601 0x6a4579426b884a)) (q (w 0xe2c20f8a6f0787 0x3c23d809903da 0xddc13583d107ba 0x1d5a0f4c01b03d2) (w 0x7b61af8365120a 0xdec1e889830e29 0x1104354871709ca 0x1c84392847308ee))))) (q (q (q (q (w 0x35437b84cb0992 0x9ae229802f0062 0x29740b081fd0bd9 0x2a244d6808f0112) (w 0x8f42f28a9d14de 0x122c246408f83aa 0x11cc23a84770826 0x7940ae8167011e)) (q (w 0x3c0ef81e309ca 0x1ee425e408f88a6 0x241416d835f1126 0xbda0b0c03106ba) (w 0x29bc1c5898f049e 0x110420f43778bca 0x5740b0837708ea 0xc40ef81e303ca))) (q (q (w 0x6c06a826b005e 0xf44047416183d2 0x9ac0688161001e 0x35401780310042) (w 0x1a52047c01b03d2 0x77c23b888f03ca 0x2c040f684730196 0xbc06a808f0e3e)) (q (w 0x23e00d81e90062 0xa420b0cb490c31 0x7a647588210276 0x4ec25384cf08dd) (w 0x23ac2eb85a31042 0x4fc34784cb0992 0x534052827683db 0xb3c0b088310292)))) (q (q (q (w 0x7a40f641618766 0x1c84263872483d3 0x18cc263863683db 0x1a1446e895884d7) (w 0x1bf2167c36505c6 0x23c0f443778992 0x4e40d68930883b 0x4fc49c82c506f6)) (q (w 0x11d419388f4835b 0x131c2eb81a7059e 0x34c2bb81ad0b46 0x4fc05c883307a2) (w 0xb1441041ad88a6 0x1a7427d84a5094e 0x13242eb85a3059e 0x6b41e8868f0996))) (q (q (w 0x166422981611066 0x6c047841d027e 0x46c088863a811f 0x4440b84161844e) (w 0x5841528b550a5e 0x40c5a2844f014a 0x1c54088867082e3 0x89e20083ee835b)) (q (w 0xb3e38f81110cf5 0x30c08d81210c25 0x15da061c44f022a 0x107609581158222) (w 0x2d0a08ac1151081 0x3f40618841089e 0x44426040c38206 0x5c60f48171084a))))))) (q (q (q (q (q (q (w 0x5840b880cb0229 0x30e00d808f0186 0x107c3cf8255003d 0x7e0d282910426) (w 0x1c2c26584170f31 0x30c00d85a7003e 0xacc17187bc803f 0x1d6c0ae84130532)) (q (w 0x11d432d876b03ca 0x11040ef807b03c6 0x1e4c018802f0196 0x132c3cc84c90f3e) (w 0x7c09785a70e16 0x6e06187230036 0x1c8c00d8b47159d 0x8c4076401b8186))) (q (q (w 0x131c196879c803f 0x1ee5a887a31442 0x7940f88a450db1 0x2a9c3af8365103e) (w 0xfc41fa84010cbe 0x1ec3878a97065a 0x6c3d085c30e4e 0x131c0b2879c80f7)) (q (w 0x30e19488f90f46 0xa3c10981ab1101 0x131c3d140ed851a 0x272c1f7879d0716) (w 0x7c444c86d882cb 0x16942ad82b303ca 0xa4c0b283f514ee 0x30e061875f01da)))) (q (q (q (w 0x30c54b8b371655 0x1c9c3d0807b0b86 0x3542e1407b8036 0xaca061c07b0036) (w 0x5740f2843f0f76 0x11d40f181df0826 0x1d7c17180530db2 0x3b63cb876f154e)) (q (w 0x27a403e80991605 0xfb4168830911fa 0xa64076838b11b6 0x34406586830cbe) (w 0x1d343c78031005e 0x2a5c59585c30e4e 0x6c03d80c30e1e 0x1a0c35685c280f7))) (q (q (w 0x48c088865f0c22 0x6c393807b0236 0x2c40198a208037 0x288203dc8eb14d2) (w 0x208431f40c3865a 0x596529871481db 0x5c63ca84c70f21 0x2aa20f4c0531349)) (q (w 0x34401e4231909a 0x14c54e403d8766 0x105e265868e84ab 0x4842f744258bae) (w 0x46c176443b8246 0x1072095c12b019e 0x16a220ec1610192 0x1324392444f8236))))) (q (q (q (q (w 0x4642fe447b8dee 0x1c7208cc9b50c8e 0x1ea245c6790222 0xe041be407b9046) (w 0x78c0c48b3486fb 0x344080438183c2 0x13060d28290894b 0xfb2267c0d51441)) (q (w 0xb041e044fb864a 0x3443fb43c1858a 0x96404a82768a33 0x52409c88211062) (w 0x3541f8452d829a 0x24141f84533864a 0x4fc50645498652 0x13ec49e456f8272))) (q (q (w 0x12360f8848c89f7 0x165e49e832d07d9 0x11322d6c329099d 0x2b64005444d8d62) (w 0x177e53382908017 0x17b609c81491529 0x17be3d283c1141d 0x227a304c0cf0b4d)) (q (w 0x13d41574617834a 0xb1c162898489eb 0x10b4218846c8c33 0x187630e86dc8c4b) (w 0x1c820d6c1ad0ea1 0x182a314c7770222 0x18a433e462d8246 0x1c8409086328c5f)))) (q (q (q (w 0x1a5e132897c8c63 0x181a316c62d0eed 0x47621d862b023a 0x1c54338810d0c05) (w 0x54c21789d2821b 0x18c43bb443b885a 0x194408286748c63 0x3d20b0c1610e32)) (q (w 0xd9433f45138a26 0x7c415746b18ce2 0x47408f87188db3 0x47e40b8722823b) (w 0xee01c803b035d 0x8fa062c0c51149 0x4ec145423f83fe 0x1a72297c52f1042))) (q (q (w 0x69409d471b8192 0x1cde13187368ec7 0x1dda280c5010aa9 0x1dbe32c876b8236) (w 0x1dfe32d811b0ef1 0x1e463be81110d05 0x1e5637381110ccd 0x29a3b2c4130ec9)) (q (w 0x14c36b47a783be 0x1ebe1638b1e8f5b 0x1136570844d0ccd 0xef23dbc053014d) (w 0x14c33747bb90aa 0x1f763ee88ea8f7b 0x238a3dec7bd0e55 0x20dc20847e99622)))))) (q (q (q (q (q (w 0x79444280a68fef 0x1d7240bc2b314b6 0x5e40ec484593d2 0x205428080a882f3) (w 0x5fe0bf845a8a03 0x3d20bcc1790a55 0x18e03f80a900c6 0x168a03fc32d143d)) (q (w 0x1a0432e860f0d5a 0x1c94088811b0246 0xe6e067839a88b7 0x1fda22dc45b0ef5) (w 0xdac2e447f786ca 0x103422a839d0456 0x20d426284c30822 0x14042aa85590faa))) (q (q (w 0x1dea115c26d102a 0xa4c3b0436b86ca 0x156c44d82b30ffa 0x7c420885a50b3e) (w 0x14f4105450186ca 0xc2c492453d896a 0x21641dc43118622 0x1a3b0c5d906f6)) (q (w 0x21260d288e9149a 0xeea42ac0bf0a35 0x69c3db487589ee 0x2414561803490f3) (w 0x21436e40358652 0x38430e48818c42 0x187641680a681c3 0x1d02416c03314d5)))) (q (q (q (w 0x7c44ca488f9006 0x22960d389c0913f 0x5a466ca050e29 0x21ac41948dd8ae2) (w 0xad4244841090d7 0x1f542a8859b098a 0x78a471c50f0a16 0x4a4435490182d2)) (q (w 0x24461b2841090d7 0xa2a22cc17d08b1 0x1c7a300c28d0c02 0x125c25a49218b96) (w 0x248e2ea83b7072a 0x6f2492c38b042d 0x27544de49339042 0x27b41db82c906fe))) (q (q (w 0x166c265888710b2 0xfba1bfc2e30822 0x6a4a5c3ed14fa 0x6c3bc494f93de) (w 0x3242d3495b82da 0x95e4ad825692fb 0x95c106895b0701 0x95e4ad82590f0e)) (q (w 0x13062d386090981 0xe020edc1a503b5 0x256e12b824d0f0e 0x256c290813b14ad) (w 0x1d1612b824d0e8a 0x1efa3e0c7c10561 0x77c0f28723020a 0x196c05c867f0526))))) (q (q (q (q (w 0x1f4260829112fa 0x130612b8b5704ae 0x95c2608b570515 0x20e42f2893884af) (w 0x6940d3899702da 0x1e643a287ed0517 0x1bda12bc257034e 0x2052260c70f04c6)) (q (w 0x1bcc39287a304c6 0x42e08587188e8b 0x7620dec1bd014d 0x27a453747bf83e2) (w 0xacc13e87fa8fdb 0x1db24adc55b09f2 0x1e2c03e8091067a 0x11e6193847892fb))) (q (q (w 0x2ad24a0c9410771 0x1324347497f8802 0x98c49488249307 0x26260d58a429253) (w 0x262c1e884990985 0xf14178808e9333 0x21fc1ff886307be 0x272c518408f8132)) (q (w 0x1f5c26486fd078b 0x23c04c80530eba 0x1fa427049b5801e 0x9c42438aa311ce) (w 0x26443f894f04e6 0x26941e289f2890f 0x23c24380a7136a 0x1c12047c00f0132)))) (q (q (q (w 0x1d5433c846f10f2 0x54c0ab8431093a 0x23e0478159085a 0xf160f281f10ac1) (w 0x21642a385d91331 0xfd42ed44878b2a 0x28d41bd849707de 0x238c1c780b9090e)) (q (w 0x178c365448787a2 0xd7442f44978b6e 0x158616182c1112a 0x18ac33a81090215) (w 0x28ec3ad410b9682 0x122e24587728d97 0xda62df83690ef1 0x11ba1a3c0d5068d))) (q (q (w 0x3d433f45bf834e 0x1fa62ad8515102a 0x217e0c188ab0dc9 0x2c2a43cc0850775) (w 0x180244ac02f0f86 0x12e426988df0702 0x2aba1c0c213094e 0x1a7441e82350546)) (q (w 0xa42455c1830eaa 0x84c34e819f11ea 0x8ec5988586833f 0x84c395819f15aa) (w 0xa8456a419f82d6 0x23c441c883d0546 0x29a0cfc19f02d6 0x154452d82b3137e)))))))) (q (q (q (q (q (q (q (w 0x19c408280f50a16 0x2e438d80cf0c9a 0x1c5410982910d3a 0x3f4086423b80fa) (w 0x1a74086c1031142 0x289c4b181f1025a 0x64c143828b014e 0x1c543ad82930476)) (q (w 0x84c455825302ba 0x21cc34e419f833e 0x67e109819f0517 0xeea2c3cad1013d) (w 0x161c04d874f07ae 0x154440e885905b6 0x29c1c08a5b0bca 0x1a740ed81ab021a))) (q (q (w 0x6240c686270ebe 0xa1c0e38ad504e6 0xa2c14982350476 0x67c48b899700fa) (w 0x84c3aa875b0e2a 0x11742248238821b 0x6361398099155a 0x63413b81530689)) (q (w 0x71c019835d0f6a 0x8bc4cb8009050e 0x6361098b5b107a 0x13942f283bf1271) (w 0x10cc557419f86ba 0x5ac22284a70906 0x71c019835d033e 0x63406a891912be)))) (q (q (q (w 0x21ba0c6c83d0426 0x71c42f819f955a 0x8d40c182131232 0x84c26984a683b7) (w 0x2ab436a890e8473 0xc41ae8239088a 0x94c0c1823503b6 0x84c41e818d04b2)) (q (w 0x4fc1628938831b 0xa2e409823b8276 0x634145813f0471 0x27c2086c10d031b) (w 0x84c129825903b6 0x1fa407a866a83b7 0x2a6431942398a2a 0x40c08281130cfa))) (q (q (w 0x177e06985de8703 0xfd456d83d10ef5 0xd6e4b8835a8c67 0x76233ec0d50b45) (w 0x226c0ae848f08ca 0x1044228859f0892 0x21f404746d586c6 0x3c04c831310f6)) (q (w 0xf241ee83d10c6e 0x108425e87df0daa 0x1e7c0f8845b0f36 0x6c1d6408f94de) (w 0x10842d6818702e2 0xd9404743ad94de 0x1f5c3d1879f0036 0x23e3bd85a3075a))))) (q (q (q (q (w 0x5c21d6ca1b1029 0x5440ae815f152a 0x108410182171252 0x1c6e3fd81708dab) (w 0x7c453d84650ff5 0x1fa60c385ac8e9f 0x218c1b08533114d 0xb4c44e481d85e2)) (q (w 0x29cc17a863305a2 0x1e6c3a4849d103a 0x280c537867d08b6 0x75453784210fd2) (w 0x1d3c0b88559106a 0x15443ef85571136 0x1bcc3d1845b0e8a 0x168c3cd879f011e))) (q (q (w 0x694137408f8e4a 0x29c33e849d1376 0x23e2d18a6f011e 0x205a137c3d10819) (w 0xf4400d87990fee 0x1e741498a730eee 0xa9432c83810fae 0x7b406a808f098e)) (q (w 0x26c0f442d394de 0xa8c24e801b158a 0x1f5c169877714de 0xe06053808f098e) (w 0x29bc1c084d9068d 0xa8c56987410292 0x29bc04784c70542 0x29bc2d682d2868f)))) (q (q (q (w 0xfd435f877685a7 0x2a1c0f487d68703 0x29c16983f10652 0xd1c139826b0702) (w 0x1e7415082a315a6 0x23c263829303da 0x1d040a48a6f01aa 0x29bc15082a315a6)) (q (w 0x175a0f4c08f098e 0xa8c56981670a42 0x131c0f48a6f0542 0x22dc3bb4167811e) (w 0x269404088e10932 0xa843ce82170bbe 0x98415885550faa 0x196408981670dde))) (q (q (w 0xa4c04784c7054a 0x1dda0f4ca6f03da 0x1e7404784c707ba 0x5c2135c08f098e) (w 0x20940ae815f0892 0x2144262849908a2 0x7a4053826b0f3a 0x15442aa884f0faa)) (q (w 0x108413081130562 0xa9432c81ed0526 0x131c0b386ef14de 0x20b407641e9811e) (w 0x2382135c0d30b72 0xa4c4288499118e 0x59c377826301a6 0x29bc0f6808f098e)))))) (q (q (q (q (q (w 0x1d401b80dc85a7 0x13fc2788ab309de 0x1f9c2068303116a 0x23404384c50eee) (w 0x238428487d5106a 0x154c2aa8559134a 0xb4c24c84b1095e 0x98c3b588510562)) (q (w 0x1cfc35787810f3a 0xa9432c81ed0526 0xa841518ad302ea 0x7a40b386ef14de) (w 0x238201bc08f098e 0x125424c84391052 0x23fc0b8854d08a6 0x15442aa87b90faa))) (q (q (w 0x98c1e882b1001e 0x108454287990f3a 0xa8c56981ed0526 0x131c0b386ef0542) (w 0x29bc01b83c9011e 0xde04784c70eee 0x29bc0bac0d50bad 0x18fa0f4c08f098e)) (q (w 0x7a410b83f1105a 0x59c3b7803709b2 0x29bc15082a503da 0x1c6a01bc08f098e) (w 0x15443ac87df030e 0x121c40a8053001e 0x98c0c989a50c52 0x108437789e704d6)))) (q (q (q (w 0x1e7401b874114de 0x7b405381f10eee 0x59e04784c70f32 0x1ddc21081870035) (w 0x175a0f4c08f098e 0x14c3ac81e90b5a 0x7a604784c714de 0x12840d781c909c1)) (q (w 0x22fc2dc828d0066 0x7a44d280d314d2 0xdc53780a702ce 0x13841a0821482cf) (w 0xfbc1f881990942 0x6a0d7c28f051a 0x5d40d741c9957e 0x131c01b8a6f02ce))) (q (q (w 0x1d040a44167811e 0x664569808f098e 0x131c53789e7034a 0x10840e48037011e) (w 0x5d604784c70eee 0x7a44d280d300f5 0x5d4053803714de 0x5744ed817080f7)) (q (w 0x15443ef81d90ff6 0x279c1318193102a 0x29c0f8807b0dde 0x100432c811b02ea) (w 0x1274210816710c6 0x7b401b874114de 0x131c3bb879d0f32 0x22bc4d2407b811e))))) (q (q (q (q (w 0x7b453781030222 0x59e04784c70eee 0x7540f886d50c01 0x1e743cc803714de) (w 0x23c26386ef02aa 0x10e4180855e82eb 0x26544ff84c5066e 0x114c53c8495095e)) (q (w 0x5454a81710a9a 0x1084494824302ba 0x1ee442787990f02 0x226c2aa87d50aa2) (w 0x1e7413182b50aae 0x53200ac08f098e 0x54101817190e6 0x1ddc01b874114de))) (q (q (w 0x23c26386ef02a2 0x6940a6401583da 0x1d0400a81e503be 0x29c537808f098e) (w 0x7b403d816702ea 0x541068170802b 0x131c3a08a6f00f6 0xa2a00ac037011e)) (q (w 0x4fc49c4037907a 0x23e00a807b9072 0xdc143842d0bd5 0x59e0b5808f002a) (w 0x129c24184330dc9 0xa1c4cb816b02ce 0x59e00a8037038e 0x17940b8cb4f094d)))) (q (q (q (w 0xdc143803302ce 0x59e00a8997011e 0x23c0b380d51231 0x1f02047c015132e) (w 0x15dc2d48841020a 0x9e4069883f01aa 0x204c48c80b90526 0x1f4047825b002a)) (q (w 0x540d2823a82cf 0x161c31f417582ce 0xdc0b3828702ea 0x67c3724175802a) (w 0x127c26e88be8333 0x2164497419f802a 0x39438c41af8aa2 0x19940d782b10e2e))) (q (q (w 0x23c41bd80fd0206 0x8ec0198171033e 0x1f412d81750136 0x66413982870526) (w 0x59c01b8235038e 0x1ea01bc08f002a 0xdc48b81db01aa 0xd5c37b4037802a)) (q (w 0x12ac3b0890280f7 0x484115408f895a 0x1be4381870b0e02 0x1ddc318822a82cf) (w 0x132c3c0873f0f32 0x124c0b680a702ce 0x1ec04d876900fa 0x2a5c1298095163a))))))) (q (q (q (q (q (q (w 0x59e01b801504a2 0x1794047c08f094d 0x2a5c3b4826d02ce 0x26c04a800f163a) (w 0x5403d825300fa 0x1ebc5484167806e 0x5c60c182770972 0x2940b38015049a)) (q (w 0x12d428f845882eb 0x99c14b8199873e 0x18c415882b50152 0x5424987090d5e) (w 0x67e17d80a500f6 0x2a40dd82290331 0x1a344b682b1056a 0x10ac262819f0996))) (q (q (w 0x156c28285d90986 0x54249859510b2 0x66617d80d100f6 0x6641dc837b0165) (w 0x10b409f80d10d32 0x26c007816704b6 0xdc00a817504b2 0x3c04785e5086a)) (q (w 0x540ba82590136 0x962047c16704b6 0x2ce0b3801502e2 0x1f404d8769011d) (w 0x23e01b80a50166 0x3c1e88b231659 0xe2c58285e4814b 0x25e402e40b3931e)))) (q (q (q (w 0x5425484ab058e 0x1741628a9080bb 0x23c58e809504b2 0x17601b8a97006e) (w 0x36434686f90181 0x2a413f8023001a 0x141415880630156 0xee42ca855b0a2a)) (q (w 0x23e04181091262 0x3406c868d0181 0x2ac054827f0046 0x145428280f500c6) (w 0x2a5c26188510bc6 0xdec15e84a9095a 0x42400a8083011e 0x3601b805d153a))) (q (q (w 0xbcc178886309f5 0xf0421685e5027e 0x18e4c7838b0f4a 0x9b40064083802a) (w 0x2a5c58e82e70ed2 0x2bfa006c03700f6 0x79444280a7102a 0x130c2f1855b056a)) (q (w 0x179425483c9095a 0x344c7838b0106 0x2a5c03d810904da 0x2c7402e8a9d002a) (w 0xe24254400d806e 0x14c547408f896e 0x2a3c584835c8183 0x2a74128844500a6))))) (q (q (q (q (w 0x2b04053803700ba 0x44459941098bca 0x182a0b3c07b0c52 0x2920b8c5fb0996) (w 0xdc54b83c90106 0x5d647b893c8107 0x7403080ad0631 0x218412c88ef0886)) (q (w 0xedc0e8807d05b6 0x127c17384e10772 0xb640ba837b0716 0xfd42f2842d058e) (w 0xd7c42882930bb6 0x176442c8b2f0fca 0x178c2ad82b503ca 0x29740b380830986))) (q (q (w 0x96c03d827304e2 0x42454b8015011e 0xdc02e8a9d001a 0x1f443081b280c3) (w 0xc941a180f503a6 0x127c1b088db0172 0x184168848509c2 0x156c28a82b503ca)) (q (w 0x21441fa85e30526 0x10b416385db0986 0x297459781670bca 0x96c03d827304e2) (w 0x3454b80150212 0x20c01b805d153a 0xd34192813e80c3 0x156441a841106be)))) (q (q (q (w 0x138414981cf0562 0x29745978167090a 0x96c03d827304e2 0x17454e800d0212) (w 0xdc03084ad0106 0x14c4088a8e815b 0x9640538445027e 0x179402e8a9d10c2)) (q (w 0x24445474199806e 0x52c42c85490b36 0x1f412683b91276 0xb1c05682d90332) (w 0x2a745978167085a 0xb9c1bd808300ba 0x18425684a90716 0x9cc1388a5d15fe))) (q (q (w 0x23c2f28109001a 0x29a006c037002a 0x1f42ad8861102a 0xf9c20680e50b4a) (w 0x2bfc00683f507d2 0x12b4254838b05ce 0x2cbc0b385e500c2 0x54084825b00f6)) (q (w 0x20c01b805d153a 0x218400d8b2e801b 0x17412a4061806e 0x18603080a7006e) (w 0x20e2ec89eb097d 0x4e2030c07d00c1 0x1040b840ad8a92 0x2b412c410986ea)))))) (q (q (q (q (q (w 0x206c12d87e506be 0x2a3c0528b2f095a 0x12ac162807d00c2 0x344c78a97094e) (w 0x176a030c037002a 0x29403083f5100e 0x263c54b807d165e 0x3425384ad006e)) (q (w 0x2e41ad4061802a 0x2cbc052801b1262 0x1872056c2e7152e 0x20c02982f5061a) (w 0x29400d83b910b2 0x2a5c0568a8f165e 0x2944a0408385ce 0xd7c056c2e7165e))) (q (q (w 0x17454e80610106 0xdc4c7808f152e 0xdec2538433095a 0x59c00a800d0956) (w 0x3601b805d153a 0x59c54e89130849 0x132c32c40378206 0xa94417405d8c8a)) (q (w 0x40c457816080c3 0xbb201bc03700c2 0xebc27d4083819e 0x59e1d785968297) (w 0x22ba061c0d30185 0x255443541998252 0x56e0ad8aa2833f 0x21220d7c42708b1)))) (q (q (q (w 0xaf41be41c7819e 0x73e00484788393 0x74614684dd07dd 0x262c26180110f9d) (w 0x14f20e9c023067e 0x90c110839f00ca 0x21413288c50152 0x16542a3850507ae)) (q (w 0xfc20ecc8590bb2 0x24fc31f803309b2 0xa443b180d30522 0x228a0f4c0d311d6) (w 0x25342fd41ed818e 0x51c37c8566841b 0x87c19a839d0606 0x1314098817704f6))) (q (q (w 0x90c206842b0986 0x151c2cd85d9048a 0x2b41dc859510b2 0x2b60dd83d10766) (w 0x1a3c10ac9c309d1 0x8542eb42178d1a 0x85610b84cb0d5e 0x7dc0b8c94d02e1)) (q (w 0x17406588a283ef 0x85e14a829b0d1e 0x8ae3c084cb0e05 0x156c15880ad0569) (w 0xf4413183b90b2a 0x8d626586f8815b 0xe742e4424d8e7e 0x103420882fd066a))))) (q (q (q (q (w 0x1f5441a83b70986 0x15442aa855910b2 0x7dc10a425187a2 0x94415882b50376) (w 0x93411580150926 0x13bc010813e83ef 0xcd458085690896 0x10dc16d82fd08a2)) (q (w 0x1314206841102ba 0x1f5441a8241076e 0x12cc110884f10b2 0x21442a885550ab2) (w 0x7dc0a082170562 0x2140458093163a 0x8ac1bd80ad00fa 0x5061e88263049a))) (q (q (w 0x31c02e82990d1d 0x176c1fa814b07de 0x50425484ad10a2 0x98c01b801507a2) (w 0x340f48abb152e 0x7a403d81e9165e 0xdec0568b2e8283 0x50454e8091006e)) (q (w 0x2b603d800d1576 0x22ca0f4c3b30149 0x8c0098131043e 0xeec0dd817700da) (w 0xe3c1228243146a 0x14542a38859056a 0x130c2f185d90ab6 0x12a425681e910a2)))) (q (q (q (w 0xdc00a8263015a 0x24403d824d0456 0x3455d8141153a 0x6409f406d952e) (w 0x1043af861106ea 0x170a00cc78f00a6 0x64053804196ba 0x1a0c162806d094e)) (q (w 0x6600a83890282 0x2b63c783750b99 0x2b426983eb0519 0x10405387b70ebe) (w 0x5434183890032 0x66162806d0282 0x24c42ad80b91171 0x10651a80910b2a))) (q (q (w 0x24f2056ca3d0c36 0x134418582d10ffe 0x7de00a84b70f1e 0x12ac10ac14b027d) (w 0x6425484d1002a 0xf445194019802a 0x2d74006868a842f 0x6413187b700da)) (q (w 0x20ac05c8a4684a7 0x1edc1e8872306ca 0x94c36e82558122 0x340368869006e) (w 0x235c33342538032 0x99e5ae813e84b3 0x504006825304b1 0x95438c42538032))))))))) (q (q (q (q (q (q (q (q (w 0x8fc55642558dba 0xf4402186070a76 0xa3428a8992847f 0x214426182930bc6) (w 0x8fe02980a7047e 0x219437385f70fc9 0x8fe1d98255047e 0x19d41e886b10fc9)) (q (w 0xdc0068253047e 0x12e425585e5095a 0x1b400c834f0952 0x9ba11fc0150282) (w 0x277c0364253906e 0x1c6212ac23f07d2 0x2d74345426b87a2 0x340568271814e))) (q (q (w 0xd3c0368141006e 0x34432823f06f6 0x2d7435240ad8766 0x5041e88217014e) (w 0x1c4210bc01900da 0x151c2ec81d30082 0x28d4498859510b2 0x124c0568091042e)) (q (w 0x1b413c8037002a 0x2b611f837b0032 0x129c2808267014d 0x19d41b287e5095a) (w 0x19d210bc66b0cfe 0xdc056821707a2 0x5400c806d0282 0x14c13840ad84aa)))) (q (q (q (w 0x98c036814104b2 0x85e0068019015a 0x21642cd89110e45 0x1b7438c83d1146a) (w 0xdec0568259042e 0x50401b800d047e 0x52c42040ad8032 0x43c391421786f6)) (q (w 0x85c51a88590b36 0xf442fe800d0dba 0x242a087c0190e32 0x166c42c8a3506f6) (w 0xf4408783f504de 0x6401b80150e32 0xeea087c00d0dba 0xf442cd88591032))) (q (q (w 0xff438c826f06ea 0x1c7400c803707ea 0x3436e80910e26 0x43e08780ad0e2a) (w 0xca44204217842e 0xdc49880b907e2 0x43c00686dd0122 0x9ac10b80ad0e2a)) (q (w 0xca4352410f8032 0x85e00c83d107e2 0xef211fc43705d1 0x1a92037c23f00de) (w 0x641e8821701aa 0x641e8875100da 0x238c4b54217815a 0x1d44020875b06f6))))) (q (q (q (q (w 0xdc00686e3140a 0x43c056801900da 0x1f841c7423f842e 0xfbc25680b90986) (w 0x54020837b0952 0x43c00c806d006e 0xd7c0ba4041842e 0xc7c2f287e505b2)) (q (w 0x12a41f684ab095a 0x23c438823f109a 0xdc00c8217002a 0x1f94445828c811f) (w 0x1a2a0bac4ad09a6 0x237212ac35f0a92 0x131414d8a0908aa 0x21643ea82b1056a))) (q (q (w 0x16942cd859d0ab6 0x179421a82550fce 0x23c1bd8175094e 0x1a2437486f10c86) (w 0x6401b800d0082 0x8fc10b810f015a 0x23e0368061002a 0x5d614988730d15)) (q (w 0x1bc40ba8a5b04e1 0x1b401b85a50ab6 0x5d6006801904c6 0x98c0ba82550821) (w 0x6401b800d011e 0x23e11f8217021e 0x43c00c82630081 0x106006808f0dce)))) (q (q (q (w 0x218c3da83e71215 0x5437586e10dc6 0x23e02080ad001a 0x1654398854703a5) (w 0xf9c51a893101ca 0x12b4254837b07d2 0xdc00a84930986 0x244020806d04f2)) (q (w 0x64087808f04c6 0x8c009897a82eb 0xe3c4c585070776 0x14542a388590562) (w 0x5d42f185d90ab6 0xecc01b80150926 0x98c048806d04f2 0x4e00c810f011e))) (q (q (w 0xa6c011801100d5 0xac41c7833f1316 0x462ad85150a8e 0x2e43da83e713b1) (w 0x1b401b8015071e 0x1ccc3b98863011e 0x10400c801307a2 0x82c001806e82eb)) (q (w 0x15942ea85370732 0xa740a384f109d2 0xac415a8177043e 0x20ec2a8833f1316) (w 0x98c048850f0a16 0x442ca85e302ea 0x1dc439886a30ca2 0x124c00983d107aa)))))) (q (q (q (q (q (w 0x1b413c8037002a 0x98c0208401015a 0x4e00c810f011e 0x193413780110b49) (w 0x98c00987290ea2 0x1041fa8401011e 0xdc00a8493021e 0x2b400c806d04f2)) (q (w 0xac442988248027 0x5c14d8221086e 0x174c1bd89b3096a 0xfec254855d0b12) (w 0xc0c25686a10ace 0x13142618335073a 0x16942f1826f0822 0xdc00a84930b2a))) (q (q (w 0x19b43358667015a 0x50400982590cee 0x10600c83d1001a 0x13c42c2813506e5) (w 0xcd445a851d1412 0xdb433f406f87ee 0x1984137841100de 0x1be1e886770cda)) (q (w 0x22c21b85e71049 0xdec17f83b9002e 0x13c425485711246 0x1314261817d095a) (w 0x166c2ce88590faa 0x9e400a829b00de 0x19dc330866700da 0x6ec2a383d1015a)))) (q (q (q (w 0x1042ad82b1056a 0x6400982590cd6 0x19d401b800d0282 0x50400980610c76) (w 0x16ac19f401380da 0x12b41c584a8802f 0x1764020c4c30033 0x1b600a8013001e)) (q (w 0x58c21a85e5131d 0x13ac292824103ae 0x4c00784930a2e 0x2cc0f0406f802a) (w 0x23403781eb014e 0x213c07a807d010e 0xa740f2806d0a16 0xdc15882b50536))) (q (q (w 0x1b600a8013001e 0x1b42aa87d50081 0x10600a8013001e 0x2ba4036c0d5027d) (w 0x263c037c0f500fa 0x1c0c21585e30a2a 0x3c43880370082 0x2142020c0150026)) (q (w 0x3c01b82990032 0x1ba00cc0150026 0x12b426185e30a2a 0x1b6c1c5898f0952) (w 0x21c401b80190082 0x540068013001e 0x4c031800e8083 0x1041e48063802a))))) (q (q (q (q (w 0x2ba4036898e8083 0x144c265807d0d1a 0x10409886890d5e 0x4c0078871006e) (w 0x4fa020c015001a 0xf841ef88630a66 0x2aec370898f00c6 0x3c43880e104c6)) (q (w 0x1b600a800d0026 0x21e57480d50aed 0xc292823902c5 0x90c0bb84eb0a2e) (w 0x19dc3308547048a 0xc03e80868007 0x10d4249893f0cce 0x21e44b813e8007))) (q (q (w 0x5dc054806509d5 0x25c1228243163a 0x2a74346808700fa 0xad40018abb0456) (w 0xa742ad85050a8e 0x21442f182930536 0xf2425680190986 0x263c03184a90bca)) (q (w 0x21c401b84930716 0x540068013001e 0x172001c06d0082 0x24fc0688019844e) (w 0x12b44288293027e 0x263c03184a90792 0x4c00780370716 0x852020c06d002a)))) (q (q (q (w 0x263c1c5805d0802 0x23600a8013001e 0x234030806f0c75 0x12b426185e30a2a) (w 0x263c03184a90792 0x3c43880370716 0x10403680150026 0x2be414640038006)) (q (w 0xe2c25484d30006 0x1ec00a8013001e 0x52c2e140038006 0x18c43881f710c6) (w 0xe2c4c782c70952 0x10600a8013001e 0x259c1ac40038006 0x364158406d8f6a))) (q (q (w 0x156c28280a90e32 0x176c2f186510c56 0x89c02080370986 0xfd4574807d0792) (w 0x21c447583df07de 0x18c00180b9126e 0x3c1c584a9095a 0x2c7201bc0150026)) (q (w 0xdc0e88abb04ca 0x24dc47584a907be 0x2e41c580630082 0x4c00788710006) (w 0x1c3a001c015001a 0x14ba006c61f04da 0x62c4ab4037854a 0x874035404191fe))))))) (q (q (q (q (q (q (w 0x40c075816080c7 0x2363c8872680df 0x1b6a047c2590d05 0x98c3d040ad8982) (w 0x1c8a059c6f10e46 0x1c7c39386210812 0x2cea06cc7190e2a 0x1d6c313875f15e2)) (q (w 0x99420440eb8eae 0x4d617183b6821f 0x50615a84770cc5 0x51e1f883a307e5) (w 0x21020b1c01b0e31 0x5de07e817581a2 0x19ea0becaef0eb5 0x1bca0e8c6ed0122))) (q (q (w 0x1c120e9c6db0992 0x75e0ac815302ae 0x5420089b903e5 0x1bec264874883d7) (w 0x1c6408b860683e7 0x1c5208bc1190ca2 0x271a08cc72306ca 0xd9438541f7865a)) (q (w 0x208409f84aa8417 0x856405838b065a 0xd4419882bb1351 0x87e12882b0842f) (w 0xedc51a8a6d03a1 0x7461db8ac90772 0xd943ab8a790ebd 0x219c09a422b891e)))) (q (q (q (w 0x16bc2e542399222 0x9b4341423f94f2 0xc0406f42518c2a 0xb8c04885b281bf) (w 0x1c7c071872684ab 0x8dc05740e38e46 0x80c00140af816a 0x193414c8714846f)) (q (w 0x99e27a848e84b3 0x1032135c1f1091d 0xacc158840f01be 0x142c28485510b36) (w 0x1df206fc2990a1a 0x65427442718236 0x65612e825f0d8a 0xa103c08b040d))) (q (q (w 0x1882108c0150422 0x9ce309862b0236 0xb62089c1130ca1 0x15ba13bc3a90622) (w 0x2a0416c428b900a 0xf441db428d8742 0x1e5c35e8774852b 0x234421042d38ece)) (q (w 0x54c0ab8a5c85cf 0xbb647480a685d3 0x218a17ac1f106c5 0x1f440f042ff8b76) (w 0xc0e19386248603 0x11d2186c4d91395 0xa1c5324311827e 0x54193830d0622))))) (q (q (q (q (w 0x243409d4287831a 0x54186c3270622 0x541438527031a 0x7cc09d418d831a) (w 0x136c4474287831a 0x1a3c3d7884d0996 0xa1e0c682870276 0x4fc34784cb1425)) (q (w 0xa1e0c682870633 0x260218fc859076d 0xb6c053826b036a 0x1f0c23b8b25001e) (w 0x17a41af833d11a2 0xdec1f88549005e 0x107c2dd88db10c6 0x540eb847b039e))) (q (q (w 0xa1c1948009031a 0xd061128aa6864b 0xd0454e81090a91 0x22541c4802f014e) (w 0x146440583ed07e2 0x4261948009031a 0x218c59789fb0035 0x4241948009031a)) (q (w 0x10621a0c287064a 0x2a341ac8aa707d2 0x4241a081cf0836 0xc9414383290012) (w 0x10c42368a5c864b 0x564216815302ae 0xa1c0c68329064a 0xc9619586b6850f)))) (q (q (q (w 0xbfa195c8f30779 0x42419386250012 0xbfe18683270c4a 0x2c941bd832b04d5) (w 0x11dc05382db11b6 0x225446885bb06be 0x3c0a389050bd2 0xbfc23d841f13fa)) (q (w 0x18941868009039e 0xa1c03e818d064e 0xbbc49d835484d7 0x4244318b2f0036) (w 0x92c584824f031a 0x9ac00a8003050e 0x83c17484250012 0x63413580150006))) (q (q (w 0x48454c82728213 0xf120c6c10302c2 0x7c43d3420f82ba 0x4a407e424b83ca) (w 0x20c36881c684d7 0xa844364083834a 0x78c0ae8928850f 0x84c321824b05ff)) (q (w 0xa44101865f002a 0xa8c50b8541034a 0x58414380d5051e 0xa1e32a81a50106) (w 0x78c0ef84810301 0x195402e832d08e6 0x6a402e4181850e 0x606143818103bf)))))) (q (q (q (q (q (w 0x5ca0efc28703bd 0x242419682250036 0x77c264805d0cba 0xa1c322818102a2) (w 0xb8c11f41738ca2 0x89423b84130cae 0xcb4327847308ea 0x174264865d0882)) (q (w 0xa3a0c0c65f0c8a 0x220c11284d70062 0x1efc4ce865683bf 0x1f7c1c584a30ff6) (w 0x13642a884650296 0x13b414782af04ce 0x5410980d50c86 0x6044e886590006))) (q (q (w 0x7c43288365069e 0x184a11fc173014e 0x40c0b08121131a 0x3f40948a6084cf) (w 0x17c441a863b0822 0x296c022855900a6 0x29c11f802f031a 0x636328836502e6)) (q (w 0x40c09489150821 0x11431d85f101fa 0xabc2ac883500a6 0x8fc017818d09da) (w 0xd940b980a703e2 0x203c20841738ca2 0x156444d88350ffa 0x227c15a84550aae)))) (q (q (q (w 0x5820c6c1f1115a 0x194c0c681031226 0x1944276865f0c92 0x8fe1338650831b) (w 0x18ec4c681290be1 0x99e5308053008a 0x70414f827d0a55 0x226c15a87fd04d2)) (q (w 0x115c2d2859f0ab6 0x1f7c13382f51222 0x6c21a823f097a 0x194c0c6823d0ca2) (w 0x7c40b9865f0c7a 0x6341b28650831b 0x58410182fe831b 0x19540d2808310e6))) (q (q (w 0x6a40c040838cbe 0xa4c041818180ba 0x5cc0c686410c86 0x2264522805c8107) (w 0x634320808303ca 0x79455e81808107 0x194400d816d03c2 0x191c041818d0c82)) (q (w 0x92c0b081408107 0xbc068835f08e6 0x192c32a834506b2 0xca4084864709da) (w 0xd120a0c0830c9a 0xca40a0805d01aa 0x20c326864b0caa 0x7ec4ca40838cb6))))) (q (q (q (q (w 0x11240c78a948283 0x20e04185a882e7 0x60618b819108b9 0x156c2a380170569) (w 0xad41078824802f 0x5c2ca8a34831b 0x6463fb8814802f 0x2ba404380d30465)) (q (w 0x2ac426e828e8383 0x7ee1c583ef130a 0x83e50183bf1309 0x2a2c0e381a50d9d) (w 0x24dc068813e847f 0xf8c00f424b8716 0x49c07c401f827a 0x18ac565877c81f3))) (q (q (w 0xa9440941278dce 0x9a63d9875c84cf 0x168a0d0c1cf0341 0xbcc17342879226) (w 0x1e8c1e8876d030e 0x104448882688523 0x20542ac8015106a 0x1c9413681210dae)) (q (w 0x1e8c31b879f07ba 0x272c2d142698ef6 0x25f4566426d802a 0x107c131829111c6) (w 0x1e2c38681a10f46 0x54392845b0ef6 0x1eb43ae81090de6 0x1e2c33e8a8c8523)))) (q (q (q (w 0x1eb43ae80150e92 0x100413642918522 0x9b6148865d03d6 0xa4617183d10775) (w 0xa1a136c26d0f3d 0x9b434082690252 0x9b41438680853f 0x1b5c14f8adc850f)) (q (w 0x22444c485a28547 0x9b434087250526 0x279407b833c855f 0x103c20f83f507e2) (w 0x156423b883508da 0xde41578a5b0d2a 0xa8c00a83270f3e 0xd7c22d877b0f16))) (q (q (w 0x1c9414f860f03de 0x1a0414381250dae 0x211207bc26904da 0xa7c3078015008a) (w 0x224207bc0f70dae 0x209c386412583d6 0x9a633e882683df 0x3dc3928293024a)) (q (w 0x9b61328244824b 0x3d2143c3d710f1 0x1fb43ae429f92fa 0x197440f835f06ca) (w 0x9e41fa84010ef6 0x1d2151c7250f3e 0x70c27f80dd00ca 0x244401f88b507ba)))))))) (q (q (q (q (q (q (w 0x1564284883512c2 0x1a5414283f70aa6 0x1974448881f0566 0x1d1c25e854b03d6) (w 0x86c392879f0f12 0x1dec13c87a308be 0x1fb43ae836b00cb 0x1db203ac2790f3e)) (q (w 0xdec1c28263043e 0x200437981250ef6 0x1943ae810906ea 0x1e8c151807506be) (w 0x1d243c587890e8e 0x28fc00a821b0e4a 0x168a032c1e50402 0x73400a8473065a))) (q (q (w 0x2402032c065038a 0xe9454f81670276 0x98c25d899505ae 0xaac379847709c2) (w 0x4940f582190d2a 0x53c0a880f70e92 0xdbc3cf87a30e4a 0x6240f2879f0ef6)) (q (w 0x9e407b81ff0c1e 0x5403281e50546 0x5413f81ee80cb 0x1d614980b901ee) (w 0x28fa06ec541147d 0x49607b81fd03fe 0x1e8a0b3c22d10c1 0xc720e1c63707ba)))) (q (q (q (w 0x15cc175899b0002 0x25d435089a90aba 0x103c4b083d907f2 0x221c44d88350822) (w 0xd942a885570ab2 0x5452285a28003 0xd943cf41c581ee 0x7141508124839b)) (q (w 0x72c0a88200824b 0x72c00a80f701ba 0x3dc13481c5024a 0xacc39240dd802a) (w 0x7140f2845b01ef 0x70c04b8100824b 0x156441a8411036a 0x116c05c8075024a))) (q (q (w 0x1e7a03ac1cd01ba 0x20d420883d10002 0x116c3c487470ab2 0x7ac32e801508be) (w 0x70e0e680dd0f46 0x1d4092827d00c9 0x37438681c508b6 0x9f407b40758386)) (q (w 0x1d434080bf00ca 0x7140f2845b0386 0x3740f5865d0e1a 0x142c2a880f680eb) (w 0x9f423a841f053e 0x116c05f80650326 0x197438681c503ca 0x5419380dd03d6))))) (q (q (q (q (w 0x1d43ae81090de6 0x2a3406885a280cb 0x1d43ae80650d02 0x1963a4878b002a) (w 0x166c1dd86cd0821 0x1d6287850b0b1e 0x2102032c0650ef5 0x37636087c30352)) (q (w 0x37442081a500f5 0x19206ec6c10f86 0x28407c40f794a2 0x2bac081895081f3) (w 0x192092c2730c56 0xb0c53841c3931e 0x114c09341c5858e 0x1df451287750ef2))) (q (q (w 0x18d404286f0824f 0x11740c780b68397 0x49431040b78302 0x63e5508798824b) (w 0x1920e6c9210e45 0x259434141ef9106 0x86e1c580648433 0x192116c4a700c9)) (q (w 0x124c21042698836 0xa16251806484e7 0xe3214fc38900c9 0x84c03242a18926) (w 0xa8e47c80648427 0x192155c493083d 0xe1c03242af92be 0xb9e3ed806485af)))) (q (q (q (w 0x192175c6ab00c9 0x1e9403242f3934e 0xc361a9806485ff 0x2772119c23300c9) (w 0x124c4dd43178926 0xcf651b80648657 0x1921a0cab100c9 0x26ac0324343923a)) (q (w 0xd364c28064868f 0x1921a8cad100c9 0xc540324353923e 0xc261848064862b) (w 0x1921aacae900c9 0x11f403242f985f2 0xd6e4d6806486af 0x192112c22500c9))) (q (q (w 0x251c0324361888e 0xdae587806486c7 0x2a921b9c89700c9 0x124c4f943758926) (w 0xdf659c806486f3 0x133a0dac4930369 0x202c03243818926 0xe1e2f78064870b)) (q (w 0x1921c4c73700c9 0x124c061438b8c32 0xe3648c80648187 0x1921ccca5500c9) (w 0x8ec032410d821a 0x76e0ed80648477 0x521cfc4930ad5 0x21c03240158926)))))) (q (q (q (q (w 0xe864388064810f 0x1920a3c493028d 0x124c0e94215842a 0x7ae24981ea83a7) (w 0x75a0fbc1f700c9 0x124c0f941d78926 0x77e0ef806483e7 0x192133c26700c9)) (q (w 0xa3403241c18382 0x83e1078064851b 0x1920dfc1bf00c9 0x7ec032424b8496) (w 0x196230806483f7 0x1fea1d1c7d90bf9 0x86c19741b98372 0xe960e28932865f))) (q (q (w 0x2d641d28015065d 0x1f4c11f43a581a6 0x208c19580090436 0x1a11fc0d3074a) (w 0x2562003c1ff03fa 0x1e5436e41fd86ca 0x9c432f41ff82f6 0x46c38042718e4e)) (q (w 0x13aa1d2c6f70c8a 0x90412280670442 0x90c2b1824080cf 0x2408a87328443) (w 0x1a9408385a88753 0xc2e1858a0a820f 0x44a1d7c6ad1081 0x2a4c38c41138242)))) (q (q (w 0x1004089c1250226 0x544522816e8783 0x46c32b414d829a 0x4d20b7c7750e3e) (w 0x21641b289ed072a 0x8cc06a868a872b 0x1a2c1a881fa87af 0xc434541fb87ae)) (w 0xf5e10d838507de 0xfae37086eb10c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436942665992095992667242470617527246651421),(1,1917106),(2,14647012050793696149510),(3,8412526042863006523531),(5,113259362467887),(6,837753097937174585),(7,1753174),(8,589388002770738417019819339684221330645021),(9,15704932439),(10,1917043),(11,217903744076362339420958097439),(12,1053957774009122844),(13,15436537953),(15,66497783087353573571510412),(21,581878367236815642465275215894),(22,111611974123661),(26,114363101970571),(27,106665178685597),(29,8633859946850014077069),(30,118209782210715),(31,32947139713123221101887532),(32,1040455770481967273),(45,7674566196924947456136),(46,128655343976476),(48,12550815901),(49,282270278373169389826809610246),(50,8671010163818981802098),(51,421969577253844349444863903249165602570274),(52,465561775529117575319551556915063255744546),(53,282270278373146871828672757766),(54,8744783628215493673154),(55,8117414156033902870561),(58,86748064946293707244830742),(61,15704997952),(63,129203287859339),(65,1277980),(67,1022435323584626802),(70,10604183585),(71,100066161795102),(82,1053959973032108121),(83,1425454),(86,102266795671609),(87,7969808679346279465096),(88,873801694353506442),(89,12214730809),(91,8597155625830064529556),(96,1053955574984990751),(97,8670933587778755190899),(98,968376734893449369),(108,8486430098996811202592),(110,127005874454574),(111,390660774542806199975480254115423709274138),(112,12215058489),(113,1657451112078770224),(114,61056435924611024069853206),(117,569514683359232170312969084960),(118,8633950027639795433610),(121,240186967199489090452979965979),(123,1058472919313989746),(124,64684246680384153739993227),(131,85771168260127),(132,1695927),(133,10604445729),(134,102816619053134),(135,299615645461932311582196629529),(137,10470228001),(138,86870680412193),(139,10470162465),(140,113256207884352),(142,10201727009),(143,85769423659067),(146,10200817688),(147,8486322012607902048303),(149,842260551895359521),(150,19647258394225192691089440),(151,12550627440),(154,12618036865563303231567),(155,747805852612901954708832616486),(156,13020487818),(157,13020520586),(158,102266796671155),(159,1859722),(160,34155991687204313848086545),(163,117661301424243),(164,13020504202),(165,128657626120331),(166,8670843513038905409703),(173,1026919682832433320),(176,10604478497),(177,15436537920),(178,1035945575864393792),(179,8523229028602338467990),(183,126454307012641),(184,8633913983448204361744),(185,127008761127078),(186,10671579200),(187,10738720832),(188,411078048925822023393198867443441444667426),(189,12215115830),(190,1035941171509780551),(191,297137347494716231541116469282),(192,1908873),(195,127008761372879),(198,6491138632567066771701514558128160),(199,128658296356969),(200,279803768576604373966018437152),(202,64473683330876377718920003313610309666),(203,963869287847886937),(204,102815008759953),(205,1058472918575931567),(206,129207784300717),(207,842260551761535062),(208,8670996659617236730030),(209,1040455772025569327),(214,113260301500449),(215,277330306866150144393750085666),(216,1053944579131490442),(217,1053944579064422538),(218,117660227362905),(220,91277921235013572783104045),(222,1058448728715903022),(223,1058448729051324530),(224,8412683671597669859442),(225,124259243802738),(226,129205704024239),(227,8412557569709665673355),(228,2332724718724998253256490438705158),(229,819738702582046743),(230,13208904651217364893760),(231,1058471271925932171),(232,846820507706706249576388157522),(233,102266796138550),(235,15369453683),(236,849263441162063704976221536281),(237,842273745968218226),(239,8671010148973158686834),(244,1053944575506980951),(245,12483534963),(246,87421711753366),(247,1062978720179241074),(249,13087752307),(251,1058464120469282930),(253,1017931725500465206),(254,34155733468823776722993184),(255,12214255649),(258,1396207697397170198),(259,11437373171306787553299),(261,837722862441324602),(262,6862904951883411439632),(263,571996610391591634844800704626),(264,15705006261),(265,102816619585650),(266,1058466873141117042),(267,6774587281134563385326454354542662),(268,711652310518538270),(269,14430134386),(271,1349350269887736204471605127866178319371632672),(272,767611684168065468537604784168),(274,1058472919582457970),(275,14094147738),(277,111229661834623443360555056),(278,134155586650226),(279,103916131229862),(280,1058470172011610250),(281,1017931725769457778),(282,12483125315),(283,1916979),(284,279805582297415733729571758112),(285,842273747108970610),(287,118210050777247),(292,117570471175457090184601610),(293,1022435326671708274),(294,15704997955),(296,711652308370792478),(297,11843354684208932642848),(298,257522661221303457866307723295),(299,102816619552880),(300,927827290380279867),(307,842273747042017394),(308,129208120270962),(309,87421510426769),(310,11437526291493953937430),(311,12987052816778924843040),(312,10469965857),(313,15705333875),(314,12416630957),(315,8670996654669434552514),(322,124808731189362),(323,12618117929805699014681),(325,1058472920455176386),(326,71032915325061543570718834),(328,103367622153040725921095702),(330,12618117935304398225478),(335,14295916658),(336,117661972979827),(337,118211057238130),(339,103915124400186),(340,98967590600816),(341,15436898419),(343,8670811988389457387634),(357,14794739153262386675778),(359,1035914782559707169),(361,12987543773460409483296),(363,124259244089458),(366,3579060206902842753046),(367,10884029392041627942946),(370,14564376781),(371,1058473471284658290),(372,128658229903540),(373,124259109585010),(374,11409891374),(377,1062978720179503218),(378,279805884528870633537433624608),(379,1035946125889749142),(380,124257364779122),(383,118761685827698),(384,15975668589031089176608),(385,15772459215),(388,118211527385202),(389,127008157278374),(390,972895730905194610),(391,837753099548024890),(392,129206173646986),(393,1040450275608486038),(394,128107534303346),(395,837770147146154099),(396,113811937116298),(398,1486246156249423882),(399,1860035030454779974),(400,10201276503),(402,1062978718568669323),(405,6899902034917157068915),(407,8634044613675988369522),(409,13245271208861257801798),(412,927841585306673206),(414,71032952232058840738758770),(415,11437373169657520111647),(416,134155586953330),(417,1099002566443196530),(418,1026934528051527834),(419,124256962101362),(421,15906521293),(422,1017928976990388338),(424,118208976740466),(425,118761685434482),(426,1026938922876452978),(427,1058472918307479666),(429,124257096343666),(432,74055451266559894323773554),(433,8523364149785164693618),(436,13825605713),(437,1099007517198532722),(440,2028478670243140771177216585777168),(441,968361341126533234),(442,12483190880),(443,113262180851790),(444,102265185525790),(446,968370688653090930),(447,1271282688770091462077457424766480533688680471),(448,963881383482187891),(449,1522279351851835410),(450,120960709116018),(451,69823878770938177635582066),(452,1042382087290659613793833115686),(453,107214867447922),(454,842273747041992818),(455,10551929453568162258970),(458,562165912425303196434723913719253702295586),(460,1058473471284396146),(461,1058448728715944075),(463,842273197286178931),(464,15369388146),(465,100065222270992),(466,102265050841121),(468,13087522849),(470,279794095989347741577211330592),(471,87421711687744),(472,100949475365906288218857546),(480,14832304161),(481,129207784300683),(482,91267048939569),(491,990910127736242230),(495,8412692696941886718105),(497,103916332564659),(498,968390482211307670),(501,968383883262181430),(509,30226576963107594317611036),(514,1026942224498704541),(515,12550660119),(522,1801504180029521972),(523,12483379307),(524,8412710711340798976150),(526,842260002139545633),(530,15704998026),(541,127008962429102),(542,837753100084912186),(550,963870386419859479),(551,702637414682206241),(563,127008761045158),(565,130305953980587),(575,71032804635587153480974530),(581,15369224225),(582,13577312604388730609711),(587,130568453148416927244681254),(589,93696068076206599713513494),(594,10671538315),(606,1020099166546597742856454406176),(614,217710953578554),(625,14351864145614343323654),(626,126458200187082),(627,14499438098204019736582),(628,14315123789751604543522),(630,819740898450939932),(631,15089733908562725388294),(633,279805884750272098667825020966),(635,2810167),(636,3547439),(641,3514649),(643,188030850195478),(645,3383583),(649,16926990787607296603275286),(650,3547423),(653,26296202859679909463449626),(654,14499591248083033849922),(657,96718529974000387191210001),(660,11031603344631304355874),(662,106664910119050),(664,3481903),(666,26599578134329822517215302),(668,963869287847886934),(671,1589801458478759958),(675,3547447),(679,1130563),(685,3547457),(688,107214061781023),(692,15052993570294320398402),(699,10604331038),(701,29319845686869884500394006),(703,3481935),(704,3514703),(710,129206576603275),(711,3449175),(713,3514711),(716,15436169318),(720,34156139369260889183739936),(723,1130608),(725,401447),(728,1040450275608510671),(729,31435871654542306642878486),(732,120959836577951),(733,15772278985),(734,129205167055014),(735,1062978719843836079),(736,113257751109663),(737,1130616),(741,13208413754460270772294),(744,26296534923593984359268377),(747,15704604778),(749,36574286124867380446691360),(750,1876106),(754,15705358563),(758,127008761200778),(761,10604380193),(762,11806208973589243494429),(770,927841589400092719),(772,102815008776304),(779,1035930730847658123),(790,1053921484755968033),(791,128653464518689),(792,128653061865505),(818,14362542169),(834,34156139369260888915304480),(835,279794095952431733781381193750),(837,12214943798),(839,12483379258),(841,10671538240),(843,571996609764109550677863374870),(846,13825556558),(847,113257214238751),(848,14315123807345938333762),(850,1130592),(852,15772303499),(854,87421711687819),(856,927828391167139870),(858,299615645461891771489036132384),(861,127000640020519),(862,12987052816778589241376),(867,115462278439071),(868,113259361861679),(869,113254932553775),(872,102816485294234),(873,6715425585332478287929),(876,11806425149670160793647),(895,963872582959571002),(945,106665178685611),(946,1589895470011703334),(959,85769423691809),(980,9664077871),(981,12322934001327489499206),(984,1026942225639678146),(985,15772278865),(986,13893189833),(987,11677589535),(988,3383655),(989,1292580927314640918),(990,113262785183791),(991,11142342363015744405542),(992,19647258430245742634549270),(993,127005875364010),(994,126451421356128),(995,126454038577241),(996,69518842983037269615321177),(997,36573843362457421347078166),(998,12987435652984156684320),(1001,15369650290),(1002,3449209),(1006,107214867251356),(1007,3383599),(1009,113260301778991),(1010,36574286124865180886564896),(1013,2892063),(1015,127243907148985244444270679),(1016,299615645646426784365235789894),(1017,36573843430029008950460454),(1018,12550750365),(1020,3481959),(1021,11142297321521979711530),(1022,111225344855148633803726895),(1024,129207381934287),(1025,15839617219),(1028,1040456873416392902),(1030,129758144053387),(1034,11806425149669892284448),(1035,96722588789153246367678496),(1040,13020586122),(1041,118209782210714),(1042,11437526296992653131814),(1045,29319698112917294823981078),(1048,106664977424522),(1049,14362427478),(1050,3514721),(1051,2892097),(1052,14161338506),(1053,3449143),(1056,1130560),(1057,837756952402681914),(1059,1040449725382910154),(1061,127008023109834),(1062,1802435),(1063,3383607),(1064,36574286084320138514333728),(1066,215419400557778545337688121373),(1067,26599578080272879938953242),(1068,3383639),(1069,3088727),(1070,2547999),(1073,125359158264002),(1074,117659958714422),(1076,12214599737),(1082,1400667868462891030),(1083,12550660246),(1087,14430003350),(1088,819738700904136727),(1091,3383631),(1092,1508759207657734176),(1094,2941271),(1097,13208413754460270542886),(1101,3481969),(1106,96722736381154319414001696),(1108,1544801199621603384),(1110,279803768724178326555694850080),(1111,12550668447),(1112,12483190848),(1114,123314123386407213708361757),(1117,927843788423381039),(1118,1058472368484507787),(1119,120960373448863),(1120,927843781712404511),(1121,12654903332112488210463),(1122,13872496542762075086873),(1124,13208332681418425950255),(1125,129207784399021),(1126,113261912113209),(1127,129207784136843),(1128,15772278982),(1129,12987449133545864831007),(1130,7600783725329784504367),(1132,13086695479),(1133,1026936177319018690),(1136,19647258430258388293386262),(1137,710614156725252678529719926816),(1138,240186664156269352916145717279),(1141,1597594),(1142,129206710821018),(1146,113262248288334),(1149,3449191),(1150,8412710711340798935190),(1155,1693488158186733624),(1158,1695939),(1160,12987016787981637378080),(1161,10738720907),(1165,12987016787981636993041),(1170,968389930576674995),(1171,118211594494102),(1172,36572404367797585294180384),(1173,19647110851799450076315670),(1174,36574175471422335722389542),(1176,26599578134303431016529942),(1178,36574286156395326617550880),(1182,1053963273178300620),(1185,29319698144468883111936022),(1186,10551803340134145040406),(1188,15772434637),(1189,990907379225968796),(1192,10738720925),(1193,10671595665),(1194,118208171548817),(1197,1072087206259336866963938205728),(1198,13577312604388730871887),(1204,129207381516427),(1207,936862534161621046),(1209,34156139369260889183813712),(1210,500915750973232424705161973518060919259202),(1211,113259362123823),(1215,13557522589),(1217,12483379315),(1219,1053944579131490459),(1220,1058449279075737739),(1221,11437373169657520209951),(1222,100616052662425),(1224,36573843362462369485094944),(1226,34155991687204313848217632),(1229,827042477460455760500823244872),(1231,127558852821031),(1232,106392187177829944342790176),(1233,2744641),(1239,87421711761553),(1240,8296332496021207130562548075782162),(1244,129207381500043),(1246,100957481266335730660638790),(1248,11806704430571753766944),(1250,8523422704279318225090),(1253,129207381745803),(1255,1058456975657222283),(1257,8560329705972183711912),(1261,127008761258150),(1264,1441253589946597408),(1268,15772287183),(1271,1040432681274695830),(1274,1062970472500002995),(1275,108202698242195238399959087),(1276,8670987639222433071242),(1279,113643491624268673533354039),(1280,13020553354),(1283,10671579232),(1284,123616834470152191827386402),(1288,8523413693780991590574),(1294,113260301647919),(1295,13557293213),(1298,1035927976296177703),(1301,74051170959814380025741344),(1302,79172354039855),(1303,113259362254895),(1308,125904685228079),(1310,113260301385775),(1312,102816283967647),(1314,129204428857483),(1316,98967590600768),(1318,102816082665626),(1324,1026919682966642856),(1325,11806425149670160719904),(1327,87421577068602),(1329,1914087023149891622),(1332,103366643761311),(1336,1058470170803527855),(1338,129758144512139),(1339,12987016787981905813536),(1341,111225640025577860217970735),(1343,120960373448861),(1345,1058472916629209118),(1347,118210050842783),(1349,873801694353678490),(1350,1058471270650757274),(1351,128656686399566),(1354,127008760987814),(1355,15704998008),(1357,8707921672960638042284),(1358,128655343992862),(1363,1058472370632253579),(1364,1058470170803585162),(1365,12483190896),(1367,1026919682631073959),(1369,123615100178952994481725446),(1371,129206710657163),(1373,128655344189494),(1375,127008761110703),(1376,1040432681274720431),(1379,8523413693231168676009),(1383,83570400698401),(1386,927840490828922958),(1387,8486430115490425069607),(1391,15704998003),(1393,98967590600800),(1394,1035926881885814886),(1395,1035927977906790439),(1406,927843785537609759),(1407,15704998000),(1408,128658297012326),(1411,1040449725315760209),(1417,1884256),(1418,15772278855),(1419,102264246001680),(1420,102264782872600),(1422,128655343943704),(1424,87421711687776),(1427,14362214489),(1428,12483231859),(1430,117660227149882),(1431,15704997984),(1445,129208053055695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f41f0817b0139 0x86c1eb83eb05a2 0x15ec33342d18dd6 0x1a2c4b780d106be) (w 0x179437388ed0172 0x7ec10d81ff0b62 0xd4c03e83d707ea 0x268437343e185a2)) (q (w 0x190c4a2850b0b36 0x3440fb86db0cce 0xfd40ff868b156e 0x1b8c1a9807d07ae) (w 0xf8610d82d107c2 0xa8c196813f03f5 0x27142f243e187c2 0x1bac16882ff03f6))) (q (q (w 0x7ee1f086e107ae 0x29dc2cd8865063d 0xc7416483310706 0x26c401385790b16) (w 0x7fc36f86890f56 0xd9422f81fb001e 0x166c43289108593 0x7ec0ff82c9110e)) (q (w 0x4d61c981348593 0x3c04482c90de1 0x1382164c6e703f6 0xdac11683e707c6) (w 0x24d423b84ad05e6 0x1bd437383650d0a 0x9a41da81ff0de2 0xb8c37682e708a2)))) (q (q (q (w 0xb2416d81fb001e 0x33e067832a8593 0x2102139c5bd04e5 0x27844f742d1889e) (w 0x5b41398abe85cf 0x29c139846685e7 0xc760e2813884e7 0xbcc0678273002a)) (q (w 0x98c15840cf814e 0xc7e068868e84e7 0x19e2129c25304e5 0xb8c496432b880e) (w 0x1e3c0cb86d302be 0x14e419e86eb15ca 0x10cc16a83410686 0x5640a98a49085e))) (q (q (w 0x10b42df80a702ae 0xcc618187550862 0x29c51c80c30bb9 0x1d54218842d0b7e) (w 0x30e3c383310606 0x29c0298a870cf1 0x1d54218842d0b7e 0x13e424b43038606)) (q (w 0x1b4c0c984530ff6 0x2b940af846f0f1e 0x30c18186eb0876 0x16fc05381f10662) (w 0x54c5248431085a 0x30e3c3815702b2 0x122c18d8a1f0ca9 0xb8c11c85350236))))) (q (q (q (q (w 0x1d5419e836515ca 0x65c1bd813d0212 0xd041d087d30a72 0xb5421680c303ae) (w 0x54c524842f0866 0x1e1c3b9815702b2 0x90c4c5832a8187 0x114c26285e30a8e)) (q (w 0x29243c786d3032e 0x54c0ac81570a72 0x80c3c38ae50dd6 0x54c0ab83410006) (w 0x10b421980150686 0x75e0ac80c305d2 0x50c427899f00cd 0x214410f8551028a))) (q (q (w 0xa9c32a811b04e6 0x1a9c21784230526 0x1e0c26587730e6a 0x1bac3e9837b0a72) (w 0x2924369878f03ae 0x5640cb82e90686 0x30c21980150682 0x19e0a98157085a)) (q (w 0x13841f48a8b13a5 0x1f4c1a181d700ce 0x564061801505d2 0x10bc2198153085a) (w 0x1a92033c7390862 0x22a41dc40c3822a 0x51616283448287 0x3a0a9c1110e45)))) (q (q (q (w 0x4240514157877a 0x65e46183b882b3 0x23420ebc13b0621 0x86a10fc159077e) (w 0x56610f8159002a 0x175c09d8a41082d 0xca419382c51042 0x516033814502b2)) (q (w 0x1f416d83bf02ad 0x4ec18c415786f6 0xb140a280d301a2 0x164c0ab414582b2) (w 0x56603382d882af 0x106210fc06707bd 0x19c431423980ce 0xb560338808854f))) (q (q (w 0x101216cc0670f61 0x19c1a242e980ce 0xc4603388da8607 0xe1a18cc06706a9) (w 0x19c0ad432b80ce 0x71e03381c682b7 0x73a198c06714b1 0x19c23f41cf80ce)) (q (w 0xd0e0338aae867b 0x2a32036c06700d9 0x19c0e0434580ce 0xa36033828c8383) (w 0x9da0d0c0670341 0x19c003427780ce 0x19e03b80e6800f 0x141a03bc08504d9)))))) (q (q (q (q (q (w 0xc4a073c72d0122 0x1cb20a2c5b1028a 0x14c361426d852a 0xd564ed81588627) (w 0x8e611c807d0af5 0x1cc21b5c451120d 0x22bc33683838222 0x1d0c38888150206)) (q (w 0x1ca41b1826c870f 0xaf415d82b90f56 0x1f4398874b0e86 0x213c44388590486) (w 0x15441c3426d8406 0x1d2c388826304da 0x1d2a136c003002a 0x10fc2db8547104a))) (q (q (w 0xae4136873b02be 0xc1018711057e 0xae4464426d88be 0xd143944363857e) (w 0xad42a888870f56 0xae445780d30206 0xe1e0f882b70576 0x51442383c911a5)) (q (w 0xd8c394873b064e 0x1ee441a805301ce 0xad42a8855910b2 0x1cc41c3866d0706) (w 0x1d2c131874303e2 0x1b0c136873f0e22 0xe1e3d5873084db 0xd8c1c9c5b50b02)))) (q (q (q (w 0xae411982690e76 0x1d0c361823d0576 0x132413682350e7e 0x1be21d0c26d0df2) (w 0xf5e13683b58992 0xae41db83d10e61 0xe1a1dbc72d057a 0xedc1c3c5910afe)) (q (w 0xaec15c83a10e96 0x9a40d043a18e86 0xd8c39f873b07bf 0x9b4361823507ae) (w 0x16443fc83a10e52 0xaf415c829486c7 0xc9c2dd8310852b 0xa5439683e18436))) (q (q (w 0xf5c1b1873f0e96 0x1ca413682b7046a 0xc4211ac7310742 0xadc10d8327061a) (w 0x8f430b854e84db 0x9b414ac24d046a 0xd2c192854e84db 0x9b414a82770436)) (q (w 0xeda136c235056e 0xae43a585cb111a 0x9b439d8743057e 0x541938a7084db) (w 0x9b415583b5046a 0x1d2c1c985ca84db 0x1cec15f82bb0572 0x9b613687290e86))))) (q (q (q (q (w 0x1eac1b2811b1111 0xfd420087310c92 0x39a13bc2bb0572 0xae4067866d070e) (w 0x9b40ea87430576 0x268c45240cf846a 0x1d2c39882630f56 0x8fc33687110706)) (q (w 0x1d0c15d82b9019e 0x8d426486f9002a 0xa2c1c0854e819f 0x1be40678729064e) (w 0x9b415b84c9002a 0x1041a18a94819f 0x9a40d382f91196 0x9a41e1854e8083))) (q (q (w 0xca418140e7846a 0x1eaa0d3c82101aa 0x1cc413189c11346 0x1d8c0e3871102c2) (w 0xaec15c8821006e 0x1d2c11a8743056e 0x84415b81a70e52 0x33c073824d0006)) (q (w 0x104119403784da 0xf443a5404184d2 0xae41b28535019f 0x1ca2073c2bd0576) (w 0xdc36f80e70212 0x39e3a1872d0e62 0x1c4413b814b0a9d 0x69e073821b0e86)))) (q (q (q (w 0x153c1a8832d0449 0x1d2c2e5873b034e 0xae43d5857d11f6 0x1d0c39882bf0576) (w 0xd7c11c41a781ce 0x4444f481c787ea 0x23b405c803d0cda 0xdc36f87111002)) (q (w 0x1ca4073821b0e62 0x71c01a4235834e 0xa4065866d02c2 0x52c15180b9007a) (w 0x1ca411a854f0652 0x1b7c073821b034e 0x2afa014c731006e 0x31c411403584d2))) (q (q (w 0x1b7a01ec0370dbe 0x17fa073c0370212 0xae429a836712a6 0xf439682bd0576) (w 0x7b2073c0e70e52 0x39c1e98623012a 0xf439680370dbe 0x7f43a1403d8e62)) (q (w 0xaec15c81090e52 0xdc36f87110236 0x2a1c37c40cf819e 0xdc36f80290992) (w 0xf432480cf0e5a 0x1fc43a5403d8e62 0xae42df84770e86 0x4243948015057e))))))) (q (q (q (q (q (q (w 0x132437c80370dbe 0x42439483130052 0xdc36f803d0cda 0xa439d82ab0e62) (w 0x51416c8846819f 0x1be417980ce81cf 0xdc36f80290992 0x19b408487290626)) (q (w 0xa601b86df007a 0x138201bc3c30639 0x1c2a01ec3ab0806 0xdc2de40cf84ae) (w 0x6c1ba4037802a 0xde15580370237 0x1f42ad83c505cd 0x374488882b0b4a))) (q (q (w 0x69e1b2816d03aa 0x6d421e8099062d 0xddc0678375034e 0x5401b816d0336) (w 0x2bf201bc1090992 0xde01b80a70212 0x14fa04cc5bd0f6d 0x33e2ed840d0932)) (q (w 0x132443b831f0201 0x35e06b83f08337 0xc9c0d0884b0555 0x132400a80a71176) (w 0x15dc50087b68343 0xb0c19381b58d3a 0x28020e3c19b002a 0x243455441ed838a)))) (q (q (q (w 0x4fc2bb80530d3a 0x260c0e381ed014e 0x1a720e3c0150336 0x2662bb81390132) (w 0x26209cc0530431 0x26600a81d7064e 0x26433781c50ac1 0x4ec1cf4099802a)) (q (w 0x26404d80d311d6 0x144a04cc983038e 0x924271815d0176 0x7940fc84e903ba) (w 0x9cc15a81bb0536 0x41402783750002 0x22c405681d306ee 0xaac3e1884b1556))) (q (q (w 0x19a40d081a90786 0xcb401083b3098e 0x1a3459480150132 0x13240f586450e06) (w 0x10f406740218052 0xf040e9826506ea 0x208c03e8b1907ea 0x3440cd809712d2)) (q (w 0x132400a8b290042 0x6ac4e740218132 0x5404c832d0042 0x26619382a28043) (w 0x91c19f802300c5 0xa428a8547071e 0xe641b5822c80c7 0x80c0ae800304d2))))) (q (q (q (q (w 0x20ec3ea8243048a 0x20840188310819f 0xc10d8319124e 0x2524146403190fe) (w 0xc4134887f06a6 0x14402584e28063 0x217407a419b8052 0x44400b41a18486)) (q (w 0xc1098afe802f 0x8a40d741bb802a 0x71e0af8076835f 0x13ba002c0290009) (w 0xa44ba41d78052 0x7b601483fa83bb 0x1a8211ac0290595 0xa42b442398052))) (q (q (w 0x936014851c847f 0x139a12bc02909c5 0xa4559426d8052 0x1a6014806884ef) (w 0xfa124c0290491 0xa445a403f8052 0x1ae014806a8517 0xdfa14ac02906e1)) (q (w 0xa400842b78052 0x37e01480de8023 0xe52000c0290001 0x4bc18c40298052) (w 0xa4c13088e08573 0x29a431a8acf0406 0x1de439180971482 0xe3437882b900fa)))) (q (q (q (w 0x98609785a706a2 0x29c368800706f9 0x19fc021860d00a6 0xd44194875b04c2) (w 0x86c09785a707e6 0x4ae095841c8087 0xc0a097c1ab03bd 0x3f20efc3290012)) (q (w 0x1eec1c74261863e 0xff41c242b98122 0x11cc55382ab00da 0xbc1948009039e) (w 0x2b7c11942bb83be 0x354084832909ca 0xaee15d85e503be 0x77c06880cb02c1))) (q (q (w 0x35406883788197 0x89454e42bd83be 0x34406a802f057a 0xaf619481df0576) (w 0x2aec54b81e910ad 0x35401780b9044a 0xb6c084884b001e 0x77c19482bb06ba)) (q (w 0xc420f4c2bd0196 0x1ed405c82b906f6 0xaf4065835d05b6 0x77c194884b001e) (w 0x7a40e980090576 0x32e08481df01aa 0x77e065813f0462 0x8e20f4c21b07dd)))))) (q (q (q (q (q (w 0x126c261423184ae 0x28f406e423984c6 0xb3416082d481bb 0xaf6134834c8577) (w 0x19a20a9c1530cfd 0x6ca15fc6f70222 0x4fc16a41b393f2 0xb2e09d82cd0582)) (q (w 0x1ef2166c07d048d 0x29c16182c50d8e 0xb0c0d982c106ba 0x1caa0d9c13f0276) (w 0x20ca16ac13b121a 0x1a2c15188d90a36 0xc11d82030512 0x7142eb82c3098e))) (q (q (w 0x15dc1d481b30276 0x2e447541b38276 0x20ca0d9c13b0366 0x1a141fa83d1070a) (w 0x11dc2d384530b42 0x1094401874d0d4a 0xb0c1d481b303e6 0xb2c2cc82d50276)) (q (w 0x20cc1e889728367 0x169c1a0836508a6 0x200c3a6847709b6 0xfd409f81f3084a) (w 0x1b1c2cc82d5109a 0xb2c16182c50366 0x6ce09d87330276 0x7ce42684010fb9)))) (q (q (q (w 0x5fa0d4c1a91019 0xad44888223060a 0x5fe2a8859b0566 0x9020b3c16713dd) (w 0x13c12b424182ba 0xa26156830084af 0x562156ca1d014d 0x297c07e407980f2)) (q (w 0xa9c4a542cb84f2 0xb6610d82ff05e2 0x16602f834900b1 0x1c0202fc2cf0ee9) (w 0x62419842bf857e 0x281a0c4c1e103c6 0x5620f1c0c705a2 0x19a2167c87f124e))) (q (q (w 0x1de2082c645020a 0x10040f4415382a6 0x44c06381eb05a3 0xdcc0f142e78216) (w 0x78e17380970632 0x78c0f584c90749 0x132408288b083c7 0x7dc061410583d6)) (q (w 0x58415f84cb0c5e 0x16a0f1c1e3020a 0xba4061801d0612 0x42c08180cd03d2) (w 0x78c1d485f302c2 0x16e14781e2803b 0x16c0b082a503c5 0x16e0f181610192))))) (q (q (q (q (w 0x78c02d81ab0029 0x3ea00ec0c3003a 0x44c04b82cb0256 0x16e0f1801d0206) (w 0x4745908121075d 0x7402d80c5024a 0x62c02c401d83c6 0x244c0cc842480b3)) (q (w 0x1c8431786310c5a 0x77453b405b8206 0x31603e80308187 0xc1c19a82350829) (w 0x2314262807300e2 0x2a40558411081a 0x213c28188350bb2 0x5410182430a8a))) (q (q (w 0x1c61ee82650006 0xaca039ca4d014d 0xadc4a140a9852e 0x326067859c8157) (w 0x20ec2c782390771 0x59c0c4418b8faa 0x1b8a0b3c16d13de 0x1d7a0c4c0910592)) (q (w 0x9220ccca7704de 0xc400740498092 0x2cb20eec07d0122 0x29a0a2c3c9028a) (w 0x7de02981e382ce 0x5fe1b2817f0921 0x29a0fbc07d03ed 0x8e60298235806a)))) (q (q (q (w 0x3d42aa827f04e5 0x19a124c8e3019e 0xbc01c809f045e 0x6c43e18167000e) (w 0x2da003c16d03c2 0x9a41cc89db00f2 0x12040f7402f851a 0x5ac3df83430326)) (q (w 0x188201cc35702ba 0x6a44104067850e 0x123c12d84771582 0x5b414486fb056a) (w 0x167c053855b1136 0x36c53b80530b4a 0xdc0f5864506ca 0x20d435e40378e16))) (q (q (w 0x205c000c5590002 0x117c0f58645006e 0x1c041b2870f0e06 0x201bc70b0dfa) (w 0x2ec12b400186ca 0xf6c1454079817a 0x1e4024857b1056 0xa6c0fc8a0909d2)) (q (w 0x12613982b5053a 0x2b40f586450002 0x1c0c22f80370db6 0x1c041b2870f0d1a) (w 0x5fa01bc70b0dfa 0x132401b40798b8a 0x77406486bc806f 0x1b6c056809f801e)))))))) (q (q (q (q (q (q (q (w 0x230405380350082 0x1c3c380870b06ca 0x9fc1c740b7806e 0x36e2aa850f04e6) (w 0x8e20b3c263019e 0x2a403c416b806e 0xf0c2e140798aa2 0x2a61348053014e)) (q (w 0x2cc15e837b002d 0x8cc00783d10de2 0x9cc321401784d2 0x2fc13f855b044e) (w 0x20ac2d2837b0172 0x5c1b28911032e 0x8cc00780a907a2 0x8cc007818904d2))) (q (q (w 0x2dc01b826902d6 0x33c06d800e802f 0x1b9c434823303ba 0x2dc00b877d0472) (w 0xc5200bc03704d2 0x93c4108399119e 0x2a613480310386 0x96420089b90d39)) (q (w 0x1f7c01c8064816f 0x1d6c05b88170aa2 0x1bf40548035014e 0xd601b80170e56) (w 0x77400783d10491 0xd437188cd0466 0x1bf43af87510eb6 0x5e01b8269002e)))) (q (q (q (w 0x5a01ac0b90689 0xb1c07340378212 0x2440c54039830e 0x2de2dd82a68153) (w 0x9bc2ce80a903a5 0xfd401c800f07a2 0x2a619381df064e 0x3c42a84010ca1)) (q (w 0x21a410481df0072 0x2ca405487010dce 0xde00b8327006e 0x32c01b82d50449) (w 0x5e00b834f064e 0x3bc06e40379162 0x81407b4039802e 0x169416d82830a8e))) (q (q (w 0xf4435e89431056 0x1b7411981dd001e 0x46401b82690072 0x5c38c87270dee) (w 0xe60658840806f 0xaf200bc017006e 0x33c2aa4037853e 0x10040b040a984e6)) (q (w 0x36c4dc86a481b7 0x5c08880ef02c2 0x10044dc811481b7 0x5c38c80ef02c2) (w 0x6643d0401781b6 0xcc0d840db84de 0x10a44ae40338f86 0x5c00a40dd884e))))) (q (q (q (q (w 0x3de00b8a9681cf 0x5b43e183510361 0x45607788bb014e 0xdec0b6803307e5) (w 0x20ac0cb80a70172 0x2cb40fb836500a6 0x1c043858115001e 0x45607380170dfa)) (q (w 0xcaa060c0c1014d 0xffc15383fd0616 0x5ae10d813f0296 0x69c05c80bf0031) (w 0x2a3c00181bb050a 0x2afc0b5800f07a2 0x6607781f302da 0x52c410813f0385))) (q (q (w 0x3020a5c21b0802 0x3dc07380170032 0x6600b8b2f022a 0x17cc08880070559) (w 0x64081801d02c2 0x59a003c01701de 0xc6400740198122 0xf240a582d88183)) (q (w 0x167403e80ce822b 0x4540a5c9110062 0x27c05686db0716 0x1b6c056870b06ca) (w 0x39c00b80ef0dfa 0x2a204fc00701ee 0x80c03e81a104fe 0x7ec13180030062)))) (q (q (q (w 0x3c00c8aba822b 0x3dc073809f022a 0x5c5978017000e 0xafc265862e800f) (w 0x5c0778007013f 0x4c43df86b2800f 0x4c60848006822b 0x59e065813f0465)) (q (w 0x5ae09880171575 0x213c24485d913fd 0x16744c582b50d7a 0xc06782030aaa) (w 0x24413180190e16 0x5c0b3800f02d6 0x39c07b8131000e 0x5c04f8017165e))) (q (q (w 0x5c03d400781de 0x119c0534007800e 0x1b6c05680488033 0x7ac32280010236) (w 0x2ca422f86fd06ca 0x1c385868d0e06 0x35c1fe806c8093 0x32c193846d03d6)) (q (w 0x3bc0f982ab0092 0x541ba84c9000e 0x13c00240499162 0x117c04c84cd0dfa) (w 0x2ec00d82330bca 0x89c3808645017a 0x1b634680b90436 0x2661e8836501e5)))))) (q (q (q (q (q (w 0x1bf4171870b0e02 0x1b400787070212 0x27e00380490e1e 0xdec00882270c89) (w 0xf444ff81430bc6 0x1c2c22987010122 0x3c04f86db015a 0x1c387870700da)) (q (w 0x2c4a008c0b90092 0x27e003806d8036 0x238403e80910181 0xec205dc4ed0c86) (w 0xef42c8877d0afe 0xc9c048875f05c6 0x1e5c54b87a10dea 0xce435e40bd8636))) (q (q (w 0x21642ad859b04e6 0x3061e881d10b2a 0x1bbc0c782631321 0x2c4c1e880c1064e) (w 0x7a41bd800f017a 0x2ec200822707e2 0x2fc141827f013e 0x3bc05c80110996)) (q (w 0x30a008c049000e 0xf641ed889b106a 0x9cc4c885570ab2 0x50205dc36508a6) (w 0xe242aa40bd86de 0x9ec0d040c1902a 0xf416740c38f82 0xa4c4a5832308d2)))) (q (q (q (w 0x9cc2f282a70622 0x7ec1198353124e 0x7f201ec1f30436 0xc4206bc68508c6) (w 0x37c32f40e78646 0x29dc1fa821481bf 0x39e073821e81e7 0x2041a989270c72)) (q (w 0x169428a80f500fa 0x86c3d0877d01e6 0x1c04079870a81ef 0x166c01e807d0186) (w 0x98c07781f30aa2 0x1f417b403d83f6 0x3dc01e850b01ea 0x3bc0f9821b03f6))) (q (q (w 0xd9410b403d869e 0xe443be80db05ba 0x1bd417182b910ae 0x1c3c687970f42) (w 0x14442bf834f013e 0x4407a850b0b36 0xa44488879281ef 0x166c07b8b1307a2)) (q (w 0x3d4287850b0b1e 0xd3c01e800f0312 0x12404f8011000e 0x100406f403d88be) (w 0x37e35c878d07ea 0x20041bd8b150779 0x3dc06f877c81ef 0x2441c7850f0b1e))))) (q (q (q (q (w 0x1bd43af83e1001e 0x37e07781f30e1e 0xd4c49380e70c4d 0x1bf4061807d0102) (w 0x86c0fd83e104c6 0x30a073c0ef03e6 0x1b8c37e88cd0312 0x1ecc35e40c38092)) (q (w 0x3c5a580c281ef 0x1c01e80df01ce 0xf6024809f0022 0x80c131851b001d) (w 0x2a5c0018abb0466 0x4404f803d0bca 0x29a008c049000e 0x2e4072403d948a))) (q (q (w 0xd41c7409f81ea 0x3c0b28098806b 0x2fc32382d10e2a 0x73204cc6f70172) (w 0x8cc1e3841305b6 0x1ee407a806d00fa 0x3cc2d2859b0a2a 0x12404c87130436)) (q (w 0x1c9c00387150e46 0xadc415406d8022 0x1b400740bf87a2 0x1c8c08c8099017e) (w 0x1bdc34880490e2a 0x1c64003871f0e4e 0x1ec00880390022 0x1c58940118022)))) (q (q (q (w 0x1fba024c0110222 0xf442e285c70052 0x16442d58a628053 0x59438a871f0522) (w 0x114c01480e301e2 0x1c5408287230232 0x3bc003871f0d22 0x3c02487270e32)) (q (w 0x12401c8011003a 0x460fc82b4800f 0x42014c20b0df9 0x1fac04f401184be) (w 0x126065813e8073 0xc9c07b83d10071 0x1b6172828c8073 0x2b5a04cc2c70575))) (q (q (w 0x874035409f80a6 0x57c0268247048a 0x8400740238046 0x151c01180f480d7) (w 0x99426240238a2a 0x15413684fc817f 0xb8c06e821680ab 0xf3c1e5836514ee)) (q (w 0x37646780fc8187 0x37e068832d028d 0x38e07987650465 0x30e07980c3001d) (w 0x39e2ca8547038d 0x25c49e83f50f99 0x8cc10d80870496 0xb0c1638474810f))))))) (q (q (q (q (q (q (w 0x77a077c0090366 0xb8c05540b7816e 0x187c05f870e8157 0x3c609e822c817f) (w 0x29a07ac13f0bd9 0x5b40534105834a 0x4c60b480a68237 0x29a09fc1d513a5)) (q (w 0x75454d41419402 0x3b60ea80ec8287 0x29a01dc1d50075 0x674053414782b6) (w 0x59e0ea8a1082b7 0x29a0b4c1d5041d 0x22f4053416b838a 0x5fe4c380a682db))) (q (q (w 0xf7a020c041014d 0xcc053418783aa 0x29e00e800e8067 0x2fc14386bb00ed) (w 0x1de387861f061e 0x19bc05fc3e11695 0x1a20c4c00706f2 0x244420580a7026a)) (q (w 0x17844438859106a 0x1a622984c50bb2 0x85414c84010c75 0xf4405386730176) (w 0x62433886b100d2 0x19a422f867f06f2 0x19d433786770cc2 0x23c335867b0d06)))) (q (q (q (w 0x77a034c23d000e 0xaac193846d09aa 0x2c5c09482608177 0xe9408780bd1632) (w 0x1c2c37e845303d6 0x22c413187010e0e 0x2ca405d80690992 0x2b406086f68177)) (q (w 0x57c3878453047a 0x2ec48680be8183 0x5b40778140817f 0xf44055410f847a) (w 0x114c0af80e30e2e 0x1c6439181190e2a 0x1bdc34887130e3e 0xa041d640e3847a))) (q (q (w 0x7c40af80c10ff6 0x4d640a85510fbe 0x1d5c1b280f305a5 0x156441a81350e7a) (w 0x43c05f80bb102a 0x47c129800e81e7 0xcb41fa84010546 0x1c2c2d380d112d2)) (q (w 0x38c131806901e6 0x34608780bf0176 0x3443ba81350ef1 0x2fc05d80e304c6) (w 0x142ba40d1821e 0x151c2c089bd040e 0x1442db85b50666 0x57c2798893004e))))) (q (q (q (q (w 0x46438a816508a6 0x1a4438f87190e46 0x9ec41240058dee 0x156c2a386fd0db2) (w 0x27fc3f985e305c6 0xf44131845302be 0x10044b48598804f 0x25a42d3405182de)) (q (w 0x144013877f0802 0x74053800500d2 0x117c05f810f01a2 0xf341ea8230804f) (w 0x22c049804b0666 0xb8c2d989f70fe6 0x1de451287510f8a 0x9c35187710eea))) (q (q (w 0x74053800504c6 0x2fc22f823d01a2 0x30c4884005821e 0x256c2c185a50b9e) (w 0x1d7c3a6870f08be 0x1c9c3d081f10f2e 0x10044b485c2804f 0x143be802704e2)) (q (w 0x2ec03480bf021e 0x9e0b28066800b 0x48c2fd8843135d 0x12e38086f7074a) (w 0x146103819b0329 0x1bec334831f0689 0x19e00284c9002e 0xad40f2803d0281)))) (q (q (q (w 0x1bf40f586450002 0x1c3c37b80ad0e16 0x117c38186fb0e02 0xf611e80670992) (w 0x19e002801706f1 0xf403384c90095 0x1044583800e807b 0x1bf40a280f7064e)) (q (w 0x1c0c22f87010002 0x19142ac88350e1e 0x2b4385881503d6 0x1401e823d0dee) (w 0x7ac1d240018992 0x1a5a000c4c90002 0xaf421e861f077e 0x8f4018807d012e))) (q (q (w 0x413480171506 0x28201ec70f000a 0x80408080678252 0x20840a688cf01ba) (w 0x640988343068e 0x2a0c020826902b6 0x8f4002838b002e 0x16340a440198002)) (q (w 0x1bf4228835f027e 0x20d40c889ff0822 0x15640078b2d0faa 0x1c0440a803d0aaa) (w 0xe2c37b80ad0e16 0x41348019047a 0x5a4018403d800a 0x80c120404184d2)))))) (q (q (q (q (q (w 0x151c0ac822d13b6 0x169401b8949095a 0x1c5408c89110fca 0x9a4391838b030e) (w 0x104007871907a2 0x8f400280010032 0x40c3801880d3 0xb6c0d140a1800a)) (q (w 0x3fa05dc07d0776 0x166c42c80bb11aa 0x38405087151222 0x1c8c38c83d100d2) (w 0x64020800f04d2 0x8f400280171506 0xa0409640698002 0x2860f883ad04f6))) (q (q (w 0x130c19a839d03d9 0x1764208826f0bea 0x151442788350aa2 0x9ec515822c817f) (w 0x2c9c05f88250406 0x57405087850ef2 0x25240ac82fb13b6 0x3c134838b006e)) (q (w 0x1400080190082 0x1a4131803d047a 0x25240ae8354807b 0x8f41c580a1006e) (w 0x413487a10e1e 0x1a63938019000a 0x1f7c427815d00a1 0x23340ac807913b6)))) (q (q (q (w 0x1a40c380371292 0x1e343d0877d03e2 0xf438787270d72 0x104007838b086a) (w 0x14000801904d2 0x64437e403d847a 0x25a441c40418e16 0x3fa028c269069a)) (q (w 0x102c2cd88590176 0x5644ed805107ea 0x61c01b89490232 0x6408180171506) (w 0x8f4002838b04d2 0x29c38c83d10002 0x61409f4037807a 0x14613481810732))) (q (q (w 0xd0a01bc0370e4d 0x2d405782750306 0x2ec27b824480d3 0x8f40ae806900fa) (w 0x27fc42d80ba80f3 0xe640b98451016a 0x4841e8812500f2 0x144053810304d2)) (q (w 0x151203cc263047a 0x91415e81a302ae 0x40c0ae806900fa 0x641348051007a) (w 0x28611e80050002 0x53c0a1836101e1 0xe2c0508a9502a2 0x14000801904d2))))) (q (q (q (q (w 0x3e435240a1847a 0x1e4050811d0226 0x6400b8a8304c6 0xe2c01e801d00da) (w 0xdc000823d000a 0x9c403f80f48033 0xe2c00b8a830032 0x8f40028001007a)) (q (w 0x1602582be8003 0x45200bc00115bd 0xe9c15040198266 0xde200822701d2) (w 0x178c2ad85470319 0x114c119800f13fe 0x1bdc00b8b010bca 0xc1018a970e16))) (q (q (w 0xf611e80ad0002 0x2cb403b891b0419 0x21643ea8835001e 0x15542ac8031109e) (w 0x2a4158807d0aa2 0x454b87010dee 0x1c334823d015a 0x32c2ce80868097)) (q (w 0xc403e8821019e 0x2a5c0018017047a 0x32c41040778002 0xb7a03fc6fb00f3) (w 0x4415a822103ea 0x1694114855b0a8e 0x1bf401489110fca 0x12c03b8b2d00fe)))) (q (q (q (w 0x2b4334803d086a 0xc54b8203000e 0x1c0c346823d0e02 0x1c2c37b80010df6) (w 0x83458e4029802e 0x2cb403e80851236 0x1dc0678835001e 0x205438385550ab2)) (q (w 0x1c3c05680c10cd2 0x437d823d000e 0x1c0437b870b0052 0x172002c005002e) (w 0x182c4c8829912a6 0x16c11980bd014a 0x132c54e8263031e 0x1ec54b8b2f15fe))) (q (q (w 0x14000823d0bca 0xb2014c007002e 0x26bc00f813d02aa 0x7e20080c7143e) (w 0x1f458e891b02e1 0x156405485d1106a 0x7c32c85f50532 0x80c00284cb15fe)) (q (w 0x98c03b800f0006 0x5c1c5800100f6 0x16c03b80a5047a 0x2cbc2658a9d04c6) (w 0xa41c5807b152e 0x14000823d000e 0x1c1bc4001802e 0x5e084817a800b))))))))) (q (q (q (q (q (q (q (w 0x1c00081090ccd 0x5ea00bc001002e 0x2634089401f8002 0xb619380b68053) (w 0x2a0c00d403d81de 0x400386670cea 0x1c54e4005800a 0x1e00f8005800a)) (q (w 0x2b7c26480df0d1d 0x6a00fc021000a 0x14003809b03c6 0x16e00d80068097) (w 0x25419080e5001d 0x78c019817f00fa 0x1408d804b001e 0x7c02d8007046a))) (q (q (w 0xce00081fa800f 0x2aa025c01f0036 0x1b8c19c86ed10ca 0x5c00086db0d12) (w 0x12e025800f003e 0x12a02dc45305e9 0x26c018404b8036 0x7c002803300bb)) (q (w 0x5d401540338096 0x1ec349807d0a5a 0xcc007872707a2 0x1400086dd0e26) (w 0x57413e87be8057 0x1f7c2ad839914b6 0x12f42d284511576 0x219437a891105ea)))) (q (q (q (w 0x436d86e30672 0xcc0258017003e 0x1de003802b03e2 0x2a3a03dc96901e9) (w 0x29d416a407f802e 0x2b1c56a848103de 0x1fc1ab8269002e 0x114106407f803e)) (q (w 0x1c3c37f8041001a 0x1dc03f8005002e 0x1c02580330056 0x1ec26a8a748083) (w 0x1ee13480990a5a 0x64412d84a51061 0x2a5c26580a50e82 0x1fc002801f00f6))) (q (q (w 0x12c019802b00ee 0x5e2020c041000e 0x64111829704fa 0x109c2ad84f914b6) (w 0x244417a800d0b4a 0x10404a83210322 0x403b807f06ca 0x3c0258435000a)) (q (w 0x1c01581f10066 0x402e86f0800f 0xaa42408a74801b 0x9a4563835b0b4e) (w 0x2bfc00086f1002e 0x1400f804b001a 0x365898007800e 0x1b9a00bc007165d))))) (q (q (q (q (w 0x3400b800100f6 0x1e002801f000e 0x7fc081898d0239 0x14b2006c001000e) (w 0x1408180290d5a 0x5e000800703fe 0x3600b800d0009 0x1ccc090898d0249)) (q (w 0x3400287130206 0x6003800103fe 0x2002c01b0d49 0x11ac4fa400784f2) (w 0x25fc0308401044e 0x3600080cd054a 0x200bc1ab0001 0x334000401981aa))) (q (q (w 0x7e06980008037 0x2014c2a50001 0x414000402b8426 0x10615780008067) (w 0x2025c9cb0001 0x1cc000405d94d2 0x1ce53f800080c3 0x4da03bc7f50001)) (q (w 0xbe4000407b800e 0x21e47a800080ff 0x204cc0b10001 0x3b4000409b8c12) (w 0x2961cd80008143 0x2054c1bd0001 0x16e400040ab917e 0x2be4578000815b)))) (q (q (q (w 0x2058c19f0001 0x1b1c00040b59312 0x2ee0868000816f 0x205ec8cb0001) (w 0x76c00040bf8476 0x30e00381d88183 0x2063c2110001 0x6fc00040cd825e)) (q (w 0x34e368800081a3 0x206ac16b0001 0x4ac00040dd9482 0x39643b800081c7) (w 0x2074c2670001 0x1c03140ed92fe 0x6021800080c7 0x51a003c0070045))) (q (q (w 0x8e069806105da 0x219422982e301ad 0x1bd437686e30dde 0xa021c00f0de2) (w 0xa1a030c0150056 0x38c50340c38186 0x13c46640d381fa 0x2442a3833f00c6)) (q (w 0x9e0138726809f 0x2082031c0a90005 0x8e01180630066 0x6601180190281) (w 0x14c4664023947a 0x6dc294807a8067 0xde014803680c7 0x443df806314b5)))))) (q (q (q (q (q (w 0x1ac435e401183e2 0x20542ac88350cea 0x19cc335808f0d06 0xf400c867f0042) (w 0x5c2394063802a 0x46435e407b865a 0x62c1e887508153 0xad400785550122)) (q (w 0x1b2c3af88cd0042 0x640318053147a 0x18c01e801480c7 0x35e302801880c7) (w 0xf600a803d00c6 0x12e02584d500f5 0x1da031c0530031 0x224498400d801a))) (q (q (w 0x8fc0e4827703ae 0x1af41fc83f706da 0x26203dc3d101b6 0x156c52d8293010e) (w 0x11c026807b0b4a 0x1d4c34d87150ebe 0x34041801900c6 0x1ac0258019143a)) (q (w 0x15da023c0190fc6 0x11e00a80470096 0x109c214848d0f09 0xf408480468097) (w 0x58400d8036807b 0xde01e801d0206 0xf6080806701f9 0x37c410813b01b9)))) (q (q (q (w 0x5600a80370042 0x64010c0cb0141 0x11e04e8030806f 0x2c4c07581390321) (w 0x38400c804701b2 0x11e00a80010216 0xeec2ca804f0c09 0x1940d1815d05b6)) (q (w 0x5400c82691506 0x6443f1404d801e 0x38406c812701d6 0x1134332804d0216) (w 0x42c00c8047001e 0x5406680f4809b 0x19d410c8190809f 0x6400a80bb00a6))) (q (q (w 0x194029825080cb 0x1f8c00a80bb0032 0x13c00c810b02c6 0x39c013404d809a) (w 0x1a1a013c6210e3e 0x2043ad8065846e 0x6403186270dc6 0x19e011810b009a)) (q (w 0x11c22680650cfd 0x8c03386150cce 0x18400c804d0216 0x80c1664047809a) (w 0x13600f81c30632 0x1c54000814b01b1 0x1c6439383dd003a 0x1b7400a80e10c42))))) (q (q (q (q (w 0x40c4a8811280cf 0x1c6406480a880d7 0x1c9c013806b0e4e 0x19c007888101c2) (w 0x1b7400c8047002a 0x11c052852c804f 0x18400a80270056 0x4840924027804e)) (q (w 0xfc0dc86f48057 0x1f1c1cb83050f92 0xd940c8822b132a 0x15443ef81f10f9a) (w 0x156441a85571136 0x1f141c4403f902a 0x1b9c51287750efa 0x3aa033c0150032))) (q (q (w 0x117c0278067007e 0x400e88150aaa 0x3840138019002a 0x5f406187a080f7) (w 0x3ac01f86f10c6a 0xac00c8127002a 0x9c00c804f024e 0x1ec00780e108be)) (q (w 0x266c18d80ac8057 0xe5c182824d0ada 0x24444ca83f50676 0xecc1b288ad0ffa) (w 0x20d42a8888703e2 0x155c44d804b0ab2 0x19201fc01d102a 0x18ac373804b818a)))) (q (q (q (w 0x1ee00c801d002a 0xfc313804b0dc5 0x9c023843500f6 0x74070802b0032) (w 0xfa025c0150002 0x3ac0bd804d02be 0x213c02585e500ce 0x440a85510aaa)) (q (w 0x9c0238015003a 0xfe070802b0032 0x1b9c025c08500c9 0x12c371404d8c56) (w 0x12e02681910c4e 0x1e1400680710cb5 0x1de431a81cb0f42 0x1ac332804b0de2))) (q (q (w 0xac070803f001e 0x3601380470032 0x7c02e8351065d 0x9c26e80aa804f) (w 0xc06389250682 0xae43a8242804f 0x7c296804100c1 0x3600a800d008e)) (q (w 0x3401fc01507c1 0xf4c03a80348083 0x19ac31086dd0e32 0xd3c05d844d001e) (w 0x68a023c015001a 0x9a4175833d05de 0x541a780bb0032 0xdec1fa88008097))))))) (q (q (q (q (q (q (w 0x216441a83b9081a 0x13600785510ab2 0x205433f80390f41 0x11340078127009a) (w 0x73c410404d8cca 0x12e00a82690096 0x6402380e10099 0x12c00a834f0176)) (q (w 0x59a020c041001a 0xd3c05d80190092 0x1312023c015001a 0x1c22983dd0bc6) (w 0x1c6438f87270102 0x6433586210dba 0x341a780bb01c2 0x1f41214007802a))) (q (q (w 0x7ec10d884f07ca 0x205400185510406 0x2ec0708019000e 0xb5c00a800d069e) (w 0x10400080470bca 0x20840094007802a 0x10400780138196 0x1e085800d000e)) (q (w 0xa020c01f0689 0x104006404780f2 0x11c0064007800e 0xe45124007800e) (w 0x27c472400d95ce 0x1263f180188083 0x5410d86a90369 0x7c40198040809b)))) (q (q (q (w 0x3c00c8a1d0046 0x154412e80108047 0x144428585130a62 0x1e3435c87a10172) (w 0xe41a280350e4e 0x1a94048845f0032 0x32c00c8091001a 0x1ad2006c03f001e)) (q (w 0x19ec33f868307a2 0x46335808f0cea 0x181400880230091 0x64027804d001e) (w 0x21941af805a8047 0x1b9c37a86f10dda 0x4400683590dba 0xc9c01f800f0096))) (q (q (w 0x12006c0190046 0x5400680d1009e 0x213c56b8244800b 0x98c40a855100a6) (w 0x12c51e400d8b82 0x59429a40118032 0xdec18d81ad0232 0x100403980ed068a)) (q (w 0x1c641e8801d0036 0x140b0808d014e 0x16401740118022 0x8e00a80070732) (w 0x2b8c01180a300d1 0x1b402880bd00fe 0x40c003801904d2 0x140b085f3003a))))) (q (q (q (q (w 0xcdc14a401d802a 0xf3444d8a7b0922 0x1f2c12a82e10a86 0x28943e285b3048a) (w 0x7c43b8801d00be 0x244008811104c6 0x29c0ff85f300ae 0x640028153011a)) (q (w 0x1fec01280548023 0x24c04582e309f2 0x27fc3e587f30bc6 0x7c41e8815f08a6) (w 0x2a0c33a867b011e 0x54c00886610cd6 0x15c00a8019011a 0x1405381ff0be6))) (q (q (w 0x5c00a80be8023 0x584008801501d2 0x32c38a4005800a 0x2332008c84100c6) (w 0x18c49588210196 0x401881f100fa 0x7610180150032 0x80c0f880331255)) (q (w 0x1d6a011c0910006 0x4c00c802300c6 0x44001801d001e 0x32c07a4013800a) (w 0x4e00980190c0a 0xeb200ec1f11255 0x6403188cd15ae 0x70c00882030002)))) (q (q (q (w 0x4c00285e5002a 0x179400a81c300f2 0x1a7a000c0050026 0x11c0488019001a) (w 0x14000800f0022 0x11a000c0d70026 0x72000c001000a 0x64018867f00fa)) (q (w 0x6ba006c667002a 0x1af44ff84c305fa 0x7c40f3859d0bb2 0x2384067802b109e) (w 0x5400c82431256 0x19fa008c3d1086a 0xf4400c86710322 0x4c06585768027))) (q (q (w 0x36101800d001e 0x19ec0af83ad0cfd 0x640018203001a 0x23c33580050cce) (w 0x18400086750d06 0xec03b4001800a 0xa400d840100de 0x17cc00281610032)) (q (w 0xdc36440018002 0x6400f80fd0252 0x702002c001000e 0x360038015012e) (w 0x17e41d1807d1255 0xc101804501ca 0x20dc291401383e2 0x180c3af86e30d7a)))))) (q (q (q (q (w 0x4a41b480130ea2 0x140038019015e 0x4006800f009e 0x3ec0948a2c8037) (w 0x1acc3d0801100fa 0x1bc405987790eb6 0x80c00380190036 0x7c02780050006)) (q (w 0xdc000800d001e 0x160278001003e 0x82006c09b0079 0x34a007c019003e) (w 0x1600080050206 0x1a008c951022d 0x6e000801f04d6 0x11c2005c00b0031))) (q (q (w 0x25a400b828509be 0x29405a86a9065a 0x6c00080150016 0x98c1e887ca8017) (w 0x3403e815f08a6 0x1a2c2e181770162 0x3f44898a070b32 0x64094895501fe)) (q (w 0x360028001000e 0x24a2005c02d0015 0x10c009875f15ae 0x9c1018977145e) (w 0x400a86c90006 0x6c3d480050bca 0x2c00780190016 0x3400840038002)))) (q (q (w 0xe00080030206 0xc04a801f0181 0x600380150002 0xb040004003858a) (w 0x1e0048000800b 0x2004c2c30001 0xf1c397400b8f7a 0x41c2bd807d0122)) (q (w 0x3b437080b907ea 0x35403083f3109a 0x400280030e66 0x1ccc1b28009000e) (w 0x2c33785a70e56 0x2405b80070002 0x243400040038006 0x6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h7 h59 h61 h67 h73 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1234 u96 96) u120 120),(R u126 (R u109 Z2365 109) 126),Z3905⟩,⟨Z518,(R u61 Z1465 61),(R u126 Z2788 126),Z3978⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1810 34),Z3434,(R Z4056 u112 112)⟩,⟨(R u82 Z997 82),Z2080,Z3686,Z4143⟩⟩,⟨⟨Z194,(R u18 Z1297 18),Z2539,(R Z3925 u96 96)⟩,⟨(R (R Z562 u67 67) u73 73),(R u126 Z1533 126),Z2948,Z3996⟩,⟨Z796,Z1881,Z3496,(R Z4074 u96 96)⟩,⟨Z1058,(R u98 Z2145 98),Z3762,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1363 u31 31) u59 59),Z2623,Z3943⟩,⟨(R Z643 u45 45),(R u98 (R u65 Z1689 65) 98),(R (R Z3093 u59 59) u64 64),(R Z4019 u96 96)⟩,⟨(R u18 Z887 18),(R u98 Z1937 98),Z3575,Z4094⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3817,(R u18 Z1094 18)⟩⟩,⟨⟨Z405,Z1400,(R u61 Z2705 61),Z3961⟩,⟨Z695,Z1754,(R u126 (R Z3228 u125 125) 126),Z4037⟩,⟨Z938,Z2014,Z3633,(R Z4115 u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2258,Z3863,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1248,Z2453,Z3912⟩,⟨Z525,Z1490,Z2878,Z3983⟩,⟨Z783,(R u98 Z1826 98),Z3452,Z4060⟩,⟨(R u82 Z1007 82),(R u109 Z2096 109),Z3697,Z4147⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z588,(R u126 Z1546 126),(R (R Z2961 u123 123) u125 125),Z4003⟩,⟨Z808,(R u109 Z1893 109),Z3517,Z4079⟩,⟨Z1065,(R u98 Z2154 98),Z3771,Z1065⟩⟩,⟨⟨(R u7 Z315 7),Z1369,(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨Z652,(R u34 Z1723 34),(R u63 (R u61 Z3137 61) 63),Z4023⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z3582,Z4098⟩,⟨(R u82 Z1109 82),Z2223,Z3829,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1407,Z2732,Z3965⟩,⟨Z720,Z1769,Z3321,Z4042⟩,⟨Z950,Z2021,Z3641,Z4119⟩,⟨Z1186,(R u109 Z2309 109),Z3869,Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1268,(R (R Z2460 u47 47) u64 64),(R Z3916 u124 124)⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R Z3987 u96 96)⟩,⟨Z787,(R u98 Z1836 98),Z3464,(R Z4065 u96 96)⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3721,Z4153⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z614,(R (R Z1629 u31 31) u64 64),Z2969,Z4008⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3540,(R Z4085 u112 112)⟩,⟨Z1074,Z2166,Z3787,Z1074⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1389 u95 95) u123 123),Z2647,(R Z3952 u112 112)⟩,⟨(R u109 Z659 109),(R u98 Z1735 98),(R u128 (R u126 Z3215 126) 128),Z4028⟩,⟨(R u82 Z907 82),(R (R Z1979 u47 47) u55 55),Z3614,(R Z4105 u112 112)⟩,⟨(R u82 Z1121 82),Z2229,Z3847,(R u82 Z1121 82)⟩⟩,⟨⟨Z471,Z1423,(R Z2749 u119 119),Z3969⟩,⟨(R u7 Z729 7),Z1780,Z3328,(R Z4046 u120 120)⟩,⟨(R Z966 u67 67),Z2033,Z3651,(R Z4133 u112 112)⟩,⟨Z1191,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3896,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1286 u73 73),Z2513,Z3921⟩,⟨Z548,Z1503,(R u61 Z2919 61),Z3992⟩,⟨Z792,Z1850,Z3489,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1051,(R u34 Z2131 34),Z3756,(R Z4158 u120 120)⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R u126 Z2998 126),(R Z4013 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z3559,Z4090⟩,⟨(R u18 Z1083 18),(R (R Z2193 u47 47) u59 59),Z3794,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1393 u95 95) u123 123),Z2670,Z3956⟩,⟨Z677,(R u98 (R Z1745 u66 66) 98),(R u128 (R u126 Z3219 126) 128),(R Z4032 u124 124)⟩,⟨(R u82 Z914 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3618,Z4109⟩,⟨(R (R Z1151 u31 31) u55 55),Z2235,Z3858,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z498,Z1447,Z2756,Z3974⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1796 u67 67),Z3339,Z4051⟩,⟨(R u18 Z972 18),(R (R Z2063 u112 112) u120 120),Z3670,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1200,Z2344,Z3901,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1235,(R u126 Z2374 126),Z3906⟩,⟨Z519,(R u61 Z1466 61),Z2789,(R Z3979 u124 124)⟩,⟨Z777,(R u34 Z1811 34),Z3437,Z4057⟩,⟨(R u82 Z998 82),(R Z2089 u45 45),Z3688,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1299 18),Z2541,Z3926⟩,⟨(R (R Z564 u67 67) u73 73),(R u126 Z1535 126),Z2958,(R Z3999 u112 112)⟩,⟨Z797,(R u109 Z1886 109),Z3498,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1059,(R u98 Z2148 98),Z3763,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1364 u31 31) u59 59),Z2624,Z3944⟩,⟨Z646,(R u98 (R u65 Z1692 65) 98),(R (R Z3094 u59 59) u64 64),Z4020⟩,⟨(R u18 Z891 18),(R u98 Z1938 98),Z3577,(R Z4095 u120 120)⟩,⟨(R u18 Z1095 18),(R (R Z2219 u111 111) u123 123),Z3823,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1401,(R u61 Z2708 61),Z3962⟩,⟨Z703,Z1763,Z3317,Z4038⟩,⟨Z940,Z2016,Z3635,Z4116⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2270 u112 112) u124 124),Z3864,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1260,(R (R Z2456 u47 47) u64 64),Z3913⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z3984⟩,⟨Z784,(R u98 Z1827 98),Z3460,(R Z4061 u120 120)⟩,⟨(R u82 Z1009 82),(R u109 Z2102 109),Z3706,Z4148⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1308 18),(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨Z590,(R Z1547 u96 96),(R (R Z2964 u123 123) u125 125),Z4004⟩,⟨Z814,Z1894,Z3525,Z4080⟩,⟨Z1069,(R u98 Z2157 98),Z3773,Z1069⟩⟩,⟨⟨(R u7 Z316 7),Z1370,(R Z2644 u123 123),Z3948⟩,⟨(R u109 Z653 109),(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3139 61) 63),(R Z4025 u112 112)⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3589,(R Z4099 u124 124)⟩,⟨(R u82 Z1113 82),Z2224,Z3830,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1412,Z2736,(R Z3966 u96 96)⟩,⟨Z721,Z1770,Z3324,Z4043⟩,⟨Z952,Z2025,Z3642,(R Z4120 u120 120)⟩,⟨Z1187,(R u109 Z2320 109),Z3875,Z1187⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1274,Z2488,Z3918⟩,⟨Z532,Z1500,Z2912,(R Z3988 u96 96)⟩,⟨Z789,(R u98 Z1837 98),Z3465,(R Z4066 u96 96)⟩,⟨Z1023,(R u34 Z2122 34),Z3722,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z615,(R (R Z1630 u31 31) u64 64),Z2981,(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3542,(R Z4086 u112 112)⟩,⟨Z1075,Z2170,Z3789,Z1075⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1390 u95 95) u123 123),Z2652,Z3953⟩,⟨(R u109 Z660 109),(R u98 Z1736 98),(R u128 (R u126 Z3216 126) 128),Z4029⟩,⟨(R u82 Z909 82),Z1985,Z3615,Z4106⟩,⟨Z1126,Z2230,Z3848,Z1126⟩⟩,⟨⟨Z472,Z1428,(R (R Z2750 u119 119) u125 125),Z3970⟩,⟨(R u7 Z735 7),Z1789,Z3333,Z4047⟩,⟨(R Z967 u67 67),Z2034,Z3661,(R Z4134 u112 112)⟩,⟨Z1192,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897,Z1192⟩⟩⟩,⟨⟨⟨Z184,Z1288,Z2525,Z3922⟩,⟨Z557,Z1512,Z2922,Z3993⟩,⟨Z793,Z1852,Z3491,(R Z4071 u96 96)⟩,⟨Z1052,(R u34 Z2132 34),Z3758,Z4159⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨Z619,(R u34 (R u1 Z1666 1) 34),(R Z3015 u124 124),(R Z4014 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3560,Z4091⟩,⟨(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3800,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z401 u71 71),Z1394,Z2671,(R Z3957 u120 120)⟩,⟨Z681,Z1746,(R u126 Z3220 126),Z4034⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3619,(R Z4110 u120 120)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2240,Z3860,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u61 Z1454 61),Z2757,Z3975⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,Z3341,Z4052⟩,⟨(R u18 Z981 18),Z2064,Z3680,(R Z4138 u112 112)⟩,⟨Z1202,(R (R Z2354 u45 45) u62 62),Z3902,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R u126 Z2375 126),Z3907⟩,⟨Z522,(R Z1468 u31 31),(R u126 Z2799 126),Z3981⟩,⟨Z780,(R u34 Z1813 34),Z3439,Z4058⟩,⟨(R u82 Z999 82),(R u109 Z2091 109),Z3690,(R Z4145 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z565,(R u126 Z1536 126),(R (R Z2959 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨Z804,(R u109 Z1887 109),Z3500,(R Z4076 u96 96)⟩,⟨Z1063,(R u98 Z2151 98),Z3764,Z1063⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1366 u31 31) u59 59),Z2636,Z3945⟩,⟨Z647,(R u98 (R u65 Z1694 65) 98),(R (R Z3096 u59 59) u64 64),Z4021⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),Z3578,(R Z4096 u120 120)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3826,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1404,(R u61 Z2709 61),Z3963⟩,⟨Z716,Z1766,Z3318,Z4039⟩,⟨Z941,Z2019,Z3637,Z4117⟩,⟨Z1182,(R (R Z2275 u112 112) u124 124),Z3866,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1262,(R (R Z2458 u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨Z785,(R u98 Z1828 98),Z3462,Z4062⟩,⟨(R u82 Z1010 82),(R Z2114 u73 73),Z3716,(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z610,Z1617,Z2965,Z4006⟩,⟨(R (R Z827 u96 96) u112 112),(R u109 Z1898 109),Z3536,Z4081⟩,⟨Z1070,(R u98 Z2160 98),Z3774,Z1070⟩⟩,⟨⟨(R u7 Z317 7),Z1375,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨(R u109 Z654 109),(R u98 Z1730 98),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4026⟩,⟨(R u82 Z903 82),Z1955,Z3602,(R Z4100 u124 124)⟩,⟨(R u82 Z1115 82),Z2226,Z3831,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1413,(R (R Z2747 u119 119) u125 125),Z3967⟩,⟨Z722,Z1777,Z3325,Z4044⟩,⟨Z961,Z2028,Z3644,Z4121⟩,⟨Z1189,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3881,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u73 73),Z2499,Z3919⟩,⟨Z544,Z1501,(R u61 Z2917 61),Z3990⟩,⟨Z790,(R u98 Z1839 98),Z3467,(R Z4067 u96 96)⟩,⟨Z1025,(R u34 Z2125 34),Z3724,Z4155⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1325 82),Z2594,(R Z3936 u120 120)⟩,⟨Z616,(R (R Z1631 u31 31) u64 64),(R Z2990 u62 62),(R Z4010 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z3543,Z4088⟩,⟨Z1076,Z2179,Z3791,Z1076⟩⟩,⟨⟨(R u7 Z322 7),(R Z1391 u123 123),Z2664,Z3954⟩,⟨(R u109 Z664 109),(R u98 Z1737 98),(R u128 (R u126 Z3217 126) 128),(R Z4030 u120 120)⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3616,Z4107⟩,⟨Z1129,Z2231,Z3849,Z1129⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z1442 u96 96) u124 124),(R (R Z2752 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1794 u67 67),Z3335,(R Z4048 u124 124)⟩,⟨Z970,Z2041,Z3665,(R Z4135 u112 112)⟩,⟨Z1197,Z2329,Z3899,Z1197⟩⟩⟩,⟨⟨⟨Z185,(R u18 Z1290 18),Z2537,Z3923⟩,⟨(R (R Z559 u67 67) u73 73),Z1514,(R u61 Z2929 61),Z3994⟩,⟨Z794,(R Z1877 u45 45),Z3493,(R Z4072 u96 96)⟩,⟨Z1053,(R u34 Z2134 34),Z3760,(R Z4160 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),Z1341,(R (R Z2619 u55 55) u59 59),Z3941⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),Z3091,Z4017⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3561,Z4092⟩,⟨(R u18 Z1088 18),(R (R Z2196 u47 47) u59 59),Z3813,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z402 u71 71),Z1395,(R (R Z2699 u120 120) u124 124),Z3958⟩,⟨Z692,Z1751,(R u126 Z3222 126),(R Z4035 u96 96)⟩,⟨Z917,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3620,Z4111⟩,⟨(R (R Z1178 u71 71) u119 119),Z2242,Z3861,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨Z512,(R u61 Z1456 61),(R Z2778 u62 62),Z3976⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1800 34),Z3384,Z4053⟩,⟨(R u18 Z983 18),Z2067,Z3683,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1211,(R u126 (R u109 Z2361 109) 126),(R Z3903 u96 96),Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1247,Z2446,(R Z3909 u112 112)⟩,⟨Z524,Z1481,(R Z2802 u120 120),Z3982⟩,⟨Z781,(R u34 Z1815 34),Z3445,Z4059⟩,⟨(R u82 Z1000 82),Z2093,Z3691,(R Z4146 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z571,(R u126 Z1545 126),(R (R Z2960 u123 123) u125 125),Z4002⟩,⟨Z805,(R u109 Z1892 109),Z3506,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1064,(R u98 Z2152 98),Z3765,Z1064⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1367 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨(R u109 Z648 109),(R u98 (R u65 Z1695 65) 98),(R u63 (R u61 Z3135 61) 63),Z4022⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3579,Z4097⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3828,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1406,(R u61 Z2718 61),Z3964⟩,⟨Z718,Z1768,Z3319,(R Z4041 u112 112)⟩,⟨Z948,Z2020,Z3639,Z4118⟩,⟨Z1184,(R u109 Z2307 109),Z3868,Z1184⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1265,(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨Z786,(R u98 Z1829 98),Z3463,(R Z4063 u124 124)⟩,⟨(R u82 Z1011 82),Z2117,Z3719,(R Z4150 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z613,(R (R Z1628 u31 31) u64 64),Z2968,Z4007⟩,⟨Z830,Z1901,Z3539,Z4082⟩,⟨Z1072,(R u98 Z2161 98),Z3784,Z1072⟩⟩,⟨⟨(R u7 Z318 7),Z1381,(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨Z658,(R u98 Z1732 98),(R u128 (R u126 Z3214 126) 128),Z4027⟩,⟨(R u82 Z906 82),Z1958,Z3613,Z4103⟩,⟨(R u82 Z1119 82),Z2228,Z3832,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1415,(R (R Z2748 u119 119) u125 125),Z3968⟩,⟨Z724,Z1778,Z3327,Z4045⟩,⟨(R Z964 u67 67),Z2031,Z3649,(R Z4122 u124 124)⟩,⟨Z1190,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3895,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u73 73),Z2511,Z3920⟩,⟨Z545,Z1502,(R u61 Z2918 61),Z3991⟩,⟨Z791,(R u98 Z1841 98),Z3488,(R Z4068 u96 96)⟩,⟨Z1048,(R u34 Z2128 34),Z3745,(R Z4156 u124 124)⟩⟩,⟨⟨Z255,(R u82 Z1328 82),Z2604,Z3937⟩,⟨Z617,Z1659,(R u126 Z2997 126),Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z3553,Z4089⟩,⟨(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),Z3792,(R u18 Z1081 18)⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),Z2665,Z3955⟩,⟨(R Z665 u73 73),(R u98 Z1739 98),(R u128 (R u126 Z3218 126) 128),Z4031⟩,⟨(R u82 Z912 82),(R (R Z2006 u71 71) u111 111),Z3617,Z4108⟩,⟨(R u7 Z1135 7),Z2233,Z3854,(R u7 Z1135 7)⟩⟩,⟨⟨Z497,(R (R Z1446 u96 96) u124 124),Z2753,Z3973⟩,⟨Z751,(R Z1795 u67 67),Z3337,(R Z4050 u96 96)⟩,⟨(R u18 Z971 18),Z2044,Z3668,(R Z4136 u112 112)⟩,⟨Z1199,Z2342,Z3900,Z1199⟩⟩⟩,⟨⟨⟨Z187,(R u18 Z1293 18),Z2538,Z3924⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1525 u62 62),Z2946,Z3995⟩,⟨Z795,(R u109 Z1880 109),Z3495,(R Z4073 u96 96)⟩,⟨Z1057,(R u34 Z2137 34),Z3761,(R Z4162 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),Z1349,(R (R Z2620 u55 55) u59 59),Z3942⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3572,Z4093⟩,⟨(R u18 Z1089 18),Z2211,Z3816,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z404 u71 71),Z1399,Z2700,(R Z3959 u124 124)⟩,⟨Z694,Z1752,(R u126 Z3223 126),Z4036⟩,⟨Z935,Z2011,Z3632,(R Z4112 u124 124)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2253,Z3862,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z513,(R u61 Z1457 61),(R u126 Z2787 126),(R Z3977 u120 120)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1802 34),Z3420,Z4054⟩,⟨(R u18 Z985 18),Z2068,Z3684,Z4142⟩,⟨Z1214,(R u126 (R u109 Z2363 109) 126),Z3904,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
