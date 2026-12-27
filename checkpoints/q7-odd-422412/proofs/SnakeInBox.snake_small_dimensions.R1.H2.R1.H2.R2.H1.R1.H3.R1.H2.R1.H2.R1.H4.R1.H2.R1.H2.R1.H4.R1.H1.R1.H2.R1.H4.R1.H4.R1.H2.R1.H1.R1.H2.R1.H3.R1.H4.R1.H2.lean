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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128655746220096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 132506252353743) (lf 3260709)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 1558295504352788506) (lf 3473761)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 16175145129) (lf 10939990040)) (node (lf 10846928731713944436742) (lf 4899528713) (lf 16443662549) (lf 14630469667))) (node (node (node (lf 13355901063) (lf 15705071722) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 63228026216531) (lf 3326259)) (node (lf 17044108140563) (lf 101167352135830) (lf 121510733455517) (lf 3539307)) (node (lf 53328528793625) (lf 9298010295745849426076) (lf 129207851638955) (lf 10940022812)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 2072795) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 119861129461846) (lf 13624369291) (lf 13624369291)) (lf 132504104607917) (lf 2007253) (lf 3522881)) (node (lf 963853893275631750) (lf 12953526455) (lf 193520556802080) (lf 3309943)) (node (lf 123705863938201) (lf 614467) (lf 9298226494919463764140) (lf 1335326)) (node (lf 90067113590792198824411146) (lf 15906480331) (lf 16980484317) (lf 13087719478))) (node (node (node (lf 5301854219) (lf 15369764960) (lf 5301854219) (lf 5301854219)) (lf 100617462112403) (lf 15101255833) (lf 3408207)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 1908965) (lf 100065222246416)) (node (lf 1400995) (lf 1876173) (lf 64329148424243) (lf 16912449566)) (node (lf 4094042157) (lf 13893189830) (lf 3211543) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 13825065027) (lf 1597575) (lf 1597575)) (lf 11812593834) (lf 123709085556881) (lf 3309863)) (node (lf 10403111059) (lf 16443154581) (lf 1810525) (lf 3162467)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 16175145129) (lf 105563317338136)) (node (lf 12282306727) (lf 1646791) (lf 16443416757) (lf 1876003))) (node (node (node (lf 40134926082057) (lf 16241942642) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 120410953375891) (lf 3391803)) (node (lf 47830836387863) (lf 1515577) (lf 139103322218709) (lf 3375473)) (node (lf 18143888220177) (lf 1441187618913452064) (lf 62129722712109) (lf 105563585773596)) (node (lf 11342766217) (lf 113813212455051) (lf 1990843) (lf 117659421818926))) (node (node (node (lf 95117487743115) (lf 128657222615126) (lf 95117487743115) (lf 95117487743115)) (lf 132503030800529) (lf 47834326425623) (lf 3260741)) (node (lf 10330428900450345598996) (lf 106115288703129) (lf 15101206689) (lf 3219847)) (node (lf 106113677861009) (lf 1663171) (lf 1657386792527724592) (lf 12885426206)) (node (lf 96218878664843) (lf 14027432077) (lf 3187075) (lf 123157516910646))) (node (node (node (lf 9961593097067841011718) (lf 138553498501216) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 133602945163411) (lf 15101239449) (lf 3424599)) (node (lf 50031738740763) (lf 12550824091) (lf 15637995687) (lf 13087408144)) (node (lf 434217) (lf 43435608825863) (lf 16443662563) (lf 12215148598)) (node (lf 90673421238059478307651596) (lf 62128917192783) (lf 3375389) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 35737416622125) (lf 132505178546321) (lf 3375405)) (node (lf 14161436819) (lf 3825655831) (lf 53332555816989) (lf 3178857)) (node (lf 1288047087694594070) (lf 106115557138589) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 12282290311) (lf 14027399305) (lf 712759) (lf 16107044899))) (node (node (node (lf 900812294652502150) (lf 119860592590926) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 6241820755) (lf 3277117)) (node (lf 47832447049751) (lf 35737953542169) (lf 139103322218653) (lf 3506545)) (node (lf 53328528777233) (lf 106115557105825) (lf 139104396091627) (lf 119857237147676)) (node (lf 15637881001) (lf 129206509461643) (lf 1135040162709586106) (lf 15369355310))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 14430134423) (lf 3293511)) (node (lf 12416393367) (lf 12953526441) (lf 16309379299) (lf 3473789)) (node (lf 864779649611399312) (lf 630857) (lf 132506990739632) (lf 14362001438)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 3293443) (lf 131953610063926))) (node (node (node (lf 792721505079361672) (lf 16241279077) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852171315) (lf 1843353) (lf 3391835)) (node (lf 120407060603019) (lf 35738222026797) (lf 127558517047462) (lf 123154966773776)) (node (lf 1482921) (lf 14430052551) (lf 16309182643) (lf 12886237248)) (node (lf 15906218155) (lf 62128917192777) (lf 3408159) (lf 12885450816)))) (node (node (node (node (lf 319495) (lf 1876035) (lf 319495) (lf 319495)) (lf 35737416622097) (lf 1728595) (lf 3506479)) (node (lf 99516339658901) (lf 101717107957927) (lf 68725987057741) (lf 3359083)) (node (lf 35736342749213) (lf 139101174472861) (lf 130307900334283) (lf 131951596797976)) (node (lf 7046766631) (lf 1663051) (lf 1908921) (lf 16912449571))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 106114751783057) (lf 7852433429) (lf 3408193)) (node (lf 118209782161559) (lf 101717107974297) (lf 9298167940976811344028) (lf 3342709)) (node (lf 53330676293657) (lf 106115489988768) (lf 139104396091565) (lf 131951865233436)) (node (lf 32438747504683) (lf 6241755149) (lf 1711436585663037500) (lf 138550143057966))) (node (node (node (lf 3154370577) (lf 131956025983066) (lf 3154370577) (lf 3154370577)) (lf 32439284424723) (lf 15101255893) (lf 3244363)) (node (lf 32437673631771) (lf 1531963) (lf 860261) (lf 85771570872336)) (node (lf 352291) (lf 1679561) (lf 1990771) (lf 1875998)) (node (lf 1417261) (lf 114363102478534) (lf 3514795) (lf 12482797626))) (node (node (node (lf 936845490254913672) (lf 131957099724906) (lf 936845490254913672) (lf 936845490254913672)) (lf 7852236853) (lf 50033349713947) (lf 3318163)) (node (lf 51131384569883) (lf 68723570860077) (lf 62129453998121) (lf 133050571571216)) (node (lf 1876149) (lf 14430036103) (lf 68727329415253) (lf 13825064995)) (node (lf 12684992653) (lf 114912858316945) (lf 3522847) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 123709085573265) (lf 3309861)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 14832853203) (lf 3490145)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 1908937) (lf 95667712540696)) (node (lf 100617059377319) (lf 7047094345) (lf 16443662517) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 50033618214931) (lf 3408183)) (node (lf 47830433718291) (lf 828762948696850582) (lf 139103053766861) (lf 3309933)) (node (lf 35736342749201) (lf 1581121) (lf 1941613) (lf 95667980976156)) (node (lf 7046766601) (lf 99740291179273090748661770) (lf 2072763) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 123159664394326) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 1745045) (lf 3547567)) (node (lf 1253401) (lf 101717107875993) (lf 1585320401323032608) (lf 3342711)) (node (lf 106113677893777) (lf 680003) (lf 1974385) (lf 11677319198)) (node (lf 90068884478223274941366282) (lf 13758980237) (lf 139104664527037) (lf 113261912113206))) (node (node (node (lf 3154370567) (lf 128657893703776) (lf 3154370567) (lf 3154370567)) (lf 133602945179827) (lf 1761481) (lf 3539279)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 1941733) (lf 102264245534736)) (node (lf 1466531) (lf 1876181) (lf 7718330451) (lf 11677319203)) (node (lf 7315267629) (lf 1712209) (lf 3375385) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (lf 11812593830) (lf 132505178579089) (lf 3162411)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 53332555817045) (lf 3195235)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 1925227) (lf 13087473688)) (node (lf 100617059360903) (lf 15638012103) (lf 9298262528114529304756) (lf 1335397))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 133605092909203) (lf 3473723)) (node (lf 47830433718279) (lf 35737953558581) (lf 123709890928797) (lf 3408241)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 68726792478765) (lf 13087506460)) (node (lf 15637749927) (lf 129207314784459) (lf 1925339) (lf 119858445107246))) (node (node (node (lf 112709673787531) (lf 131955757547606) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607889) (lf 5839151127) (lf 3293509)) (node (lf 10330428900450345598984) (lf 12953526453) (lf 123709823778976) (lf 3375485)) (node (lf 123705863905425) (lf 1728707) (lf 1657386792259289136) (lf 548894)) (node (lf 129204361732267) (lf 15906611405) (lf 3195139) (lf 12214640694))) (node (node (node (lf 1187857) (lf 15705350250) (lf 1187857) (lf 1187857)) (lf 8929061900174174208146) (lf 1745049) (lf 3473751)) (node (lf 102814874558611) (lf 846779546229620890) (lf 15235342503) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 12027628456416746422278) (lf 16443662515) (lf 12482723875)) (node (lf 11879686315) (lf 53331750412305) (lf 3391773) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (lf 62125695688749) (lf 132506252353681) (lf 3359023)) (node (lf 1220629) (lf 3691405351) (lf 68725718605909) (lf 3211625)) (node (lf 1318945) (lf 139101174472885) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 6715398561535624495238) (lf 1908937) (lf 205616325509174) (lf 16107462768))) (node (node (node (lf 1138699) (lf 123159127523406) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 7852433491) (lf 3309885)) (node (lf 84023517546404981246148614) (lf 35737953443865) (lf 139103053717661) (lf 3539313)) (node (lf 53330676293661) (lf 869298094524989600) (lf 132507057873101) (lf 123155772080156)) (node (lf 15637749897) (lf 8634058123378647646346) (lf 2072701) (lf 128654538260526))) (node (node (node (lf 112711552966797) (lf 14630559834) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827363070096) (lf 14430036119) (lf 3342663)) (node (lf 101715094446217) (lf 12953526425) (lf 8929278099347788546210) (lf 3539325)) (node (lf 1008894837687255184) (lf 696393) (lf 132506990543024) (lf 14630469662)) (node (lf 129204361715851) (lf 1695823) (lf 3326211) (lf 133053121708086))) (node (node (node (lf 936836693155217544) (lf 16242221170) (lf 936836693155217544) (lf 936836693155217544)) (lf 4094107701) (lf 1646745) (lf 3473755)) (node (lf 981886983818403986) (lf 35738222026781) (lf 15570878630) (lf 15369109520)) (node (lf 1876137) (lf 14430101703) (lf 133605898215603) (lf 548899)) (node (lf 12685025453) (lf 62128917192721) (lf 3440927) (lf 13087801408)))) (node (node (node (node (lf 581639) (lf 1597541) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 50033618231379) (lf 3522863)) (node (lf 117108525703317) (lf 101717107957911) (lf 68725987057693) (lf 3391851)) (node (lf 53328528793629) (lf 139100905971869) (lf 15906726091) (lf 133051108442136)) (node (lf 3825606697) (lf 58829979639883) (lf 16376463544) (lf 16912769148))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 1745107) (lf 3440961)) (node (lf 118209782145171) (lf 12416639157) (lf 9298167940976811278492) (lf 3162487)) (node (lf 53330676293649) (lf 106115221553312) (lf 132507057627309) (lf 133051376877596)) (node (lf 58827831877675) (lf 7315496973) (lf 1711436585662906428) (lf 102266795671606))) (node (node (node (lf 5301854225) (lf 133055537627226) (lf 5301854225) (lf 5301854225)) (lf 63225878470707) (lf 1761493) (lf 3293515)) (node (lf 50029859676187) (lf 33539064422427) (lf 893029) (lf 9663922192)) (node (lf 417827) (lf 1745097) (lf 7852679267) (lf 15704342558)) (node (lf 3288703019) (lf 114363102478534) (lf 3547567) (lf 13087752250))) (node (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 7852171285) (lf 1558296054712647754) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 1621353596925313064) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 7896134315035445444742) (lf 68727329415221) (lf 13825761358)) (node (lf 15906349229) (lf 123709085573321) (lf 3178789) (lf 123158187999296))))) (node (node (node (node (node (lf 1204359) (lf 133053792796736) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 132505178595473) (lf 3326245)) (node (lf 10403094675) (lf 12416622741) (lf 14698569931) (lf 3514795)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 1908905) (lf 100065759117336)) (node (lf 11745435815) (lf 12101532530700077023240) (lf 16980549845) (lf 15033172003))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 63228026183699) (lf 3211577)) (node (lf 17044108140551) (lf 101167352037526) (lf 121510733389981) (lf 3342701)) (node (lf 53328528793617) (lf 35738222010417) (lf 68727060930667) (lf 100066027552796)) (node (lf 11879653543) (lf 120410416455883) (lf 1990891) (lf 13087653934))) (node (node (node (lf 909820593553113227) (lf 14362124374) (lf 909820593553113227) (lf 909820593553113227)) (lf 106114751733905) (lf 16443482325) (lf 3178821)) (node (lf 31337759301653) (lf 12416639145) (lf 193520556703776) (lf 3449251)) (node (lf 123705863938193) (lf 811075) (lf 1657386792527921232) (lf 12214255646)) (node (lf 90068884532266470469812234) (lf 14832771277) (lf 1139544861982818492) (lf 117659958689846))) (node (node (node (lf 5301854215) (lf 131956428636256) (lf 5301854215) (lf 5301854215)) (lf 102816619585683) (lf 1761433) (lf 3277139)) (node (lf 32437673615371) (lf 12685107379) (lf 2007269) (lf 105562780467216)) (node (lf 1859747) (lf 1026937276964864194) (lf 7718330419) (lf 11678277678)) (node (lf 7315365933) (lf 62127843434573) (lf 3424537) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 11745444006) (lf 132506252353737) (lf 3244331)) (node (lf 14161207443) (lf 1499191) (lf 53332555817037) (lf 3309923)) (node (lf 2214846491) (lf 103916399665309) (lf 59930564976683) (lf 113259898847256)) (node (lf 12282355879) (lf 1712329) (lf 942167) (lf 1876131))) (node (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 8043744303020015894674) (lf 3506491)) (node (lf 47832447000599) (lf 35737953558569) (lf 139103322218701) (lf 3457393)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 68727060930605) (lf 113260167282716)) (node (lf 12416589993) (lf 129207314800843) (lf 1925307) (lf 123156980039726))) (node (node (node (lf 112710479093899) (lf 133055269191766) (lf 112710479093899) (lf 112710479093899)) (lf 7084346957107568115856) (lf 1540278906820018198) (lf 3342661)) (node (lf 10330428900450345582600) (lf 12416622745) (lf 1859683) (lf 3391869)) (node (lf 123708011454617) (lf 1859779) (lf 132507057660081) (lf 1597470)) (node (lf 102815948431499) (lf 14832738445) (lf 3227907) (lf 15369420854))) (node (node (node (lf 114910844559501) (lf 16107044965) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 1843401) (lf 3539287)) (node (lf 120407060603027) (lf 1548349) (lf 15571108038) (lf 117657408552976)) (node (lf 1482915) (lf 12027664485213765386246) (lf 134706483716275) (lf 12483584058)) (node (lf 12684992683) (lf 62127843434513) (lf 3522845) (lf 133053390143546)))) (node (node (node (node (lf 873787397950750854) (lf 15033172035) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416622121) (lf 8265082710607389065360) (lf 3408175)) (node (lf 10182981059645553156114) (lf 3691405335) (lf 68725718605853) (lf 3309929)) (node (lf 18144022470681) (lf 106115557073053) (lf 1630361895557480490) (lf 15369175064)) (node (lf 3825541159) (lf 1646729) (lf 2007273) (lf 16241279011))) (node (node (node (lf 221195) (lf 13825253454) (lf 221195) (lf 221195)) (lf 97318524493969) (lf 7852499029) (lf 3350935)) (node (lf 100615582834835) (lf 11511025036863824265240) (lf 139103053652125) (lf 3277173)) (node (lf 35736342700049) (lf 106115490054320) (lf 132507057873069) (lf 15369207836)) (node (lf 8560118009301034123400) (lf 1679437) (lf 68726792364093) (lf 131953073193006))) (node (node (node (lf 2080514059) (lf 15369715802) (lf 2080514059) (lf 2080514059)) (lf 1466419) (lf 118211661586583) (lf 3424585)) (node (lf 12416393365) (lf 12416524441) (lf 1876069) (lf 3383707)) (node (lf 1008911880453030032) (lf 11953940565911115726914) (lf 132506722107568) (lf 15033171998)) (node (lf 8633859947400709554314) (lf 5436465227) (lf 3350935) (lf 138550679928886))) (node (node (node (lf 936845489248239752) (lf 16912449637) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852204085) (lf 1008923978503880856) (lf 3490139)) (node (lf 981886983818403978) (lf 68723839311931) (lf 15168225446) (lf 128652524994576)) (node (lf 1482925) (lf 118211393151111) (lf 1099011914909499570) (lf 1335363)) (node (lf 11879686285) (lf 123709085573325) (lf 3473695) (lf 113262583201856)))) (node (node (node (node (lf 11208302727) (lf 1876163) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 47834460741651) (lf 3162419)) (node (lf 954862087250813074) (lf 100617327796375) (lf 123709890978005) (lf 3457387)) (node (lf 18144022437905) (lf 139100905906333) (lf 15772442827) (lf 138548666662936)) (node (lf 3288670217) (lf 50033081278475) (lf 2072819) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 133054732320846) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 14295916693) (lf 3473729)) (node (lf 118209782145159) (lf 106115288719529) (lf 1843297) (lf 3211639)) (node (lf 88521223381137) (lf 1597507) (lf 9298240007368016167084) (lf 138548935098396)) (node (lf 58827831894059) (lf 14027432139) (lf 1711436585126035516) (lf 105565330604086))) (node (node (node (lf 5301985297) (lf 138553095848026) (lf 5301985297) (lf 5301985297)) (lf 92487031301390908245950482) (lf 15101255881) (lf 3342667)) (node (lf 32437539397643) (lf 1414163272303001642) (lf 958565) (lf 10939924496)) (node (lf 811043) (lf 1876169) (lf 7852679251) (lf 16107044894)) (node (lf 4094009387) (lf 13960339658) (lf 3244303) (lf 113262180548666))) (node (node (node (lf 1812111379) (lf 138554169589866) (lf 1812111379) (lf 1812111379)) (lf 12416622771) (lf 1558296054712647706) (lf 3408225)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 1974505) (lf 85772107743256)) (node (lf 1368103) (lf 1646665) (lf 13724904574675183108148) (lf 14362001443)) (node (lf 15906218125) (lf 132505178595529) (lf 3195173) (lf 12885729344))))) (node (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 132506252353741) (lf 3162407)) (node (lf 12013707411) (lf 16443220149) (lf 990912328639266970) (lf 3539297)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 16175145161) (lf 102264782405656)) (node (lf 100616656707719) (lf 14027399367) (lf 16980549813) (lf 15033720928))) (node (node (node (lf 40133852209159) (lf 16241279043) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3359035)) (node (lf 30238650343447) (lf 100617260679318) (lf 139103053766813) (lf 3285391)) (node (lf 53330676293663) (lf 1441187618913452080) (lf 62129722712141) (lf 102265050841116)) (node (lf 12416524455) (lf 129206509478091) (lf 1990875) (lf 113261375242286))) (node (node (node (lf 86321394720907) (lf 15369683030) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607913) (lf 1761367) (lf 3227973)) (node (lf 10330320810210796666888) (lf 12416639129) (lf 1585320401323032608) (lf 3187075)) (node (lf 123708011454621) (lf 1630403) (lf 1657386792527921200) (lf 12482723870)) (node (lf 102816082665643) (lf 15906513101) (lf 3162371) (lf 119858981978166))) (node (node (node (lf 5301985311) (lf 133055940280416) (lf 5301985311) (lf 5301985311)) (lf 133603213631667) (lf 1843413) (lf 3359063)) (node (lf 50029859659787) (lf 12550824107) (lf 15638225063) (lf 9664225296)) (node (lf 368681) (lf 1630279) (lf 7718199347) (lf 12214255651)) (node (lf 7315234829) (lf 62127843434569) (lf 3522841) (lf 15369453626)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 123709085524113) (lf 3309867)) (node (lf 12013756563) (lf 3825655859) (lf 68725987057755) (lf 3342691)) (node (lf 2080595991) (lf 103916399599773) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 11745419399) (lf 15638077641) (lf 942135) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526737) (lf 8929206032956583854226) (lf 3522875)) (node (lf 47830836371475) (lf 35737953558553) (lf 123709890863261) (lf 3482023)) (node (lf 35736342732817) (lf 106115557171377) (lf 110016824868412175078228012) (lf 117658213859356)) (node (lf 15637815465) (lf 120410416439435) (lf 1794235) (lf 11677769774))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320616) (lf 14430134471) (lf 3211591)) (node (lf 10805780631) (lf 106115288604825) (lf 13060808269526108487714) (lf 3416479)) (node (lf 123708011454609) (lf 598083) (lf 132506990739664) (lf 13825064990)) (node (lf 102816082649227) (lf 15906480269) (lf 3260675) (lf 128655075131446))) (node (node (node (lf 114910844690577) (lf 16108003440) (lf 114910844690577) (lf 114910844690577)) (lf 3825639475) (lf 15101141145) (lf 3359067)) (node (lf 102814874558603) (lf 35738222026805) (lf 15571108006) (lf 119856431841296)) (node (lf 1417385) (lf 13893181639) (lf 16309313715) (lf 12885426211)) (node (lf 11611234445) (lf 62128917192781) (lf 3359007) (lf 138550948364346)))) (node (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (lf 62125695688745) (lf 8855446076609772716176) (lf 3457327)) (node (lf 99516339626131) (lf 11437233557518980268054) (lf 68725987057749) (lf 3342697)) (node (lf 18144022470673) (lf 139101174472877) (lf 15906726115) (lf 128653061865496)) (node (lf 2751782921) (lf 15638012041) (lf 16443580601) (lf 16241680498))) (node (node (node (lf 352267) (lf 15369617486) (lf 352267) (lf 352267)) (lf 132503030849705) (lf 6241820693) (lf 3375425)) (node (lf 100615582834823) (lf 106115288719541) (lf 9298167940976811344076) (lf 3309941)) (node (lf 53328528744465) (lf 106115490054304) (lf 139104396091597) (lf 128653330300956)) (node (lf 1400875) (lf 6241755211) (lf 1711436585663037532) (lf 133052584837166))) (node (node (node (lf 2080514055) (lf 128657491050586) (lf 2080514055) (lf 2080514055)) (lf 32439284441139) (lf 118211594469526) (lf 3162443)) (node (lf 1269787) (lf 7084382990303170461848) (lf 827491) (lf 83572547584016)) (node (lf 319523) (lf 1679555) (lf 1085497268139327664) (lf 827422)) (node (lf 8633913990596238000266) (lf 1504246261309063238) (lf 3482023) (lf 105565599039546))) (node (node (node (lf 936845490254913676) (lf 16913309820) (lf 936845490254913676) (lf 936845490254913676)) (lf 4094074901) (lf 1794139) (lf 3539291)) (node (lf 981886983751221386) (lf 68723570860085) (lf 1908841) (lf 131951059927056)) (node (lf 1876141) (lf 13893165191) (lf 2007157) (lf 1597603)) (node (lf 15906250925) (lf 132505178595533) (lf 3490079) (lf 117660629778496)))) (node (node (node (node (lf 11208417415) (lf 15704342595) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 63228026200147) (lf 3309875)) (node (lf 1237015) (lf 101167352135846) (lf 123709890977997) (lf 3506539)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 15772442795) (lf 10469228572)) (node (lf 7046832169) (lf 58829174300683) (lf 2072811) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 138552290541646) (lf 11476885643) (lf 11476885643)) (lf 106114751766673) (lf 1810645) (lf 3506497)) (node (lf 819738705199775878) (lf 106115288719513) (lf 193520556802128) (lf 3252619)) (node (lf 106113677893785) (lf 581699) (lf 8855504637150434525356) (lf 286750)) (node (lf 58827831861259) (lf 14832738507) (lf 16980549821) (lf 12214362166))) (node (node (node (lf 3154370571) (lf 15033213024) (lf 3154370571) (lf 3154370571)) (lf 102816619602099) (lf 1843415) (lf 3359055)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 1876195) (lf 95667175669776)) (node (lf 1368227) (lf 1745101) (lf 7852679219) (lf 16241279006)) (node (lf 7315234859) (lf 13960339654) (lf 3277077) (lf 117660227125306))) (node (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 1558296054712582170) (lf 3440993)) (node (lf 121508719730829) (lf 68723839311917) (lf 16175145161) (lf 10200793112)) (node (lf 30239724216359) (lf 7047028807) (lf 16980549875) (lf 14362632278)) (node (lf 1433647) (lf 114912858284177) (lf 3227941) (lf 15369502784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a26dc4db0a5d 0xe341b2452f87d2 0x221e1f183dc910b 0x22261f0838707b9) (w 0x18dc2f7c6d50bdd 0x18da446c1111117 0x3a4088488f8daa 0x224e1fc83dc9123)) (q (w 0xcb4320c5db0c81 0x225e07487e2912b 0x131244cc6d50c25 0x17bc33d489b824e) (w 0x189e36a8626913b 0xfcc36d489f8cf6 0x223c30948a18eba 0x228e1de88848c27))) (q (q (w 0xef41ef48a587be 0x22a636a86a8914f 0xffe1fc83ff06c9 0x8322fcc5db0bf1) (w 0x86c19648ab83a2 0x21642488738915b 0x22c61798738915f 0x1312459c09f0541)) (q (w 0xf8245ac3f3026e 0xebc1f048a5914a 0x49c09186f0916f 0x22ee1b988409173) (w 0x9742fd86c70c39 0xea41ec461d82d6 0x22fe17a8326917b 0x23062aa83c70aa1)))) (q (q (q (w 0x82200ec01d0061 0x189c31b48c38462 0xbd419482dd118b 0x63427748c7824e) (w 0x177c35386489193 0x1b3c33e464986aa 0x1dfc00a48cb8d9a 0x1a1434148cd901e)) (q (w 0x130c468c63f119f 0xcea46ac32b11a7 0x227426148d7848e 0x1b34367863891b3) (w 0x237636a866e91b7 0x176431648df8cf6 0x18a6367862891c3 0x238433a48e38be2))) (q (q (w 0x204c3c1801491c3 0x239646e86ca8f07 0x239e3cd882d0029 0x1dc63f987710029) (w 0x1e1e3c388170029 0x1db63ed876d0029 0xd92474c37307b1 0x812254c4ad0952)) (q (w 0x234419544ad831a 0x185e2eb861691d7 0x3ce07a800b01e5 0x5207ac3f506c9) (w 0x19a23c6c3650f1a 0x1b5433346698d8a 0x1fdc2c887bc8ccf 0x1d142c8875091db))))) (q (q (q (q (w 0x1f043b4801491df 0x186e2ed861a8ed3 0xc5c478c22d0671 0x23d62c887d491e7) (w 0x19ea47bc18d054d 0x1b3c36648f98cce 0x17662ec85f691f7 0x5ea2fbc22d02f5)) (q (w 0xd523bfc8470efe 0x1e6c0bd48fd8c8a 0x1754302479b90ee 0x8cc2fb45d582d6) (w 0x57c0b182a68bef 0x23fe29b854e8c0b 0x24061a3834b08ad 0x240e3fb858d1009))) (q (q (w 0x188a482c23b0669 0x63410546238c52 0x197a484c23b120f 0x243633d890b8daa) (w 0x2202487c6cf0ce1 0xdcc1ef491189fa 0x245627e884a9227 0x245e1ee83bf0995)) (q (w 0x24660af8163053d 0xf641a483bf06c9 0x9fc14f491b8996 0x17de48c818d0bee) (w 0x10c48cc18d0419 0xbcc39e491d87ba 0xbcc3f6491f85ea 0xd3427a49218e76)))) (q (q (q (w 0x16344904923868e 0xb6448f872f0b3a 0x1e9400a492585e6 0x181400a47658eca) (w 0x1dec00a46059202 0xc74084477b9016 0x15ac1354927896a 0x13942cd49298502)) (q (w 0x994150492b89c2 0xe4c2aa492d816a 0xef420b492f871a 0x24c61ef83e1071a) (w 0x2142499c5d70d59 0x24d63998869092a 0x24de1ad835f082d 0xb8234cc6d50d31))) (q (q (w 0xc8236ac2fb037a 0x138c2a049398506 0xca446282de9277 0x24fe36385c6927b) (w 0x25060b580010bf6 0x171e2e485c70001 0x80a2e4c8fb0d55 0x7ac0eb49438c2e)) (q (w 0x251646282e083af 0xd924a3c3210669 0x176c317494987fa 0x18be29185bc8bb7) (w 0xf824a5c6270d95 0xeb41f0494d8762 0x197e454865e929f 0x8222ebc5d70c79)))))) (q (q (q (q (q (w 0x175c35648a983a2 0x1ab602c86f08baf 0x1abc34e49518eaa 0x7b40f9820892a7) (w 0x25560de851283db 0x14fa34dc6cf0d35 0x13fc2a7454d8a9a 0x195e363865692af)) (q (w 0x25661aa83a10c8a 0x86c3da82190ded 0x14942de495b83fe 0x257e1b783de92bb) (w 0xf824b0c5250a91 0x127c1b2496386e6 0x259617d8728893f 0x94a4b3c43f06c9))) (q (q (w 0x11041b2496982ea 0x116422e836492d7 0xdd61ba845688bb 0x127a4b6c46d06c9) (w 0x1041ee449d893a 0x25be0e9820c893f 0x5207ac3fb01e9 0xce21fdc70b0e02)) (q (w 0x1912380c33b0506 0x24fe1aa8001127e 0x95e12b82591281 0xcda206c40d06c9) (w 0x132a4b8c33b03e6 0xe241bd4973871a 0x23ae47584c092eb 0x12e625c835f0975)))) (q (q (q (w 0xf8225dc3f30989 0x1a1435849778082 0x1e7402c86e092f3 0x25f644e84c092f7) (w 0x2a4088497f8222 0x260e36785f09303 0x26160a784090995 0xe3e1c7838709e5)) (q (w 0x26044c3c8e305c1 0xc04194498981b2 0x15061e585409317 0x143a4c6c2470aa1) (w 0x13f42aa498f8a4a 0x264e09f83369323 0x2244338c9830ce1 0x24fa4c1c0e908fe))) (q (q (w 0xd9220dc4230836 0x25b24cac46f08d2 0x101c206496d88ce 0xe6c06d847e881b) (w 0x153c0fb8540932f 0x1abc33945418aaa 0x14ec1b2469d8d3a 0x10ba357c92f0aa2)) (q (w 0x13124ccc5ab0b4a 0x364088499b913a 0x1b5c08b86fc933b 0x26861b98456933f) (w 0xf724d1c48f08fd 0x237c26049a58732 0x18d432e49a788fa 0x197600083a30ba6))))) (q (q (q (q (w 0xf5a341c9790d05 0x25e6262890d921a 0x15124cdc99b0221 0x140427749a987d2) (w 0x48438149ab8312 0x19363268354935b 0x16da4d7c8db0b79 0x16c3a149b19196)) (q (w 0x227408849b38dbe 0x1a1c320898a913b 0x26de17d82de936b 0x12fa4dcc3dd0f4d) (w 0x16f24ddc5450d06 0x1512366c6cf0d9a 0x197e1f4852f0cbe 0xcd24dec1130995))) (q (q (w 0x3a44cd49bf848e 0x270e1f485489383 0x19124e2c8df0985 0x19161aa86890d8e) (w 0x44c09383390f41 0x272615e829e938f 0x13ba4e5c08d0541 0x273e28289cd8312)) (q (w 0x16da323c64706a9 0xdea4e8c5450b92 0x274e27684ef0046 0xf724eac37709e9) (w 0xf8c4d243b18762 0x26b64d6874293af 0x11fa4ecc0e905c5 0x192c1aa49db81d2)))) (q (q (q (w 0x192e342867486ab 0x19ba33ac89f05c5 0x1302337c329111e 0x10fc2654685936a) (w 0x227e4a585ba911f 0xa7a4dac4fd0a9d 0x724eec2a1003e 0x58c135401d8352)) (q (w 0x64e0af81928353 0x162a135c34b0859 0x594269442d89ca 0xdee1a3837a89a7) (w 0x752217c34b085d 0xd241d941d582c2 0x14fe271853e8767 0x14f22c5c3491145))) (q (q (w 0x58c494453d89c6 0x75e0b081d69147 0x2662494c34712e9 0x5640e1434b8696) (w 0xdb619f836c8387 0xe821d1c3410745 0x5640e243a18682 0x13ee26c84fa838b)) (q (w 0x9722bec4dd0af9 0xd0c213425d82b6 0x7060ac81c0884f 0xdaa0c0c1570301) (w 0x574267436b867e 0x133e029892682bb 0x18722a6c4e30a99 0xcbc2fb415b82b6))))))) (q (q (q (q (q (q (w 0x17de1a0865c865f 0x224220dc3430835 0x1744000461d823a 0x174e2e980008ba3) (w 0x22e5c5cb0001 0x173c00045cd8b9a 0x173e2fd816a8003 0x5aa2fdc5fd02d5)) (q (w 0x18040b545fd8bfe 0x5ae301816a8bff 0xe120f4c61103d1 0x1af42c943858caa) (w 0x180e36085928c03 0x164a308c6c30b25 0x1b3c2f545938d76 0x179636285e48bd7))) (q (q (w 0x179a1c2c6c50709 0x190c2f645e78c86 0x190e36386888bdb 0x182a303c6c70c0d) (w 0x1b1c2c9460b8d8e 0x1956364868a8b27 0x17ea2e5c6c90b95 0x1afc2e645fb8d92)) (q (w 0x17f635f85fc8b9b 0x2323c6bf0c8d 0x1a9c2ff40018d4e 0x194633c86508bff) (w 0x174232dc6790cb5 0x19e41aa45d18cf2 0x188631a862086ab 0x522e9c6350ba5)))) (q (q (q (w 0x5b400a415f82be 0x5960b2801482db 0x520b0c1610029 0x1dd400a416382c6) (w 0x19763c580148c6b 0x5233cc7410029 0x1e4c00a46898f2e 0x1a9e39080148d17)) (q (w 0x5235dc78f0029 0x1c0bd40158dba 0x36006817a800f 0x5ea008c01102f5) (w 0xd140ae417b8eee 0x137c269415d89ae 0x5961a6816489a7 0x197219ec33d0c69))) (q (q (w 0x20740bd44d79036 0x15361e3854c82f7 0x1a2231ac74d0cf1 0x2094345465d9052) (w 0x1a2639586a68cf3 0x52345c8210d75 0x4544c440158dd2 0x1aee31482de8d4f)) (q (w 0x187235ec0df136d 0x58a30ec6b30bf2 0x260235fc00d000e 0x504381874301d2) (w 0xbcc19446c18226 0xcac2eb85488d87 0x9742e8861e8d8b 0x1b260be82a48d8f))))) (q (q (q (q (w 0x11fa35dc6bb0be1 0x7dc49d46cf934a 0x1d0a36ec54f0aaa 0x239423f47219122) (w 0xbec24a80df0b7a 0x1e943d8896c8e57 0x125405489828e83 0x53439187430e06)) (q (w 0xce20a6c113028e 0x12544cb4775862a 0x1e2e4d7832a8eef 0xa92046c08d04d5) (w 0x174c347478f8322 0x514265479382ba 0x26e23cbc4af0812 0x20761cc881b8736))) (q (q (w 0x1d92493c0d7020d 0x25d60068011000e 0xce416782c90482 0x1e9a4c4c7b1066e) (w 0x1d0420483f51366 0x266606d8980932f 0x1d0a40ec81d0f65 0x13f42a049a581d2)) (q (w 0x149440d872a9367 0x12bc39189b30f6a 0x1ecc3d884cb077e 0x83c3c5481b8f72) (w 0x13f42a785550a46 0x1e2c29287b48f17 0x26de17a84950e56 0xabc15882b302b5)))) (q (q (q (w 0x120419481bb0846 0x243c31b82e105be 0x17c42f780e90c52 0x26dc39186c10e86) (w 0x1c0c0a687a105ea 0x207422f84710f52 0x1e7c4cb881b0226 0x1ebc2ce85a90f72)) (q (w 0x1d042d287b30ab2 0x2ec05e8764829b 0x1b062d387aa8847 0xde422b414d829a) (w 0x206e325847c8e83 0x11f240ec58d0f51 0x265e2dd86bd0ac2 0x26de088888b0651))) (q (q (w 0x22ca4dcc1110e85 0x7cc12848b384aa 0xce24efc33b066e 0x15124f0c241060e) (w 0x227c35e49e38a4a 0x227e24a85670aba 0x265e24a80df132d 0x279619685d70a95)) (q (w 0x279e06d849508f9 0x2724f4c2bf1325 0x27ae0858107010a 0x25d24f6c1210e85) (w 0x6c1b649758f62 0x194a4f8c52f13df 0x109401a801b0ba6 0x11ec23f852f13e2)))))) (q (q (q (q (q (w 0x12cc25a836493e3 0x12d64f783d68967 0x16da4f7c39b12f1 0xc643d049f38a4a) (w 0xdc61b884ec93eb 0x153a4fbc2c912e9 0x15524fcc38b070e 0x20c3c949fb8496)) (q (w 0x11ec28780350036 0x237434c83d708fe 0xe6c25f867b1216 0x27f64d2879e8f27) (w 0x193c21383530969 0x20c00085cb0cca 0x11fc23d80350036 0x19ec48588dd07ae))) (q (q (w 0x50c19c4427897e 0x193e0788764896b 0x50c332c24b0675 0x28062ea869693ff) (w 0x13021e6c3cd00e5 0x28162dd8a039196 0x6d2503c28112e9 0xe2c2774a09805a)) (q (w 0x17e40884a0b89ea 0x23640884a0d813e 0x283e20684ca91b3 0xd6427fc4ff0db9) (w 0x284e133829e9423 0xd9250ac2a90651 0x166a250c4a50942 0x16ec1548a178aee)))) (q (q (q (w 0x19f432088fb0652 0x1e2c1f184c30d0e 0x17f430681c28f17 0x1e2e27e878a9433) (w 0x121a50dc2c10669 0x1b744e983c1089e 0x13f42768a110a9e 0x232c2de4a1d89a6)) (q (w 0x287e24d82fb0986 0x13bc27680230325 0xa9413e81a88047 0x26cc3da4193854e) (w 0x1ec41f183e91443 0x287c25087229447 0xe7c27d81c106fa 0x263c28886970c1a))) (q (q (w 0x15ec2ad85d50bfa 0x16dc2de819f03c2 0x1e9429285450a92 0x1a643b187af0f62) (w 0x23ec34089330cf6 0xdf624484c30cfa 0x162a1cfc2a90659 0x141c1b2458b8876)) (q (w 0x118c22d83648a0f 0x289628184ec8d2f 0x1eaa1b8c50306e1 0xe244e94a278b56) (w 0x19041cf4a2989da 0x11cc2358364873f 0x28b6054899a9457 0x2212517c2d30675))))) (q (q (q (q (w 0x153a442c43f078a 0xb4c19b4a318a66 0x28d617a83289467 0x193a51bc4e90549) (w 0x2874391864f81da 0x131426083e30936 0xcaa50ec7b90f4a 0x281c1504a3985ea)) (q (w 0x1e8416082410b36 0x287434386411472 0x16bc460879f041e 0x4842c7879d139e) (w 0x11941bc84530e06 0x13f451484ed0d2e 0x1ee43db83d30f62 0x2072503c7a509a6))) (q (q (w 0x4843818a1d88ca 0xe6432784869477 0xd9c227837912f2 0x287c27b872309da) (w 0x24cc3d4879f0a8a 0x1314340858d0b5e 0x1ed41f485251476 0x1e9426987b7140e)) (q (w 0x1eb43d587b90f66 0x1eac2d08a270e86 0x161c15d859a8c9f 0x28ee2e88608940f) (w 0x1c0c090837d1441 0x288c2c687a908ca 0x1ec444287b90f66 0x1ea21bec7b70f4a)))) (q (q (q (w 0xdf4251858d0d2e 0x1ec43d28a270c9e 0x1d0c3d687ab0f6e 0x128e27b84ec86fb) (w 0xdf4327c45f1039 0x1a644c7437d8f6e 0x15144e886a90ab6 0x13f43da83e90a4a)) (q (w 0x1ecc1cd87b709ee 0x25d24e8c37d091e 0x702510c31b063a 0x2520e0c74301d2) (w 0x43406580c704e6 0x31e04f874301b6 0x43408783250195 0xbb419a87430f42))) (q (q (w 0x27c42ae83810b76 0x1e8c4d1847b07ae 0x1a1c2f3858d0ec6 0x23ec33d88dd1216) (w 0x123c1f484bf0cfa 0x27c4dc410d841e 0x26e651b8456864b 0x11e44dc89ed0649)) (q (w 0x16b44fe43258832 0xa92192c32508fa 0xc9408649f189ce 0x17e446e89330a96) (w 0x12fc343867b0d02 0x274427e87b507d2 0xdf424784f70b32 0x1194381858f0f3a)))))))) (q (q (q (q (q (q (q (w 0x4363db858d0f52 0x177c47e8381018d 0x42e384570b76 0x10642ae841f084a) (w 0x11ec1b3801b006a 0x237447d83d71346 0x19ec33e85e71216 0x1e8c3d784bf0d0e)) (q (w 0x16343d4848f0ec6 0x114c12f82a0818f 0xbd415d84ed0f3e 0x9244ba84d311d6) (w 0x15541218533041e 0x1e943d886970a9e 0x1c0c4fd87a10272 0xfac3da86df08ca))) (q (q (w 0x1eda1c0c3e307d2 0x13e41c240c7818e 0x191c2fe802706d2 0xbdc0e1860d0b9a) (w 0x16dc2dd82e30a5a 0x107c212856708f2 0x1d8c3d187af0aba 0x23aa013c39d0736)) (q (w 0x269423e436985ea 0x1ec434b83b5004e 0x1ea423287030f4a 0x176c33f87b70b1a) (w 0x23ec33d88dd0d0e 0xdf424784bf0cfa 0xa8404f8720804f 0x9042cd89750502)))) (q (q (q (w 0x28e43d082c1131a 0x83c20586df026e 0x1ed429985510a9e 0x19042d6879f004e) (w 0x1ecc25f86870bf2 0x1e741c080c70736 0x1c0c086848f0b1e 0x1ea434b83b508ca)) (q (w 0x1e943d887b70b1a 0x183c0e0402786fa 0x10942b185d10a2a 0x11fc23d801b006a) (w 0x242c46e869907ae 0x26ec25f85290cf6 0x31e1f487630f46 0x131436f811300e5))) (q (q (w 0x13d4467801d116a 0x197c2a283670d62 0x171429183cf078e 0x122424887231442) (w 0x167c3d984d3018e 0x13f428287b507d2 0x1ee41be84f70b2a 0x1ec434b87ad004e)) (q (w 0x119438184630f4a 0x31e3db858d0f52 0x436013859f0f71 0x13b41b389ed12f1) (w 0x16343d484650e06 0xfa447f87b48383 0x43426981c107c6 0x1eb401387b9018e))))) (q (q (q (q (w 0x1edc2c687a90d2e 0x27c2063c7a50f62 0x167c3d9410d8b32 0x1ee41be80c70736) (w 0x28c2013c7ad004e 0x193c01340c7881a 0x7062d280278f6e 0xfa41bec5251375)) (q (w 0xe1622882a08703 0x13dc1c084fd0f69 0x166a1c0c48f0f66 0x13042c18687073e) (w 0x90c124813912ea 0x27ec2aa87a1041e 0xfa41f587b50dbe 0x1d8c3d1842707c6))) (q (q (w 0x19ba1cec0270ab2 0xe74381442785ea 0x1ecc1cd844708ca 0x1e4a1cec381091e) (w 0x11e624783e90a4a 0x4e4294c2f50f15 0xb0416387a10e06 0x16a42b4879f0b36)) (q (w 0xe34508452d804e 0x1e74247852c8bbf 0x11e43da8a290b22 0x1e8c3b185590f66) (w 0xe743d480270702 0xf4c3d681c10f72 0x706013859d0f4a 0x1a4c2be835309f5)))) (q (q (q (w 0xd4e2ff85fb0d6a 0x29c088438183c2 0x11e6322815c873b 0x1a7a296c0b70f1d) (w 0x4e426245fd919e 0x9c0e086c08c1b 0x19161f489e28383 0xcd2323c04f00e1)) (q (w 0xe1c276465f860e 0x9c0a681c0870f 0xc944d289a2804f 0x1a1c33d85f911ba) (w 0xf643cf83e3097e 0xdcc2d683a70e06 0x1ea43ce869708ca 0x1ec43d2858d0b1e))) (q (q (w 0x9c3d385990f6e 0xc9617d89968383 0x7063dc81c1144d 0x268415080910ec9) (w 0x22f427a84230322 0x108e2c7879d06e6 0x1e9c3d284d30f6e 0xdf43da466f804e)) (q (w 0x1a5c33783e307ee 0x9c3d387b10f4a 0x1ecc2cc84f70f72 0x7063db881d0382) (w 0x1eb21bec9ad0f59 0xe9c4b141c18382 0x1e9c3d887a50d2e 0xd921d3c81d004e)))))) (q (q (q (q (q (w 0xe9c3db466f8a66 0x19fe1b984ec874f 0x1edc01387a7103a 0x7043d283a709a6) (w 0xb7c2b389a68383 0x176c391879f01be 0xbb451081370b46 0x12fc2e286df0d0e)) (q (w 0xf8c44283f9078e 0x14142cf84d30846 0x7043d680270f4e 0x1e943d886970f6e) (w 0x16542cc84650e06 0x19fc2cf84d2874f 0x1e9c1d387218f4a 0x1edc40e81c1004e))) (q (q (w 0xe9c2d087aa874f 0x195c1d141c18382 0x1a0c2a443a391fa 0x88411385d4874f) (w 0x1d962d281c08caf 0x13dc3c7c20f0a8d 0xe023c9c59b066a 0x9e42a28549033e)) (q (w 0x67c1f18912833f 0x24cc2ac87630f5e 0x23ec2db85bd0d02 0x9e63d985250cfa) (w 0xb041c0c143066d 0xbd417d87a10e46 0x22f617685a90f3e 0x67c3ce83f30dbe)))) (q (q (q (w 0x1ebc13c87a90b22 0x156401387a70ec6 0x16f42db86811266 0x1ecc292867d11f6) (w 0xb0419b419f8f72 0x1b2c46e86ce84f3 0x16443ce88bd0b7a 0x1eac2d4879f134a)) (q (w 0x1b3e01387a70b4e 0x1ade1aa86b70af9 0x1ed43d985250d9d 0x27b423287028d9f) (w 0xfcc36f86cf0f52 0x67c26084bf07c6 0x7043d687b90eca 0xefc4b3419f8f6a))) (q (q (w 0x7042ce819e8d9f 0x1d8e1e0854e833f 0x1d961fb84fd11d2 0x1e9c3d887a50d2e) (w 0x33c4c447af804e 0x16ec23a82a105da 0x166c2bb85810ad6 0x23ec29487a10582)) (q (w 0x13f43d684c10cfa 0x273c0fb8974917b 0x23042c185690a9e 0xb1c1b2859b07ee) (w 0x177c45e837d08d6 0x13f43d887a50b4a 0x16443ce85a90f3e 0x1e9c3dc87af0f52))))) (q (q (q (q (w 0x67e0cf81c1004e 0x13fa1bec3f71291 0x1a1a27fc36507fa 0x16740cf479f912a) (w 0x1d8c36e419f8382 0x1d8e280898c8383 0x16941ef838b0db9 0x27da1c5c3fd06b2)) (q (w 0x271c19b8245047e 0x1b7c09087030226 0xff609387a1024a 0x151436fc6830989) (w 0x13dc48983e30a8b 0x9c3d387ad0cfe 0x1ecc3da8525103a 0x67c24787ab0b56))) (q (q (w 0x13f433f47af8f5a 0x9c3d387a90f67 0x1eac2d584d30f5e 0x1e943d6819f091e) (w 0x1edc2c687b90f6e 0x1ed60c889d48f5f 0x1eba40ec37707bd 0x1ee424787ab0b4e)) (q (w 0x108a3d7c19f0f5a 0x288426985c5078e 0x16642ca85050b3e 0x1ec43d287210d2e) (w 0x10ec21744238f6e 0x1e961b9894c8e43 0x9c3d384230f51 0x124439187af0912)))) (q (q (q (w 0x16343d6819f0f56 0x9e3d785a10f6e 0xd92211c36f1449 0x167401347a7878e) (w 0x1a0c2a540278f5e 0x1ec61f984bb0f5f 0x27b43818a1d0f6d 0x1b02381c7ad004e)) (q (w 0x1c0c3d6819f091e 0x27d41fe46c18f72 0x1c8c0138743024e 0x67c36087ad0922) (w 0x9e36085a10f56 0x9c0a6864f0f6d 0x53647082e0804f 0x17120cfc255053d))) (q (q (w 0xf2c2a743fd8b0e 0x13f4276464f86ca 0x1c0e1fa896c8d83 0x1c8e2cd84410859) (w 0xe9e1f983a70975 0x4c624d81311409 0xda23a1c18f0415 0x126c3424369891e)) (q (w 0xc0424d88ea8d0b 0x123c4698a388f57 0xf841fc83b28f5b 0x22560db82088f73) (w 0x26bc51c48bd85c2 0x238603387c29183 0x23fe07080e50ba5 0xbf419482750b75))))))) (q (q (q (q (q (q (w 0xbd44a28a389293 0x38c07385d0929b 0x12bc255836492cf 0xbbc15883289313) (w 0x440068768931b 0x128a4cbc0070f9a 0x16c3e144a3899a 0x26b611e8208934b)) (q (w 0x8324ddc43b04d5 0x25b24e3c20b03ae 0x82a063c467018e 0x10ec04649d1847a) (w 0x27561de83b2811b 0x132a4cbc7cd132d 0xb2419b49ed8806 0x8fc3ba49f18622))) (q (q (w 0x27d607581048eeb 0x265a4fbc311066d 0x27d24fec3150622 0x2140854097812e) (w 0xc144cb4085820e 0x37c36a49f5860e 0xb241678996943b 0x288e10782069443)) (q (w 0xbec36a894b12b9 0x28964a2832a9297 0xf7a513c08b02c5 0x162c1ef49d593aa) (w 0x28c60c682a48b17 0x28de0b0815f0419 0x218a51ec1390e21 0x10ec1ba4a3f8b4a)))) (q (q (q (w 0x29061b984f48877 0x131a521c72108ad 0x252a263c9610d06 0x8743714a458936) (w 0x292630d8202948f 0x292e26f84e10cfd 0xdcc4b1858b1341 0x184e30982028b17)) (q (w 0x1bc2526c37309e5 0x86451c4a4f80ba 0xb740be819e94a3 0x186c2ed819f8406) (w 0x295627e84ee94a7 0x295e107817d0405 0x19ba48bc91712d9 0x16c3ae466f925e))) (q (q (w 0x16c3a3492f8dee 0x20ec02e86f694b3 0x17403386da94b7 0x1d3c02c86ea94bb) (w 0xfa42a24a5f94ba 0x298603387548a8b 0x1fec3a481250dc9 0x1d3c06c872c94c7)) (q (w 0x36439c4a658fba 0x210a533c7eb0eba 0x126c2604a698b22 0x1f1c2c8884094d7) (w 0x23d647a884e94db 0x9a534ca690f91 0x86c3fa4a6f94be 0x1fd4033874894e3))))) (q (q (q (q (w 0x1be411c880494e7 0x34003865c94eb 0x8b40034a7790e6 0x8b435f4a798466) (w 0x1c3b64a7b8466 0x81253ec7e7001a 0x34003816102be 0x4453e4a7f82f6)) (q (w 0x29fe0088a7e94fb 0x18d2540c18b0419 0x443ac8007001a 0x443b84a838eb2) (w 0x2a163ff8007001a 0x155449dc3c71275 0x282c1bd4a878aa2 0x2a2e26884f49513))) (q (q (w 0x271a546c4d109dd 0x82a547c20d0396 0x2a460d681a7834e 0x2a4e1f583f31075) (w 0x1cf624784910e79 0xa9a54ac40d0aa9 0xe6c1eb4a9784fa 0x132c1e4810a9533)) (q (w 0x12e41e84a9b895e 0x2a7602e86e08973 0x1cf4398849b10b9 0x290e2d48a428e7b) (w 0x1a4254fc5ad03a9 0x13dc2774aa18c0e 0x1cf639e89349547 0xcea49ac4cd1545)))) (q (q (q (w 0x14943ad4aa385a2 0x10242078364954b 0x8dc1188a828813 0x2aa61af8414954f) (w 0x2a0a555c3e90985 0xcd2556c2430492 0xdf452f4aaf8616 0x2ace27e85509563)) (q (w 0x2ad63af858f0e89 0x1d7a55bc2830b35 0x2adc2e24ab98b1a 0xe6c3a94ab78b0e) (w 0x2af61cd847e9577 0x972208c41106c9 0x182430f818102d2 0xb8400c80810ba2))) (q (q (w 0x2264313820305ba 0x18260de83270c6e 0x2afe313803505c1 0x6f419386090c6e) (w 0x2afe0de8abe8c13 0x1d4a560c1bd0a21 0x14142774ac3891e 0x10602080f6958b)) (q (w 0x197a563c40307b9 0xc742e24ac98582 0xb0414f4acb8966 0x2b3e1168208959b) (w 0xa7a568c2bd0675 0x18144664ad38502 0x8b418b83348c0b 0xa7c04581a895ab)))))) (q (q (q (q (q (w 0xc445414ad7854a 0x9045414ad9862a 0xb2c5414adb848e 0x16943af4add85a2) (w 0x166c220866e95bf 0x4cc3d6466f950e 0x2b8e2848a8695c3 0xcda1cec1150739)) (q (w 0x2b9e1698ae58612 0x22e436d813b0ea9 0x91c12089969173 0x1f441f487c295d3) (w 0x8fc122899695d7 0x25ee4bd874495db 0x1166265845901e9 0x24c12a85770515))) (q (q (w 0x23ec07d82df0b76 0x24e17d85eb0c52 0x1312145c9a50dc1 0x4cc46a45eb87d2) (w 0xd3426948d585e6 0x15360fb854c89a7 0x2882046c4510119 0x22e45314451857e)) (q (w 0x27c609f89f09173 0x2b9a367c3490d9d 0xc3404b4a21827e 0x1afe00886be812f) (w 0x1ada4ccc1151331 0xd041d146b789ba 0x1eae09987aa8747 0x2b8a531c1771595)))) (q (q (q (w 0x5dc3574acb82de 0x1afe0bd86be8d5f 0x227a521c5af1485 0x1f9c53e489f85f6) (w 0x2b8e0c5819294fb 0x1302573c23d1529 0x2bc624d8aef919e 0x2bce15b83130669)) (q (w 0x2bd641f83eb0df5 0xcd257bc5a70ea5 0x138c2a84af9856e 0x23ec4ae4afb89c2) (w 0x57a57fc67d15fb 0x27ba580c00d02f6 0x147c2694b0387d2 0x1d540a786da960b))) (q (q (w 0x2c260f68338960f 0x166a500ca0109f5 0xfb44194b0b850e 0xa041504b0d8de2) (w 0x2b6419b4b0f8b36 0x2c4e08983369623 0x134a58ac26309a5 0x132419b4b1792de)) (q (w 0x63414f4b198626 0x28da58ec2631637 0x29e451bc00d0022 0x29e6116823302f6) (w 0x94a544ca8909e9 0x14941d34b1f939e 0x2c8e2c688429643 0xf3c36e4b2590ce))))) (q (q (q (q (w 0x72c1024b278a9e 0xe5e1cb80309653 0x2cae183830514fd 0xbaa596c2411591) (w 0x2a7e0058089153e 0x117205cc0b90541 0x29e419c4b2f895e 0x34008816494f3)) (q (w 0x1afa598c4df000e 0x440af4b3384be 0x2cde0bd800d166b 0x1f3a32fc22d0cbd) (w 0x1f3a59cc5250b5a 0x2bfc55548a99152 0x2cf605285d29677 0x258259fc2451505))) (q (q (w 0x2cca2e4c95d0b92 0xbaa5a0c23f048a 0x2ccc15040eb81d6 0x25820c3c01f030e) (w 0x195c3264b438d06 0x2d1e22980c0968b 0x3025a4c1cf1231 0x10b25a5c45f08e2)) (q (w 0xa825a6c26704be 0x2d3e13282eb0112 0x82a5a8c21d0db5 0x2ec1504b538306) (w 0xa940c48b3296ab 0x10042aa4b578542 0x2d6e2c6875096b3 0x1d6a5aec5090e45)))) (q (q (q (w 0x2d863af8b5f8b4a 0x2d8e16885050e45 0x2d9615d82c51661 0x1c54006801107f5) (w 0x1a2a1fdc715000e 0x21ac008800d000e 0x44003816096cf 0x34003877a82c3)) (q (w 0xa7a5b4c8370022 0x3643984b6b84c2 0x2dbe27e859a96db 0x8a574c29f15d1) (w 0x163c5744b7189fa 0x29dc120817b02be 0x1afc008800d000e 0x2dbc272857f0b0e))) (q (q (w 0x26fe19a8241137e 0x29da50bc4f7142d 0x24ac008859d0b1e 0x2ba64df8313062e) (w 0x57c574829f132d 0x3435f8011000e 0xc4c18b817b1256 0x36439b4ae9937e)) (q (w 0x166c2e1876296e7 0x170e57489bf0a12 0x21422bfc57f0b35 0x2db23b1c8330736) (w 0x163c4cb49bf81d2 0x44003865d0582 0x14e4271859d001a 0x2ba62e182d10596))))))))) (q (q (q (q (q (q (q (q (w 0x2cc416081ff16e1 0x2db62e182cb05a2 0x25d411d8afb14fd 0x170c16882cb16da) (w 0x8160db820492eb 0x2c605880a70e1d 0x1f3a311c62305c5 0x2aca5b6c7bb037a)) (q (w 0x25d657489750482 0x1e1a574c58f0f91 0x2dd60068011000e 0x2dde06f80e90e3d) (w 0x1f7a5bcc0db0e4d 0x2dee38387470152 0x2c438280a90f89 0x47409086f08163))) (q (q (w 0x2dfe006801496fb 0xcda5bac86116e9 0x4453b4b818626 0x1b8c02c874694ef) (w 0x1bd402c875a9707 0x2e1e10181bd170b 0x20ba5c4c4531451 0x1d7a5c5c83d0b1a)) (q (w 0x15525c6c6f900b2 0x3641ce4b8f880a 0x2e4e53088329723 0xca25cac21b0655) (w 0x13ea5cbc2af023e 0x108c1b24b998332 0x15f431086b89737 0x2102310c27104ba)))) (q (q (q (w 0x213235cc84f0b42 0x22fa5cec58f0b22 0x6b412749af935e 0x2e862928ac0973f) (w 0x11fa5d1c23f0671 0x126c35c414d829a 0x41c39788d50922 0x1643a846b987c6)) (q (w 0x2e963d488d58dda 0x7125d3c3dd105d 0x1dfa0e2c203006e 0x19325d4c22f046a) (w 0x2b5a5d5c499092e 0x6845004bad8ab2 0x80c00c8180975f 0x156c1f884789763))) (q (q (w 0x16e44b08499092e 0x18f447d893312ba 0x131223cc32b0c72 0x149423c4bb387e2) (w 0x125c1f4895888f3 0x25845d9848f0932 0x23ec49988cf12ba 0xcac31c863d0c7e)) (q (w 0x181e3038bb092b3 0x27c0884bb58b9e 0x2ee61ef882e976f 0x130a5ddc18d1155) (w 0x194c1b64bbd891e 0x694011436d8ba6 0x39607285c68047 0x1cba329c1851589))))) (q (q (q (q (w 0x7c45434ac581b2 0x8c43bf41f19566 0x83c1044bbf846e 0x2f0e5ce87c49783) (w 0x1cbc5e2c7971329 0x4643878bc78dda 0x2f2e08f8bc98246 0x1e2c31c8afd1095)) (q (w 0x2bf6093848f0652 0x211c5cb8bc90651 0x2f2c4484bc9901e 0x17bc31382df052a) (w 0x2bf44218bc90c6e 0xbd43e2880f108e 0x2f1c4214afd81d2 0x211c09381230232))) (q (q (w 0x1aec4484bc7901e 0x1c3c5e38291051e 0x21240748afd055e 0x1f142d385a51082) (w 0x1aee3a887f705ea 0x2bf608f8bc70e1d 0x1f7c3e286bb1739 0x16f4286847e8d77)) (q (w 0x27c409f8a788a1b 0x119c2064a798162 0x2f2618a877e978f 0x29e64238a791121) (w 0x1dfa12cc25905c5 0xce419d8315059e 0x17225e5c13f13e2 0x212c3768bcd87e6)))) (q (q (q (w 0x2f3e107823b0472 0x13025e8c5db1179 0x123c5e78bd10d0e 0x18742a34bcf81d2) (w 0x11c427b870f0162 0x14942c182cb0b36 0x8b442586ed0efe 0x83c11d82330472)) (q (w 0x2f4e20089908c3b 0xce43808aa31791 0x2f4c4254bd5828e 0x1ddc24a882f12ba) (w 0x19dc3698bd50e5e 0x2f3c421861d17a2 0x169c42080e91092 0x123c260461d8b4a))) (q (q (w 0x8b4165877e979f 0x51c19c83370466 0x17bc33d8bcf1086 0xbb417d872f14f2) (w 0x1f7c2d388410c3a 0x24e230ec7510d76 0xce45e5833b03da 0x8cc116877e83db)) (q (w 0x2f2249ccbcb13e2 0x18745ce4a798622 0x27c4397461d8f8a 0x1dfc08e81170e1e) (w 0x8cc11c822d0dda 0x44c2d981ec9793 0x1d4430e86bb1792 0x1cbc0d38a7883db)))))) (q (q (q (q (q (w 0xcec0f6870f022a 0x1aec3a88bc90672 0x2ef20d3c61d0226 0xfd44ca41ed87e6) (w 0xb7c577862c87eb 0x187617d80d90936 0x236225ac2390969 0x210235dc0e9091e)) (q (w 0xc743bf4aef8b4e 0x189c45e431b8636 0x69c2ce884e863b 0x22f61f78b44834f) (w 0xb7a0d3c1a71785 0x119c5074b4581b2 0x2f26221810a977b 0x11a626584690811))) (q (q (w 0xa3e194828f05bd 0x132c2e2859f0a99 0x2f2e18b877e8a9b 0x86c17a84791741) (w 0x80c14988c688f3 0x2f0c2d28849037a 0x22643d487c50552 0x49c1078a390c6e)) (q (w 0x26d2463c7f70ea2 0x16e444d852307c6 0x2f4e4258b6f0aee 0x2f56101829305b9) (w 0x11e45ebc5a51091 0x231c5ce8bd308f3 0x18fc34c88fb119e 0x83c51c86370c72)))) (q (q (q (w 0x1ea43e28845101a 0x1d44093884f05ea 0xf8c44d48c78fee 0x2f6642589150aaa) (w 0x18fc34c88cf08f2 0xaa41948bc30c6e 0xbd43d48845101a 0x2f0e3fb8751024e)) (q (w 0x19bc357c4410d5d 0x212c48a8ab316de 0x20ba5edc80f108e 0x1a6423c4bdd80ce) (w 0x86c51c8637173a 0x49c4638bc317b6 0x1f14422880d1086 0x1d4442787f70f52))) (q (q (w 0x231e0de8bd688f3 0x2f0e44c862717aa 0x1f1451c8637173a 0x83c42782f50f52) (w 0x1f7c3a887f715fa 0x119c54a4bdf834e 0x203c423884b122a 0x28e45e1863697c3)) (q (w 0x1f145ce8be10436 0x1fdc5ef8afd05ea 0x11e43d4884f0ea2 0x2f5223cc1a70fbe) (w 0x1bb25e1c8990c4e 0x2f860a18bdf80b2 0x24545c74be38e5e 0x196c1d04be59096))))) (q (q (q (q (w 0xedc247865b8d1a 0x2e84289895d02ba 0x18ac31389530d96 0x84c10b825705ba) (w 0x20341078be50a4a 0x84e417877d108a 0xee4247865b02b9 0x7a42de8ac10a26)) (q (w 0x28020f4c6cb0a56 0x25842a3826d07e2 0x8fc425877f0a4a 0x1df4422824b048a) (w 0x2e8449a85468773 0x7a41dc8be50a4a 0x5f40bf862b12a6 0x20bc2ac820317aa))) (q (q (w 0x2bba0f4cbc30d52 0x185431482e101d2 0x164376821303d2 0x212402f806300ce) (w 0x213c0d387a90b4a 0x1f142ac84790fbe 0x38607080e483d3 0x95c0708623052d)) (q (w 0xb4c10b80b10b9e 0x83c1998be50552 0x1df4422880d0406 0x2e845f240e58f8a) (w 0x18ac49989530772 0x190c070815d05c6 0xa4c0bf82010b9e 0x18c3be8845101a)))) (q (q (q (w 0x1643768067105e 0x212c1258be482ff 0x174447f82588403 0x2e840ae868d0d1e) (w 0x1854314869b0402 0x1bb40a1817f01ca 0x18c0338059105e 0x1cbc2d2884900be)) (q (w 0xbb417d82f905ee 0x1f143be880d03d2 0x1f7c42781a70f52 0x1f7c463855908f2) (w 0x2e7442181a70f52 0x245a072c7510f8a 0x20bc376814f0806 0x203c423806700b2))) (q (q (w 0x11e407287a90ea2 0xb2c19b40e5834e 0x69e24785ba82ff 0xf720f4c5231565) (w 0x12bc4b642018d9e 0x39210bc4cb0427 0x16141be40e58b3a 0x1f140728b9c84af)) (q (w 0x9661898bca81cb 0xa4e031805f0ba1 0x15242a3838309f5 0x1d4214bc1e103ca) (w 0x6dc48c42f98162 0xee628682e08667 0x18e431388dd11f6 0x275c26144798c6e))))))) (q (q (q (q (q (q (w 0x2f4433b868713b6 0x3a423c8a39041e 0x169c4248841091e 0x1f7c42782f50b4a) (w 0x2f5a286c843024e 0x14ae074848f08f2 0x212433b839b13b5 0x1f7c07485a517a2)) (q (w 0x123c2958a39041e 0x49c3ef884f05ea 0x2bbc286882f1086 0xaec162877e8a1b) (w 0x190e50b85b88c47 0x276a286c50d0ea1 0x16f41cc86cb11ba 0x10142a9852307ba))) (q (q (w 0x28e4528820f0dda 0x49c17a848f0a56 0x14343d48aef1086 0x196e3ef884f0ea2) (w 0x149455f89590a25 0xcac31b8699037a 0x2bba346c2f50436 0x212c10d832b0a56)) (q (w 0x1f7c42782f50cb6 0x1ea44218751024e 0x86c5ed452b8a1a 0xca451c82a9041e) (w 0x155429d85068cb7 0x102c20845078aa6 0x2f72283c5070823 0x1d4428687a90a56)))) (q (q (q (w 0x14ae0de82dc8a1b 0x18fc47d88cf17a5 0xcac311853b8c72 0xbd4421820f0462) (w 0x150c07287df109e 0x18fc4678bd8918f 0x24d62a189179086 0x24d419482a917b5)) (q (w 0x1f7c42782f5118e 0x25ba463c5430f52 0x231c3a84935831a 0x25662d58840918f) (w 0x210c11786ed03da 0x72c31f88cf095a 0xbd415486230652 0x3943d487df109e))) (q (q (w 0xb72256c8c71096 0x63414f82550666 0xbd419586370c4e 0x285e07287df109e) (w 0x285c528c20f120d 0x12b607287a9095a 0x151c50bc4f71191 0xbd4195863d1266)) (q (w 0x134c3d480e50fbe 0x12b442485250a1a 0x2944463884b109e 0x2f7a256c0e50f52) (w 0x394311850d8486 0x2f4c3fb8751095a 0x18e431f88fb119e 0xbd4421820f0656))))) (q (q (q (q (w 0x1d443fb87df109e 0x14d455948c79096 0x2f6c07286230a6b 0x17da463c84b118e) (w 0x18c02f807f07de 0x1eb44ed8aab05be 0x17bc24780e91122 0x233c31b88dd0c4e)) (q (w 0xbd410d832b0c7e 0x210c427850b12b2 0x12b4463877d0fbe 0x245a2fbc7510fee) (w 0xaa431183290a1a 0x1f7c42782f501ca 0x14ec195450d9096 0x2f6a29dc2f51086))) (q (q (w 0x213c286853b041e 0x212434684ad0fbe 0x211440687510bee 0x12b442788430fbe) (w 0x49c3a844ad8fee 0x210c3fb84ad0a1b 0x3a419982e0895b 0x224445982de8667)) (q (w 0xcac31b85ef0c4e 0x2454503453b81d2 0x241c072884b177e 0x152a2fbc4ad01ca) (w 0xfcc2698933142e 0xcb4376859d0c7a 0x82c072820f1752 0x39415482bb031a)))) (q (q (q (w 0x13dc3d886ec9167 0x83c58e857f1752 0x1bc44286b8918f 0x246401f803d123a) (w 0x841bd8253144e 0x282c27a817504fe 0x231c2698ad7139e 0x28c4483829f041e)) (q (w 0x150c2cf88b3031a 0x203c42387a90bee 0x1fdc42180e50fbe 0x6c44e6403d895a) (w 0x1ae62cf84ac8bef 0x2852459c3e90a95 0xac35081b50c82 0xe3c1bd84cd1582))) (q (q (w 0x2e3c27784f30a46 0x14040c485510aaa 0x134c2ac86108057 0x6404084ef0ba6) (w 0x80c17082dd02fa 0x18dc44c8627157e 0x1dfa0dac1bd0656 0x2acc37685390056)) (q (w 0x20340da820f0432 0x281c14687df0efa 0xae42480e509fa 0x27e44e9825714c5) (w 0x13b43bf8539136a 0x1cbc2ce84d3139e 0x281c2cf802b05e6 0x1f7c407884709fa)))))) (q (q (q (q (q (w 0x37c1d0425781ca 0x145429383e90e5e 0x15942a3854b0636 0x6d430184f70a0a) (w 0x2042e885cd0cb2 0x80c17082dd0032 0x189c34c8abf1266 0xcac31b863d1132)) (q (w 0xa343be880d05da 0x21240de821b01ca 0x189c0cf431b8fbe 0x86c19586371132) (w 0x188c3ef8849037a 0xf045d3419f81ca 0x148c29f8545078e 0x13dc28184b30b8a))) (q (q (w 0x273c3bf8a070b0e 0xbcc397859d09a6 0xc6c4078847033e 0x210c07282571096) (w 0x3a41d0419f8fbe 0x19642b280690a2a 0x17442e686030bba 0x20429383e907e6)) (q (w 0xb742a3854b0032 0x2afc499820305c2 0x13dc44c86270d32 0xcac0da86370c7a) (w 0x2332034c1bd0436 0xf4409e83a9010a 0x12cc02986ed07c6 0x11d41b284bb098a)))) (q (q (q (w 0x166c2c283891452 0x233c31b832d0552 0x64410186191132 0x211c27784ed02fa) (w 0x86c0728843101e 0x2ee2042c2571096 0x1aa42a583e307d2 0x5f427482031132)) (q (w 0x140c531859715ae 0x210c407808509ee 0x95c425821b01ca 0x2eba042c59d02ea) (w 0x1aa419685471766 0x186444c88cf0c6e 0x1acc1cf8ad6871f 0x5f427784f70a8e))) (q (q (w 0x214291838f0406 0xbbc397859d09a6 0x5d40ec806905e6 0x21240de831b033e) (w 0x95c425821b0d72 0x1df4422880d007a 0x210c072828d0fbe 0x210c28684ad0fee)) (q (w 0xa0c14f403d8fee 0x294451c406984fe 0x21041998750810b 0x21431b86270b56) (w 0x1fdc3ef884f05ea 0x13f4063419f81ca 0xf4407884704af 0x100c0a282168637))))) (q (q (q (q (w 0x19c376882f0667 0xe3e407884700b2 0xc941d0c72f0ea2 0x237431385ab1082) (w 0x1694426863911f6 0xf410d8a390c6e 0x67c3d4831b1096 0x67e3ef87f7109e)) (q (w 0x16e45df85251095 0x1fc29d86210576 0x124c44882df041e 0x17bc313831d11f6) (w 0xa3431b863908f2 0x1f7c07480e505ea 0x1fdc3ef884f010a 0x1564072819f1092))) (q (q (w 0x21040cf85b10ea2 0x154c24a862e8637 0x1bb41c784130e5e 0x86c10c86cb1096) (w 0xb844a68627041e 0x6f43a882f501d2 0x1f7c420831b0f52 0x2124427803d0fee)) (q (w 0x1e3c105431b833e 0x232427b89150a4a 0x213c31e8933031a 0x67c26980e51092) (w 0x213c3d485a7010a 0xc6c07287f70fbe 0x2acc10781b4810b 0x2e84291884b122a)))) (q (q (q (w 0xb742af85650b72 0x18e4313869911f6 0xa343be880d0c6e 0x1f7c0de80e505ea) (w 0xbd4426865b1092 0x67c3fb87df109e 0x21618d80850b4e 0x2c0c9419f8b3e)) (q (w 0x1d44448809f138e 0x17bc072859d031a 0x214420859f0fbe 0xe3c49282e0836b) (w 0x1d440de862701d2 0x1fdc0da87a91082 0x2142cf88490fbe 0x6d604285a1007a))) (q (q (w 0xc6e0728a510655 0xaa429183fd15ad 0x2454528832d0a8e 0x12c40c688c909ee) (w 0xc6c17682f30e5e 0x1f7c354803d0fee 0x67c042859d09a6 0xc6e07281b50c6e)) (q (w 0xcac10d802b1095 0xac17983a08057 0x1ea4042803d0fee 0x18dc0cf87df0636) (w 0xe6c4aa402b836a 0x2160c18ad6807b 0x1d420c1c14b08d1 0xac0cfc7f715fa)))))))) (q (q (q (q (q (q (q (w 0x12ac20682168057 0xc6e2048216836b 0x154218ec04f0215 0x2e8c3bf438f8cde) (w 0xac15b82bd14f2 0x91453c43a181ca 0xac1d083370676 0x1dfc12c8ba28743)) (q (w 0x39401582b7057a 0xcec122825887fb 0xff601583fd066e 0x2a1a234c05b0fe9) (w 0x1640134479838e 0x12b602d88328927 0x227225dc20b004d 0x14364d384c10896))) (q (q (w 0x20fa293c3f31101 0x28c4013453f80b6 0x159611782088aa7 0x4c22c2c067004d) (w 0x13f43e841318aee 0x7ec0f98ab28b0f 0x17362c6873a8b2f 0x1d522eec5910f91)) (q (w 0x16437b44ad895a 0x188e02c86fa8c07 0x1bea317c0590db1 0xfa437b453f8a7e) (w 0x1be232cca930dd6 0x36c4bf465b80b6 0x1ae628284f28cdf 0x20f23bec05b1079)))) (q (q (q (w 0x16443e8478f80ce 0x123c1f588308f53 0x11d2422c4c1098a 0xe4e2cd843f0726) (w 0x155244ecb6f10b1 0x1014463c5090492 0x23864708744922b 0x1bfa48bc0671075)) (q (w 0x2b622380b1015a 0x24965b784411699 0x1d824aac0670e19 0x2d4a4acc83f00ce) (w 0x340b0497f846a 0x16437c416182f6 0x276e06d850c939b 0x19ba2ebc5d70a8d))) (q (q (w 0x21cc53b466f8922 0x5f4524868693f3 0x2856033875c9417 0xa7a4e1c21b1385) (w 0x1c0068a4982be 0x270c3418aaa94c7 0x2aac34189a89387 0x29de10d8a729353)) (q (w 0x1ebe1f487af1555 0x1bba53cc39b1345 0x1d82549c6fb091e 0xc044404abf9586) (w 0x36c42c4ac18e72 0x1643774ac38e72 0x2bf6074850c95df 0x1f7458ec0670e8d))))) (q (q (q (q (w 0x2d4e02c86e2969b 0x143607484910a19 0x1c9a5d3c0670fb9 0x2c740134ba993b6) (w 0x1bbc5498afc963b 0x2ee627b87b0975f 0x2efe41880df0e59 0x13b25e1c18915ad)) (q (w 0x11325e5c34d068e 0x276c39d4bd18836 0x2f4e2c689db90b6 0x2f560d281af09e5) (w 0x2dfe003801116fd 0x2bf25ebc0e90f75 0x1afc5314bd9891e 0x29260b18a4894c7))) (q (q (w 0x17bc3148637051d 0x98c05c428f8be2 0x16444254bdb8572 0x149441d4be58fa2) (w 0xc343bf4be79072 0x1c0088688861b 0x17343974be9801a 0x2fae29989b48b9b)) (q (w 0x3400380110cf1 0x15440fd8a8697db 0x21f4247885697df 0xc7c0fc810297e3) (w 0x2fce2c18b6e8207 0x1fda5fac5830b35 0x46c3944bf78b1a 0x27660de89d897f3)))) (q (q (q (w 0x26d25fdc11b0cdd 0xdf45f54bfd8a6e 0x15425f5c46b1456 0x7ac0b041fb83f6) (w 0x3006033875a97ff 0x2ad2601c0670ea5 0x30162c787c300ce 0x297a256c4ad0de1)) (q (w 0x16437a4c078496 0x302e60088389813 0x2cc2606cc031061 0x8fc52f4c0f8482) (w 0x46c09286d89823 0x285650a883a9827 0x1f725a8cb510eb9 0x6f443c4b1d963a))) (q (q (w 0x445314c158fd6 0x5d41284a6382f6 0x291c3f54c1782e2 0x306608d899c948f) (w 0x306e3a885a51571 0x87437180d90db1 0x2b143ef4c1d94ce 0x307e1838ba2958b)) (q (w 0x30625d4cafd1751 0x4843844c21813e 0x4e437f4c23824e 0x16344e64c25824e) (w 0x1b5a614cbdf184f 0x1c3c14c2b80b2 0x1bf2616c011001a 0x1c7a617c1210236)))))) (q (q (q (q (q (w 0x30c661786ff025a 0x30b25f6c86f17d9 0x50c52f4c2d90aa 0x1bcc5bf4c33866e) (w 0xfec0968be896ff 0x1c345328980986b 0x1cb424d883e986f 0x1644c086d69873)) (q (w 0x30261dcb5301d2 0x302a4eec2a113ba 0x2a8a61ec75d12ba 0xcea61fc2450286) (w 0x284c3914c418286 0xaf40b881a5035e 0x310e03388309427 0x311609281370dfd))) (q (q (w 0x311436d81210dad 0x235e15e88d6988f 0x20fa624c28116dd 0x4b439a4c4b97ce) (w 0x2b5a61acc3507f6 0x25743f44c4d80d2 0x20fc5f385bc989f 0xa842f88bb697cf)) (q (w 0x255a049c0d90126 0x16dc23a8523071a 0x255e5b785770882 0x123c5dbc97d1121) (w 0x25c41888b6898a3 0x30dc52f8143066e 0x30ca629c0c30e9e 0x314c033871f15b2)))) (q (q (q (w 0x11d2619c6870bf2 0x2dbc27e87230b12 0x31562d385ab1422 0x27e262bc92b0d7d) (w 0x50c19b83150622 0x16342d3875f184e 0x31642d385cc98b3 0x1be262cc49b088e)) (q (w 0x315662a85a7080a 0x1a3c43d815d1741 0x1e5443f88ff0b56 0x1d7a347c7ed104e) (w 0xb0462c4ba18b4e 0x9411f864698b3 0xadc0a180cb16d2 0x30dc6298a5f0552))) (q (q (w 0x9606180a900ce 0xbec2d289571879 0xb042c68c330ebe 0x111c25e80250e8e) (w 0x1a1c2f385f90186 0x3164260867d11f6 0x255e0a18970804b 0x163462a85a70d1d)) (q (w 0x16403182c1088e 0x17e406184bd1302 0x130433d86990d0e 0x2e82012c02518b2) (w 0x9e2012c0250b1a 0x44c618812115b2 0x220a012c0c3004a 0x94347c58d0b4e))))) (q (q (q (q (w 0x123c57e8ba6804b 0x11d24c0cc430242 0x216c44e838b0b02 0x30ea44ec5430582) (w 0x13044ff86870bf2 0x12f444e848f1752 0x2276160858d088e 0x27fe18a83111859)) (q (w 0x50c10783a71525 0x14944ff82791436 0x216c42c85a517e2 0x2e8625e848f0e7a) (w 0x2e9e42c8afd0fd5 0x1cc40a189ff04f1 0x2ebe57e8c19175e 0xbb43f685a5189d))) (q (q (w 0x1b8c5d4814304f2 0x1645d38baf0fc2 0x1a1c33e85f911f6 0x260444e8ba10982) (w 0x942c680a90186 0x295c50d4ba18242 0xb8412a82ed053e 0x18a430b81bd13b2)) (q (w 0x16942f885f517e2 0x220c57e889101d2 0xb045d087ef10ba 0x2a409080250b1a) (w 0x1f746288830804b 0xdf44af847494af 0x2dbc27e87230b12 0x30fc4a3495f8582)))) (q (q (q (w 0x8745904947848a 0x251c2d38c269743 0x16cc15e816f02e2 0x21625d3c5b3004a) (w 0x123c5498bf11742 0x30ec5774ba18b66 0x2e8426086870bf2 0x4840618c270b4a)) (q (w 0x2e9c4c0889d128e 0x940b8816f057a 0x227609080c30b66 0x17341c0c3190701) (w 0x167442d8c270cde 0x2a422381210582 0x9601285a10b1a 0x17c412a862913b1))) (q (q (w 0x1694448829f10fa 0x1a3c441885d0312 0x163405481210fde 0x5c45e1468f857a) (w 0xaf4347859d128f 0x309a012c89d004a 0x276c18482790286 0x220c2d7885b091e)) (q (w 0x942c681210b52 0x257a012c0250b46 0x1c8c14089dd0026 0xb044958b6f09fa) (w 0xcd418a872e8d1f 0x213c3ef82410c3a 0x19c532489d8efe 0x50c1d0495f8222))))))) (q (q (q (q (q (q (w 0xcd412281528743 0x5bc0b88321066e 0x2d344488c0c9303 0xcd40fa810893b7) (w 0x15c41c241f5862a 0x166c2738574870b 0x114c2ca84ec8ae3 0xa8456685710ad2)) (q (w 0x114c27a4aef870a 0x166c4dc829d174f 0xe14577856f0ad6 0x9040fd8334870b) (w 0x91462089809373 0x123c0908bb69303 0x233c0f686ec95df 0x1cbc316884b12ae))) (q (q (w 0x1afc30e89d9113a 0x27c150825504c6 0x1f7c2d2884915de 0x484420884f108e) (w 0x2a4c5d08526913b 0x1bd2293c4c50982 0x16437786e313b2 0x149e29386870bb6)) (q (w 0x2bbe3f780e910b9 0x50c19b83111601 0xe1444e4b0192ae 0x42244ec0250b4e) (w 0x50c3ba4ba181ae 0x2276160889c8eeb 0x2b2a4e4c1891391 0x9542938ba9848e)))) (q (q (q (w 0x1b8a293c5a51392 0x44402c86ef01d2 0x169c09085269393 0x30c44e82bd1302) (w 0x2f40b24527897a 0x16a429341658176 0x2276247897c8a4f 0x213c3ef8c511081)) (q (w 0x54c1888af8975f 0x2be60ba89df04a2 0x19c0908a57107d 0x1d941a6869694af) (w 0xf8c47447b38f66 0x239c3c183490d76 0x295c3d2876d02be 0x4842d58baf16aa))) (q (q (w 0x1e0e1608acd004a 0x1cb252bc4530d81 0x20ec61c8a651296 0x302c03387dd107e) (w 0x295c52f8b0114cb 0xb044958bdd16aa 0x2ebe566801f09a6 0xe843978ac51489)) (q (w 0x1a3c42580590dda 0x12f442787df1092 0xd5c45b815e958b 0xd5e00f83df082e) (w 0x2ede24d80d91295 0x239c33c868b0d12 0xebc4b146898eda 0xdcc1ab8b010d12))))) (q (q (q (q (w 0x108c5628b5514ae 0x1e0c26985b1175e 0x30c25e8acd003e 0x24ac04f8527004a) (w 0x18745f143578582 0x12e23b6c84f0fbe 0x2be4025806f0286 0x5b434b851d0a2e)) (q (w 0x24ac49184f516de 0x2f422985ab0582 0x5b625e81ff0eda 0x5b42698ba70ed9) (w 0x9fc1408a1b04f2 0x954045829d0352 0x9409080c306ae 0x13f4391416d8a4e))) (q (q (w 0x1afa1abc2c104fe 0xd5c50d82411892 0xd5e16082a11256 0x115c1c984450859) (w 0x23c043809103ea 0x1c8c62b81a909d2 0xa844ef8af902a6 0x115a0fac2c1054a)) (q (w 0x13a43b6845b0696 0x9fc1308b0f04f2 0xb041508255054a 0x1f7c30e872e8697) (w 0x255c0488457109e 0x1c8c62b81a909d2 0x7fc1ab81f50696 0xa8412a82a5097a)))) (q (q (q (w 0x2c3c391434b8582 0x1bc1e843578582 0x9fc29e8a1b04f2 0x6a4302804b02ea) (w 0x24424284830d2e 0xb04150890108ae 0x2b145ee43938b62 0x7d40c884e90726)) (q (w 0xa941a5835709fa 0x12f40ff82c11256 0x94293816d03eb 0x21f20b6c0c30242) (w 0x251a1a5c7ef037a 0x5b60b682bd0a4e 0x11041c48a5708e9 0x24945b786c10542))) (q (q (w 0x16b426983938582 0x12f4061816d0a4e 0x2ccc5a08ac8888b 0x1cb406d88308907) (w 0x1a1c2fc811100ce 0x2c042d7873d0982 0x2f405d8483159a 0x12f404f8a5f17ba)) (q (w 0x212a242c2c11256 0x290c10786ed0f62 0x13a413284831592 0xa845ab82a509ee) (w 0x120e160892b06ae 0x1cbc1848be104f1 0x2e8225cc8410cde 0x266c04e83c50792)))))) (q (q (q (q (q (w 0xf8c49b84170612 0x277c57c83df02a6 0xd2434b409d897a 0x2741ef83e107f2) (w 0x16bc25c83730176 0x120c04f84850846 0xb0449585ad09a6 0x484061809d83fe)) (q (w 0x11140b68527004a 0xaf40b88b5c82db 0x11160b88b62882f 0x121624d8aff0981) (w 0x5b6293844502d9 0x2cd225cc5ad09a5 0x145e006817b000e 0x1cb228ec97502d9))) (q (q (w 0x22bc1f488310cde 0x14f62ce816c8a4f 0x130426285a10a4d 0xe044af85ef0cf6) (w 0x484160809f14be 0x1bb228ec51d02da 0x19bc39780590702 0xd2445245279082)) (q (w 0x1db61b989630c0b 0x24ac293878388b6 0x147416085a1013e 0x14760b680250242) (w 0x149e048845b085d 0x9e4267823f02a5 0x16fc04780871436 0x281c2cd81a90d7e)))) (q (q (q (w 0x149c22b869709d2 0xa9415089470b42 0x250a043c9011256 0x286c0de862b041e) (w 0x964424884113b2 0x16842cf80870fbe 0x5f41508255128e 0x12f428e82c1054a)) (q (w 0x5b429e80250186 0xe12012c16d0b46 0x2bc431640878582 0x26e4603838e82db) (w 0xb043a6875909fa 0x310438f4259804a 0x258450f820f16a2 0x1c8a1c2c75d0a4a))) (q (q (w 0x152c57c84cf89ee 0x286c13c820f0286 0x1d4c192871f15b2 0x16943af89470b56) (w 0x7fc16083850eb6 0x1d843a380c3097a 0x943a7875d07d2 0x176c46e893311f6)) (q (w 0x1a1c33d86810cfa 0x9643ae83e9098a 0x2b6212cc0250e9e 0x2b6228ec279187e) (w 0x30c25e83371302 0x1dd45414527804a 0x9429382b7057a 0x44c6188c450db6))))) (q (q (q (w 0x96601280c304b2 0x1b6c28ec1430a39 0x14f66188c450a4f 0x110423a838b0d1d) (w 0xe2e1608b6f0f66 0x943ac80c3097a 0xfcc293425984b2 0x24cc50e83850e3e)) (q (w 0x130434386810bb6 0x169c3ad8753157e 0x1d7416087610b4a 0x2be426787b0870b) (w 0x12f40ff8b510db6 0x943ae82c10186 0x149e2d58752899f 0x23ec4ae83250eb6))) (q (w 0x19ec33e85db11ba 0x126c17d84c10d0e 0x251c267851d0e3e 0x1d843a383850ebe) (w 0x9412c875d0582 0x4b3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,109962371203209),(17,8560307163784455504039),(18,7121267424513164042265),(19,1425454),(21,117660630597718),(30,109411771653779054783848495),(32,981896331680506002),(52,103916131229862),(66,73146875104243433854066857),(67,133605092761783),(70,14631461015),(73,255922915880577923153822560825965732421661),(75,8117409665079062012051),(78,23021349504833886829871130675199364859178028105759),(86,819738700904062999),(88,963870386016215063),(92,968375087236792473),(99,8892389116999087431874),(112,117570471193471488694116358),(114,117660227911766),(117,6936818042713054355603),(121,119859250954395),(122,8412728724089973891266),(129,41875144472763757057525538908229812372),(134,128108339847318),(152,9039467599401442320401),(166,27808651491857247890653210),(173,282280554095039643588122443794),(174,23757471843),(175,873790146729820294),(176,1026919682631098536),(177,873796743799586950),(178,1022435325195247754),(181,14905419600110310195234),(182,1418702608608264221),(189,107214464712872),(191,106115490029728),(192,1324087979945549830),(193,8412728728487013326993),(195,68915671629080378624761991),(201,8929061901822569136274),(207,117660629778465),(211,14020088509750865256508),(212,1089973376486105234),(218,72846193360510444545245341),(224,9298244509318241714379),(225,10994736874783114616842),(226,747805852612901954708832616486),(234,1053937981860438154),(235,1053944579265749130),(244,16174678125),(246,106390084321065885076029457),(248,9298244509318241452203),(250,23021349440859638693071606291133839291980343148575),(253,1085495066230128813),(256,1026942225035681992),(258,96768768655403),(265,1026944424931246237),(267,8412728721889943617693),(299,1085496718115217602),(300,623980117333641071888068509721),(302,11289920813158069854226),(309,981902380739747986),(316,106115490046112),(325,927841588460568607),(327,86742825904327642453377050),(329,14942159963120948469778),(331,13578424996242584346664),(380,963870386016665623),(390,64684505060910222651138134),(397,68917073707736816625623185),(398,66497856833787026402869393),(407,8412584596255769239727),(409,8412728721340187779217),(414,80273610948675),(421,9298212957725321977899),(425,289712427452904645289872523298),(426,14942313105852063088706),(427,9298249011815740006550),(436,37782510941170765541015584),(437,1468216364308684806),(438,212947450041573385342862573574),(440,15168364745),(442,968389382498336903),(445,963883583378350214),(446,8892357580805304344770),(448,1139516820946133137),(451,127558517137609),(453,623994625993187657697428168856),(455,623994626140779617538184446124),(457,623994625919400673705605914776),(459,1049431082355728518),(462,10551785325185745502233),(463,1950160347839463456),(464,7896075760540889260118),(465,262473514573395310948597170186),(467,4169450602747650113553),(472,129206576603275),(473,1053962173263995018),(476,63145348290970494991996903881989120026),(486,8154397742012795330696),(506,8412728722440572125337),(509,810742502202212376),(510,9335016373882610393174),(511,8412670175645416308881),(516,8412728724089973784721),(518,8892357587952331268290),(520,8892357580805304238225),(523,9298249016763542331561),(525,2028466291749516060052333485178886),(529,15168299209),(531,12802603372845937917984),(534,1135041812513849524),(535,1089990970819895442),(541,968391031765778567),(546,138554707026089),(552,869296444452053046),(556,68917073743777161671098528),(558,1026944424528675010),(564,927847080649809937),(572,623994626214584604382704558251),(577,343044839871434671131836334990346102161440),(578,37783101309056310537617437),(585,11677196305),(590,8412728729038447247554),(591,114363102093451),(592,8412710713539151020189),(593,13288415331),(596,9335079445721964413122),(598,123159127916640),(601,9335079443521531822237),(602,869298093920854161),(604,16242204859),(605,11812519982),(611,309519165923789313519569469472),(617,16242262243),(619,80273610948709),(621,13429788191944845393964),(637,197919140020264),(639,623994626214566603730171035842),(643,72846193301948804774600849),(646,29319808824921777947009053),(651,1026919682631073959),(654,869295343933726750),(659,15771320350),(660,72842392754699580916326432),(661,11585037196439035723823),(662,101167351931015),(663,12322934001327489499206),(666,132506923172013),(669,3732416480631746550397719739105311),(670,7121267454753089265694),(671,1135020365459718175),(672,76171219020335037466517712),(674,4169450606599229530144),(678,76473561115164140616687776),(681,101167351906350),(690,96218878656657),(696,9003105598140782624935),(702,1675403390463148084),(703,139104530268344),(706,11677589535),(707,128105319366710),(709,125358755668118),(713,213862662717494),(715,16174784685),(737,139104395731128),(739,14351864145614343323654),(740,37783101309053563100954672),(741,14499438098204019736582),(742,133055269535772),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,1445717610041507888),(748,3514655),(749,3547451),(750,123157516910679),(751,138554640253129),(754,3449113),(755,3547417),(757,1585329197751590944),(758,3547421),(759,3383583),(763,124257230577833),(764,3547423),(765,14499591230488700059682),(766,2974049),(767,14794739135668052885538),(768,215511930159158),(769,1080943082922696735),(770,1026937277166215366),(771,117579178034163979120885800),(772,155186539079191546771280519075977541050402),(773,3186987),(774,1585320400517603353),(776,224308023181366),(777,1445681871819456550),(779,3481903),(781,3547439),(782,37782510797047329315872797),(784,4317051569788667977746),(785,1134986279256449055),(787,3383611),(788,3416379),(791,702640709861367836),(794,80273610948638),(800,3547457),(801,14020354227077420752956),(802,111225787599529900205940815),(803,6494033124652764766344),(804,10219946622982417875010),(805,3514715),(806,15052993570294320398402),(807,596757225045801650684908077250),(808,3318087),(809,15168037033),(810,3219811),(811,123616834470152191827386402),(812,1080977169931051089),(813,1089950282311917599),(814,1089951383434608754),(815,869297544769167533),(818,1085473625417711761),(819,3383639),(820,3449175),(823,3579078195460010385430),(824,2842911),(826,1589803107410591770),(828,1080944184179867760),(831,127558517186767),(833,3023201),(834,4612122903329129103389),(836,343044507442723926749867794979433411371039),(837,1053922586415644778),(838,20771479611373918284407259527203119136),(843,125358755643586),(844,3383659),(845,3416427),(846,2974043),(851,26296350451642499535708185),(854,1008885487811026975),(855,9039990091184245964973),(859,35365286459720864111280180),(860,13288939686),(861,309514329630138465305336471574),(862,11585118278274758623261),(863,1026919683100868776),(864,16175087814),(865,11806208973589243494429),(866,34156139261156903793066016),(867,2312358119223893354409706884513798),(868,101167351906343),(870,1878069771338743868),(871,125359158288584),(874,94905289007684416478355482),(878,9298244509318241714380),(879,202866405539872),(896,106115020226720),(897,1026944424126046402),(912,133055538421906),(913,1135040162575089844),(917,4612172457219889520669),(926,1135030266030686301),(928,118211594076295),(929,11812593799),(945,8265123242997524987979),(946,132505581248717),(948,819735405792378934),(950,125358755709135),(952,864771402066083904),(954,106114483200145),(955,104576695564619044209549341),(957,927821796849270862),(958,1089984367171985425),(959,963869287847886934),(961,15302582479),(963,1008886590141939808),(965,72842392754699580916334624),(966,64080595611984007657504902),(967,1089984367172116511),(969,111230178284951948858630252),(971,123708816728209),(973,1135006073687965820),(975,1589806406348177440),(978,129207046365323),(979,8744783628215627874498),(980,131953610063959),(981,563003284097728541),(982,309514329630138468605683433504),(983,34155991763780352463994912),(986,124258706972807),(988,70730204169238078947467402),(1037,1932094823784398874),(1038,13960339591),(1058,106393515834313753963528209),(1090,125359158337730),(1091,13893189713),(1092,13893189833),(1093,2629919),(1094,1445673074652561430),(1095,123709354016928),(1096,10551947470165694996502),(1097,113813212446865),(1098,11812593707),(1099,8264979067335235330075),(1100,3383599),(1101,1585320400517603359),(1102,1292601819042373664),(1103,4612203982417885093917),(1104,1080943081916342302),(1105,134702658117778),(1106,1026937277166174402),(1107,113813212455110),(1108,6899902035468321898550),(1109,129205167055014),(1110,11806425149669892284448),(1112,8855139778499468304443),(1113,13577312602189237706800),(1114,1585329197751148561),(1115,120410416398475),(1116,123158188392481),(1117,981898531575644246),(1118,153824247165813226898073070772647151149090),(1119,11806479192865622130736),(1120,309517654212968340240143351840),(1121,132502896615594),(1122,2629947),(1123,132505111175313),(1124,127558516924591),(1125,3121505),(1126,963850593868234838),(1127,3514721),(1128,2892097),(1129,1445708812874547232),(1130,117657408553007),(1131,1085473625350676640),(1132,29319845686869884500394006),(1133,3121473),(1134,3383643),(1135,2892123),(1136,113261911916591),(1137,2580767),(1138,3121499),(1139,1134987379708313724),(1140,118211460325578),(1141,3579082717203525926944),(1142,117660630564928),(1143,14362787870),(1144,869298093920985248),(1145,1139516820342284448),(1146,138552827887740),(1147,100617260753046),(1148,2892119),(1149,3416445),(1150,14315123807345938333762),(1151,123615100291544634567647238),(1152,14430003350),(1153,133055269830720),(1154,1085473625686343855),(1155,12282364079),(1156,132504104657071),(1157,3383631),(1158,1589814654229102662),(1159,3416411),(1160,138554102481008),(1161,14430109903),(1162,132505044066449),(1163,1080977167783157791),(1164,12282355882),(1165,564568667813843078033297686688),(1166,936862534228893835),(1167,1134992872366907451),(1168,8929061886975671803965),(1169,1597606),(1171,8117414157133615824923),(1172,117661570228358),(1173,1876152),(1174,842274297670213779),(1175,131951059927119),(1176,1080987069764386960),(1177,3481969),(1178,129204898619531),(1180,7896075754493575372886),(1181,1135037413930442924),(1182,19647258443769736931311642),(1183,2028448957264014187361744988487686),(1184,2028404384168011861222355525255174),(1186,1445688469694529562),(1187,1089973376754573481),(1188,114859759342597481028821024),(1189,309519165923766777377276010522),(1190,37781330205425513064038426),(1191,129207314800838),(1192,123154966773807),(1193,3481963),(1194,927825089276403736),(1195,869295894763380881),(1196,138552290541615),(1197,1080943079768596527),(1198,14020088508102268911676),(1199,708163969013839053447290413078),(1200,13577366650333239574576),(1201,14430101706),(1202,7084252354570109820987),(1203,122407096840658888262115334),(1204,8855301946026721869968),(1205,1103507266723184834),(1206,125359426732226),(1207,129204361674891),(1208,106115221528736),(1209,123709823721632),(1210,16980517057),(1211,113812742299787),(1212,3579028681705518579744),(1213,100067236249654),(1214,157786428899360),(1215,100617059377297),(1216,623989486767011060931932389521),(1217,27808651491856696322809878),(1218,1013430876196315281),(1219,1292566082363932698),(1220,8412728729037172129949),(1221,11806479192865420607517),(1222,11806208973589042167833),(1223,13356005721448725102666),(1224,16174940336),(1225,869298094524833945),(1226,1026944423790395545),(1227,819754099772031030),(1228,10551947485558790660121),(1229,3579028655864109285398),(1230,10551803340134145040406),(1231,5756068777307792465944),(1232,118211594543254),(1233,12765709902292852490266),(1234,927841582420582417),(1235,3579082731498653351962),(1236,34156139369260889183739936),(1237,132506319249577),(1238,132502896590993),(1239,309517654212968340240143417392),(1240,1589839395724034140),(1241,9298244509317973385424),(1242,16175169744),(1243,19647258430245742634549270),(1244,1085495066498629805),(1245,119861130453138),(1246,123709823778849),(1247,981870484633411611),(1248,29319808793396580555415574),(1249,279807093454708262015361998880),(1250,1562802403186180128),(1251,1053944579131490442),(1252,708167595791243854139286085654),(1253,950360688727310483),(1254,1089950282311655455),(1255,15168102569),(1256,132502896558225),(1257,8560307181378587918530),(1258,8634058125027915120778),(1259,13892198475),(1260,94904624852840169098043423),(1261,708167596529302768272017711126),(1262,7896035226496384827538),(1263,72542670448848202592682128),(1264,1085473625619144864),(1265,13577366650333239771216),(1266,34155991687204313848217632),(1267,12765709898993713274909),(1268,869298094457725081),(1269,544757697290793403921059741836),(1270,1013430876330262673),(1271,32342344752913181934403616),(1272,106115020071065),(1273,14020088509751939129436),(1274,7121294495598012334134),(1275,869295895300276381),(1276,1089970077414260850),(1277,1085495067505336465),(1278,7121294492848293650486),(1279,8043649714780571410522),(1280,31737992437986521172475938),(1281,209463475404832),(1282,4612208489316651335712),(1283,139103791669429),(1284,70124486732194071539032209),(1285,1589862480904314922),(1286,1950141653927059482),(1287,72846193360509895997669536),(1288,1135039612953690313),(1289,9298028310694316089513),(1290,131955220676655),(1291,124257096294505),(1292,2150183021712667094620374800023562),(1293,106115490046128),(1294,94905289007702009469853725),(1295,37782916796570231252451357),(1296,106115422724249),(1297,96218677297201),(1298,19647258443765338347929626),(1299,873796744135131270),(1300,1044959372726878402),(1301,125358017364121),(1302,29319661219429147404877849),(1303,106114684551321),(1304,101167352111254),(1305,106115489857689),(1306,11806479192865622130720),(1307,68915929865478614002499718),(1308,11806479192865622065184),(1309,10883876259756947619846),(1310,8043465016613079097377),(1311,133605696028768),(1312,124259244040358),(1314,309519165923789295375412863002),(1315,8855274904080005603375),(1316,7158165463545855164550),(1317,15369691343),(1318,127557778923686),(1319,1008885487811289135),(1320,12282355761),(1321,1072111691360620170398830813226),(1322,16175087782),(1324,102259883458577),(1325,1080977169931173935),(1326,9664323631),(1327,13825605679),(1328,123151745409071),(1329,8412544060560386654376),(1330,5111761502068839273136133067104287),(1331,1080966175620202523),(1332,123159665098848),(1333,1585335794820972573),(1334,119861130215514),(1335,13825851536),(1336,7600923311624432263215),(1337,113262583087151),(1338,8929021365024385925136),(1339,927847083938291759),(1340,104576695564622343550132250),(1341,564559297937638673671957897362),(1342,837768498281513018),(1343,8412526042313250930856),(1344,100617059385479),(1346,864790096045736000),(1347,9298244509318241452204),(1348,1017931177355690118),(1349,133606434980006),(1350,133606435258534),(1351,837765749569536138),(1352,12416573609),(1353,9298140877039728304144),(1354,72846340947976033335263408),(1355,833266548525547670),(1356,12322906976431257542726),(1357,8301958174457740894356),(1358,819734302320672815),(1359,56826413405907541311021203),(1360,2957607),(1361,106114684625056),(1362,1053911039865626654),(1363,1085466478122491934),(1364,8265100726655300206736),(1365,12987016787981905813536),(1366,1085466478122246174),(1367,1139516821147680944),(1368,72846193301957052319531055),(1369,16175169712),(1370,16241836062),(1371,1139540463667871925),(1372,16241057822),(1373,981843547941068830),(1374,12765628834750780792858),(1375,1135026959375114270),(1376,9298239962829606625341),(1377,8855419025868774957083),(1379,123708951314577),(1381,1135039612953428137),(1382,106115154460838),(1383,106114617548970),(1384,869295345208991904),(1385,1103483076057931942),(1386,1139516820946280621),(1387,8929061902373466046630),(1388,869298643206905886),(1389,1085473625149415454),(1390,106115288629278),(1391,15771516958),(1392,309514329630138468605683433501),(1393,73146875099735434166681735),(1394,869297544769044637),(1395,596757225045819665082477830289),(1396,123157517066336),(1397,8855364996965891448886),(1398,7121262966551994310710),(1399,9298140900131283918875),(1401,1139516820879220912),(1402,9298086833846011830353),(1403,16308191262),(1404,39881383611199166665471813224833941648),(1405,16175112368),(1406,29319845736439718850330655),(1408,4624867290104531573915252033724550),(1409,34156102444244244965670944),(1410,16242204843),(1411,869283245211238416),(1412,869291496851218592),(1413,127556033904821),(1414,8265069165717538734161),(1415,1044936280902115478),(1416,7121271967153038532638),(1417,106115490054177),(1418,1053967119656853683),(1419,1089995916138823819),(1420,9335065926125110100149),(1421,101167352135855),(1422,113262181335098),(1423,72543887969990812848455824),(1424,37783101309056309732311057),(1425,123159664549984),(1426,133055941099616),(1427,9298244509318241714317),(1428,1058442681200779430),(1429,68915893012529460567990440),(1430,1085473625619226797),(1431,8412728729038178762909),(1432,124806650757288),(1433,8412557571359201657000),(1435,8412526040113757872262),(1436,6899902007426614665270),(1437,309519165923789313519502458912),(1438,1012654900665982928595003260938),(1439,7121253957703136583710),(1441,13023964328121953026096),(1442,11584825526706189361181),(1443,896299898865074310),(1444,102816619552907),(1445,123705192759430),(1446,113262180384815),(1447,6936818046012461760659),(1448,1080943078694838302),(1449,837748699420811295),(1451,8412557571909225906326),(1452,1085495068646301872),(1453,14362239006),(1455,16308322334),(1456,7651278878),(1458,124806986391724),(1459,1053941280395296874),(1460,927840490828922958),(1461,828762948898177171),(1462,8633913996085943459883),(1463,16376537272),(1464,1085491767225467048),(1465,8633778846316015902747),(1466,1008905284121591904),(1467,85768014356507),(1468,6862891406993494630427),(1469,963872585039691799),(1470,1008885483583037465),(1471,810742502202146832),(1472,1139516820946329760),(1473,102264245534767),(1474,128652524994607),(1475,91282533105681783916453926),(1476,8560307176980071596183),(1477,133055269945422),(1478,133050571571247),(1479,1085495067438088337),(1480,10551803352778528759833),(1481,123159127523375),(1482,11806425149670160719904),(1483,11806208974138932191257),(1484,197919140020263),(1485,8412733227689467019458),(1486,16242098231),(1487,8855301948225745174700),(1489,869298093786661009),(1490,117659422294102),(1491,124259243704471),(1492,1135039612953567401),(1493,123315045737123898500644930),(1494,6863017558368784269427),(1496,91284746309640615218200616),(1497,1585329197751541792),(1498,50180385215554181418736295569766285346),(1499,309519165923789295375412879389),(1500,8596691698436079353873),(1501,129205167120559),(1502,8892357587952868016288),(1503,8043708243427744768027),(1504,11745443889),(1506,8412728714190879137937),(1507,1085492869623062722),(1508,8117526762517664342156),(1509,1900739),(1510,309519165923789313518227292177),(1511,1585335794821455904),(1512,465522895143705827937692644397180317155334),(1513,599228871227114101085806264351),(1514,13289005225),(1515,6863008500583537827867),(1516,37782510941182860168790047),(1517,1094492919233421465),(1519,963849490866233375),(1522,131955758121072),(1523,940910601039015841510602686524),(1524,8412526040113757782044),(1525,8892389114798654636185),(1526,1080962878159519856),(1527,9298244509318241558704),(1528,9298212975316300472413),(1529,133606837518517),(1530,133606233538741),(1531,117660630016064),(1532,7084252339176946802719),(1533,436899193714614294),(1534,139104395854029),(1535,1026919682966642856),(1536,128649974636591),(1537,119852807872559),(1538,1089984371736076335),(1540,1053921484755820575),(1543,8892353066758370107560),(1544,927847637990088751),(1545,702640713216827423),(1546,8855491099955487432747),(1547,1080963428250927248),(1548,10551974491763392094230),(1549,15772336158),(1550,594267439663627308493114171419),(1551,869297544030847121),(1552,10552217707035870093341),(1553,864774697848676383),(1554,83569393803297),(1556,1089988767231893535),(1557,684626311351885848),(1558,981883686357368922),(1559,702645111263338527),(1560,85772108308513),(1562,54408008319310178454085665),(1567,106114214764689),(1571,83572548182049),(1573,9298240005716868702286),(1574,8929075414271926919334),(1576,37782510941167465194053654),(1579,828761299496566952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d745a883a70db5 0x30c29e8258864b 0x282c56b4259804a 0x2d4436d8af9116a) (w 0x1d7406184bd03fe 0x13042b38674870b 0x1c7c5bb8491134e 0x16843a983850702)) (q (w 0x1d6c0de85c30a7a 0x943af87470b3e 0x30c12c859d128e 0x12f41c942598582) (w 0x15dc1768792870b 0x24cc47d85b712ba 0x126c26086810cfa 0xc94292851d0e3e))) (q (q (w 0x30c1c2875d0a4a 0x1d6c2d484d30ec2 0x9601282590b5a 0x940898ae51861) (w 0x168c16082590186 0x2f643bf402584b2 0x160c616879b14fa 0x2dbc2d38ba91372)) (q (w 0x21e2d2808709fa 0x1bf4131849b0125 0x9e411f814307f6 0xc441fd40939436) (w 0x24c5db86fd12ae 0x1c5c38c80590dae 0x24e01287070e3a 0xe9c3718bb70db1)))) (q (q (q (w 0x302431180c38a4a 0x9e410781490c06 0x2fb212cc9931436 0x1b52192c9f1062a) (w 0xc94533873902da 0x5b644087eb10f2 0xc964f8831516cd 0x1a1c15085f91841)) (q (w 0x126c30e84c104aa 0x1fa443e83250e6e 0x440af8acc864b 0x5ec35f8007070b) (w 0xe4e4f88315001a 0x15c405a85a71375 0x98c2c180690542 0x291436c44cf97b6))) (q (q (w 0x30c10e8c1d0dc6 0x28bc0a480c38c46 0xe4c267832103e6 0x24c12c816d064a) (w 0x21e04385a51256 0x24e01084531251 0x1414566856b0b35 0xc44618451d8312)) (q (w 0x133c190453d87f6 0xcec0f9853d0726 0x1474495811304f2 0x21e012851d010e) (w 0x12f436b89810a79 0x44c19b833b03e6 0x92c0678c2a8a3b 0xd5c1438a1b04f2))))) (q (q (q (q (w 0x92e27e8b6f0e46 0x13040fa8a0d0d0d 0x164074851d15fa 0x1c1c38e8711091e) (w 0x187436c41f5804a 0x95402c86fb0dc6 0x17e44e4809f0542 0x4fc39e84c10d0e)) (q (w 0x147625e81ff13be 0x13a44af860507c1 0x166c2fc809f08d6 0xa1c03486870542) (w 0x1cf419084c104fe 0x9e419d839303e6 0x24ac25e851d0292 0x16ac012824b03ea))) (q (q (w 0x1732125c087128e 0x7cc5f4827f0172 0x46c13c833b0726 0x24ac0fa824b0226) (w 0x2e62d58087128e 0x13f41c58b8906ad 0x1c2c38a81f58d82 0x33c13c424b89a6)) (q (w 0x2dbc3918357050e 0x12f4125838b89fa 0x92e05c8087004a 0x255c0a189f707f5) (w 0x1645db86d70dfa 0x1c1c38e87190e2e 0x24ac1c989928a3b 0x1a2445b85b08727)))) (q (q (q (w 0xa8427480b514ca 0xa1c13f81910b36 0xcec11f832100d2 0xc940b680c30292) (w 0x92c28e839304b2 0x21c4a380250172 0x46c23285cc8187 0x92c28e83930186)) (q (w 0x9404389470172 0x305c1438a1a810f 0x30e11f83208173 0x1acc0b6c3f312c1) (w 0x914529875d0db6 0xbb456c820f15b6 0x6f44f889930676 0x1d8401286ff027e))) (q (q (w 0x21c3a385a50eb6 0x4c60988b6e827f 0x4c43ae8b511799 0x30a098c49b0db6) (w 0x52413c8a2f099e 0xbec2d2875b0262 0x4fc3b087470e3e 0x30e04380250dfe)) (q (w 0x4c63af846516b5 0x21c01286ff0186 0x30e3ba8c2a810f 0xfea043c2c1010d) (w 0x30e15b82bd0186 0xe0436b80590dfd 0x21c18c89e9004a 0xc644f486ff0186)))))) (q (q (q (q (q (w 0x21a061c087004a 0x1db44aa413f8b3a 0x1c3c37f871508b6 0x4fc012871b0b1a) (w 0xc4c1228be88497 0xcdc19d89710e6a 0x966089811b1826 0x2f4c2c6849110b5)) (q (w 0x2f7c0a483fc864b 0x168423285cd064a 0x267444887308703 0x92c09f83808727) (w 0x21c12c80870186 0x30e12582bf0186 0x11943a8859d1571 0x21e06180870496))) (q (q (w 0x134c0fa89cf0139 0x16a438587150b5a 0x163425e8025010e 0x9404385a90e36) (w 0xafc2d4838a813b 0x120c04f866e8187 0x16bc4e783251082 0x28842d684d30b9a)) (q (w 0x16a40618465010e 0x9e204ec087013a 0x30e0898c2f0612 0xc141838a1317d1) (w 0x28844958279145e 0x44c08d80c3057e 0x13ba04ec087013a 0x21a061c189035e)))) (q (q (q (w 0x4c204ec09d0b46 0x21c01286ff0b52 0x114c23a4025813a 0x257442c40878882) (w 0x4c62928a1e813b 0x4fe12081fb0671 0x1c403b83910061 0x6ce0d9839683eb)) (q (w 0xaa056c28d0159 0xaec58741fb8742 0x9660458a9e8497 0x280215fc975082d) (w 0x30745a8432589b2 0x59e0b382968703 0x1c8a14bc1770a0d 0x2bec1c7438b8582))) (q (q (w 0xe4617a89ae871f 0x1a1214bc243052d 0xd6c55443978266 0xe860f581d486b7) (w 0x2e021fec24515a1 0x14944314417856e 0x133e054899c8907 0x1ccc283c2fb0d4d)) (q (w 0x1ab40a481430e26 0x218c0de88690eaa 0x16742d487e30b4a 0x94421858d10ce) (w 0x14f655c87508a3b 0x147429e814f1851 0x1b4c32185468ad7 0x2d442928a530d66))))) (q (q (q (q (w 0x2b6a2b8c1bd0eba 0x2dbc2338a950b06 0x16943ad857109fa 0x1d8438f874705f6) (w 0x16a4160892b0e9a 0x16de2d48b528ae3 0x16436c85070dad 0x16dc3118c09037a)) (q (w 0x51c2b885a517be 0x1474238856b029e 0x1b6228ec56b0b3a 0x267c37f456b823a) (w 0x1d7408a87388ae3 0x16fe1888b748b6f 0x15aa2e1c1151339 0x2c922b5c571022a))) (q (q (w 0x341c24603804a 0x284c0bd8c57000e 0x7cc160892b060a 0x5c40d7838a870b) (w 0x1c0088b008c0b 0x2612190c32115ae 0x4c4b68409079a 0x166c0d9892b13ba)) (q (w 0x644160846708e2 0xc8413f828700d2 0x24ac0ff860313be 0x181413c838503e6) (w 0x6ce28e82c10676 0xc86160828716dd 0x6cc19084fd0715 0x145a0d9c51d04f2)))) (q (q (q (w 0xc2c18b8ad7034a 0xb0449582790676 0x6ce28e81b3082e 0x2a22185c0df1295) (w 0x1c006801102be 0x9940b1401182f6 0x102628f8918879b 0x1c643ae84cf0e71)) (q (w 0x180e48380268a3b 0x63430ec56f053d 0x212c28e87ea8c47 0x19be18a88f08a3b) (w 0x297a2dbc5b70e31 0x4543994675829e 0xcec0a786fa8d0b 0x1bda344c20f043a))) (q (q (w 0x53c497468f80b6 0x2160b880848f27 0x251a3d8c14f14b9 0x102426942bd857a) (w 0x252c2d3873c8813 0x1f8c3aa886301b2 0xbec5a247b38e66 0x1d4c24a830a8fbf)) (q (w 0x1d743a3875b0e3e 0x21a43d988648617 0x22be11989068f67 0x22d61a3834907c1) (w 0x15c438f81290db5 0x8e419a41298ad6 0x15c602d86e28ad7 0x8cc19d48f18fba))))))) (q (q (q (q (q (q (w 0x2aac46f8abc924b 0x24be06f84911253 0x24de5bb89bf0ea5 0x29ea4a1c3171745) (w 0xa7c483826504be 0x7bc0fa4955831a 0x30943a441f58412 0x29dc10149579846)) (q (w 0x1f5c09c870692bf 0x260646785ea92e3 0x69a4c2c04307b9 0x64a4c9c48f1406) (w 0x2a624cfc2a70122 0x184c19549af87d2 0x1b7e36f854a8c27 0xe8a4dccbf90e91))) (q (q (w 0xe8e23f847d0866 0x26e409981270e3d 0x1fd4093874e88ff 0x1dc409386349373) (w 0x24604889ca9377 0x272e3ac81270ffd 0x25b24eec2550a55 0x10bc1ba49e9874a)) (q (w 0xa8a1bac0050876 0x29042b984f30b32 0xd1c1a483d8885f 0x1384271854e87b3) (w 0x13ce2ed82e08877 0x8022b9c34913d1 0x86c2a3420188da 0x271c01f848693d3)))) (q (q (q (w 0x1e963d284d293ef 0x812500c5f7128d 0x27c3a04205841e 0x2b605682f88e83) (w 0x5e40b982d71255 0x280e27e8a2885f3 0x13f427781a51595 0xecc1f04a0b96e2)) (q (w 0x21bc41283648767 0x284e48c8026941b 0x9a04ec09d10ad 0x10ec4d94a1f938e) (w 0x48c08c86d89367 0x11f6074847c9443 0x1d52521c23114dd 0x2916623871316fa))) (q (q (w 0x20ca529c23b14dd 0x49c40049b99372 0x49c3fc4a5790c6 0x295c3ad4a5d8ea6) (w 0x2996188817e94af 0x1d22533c8db1469 0x29de3948709022a 0x53237ec11f0df9)) (q (w 0x29ee1cd80df05f6 0x1c7251eca3d0ff1 0xbd404e4a8388ca 0x237c25f409d8ff2) (w 0x2a7e118802691bf 0x29ea554c11f0fe5 0x29c4464ab9837a 0x91c551488d972e))))) (q (q (q (q (w 0x297652e8850958b 0x231616f88c51469 0x128a564c70116e9 0x2a64287864506ce) (w 0x1b4448586991266 0x257429283e90d96 0x239455e44a38736 0x13cc369450f92ba)) (q (w 0x1b46552875c89e7 0x9a10bc147042d 0x46437e46d39806 0x120e24188648dfb) (w 0xf2472c2331545 0xfa442c403d8a4a 0xb3c4924aa59062 0x2b461cd898e924b))) (q (q (w 0x1fec39981190ea9 0x83c301447f88fe 0x1d3c1f4875c95b3 0x2b960e9802695b7) (w 0x9a458c8b11005 0x4ac38f4af194c2 0x1bf653b86fd0dfe 0x2e521cec0db0739)) (q (w 0x1c51b4a7791b6 0x19cc4a98ad0946f 0x1ae60c286b895f3 0x63e1bc818f09e9) (w 0x25721bcc48310d1 0xd8c25b4a7794ee 0x74c0b2436386c2 0x1c7c09786da896f)))) (q (q (q (w 0x2bfe5e0832c825f 0x2c063e481270e89 0xa8255dcabb0eb5 0x2884097408d811a) (w 0xaa412a893c825f 0x28860c68a31054e 0x9a587c0590f6d 0x19c3db4b258412)) (q (w 0x14241688722966b 0x20f2284c97502e2 0x2b43a24b35966a 0x98c62b40ad8162) (w 0x23604685748163 0x2d0640580670e99 0x2d5616882cb14fd 0x2de25aec39b0f9d))) (q (q (w 0xc925b1c1111122 0x2d9e2a5854903ca 0x216c1d2c3a511d1 0x21cc34b8bfb07f2) (w 0x2ad40538b9d1052 0x216a5bcc71b051a 0x2e063f68b7d8b5e 0xfa446c80d901b6)) (q (w 0x1c6c0538b79107a 0x5244338ab50e76 0x44c146814f0286 0x2e74439878296f3) (w 0x2e725c4c78f0f07 0x16844414ba188ca 0x2e8e248849b10b6 0x24f25d7c3010b75)))))) (q (q (q (q (q (w 0x2e7249ec2950522 0xf1c34b4bb788be 0x13f411e8ab30aaa 0x9c5ce882910e6) (w 0x2e261468ab51712 0x2f0631f88cf1135 0x1f44a04bc387d2 0x324030806504ee)) (q (w 0x266c26286870bce 0x89c5e18b97014e 0x1e5441388710442 0x2e8438d811f055e) (w 0x20f45db886707d2 0x2f041964b978f06 0x1c6c08f82af172e 0x2edc43383e91742))) (q (q (w 0x2e2443f8783107a 0x20f432d828d156a 0xabe1468ab50f06 0x1a5a32dc7830ef9) (w 0x196c37c89fb0816 0x2e74414887309fa 0x1d0c0fa8b548817 0x19c0138a750676)) (q (w 0x7d637c880510e6 0x50c5bc8ba30e75 0x29d4105818503ea 0x117c4338067004e) (w 0x1e0c41e8b9d0df2 0x2014205887f1742 0x16c1468ab5055e 0xa3455a8783107a)))) (q (q (q (w 0x7041ee8a02830b 0x25b4063840709a6 0x13f4414887308be 0x25b42038bfc83eb) (w 0x7d6414887303ea 0xabe41488730e05 0x21cc15782010995 0x83c10e86028403)) (q (w 0x1fb40db8506843b 0x20a443989551232 0x2c3c42681850fa6 0x1be43af871b1106) (w 0xabe0c287d30582 0x271c56b8b191239 0x167c02c8027031a 0x53c37c82af0b46))) (q (q (w 0x6143e984710582 0xabe3af845f0402 0x216c3f689210a75 0x6143e985a10b46) (w 0xb9c4ce87ec880f 0xcac31b89190bde 0x83c20388830602 0x634483809f053e)) (q (w 0x1cec0c287d31462 0x26642678b80880f 0x1c6c0a58b8c8817 0x1edc31b85ef0816) (w 0x21341008113080e 0xabc402875f08be 0x168c44144078e76 0x1cec18089210a0f))))) (q (q (q (q (w 0xb1c205871a8a77 0x1f4c31b84070bde 0x21341008113030a 0x101e39d875f08be) (w 0x102e1958b9515b1 0xabc402853b080e 0x21fc0c287d30e76 0xabe100811303ea)) (q (w 0x82c0f58b05163d 0x164013818d1232 0xabc0a381450df2 0x7d40c287d30402) (w 0x1d7c3c781f58ebe 0x75c28f84f48403 0x3040018a810042 0x241c14f847104be))) (q (q (w 0x63415d8b6b1462 0x6143e98201004e 0x841bd41d788be 0xb1435c846d1462) (w 0x241c0f58918855f 0xabc203c9f906f7 0x6143e9845f03ae 0x75e100802703ea)) (q (w 0x16b40fac4d309e9 0xabe0c883770403 0x14ee03389131079 0x1f4c012821b1009) (w 0x196e0eb8867030a 0x19723a1c48f0a0d 0x1df61ee881d075e 0xa040898bb90b35)))) (q (q (q (w 0x29d41978ad704f2 0x241c4aa829f041e 0x9c4148873031a 0xb040eb8867004a) (w 0xcbe0c287d3100a 0x9c197890910fd 0x20140eb8867004a 0x1f4a197c1850fa6)) (q (w 0x28aa3c1c185120e 0x3045b782531126 0x251c0d489630502 0xa7c0f581cf0086) (w 0x20a4439818d1232 0x1e0c0c287d30646 0x73e0058003065e 0x1fb442d83e31381))) (q (q (w 0x1484599894f07b6 0x1ae427a81eb09a6 0xa7c51383771502 0x20a443981cf031a) (w 0x49c3c181850fa6 0x75c433832f0ebe 0x2c1427a41cf813e 0xa7c51380211502)) (q (w 0x6143e98829031a 0x2a2449a84d28503 0xc0c287d3031a 0x74c2698ba68647) (w 0xa04191818d1232 0x28c40c287d3039e 0x3aa0e7c1850fa6 0xaec20340eb84ca)))))))) (q (q (q (q (q (q (q (w 0x6143e981cf058a 0xa060d68084839f 0xc8e15d8ad316dd 0x302203c1cf1669) (w 0x1d7a290c0030016 0x75c43386b9824e 0x2e3c3c74783865e 0x20163af81cf0f6e)) (q (w 0x33c1e783cb0215 0x20f21e7c47506ca 0x13b428c806707b6 0x26d41e783891422) (w 0xa243d5873b0822 0x2dbc44182870b12 0x9244fc82bb140e 0x13f4402820f0486))) (q (q (w 0x6143e9882910e6 0x1edc19781d710ce 0x11321c4c75f039e 0x5ac1bf82930106) (w 0x15240d081e516ce 0x11321e7c2730dbe 0xd54149836b083a 0x216a1b5c0630ca2)) (q (w 0xf7c3be836717a2 0x5ac159871b016a 0xfbc1b5869502ce 0x18c02f83cf07e2) (w 0xcb4195811104e6 0x19042fc86671266 0x21c4343867b0d02 0x6143e98795104e)))) (q (q (q (w 0x19c41e865b065e 0x1edc04f87830ebe 0xf6e0eb8867039e 0x20e2188083127d) (w 0x107641e836707bd 0x1ec071877d10b5 0x14660ca82028863 0x59c181816b05b6)) (q (w 0xa4c31886931756 0x10c400085cb0ba6 0xcb4195827301f2 0x19ac320861b1266) (w 0x20c20e844d0cda 0x21c4088806300be 0x196c1978795104e 0x1edc04f8067107a))) (q (q (w 0xfbc1f884c1039e 0x1e0c3af83db098a 0xc0a000c1d710ce 0x1df40de885b17f6) (w 0x80c05a85b509b6 0x6840ca871b0a8e 0x1a8c0b3816b0566 0x21c41b586330d2a)) (q (w 0x6143e98795104e 0x130404f8067107a 0xf6c26283ef07e2 0x19a40eb88670ebe) (w 0x17d430b89330be6 0x18dc195832d04e6 0x1edc32d80010bde 0x61978783039e))))) (q (q (q (q (w 0x24cc19683cf0655 0x19ec34086410cce 0xf8c262899b0d0e 0xe2443f865b0002) (w 0x1e544138871109a 0x1edc19781d710ce 0x1d7c3c1809f039e 0x20a443986968003)) (q (w 0x19c41e800107f2 0x14ec3af81cf0f6e 0x43af81cf0f6e 0x73c3db875f139a) (w 0x2bc2c5884c8003 0x21c443985cf0b8e 0x20e0008795104e 0x77407cc6c90405))) (q (q (w 0x73c3db81850fa6 0x2fac43d42db8002 0x1edc4148873037a 0x168c0e04303839e) (w 0x1fb42d682a509d2 0x80c1ee83df0606 0x1f4c15981950e36 0x40e787b7030a)) (q (w 0x190419682a90c36 0x10c42e34195865e 0x65404185cf1336 0x17c41e840505b6) (w 0x16437c806300ce 0xcb419582a904e6 0xcbc3ca882710e2 0x186c32081cf0f6e)))) (q (q (q (w 0x75c43384c50d0e 0x83c27e8b8e8607 0x73c3db82190df2 0xc0c3c7836b865e) (w 0x2e02181c1cf0f6e 0x5ac08880e112ce 0x17c0ca80830b9e 0xaa413982db00c6)) (q (w 0x17e41b588eb065a 0x130434386410c36 0x219c3ca882710e2 0x73c3db832f03ae) (w 0x20e203830307c6 0x14c429b84d31735 0x2d5c3f68a391106 0x2dbc4c8844103ee))) (q (q (w 0x1f4c4148873136a 0xcb41548001030a 0x101c18183e3065e 0x273c4fc41958ebe) (w 0x14c429c8a0709a6 0x27e21c4c9b509fa 0x15dc5b782bb058a 0x16bc3f682f50b72)) (q (w 0x7dc441848f10b6 0x26d44c883890a46 0x1f4c0ca863911f6 0xcbc0eb8867030a) (w 0x1d7c041830307c6 0x20e3af840706d6 0x62428082c31411 0x26d40fb8990832b)))))) (q (q (q (q (q (w 0x1a1c1cf8b6e83ef 0xf8c1be84c50882 0x6f451c84da8587 0x71429285068607) (w 0x73c3db865b05b2 0x1a9418187ed0d92 0x173c2ea83510c16 0x6840f28bb516ce)) (q (w 0xcac2a482a904e6 0x190430d8933065a 0x1b7c26286870d02 0x6143e9879510e2) (w 0x419781d710ce 0x1edc041887f0cb6 0x149444141c5839e 0x21fc1d885a310f6))) (q (q (w 0x68419243518106 0x19741a8854706d7 0xa94150819104ca 0x1e54154827305b6) (w 0x73c3db865b0002 0xfa441e83f107c6 0x21fc0eb8867038a 0xb6e0c287d30106)) (q (w 0x2d3c3be874310b5 0x6143e981d710ce 0x2ac21b893e86a3 0x1c6c06580cd0146) (w 0x162c4268351058e 0x6641018037036e 0x209c43888730346 0x40c287d30f2a)))) (q (q (q (w 0xfbc1f883e30cb6 0x17940e283e9107a 0x18fc46784c10c76 0x1edc041887f115a) (w 0x75c433832f039e 0xc9417e85068157 0x7141f887950156 0xcbc041887f05da)) (q (w 0x141a0d1c1d710ce 0x181c34842fd8b6a 0x2ac0d184fb03ba 0x233c26082fd0a8e) (w 0x61416d88ad0c7e 0x73c3db865b065e 0x75c43381c507e2 0x2ae176808310fe))) (q (q (w 0x5f410181b706a1 0xcb426082a9054a 0x1acc3588641119e 0x196c000832f0156) (w 0x20f41f181cf0f6e 0x75c43381c507d2 0x1f4c176808310fe 0x76419240ab830a)) (q (w 0x9cc2a38b570342 0x130419682fd0552 0x226446786370d52 0x1e5443980ab0c32) (w 0x419781850fa6 0xfc40e787b70cb6 0x21fc0eb8867038a 0x27643af40ab8106))))) (q (q (q (q (w 0x9543f6859f10f6 0xaa42d082a110b6 0x22643148637065a 0xcbc0c287d30c2a) (w 0x20c43f865b0002 0x3e20d0c1cf0f6e 0x1f4c2cf887b037a 0x1edc32d8001030a)) (q (w 0x25207cc7ed039e 0x213405184370c92 0x65c2c580cb019a 0x21ec0de8bb50406) (w 0x1c6c31d859f0bca 0x3e415482c7115a 0x209c43888730342 0x40c287d30f2a))) (q (q (w 0xfc40e787b70cb6 0x7141f4883d07de 0x20c43f81d710ce 0x220c17782f105e6) (w 0xcbc05587ed05ea 0x25628c8bb48003 0x3e2051c59f10f5 0x190430d832d0552)) (q (w 0x220c00084c10d0e 0xcbc05587ed05ea 0x219c0e787b70cb6 0x6041887f03ae) (w 0x220c1b485ab10b5 0xcbc0eb88670146 0x21ec041887f0cb6 0x28e0e787b7037a)))) (q (q (q (w 0xd404080190d8d 0x28c17082dd0c26 0x196c0c28795104e 0xcbc5ca86370c4e) (w 0x73c3db808310fe 0x20400c8a3a8157 0xb743098bb1006a 0x2ac0b480a305c2)) (q (w 0x196c0c28795104e 0x2e5431b86271132 0x1edc041887f065e 0x123c5be4081839e) (w 0x2043f685a31106 0x75c433800111d6 0x20c43f865b065e 0x442000c1cf0f6e))) (q (q (w 0x1f605080c900fa 0x219c19786b90001 0x1b4085400183ae 0x20e1ca80308103) (w 0x11ea051c3011729 0x27541f040ab891e 0x3e657c8776819b 0x3aa0b4c0bd0ee1)) (q (w 0x63427a4185861e 0x6863388480832f 0x2f2a0d1c9850089 0x166446441c589fa) (w 0x274a0e7c7d11462 0x76627e81d79796 0xb6e1c98b630fc1 0x274a17ec11f1119))))))) (q (q (q (q (q (q (w 0x72c2b24325870e 0xd462258110865f 0x1d421b4c18d004d 0x1cbc167870f022a) (w 0x210c238870e859f 0x1d44397811b022a 0xc140bf41fb83f6 0xe1e08981fb02ff)) (q (w 0xce419d8309059d 0x307c1c3877f048a 0x67e0cf811303f6 0x48c3fb89391749) (w 0x7ee0cf86ed0ea2 0x7ec39781170ea1 0x1d420fdc19f0dda 0x1bb40fd870f023a))) (q (q (w 0x18dc456419f833e 0xb3e187830c83f7 0x1d6a186c5010aa9 0x1d543ae8753125e) (w 0xc3e38f874f0e8e 0xe1e42485910f9d 0x2b3a141c2831615 0xb2c5fa4389838e)) (q (w 0x123c4d88bce8727 0x1f142d48b9c872b 0x11bc25440e581ca 0x74457f41838306) (w 0x5b6115816c83a3 0x19321cfc4790411 0x25021d8c3e707ca 0x67400b81e104ee)))) (q (q (q (w 0x32c196807d0192 0x1f608c86c2802f 0x19e200bc0170651 0x1d82064c0bb017a) (w 0x1b3c4f6419d8616 0x1faa0f0cac708de 0x1fea13bc85901d2 0x86c101430b9846)) (q (w 0x9e41c2833a879f 0x238c3ef43858582 0x96e12d8b9107b7 0x232040c06f0101) (w 0x8c435f43e58b4e 0x2d2c012878687cf 0x58c14e8922880f 0x47c185441d84ca))) (q (q (w 0xc2e4ab87130eaa 0x69a218c58d0001 0x258221bc32b11b6 0x8410044798436) (w 0x806133829d083a 0x75220ec79712d9 0x3020f7c07503de 0x24c2254c6971456)) (q (w 0x802264c3df0992 0xa7427a44db9692 0x13ee13384d30126 0x1406269809309e9) (w 0x20ea27dc5ad09f5 0x2afc3aa450794e2 0x14c64e588608a33 0x14e632c8b0d10c9))))) (q (q (q (q (w 0x14ee261821b1685 0x29021c2c5a30709 0x10c446a45658f4a 0x1141d484a88b6b) (w 0xb9c17485b50092 0x99428285650d7e 0x8040078003053a 0x99c391892b09f6)) (q (w 0x136c013825f0536 0x16d401340498b46 0x99e1218a5e8403 0x97c35f82c516ad) (w 0x24ac531429b8092 0x943aa42e98582 0x13ee1768b1289b7 0x21a44198ab90e65))) (q (q (w 0x1cf43f1885110c6 0x1d643a6831a8bcb 0xf643c6431b828a 0x5dc0ea45f38ef6) (w 0x17cc00980eb083a 0xd92075c46d0f2e 0x103c20188371016 0x149410d839083ab)) (q (w 0xe4643587ff0fce 0x3aa1ecc3d91015 0xddc43b8391008e 0x20dc5cf83df00ee) (w 0x28341ec841d02ee 0x5143cb81d508da 0xaa424480270956 0x1dc0bb824e81d7)))) (q (q (q (w 0x3ac1ec80ff083a 0xc6c013806703aa 0x12ac0a28797058a 0x25b426f89d280ef) (w 0x16642018bcb08be 0x1e5c03b84cb12e6 0xd444f34077828a 0x3ae46e85ef01b6)) (q (w 0x16f407585a50da1 0x10c431b863911f6 0x10342a740ff892a 0x13f43aa852308ce) (w 0xc0407f878b0b7a 0x23ec3a487590e9a 0x125431b863901d6 0x2dbc3578a8681ff))) (q (q (w 0x1694205875d09fa 0x10c422388ef0e9a 0x1d9a0eac32b041e 0x1ad42ff87910816) (w 0x13742bb857d16de 0x25242de81e70872 0x1b2c07e80fb175e 0x75406d80eb0bd2)) (q (w 0x12542d9858d0b22 0xc04195819b0552 0xa406541d59316 0xaa416387090152) (w 0x2004292880316de 0x1adc35a85ff0b4a 0x10e413d85770afa 0x16f42dd81e70776)))))) (q (q (q (q (q (w 0x1dbc24a80fd01f6 0xa606d87fd0fe2 0xbec065c5a90fad 0x178c2f486cb0052) (w 0x7543de874901d6 0x1634218859101fe 0x3ae23486e48053 0x1fcc3ff841106fa)) (q (w 0x16a457e87d681fb 0x3f423387fb091e 0x148c2928803136a 0x444225848081fb) (w 0x169440040ff8c96 0x3f63a4843101fa 0x3fa0eac5a50861 0x144c350869f0bf2))) (q (q (w 0x16420e86e481ff 0x24720f3c7f30ffe 0x3fc1cd87f50e06 0x1ffc48c89c7036e) (w 0x1ef40c688010fe6 0x1fec0f387a10b22 0x32c16c80e917b2 0x1ca43a480fd03aa)) (q (w 0xb5a065c0290862 0xa5c2c08b6f08d6 0x269a07ec16f02ea 0x2f1c0fb40ff821e) (w 0xe0c1b5410f82ee 0x79e2d4843082df 0x6242738bf51661 0x93e5b2861d16ca)))) (q (q (q (w 0x15bc2c8829f0f75 0xdc288427b8862 0x17e42f38699002e 0x1304343867b0c82) (w 0x1f943ec876b091e 0x15bc47b40378e0e 0x10743718059004e 0xdc3f187e70fb6)) (q (w 0xb1c5bd82a90a4a 0x1fa42c887bb04f6 0x1d1c266843109a2 0x32c0f380290e4e) (w 0x179c00b42d7888e 0x1a1c07386410bf2 0x1f8c24784c311b2 0x1f6c0fb810f07c6))) (q (q (w 0x1c1c3f287d90ed6 0x22b45478026802f 0x288c01340e78c82 0xe64443847912c2) (w 0x14444c787dd036e 0x39c35086b315a2 0x1fac29282d70a42 0xaa41638b7b002e)) (q (w 0x13343a380cb04f6 0x1eec12784d10fd2 0x111c21881e70b22 0xdc03b87e281cf) (w 0x1643f586e30a4a 0xaa41638b7b002e 0x1fa426687470196 0xa4393824f09a2))))) (q (q (q (q (w 0x9c22384310b66 0x16443dd80e7031a 0xf8c29d401783ce 0xccc3f1848f07be) (w 0x1f9c3ed80590dc6 0x13443f48747004e 0xde0138b4d0862 0x2dbc2c084111561)) (q (w 0x5c01b87eb03ee 0x39c0c684eb004e 0x1eec0658431049e 0x1f6c01487270b22) (w 0x280a00bc1e70fce 0xaec5f940378fb6 0x1b8c10c82c280ef 0x7dc08784050fc6))) (q (q (w 0x9c01b807714fa 0x1f6c27e89ab1192 0x16943f440378fce 0x1132127c4c701cf) (w 0xfbc1f8841b01fe 0x199c031805f049e 0x1dac24784c10cf6 0x86c27683670fca)) (q (w 0xdc3f588c9004e 0x111c21885910f76 0x1f8c1998b5281ff 0x1f9c3a387db01fe) (w 0x16443dd88c9004e 0x16441bd87ba81ff 0x98c2c183e4849f 0x93c53e82bb04f7)))) (q (q (q (w 0x16443dd89cf0862 0x98c2c1808c849f 0x3fc5a642c38576 0x16443dd88c9004e) (w 0xccc5e787e281ff 0x1ac446780590dc6 0x86c3f387db0a8e 0x149407342d78fd6)) (q (w 0xb5c127802681cf 0xdc3f5874701ce 0x1eec07f84f7088e 0x2a3a01bc4310b22) (w 0x2c740c68a890006 0x3fc2828a7d006e 0x1eec39380170586 0x10c42c8844703ce))) (q (q (w 0x5e065802908ee 0x132201bc1c51049 0x28c2065c0cf168e 0x8b448340e78582) (w 0x24c20484f481ff 0x2b3416082330162 0x39c07f818d120e 0x132401080ca81ff)) (q (w 0x2b34626808b04f2 0x79e11c82c1031a 0x79c058818d1599 0x3fc4838233045a) (w 0x32a073c2c101ce 0x229c1f040cb803e 0x1bbc50e86d881ff 0x18a437186fb0dea))))))))) (q (q (q (q (q (q (q (q (w 0x6744e485f100b2 0x2ec05a8475028e 0x16042b484230196 0x16742d28113013e) (w 0x139c04640cb8b4e 0xb042d380cb0b36 0x1322046c29d004e 0x32e160859b09d2)) (q (w 0x9c220876d0b69 0x8fc13c808d0196 0x24ac0d28b3703e6 0x10b20cec01f0582) (w 0x53c23380cb011a 0x62459b8335062e 0x67419d892b003e 0x28fc218408d8582))) (q (q (w 0x1a5c31488430daa 0x1d42e183f90be2 0x1c4c434873301b2 0x2343aa86ad0fc6) (w 0x7e418b88b5004a 0x33c0418335062a 0xcec04f892b166e 0x7c0c482c1033a)) (q (w 0x32c4ef4075804e 0x20e0b882c10172 0x2294218845b1085 0x166c27384e907ca) (w 0x23645a82c11256 0x10c41ff89131085 0x53c04685830b12 0x2e645a82c11256)))) (q (q (q (w 0x13a41ef87030119 0x24ac13c82870506 0x2e445a80250582 0x9c03a8083004a) (w 0x7cc59b4075853a 0x101a041c3fd0676 0x16743d9408d8116 0x3205cc14f0286)) (q (w 0xff413c833b03e6 0x24ac56b85a50172 0x1db429040b98582 0x9e4254814906be) (w 0x23400780b900d2 0x2b3404582c11256 0x31340f980b0811b 0xb041fe82790676))) (q (q (w 0x14ac51f40b9959a 0x32e3f182ed189a 0x32c50d806f1039 0x1ccc4ce85f10c52) (w 0x53c0a18b070fc6 0x1ac04680b90226 0x95404f80250582 0xf6c4ce408d959a)) (q (w 0x2401088a48197 0xb044958b4b08ce 0x2b3401289510116 0x1d60138075011a) (w 0x18ac30b86890405 0xd2c3f7888105ba 0x12542d386ee811b 0x1bdc37a86d91296))))) (q (q (q (q (w 0x2d44523838100b2 0xb7c5b9875a833b 0x2e1c30a86290a56 0x51c0ce8b8303cf) (w 0x7cc62b419d829e 0x67419d81a503f3 0x9540be82ed011a 0x676317871e811b)) (q (w 0x1c743b084cf109d 0x17640ce81e705f6 0x51c5c18b870c32 0x9e41078113029e) (w 0x121a0cec4711436 0x108c2d8849d0ae6 0x134c0098091011e 0x67413f808d0352))) (q (q (w 0xa940be80271256 0x117c16082a104aa 0x16742da408d80ea 0x23e046845f004e) (w 0xff44a1841718ad 0x2340478091829e 0x23603a82c10542 0x2342d2845f0401)) (q (w 0x100c447891a811f 0x140c274808f029e 0x2342cf85a506ae 0xb0403a82a51256) (w 0x18b444f881a811b 0x214443380df0d7a 0x16ac2d288690e7a 0x21a2047c7330b3e)))) (q (q (q (w 0xbec06f88510b42 0x185431482dd05c6 0x23c43181bd0406 0x7e2047c0250e66) (w 0x9e419d83fd04fe 0x8fc62b419d8582 0x162c42141a9834a 0xc5c43480cb0152)) (q (w 0x1ccc150825518ae 0xcd40c487e30eaa 0x44c152892b0352 0x6740a487130286) (w 0x23416080750542 0x23a0d4c027004a 0x6a413f8a1b041e 0xa940be819d0286))) (q (q (w 0xb0403a82a104aa 0x9c012808d0fc6 0x9404687550d5a 0x9c52f8075804e) (w 0x117c5c5408d81ce 0xa1c14184e707ca 0xff40ce81f316d2 0x53c13c833b0172)) (q (w 0x9403a8833011a 0x1d616080e7004e 0x24ac20b808304f1 0x27c06540838582) (w 0xb0456682a504aa 0x23e07f8364811b 0x39e15b8069066d 0xa9404588a316dd)))))) (q (q (q (q (q (w 0x22e03a82c1159a 0x26d41ee851b0381 0xdc5b7858906fa 0xb04495854309fa) (w 0x7c2cb8b36806f 0x165c62b401f8542 0xb044958a1b003e 0x7c1208516803f)) (q (w 0x22c01b82c11256 0x1694565401f80ea 0x1d400f82470a12 0x2da200fc07512ea) (w 0x9e419d83210482 0x1d433a82c111ae 0x20ca01bc01f004e 0x9c00f8037004a))) (q (q (w 0xde2b081a6803f 0x7e03a8909003d 0x6ac1c540758b46 0xb941828b75053e) (w 0x22e2d482c1060e 0x52403789130181 0x57a060c25104b2 0x2d3c17584e912ee)) (q (w 0x3040ba81eb0716 0xb0414f82a10322 0x30650d8605070a 0x1c8427484571645) (w 0x1241328357054a 0x16bc433808b0182 0x9440b88330b52 0x7c03a82c1004e)))) (q (q (q (w 0x197c14d8b1a80eb 0xb0449580750117 0x24ac0454075803e 0x802045c01f0582) (w 0x117c0458385029e 0xa9203ac01f00ea 0xb0456680498092 0x7c2d480748117)) (q (w 0x3062d4801e80eb 0x177c5a580cf010d 0x134c12c8b6f0d82 0x2cdc18285ad120a) (w 0x61c15080c1057e 0x25d40458b2d0536 0x7c160892b070a 0x2ec22b401f80ea))) (q (q (w 0x155203ac3730856 0x12414f4087847a 0x1d2408b86e48093 0x652060c12f0e52) (w 0x71408740cf8492 0x4be24a8a7a821f 0x7820afc1c504ad 0xe1405c414b8296)) (q (w 0x61e21d85408173 0x14720cacbcb1451 0x2f2c192419d8b6e 0x5ee0bd8a36834f) (w 0x3f20d4c1591431 0x10bc4d040fd838a 0x77e0ef83028357 0x2e20f0c4dd0745))))) (q (q (q (q (w 0x71450140838106 0x6ae1b981aa83cf 0xe3a0fcc48f0945 0x3f449d420189fa) (w 0x2c9207ecab31322 0x1e9c1ee4203841e 0x19c26d424f9112 0x2a43884257804e)) (q (w 0x9961168b0884b3 0xb04282857f0579 0x2b5a143c2e904ff 0x22c16081750b3a) (w 0xf4c131850082eb 0xb041528acd003e 0x9c22f81b28537 0x39c273827b031a))) (q (q (w 0xcec0f982e90506 0x273a073c2790582 0x2b340d7859b0ada 0xb0419d81a50c0a) (w 0x1e4c00f40e781ce 0x125457b41b381ce 0x306c3ad85c90a7a 0x1c7c3b082fb043a)) (q (w 0x6cc1f680e7028e 0x7c02d845f003e 0x271a0d9c01f14b2 0x7ce54084f50a3e) (w 0x23410ec18d14dd 0x1b6437186fb160e 0x12f400f83d30366 0x39c0a3814f0226)))) (q (q (q (w 0x23410e8048811b 0xf4c073814f0582 0x39e2d1808d803e 0x6ce00f87b1004d) (w 0x6440d9808313bd 0x234073827f0582 0x5d404882508107 0x9fc1608083159a)) (q (w 0xa6a041c08d01ce 0x2b540c682e90b3e 0x39c13f80830123 0xa1a041c08d0582) (w 0x286c5798aaf062e 0x20e160808d0106 0x242046c01f04ae 0x7a048c27f0582))) (q (q (w 0x9c073c02514c2 0x2462d180830122 0x248c513802103e5 0x63458d8a310116) (w 0x1cca010c08d0582 0x27c0a18b070196 0x2b3415280b904aa 0x44c3f1806b0582)) (q (w 0x7a035c08b0172 0x94434806b149e 0x960418091004e 0x2c40498b1709e9) (w 0x9448388af045a 0x7c1e98acd054a 0x95a010c0210582 0x7c0418021031a))))))) (q (q (q (q (q (q (w 0x962cb82008043 0x39c01389090041 0x20e0a7866480d7 0x20c00f83d314a5) (w 0x7e010806b0582 0x7c50d81c50049 0x7e160802112ea 0x1c4a010c9710fc5)) (q (w 0x3ea012cc310d0a 0x29c3e3406b818a 0xec08540838e22 0x41201dc0f701e6) (w 0x1eb43a4408b8206 0x2363a987470ec2 0x1d3c41880e90fb9 0x2c657888328123))) (q (q (w 0x1c3405cc2f505f9 0x1f0c04887dd0fea 0x14a43ae40c580ce 0x1d245af82f503f2) (w 0x1d543b085190e8e 0x32e185874f0ea6 0x1d243ae822b0db5 0x123c41f408d811a)) (q (w 0x3ce05c87fa81cf 0x1fba07bc2cd0b35 0x3ee48f87270602 0x20c201dc03b0209) (w 0x8dc1f340e781ce 0x151c1f48c4a8207 0xbd446041058a96 0x6344b78a26829f)))) (q (q (q (w 0x193a0baca311636 0x3920d9c43f110a 0x9a015c02b003e 0xfa43fa41f38436) (w 0xfa43f542019006 0x94611b830c843b 0x16f44a481e30b9d 0x78e19583290336)) (q (w 0xb7401c81db0351 0x13cc2de403985be 0x12c44b9896a83b7 0x9e63cb845c84af) (w 0x61e2a785c1030d 0x1bf213dc4fd0365 0x2ddc393427f88e2 0x167443940db81b6))) (q (q (w 0x26fc06d87e0850f 0xa6e2c6802a81b7 0xa7639682f30fe9 0x1b8215bc1bd1071) (w 0x1f1a15ec7bd0246 0x46439c42bf97ae 0x86c2a442c18eba 0xb36163852c8587)) (q (w 0x163c16bc5a90001 0x2acc1e3899085cb 0xbcc4a2807c85d3 0xc0e5d48c0e80fb) (w 0x8619688bf0041 0xd4210842506d9 0xf5c55e847b0036 0x6e1cd890b11ba))))) (q (q (q (q (w 0x200c37b81230eb9 0xaf615e8744806b 0x7ba182c0e90901 0x16a415741ef8742) (w 0xc362d484b8855f 0xc1d9837701fd 0x6441bb8a8b06ee 0xabe157802b0862)) (q (w 0xddc2d3894f09a5 0x6ac1ba431b8f6a 0x1ed40c8800302ca 0x22420c8c31b055e) (w 0x2b8a0d5ca351116 0x86c36f4005800a 0x1d6408c8734855f 0x52c06041198ffe))) (q (q (w 0x7c08c86fd08fe 0xea402581a28183 0x5c44b4404b893e 0x5c61fa84ca8233) (w 0x174431280a50569 0x1fc137816b0bf6 0x9d40f485b8814b 0x1f2c17a85c70b9e)) (q (w 0x89410787bf0ece 0x162c01541a3843e 0x2be0d180af03d3 0x15c31387c30d96) (w 0x6fc05282df00b6 0x1f343e582f505b2 0x89404f87bf0ece 0x15c05741a3843e)))) (q (q (q (w 0x1b2c02d87c300aa 0xb640d182e10c4e 0x2be04f87cd05ea 0x178412e858d0165) (w 0x17442e582b30c3e 0x15c03f826f014a 0x6fc0dd862705be 0x2bc195894d0c6e)) (q (w 0x1efc3b387cb05ea 0x8c411b8996814b 0x9c42dc85230aa2 0x163412e84fd04da) (w 0x1882057c7cd03d2 0x25742dc855f086a 0x187c05787d10a4a 0x15402b807f0ba2))) (q (q (w 0x23ec02d82df0f86 0xb6431b86390c4e 0x1d9c17a8059004e 0x1f4202ac09f0f7e) (w 0x28e4194822b014a 0x225202ac2f500aa 0x18dc1708a39041e 0x4442f885ef0c52)) (q (w 0xbd402c802700aa 0xa3c49e811080ab 0x202ac2f500aa 0xe644b140578b4e) (w 0x2962d2800080ff 0x292c34b40af8b1e 0x1a5a059c1c50eca 0x7140d1cafb05d2)))))) (q (q (q (q (q (w 0x145c5988a54837f 0x169c06280ca83d3 0x163c000828d12b2 0xc0a062c02705b2) (w 0x117c26880c50726 0x13f42ce80b308ca 0x3942c78001037e 0x13ba062c28d0b22)) (q (w 0x6fc27e80c50046 0x8e146859101ca 0x316276844f0ae9 0x2a4a075c32d01d5) (w 0x13142608af5108a 0x169c075863f119e 0x1fec074805481d7 0x214443488630de2))) (q (q (w 0x13442d380cb01d6 0x2dbc154827d018a 0xbe40f4859d0b06 0x8dc118823b148a) (w 0x11940598023047a 0x13f40df820f08be 0x4146859101ca 0x2011c2d90b1e)) (q (w 0x32e2c780c58b3a 0x2312075c2f5051d 0x3ac44882950522 0x163c02b421f85ea) (w 0x1a2c3468770844b 0x239c33c84d7067a 0x976525876c846f 0x23a138c59d10d1)))) (q (q (q (w 0x2caa047c3731496 0x71c5aa42758662 0x2b2c13a8209120a 0x29fa0e3c5b315f6) (w 0xcec38089e10362 0x16cc1cf81c715f6 0xb1c15041b18476 0x82613e88f6838f)) (q (w 0x3361f080430199 0x5820f8c4fd03e1 0x72c10581ad0576 0x7c0c687ff1232) (w 0x7c48141619636 0x9840b481928397 0xa0448c81d317fe 0x2eec0c6801f0ffe))) (q (q (w 0x72c48385a502c2 0x58600f87a10b4a 0x240a0b4c093032d 0x58426981691482) (w 0x64c00f87a1031a 0x5840c689c70016 0x5a6173801f0f42 0x1ffc15d8bff0415)) (q (w 0x5a458d85f7031a 0x7c3d0816109a6 0x5a600f87a11232 0x2c6c48382630205) (w 0x2a1403b82528207 0x6b431141cb803e 0x7ac0b481cb0186 0x1e840c6820b1232))))) (q (q (q (q (w 0xaec58d41cb803e 0x8bc11a8a8504c6 0x72c0b4801f0f42 0x5a600f87a1120e) (w 0x5420e5c597063d 0x95458d41d38476 0x98611e8b8e83d7 0x9d6245848d11f9)) (q (w 0x1c4a13ec90d097d 0x30fc1fd428f984a 0x7d62d581f4852b 0x39215ac5a30fcd) (w 0x2bb454e42e18b22 0x11fa181c01f0f86 0x2b74588431b84fe 0xc9611c8a2e8643))) (q (q (w 0x392198c28b0e89 0x47c36b43358b1a 0x48c37f43518db6 0xb7a1a8c351026a) (w 0x2ca21abc0e905ea 0x4dc59042318462 0x20cc3868839107e 0x2a342bf8a5b0dd6)) (q (w 0x91c122845f08ca 0x83c0d781a5035a 0x2f3c2d38830826f 0x1c34090874e86db) (w 0x1ac4467836c86eb 0x16942ce8105107e 0x117c41d883306ea 0xe4c2328b6f09ee)))) (q (q (q (w 0x4dc5b482cb0b06 0x7c3e1859101ca 0x146209bcc11041e 0x233c25f84bd0b4e) (w 0x19c1f481050d62 0x1d741c985a509ee 0x167409b8067041e 0x1d521b6c39309fa)) (q (w 0x7c1b688ef08be 0x2cfa1b6c13700ce 0x117c37843759822 0x4dc033805d06ea) (w 0xdb4181859101ca 0x13ec2dc4303803e 0x1aac46788fb098a 0x1bec4b085250d62))) (q (q (w 0x196452d86f50aee 0x91c2d2859b0afe 0x83c5bf81af035a 0xdb409b805d1822) (w 0x19c1b68b3f0606 0x209bcc11026e 0x4de00f8137180a 0x20d7c2630001)) (q (w 0x15d400042478b06 0xc0e268800084c7 0x21b6c55909a5 0x15bc00043758ada) (w 0xdf62b4800086f7 0x21c0c5590b61 0x9a400043858b02 0x64e2ac819284d3)))))))) (q (q (q (q (q (q (w 0x17321c5c5590889 0x1564042438f8ab2 0xe462ac899e810b 0xa021cfc5591401) (w 0xe4c00042818ab2 0x1de03b80008727 0x1c8a07ec0fd0001 0x156439043a18ab2)) (q (w 0xea62ac85648747 0x203ac0750001 0x1564002427184e2 0x60818000800b) (w 0x1faa081c55903e9 0x6f41e741f59162 0xece3f0885910ae 0x242c00d837f1531))) (q (q (w 0x130c292867b1352 0x1f1c3e887cf0faa 0x1efc3b387c90f86 0xbec1dc401b8b1e) (w 0x321bfc0df092a 0xa6a1dcc235045e 0xecc01343bb92c6 0x5f400f818d0ff2)) (q (w 0x15240b785468767 0x112422b802a82df 0xf1e04f841906ce 0x2144398841d0ddd) (w 0x215451e812b026a 0x4ae38887f91026 0x8bc22f853913c9 0x22ec27b820b041e)))) (q (q (q (w 0x4ac277858d0056 0xe7c15d8c2d058e 0x1f1c00f87f90552 0x13d42d188590196) (w 0x16842cf80c506da 0x163445d88310da6 0x167c062836d09ea 0x7ec01341358b42)) (q (w 0x4d41d9818d1132 0x168c15482c70256 0x7c3fc88590b3e 0x4d62d080cb0f8e) (w 0x20c422f85eb10a1 0x12cc2e285950cfe 0xbcc0b787310a46 0x2e544c682ed05e2))) (q (q (w 0x1194388812b115a 0x86c2c6802b06e2 0x9c46786370d52 0xecc0c686191132) (w 0x1e0442a80c506da 0x1f842cf88591026 0x1f1c00f87f90b46 0xa6a095c5a10196)) (q (w 0x4ac27a82a508a6 0x168c06587c7026a 0x167c062836d0b42 0x3142d1829a8257) (w 0x7ee1f888bc826b 0x25e2147c139051d 0x163c5ae437187d2 0x1f443e183e912f2))))) (q (q (q (q (w 0x4ac062839f8196 0xece0628ae90b3e 0xc5c18c8c3516e9 0xecc08983370626) (w 0xa3c2c787bc862f 0x3121d9c0c515d2 0xc5c1d9839f15d2 0x16641b38093054a)) (q (w 0x13bc27a8a410a0a 0xdb409a846508be 0x4d6095859f018a 0x1f3c3e889af0f85) (w 0xc6418e8450862f 0xe7e29185b8863b 0x279c1d9c5af0f8d 0x281433d855d11ba))) (q (q (w 0x1f54180849b14d6 0x119401287250b46 0xf6622f87c90e8a 0xc06180849b0f15) (w 0x5fc165856b02a5 0x54c1c4899682a7 0x1ef42d1838b13ea 0x54e22f846507b2)) (q (w 0x9742ad8ad10f85 0xecc2d687cf13e6 0x1d9409b87bc84bb 0x9c3e8830105d2) (w 0x1f343e0869702a6 0x1f2409685a30faa 0x1c94232870508be 0x19f434c88fb04ba)))) (q (q (q (w 0x1f5424d8a6b0cf6 0x1c143e4812d0b46 0x1c94232845b08be 0x54e2d087c6826f) (w 0x54a12ec45f0f91 0x30620a9c7250922 0xca43a280d900d6 0x1a1c32085f90bda)) (q (w 0x119438281530982 0x1eec39282f30266 0x1ae3ea825d026e 0x8844ae80dd0351) (w 0x23ec16e82df0436 0x15ec2af87d10bb6 0x66c18086870cfa 0xe5c3d58a6b140a))) (q (q (w 0xbcc3e581330936 0x1ac09b87bb0e4a 0xbec242406b84ba 0x4dc3dd85a10faa) (w 0x1c9422f87c9025a 0x8ec50540dd8f9e 0x1f0a099c97505d2 0x3743e3892f0eda)) (q (w 0x1f3c1b681330fa2 0x1f2409681370f76 0x1f0434b872508be 0x1ac3de845b0f9a) (w 0x1f7c3a2406b8b3e 0x1a1c50285db0abe 0x1f5417d8a6b0936 0x1eec392812d00d6)))))) (q (q (q (q (w 0x1ae22f87c9026e 0x1ae03584650e09 0xcd206ec1830dc1 0x117c19a406b80d6) (w 0x4ce2328334825b 0xdb4026818f0ed1 0x25c14485ad0216 0xf2447489a4809b)) (q (w 0x22a209bc10b0786 0x2dbc3e8811902da 0x9c0268137050a 0x1ef43ea86e100b2) (w 0x1d043b4404d82fe 0x41c06b80ef0222 0x25c1d1804d00a2 0x24cc34385f900d6))) (q (q (w 0x1f5434b8bcf0d02 0x4b43e485af0f8e 0xa2a026c7cd0f82 0xf0c1e4805111d2) (w 0x1a5c035804d13d6 0x168c22d87cd0f82 0x1c142c680e50242 0x1f42026c12d0f92)) (q (w 0x16f43de878b1672 0x23ec24782ed0612 0x6a04bcbcf0cfa 0x1f443e183e90b5a) (w 0x22141df827b11d2 0x1a5c2318097009a 0x3942d187d5091e 0x4cc38281210b1a)))) (q (q (q (w 0x1f043e685af0f8e 0x1d1409687c900d6 0x1c1451987bc8037 0x1d12026c121024e) (w 0x4543a240978242 0x1f2425881078e4a 0x1f2208cc705012e 0x1f3408d811701ba)) (q (w 0x46406ec7450f82 0x1f240928744826f 0x4dc39284b102a7 0x1144576864682db) (w 0x1ef418c83370592 0x5b4370802f1602 0x4dc39284b30962 0x44c3e087cd0232))) (q (q (w 0x2bb40698646805f 0xcdc164831d08a2 0x44c58087bd0632 0x1f043e68183005e) (w 0x34c06e872481a7 0x34c083870481a7 0x95c2a6833881bb 0x1f243de87970632)) (q (w 0x3743a28121023e 0x1f043e680d30e0a 0x2a6a017c02f0226 0x1f2419b899501aa) (w 0x47409283190e0a 0x1f043e68745057a 0x34e01786e10226 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8892357565410396463218),(2,6863013050369096867955),(3,1026919682631073927),(6,1026919682631073931),(8,68917110610238761711534248),(10,657604719695413264),(11,7084112724291507142688),(13,842273196614770742),(14,109962371203209),(15,1581239),(16,6490925728341436600939762757861424),(17,16173719607),(18,1008892088638775327),(19,1425454),(20,7084112724291506929693),(21,14362820694),(23,1139510771014090785),(26,1080969473349779489),(27,940872213031940002235445379123),(28,52174349017582079009859655311515041832),(29,544759510679549847462585991314),(30,896306371543924372040243961903),(32,981896331680506002),(36,102816686727334),(37,936862535705043083),(38,56826228857359671805354015),(42,3691708065215589379378009461702673),(43,1794162),(52,103916131229862),(53,100066028052534),(58,968387731620257906),(59,132503433551986),(62,19647221536763092773609498),(63,14430101579),(64,66498631664601462463430801),(65,8043600154838469697559),(66,6863017558368448749683),(67,1085495067505189009),(69,5111711971772808855189187672096916),(70,41875550185329618827976338893521027102),(71,968390482010374338),(72,981897980947316763),(73,13826056343),(74,50180385222982426264936842372453842978),(75,819708462119526425),(78,7707909931336695836263705259753531),(81,96718677764131256539545629),(82,1925234),(85,12765709902292852555850),(86,117659959230487),(87,1925175),(88,123159128162400),(89,16174997711),(92,37781330205429360616488985),(96,113811735674913),(97,124257096310953),(98,2072690),(99,8892389116999087431874),(100,8855405529915917942896),(101,2072631),(102,1053962173465280683),(103,1085468126852882577),(105,1139510771819397153),(109,981886983817388059),(112,117570471193471488694116358),(114,14362787926),(115,9298140911124588765262),(117,86745039536134485736423450),(121,4543735157975533664551676160458777),(122,8412728724089973891266),(123,134155989328025),(124,309519165923793816569373777949),(125,1135009371148263485),(126,623994626214404457648830423154),(127,13893214406),(129,120409812156531),(130,7464550728467797728579036809797680),(134,128108339847318),(135,16175079597),(148,85772108693537),(149,16980508762),(150,15100985459),(151,37782879876059936313393181),(152,309519165923789306921090285597),(153,12215066739),(154,16980508838),(159,1085495066498539680),(165,1026944423991386257),(166,27808651491857247890653210),(167,37782916774043986778521632),(169,1008906375713267729),(173,282280554095039643588122443794),(174,23757471843),(175,132506923598049),(176,129204897710126),(177,873796743799586950),(178,1022435325195247754),(179,1657522582549143597),(180,12281446446),(181,14905419600110310195234),(183,911158025053197449290488053794),(184,68917073743772762751893657),(186,8670843514138551246982),(189,1026919682832433320),(192,1324087979945549830),(194,6899906537418346700947),(195,1085496168627806416),(199,124259243778183),(200,13893034119),(201,6863013045421294633075),(202,127558517178574),(203,124258102993071),(206,86447051503473951885164656),(207,14362001441),(208,1292583126337929242),(209,132505581142192),(211,1044959372726902990),(213,309512515282083774287235506198),(215,100617462112370),(216,8892384591956231446653),(217,8892375604000712097986),(218,72846193360510444545245341),(223,16174997680),(224,9298244509318241714379),(225,10994736874783114616842),(226,1974467),(227,100617260572822),(229,9298244486225611669684),(231,8855455065113705185334),(232,96722736381154319414001696),(233,72844311567401956903420048),(234,1925207),(235,1044959372726878408),(236,1085491769373212872),(237,37782916774041237999403034),(239,60486364449180741304786930597185806368),(240,57491484122092335728539755907505143818),(241,64475265903537215234865257122017591328),(243,132506319503566),(244,1085492866602860712),(245,101167352111155),(246,106390084321065885076029457),(247,70729835076710823032340616),(248,1135039612953428139),(249,95665095450673),(250,8855301948774091194429),(251,16174940333),(252,37783101309056312618377276),(253,18777373921608059924054163248659177506),(256,8855365002463449587776),(257,11408908334),(258,96218407903275),(260,833266548525621398),(265,1026944424931246237),(267,8412728721889943888029),(270,8855274878243026100282),(271,309512515282083773737479692314),(274,1794103),(280,1085496714558021798),(283,343044507442738779007729504566237886537760),(291,16443154546),(293,127555631227030),(295,8744783628215493673154),(296,132505111224489),(300,8043465012764586795031),(301,37783174879836731571675161),(304,1085495067438080145),(305,1099002567986659442),(306,106114617548960),(307,1085480771773636655),(308,100617327632498),(309,981902380739747986),(312,123153624744032),(314,117269494288334069109948482),(315,8855419042361449373723),(316,8412728725738234290321),(318,3579082725451138416710),(319,123707944304673),(320,6863013051470286495859),(321,15570804917),(323,16980418674),(325,927841588460568607),(327,1008889885924794401),(329,14942159963120948469778),(330,58337312398977850890395672),(331,1085484071449370769),(333,14362820723),(334,7600923335263932358715),(343,34155991763773754454695968),(346,16980418618),(347,8634004010904221769771),(350,864791193677381665),(351,8043618185727237677083),(352,1080949679992610849),(353,13577312604387119996975),(358,12282175623),(359,7896057746692873887830),(363,1532018),(365,86446239720617418101612566),(368,14362787895),(370,1531959),(372,16174915760),(380,125906967773336),(382,2398346975798534291481),(385,15772442738),(386,12765556771658043711519),(389,123158188458017),(390,1859771),(391,4868357728522676066395152535781406),(395,6774919089568276229852973167591478),(397,12886179873),(400,7121217923957510086686),(401,132503433552038),(402,869290946088607889),(407,129204361732241),(408,113261912653878),(409,8412728721340187779217),(410,14362787955),(414,80273610948675),(421,9298212957725321977899),(424,83572547919905),(425,289712427452904645289872523298),(426,14942313105852063088706),(427,94905288935630121780789279),(429,1008923428546789520),(433,1135033015212941530),(436,12282290222),(437,3874140545991747928098),(438,15705333875),(440,4169401053257889529888),(442,134705409581170),(444,9298240005718076661856),(445,15235178610),(446,16443531378),(447,940939013525403961419945697309),(448,1135035763589070963),(450,16443416690),(451,128657223237738),(453,138551418495091),(455,117658214096924),(456,7785363769252576936051),(457,127556302315634),(458,4612208495364301086752),(462,10551947467966604615705),(463,1711498158918238268),(464,1135034661795692659),(466,986406529854464205),(467,4169450602747650113553),(468,968387730479341683),(472,123314603015258981840576578),(473,102816551747638),(476,8412526042863006523531),(477,113813010989171),(483,102260152000535),(486,7158178974346951868550),(487,11142342363015744405542),(511,8412670175645416308881),(517,11806740428032691372064),(518,8892357587952331268290),(520,8892357580805304238225),(526,1026944423119003793),(529,15168299209),(531,12802603372845937917984),(539,309520072249192106574746091552),(552,869296444452053046),(556,68917073743777161671098528),(572,111225787599529898595065903),(574,12765561280206010277919),(575,123158188490785),(577,8855491120847081283680),(585,11677196305),(591,114363102093451),(592,8412710713539151020189),(596,8412634138598301646982),(598,123159127916640),(602,869298093920854161),(603,71032767692543465094471831),(605,11812519982),(612,1080977723311267984),(639,623994626214566603730171035842),(643,8855365002462174257199),(646,29319808824921777947009053),(647,309519165923766794971609792538),(651,1026919682631073959),(652,1135030266030170142),(656,117657945956491),(659,15771320350),(660,72842392754699580916326432),(661,11585037196439035723823),(663,12322934001327489499206),(664,125909115338785),(666,132506923172013),(671,1135020365459718175),(674,4169450606599229530144),(681,101167351906350),(696,837748700830187551),(706,11677589535),(707,128105319366710),(709,125358755668118),(713,213862662717494),(715,16174784685),(731,1080949682677350433),(735,67706967192906584519057504),(739,14351864145614343323654),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,1445717610041507888),(749,3547451),(750,123157516910679),(751,138554640253129),(754,5111746643766496111482519551737903),(757,1585329197751590944),(759,3383583),(764,3547423),(766,2974049),(768,215511930159158),(769,12282363950),(772,155186539079191546771280519075977541050402),(774,1585320400517603353),(776,224308023181366),(777,19647258394225192691089440),(779,3481903),(781,3547439),(784,4317051569788667977746),(787,3383611),(788,3416379),(794,80273610948638),(800,3547457),(801,14020354227077420752956),(802,111225787599529900205940815),(805,3514715),(806,15052993570294320398402),(809,15168037033),(810,3219811),(811,123616834470152191827386402),(823,869290946961080477),(828,1080944184179867760),(831,127558517186767),(833,3023201),(837,1053922586415644778),(838,20771479611373918284407259527203119136),(839,1080943082922958879),(843,125358755643586),(844,3383659),(845,3416427),(846,2974043),(851,26296350451642499535708185),(859,35365286459720864111280180),(861,309514329630138465305336471574),(863,1026919683100868776),(864,16175087814),(866,34156139261156903793066016),(870,1878069771338743868),(872,1080992561818869790),(878,9298244509318241714380),(894,105563586494497),(896,106115020226720),(897,1026944424126046402),(917,4612172457219889520669),(926,1135030266030686301),(945,8265123242997524987979),(946,132505581248717),(948,819735405792378934),(950,125358755709135),(952,864771402066083904),(954,106114483200145),(955,104576695564619044209549341),(959,963869287847886934),(963,1008886590141939808),(965,72842392754699580916334624),(973,1135006073687965820),(975,1589806406348177440),(980,131953610063959),(982,309514329630138468605683433504),(983,34155991763780352463994912),(986,124258706972807),(988,70730204169238078947467402),(1038,13960339591),(1090,125359158337730),(1096,10551947470165694996502),(1099,8264979067335235330075),(1100,3383599),(1101,1585320400517603359),(1102,1292601819042373664),(1104,1080943081916342302),(1109,129205167055014),(1110,11806425149669892284448),(1113,13577312602189237706800),(1114,1695939),(1115,120410416398475),(1116,123158188392481),(1121,132502896615594),(1123,132505111175313),(1124,127558516924591),(1125,3121505),(1126,963850593868234838),(1127,3514721),(1128,2892097),(1129,1445708812874547232),(1130,117657408553007),(1134,3383643),(1135,190771777732688),(1136,113261911916591),(1138,106114617516192),(1140,118211460325578),(1141,3579082717203525926944),(1142,117660630564928),(1143,14362787870),(1144,927843787483856927),(1145,1139516820342284448),(1146,138552827887740),(1147,100617260753046),(1148,2892119),(1149,3416445),(1151,123615100291544634567647238),(1152,14430003350),(1154,1085473625686343855),(1155,12282364079),(1157,3383631),(1159,3416411),(1160,138554102481008),(1161,14430109903),(1162,132505044066449),(1163,1080977167783157791),(1164,12282355882),(1169,1597606),(1170,869290946692645017),(1171,8117414157133615824923),(1172,279806791223253364956077490202),(1173,1876152),(1174,842274297670213779),(1177,3481969),(1178,129204898619531),(1179,119857236893723),(1188,114859759342597481028821024),(1190,37781330205425513064038426),(1192,123154966773807),(1193,3481963),(1196,138552290541615),(1197,1080943079768596527),(1198,14020088508102268911676),(1199,91281500304216125042147366),(1200,13577366650333239574576),(1201,14430101706),(1202,7084252354570109820987),(1203,122407096840658888262115334),(1206,125359426732226),(1207,129204361674891),(1210,16980517057),(1213,100067236249654),(1214,157786428899360),(1215,100617059377297),(1216,1932106369059119136),(1217,27808651491856696322809878),(1219,1292566082363932698),(1220,8412728729037172129949),(1222,11806208973589042167833),(1223,13356005721448725102666),(1224,16174940336),(1225,4612208489316584226848),(1226,1026944423790395545),(1229,3579028655864109285398),(1230,10551803340134145040406),(1232,118211594543254),(1233,12765709902292852490266),(1235,3579082731498653351962),(1236,34156139369260889183739936),(1238,132502896590993),(1241,1135039612953796816),(1242,16175169744),(1243,19647258430245742634549270),(1244,1008919579114192929),(1245,7084207325725359611937),(1246,123709823778849),(1248,29319808793396580555415574),(1249,279807093454708262015361998880),(1250,1562802403186180128),(1251,1053944579131490442),(1256,132502896558225),(1258,8634058125027915120778),(1259,13892198475),(1261,708167596529302768272017711126),(1262,11585361481450796834863),(1265,13577366650333239771216),(1267,12765709898993713274909),(1268,13577312604388730609711),(1269,544757697290793403921059741836),(1270,1013430876330262673),(1271,32342344752913181934403616),(1272,106115020071065),(1273,14020088509751939129436),(1275,4746628607068213612765908798103718),(1278,7121294492848293650486),(1279,8043649714780571410522),(1283,139103791669429),(1287,72846193360509895997669536),(1288,1135039612953690313),(1289,12282314798),(1290,131955220676655),(1291,124257096294505),(1295,1053944578527281198),(1296,453138950417373309717425946650),(1298,19647258443765338347929626),(1301,125358017364121),(1302,29319661219429147404877849),(1304,101167352111254),(1306,11806479192865622130720),(1308,11806479192865622065184),(1312,124259244040358),(1313,1085480771773636752),(1314,123155504037921),(1316,7158165463545855164550),(1317,15369691343),(1318,127557778923686),(1320,12282355761),(1322,16175087782),(1323,1053965470992777249),(1326,1008926176184057889),(1327,13825605679),(1330,106115020095645),(1331,14056981969858187427872),(1332,123159665098848),(1334,119861130215514),(1337,113262583087151),(1339,309519165923766780676683456544),(1340,104576695564622343550132250),(1343,8412526042313250930856),(1345,138552894521368),(1346,864790096045736000),(1347,9298244509318241452204),(1348,1017931177355690118),(1351,837765749569536138),(1352,12416573609),(1353,9298140877039728304144),(1354,72846340947976033335263408),(1355,833266548525547670),(1356,12322906976431257542726),(1359,132503030833198),(1360,2957607),(1361,106114684625056),(1362,8855419053355559501905),(1363,1085466478122491934),(1364,878307482668359705),(1365,12987016787981905813536),(1366,1085466478122246174),(1369,16175169712),(1371,1139540463667871925),(1373,1053962164874338334),(1374,12765628834750780792858),(1375,1135026959375114270),(1376,9298239962829606625341),(1377,8855419025868774957083),(1378,132504104542368),(1379,123708951314577),(1380,67706967134359789363265632),(1384,109412398870107956041179215),(1386,1139516820946280621),(1388,12281323566),(1389,1080977166776803358),(1390,106115288629278),(1391,15771516958),(1392,309514329630138468605683433501),(1394,129204093018158),(1395,596757225045819665082477830289),(1397,8855364996965891448886),(1398,7121262966551994310710),(1399,9298140900131283918875),(1402,9298086833846011830353),(1405,16175112368),(1406,29319845736439718850330655),(1408,1008906376451637281),(1409,34156102444244244965670944),(1416,7121271967153038532638),(1418,1053967119656853683),(1421,101167352135855),(1422,113262181335098),(1427,9298244509318241714317),(1431,8412728729038178762909),(1432,124806650757288),(1437,309519165923789313519502458912),(1438,1012654900665982928595003260938),(1440,13826023471),(1442,11584825526706189361181),(1446,113262180384815),(1450,8412584594056276205740),(1452,1085495068646301872),(1453,14362239006),(1456,7651278878),(1458,124806986391724),(1461,828762948898177171),(1462,8633913996085943459883),(1463,16376537272),(1464,1085491767225467048),(1466,1008905284121591904),(1471,810742502202146832),(1474,128652524994607),(1480,10551803352778528759833),(1481,123159127523375),(1482,11806425149670160719904),(1484,197919140020263),(1492,1135039612953567401),(1494,6863017558368784269427),(1497,1585329197751541792),(1502,8892357587952868016288),(1503,8043708243427744768027),(1504,1445708812069117983),(1506,8412728714190879137937),(1508,8117526762517664342156),(1511,1585335794821455904),(1514,13289005225),(1516,37782510941182860168790047),(1522,131955758121072),(1523,940910601039015841510602686524),(1527,9298244509318241558704),(1528,9298212975316300472413),(1531,117660630016064),(1533,436899193714614294),(1534,139104395854029),(1535,1026919682966642856),(1536,128649974636591),(1546,8855491099955487432747),(1560,85772108308513),(1567,106114214764689),(1576,37782510941167465194053654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c39281170e89 0x1d12017c02f0dc2 0x34e39287c90236 0x1d1408a84710e09) (w 0x2bb2069c0d30e4a 0x34c58087bd13e2 0x37658087bc81ab 0x352083c09915da)) (q (w 0x1cc03c8051132a 0x34c08987c10f9a 0x2c0419d87bc80e7 0xf244ca806d0226) (w 0x2bb203cc7c10f9a 0x221404080dd0622 0x41c06987c10f9a 0x1cc03c8071178a))) (q (q (w 0x34c08987c10f9a 0x1f043e6841c80e7 0x2c0406ac0d300f3 0x23843ce41078f7a) (w 0x1ef45e28b00822b 0x1f043e6804f08a2 0x1c208bc07301a6 0x41c08982c915da)) (q (w 0x2f12038c11700e6 0x1ce3e680d30f82 0xb406989fd01b9 0x1d12016c07300e2) (w 0xb408987c9009a 0x24944bd402d80e6 0x34c089833713fa 0x26543e4404d805a)))) (q (q (q (w 0x42c0298745024a 0x1f340268451062a 0x1b8406981130f82 0x13601682bd005a) (w 0x54c029c4af1329 0x34c3e087cd009a 0xcc2026c02d0dc2 0x3d44de4071805a)) (q (w 0x13404d87cd0f82 0x1f34029807101a6 0x1b840a980d30f82 0x4743a2402d805a) (w 0xb438280d50dc2 0x13404b87c8809b 0x1162016c02d0e0a 0x1f1a026cb2f028e))) (q (q (w 0x1c6074805380ae 0x154039c0c50fa9 0x1c0c10b87bd00e2 0x1d1401687c10f9a) (w 0x1f3c03c86e1025a 0x15609687bb014a 0xa2a038c703042d 0x15603c874500aa)) (q (w 0x15602a812d05ad 0x2400789bb102d 0xbe2c7802e80f3 0xba04bc591033d) (w 0xb2c5ba402f803e 0x12c4017830a8137 0x1d52017c02f0dfa 0xc4c5ba40d39862))))) (q (q (q (q (w 0x2e5410d85d681ab 0x3d605287ce81bb 0x1f042c6869701c9 0x12d414541078f9a) (w 0xd7c3e6876c822f 0x4542c680e5020e 0x46627b89e2822b 0x1f44499867f07e6)) (q (w 0x16c0d886810f86 0xdb42d787c7179e 0x1f2401685ad0f9e 0x50c37085a30faa) (w 0x49611e82e88237 0x13b41b383170765 0xdb4292854509ee 0x17ac33d890b0f9e))) (q (q (w 0x16b401687c30fa2 0x1db42d187d5024a 0x1f3423a811b02aa 0xd6409687c900d6) (w 0x1d1408a810706be 0x494370411b8266 0x1f0c1f483eb0fa2 0x6e08d801a8267)) (q (w 0x3b607680f10ed1 0x237424083c706e1 0x1f3a08dc5eb0cf6 0x1f5408d839b0b3e) (w 0x70a08dc02d091e 0x159c16f82e303ba 0x183c08d847d157a 0x2842ed88dd0ba2)))) (q (q (q (w 0x17ac4cd86870cf6 0x18409287d107d2 0x1db43e1828b00ca 0x1f3401687bf0ece) (w 0x119438280e906be 0x1d1400d87bb066a 0x4b43e4810703fe 0xe94099411b822a)) (q (w 0x28e43de412587c6 0xba43ea820f0476 0x454083802d0b42 0x25842d587ce8267) (w 0xe2c4fe8116826f 0x190a08bc11500d6 0x1a0449986450a4a 0xf420a9c67d11f6))) (q (q (w 0xe41d5855f073e 0x1440a987cb0f9e 0x89c11582a90dc2 0x1ef44c682f5146a) (w 0x7fc3ea8137022e 0x129423287050e8a 0x1a0449985db00d6 0xe943e1867d11f6)) (q (w 0x1a1c32081330fa2 0x45419a8125098a 0x4b43e4802d020e 0x6c3dd811b0f8e) (w 0x6e08d87c70b42 0x1b0427681190fa1 0x63c0768487089e 0x12942d587cf06da)))))) (q (q (q (q (q (w 0x1314340893300d6 0xb40838115024a 0x16843ea812d0f92 0x1f1c083801b077a) (w 0x75a00dc3350236 0x220201cc35d09c2 0xf8c57a8911010e 0xe626f803880d7)) (q (w 0xb1415d8b650021 0x259440340118072 0x104c5bf403981f6 0x5e410782190aae) (w 0x138c270817702e6 0x21aa043c21b10de 0x2943f382f50c12 0x163414382d70f36))) (q (q (w 0x24ac22f82a90efe 0x137c4648027010e 0x2a1440c878909c2 0x5e40bb8173051a) (w 0x21c23882f8810f 0x3b615a8876810f 0x1f3208ac8c9004d 0x138426f858f1192)) (q (w 0x83c3cf8bce822f 0x24ac1638ab3051e 0x2a14271858f0f9a 0x5cc3cd808710c2) (w 0x16bc42a817902ee 0x464154892a8233 0x233c262411985ae 0x1bcc09d8a390c7e)))) (q (q (q (w 0x2bec1f1820f047a 0x2a1427184e10a9e 0x5cc3cd808710c2 0x4643f3817902ee) (w 0x233c30687148237 0x163c083863f058e 0xd8449582a9064e 0x2a1417a808710c2)) (q (w 0x5e40bb81730f36 0x5344938734820f 0x123c570839b037a 0x29442a836310d6) (w 0x21c430810700ae 0x5cc3cd8a8505ea 0x1b441b817902ee 0x83c126840500de))) (q (q (w 0x13842a78afb07c6 0x4643f3831f09c6 0x9c0bc817702e6 0x4e4309406d8236) (w 0xb1c277871502fa 0x83c2c787cd1256 0x167c43581bd15f6 0x2a1427084df004e)) (q (w 0x21840bb817902e6 0x211a037c06d010e 0x8f420a858d1496 0xd74037854f15f6) (w 0x21c27184e106c2 0x20dc1b389ee80df 0xb1c52584ed005e 0x16343e6892b108e))))) (q (q (q (q (w 0xf8c27084df0b1e 0x129c0c3886b10aa 0xbcc2e2859f0e6a 0x1384272806f05da) (w 0x5e40b98a8509c6 0x1b4043886102ee 0x1b415a806d018a 0x1605e8004805f)) (q (w 0xbe2036c0870a61 0xd9c581406f88ca 0xb1c2768837051e 0x163c3e6892b1496) (w 0x5cc54284e109be 0x21c430817702f2 0x1634423802f10de 0x3142cf812b10d6))) (q (q (w 0x4e44c04107805e 0xc9c38a88370c7e 0x211c15482c70cfe 0x163c2c687cd1256) (w 0x137c013821b014a 0x21bc043886109c2 0x41c3cd82f5005e 0x5dc0bc8173150a)) (q (w 0x45c05241198fce 0x1bc42341198232 0x137c46487cd0b22 0x14c4346406f89c2) (w 0x464435806f004e 0x13543f381070f36 0x5e40b98a851032 0x21bc043886102ee)))) (q (q (q (w 0x11e4076406f805e 0x1b42f586811266 0x20dc1f485ad10d6 0xb5c2c688470cfe) (w 0x21c43084e109be 0x5cc542806f05b2 0xbc437817702f2 0x45c16b402f804e)) (q (w 0x1f32017c06f005e 0x1b6017801f0196 0x21bc1b383e904f9 0x13b441b848f0736) (w 0x1f9c42a886b0046 0x15c05288471496 0x137c2c7859105ae 0xbc00f87cd09c2))) (q (q (w 0x5dc0b9806d0f36 0x117c423406d82f2 0xbc00f87cd0b22 0x1e1a017c06d10c2) (w 0x3a40d0406d9376 0x3ec3eb406f9122 0x2a4c26140398072 0x23e422640878de2)) (q (w 0x7b2076c367098a 0xb207dc9610d06 0xfcc07d410785c2 0x45e017827881f7) (w 0x103208cc02f06c9 0xbc4b6411b805e 0x36017800c824b 0x13fa003c02f000d))))))) (q (q (q (q (q (q (w 0xbc34b412b805e 0x4de0178a0e8267 0x28aa09cc02f0941 0xbc063413b805e) (w 0x5360178702818f 0x1afa0a9c02f0b15 0xbc54a416d805e 0x5de0178a7e82e7)) (q (w 0x2f120bcc02f0425 0xbc573417f805e 0x61e01789888307 0x5ea0c7c02f0821) (w 0xbc5aa417b805e 0x52e017814a8337 0xffa0d0c02f17fd 0xbc19941a9805e))) (q (q (w 0x70e01785168363 0x93a0ebc02f0951 0xbc0d941dd805e 0x57e017815e8367) (w 0x7a20f6c02f0839 0xbc0b841e9805e 0x84e0178bbc82e3 0x6d2000c02f0001)) (q (w 0xbc1dc41b5805e 0x136017804c842f 0x402017c02f00e1 0x2a440bb40718132) (w 0x35204cc7010676 0x2b5419d83370466 0xcdc11985be81ab 0x26a080c66f0676)))) (q (q (q (w 0x1ccc33781011522 0x214416b87e306fe 0x237447d858f00ae 0x1acc35486ab0bb6) (w 0x21a400f87c910c6 0xdfc02b88508137 0x17c4314890f11f6 0xc1c3f1825b1722)) (q (w 0x8b433783390e66 0xb4c168871316ea 0x40600f87c90596 0x2dd427b858f0725) (w 0x83c119822d0a8e 0xde404d81010676 0x1d5400f87c910d2 0x2dd204dc86310ca))) (q (q (w 0x35447982cb05a2 0x9945ba409b8136 0x8ec380833b1522 0x7c4461409b8136) (w 0x3564ba823b0336 0x35448284fd17dd 0x1f2206ac23b12ea 0x29a2080c01f05ca)) (q (w 0x1fc3954177803e 0x132203fc8510e66 0x15c241807f0286 0x1f242c7827106e6) (w 0x35408087e3003e 0x1cca03fc1770136 0x1d8c39584ad0286 0x9c402b848310a2))))) (q (q (q (q (w 0x1f8c03f858f10c6 0x26c00f87c90202 0x19bc04c407f81aa 0xb9401187d88133) (w 0x35603388088137 0x4061a183410609 0x2ae1a183410155 0xdcc07fc0ff0265)) (q (w 0x66e080874a82ef 0x20444c7869d0155 0x31402b881f1056 0x208c1a28341014a) (w 0x203204dc58f0136 0x20542c8821988be 0x314415409b8136 0x1d2c08087d88457))) (q (q (w 0x145434f864b05ae 0x15c40883450682 0x66a119c0a5103e 0x8ca0cdc63711ba) (w 0x29440f87a3037a 0xc9a119c2d70fb2 0x82c154820f0336 0xbd4119818d0002)) (q (w 0x7c3f882d70fb2 0x2044415809b0f7e 0x123c46f419b80ae 0x3140cd40ab8156) (w 0x207c4c7822a8337 0x66c41183450682 0x4043398953014a 0x204416b87d90e96)))) (q (q (q (w 0x1634406410180ae 0x8ae2c681008337 0x8ce41585a30fb1 0x66a11dc2f31689) (w 0x1bc04f819b82a6 0x49c08083430682 0x1efc00f87f10e96 0x2032126c8150136)) (q (w 0xeb4080858d12c6 0x3543ec824d1022 0x8ca126c5ad0e96 0xf8c40880ab00de) (w 0xdcc19e83df116e 0x27c115880d0176 0x1d2c09383430682 0x1ed440a801f0fe2))) (q (q (w 0x9341b6809b0f7e 0x354080819b0202 0x8142a5406f8e96 0x242c34d86a90a2a) (w 0x202429783e90cc2 0x203452a83731046 0xd141a0833f0b1a 0x13dc0cb818d102a)) (q (w 0x404285836d1192 0x1bc3d1809b0f7e 0x2ee0b2810c8157 0x35604d89350f7d) (w 0x63452080bb1499 0x208c4e886e68177 0x2024297805b021b 0x163440680d50176)))))) (q (q (q (q (q (w 0x4041a0833f0cc6 0x1efc0c6874b102a 0x207c03787a30136 0xfac08640bb8156) (w 0xd0419f83d70a5e 0x208c1b588b281ab 0xcac178832d04da 0xa0410781a113a2)) (q (w 0x22ac10586e70fb2 0xd3c3b9805b1232 0x207c3f8874b024e 0x1aa405d86410156) (w 0x1e8c0c680d51216 0x1efc00f881500de 0x203206ac1010136 0x7442c683911342))) (q (q (w 0x49c0808a310552 0x205400f87f10e96 0x1efc03787a3031a 0x1904055881f0136) (w 0x2ae06a88090176 0x203452083a902c9 0x35440480ab0456 0x40403787a3031a)) (q (w 0x862037c09b0f7e 0x2cf2037c06f0456 0x9a04dc06f0142 0x261c16d40ab942a) (w 0x44205dc2d9126e 0x7c08340d5930e 0x1b9408e87488203 0x1c2a083c3510e12)))) (q (q (q (w 0x1e2086c74d1552 0x228404640798026 0x5960628880811b 0xc92047c45b011d) (w 0x2dac5d641498292 0x7464ea89628337 0x1612102c8f7004d 0x16ac41d836d039e)) (q (w 0x212c21480c91342 0x2c3e880570b1a 0x61a064c75d044a 0x234c51a418788de) (w 0x118442541cf891e 0x5c60c381708433 0x5e4009814d0995 0x7b4347414d8026))) (q (q (w 0x1d74009814d1076 0x2a403a884a829b 0xbd402d89b71076 0x1fac13b81650eba) (w 0x44c3ae80c905ae 0x51c40181410e32 0xaa40a681450dee 0x1fac13b80b8830f)) (q (w 0x31444082d70173 0x3240c3822b8fa2 0x200c0a087190eba 0x9a0c3c14d028e) (w 0x1d7402c82339636 0x61c0a681450dee 0x1c64401822b04d2 0x3240a68141028e))))) (q (q (q (q (w 0xb5c3f541458eba 0x53600f880305ea 0x212a0a0c14102e1 0x61e2c6817188be) (w 0xa40b24145828a 0x1ce406488590636 0x8ae0c38219028a 0x864115801f0f51)) (q (w 0x1f442c881708433 0x18404d4171803e 0x1ddc0b2422b8222 0x21e40a2875d0e72) (w 0x32442c8187014a 0x9a4102424d9076 0x4443e88067013e 0x93433b85f9073a))) (q (q (w 0x1d74561873910b2 0x16dc38c81870192 0x81610c883b028a 0x1f4417e80c51581) (w 0x8ea126c8031586 0x18a415982b102b6 0x1a9c2f889b70376 0x7d4425819d0152)) (q (w 0xa3416b80750fd6 0x8140528879049a 0x1c642db81711006 0x1ce4436807b0432) (w 0x3243ae81451586 0x49c5ec4145830e 0x2d413481c682b7 0x5360a6888082e3)))) (q (q (q (w 0x10cc2ed862105bd 0x2f3c4c989a70d0e 0x314440814d091e 0x216403d82d70fd6) (w 0x200c093828d0192 0x514432875d003e 0x19ec5e78164829b 0x5345f241658bde)) (q (w 0x29c0b28110830f 0x119438c41658242 0x5343e8818702ca 0x21943ae80c910b2) (w 0x1bc2e9414d828a 0x61e037835482cb 0x171a0cec06f0c99 0x1bc35b41bb80de))) (q (q (w 0x7d60378966838f 0x1822102c06f11fd 0x1bc346421980de 0x93603782928477) (w 0xec2070c06f01c1 0x1bc0fd424f80de 0x1be037827483f7 0x34a12bc2cf0055)) (q (w 0x6d41094025804a 0x15c1d783ba81a7 0x7c1408252836b 0x92e229824a84b7) (w 0xc8a0dac5af0369 0x29cc0b4425d831a 0xa940d6817a84cb 0xc5478a970416)))))))) (q (q (q (q (q (q (q (w 0x62c45582a50316 0x9a405e829a84d3 0x2f6052818b1156 0x47c432817f0e31) (w 0x20941608035024e 0x173a01ac8030eba 0x49c3a3411f8376 0x49c403417f8fae)) (q (w 0x14944d441278ec2 0x240423080be84d3 0x9c633d85ea84db 0x1f5a104c2091461) (w 0x22e213ac7f901d2 0x2b72116c22f045a 0x2c42117ca450eea 0x30c41178279987e))) (q (q (w 0x2b7413c422f948a 0x48411742798eea 0x2992090c4bd0226 0x291414a8c310226) (w 0x1dd425e81211862 0x48661884bd148a 0x1ba2117c45f0e25 0x1fa08ec74d023a)) (q (w 0xb422f858f014a 0x2b2213dc121003e 0x9f609081130eea 0x9f613e81131545) (w 0x45c004801304d9 0x2402136c01f04fa 0x45c0048013017e 0x29945ba4117803e)))) (q (q (q (w 0x9b4122823f022e 0x9208bc1210226 0x297a012c11708be 0x484117811d009a) (w 0x9c0128a450252 0x1f8a012c46504f6 0x6b40d0404d82fe 0xc2a08bc20b041a)) (q (w 0x21a2012c02508ca 0x117c012411d824e 0x540918770804b 0xddc3dc40158c6a) (w 0x295a001c003103a 0x7c1c34121897a 0xe1a090c0250242 0x1f3a091c01f08ca))) (q (q (w 0x20e2093c01f044a 0xf8c1f4839911d2 0x21e405386bb1306 0x21f45f880230eb6) (w 0xe1c16b80c50fd2 0x48409388570b1e 0x48c38b801f0f9e 0x48e468840a8243)) (q (w 0x5a093c237004d 0x13dc157412997b2 0x165c21f8bc882ff 0x218a027c04f052e) (w 0x94401341218242 0x28c41048116835b 0x225c4284209831a 0x8bc4a68868845f))))) (q (q (q (q (w 0x91627e8260847f 0x2bf2130c0c90cf1 0x2a22136c85717e2 0x14343924007800e) (w 0x164453687c90f76 0x29e43f4427b8056 0x27c510427d8fc6 0xd5c15481ea8503)) (q (w 0x22442f886290356 0x6ae07482f50502 0x33448c41eb804e 0xa062c8802a819b) (w 0x25a066c3730199 0x12dc48c4097804a 0x82401342878412 0x5ac2458186851f))) (q (q (w 0xa4e04f8208830f 0xaba14ac0951159 0x2fa14bc3f109f2 0x54c23281d10016) (w 0x1a403840038006 0x85c01f80470a42 0x82c4e389190412 0x65c0134069831a)) (q (w 0x74622a839080e3 0x10e48c8043138d 0x27c4ce4209890e 0x36424d8a2112fa) (w 0x66c524420b85ea 0x3ac088419b831a 0x55c1e787908223 0x5044f68106842f)))) (q (q (q (w 0x214c2e741418226 0x11f2070c0e901c2 0x237447d8357006e 0xbd431b86390c4e) (w 0x1aec4eb8982806f 0x14cc09942b5891e 0x15c215ec1c5136a 0x124a160c6411472)) (q (w 0x226c3f188510356 0x28e43ee4087810e 0x21c34386410582 0xba4107801b0a7e) (w 0xaf41f1838d082a 0x163c2c6802b0b3e 0xaf422d818e810f 0x21c0e2858d0056))) (q (q (w 0xaf60e28132810f 0x69455b8a430385 0xba45fe8537078a 0xe0452a84fd057a) (w 0x70e043836d03ce 0x7a411e8a0716e1 0x13f40fb8991118e 0x63c22d81a6857b)) (q (w 0x69e0e284fd057a 0x1cf401c88eb0bc9 0x70c0d38380857b 0x1b32043c08706da) (w 0x42c31c873d0072 0x166c15482850042 0x9a010c2470506 0x7a44f58251057a)))))) (q (q (q (q (q (w 0x7dc0aa80210396 0x26441078b271366 0x1b741af89b50a46 0x8627e80c5014a) (w 0x76207bc24701ed 0x7a416a8b6f06fa 0x14fc010846501ee 0x29427e81f71422)) (q (w 0x28e44784021818a 0x1a1c1748641041e 0x177c29f889b0232 0x841f1835b095a) (w 0x21c05281c5018a 0x2d3401188e08043 0x8f40f4802700ee 0x21c0fb8991118e))) (q (q (w 0xa0c04040f78042 0x92400881e904f6 0x1792040c4fd0486 0x70e39e80390f16) (w 0x2e4c4cd812904b1 0x25640e1810901ae 0x2fbc48381fd004e 0x20407e8ab3150e)) (q (w 0x110c2cd802b018a 0xe1422d843f08d6 0x8407b83e3031e 0x13f40e28087014a) (w 0x2060c681348043 0x2322043c58f0035 0xdb446440f7850e 0x1bc26040f781ee)))) (q (q (q (w 0x224405081bb00df 0x17c03185ef119e 0x1de438686370c7e 0xfc445688350fba) (w 0x6e40c340fd87d2 0x269a0c3ca2511d6 0x17540ce841f0916 0xacc158818705e2)) (q (w 0x1de4048870d01fa 0xfc410d88350fba 0x2a9448b83e907de 0x8404080271726) (w 0x24614d808708ca 0x26c04a86a503bd 0x19c02f87790e1a 0x136413981e5169a))) (q (q (w 0xabc4568b950586 0x4cc1da89170436 0x24cc4ed809f1202 0x1a04320861b0bf2) (w 0x2e4c232889b0d0e 0xa6c1468081004e 0x2460108091010e 0x1fac04ac1ab0b09)) (q (w 0x102a04dc3e91102 0x20fc07382f5006e 0x26c01bc83b0fba 0x254434409b954a) (w 0x3f63f1883310a2 0xcb20c3ca510a95 0x13dc0c3418f844e 0x1a04499858501ee))))) (q (q (q (q (w 0x1fbc3f5848f0986 0x25444040f78fc2 0xa4c4cd409590b2 0x6e62c280e9030f) (w 0x70e17a8bc10815 0x3dc04a81b910ba 0xde01b8830812b 0x26c01b80950535)) (q (w 0x84048808701fa 0x24610e87dc806f 0x25644081ab0155 0x9c11d80a51071) (w 0xfa441a883f0356 0x26e5528091012a 0xc0c3d78a17004d 0x25243f48657169a))) (q (q (w 0x190434c88fb15a2 0x1a1c33d867d02ba 0x180430884c30caa 0x1f743f5848f002e) (w 0xa343f2876b0fde 0x6ac0f987ac8157 0x20fc0c3858481ef 0x2ac04a80e901ee)) (q (w 0x21740e18858812b 0x3f404d80950fc2 0x2560108037018a 0xf5414884271345) (w 0xfa444080eb1122 0x299c5f3409b81d2 0x3ac44880a50522 0x39c41f82f501d2)))) (q (q (q (w 0x2bac55280910136 0x26e156818e8123 0x1a540b5816703c5 0x38c4a481f50376) (w 0x2ac052827c8157 0x23ec030809b00ca 0x19f432088dd1266 0x130c343867b0d02)) (q (w 0x1f743f587bb091e 0x1863f2876b0fde 0xbd4247850f01e9 0x3a43ea87c30fa2) (w 0x73c14886ba8137 0x27040538a828157 0x26c05588f50156 0x186062809100c2))) (q (q (w 0x26e26188cb0139 0x28d4155806501c1 0x2ecc102819c813b 0x190404e406580ca) (w 0x125c08880650d0e 0x89c110809b0932 0x29442b85250d8a 0xbd442c88530f02)) (q (w 0x119404140658fc2 0x217453687c700ca 0x31404880611062 0x8604a8021006e) (w 0x8bc434821f0f91 0x25401087e310a2 0x36a010c037018a 0x5ea01bc0d70116))))))) (q (q (q (q (q (q (w 0x2c72030c32f12fe 0x16ac27e836d1192 0x16ac010406580ae 0x9a424484868117) (w 0x271c27b81d1007e 0x23240cb89190086 0x1fbc5a68027031a 0x22c3f4836d0b42)) (q (w 0x8403287eb0fba 0xfe01080570536 0x1961b688c90b09 0x24601084fd0b56) (w 0x256309820f0345 0x23240be8027037a 0x16ac1b6883914aa 0x13f42d0883f05ea))) (q (q (w 0x84048829b038a 0x16840104091807e 0x2aac01c81228137 0x82204ec4890272) (w 0x82c39c80f10272 0x140c06489110cf2 0x10c4fb40ab831a 0x744055809d1232)) (q (w 0xdb40c68005032e 0x26c04585850a06 0x276010803f0122 0x3c0098197024d) (w 0x19404e8009068e 0xfc04d808b06da 0x7ea032c29b0122 0x278c08284970af6)))) (q (q (q (w 0x24cc27b8be70b72 0x18e431e88c911f6 0x8ec292840b004e 0x20e42d0883f05ea) (w 0x20ec41a85ab06da 0x8404880650ef2 0xfe0108057007e 0xdb2032c2c50109)) (q (w 0x2c427e88c90b56 0x93a042c03f0042 0x15ec4f185470cae 0x23242dc84f70af2) (w 0x16ac431836d06f2 0x23ec419885f0f0a 0x102c31e89330c72 0x842d0886905ea))) (q (q (w 0xfc04288650fc6 0x8402b803f0162 0x167c1b681a6807f 0x240423280be810b) (w 0x21a045c0090026 0x15c0104091807e 0x7c09640218122 0x164422f802a8137)) (q (w 0xa2c4d687d0813b 0xbec24a81b70a1e 0x9c06287d5025e 0x1543e7872500ce) (w 0x1f1c3e182bf0f76 0x7c04d80a5013a 0x26e00f812d00ae 0x2762628bcf1549))))) (q (q (q (q (w 0x1bbc25a8c3f13fd 0x1aa055c89105b6 0x19ec26285eb013a 0x1fc02d80ab0bde) (w 0x8c04d8067004e 0x314441f406b814a 0x26c03588311066 0x3a4247892880d7)) (q (w 0x20c389871d0e32 0x1fe090801f08ca 0x29c03f84650e19 0x26c011806b014a) (w 0x8e404c406b818a 0x50c2fc89db004e 0x2fec5e787270d0e 0x1f843ee805b0dc6))) (q (q (w 0x26c3f180c50fde 0x29c232870680ff 0x1ae140806b00fe 0x8ac37081490e09) (w 0x19c44e805b004e 0x111c30880c50faa 0x1d9c15f87c30f8e 0x2f64039405b803e)) (q (w 0x1f2402d802b00ff 0x1ac00f87bb0f8e 0x6c2c7805b8136 0x15c02dc01f00b6) (w 0x7c00d406b8b1e 0x16e02d805700d6 0x21a035c8b5011d 0x23e02b8083803e)))) (q (q (q (w 0x1f1c238807f0f91 0x20c01580ad011e 0x27c0a9801f0f76 0x1fc3dd409980b6) (w 0x1fe00f87c70056 0x1c943e7837f00e5 0x1fc3e4802f014a 0x17c4314890f11f6)) (q (w 0x16c04787c71122 0x7c3dd87c10106 0x19ec037402f8132 0x266c2c985ef07e2) (w 0x1d943e488910fa2 0x4cc22f87c7057e 0x264017844700ae 0x7c3e087cb0f76))) (q (q (w 0xbe140808300b6 0xbc1b9808b01fd 0x1aa017c01f00b6 0x94080405b88c6) (w 0x5dc015402f805e 0x3ea037c59100d7 0x1bc3a2407f841e 0xcda041c02f003e)) (q (w 0x4fc0f482cb0506 0xce2047cac509fa 0x9e417686db00fe 0x2afc18787611676) (w 0xbc3a7875d0ea6 0x2bc04182250242 0x23c01787550196 0x7c017874480ff)))))) (q (q (q (q (q (w 0x1fe017874d00fe 0x4c41f1891315b5 0xbdc1a940838eba 0x1d4c55f839512ba) (w 0x24cc47d89e300ae 0x1a0433e82290446 0x1b6c45084c5074e 0x23bc041871f0286)) (q (w 0x1d1c3ae87610da2 0xbc00f87570e7e 0x4842c7807f0196 0x1fe0178755015e) (w 0x9040f4408392ea 0x163c0158393037e 0x20c5d484fd0b22 0x9a03fc0af00fe))) (q (q (w 0x81c01340838316 0x2661068026811f 0x9a04dc235004d 0x25bc013409f8392) (w 0x2c655380268157 0x9a05fca91004d 0x60c01340c98cde 0x36e329802681af)) (q (w 0x7ba070c175004d 0x401340e383fe 0x39e0e980268003 0x9a075c231004d) (w 0x97401340f184b6 0x3de122802681eb 0x9a07dc117004d 0x2f401340fd845a)))) (q (q (q (w 0x2060408026817b 0x9a030c061004d 0x10c013406580ca 0x3fe0cd80268087) (w 0x9a066c0cd004d 0x1a40134005800a 0x9e472802680d3 0x1fa080c025033d)) (q (w 0x2cc4003407f812e 0x41600d80a4800f 0x2af2088c01b0189 0x1fc3a24117938a) (w 0x1ba03fc02f003e 0x1644407406f916a 0xc82091c45f0243 0x1b6c02e80270192))) (q (q (w 0x2aec395871f03da 0x1d8436882250ea6 0x1d4c55d872a804f 0x51c38f858f00ae) (w 0x1d3c3b086d1004e 0x2bc037802f0e8e 0x7a2013c07f0196 0x163c27e810f0726)) (q (w 0x2bc01389751752 0x1d1403f812300fe 0x80a013c01f005e 0x11c4086402f836e) (w 0x1fe0138a7280df 0x1d1a064c1790281 0x43601387d70122 0x1d52091c027009a))))) (q (q (q (q (w 0x14a2046c027011a 0x71409d4127891e 0x4be064831a825b 0x4c1a48ac70029) (w 0x260978009001e 0x1fec40382b50ff1 0x9c01087d68027 0x4c60ac8216802b)) (q (w 0x4ce29282ff02dd 0x1644072805b0029 0x39422f8747051a 0x5604b828d0b22) (w 0x4a09cc3c103b9 0x119402b8709014e 0x9d424781168027 0x1fd410080570ff2))) (q (q (w 0xa3447687490026 0x2bc40080150b1e 0x9c3fd80cb100e 0x4c01288ec8027) (w 0x82009c027051a 0x9c3b080a782ee 0x29a08bc28d0116 0x3940458013004e)) (q (w 0x232053c28d0b22 0x2bc1b980570006 0x164407280cb0b1e 0x15c28c4003851a) (w 0x2d84001874f1676 0x163c08b82f5014e 0x39400a80130196 0x2e2001c28d0b22)))) (q (q (q (w 0x1d74232871900ae 0x164407280031102 0x4c065858f051a 0x15c11780f28007) (w 0x163c01384650e26 0x1d540658869002a 0xa3400185dd01ca 0x117c0724003812e)) (q (w 0xc009c28d0b22 0x561b781188007 0xc01380230fad 0x2cc0108746811b) (w 0x9c2c8802301ca 0x25c1468003011a 0x7041ee40038026 0x68415d80fe8027))) (q (q (w 0x19450984bb15ca 0xa6a011c3691246 0x236062805b80b6 0x5dc015812900a5) (w 0x1f24013808d0faa 0x1d14001805b0f82 0x5c3f040978006 0x36a00bc0270fde)) (q (w 0x8cc0d7816d06f6 0x287c04f8521058e 0x15c066828f1426 0x16c04b8369014a) (w 0x29e2c68100812f 0xc2c03082b901c1 0xda449181911172 0x22e4034847e80c3))))))))) (q (q (q (q (q (q (q (w 0xb403080250226 0x25c030c0270006 0x25e001810480d3 0x12540ed802f029d) (w 0x1f543e3852501be 0x1f3c04380c500ae 0x15439282f3012e 0x9c3de87bb0fa2)) (q (w 0x292017c0690006 0x2be01780bd0046 0xa3c50f84710a41 0xdec11940b986d2) (w 0x3c412980c3017e 0x12ec021809f158e 0xda40578099143e 0xbe0348027005e))) (q (q (w 0xbc03480270011 0x10e04380c4805f 0x10c3ea812700a5 0x1eec3de802f0087) (w 0x14e0138003010e 0x26cc09b847101cd 0x1542338b59018a 0x3dc02987c90802)) (q (w 0x1f0401785430b0e 0x14e04380970006 0x7a41b68a9f0a69 0xbc07a806514aa) (w 0x3ea034c05306d2 0xda4034800101ea 0x182000c02f00a6 0x601380010012)))) (q (q (q (w 0x1f3c11d81110fa9 0x1f2c3dd87bd012e 0xc3e88027005a 0x4145b640098002) (w 0x1c9417980d9144a 0x86c00487c900aa 0xb43dd87bd0fa2 0x9c00080030e8a)) (q (w 0x1ef400d80428013 0xc01687bb004e 0xbc0af87c8805f 0xac408f40438006) (w 0x854031805f0142 0x289406a807d0422 0x52c382804316da 0xbcc06c80590dc2))) (q (q (w 0xbc3e480550e4a 0x1f2c01687450012 0x9c3de87bb0ece 0x292004c0010006) (w 0x6c4394402f80b6 0xa6a021c0590dca 0x23740f0405388be 0x18dc21b83f107de)) (q (w 0xbd43d6803301d2 0x1a2c5f888571472 0x2fda019c86310fa 0x9c3f9806182ee) (w 0x4a4062880680d3 0x15c3fc81770056 0x9c3f987fb00d2 0x1f6139813280d3))))) (q (q (q (q (w 0x15c046801700d5 0x1e1a035c05b0fb6 0x214c11d4097846e 0x3b204cc0e915de) (w 0x1c741f083e30152 0x42409e8041093e 0x1064135843d0076 0x5201dc0470056)) (q (w 0x3c0d483df0096 0x14542fe84c4802b 0xf841ef839907c6 0xa7c06885208083) (w 0x133402084eb054e 0x541c2800904c6 0x185c31b82948083 0x954171862b0c4e))) (q (q (w 0x1bec244803b0082 0xe417782f115fa 0x2174015805905da 0x5dc512879910ea) (w 0x3c11f8099129a 0x9c0198097037a 0x86c0c883d30006 0x1ac04680570002)) (q (w 0x24017806900b6 0xce1368862801f 0x123424582970339 0xbc457e816502d6) (w 0x18c02f824d05de 0x28943cc887510ba 0x6f411f8099129a 0x1ec03a802b0066)))) (q (q (q (w 0x1ac0468057001e 0x401780090436 0xaa007c05b00d2 0x6d442c817702b6) (w 0x532019c7eb104a 0xcc33c826104ee 0x3c43280c51102 0x240c8806900b6)) (q (w 0x1d340bb8b5a801f 0x1d6c11d8761018a 0x1d5c3a4875d0eaa 0xbc013800f0e8e) (w 0x6c439b400f8002 0x3c0178001170a 0xee029800e8067 0x117c01580c5002d))) (q (q (w 0x5e007803b00ae 0x201c3fc80290085 0x31400080270fe6 0xec02b845f0056) (w 0x6c437d4041801e 0xd2c51280590072 0x10e000802715de 0x9c42b80290065)) (q (w 0x15c22f802b005e 0x71a019c00f0076 0xedc1378383086a 0x86406e85130b72) (w 0x149453b852b08f2 0x24cc0988033037a 0x2264313869911f6 0x28e431b86390c7a)))))) (q (q (q (q (q (w 0x314001804305ea 0x3c01d8057005e 0x4020821b002e 0x256c0d887388067) (w 0x2164440894d0052 0x22d40198c1504ee 0xac02b80170082 0x9c01d80c508be)) (q (w 0x3e0078001005e 0x640c08aa11731 0x1b1430981990706 0x1d8436882f501ba) (w 0x86c0de803b018a 0x1d1c3a4875d0eb6 0xbc0018027001e 0x5e053800f8002))) (q (q (w 0x3c185817100d9 0x6601380090322 0x22e400c846b0029 0x5c013800f0616) (w 0x5c03780c8802f 0x3c00480270182 0x5e2028012801f 0x6600080590dc6)) (q (w 0x2bf402c80171525 0x64000886910ba 0x1fec5ec87f8805f 0x55401b8a2c8067) (w 0x110c1f184050e22 0x1dc09586dd08d6 0xcc42885290912 0x9c0628019005e)))) (q (q (q (w 0x16c052800900ae 0x13f4059802b116a 0xfdc0094037801e 0x49c4a8401389fa) (w 0x4c36e8037080a 0x31400c802f0066 0x2cc01580a500ae 0x4013805b09fa)) (q (w 0x2cc5ad4001801e 0x1d4c09387608027 0x1d540098057018a 0x9c00087470e92) (w 0x4e40924001801e 0x100445a89b508ce 0x42a000c00f0002 0x7a414480510506))) (q (q (w 0x11cc5b781b3025a 0x101448a84fd03ee 0xc2c23f88b9058e 0x3c45a8009004e) (w 0x409780010226 0x1d12000c027116a 0xc01387bd0122 0x3e0b080098002)) (q (w 0xfc5ad80050045 0x3c0048001004e 0x1ef40108744800b 0x3e0008003004e) (w 0x1fc002c0050149 0x1eb429340138002 0xfa410d859f0ec2 0xfc3a7875d0eaa))))) (q (q (q (q (w 0x9c09180090026 0x2b7a002c001000a 0x140078013007e 0x992002c001004e) (w 0x4e0008009004e 0x1b1200cc0810011 0x1d8436882f515b2 0x1d3c1f4810d0032)) (q (w 0x4c01f875d0eaa 0x240138001000a 0xd9c0bf84f08033 0x5f42d087531532) (w 0x9c444c890b12be 0x640de823b0ec2 0x1d743aa875b07d2 0x4c01f87570e9e))) (q (q (w 0x9c1b68009021a 0x5a2004c001000a 0x3c0008027007e 0x6600480c48027) (w 0xbd40fc80570ea5 0x1d1c00480190ec2 0x143ad80270e92 0x1d743aa80010e9e)) (q (w 0xfc53940198026 0x3e0078001004e 0x3143b040218032 0x1d743aa875b0476) (w 0x843a387570e92 0x9c00280090032 0x415b87dc800b 0x2414e8a248013)))) (q (q (q (w 0x401387dd177e 0x6615d80fa8013 0x5f431389dd053d 0x86430986370552) (w 0x860de821b172a 0x184a011c00100fd 0x6f410d802102ae 0x6e001801a8043)) (q (w 0x19543ea815d01f1 0x1c942238601018a 0xa4039402f80aa 0x15c3e3802f0056) (w 0x1c9400d80a50f9e 0x9c02a87c30e8a 0xa600280010006 0x2e2017c0530009))) (q (q (w 0xa401780a508be 0x6f46004029800a 0xe2019c21b144a 0x15a01bc027018a) (w 0x24dc0194039805e 0x7b40048037169a 0xe4011821b0002 0xa40178005014a)) (q (w 0x26000802914be 0x15c08180930325 0x1f441b481450002 0x8e00280030012) (w 0x21640f581351101 0xc3e883690046 0x1d743f580271006 0x40048a150012))))))) (q (q (q (q (q (q (w 0x31417a882c8013 0x754410858d0042 0x2094038845f0056 0xd1c3e087f30fb6) (w 0x9c0028009069a 0x2605380058006 0x8605b80830549 0x41a011c1ed04fd)) (q (w 0xa601388b908e2 0x2ac58a402b800a 0x26c05a8163000e 0x8cc0108a8901fa) (w 0x41b486030aa6 0xc2c163802b004a 0xc002802d004e 0x8600480a4800f))) (q (q (w 0x9414f837b1511 0x2416682c70002 0x9c001802d0616 0x15c52e4025800a) (w 0x257c30a869b007a 0x295c0de802502fa 0x44dc804d0042 0x24062811d000e)) (q (w 0x8c0028027006a 0x1e00280270056 0x14013806f00f1 0x3ac5984005800e) (w 0x3d41b4806506da 0x21452f4007822a 0x3c0094009800a 0x13f4003801a801f)))) (q (q (q (w 0x117c0074007800a 0x1dc02a40138536 0x35c0d6815103d2 0x43c27e8003004e) (w 0x26d41e5821308e2 0x14233811b024a 0x1f5417a80ba8037 0x154056805716da)) (q (w 0xc01387bd0f76 0xdd404982a28043 0x7a45b781a517aa 0x6c01080770022) (w 0x11c40638195018a 0x119c087817308be 0x13f4000800f0026 0x4004400f800a))) (q (q (w 0x29540be80948013 0xbd43ad836d037a 0x16ac28c40118ec2 0x117c3b087550a52) (w 0x1c0048b5b0022 0x9c3a48747000a 0x7c40474007801e 0x2b7c1b480b1018a)) (q (w 0x49c3a9400980ee 0x2644209875500ae 0x1d8402e86db155a 0x1c03b8009018a) (w 0x1d143a387490e9e 0x40018027001e 0x1e0538001800a 0x1dc02780cf03d1))))) (q (q (q (q (w 0x1c18d80d30616 0x4089802d0052 0x7140028003004e 0xe2d18001800a) (w 0x2002c5ad0001 0x3bc000400784be 0x3e17580008013 0x2008c5af0001)) (q (w 0xb9c000401385ae 0x860e680008037 0x2011c92d0001 0x1240004025830a) (w 0xa61e68000804f 0x4a000c30d0001 0x64013402b810e 0x19c00cc02b06d2))) (q (q (w 0xb140c480268057 0xbe008809c805b 0xce41f88330d0e 0x1f435888cf005d) (w 0xcc320840b115a 0x141c3fa883f0ef2 0x20e44198019003e 0x1400c808700ce)) (q (w 0xbe00c8a150006 0xac2c6845f105d 0x4428c402b805e 0xc3b085251386) (w 0x143ad874f0eaa 0x1d74043801f0e92 0x2d6a017c0190056 0xae017802b08be)))) (q (q (q (w 0x92c0f482670345 0x13f401686c103ce 0xac043800506da 0x7c030402b8032) (w 0xe3c2b189e6803f 0x38c1cc8025131e 0x24cc23c83e307ba 0x18dc31e88dd0d32)) (q (w 0xb1c456877f0062 0x108c01682a90576 0x2124001884f06da 0x163446680111082) (w 0x12541c740258322 0x1634176825714ee 0x226435482c2805f 0x6dc07183cf07c6))) (q (q (w 0x5f400e8089001e 0x9401382a10046 0x108c0c88029119a 0xbc29280590dda) (w 0x213c42480111082 0x5dc2c6884b0006 0x641b6801f005a 0x13bc14c800e803b)) (q (w 0x27a41f184f7093e 0x18f4010893308f2 0xaa415d88ad001a 0x3a006c525005a) (w 0x13dc24f83a1000e 0xc23c89e907c6 0x156c4c740078a4a 0x114247839913e6)))))) (q (q (q (w 0x7b400480471086 0x1a6447d80a3071e 0x1acc35486ab0c82 0xc4278019000e) (w 0x1e2c680111082 0x1c00d81d70541 0x2c00a835f001a 0x44420802f003a)) (q (w 0x1bb4425884f1092 0x64400c805902ee 0x141b6801f0b1a 0x21c0158003005a) (w 0x2cc00b88d4800f 0x64001800709fa 0xe01580050b1a 0xc5ad81770055))) (q (w 0xd1c001c013014e 0x1e1a48002800b 0x22a004cb410005 0x14000800300e2) (w 0x2403887c10242 0xf8400080050006 0x7000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4074,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1135 7),Z2045,Z3493⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z718,Z1516,(R u115 Z2680 115),Z3921⟩,⟨(R Z941 u51 51),(R u34 Z1803 34),(R u124 Z2994 124),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4094,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2076,Z3561⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),Z2362,Z3809⟩,⟨Z784,Z1551,Z2745,Z3942⟩,⟨(R u18 Z985 18),Z1874,(R u127 (R u125 Z3153 125) 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4114,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1223,(R u108 (R u98 Z2157 98) 108),Z3619⟩,⟨(R Z560 u79 79),(R u124 Z1427 124),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3856⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2804,(R Z3962 u79 79)⟩,⟨Z1044,(R u98 Z1937 98),(R u125 Z3211 125),Z4037⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4134,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1264,(R u108 Z2256 108),Z3682⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2922,(R Z3980 u79 79)⟩,⟨(R u18 Z1087 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3424,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2052,Z3505⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2329,Z3765⟩,⟨Z722,Z1529,(R u124 Z2691 124),Z3925⟩,⟨(R u115 Z952 115),(R u108 (R u98 Z1827 98) 108),(R u124 Z3007 124),Z4002⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,Z1201,Z2103,Z3591⟩,⟨Z519,Z1394,Z2367,Z3826⟩,⟨Z788,(R (R Z1629 u31 31) u64 64),Z2757,Z3946⟩,⟨(R u82 Z999 82),Z1882,(R u127 (R u125 Z3163 125) 127),Z4023⟩⟩,⟨⟨⟨Z276,Z4119,Z276,Z276⟩,Z1227,Z2185,Z3637⟩,⟨(R Z588 u44 44),Z1432,(R u108 Z2479 108),Z3868⟩,⟨Z820,(R u98 (R u65 Z1692 65) 98),(R (R Z2883 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨Z1052,(R u98 Z1944 98),Z3318,Z4041⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4140,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1277,(R u108 Z2262 108),Z3719⟩,⟨Z634,(R u125 Z1492 125),(R u115 Z2630 115),Z3905⟩,⟨(R u18 Z891 18),Z1753,(R u125 Z2943 125),Z3984⟩,⟨Z1100,Z2019,Z3451,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,Z2056,Z3527⟩,⟨(R u65 Z452 65),(R u59 Z1351 59),Z2333,Z3793⟩,⟨(R (R Z747 u31 31) u47 47),Z1538,(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨(R u115 Z963 115),(R u98 Z1838 98),(R u63 (R u59 Z3037 59) 63),Z4009⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R u34 Z2122 34),Z3602⟩,⟨Z531,Z1406,Z2371,Z3831⟩,⟨Z792,Z1646,Z2781,Z3951⟩,⟨(R u82 Z1011 82),Z1894,(R u125 Z3175 125),Z4027⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,Z1231,(R u108 Z2200 108),Z3649⟩,⟨(R u108 Z601 108),(R u124 Z1438 124),(R u115 Z2525 115),Z3877⟩,⟨(R Z824 u79 79),(R u34 Z1719 34),(R (R Z2907 u119 119) u128 128),(R Z3970 u79 79)⟩,⟨Z1064,Z1955,Z3325,Z4046⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4147,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1297 18),(R u124 (R u108 Z2268 108) 124),Z3735⟩,⟨Z653,Z1502,(R (R u115 Z2644 115) u123 123),Z3909⟩,⟨(R u82 Z907 82),(R u115 Z1780 115),(R u125 Z2957 125),Z3988⟩,⟨(R u82 Z1109 82),Z2028,Z3462,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1190,Z2064,Z3542⟩,⟨Z497,Z1369,Z2343,Z3801⟩,⟨Z780,Z1542,Z2732,Z3936⟩,⟨(R u18 Z974 18),Z1852,(R u124 (R u108 Z3117 108) 124),Z4015⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1216,(R u34 Z2137 34),Z3615⟩,⟨Z548,Z1423,Z2378,Z3849⟩,⟨Z796,(R (R Z1656 u95 95) u128 128),Z2794,Z3957⟩,⟨Z1025,(R u34 Z1923 34),(R (R Z3199 u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4129,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1247,(R u108 Z2250 108),Z3665⟩,⟨Z621,Z1447,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2912,(R Z3974 u79 79)⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),Z3337,Z4051⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4158,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1306 18),Z2294,Z3756⟩,⟨Z681,Z1509,Z2666,Z3915⟩,⟨(R u82 Z914 82),(R u115 Z1792 115),Z2971,Z3993⟩,⟨(R u82 Z1119 82),Z2041,Z3467,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4075,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2046,Z3495⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),(R u125 Z2308 125),Z3762⟩,⟨Z719,Z1525,(R u124 (R u115 Z2681 115) 124),Z3922⟩,⟨Z948,(R u34 Z1811 34),(R u124 Z2995 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2077,Z3574⟩,⟨Z516,(R Z1391 u123 123),Z2363,Z3816⟩,⟨Z785,Z1606,Z2753,Z3943⟩,⟨(R u18 Z986 18),Z1875,(R u127 (R u125 Z3154 125) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4115,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R u108 (R u98 Z2158 98) 108),Z3620⟩,⟨Z565,Z1428,(R (R Z2459 u47 47) u64 64),Z3857⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z2859,(R Z3963 u79 79)⟩,⟨Z1046,(R u98 Z1938 98),Z3221,Z4038⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4136,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1265,(R u124 (R u108 Z2257 108) 124),Z3688⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),(R u59 Z2926 59),Z3981⟩,⟨(R u18 Z1089 18),Z2011,Z3432,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2053,Z3517⟩,⟨(R u65 Z446 65),Z1337,Z2330,Z3767⟩,⟨Z723,Z1530,Z2700,Z3927⟩,⟨Z960,(R u98 Z1828 98),Z3016,Z4003⟩⟩,⟨⟨⟨Z173,Z4101,Z173,Z173⟩,Z1202,Z2106,Z3594⟩,⟨Z521,Z1395,Z2368,Z3827⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),Z2762,Z3948⟩,⟨(R u82 Z1000 82),Z1886,(R u127 (R u125 Z3164 125) 127),Z4024⟩⟩,⟨⟨⟨Z277,Z4120,Z277,Z277⟩,Z1228,(R u59 Z2186 59),Z3639⟩,⟨(R Z590 u44 44),(R u124 Z1433 124),(R (R Z2485 u111 111) u128 128),Z3873⟩,⟨Z821,(R u98 (R u65 Z1694 65) 98),(R (R Z2884 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z1053,(R u98 Z1948 98),Z3319,Z4042⟩⟩,⟨⟨⟨Z353,Z4144,Z353,Z353⟩,Z1286,(R u124 (R u108 Z2265 108) 124),Z3721⟩,⟨Z650,(R Z1494 u95 95),(R u115 Z2636 115),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1769 u51 51),(R u125 Z2945 125),Z3985⟩,⟨(R u82 Z1103 82),Z2020,Z3452,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1186,Z2057,Z3536⟩,⟨Z459,(R u59 Z1356 59),Z2335,Z3794⟩,⟨Z777,Z1539,(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z964,(R u108 (R u98 Z1839 98) 108),(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4010⟩⟩,⟨⟨⟨Z194,Z4105,Z194,Z194⟩,Z1213,(R u34 Z2125 34),Z3603⟩,⟨Z536,Z1411,Z2374,Z3832⟩,⟨Z793,(R Z1653 u95 95),Z2782,Z3952⟩,⟨(R u82 Z1012 82),Z1903,Z3177,Z4029⟩⟩,⟨⟨⟨Z293,Z4125,Z293,Z293⟩,Z1234,(R u108 Z2205 108),Z3651⟩,⟨Z605,(R u124 Z1439 124),Z2539,Z3879⟩,⟨(R Z825 u79 79),(R u34 Z1720 34),(R (R Z2909 u119 119) u128 128),(R Z3971 u79 79)⟩,⟨Z1065,Z1958,Z3327,Z4047⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4148,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1299 18),(R u124 (R u108 Z2269 108) 124),Z3738⟩,⟨(R Z667 u79 79),Z1503,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3911⟩,⟨(R u82 Z909 82),(R u115 Z1789 115),Z2958,Z3989⟩,⟨(R u82 Z1113 82),Z2031,Z3463,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2065,Z3543⟩,⟨Z498,Z1370,Z2345,Z3803⟩,⟨Z781,Z1545,(R u125 Z2734 125),Z3937⟩,⟨(R u18 Z981 18),Z1866,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,(R u108 (R u98 Z2145 98) 108),Z3616⟩,⟨Z554,(R u124 Z1424 124),Z2379,Z3850⟩,⟨Z797,(R (R Z1657 u95 95) u128 128),Z2795,Z3958⟩,⟨Z1032,(R u34 Z1924 34),(R (R Z3200 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4130,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1248,(R u124 (R u108 Z2252 108) 124),Z3668⟩,⟨Z622,Z1455,(R u34 (R u18 Z2560 18) 34),(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R u59 Z2914 59),(R Z3976 u79 79)⟩,⟨(R u18 Z1077 18),(R (R Z2006 u71 71) u111 111),Z3339,Z4052⟩⟩,⟨⟨⟨Z406,Z4159,Z406,Z406⟩,(R u18 Z1308 18),(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨Z694,Z1510,(R (R Z2671 u51 51) u60 60),Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),Z1794,Z2972,Z3994⟩,⟨(R u82 Z1120 82),Z2042,Z3488,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z3496⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R u125 Z2319 125),Z3763⟩,⟨Z720,Z1527,(R u124 (R u115 Z2682 115) 124),Z3923⟩,⟨(R u115 Z950 115),(R Z1824 u44 44),(R u124 Z3003 124),Z3999⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1199,Z2083,Z3582⟩,⟨Z517,(R (R Z1392 u95 95) u123 123),Z2364,Z3817⟩,⟨Z786,Z1617,Z2755,Z3944⟩,⟨(R u82 Z997 82),Z1880,(R u127 (R u125 Z3161 125) 127),Z4021⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4116,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1225,(R u98 Z2160 98),Z3632⟩,⟨Z568,(R u124 Z1429 124),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3861⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z1048,(R u98 Z1942 98),(R Z3229 u128 128),Z4039⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4137,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1273,(R u124 (R u108 Z2259 108) 124),Z3703⟩,⟨Z632,(R u125 Z1480 125),(R u98 (R u82 Z2587 82) 98),Z3903⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),(R u59 Z2927 59),Z3982⟩,⟨(R u18 Z1094 18),Z2014,Z3434,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2054,Z3521⟩,⟨(R u65 Z447 65),Z1341,Z2331,Z3773⟩,⟨(R u7 Z726 7),Z1532,Z2710,Z3928⟩,⟨(R u115 Z961 115),(R u108 (R u98 Z1836 98) 108),(R u63 (R u59 Z3030 59) 63),Z4004⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1210,Z2112,Z3595⟩,⟨Z522,Z1399,Z2369,Z3829⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),Z2768,Z3949⟩,⟨(R u82 Z1007 82),Z1892,(R u127 (R u125 Z3165 125) 127),Z4025⟩⟩,⟨⟨⟨Z282,Z4121,Z282,Z282⟩,Z1229,(R (R Z2192 u44 44) u47 47),Z3641⟩,⟨(R Z591 u44 44),(R u124 Z1436 124),Z2488,Z3874⟩,⟨Z822,(R u98 (R u65 Z1695 65) 98),Z2901,(R Z3968 u79 79)⟩,⟨Z1057,(R u98 Z1949 98),Z3321,Z4043⟩⟩,⟨⟨⟨Z395,Z4145,Z395,Z395⟩,Z1288,(R u124 (R u108 Z2266 108) 124),Z3724⟩,⟨Z651,Z1500,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3907⟩,⟨(R u82 Z903 82),(R Z1770 u51 51),Z2947,Z3986⟩,⟨(R u82 Z1107 82),Z2021,Z3458,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4085,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1187,Z2059,Z3538⟩,⟨(R Z484 u2 2),(R u59 Z1357 59),Z2339,Z3799⟩,⟨Z778,Z1540,(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R u18 Z972 18),(R u108 (R u98 Z1840 98) 108),(R u124 (R u108 Z3111 108) 124),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1214,(R u34 Z2134 34),Z3613⟩,⟨Z541,(R Z1418 u60 60),Z2375,Z3847⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),Z2783,Z3954⟩,⟨Z1021,Z1905,Z3197,Z4030⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4126,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1235,Z2211,Z3654⟩,⟨(R u108 Z607 108),(R u124 Z1440 124),Z2541,Z3881⟩,⟨(R Z828 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),(R Z3972 u79 79)⟩,⟨Z1072,(R u7 Z1962 7),Z3328,Z4049⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4151,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1303 18),(R u108 Z2271 108),Z3739⟩,⟨(R Z668 u79 79),Z1504,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3913⟩,⟨(R u82 Z910 82),Z1790,(R Z2962 u123 123),Z3991⟩,⟨(R u82 Z1114 82),Z2039,Z3464,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2068,Z3553⟩,⟨(R Z509 u66 66),Z1381,Z2356,Z3806⟩,⟨Z782,Z1546,(R u125 Z2743 125),Z3939⟩,⟨(R u18 Z982 18),Z1867,(R u127 (R u125 Z3151 125) 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4111,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R u98 Z2152 98),Z3617⟩,⟨Z558,Z1425,Z2435,Z3852⟩,⟨Z814,Z1659,Z2801,Z3960⟩,⟨Z1038,(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),Z4035⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4132,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1259,(R u108 Z2254 108),Z3670⟩,⟨Z626,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R u59 Z2915 59),(R Z3977 u79 79)⟩,⟨(R u18 Z1081 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3385,Z4053⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4161,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨Z695,Z1513,(R u124 (R u115 Z2678 115) 124),Z3918⟩,⟨Z917,Z1799,(R Z2989 u60 60),Z3995⟩,⟨(R u82 Z1121 82),Z2043,Z3489,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1178 u71 71) u119 119),Z2051,Z3498⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R Z2324 u111 111),Z3764⟩,⟨Z721,Z1528,(R u124 Z2690 124),Z3924⟩,⟨Z951,(R u98 Z1826 98),(R u124 Z3004 124),Z4000⟩⟩,⟨⟨⟨Z150,Z4097,Z150,Z150⟩,Z1200,Z2088,Z3589⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2365,Z3823⟩,⟨Z787,(R (R Z1628 u31 31) u64 64),Z2756,Z3945⟩,⟨(R u82 Z998 82),Z1881,(R u127 (R u125 Z3162 125) 127),Z4022⟩⟩,⟨⟨⟨Z275,Z4117,Z275,Z275⟩,Z1226,Z2170,Z3635⟩,⟨(R Z587 u44 44),(R u124 Z1430 124),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨Z819,(R u98 (R u65 Z1689 65) 98),(R (R Z2881 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z1051,(R u98 Z1943 98),Z3317,Z4040⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4138,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1274,(R u124 (R u108 Z2261 108) 124),Z3716⟩,⟨Z633,(R u125 Z1491 125),(R u115 Z2624 115),Z3904⟩,⟨(R u18 Z890 18),Z1746,(R u59 Z2928 59),Z3983⟩,⟨(R u18 Z1095 18),Z2017,Z3439,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,Z2055,Z3524⟩,⟨(R u65 Z449 65),(R u59 Z1345 59),Z2332,Z3774⟩,⟨(R u7 Z735 7),Z1534,(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨(R u115 Z962 115),(R u98 Z1837 98),(R u63 (R u59 Z3031 59) 63),Z4008⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1211,Z2115,Z3596⟩,⟨Z525,Z1400,Z2370,Z3830⟩,⟨Z791,Z1643,Z2778,Z3950⟩,⟨(R u82 Z1009 82),Z1893,(R u127 (R u125 Z3166 125) 127),Z4026⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1230,(R u108 Z2198 108),Z3644⟩,⟨(R u108 Z598 108),Z1437,(R Z2512 u51 51),Z3875⟩,⟨Z823,(R u34 Z1714 34),(R (R Z2906 u119 119) u128 128),(R Z3969 u79 79)⟩,⟨Z1063,(R u98 Z1950 98),Z3323,Z4045⟩⟩,⟨⟨⟨Z399,Z4146,Z399,Z399⟩,(R u18 Z1290 18),(R u108 Z2267 108),Z3733⟩,⟨Z652,Z1501,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3908⟩,⟨(R u82 Z906 82),(R u115 Z1778 115),(R u125 Z2956 125),Z3987⟩,⟨(R u82 Z1108 82),Z2025,Z3460,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1189,Z2063,Z3540⟩,⟨Z491,(R Z1362 u31 31),Z2341,Z3800⟩,⟨Z779,Z1541,(R u125 Z2731 125),Z3935⟩,⟨(R u18 Z973 18),(R u98 Z1841 98),(R u124 Z3112 124),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1215,(R u34 Z2135 34),Z3614⟩,⟨Z546,Z1421,Z2376,Z3848⟩,⟨Z795,(R (R Z1655 u95 95) u128 128),Z2793,Z3956⟩,⟨Z1023,(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4128,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1236,(R (R Z2222 u111 111) u123 123),Z3661⟩,⟨Z618,Z1441,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R Z2911 u128 128),(R Z3973 u79 79)⟩,⟨Z1074,(R (R Z1979 u47 47) u55 55),Z3335,Z4050⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4152,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1305 18),Z2276,Z3741⟩,⟨(R Z670 u79 79),Z1507,Z2647,Z3914⟩,⟨(R u82 Z912 82),(R u115 Z1791 115),Z2965,Z3992⟩,⟨(R u82 Z1115 82),Z2040,Z3465,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2070,Z3560⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2357,Z3808⟩,⟨Z783,Z1548,(R u125 Z2744 125),(R Z3940 u79 79)⟩,⟨(R u18 Z983 18),Z1868,(R u127 (R u125 Z3152 125) 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4113,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1222,(R u108 (R u98 Z2154 98) 108),Z3618⟩,⟨(R Z559 u79 79),Z1426,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3854⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),Z2802,(R Z3961 u79 79)⟩,⟨Z1043,(R u98 Z1936 98),(R u125 Z3210 125),Z4036⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4133,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1262,(R u124 (R u108 Z2255 108) 124),Z3680⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R u59 Z2916 59),(R Z3978 u79 79)⟩,⟨(R u18 Z1083 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3417,Z4054⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3760⟩,⟨Z717,Z1515,(R u115 Z2679 115),(R Z3919 u79 79)⟩,⟨Z922,(R u34 Z1802 34),(R u124 Z2992 124),Z3996⟩,⟨Z1129,Z2044,Z3491,Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
