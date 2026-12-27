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
private def s2563882 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 63225878470707) (lf 1810525) (lf 3252619)) (node (lf 30238650327059) (lf 103916399648939) (lf 129207851638955) (lf 95668115193886)) (node (lf 18144022470681) (lf 14027399367) (lf 3293443) (lf 133053390143546)) (node (lf 12416589993) (lf 12470512450370236071954) (lf 3227973) (lf 16241328242))) (node (node (lf 221195) (lf 3825639445) (lf 1859683) (lf 95667175669776)) (node (lf 31338296188951) (lf 12685107373) (lf 1657386792527921200) (lf 12214255651)) (node (lf 53330676293649) (lf 15772278987) (lf 3391773) (lf 15435874371)) (node (lf 102266259734699) (lf 14832804051) (lf 3490127) (lf 102266259734699))) (node (node (lf 5301985311) (lf 1396146674501828630) (lf 1892455) (lf 95667712540696)) (node (lf 32437673615371) (lf 1679561) (lf 134156727763122) (lf 117659421818926)) (node (lf 1876137) (lf 14027432077) (lf 3326247) (lf 15369683030)) (node (lf 11879686285) (lf 118211661586583) (lf 3408225) (lf 11879686285))) (node (node (lf 5570256915) (lf 66524279136297) (lf 62129454243881) (lf 95667980976156)) (node (lf 103914386186381) (lf 127007486189767) (lf 942139) (lf 15369420854)) (node (lf 12282355879) (lf 62128917192783) (lf 3522871) (lf 15705350250)) (node (lf 35737416622097) (lf 66526963769417) (lf 3211625) (lf 35737416622097)))) (node (node (node (lf 1368215) (lf 102816619602099) (lf 1810645) (lf 3473785)) (node (lf 10671562903) (lf 103366643826858) (lf 129207784521898) (lf 10603749406)) (node (lf 53328528793625) (lf 14564335817) (lf 3482023) (lf 14362001472)) (node (lf 15637881001) (lf 16309215443) (lf 3162439) (lf 15637881001))) (node (node (lf 42333143932939) (lf 7852171285) (lf 133606435250403) (lf 9664225296)) (node (lf 119309428072601) (lf 851282596235411612) (lf 7852679267) (lf 14362001443)) (node (lf 88521223381137) (lf 7315497035) (lf 3473695) (lf 983107)) (node (lf 4094009387) (lf 16443449557) (lf 3162451) (lf 4094009387))) (node (node (lf 114910844559501) (lf 101717107957911) (lf 1612345848116068390) (lf 10201096216)) (node (lf 12550643867) (lf 1876173) (lf 66528306159669) (lf 126455514972206)) (node (lf 125356406571176) (lf 1504246261309063238) (lf 3440943) (lf 133055269191766)) (node (lf 3288719399) (lf 118761685827734) (lf 3514795) (lf 3288719399))) (node (node (lf 10182981059645284720658) (lf 66524816023577) (lf 128108608430249) (lf 10469531676)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 2007261) (lf 133053121708086)) (node (lf 1035927981531660455) (lf 62128917192777) (lf 3522875) (lf 16242221170)) (node (lf 62126769446957) (lf 119311374647496) (lf 3342701) (lf 62126769446957)))) (node (node (node (lf 1188989886728896521) (lf 102266796671155) (lf 14832803997) (lf 3187075)) (node (lf 14429659287) (lf 1548349) (lf 13429720636300764741676) (lf 10604027934)) (node (lf 35736342732825) (lf 15638012041) (lf 3211535) (lf 15435874368)) (node (lf 32438747504683) (lf 6241820755) (lf 3162443) (lf 32438747504683))) (node (node (lf 112161730035853) (lf 16443154611) (lf 827491) (lf 15369109520)) (node (lf 7969822186296669536392) (lf 1441187618913386528) (lf 64329148424243) (lf 917539)) (node (lf 319523) (lf 7315628109) (lf 3195173) (lf 15369617486)) (node (lf 7315267629) (lf 1761367) (lf 3359063) (lf 7315267629))) (node (node (lf 936845489248239752) (lf 101167352135830) (lf 127558852821190) (lf 10201374744)) (node (lf 33537051025429) (lf 47834058006599) (lf 16443416757) (lf 11677925422)) (node (lf 10847144907794660253730) (lf 13960339658) (lf 3162419) (lf 15435874400)) (node (lf 11812593834) (lf 66526426882133) (lf 3260771) (lf 11812593834))) (node (node (lf 117110136348821) (lf 101716906541208) (lf 1925227) (lf 10469810204)) (node (lf 1288047087694594070) (lf 15503909063) (lf 1810621) (lf 113262180548666)) (node (lf 3825606697) (lf 114912858316945) (lf 3408193) (lf 15435956326)) (node (lf 97318524526737) (lf 14832787659) (lf 3457393) (lf 97318524526737)))) (node (node (node (lf 11342651529) (lf 3825639475) (lf 1585320401323098192) (lf 3416479)) (node (lf 118209782210711) (lf 35738221977629) (lf 1067481769849749676) (lf 10604118046)) (node (lf 53330676293661) (lf 12175328511995280900106) (lf 3490073) (lf 983104)) (node (lf 102816082665643) (lf 5973385237) (lf 3391821) (lf 102816082665643))) (node (node (lf 5301985297) (lf 16443154581) (lf 1876195) (lf 9664659472)) (node (lf 17044376608787) (lf 680003) (lf 134706483585203) (lf 102266258800686)) (node (lf 434217) (lf 15906480331) (lf 3326245) (lf 133054732320846)) (node (lf 12684992683) (lf 1540279456911376406) (lf 3539287) (lf 12684992683))) (node (node (lf 3422724115) (lf 35737953558581) (lf 127558852591782) (lf 10201464856)) (node (lf 85837127663781805736280084) (lf 12027664488512367419458) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 127005338443943) (lf 53331750412365) (lf 3359031) (lf 983136)) (node (lf 35737416622125) (lf 66526426882121) (lf 3424615) (lf 35737416622125))) (node (node (lf 47830433718291) (lf 4094124059) (lf 7181459531) (lf 10469900316)) (node (lf 10738720922) (lf 5973352521) (lf 3187075) (lf 15369453626)) (node (lf 7046766601) (lf 1728595) (lf 3522881) (lf 133056611369066)) (node (lf 1466419) (lf 14765670602) (lf 3178869) (lf 1466419))))) (node (node (node (node (lf 1237129) (lf 63225610002451) (lf 53332555767837) (lf 3375481)) (node (lf 47830836371475) (lf 103916399648923) (lf 129758144512202) (lf 100066161770526)) (node (lf 35736342749213) (lf 14564270279) (lf 3326211) (lf 12483231802)) (node (lf 11879653513) (lf 14430150867) (lf 3260741) (lf 11879653513))) (node (node (lf 352267) (lf 7852204085) (lf 63229100089443) (lf 100065222246416)) (node (lf 84628054252200188107210772) (lf 12685107357) (lf 1657386792527724592) (lf 12482723875)) (node (lf 88521357631641) (lf 128656686547147) (lf 3359007) (lf 15704342595)) (node (lf 128654538801323) (lf 16443416787) (lf 3539279) (lf 128654538801323))) (node (node (lf 1216014782356914186) (lf 1396146674501730326) (lf 57731273252903) (lf 100065759117336)) (node (lf 10404224881745549475850) (lf 1745097) (lf 133605831098546) (lf 11677728814)) (node (lf 1482925) (lf 15906611405) (lf 3162411) (lf 126458199326806)) (node (lf 15906250925) (lf 118761685926086) (lf 3440993) (lf 15906250925))) (node (node (lf 5570453523) (lf 66524279136281) (lf 66528037642313) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 876603) (lf 126456051843126)) (node (lf 127005875364007) (lf 53331750412305) (lf 3359035) (lf 917605)) (node (lf 62126769446959) (lf 66526963769369) (lf 3342697) (lf 62126769446959)))) (node (node (node (lf 1630359) (lf 133602945179827) (lf 1810637) (lf 3506553)) (node (lf 100615985504407) (lf 103366643826842) (lf 1941613) (lf 113260301500446)) (node (lf 35736342749201) (lf 15638077641) (lf 3514795) (lf 786496)) (node (lf 15637749897) (lf 133055269994707) (lf 3211591) (lf 15637749897))) (node (node (lf 95118293082253) (lf 12416622771) (lf 128658297356515) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 35738222010417) (lf 7852679251) (lf 786467)) (node (lf 88521290514584) (lf 6241787981) (lf 3490079) (lf 117661569302606)) (node (lf 7315234859) (lf 14564368533) (lf 3277139) (lf 7315234859))) (node (node (lf 114910844690577) (lf 101717107859607) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 12550660251) (lf 1876181) (lf 13724904574675183108148) (lf 128654538260526)) (node (lf 1368103) (lf 114912858300615) (lf 3457327) (lf 14362280022)) (node (lf 1360113478899417126) (lf 118211594469526) (lf 3539297) (lf 1360113478899417126))) (node (node (lf 10182981059645553156114) (lf 101717107974297) (lf 128108541542600) (lf 113260167282716)) (node (lf 1302559) (lf 127008023109831) (lf 2007229) (lf 12214796342)) (node (lf 1384489) (lf 62128917192721) (lf 3277117) (lf 983141)) (node (lf 35737416572945) (lf 119311374647448) (lf 3285391) (lf 35737416572945)))) (node (node (node (lf 10268844169) (lf 133053122248883) (lf 14832738461) (lf 3219847)) (node (lf 118209782161559) (lf 35738222026805) (lf 15906726093) (lf 15369224222)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3277077) (lf 15704342592)) (node (lf 58827026571307) (lf 7852433491) (lf 3244363) (lf 58827026571307))) (node (node (lf 2080514059) (lf 12685090997) (lf 860261) (lf 128652524994576)) (node (lf 7969822190145161576584) (lf 1441187618644951072) (lf 7718330419) (lf 16241279011)) (node (lf 352291) (lf 100344827939109294114947084) (lf 3227941) (lf 126457662455886)) (node (lf 7315365933) (lf 48934106488855) (lf 3424599) (lf 7315365933))) (node (node (lf 936845490254913676) (lf 101167352037526) (lf 127558852821158) (lf 15369175064)) (node (lf 51131384569883) (lf 56630151028807) (lf 1103514964915290292) (lf 102266795671606)) (node (lf 10847144912192706764834) (lf 13960339654) (lf 3277107) (lf 15704342624)) (node (lf 11812593830) (lf 53332287348809) (lf 3309923) (lf 11812593830))) (node (node (lf 116560313417877) (lf 1531963) (lf 7315742819) (lf 15369207836)) (node (lf 88521357615255) (lf 1646665) (lf 16443482301) (lf 117660227125306)) (node (lf 3288670217) (lf 114912858284177) (lf 3440961) (lf 133056342933606)) (node (lf 97318524493969) (lf 14832787611) (lf 3482023) (lf 97318524493969)))) (node (node (node (lf 13490135177) (lf 4094074931) (lf 1585320401323098144) (lf 3383707)) (node (lf 14429905047) (lf 35738221912093) (lf 62129722695729) (lf 133051511095326)) (node (lf 35736342700049) (lf 13893214411) (lf 3522841) (lf 13825065027)) (node (lf 129204361732267) (lf 7852499029) (lf 3359055) (lf 129204361732267))) (node (node (lf 3154370571) (lf 1499191) (lf 1908965) (lf 85772107743256)) (node (lf 17044376608779) (lf 811075) (lf 133605898215603) (lf 11677466670)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 3162407) (lf 13825409102)) (node (lf 11611234445) (lf 1540278906820018198) (lf 3244381) (lf 11611234445))) (node (node (lf 5570207763) (lf 35737953558569) (lf 127008761233574) (lf 133051108442136)) (node (lf 85837127663781805736280076) (lf 12027736546106405347394) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 12282306727) (lf 62127843434573) (lf 3424567) (lf 15435874405)) (node (lf 62125695688749) (lf 66526426882073) (lf 3457383) (lf 62125695688749))) (node (node (lf 30238650343447) (lf 3959840811) (lf 7181459499) (lf 133051376877596)) (node (lf 10738720918) (lf 7047094345) (lf 3195139) (lf 126456320278586)) (node (lf 11879653543) (lf 63227757764691) (lf 3547567) (lf 15704457322)) (node (lf 32439284441139) (lf 14765670554) (lf 3277173) (lf 32439284441139))))) (node (node (node (node (lf 1368201) (lf 92487031301390908245950482) (lf 53332555702301) (lf 3424633)) (node (lf 47832446984211) (lf 103916399583387) (lf 129758144512170) (lf 102265185058846)) (node (lf 53328528793629) (lf 15638012103) (lf 3350935) (lf 548928)) (node (lf 15637815465) (lf 133605092925651) (lf 3293509) (lf 15637815465))) (node (node (lf 614411) (lf 4094074901) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 84628054252200188107210760) (lf 12685058205) (lf 1657386792259289136) (lf 524323)) (node (lf 88521357631633) (lf 1679437) (lf 3408159) (lf 917571)) (node (lf 128655344107691) (lf 14295916693) (lf 3211601) (lf 128655344107691))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 102815008792731) (lf 1876169) (lf 2007157) (lf 11677769774)) (node (lf 1876141) (lf 8707854109071898132620) (lf 3326251) (lf 128657222615126)) (node (lf 15906349229) (lf 972895731106496662) (lf 3473761) (lf 15906349229))) (node (node (lf 29139004497941) (lf 66524816023605) (lf 66528037642281) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 207815348928570) (lf 128655075131446)) (node (lf 15503581351) (lf 62127843434513) (lf 3440955) (lf 1876080)) (node (lf 62125695688721) (lf 119311441764505) (lf 3244397) (lf 62125695688721)))) (node (node (node (lf 1630375) (lf 133603213615283) (lf 14832738461) (lf 3539321)) (node (lf 118208171548823) (lf 103366643761306) (lf 62129722712141) (lf 117658348077086)) (node (lf 53328528793617) (lf 15638143177) (lf 3547567) (lf 827456)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3293511) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 12685058227) (lf 133056343867619) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 1441187618913452080) (lf 7852679219) (lf 15435874339)) (node (lf 88521290514576) (lf 7315529805) (lf 3522847) (lf 13825212494)) (node (lf 4094042157) (lf 16443482325) (lf 3293523) (lf 4094042157))) (node (node (lf 792721505079361672) (lf 100617327796375) (lf 128108608643271) (lf 117657945423896)) (node (lf 102265185861787) (lf 125358554317000) (lf 16443662549) (lf 11677859886)) (node (lf 56628540203047) (lf 114363102478534) (lf 3506479) (lf 827488)) (node (lf 96768768688294) (lf 1777753) (lf 3162467) (lf 96768768688294))) (node (node (lf 99516339658901) (lf 101717107875993) (lf 128108541542568) (lf 117658213859356)) (node (lf 2214846487) (lf 14430101703) (lf 1941725) (lf 12482773050)) (node (lf 3288670247) (lf 101553310987325458780586000) (lf 3350935) (lf 1876088)) (node (lf 62126769446953) (lf 119311374549144) (lf 3375473) (lf 62126769446953)))) (node (node (node (lf 11342585993) (lf 133053390684339) (lf 53332555800657) (lf 3244411)) (node (lf 12282224791) (lf 35738222026797) (lf 15906726061) (lf 126454441230366)) (node (lf 35736342732817) (lf 1663051) (lf 3326229) (lf 917568)) (node (lf 58827026554891) (lf 6241853525) (lf 3293515) (lf 58827026554891))) (node (node (lf 3154370577) (lf 12416622741) (lf 893029) (lf 9664593936)) (node (lf 7969822190145161560200) (lf 581699) (lf 7718199347) (lf 983075)) (node (lf 417827) (lf 14027432139) (lf 3260709) (lf 128656685744206)) (node (lf 7315234829) (lf 1540279456911474758) (lf 3473751) (lf 7315234829))) (node (node (lf 936845490254913672) (lf 100617260679318) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 51131384569877) (lf 56630687899719) (lf 66527500640313) (lf 12214337590)) (node (lf 100617059377319) (lf 13893189830) (lf 3309875) (lf 917600)) (node (lf 11745444006) (lf 66526963769431) (lf 3342691) (lf 11745444006))) (node (node (lf 1237015) (lf 4094124083) (lf 7315742795) (lf 126454307012636)) (node (lf 87971601793174) (lf 5436416071) (lf 134156258083004) (lf 12483035194)) (node (lf 7046832169) (lf 114912791199944) (lf 3473729) (lf 15436021862)) (node (lf 97318457409704) (lf 14832722075) (lf 3506545) (lf 97318457409704)))) (node (node (node (lf 13490266249) (lf 7852171315) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 963870386419859607) (lf 11658617006051033448476) (lf 62129454063665) (lf 10604183582)) (node (lf 53328528744465) (lf 129206509478091) (lf 3244315) (lf 14362001475)) (node (lf 129205167038635) (lf 7852433429) (lf 3440975) (lf 129205167038635))) (node (node (lf 5301854219) (lf 31339772698647) (lf 1941733) (lf 86871619387416)) (node (lf 32437673631771) (lf 696397) (lf 134156727894226) (lf 11677491246)) (node (lf 1417385) (lf 14832771277) (lf 3211559) (lf 14362083414)) (node (lf 15906218155) (lf 119311441748167) (lf 3318163) (lf 15906218155))) (node (node (lf 5570224147) (lf 35737953558553) (lf 1908841) (lf 10201530392)) (node (lf 103914654638235) (lf 12027736550504451858498) (lf 1693419987324829752) (lf 12214599734)) (node (lf 127005875314855) (lf 53331750412361) (lf 3473719) (lf 15436914790)) (node (lf 35737416622121) (lf 66526963769429) (lf 3506535) (lf 35737416622121))) (node (node (lf 47830836387863) (lf 3959840795) (lf 130307900334283) (lf 10469965852)) (node (lf 10671571094) (lf 7047159881) (lf 3227907) (lf 128655343566906)) (node (lf 12416524455) (lf 47834460741651) (lf 3178821) (lf 16241279088)) (node (lf 63225610018867) (lf 14765605018) (lf 3309941) (lf 63225610018867))))) (node (node (node (node (lf 1630345) (lf 92487031319405306755432466) (lf 1567303803253391388) (lf 3449251)) (node (lf 47832447049751) (lf 102816351084699) (lf 129758144315562) (lf 10603724830)) (node (lf 35736342749209) (lf 13490512009) (lf 3449251) (lf 13825065024)) (node (lf 12416524425) (lf 16309199059) (lf 3342661) (lf 12416524425))) (node (node (lf 24740957888523) (lf 7852236853) (lf 106994141370980030466244642) (lf 9664200720)) (node (lf 119309428007061) (lf 12684992669) (lf 1990771) (lf 13825064995)) (node (lf 88521357598865) (lf 6241755211) (lf 3440927) (lf 16241279043)) (node (lf 1417261) (lf 14832836821) (lf 3244369) (lf 1417261))) (node (node (lf 97317584773261) (lf 101717107957927) (lf 1612345848116297766) (lf 10201071640)) (node (lf 10671595675) (lf 1745101) (lf 66528306159701) (lf 15369355310)) (node (lf 1876149) (lf 1695823) (lf 3359023) (lf 14362214486)) (node (lf 1433647) (lf 118761685926038) (lf 3490145) (lf 1433647))) (node (node (lf 46731190542357) (lf 66524816023593) (lf 108807751456828358694338600) (lf 10469507100)) (node (lf 8117414155484147122316) (lf 14430052551) (lf 2007277) (lf 12214730806)) (node (lf 15503646887) (lf 62128917192781) (lf 3473723) (lf 16241279077)) (node (lf 35737416605713) (lf 119311441666201) (lf 3309933) (lf 35737416605713)))) (node (node (node (lf 108862792450184) (lf 133603213631667) (lf 1810589) (lf 3162491)) (node (lf 12282175639) (lf 102816283967642) (lf 62129722712109) (lf 10603986974)) (node (lf 53330676293663) (lf 14564270217) (lf 3211529) (lf 1876032)) (node (lf 1400875) (lf 5973385299) (lf 3342663) (lf 1400875))) (node (node (lf 112161729937549) (lf 12148170901) (lf 133056612303075) (lf 9664462864)) (node (lf 7969822190145161576596) (lf 1441187618913452064) (lf 64329148555347) (lf 15704342563)) (node (lf 88521156264080) (lf 5436448781) (lf 3178789) (lf 13825253454)) (node (lf 3288702989) (lf 9003002018649834406036) (lf 3342675) (lf 3288702989))) (node (node (lf 936836693155217544) (lf 101167352135846) (lf 127008828350631) (lf 10201333784)) (node (lf 1286173) (lf 1630279) (lf 16443662517) (lf 133052584837166)) (node (lf 10846928735012546469922) (lf 114363102478534) (lf 3522863) (lf 1876064)) (node (lf 96768768688294) (lf 53332287348821) (lf 3228003) (lf 96768768688294))) (node (node (lf 117108525703317) (lf 101717040857256) (lf 128108407095464) (lf 10469769244)) (node (lf 2080595991) (lf 15503843527) (lf 1941693) (lf 12482797626)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 3375425) (lf 128658296356966)) (node (lf 62126769446929) (lf 119311240331416) (lf 3441009) (lf 62126769446929)))) (node (node (node (lf 13490069641) (lf 1482805) (lf 53332287299617) (lf 3342715)) (node (lf 14429708439) (lf 35738222026781) (lf 130307900154029) (lf 128653464518686)) (node (lf 53328528777233) (lf 43435877294091) (lf 3424537) (lf 16241279040)) (node (lf 90068884532266470469812234) (lf 7852466261) (lf 3342667) (lf 90068884532266470469812234))) (node (node (lf 5301854225) (lf 16443187381) (lf 958565) (lf 133050571571216)) (node (lf 1269787) (lf 614467) (lf 134706483716307) (lf 100067235512366)) (node (lf 811043) (lf 14832738507) (lf 3309861) (lf 13825343566)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3490135) (lf 11879686315))) (node (node (lf 1812111379) (lf 1515577) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 85835946946058649289785356) (lf 56630687948871) (lf 1693419988130267224) (lf 12214362166)) (node (lf 11745435815) (lf 1712209) (lf 3326259) (lf 16241279072)) (node (lf 1450033) (lf 53332287348761) (lf 3359079) (lf 1450033))) (node (node (lf 17044108140563) (lf 4094124075) (lf 7315742763) (lf 128653330300956)) (node (lf 87971601793174) (lf 7047028807) (lf 3162371) (lf 12483076154)) (node (lf 7046897705) (lf 114912656949392) (lf 3506497) (lf 15704391786)) (node (lf 97318323159184) (lf 14161633435) (lf 3539313) (lf 97318323159184)))) (node (node (node (lf 92919001391241) (lf 4094107701) (lf 1585320401054597152) (lf 86871082516496)) (node (lf 1253401) (lf 12685107381) (lf 1657386792527921232) (lf 11677319203)) (node (lf 53330676293657) (lf 15772262603) (lf 3326235) (lf 786499)) (node (lf 129205167055019) (lf 14564368595) (lf 3457359) (lf 129205167055019))) (node (node (lf 5301985291) (lf 1396146674501828646) (lf 2007269) (lf 10200834072)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 134156727894194) (lf 113261375242286)) (node (lf 1482921) (lf 15906513101) (lf 3309863) (lf 14362124374)) (node (lf 12685025453) (lf 119311441748119) (lf 3375457) (lf 12685025453))) (node (node (lf 3422773267) (lf 66524816023607) (lf 66528037642343) (lf 86871887822876)) (node (lf 103914386186389) (lf 118211393167559) (lf 942187) (lf 12214640694)) (node (lf 15503532199) (lf 62127843434569) (lf 3506487) (lf 15704342629)) (node (lf 62125695688745) (lf 66526426865689) (lf 3539303) (lf 62125695688745))) (node (node (lf 47832447000599) (lf 11584825526706189451290) (lf 130307900137643) (lf 10603487262)) (node (lf 1318945) (lf 7047028745) (lf 3285391) (lf 12483166266)) (node (lf 15637749927) (lf 63227757748243) (lf 3195205) (lf 983152)) (node (lf 32439284424723) (lf 14094516378) (lf 3342709) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12423c1c3890785 0x7bc35d4785886a 0x78c313478783ca 0xd223c3c7870c42) (w 0xc24166478986c2 0x1e361ab83508f17 0x1e3e1aa830106a1 0x175a3c8c2cf0889)) (q (w 0x1e562b787938c36 0x15bc291c61b0a45 0x15223ccc0f10f2f 0x72c3cdc5d90c0e) (w 0x1d4422f87588f3b 0x1e861f186548f3f 0x186c2b747a388be 0x1d541f186588f4b))) (q (q (w 0xdc41a847a78efe 0x15e628685788f53 0x181c29347ab8566 0x1e843a847ad8bb2) (w 0x12dc1fc47a18eea 0x181c30247af8906 0x13643d9c5730f63 0x181430385ee8f6b)) (q (w 0x1ee618483ee8f6f 0xb323ddc42908a1 0x186c2a347bd87ce 0x1f0629186028f7f) (w 0x1f0e30286070b85 0x1f1e26d87c5883e 0x135a3e4c10f083d 0x148c2df47cb88be)))) (q (q (q (w 0x1f3e30d86028f9b 0x16fa3e8c7b10f95 0x1e4c30147d38c36 0x117c3e584450fab) (w 0x158e30d85628faf 0x4ec2c285bd0a6d 0x136c3d982b28fb3 0x1f7628485da8fb7)) (q (w 0x151a3efc4e907f1 0x1f3c2ac45478f4a 0x1f8619084828f4b 0xc841fc47e389ce) (w 0x13a43f184b70fcb 0x1f9e16783548fc7 0x11ba3f4c25704a1 0xbb41aa47eb82fe))) (q (q (w 0x1fbe1c483f88fdb 0x1fc63f1874509d2 0xb7c1e1830906a5 0x1e2a3f9c31b059a) (w 0x1fde1a987f5866a 0x1d14266843f0fe5 0x17b23f8c7f10fc6 0xe243f847f38c36)) (q (w 0xb323f8c7e30e8a 0xb321b8c37106e6 0x133421f831b05c6 0x59c37247f98fbe) (w 0x136c3b7825f08b2 0x170c28386050f96 0xc2c3198121083e 0xd5c19a82cd06e6))))) (q (q (q (q (w 0x1816262843f06a6 0x1ddc26687df0ff2 0x1fc43a9877b07aa 0x181630283548ff3) (w 0x16dc3e5850b0c15 0xb3c17783b50ede 0xde41ea84c50c0a 0x1ddc3bd87530ff2)) (q (w 0x14b2302c7f1099a 0x18042f2452d8a1a 0x4ec24885330fe3 0x12443f885808a67) (w 0x67c0ea4491857e 0x72a3fcc1610fe3 0xd5c1a947fb829a 0x1ffe3df85ec8ffb))) (q (q (w 0xaca400c20f0511 0xa5c33c480383c6 0x201e1678352900b 0x1812404c07504a1) (w 0x22407d46058fc6 0x18143f187129017 0x1f8e04883c88c0b 0x93a3fbc7f706a9)) (q (w 0x20360ae84590312 0x42e087810b0c5d 0xacc20f84d50949 0x13562b785bf0bda) (w 0x1542407c16508b1 0x26407e45518c22 0x204e12f823e9023 0x77e0ef84650941)))) (q (q (q (w 0x205618083090791 0x175e24f87f30bad 0x1ede26e87b70941 0x15ba40bc22b0421) (w 0x18042c048198ac6 0x20760b184529037 0x3ea40fc2a30dd9 0x9b40554821811a)) (q (w 0x20962e485c69047 0x20a620e88278aee 0x16822cfc5f30b3d 0x141c2ad45a18b92) (w 0x20ae3e6841c8ab7 0x161a414c8290561 0xbac1a6482d8a0a 0x102c18d83fc905f))) (q (q (w 0x1ef61f287bc9063 0x15622a5c5090a95 0x1e9412148338c36 0x20de3d984da906b) (w 0x90c41cc8330add 0x20f6285855e9077 0x16ca41fc52b0486 0x210629385b38c0e)) (q (w 0x186c2d848438772 0x149a423c603108b 0x14342a748498ab6 0x212e2d9859c8a9f) (w 0x1c2436d825f0e95 0x213e0b18254909b 0x1baa428c40b0599 0x214e36e86db07aa)))))) (q (q (q (q (q (w 0x14aa42ac8450b7d 0x97c3ac450b8a16 0x154a295c6dd0e16 0x13fe29a820709fe) (w 0xafa2a9c7410291 0x141429c48578afa 0x8843ec45058276 0x91c0ea4221857e)) (q (w 0xee229cc1990512 0x10fc25f47d98b62 0x3f242dc43910b3 0x67c243485d8196) (w 0x2186214848490bf 0x166a431c16303a5 0x219e2df88658c36 0x1122434c2eb06a5))) (q (q (w 0x16d2283c5070bb2 0x181c2ce486b8fba 0x21be0b1845890db 0x19d2438c16303a9) (w 0x1c02439c6fb052e 0x112243ac67b052e 0x8bc039487788be 0x10e421f84bc90f3)) (q (w 0x1a5405e867490f7 0xcd41bb487d8df6 0x21fe1a983550612 0x1b42440c5090be1) (w 0x121a441c6c107aa 0xdda0e2c1b9038a 0xd4a442c2c3058e 0x75c0e9488785de)))) (q (q (q (w 0x222e17683529113 0x9ba446c12301ed 0x3a447c13d0286 0xe0c166489185da) (w 0x22560c483129127 0xa2a44bc60309b9 0x74244cc22b0466 0x32c07c489b8332)) (q (w 0x227e30884f6913b 0x228609d80010a5e 0x13620cac193032a 0x131c26d48a388ba) (w 0x229e1f184da914b 0x1ca454c7a509b5 0x97c38948ab8756 0x13dc00048ad8ef6))) (q (q (w 0x2c1a944f789f2 0x90c3d284dc89f3 0x22c60db81a4915f 0x1972459c291055d) (w 0xaba45ac25d04be 0x97c35d48b79032 0x32c1fd48b98d6e 0x22f618d83549177)) (q (w 0x136a286c50d0ad1 0x98c453456984c6 0x22fe19087ec914f 0x112a460c07501f9) (w 0x10e421648c3829a 0x2316284855c885b 0x231e0c7848b0909 0xaca464c32106a9))))) (q (q (q (q (w 0x117c26e48cb84be 0x1fce3f9859a919b 0x74a284c5090ae9 0x67c0e848cf801a) (w 0x5ec0c1889091a3 0x142628485f091a7 0x97c34348d58566 0x2146204885091af)) (q (w 0xea426948d987f2 0x237641c824091b7 0x6fc0e848df855e 0x5ec0e848e18372) (w 0x176e46285da91c7 0x4ba462c3a30715 0x7cc0e948e586e6 0x16a630885a891cf))) (q (q (w 0x1642474c4c509b5 0x117426e45918c22 0x22ce459828a91d7 0x18d222ac2ef08a9) (w 0x78c476c6cd03c2 0x1e1c47648ef838e 0x23c642285ec91db 0x742479c78f0599)) (q (w 0x98c38c48f583ee 0x23e6170835291ef 0xf2247dc00901f9 0xfdc07e48fd85be) (w 0x24061c483fe91ff 0xd52481c6070bb1 0x20d426c490585d6 0x241e00683ca906b)))) (q (q (q (w 0xe9c16649098012 0x2436006834e9217 0x166a487c00d06a9 0x50c0fb459b8f9e) (w 0x244601c87068f9f 0x9c2489c2ed0795 0xf6c26d4915827a 0x11242ed8242922f)) (q (w 0x246626284d88bb7 0xafc000889f0af9 0x246e21084be913f 0xa3a48ec20f04a9) (w 0x10e4215491f841e 0x24861b5841e8857 0xf1a491c5c90be9 0xc7c1fe49258712))) (q (q (w 0x1ef43f149278816 0xfec1d684bc9253 0xc841a6492b870e 0x24be1eb841a925b) (w 0x24c61e58303078d 0x904499c8390565 0x24de01a8622926b 0x13fc09d49398d6e)) (q (w 0x24ee10e84ad09ff 0x24f627083890ef9 0x24fe0788841076d 0xfea4a0c7cd0835) (w 0x3c24a1c3ff066e 0x83c261494580fa 0xc2c1808458928f 0x252e19183f89293))))))) (q (q (q (q (q (q (w 0x253611884b909a5 0xa2a41bc837055d 0x131426b494f8196 0x254622884bd08ba) (w 0xee44a9c855083d 0xafc40d85a692ab 0x1f3420f436d86da 0xf8c3e284dc8b4f)) (q (w 0xf5c42147c588be 0xf2a40dc94500fa 0x238c0ea495785d6 0x2566249848291c7) (w 0x49c07d495b863a 0x171e49185c692bb 0x12fa491c31b0f51 0x31407c495f841e))) (q (q (w 0x3e24b1c68112c3 0x259e0928965818e 0xd224b4c08d12b9 0x16da4b5c41f10ce) (w 0x2124120483d907a 0x169e2d380f092db 0x3c24b7c361093d 0x25c604388439086)) (q (w 0x19824b9c35d083d 0x4243204975820a 0x1f6630d87d892ef 0x25e60ad826d04a5) (w 0xc24bdc5c7093d 0x25f602880550252 0x19022c3c587057d 0x28605080ff015e)))) (q (q (q (w 0x2dc064897501e1 0x25d60068452815f 0x10a44bfc4cd0979 0x260e04986409303) (w 0x117c22287d509b9 0x261e36486cd130b 0x11122acc7d30ab1 0x47c4aa45d78bae)) (q (w 0xd842eb47d380fe 0x17242db45d788be 0x262620483f88b6f 0x26264c4847d12fd) (w 0x15824c5c0ff01f1 0x2c1e345618af6 0xd5c1a6498d8786 0x127c2e38418931f))) (q (q (w 0x264e14381a09323 0xd843c487f3093d 0x265e2b08244932b 0x26244ccc4930599) (w 0xd8425149898d8e 0x93c00482509337 0x267e1b08990933b 0xed24d0c10f0d01)) (q (w 0xd8416b849f11e2 0x95c03a80a091e3 0x171426e83b7083e 0x17c42f986090b6a) (w 0xd441ab80a1893e 0x1b0444188f10d7e 0xb341c283a5073e 0x1b34368845f0926))))) (q (q (q (q (w 0x26241bc848b0d8e 0x132a2f8c6c30d92 0x109c3eb89870446 0xd4c2e985fd059e) (w 0xd9c15f85850b7a 0x1a7c35e835706d2 0x28436686c90d8a 0x220c22f88f10d7e)) (q (w 0x11c425386cd0da2 0xe941c683790916 0xb341c286c1073e 0x1b244c486c70672) (w 0x17ce1a986be8143 0x28636180a10be1 0x1a022f8c08701e1 0x18442be48f18196))) (q (q (w 0x17f22bec2bf0b9a 0xafc26585850b7a 0x268e22f8444930f 0xeda4d2c18104a5) (w 0x19024d3c5c30b66 0x43c08f86811042 0x264c1fe482181fe 0xce41a184970912)) (q (w 0xd0e2148387059a 0x114224bc581057d 0x264e22e858192ea 0x116a4d4c2ef08b5) (w 0x135a3f5c4510fd6 0xd0c25f84c51326 0x16c430d86030852 0xe243608883076a)))) (q (q (q (w 0xb3c368898906f2 0x1b1c05084290fd6 0x25dc34040a18d86 0x16162c282be8687) (w 0x12f22d8c31f07f1 0x150230dc4c50842 0x2362416c2bf105a 0x25de36382cd063e)) (q (w 0x135a4c4c1b10921 0x22e415749ab8f86 0x219e433841c935b 0x1f2a4d7c0870481) (w 0x1aea2cdc7890b36 0x22c07d49ad935a 0x1b244d186cc9363 0x22e413489829367))) (q (q (w 0x1ecc15749838d76 0x4644b549b589ba 0x37c16b83610cc2 0x13d435d83150d7e) (w 0xebc1fc83fb0fca 0x1b2405086cd0812 0x25dc36086c31106 0x17624dbc977099a)) (q (w 0x1b344d9878910da 0xc5435f82d70bb3 0xfe43f284210d86 0x26dc1d483a7097a) (w 0x1b444bb86c90d82 0x1a0408485a690db 0xb3c1e58075012e 0x190418a80b70bb2)))))) (q (q (q (q (q (w 0xe9c3de83f907f6 0x1afc4c68361079a 0x1b0c36882c70d8e 0x12f4210897710da) (w 0x10243f249b78d9a 0x26324dbc977136e 0x25dc43689b70752 0x25de16b878890db)) (q (w 0x21b24dbc2eb0785 0xc7c16649819302 0x10a424186c71302 0xed2436c0a110da) (w 0x9a441b4981908e 0x26ee12e82b29373 0x1262269c43f09a5 0x10ec2364499887a))) (q (q (w 0x11ae21d846a88db 0x236a237c43b08dd 0x10fc4a648db887e 0x132e21b84ca929b) (w 0xc6216ec2b505b9 0x4cc0cb4319856e 0x119e2198466832f 0x812103c135040d)) (q (w 0x4c40a74205826a 0xe0615c8380829f 0x5420a9c13102a5 0xad416d41518262) (w 0xb6615a82d885b7 0x109a212c1370849 0x23c4bc4427826e 0x24ee21b893a92f3)))) (q (q (q (w 0x1f4a0cac1330329 0x140400047d387ae 0x140e28180008a03 0x227dc4fb0001) (w 0x14bc09d400189fa 0x14be298813a89fb 0x4ea298c5350275 0x15fc15f413b8a6e)) (q (w 0xafe2c182be8a6b 0x1392199c5990665 0x185c27245378c2a 0x139630784e48aff) (w 0xcca290c6190a41 0x181c28b43338c32 0x14662e485188a2f 0x173228dc57b0a35))) (q (q (w 0x18442c4457b8c22 0x14ee308853a8b07 0x13922a1c6110a85 0x184c27d44e58c22) (w 0x14be309852e89f7 0x173a29ac6130a69 0x180400045898c02 0x125e30084968003)) (q (w 0x14c22ccc5eb0ba1 0x17ac15f45318bd6 0x16362de858c857f 0x16b22cac5bd0b29) (w 0x16f428045ad8b7a 0x16162de85848a03 0x147a28ac56d0a29 0x15b42a0451f8ada))))) (q (q (q (q (w 0x15162b685448a83 0x140a2abc56d0aad 0xaec21245038ada 0x109e15d8426884b) (w 0x109a212c4310849 0x10e421744278862 0x10c61d1894c885f 0x24ea2b6c33f0931)) (q (w 0x42440d45bd826a 0xf641e885848b93 0x173e4c087ca8b9b 0x68a2e8c297055d) (w 0x17ae147828b0372 0xac4300c5090945 0x183e28085548c0f 0x184626d8847076d))) (q (q (w 0xa2a309c31b06a1 0x20c2814615818a 0x186644084a28c2f 0x11ba40dc16704a5) (w 0x25c07d48478312 0x25360eb82b09277 0x260615987b309b9 0x11744dec14b08b1)) (q (w 0x246a4e0c2cf137f 0xde41fd491b83f2 0x271603e893e9387 0x18424e3c2f10795) (w 0x264340461180fe 0x127c3f983489393 0x273607886809397 0xeda4e7c0750791)))) (q (q (q (w 0x98c30849d180fe 0x274e04a80fa8c23 0x1a044eac0cb07f9 0x27663f383b493af) (w 0xd424edc3831319 0x17342e949dd87ee 0x278605b83fa93bf 0x278e1bc831507f1)) (q (w 0x12924f2c0b70be1 0xf2a4f3c2b30a12 0xb743c449e9859e 0x11740a5845293d7) (w 0x27be04683c693db 0x104e20884130599 0x9424f8c11f055d 0x59c22d49f384d6))) (q (q (w 0x27de16e834893eb 0x1f8a4fcc1d70565 0x208435d47e385e2 0x27f6214848293f7) (w 0x27fe26e82230995 0x280626683850979 0x12fa4ffc9ff09ad 0x28161058a03899e)) (q (w 0x281e2c3803d0a05 0x282619583270691 0x282e1a480250a05 0xed41dc805d0701) (w 0xe0450585ae941b 0x283e1da83b900ba 0x21b2508c3390645 0x284e36382cd070e)))))))) (q (q (q (q (q (q (q (w 0x101a50ac1190d75 0x263250bc4970b76 0x1b1c1fc831f0f7a 0x286e04883ca9433) (w 0x9418c4a1d85e2 0xcec0274a1f8692 0x25c04883429443 0x288e04d89c68687)) (q (w 0x273603a808d1399 0x127c25283311311 0x11c4366898988be 0x289636886bd0d8a) (w 0x178a513c3891319 0xba405045e38a0a 0x106a050c3f113fa 0xf12514c2af104e))) (q (q (w 0xb944284a2b8122 0x286636383c31432 0x25ac04182d1140d 0x100c20281050b4e) (w 0x32406586610d02 0xfe41fd8315016e 0x1a7c35e86c50802 0x4c0b3800e945b)) (q (w 0x17c431080750d6e 0x32c3408037015e 0x1162517c3fb016e 0x28c626b845d02ce) (w 0xfd4146848113e9 0x28d60b382549467 0x28cc1ff8487050e 0x1982519c4ed09e2)))) (q (q (q (w 0xfec51780c90232 0x12ac03a83b6945f 0x138435c8a311466 0x204a519c4df0d96) (w 0x1374256845d137a 0x26f635b88b909b6 0x14b435d8a2f1466 0x16fc42285cb0ac2)) (q (w 0x28b420c85c30f62 0x1b341b084e10d72 0xfe41748850945f 0x28bc1678789062a) (w 0x28b420c85bf10ca 0xd8427086b90d8e 0x32c07b4a2f8d9a 0x1d407f86811467))) (q (q (w 0x20941db841f0f92 0x180c3058845146f 0x25e423784589473 0x28ee1c582c302ce) (w 0x1aea51bc5b7146d 0x1b4451d89bd937a 0x10044eb4a3b8d9e 0x1e2420c87c9062a)) (q (w 0x16d42d9859f0b86 0x157c51d82cf076a 0x28bc1bc8a39146e 0x1b0444186cd06c2) (w 0x138435c86bb0da2 0xa419949d78d9e 0xa7427b8405062e 0xedc2b5858500f2))))) (q (q (q (q (w 0x118c27e85310276 0x6b40f6849b0956 0x136c26e88a5044e 0x21143d882af0566) (w 0x16fc2e085c30af2 0x47c134841f0b96 0xd8435d89d70c82 0x1a7c35e86c50d9a)) (q (w 0x138444186c10da2 0x12ac3e540298d9e 0x170c42287b1076a 0x1f744d940798b7e) (w 0xed42e785b50952 0x1e420c8a2d06f2 0x1b2416b86cd06c2 0x220c36086d10052))) (q (q (w 0xa636784e10d72 0x134a03cca0b0b2d 0x227434043178462 0x2174340433381fe) (w 0x1a0224dc075010e 0xde41fd80cb015e 0x14b4422849b076e 0x116a24dc5cb0b7e)) (q (w 0x275e0b385c185d2 0x52c4cb4a2d8852 0x21c4a8845b0c1a 0x251c0fc86b705d2) (w 0x2546214886d0986 0x12f41188a2d0421 0x265e214886d0986 0x114c12982e9108d)))) (q (q (q (w 0x59c04a884788b6 0xed416789f4945b 0x1a043e485bf108a 0x10a444186c1145a) (w 0x23ec22d49f586f2 0xc7c1fb8a1305d2 0x12540d04a2f8852 0x10a451789fd0912)) (q (w 0x21c4d34a2f932e 0x1adc51786810f92 0x1b044cb837913ea 0x23c24cbc6bb1106) (w 0x1372478c3fb12a2 0x27d451c88b91326 0x1aec4cb88f106f2 0x1b0436886cd06c2))) (q (q (w 0x23c601484291106 0x254621484e90979 0x122c22e899f0d99 0xfc405089fd0f76) (w 0x220c478840112a2 0x59c48e40a18052 0x169c24d80750d6e 0x4143668361083e)) (q (w 0x32406586610d02 0x138c35c83fb016e 0xa444186c10d96 0x23ac22c48f18142) (w 0x93c00588eb84ae 0x265e1078167123a 0x126c3e48333083d 0xd8451c89970d6e)))))) (q (q (q (q (q (w 0x1b0436886cd0d76 0x1b2c27186b91106 0xa447883790142 0x4144a085f08667) (w 0x126e05b80cb0d02 0x1adc24d832307fd 0xd1c27484c1041e 0x1ae401488830d82)) (q (w 0x1984205840109c6 0x2843658333081e 0x1304279828a8937 0x2506278828a91e3) (w 0x269c20d499f841e 0x23b647682b2934f 0x3fc09386bb1172 0x21c320868101ee))) (q (q (w 0x21141db807500fe 0x10642e585bf0af2 0x267c35b86cd06c2 0x100424d837907e6) (w 0x1b2c27186b90666 0x220c36086d10142 0x186c2cd40a18052 0xfe418a86cd0bb2)) (q (w 0x28436482d70d92 0x1b4436088830052 0xed41c987ca8667 0x219442287b1141e) (w 0xd8420c85bf0b86 0x324145449b85ae 0x100424d86cc8b37 0x28436483330bb3)))) (q (q (q (w 0x1b044418029094e 0xcce35e869f0da2 0xff418a89770d99 0x174c2ca8a1e8c37) (w 0xd8424d84271412 0x1a7c35e86cd1366 0x16d43ee859f094e 0x1b2416b8379076a)) (q (w 0x16d42cf861a8937 0x100c1ae8a068b2b 0x20c20d841f1412 0x198434080af020a) (w 0x1ae42ca80c90196 0x1af4362849b09c6 0x167c2dc852d0d3e 0xed42d985c30b6a))) (q (q (w 0x1b4436482d706f2 0x28444183330052 0x28436485d90d82 0x1a7c35e8029094e) (w 0xa644186c10da2 0x169c16780750795 0x1984340810512d6 0x2dc06480cb062a)) (q (w 0x94a050c3fb07f2 0x26f404d816711d6 0x172c2e185610f62 0xbc435d8821083e) (w 0xcce29d814e815f 0x132412f84fd088e 0x13740f681b10952 0x1ec4252849f0f96))))) (q (q (q (q (w 0x17142e187931102 0x27ec35d841f0b7e 0x1b1405786c908be 0x1b341b086d10d3e) (w 0x107224dc0290d9e 0x21942e285ed144a 0xf1416783490b3e 0x198434081050122)) (q (w 0x32406583150d92 0xd841fd83f91432 0xbc41e445958d9a 0xa3411682128bb3) (w 0xb9c1e4461b851e 0x1b1c24982cd1043 0x1b3c26f86cb079a 0x24a417382cc91d7))) (q (q (w 0x10b44758483063e 0x16541c180910bb2 0xf841ee83e30c82 0x1ae4365849b079a) (w 0x1b1c36784e109be 0x1a0224dc0290da2 0x1b341b080970b4e 0xc0c1e580750686)) (q (w 0xf3427186cb10da 0xd843664595816e 0xe2451383cd0142 0x289c1fd85950d72) (w 0x286014849b0712 0x17fc3c282bd13fd 0x5c411185050bd2 0x12943e584dd0362)))) (q (q (q (w 0x17142e188810f62 0x6c622f84191322 0x41424dc82b01e1 0x1d40468681017a) (w 0xf341f183c70c82 0x198436683610362 0xe244a8840f0d92 0x138427186cf0d96)) (q (w 0x1656200869f0d8a 0x1b242d389c91379 0xabc05187c501a2 0xf9c03a89830c82) (w 0x27ec1e183cb0d76 0x1f2a2f4c6cd06c2 0xb944d986c90952 0x1e4c3d885e9059e))) (q (q (w 0x170c2bc851b0ac2 0xd8420c85cb0b7e 0xb9c51545e98d9a 0x17a41e683e30c82) (w 0x120c057842c8bd3 0x1b3c26f86cb09da 0x24a2057c6cd06c2 0xf8c32082e70d8e)) (q (w 0x19842f483f1015e 0x1b3c428840b081e 0xa405084010d8e 0x98c12040af8da2) (w 0x17a60fc820f0d6e 0x17a4415c4e90981 0x106432085cb0ac2 0xf2c1e683e700ea))))))) (q (q (q (q (q (q (w 0xb9c1b084010786 0x2bc1c486cd10a2 0x1b1c05085950d72 0x27fa014c0290da2) (w 0x83425f40a18f62 0xb3c22840af899e 0xde41da43c388ba 0xc8c1fe43e7908a)) (q (w 0x17a61c5894a8b2b 0x93a014c0290d85 0x1cc05a486d841e 0x254628285fe91d7) (w 0x215a4c1c257055d 0x128a2c8ca1f0b22 0x49407c47f38fe6 0x94c11582149323))) (q (q (w 0x2540b3899f84aa 0x272612b82b2937b 0x17624fac39f0fe9 0x27842f84a078136) (w 0x1e2a50cc37913c3 0xfe23c5c3a7067a 0xc7c4ac4a2b8716 0x28be109828892b3)) (q (w 0x28de084807d12a9 0xa2251cc01f0165 0x107251dc20f033a 0x1ec0784a3d8b8e) (w 0x206e047881a947f 0xa2a520c33d0599 0x15f42134a43841e 0x2916015804c8afb)))) (q (q (q (w 0x46408789630cc1 0x83c4ce496381fe 0x109c2bd84fc948f 0x292619083508af7) (w 0x3ea525c2eb08a1 0x3fc08486810686 0x29361cf87e48687 0x682527c31b1455)) (q (w 0xe8c3f24a51837a 0xf5c4e843ad875a 0x293e1638a4e93a3 0x2c2529c3211209) (w 0x128a52ac00b000e 0x104c1fe4a578b8e 0x296e16d83b494b3 0x2762526c3a71499))) (q (q (w 0x13d24ecc7e506f2 0x294c35f4a5d8862 0x27ec51e4a538052 0x1b24366845f093e) (w 0x120c52483570916 0x1b0c1908a53085a 0x27ee01486bf0da2 0xc843f289dd07f9)) (q (w 0xa452486be947b 0x276619089d894bf 0x29864ec878f10a1 0x16fc42283210d8e) (w 0xa435f83570832 0x27ec44186c114be 0xa42f949fb8d86 0x1f0e3e1841a8be7))))) (q (q (q (q (w 0x1b2a52fc5350b15 0x1b3c4fd8a6389be 0x7a40f6850493f7 0x1e36190878c94cb) (w 0x1aea258c4b10481 0xcdc48549a19342 0x1eec185834c866f 0xc844ac8a1305c2)) (q (w 0x117422c434d8852 0x204c4df84dc9427 0x7e410786b71172 0x28c445c49bf8d76) (w 0x28c626084c509b6 0x299e3c388b90565 0xb344a4837302ce 0x28c41c38355066a))) (q (q (w 0x15e436385f3137e 0x170c3d885cb0ac2 0x138c35c86bb12c6 0xa435f834d0d96) (w 0x17ce01486bf05de 0x1064518c357110d 0x1b0c01486bf0be6 0x17ce4fd86d10d9a)) (q (w 0xc84167898f0361 0x108421589b308e2 0x1ec43e584c5097a 0x1b142df85c30f26) (w 0x1b2436684a70d3e 0x289c18d87bc931f 0xd0c1ab864106a2 0x1b1c4c7841b0832)))) (q (q (q (w 0xd0e01486bf0712 0xcca4b1c9630d75 0x5c422384fd047a 0x127c2528473091e) (w 0x117c34f86c50362 0xed411182cf0ffa 0xde43e584dd076e 0x21143c988810f62)) (q (w 0x16fc2e285c3131e 0x117c25380290d7e 0x1b2a0d8c6cd0d92 0xd4435c832109c6) (w 0x106c20c835712c6 0x1b0401486bf0362 0x1b0c36885f30686 0xc743d441b193f6))) (q (q (w 0xf3451388828447 0x6c64fd86c30362 0xfa211ec7ab0b95 0x842199c2c1058e) (w 0x2244ae4343845a 0x1a7e14889ac8be7 0x107a362c5850bf9 0x258e24f87a98b8e)) (q (w 0x1ff24c7c3d5083d 0xbbc1aa49ad859e 0x16fc42289d89367 0x28f41ab86c3083e) (w 0xa435f81b10802 0x27ee3fe85a693b3 0x1162534c1671351 0x29b60b38a6b85de)))))) (q (q (q (q (q (w 0x29be228830d0fd5 0xb324d5c9ab083d 0x1b1c4848383117a 0x116c434830b05d6) (w 0xbac529842f1496 0x2762434c0290d7e 0x21a436086c31106 0x2772434c6cf14c6)) (q (w 0x122c4bd4a5386ae 0xc841ab8483083e 0x1b3422f8a63147a 0x1b0c01486bf0da2) (w 0x1b2421681b10802 0xb324bdc6cf10d2 0x14b44e64a71867e 0xb342fb80b7102a))) (q (q (w 0xc844ac8a2507fa 0x1afc20086c7147a 0x276c3208a630052 0x1b4444183e107c6) (w 0x21a421686c90d9e 0xe543618415079a 0x169a20ac1b112f6 0x27ec340486986ae)) (q (w 0xbac4ab8075012e 0x1f04453497b816e 0x26c34086b701e2 0xb7c1e5809700ea) (w 0x280425e83ef098a 0x1ef4320897b0856 0x1f94368831b016e 0xe241e683f907f6)))) (q (q (q (w 0x100436186c7144e 0xa435f84150362 0x20c44ee83f88c83 0x23e4166497b8636) (w 0x6c420086c712f6 0x1afa4bdc0290d7e 0x1a7a4e6c029110e 0x1ae419f84f5132e)) (q (w 0x1a7e1a686cb09c6 0xfe4260834b137d 0x265c1b98a66937f 0x1a7c4df8387059a) (w 0x15843d884e30d72 0x107c2e585c30af2 0x1b0c36389cd06ae 0x1b4436581b10802))) (q (q (w 0x10541a686cd0d76 0x22e234fc0290d7e 0x138c26d86b9132e 0xd5c20f85c30f62) (w 0x1a7c26284cd12f6 0xd3436586c30da2 0x220c01486bf082a 0xd4a1a6c6410d86)) (q (w 0x171c252469f85c6 0x1e1c2e3c36b1242 0xdcc34f46b98c42 0x248c45cc2cd0d97) (w 0x22e24bdc6c7070e 0xfe425e831b099a 0x1b3422f86b912f6 0x1b1c4ec842b0da2))))) (q (q (q (q (w 0x10540d884010d86 0xd3436480290d7e 0x190444186410d82 0x48435d40298d86) (w 0x117c25241b18c42 0x19844b389a0869b 0x6c43618029142a 0x1e0a014c0290d86)) (q (w 0x1d442e41b185be 0xdac52b892085bf 0x188619d802e882b 0x19060e981650855) (w 0x25c07e46b9833e 0x1b1e19089b28d7f 0x1b9c2ec834d0dc5 0x107c1e686eb10a6))) (q (q (w 0x15d444086d906c6 0x1b2636e8577104a 0x21fc2ec88531241 0x1bac22f86e305de) (w 0xf22366c6230dba 0x1b3425246d185da 0x20942ba888106d6 0x188c36486dd0aee)) (q (w 0x1b2615881270dce 0x108425784bd0dd1 0xed422284c506f2 0x1bac429845f0f96) (w 0xbbc17686e30db6 0x1e4c4228353059e 0x1b9c2b987b10ade 0x78c0e986b6895f)))) (q (q (q (w 0x116437146cd83ae 0x2204252845d08be 0x1bac429841f0b8a 0xd84373487f8dba) (w 0x9a411e841e9107 0xcbc1cc82209173 0x36c06c8171035e 0x36e0f286e681b3)) (q (w 0xa3a0b8c2690dd5 0x7bc37341af833e 0xcbe00481d28443 0x36e0eb80db0d6e) (w 0xcac29a850f0021 0x106c17d839302f2 0x137426d80a5083e 0x1ec428b8825076e))) (q (q (w 0x15bc2b98577108a 0x1b5c37582690566 0x1b6c1eb811f0dbe 0x25c03a86dd02f3) (w 0xe6636a80890c86 0x1ade36a86cd0dcd 0xaba1ccc3990012 0x190c07f857902e2)) (q (w 0x198c3698297024e 0xe6407d86d5024a 0xf8c37546cd8c46 0x12bc36c497b883e) (w 0x1bac13482af1106 0x49c321897b06ae 0x1b4c14b80ff0dba 0x3ec36a81250cc6))))))))) (q (q (q (q (q (q (q (q (w 0x1b342e586230732 0x220c36c43998196 0x1b3611e8920895f 0x4bc14b82210d91) (w 0x32c06386d30cc6 0x8861cc804501e6 0x1bac37382690d99 0x1b6c1eb839901b6)) (q (w 0x3ec0448643012e 0x1b8a06dc6d50442 0x36c36e4221919a 0x46e08d86d481b7) (w 0x3ec08d80890c85 0x36e1cc80db01fe 0x7bc005800910fd 0x3e407f836b0daa))) (q (q (w 0x1b9c06d80fd012e 0x46c35b81788237 0x25c00486d500ea 0x36c07e80890c86) (w 0x10436c40db8dba 0xf8c1348a288237 0x2fc060850282f3 0x7640ee84fc8733)) (q (w 0x1b2624081d48d6f 0x4ea366c16508b6 0xa3a43fc1d903ba 0x14124bdc28d045a) (w 0x324146499784ce 0xea41cf84bc9343 0x26fe0ac84589367 0xa324e6c0ef12a9)))) (q (q (q (w 0x10a44d949d9833e 0x27ee42a87c893b7 0x75250ac00d03a9 0x114a458c1d31162) (w 0x100420d4a2582b2 0x225e42288969453 0x111a4a8c9510995 0xb0c1f647958f2a)) (q (w 0x1b144ff43eb87d6 0x1b16370814887db 0x26060f1845f1301 0x1f5626e87d50891) (w 0x5640e749ff88be 0x295e17082cc947b 0x298e10e85fd0995 0xd6c1a48329093d))) (q (q (w 0x1e4c2f685dd0b42 0x299e0a581d48653 0xfea1a7c2ed069d 0x8c41094a7390a2) (w 0x29de00483c894eb 0x116c22e814b115d 0xe9c1fd4a7988a2 0x20ec1594a7b859a)) (q (w 0xff41d08a409077 0xd541a8830107fe 0x12f411882109483 0x27d41e44a7d8986) (w 0x244c1aa89f586a6 0x1ec426c4a7f85da 0x2a0e1c484c29503 0xe2425e82310985))))) (q (q (q (q (w 0x2a160d488a08463 0xe2411882110985 0x29ee4a18a7a950f 0xacc544c1d703a1) (w 0x2a360b088b09517 0x29fa547c16304a5 0x97441d4a91812e 0xa5c08a82b09077)) (q (w 0x244c1cf83c89527 0x29442414a9585da 0x1e941204a518912 0x2a5e175845a8f4b) (w 0x1222172c2e50599 0x150c27e4a998642 0xad452f82d88a87 0xcf619e837694bf))) (q (q (w 0x8fa54dc54f0395 0x292c3ae42018402 0x26ea54ec4390876 0x27d44ab49bb83c6) (w 0x72a4fac2eb120a 0xbac22c4a9f8a8e 0xc3418283c89543 0x15bc419823e9547)) (q (w 0x2a9e2168a50954b 0x2aa6063840f07f9 0x1f2a555c00b08b5 0x2541294aad898a) (w 0x2ac61d0838a955f 0x29ca559c14d0ea1 0x20da55ac2cd070e 0xa1c12a4ab7898a)))) (q (q (q (w 0x1cdc01c86349573 0xe4020861e9577 0x1a2c01a862a957b 0xd942524abd957a) (w 0x258e1b08962957f 0x1b72560c0410d1d 0x21c1db4ab39566 0x1a1c08686269587)) (q (w 0x1043494ac58e16 0x1a2c05e866a958f 0x78c3834ac98de2 0x25dc283859c9597) (w 0x104343450785ae 0x1fcc3c44acd8e0e 0x122424283150916 0x1da40a447f386c2))) (q (q (w 0x2b4637c8148959f 0x14e2569c6930291 0x6640a445398542 0x52256bc70f15ab) (w 0x23c12a4ad98e1e 0x2a407d4adb82c2 0x1f0c26d40a993de 0x27be470828c8f87)) (q (w 0x5f4115824704dd 0x2b76177800e848f 0x1c2256fc42908b5 0x114a570c71105ae) (w 0x8cc1444ae38852 0x6040be81ce95cb 0x2ba63c9844695cf 0x22c2575c2a1145d)))))) (q (q (q (q (q (w 0x1212576c1d50336 0x2bc60cd8aef892a 0x2b924f7c19913dd 0xdac39b4ae58456) (w 0x22c0544af386c6 0x2bd60b081d28153 0x2bde33e83e30c75 0x1f1257cc7dd0891)) (q (w 0xb9c1f74afb86d6 0x47608e8afa95fb 0xc8a57dc28703a9 0x1afa57fc3ff1286) (w 0x58412a4b018196 0x2c16065828c9607 0xc2583c2d70db1 0x2c2602680550682))) (q (q (w 0x6405988ab0155 0x55c0e948ab8112 0x2c360b281d49617 0x1222587c45d08a5) (w 0x243f84b11833e 0x2c560b281d29627 0x7cc58bc1570399 0x2c6e55282ac9633)) (q (w 0x128258ec3610839 0x2c860f18b1f88be 0x212e1da884b0691 0x1eaa4d0c2a31341) (w 0x3241fd4b2383ae 0xc3418187ba964b 0xc7424989fc964f 0xb341c3897e863b)))) (q (q (q (w 0x1a4c170831d1653 0xc7c59442e18852 0xc76214869305d2 0x1a4c4cc84291401) (w 0xfb2594c31d13fa 0x180c24f835f06b6 0xed42da88451102 0xe94058863d07b6)) (q (w 0x11bc25e818906f2 0xe344ed84cd0d32 0x1174003800b1332 0x1a4c594868d0b02) (w 0x10a425386910d12 0x1a74170868b059e 0xb8618e89fd0916 0xb8218ec3db0c21))) (q (q (w 0x5940d042e185d2 0x11ba308c4bf041a 0x133c30849998582 0xb84214845b0286) (w 0x12941b5868e8c23 0x7940e587bf0bda 0xc2c18880510c3e 0x66c340869908de)) (q (w 0x184456981b70376 0x5fc0a5845d031e 0xb843dd842908b6 0xf7c2ff84ca8c23) (w 0x137426c81db0a0a 0x220430184a103be 0x98c11f855d1066 0x19fc00480b10c7a))))) (q (q (q (q (w 0x1a0c22d814b0d22 0x76c0b2868083b7 0x7e4105822b045e 0xc4410b84cf097e) (w 0x1a642378a6f15a6 0x129c34984950d3a 0x1eec22d817f08ba 0x1844242848b05c2)) (q (w 0xf6c32241db8852 0xf6c32141df8e06 0xc2c237422b8dd6 0xf7e0b0800e85c3) (w 0x18461ea83db0c9d 0x184432e83d70eb1 0x1cf41f1864c8d03 0x2cae1f1863c9653))) (q (q (w 0x2cb63408b290e95 0x1a6a597c215049d 0x5fc0e941db83b6 0x40451f4b31830a) (w 0x187c090868e947f 0x24e4341410b8216 0x2cce03680b49273 0xeae1d5806d07dd)) (q (w 0x20a614b81191051 0x2b122b6c1c30ad9 0x1844594410b8216 0x298e2568a628c23) (w 0x28da562c09b1605 0x4fc4554a3787ae 0x5e608f81789157 0x267a581c1bd0931)))) (q (q (q (w 0x10041fd4b2982c2 0x1eec2148974966b 0x29061908a4092eb 0x74a59bc2d70891) (w 0x44c3334b398296 0x114c2e0846e9677 0x2cfe04580f6967b 0x119a5a0c53d029d)) (q (w 0x58455745e38bc6 0x18bc1b2872c9687 0x2d16190878e86cb 0x2d1e3b9845f0f01) (w 0x2d263b7845f0ef5 0xf1a5a5c76d0291 0x24c1284b4d8746 0x2a062628a80969f))) (q (q (w 0x5225a8c4390291 0x14c42b54b538412 0x8ae11586da8ad7 0x12f25aac45f09b1) (w 0x2e42814b578712 0x5944444b598176 0x2d7606483fc96b7 0x9424cecb531339)) (q (w 0x2d7e004815b16a6 0x242a5b0ca650b0d 0x242e1e383cb0606 0x2d8e21582f108b1) (w 0x2d025b2c48b0941 0x61459e4b418a5e 0x2da60aa81d296cf 0x2d4a59ac3791669))))))) (q (q (q (q (q (q (w 0x2dae128825302ba 0x283a5b6c2d70d15 0x1fc4574a0f85ae 0x2d425b7c26307b6) (w 0xa2a5b8cae515ce 0x1d840a44b73853e 0x2dde398814896eb 0x2de6399814d0db1)) (q (w 0x111a3cdc79b088d 0x106c3ab479d8f3a 0xe439c4b7b89be 0x137c37e4b7d8c6e) (w 0x1ec3264b7f89c2 0x5342ed4b81810e 0x1a1403e86f28bb7 0x1f436d4b838c8a))) (q (q (w 0x5225c0cb810c86 0x1d740a44b858e9e 0x1bac0a687748ebb 0x250c48583fa970f) (w 0xc343c14b898712 0xc243c14305860a 0xcdc51343018602 0xe241fd8901060a)) (q (w 0x2e2e0438242866f 0x2a160e580231509 0x26cc57ecafd0795 0x2a1c513809b0f7a) (w 0x2e36541874f050e 0x109a3efc7df0979 0x268c3e5835b13be 0x167c3ee87b10692)))) (q (q (q (w 0x1cf42b3856505ae 0xc540c78b8d04fe 0x1f7c4ac84850e5a 0x1c7c27187530c0a) (w 0x130c0fc84a70e9a 0x12f427380b7098a 0x94a3efc7550eb2 0x14ac0a589df811e)) (q (w 0x1364224861104ae 0x1d643d889030f96 0x2e3e22087550f3e 0x69c5c8c9791709) (w 0x14ac13282670276 0x268c3c9860309b2 0x18442e685d3084e 0x1d64355874d0e3e))) (q (q (w 0x133c220879f0e16 0x2e3c2ce834906b6 0x1cb439e82d7098a 0x138c3028755062a) (w 0x12825c9c4e10eae 0xa4c14a8a650f0a 0x17542c487df0bca 0xde4210842707f6)) (q (w 0xd6c5c985cf0fae 0x2e3c2ce85ef0692 0x1d64355874d062a 0x11043aa879f0e16) (w 0x1cf416b84e9098a 0x1d5c27186050e5a 0x53401445cf89c2 0x52c04d81d50dba))))) (q (q (q (q (w 0xb3c3c983cb088e 0x1d6426b87d70c06 0x131422087550f3e 0x120421085cf0712) (w 0x1d4c27384e90f5e 0x1796270875709c6 0xf342f28b8d0909 0x173c1c483fb131a)) (q (w 0x139c27487af063e 0x138c3a984e10eae 0x26c4f489848b9f 0x8b4327821104d2) (w 0x11f418f84f50f7a 0x1d54385874f07ea 0x25c06643f58842 0xfe4205840f1216))) (q (q (w 0xfd63a7898d07ea 0x1b7429587a509b9 0xfd45c480750136 0x1d4c3ac82730e9e) (w 0x11043aa879f09c6 0xe2426081f916ae 0xfd62e784e10eae 0xe241fa83cd1319)) (q (w 0x1b721fac4e10eae 0x20c0a58161048a 0xf4361850303aa 0xd942f9868f0082) (w 0x15842d085870692 0x268c2ef85dd0652 0xc84240872d05ae 0x1aac3a6871f062a)))) (q (q (q (w 0x1d543cf84e30ea6 0x7e425e84210882 0x173c27087570982 0x1cf41ec83d10c22) (w 0x22da2f2c75907ea 0x2c413f80ff04ae 0x63c14b8089015a 0x121c33780cd10f2)) (q (w 0x102420780b70036 0xfe41ff88d909da 0x1d4c139874f0bca 0x13040fc870b09c6) (w 0xf342e784e10eae 0x17961fa87590c22 0x52c12b8aaf0a55 0x1f743d8844709ba))) (q (q (w 0xa5c13f85670aca 0x121c33780cd031e 0xffc276840f016e 0x1c2c3ac827307f2) (w 0x12f421087550f3e 0x13843ab84c103f2 0x138c3a985e50b9e 0xe4c1f645658882)) (q (w 0x180c1a483b506be 0x1e4c19485a10b6e 0xb5c4d187d70bba 0x159418a83210e5a) (w 0x1c7c25e84210bca 0x13843ab87590e9a 0x1d543cf84e30ea6 0xfd439e85cf0882)))))) (q (q (q (q (q (w 0x94c047864e86bf 0x52c12b852b04d2 0x1f74301844909ba 0x1d641da85b5108a) (w 0x11043aa879f0e16 0xd7c1bc83f50e7a 0x6e45c882108acb 0x122c27a8485045a)) (q (w 0x174c2e6835b1396 0x1c7c2108427097e 0x1d543a987570e9a 0x1a3c01e86168acf) (w 0xeec2f2c3650be6 0x16842db85870692 0x159c4d185dd0652 0xb5c2b2861107a2))) (q (q (w 0xc84166872d05e6 0x1d3c18a831f07e2 0x9cc355874d0e3e 0x1e7c27187530eb2) (w 0x1cf42e784410eaa 0xd7c1c3837907ea 0x9fa2b3c4e10eae 0x164230bc4cb0526)) (q (w 0xd1c19485870bca 0x138c355874d0e3e 0x1d641ec83d10eaa 0x18ba2f2c5dd0b42) (w 0xd5c25281ef06e2 0xeea3d2c74f06a2 0x1e9439682d70bca 0x17743c985b70bda)))) (q (q (q (w 0x11043aa879f0e16 0xd7c1c383790e7a 0x18442b384e10eae 0x2e3a2f2c3f50eb2) (w 0x17dc2f7850d0c2e 0xff41ad80b7093e 0x13b40c785cd0bf6 0x174c2cc81f90916)) (q (w 0x109c25f84830912 0x1c7c16b84450842 0x1c2c27187530e9a 0x173c22087550f3e) (w 0xfd439e83d10ace 0x13843ab85e50eb2 0x14364ac88f286b7 0x143421087e71345))) (q (q (w 0x1d3c2f2835b0e5a 0x1d5427187530eb2 0x1d5c1af8567070e 0xd54396435b89c2) (w 0xd6c2b282cf05ae 0xd6e1fa873d0ace 0xd7e0f188d51641 0x7544f7817b1709)) (q (w 0xa3c146822d03a2 0x14ac0a68b1a845b 0x1c2c0f1870b0dba 0xfd411686c287eb) (w 0x1d540fc82830502 0x8b61ad86f50522 0xab21fac19f11c5 0x1b0c0f1814d0f2a))))) (q (q (q (q (w 0x12fc210842b07ea 0x117c3858441045a 0x14ac36e87590eaa 0xa845c284eb0522) (w 0x8b61ad86f5053e 0x78c0a68a9f0559 0x12140c7819f0d86 0x1d5c21684df0ea6)) (q (w 0x110414884ef045a 0x1d54385835b0dea 0x111a116c52b0dba 0x240c286c4d90952) (w 0x231c25045658f62 0x15942a485ef0396 0x1d5c21684df0ea6 0x78c3ac845f0882))) (q (q (w 0x1d4a2b3c7550e16 0x122c23b8421090a 0x22043ee84a1088e 0xa240fc823f0aba) (w 0x117c1ad86f5031e 0x78c116852b0eb2 0x1b740a687550e16 0x173e262891a8b9b)) (q (w 0x240c26c8813088e 0x15242f2c7b10ab6 0x5342b385cd0396 0x1d5422f870b03c6) (w 0x173629586dd0eb2 0x204c22385cf0ead 0x156c481856509b2 0x1d5422f870b0f62)))) (q (q (q (w 0x159629586dd0eb2 0x1a3c39e81030be1 0x3240658a830cde 0x67c3a984df0eae) (w 0x173e1458289016e 0x1cf416b83530e59 0x11cc24f878306ae 0xb3c3ac875508be)) (q (w 0x12140eb8b648c2f 0x1d5a3cac19f03a2 0x112422384a90c2e 0xf343ca87dd0ea6) (w 0x20cc30184dd09b2 0x173c0fc823f0aba 0x117c385835b0dea 0x14ac36e87590eaa))) (q (q (w 0x149c2e686c3045a 0x204a224c5650bde 0x177c144856103f2 0x10842158447033e) (w 0xd6c37a84410892 0x1d643aa845f0e16 0x1734361822d0dba 0x17343618a670893)) (q (w 0x268c1d9873c8acb 0xf342398241144e 0x173c26e84a103f2 0x20cc3c987b11102) (w 0x15bc2b985750a46 0x110421586dd0e16 0x74c0eb84df0eae 0x117c11687f10ea6)))))))) (q (q (q (q (q (q (q (w 0x14ac1ad86f50eb2 0x52c2e686c30eaa 0x2274085422d8892 0x8b415980ff03e6) (w 0x2e1438581d303ae 0x1d4c26f8757015e 0x11240a587f10856 0x15940cc84410a56)) (q (w 0xd6c37a85cd0d86 0x6640c08b84845b 0x7540e980af148e 0x1d4c21584df0eae) (w 0x2602224c1610ff2 0x2cb41348565820e 0x26c047868f0c9e 0x1b0c3858253155e))) (q (q (w 0x1d643aa822d0892 0x1736220835b0dea 0x1a3c3278b2d0ac9 0x159604d8095011e) (w 0x26341e482e71125 0x173e4c083cd0c22 0x3fc0838a330d1d 0x25643a7864f0b9e)) (q (w 0x1d5c26f8753085a 0x173412b8565123a 0x1d5422084490d86 0x1bd411687590e16) (w 0x67457745cf86b6 0x173c4bc8b850c2f 0x1d5c21684df0ea6 0x159412a891d0412)))) (q (q (q (w 0x1b0c38585cd04ae 0x1d643aa822d0892 0x1596220835b0dea 0x10ac2a48a8112bd) (w 0x20040c7819d0396 0x10843ce45cd8542 0x2e145728a03031e 0x159c1078a470b9a)) (q (w 0x117c22486c303c6 0x11041ad86f50eb2 0x56c0a587550e16 0x1d4a224c22d0aca) (w 0x1d5c21684df0c2e 0x112412b8a4716be 0x1bd4220874f0aca 0x1fc2116c22d06b6))) (q (q (w 0x1cb21adc3891212 0x78c15844499582 0x159e04480fc8acb 0xaba2e6c31f090d) (w 0x3f22e7c25d020e 0x2d7c12946c3812a 0x7fe0ff82448f2b 0x1c522abc5570bfd)) (q (w 0x7d23c3c8ef0f0e 0x60c0fa479d8302 0x13023d2c053009e 0x23744dd47d7841e) (w 0x50c48a47df84ba 0x22de4f5872a8fcf 0x1cf43a58b2d1171 0x22407a48b98c9a))))) (q (q (q (q (w 0x1d1c590870881eb 0x2356190872a918f 0x1a32433c8670691 0x234437948dd9362) (w 0x23ce13489f091df 0x1ece26e87b30559 0x3fc08788dd0c99 0x12a41b3857c91bb)) (q (w 0x1ec444084d9094a 0xf7415685730aea 0x202c346457d87c2 0xac448ac0ff021e) (w 0x122c3f0872a9237 0x220425284a106c2 0x117c3a284210aea 0x1f8639e874b0e8e))) (q (q (w 0x246e134864d1236 0x15ea4c2c19f1341 0x19322bdc4e1052a 0x26c608f8915922a) (w 0x246c2bec57d0f65 0x117c39f871d0e7a 0xaca3d9c74b0e8e 0x1f8639e87e11362)) (q (w 0x67448dc9791339 0x246a4cec741090a 0x1bcc4ddc99d092a 0x9a4132864d0af6) (w 0x1f8412b8267109a 0x1aa43a0873f0f66 0x15ee3a2874b0842 0x1ece1b389890839)))) (q (q (q (w 0x1f861ee83e10b0e 0x109c2e987b30b09 0x13641ee83e10952 0x1ec4440882509ba) (w 0xabc2b985750aee 0x1414132829308be 0x1bcc27084270baa 0x1b0439e89b111a2)) (q (w 0x75c0f181e903da 0x1aa439f871d0af6 0x15ee3a387450e96 0x1c223d9c023032d) (w 0x233c1a9457b8af6 0xacc20b84dc9397 0x132c53285fe882f 0x137426c83dd044e))) (q (q (w 0x258433649e9855e 0x3fc08781190d1a 0x21324f8c2b313d7 0x27c2519c257148e) (w 0x1caa284c4a10a12 0x127c4b783571396 0x15e43d889e894cf 0x299e53385f70bde)) (q (w 0x75c0f186c11362 0x11cc3798a330a12 0x117c39e870909c6 0x1d243a586a90e7e) (w 0x15ee3a3857b0846 0x154a3d9c7b30395 0x2372540c1f103e6 0xf844b948dd823e)))))) (q (q (q (q (q (w 0x26a60b289a892e7 0x218c40e816316cd 0x54e0a981ca903b 0x15ec3a184211039) (w 0x14140d3855295df 0x204c0fc81fb1406 0x1194229814b02b2 0x13842be874908ba)) (q (w 0x1084354873f0e3a 0x1b6c3a587470e86 0x20cc2bd84250baa 0x2bbc42682b30ade) (w 0x132a58dc73d1362 0x13640a583dd0402 0x5ac2328b3d09ba 0x2c6c14a82930a0a))) (q (q (w 0x15bc2b988330f62 0x1084354873f0566 0x26c43a587470e86 0x2bbc42686db0e7a) (w 0x10942cc85fb0baa 0x54440942018af6 0x7ec157856f1066 0x8040f68a650526)) (q (w 0x1cfc21285d50a82 0x1d2c3a3857b0d52 0x1b6c39e89b1038e 0x1bcc2718aef109a) (w 0x12243f988d48403 0x52c16781cb031e 0x1d0c210845308a2 0x16663a3873d0af6)))) (q (q (q (w 0x14123f9c1ab0f09 0x97c13381530322 0x166422e857d04ca 0x1aa439f871d0f7e) (w 0x78c379874b0e7a 0x1d143a382010d82 0x15ec21285d50a82 0xac4479891491ab)) (q (w 0x1d2c39e88d50ade 0x1d1c10086c103c6 0x17b420b84a491ab 0x15243df87b10ade) (w 0x2cf40a582770396 0x14140b5826708ca 0x175446a82950526 0x1084354873f084a))) (q (q (w 0x1d2c39e857b0e86 0x80436081e30de6 0x80637984e30e8e 0x204c46ac14b0fe1) (w 0x15bc144883303f2 0x213424282b309de 0x108440e819f0db6 0x27ac3a5857b0e86)) (q (w 0x11742cc49158e7a 0x1cf439f871d0afa 0x245436087bf0e96 0x15f63a382010e8a) (w 0x14140a5816b1679 0x114a2ccc5450f66 0x16640a582271146 0x72a2a2c5450f66))))) (q (q (q (q (w 0x6cc0d4850913da 0x15cc3d8857d0a8a 0x1084354873f0566 0x27ac139874b0e86) (w 0x15ec21285d50e7a 0x8043a289150d82 0x2daa2a2c7bf0e8e 0x19342cc81a7011e)) (q (w 0x95c426826904ca 0x1d0439f87bf0a8a 0x1d2c3a184210d52 0x15ec21285d504e6) (w 0x8043a289150d82 0x256c4eb82cc834f 0x21342c2872b071a 0x27c41b3836906c2))) (q (q (w 0x1c740d3856f09aa 0x1d0c21087410e7e 0x8044f5874b0e8e 0x10942e987450e7a) (w 0x234436041a78af6 0x1d140d381d703c6 0x114a0d3c2010e8e 0x151622e842582ca)) (q (w 0x207442684730a12 0x8042bd87430842 0x15f63a381a70e7a 0x28cc0a58b0f0a11) (w 0x11cc23d87490396 0x1d0c21087bf09be 0x69c100873d0af6 0x11ee2be86c10e8e)))) (q (q (q (w 0x15f651984df0e91 0x80423d856f13e2 0x151223dc1a70e7a 0x299c2bd87430842) (w 0x1aa439f84df08e6 0x69c39e89eb0e96 0x1b0440e884d03ae 0x8043a3847b03c6)) (q (w 0x69e210857b0e86 0x200c14a8293132d 0x2cf2100c1e30562 0x94a239c4531662) (w 0x1a3223dc45b0016 0x62423d45458082 0x1c2223dc453167a 0xf7450b41a7834e))) (q (q (w 0x2c7420f82970662 0x15e441282d30562 0x21942fb85f50f12 0x1cac1b084d5094a) (w 0x67c18a86f30642 0x1c7424584850906 0x1cf44d8845f0e7e 0x94c047864c85a7)) (q (w 0x111c12b82690296 0x17b42bc87930566 0x69c16984a10bee 0x1cf44d8874b08be) (w 0x1ed22bdc81d0e86 0x28cc4af89f1098a 0x138c26f86f30e92 0x117c39e857b0e8a))))))) (q (q (q (q (q (w 0x1c243a5881d0e86 0x1e241e184a48af7 0x1d0c190872b06c2 0x122c241831505a6) (w 0x15d4440856f10ca 0x1d1439e89b10566 0xd84524872a85a7 0x166625183c386ae)) (q (w 0x15d4440874505a6 0xb4e39e89b10566 0x1cac3168a811395 0x174e1ab836106d6) (w 0x117422f84250e85 0x1d2405785d3094a 0xb4c27184df0de6 0x26c415985751102))) (q (q (w 0x15ec3a5884d0e7a 0x267432642d38e12 0x1d0a212c25704d2 0x1e2423d84a50886) (w 0x72c395814b06c2 0x120c0c783150642 0x15ee43287bf090a 0x82c23d815d0aa5)) (q (w 0x139c46384bf0e86 0x1d242bd848b092a 0x174e3a5873d09c2 0x15ee360857b0e79) (w 0x22042bd848b0b31 0x1cf44d882b10aea 0x53459e87428b33 0x6840e5813d0296)))) (q (q (q (w 0x228e3608485031e 0x128448ac9930e85 0x228c4cbc48b118e 0x267636d874b0d82) (w 0xdac4ad897d0c59 0x12943958b2d06ae 0xb3c22e878909ba 0x116c22981850316)) (q (w 0x52c0a68743167a 0x63c0ce83150396 0x1d2c39e84850906 0x265c4bec8650f7e) (w 0x15d43d88881133a 0x1b6c42682ad0ae6 0x1efc3a587090b32 0x1a322ccc2d30d82))) (q (q (w 0x1d4045899781e2 0x95c13482530c9a 0x17dc0a585791006 0x9e413b85d30396) (w 0x26c43df85230e96 0x10944f845d38e7a 0x1cf42bd85f70af2 0x59c23d44258e96)) (q (w 0x1d2c463874308f7 0x9a448d864c8af7 0x17dc2bc89f104ae 0x109424584950af6) (w 0x1b043a085d30de6 0xb32212c74b0e7a 0x5341c387430b82 0x1d2440984bd0296))))) (q (q (q (q (w 0x138413a849309ce 0x1b043a086f31146 0xd7c48a457b8e96 0x22044be848b0a12) (w 0x27c42b985750f62 0x1b6c426857b13d6 0x1efc4198599084a 0x1cf416986c10e12)) (q (w 0xc84528435f8e96 0x1cac32689bb084b 0xacc1b0825704d2 0x1cf43a089b109aa) (w 0x200a2bdc56f0e96 0x15bc2bd884d1362 0xb4c360870906be 0x24721afc7450e7a))) (q (q (w 0x72c078814b00ea 0x253c05b818f0d1a 0x83c275828b0512 0x137c379874912be) (w 0x15ee3df852309c6 0x166627e853b02a5 0x1cf436089b10af5 0x248c1c382cc8af7)) (q (w 0xdac39584bd0c5a 0x13642528789098a 0x170422d845d059e 0x11dc0e5814b08a6) (w 0x137c3a4874108ea 0x174c4c985088ba7 0x15cc3d8874b0d82 0x1bcc4f885751102)))) (q (q (q (w 0x111a284c73d09c6 0x174e3a1845f029a 0x15ec36d884d0a12 0x69c3df88650f26) (w 0x1d2c16986c10e12 0x15f4379450986be 0x1cf44d8880309c6 0x1b041af85090ade)) (q (w 0x1fc2169c70905a6 0x24b4395435f82c6 0x2d02284c35706c2 0xac41328267052a) (w 0x12942fb85790566 0x268c22382cf0a12 0x1d24214874308be 0x69c354873f09c2))) (w 0x57b9362 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(20,1425454),(60,827043987806042008848248881170),(80,127253167437028794598883412),(84,7933045809333962793113),(87,133605830910133),(108,212523165492200682788326650029407069528578917757329434),(109,12215115830),(122,87971601793177),(133,10604380193),(141,927841582420713503),(142,36574175471427282584936465),(157,14905419600110310195234),(167,1324087980348211239),(168,1324114368627277863),(169,747804643539490373091471999016),(184,819690870134980633),(188,4464548965583463874585),(202,264949393987766175309473579026),(203,10994736881380184383498),(211,14362107990),(215,1058448728716075162),(216,1094493471136932041),(226,129206173802669),(237,1058472916629209118),(239,837753099548024890),(255,11437247068317056942099),(256,67963271955192637887850520033454473248),(258,11289920813158069854226),(259,11289920815357093109778),(272,931000429492393648415188647990),(273,129206509478033),(277,963870386016690230),(278,843872),(280,133605831139509),(286,1589806406348177440),(291,12416606375),(351,14794739153262386675778),(361,1017931171113910320),(364,1468220762757857351),(365,1468229558850879559),(366,1468229559387750471),(367,12550660119),(368,15638077608),(370,8523422700980582056135),(384,133605092892873),(386,133606300901577),(395,134706416484531),(396,1486246156249423882),(398,4464634531228745654297),(404,13245271208861257801798),(407,11812593815),(409,14564376781),(411,1094502817858248858),(414,121510062260368),(417,103916332564659),(422,13577348635934461657136),(423,118211460325578),(429,1094503916497232047),(431,1058472918575931567),(434,927820695659610193),(438,2028478670243140771177216585777168),(440,1026937277300465809),(448,1522279351851835410),(460,15089733922307694649371),(469,977391082450165909),(470,134705946730703),(481,8670933547092663779409),(495,891813343278579848),(499,1860102650487038022),(501,14564376728),(502,62476170255734852596722090179832643650),(506,129205167055017),(521,125359158263965),(522,34156139337730741036646417),(523,7626978329172014125783664483041328),(530,1058470171139063982),(531,194621209395299),(533,15705358563),(534,16242229475),(535,16242262243),(536,16443400371),(548,113260301647919),(554,1044962122311262374),(563,13282196222757367775272),(565,15638249672),(566,15638249640),(567,15638003880),(569,127008761045158),(573,15503999159),(584,269902968788159846498022473772),(587,14647165200672710262850),(588,130307833036972),(589,29319845686869884500394006),(599,927841585306673206),(600,93696068076206599713513494),(613,1675403390463148084),(617,134706416484532),(618,1020099166546597742856454406176),(626,213862662881338),(635,1751936541212688394),(636,13960339607),(637,1769950939722170378),(638,14315123789751604543522),(639,2312442300355490579888528234397714),(640,1823994135250616330),(641,1842008533760098314),(642,15089887040847405711394),(643,279805884750272098667825020966),(644,71032288000597866838671441),(645,3514655),(646,931039112868091513011654033446),(650,3350805),(651,3449113),(652,3514649),(653,3547417),(655,3350811),(656,3416349),(657,3383583),(661,12214599737),(662,3547423),(663,14499591230488700059682),(664,14794739135668052885538),(665,269902968788123804504984715298),(666,14499591248083033849922),(667,217710953578554),(668,842274847426207917),(669,3186983),(672,3350823),(673,11031603344631304355874),(674,963857187447889967),(675,2629935),(677,3481903),(679,3547439),(680,3186995),(681,963869287847886934),(683,3055923),(684,2892087),(685,3449143),(688,3547447),(689,3383611),(690,11806425149670160719904),(691,10671571097),(692,13872496542762075086873),(693,11695686131284848214050),(694,130307833077937),(700,3547457),(701,32703719781851728610577315713623064775781612126254),(703,224308023345210),(704,15571149026),(705,3187015),(706,14942313105852063088706),(707,15052993570294320398402),(708,3252579),(710,3318087),(712,55497419007051623021921723318199173186),(714,1053963272909848730),(716,411078048925814595148352666896638757109794),(717,103366643826845),(719,3481935),(720,3514703),(723,29319698112917294823981078),(724,3187027),(726,3318099),(728,129207381934285),(729,3449175),(731,3514711),(734,4316799350066922192914),(736,127008761258150),(739,34155991763778151360233489),(740,3579060201952221806617),(742,129758144340138),(743,11806208974138932191257),(744,11806208973589243494429),(745,7261672155207365257108707850248239),(747,299615645646426784365235789894),(748,127008090284182),(749,31435871654542306642878486),(753,2434149150677748454006948261855266),(754,8539496118570289373311757392994342),(756,73148646153821141134328012),(757,1053945129088696474),(760,10551929453568162258970),(761,10671562897),(768,1445717610041311280),(770,134706483552362),(771,34156139261156903793066016),(775,1382641371768307722),(776,117657945710681),(777,13960339661),(778,846779546229530781),(779,129207784399021),(780,1914091971287842864),(781,1089973926376063130),(784,111611974123661),(800,128658095603887),(832,10201276503),(847,13960339657),(859,117269494144196338226946082),(860,1022419931562893483),(863,14429708442),(865,12282224794),(866,819754099772031030),(867,15772475599),(868,1058470720626352294),(869,13893181585),(870,1058472919649796271),(872,118761685901462),(942,1035926881885814886),(961,133605160050886),(962,1639370194860736556),(963,95667175694383),(964,12322934001327489499206),(965,125359158403281),(966,15772278865),(967,13893189833),(968,1612398074985767010),(969,3383655),(970,8412557571909225906326),(971,2629919),(972,1445673074652561430),(973,1364647868610920486),(974,101716705263788),(975,126451421356128),(976,126454038577241),(977,69518842983037269615321177),(978,7674629255567074533516),(979,10201464921),(980,1661881594719895584),(981,1950094376537817120),(982,2941215),(983,9039999100585275785418),(984,3449209),(985,747805852612901954708832616486),(986,1445722008624889912),(987,36574175493949131160223792),(988,119311240405144),(989,1094503917638443206),(990,1026940026482163865),(991,3383599),(992,3088671),(993,36574286124867380446691360),(994,299615645461932312132019552281),(995,36574286124865180886564896),(996,12986944725439260139551),(997,13872496542763753201752),(998,2892063),(999,99517681959056),(1000,15532703509397612847192),(1001,29319661219450040407744537),(1002,36573843430029008950460454),(1003,1099011913835569335),(1004,1860035030454681622),(1005,36574286084320138245832736),(1006,3481959),(1007,279794095952431733781381193750),(1008,4549852974632841008196334088126635859291684896),(1009,127008090284185),(1010,129207381934287),(1011,12416557208),(1012,100617260548153),(1013,1040456873416392902),(1014,14430101706),(1015,133605428486346),(1016,129205167055014),(1017,1639370194860736555),(1018,1026940026280878283),(1019,1026940026280861894),(1020,129205167120559),(1021,11142297321521979711530),(1022,13893156945),(1023,3023151),(1024,1094478076094898346),(1025,11806425149669892284448),(1026,702623118883528763),(1027,13960339527),(1028,101167352135703),(1029,10738720921),(1030,1040440377856114857),(1031,127558852591791),(1032,118209782210714),(1033,11437526296992653131814),(1034,118211527385238),(1035,102266998014131),(1036,2629947),(1037,127005942538393),(1038,127008761110703),(1039,103914385440826),(1040,118761685852310),(1041,55314591967526261657600136),(1042,3514721),(1043,2892097),(1044,29319845686888028321480733),(1045,133605495554226),(1046,10884029409635961733186),(1047,1040449725382910154),(1048,13893214362),(1049,3383607),(1050,36574286156372784414244886),(1051,36574286084320138514333728),(1052,2629943),(1053,19647073926779507122053142),(1054,2810167),(1055,1292563883072208918),(1056,2810143),(1057,26599578080260235488083990),(1058,3383639),(1059,1040455771018805398),(1060,2547999),(1061,26599578134329822517215302),(1062,117659958689849),(1063,1040432131183337622),(1064,15302631624),(1065,117659958714422),(1066,2892119),(1067,14315123807345938333762),(1068,133606032556210),(1069,16309330098),(1070,12550660246),(1071,1062978718233223343),(1072,1094504467595583658),(1073,127005875372207),(1074,3383631),(1075,29319845686895725909688352),(1076,63169953139549035506647062),(1077,2941271),(1078,1094477526137757862),(1079,1044962120432017583),(1080,127005875364010),(1081,8486340029205837258813),(1082,8929061886975671803965),(1083,13208413754460270542886),(1084,116560246309013),(1085,16309330130),(1086,8486340030308973068315),(1087,122105197422654854925770786),(1088,3481969),(1089,819708463931842614),(1090,14295900304),(1091,15503851727),(1092,11745411121),(1093,14430109903),(1094,716158662750707862),(1095,12416630957),(1096,968387730479431816),(1097,1026938926702100680),(1098,65289669010057027776749704),(1099,1544801199621603384),(1100,102816753819802),(1101,102816149790893),(1102,12550668447),(1103,247613398103517356855681761290),(1104,247607957051759260403119570954),(1106,13872496542212319518776),(1107,13872496542762679066649),(1108,1400686012351053880),(1109,6789163015433742418073),(1110,128649974456375),(1111,36573843362457421347078166),(1112,128655344132262),(1113,96720965453179301778620448),(1114,83567246254135),(1115,55501881419451628801568643782382534728),(1116,64683139546934621331914784),(1117,120960373448863),(1118,13893214406),(1119,15772344527),(1120,10671570967),(1121,13208332681418425950255),(1122,134706416500947),(1124,15772278982),(1125,11806461178466844147744),(1126,13872496541113814548536),(1127,13356105903),(1128,129205167063215),(1129,968387731217784982),(1130,129205167054887),(1131,711635265403674654),(1132,125358420082888),(1133,134706416525492),(1134,7896030675611582734369),(1135,19647258430258388293386262),(1136,12685009069),(1137,11745444009),(1138,7711671378445182664856),(1139,96218610188433),(1140,1693488158186602552),(1141,534854176828936409132123234440),(1142,11806699912678475235360),(1143,8670933581732514545722),(1144,8966113030801762697370),(1145,11806461196059701379097),(1146,788224504199708816),(1147,35188197744665),(1148,127007553347785),(1149,11208482970),(1150,972895730905194646),(1151,116012101132438),(1152,133605092835482),(1153,3449191),(1154,127008023109834),(1155,118211594215574),(1156,14430126247),(1157,8412710711340798935190),(1158,114363102478503),(1159,13893189799),(1160,113253993013265),(1161,118211594543254),(1163,13872496542762007986201),(1164,1693488158186733624),(1166,1094477526070509718),(1167,1094477526070542490),(1168,12987016787981636993041),(1170,133605160050838),(1171,15772262554),(1172,1026938926232289433),(1173,133605831123098),(1174,129206576603334),(1175,12986944727638752886809),(1176,118211594494102),(1177,1400655221998616608),(1178,19647110851799450076315670),(1179,819734300642893855),(1180,819750800297426998),(1181,14429716639),(1182,118211660873787),(1183,26599578134303431016529942),(1184,121508585685146),(1185,14094540954),(1186,10551929440923711389721),(1187,1094498968359362743),(1188,127007620407462),(1189,1053963273178300620),(1190,1441249191900184608),(1191,103366643826847),(1192,289712427268365146958739079202),(1193,1544788004408262688),(1194,29319698144468883111936022),(1195,1040449725517127830),(1196,15772434637),(1197,129207784562893),(1198,87421443293329),(1199,1099011914909311159),(1200,102815075917981),(1201,34156139369260888915304480),(1202,10738720925),(1203,10671595665),(1204,118208171548817),(1205,29319698112943136233275424),(1206,1292563883072307222),(1207,13577312604388730871887),(1208,26599578080272879938953242),(1209,12987052816778052313120),(1210,133606435258599),(1211,100949475365906288218857546),(1212,12282306713),(1213,102816485294234),(1215,133605831123154),(1216,299615645461891771489036132384),(1217,1441253589946695712),(1218,129205167055005),(1219,289712427268365160154757873716),(1220,500915750973232424705161973518060919259202),(1221,10671570977),(1222,14497276114),(1223,12987052816778589241376),(1224,87421711761553),(1225,15503999081),(1226,34156139369260888311283782),(1227,86446092020525555951812630),(1228,15638044840),(1229,13577312604388260962352),(1231,1089973376687325334),(1232,12550750365),(1233,13208413754460270772294),(1234,824256049930616982),(1235,29319845722928921511723030),(1236,127008761307311),(1237,36574286156395326617550880),(1238,13892198471),(1239,11437373169657520209951),(1240,963823652343128097),(1241,133605831155925),(1242,36573843362462369485094944),(1243,1040450275608510671),(1244,36574286084320138514137113),(1246,1089998115900416159),(1247,1044962120431952041),(1248,127000640020519),(1249,14765211731),(1250,26599578134303431016529945),(1251,127008023134358),(1252,1441253589946597408),(1254,240186967199489090452979965979),(1255,118761685827607),(1256,12618009843415447429145),(1257,12282232991),(1258,120959836577951),(1260,1058449279075868826),(1261,1094503917571219669),(1262,116012437069979),(1263,101167352037529),(1264,86446313615642172389064735),(1265,14764630091),(1266,10552235715936553009183),(1267,34155991687204313848217632),(1268,34348856761223592858333197618753032431353007980576),(1269,7896048690010092216353),(1271,102816082665626),(1272,792346309573511938610876055600),(1273,824258249557745814),(1274,1040456872678252694),(1275,827042477460455760500823244872),(1276,1441249191900151840),(1277,12654903332112488210463),(1278,1094504467595583690),(1279,36574175471422335722389542),(1280,133605831139541),(1281,133605830860978),(1282,133605830877365),(1283,127008090284215),(1284,1504253408134668358),(1285,1012735900393213761054998544402),(1286,103375628089503363965288518),(1287,465561775529117575319551556915063255744546),(1288,130307833053387),(1289,127006881923177),(1290,13356097706),(1291,30226576963107594317611036),(1292,86446313061697219199238175),(1293,118211594469529),(1294,127008023134361),(1295,100957481266335730660638790),(1296,7674768884197953249416),(1297,127008023134391),(1298,1044962122311000233),(1299,16309223639),(1300,1585388571379564576),(1301,1089992070465749194),(1302,127008761110687),(1303,8929070911221921120426),(1304,15503843409),(1306,127005875388566),(1307,3579060207452397232153),(1308,65288783422205408773849233),(1309,8966176069101918019757),(1310,1040428282691272873),(1311,10551785325185745502233),(1312,129207918780570),(1313,1094478076094898330),(1314,6494033124652764766344),(1315,133603213639863),(1316,15772287183),(1317,1044962122311327951),(1318,129207180632271),(1319,1089992070465708237),(1320,1058470170803519662),(1321,116012369535057),(1322,972886933268275348),(1323,8523422699330979070151),(1324,1026931779137937562),(1325,846849518089030855946956030024),(1326,1062970472500002995),(1327,30226318708691662164000839),(1328,103371828573699965977296983),(1329,222109201236019),(1330,123616834470152191827386402),(1332,127008761307319),(1333,127558852665510),(1334,127558852665527),(1335,1040456873416532166),(1336,1067478470241165512),(1337,125358420066458),(1338,134706416238771),(1339,118761685827751),(1340,571996609764109550677930729494),(1341,1026940026146586778),(1342,1094498968359354550),(1343,125358755668118),(1345,133605831139506),(1346,411077715929231053555777641852316439298066),(1347,1094498968694898870),(1348,11745443889),(1349,11806704430571753766944),(1350,128655344197807),(1351,1040432681274695830),(1352,125358755668127),(1353,11806208973588706598929),(1354,118211795869846),(1355,1040455773166624934),(1356,129207784562858),(1357,1950085030084952102),(1358,125908511481958),(1359,1445681871819456550),(1360,1044962121573064870),(1361,128107534688406),(1362,1445686270402904102),(1363,8929282604045249757358),(1364,13557293213),(1365,127008760971415),(1366,13873054991866326212696),(1367,101167352037535),(1368,133055739773139),(1369,1035927976296177703),(1370,1094500067468443802),(1371,74051170959814380025741344),(1372,6899906536318566621334),(1373,113259362254895),(1374,113260302041135),(1375,13577312602188029493265),(1376,86867861692463),(1377,12617969311018801094687),(1378,118209782366383),(1379,125904685228079),(1380,7600896314770914394139),(1381,927803650880184367),(1382,113260301385775),(1383,1089970077414260850),(1384,837768498281513018),(1385,810742502202261534),(1386,8412557569709665771688),(1387,6899893027719043416128),(1388,98967590600768),(1389,100617260753049),(1390,1040445324517359752),(1391,1094503917571063974),(1392,1035945567341568064),(1393,1094503917638443174),(1394,102816753819818),(1395,101716571013289),(1396,1860043827621675046),(1397,8929066404873380405418),(1398,102266326851750),(1400,129207784300717),(1401,113256207884305),(1402,12282364079),(1403,702645111263797276),(1404,1914087023149891622),(1405,842271548354379931),(1406,8006855318472156709014),(1407,128656954998938),(1408,14429937823),(1409,130307833036971),(1410,103366643761311),(1411,7600878270131204579382),(1412,6494028621053070286984),(1413,11812593833),(1414,15503581354),(1416,1058470170803527855),(1417,129205167054999),(1418,15503589551),(1419,96768768688297),(1420,96218677321873),(1422,12987016787981905813536),(1423,13577348635934797389872),(1424,111225640025577860217970735),(1425,1950155949793017888),(1426,120960373448861),(1427,1094503917571219657),(1428,1089973376687399062),(1429,5829855740962542395422),(1430,14362542169),(1431,8929061902373466046630),(1432,15637799081),(1433,65288783476248604570755208),(1434,10335526995),(1435,13208337187767973437478),(1436,11812593703),(1437,702614872478982169),(1438,127008760987814),(1439,824246703410593945),(1441,101167352111263),(1442,15772278985),(1443,1089997561312190569),(1444,1053968764226060393),(1445,98967590600824),(1446,1103500670391722134),(1447,968375087236792473),(1448,124806650757288),(1449,8412557571359201657000),(1450,13872496542763753201720),(1451,134156727894231),(1452,15089733908563597959195),(1453,15503581233),(1454,120959836577949),(1456,18777373889419200718953653516160606242),(1457,1053969871388991654),(1460,100617126535337),(1462,7600770183740147687454),(1463,4464580488031405129753),(1464,8375664084311025746090),(1465,102816485359770),(1466,1053941280395296874),(1467,927840490828922958),(1468,8486430115490425069607),(1469,12987597757831394820128),(1470,1089984369185931311),(1471,15704998003),(1472,963870386016215063),(1473,7896044219949998620695),(1474,98967590600800),(1475,1035927977906790439),(1476,1094500068206264470),(1477,11437373169657520111647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563882,get4 s2563882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa840a58b7110d9 0x10b422f8801088e 0x1bcc0cf835f0e86 0x8ec39e874b0af6) (w 0x1b043a28793034e 0x129422f87428af7 0x13843a483c30852 0xc5419088b68afb)) (q (w 0x122c42b885f0b06 0x1074202840308c6 0xf0c33684a50946 0x1c742168441130a) (w 0x1d2c2be86f30e7e 0xd8452f457d8e7a 0xe5c1f083670c5b 0x268c26c84dd094a))) (q (q (w 0x15f4214874308be 0x15dc3d88881104a 0x26c415985730aea 0x15ec39e874b109a) (w 0x1c240d3873f0d82 0x1d143c9886505a6 0x15f621485d28af7 0x15042f387f302a5)) (q (w 0xf7419885870b0a 0x107c20e846508c6 0x220441284a50946 0x206a2e9c5750aee) (w 0x22e42e982b304ae 0x1c7421684410786 0x26c43a587450e7e 0x15122e9c73d0476)))) (q (q (q (w 0xf8412982d90116 0x80420f82570b1e 0x17d42bc88250566 0x142445c84a50bee) (w 0x26c43a586a90e7e 0x2cb2100c2cf0e7a 0x21b412b8981011e 0x52c10086f3123a)) (q (w 0x1d0c22f89a3088e 0x69c4d885d30852 0x1cf43a287930f7e 0xbbc39542018e96) (w 0xb7422c859105b3 0x1e140d581cb0296 0x161442b85e70b06 0x117423183dd0662))) (q (q (w 0x1294251841f083a 0x21943df873f0e3a 0x20941e189eb0882 0x27c42ba85771102) (w 0x1d2421684e10de6 0x15f43a5873d0e8a 0x1d2c10086db109a 0xb4c38481a70af6)) (q (w 0x291a100c7450f26 0x1516159850984ae 0x9ac13685390aa5 0xd8427c872a8a73) (w 0x21b429c88b906ae 0x10ac2178163123a 0x1cf438489eb05a6 0xf7441681528a73))))) (q (q (q (q (w 0x123423b846508c6 0x209425184a5083e 0x54e2ba85771102 0x1c740a9850913e1) (w 0x1d2c21584410e7e 0x1bcc11d873d13d6 0x54e238842f09c6 0x265a284c44f06a5)) (q (w 0x1d42f580b70196 0xd843958509123a 0x14e4360815306ae 0x10bc3df8523041e) (w 0x27ac16984710856 0x1c2410084e30de6 0x29ac21541538e7a 0x27dc39581650a13))) (q (q (w 0x118c1ee88570b06 0x107c246847508ba 0x1cfc38e84a3094a 0x14e6238842b0882) (w 0x1ff4227844d0a11 0x10ac29c83610e56 0x11363a5873d08e2 0x160c22c89f705b1)) (q (w 0xf740e588570296 0x11d423b845d08c6 0x128c252841f091a 0x10ac220873f0e3a) (w 0x1b043a5873d08e2 0x221c39542d9889a 0x209416c835706c2 0xacc2ba85771102)))) (q (q (q (w 0x1bcc4f58153109a 0x1efc384873d09c6 0x804238842b10ca 0x1514426415385a6) (w 0xb6638482b30403 0x237415882950a65 0x105c426826504ce 0x117c25284a106ce)) (q (w 0x13843a484290e86 0xb4c38486a90e7e 0x54c30185ed0ade 0x105e3a2874b0e7a) (w 0x9a4216881b0c99 0x27c416c8257109a 0x1d2c20b86f313d6 0x15bc16987090e7a))) (q (q (w 0x138c37942d982a6 0x8044f8441785b2 0x1c2439e841713d6 0x11c421781530ade) (w 0x111a0a9c2d305b2 0x111a100c45f029e 0x1e4c22f81a71672 0xb66198849085a7)) (q (w 0x1c240f18b150d81 0x1f8220bc15303ae 0x209410084dd0a82 0x15dc3c987b11102) (w 0x117c2b785730aea 0x1e4c29d8200889b 0x27a4149860309fa 0x78c0f4844d055e)))))) (q (q (q (q (q (w 0x107a226c45f03da 0x20942f6844f8fc2 0x14ec10085dd0f26 0x11341328a6509fa) (w 0x8060f681e303d2 0x113a169c2d30add 0x182c5328881104a 0xabc4f482930c12)) (q (w 0xf0c100825f05a6 0x105c3a1845f09c2 0x69c354873f0e3a 0x26c43a5874503ae) (w 0x54c0f186c10e7a 0x13843a441a78e12 0x75c0d388ee8403 0x1c240a981e30d82))) (q (q (w 0xb4e27181a78e8a 0x1d240578b0b0aa5 0x1bcc0e8819909be 0x78c36081d705a6) (w 0x19040d3870902a6 0x54c0f186c103ae 0x54e0d384710e12 0x8fa0d3c12900a9)) (q (w 0x54c3a342d38ac2 0xf0e0f78abe82a7 0x74a20bc14b0489 0xd9c5b0415982b2) (w 0x113e29d84fc889b 0x1d12246c12312c9 0xcf41a8449189c6 0xd843e2433d8f1e)))) (q (q (q (w 0x14e604084f68a13 0x140229dc5fb0995 0x6440e545458076 0x15f65c0868c8af7) (w 0x28120d3c013034d 0xe5c26545d38852 0x2cba1cbc4d909ba 0x97c33145e782aa)) (q (w 0x183e30782068bf7 0x232a320c0370e0d 0xd4343464d83c2 0x1b060f8889a8d53) (w 0x1476000851d0185 0x16ba36dc35700a1 0x1841c080c30a3e 0xad415c83ba8187))) (q (q (w 0x1cfe0e980288a3f 0x7260eb814b0392 0x183e09a805f0c1d 0x96c3a0c1eb0565) (w 0x21c4b685f08f0b 0xa762b5829c8fc3 0x2c22b5c1f103a1 0xd744aa47f3803e)) (q (w 0x18d2168c2d107a6 0x18ae579862b06c2 0x18e2416c0370e71 0x1fc46f484d806a) (w 0x46c341489b84ba 0x22d40b886429147 0x22d447b864682e3 0x2e0403f863c916f))))) (q (q (q (q (w 0x244431348b98762 0x232e0f98b68918f 0x189a46ec0350c6d 0x16fa477c687006a) (w 0xa6c09d48f795d2 0x200c158826704ca 0x874307491183c6 0x246e1678a12922b)) (q (w 0x1ce243dc87b0ed1 0x104491c73509be 0x18e412f862292db 0x186630c852892fb) (w 0x28424c2c0410d31 0x137c3be499788fe 0x266e0f1899a933b 0x200a3b0c4df0ec1))) (q (q (w 0x18624d8cb1d104e 0x100c2c346198916 0x3ac55e49bb880a 0x1bc402086849397) (w 0x27a602086f093af 0x135a4f5c3570f91 0x231a21bc4370866 0x95c12948c7824e)) (q (w 0x27c641c8b8a93db 0xaca508c02d009d 0x2b72509c10f13e2 0x28ce009808f02ce) (w 0x2aa52fc1e31535 0x20c2a24a6780da 0x28ee1508a3a94d7 0x28a251cc26d1471)))) (q (q (q (w 0xf341d74a29904a 0x2a0610d860e875f 0x187254dc4df0d35 0x10aa55fc1190242) (w 0x21145074add82ce 0x53459b4ae990ca 0x97c1ea84dc95df 0x2c3e16b844a95e7)) (q (w 0x1cea2fdc5fb0cf9 0x2d2a58dc6d904be 0x2b42362c6c504be 0x2ca597c2a7054a) (w 0xdec44f4b3784de 0x227e082866686f7 0x52259cc4e10dd9 0x138c5ba4b41836e))) (q (q (w 0x138c3bc4b5f95a2 0x1d125b0cb7f0e02 0x1cd25b2c74909be 0x1dea5b3c6f109c6) (w 0x2da63b7877716aa 0x1bec37f8b550e05 0x1c0c271877a96d7 0x1a5c271868496e3)) (q (w 0x26164c28736971b 0x2e3e36984e30dc9 0x1c525c8c4e10d35 0x191a5c9c659023e) (w 0x18f25cac10f0212 0x18ea5cbc10f023e 0x197a082c109020a 0x416082863d0226))))))) (q (q (q (q (q (q (w 0x1dc2084c7650291 0xf8c39d411385ae 0x2a6c34b4b998c96 0x2e6e1f187029537) (w 0x1c42318c6310291 0x2e6c3224b9d88be 0x2e641b087a69737 0x27a25cfc41b083a)) (q (w 0x138c37f4ba189c2 0x138c3b74ba38eee 0x241c1294ba58df6 0x2e9e1708352920f) (w 0x12ec5d4ca6f0791 0x11044ab82eb153a 0x2eb63c783769757 0x20ba5d7c2c707dd))) (q (q (w 0x2a745d44bb186ae 0x2459e4a9d85d6 0x2a762208a9c9753 0xf225d9c43b08a1) (w 0x12443794bb585d6 0x2ede49e86fe8923 0x1fda57ecafd078d 0x2d342694bb985d6)) (q (w 0xdc31c48db91b6 0x7942e34b4d8e76 0x2eee10086f283cb 0x2ef60ae818508a5) (w 0x2efe30e836b0cf1 0x2f061ab83530c55 0x1cea5e1c167155d 0x1e1a5e2c6390072)))) (q (q (q (w 0x10ec19b4787838e 0x22e611d88b8866f 0x178a597c2a3165d 0x10d416c45e38866) (w 0xfb621b83ec85b3 0x16525e3c4290979 0x2bfc1c583a1058e 0x16560db81a28743)) (q (w 0x1a525e4c22d0ea1 0xb3c4644b6d96da 0x2f3627086249797 0x1f9439c4bcf8c6e) (w 0x2f4e270864497a3 0x138c3224bd58cb6 0x77c3794bd78cae 0x147e28f871c97b3))) (q (q (w 0x1d163a283db0cad 0x1bce37983d50de9 0x2f6e3a183db0ca9 0x273a3e8c3d50fa1) (w 0x4fc2f349cf859e 0x2a740bf8ba88bcf 0x1a6a0bfca4b152e 0xf545c24a4b806e)) (q (w 0x1a1254bc5531696 0x13845674a9d9722 0x138437d4ad195a2 0x1d5a5d4c7731723) (w 0x1bfa5eec6f509c2 0x2f863be8bdf89c2 0x2eb61908bad1491 0x1dfc3a383d50ea9))))) (q (q (q (q (w 0x2f96270870297c7 0x8043794be78f02 0x8065ee8be707aa 0x1d125f4c6f30e05) (w 0x2f665ec8b7109c6 0x1bd45f5c4e30ea5 0x436086892097db 0x26025f7c4e30de9)) (q (w 0x2e5c3434bf184d2 0x47c3224bf3972a 0x1e4c3c84bf58dda 0xa3c5b98ad68f23) (w 0x93612681d497ef 0x13d23f9c26d0fe5 0x2c0c27a4bf98916 0xb5c4b54bfb851a))) (q (q (w 0x1d863b0876897fb 0x269a54fca9f0561 0xffc1fe83790802 0x2ffe2bc8802934f) (w 0x1c4a600c7a90949 0xf1c0a94c0389c6 0x1a1a602c3cd07aa 0xe14260489f913e)) (q (w 0x1c4c26f8716980f 0x195c26f865a9813 0x303627086f09817 0x227c08c810f0cbd) (w 0x1c1c087868a913f 0x304620783fa981f 0x304e388810f0d29 0x19f260ac22f01cd)))) (q (q (q (w 0x99c3a04c17881e 0x306606782a88e83 0xc1e18183070161 0x1dba570cae10e0d) (w 0x2a6a60dc77309be 0x1045c64c1d8082 0x1bb42708716983f 0x199c08b86269843)) (q (w 0x43c3874117957e 0xdfc1bd4abf8d26 0xdfe34f82cc86f7 0x232452882ef0859) (w 0x2fc431e4c238642 0x60456a4c258d32 0x2042613c1d303aa 0x5844cf8c298196))) (q (q (w 0x26c53f4c2b8136 0x301e2668c06985b 0x30be16383391455 0x1282537cbb314dd) (w 0x22e42be4bb383c6 0x22e61ed864a8afb 0xc2618c8870855 0x70602780550382)) (q (w 0x120a172c2e50f05 0x1b52619c439087a 0xdc4be4c35916e 0x303e607872c92fb) (w 0x30de3a9810f0e25 0x4043434c398d2e 0x18ea61dc6670c8e 0x47c32b4c3d820e)))))) (q (q (q (q (q (w 0x98c53c4c3f8e26 0x173c03d879894f3 0x30f60818c3c8b9f 0x1602620c2e71251) (w 0x1d4a621c4390876 0x40c3474c3f987e 0x227e44f870b0cde 0x1a6241fc83f01e1)) (q (w 0x13f2622c68b06c2 0x26c4104c4784ca 0xab60f182ac9043 0x205e10888171665) (w 0xaca402c8050e29 0x44432f4b3382e2 0x30ee61d8c3d0c7a 0x176256ac20d15a9))) (q (q (w 0x2b541454c3d865e 0xac0d14ad5851a 0x5660f981589893 0x116a625c2f1101d) (w 0x1792626c2f102ca 0x10843cd45e584be 0x1dc40a686e68f37 0x314628b8572989f)) (q (w 0x19dc629c1190ea5 0x19e408c875498ab 0x1dbc3e2865698af 0x1d64087869c8edf) (w 0x1b74087868298b3 0x23de21088f698b7 0x1b3a62ec1d10051 0x15f43414c5f8082)))) (q (q (q (w 0x104014457d9702 0x210642083ba9703 0x178a630c2d70775 0x318e25284a30366) (w 0xa2632c827083d 0xac42b281d710c6 0x1b4604d86d098cf 0x72a634ca490e71)) (q (w 0x3144051416f82de 0x5dc2f14c519006 0x5be0b7859882ef 0x1dc051805701e1) (w 0x1de18d834e80af 0x18da2ccc45d15e5 0x47c32d81210be6 0x178e38b810f0d36))) (q (q (w 0x1d5a024c04901d1 0xf2c3a44c6b8bc6 0x31b603a8c6b128a 0x3c4bb81650ee5) (w 0x196c3de80130e92 0xb3c296886518da 0x25ac2e585bf00ea 0xd84014841f0b4e)) (q (w 0xdc31b87570082 0x1a6c190877d0e72 0xc5405b80c716c2 0x1da446c8c11164a) (w 0xb1c16183cd18d6 0x221c5a34c6d873e 0xda41b3873907da 0x16fc20f835706c2))))) (q (q (q (q (w 0x1c9c29385230f62 0x258a1f6c78118d6 0x4940174c6f968e 0xc5e18b84f498e3) (w 0x31b46088b010715 0x134c27a40c5818a 0x31d60a1849518e7 0x9a407e80890cb5)) (q (w 0xd8438b87810f8e 0x31ac27a8757098a 0x39c63880e298ef 0x1d5c2288c6e98e3) (w 0x31ac63b848b08fa 0xb341868303079a 0x3192637c7690efa 0x1e044798c7786c2))) (q (q (w 0x1da43de865b0eae 0x1c5c1c58c79879a 0x1ce43be8c6f0522 0x31c190831f1822) (w 0x31ac0628b611552 0x286456140c598da 0x21143b9886f0dd2 0x172c2df82d70a5a)) (q (w 0xd84014841f12d6 0xc0c186877d0082 0xc8418f8739059a 0xf34635876916c2) (w 0x11fc18b4a19862a 0x2c92637c28b051a 0x31b450c8c7b8716 0x1d5c3a480c50d36)))) (q (q (q (w 0xc8463c8738818b 0xa441518b61063e 0x13d423e8a6e9433 0x1f1c3e284c50ee6) (w 0x2d84190873906c2 0x31e63be8781079a 0x31bc1458b03062d 0x9a463c80c91342)) (q (w 0xb343de83030cb6 0x1e043ab8c6d0ed2 0x31438b877d1432 0xdac3e34c6f98d6) (w 0x4a4374863704be 0xeac11b80e9169e 0x13d418b84c509a6 0xb0419c833b07de))) (q (q (w 0x1e043be8a1918de 0xf3463587570e2e 0x1ce2062c0c518da 0x2094417841f06c2) (w 0x200c5f885770ee6 0xc2432d877d04d2 0xf343b482cd0f7a 0x28660628b5c8757)) (q (w 0xeae3ab83ab0f01 0x121a5a7c2a718e9 0x1b3c0d083ab0926 0x312c3b943ab96c2) (w 0x9a439c83610f8a 0x196c3ab8781125a 0x1ef4184830d0efa 0x11ba186c769059a)))))))) (q (q (q (q (q (q (q (w 0xb0427a84d3027e 0x2ac3dc4c6f8926 0x2b3c1a281890316 0xa9406e80df01c2) (w 0x10b40b2845918de 0xeac186849312b2 0xefc1de8717169e 0x2d841fc8a2b07fa)) (q (w 0x31ac63680c51432 0x8a41b38986818b 0x107c20d84630736 0x1ec441284dd09b6) (w 0x200c62885730aee 0x2564166422984d2 0x21441fc8383061b 0xd843ab43458ed2))) (q (q (w 0x266c1488bf88757 0x17142bc88810562 0xd840f1841f0b96 0x81a50cc5e3077f) (w 0x8a22abc4cb0aae 0x2fc43b9895700ea 0x1c9c3b3878107d6 0x314604f8757079a)) (q (w 0x24445a380a10ae5 0x151431b8a330bfa 0x21c04180350dd2 0x1ef41f680f10e92) (w 0x19ec05b865b0d36 0x29cc3c08c511176 0x1da45268b61018a 0xb0c35987270ece)))) (q (q (q (w 0x1ce41cf838d058e 0xf341d483a71432 0x2863be87570bc6 0xfb618483031259) (w 0x291c3eb8237184d 0xde442283b68bc7 0xde43eb492d8c06 0x28ce0b082529433)) (q (w 0xedc50cc4c51431 0x191c03f86d498a3 0x5c60b88c3498db 0x19ba61ac1c90485) (w 0x31be38586f50ba2 0x20ee03d81071075 0x40c01d853901e1 0x173e08385ce98eb))) (q (q (w 0x2a2a63cc1e313cd 0x2c6c3834a8b833e 0xf6c03e83b698fb 0x32062c78a5a98ff) (w 0x25122b5c19b0ad5 0x2a2c0144c83820e 0x321e07f880a990b 0x208e00c808f1045)) (q (w 0x1374159849d083d 0x148c3d8856f0b7e 0x1ea42514c898a4e 0xc6c52b47a986c2) (w 0x295e1b8835106a6 0x107a645c36b0839 0xc7c42f4c8d86c2 0x4c0074c8f8926))))) (q (q (q (q (w 0x2b541f984c09923 0xa22649c13f041a 0x268c3884c958346 0x88611086ea992f) (w 0xed41c984ab0995 0x137c3724c998bfe 0xdf403c8a1e9937 0x211457483b5057a)) (q (w 0x107c2df84e310ca 0x894450407985ae 0x15c0518173035a 0x311a0b9c0a50566) (w 0xac415781e703d6 0x7ae06683fa83cf 0x73c57381bf0211 0xa040ea42258466))) (q (q (w 0x8240b08c2686fb 0x311e3b28a3315cf 0x3276135826d0211 0x311e0b08c4704a9) (w 0x309a0b9c173055d 0x327e623824b0eca 0x2dc2f183791389 0x41c26f88990efa)) (q (w 0x2543a3869907b6 0x1c543f88777158a 0x92c3b2877f193e 0x327432c8c470492) (w 0x1e663cc82ae8bc7 0x178c0cc82250511 0x896623824b0492 0x311c1268161049e)))) (q (q (q (w 0x2674004886c8493 0x67c3bb8c47044a 0x97c37642258492 0x97c40142498e06) (w 0x93637487170f02 0xa22f1cb950e15 0x78c0e541af835e 0x2676184837690db)) (q (w 0x1fea5caca4916c1 0x15e42a782b104ee 0xb3c42080f0988f 0xfe41aa80b706f2) (w 0xa4c09d4c9d87fa 0x328603a80f0993f 0x2d82510c3351441 0x104c166892718f6))) (q (q (w 0x254c1db4ca38ed2 0x329e3668772994b 0x212c654c2cf05ae 0x1041ea8cab8d9e) (w 0x1df439c83610f02 0x32b618a83790642 0xa8c27a8b031341 0xb1c52c8cad16c2)) (q (w 0x1da420987570746 0xfea52cc7491946 0x31c2656c7690826 0xa8c4d084f5037a) (w 0x13d424a8c70995f 0x32a665486ce9963 0x1c5c10083bf1955 0xc843be87390756)))))) (q (q (q (q (q (w 0xde46358caf16c2 0xc541638757074a 0xe8c52c869b1552 0x104c3a48cad1946) (w 0x103c5ae4a598ed2 0x267c03a893e96bb 0x281c0b387490402 0x21c49f4ca398d6)) (q (w 0x317a655c7490402 0x241453b873903aa 0x328c3748cab05e2 0x2dc6358489085a) (w 0x2d841fc837907fa 0x32be65586e8995b 0x2aa434d80c51959 0x328c6574cad881e))) (q (q (w 0x2dc20780c518d6 0x1ba403a8b289947 0x29441008cab127e 0x2d843a48ca3085a) (w 0x2dc554869b18d6 0x103c1fc837907fa 0x75c1f187b69947 0x2d1c0e9865b02e2)) (q (w 0x20846208a770f02 0xb9c3b98769045a 0xd14241848b0efa 0x684062842d12b2) (w 0xfe46518383169e 0x1ede5b08cad081e 0x1df439c83ab13cd 0x1c5c0b8845d03ae)))) (q (q (q (w 0x312c61e83550122 0x1edc17885d9140e 0x328c1c18b4f0342 0x31ac5b083f9195a) (w 0x26323dbc40f018a 0x281e20780c507ee 0x1043e28ca70d9d 0x1a6c0b887570f02)) (q (w 0x1df404b865b0756 0xb9c41083c91252 0x1da45038c111126 0xc7c20780c518d6) (w 0x2d843db83210e72 0x2964161838a818b 0x25aa503cc11018a 0x1d5c10080411952))) (q (q (w 0xc54635877d0756 0x1d245b083210e72 0x31450380c70d36 0x7cc02640c58f6e) (w 0x2e6c13487c68f6f 0x7445c04a0797aa 0x134403883ae83a3 0x7cc3768ad10f92)) (q (w 0x1044128bcf0052 0xd8425185f5006e 0x75c20787e50de2 0x2d8437f84950916) (w 0x4a400980ac80e3 0x24fc5e780751706 0x804376810f082a 0xe7c1c183a51776))))) (q (q (q (q (w 0x31c54e807106f2 0x1bfc24581d7016e 0x38c023802e80e3 0x1c460883a501ce) (w 0x13842078b61092a 0x1bea023c2c7018a 0x117c01482cf101e 0x26ac020896b08ba)) (q (w 0x263454e8201021e 0x1bc4063831506c2 0xea437683fb11b2 0x1c626283a3075a) (w 0x11c27a8be70dfe 0x138437c840f16c2 0x312a023cbdd018a 0x256409f842d08de))) (q (q (w 0x28ac24384d30342 0xb34249831f09ea 0xebe37c840f169e 0x2f9c37f807117b9) (w 0x1be42078b6109ea 0x2a7458b8b8080e3 0x1bc456880c708fe 0xeb426883fb11b2)) (q (w 0x125437c840f0746 0x74437843ad96c2 0x2a9a20ac32108fe 0x1b4c4cf816102ce) (w 0x80449f8075010e 0xfe41bc83831776 0x31c54e810f082a 0x17d65ee8b61016e)))) (q (q (q (w 0x32c437881d11539 0xff41d2832108fe 0xeb437685f51822 0xebc163804700e2) (w 0x314270840f16c2 0x1d400c80ac808f 0x43c4e2893f17aa 0xe0c5dd820117ba)) (q (w 0x13a038c379073e 0xdc5e7801506ea 0x2d843f286f1058e 0x3740708a9d00e2) (w 0x207c05b80c701be 0x129200ac40f165e 0x1824014888103c6 0x11740c28af3039e))) (q (q (w 0x203422c84810da6 0xb5c37d815f0fd6 0x1bfc1b0884b059e 0x80410a8bdd0de2) (w 0xe0c18a83211776 0x5460883fd06f2 0x1be42078b6117ce 0x11c597881f054a)) (q (w 0x2aa00ac0c509c2 0x2f540c581890122 0x10b42e782f108b2 0x2b140ab89590da6) (w 0x121c54e82150342 0x31c06f80dd1456 0x124c493831f016e 0x207c5978015059a))))))) (q (q (q (q (q (q (w 0x11c14882a5054e 0x138437c840f16c2 0xfdc2434015818a 0x26c56283cb0342) (w 0xb9c5ea85cf0da6 0xb0437c8b611882 0x1edc5e74047816e 0x1bc402080370052)) (q (w 0x2d840238a2b0642 0x85454e801d0586 0x2d3c06380dd01c2 0x103c5b080150586) (w 0x2cbc40f82a50522 0x1f2200ec0c509c2 0x2f545cd88f3104e 0x31041c5404797ce))) (q (q (w 0x1c616182c10df2 0xd845fa8c6511e5 0x1bfc5ee8be71736 0xc84378807117aa) (w 0x207c00e8c1107fa 0x13842078b610522 0x31c200ec015018a 0xd8450340dd818e)) (q (w 0xc8401786f10252 0x2d841fe80e701c6 0x37454e810f17ce 0x1f1c1b086f0805f) (w 0x2f545cd826906aa 0xfdc1c5807105ce 0x2f9a06fcbe70586 0x1d42d340e1940e)))) (q (q (q (w 0x4a462080ab0402 0xdc5e7801701c2 0x37c3f286f106c2 0x2a74087802f016e) (w 0x134c11b823901ba 0x1bfc5ee84c50dda 0x138437c801d09ea 0xb0c5a782c1018a)) (q (w 0x762078b61002a 0x72017cb450de1 0x75c3d440dd89ce 0x8043f284150de2) (w 0x43c620838b1456 0xb0437c8bdd0dda 0x122c20780150586 0x13845b0801d0dfe))) (q (q (w 0xcac50b40df818a 0x2e6c0bc8047114a 0x1ec427086ef0dee 0x2f9c13482af0ae6) (w 0xaca023cbd5020e 0x172c14e857903d2 0x38420f84650992 0x1a8c37b836112c6)) (q (w 0x2e6c5ea8be704d2 0x43c023802f09c2 0x33c06f8bdd0dda 0x1bfc245801505e6) (w 0x3142708b61003a 0xa436686fa803b 0xe2c1df87c505ce 0x9a45cd811f06c2))))) (q (q (q (q (w 0x2f9c5ee86ed17aa 0x54161840f00e2 0x31c60880dd0dfe 0x2a7455483210de2) (w 0x3142708b61003a 0x761ed8bf0802b 0xbe12f89331025 0x1852023cb470949)) (q (w 0x12ac1db40718546 0x12b425a831c818b 0x126025804881bb 0x26bc1ea84ad09b5) (w 0x386467802881bf 0x1b92073c1d703c6 0x97c4d186e90846 0x117c26a89e70f26))) (q (q (w 0x75c0f1873e839f 0x3460d81cf03a3 0xd841e482cf0bb2 0x97c64d86e8839f) (w 0x313460d845f09ba 0x1042e180290f62 0xd840e783cd083e 0x10bc60489231536)) (q (w 0x158430180de839f 0x1f0a06fc5b9108a 0xde425583fb0802 0x17c405b80df1586) (w 0x143206fc3d51912 0x178a10ac5df0c1a 0x2fcc327868f020e 0xeb619d8030854b)))) (q (q (q (w 0xebe02881bb0345 0x105634c81e30d0d 0x1d3a211cacb0e6d 0xd943aa447f957e) (w 0x13408543658c56 0x67c24244b581fe 0x200c078869889cf 0x3282286c5790a5a)) (q (w 0x20c07845e38a46 0x5f444c81488beb 0x18ae03f83b88c2b 0x247237cc00d06a5) (w 0x11ba3d4c00d0016 0x1ede40684591292 0x12fc1fb84eb1485 0x207e107842b128e))) (q (q (w 0xd4c1aa87b71192 0x1ede3d4820f0012 0x12045728a3b16a1 0x83c12a815b148e) (w 0x209c30284be904f 0x59c1aa881f08e2 0x1ea410787b704aa 0x1f9c6138c948c0b)) (q (w 0x83c25f84cf09d6 0x2dc1bc893e8f6f 0xf6c11b88990fae 0x10ac406873b04e2) (w 0x1d4398820f0f6e 0x1c1c083872b123a 0x7439d47b78c96 0x6e45bb880d0e66)))))) (q (q (q (q (q (w 0x2dc48f8a431132 0x200c2b785231906 0x41c3db87f10052 0x254325872b0d16) (w 0x83c48e808f0136 0x1cdc52382570f52 0x1e6c436401d8e0e 0x2b9411b818f12be)) (q (w 0x1e6c51d8b768f37 0x1c1c399873b08be 0x56c0a58737148e 0x740b381610052) (w 0x297c306479b8c0a 0x200422f84d9031e 0x12fc26284eb0e76 0xa4399879b0856))) (q (q (w 0x740a5816102ce 0x95c30287370e0e 0xa200ec20f148e 0x2d4442c44d99512) (w 0x247c0dc86150c0b 0x8ce119817d041e 0xabc38c89170c8d 0x149c29187b10ade)) (q (w 0x9541198a428c2b 0x31fa119c20f04a2 0x3c4343479b9432 0x195a286c52d0a1a) (w 0x40c0888697167e 0x1ed4401469781fe 0x1ede0a18aea8f6b 0x10045bd83d50ead)))) (q (q (q (w 0xb8c1b883528faf 0x10401a89230c6e 0x248a406c2c30ec2 0x1f141ab836106a6) (w 0x1df43c088b7045a 0x1d846208c0b18d6 0x126240fc2e70582 0x54a3dbcb030f6e)) (q (w 0x313460d481f903e 0xa42178153103e 0x5942e0481f901a 0x158461a82b2904f) (w 0x97c579860d0af2 0x30243c08b47045a 0x306c0438c6b0efa 0xa4217882710b3))) (q (q (w 0x126a406c81f101a 0xd1c1b083a1016e 0x306c23c89a2903f 0x3c16782e912d6) (w 0xa432d81610036 0x207c020807500fa 0x10043be892306c2 0x16fc3c9875707aa)) (q (w 0x1ba43c08b650fae 0xba63bc8c6b101a 0x116c0eb8357008d 0x11e0b081d306a6) (w 0x24442a280b90be9 0xba417180470052 0x17142bc852d1102 0x103c3eb867b0b96))))) (q (q (q (q (w 0x1d9c39386b3085e 0x2d94635877d0ef2 0x20343748c090f02 0x306c23b8b2085d3) (w 0x1de40a5816710da 0x11de2a588810efa 0x95c13489df0cb5 0x6c00744798f02)) (q (w 0x2514078865b00ea 0x11e4401856f0a46 0x29ac07845f58efa 0x11dc2ba85291222) (w 0x1d9c39386b30bea 0x17da23bc7810efa 0x11c23c81d31646 0x2dc23b802902c2))) (q (q (w 0x31ec1fd82e30cf6 0xe2c60482e90bd2 0x31ac3be842f16ca 0x203437482c30582) (w 0x26c1ef404796c2 0x306c0b3845685d3 0x3024174802917e2 0x302c1e6830f0f02)) (q (w 0x26c62088211546 0x2034374804705ce 0x31ac3be8761085e 0x32c36140478582) (w 0x68c0a1821285d3 0x3044472430f8bd6 0xe2c1d0808909f2 0x32c58080fd01f2)))) (q (q (q (w 0x2d8416180470d36 0xf7e3d88af2808f 0xabc3ab8b470ae6 0x231427a82911352) (w 0x1df42178a730742 0x302412f8b6518d6 0x1e043b0804710a2 0x15bc44482b288ef)) (q (w 0x17c441f85230296 0x2dc0658a9b010e 0x1e04604825f08ee 0x2d943748c6b0f6e) (w 0x2d6c42c447796c2 0x31ac3c0825f0566 0x2c6456744799812 0x11e22f4c2a1050a))) (q (q (w 0x2a6c2f885230ade 0xe2c1d088bb016e 0x2d8423b82c7149e 0x1d84023885118d6) (w 0x186a23bcb650dd2 0x11e6065830f861e 0x17c4291856f0499 0x11e454d830f016e)) (q (w 0x2d845b284770052 0xc3e3748c6b0efa 0x2842b785e30789 0x252c604824d05da) (w 0x31ac3be82cd0706 0xc3c3b0804710a2 0x2d8423c8a9b0052 0x18dc1b880768143))))))))) (q (q (q (q (q (q (q (q (w 0x1d8402080351246 0xc3c0508077858e 0x2d8423c8a9b0052 0x1dc16640a1816e) (w 0x2a6c0508a730706 0x11c5b0802908f2 0xa2a03bc30f0ec2 0x279a050ca7509d6)) (q (w 0x97c1b0824d9112 0x1e043ab8157168e 0x13d414f8acf189a 0x6644918c090142) (w 0xff430d88310672 0x2144635877d085e 0xc3c3748761008e 0x31ca050cb6100ee))) (q (q (w 0x2440e743c58bd2 0x306c1b087c50cb6 0x248c3be8c4b0eae 0x11de60486e904be) (w 0x1e0423b8c4d08d5 0xc3c0238c6b085e 0x2845b080cb00ee 0x11ae17688bc8143)) (q (w 0x29fa050c30f0142 0xd5c4f381d7065e 0x5fc12f8353168e 0x1e044a58c0905da) (w 0x1dc05082cd0706 0x1df421786e9061e 0x1d84023885118d6 0x28604d8a9480ef)))) (q (q (q (w 0x2d0414f84d109e9 0xf542e386371196 0x2d9440e8757168e 0xb3424c87810142) (w 0x1d84428877d085e 0x74c0eb81d50332 0x293a187cb6102c2 0x2144635830f08d6)) (q (w 0xc3e03b8761008e 0x26c5198ae71589 0x11de5b080770ec2 0x82427a8237049d) (w 0xdc31b83c5053e 0xe8461780cb1536 0x11c42882c708ee 0x1dc0b08b610ec2))) (q (q (w 0x25aa11bc30f1246 0xf5416b896308ea 0x20743ab8c1b168e 0x1e041c18b650756) (w 0x1de421782cd1296 0x11c4288c6b0efa 0xc3c49180770ec2 0xd5c6004237846e)) (q (w 0x5fc1a883cd168e 0x1df4527831b0da2 0xba434d42c798d6 0x1d5c16389230082) (w 0x1df42178c0903c6 0x1dc3b0804710a2 0xb1e11b802916c2 0x248c19189d51839))))) (q (q (q (q (w 0xb1c11b802916c2 0xc3e3b0804710a2 0x2c00689ed1301 0xd5c44383531836) (w 0xa4635877d0743 0x1d5c1ea8c09046e 0xb3418780a116ca 0x11c163878100ee)) (q (w 0xbbc22843c58ec2 0xf14600845d168e 0x2845b2875707aa 0x1e0460481e3061e) (w 0x8dc01482c7059a 0x1d84217804700ee 0x200a023cc6b0efa 0x2cf460d4077954a))) (q (q (w 0xbc09f814b029a 0x28621781f90426 0x2d0211bc7fb1835 0xf5420d42c783e6) (w 0x31642280c4861f 0x2d943a2856f106e 0x44403a809b055e 0x56c605825304d2)) (q (w 0x2dd4604829112f2 0xa8c33b829f0542 0x2d8402384df0ef6 0x40c0658a9a878b) (w 0xa8c33b8c090d2e 0x11de5b0804709be 0x1346161838314e5 0x31fc1db82df1535)))) (q (q (q (w 0x1d1448b84ab0bc7 0x11c26f8b6116ca 0x22444b645e99816 0x95414180fd1536) (w 0x21143d885e90136 0x444157856f0ae6 0x9b40c3817d1816 0xa4401483c504ae)) (q (w 0xa7c1508b751812 0x1dec5b082a30cee 0x2b120c3c04709be 0x2dd40c3815506fa) (w 0xa7c02384df0542 0x25e45ba415596c2 0xa7c02384df0542 0x21142f1418796c2))) (q (q (w 0x20dc15784ab0ade 0x61c605874504d2 0xa4423b815516ca 0x137c3bd8b611812) (w 0x3743bd4155808e 0x5543728b651136 0x137c15186770222 0x2d846048291008e)) (q (w 0x12b4453875281bb 0x2c0454d807b11be 0x15cc3d880dd0ef6 0x554372825d055e) (w 0x137c15186770222 0x2d846048291008e 0x12b446088de81bb 0x97c0658291106e)))))) (q (q (q (q (q (w 0x11c26f81550dca 0x35a0c3cb611812 0x2d642818069004e 0xbec4dd85150a0a) (w 0x13743a987c90836 0x14843d888250102 0x15cc2bb8a9b11be 0x12b426484c70ae2)) (q (w 0x314c41b82af030e 0x1abc3af877b04be 0x19dc60482910e46 0xa845ba816b0546) (w 0x5543728b61053e 0x9e02384df01ba 0x12b422289cf11bd 0x306c5b4845f0952))) (q (q (w 0x15cc3c987b1144a 0xf5415781530ade 0x2cc43bb877b04be 0x2dd46048291085e) (w 0x554372829f0542 0x9c1e6804709be 0x11c26f875316c2 0xc436d841c830f)) (q (w 0x1cd4192840511a6 0x31d4020807510ae 0x1abc3af80b701e2 0x55437286770e46) (w 0x302462a81870052 0xa845ba801f0546 0x37432b8b61053e 0x17aa00fc04709be)))) (q (q (q (w 0x2094319801f0426 0x15dc0a980350a46 0xf841ee8a9b0ade 0x1d4c23c856507aa) (w 0x61c01487770ef6 0x30240aa802718aa 0x2d84148829f0546 0x8da00fc04709be)) (q (w 0x15bc39a87bf02fe 0x37c401804102a6 0x97c0c78a9b186e 0x10bc3728a2f08f2) (w 0x1d4c3bd801f16c2 0x1ddc604802903c6 0x30b2013c04709be 0x59c22a40dd8ec2))) (q (q (w 0x10bc22e845f1836 0x11c26f877b0eee 0x5541d08c0082ab 0x1cd406e8b6507aa) (w 0x1d4c3bd8c370082 0x137c3bb8c0903c6 0x6f427a40dd808e 0x22ec14584310346)) (q (w 0x37454d80cb160a 0x7c5b08029004e 0x13d419c8498804f 0xfec1fe81990862) (w 0xcba0aac28d0516 0x2dd412782550302 0x7540b08199050e 0x55402384df02c2))))) (q (q (q (q (w 0x5fe5b0801f004e 0x13d43db846b039d 0x97c06f815311b6 0x32444f86e51536) (w 0x30243bd87530196 0x9c0aa817f0eee 0x11c26f8b61003e 0x1dbc0f98bc0830f)) (q (w 0x61c048800b065e 0x37c5ba8153189a 0x28bc54d825f0332 0x5fc065889f0dca) (w 0x10bc01381550192 0x1ddc604801f16c2 0x11c26f87530ef6 0x5fe64480f0804f))) (q (q (w 0xa2c1f1807b016e 0x2d8462082131816 0x1d84428840b003e 0x1b9412f80df02a6) (w 0x9c20786770232 0x1ddc604877b0ea6 0xa2a0c3c04709be 0x61c54d80cb0426)) (q (w 0x171a0c3c01f16c2 0x25e4319809b165a 0x75c5a081f31466 0x5840e98c2703aa) (w 0x61c40e8c1b08be 0x1ddc5b08761085e 0x103c33b81190ef6 0x11c26f8753004e)))) (q (q (q (w 0xba454d41879812 0x61c0148b6101ba 0x52c2e08c1a81bb 0x15bc3df81cb0ff6) (w 0x28bc12f818f1006 0xa40f180dd0dca 0x103c33b8119030e 0x1d84217802710a2)) (q (w 0x1ddc604801f16c2 0x11c26f87530ef6 0x43c44e8a9a804f 0x1d4c6048b6101fe) (w 0x325206ec04709be 0x2d840e381e30142 0x50c3bd8777003e 0x28602384df0dca))) (q (q (w 0xcb422282f90c59 0x131c4f38af309ba 0x2da422f8b1f0952 0xbc0a58b3d1836) (w 0x1e4c3bb875f085e 0x22042b987b10ade 0x1dec12f82b30aea 0x2cf20c3c04709be)) (q (w 0x61c2568b6902ca 0x10bc15985730f62 0x1b9412f813f0ea6 0xa402384df0ef6) (w 0x73a0c3cc090142 0xcbc06f815314fe 0x1d4c3b080cb1536 0x1ddc3bd86e504be))))))) (q (q (q (q (q (q (w 0x11c26f818703ae 0x374050802916c2 0x4aa06fcc09004e 0x144026878b0162) (w 0xcbc018801701fa 0x8bc2058851081e 0x37c14581551132 0x61c0eb81ef0c66)) (q (w 0x2d843b080a10052 0x137c3bb8c09003e 0x3740138143008e 0x95c64489448143) (w 0x93c5b28c0b165a 0x2a6c0b08ac515b6 0xa2c64a80b70196 0x50c06e80a10412))) (q (q (w 0x1ddc3bd8753004e 0x11c26f8b611812 0x354157401f803e 0x4c09540278146) (w 0x7a023c05300a2 0x1e6c38c4053948e 0xabc32387090c2a 0x149c29185b30ade)) (q (w 0x136a050c25701e2 0xf6c42287b118a2 0xabc34e856f0ae6 0x28431e868d0d0e) (w 0x7c14882571876 0x23c04a82a300a6 0x200448f80b70136 0x1262050c075003e)))) (q (q (q (w 0x324c43784f51332 0x133c50181a30856 0x1ea409f8143028e 0x181461340dd803e) (w 0x68c06fc1d30302 0x37400f80530496 0x14c3f380a1050a 0x6e406f40dd811e)) (q (w 0x37452188990bd6 0x284029824b003e 0x1a6422f87b48143 0x376020869d0d2a) (w 0x1c541ea83610f8d 0x12d406e87190e16 0x20042ca81bb02a6 0x140a480290542))) (q (q (w 0x10fc00e816102ce 0x12fc0578a83098a 0x24740be825715ba 0x32c029801f0142) (w 0x14e00f80a10466 0x245a050cc030dd9 0x37626284c3125a 0x1bfc37a811f0451)) (q (w 0x8a206fc6ef0dee 0x1c8c3bb8753187e 0xa406f84e30ebe 0x2f6403a84a702c6) (w 0x22c5eb80a10132 0x7c1278b7104a2 0x37425f40df80a6 0x2f6413480df0856))))) (q (q (q (q (w 0x22c0a98bd716e2 0x28412880750132 0x280a06ec053003e 0x7c0be827115ba) (w 0x95204fc09f01ba 0x2fa204fc09f012a 0x37e0a983d517d6 0x61e00f83cd144e)) (q (w 0x23b20dcc08b1469 0x3fc093857902c2 0x131426d80fb0c1a 0x61c0dc842b097e) (w 0x27c5eb808b04aa 0x95c029801f0142 0x27e0298b7101ba 0x34435186ef0a39))) (q (q (w 0x15c05182790042 0x15e4296851b055e 0x41c49f83b70b72 0x1a8c28e40dd80fa) (w 0x28c13c802101a2 0x14b428d80f100ae 0x2dc426d88370c1a 0xde415c84c1098a)) (q (w 0x41c00f807d01ba 0x1f6029809f171a 0x1f20c3ca27003d 0x2f5c2488bd904d2) (w 0x1f602980a116e2 0x218c01488031745 0x18342bc82b303ae 0x13041e684c509b6)))) (q (q (q (w 0x2a0c1c481870856 0x284083826900fa 0x27c5c6801f16e2 0x130203ec05317ae) (w 0x2d9a0c3c4cd070e 0x43c5f741b98082 0x18ca0ddc0a1186e 0x252a0dec62509c6)) (q (w 0x2b7412a41cb91f2 0x1f20e7c07d011e 0x27c60f423395b6 0x8ce119802900a6) (w 0x1f1c1ab86f904a9 0x2fb4262880904ae 0x1d41198b6701be 0x73c5418b71097e))) (q (q (w 0x136a119c053003e 0xedc42286030fd2 0x12fc2628b7101be 0x2a0c24884c306f2) (w 0x8cc029801f039e 0x2fb406f8ca4839f 0x23c0e742338922 0x27c5c681bb00fa)) (q (w 0x61c00f405380a6 0x2f5c2f981bc80fb 0x6ec08f8121171a 0x19da04fcbed0142) (w 0x166a0ddc66509c6 0x227444f41cf8546 0x27e04f81cf01fe 0x134211bc2c11881)))))) (q (q (q (q (q (w 0xae41bd424b8596 0x9e0888026849f 0x8da114c3e30451 0xbc42154237858a) (w 0x1d41c48a830796 0x7c2f880f102a6 0xf344744271813e 0xa0e1c48a270982)) (q (w 0x110c0a8804105b5 0x160c1c08063048a 0xafc42b85410b56 0x106c20283911376) (w 0x13cc1fd428585ee 0x245426d42cb8516 0x4ba192c021135e 0x15e41578ad703e6))) (q (q (w 0x74c59683b70b72 0xa3c5b983b1013e 0xa2c02981710522 0x7c27584c106f2) (w 0x1d407c828b00e2 0x155a038c0fd0012 0x90410e839d00b2 0x1fc13185690146)) (q (w 0x16e42b0851b07b6 0x1c219cc8450c06 0xa840d140718196 0x1c4065894f051e) (w 0x68e065856680e3 0x31c446407180e2 0xdee4908ba2851f 0x49c1e68bed037a)))) (q (q (q (w 0x22403988ab0162 0x3944c8862086fb 0x31c20781231552 0xaa21bec13d06fa) (w 0x15dc412837d051e 0x2240eb81810566 0xc0c007437d827a 0x22ac0be808907d2)) (q (w 0xe8603e8089015a 0x19342bb882506f5 0x6f458b8029078b 0xe840938bed01be) (w 0x6941be828f00e6 0x1f4044809f027a 0x14c5c78b7104be 0x37c1e281bc86fb))) (q (q (w 0xe865b8812717da 0xe84055896500e5 0x27fc5d143a18112 0x5945b38ba505ae) (w 0xc2400783530296 0x37c05883e9060e 0x2241d8828f00e6 0xe84014430796e2)) (q (w 0x27c1be826f060e 0x2dc412f807d0762 0xc1e0298071171e 0x15dc412837b17d9) (w 0xacc0f78ba286f7 0xc1c00981bd06f6 0x14c5c7825f013e 0xec40388b7101be))))) (q (q (q (q (w 0x6f41bd82ae860f 0x133c27a85f30522 0xdee0a38851003e 0xefc5d2888716cd) (w 0x257447a437d9302 0xcfc5f6837d0052 0x21441668ba306f6 0x2e3c12f8089013e)) (q (w 0x133c0a3813f00a6 0xdee0a181a5003e 0x7bc1bec95d0c49 0x172c2bc82b30ba2) (w 0xc8c55481bb191a 0x200c26c432396ce 0x161453143a18566 0x107c15a839b0656))) (q (q (w 0xed421b84db0836 0x21143d888251026 0x15bc2b985771066 0xb8c007814b0742) (w 0x6c5d18bed0646 0xde41bd82c105e6 0x50c26781a50982 0x1f412f80df060e)) (q (w 0xec404f801f16e2 0x2240388053171e 0x9c06381ba80fb 0x10042bc851b07f6) (w 0xc743e1860d06f2 0x9e12e807f122e 0x158415782750481 0xedc2dc83390af2)))) (q (q (q (w 0x9c26284c106f2 0x9745b88bd917da 0x129c03e8bd700fe 0x2e3c1d8809f003e) (w 0x1612013c05300e2 0xe6c17d813b0dde 0x5b413a821b0656 0x10dc26d84dd0262)) (q (w 0x180c12182410836 0x16e442285610b7e 0xf541d88233076e 0x25740de407d835a) (w 0x1d7c27186f6837b 0xabc03e82b28467 0x97c1db85b90af2 0x138c377407d87aa))) (q (q (w 0x261a191c723060f 0x107c17a832b0736 0x20941da84db0836 0x15cc2bb88450f62) (w 0x28217ac3d50ade 0x1f0a013c071004e 0xf6c06e407187aa 0xde403e8bec81bb)) (q (w 0x9c5c68087013e 0x1f60508053171e 0x22821bdc3b101bd 0x18401081310436) (w 0x90456181ad02da 0x211415985f10486 0x180c2bc852d0ac2 0xdec41b84db0c1a)))))))) (q (q (q (q (q (q (w 0x97c03e84c1098a 0xc8c119809f003e 0x9c5c680870142 0x1865b88053171e) (w 0x1f6150829f16a1 0xa8601b88e70c71 0xd439d8a570c71 0x2e9a1bdc76d0082)) (q (w 0xbbc4078b15030a 0x13d430c85f08743 0x2a5c56a8c93016e 0x2d203ec3b100fa) (w 0x6040f98073025a 0x6dc03e813f0032 0xf340e981d503ae 0x10ac0b283b1165a))) (q (q (w 0xa41d0873b06c2 0x73c3bf842b06f6 0x18404f8759097e 0x1bac013869d0eda) (w 0x1f600f838700a6 0x32740ab82a10e75 0xa2c0cc83f71696 0x21c27584e90512)) (q (w 0xdc442642a1899e 0x277414543c58eda 0x2e0439d83c509d6 0xe1c03e82a10052) (w 0x14c00f869d0dd6 0x1f60308027013e 0x1cec1e2883106fd 0x2c2a150c76d0082)))) (q (q (q (w 0xa2c5a58291129a 0xa8401489ef16e6 0x24fc2dc80b70af2 0x1c640438ac3070e) (w 0x14c00f869d0dd6 0xde40308027013e 0x2dc459407d80fa 0x21c2dc893f0af2)) (q (w 0x2b3408d82a19586 0xb043fb894a8237 0x13343b684e90606 0xb1c35c4303803e) (w 0xdec01b80290c72 0x632163c76d0512 0x13ac16340198032 0x1841fc831b0e76))) (q (q (w 0x10ac26780270d3a 0x130426682cd0986 0x7c03e876d10a2 0x1304274894a831b) (w 0x634160801f00fa 0xdec014418d868e 0x7c261842b0742 0x9c34e818d0e76)) (q (w 0x7c03e84c1099a 0x6361ea8ac080fb 0x172c2bc8b5b0561 0x130c215809f191a) (w 0x1b9c03e83d5003e 0x14c295825f1702 0x26fc5fb42c780fa 0x255422e80b7059e))))) (q (q (q (q (w 0x1c541b089ab0b4e 0x21c1bdcb8107aa 0x27c16386d5078b 0x130c295842b098a) (w 0x14c00f80610982 0x235c34142c780fa 0xdc0ac86228863 0x2e04144819916a2)) (q (w 0x21c12f837a886f 0x10c41638291086e 0x131404f80530a56 0x9c03084cf0856) (w 0x7c261807d0982 0x1b541e2870a858f 0x1b040ac8b5086f7 0x5661ea80370c5e))) (q (q (w 0x1834145852d13c9 0x56441b84db0522 0x1f1a0acc0410052 0x56442986dd1106) (w 0x1f1a0acc3b106f6 0x56434783d5188a 0x131404f8053058e 0x130426784c30856)) (q (w 0x9c030807d068e 0x21c6304159803e 0xfcc4a08060858f 0xf54385437b82b2) (w 0x14fc16b8150878b 0x140409c8b8b0776 0x17c3078833108a 0xabc46f856f026a)))) (q (q (q (w 0x8405b828b0522 0x21c13980410be2 0x8840b2891a80bf 0x21143d883b509ba) (w 0x323401485bf0b86 0x14c373811b0dba 0x1f40308027013e 0x214c0ac8379068e)) (q (w 0x2c5208dc3b100a6 0x17c291856f13f2 0x1c2c38f87510052 0x129c1ea822d031a) (w 0x1f40308027013e 0x46c00f815906f2 0xc94150870480bf 0x16e442285610c06))) (q (q (w 0x21c02f8ac3127e 0x27c00f84a70236 0xde403e806104e6 0x3234347405f82b2) (w 0x203a08dc5bf0d32 0xefc26e802908ba 0x1f1c2e184c50f62 0x1a643478361191a)) (q (w 0x21141da82cf16da 0x1a1c1bc83470236 0x46c1ea868e8237 0x1f4013809f00be) (w 0x324202fc37b02b2 0x1b8c020802902ca 0xedc16782d700ea 0x32342df8845076a)))))) (q (q (q (w 0x10c44be86dd0dce 0x5c404f8379004e 0x1f402f825f02b2 0xec412f885300a6) (w 0x46e029807d00be 0x21142df8c8d0e29 0x1b5438583d51586 0xde402f84310236)) (q (w 0x9c04f805302b2 0x984142405f80fa 0x156c2df84db09ae 0x25c429385230f62) (w 0x131433380b70be2 0xde42608b2507f6 0x1c34382809f094e 0xf5402986d5010e))) (w 0x46e00f806100fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(10,16241868957),(12,8560118009301034123417),(14,133603213631566),(15,1982698),(19,128654807130199),(20,1425454),(23,36572404367797585294180384),(35,7674638255069479444620),(36,66498631664601462463430801),(41,15704973490),(43,708186330525489717430808944659),(47,128654806540367),(48,128655344156759),(56,36574286124867380379582496),(59,279794095989347741577211330592),(60,155185875094005305429377127046689518272544),(62,128654806810711),(79,15704932385),(80,15704997952),(84,7933045809333962793113),(87,133605830910133),(97,34457485285851971472023562),(98,15237537589268316872726),(108,212523165492200682788326650029407069528578917757329434),(109,12215115830),(110,460550267830307604527801688089),(111,1053959973032108121),(112,13356105774),(115,109408990797873),(122,87971601793177),(130,711654513232846881),(132,98967590600816),(133,10604380193),(134,12987016787981636984849),(137,1035889492785487943),(139,85771571437601),(141,579422435873114560496180658207),(142,36574175471427282584936465),(157,14905419600110310195234),(167,1324087980348211239),(168,1324114368627277863),(169,1753174),(170,8634067121780735467674),(183,411078048925822023393198867443441444667426),(184,12215058489),(185,239478555724302879372056982676053456799775627191435274),(187,297137347494716231541116469282),(188,4464548965583463874585),(191,20106865588719031604152231754050256918),(195,16309199026),(202,264949393987766175309473579026),(203,10994736881380184383498),(209,12550660249),(211,936845490053652625),(215,1058448728715903022),(216,1094493471136932041),(220,1053955574984990751),(221,128655343976476),(222,8633913983448204361744),(224,7674764356958557446280),(226,129206173802669),(228,401447),(229,70730683834125241235898569),(231,12550815901),(232,91267048939569),(237,1058472916629209118),(239,837753099548024890),(242,34155991763778151293124625),(243,7870367244415686452791706793541649),(245,990907379225968796),(255,11437247068317056942099),(256,133055269781593),(258,11289920813158069854226),(259,11289920815357093109778),(266,130568453148416927244681254),(272,113647513365766309310562358),(273,129206509478033),(274,102816619552880),(276,164715609380834053906844411840907626881046),(277,963870386016690230),(280,133605831139509),(281,15704997989),(283,14430052505),(286,1589806406348177440),(291,12416606375),(292,102258474164279),(293,14430150810),(294,433329188340829682329876627488),(295,284756435391235138336973930506),(312,10552591550334894333978),(321,13873046036348480200760),(327,87421711753366),(334,247606446115881701997610811420),(336,31074314888285602602824292065740062751),(338,10604445729),(342,11806425149670160793647),(351,14794739153262386675778),(355,103366957998188231465033759),(357,1103497369977503898),(360,3579060206902842753046),(361,1950089428668399654),(364,32947139713123221101887532),(365,1468229558850879559),(366,1468229559387750471),(367,12550660119),(368,15638077608),(370,73450766964290252902662348),(372,12550856863),(378,436942666012363546083359398864183630397472),(384,133605092892873),(385,9039958557741591109752),(386,133606300901577),(387,12483125315),(390,1058471271925973192),(391,12987052816778924843040),(395,8929287102147990094003),(396,1486246156249423882),(398,4464634531228745654297),(401,15704997955),(402,4192962067565624963148821973904522993954185243),(404,13245271208861257801798),(407,11812593815),(409,14564376781),(411,133606300901530),(412,849263441162063704976221536281),(414,121509928059024),(417,103916332564659),(418,73148683074331435402330226),(422,13577348635934461657136),(423,118211460325578),(429,1094503916497232047),(431,1058472918575931567),(434,13825605713),(438,2028478670243140771177216585777168),(440,1026937277300465809),(446,6862904951883411439632),(447,1026937277233357004),(448,1522279351851835410),(459,113652751966364216383176756),(460,15089733922307694649371),(464,15503843503),(469,1089933789570408527),(470,111611974221965),(471,70729835085719673299411080),(481,13577312602188029632529),(482,66526426882112),(495,127243907094933251748798519),(499,1860102650487038022),(501,14564376728),(502,129207180583113),(506,129205167055017),(521,125359158263965),(522,86864707313694),(523,1396207697397170198),(529,113254932553775),(530,1058470171139063982),(531,194621209395299),(533,15705358563),(534,16242229475),(535,16242262243),(536,819742001720664094),(548,113260301647919),(550,153824247165813226898073070772647151149090),(551,10884029392041627942946),(563,13282196222757367775272),(566,15638249640),(567,15638003880),(569,127008761045158),(573,15503999159),(575,15369224225),(582,10671595673),(587,14647165200672710262850),(589,29319845686869884500394006),(599,927841585306673206),(600,93696068076206599713513494),(613,1675403390463148084),(617,134706416484532),(618,1020099166546597742856454406176),(626,213862662881338),(627,1062978719843836079),(635,1751936541212688394),(636,13960339607),(637,1769950939722170378),(638,14315123789751604543522),(639,2312442300355490579888528234397714),(640,1823994135250616330),(641,1842008533760098314),(642,15089887040847405711394),(643,279805884750272098667825020966),(644,299615645461932311582263738393),(645,3514655),(646,130872049396638320183951382),(650,3350805),(651,3449113),(652,3514649),(653,3547417),(655,188030850195478),(656,3416349),(657,3383583),(661,12214599737),(662,3547423),(663,14499591230488700059682),(664,14794739135668052885538),(665,269902968788123804504984715298),(666,14499591248083033849922),(667,217710953578554),(668,117570471175457090184601610),(669,1801504180029521972),(673,11031603344631304355874),(674,14942159963120948469778),(675,2629935),(677,3481903),(679,3547439),(680,3186995),(681,963869287847886934),(684,2892087),(685,3449143),(688,3547447),(689,3383611),(690,11806425149670160719904),(691,10671571097),(692,13872496542762075086873),(693,129204361732241),(694,130307833077937),(700,3547457),(701,11142099159290017587238),(702,963870386419859479),(703,224308023345210),(704,15571149026),(705,3187015),(706,14942313105852063088706),(707,15052993570294320398402),(708,3252579),(710,3318087),(712,55497419007051623021921723318199173186),(714,128654740144299),(716,113647623771502378138214455),(719,3481935),(720,3514703),(723,29319698112917294823981078),(724,3187027),(726,3318099),(728,129207381934285),(729,3449175),(731,3514711),(734,4316799350066922192914),(736,127008761258150),(739,34155991763778151360233489),(740,3579060201952221806617),(742,129758144340138),(743,2398346975798534291481),(744,11806208973589243494429),(745,1094503917570941109),(747,299615645646426784365235789894),(748,127008090284182),(749,31435871654542306642878486),(754,1042418959786412277015595376678),(755,8929061902373466005673),(760,10551929453568162258970),(761,10671562897),(765,819740898450939932),(768,1445717610041311280),(771,34156139261156903793066016),(775,34456821090472030252523530),(776,117657945710681),(777,13960339661),(779,129207784399021),(781,1089973926376063130),(784,111611974123661),(789,12617969311017995788313),(792,810742502202146832),(800,113253992882193),(832,10201276503),(847,13960339657),(852,86865713946641),(859,117269494144196338226946082),(863,14429708442),(864,102816082665617),(865,12282224794),(866,6715425585332478287929),(867,15772475599),(868,1058470720626352294),(869,13893181585),(870,1058472919649796271),(872,118761685901495),(889,963872582959571002),(927,11812519982),(928,11806461178465904492561),(942,1035926881885814886),(961,133605160050886),(962,11806208971389213605905),(963,9664077871),(964,12322934001327489499206),(965,125359158403281),(966,15772278865),(967,13893189833),(968,1860096054491144290),(969,3383655),(970,8412557571909225906326),(971,2629919),(972,19647258430245742634549270),(974,101716705263788),(975,126451421356128),(976,126454038577241),(977,69518842983037269615321177),(978,7674629255567074533516),(979,10201464921),(981,1950094376537817120),(982,2941215),(983,9039999100585275785418),(984,3449209),(985,747805852612901954708832616486),(988,119311240405144),(989,1094503917638443206),(990,1026940026482163865),(991,3383599),(992,3088671),(993,36574286124867380446691360),(994,299615645461932312132019552281),(995,36574286124865180886564896),(996,12986944725439260139551),(997,13872496542763753201752),(998,2892063),(999,99517681959056),(1000,127243907148985244444270679),(1001,29319661219450040407744537),(1002,36573843430029008950460454),(1004,1860035030454681622),(1005,36574286084320138245832736),(1006,3481959),(1007,279794095952431733781381193750),(1008,26296202859679909463449626),(1009,127008090284185),(1010,129207381934287),(1011,12416557208),(1013,1040456873416392902),(1014,14430101706),(1015,133605428486346),(1016,129205167055014),(1017,65288746528713412862705809),(1018,1026940026280878283),(1019,1026940026280861894),(1020,129205167120559),(1021,11142297321521979711530),(1022,13893156945),(1023,3023151),(1024,1094478076094898346),(1025,11806425149669892284448),(1026,85769423659067),(1027,13960339527),(1029,10738720921),(1031,127558852591791),(1032,118209782210714),(1033,11437526296992653131814),(1034,118211527385238),(1035,534846318737317434148089176200),(1036,2629947),(1037,127005942538393),(1038,127008761110703),(1041,824251651280019604),(1042,3514721),(1043,127008761258159),(1044,29319845686888028321480733),(1045,133605495554226),(1046,1089984367171985425),(1047,1040449725382910154),(1048,13893214362),(1049,3383607),(1050,36574286156372784414244886),(1051,36574286084320138514333728),(1052,2629943),(1053,2398324453952576544793),(1054,2810167),(1055,16926990787607296603275286),(1056,1292580927314640918),(1057,26599578080260235488083990),(1058,3383639),(1059,1040455771018805398),(1060,2547999),(1061,26599578134329822517215302),(1063,1040432131183337622),(1064,15302631624),(1065,117659958714422),(1066,2892119),(1067,14315123807345938333762),(1069,16309330098),(1070,12550660246),(1071,1062978718233223343),(1072,1094504467595583658),(1073,127005875372207),(1074,3383631),(1075,29319845686895725909688352),(1076,63169953139549035506647062),(1077,2941271),(1078,11142342363015744405542),(1079,1044962120432017583),(1080,127005875364010),(1081,8486340029205837258813),(1082,8929061886975671803965),(1083,13208413754460270542886),(1084,116560246309013),(1085,15369650290),(1086,8486340030308973068315),(1087,122105197422654854925770786),(1088,3481969),(1089,819708463931842614),(1090,14295900304),(1091,15503851727),(1092,11745411121),(1093,14430109903),(1095,12416630957),(1097,1026938926702100680),(1098,65289669010057027776749704),(1099,1544801199621603384),(1101,26296534923593984359268377),(1102,12550668447),(1103,10604478497),(1105,927841589400092719),(1106,13872496542212319518776),(1107,13872496542762679066649),(1108,1400686012351053880),(1110,128649974456375),(1111,36573843362457421347078166),(1112,128655344132262),(1114,83567246254135),(1116,7600743172038122463310),(1117,120960373448863),(1118,13893214406),(1119,15772344527),(1120,10671570967),(1121,13208332681418425950255),(1123,7600783725329784504367),(1124,15772278982),(1125,100617059377297),(1126,13872496541113814548536),(1128,129205167063215),(1130,129205167054887),(1132,125358420082888),(1134,1089950282311655455),(1135,19647258430258388293386262),(1136,12685009069),(1137,11745444009),(1141,534854176828936409132123234440),(1143,86871082795055),(1144,8966113030801762697370),(1145,11806461196059701379097),(1147,1589895470011703334),(1149,11208482970),(1150,972895730905194646),(1151,116012101132438),(1152,133605092835482),(1153,3449191),(1154,127008023109834),(1155,968389380955103382),(1156,14430126247),(1157,8412710711340798935190),(1158,114363102478503),(1159,13893189799),(1161,118211594543254),(1164,1693488158186733624),(1166,1094477526070509718),(1168,12987016787981636993041),(1170,133605160050838),(1171,15772262554),(1172,1026938926232289433),(1173,133605831123098),(1175,12986944727638752886809),(1176,118211594494102),(1178,19647110851799450076315670),(1179,819734300642893855),(1180,819750800297426998),(1181,14429716639),(1182,118211660873787),(1183,26599578134303431016529942),(1185,14094540954),(1186,10551929440923711389721),(1188,127007620407462),(1189,1053963273178300620),(1191,103366643826847),(1192,289712427268365146958739079202),(1193,1544788004408262688),(1194,29319698144468883111936022),(1195,1040449725517127830),(1196,15772434637),(1197,129207784562893),(1199,1099011914909311159),(1200,102815075917981),(1201,34156139369260888915304480),(1202,10738720925),(1203,10671595665),(1204,118208171548817),(1205,29319698112943136233275424),(1207,13577312604388730871887),(1208,26599578080272879938953242),(1209,12987052816778052313120),(1210,133606435258599),(1211,100949475365906288218857546),(1212,12282306713),(1213,102816485294234),(1215,133605831123154),(1216,299615645461891771489036132384),(1217,1441253589946695712),(1218,113260301778991),(1220,500915750973232424705161973518060919259202),(1221,10671570977),(1222,14497276114),(1223,12987052816778589241376),(1224,87421711761553),(1225,15503999081),(1226,34156139369260888311283782),(1227,130305953980587),(1229,111225344855148633803726895),(1230,119311039037584),(1231,1089973376687325334),(1232,12550750365),(1233,13208413754460270772294),(1234,824256049930616982),(1235,61056435924611024069853206),(1236,127008761307311),(1237,36574286156395326617550880),(1238,13892198471),(1239,11437373169657520209951),(1240,279803768724178326555694850080),(1241,133605831155925),(1242,36573843362462369485094944),(1243,1040450275608510671),(1244,36574286084320138514137113),(1245,123314123386407213708361757),(1246,1089998115900416159),(1248,127000640020519),(1249,14765211731),(1251,127008023134358),(1252,1441253589946597408),(1253,113259361722399),(1254,240186967199489090452979965979),(1256,12618009843415447429145),(1257,12282232991),(1258,120959836577951),(1259,927843788423381039),(1260,1058449279075868826),(1261,1094503917571219669),(1264,86446313615642172389064735),(1265,14764630091),(1267,34155991687204313848217632),(1268,927843781712404511),(1269,12987449133545864831007),(1271,102816082665626),(1272,11843201539279130247199),(1273,824258249557745814),(1274,1040456872678252694),(1275,827042477460455760500823244872),(1277,12654903332112488210463),(1278,1094504467595583690),(1279,36574175471422335722389542),(1280,133605831139541),(1281,133605830860978),(1282,133605830877365),(1284,1504253408134668358),(1285,1012735900393213761054998544402),(1286,103375628089503363965288518),(1287,465561775529117575319551556915063255744546),(1288,7674768860558251925640),(1289,240186664156269352916145717279),(1290,13356097706),(1291,30226576963107594317611036),(1293,118211594469529),(1294,127008023134361),(1295,100957481266335730660638790),(1296,923349534779777160),(1297,127008023134391),(1298,1044962122311000233),(1299,16309223639),(1300,1932165742687092768),(1301,1089992070465749194),(1302,127008761110687),(1303,8929070911221921120426),(1304,15503843409),(1305,101167352111254),(1307,3579060207452397232153),(1308,65288746528717261354746001),(1309,1094503914618151085),(1310,1040428282691272873),(1311,10551785325185745502233),(1312,129207918780570),(1314,6494033124652764766344),(1315,133603213639863),(1316,15772287183),(1317,1089957978893312017),(1318,129207180632271),(1319,1089992070465708237),(1320,1058470170803519662),(1321,116012369535057),(1322,972886933268275348),(1323,1040456872476926097),(1325,846849518089030855946956030024),(1326,1062970472500002995),(1328,103371828573699965977296983),(1329,222109201236019),(1330,123616834470152191827386402),(1331,55617266144289887205113992),(1332,127008761307319),(1334,127558852665527),(1335,127008761389254),(1336,1067478470241165512),(1337,125358420066458),(1340,571996609764109550677863374870),(1341,1026940026146586778),(1342,1094498968359354550),(1343,125358755668118),(1344,34456821103986127669518346),(1345,133605831139506),(1346,411077715929231053555777641852316439298066),(1347,1094498968694898870),(1349,96722736381154319414001696),(1350,128655344197807),(1351,1040432681274695830),(1352,125358755668127),(1353,11806208973588706598929),(1354,118211795869846),(1355,963869287847886937),(1356,129207784562858),(1358,133053390503966),(1359,19647258394225192691089440),(1360,1044962121573064870),(1361,128107534688406),(1364,13557293213),(1365,127008760971415),(1366,13873054991866326212696),(1367,101167352037535),(1368,133055739773139),(1369,1035927976296177703),(1370,1094500067468443802),(1371,74051170959814380025741344),(1372,6899906536318566621334),(1373,113259362254895),(1374,113260302041135),(1377,12617969311018801094687),(1378,118209782366383),(1379,125904685228079),(1380,7600896314770914394139),(1382,113260301385775),(1383,1089970077414260850),(1384,1089973376486047912),(1385,810742502202261534),(1388,98967590600768),(1389,100617260753049),(1391,1094503917571063974),(1392,1035945575864393792),(1393,1094503917638443174),(1396,68623707732133345900019043124610875426),(1398,102266326851750),(1399,108202698242195238399959087),(1400,129207784300717),(1401,113643491624268673533354039),(1402,12282364079),(1403,702645111263797276),(1404,1914087023149891622),(1405,842271548354379931),(1406,968390482211307670),(1407,128656954998938),(1408,14429937823),(1409,130307833036971),(1410,103366643761311),(1411,7600878270131204579382),(1412,6494028621053070286984),(1413,11812593833),(1414,15503581354),(1415,13208332681419566997542),(1416,1058470170803527855),(1417,129205167054999),(1418,15503589551),(1421,927841584031473721),(1422,12987016787981905813536),(1423,13577348635934797389872),(1424,111225640025577860217970735),(1425,1950155949793017888),(1426,120960373448861),(1427,1094503917571219657),(1428,1089973376687399062),(1429,5829855740962542395422),(1430,14362542169),(1433,11806735945873540644896),(1434,10335526995),(1435,534845109737661303627906728072),(1436,12483190848),(1437,702614872478982169),(1438,127008760987814),(1440,1026919682966642856),(1441,101167352111263),(1442,15772278985),(1444,1053968764226060393),(1445,98967590600824),(1446,113259362320415),(1449,8412557571359201657000),(1450,13872496542763753201720),(1451,134156727894231),(1452,15089733908563597959195),(1453,15503581233),(1454,13557522589),(1455,1053944579467083944),(1457,1053969871388991654),(1459,128656686399566),(1461,13872987473606244515896),(1462,8486430102296889712670),(1463,4464580488031405129753),(1464,15704998008),(1468,8486430115490425069607),(1470,1089984369185931311),(1471,15704998003),(1472,11677589535),(1474,98967590600800),(1475,1035927977906790439),(1476,1094500068206264470),(1477,11437373169657520111647),(1478,128655343992862),(1479,128655344189494),(1480,126456320385126),(1481,83570400698401),(1482,133054867300538),(1483,711652310518341665),(1484,927825092632322126),(1485,837753100084912186),(1486,1035894442332856384),(1487,12987435652984156684320),(1488,927843785537609759),(1489,15704998000),(1490,128658297012326),(1492,133056343523430),(1493,8966158069548157657238),(1494,129206509469840),(1495,119310770569368),(1496,1040449725315760209),(1497,13577312604388730609711),(1498,1040450275608486038),(1499,118211661480048),(1500,8523422702080295076047),(1502,1040455771018895529),(1503,702640713217220636),(1504,108861315620945),(1505,127005942538399),(1506,113259362320431),(1507,1099011915513651410),(1508,1884256),(1509,15772278855),(1510,102264246001680),(1512,8929282598548227899470),(1513,102264782872600),(1515,128655343943704),(1516,1053959973032362073),(1517,8486466127797655748697),(1518,16241868896),(1519,12483190896),(1520,16241868912),(1521,14362214489),(1522,12483231859),(1523,16241868920),(1524,117660227149882),(1526,15704997984),(1528,299615645461891771488432029721),(1530,837753100084658209),(1532,134155184078957),(1533,73753109063622956552773786),(1534,255044967790932805512935850016),(1535,15975389310328250949664),(1536,34155991763778153507848224),(1538,945838393240854617),(1539,133605092925618),(1540,16242262080),(1542,113262180851790),(1543,113260301500449),(1544,14094147738),(1545,1035914782559707169),(1546,66497856869826268782346380),(1547,14832042012),(1548,851282596235411485),(1552,16241868864),(1553,1090000316332982446),(1554,3204997087722713151561456230334494),(1556,118210050842783),(1557,1089989319606001823),(1558,125358755668151),(1560,128658095866063),(1561,15772459210),(1564,128653464518689),(1567,128653061865505),(1569,1892581),(1570,927828391167139870),(1571,1072087206259336866963938205728),(1572,8633859946850014077069),(1575,1035927977369919527),(1579,85769423691809),(1580,86869472190497),(1581,819741997962543137),(1582,11812552750),(1583,1089966774986334239),(1585,500915584819723041118006952914951292125218),(1587,96722588789153246367678496),(1588,1090000316399501390),(1589,16241279009),(1590,819738700904136727),(1591,11806753962473153822752),(1595,11843318655411645177888),(1596,34155991687204313848209440),(1598,113261912113209),(1600,1010262438977979510750339252296),(1602,96722736381093845670412320),(1603,10671562785),(1604,710614156725252678529719926816),(1605,12987016787981905428497),(1606,12987016787981637378080),(1607,129206375112879),(1611,108207346902780901425987648),(1612,123323051700608133906350132),(1615,1000285777286429109445917474850),(1616,1288112508703596570),(1618,29319698144469983294652438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21142df810d0e29 0x14c36a811b1586 0x1f438583d50c4e 0x2b0c1bc882a821b) (w 0x100418785bf108a 0x7c38583d5021a 0x14c36a807d013e 0x211440383b8821b)) (q (w 0xc3c1b883d50b7e 0x27c20084090e16 0x1b54043870f00fa 0x43402f870700a6) (w 0x4d408d870a826b 0x20c43658ab48237 0x1c3c04f893f016e 0x43402986d5010e))) (q (q (w 0x46c00f805f0e0e 0x1e7a086c07d078a 0x7bc01489e7101e 0xdc4185862f006a) (w 0x27c5f1869f06ae 0x1f402983d50a56 0x2ad41c382e30762 0x7c086883107f6)) (q (w 0x4d622182da8237 0x81c09a80630775 0x16342ff8551072e 0x5b409d850509fa) (w 0xabc159821b0536 0x1ec42d9856f00c7 0x20fc33785270a46 0x2dc06485f10fc2)))) (q (q (q (w 0x214c29580870236 0x129c029874d0d56 0x17c13983b1013e 0x1f41ec83d5021a) (w 0x1d3c396801f00c2 0x46e02f807d07aa 0x1cdc1bc8c8913c1 0x1b6458d872d0542)) (q (w 0x1f4030809f00a6 0x4d608d810d00be 0x2dc26d87c10be1 0xde426083fb098a) (w 0x18404f801f0542 0x4e608d810d00fa 0x1f1c16683570395 0x130c262831b0856))) (q (q (w 0x216c09a84c107f2 0x1f408d801f030e 0x294c1454159813e 0x63626284eb0f8e) (w 0xa6453284631901 0x1ec415782b309ba 0x16fc2e18579108a 0x110451887c90b96)) (q (w 0xde40c684bf0856 0x1b7c373866302b2 0x27c02981390d42 0x46c086805f00fa) (w 0x1840e7801f026a 0xe840b7802882b3 0xaac14d8289031e 0x110436f86a10522))))) (q (q (q (q (w 0x72e5ad8028831b 0x1b9c0c685650562 0x12fa0c6c54f0af2 0x63421586e3155a) (w 0x7c2e585c30f62 0x73c2fd8265013e 0x1f412f86e700c2 0x184c1bf418d80a6)) (q (w 0x5640c6841f06ae 0x43404f885b030e 0x46e00f81350236 0x43403e825f0271) (w 0x46e029811b0dba 0x21443c783f11055 0x14c00f86e10db2 0xc9209ac11b00be))) (q (q (w 0x269c2dc871f0ac2 0xfcc1f88ac3127e 0x136c26284c106f2 0x9cc04f801f094e) (w 0x97c043811b00c2 0x4e603e810d026a 0x26bc28f80211501 0x158442282af0be2)) (q (w 0x183430185790a5a 0x27c00f84a70272 0x21c03082730762 0x1f4086813504be) (w 0xa64010860e8273 0x158415785f1135e 0x23c20acc5790a5a 0x17c405b878f07e2)))) (q (q (q (w 0x4d4030809f003e 0x4e41ea874f10a2 0x26ba0c3c11b00fa 0x156c2b78b8b00c6) (w 0x97c04385270a46 0x5642dc860d030e 0x1d3438f86ab0cde 0x129c09c83d507b2)) (q (w 0x184139809f003e 0x97c08d840f00be 0x18e03e810d026a 0x19ac18781590b95) (w 0x97c031871b0e5a 0x46c200840f026a 0x27c00f84a7021a 0x17c03e806104e6))) (q (q (w 0xabc41c881280c7 0x296c14c821d0886 0x17f41bc8a0d0996 0x285c26085830b52) (w 0xbec26288570b0a 0x137426d832b0736 0x172c306830f083e 0x27c00f84a70b72)) (q (w 0x1a24343868300be 0x9c03184310d22 0x43603e83d500a6 0x14142d2878506dd) (w 0xcac4dd853514ca 0xda434c411b8806 0x19fc187841f0236 0x46e1ea86910d12)))))) (q (q (q (q (q (w 0x21422185bd1025 0xde417b83b714b6 0x1414260858f1932 0x137426d8175098a) (w 0x16fc2e188450f62 0x9cc00f82990236 0x1a4433f868300c2 0x6b42b083d500be)) (q (w 0x4342bc82af0566 0x1f403184310d0e 0x1a3c04f8053004e 0x9c03181cf0cbe) (w 0x7245c5402780c2 0x13141c484c080bf 0x54c04f8297106e 0x271a030c01f004e))) (q (q (w 0x183429680f100ea 0x130421584c509b6 0x54c04f83891506 0x54a031c01f004e) (w 0x7c013807d944e 0x18e03183cd021b 0xe245418a1d0855 0x14c013815302e2)) (q (w 0xe244e3411b803e 0x14f42868150826b 0x1584121816d0a5e 0x4d209cc6910cfe) (w 0x253c341813900ea 0x16427f41398882 0x9045eb816d0146 0x4d403a808d0486)))) (q (q (q (w 0x2e3c1198b8d0d46 0x146c2b082b30272 0xa4414c829b0af2 0x18426d88370c1a) (w 0x130421583cd098a 0x129c1c48a83021a 0x14c0138153013e 0x18608d8063003e)) (q (w 0x4d2031cc110375 0x54c541842b012e 0x2e3209cc01f004e 0x5b60298b8f04e2) (w 0x73c32f82710cc5 0x136c306852d02da 0x43426083cd098a 0x14c01381530712))) (q (q (w 0x18409c811b003e 0x2440b8828280c3 0xbc429383cb0f62 0xe244a7868704e2) (w 0x9c0a98a830856 0x18402986d5003e 0x54c1c484c109d6 0x184050801f004e)) (q (w 0xbc450d83ee80c3 0x13040868c070606 0x54c1c48a830856 0x18408dc01f004e) (w 0x1e3c538835080c3 0x1c2c06882ae8273 0x193c2bc851b0146 0x136c3e1860d0cde))))) (q (q (q (q (w 0xf34608811b013e 0xfec2008b8900ea 0x2dc4a1885b0f7a 0x1304262810d00c2) (w 0x7c01381530712 0x2e3c1318bd6813f 0x13043de809f0596 0xe24086811b1286)) (q (w 0x54c42d8061016e 0x14e00f8053004e 0x1c0a030cbf50de9 0x28f204fc64504d2) (w 0xa2068ca25030a 0x5ec4d2410d8d82 0x3fc072889e8237 0x5b662c871881cb))) (q (q (w 0x1b4a0c3c4310d39 0x97c3bf418d8492 0x1f12103c6e70e2a 0x142438a421b84d2) (w 0x1c1c38887190c8e 0x98c08e421d8e16 0x1a7431e86990c3e 0x8b634786950d06)) (q (w 0x8ce34a8c250d39 0x192c39d8b9917e1 0x104124c7330e6e 0x9c6131850884c3) (w 0x237a141c2d70769 0x4944e9428584be 0xff455883fe8543 0xd4427c88fe8597)))) (q (q (q (w 0x4bc151815485ef 0x22c41aa804b07e2 0x3f447d800b065e 0x243c458415585ee) (w 0x5560aa80cb07ee 0x12c181cc11025d 0x3e42b384f9065e 0x32c050430b81fa)) (q (w 0x1e3c46c430b8616 0xc2e387830b0642 0x2400588c91161 0x2c4648154864b) (w 0x55618580fd0ace 0x120c15484b709e9 0x7dc527833f027e 0x22c4576804b06ee))) (q (q (w 0xd54176800d03a6 0xfdc1f982f70f1e 0x55406580c70616 0x3ec065832482ab) (w 0x7da0aac15501f2 0x44c39b42f78236 0x1b8c04386948227 0x1b4c27086e88617)) (q (w 0x5040a28ad0864b 0x1fc32a436f828e 0xdde14183b70dc6 0x19bc38581150c5d) (w 0xd843834115822e 0xd8437f41178e2a 0xc9c15b859086f7 0xbd4157437f8692))))))) (q (q (q (q (q (q (w 0x2b0c583830a85eb 0xed45b683b7076a 0x1ccc58f873a8617 0xa0a1dfc4a306c2) (w 0x1a721e2cc8d10aa 0x3621f7c63d04d2 0xf5403e40d985f2 0x7cc569407d879a)) (q (w 0x4c52242f983e2 0xb5c04385da87e7 0x8ae115822087ff 0x1c54388834d0e31) (w 0x2cc11a80ac869b 0x10c60fc8052846b 0x10de33582970e0d 0x199a221c1e30945))) (q (q (w 0x36420d444584d2 0x16fc15882af083a 0x149429185210ade 0xf4c4dd40d9852e) (w 0x1d6222ac41d0f92 0x111431d44638232 0x1adc2bd84fc888b 0x7fa235c25904b6)) (q (w 0x12c41db41ff810a 0x14a23bc8451066 0xf1a23cc01f041a 0x191a1c2c38507ca) (w 0x124631d864f0232 0x1a3a088c1110cdd 0xc3224cc6dd0fc2 0xfb4166430d87da)))) (q (q (q (w 0x9ac56c43ed949a 0x276c59382cc8953 0x11e45858148895b 0x1c4a25ac8d10d82) (w 0xd5438b84df0642 0x2c43f984a8896f 0x236424183a5092a 0x191c38782cd07da)) (q (w 0xd5c1a5870b146e 0x10b438482231492 0xbbc17180070016 0xd2e25b801f059e) (w 0x25407e80cb1841 0xa921a5c34b0d0e 0x1bb2254c0ff13a6 0x12de1a3801d09c6))) (q (q (w 0x1c3c190838711b1 0x104e20987e48983 0xdc425b84c10e25 0xd2c524870f06e6) (w 0xd2c1a3801d0142 0xe1c20980cc8697 0xbda209c2c31482 0x74c0cd88c90016)) (q (w 0xbde050816103aa 0x1c4422f87910bd9 0x10a438c834d1192 0x1e1c38a84211842) (w 0x1094190835106ae 0xbde05082f70052 0x7416580cb0d51 0xd1c3fc80290642))))) (q (q (q (q (w 0x12de1a582f70c4e 0xbdc25b801d003d 0x122217bc3470696 0x10b4006800b1572) (w 0xc8436388c90596 0x7400f8347003a 0x16541d7434b868e 0x12de57a8028875f)) (q (w 0x42a260c3d50769 0x1d42265c0ff13a6 0x133e3a18775131e 0x13460a282c90061) (w 0x24a41b88a21069d 0x274c23f801305da 0xd3e0478a9501fe 0x12226bc26b14cd))) (q (q (w 0xdc403780ad074e 0x291401581bf009e 0x1bc17183e88093 0x56c4118a39001e) (w 0x11fc26b80490292 0x4c1a789d3113e 0x12604780ff0996 0x2dc406f89811749)) (q (w 0x5145af434f9746 0xfdc4bf44cb8282 0x2d7a26ccab5059a 0x14c105820f12f2) (w 0x1b445ec44eb803e 0x1ec426e84f3879a 0x9a408388030ae6 0x2abc5c684eb17ae)))) (q (q (q (w 0x2dc4050845d0312 0x83c5af815b1746 0x13ae00f80530416 0x7c029820f09e5) (w 0x13cc254898089e7 0x2dc40508bd704d2 0x7c029820f1746 0x13fc136801889ff)) (q (w 0xa42758a6d174a 0x83c5af815b15ea 0x6600f80530416 0x13fc0adc8e30051) (w 0x6145368ba512f2 0x82c0d28b5f0032 0x6600f8053041e 0x13740838bff0c19))) (q (q (w 0x29b45e1845d171a 0x13cc13484ff174a 0x2dc405087e717ae 0x2a3401480191746) (w 0x41e00f8053041e 0x29b453482e11861 0xc4a136c019027a 0x300200dc2e30036)) (q (w 0x78c1ab8bed01be 0x1362189cba30142 0xc4c00d83510636 0x10ac54680290da2) (w 0x2e9422f813d08da 0x1245d18b7104da 0x83c00c8145020e 0x1fda00dc01f00a6)))))) (q (q (q (q (q (w 0xd4418d82cd05c6 0x6c4d98019028a 0x66136842b003e 0x641ab8c0117d9) (w 0x117c024801b079a 0x78c083826d174a 0x2dc45d18a8d0052 0x7c029820f0142)) (q (w 0x6e0f18c008033 0x41e5268a7f07d1 0x129400d81d7096d 0x9b620f85c51102) (w 0xe7c189c09b1225 0x41a1cfc7b907d6 0x64184839f011e 0x12602484a8820f))) (q (q (w 0x12ec2438adb0341 0xe1c16689590926 0xc845968b4511b2 0x68600c81070da2) (w 0xb344ac84291791 0xc845a288d9070e 0x16fc4228a608613 0xc840a981a1083e)) (q (w 0x1b4402483570612 0x13d2083c019020e 0x2d1442841a18f5e 0x41c0e284950342) (w 0x2ea2083c0190642 0x9b4066845f137a 0x2f9c5f082010596 0x5400c83211842)))) (q (q (q (w 0x41c6168bdd0092 0x2c8c0e9404986ae 0x640248a48820f 0x1b1c216830c8093) (w 0x1b4404d8a95003a 0x641a380490696 0x6861908c328093 0x26e200cc0190092)) (q (w 0x21141da40498c22 0x9b61a9866a838b 0x47c08a85f30921 0x222c3354115913e) (w 0xc2633c835706c2 0x19aa186c32f0051 0x19e41ab8361110e 0xd5c524866a873f))) (q (q (w 0x11b60a581d087d7 0x54a254c13f0f9d 0x2455544b7931a 0x111408e863a89b3) (w 0x2d040f989790c3a 0x19f433981d303aa 0x7bc4f3411d82c2 0x13ce30e8bbf09d7)) (q (w 0x19d4502811d0cdd 0x19e208ec679103a 0xf7c33644f389e6 0x279c15983090ae6) (w 0x19bc08a85fb0cc6 0xf7e33e867908be 0x1f44648c8d0cd5 0x17942e184b50376))))) (q (q (q (q (w 0x75c0e8814b001a 0x19cc22f84f307be 0x45433186790cfa 0x47608e85fb0cde) (w 0x19d425ac16508e5 0x1f400d411d823a 0x13ce00c866b06c2 0x117c33783df022a)) (q (w 0x47401481e30cfa 0x59c42343df8cf2 0x114c0c48b3c89ff 0x91c501826e8a13) (w 0x12fa123c50902be 0x2c403988790472 0x11743368b6f0c76 0x29bc22882c30bb2))) (q (q (w 0x52c002800d0fd6 0x91c331867d0ce6 0xf7c33a84d909fe 0x3fc584861c8163) (w 0x15e444088030786 0x19ba11cc60d0c12 0x19ac336823915e6 0xbc422e813d030a)) (q (w 0x114c59e800705de 0x198c2fd80b108b6 0xf7c33a84d909fe 0x19e433e811d0052) (w 0xd5c1b0826c800f 0x1e00386668163 0x476188818b08dd 0x62e12b82530bf5)))) (q (q (q (w 0x15e42b0805f0565 0x111440d85fa80bf 0xf2211cc67d04ae 0x45404889e701ce) (w 0xf5457b81530612 0x199c337867d079a 0x2c40e884a481cf 0x268c22382cf0296)) (q (w 0x180c30487931102 0x19f422f80e709ba 0x199c33780070842 0xacc23688128163) (w 0x15e42b0866301cf 0x6ec2e581f9041e 0x19bc33e841f00a6 0x45433742478cce))) (q (q (w 0x91a184c66704db 0x10a4184866f073e 0x1f8c0a94007800e 0x1c1e683d515ee) (w 0x19d2003c66f0cfa 0x1982003c0070162 0x62c22f816109e6 0x8e40478675022a)) (q (w 0x199c00384450bf6 0x12da003c67d0cde 0x2b0a058c3cd07aa 0x19e202fc05f0b72) (w 0x9343304007800e 0xd84333818b18f2 0x19ac048867d08be 0x3417686750cf2)))))))) (q (q (q (q (q (q (q (w 0x54c04883c90bb2 0xf3433e83d515ee 0x138433241158cde 0x8e6003867b0317) (w 0x456333826d0229 0x62a123cc771005 0x62e003867b05d2 0x106c17d8367142d)) (q (w 0x209445284dd083e 0xacc2b985770f62 0x19e4184824d83c6 0x19f433486710cde) (w 0x17ec08a80070cf6 0x3f20c5c6670316 0x138433280cb1626 0x1984003867b003e))) (q (q (w 0x32341f5418b8316 0x15dc3378825083e 0x1c11c801f1516 0x9b63338679022a) (w 0x11142fd808f1465 0x199c33e826d04ae 0x1c30b801e84db 0x206c0478795085a)) (q (w 0x95c22285fb0472 0x199c33e80070ce6 0x19c412686788473 0x1c33d867d0cd2) (w 0x198411c866f022a 0x62c44f866704da 0x8441a18c14800f 0x193c5b78758822b)))) (q (q (q (w 0xa8c400418b8dba 0x298c2d683808473 0x32343c68738849b 0x7c136c825083e) (w 0x47c36788030aee 0x1df41f1871704d2 0xbee3ab87810cb6 0xdcc42843099016)) (q (w 0x95c50943118ed2 0x1dcc52a8749029a 0x1f9417782ed074a 0xd441f682cd0622) (w 0x1da45a282231192 0x1c5c0f182fb0eae 0x1ba400f83210d9e 0x88e62f87390032))) (q (q (w 0xc4616b83d50771 0x2ed2111c2230ef9 0x88c46e43678122 0x17cc17d42238d9e) (w 0x1a6a1cfc2230d36 0x2df2184c2230612 0x21d21e1c6cf073e 0x1a6c17d87170346)) (q (w 0x3cc4fa41a38446 0x10b420083fd1456 0x122c4128483083a 0x68c2b286070aee) (w 0x7c190877d110a 0x31ac3ab87690786 0xe7c31b81e106ae 0xc2409186cf0e2e))))) (q (q (q (q (w 0x3ce17d82230d36 0x18dc00f803918d1 0x3ce07986cf073e 0x27620d1c01510e9) (w 0xa4407981a30196 0xd9c3a441e18e2e 0x269a111c3cd07aa 0x31ac2d380b70642)) (q (w 0x1d5c111878d0eae 0x1c02111c0870f02 0x9e405b82fb93b2 0x3cc1ea83610b4e) (w 0x1ce43ab83098522 0x1e0463580870446 0x95c54581a28447 0x1d42e58a8f0af2))) (q (q (w 0x31ac0798309191a 0x1ce2184c3d50e2e 0x1ba43ab83090032 0x78434d877d0446) (w 0xbc449441e18f02 0x1c5c3b481a3191e 0x7860f0874901e6 0x1ec41cb846509f9)) (q (w 0x15cc2fc82990536 0x268454584e50cf6 0x9a40d18273033e 0x1e040f0865b0e2e) (w 0x11c407987670d66 0xb4a0f0cc6b0efa 0x1ba42fb814b04b6 0x11845a984a10fe2)))) (q (q (q (w 0xa6414d84fd02d6 0x75c33d81f90916 0x268414484e709ca 0x68c139819f11a2) (w 0x11c43b487670d66 0x1c5c0798af10522 0x78421687730efa 0x786196853282d7)) (q (w 0x1742111c2630485 0x2dc52042d38af2 0xf6c31543098ed2 0xd845ca873886cf) (w 0x1d5c33d882906ae 0x1df41398401081e 0x16403443978e2e 0xf8c0da851501ae))) (q (q (w 0x25cc64682d91376 0x15c42bb8521104a 0xac4303827f0806 0x5433d88751052) (w 0x1d9c39384d50ac6 0x11c410b87170efa 0x1a63ab82730f02 0x1df45ca87390756)) (q (w 0xbd43a440d784e6 0x1d5c1bc838304be 0xdc43f286e902d6 0xd5c03487390032) (w 0x1c9c3c0839701ae 0x85c38b87690ece 0x75c0fb8acf003e 0xd2416786cc80d3)))))) (q (q (q (q (q (w 0xd943ab84d510ca 0xc5419087810e72 0x7c5788487085a 0x1a40db81f10386) (w 0x1c5c0eb877d01e6 0x3014048865a80d3 0x20dc45383a30402 0x97c3d884c509a6)) (q (w 0x1ba42b9848b09ea 0x179c15886070552 0x4fc079816b002a 0x1e0438b8757027a) (w 0x1df43ab836b0efa 0x7cc31b818103ae 0x75c1cb827301e6 0xbea034c01f00d2))) (q (q (w 0x2dc079801f04f2 0x8406140d78522 0x5ae1fa8ace8187 0x3cc0f881f3159d) (w 0x196c1f18780836b 0x97c57a86e8842f 0x16442c182dc85f7 0xf74202898910ae)) (q (w 0x209420f841d12e6 0x15d42bb88651102 0x28ca16ec3610ade 0x97c32d86e90126) (w 0x3cc2e888f304ae 0x2c54079434998d6 0xd141f688fc872f 0x1da41cb842d12b2)))) (q (q (q (w 0x3cc197801f0642 0x1e041a482dd0e72 0x1c040d180150cf6 0x11c463587670e4e) (w 0x23441d88717003e 0xd163be80f3003e 0x218c39c83c50ee5 0xbd412f86e90032)) (q (w 0x31ac07987670e4e 0x32342008bd085eb 0xd2600f8c6b061e 0x172c2bc82fb0ba1) (w 0x31ac17a83790692 0x19ec0d1870101e6 0x15da17ac781002a 0xbd413282af04da))) (q (q (w 0x68c3c082010efa 0x1d2438b801f18d6 0x3cc00f88d1068a 0x9b61b0877c8347) (w 0xbd60d1829f0369 0x5ac0df813f03ed 0xbd40df801f01e6 0xd2c416413f8346)) (q (w 0x68c0da8a2f0c6e 0x67c09f8b050d36 0x9120b5c0f3003e 0x17c4293855b11aa) (w 0x5ac10486e9010e 0x7e405b8c6b0762 0x67c582869b0512 0x3cc00f813f13b2))))) (q (q (q (q (w 0x67c5828a4a82d7 0xbd6079801f027e 0x1fc40a5802f0f01 0x7c63580f30e2e) (w 0x6d410486e903ae 0x22fc39c82f50c6e 0xa240fc816b0e92 0x7c079819f027e)) (q (w 0xac438b402f8346 0x68c0eb8c6b027f 0x85c04680fc82d7 0x15dc412841f0402) (w 0x31ac05b80d702d6 0x1df206bc26d005e 0x209420f83d505ba 0x31ac3b387270aee))) (q (q (w 0x5433d801f08e2 0x6d6136802f0f02 0x35c0b5827700d1 0xbc38081a318d6) (w 0x9dc09f40d7836a 0x35c34d80bd00d2 0x68c0eb8c6b036a 0xbc00a867b0e02)) (q (w 0x1a40c78a1481af 0x1ce419083550612 0x68c017870101ae 0xbe63580f3003e) (w 0x16fc1dc89ad083d 0x1a629385230b66 0x35e0c2817b08b1 0x3082017c02f0ead)))) (q (q (q (w 0x58c427800b15be 0xd7c61040f386be 0x70c430413f8d76 0x218c0c28b4115b2) (w 0x58c3878ae30416 0x3ce35d813f01e6 0xbdc320413f9812 0x22c448e80950d0e)) (q (w 0x58c313813f01e6 0xbac320416b8d76 0x61404c886f0d0e 0x7dc0b181d30236) (w 0x21c40e981b702d6 0x46e35d81630c4e 0x7cc56c820b00a5 0x4fc07986bb03e2))) (q (q (w 0x3ce35d88630236 0x24ea08dcadf005d 0x3fc4b2413f81fe 0x5ae248864f172e) (w 0x62a0d1ca83005d 0x2acc3a8875508be 0x1fc373418b8eb2 0x130c01741b58cb2)) (q (w 0xa344708b4a836f 0x2d20e1c8e312f6 0x2d608e846f0312 0x191a0c4c7ad0895) (w 0x2d243bb41f782d6 0x85e64b87148413 0x1a72136c861005d 0xe2401742899656))))))) (q (q (q (q (q (q (w 0x82e105802e85eb 0xba106c20d005d 0x12f401742fb897e 0xd16214802e8613) (w 0x10ba1a4c4a709a5 0x12ec017434b894e 0x84e25382128713 0xba1cbc4cd005d)) (q (w 0x129c1c54387870e 0xe7e25c802e8717 0xba107c20f005d 0x129c21643a39202) (w 0xf0e495802e8757 0xba1eec91d005d 0x1eec01743df9402 0xfb64fe802e87d7))) (q (q (w 0x26f2214c783005d 0x26cc017442d894e 0x6c60d8802e885f 0xba222ca87005d) (w 0x129c4cf42318462 0x118655a802e88a7 0xba232c975005d 0x2d5c017446d944e)) (q (w 0x1246523802e88df 0xba250c95f005d 0x29f401744b79406 0xd6e1ad802e8973) (w 0xba25dc925005d 0xc040174337866e 0x12f65c4802e8603 0xba057c0af005d)))) (q (q (q (w 0x174c0174305860a 0x130e5d5802e897f 0x2f72266cbc7005d 0x301c01744d3894e) (w 0x13ce2538a9c89cb 0x30aa286c4a71845 0x129c1004515894e 0x14763f7802e8403)) (q (w 0xba290ca3b005d 0x179401742e585ca 0xc5e25383168a4b 0xba299cae3005d) (w 0x129c30d401d803a 0x7e253801e8a7b 0xb2a2a0c85b005d 0x129c19242cb894e))) (q (q (w 0x15463d7802e864b 0xba00ac4a70029 0x129c1b7407d80fa 0x8e611c802e86df) (w 0xba09ac135005d 0x129c59444ad895a 0xe161c2802e894f 0x1fea017c413005d)) (q (w 0xbd457f44138356 0x11361b4844c8aaf 0x17322b1c36112d5 0xb045d745718926) (w 0x1b641b886228583 0x1b842048041006a 0xcd41ba457b8d06 0x1b52180c51d0602))))) (q (q (q (q (w 0x19f219ac0db18b6 0x1bd2231c71908c6 0x160e37686650232 0x4420a8c151047d) (w 0x2cec3854111823e 0x19d2088c1f70222 0x16363a887110232 0x11ba2cac45f16dd)) (q (w 0x268c3e58421098a 0x10a417282cf0dc6 0x5c411042e58dc2 0x1b9c17284ad0f7a) (w 0x1e4c37084090816 0x106c2e187b10b7e 0x88637583350802 0xd8457483930505))) (q (q (w 0x5c43e142e5908a 0xf343de86eb0dba 0x1b8423784c5066a 0xfec20089430856) (w 0x220c433459b85ea 0xb3c36c86dd066a 0xc542cd84290362 0xe8c4a182cd0802)) (q (w 0x10ac17a83c307f6 0x5fc37341b18dc2 0x1a0c19a86d502e2 0x1b741e680750dd6) (w 0x24445d80b70852 0xbd41e5844507f6 0x242c2968ca08747 0x1b7420d840b0b96)))) (q (q (q (w 0x32c341846d079a 0x1b8422282f5066a 0x8840d843c38802 0x242400583cd08ae) (w 0x1b8425e833708da 0xf0a0d8c2f50dba 0x25aa0d8c1b1016e 0xf0e36c86dd1106)) (q (w 0xb3c23682ed079a 0x6c428e83a3062a 0x21a444341b1866a 0xfec05b83451296) (w 0x244c16783c28747 0xc5417a83350796 0xf0e23683cd0a3a 0xc8436c8c8d0dcd))) (q (q (w 0x1b7423683cd0a3a 0x1a0c07885230b7e 0xf0c03a8335012e 0x115e17a83fb016e) (w 0x115c21582c10745 0x24404b86830dba 0x11b41e683c300ea 0xb0617a81b1066a)) (q (w 0x2d8a1d1c6e110a2 0x1b740d882211212 0xb041d18305079a 0x7120d8c46d05ea) (w 0xe0458e85bf10a6 0x16bc18c82bd064e 0x1e2450580250b2e 0x54c19a86d70d42)))))) (q (q (q (q (q (w 0x7161b084710362 0x21942df88531919 0x7160d88335038a 0x1b9a110c3910505) (w 0x6c40a98083038a 0xd0c27a41c58dba 0xfb426682fb07e2 0x258c4d5848b098a)) (q (w 0x1b9c37586dd06c2 0x11741a283b3066a 0x54c16b86e307d6 0x7160e282cf0362) (w 0xa2c071822f0425 0xaf63f8834a845f 0x2072160c9c9151d 0x11ca182c163057a))) (q (q (w 0xa40b28029057a 0xc6612f82ae857b 0x1a4a0cbc1ab032d 0xb5c4ff42df85be) (w 0x1db454b86c5029a 0x154c23286e10eba 0x10ec21f846f0942 0x5140a3814115b2)) (q (w 0x10f421c84e70052 0x1342193c1a10e62 0x1a4c09387a512c2 0x18c43e980410ca6) (w 0x310c3ae803905ae 0x10f421c84e70052 0xb14164837515b2 0x1d3c0d0873106c2)))) (q (q (q (w 0x51c0a285530eca 0xba456341278282 0x10f421c84e70052 0x49c37081a10e62) (w 0x1046148692824f 0x10f421c84e70052 0x8520d0c1a10e62 0x63c22f87fb0a9e)) (q (w 0x534242876d0d8a 0x6843708c430eba 0xa40f18327024e 0x2b6421e843909ce) (w 0x1d940a281470282 0xc545548672824f 0xf14425811908fe 0x11941b0875d05ae))) (q (q (w 0xde410880190e62 0x150443d8553152e 0x10e4093836f08de 0x50456c843b087e) (w 0x1d943a78145028e 0x9044d782de824f 0x117c26e860d0ac2 0x2b643b686c5152e)) (q (w 0x5040a381450aa6 0x7e43b2875d0dc2 0x5040a2846f00a6 0x10e421f801f0942) (w 0x310c0a381270996 0x50644b83b6824f 0xd2c4a483870599 0x116c46484f9117a))))) (q (q (q (q (w 0x43c38a4145824e 0x68600f8386828f 0x13d210ac5ed0949 0xcbc0ea856d0502) (w 0x24e2140c0091162 0x23ac12b88ef11be 0x2fec14882a3025a 0x7e40858075015e)) (q (w 0x6341a742c580a6 0xa0401482c50dda 0x1fdc02984e3073e 0x22f4001809d070e) (w 0xd541f883f709f2 0x6400588c90856 0x232400f81270216 0xf5465242818016))) (q (q (w 0x42c140877b0ea6 0x23240a9837900ea 0xa0627c83570016 0x232414081a106e1) (w 0x514093800b09f2 0xeda0a2c00b0012 0xf0446441a193f6 0x7c17a4281828a)) (q (w 0x22720a2c281028a 0x33c0228c6f025e 0x144c287806b0022 0xe7402c85310a5e) (w 0x5d40d6822705fe 0xc6405280a30482 0x15e428d85611666 0xedc18e81410b72)))) (q (q (q (w 0xde403a86810eb2 0x1c2c12e874d0d56 0x640a286dd0c9e 0x4404b81528023) (w 0xd5c4a94011828a 0x54c59684f9076e 0x51202cc37900ea 0x164008406b812e)) (q (w 0x460a2808900d6 0x2c1aa83f701f1 0x4600880ff028a 0x1fd202cc1270599) (w 0x49c3de406b824e 0x4be0938850819f 0x224a0a2c1271251 0x49c3f54175824e))) (q (q (w 0xa0609387f6835b 0x1e2a0a4c1270291 0x49c54842c5824e 0xb3609384608593) (w 0x236216fc12714f5 0x49c539431d824e 0xd0e093890a864f 0x12f21a7c1270f29)) (q (w 0x49c5dc436f824e 0xe760938b408703 0x4e21b8c12706e1 0x49c52b4139824e) (w 0xece0938a408747 0xba1e1c1270959 0x1fc111402f824e 0x1c74043851e824f))))))))) (q (q (q (q (q (q (q (q (w 0x26dc0088bb48447 0xfb6260871c87d7 0x16221cc0410d79 0x117448c443b8b82) (w 0x10fe087871e887b 0x200c07f889d0d12 0xfb222bc7250e0a 0xad43c4871b0986)) (q (w 0x1ca439282b9056e 0x211412080750e3e 0xfb60fc883310ca 0x97c1f6856f08ad) (w 0x14c00f87290e0a 0x1584409872887db 0x1c840a6844b0bbe 0x1c1415d82b507da))) (q (q (w 0xfb6238805303f2 0x115e15d82b51185 0x21943c483b30e35 0x32c07f82b30ade) (w 0x78c15b82b5113a 0x20bc1e689ea88b7 0x1c6c390832107d6 0x2094020822308ae)) (q (w 0x15bc2bb88450f26 0x116c344843f0566 0x97c39281e30e3e 0xfb439187050e52) (w 0x1e2438f42238d7a 0x10fe2ee85a107db 0x11141a2872108ae 0x1af411d82b7056a)))) (q (q (q (w 0x88c18387230e4a 0x116e11186ef09c2 0x88c230c4e10ddd 0xed41ea871e88cb) (w 0x11ce38e82b9056a 0x11cc2da859f07d9 0xadc15a845b0e52 0xd14212445b8e4a)) (q (w 0x115c391872108ff 0x88c35e830708ca 0x16d43ee845b0e36 0xae415a84c088af) (w 0x12865a2831c890b 0x1c74256c2f50642 0x115c3918729090a 0x1c6c111830708ca))) (q (q (w 0xa02111c71f08b6 0x10ac21782ed85da 0x11ca183c8bf08da 0xad439489a310d6) (w 0xc1c39087250576 0x7c1908b10860f 0xc1c1d584610446 0x1ca421f89a2860f)) (q (w 0x1c8415d82b7056a 0xc1e183871b0e4a 0x88c18381c70579 0x52215ec4e10dde) (w 0x67c057861701a2 0xad41f640d1868a 0x26a438d43ed856e 0x11cc2da859f07da))))) (q (q (q (q (w 0xd140688729088a 0xfb611187250476 0x12d41c48afb15fd 0x14c11183a102ca) (w 0xc1c15e83ed0646 0xd1406884448447 0xaf61ea872881a3 0xadc15a83611096)) (q (w 0x6438d43078572 0x1c7c11186d7060e 0x1c82183c7250e3a 0x240c39489a31446) (w 0xadc15a87890b3a 0x1c7c11186d70576 0xc8e18382f50e4a 0xbd419183130e35))) (q (q (w 0xc1e11186d7060e 0x2042189c3451039 0xc8e11186d7018e 0xfb611180190dad) (w 0x212c1b189670c51 0x1c7415c82b7056a 0xae61f6871b0646 0xf5c324808b051d)) (q (w 0x1c7411186d70572 0x1c9215cc71f0646 0xad400c871b0ac6 0x1b5c3828119056e) (w 0x1bba08cc2bd0446 0x1b5c18384e11852 0x19a408c871d0446 0x1ca208cc71f0572)))) (q (q (q (w 0x139c24587250bae 0x1c6c00f82bb056a 0x1bbc11186d70032 0x1c6c21c830709c2) (w 0x1b5c08c86890032 0x1c841d5871f0446 0x13843778305060e 0x10e411186d7060e)) (q (w 0x46434480190e36 0x26aa08cc2230dae 0x158a111c3c50956 0x541658583062a) (w 0xb5c10084d309c2 0x117c11142b582a6 0x104427a422386c2 0x89437f42b78752))) (q (q (w 0xae63fc801e844b 0x129c04d80cd0569 0x30342708225002a 0xae415acb910032) (w 0x74416042b981d6 0x169c2e580750af2 0x58c0e380f3191a 0x24c22942bb86c2)) (q (w 0x134c15d82011736 0x58c1af8c0d044a 0x64270801f0572 0xa400c8ba08127) (w 0xb7440140938126 0x137c2698583044b 0x138433286f717ca 0x17cc04f81191672)))))) (q (q (q (q (q (w 0x2f7c01c8b390c4a 0x7c014850d181a 0x138442e80150762 0x2e441388bd28573) (w 0x74c312816512d2 0x63415981d703de 0xb7428a83251672 0x138437b80150cca)) (q (w 0x303426f8be50762 0x1bd408c801f117e 0x3ec07f885d09c2 0x138442e82b90dfe) (w 0xaf606683fc8573 0x120c1d582e7101d 0xaf409784ed1546 0xd0a160c01f002a))) (q (q (w 0xb3c2b142cb87e2 0x13a182c3cb180a 0x205400b82370256 0x15ac1d6830502ea) (w 0x2f9460680370c4a 0x134c270868517be 0xc7c18a8015113e 0xc8400f82b90582)) (q (w 0xb0615c801f0582 0xc8421289050755 0x138400f802913ae 0xb0615c82c1060b) (w 0x8ca183c3f70a79 0x14f2119c2490082 0x8cc0b384510902 0xf2400783f7079a)))) (q (q (q (w 0xb9c00b8afd054a 0x2af41618aa3046e 0x7c1908acd0892 0x33c11940178572) (w 0xf1c44f82f1079a 0x5c0ba8b250796 0xc7c1658449159a 0xae400f83210582)) (q (w 0x5841838908802f 0x5c014819f0fe2 0xeaa00bc2c1003e 0x5963f88b1102ca) (w 0xa941e682330891 0x8ce0a283c9159a 0xae43f683ab12b2 0xb0400b81650052))) (q (q (w 0x702165c00d003e 0x5143dc81c18256 0x1a740c38224828b 0x464348868b0d32) (w 0x21b42a38802844b 0x894020873718fa 0x5142498487031e 0xe0c2248007113e)) (q (w 0x59c2ec8909159a 0x52c00680050596 0x2af45ae83b109be 0x59401482b90fda) (w 0x51600f82c1002e 0xbc422c811d001d 0xb9c0ba83f88597 0x2564241823309da))))) (q (q (q (q (w 0x1fb40a282cb0756 0x5c0b280290572 0xa2200bc01f0582 0x252413041458082) (w 0x1c1ba8acd044a 0x137c082c449020a 0x2c4c01480c90762 0x24048800b1192)) (q (w 0x7c00b809b012e 0xa455e80c90382 0x24400588c91626 0x7c00b80970006) (w 0x5942b8801e82cb 0x41608281c082eb 0xc04d83b109be 0xa455e80910012))) (q (q (w 0x2c46480971626 0x35c0fa41c1802e 0x59458489590756 0x3240ba819d0256) (w 0xa455e80910006 0x2c46480971626 0xa2a06bc01f002e 0x249c0e0412b862e)) (q (w 0x596151801f01ae 0x59409589970a79 0x2c464809b07fa 0x35c125801f002e) (w 0x4ac20781048257 0xa455e80d7124e 0x26c1d884df1626 0x2440048003012e)))) (q (q (q (w 0x7c00b800b1192 0x75c16e8b328007 0xcbc5ef8b3909a6 0x2f9404d83b109be) (w 0x5433281010dee 0x2f4c27080970d0a 0xc1460681190122 0x25c00588c90006)) (q (w 0x522001c01f002e 0x67c1fa89ef12f6 0x5e2f98aba8017 0x35e090823d1915) (w 0xd14299843d05f5 0x90c0fc814b00a6 0x4062ad87b10482 0x41608c803f09ed))) (q (q (w 0x4c409b8b0f0d59 0x17c405b800a8243 0x90442480f08257 0x17e087805e826f) (w 0x596200830f0ea9 0x7c029820f1745 0xf7417a890882eb 0x306420341c18136)) (q (w 0x94c0bc85bb0fce 0xd741ac8291092e 0x11f4105896b09ea 0xea427286591726) (w 0x164067838d085e 0x343aa8315063e 0xf34097831d059e 0x1dfc25d89310796))))))) (q (q (q (q (q (q (w 0x1c543b181c1176e 0x5d404d80190e6e 0x46a0bcc0030232 0x70609a800905e2) (w 0x7d61ab841d0ea9 0x652112c14d024d 0x46400041958232 0x8ce08c85008003)) (q (w 0x285a11ec1190a05 0x46415f424b8232 0xae608c858484c3 0x161a15fc11910ad) (w 0x46429a42c18232 0xc1608c84f68597 0x1642183c11909f5 0x4641cc43178232))) (q (q (w 0xc9608c8b588647 0x283a197c1191509 0x4642a243438232 0xd7608c853886b3) (w 0x26ea16cc11905b1 0x464307435f8232 0x8a608c822886c7 0xdb20b9c11902e5)) (q (w 0x46403c436d8232 0x56608c815880f3 0x11521c1c1190899 0x46406c438d8232) (w 0xb7608c82dc81b3 0x3c208cc11905c9 0x14b428d81730042 0x106c45a85cb0af2)))) (q (q (q (w 0x24420086e70cb2 0xdbc1fd80750136 0xf3417a86b10ec6 0x106a0b9c10f08da) (w 0x145c2df80a301aa 0x173c51f85270a46 0x356087825d00f6 0xb96107809b04a9)) (q (w 0x7c40f982310211 0x2614023842b0052 0xc7431a833b063e 0xbc401b840b0602) (w 0x33c48983cb0e6e 0x35432c82370122 0x5cc05b80c90cf2 0xf343aa871501d6))) (q (q (w 0x242417286e708da 0x2c0434c403785ea 0x22240144037806e 0x21c42085f081ab) (w 0x5ce10182448213 0x7c608483790639 0xafa101c2f507f5 0x12c426d4231860a)) (q (w 0x2b3407942e584be 0xedc59a841a81e7 0x15bc2bb8845104a 0x1cec131864a85e3) (w 0xe661a284b88677 0x1a120a3c1470d31 0x9121d4c6ed021e 0x44c1b343c780ea))))) (q (q (q (q (w 0xbf40bb43ed8cb2 0xac41598c8d043e 0x8fa0bbc56f0b7e 0xb644b743f18296) (w 0xfd60f681e908ce 0xa2083c2ab020d 0x4c11a44078892 0x1bc02c44118122)) (q (w 0xe861d08028883b 0x13602a83410099 0x227c07f8a11019d 0x4fc152810b0026) (w 0x5241738894885f 0x13c016802b00b2 0x104405680b300de 0x42c0488013085e))) (q (q (w 0x4fc07f82a5113e 0xb660987508057 0x42a027c3a90de9 0x4c15242e7827e) (w 0xe72173c13f05ce 0x74e0e981d50302 0xd241cf825504dd 0x6043ce81bf09ea)) (q (w 0x3419f804d03a6 0x26341e48059081a 0x2cc056806f046e 0xb9c01580ff0822) (w 0xa94048810b113e 0x54180406f827e 0x3fc05380e90546 0xd041b882c5113e)))) (q (q (q (w 0xac08583e5019e 0x29e09f82a500de 0x2b608580ff0099 0x524056817b001d) (w 0x3fc055806d054e 0xbd2056c2a5113e 0x1b405684f50692 0x3fc1de80a70156)) (q (w 0xb14048889f05ce 0xac1f280cf067e 0x1b609f82a500de 0x1b403582c507f1) (w 0x4fc152806f07ca 0x24c402c402b8056 0x1994081868480d7 0x1be0a3875480db))) (q (q (w 0x80a053c1cd0051 0x1b459c40ab881e 0x132036c01509c2 0x202c61f404d830a) (w 0x3ea056c0ff1872 0x24448940e98022 0x4fe03a81348207 0x9020a3c4770b7d)) (q (w 0x98429d41bf8ac2 0x19c03282ff0656 0x107c20d856909ba 0x209430180a3014a) (w 0x9042af88330a32 0x98c029801f03f2 0x664014406587c6 0x2964f7802880cf)))))) (q (q (q (q (q (w 0x24bc03880c50b7d 0x31614a82b080e3 0x30a0ccc4b50051 0x14b44a2827901a6) (w 0x1243e1860d0722 0xde426684c509b6 0x170a024c26901ba 0x6fc2dc40c38202)) (q (w 0x6fe095802881bb 0xa454587970255 0x2e0058028839b 0xeda095c12b1701) (w 0x1ec42ad85b305ca 0x21c0e286d884c3 0x9be422830a838b 0xa9e58e830f0e75))) (q (q (w 0x54a162c03d06b9 0xb9603a8087026a 0x79c3a08295193d 0x2fa20f3c3050466) (w 0x1292173c3cd07d6 0xa20bbc36102ee 0xc4c01442ff93ae 0x9e418c43018082)) (q (w 0x322408080f10ae6 0xd060b188b0867f 0x14cc2e0841d0169 0x9b205ac3c3068a) (w 0x21b40a4818f092a 0x57625f814b02ba 0x27a136c3670c8d 0x41c15982571036)))) (q (q (q (w 0x172c014857902c6 0x19940698b1d0082 0x24e37f8093002a 0x15dc16e8825131d) (w 0x19940498c6701a7 0x1c0c37b8471002a 0x1bfc37886f506c2 0x34e1b080d28127)) (q (w 0x41e05d80b90609 0x126c2d383e106bd 0x299427e8107058a 0xacc14d829903da) (w 0x199406981078632 0x24c369818d002a 0x1c0c35186f708e2 0x1bfc37886f506c2))) (q (q (w 0x58e2f681768127 0x263a049c4e10125 0x5de0a982e50186 0xc4c06886d3031a) (w 0x1bfc1b089e90052 0x34604987030dea 0x149c18c82790be1 0x97c080829b8ae6)) (q (w 0xb760498300858b 0xc1605b88270599 0x3162b780c502c5 0xa4c0fd825911bd) (w 0x7a40f685e10a5e 0xf3c44080c507ea 0x169c24d85290a46 0x10401483050be2))))) (q (q (q (q (w 0x1bac3bf836112b2 0x11c4220876b0d6a 0x17a0b1c2d1068a 0x1b9c103839906f2) (w 0xd14222815307aa 0x304418c866280bf 0x2dc05e82790af2 0x6842d385cb06f2)) (q (w 0xf5402f8361191a 0xd14222815302c6 0xb742228153038a 0x17e0688093068a) (w 0xb94080829b02a5 0xc0436e852b088a 0xd14068805f0eb2 0x59c05a405f8126))) (q (q (w 0xa421b89cb0252 0x3461a289590626 0xb345de81a70199 0x170459e835706ca) (w 0x1efc412815d131e 0x344633856f0aee 0xa439b873b01d6 0x7040a989590626)) (q (w 0x17c1a286f10e5a 0x12432540cd8126 0x7040a983d5019a 0x24c02f872d0e76) (w 0x54c1ea833e8093 0x1b6463e844505ca 0x1cec39687370092 0x24c1a2805f0de2)))) (q (q (q (w 0x17e05b83b28093 0x2ce4024c6c70091 0x12407580f28127 0x158420b811a819b) (w 0x169c2e582cf04fa 0x54c1ea898f12aa 0x33436a844505ca 0x1bb408b8093068a)) (q (w 0x1b1c024870b0e32 0x24e1c383988093 0x33618c81010ae5 0x34602480eb00d9) (w 0x2d2079c40f113d 0x5761a2816712b2 0x240af84b7166d 0x25641e180b5102e))) (q (q (w 0x3fc009815d068a 0x3ac085889f054a 0x1dfa024c0d10092 0x25ba068c30f054e) (w 0x7a0aec433086a 0xd5c27c41638092 0x69e0248b7082cf 0x3ac4eb83410051)) (q (w 0x6e401441fb8092 0xa4e17a8a228373 0xaec05b80bd00c5 0x2d9c02981750712) (w 0x2074149815307aa 0x69c0b180490372 0x18e0248bed03f6 0x18c0878341080d)))))))) (q (q (q (q (q (q (w 0xb12031c04901d6 0xdbc0a941b9810e 0x170c03a810083f7 0x1f4149cc8d026a) (w 0xd840bb818d0da6 0x1bc4369818d0dfe 0x5de03181a702c6 0x1d409b82790199)) (q (w 0x97c029813503f2 0x6e45c7429b8362 0x58c0bb829b02a6 0x2fb40248063034e) (w 0x138c61c40638092 0x3ac0318177809e 0x28c44c740638092 0x4c443686b08537))) (q (q (w 0xaee00c80628263 0xf3405b81670b4d 0x17c20b3c07507d6 0x90a162c08700d2) (w 0x10040a5841b0ab2 0x59c19b82031542 0xf3412f895700ea 0xb761f581b105ea)) (q (w 0xc0615d8049171d 0x20cc24e860315e5 0x170c4d782b3131e 0x14c08081f90ae6) (w 0x21c12f81b90dfe 0x12416e81530602 0x58c0d382bb00c6 0x1240bb804917da)))) (q (q (q (w 0x124050406381d6 0x305c1fe406380c6 0xbfa0b1c0b7017a 0x41a0bbc0eb056a) (w 0x34c0bb86d3031a 0x1bc41b080150cca 0x1a8c37b8be508e2 0x35a083c0630dfe)) (q (w 0x102409c40d783de 0xc842418015057a 0x18c07583ab020e 0x41e00f84d309c2) (w 0x2c7c25281b303c1 0x117c13282670556 0x194431f865502ef 0x2ce20d3c2690cb2))) (q (q (w 0x82c0e94107820e 0x58404d8ac504a6 0x11c400085368367 0x2e404d84450856) (w 0xdbc60886650176 0x2ee35180b705ea 0x6e61ea83611399 0x1bc416b86ff0dea)) (q (w 0x2ec0a986fb0032 0x78603181070e06 0xde40ac8c110cc9 0xf5457981410c1a) (w 0x1bfc22f86f5010e 0x54c0f086d3031a 0x18c38186fb0176 0xdba05dc0b7020e))))) (q (q (q (q (w 0x3bc17841418136 0x94a0acc0b70562 0x168c04785791306 0x1d641e289770d02) (w 0xde4014815302c2 0x103c60880410406 0x19f439d877f062a 0x2f405b877502c6)) (q (w 0x6e20b1c01904f2 0x21f4564867905ae 0x3bc0d041e181d6 0x99c0a740ef86c2) (w 0x1f7415780410896 0x16e42da84270af2 0x8cc14185d50a7e 0x1ac43b881130646))) (q (q (w 0x3be05f80c101de 0x9a4519808f0c95 0x7a40ac414f84ae 0x26d413282670276) (w 0x1cbc353845f0466 0xde407787370e66 0x1f40a981e11822 0x30405e80b70282)) (q (w 0x58c5e4823b017e 0x18c00c827909c6 0x7ea05fc0bb020e 0x198c46f8075010e) (w 0x167c4bb40c18bf6 0xb5c1dd85b50eb2 0x1bac19080870e76 0xc543ba8b710efe)))) (q (q (q (w 0xc64257898e81df 0x16e442285790b7e 0x26d20a0c3d50616 0xc84372820904be) (w 0x3bc5e483d50282 0xff4101837902a6 0x2fc060840f1822 0x138c05e827d04f2)) (q (w 0x18c07580b70176 0xdac27540bb820e 0x200c2928572817f 0x3be0d980288183) (w 0x25e4576820b1695 0x79a0acc16115b6 0x5840e940338066 0x82c12a41639466))) (q (q (w 0x27ca0b1c16102c6 0x9d409b41a18416 0xadc03541e18f32 0xa440f5831f08fa) (w 0xc64215812f063a 0x6c422284bb1262 0x158c37a41e785ea 0xf3418e82cf062a)) (q (w 0x26c25d89310796 0x6437882f50dfe 0x2fa4041884283d7 0x1a8c23885370002) (w 0x11d42b141fb82a6 0x2f2403e823392c6 0x117c01e81fb0dfa 0x7ac0a982d70dfe)))))) (q (q (q (w 0x6438186fb0de2 0x7ae18f831c807b 0x26c1c2823700d6 0xa402084490492) (w 0x6407582f50366 0xc4403a816280d7 0x2f2403e8c8d0ee2 0x148c2df85270b66)) (q (w 0xb5c2e4865c8137 0x58a0acc77502b2 0x2f240ac809b1942 0x5fa04dc0410052) (w 0x58c03e8075029e 0x6439b873b1792 0x15bc0bb82b0829f 0x56629485231102))) (q (q (w 0x6442b2881904fd 0x155409d8205052a 0x564078808306b2 0x1f44c0826504ce) (w 0x53c01481e30892 0x1cdc399872f0d4e 0x1ac0a9809b0e76 0x138c07580190476)) (w 0xd844d5406b807a 0x11bc2628bc900fa 0x2d9c0ba8b710856 0x9b8032))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,218255339962378),(1,1761395),(3,1277980),(5,129205166882862),(8,14161666199),(10,12483534963),(11,927828944681304111),(12,1695927),(13,279805884528870633537433624608),(14,102816619053134),(15,1917043),(19,15704932439),(20,1425454),(21,1761313),(22,126454441230369),(23,8670929095176056193138),(25,53171574250566331846787313411857465361),(27,118210050277488),(30,569508639873908779933422051354),(35,7674638255069479444620),(36,129208119935007),(38,8597106069191733158024),(39,102265185058849),(41,1917106),(43,708186330525489717430808944659),(44,14228750536),(47,15772278811),(48,102264782405665),(49,15503671327),(50,4746383458970722347661785047441430),(51,102815948431406),(52,86748064946293707244830742),(53,4766935765498016458411385764962330),(54,102265185525793),(55,10604118049),(56,20106906153539448682002546451022028822),(59,279794095989347741577211330592),(60,18943588268311194510422012578471624736),(62,66528104685657),(73,8671010163267883942002),(77,579425459553123531669099053088),(79,837753097937174585),(80,15704997952),(82,102815948292142),(83,96768433111086),(84,7933045809333962793113),(85,118208037339250),(86,15704342561),(87,124257364779122),(88,115456841883737),(90,581901641457230741620535795826),(93,837705266966552603),(95,34155991763765507513384977),(96,164715609380843959240510490288905569746976),(97,106696226521751309313826838),(98,560805281397808215825753889620395223695392),(102,4685536234389827135951622015025174),(103,119311441690777),(104,12987435622747251335200),(105,6510953098417758832383788214124573),(106,11140472878),(107,4169401060404111015953),(108,47688082829932397421023843468236267546),(109,12215115830),(110,1544765462205054998),(111,1053959973032108121),(112,13356105774),(114,8117414156033902870561),(115,6491138632567066771701514558128160),(116,116012369576095),(119,118209781841966),(121,14832353313),(122,87971601793177),(128,127247965455200005283831830),(129,118211594543257),(130,1751943688910815250),(131,102262299164703),(132,26297162157928485549760538),(133,10604380193),(134,102815948218414),(136,10470228001),(137,1035941171509780551),(138,66497783087353573571510412),(139,113256207884352),(140,68623768606604394096035633998932336674),(141,1058472919313989746),(142,1908873),(144,1612415116274950179),(147,11437526309087280939033),(149,708172733762614016875667128351),(151,1810632),(152,1360122824748253219),(154,127008022642802),(155,16926990841650492131721238),(156,130306356666570),(159,127008022347799),(160,313094008879944621460635212745380939137056),(162,5829855727767865909295),(163,874021033058849703535061688342),(164,12081004712),(168,767611684168065468537604784168),(169,1753174),(170,113811198828608),(173,11409891374),(174,1657386792058101839),(178,12987503189937143603232),(179,571993285550300160799170363423),(181,83567246057496),(182,10604183585),(183,411078048925822023393198867443441444667426),(184,12215058489),(185,11437499269896189689875),(186,15704973424),(188,14429905008),(195,100066161795102),(196,1292589724481404966),(197,8486322012607902048303),(198,102266795671609),(202,32342455257719094366240786),(203,10994750418568285085706),(204,15503999022),(208,824258247879999602),(209,124259243802738),(211,911193387757022915744395403321),(214,127008761249990),(215,1058448728715903022),(216,118209714733110),(217,118209782341746),(218,819738702582046743),(219,124258908258418),(220,2454451365810391832186183173267483),(221,128655343976476),(222,8633913983448204361744),(223,708172733762614003680923615263),(224,129208120172658),(225,842269348995481720),(226,581894085006847395835221893143),(228,401447),(229,15502549038),(230,4766829272729370187430001906024479),(231,12550815901),(232,91267048939569),(233,101716906598566),(237,1058472916629209118),(239,837753099548024890),(240,160950038829221803346454855702),(242,34155991763778151293124625),(243,435599649324858683056143423775959748714528),(245,129206710804680),(248,500188225372323113556076912666),(250,1585381975316463648),(251,10200817688),(255,11437373171306787553299),(256,117660227362905),(257,120960708722802),(259,12214730809),(260,128658296356969),(261,100617462112370),(262,102816485367922),(263,102816619585650),(265,100067639189619),(266,1855545175863590960),(267,13208904651217364893760),(269,299615645461932312132623532057),(270,8486430098996811202592),(272,103366958025213128301256783),(273,2454456322406842629050850762940448),(274,93696215596118192817561625),(276,20106885910746344471045829746059583510),(277,931000430673260010152024014902),(278,8486322015910195494942),(279,544750443698991235197847158899),(280,30226244885683268952932362),(281,279806791481530298336880934944),(282,7969808679346279465096),(284,842273747042017394),(286,224852409729034),(291,279803768576604373966018437152),(292,569514683359232170312969084960),(293,3689767695691845009436),(294,4317051569790614134802),(295,284756435391235138336973930506),(304,1042382087327481035551121268758),(310,103368765932232590506852407),(311,1022607993285230248612063797330),(312,299615645461932311582196629529),(320,119311240388806),(322,36572404390318332344270870),(324,711652310518538270),(327,87421711753366),(329,314456632491787706380785083905768782487584),(333,106393995454161071016435744),(334,247606446115881701997610811420),(336,100615985537169),(338,10604445729),(339,106393072693605826090950688),(342,11806425149670160793647),(348,1824012830304206920),(351,1747451636638908488),(352,1837523629186318408),(354,512536495962291888944903872538),(355,103366957998188231465033759),(356,14430101663),(357,1769969634775760968),(358,112163609067634),(360,3579060206902842753046),(361,15975173134247602159645),(364,4021867640762111950892),(365,1468229558850879559),(367,119311106113690),(368,15638077608),(370,1040394189776609303),(371,1040445325859037242),(372,12550856863),(374,119311441756367),(376,97021979058146242017361942),(378,14430134386),(379,117661637206080),(380,6641625099887354978334),(381,134155586650226),(385,945844442769850512),(387,216056316706826),(388,134155586912370),(389,846820507706706249576388157522),(390,11812397102),(391,12987052816778924843040),(392,103367622153040725921095702),(395,6774587281134231325918179115991110),(396,11806461178467179749408),(398,14094516424),(402,1841990941372817435),(403,14094499994),(404,13245271208861257801798),(407,50180385232885341968731617219062284306),(409,14564376781),(410,12214255649),(412,849263441162063704976221536281),(413,927825091356991543),(414,121509928059024),(417,56831271426894235268499945912483307554),(418,129208120270962),(421,15705333875),(422,1657451112078770224),(423,842274297670369430),(428,1823983689890258962),(429,1058464122482843762),(433,4206118886174890352650),(434,13825605713),(435,12618117929805699014681),(438,247617025176164644919093821456),(439,118207835979890),(440,116562259992721),(443,846820506821127387566534443087),(445,837722862441324602),(446,6862904951883411439632),(447,6774587281134563385326454354542662),(448,1040450825364340943),(449,2292159902540046377447467346436130),(451,14295916658),(452,124808731189362),(453,117661972979827),(454,67797767440828522424378891775988981789),(459,16443416690),(460,8671010161618616500338),(463,134704335839346),(464,15503843374),(465,127007821783185),(469,15436898419),(470,111611974221965),(471,8634013070887551639688),(473,15772278938),(479,111229661834623443360555056),(481,1058472920589369458),(482,279805582297415733729571758112),(483,1396198901304148006),(494,842273746773524594),(495,124259244089458),(499,1860102650487038022),(501,127008090284239),(502,846820507706571121248212541495),(503,711652308370792478),(504,1396207697464320050),(505,6494033124652764831889),(511,257522661221303457866307723295),(521,91277921235013572783104045),(522,86864707313694),(529,113254932553775),(530,1058470171139063982),(531,194621209395299),(532,118761685827698),(533,15705358563),(534,1040433780786192499),(536,1916979),(541,1040455772965273766),(545,13577312604387119996975),(546,1017931725769457778),(548,113260301647919),(551,10884029392041627942946),(561,10469965857),(565,64473683330876377718920003313610309666),(566,14497276018),(567,134155586953330),(571,1022573837773095336522956595222),(572,15705006261),(573,15503999159),(575,8671010159969348993138),(582,10671595673),(584,102816686727282),(588,450657930411919904025178538010),(592,129206710821066),(596,12148154512),(598,129207046365298),(599,927841585306673206),(604,1017928976990388338),(605,118761685434482),(615,12987543773460409483296),(617,12483190880),(618,1020099166546597742856454406176),(619,55315034689386229911437448),(620,15503999127),(627,1062978719843836079),(629,34155991687204313848086545),(633,102265185525790),(639,127008761110678),(642,15089887040847405711394),(643,279805884750272098667825020966),(644,127008761127078),(645,3514655),(651,3449113),(653,3547417),(654,120960709116018),(656,1058448729051603058),(657,3383583),(658,1042382087290659613793833115686),(661,12214599737),(662,3547423),(665,1058473471284396146),(667,217710953578554),(673,11031603344631304355874),(677,3481903),(679,3547439),(680,9039967574837121597554),(683,1053960524130369650),(685,3449143),(688,3547447),(690,11806425149670160719904),(691,10671571097),(693,129204361732241),(700,3547457),(701,8154402232967904018479),(702,963870386419859479),(703,224308023345210),(704,15571149026),(705,102265050841121),(708,3252579),(710,126454307012641),(714,36574175471421784959795225),(716,113647623771502378138214455),(719,3481935),(720,3514703),(723,29319698112917294823981078),(728,129207381934285),(729,3449175),(731,3514711),(736,127008761258150),(739,34155991763778151360233489),(744,11806208973589243494429),(747,299615645646426784365235789894),(749,31435871654542306642878486),(760,10551929453568162258970),(761,10671562897),(768,1445717610041311280),(771,34156139261156903793066016),(779,129207784399021),(784,111611974123661),(832,10201276503),(863,14429708442),(865,12282224794),(867,15772475599),(868,1058470720626352294),(889,963872582959571002),(927,11812519982),(966,15772278865),(969,3383655),(975,126451421356128),(976,126454038577241),(977,69518842983037269615321177),(979,10201464921),(981,1950094376537817120),(984,3449209),(985,747805852612901954708832616486),(991,3383599),(995,36574286124865180886564896),(998,2892063),(1000,127243907148985244444270679),(1002,36573843430029008950460454),(1004,1860035030454681622),(1005,36574286084320138245832736),(1007,279794095952431733781381193750),(1008,26296202859679909463449626),(1010,129207381934287),(1016,129205167055014),(1021,11142297321521979711530),(1022,13893156945),(1023,3023151),(1025,11806425149669892284448),(1026,85769423659067),(1029,10738720921),(1033,11437526296992653131814),(1037,127005942538393),(1042,3514721),(1048,13893214362),(1049,3383607),(1050,36574286156372784414244886),(1053,2398324453952576544793),(1054,2810167),(1055,16926990787607296603275286),(1058,3383639),(1061,26599578134329822517215302),(1065,117659958714422),(1070,12550660246),(1071,1062978718233223343),(1074,3383631),(1078,11142342363015744405542),(1081,8486340029205837258813),(1083,13208413754460270542886),(1087,122105197422654854925770786),(1088,3481969),(1091,15503851727),(1095,12416630957),(1099,1544801199621603384),(1101,26296534923593984359268377),(1102,12550668447),(1103,10604478497),(1105,927841589400092719),(1107,13872496542762679066649),(1108,1400686012351053880),(1110,128649974456375),(1111,36573843362457421347078166),(1114,83567246254135),(1116,7600743172038122463310),(1117,120960373448863),(1118,13893214406),(1119,15772344527),(1120,10671570967),(1121,13208332681418425950255),(1123,7600783725329784504367),(1124,15772278982),(1125,100617059377297),(1126,13872496541113814548536),(1135,19647258430258388293386262),(1141,534854176828936409132123234440),(1145,11806461196059701379097),(1147,1589895470011703334),(1155,968389380955103382),(1156,14430126247),(1158,114363102478503),(1168,12987016787981636993041),(1176,118211594494102),(1178,19647110851799450076315670),(1179,819734300642893855),(1182,118211660873787),(1183,26599578134303431016529942),(1192,289712427268365146958739079202),(1195,1040449725517127830),(1196,15772434637),(1197,129207784562893),(1201,34156139369260888915304480),(1202,10738720925),(1203,10671595665),(1205,29319698112943136233275424),(1208,26599578080272879938953242),(1209,12987052816778052313120),(1211,100949475365906288218857546),(1212,12282306713),(1213,102816485294234),(1216,299615645461891771489036132384),(1218,113260301778991),(1221,10671570977),(1223,12987052816778589241376),(1224,87421711761553),(1225,15503999081),(1226,34156139369260888311283782),(1227,130305953980587),(1229,111225344855148633803726895),(1230,119311039037584),(1232,12550750365),(1235,61056435924611024069853206),(1239,11437373169657520209951),(1240,279803768724178326555694850080),(1242,36573843362462369485094944),(1248,127000640020519),(1249,14765211731),(1256,12618009843415447429145),(1257,12282232991),(1258,120959836577951),(1260,1058449279075868826),(1265,14764630091),(1267,34155991687204313848217632),(1272,11843201539279130247199),(1275,827042477460455760500823244872),(1284,1504253408134668358),(1289,240186664156269352916145717279),(1290,13356097706),(1295,100957481266335730660638790),(1300,1932165742687092768),(1302,127008761110687),(1304,15503843409),(1316,15772287183),(1320,1058470170803519662),(1322,972886933268275348),(1326,1062970472500002995),(1329,222109201236019),(1330,123616834470152191827386402),(1340,571996609764109550677863374870),(1353,11806208973588706598929),(1356,129207784562858),(1359,19647258394225192691089440),(1364,13557293213),(1369,1035927976296177703),(1371,74051170959814380025741344),(1373,113259362254895),(1377,12617969311018801094687),(1382,113260301385775),(1392,1035945575864393792),(1399,108202698242195238399959087),(1401,113643491624268673533354039),(1404,1914087023149891622),(1406,968390482211307670),(1407,128656954998938),(1408,14429937823),(1409,130307833036971),(1410,103366643761311),(1413,11812593833),(1414,15503581354),(1421,927841584031473721),(1422,12987016787981905813536),(1424,111225640025577860217970735),(1426,120960373448861),(1430,14362542169),(1433,11806735945873540644896),(1436,12483190848),(1441,101167352111263),(1442,15772278985),(1446,113259362320415),(1450,13872496542763753201720),(1454,13557522589),(1459,128656686399566),(1461,13872987473606244515896),(1462,8486430102296889712670),(1463,4464580488031405129753),(1464,15704998008),(1468,8486430115490425069607),(1471,15704998003),(1474,98967590600800),(1475,1035927977906790439),(1478,128655343992862),(1479,128655344189494),(1480,126456320385126),(1485,837753100084912186),(1486,1035894442332856384),(1487,12987435652984156684320),(1489,15704998000),(1490,128658297012326),(1494,129206509469840),(1496,1040449725315760209),(1497,13577312604388730609711),(1504,108861315620945),(1505,127005942538399),(1506,113259362320431),(1508,1884256),(1509,15772278855),(1510,102264246001680),(1513,102264782872600),(1515,128655343943704),(1517,8486466127797655748697),(1519,12483190896),(1521,14362214489),(1522,12483231859),(1524,117660227149882),(1526,15704997984),(1532,134155184078957),(1534,255044967790932805512935850016),(1536,34155991763778153507848224),(1542,113262180851790),(1543,113260301500449),(1544,14094147738),(1570,927828391167139870),(1571,1072087206259336866963938205728),(1572,8633859946850014077069),(1575,1035927977369919527),(1579,85769423691809),(1582,11812552750),(1585,500915584819723041118006952914951292125218),(1590,819738700904136727),(1598,113261912113209),(1602,96722736381093845670412320),(1603,10671562785),(1606,12987016787981637378080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c5f6836100f1 0x824357809b02a6 0x2dc45d2817516ce 0x18c01e84e300d6) (w 0xf608380190176 0x11b2035c0d90cf9 0x33a04dcc8d079a 0x24c432e80d983d6)) (q (w 0x3c403a807b0976 0x1d6404d85cb0a5a 0x1bfa09dc2f50efe 0x1d40f086f50136) (w 0x3ac2b785bf03ce 0x1b220a7c1b104be 0x24c41e5831d001a 0x53c29180f100ea))) (q (q (w 0x111402080290276 0xdfa0a7c2f50362 0x1d6406882d106c2 0xb5c0848971071e) (w 0x1dac3ba877f0dd6 0x167c1a3803d00c6 0x3c429185bf0a52 0x32343b841598176)) (q (w 0x2f240b1c3d50622 0x148c2d985bf02b2 0x54c0e280f10a4e 0x2ec0318347029e) (w 0x53e2388107007a 0x1dac200840f00d5 0x2f2c1dd406b8d6a 0x1d620acc7e506f2)))) (q (q (q (w 0x149c2d9815900d6 0x12b40a980870be2 0x1ae38186eb0e76 0x12ec49880d90c95) (w 0x1bc40f0807500f6 0xbd40d884ad04be 0x31f40e281e081b3 0x5d608386d90de2)) (q (w 0xc64159822714c9 0x63437f857f16d6 0x1ec437b86a30da6 0x5de291856f0a4e) (w 0x564200830f0db9 0x148c2df85270b66 0x97c0f0415981e2 0x18c078817702b2))) (q (q (w 0x263a0acc471020e 0xbc1b841778f1a 0x15e40198a490c46 0x1a8436e81770b96) (w 0x21c04186d30dbe 0x3640a9817502b2 0xf405d814f00d6 0x54a019c0eb020e)) (q (w 0x11140fc825f0fc2 0x10ac5b88053171e 0x18c05d803d0066 0x2dc4d34033820e) (w 0x17c2f8403d81e2 0x54c57081b880bf 0x2f433380ab0e0e 0x85a035c6ed016e))))) (q (q (q (q (w 0x11141e58421059e 0xa407881b300ea 0x16fc566852d0f26 0x3ac17a809b0b96) (w 0x1c1c38a810700d6 0x1ae019871900c6 0x54a055c3d500f1 0x1c1c08b80ab00d6)) (q (w 0x1c6437686a5020e 0xcc38580630e22 0xde408486d480d7 0x14743f2815305ee) (w 0xb3c0178371067a 0xecc4648a49016e 0x41c03580eb0642 0xce01980a10066))) (q (q (w 0xcc08780631791 0x17bc08c87d080d7 0x2be205dc3d50bda 0x1c4418885b50392) (w 0xd340768ae10e0e 0x1c5408b845f0176 0x1c44352870700da 0x1c6438580eb00c6)) (q (w 0xcc015815300d6 0xbc1b88a4880c7 0x18c03680a1005f 0x1ac01980eb0216) (w 0x18e0f682b28067 0x18a035c37b0de1 0x232c0a4406384b6 0x1f3401e40bd8ad6)))) (q (q (q (w 0x80c1d38380807b 0xbd44ab83eb02ce 0x5dc1ea803c81b3 0x22e439d403d8642) (w 0x3b619983c281d7 0xd52083c04116f1 0x2f2c2254119942a 0xdcc1c3831c829f)) (q (w 0x566190835106e2 0x914121821906c5 0x54a010c021029a 0x8407841678006) (w 0x23320bac52d0ac2 0x1ccc39d833b01d6 0x98c26e40eb8e6e 0x10c183851082ff))) (q (q (w 0xc8407484a08087 0xb5c0ae837e81d3 0xf4c1e78361163a 0x26c47b844482bb) (w 0x26c0ae81528323 0x90402d824c8367 0x89202dc3930146 0x229a051c5b90ac2)) (q (w 0x192c19d807f08ee 0x1fc02d88a68373 0xddc32a877504c6 0x1ec4075812100f2) (w 0x146c2b088450f26 0x107c2e585bf0b86 0x1c0a02dc153165a 0x192a075c64502fe)))))) (q (q (q (q (q (w 0x1962090c9d106ee 0xfb20bfc22508be 0x71c0b441c588be 0x66e0cd802882d3) (w 0xa20cfc19f0051 0x55c014416182c2 0x7560ea802882af 0xa20f0c1f30051)) (q (w 0x71c52841e790be 0x7b63f8802883d7 0xa20f9cb430051 0xd6c01441fb9616) (w 0x85e0e38424840b 0xa210cc1c71891 0x139c014422593b2 0x9365868028846f))) (q (q (w 0xa20aac1550051 0x71c1d7425385f2 0x70e0e1802884cf 0x11fa0e9c1d30051) (w 0x2f401441c7838e 0xa608c8028817b 0x49a08cc02b02a5 0x77c07583671382)) (q (w 0x42a075c7030c8a 0x182c4128177005e 0x1a3c256815315e6 0x13cc34a845f0d0e) (w 0xbe019869d0d32 0x106408c82210685 0x21944228825191a 0x117c26e86030c16)))) (q (q (q (w 0xf54236868c83bf 0x1a2c62281df079a 0x19fc34c84f3005e 0x61c34a869d0d1e) (w 0x382017c23b0066 0xd441aa80e90096 0x256c1908217175a 0x1e9c20f404b8756)) (q (w 0x3409181251782 0x75c186873f01f6 0x3862b785bf0566 0xba06ac14b01a9) (w 0x17cc5e6404b8096 0x160c13880bf17a6 0x1bfc378845f002a 0x2ce412f86f50df6))) (q (q (w 0x2f94025802f09c2 0x2fc0ac86248097 0x63437686f50096 0x1bec381845f0476) (w 0x3fc40580608247 0x48e017812300c3 0x8ec0c680c10dd9 0x3060a6870308be)) (q (w 0x792091c1230dfd 0x564384862707aa 0x191a092c45f095a 0x49408c8b6f190e) (w 0x1c5422f8155029a 0x12c38887190e16 0xb3c1f34125805e 0x2d1446485bf063a))))) (q (q (q (q (w 0x5561ea832102ee 0x2f2402584ad02a6 0x56407f80e882b3 0xaa427a40e9805e) (w 0xdc409c84a90aa2 0x66c00683870e7e 0x2aa4014812f063a 0xc845a28a491192)) (q (w 0x53a097c02f0096 0x311c10b85df0842 0x5aa09cc77f03c6 0x4e407f811f1016) (w 0x1d643ba812f170e 0x8ec091812501d2 0x7240c840e9805e 0x1e431387090b8e))) (q (q (w 0x9c4323807d0be6 0x1c5408b870708be 0x1bb435287110e16 0x17cc31241238476) (w 0x117c10d80bf0c8a 0x1a092c6fb00d6 0x1afc4da80c7052e 0xaca058c2f50162)) (q (w 0x15e42b0881301aa 0x2bcc4da860d04ea 0x97c058815307aa 0x1eaa06ac45f0163) (w 0x26c48485cb03a2 0xb4c33a412f85ea 0x16c267848d0b96 0xbc11d804b025e)))) (q (q (q (w 0x354074873306c2 0x12c091825f024a 0x18ba06ac02f01d2 0xd9a092c36509d6) (w 0x1cf43278b2d112e 0x35606a8bc88273 0x24c40ea84810639 0x24f422280971212)) (q (w 0x174433c414f8dfe 0x16e4422857901c2 0x1e41b285f3038a 0x2c403e814f02a6) (w 0x1d5435887710e6e 0x48c12f80d50dfe 0xbc11d80e90096 0x3ec04481108163))) (q (q (w 0xbc05880ff12ca 0x101443283168163 0x18e42e880d70ade 0xf4c24685f30cfa) (w 0x16c16b8079079e 0x1c64238812f02a6 0x1cec1b0876b0d6a 0x3a43ba877f0eb2)) (q (w 0x1c0c11d802f0096 0x6cc20f405b8162 0x15dc4328881104a 0x7bc549856f0aea) (w 0x17cc24686390cfa 0x12c238805b116a 0x1dd438c8703005e 0x1d64074873b06c2))))))) (q (q (q (q (q (q (w 0x5aa02dc0b10efe 0x356231811f091a 0x2c438c875900b6 0x2ac384405b805e) (w 0x1c1c22f814d0322 0x1c443858715022e 0x2c611d86ed0d4a 0x3043fd827b00ed)) (q (w 0x15bc3df81e3029a 0x26c26740d79006 0x209406b873306c2 0x3a402588030aee) (w 0xb4c2ef409b80b6 0xb3c06388c30cf2 0xf2c498842105be 0x24f4222846d012e))) (q (q (w 0xfb2070c6ff0476 0x17cc3b8817f107a 0xb5c03c87d506ca 0x97c03e80e102a6) (w 0x313c3b886b10dfe 0xbc04d87370476 0x3a402580b104be 0x35c3aa409b80b6)) (q (w 0x2c412f809b0ea2 0x26e02d80e90096 0x287c0ff80010b25 0x177419485610b42) (w 0x141c43b80250bbe 0x1c1c570845f029a 0x1c443858715022e 0x204a000c6ed0d4a)))) (q (q (q (w 0x158437882ad04ea 0x1f5430682d70af2 0x97c22f814d15e6 0x31c07a402587aa) (w 0x35e07f858d0163 0x35c01280b118ad 0x3fc017811f02d6 0x26c01581190002)) (q (w 0x9623880e900b6 0xca41e883d90461 0x2bbc3ea8085007e 0x1cb43cf82d70bb6) (w 0x1d343a887551566 0x412f80250d56 0x8ec04d802b0232 0x602d80e908e2))) (q (q (w 0x172c2fb81b31919 0x1c0c2388c470b46 0x1dfc0f187750e76 0x1c643ac80d50e32) (w 0xbc074805b0002 0xe4415f40018096 0x2b841364025820a 0x7fc082846a805f)) (q (w 0x16e1d080008097 0x199406981cb0565 0x63437f86f1002a 0x1bdc37a87030dda) (w 0x402d84e108e2 0x124279405b8476 0x1384030409b8002 0x54a02dc05b0136))))) (q (q (q (q (w 0x5dc190841f1762 0x1bd406986f105ce 0x209438186f708e2 0x200c00a86650aee) (w 0x8ec376818d0dfe 0x16e270800100b6 0x138402d80150b05 0x19141e08a78802b)) (q (w 0x1d404683991736 0x1240ed823b026a 0x1c0c0008015068a 0x41a2819880b7) (w 0x264c579408d802a 0x16c2b981530f62 0x63437f86f51006 0xd14046823b0dda))) (q (q (w 0xfc202dc001002a 0x16417d85c103f2 0x24c4ac84c50ac2 0x45c64687c70b96) (w 0xd1438a81c70e0e 0x7040a9870b07aa 0x8ec0008015011a 0x540e3808c8137)) (q (w 0x231c07d40b18002 0x26c0b880b10112 0x402481db011a 0x2a7a04dc0150476) (w 0x78c03b827504f6 0xcac1cd824a8163 0x107c18785d109b6 0x20cc412856f0c06)))) (q (q (q (w 0x2adc17d40d58abe 0x35440981f904ea 0x2c43b1875517c6 0x16417985c10296) (w 0x54c1a2809312b2 0x400a808d0382 0x26c12f805b0476 0x25640a5843a80b7)) (q (w 0x1c0c11d80b10126 0x400a83450efe 0x12a04dc719011a 0x17043df88330296) (w 0x256463e8059018a 0x78c04d81c70126 0x1ad43b5877f0eb2 0x110402d87030e32))) (q (q (w 0x2341a281c102a6 0x12e11d8001002a 0x16e37f82470de1 0x7ac00483f701ed) (w 0x1642e083450972 0x1240ed809312b2 0x41a2808d01fe 0x602580150476)) (q (w 0x561a2811d0b01 0x223c024c17d0291 0x13a025c0b3046a 0x45bf404f80c2) (w 0x236099813080c3 0x304407183a50715 0x15840734093881e 0x54c579860d0af2)))))) (q (q (q (q (q (w 0x2e94215845f088a 0x2dc437f86ed00c2 0x634000805303f2 0x24841be409b8476) (w 0x20940a98be901d6 0x4d441988450f62 0x1d42b785730aee 0x1bd437680cd055e)) (q (w 0x8ec0c6800116e2 0x4d2058c0330d0a 0x35603080c5812e 0xacc0a881e9089d) (w 0x89c2bc856100c6 0x1ac64687c70b96 0x3545f483a10de2 0x1a1404d84410162))) (q (q (w 0x2dc40fc8033031a 0x1a8c11d86f500a6 0x1bfc37680010dee 0x28c402d406b80c2) (w 0x20940a98be9131e 0x200c37d857701aa 0x1c0c0c680c10d0a 0x1bfc035823b0066)) (q (w 0x13c03086f50dda 0xa5c4b381ba809f 0x2fc06f8633136a 0x97c10480ad088a) (w 0x2fb45d184e3171a 0x8ec21580a116e2 0xcc030804f0002 0x8440a1862080b7)))) (q (q (q (w 0x31c5548991022a 0x24840de406b881e 0x226c412807517ae 0x174414b8577019a) (w 0x138c5d1806b0cee 0x54c02981f9009e 0x4050825f01aa 0x35406f823b00c2)) (q (w 0x2fb42718b8d015a 0x4019805b16e2 0x7643fd4001809e 0xcc279404f8326) (w 0x18600c80da80b7 0xcc00080190d05 0x36a030c00100c2 0x1e40a9406b8002))) (q (q (w 0xd8434a80ef00fa 0x1a2c34c868f03b6 0x1a7434186850cfe 0x16c03080010066) (w 0x2b60308acd0137 0x1a7422f807d1801 0x1a64030868b06c2 0x1a3c0ed81e30d2a)) (q (w 0x16c05680330d32 0xcc5c6405b8136 0x1ae035805b80b6 0x2e4204dc0611819) (w 0x54c5f282010446 0x16c21680030136 0x23cc32c409b80d6 0x1c5415085f3100a))))) (q (q (q (q (w 0x134c04d8bde815b 0x95410581d28137 0x16c0b0809503e6 0x6c2035c09b00d6) (w 0x95c48340b18002 0x1a9403e82f503be 0x1c6438880610e0e 0x1f604c8061022e)) (q (w 0xf3412b82470491 0xbd425d89070152 0x26c058807d0132 0x1f6030806b00b6) (w 0x12bc371885300f1 0x436986a10db2 0x1f40a9809b00c2 0x1c4405587188153))) (q (q (w 0x1bb43528707022e 0xd9400d40ab80c2 0x1ccc1ea845f0be6 0x6a05fc73b0492) (w 0x1bcc37d80c188be 0x17cc5e240c78e06 0x1ad206ac3d5165a 0x35403c801b08be)) (q (w 0xa3c0d3407986c2 0x15e4440856510e6 0x138c2e585c5048e 0x1e43ba84cf07aa) (w 0x2ac05f8361018e 0x184035809b012a 0x16c054807d02a6 0x2c404c813480f3)))) (q (q (q (w 0x1f603c809b00b6 0x28404cc3451459 0x436a809b00f2 0x9dc43640a180b6) (w 0x15e429985650296 0x172c22e8b8f0f7e 0x1bac646801b09aa 0x1b4c36c84af10a6)) (q (w 0x1e4030809b0002 0x1ac05081e300fa 0x2640308b668153 0x13fa04cc05b0136) (w 0x95c5e140ab868a 0x2ac5b880df048e 0x2a404c805b0136 0x1ac03c807d0142))) (q (q (w 0xa5413b816e8163 0x153c2b2808d043e 0x27c2e584330af2 0x1a041238c8d0036) (w 0x2641b080b10116 0x110402d80010152 0x78c03e815300f2 0x2aea03cc06b0142)) (q (w 0x18437f8579015a 0x9203ec0010dce 0x3441da8a0900ba 0x54c5f181130622) (w 0x16e42e5897302f2 0x16c3b8807d0b46 0x1b9c39b87630d62 0x1dfc030806b0002)))))))) (q (q (q (q (q (q (q (w 0x2ac373402580f2 0x26c0128ba30002 0x1e4373809500f2 0x2f24012c05b0002) (w 0x1ae0128bec80bb 0x25400080ab0db9 0x436e805d00d6 0x9602d809b004a)) (q (w 0xfcc05e81a5014d 0x4c26b825302c2 0x3fc0008335011e 0x129403680ba80b7) (w 0x42c622805b03c6 0x46434782a5113e 0x1a2c343867f004a 0x1a7434a845f00c2))) (q (q (w 0x1b40ed405b8066 0x16c0198b8d004a 0x17607f89d280b7 0x4012833500b6) (w 0x16c02e869880b7 0x401283350066 0x9615c887e8003 0x2b82019c2730001)) (q (w 0x2e7438389950006 0xc8438a87190e16 0x8dc244848b062a 0x16e000819f0756) (w 0x23243c981170429 0x52c00681d7088e 0x117c0ea8c5d084e 0x1c6438587110b12)))) (q (q (q (w 0x67c23885370e2a 0x16e02d80330002 0xe0a02ec16103d9 0xefc24f84c9098e) (w 0x15d43d8888116aa 0x1cb4642845f0ae6 0x1cdc39d86a70e5e 0xeac11b848b1636)) (q (w 0xb5c0b340618002 0x59a035c45f132a 0x1a64103806d839a 0x1b203cc0010dce) (w 0x1ac36e868f0a56 0x6fa035c001113e 0xc2fb874b0a5a 0x31741b081d70946))) (q (q (w 0x1ac375869d0eb2 0xc54190807900c2 0x227c11b848b0912 0x16c0cf83ab1342) (w 0x34c64240618002 0x1b633a825f00d7 0x1dd43ad87330ea2 0x227c03c80610dc6)) (q (w 0xeac24489a10642 0x402d819f08e2 0x67c190802880c3 0x81439540298002) (w 0x31f436c868b039a 0x54a014c0010052 0xb3c16b83cd0852 0x1e622f85d712c6))))) (q (q (q (q (w 0x1a6410381cd0e8d 0x1f600086e7006e 0x6c412f806b000d 0x2ff2035c00108e2) (w 0xc54035815307aa 0xd84245843503ce 0x6fa035c00100f2 0x52c0a982d70312)) (q (w 0x1a7405b81d50276 0x268403586eb0386 0x1ae000807d033e 0x1b8c3ba875b00d9) (w 0xa403e8bc900d6 0x14dc44f8589084e 0x16c0cf84711342 0x174019800100c2))) (q (q (w 0x2c00040298002 0x30444cb8a5c8017 0xa8c5ae81cf081e 0x202dc0010192) (w 0xa7c000405d841a 0x1ae0ce800080c3 0x2036c19f0001 0x32c00040798192)) (q (w 0x22e143800080fb 0x2046c28d0001 0xa8c00040958516 0x26e10780008133) (w 0x2033c0670001 0x2c14000409f87ba 0x29605280008143 0x2053cb250001)))) (q (q (q (w 0xcc3d940a99342 0x2b61a780008157 0xa72057c0af0001 0xcc1b140b18066) (w 0x2f608680008177 0x205fc2250001 0x22ec00040c7835e 0x32e4ea80008193)) (q (w 0x2069c89d0001 0x7400040d5846e 0x35e0e78000803b 0x206fc6170001) (w 0xcc19c40e185d2 0x39e23c800081c7 0x2074c1c30001 0x148400040eb92f6))) (q (q (w 0x3d6248800081df 0x207bc85d0001 0xcc0cb40fb845e 0x4365808000820b) (w 0x208ac2390001 0xdc000411d96ba 0x60958000806f 0x5d2010c0330041)) (q (w 0x56c0a440338066 0x3ae07580a50247 0x13d2095c029003d 0x20c46088b03073e) (w 0x1e404c80d7081e 0x11bc274820281af 0xa04475809c825f 0x4b416182e3001e)))))) (q (q (q (q (q (w 0x7840c08183059a 0x7ec0ab8831025e 0x39c02981490116 0x4ac014842b01ae) (w 0x22c2ab409d80ce 0x9bc2df412f8346 0x2d3409dc98f07aa 0x7840fd414386ca)) (q (w 0x4ec0a1869c829f 0xde45e4814f06ca 0x14c0a4808b15fe 0x4bc0a9806701ce) (w 0xa4215812b013a 0xf7c176846c80cf 0x15f42d3822c813b 0x4b40258bc9165a))) (q (q (w 0x2f41ab899d016e 0x48c45e8353014a 0x754002800d0012 0x10ac054809d01ce) (w 0x16033812b0052 0x4ac17a890903a9 0x278c084400980ce 0x10043ba82d712ee)) (q (w 0x167c2df82a702c6 0x148c1038c7d0b66 0x17c43f085270a52 0xb5c119400d810e) (w 0x1b64372885308be 0x54c37386eb0dc6 0x61c1ea81de8097 0x1a2c34a869d188a)))) (q (q (q (w 0x25aa04ec6990cfe 0xc54383811715c2 0xf5414889a7050a 0x21c05b80e9011a) (w 0x7e4025809d001a 0x232006c15300a6 0xa1424c8291016e 0x1d64385852b010e)) (q (w 0x7e400686dd0d1e 0xa4004815300a6 0x1600280670256 0x227c004c0d70151) (w 0x36014812b000a 0x34002805b113d 0x34054889e801b 0x26c0294005800a))) (q (q (w 0xa4002800d803e 0x1dd4163873a800b 0xc2c42983d50d3a 0xa44046402982a6) (w 0x22e045805280cf 0x2fa046c15d1919 0x7c03e80d509de 0xc0a04ec0050756)) (q (w 0x524186856703c2 0x29400881b700ba 0x2c21580f901fa 0x176002809d00fa) (w 0x1f408685671659 0x48403a80dc813b 0xde42b380f702e2 0x2c086815315fe))))) (q (q (q (q (w 0x17402581f900fa 0x1f4005809d00a6 0x4e2005c005021a 0x1d543cf81250be6) (w 0x1c2c295872d05ae 0x2c36e87510eb2 0x14086815300ba 0x2e002807d1316)) (q (w 0x12025c0e306cd 0x1b9a002c00b01c2 0xbc38c400b8456 0x1760638052805f) (w 0x1b41a581990009 0x6641c48afe813b 0x14036809d0742 0xaba02ec0eb00ba))) (q (q (w 0x22c02e409d93e2 0x16002824d00da 0x112456681410e75 0x14b42b286870002) (w 0x54c01485b90af2 0x214c1e286d88003 0xc0a980010dc6 0x120c1fd832106f2)) (q (w 0xeac27784f11792 0x1404c889f0522 0x81c04e81668003 0x1a643738c4f0e2a) (w 0xa4404c889f0002 0x84c04a4001800a 0x12000c01f0002 0x10463e4029959a)))) (q (q (q (w 0x31f4509872c80bb 0x6a42a180aa80db 0x12cc3c988c28117 0x53440180770ade) (w 0x6ac2a18104812b 0x7f412c823e814b 0x24e04c80928157 0x1cca040c08102e5)) (q (w 0x1a5400280410766 0x54c0368706817b 0x7c00180410766 0x252036c005029a) (w 0x54c5b68687030e 0x1b434c80030766 0x1b600f80bd000a 0x7c02083b30845))) (q (q (w 0x1b420a806d000a 0xecc451406d800a 0x1b600f806d000a 0x18407980fb113d) (w 0x603680ff0002 0x2d140a982cf03e1 0x2dc19080031192 0x2ac040832e80c3)) (q (w 0x1a9c2b281e300c6 0x26145668b790e5e 0x156c2a5856f0082 0x17c429385290a46) (w 0x18405b800502a6 0x1592000c0030002 0x78c031886d0116 0x1fec3ff84a280c3))))))) (q (q (q (q (q (q (w 0x120c0c783570916 0x18e1908a991492 0x21b403080a50c01 0x17b4046406d83c6) (w 0x15343df85a1104a 0x9643478c4500da 0x54c5b6809504b6 0x18c3458003007e)) (q (w 0x534343869903c6 0x433f86910d2a 0x623883ab000a 0x54c36e81550dd5) (w 0x1400080031146 0x4cc09886a48003 0x6000801e807f 0x20943478c45131d))) (q (q (w 0x61c34e88030aee 0x1a64001868d0d0e 0x400f86c7000a 0x1b608b898e80c7) (w 0x21c13083d50e59 0xc15981530ae6 0x2b34211873b18fa 0x18e00280630082)) (q (w 0x18c00086c7003d 0x206451800480c7 0x400f86c700c6 0xf6c13188a88003) (w 0x1040024063824e 0x9a440d864a8117 0x2a2046c70704ae 0x20c49f405b80b6)))) (q (q (q (w 0xb041278325047a 0x263c202840306d2 0x200a041c3d501a2 0x20c2e58579011a) (w 0x1a9c383873b0076 0x1c002808b0e5e 0x59c002844900b6 0x1e00289850002)) (q (w 0x91c12b881b07dd 0x1a2c347869d07aa 0xc34686870d32 0x1e0028001000e) (w 0x1c24041c3d50445 0x1c5438387190e16 0x95c056408d8e22 0x9241ea808f1302))) (q (q (w 0x1ccc396873b0e56 0xeac06f80050116 0xa64157408d811a 0x2344c2409584ca) (w 0xc0038001000a 0x1a34041869c811b 0x1a2c00386950006 0x234347808d0d32)) (q (w 0x2ecc3b14007803e 0x1a041c433086a 0x24a000c0010032 0xac07f889f00f2) (w 0xb8444340018002 0x1b643d881b8800f 0x91c2b785730e76 0x78c34081711666))))) (q (q (q (q (w 0x263c0a387c68033 0x2240a98b2d02e2 0x1c6407e8075012e 0x23638586d5022e) (w 0x6604685670031 0x17cc03a868104c1 0x15cc01c862f01fa 0x1d6429586dd1006)) (q (w 0xc0a980190e5a 0xe000808d000a 0x9200cc6bf0001 0x10142018b33012a) (w 0x1964168807105e2 0x1dfc3588763036a 0x2f8c02d8679002e 0x1d54103801902a6))) (q (q (w 0x23400280030e6e 0xecc00f40038002 0xe000807d0006 0x1f400186c30001) (w 0x34c00040038002 0x91a000c00301fe 0x8745e48249028a 0xa940b880050382)) (q (w 0x2612001c001006e 0x8740c58249048e 0x1cea00bc2a502e2 0x2114301804109ba) (w 0x46c22e82cf0772 0x37c0a4815f0a66 0x5c1a281db015e 0xc0a9857d165a)))) (q (q (q (w 0xe0b88001000a 0x5e000834508f5 0x6610e825701e9 0x7e3478289048d) (w 0x14000801d0082 0x9402083ee804b 0x2614000801d000a 0x400282a50032)) (q (w 0xba001c003002e 0x5e32387110146 0x1cdc00cc4310fbd 0x22c32586d900f6) (w 0xa41528003000a 0x1400f8036804b 0x97434582a50002 0x9431e80290d06))) (q (q (w 0xbe00c8698803f 0x18f4341801f0afa 0xc1528029004a 0xe001800d000a) (w 0x68c1b781f9078d 0xa4c10e401f80fa 0xf8c0158707006e 0x5c4323870b0e32)) (q (w 0x442012c6d50002 0x1b201cc0ff12ca 0xe438c870b0186 0x31b40b88719002e) (w 0xc000802502a6 0xa00bc6d5000a 0x5e00b802581c2 0x702036c11f03ed)))))) (q (q (q (q (q (w 0x104c37540718002 0xe5417e87a305b2 0x91c1df89e70f42 0x1efc0f18b9f06c2) (w 0x20942ba88810ade 0x1492046c8030aee 0x2acc3a887590f3e 0x24e00080050dba)) (q (w 0x1c4049808d0491 0xac401857308e2 0x5c0028001006e 0x136407b409582e2) (w 0x1dfa04bc001068a 0x1b9c32c81130096 0x62c0008249011a 0x25c0c5806d000a))) (q (q (w 0x11c400b8003000a 0x12e04a815302e2 0x162c4fb83150195 0xcc41ca82fd0596) (w 0x266c64689e70802 0x78c1d883611362 0x15dc412856f10ca 0x200c2ba88810106)) (q (w 0x4fc00c406d8056 0x432786dd0107 0x1b62046c0050056 0x234036864b0106) (w 0x1400b80030882 0xdc01581710096 0x53403640838002 0x24c12480db003e)))) (q (q (q (w 0x15cc41980830856 0xac01b88030ade 0x1400b80030002 0x6200fc1710096) (w 0x193c36e806d80fe 0x192c03686d88107 0x19e2036c083048e 0x1dfc3b1805b00ca)) (q (w 0x1b9c3aa8659036a 0x54c01c8b2d00da 0x140258171003e 0x312001c0170006) (w 0x9400140178002 0x17a00fc8bf0007 0x1b5438583d700d2 0x15f40a986870c8e))) (q (q (w 0x40018347003a 0xde420087e4804b 0x211441283b70836 0x12e0a9856f0aee) (w 0x200c34c803d0efd 0x15f40a9818b0096 0x140128171165a 0x1b1c0008347003a)) (q (w 0x165200fc01f0006 0x1c543888719029a 0x298a012c6470daa 0xedc1c9805706b2) (w 0x2f6c3ed86950caa 0x9041218b87029a 0x1ec428b803f0016 0x148c3df8833108a))))) (q (q (q (q (w 0x78c401856f0ae6 0x54c0b880250afa 0x1a1c06c870a8017 0x20943fe841e807f) (w 0xfc401808d0aee 0xf341758005006e 0xd1c00e817107d6 0xfe00f80010006)) (q (w 0x117c1f1860d09b9 0x1c4438c807b0066 0x1a1c32386d50e16 0xd1c00e8171000a) (w 0x902025c0010006 0xbd44198afd00ea 0x14c2b781f90362 0x5c4002804b1006))) (q (q (w 0x40018347003a 0xdc01f842b07be 0x304201fc001003e 0x2b0c333837900f2) (w 0x1c2c38c80e300ca 0x1a1c38686470daa 0x7d2025c347003a 0x15bc1a984011006)) (q (w 0x157c41983fb104a 0x4dc12082ef016e 0x401381f90712 0x8a43754027800a) (w 0x1b7c32186e70dba 0x18f202bc001000a 0x11a4170402f805e 0xbbc22881ad06a6)))) (q (q (q (w 0x15c0178027804e 0x15f40a98b2d0096 0xfc0b8801f000a 0x40018347003a) (w 0xe4c1138950803f 0x18c0ec81dd1586 0x20ec04e83db01c6 0x1d8c358877f189e)) (q (w 0x2c34c86e70cb2 0x1400f8171004a 0xd1c00e803f02a6 0x2e15280010006) (w 0x199a00fc0030592 0x54c63680650012 0x36c363870b003e 0xc1a3801d0016))) (q (q (w 0x1c64323870d0002 0x19e406b80a08013 0x1d8c06680650522 0x1fc00c877f0eaa) (w 0x2400b8153000a 0x2c06d81710d8e 0x40018347003a 0x1f44608100802f)) (q (w 0x197432c88030ae6 0x36c0b88005002e 0x2c0008347003a 0xeca004c0090006) (w 0x5e005800300fa 0x157c5968a290315 0x1d400882410192 0x54c02981f901ee))))))))) (q (q (q (q (q (q (w 0x5c40058005021a 0xc1a3801d0012 0x2c06d80170002 0x40018347003a) (w 0x2aca001c00b0072 0x284a004cb87007a 0x2614002400b820e 0x5e000846c8023)) (q (w 0xa40f1805d0015 0x2e0a980050892 0x152c2b7825900c1 0x2dc2948523107e) (w 0x1c643b586b50efe 0x1401e83b300be 0x2ea00cc08708e2 0x20fc41a82270076))) (q (q (w 0x1d543cf809d00ee 0x64385852b0eb2 0x400280870012 0x2602004c8bf02a6) (w 0x1a5434c869d07aa 0x6634381870d1e 0x4b200ec0210be1 0x6141ba80b3008e)) (q (w 0x57c29985c10a12 0x2bc018814909b2 0x5407680df12b2 0xc000834500e2) (w 0x102c2d8401f80b6 0x417a8017019e 0x2c00840178006 0x5c0a988a30032)))) (q (q (q (w 0x302005c005003e 0x1b9c371885306ae 0xd4436a86dd0dd6 0x54c36380190012) (w 0x140058321117e 0x25e413581488013 0xc00080ef01ea 0x142c00e40098012)) (q (w 0x142a4854d0ab6 0x2b32005c0870002 0x212a008c0050d8e 0xc54607811715c2) (w 0x29c08e83b306f2 0xf540158079081e 0x227c0b681190e16 0x2d2008c0110012))) (q (q (w 0x40018533009a 0x37c0578b8502be 0x42c07f8345002a 0x560008009113e) (w 0x2c84252832d06d9 0xb542ae83d11102 0x176c12188af07fe 0x540168ab30f3e)) (q (w 0x43c12f81e30e9a 0x42c02280870022 0x1bc0b68119066a 0x10a008c0050012) (w 0xb5c2a787fb0046 0x22bc3ea860d010a 0xf540a6845f15e6 0x1a3c34a818703c6))))) (q (q (q (q (w 0x4433f868703b6 0x4002816d00de 0x46419a810b008a 0x23c00140118012) (w 0x9440d08048802b 0x4540358015013e 0x4400180010136 0xe32004c009113e)) (q (w 0x96424788250a0a 0x237c303857704b6 0x4d2008c0870562 0x5600180010122) (w 0x163c2df82db0fb1 0xbcc2008325061e 0x304419383fb0cce 0x5e05b83d50d4a))) (q (q (w 0x1704228815f000d 0x20c400b82cd0712 0x1c1c17782c5016e 0x54c04383d50082) (w 0x42208053002a 0x1e3858719000a 0x7e40f1805d1269 0x1cda00bc08700a6)) (q (w 0x5e00280170116 0x14a41e9888118c5 0x19f42f885a70022 0x102416680a7016e) (w 0xd5c1b88373070e 0xd444388bd0c72 0xbbc3b586b503c6 0x96c12c825f040e)))) (q (q (q (w 0x21c00b8027115a 0x4220801502a6 0x4602981f9000a 0x14ac0f182e51269) (w 0x14c0fc80110eaa 0x240038001000a 0xe5c5fc8442800f 0x221c1d183570af6)) (q (w 0x22042b289370522 0xa6c2e585c50af2 0x6c40a988a30dce 0x1b5400286eb0002) (w 0x24d2003c0070dba 0x40c383401183c6 0x417a80030116 0x31f45bc8076802b))) (q (q (w 0x7e401b80050116 0x10ac00081a3002a 0xbd408180070012 0x17c200ac0030002) (w 0x92c160850b064a 0xe4416a832b0abe 0xee4187898f048a 0x16e42e581f91586)) (q (w 0xf540a6803300a6 0x1c3438587190e22 0x21c00080050d4a 0x2c405c8194802f) (w 0x13c43685f10aca 0x20cc005850b0ade 0x91412d82590abe 0x1dec3bf8b8700ee)))))) (q (q (q (q (w 0x143b587750d6a 0x2e02981f9010e 0x209456181651385 0x157c05b81e30b6e) (w 0xf544d787e1126a 0x21c002800b04be 0x1d52005c05303f2 0x14ac02981f900ee)) (q (w 0x54c00b800b1566 0x1c0048005002a 0x159200ac0810017 0x5e00282f100ce) (w 0x5c05b806901e1 0x15409483ac802f 0x24340bd813d00a2 0xc009800502d2))) (q (q (w 0x295405480728033 0xc000838707d2 0x1641cb8308803b 0xb8c00e831d0636) (w 0x6400b8075001e 0xd5c311801304ce 0x260400d81e504ae 0x10ac001800508be)) (q (w 0x54c37186eb0dba 0x407381b110a6 0x1b5400480070dce 0x42003c0150016) (w 0x1409a869900ea 0x1a62000c6830002 0xf54002868b048e 0x1ec42cc84588017)))) (q (q (w 0x200c03b85730296 0x54c00582ef0d32 0x7e434180050002 0x53403b86988003) (w 0x14c0fc80010d2a 0x1a1c0048683000a 0x1c347869d030e 0x2a2000c009001a)) (q (w 0x1e420780e50432 0x2444f80050132 0x3da000c0010216 0x80030112) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h7 h59 h61 h67 h73 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have good : Claims4 f s2563882 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1248,Z2329,Z3854⟩,⟨Z524,Z1478,Z2745,Z3963⟩,⟨Z778,(R u98 Z1826 98),Z3325,Z4062⟩,⟨(R u82 Z1007 82),(R Z2089 u45 45),Z3635,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1302 18),Z2488,Z3900⟩,⟨Z571,(R u126 Z1535 126),(R (R Z2881 u55 55) u64 64),Z3983⟩,⟨Z797,(R u109 Z1892 109),Z3452,Z4091⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2148 98),Z3686,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1364 u31 31) u59 59),Z2594,Z3922⟩,⟨Z632,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3506,Z4117⟩,⟨(R u82 Z1114 82),Z2211,Z3759,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1403,Z2654,Z3943⟩,⟨Z705,Z1778,(R u63 (R u61 Z3137 61) 63),Z4043⟩,⟨(R u67 Z960 67),Z2019,Z3579,Z4144⟩,⟨Z1190,Z2240,Z3794,Z1190⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1262,(R u126 (R u109 Z2361 109) 126),Z3862⟩,⟨(R u67 Z543 67),(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨Z784,(R u98 Z1836 98),Z3335,(R Z4068 u96 96)⟩,⟨(R u82 Z1011 82),(R u109 Z2102 109),Z3642,(R u82 Z1011 82)⟩⟩,⟨⟨Z256,(R u18 Z1308 18),Z2525,Z3904⟩,⟨Z610,(R Z1547 u96 96),(R u61 Z2917 61),Z3995⟩,⟨Z814,(R u34 Z1911 34),Z3464,(R Z4099 u124 124)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3697,(R u18 Z1081 18)⟩⟩,⟨⟨Z395,Z1370,(R (R Z2619 u55 55) u59 59),Z3926⟩,⟨(R u109 Z654 109),(R u98 Z1740 98),Z2969,Z4028⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1979 u47 47) u55 55),Z3539,Z4121⟩,⟨(R u7 Z1135 7),(R (R Z2221 u111 111) u123 123),Z3763,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z483 u2 2),Z1413,Z2683,Z3947⟩,⟨Z723,(R u67 Z1782 67),(R u128 (R u126 Z3215 126) 128),Z4047⟩,⟨(R Z965 u81 81),Z2028,Z3596,Z4148⟩,⟨Z1197,(R (R Z2270 u112 112) u124 124),Z3817,Z1197⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z1282 u73 73) u81 81),(R u126 Z2374 126),Z3866⟩,⟨(R u67 Z547 67),Z1500,(R Z2778 u62 62),Z3973⟩,⟨Z789,(R u98 Z1841 98),Z3384,(R Z4073 u96 96)⟩,⟨Z1025,(R u34 Z2122 34),Z3661,Z1025⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z615,(R (R Z1630 u31 31) u64 64),Z2922,(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3489,Z4107⟩,⟨(R u18 Z1089 18),Z2170,Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3932⟩,⟨Z677,Z1751,(R u126 Z3010 126),(R Z4032 u124 124)⟩,⟨(R Z940 u3 3),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3553,(R Z4135 u112 112)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2226,Z3771,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z504,(R (R Z1446 u96 96) u124 124),Z2700,Z3953⟩,⟨(R (R Z747 u31 31) u47 47),(R u67 Z1792 67),(R u128 (R u126 Z3219 126) 128),Z4053⟩,⟨(R u18 Z981 18),Z2041,Z3615,(R Z4154 u120 120)⟩,⟨Z1211,(R u109 Z2307 109),Z3829,Z1211⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u18 Z1290 18),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z557,Z1512,(R Z2802 u120 120),(R Z3977 u120 120)⟩,⟨Z793,(R Z1877 u45 45),Z3437,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1051,(R u34 Z2132 34),Z3672,Z1051⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1334 82),(R u98 (R u82 Z2577 82) 98),(R Z3916 u124 124)⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),Z2948,Z4018⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),Z3496,Z4111⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3724,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1395,(R (R Z2645 u119 119) u123 123),(R Z3936 u120 120)⟩,⟨Z694,(R Z1768 u3 3),(R (R Z3093 u59 59) u64 64),Z4038⟩,⟨Z950,Z2013,Z3572,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1184,Z2231,Z3787,Z1184⟩⟩,⟨⟨Z516,(R u61 Z1457 61),(R u61 Z2717 61),(R Z3957 u120 120)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1810 34),Z3318,Z4058⟩,⟨(R u18 Z986 18),Z2064,Z3619,Z4159⟩,⟨Z1235,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3842,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1251,Z2342,Z3858⟩,⟨Z525,Z1479,(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨Z780,(R u98 Z1827 98),Z3327,(R Z4063 u124 124)⟩,⟨(R u82 Z1008 82),(R u109 Z2091 109),Z3637,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1303 18),Z2499,Z3901⟩,⟨Z588,(R u126 Z1536 126),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨Z804,(R (R Z1901 u69 69) u97 97),Z3460,Z4093⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2151 98),Z3688,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u7 (R Z322 u3 3) 7),(R (R Z1366 u31 31) u59 59),Z2604,Z3923⟩,⟨(R Z643 u45 45),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3517,Z4118⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3760,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1404,Z2664,Z3944⟩,⟨Z720,(R u67 Z1779 67),(R u63 (R u61 Z3139 61) 63),Z4044⟩,⟨Z961,Z2020,Z3589,(R Z4145 u120 120)⟩,⟨Z1191,Z2242,Z3800,Z1191⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1265,(R u126 (R u109 Z2363 109) 126),Z3863⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),Z2753,Z3969⟩,⟨Z785,(R u98 Z1837 98),Z3337,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1012 82),(R (R Z2114 u73 73) u97 97),Z3644,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R (R Z2537 u81 81) u97 97),Z3906⟩,⟨Z612,Z1617,(R u61 Z2918 61),(R Z3999 u112 112)⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1916 34),Z3465,Z4103⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),Z3703,(R u18 Z1083 18)⟩⟩,⟨⟨Z399,Z1375,(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨(R u109 Z660 109),(R u98 Z1742 98),(R Z2990 u62 62),Z4029⟩,⟨Z917,Z1985,Z3540,(R Z4122 u124 124)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3764,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z484 u2 2),Z1423,(R (R Z2694 u120 120) u124 124),Z3949⟩,⟨Z724,Z1789,(R u128 (R u126 Z3216 126) 128),(R Z4048 u124 124)⟩,⟨Z970,Z2031,Z3602,(R Z4149 u124 124)⟩,⟨Z1199,(R (R Z2272 u112 112) u124 124),Z3823,Z1199⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1285 u73 73) u81 81),(R u126 Z2375 126),Z3868⟩,⟨Z548,Z1501,(R u126 Z2787 126),Z3974⟩,⟨Z790,Z1850,Z3417,(R Z4074 u96 96)⟩,⟨Z1027,(R u34 Z2125 34),Z3665,Z1027⟩⟩,⟨⟨(R u7 Z302 7),(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨Z616,(R (R Z1631 u31 31) u64 64),(R u61 Z2930 61),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),Z1929,Z3491,Z4108⟩,⟨(R u18 Z1094 18),Z2179,Z3719,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨Z681,Z1752,(R Z3015 u124 124),Z4034⟩,⟨(R Z941 u3 3),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3559,(R Z4136 u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2228,Z3773,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1447,(R u61 Z2705 61),Z3954⟩,⟨Z751,Z1799,(R u126 Z3222 126),Z4054⟩,⟨(R u18 Z982 18),Z2044,Z3616,Z4155⟩,⟨Z1214,(R u109 Z2309 109),Z3830,Z1214⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u18 Z1293 18),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨(R u67 Z558 67),Z1514,Z2872,Z3978⟩,⟨Z794,(R u109 Z1880 109),Z3439,Z4079⟩,⟨Z1053,(R u34 Z2134 34),Z3680,Z1053⟩⟩,⟨⟨(R u7 Z314 7),Z1341,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),Z2958,(R Z4019 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z3498,(R Z4112 u124 124)⟩,⟨(R u82 Z1108 82),(R (R Z2196 u47 47) u59 59),Z3745,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1399,(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨Z695,(R Z1769 u3 3),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R u67 Z951 67),Z2014,Z3575,Z4141⟩,⟨Z1186,Z2233,Z3789,Z1186⟩⟩,⟨⟨Z518,(R u61 Z1465 61),(R u61 Z2718 61),Z3958⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1811 34),Z3319,Z4059⟩,⟨(R u82 Z997 82),Z2067,Z3620,(R Z4160 u124 124)⟩,⟨Z1236,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3847,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1259,Z2344,Z3860⟩,⟨Z528,Z1481,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨Z781,(R u98 Z1828 98),Z3328,(R Z4065 u96 96)⟩,⟨(R u82 Z1009 82),Z2093,Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1305 18),Z2511,Z3902⟩,⟨Z590,(R u126 Z1545 126),(R (R Z2884 u55 55) u64 64),(R Z3987 u96 96)⟩,⟨Z805,Z1905,Z3462,(R Z4095 u120 120)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2152 98),Z3690,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨Z647,(R u98 Z1737 98),Z2965,Z4026⟩,⟨(R u82 Z912 82),Z1955,Z3525,Z4119⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3761,(R u82 Z1120 82)⟩⟩,⟨⟨Z471,Z1407,Z2665,Z3945⟩,⟨Z721,Z1780,(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4045⟩,⟨(R u67 Z962 67),Z2021,Z3593,(R Z4146 u120 120)⟩,⟨Z1192,Z2253,Z3813,Z1192⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1268,(R u109 Z2364 109),Z3864⟩,⟨Z545,(R (R Z1497 u95 95) u125 125),Z2756,Z3970⟩,⟨Z786,(R u98 Z1839 98),Z3339,(R Z4071 u96 96)⟩,⟨Z1021,Z2117,Z3649,Z1021⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R (R Z2538 u81 81) u97 97),Z3907⟩,⟨Z613,(R (R Z1628 u31 31) u64 64),(R u61 Z2919 61),Z4005⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1917 34),Z3467,(R Z4105 u112 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3704,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z400 u71 71),Z1381,Z2623,Z3929⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2997 126),(R Z4030 u120 120)⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z3542,(R Z4133 u112 112)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2223,Z3765,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z497,Z1428,(R (R Z2695 u120 120) u124 124),Z3950⟩,⟨(R u7 Z729 7),(R u67 Z1790 67),(R u128 (R u126 Z3217 126) 128),(R Z4050 u96 96)⟩,⟨(R u18 Z971 18),Z2033,Z3613,(R Z4150 u124 124)⟩,⟨Z1200,(R (R Z2274 u112 112) u124 124),Z3826,Z1200⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z1286 u73 73) u81 81),Z2446,Z3869⟩,⟨(R u67 Z555 67),Z1502,(R u126 Z2788 126),Z3975⟩,⟨Z791,Z1852,Z3420,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1039,(R u34 Z2128 34),Z3668,Z1039⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z3914 u120 120)⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),(R u61 Z2931 61),(R Z4013 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3493,Z4109⟩,⟨(R u18 Z1095 18),(R (R Z2191 u47 47) u59 59),Z3721,(R u18 Z1095 18)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1393 u95 95) u123 123),(R Z2643 u119 119),Z3934⟩,⟨Z690,Z1754,Z3091,(R Z4035 u96 96)⟩,⟨Z948,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3560,(R (R Z4137 u112 112) u120 120)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2229,Z3774,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z512,(R u61 Z1454 61),(R u61 Z2708 61),Z3955⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1800 34),(R u126 (R Z3228 u125 125) 126),(R Z4056 u112 112)⟩,⟨(R u18 Z983 18),(R (R Z2058 u112 112) u120 120),Z3617,(R Z4156 u124 124)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u109 Z2311 109),Z3831,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),(R u18 Z1297 18),(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨(R Z561 u73 73),(R Z1525 u62 62),Z2878,(R Z3979 u124 124)⟩,⟨Z795,Z1881,Z3445,Z4081⟩,⟨Z1058,(R u34 Z2137 34),Z3683,Z1058⟩⟩,⟨⟨(R u7 Z315 7),Z1349,(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨Z621,(R u34 Z1723 34),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3500,(R Z4115 u112 112)⟩,⟨(R u82 Z1109 82),Z2198,Z3756,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1400,Z2647,(R Z3938 u124 124)⟩,⟨Z700,(R Z1770 u3 3),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z952,Z2016,Z3577,Z4142⟩,⟨Z1187,Z2235,Z3791,Z1187⟩⟩,⟨⟨Z519,(R u61 Z1466 61),Z2732,(R Z3959 u124 124)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1813 34),Z3321,Z4060⟩,⟨(R u82 Z998 82),Z2068,Z3632,(R Z4162 u120 120)⟩,⟨Z1239,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3848,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1260,(R (R Z2354 u45 45) u62 62),Z3861⟩,⟨Z531,Z1490,(R (R Z2750 u119 119) u125 125),(R Z3966 u96 96)⟩,⟨Z783,(R u98 Z1829 98),Z3333,(R Z4067 u96 96)⟩,⟨(R u82 Z1010 82),(R u109 Z2096 109),Z3641,(R u82 Z1010 82)⟩⟩,⟨⟨Z255,(R u18 Z1306 18),Z2513,(R Z3903 u96 96)⟩,⟨Z607,(R u126 Z1546 126),Z2912,Z3993⟩,⟨Z808,(R u34 Z1910 34),Z3463,Z4097⟩,⟨Z1076,(R u98 Z2154 98),Z3691,Z1076⟩⟩,⟨⟨Z393,Z1369,(R (R Z2616 u55 55) u59 59),(R Z3925 u96 96)⟩,⟨(R u109 Z648 109),(R u98 Z1739 98),Z2968,Z4027⟩,⟨(R u82 Z914 82),Z1958,Z3536,(R Z4120 u120 120)⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3762,Z1129⟩⟩,⟨⟨Z472,Z1412,Z2671,(R Z3946 u96 96)⟩,⟨Z722,(R u67 Z1781 67),(R u128 (R u126 Z3214 126) 128),(R Z4046 u120 120)⟩,⟨(R u67 Z963 67),Z2025,Z3594,Z4147⟩,⟨Z1196,Z2258,Z3816,Z1196⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),Z1274,(R u126 (R u109 Z2365 109) 126),Z3865⟩,⟨(R u67 Z546 67),(R (R Z1499 u95 95) u125 125),Z2757,(R Z3972 u112 112)⟩,⟨Z787,(R u98 Z1840 98),Z3352,(R Z4072 u96 96)⟩,⟨Z1023,(R u34 Z2119 34),Z3651,Z1023⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1322 82),(R (R Z2539 u81 81) u97 97),(R Z3909 u112 112)⟩,⟨Z614,(R (R Z1629 u31 31) u64 64),Z2920,Z4007⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1918 34),Z3488,Z4106⟩,⟨(R u18 Z1088 18),Z2166,Z3706,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1389 u95 95) u123 123),Z2636,(R Z3931 u112 112)⟩,⟨Z671,Z1746,(R u126 Z2998 126),Z4031⟩,⟨(R Z938 u3 3),(R (R Z2006 u71 71) u111 111),Z3543,(R Z4134 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2224,Z3769,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z498,(R (R Z1442 u96 96) u124 124),(R (R Z2699 u120 120) u124 124),(R Z3952 u112 112)⟩,⟨(R u7 Z735 7),(R u67 Z1791 67),(R u128 (R u126 Z3218 126) 128),Z4051⟩,⟨(R u18 Z972 18),Z2034,Z3614,Z4153⟩,⟨Z1202,(R (R Z2275 u112 112) u124 124),Z3828,Z1202⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1288,Z2453,Z3872⟩,⟨(R u67 Z556 67),Z1503,Z2789,Z3976⟩,⟨Z792,Z1856,Z3434,(R Z4076 u96 96)⟩,⟨Z1048,(R u34 Z2131 34),Z3670,Z1048⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2946,Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3495,(R Z4110 u120 120)⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3722,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1394,(R Z2644 u123 123),Z3935⟩,⟨Z692,Z1763,(R (R Z3092 u59 59) u64 64),Z4036⟩,⟨(R u67 Z949 67),Z2011,Z3561,(R Z4138 u112 112)⟩,⟨Z1182,Z2230,Z3784,Z1182⟩⟩,⟨⟨Z513,(R u61 Z1456 61),(R u61 Z2709 61),Z3956⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1802 34),Z3317,Z4057⟩,⟨(R u18 Z985 18),(R (R Z2063 u112 112) u120 120),Z3618,(R Z4158 u120 120)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u109 Z2320 109),Z3832,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1299 18),(R (R Z2460 u47 47) u64 64),Z3897⟩,⟨Z565,(R u126 Z1533 126),(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨Z796,(R u109 Z1886 109),Z3449,(R Z4085 u112 112)⟩,⟨Z1064,(R u98 Z2145 98),Z3684,Z1064⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3920⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3505,Z4116⟩,⟨(R u82 Z1113 82),Z2200,Z3758,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1401,Z2652,Z3940⟩,⟨Z703,Z1777,(R u63 (R u61 Z3135 61) 63),Z4042⟩,⟨(R u67 Z953 67),Z2017,Z3578,Z4143⟩,⟨Z1189,Z2239,Z3792,Z1189⟩⟩,⟨⟨Z522,(R Z1468 u31 31),Z2736,Z3961⟩,⟨Z777,(R u34 Z1815 34),Z3324,(R Z4061 u120 120)⟩,⟨(R u82 Z1000 82),Z2080,Z3633,(R (R Z4163 u120 120) u124 124)⟩,⟨Z1247,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3849,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
