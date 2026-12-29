import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128654538260526) (lf 548871) (lf 548871)) (lf 3288702989) (lf 132505178579089) (lf 1711436585663037532)) (node (node (lf 792721505079361672) (lf 119861129461846) (lf 792721505079361672) (lf 792721505079361672)) (lf 3825655847) (lf 50033349713947) (lf 3309875)) (node (lf 828746454143238280) (lf 1441187618913452064) (lf 12986944727638820388896) (lf 3178857)) (node (lf 53330676293661) (lf 99740291179273090748661770) (lf 138554573168874) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 133605092925651) (lf 3227907)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 53332555817045) (lf 3440961)) (node (lf 85232590957988797898440714) (lf 1663171) (lf 893029) (lf 3506545)) (node (lf 1008894837687255184) (lf 7315497035) (lf 1657386792527921200) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 117660629778496) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 7852466261) (lf 3424537)) (node (lf 30238650343447) (lf 103916399583387) (lf 123709890977949) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1908841) (lf 3473789)) (node (lf 100617059360903) (lf 5436465227) (lf 134706483716307) (lf 13825064990))) (node (node (node (lf 5301985297) (lf 15704342595) (lf 5301985297) (lf 5301985297)) (lf 133603213631667) (lf 122609976631447) (lf 3260709)) (node (lf 819738705199775878) (lf 12953559227) (lf 9298167940976811278492) (lf 3359067)) (node (lf 1318945) (lf 5973352521) (lf 1071986469458690218) (lf 119856431841296)) (node (lf 58827831894059) (lf 53331750395921) (lf 16980549845) (lf 14630469667)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651596) (lf 8855446076609906966728) (lf 139104664527069)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 11437233557518980268054) (lf 1558295504352788506) (lf 3211577)) (node (lf 17044376608787) (lf 106115557171361) (lf 123709890896033) (lf 3359083)) (node (lf 53330676293649) (lf 113813212455051) (lf 1974511) (lf 128653061865496))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 120410953375891) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526455) (lf 68725718605909) (lf 3547567)) (node (lf 120407060603019) (lf 630851) (lf 15638225063) (lf 3342709)) (node (lf 319523) (lf 6241755149) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 14832804051) (lf 3391773)) (node (lf 30238650327059) (lf 103366643761306) (lf 121510733389981) (lf 3408207)) (node (lf 121506572230797) (lf 12027664485213765386246) (lf 1908937) (lf 83572547584016)) (node (lf 100067236438150) (lf 1071971074416656582) (lf 134156727894226) (lf 827422))) (node (node (node (lf 5301854215) (lf 16241279043) (lf 5301854215) (lf 5301854215)) (lf 1548467) (lf 122060220809366) (lf 3309863)) (node (lf 963870385950048390) (lf 16980091067) (lf 15101321423) (lf 3539291)) (node (lf 53328528793629) (lf 15638012103) (lf 1941613) (lf 131951059927056)) (node (lf 102816082649227) (lf 101553901283135817486237712) (lf 942167) (lf 16241279011)))) (node (node (node (node (lf 106662426919046) (lf 113261912113206) (lf 106662426919046) (lf 106662426919046)) (lf 1360113478899417126) (lf 50033618231379) (lf 139104597278908)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 121510733439131) (lf 3506491)) (node (lf 50029725442067) (lf 106115489988768) (lf 123709957996704) (lf 3539307)) (node (lf 106113677893777) (lf 129206509461643) (lf 16040943823) (lf 10469228572))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 117108257235091) (lf 133057014022256) (lf 117108257235091) (lf 117108257235091)) (lf 1515673) (lf 53332555767837) (lf 3293509)) (node (lf 837755303000948874) (lf 827477) (lf 16040878279) (lf 3309943)) (node (lf 368675) (lf 15906480331) (lf 1085498367650955440) (lf 138548935098396))) (node (node (node (lf 86321394720907) (lf 13826023502) (lf 86321394720907) (lf 86321394720907)) (lf 11289920813158002606098) (lf 14832803989) (lf 3408159)) (node (lf 84023517546404981246148614) (lf 35738222026781) (lf 139103322218701) (lf 3211601)) (node (lf 8117288054694580748428) (lf 14430101703) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 3825606697) (lf 1712209) (lf 2007157) (lf 16912449566))) (node (node (node (lf 3288473613) (lf 117661569302606) (lf 3288473613) (lf 3288473613)) (lf 1515669) (lf 53332287348821) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 139101174472861) (lf 1008928926708973774) (lf 3473761)) (node (lf 35736342749201) (lf 1044949476249747592) (lf 68726792478765) (lf 10200793112)) (node (lf 102266259726474) (lf 123709085573321) (lf 16443580601) (lf 105564793733166)))) (node (node (node (node (lf 581639) (lf 12214640694) (lf 581639) (lf 581639)) (lf 130853696299178) (lf 50033618214931) (lf 1949918)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 35737953558569) (lf 999920078253867162) (lf 3326269)) (node (lf 50029859659795) (lf 614467) (lf 16309379299) (lf 3375473)) (node (lf 123705863905425) (lf 8634058123378647646346) (lf 16040714415) (lf 102265050841116))) (node (node (node (lf 352267) (lf 138550948364346) (lf 352267) (lf 352267)) (lf 62126769446929) (lf 5973385299) (lf 3244303)) (node (lf 1237015) (lf 1414163272303001642) (lf 68725718556701) (lf 3293511)) (node (lf 981886983751221386) (lf 1679561) (lf 130857454813350) (lf 3219847)) (node (lf 1315106069726691362) (lf 15906611405) (lf 7852679219) (lf 12482723870))) (node (node (node (lf 2080514059) (lf 14631329882) (lf 2080514059) (lf 2080514059)) (lf 12550824083) (lf 5973401623) (lf 3522847)) (node (lf 118207768879239) (lf 35738221912093) (lf 139103053652125) (lf 3424599)) (node (lf 8117414157133615890572) (lf 7896134315035445444742) (lf 130307900334283) (lf 9664225296)) (node (lf 7046766601) (lf 62128917192783) (lf 2007283) (lf 12885426211))) (node (node (node (lf 114910844559501) (lf 128656685744206) (lf 114910844559501) (lf 114910844559501)) (lf 2007189) (lf 53332287234073) (lf 3408175)) (node (lf 101715631349911) (lf 35738222010417) (lf 1585320401323098192) (lf 3162467)) (node (lf 35736342732825) (lf 58829979639883) (lf 110016824868412175078228012) (lf 102264782405656)) (node (lf 3288703019) (lf 123709085573265) (lf 16376463544) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 132506252353737) (lf 1711436585663037500)) (node (node (lf 936836693155217544) (lf 123159664394326) (lf 936836693155217544) (lf 936836693155217544)) (lf 3825655831) (lf 1558296054712647754) (lf 3359031)) (node (lf 828750302635278472) (lf 1441187618913386528) (lf 123710025212113) (lf 3211625)) (node (lf 35736342700049) (lf 99740291233316286277107722) (lf 131957302051020) (lf 117657945423896))) (node (node (node (lf 891803995751907463) (lf 105565599039546) (lf 891803995751907463) (lf 891803995751907463)) (lf 62125695688749) (lf 118211795902611) (lf 3260675)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 12416639129) (lf 53332555817037) (lf 3473729)) (node (lf 102814874558611) (lf 1728707) (lf 958565) (lf 3539313)) (node (lf 1008911880453062808) (lf 7315529805) (lf 1657386792527724592) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 119859653066816) (lf 11476770955) (lf 11476770955)) (lf 131954281685166) (lf 5973385237) (lf 3522841)) (node (lf 47830836387863) (lf 846779546229620890) (lf 139103053766869) (lf 3293515)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 1621353596925313064) (lf 3506557)) (node (lf 12282355879) (lf 1504246261309063238) (lf 134706483716275) (lf 14362001438))) (node (node (node (lf 3154370571) (lf 15705071722) (lf 3154370571) (lf 3154370571)) (lf 133602945163411) (lf 118211661586583) (lf 3309861)) (node (lf 963853893275631750) (lf 106115557187741) (lf 9298154428528259072156) (lf 3391835)) (node (lf 18144022470681) (lf 7047094345) (lf 1071986469458493610) (lf 123154966773776)) (node (lf 58827831861259) (lf 62128917192777) (lf 2072821) (lf 15033172003)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 8855378520966094717072) (lf 139104664527037)) (node (node (lf 1543675923) (lf 133055269191766) (lf 1543675923) (lf 1543675923)) (lf 101717107957927) (lf 122610379350227) (lf 3359035)) (node (lf 17044376608779) (lf 869298094524989600) (lf 123709958095056) (lf 3391851)) (node (lf 88521223381137) (lf 120410282221707) (lf 16175194319) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 133605092909203) (lf 3449251)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (lf 12416639129) (lf 68725718605901) (lf 3178821)) (node (lf 120409073885339) (lf 696387) (lf 16040927431) (lf 3162487)) (node (lf 352291) (lf 7315496973) (lf 1085498367919587536) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 16443416787) (lf 3490077)) (node (lf 47830836371475) (lf 102816283967642) (lf 139103053766813) (lf 3457359)) (node (lf 121506572181645) (lf 118211393167559) (lf 16175145161) (lf 85771570872336)) (node (lf 3288670247) (lf 1071978771065200842) (lf 134156727894194) (lf 15704342558))) (node (node (node (lf 5301985311) (lf 16241942642) (lf 5301985311) (lf 5301985311)) (lf 1466517) (lf 118211594469526) (lf 3326247)) (node (lf 1253401) (lf 139100906021021) (lf 14967070935) (lf 3318163)) (node (lf 18144022437905) (lf 13490512009) (lf 68727060930667) (lf 133050571571216)) (node (lf 129205167055019) (lf 123709085573325) (lf 942135) (lf 16912449571)))) (node (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 97318524510375) (lf 47834460741651) (lf 139104060407996)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 122610245066907) (lf 3522875)) (node (lf 50029725442059) (lf 106115221553312) (lf 123709823778976) (lf 3244397)) (node (lf 123705863938193) (lf 129207314768011) (lf 16040943791) (lf 10469269532))) (node (node (node (lf 106507) (lf 128655343566906) (lf 106507) (lf 106507)) (lf 62125695672337) (lf 8929188018558074372242) (lf 3383707)) (node (node (lf 10537312403) (lf 138554572243056) (lf 10537312403) (lf 10537312403)) (lf 12953526425) (lf 68725987057741) (lf 3342661)) (node (lf 981870491076804746) (lf 11953940565911115726914) (lf 16040878247) (lf 3342711)) (node (lf 368681) (lf 14832771277) (lf 1990771) (lf 286750))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 12550856883) (lf 1098999269653364884) (lf 3440927)) (node (lf 100615582834835) (lf 68723839311931) (lf 123709890863261) (lf 3162451)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 3288670217) (lf 53331750412365) (lf 1675403390463279188) (lf 11677319203))) (node (node (node (lf 44533509398541) (lf 119860592590926) (lf 44533509398541) (lf 44533509398541)) (lf 2007225) (lf 53332287348809) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 16980091037) (lf 1843297) (lf 3490145)) (node (lf 53328528793617) (lf 1663051) (lf 68727060930637) (lf 10200834072)) (node (lf 128654538793098) (lf 132505178595529) (lf 1999080) (lf 11677491246)))) (node (node (node (node (lf 10134560903) (lf 128655075131446) (lf 10134560903) (lf 10134560903)) (lf 130853696299174) (lf 63228026183699) (lf 3162371)) (node (node (lf 82814444134824463330082835) (lf 15033213024) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737953558553) (lf 999920078253801626) (lf 3350935)) (node (lf 32437673615371) (lf 680003) (lf 133056612294850) (lf 3408241)) (node (lf 123708011454617) (lf 1679437) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 614411) (lf 12885450816) (lf 614411) (lf 614411)) (lf 106114751783057) (lf 6241820755) (lf 3424531)) (node (lf 17044108140563) (lf 1414163272303001626) (lf 123709890978005) (lf 3342663)) (node (lf 1286173) (lf 1745097) (lf 127558517047462) (lf 3375485)) (node (lf 1368103) (lf 15906480269) (lf 64329148424243) (lf 12885426206))) (node (node (node (lf 2080514055) (lf 15033172035) (lf 2080514055) (lf 2080514055)) (lf 16308986035) (lf 5839151175) (lf 3178789)) (node (lf 118209782161559) (lf 68723839311917) (lf 9298167940976811344076) (lf 3473751)) (node (lf 2214846491) (lf 1646665) (lf 131407411962027) (lf 13087408144)) (node (lf 1400875) (lf 53331750412305) (lf 139104664576213) (lf 548899))) (node (node (node (lf 97317584773257) (lf 131955220676686) (lf 97317584773257) (lf 97317584773257)) (lf 1098981675520901268) (lf 12691760790363645214744) (lf 3457327)) (node (lf 6789122479188201341064) (lf 35738221944865) (lf 1585320401323098144) (lf 3195235)) (node (lf 53328528777241) (lf 50033081278475) (lf 139104396091627) (lf 105563317338136)) (node (lf 4094009387) (lf 132505178595473) (lf 1900728) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 123709085524113) (lf 1711436585662906428)) (node (node (lf 936845490254913676) (lf 14362124374) (lf 936845490254913676) (lf 936845490254913676)) (lf 3691405351) (lf 1558296054712647706) (lf 3408183)) (node (lf 828750302635262088) (lf 1441187618644951072) (lf 123710025212065) (lf 3309929)) (node (lf 53328528744465) (lf 120410416455883) (lf 138554371817676) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 12482797626) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 133605361361107) (lf 3293443)) (node (node (lf 14161240211) (lf 16107044965) (lf 14161240211) (lf 14161240211)) (lf 1515703) (lf 68725987057755) (lf 3506497)) (node (lf 120407060603027) (lf 1859779) (lf 16040927459) (lf 3277173)) (node (lf 1008911880453062800) (lf 5436448781) (lf 1657386792259289136) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 123158187999296) (lf 13624254603) (lf 13624254603)) (lf 131953275027600) (lf 6241820693) (lf 3244315)) (node (lf 47830433718279) (lf 103366643826858) (lf 121510733455517) (lf 3342667)) (node (lf 121506840682651) (lf 47834057990151) (lf 1974505) (lf 3539325)) (node (lf 11745419399) (lf 8781650092566125297862) (lf 134706483585203) (lf 14630469662))) (node (node (node (lf 5301854219) (lf 16107044931) (lf 5301854219) (lf 5301854219)) (lf 133603213598867) (lf 122609976533143) (lf 3326245)) (node (lf 963870386017198226) (lf 139101174472891) (lf 15101321435) (lf 3473755)) (node (lf 18144022470673) (lf 7047159881) (lf 1062978719843958954) (lf 9664503824)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 2007253) (lf 15704342563)))) (node (node (node (node (lf 1597579) (lf 12214362166) (lf 1597579) (lf 1597579)) (lf 3288719403) (lf 8855446076609772716176) (lf 139104597410012)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 101717107859607) (lf 122610379350171) (lf 3391803)) (node (lf 32437673631771) (lf 106115490054320) (lf 123709958095008) (lf 3457387)) (node (lf 106113677893785) (lf 129207314800843) (lf 16175194287) (lf 133051108442136))) (node (node (node (lf 109960827576454) (lf 119859250413626) (lf 109960827576454) (lf 109960827576454)) (lf 62125695688721) (lf 133605361344659) (lf 3482023)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 12953526425) (lf 68725718605853) (lf 3195205)) (node (lf 120409073868947) (lf 827465) (lf 16040927399) (lf 3211639)) (node (lf 417827) (lf 14027432139) (lf 1085498367919587504) (lf 131951865233436))) (node (node (node (lf 42333143965709) (lf 138551351017536) (lf 42333143965709) (lf 42333143965709)) (lf 63225878470707) (lf 14295916693) (lf 3522845)) (node (lf 30238650327047) (lf 1548349) (lf 139103322218709) (lf 3490127)) (node (lf 121508719730829) (lf 13893181639) (lf 1925227) (lf 9663922192)) (node (lf 3825541159) (lf 1071978771065200838) (lf 134156727763122) (lf 16107044894))) (node (node (node (lf 9961593105863934033926) (lf 16912449603) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 2007219) (lf 122060220711062) (lf 3162411)) (node (lf 48932092846103) (lf 12953559197) (lf 14967070927) (lf 3375457)) (node (lf 35736342749209) (lf 15638077641) (lf 62129722712141) (lf 138548129792016)) (node (lf 129204361715851) (lf 132505178595533) (lf 712759) (lf 100067235512366)))) (node (node (node (node (lf 188423) (lf 119858981978166) (lf 188423) (lf 188423)) (lf 96768768688294) (lf 63228026200147) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 100617260679318) (lf 999920078253867210) (lf 3277117)) (node (lf 50031738724379) (lf 1597507) (lf 1859683) (lf 3309933)) (node (lf 123708011454621) (lf 8043708269824413548682) (lf 1958095) (lf 95667980976156))) (node (node (node (lf 2885787659) (lf 131953878499386) (lf 2885787659) (lf 2885787659)) (lf 35737416572945) (lf 8929206032956583854226) (lf 3178765)) (node (node (lf 10537345173) (lf 138554706460786) (lf 10537345173) (lf 10537345173)) (lf 1531963) (lf 53332555702301) (lf 3162439)) (node (lf 981886983818403986) (lf 1646787) (lf 15235342503) (lf 3449251)) (node (lf 827433) (lf 15906513101) (lf 7852679267) (lf 11677319198))) (node (node (node (lf 112159850864778) (lf 14362894422) (lf 112159850864778) (lf 112159850864778)) (lf 12282388627) (lf 1761367) (lf 3473695)) (node (lf 118207768879251) (lf 68723570860077) (lf 139103322218653) (lf 3277139)) (node (lf 8117414157133615939724) (lf 13893165191) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 7046832169) (lf 62127843434573) (lf 16980549875) (lf 12214255651))) (node (node (node (lf 114908697043081) (lf 123159127523406) (lf 114908697043081) (lf 114908697043081)) (lf 1548437) (lf 53332287348761) (lf 3375405)) (node (lf 84628054252200188107194376) (lf 1135012671898730652) (lf 53332555800657) (lf 3514795)) (node (lf 53330676293663) (lf 50033081294923) (lf 68727060930605) (lf 95667712540696)) (node (lf 128655344099466) (lf 114912858284177) (lf 16376463544) (lf 13087653934)))) (node (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 130853629149350) (lf 102158438002440724053245970) (lf 3187075)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 35737953443865) (lf 999919527894007962) (lf 3375425)) (node (lf 50029859659787) (lf 811075) (lf 827491) (lf 3457393)) (node (lf 123708011454609) (lf 5436448843) (lf 62129722499121) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 13087801408) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 7852433491) (lf 3211543)) (node (lf 47830433718291) (lf 1414163272302936090) (lf 123709890977997) (lf 3162443)) (node (lf 51131384569883) (lf 1745101) (lf 130857454583974) (lf 3391869)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 7718330451) (lf 548894))) (node (node (node (lf 3154370577) (lf 15033983072) (lf 3154370577) (lf 3154370577)) (lf 16308920467) (lf 5839151127) (lf 3195173)) (node (lf 118209782145171) (lf 68723839311901) (lf 8265136760400524181660) (lf 3539287)) (node (lf 2080595991) (lf 5973286983) (lf 129207851638955) (lf 113259361976336)) (node (lf 32438747504683) (lf 62127843434513) (lf 16980549875) (lf 13825064995))) (node (node (node (lf 114910844559497) (lf 133054732320846) (lf 114910844559497) (lf 114910844559497)) (lf 1499191) (lf 1794139) (lf 3522863)) (node (lf 720660063086346376) (lf 11806208974138999439392) (lf 1585320401323032608) (lf 3309923)) (node (lf 35736342732817) (lf 58829174300683) (lf 132507057873101) (lf 10201096216)) (node (lf 3020251149) (lf 132506252353741) (lf 2072701) (lf 123156980039726))))) (node (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 936845490254913672) (lf 128657222615126) (lf 936845490254913672) (lf 936845490254913672)) (lf 3691405335) (lf 1558296054712582170) (lf 3424567)) (node (lf 1269787) (lf 106115557171377) (lf 123710025113761) (lf 3342697)) (node (lf 53330676293657) (lf 129206509478091) (lf 138554573168844) (lf 123155503644696))) (node (node (node (lf 110510650499207) (lf 13087752250) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 133605361377491) (lf 3326211)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 106115288719513) (lf 53332555816989) (lf 3522881)) (node (lf 102814874558603) (lf 598083) (lf 15638225095) (lf 3309941)) (node (lf 1008911880453030032) (lf 7315628109) (lf 132507057856721) (lf 123155772080156))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 131954281685136) (lf 7852433429) (lf 3375389)) (node (lf 47832447000599) (lf 103366643826842) (lf 139103053766861) (lf 3359055)) (node (lf 86322065875085) (lf 12027628456416746422278) (lf 16175145161) (lf 3383707)) (node (lf 12282290311) (lf 999913480378728646) (lf 133605898215603) (lf 15033171998))) (node (node (node (lf 3154370567) (lf 16107724912) (lf 3154370567) (lf 3154370567)) (lf 1515699) (lf 122060220809414) (lf 3162407)) (node (lf 963870386017198214) (lf 12685107357) (lf 15101321431) (lf 3490139)) (node (lf 35736342749213) (lf 14027399367) (lf 1071985919098699946) (lf 128652524994576)) (node (lf 90068884478223274941366282) (lf 62128917192721) (lf 16980549845) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1728595) (lf 139104597409980)) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 101167352135846) (lf 121510733439179) (lf 3473723)) (node (lf 50029859676187) (lf 106115490054304) (lf 1013431976714698912) (lf 3506539)) (node (lf 123705863938201) (lf 120410416439435) (lf 1958123) (lf 138548666662936))) (node (node (node (lf 109961364447366) (lf 123157785346106) (lf 109961364447366) (lf 109961364447366)) (lf 35737416605713) (lf 8929206034056162730178) (lf 3514795)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 1581241) (lf 68725987057749) (lf 3227973)) (node (lf 120409073868939) (lf 827469) (lf 15637995687) (lf 3252619)) (node (lf 811043) (lf 14832738507) (lf 1085498367919390896) (lf 133051376877596))) (node (node (node (lf 9887797121270329483274) (lf 13825065027) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878437907) (lf 16443482325) (lf 3359007)) (node (lf 47832447049751) (lf 35738222026797) (lf 123709890928797) (lf 3539279)) (node (lf 6936696433977169445004) (lf 14430052551) (lf 59930564976683) (lf 9663963152)) (node (lf 7046766631) (lf 1071978770998051014) (lf 133605831098546) (lf 16241279006))) (node (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 1548473) (lf 999917328870719638) (lf 3244331)) (node (lf 48932092846101) (lf 16980123837) (lf 14967038159) (lf 3408225)) (node (lf 53328528793625) (lf 14027399305) (lf 68726792478797) (lf 85772107743256)) (node (lf 129205167022219) (lf 114912858316945) (lf 205616325509174) (lf 102266258800686)))) (node (node (node (node (lf 319495) (lf 123157516910646) (lf 319495) (lf 319495)) (lf 1071953480082866342) (lf 63228026216531) (lf 1958111)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 8191345281055680184474) (lf 3309885)) (node (lf 32437673615379) (lf 581699) (lf 13060808269526108487714) (lf 3285391)) (node (lf 106113677861009) (lf 8634004080183119200394) (lf 1958063) (lf 100066027552796))) (node (node (node (lf 221195) (lf 133053390143546) (lf 221195) (lf 221195)) (lf 62126769446953) (lf 8929206034056095482002) (lf 3244301)) (node (lf 117108525703317) (lf 33539064422427) (lf 68725987057693) (lf 3211591)) (node (lf 981886983818403978) (lf 1679555) (lf 130857454813382) (lf 3187075)) (node (lf 827437) (lf 14027432077) (lf 7852679251) (lf 12214255646))) (node (node (node (lf 112160656171146) (lf 14630469699) (lf 112160656171146) (lf 112160656171146)) (lf 16308953267) (lf 5973401683) (lf 3490079)) (node (lf 100615582834823) (lf 68723570860061) (lf 139103053717661) (lf 3359063)) (node (lf 8117414155484147122316) (lf 14430036103) (lf 1630361895557480490) (lf 105562780467216)) (node (lf 7046897705) (lf 53331750412361) (lf 16443662549) (lf 12482723875))) (node (node (node (lf 97317584773261) (lf 13825253454) (lf 97317584773261) (lf 97317584773261)) (lf 2007229) (lf 53332287332377) (lf 3359023)) (node (lf 84122774184073) (lf 1581121) (lf 53332555735073) (lf 3539297)) (node (lf 18143888220177) (lf 58829979623499) (lf 110016382146554406048989228) (lf 100065759117336)) (node (lf 1053944579064422538) (lf 132506252353743) (lf 1999032) (lf 113261375242286)))) (node (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 120410953392339) (lf 3195139)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 1405154423445192728) (lf 1810525) (lf 3408193)) (node (lf 50031738740763) (lf 1630403) (lf 860261) (lf 3482023)) (node (lf 864779649611399312) (lf 6241755211) (lf 1657386792527921232) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 113262583201856) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 5704933397) (lf 3277079)) (node (lf 17044108140551) (lf 1414162721943142426) (lf 139103322218715) (lf 3195211)) (node (lf 85835946946058649289785356) (lf 116561924391106) (lf 130857051930790) (lf 3416479)) (node (lf 10846928731713944436742) (lf 1695823) (lf 7718330419) (lf 1597470))) (node (node (node (lf 5301854225) (lf 1597541) (lf 5301854225) (lf 5301854225)) (lf 102816619585683) (lf 12617969311018801217558) (lf 3227941)) (node (lf 118209782145159) (lf 11658900734477227884572) (lf 9298167940976811344028) (lf 3293529)) (node (lf 1288047087694594070) (lf 7047028807) (lf 1071986469458690250) (lf 117657408552976)) (node (lf 58827831877675) (lf 62128917192781) (lf 16443662549) (lf 14362001443))) (node (node (node (lf 114910844690577) (lf 138552290541646) (lf 114910844690577) (lf 114910844690577)) (lf 3825655859) (lf 51133398278171) (lf 3162419)) (node (lf 828750302635278484) (lf 1441187618913452080) (lf 1585320401054597152) (lf 3342691)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 139104127639757) (lf 13087473688)) (node (lf 4094042157) (lf 123709085556881) (lf 68726792364093) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e245bc42708cd 0x8e43f848b98a42 0x8ac3ab48bb845a 0xf0a45dc8bb0ea2) (w 0xd9c1e548bd87b2 0x1d1c32748bf879e 0x57c461c69d1183 0x231e3a3869c918b)) (q (w 0x1a9a464c11f02bd 0x232e18286a78c62 0x195c182862f0d49 0x233e08f882e919b) (w 0x13fa468c7470ced 0x230437648d382ea 0x1a2e3a3868a91ab 0x235e3e683e70e99))) (q (q (w 0x6e435886eb0cc5 0x231c33b48d98666 0x15762ae83ce8cef 0xf3246dc2970521) (w 0x1d1c38c48dd875a 0xfbc1fa833e91bf 0x238e1c4833e91c3 0x1c4a32cc6310cb1)) (q (w 0xccc2bc86af0e5e 0x1abe0f5821c8af3 0x239606b81c10525 0x1eb2473c22b0609) (w 0x34c14848e985a2 0x23b605c829091d7 0x23be0ba81710ec5 0x19fa478c2650021)))) (q (q (q (w 0x6e4128865b0e6e 0x23ce16982fe8cff 0xae447ac68b0d39 0x23de0ba82d30602) (w 0x14e247cc4e50a19 0x17542e648fb8386 0x2134171883891fb 0xbc4175882291ff)) (q (w 0x1cfc37748ff91fe 0x215400849018e7a 0x241637a86f29207 0x242627e89078d4a) (w 0x1c7c365490b8606 0x1b3637a86cc8d97 0x13f2315c62b0d0d 0x1cfc34f468791aa))) (q (q (w 0x4a4008490d8e7a 0x1d1c370490f824a 0x1a42489c6ed1223 0x1cfc34649158c5e) (w 0x1b9a48cc651122f 0x243c4164915922a 0x2164008490f904e 0x4ac09181271237)) (q (w 0x244439d490f921e 0x247e4378010923b 0x42490c83d0021 0x209c008492390ba) (w 0x13341f8833e924b 0x249e286851109a2 0x249a494c3510789 0x133419f492789d2))))) (q (q (q (q (w 0x241c181492b89a2 0x19ee316867a925b 0x4d2497c2970201 0xcfa09ac1370016) (w 0x3c098413787d6 0xc8c24a4931801a 0x1d1c34149338642 0x24d612482ba8d07)) (q (w 0x1b5a36cc7350db1 0x237c32746d78e8e 0x24de2f6880a8c9f 0x17b43e149399082) (w 0x203c008493b8f6e 0x19f6318867c927b 0xa5249fc5ed1041 0x131c19f49418386))) (q (q (w 0x250e36b86ec898f 0x195a39ec73f0e79 0x1ce432e462f8c5e 0xcca32bc1b90d12) (w 0x18a4332465d8d56 0x17542fb46298372 0x1a262ec85f68ccb 0x251616380470589)) (q (w 0x11ba4a3c1eb042d 0x212a237c31f0646 0x18624a4c8410bd2 0x245c342494b8b32) (w 0x25362ea85ca8d0b 0x18624a7c5190ac1 0x70c10d495189d2 0x25563a386c692a7)))) (q (q (q (w 0x22ca4abc73f0dc5 0xd441e649598a8a 0x25762ea85f292b7 0x17da4afc5451111) (w 0x258e187896184ee 0x12524b2c2a70336 0x70c10e4967871e 0x16641e5804b12d3)) (q (w 0xb4c16887b092d7 0x1ebc168883692db 0x1e5416e880692df 0xc7c192853e92e3) (w 0xa7e32b829e92e7 0x4232bc7f50021 0x43c447497590a2 0x108c23449778f4e))) (q (q (w 0xb8412982c492f3 0x34c12f829092f7 0x25fe316871c92fb 0x1e9c45184ad111d) (w 0xcec19e840c9303 0x1d1e3a387089307 0x261616b81e10579 0x1c224c3c21f0435)) (q (w 0x26262a985a111be 0xc02384c8c70e11 0x1d1c39d498b921a 0x99c13782c6931b) (w 0x264647a82ba931f 0x1cdc30d49938602 0x6e4001865b132b 0x187430d8002932f)))))) (q (q (q (q (q (w 0x187639e871a8c37 0x180a4ccc01f0799 0x1cfc33c499b8ba2 0x23d415e468d8d1a) (w 0xfce1f9833e933b 0x1cea318c6310d25 0xe441e746938d16 0x11c0248566933f)) (q (w 0x268e1c683ce9343 0x1a8a363c8df0d8d 0x76c10e462d8c5a 0x26960f5821891bf) (w 0x1832316c62d0e39 0x130c263471d8af6 0x1d8a263c4950987 0x1c324d3c7c700ba))) (q (q (w 0x26ae34789a98e3e 0x26b630982770c19 0xaf24d7c1e10aa9 0x1c2a4d5c5551356) (w 0xc8c24e470b8e7e 0x1cdc36949b18642 0x1cdc35e46d38d56 0x1af6199837f0d56)) (q (w 0x18424d9c3f70a15 0x178430849b585ca 0x200c1148768936f 0x26ee105822b1373) (w 0x181a4dcc8bb1371 0x15042f949bd8ad6 0x27061a683cc937f 0x12724e1c34b08d9)))) (q (q (q (w 0x15ac2d149c5884e 0x16541a883ce938f 0x24a62ca89289393 0x1e6a4e5c4bd067d) (w 0x11c10c49cd85ae 0x27460f08822939f 0x17ea4e9c449067d 0x272a4eac5f304e6)) (q (w 0x1241e549cb8976 0x27662e885f293af 0x15042fd49db8a82 0x7b410e49dd852e) (w 0x4de1f8813693bf 0x424f0c599079d 0x9bc18849e38efe 0x1cec30349e58626))) (q (q (w 0x265435546338c66 0xc3a4cac3330006 0x265a4f3c26704d2 0x112428649e98496) (w 0x100c19f49eb88d2 0x27be130829493db 0x27c628883b30a19 0xb2a4f9c5410be9)) (q (w 0x163c44349f584c2 0x220408a87a293ef 0x24b649684fa93f3 0x137e26f833d09c1) (w 0xf3a270c3e709fd 0x1bd439049fb8092 0xb1c13782908e43 0x109c23449fd84c2))))) (q (q (q (q (w 0x280622785c893ff 0x1842501c47509f5 0x1743a94a05897e 0x163c4a74a078fda) (w 0x282646a84fa929f 0xebc24c4a0b82be 0x30c0af4a0d893a 0x284613085ce941f)) (q (w 0x194212ac2550521 0xffc2874a138e7e 0xdec4ca4a15833a 0xd9c29e437586ea) (w 0x246415e437b86da 0x28660868a0f142f 0x126424a8049072d 0x287613785f69437))) (q (q (w 0x102a50fc2dd0601 0xcec285850d0326 0xee42c24a21867a 0x18ce31986e09447) (w 0x118c2294a258906 0x28a62b58550944f 0x185c515c5450b61 0x28be22c84fa945b)) (q (w 0x1b8a518c18d061d 0x121c46486e39426 0x10444ca4a13823e 0xff44f644198832) (w 0xde4087848693db 0x288e51185aa9467 0x1c36386871f0dc9 0x1c7e1bc85570906)))) (q (q (q (w 0x28d613682770589 0x57a51bc8d509fd 0x5943b74a39821a 0x12942434a3b8e92) (w 0x28fe1b983ca947b 0x2906242891309f5 0xe04313869b0d89 0x1c8437943818006)) (q (w 0x1c8613085ca8de7 0x290e2e4826d0b9d 0x1d42522c2570b95 0x28dc0af4a4780be) (w 0x29261ec859e946f 0x1e52525c16f0ee9 0x1acc1994a4d85d6 0x293e2c886188d67))) (q (q (w 0x17ca528c90d0c0d 0x66428845a78b4e 0x1d4402f87b494a7 0x235646a815e94ab) (w 0x295e37b86a7143d 0x11a252cc3f70799 0x17da52dc467003e 0x99c2fb4a5d8556)) (q (w 0x298616b82ba94bf 0x298e2cf86f309f1 0xb3416b82c50fdd 0x299e363859e94cb) (w 0x143a534c3d9117a 0xf642d14a6b82c2 0x29be28c8a4294db 0x57a538c91309f9))))))) (q (q (q (q (q (q (w 0xed42854a73819e 0x1aaa53bc3b914eb 0x1aae19986f90e6e 0x186253cc0a10521) (w 0x7c42b34a7b8b1e 0x29162ec8a4494fb 0x172a53fca1d0c21 0x1a242ec8a8184ce)) (q (w 0x1802542c5191507 0x14fa543c59f0c3a 0x15142f94a8986aa 0x2a362ea860c9517) (w 0x1ed2547c6ed09f9 0x4406a8a4b9496 0xdcc2b14a918fea 0x47c15f4a9383b6))) (q (q (w 0x2a5e2e88604952b 0x295254cc1930ea1 0x47c2434a9b87fe 0xf7454c8512953b) (w 0x1ac41994a9987a2 0x2a7e28a85c88d63 0x1fba550ca5f0b99 0x293608f810f149a)) (q (w 0x1b9a369c6d30665 0x4bc24e46e78dea 0xc0446386e09547 0x114e05b84528dc3) (w 0xe52463ca5709f5 0x295e2b0855f0096 0x157a552c4cd0c19 0x13a44d94aa786e6)))) (q (q (q (w 0x2aa61a884669367 0x1d42555c5450b55 0xc12556c7f1033a 0x741474aaf8536) (w 0xaa42fb4ab18522 0x10c619184309567 0x10d21acc31f06b1 0xc841ca44358646)) (q (w 0x10be191842e872b 0x10da219c3230865 0xc841cc44378646 0xe5e19083968733) (w 0x24a24e2c4eb1389 0xbdc4dc492989de 0x2ad6273850a9373 0xd220f3c1ab03cd))) (q (q (w 0xc641c14349862e 0xdfe18c837e8707 0x174a2a1c51f0a85 0x6b412845d38a46) (w 0x15de290857684a3 0x79220ec31b0839 0x6a40df41e58356 0xd1e18b8346837f)) (q (w 0x25e20d7c1af0a2d 0x13b44b3451781aa 0x270e27389c292cf 0x288233fc1ad0cfd) (w 0xc641c04a21899e 0xdd618c83748703 0xa20cc31b0831 0x189c00146258c4a))))) (q (q (q (q (w 0x187e30f80028c4f 0xa310c6210005 0x18ec04d40038c46 0x188e32d81b88137) (w 0x6e231dc65f0371 0x198c0dc465b8cc2 0x82633a82088373 0x17ba199c6ad0665)) (q (w 0x1cc42f7465f8e5a 0x198e39985ee8cc3 0x19222f7c72b0bdd 0x1cd432046498e7e) (w 0x26e39a809a8c83 0x190a325c6f50c95 0x1aa432646438d52 0x19d639b86f88c9b))) (q (q (w 0x199a354c7370d69 0x1cdc33646678e6e 0x17be39b85ee8cdb 0x1afa356c7390df5) (w 0x1ce430f46b58e72 0xcce39c83328c3f 0x18ea310c72f0c41 0x1c5c001463b8e5e)) (q (w 0x196e38b865a8007 0x1b0a35cc6eb0d71 0x1bac36f46bf8dd6 0x189637586248d87) (w 0x19aa358c6eb0d61 0x1a6c339466b8d36 0x1a6634d86988ce7 0x6ba313c69b0c4d)))) (q (q (q (w 0x420d7c51d063a 0xc54008451d864a 0x1b7e42f80108d37 0x42375c59313bd) (w 0x21ac00846f58f7e 0x1bee43380108df3 0x4238bc79f0021 0x1d6c008472b90c6)) (q (w 0x1cbe0b18a188e5b 0x1b22398c3af0a15 0x245c15d473392ae 0x1cde08a8a608e6b) (w 0xc02287c49f0a1d 0x1a7c181473985a2 0x217e02f87f68e7f 0xb2a4efc04703e5))) (q (q (w 0x2c0528a1983e6 0x2ade15b855494c3 0x2ae6181862d0b45 0x43c51986e3141d) (w 0x67452a4abb8eea 0x944312868094ab 0x1a060dd829284a3 0x194255ec3850795)) (q (w 0x112450047358e6a 0x172c22585ce9403 0x134c5198794957f 0x1ed427487f7093e) (w 0x1862560c4e50ff6 0x1862561c5f30a4a 0x2b1e3fb8ac58b2a 0x200c564c5890c31)))))) (q (q (q (q (q (w 0xcfc2eb8ac29597 0x16142d54ac38fea 0x2b3e2eb85c8959b 0x2b463fa833f1586) (w 0x2892552c5831549 0x1fc44b6856b095a 0xaa43f78795100e 0x9844018a21154a)) (q (w 0x17b43f68a8b0bee 0x1fe440087f706f2 0x1fec5618abf158a 0x103c21284210896) (w 0x2a143fa833f15a2 0x26364c68a289587 0x121a568c9710605 0x12b408a8607123a))) (q (q (w 0x175c5454ad385ae 0xd141a1899495ab 0xb4c31683028687 0x28cc3868a28868b) (w 0x133c50087950a2a 0x14fa56bc379093e 0x14543f68abf0516 0xf0c51485ed0682)) (q (w 0x167c38c89550e8e 0x175c2fb85f30a82 0x2004401856b0ff2 0x6642568aba95b3) (w 0x144c3a8879502c2 0x2b641e883dd1532 0x1fd419f880315ae 0x1ed427387f90c2e)))) (q (q (q (w 0x1fec27487f706f2 0x2a144008ac309ca 0x2aee2568a329533 0x1fd419f8ad51531) (w 0x15442078a9e9533 0x2b545524a9f8912 0xcfc54c88070bb6 0x168a54cca850fea)) (q (w 0xebc1e54ac392fe 0x17c16e8aac95af 0x28cc488873b0c0e 0x127c4f8856b0f6a) (w 0x2b2c556c4d30f2a 0x2b2c54d850a9597 0x1d1c28a85509597 0x12b43198a3295b3))) (q (q (w 0x18ce2fe879512e2 0x2a144008acb1531 0x165456b850a92e3 0x29441814acb87d6) (w 0x25c456587f694a3 0x98453249719532 0x17b430381db0fda 0x26a439d87ef0aaa)) (q (w 0x2996372891115a6 0x127c2698ac10f2a 0x1fdc1bc84e70ff2 0x29945194ac189d2) (w 0x144a532c379095a 0x17c3a883ff0326 0x15ac5608a650f2a 0x1ed427387f91532))))) (q (q (q (q (w 0x20044b884e90fee 0x15145114ac1950a 0x2b2e1fe86171447 0x1fe453285691555) (w 0x1e540c98a4694cb 0xff4565851314ca 0x1fdc3da8ac11006 0x25c430b84e709d2)) (q (w 0x17f454288011532 0x291e053843092e3 0x180a532c1c70525 0x18cc3f84ac18c3a) (w 0x1c3424446338f6a 0x2b2e176830e8e1b 0x19fa56bc21f0605 0x103c2e64adb83a2))) (q (q (w 0x2a3256fc24915bb 0x201c2688a7594ea 0xb12570ca9912e2 0x2a7a4efc2c713be) (w 0xc0434e89110e8e 0x2a7e2b482cd0c16 0x283a571c26113bd 0xed42894ae5821e)) (q (w 0x201c54c84d1151a 0x2a7c3f84ae792e2 0x5842fb82970612 0x2a343088a4d15ce) (w 0x1fdc3da83790baa 0x201c2688ae109d2 0x2a64542880112e2 0x25c608f87b48613)))) (q (q (q (w 0x294254fc24911b5 0x16ac2d88569043e 0x165455e4a518a8a 0x36c234485f90be) (w 0x14b42e2828e957b 0xaa430c85fb0bee 0xeb424a85ed0fda 0x1ed22e2c4e5097a)) (q (w 0x28543a885c510be 0x1ed22e2c4bd09ca 0x217e0838183141e 0x27c40b0818f15a1) (w 0x1a9c32c885f0eea 0x26e42b585a30e46 0xff43a8849b1006 0x20041e883ff075a))) (q (q (w 0x142c40384bd09ca 0x12f427285c50fe2 0x109c1d684948b8b 0x1d4625e84e5156a) (w 0x1d443fc8a750b89 0xc243fd84e5097a 0xdd2184ca99150a 0xd041e145c58836)) (q (w 0x285648e848490bf 0x28962b583791449 0x119c295c52b0c31 0x1fe253ac5e90ff2) (w 0x2b462738a998bd2 0x113c22485f314ea 0xc2440287f5067e 0x2b86371848494eb)))))))) (q (q (q (q (q (q (q (w 0xb5c08a8a150c09 0x2b9e54c8804942b 0x181439b85bb0909 0x57c461830095d3) (w 0x167c36383c295d7 0x18ce0ce86328d8f 0x119a576c2eb0c21 0x924476485f90be)) (q (w 0x15dc358871495df 0x27432b4577840a 0x195a578c46914b6 0x125424c809d0092) (w 0x107c579c46914b6 0x28562568a1495eb 0x167a57bc73d0c05 0x2b442864af98ad6))) (q (q (w 0x2bee53a8309100a 0x29ea57ec4e9149d 0xc2457fc80515a2 0x28842b586329603) (w 0x142c3fb88030816 0x2b243fa833f14ea 0x169c2c1463395f6 0x18cc40385e10c1a)) (q (w 0x1fd419f8a750a16 0x1fec5808ad11002 0x57a2d3c309100a 0x16542d34633820e) (w 0x169e2d384e90c32 0x28862f085830c19 0x2b461b981070935 0x169c2728af51531)))) (q (q (q (w 0x20143fa833f14ea 0x17442fb45a78612 0x2a1a57dc29714eb 0x4545744b018ba2) (w 0x18b42d24ae9895a 0x12b42424b03860a 0x9dc3094b05821e 0xbc4153830e960f)) (q (w 0x5d40b787f10eea 0x2c2e0c0892c9613 0xd22369c6d30839 0x2c3e45e8b0d8032) (w 0xdc00c86270d75 0x121c45e8b0f0836 0x136419f4b0f8906 0x2c4630984d789ae))) (q (q (w 0x5d43ca87f105e2 0x1e52589c7f502d2 0x1fd40878a4d1622 0x2c4624387b5149b) (w 0x1bbc27e8b130f69 0x2c341e14b1392ae 0x2c5613485cc961b 0x180258bc1870601)) (q (w 0x15ac3004b198e7a 0xd0420784669637 0x2c7e45e8483163b 0x11b423380a10869) (w 0x16242a385369643 0x9b41634b23869e 0x2c9e2078484964b 0x1e52594c34f0a6d))))) (q (q (q (q (w 0x2c260b081691612 0x16c2595c2a30521 0x25c43f74b2d8482 0x2cbe28c855e92e3) (w 0x10842e44b318b1e 0x36c2364b338bb6 0x2cde0c88310966b 0x195a59cc4eb0c31)) (q (w 0x125424d84290252 0xec1c14b3b89d6 0x36452543838786 0x10a432b4a4b9522) (w 0x13ac2138af29523 0x2cf6314870695e7 0x14e259fc34f08cd 0x57a5a0c53f06d2))) (q (q (w 0xb445854b438cb2 0x2cbc1d78a56968b 0xd5c2364a578a32 0xb2c13482c8968f) (w 0x2d2e343815e9693 0x7bc5a6c1270591 0x29c5304b4f8cae 0x2d462c3855e94c3)) (q (w 0x169a2b9c5730b3d 0xff6285840307fa 0x100e19d83671641 0x2d4e19d834f1641) (w 0xce42c485471599 0x2d5e130828e96ab 0x1ca2570cae102bd 0x1944cb47298c52)))) (q (q (q (w 0x7fc11b80bb017e 0x1964180830502be 0x131419f4b598d4e 0xee42c34b5b8992) (w 0x20125afc55f16bb 0x17442fa4b618bd2 0xc04302829716c7 0x1bdc37786a70e7a)) (q (w 0x151452883d109fa 0x2d96154830c94a3 0xb5c27e89010c0d 0x840e44b67896e) (w 0xa4a010c5390a6e 0x288a5b4c29504ce 0xf644018a238b12 0x2d6c3ca4b6b87a2))) (q (q (w 0x150c0f2835b16ce 0x154c383866f06fa 0x16d4314863b1452 0x180430381d503fe) (w 0x1fd42b5859f0b46 0x1bb43a387d30ffe 0x1bbc39e86f112fe 0x11b21bec49f09fa)) (q (w 0x152429b466f869e 0x2ca62a48b2896db 0x28c25b7c0df168d 0x2dce1598b7185da) (w 0x201453d84eb1531 0xacc1894a998ff6 0x2dde2a289d496eb 0x2d6c5bcc54913a9)))))) (q (q (q (q (q (w 0x2dee3fa81690f2a 0x217e1b9848f10bd 0x119a5bec2b30bf5 0xcfc1a0838b1522) (w 0xdcc2a0854914d2 0x1fd457a8b3b13aa 0xb4c1804a9189d6 0x12dc548879496ff)) (q (w 0x17ac3f68b6f09fa 0xf642f487f909d6 0xa4a548c805100e 0x17ec5c0c46d0a5e) (w 0x5bc3ba82ab01b6 0x2e162a089d49707 0x2a44378897f0b3e 0x13ac2f587ed1706))) (q (q (w 0x200c1ec85e90ff2 0x1262548c80516ee 0xe2c32b8429024a 0x2a4259dc4eb1676) (w 0x201c5bb88030ad6 0x2e1e16983029523 0x1ff43fd8a911001 0x722548ca990f6a)) (q (w 0x11b429d801d051a 0x12641c58af09713 0x26b2578c4eb092a 0x1ff41ec859f0ad2) (w 0x2e4295846c935b 0x1c8c3f786591472 0xe2c24d89ad025e 0x1e5457884290cae)))) (q (q (q (w 0x15042a4833f1676 0x2e0c5b78af50fea 0x200c4ea87fd09d6 0x1fe43f684eb1592) (w 0x1ed440285e90bd6 0x17d2295c7fb1522 0x19a24d6c5e3054a 0xdf440146698c4a)) (q (w 0x20145b58b7716f6 0x17ea1bec8071002 0x1524548c34f1712 0x130c2f487f909d6) (w 0x2a6428d852b06fa 0x1ff43fd88050fea 0xba4308437d8f6a 0x275254cc5e30a57))) (q (q (w 0x2a6c2d34af186da 0x1fec272850b15e2 0x2de42d34a9b86fa 0xdf43fd8a9b097a) (w 0x2a6e2a0853686fb 0x112c57ac52f08d5 0x36c2fd85f70526 0x276c2cf4b3b8556)) (q (w 0x1cf4378897f0c02 0xb345a74b7b8dde 0x11ac30280df01ba 0x17ac3f6840f0b6e) (w 0x2e0e15285f6969f 0xd043ca8b4f0fdd 0x121c45e810f023e 0x24444aa84a50906))))) (q (q (q (q (w 0x2d3e377873d0dda 0x121405c840f08d5 0x94c1634b8b82be 0x1e543f78b8d85ce) (w 0x2e2c083810f023e 0x2d3c1b9855f0a4e 0x24445bd856913aa 0x13f437b86ed0cb2)) (q (w 0x17ac3f68617094a 0xdf43da880307b2 0x2dc23f7c805100e 0x1dd43f887950556) (w 0x1fbc0b7817502d2 0x1ed45bb85eb0fda 0x1ff453d8b610ff2 0x178c54547ef900a))) (q (q (w 0x178c1798610969f 0x127c2538795171f 0x2e4e2a089ac9723 0x2d625cac5690b3e) (w 0x1f4c3f987ff149a 0x2c3c2408b8a8fff 0x1fc2240c35b069e 0x17ec14b82a90ffe)) (q (w 0x157c31f852701a2 0x19403483730006 0x29340af8b8b090e 0x1f4c3f9841b0902) (w 0x255437b86590b1e 0x25fc5ca86ed1222 0x1ed458484fd0de2 0xdf45b087f91722)))) (q (q (q (w 0xf6440285eb0fda 0x1fbc5a788030ffa 0x29342a489ac8903 0x25fc5ca8481090a) (w 0x13f437686f11222 0x17ac3f687b51612 0x2d3c40183d91722 0x1fbc3fe880506fa)) (q (w 0xcec19e85a68903 0x18fe48a84848abf 0x12021a2c3450b49 0x1d1c514448195fe) (w 0x167c54387190b6a 0x151440183d90ad6 0x20041bc88050a82 0x13f23f7c37d094a))) (q (q (w 0x1fbc4ea47ff96f6 0x1fbe24087fd100e 0x122408382c912e1 0x15442aa85bd03b6) (w 0x167c38c89110e8e 0x201440083790ad2 0xbcc309880307b2 0x150424f84a70f2a)) (q (w 0x244458745bd8a8a 0x298c38c835d12aa 0xf641bc8a690b3e 0x15a45898b1092e3) (w 0x200c1ec85bd12e2 0x15042f485450a92 0xde440287d30fe6 0x1ff41be84811002))))))) (q (q (q (q (q (q (w 0x185c59445bd8fde 0x178c2f947d396a6 0x16f62de87ef12e3 0x2ad41a083d10d8d) (w 0x1fe42738aad1642 0x1514401856b0bd2 0x2de44ea85a70a82 0x20041bc847d100a)) (q (w 0x16f42af837d0902 0x295445d46c7900e 0xf0c4aa87190b4a 0x2c841e883ff0682) (w 0x1fe42738ab50a1a 0x200c2d3892b0bd2 0x1fd42a085450a92 0x20041bc847d100a))) (q (q (w 0x16f42af837d0902 0x232c367455f8d8e 0xffc40183c31176 0x2ad41fe816107a2) (w 0x24ac3f8834113e2 0x1f4c1548b890b4e 0x17ac3fc87ed09ce 0x157c2fd82970bd2)) (q (w 0x1fd428d847d100a 0xdf4240880106f2 0x17121bec6c70b7a 0x94c14843fd882a) (w 0x157e169892c8903 0x119a2d3c1610105 0x17645c1436986d2 0x1716542837c8b7b)))) (q (q (q (w 0x17ca363c98b0c09 0x10b42e747d38bb2 0x17b42de87ec8fdf 0x130c54648cb8ff2) (w 0x29362a485f29317 0x1b8252ac5451005 0xb4c52846e185a6 0x121c0ad87b494c7)) (q (w 0x167c27e87191222 0xde41ec856b16f6 0x15044008a55094a 0x56e1be88070fa6) (w 0x29a64aa8911163d 0xcfc38c8ad91401 0x183c2b483b90b3e 0xf642a4826f0c22))) (q (q (w 0x15042fb83790fea 0x29541be85d50be6 0x56c2ea85f31002 0x56e2e287fd06fa) (w 0x17d252ac0c102bd 0x1aac0d74aad8bb2 0x299606b8a648d57 0x200c2e4856b1601)) (q (w 0x15045b585450a4e 0x119c24f88071002 0x1e540b487b495b3 0x255442f89c50252) (w 0x13f43008a4b0e76 0x127c2f98b7b0ba2 0x13ac213846915e6 0x1e56403856b07b2))))) (q (q (q (q (w 0x288c3dac3b3067d 0x200c2f985d7069e 0x13ac2338ad90f2a 0x20043fa8af3084e) (w 0x20062de837c8f2b 0x1fb2401c261058d 0x1e543fc85ed1002 0xda4261479586fa)) (q (w 0x1fd4579842709d6 0x1e542ea85f31196 0xdf42e2815b0ff6 0xf6457c415b8ffa) (w 0x176412d85cc86d3 0x172452385ca8b8b 0x56c2a483088f2b 0x163c594415b86fa))) (q (q (w 0x57424247f58a32 0xdf40ad87d29003 0xdf62a587d282b7 0x2ba22a5c00501c1) (w 0x56c56347d385ae 0x16541a88536900f 0x291e01f86bc90bf 0x2362525c387067d)) (q (w 0x17942fb41cb8396 0x2886510833e958f 0x17e256cc38d0795 0x1bcc2d14ae9852e) (w 0x2bfe5ad849a95e7 0xf32580c59512b5 0x2c40544b098b2a 0x8c411b86288163)))) (q (q (q (w 0x2c46154830e961f 0x2c4e35887270ba5 0x232258fc3d11601 0x1ca42e94b598cb2) (w 0x2d862208b128e53 0x2dae21580dd08d1 0x1802567c421159d 0xec41e54b6196c2)) (q (w 0xfca2d5c33f0b56 0x9742e643ed87da 0xebe1d789d287e7 0x56c3fb84ef15cd) (w 0x13bc4654ae7900e 0x201c573815b0fee 0x1fde156830e82b7 0x167c403c6f309fd))) (q (q (w 0x2b9e2a2885e9197 0x2c225c1c1c71511 0x13b45624b0986aa 0x1654277895a9717) (w 0x1654277899e9723 0x2845544b9586a2 0x2e5e1a884ef08da 0x268a5ccc28d0bed)) (q (w 0x2db24d1c59509da 0x18625b6c595069a 0xed419f4b9b89da 0x2e7e37985a4973b) (w 0x2e861a5842b08cd 0x2702478c8f1058d 0x4dc1e649c189d2 0x2e9648a82bc9747)))))) (q (q (q (q (q (w 0x17da5d3c249051d 0x17743084ba98bc6 0x1b36366870e9757 0x13861f38af309c1) (w 0x1692579c1150909 0x2eb62fd897f0a82 0x2ebe00e80a10021 0x11b25d8c1c50435)) (q (w 0xbac3cb4bb386a6 0x2ed625284a71042 0x231a2afc4a50abd 0x12dc49648c7896e) (w 0x7ac1654bb785ba 0x2eee02380109773 0x2ef62528909170d 0x181a5dfc5190acd))) (q (q (w 0x76c10c4bc185ae 0x271a5e2c2bd1787 0x1ac4084bc78c5a 0x45c08d86269793) (w 0xb4c4ce8b869797 0x46408e8624979b 0x134c267833e979f 0x88411281b897a3)) (q (w 0x2a6e28a8a9a844b 0x20425e9c2eb0591 0x14a410d4bd580be 0x2f6611f821897af) (w 0x18625edc2690c21 0x7d410e4bdd89de 0x2f8611f821a97bf 0x13ec5f1c9130905)))) (q (q (q (w 0x15841d8839497cb 0x99416343958ace 0x2cc091815297cf 0x2cbe2c38b2e8167) (w 0x2fa612d85d90b95 0x2fae16480a30589 0x1e425f6c34d067d 0xd4c1e34bef82fe)) (q (w 0x261434989bc86a7 0x2ebc236469385ae 0x2674181498588ce 0x2fce04f801097e3) (w 0x127424d84490f69 0x2fd62138a428f6b 0x2e1a5a4c1e91691 0xa4a5e3c239178e))) (q (q (w 0xecc24b4bf78386 0x7260e4853e97f3 0x8a444a83fb0ec1 0x5f41814bfb8456) (w 0x2bc07f4bfd85a2 0x227c1fd876297ff 0xae2600c22b0452 0xd4429f468d8d1a)) (q (w 0xf2c1b387b49807 0xd3c19f4c05879e 0x30261a881c8980f 0x14064e386f30a01) (w 0x184430783b909b9 0x30362b485629817 0x15042e88ac10b41 0x2aba560c5fb0bee))))) (q (q (q (q (w 0xd442364aaf8456 0x19de33b8210981f 0x13a608c3730aad 0x181231bc6210c6e) (w 0x76c6064c1395f6 0x112424d4c0d8b46 0x2e9a551caa30866 0x18c410882b90376)) (q (w 0x17344504ba78cfa 0x305e2a28538982b 0x306628884cf026d 0x175460dca5f0b95) (w 0x15841d88566983b 0x1da402f87cc983f 0x308e02f87b89843 0x3096030806b0e99))) (q (q (w 0x30943e0805d0eb9 0x30a61ee85a4984f 0x1f1a465c3d91195 0xb743d34c2b80d6) (w 0x1eec0b98756985b 0x4343d04c2f908a 0x220a618c8290f82 0x12dc27d4c338bda)) (q (w 0x20542f68880986b 0x30e649f888c986f 0x56a61dcc33102d 0x8ac41f4c3d984e) (w 0x20fc03587ba987f 0x79431286709883 0x1dac11d884a9887 0x311e13985ca988b)))) (q (q (q (w 0x1612624c5930431 0x16162d685b1076a 0xd62625c3550045 0x146429f4b419682) (w 0x313e2248430989b 0x21ea014c02901f9 0x1ec2628c3db07ce 0x862629c4a5094e)) (q (w 0x27b42d84c558b32 0x20bc253879898af 0x316e1bc83c298b3 0x317624e8a0d072d) (w 0x17ca1cac5930729 0x163c29e4c5f8a5e 0x1e9425b889898c3 0x27c42714c6398a6))) (q (q (w 0x17543074c658a1a 0x31a62ca83ce98cf 0x14e2635c3b90b05 0x7ac1ca4c6d8a82) (w 0x1abe2c986ae872b 0x174456e4c6f803a 0xce419d84e295bb 0x2606631898098e3)) (q (w 0x1732636c51518d9 0x1f2a5f3cbe7014a 0x31ac3084c738ad6 0x296c0704c758c1e) (w 0x101419f4c7788d2 0x7410d4c7987fe 0x137626184dc98f7 0xb1a63ec1290935))))))))) (q (q (q (q (q (q (q (q (w 0x9b413b8a35008e 0x17b415587b698ff 0xf6427e4c818f86 0x321601580fc9907) (w 0xcec19a89ed16a9 0x2d56273846c866b 0x2c1e2bd8b070e39 0x16b62a285890b59)) (q (w 0x4c231fc1150c7d 0xba430741318092 0x17ac3db4c878bc6 0x17d2645c7cf1913) (w 0x17b43db4c8d84de 0x32462f487ce991f 0x32362f18c8d0c21 0x121a649c3790f89))) (q (q (w 0x101c19f4c9586f2 0x32660958498992f 0x94600b809504a1 0x1a2c10882b9057a) (w 0x78417f869d11a2 0x1a2c01b82bc9937 0xbfc64d869d193b 0x78464e4c9b83c2)) (q (w 0x327e0f08552993b 0x11a2650c4a50f89 0x146460e4ca389d6 0x329e24f8612994b) (w 0x158660f85870ac1 0xf2a2c3c549067d 0xf22654c4e907f2 0x16c21e3c3c70c2e)))) (q (q (q (w 0xaa414743c98b16 0x32b615485fa9957 0x32be19d833d0815 0x21c2658c379115d) (w 0xa3a659c78108ea 0x165c4b44cb584da 0x1e3423a88a0996f 0x32ee2c986189973)) (q (w 0x15265ec36f0059 0x56430980410776 0x2a143e7405582a6 0x29560b18a548777) (w 0xb1c16481e917e5 0x33062cb8618997f 0x199c1998001037d 0x73c2a187010e06))) (q (q (w 0xb8c18740018a3e 0xdac01647018566 0x1d340c487c69987 0xf64408418991de) (w 0x179419f48ef903a 0x331e26088f8998b 0x412664c01b0059 0x174413d4ccb816a)) (q (w 0xaec30280ab0492 0x192448b873d0282 0x2f543a94ccd85ae 0x33461ec84fe999f) (w 0x242e16881811215 0x146a669c2b11995 0xc8c5d7451b864a 0x22de27588b6975f))))) (q (q (q (q (w 0x2722555c5891555 0x62461749c989de 0xebe19183ae8313 0x1c02617c5991951) (w 0x13bc5544701831a 0x2ce17380b29553 0x293a1a9c4ef06a5 0x16546014a4f89da)) (q (w 0x2b960b18ae49807 0x1b4a50dc9331435 0x148c58946d38636 0x303e2778c0e9627) (w 0x310a3dac9b10f69 0x165460441ab8356 0x2ede0c08bb69813 0x3012621c5971761))) (q (q (w 0x16245284c0589da 0x39400380e694a3 0x39e2778ba081cb 0x2cba132c26517cd) (w 0x163c52b4b2f8b1e 0x228c0b487b094af 0xb6414e86229743 0xf6c3b642d98c36)) (q (w 0xf6c3d04be790fe 0xde45694ca98e96 0x335e39e89bc99ab 0x15ac2a94cd98dde) (w 0x1f1c0ce874c99b7 0x2cc402581f099bb 0x2b446c41f1929e 0x2cf659e8542815b)))) (q (q (q (w 0x17d266fc5330b95 0xf7443a4ce184ee 0x135430843dd8ec6 0x339612b851a99c7) (w 0x95c673c1c3051d 0x2d065a0853e99d3 0x220a270c56b09c1 0xde42444ceb8bd2)) (q (w 0x33be1bc855699db 0x4ca678c4e51981 0x2741634cf3813a 0x33de06d829099eb) (w 0xb844bd82130619 0x1134225827a92f7 0xb24024813299f3 0x16644a84beb97d6))) (q (q (w 0x31260f58c4899f7 0xc94190833716a1 0x33f62138a5a96a3 0x189a66cccd91905) (w 0x103c55e4cff817e 0x26f430e89c6957b 0x2f662c68bd88c3b 0xb0a680c2530595)) (q (w 0x158a681c2e704a6 0x9841624d058b1e 0x2d5c00e82909a0f 0x742404d0984c2) (w 0x343658786b29a17 0x32da687c1910489 0x17842fb4d1183d2 0x34564bf8a489a27)))))) (q (q (q (q (q (w 0x340a68bc36d0bf5 0x2741484d03824e 0x159a68cc25f0586 0x8b43a64d1b8b26) (w 0x347e04e86f49a3b 0x1812690c0dd0521 0x1cec56ec48515ba 0x17a43e14d238dce)) (q (w 0x2b662768ad89a4b 0x1f3c693ca850f95 0x34ae0cd83129a53 0x17d24a8c59512a1) (w 0xba41634d2d855e 0x254427383589a5f 0x11c02589c49a63 0x34d624783c69a67))) (q (q (w 0x34de27584ef10e5 0x17d269cc10d0f49 0x15140104d3b8a8a 0x34fe2f18d3a9a7b) (w 0x17d25b1c54116c5 0x7844d54d418baa 0x21d41bc888e9357 0x34e608f8d389a87)) (q (w 0x826a2c2af1a7d 0x85a6a3c5450b12 0x35260dd821783b6 0x274e00489d314b5) (w 0x352e06780c10f05 0x2052342c685057d 0x17ac40b4d4d8bd6 0x45408f87909a9f)))) (q (q (q (w 0x354e08787989aa3 0x1de43dc80c31055 0x1ddc06188129aab 0x5bc3b14d579a96) (w 0x1743dc4d5982d6 0x17a44384d5b8eaa 0xf226afc87d1abb 0x13ac4ff43c987f6)) (q (w 0x358e1b388b69ac3 0x3596006800f0271 0x21d26b3c10d14a9 0x30ac43a4d6980d6) (w 0x35b611583029ad7 0x35be14d816d0601 0x79a685cd0b0525 0x35c615c82bb007a))) (q (q (w 0x3826b9c0d90021 0x2c00282b1054a 0x31fc67a80109aeb 0xa3c148801d04ee) (w 0x22826bbc26d04e6 0x35e644185e90bb2 0x1ff46bc84ef1ad5 0x35e62778d688ffb)) (q (w 0x2c126bdc569129d 0x17b44454d7d8dc6 0x29d43024d7f8bd6 0x26ec45d88489b03) (w 0x26ee2b58c9e9177 0x290a6c1c2430109 0x11a26c2c3250646 0x156c0f94d87813e))))) (q (q (q (q (w 0x2e9424341f38b2e 0x2b662c88ad88ab7 0xb444468ce30f45 0x127c0aa4ba585a6) (w 0x1d7c02e87c299c7 0xde445f88709b13 0x2c326c5c88106e6 0x13e02f804f074a)) (q (w 0xdac0cf892f05f9 0x1b41e6806f00e2 0x18e435d804f10e2 0x186c31086270c6a) (w 0x50c00a80ab0116 0x1a9c32686cb0282 0x284c37486e50172 0x214c09d8d8b090e))) (q (q (w 0x220408f81610fbe 0x7840f181df0f86 0x142424f835b110e 0x22fa027c2f70a0a) (w 0xdcc1bc887109d2 0x15ca036c8871102 0x2f0c15c407187be 0x12cc2578b128157)) (q (w 0x78e2b589bd0c06 0xbf625984af0d65 0x8421b5c3930acd 0x71454443938d1a) (w 0x84400b81be8a13 0x16d41f186aa837f 0x180c4e384b3095e 0x1a8c39e897f137a)))) (q (q (q (w 0x13fa2b3c3030d3e 0x15ce1f1859f06ca 0x1f0a2b3c56b0acd 0x18e6438863580d6) (w 0x12cc25783d90d79 0x26f44e38573094a 0x1a9439e897f120a 0x15ac181869f0d46)) (q (w 0x1aae09189028d1b 0x199e3118667037d 0x35fa35ec0b902bd 0xde4440492f8a32) (w 0x15e61d385789513 0x2414303859d09f9 0xc0434f86a50e7a 0x2f0e25284fc8b3b))) (q (q (w 0x362e31386bb0691 0x1f0a6c6c4b70f45 0x1a7a6c7c881023e 0x7145ef4af795ee) (w 0x364e0c580869b23 0x1d1c15e8ad10aad 0x24bc2e54ad18d16 0x186a6cac8871026)) (q (w 0x17646ca4d978236 0x21c26cac8131afe 0x4343d14d9980be 0x22244af85849b37) (w 0x367e54588889b3b 0x1c6439d857303c5 0x154c3878747120a 0x5d46cf81e38ad6))))))) (q (q (q (q (q (q (w 0x18626d0c1db10a6 0x84c002853d1a62 0x257c6ce833503ea 0x63c47c41f59112) (w 0x43424f88810f46 0xaf44de8783023e 0x1a9c318873b1ade 0x15ac2a987110e8e)) (q (w 0x14546d0888303ea 0x17f440985cb0b2e 0x76c3e1884105a6 0x16cc4158d950a9a) (w 0x7d64098d7f0bb2 0xe34440811f1479 0xe1c2b14d3186e6 0x24bc54145638afa))) (q (q (w 0x14422bec8871026 0x204a6cac4e907f2 0x15f62be8d9d9afe 0x144428684cf18f1) (w 0x2aac1d88acc9b43 0x13b42a285fd0796 0xfb21d8c4a51102 0x215452883b115aa)) (q (w 0x129452343b182ea 0x78c2b984b3095e 0x22242b589bd1452 0x221442983bf0762) (w 0x78e0ba85b30a9a 0x15a430185d11515 0x368e2ec8a8a948f 0x15ac1b489db0c05)))) (q (q (q (w 0x172a4edcda31112 0x222428a856b1336 0x276c43883b103c6 0x1d1c39e897f120a) (w 0x1a7434f86a30d4a 0x153444181750602 0x28fc51441e38b2e 0x215409b869d0e8e)) (q (w 0x28fe0b085108763 0x4dc1d88da58602 0x172c2e68515084a 0xfdc2d543b190aa) (w 0x165c19a854515aa 0x29ac46445ab89d2 0xaec2428287093e 0x47c460868b1222))) (q (q (w 0x26f40b0850e94d7 0x29ac34e873b0602 0x5c45e3450f85a6 0x29ae1e883f90ebe) (w 0xec4207850f1101 0x29ac27482d30b9a 0x1d143538da48763 0x29ac1d885d10c06)) (q (w 0x13a42d588890ad6 0xb4c2fe881310aa 0x1d7a1d8c5970a9a 0x315c11f850f80be) (w 0x165c42a854515aa 0x26f424f850a8b57 0x28fc180869f0e7a 0x26fc2cf4a3f85a6))))) (q (q (q (q (w 0xb4c18086a312fe 0x1e8a2cfc3d10ad6 0x59c535c75f1b42 0x28fc2cf816102e2) (w 0x1c342a8459f90aa 0x1394440811f06f2 0x173428a840f0b3e 0xcfa2cfc56b0b96)) (q (w 0x17642cf470d8056 0xec443885ab1112 0x78e3e182d303c6 0x8721d8c5d91a75) (w 0x165c2e585f50a52 0x6bc1bf8a288b3f 0x1bfc3628a4900e2 0x8c45878037167a))) (q (q (w 0xc0c464815f0ae6 0x19643a3897f120a 0x1cec3a087430d4e 0x167c2e886030e8a) (w 0xa0c1d888890ad6 0x1f7c442888302ea 0xa6414b85b305a6 0x28a42728a8880e3)) (q (w 0x36540d7851110e2 0x1bfc3a38c790332 0x8e4587873b0ebe 0x257c2b58ac10c06) (w 0x17dc2fd85d10bae 0xa5c14d878300e2 0x1f7c44285b303c6 0x2104169881310aa)))) (q (q (q (w 0x7d46bf857d0f86 0x2222038c82b1026 0xc04528869f19ae 0x220a0f1c175094a) (w 0x5d40b8816714d6 0x10c20fac85502c2 0x121a2bec5cf157e 0x28c22cfc6070a9e)) (q (w 0x19644648d57188e 0x173c20784850dd2 0x2dcc6ab45ab823e 0x10e41b08b128d8b) (w 0x181427e84fb073a 0x1cf43768a3d090a 0x129432888c112ae 0x1a443458d229463))) (q (q (w 0x28c446482870576 0x28fe08f85b3094a 0x30a42ec82af13e5 0x8f411d88890ebe) (w 0x255c56e4a6b843e 0x6544f24a898e7a 0x2a2425687a3157f 0x194432a897f14d6)) (q (w 0x279256eccfb10e2 0x355c3af819b0476 0x2b7266bc8c900be 0x33ec4388cd7023e) (w 0x214c4098a3f1106 0x1b1636288c8947f 0x153c56ec24b057d 0x10e45b088870da6)))))) (q (q (q (q (q (w 0x13ec1ce8361125e 0x28f427e85ab090a 0x16cc4428853094a 0xc422a7c813023e) (w 0x33ec0ca887114d6 0x255c48b854f1106 0x19544bf86510e7a 0x1e8c36288c10dda)) (q (w 0x220451f82cd05ae 0x65447c454f8f86 0x16ae08687a30982 0x2792287c23b0a1d) (w 0x17c3af86c58322 0x4343d188f98a1e 0x320a51fc0711056 0x65c5ba4a6b8dda))) (q (q (w 0x17c6ab875f19af 0x111c5894d2382be 0x50430283a306c2 0x12dc27d860709fa) (w 0x194448b8bc49b4b 0x21c451f850f1a46 0x1f0c660861709da 0x143e41580710a9e)) (q (w 0x330427688f910e1 0x20ac16b87a300e2 0x1c4415854f0a1e 0x2aac444450f8f86) (w 0xf445b085690ad6 0x13ec27e837706c2 0x221442984a5147a 0x204c2878d7e86ef)))) (q (q (q (w 0x1e8c5b987828a1f 0x23e60b4816f0a9f 0x1d7c0b581650a9d 0x5844f2454f8476) (w 0x1f0c28780710a9e 0x47c2d5888080e3 0x16ae15785f68a1f 0xf9c5e14a3f8bb2)) (q (w 0x2f162768d989787 0x3fc665801b01d1 0x6e12e826b04ce 0x32414c822f132d) (w 0x1a740af83010606 0x1a2c02d80590c5e 0x97616982bb0d22 0x97408f8cc71101))) (q (q (w 0x22144298da10ebe 0x1442691c8550fbe 0x24bc2b04d9998f2 0x276c6d188871b4f) (w 0x21c26d4c5970bfa 0x220c2cb8da91736 0x25fc34f873d1026 0x58410f83030d46)) (q (w 0x9b469d82469b57 0x1e8c6d5819304ce 0x47c08681db1102 0x1a7434582bb0572) (w 0x1c4124821f0606 0x20ac3e1884105a6 0x2f1430c4dab82c2 0x1d7c12e811f1102))))) (q (q (q (q (w 0x22143ef88130492 0x2f1c4434dad90a6 0x16642c9888918a2 0x9b469d4daf8b1a) (w 0x36bc6d64db184ce 0x63c0c588830ebe 0x63e0b0882b00e2 0x165c1448d490571)) (q (w 0x35bc34e86830d16 0x204c3c18d570536 0x9743af468385a6 0x1cec6d288830332) (w 0x1a44345864b120a 0x63c3d1810d0576 0x214c0b08dab0d06 0x92440987df110a))) (q (q (w 0x1f0c42082d300e2 0x28a20c7c82b0b66 0xdcc1c688870ace 0x165c6d88889180a) (w 0x22144298da910e2 0x1cf43a3881310aa 0x41c351897f0d3e 0x47c44082b903b6)) (q (w 0xc0c34e868b0576 0x1c412482d3043e 0x331c441425d9056 0x43444087a304ba) (w 0x1a7434582bb023e 0x1c4124821f0606 0x2f3212ec82b05a6 0x22240ed82830b3a)))) (q (q (q (w 0x28c452882191192 0x214c440811f094a 0xcfa2cec7c305a6 0x28b4200840715aa) (w 0x76c6bd88869463 0x25fc15c89db0b46 0x1a7c351868b0e7a 0xf6416983030d3a)) (q (w 0x1a7434580aa9a93 0x276c6b840ab85a6 0x195448b873d12fe 0x276e169820b0ca2) (w 0x46c6b8c0690c35 0x19b44ed815f022e 0x2ac18082830c46 0x22246a48231046e))) (q (q (w 0x167427688711462 0x22144298dad0c32 0x92440988550fbe 0x2ae3e185b305a6) (w 0x232434e82830601 0x1c42cb80aa8b3b 0x1f0c415818f04ba 0x139469140ab9082)) (q (w 0x18bc2ce466d8f86 0x47c15d86910d16 0x2a5a2cec7c31102 0xa5c28685f7093e) (w 0x1a2c34e873b0602 0x13943d1810d0576 0x167405588830cda 0xb4c03882491026)))))))) (q (q (q (q (q (q (q (w 0x63c41587c31082 0x59c00d87a28157 0x1f0c42080710156 0x974341401b831e) (w 0x63c00d878302da 0x210403882491056 0x6e4098d7f0f86 0x54055c3611329)) (q (w 0xe9401984470116 0x57c27d84fd0c0a 0x241439d81430282 0x1a44345864b0c5e) (w 0xb5c08684b70576 0x97611d8b36831f 0x1b122cecbc51101 0x1bb41bb466d8476))) (q (q (w 0x194446089570e7a 0x222411e8a2c8d07 0x2d2a362c3d107ce 0x16744edc11f094a) (w 0x19b43af8cc10d8a 0x63c3d18b731aae 0x20ac038824911f2 0x6c42988850fbe)) (q (w 0x1cd40af459d8f86 0x99c187450f8a1e 0x19b4166850e8cdb 0x20ac5b981951aae) (w 0x1f0c00d80710492 0x279a336c59d1106 0x6c2878d570336 0xb5c3e1859d1106)))) (q (q (q (w 0x924415866d0f46 0x2dd43c1407180e2 0x153c55f87a302c6 0x1674441807102c2) (w 0x223200dc01b0f86 0xac413d407185e6 0x329a13dc5dd016a 0x24142d184fd0ad2)) (q (w 0x143e35186a512fe 0x6c446807104f5 0x1c600d807084f7 0x153e00d8bab1119) (w 0x34322cecb270b99 0x255c2ce466d87be 0x24ac2bd804e8b3b 0x1774308860f140a))) (q (q (w 0xb4442a823f034a 0x3502027c8410f46 0x1b162ee860d0b52 0x69436285050c31) (w 0x2e40804505847e 0xc0c34e88c11472 0x165c282824700f6 0x2104168826f04ea)) (q (w 0x87c41587c30f46 0x2204036855a80f7 0x281424f892b0af6 0x6942ee86110c1e) (w 0x21542c6823f009e 0x1e8c086884105a2 0x110c4ca404f8f86 0x324066803307c6))))) (q (q (q (q (w 0x28e428783df125a 0x1f7c44288531106 0x5040a1869d1182 0xc0c34f8649021a) (w 0x10fc369406d85a2 0x13457988c90126 0x12fc3af835b1102 0x50403681991256)) (q (w 0x19245d5849f0286 0x1a7434f88c11222 0x1ec02788890606 0x16cc4098855110a) (w 0x2104168801b111a 0x1f0c13d87a3021a 0x3fa026c21f1056 0x1a744608a390172))) (q (q (w 0x9bc13a82d10606 0x9ec3d1804d043e 0x13e41588410f86 0x177430785a90be5) (w 0x33421f837480f7 0x28e45798a9d0192 0x504438835b1102 0x1924493892b097e)) (q (w 0x1a7c03688c11222 0x2eac181849f0d3a 0x134027807b1112 0x21543ef8885043e) (w 0xb4400d888d1026 0x9ec3d1810d1082 0x3502026c82b0f86 0x165c4a682b117ae)))) (q (q (q (w 0x3502027c01b111a 0x134027406d8a8a 0x23242ce8650809b 0x127c2658881023e) (w 0x20ac03885d50c22 0x1f0c6ab801b111a 0x1a746b7404f809a 0xb440868a551182)) (q (w 0x1343c1804f0f46 0x1f0c42088131056 0x13e0158086809b 0x1c634582870575) (w 0x142a03dc2f31755 0x1346ce4087826e 0x40608682ba8127 0x22346ce85d517b5))) (q (q (w 0x222a049c01b0126 0x20ac124824d009a 0xe744ca404d9026 0x33401d82758872) (w 0x121427d84fd0192 0x1b9c48288c9153a 0x47c15d86910c5e 0x1354440835b1106)) (q (w 0x221442984cb09ae 0x127c3e188550fbe 0xdd6086899084f7 0x32406680330c35) (w 0x50c10086231472 0xaec348864b0c5e 0x214c18183010532 0x210440987df110a)))))) (q (q (q (q (q (w 0x1e8c1ba810d093e 0xce3e1881304f6 0x324066803904e9 0x2a7424284fb09fa) (w 0x2444482815f057e 0x1a7435288c10d16 0x245454e4201823e 0x186c01c803b057e)) (q (w 0x47c0af80c9019a 0x13ec20a847a8077 0x23044ab86ed090a 0x1994445803b0ca2) (w 0xa6431181b90d86 0x1f7c4428853052e 0x47c1ad80eb1026 0x101c02740cd9082))) (q (q (w 0x8dc3af88890316 0x214c01d8623046a 0xee10f87df110a 0x79c11a837907d1) (w 0x19c40dc8b0f0da2 0xe7435886b30666 0x13ec27e803f0872 0x1bb415f8a9d090a)) (q (w 0x1944460891712ae 0x80406683050076 0x22041ad8883023e 0x1e8c26584d709aa) (w 0x214c01982cf05a2 0x204c42a87df110a 0x127c3e188410416 0xb3c21c81ca8067)))) (q (q (q (w 0xe74242828909f6 0x18ac3768d6f060a 0x23041008b4b12ae 0x232450986510ca6) (w 0x22041ad8883023e 0x214c26584d709aa 0x127c42a87df110a 0x1cd46b3403b8536)) (q (w 0xec3d182d1021a 0x24c01987831aae 0x2234409882b009a 0xce3e188410036) (w 0x1e8c26a82f30a9d 0x220c00d888d02ce 0x1f0c420803302ea 0xaea019c8131afe))) (q (q (w 0x18c401dc30104fe 0xfe64186f70d4e 0xc32026c5e30b55 0x134019404f855e) (w 0x26ea00dc01b111a 0xce11582d30ace 0x1361398a8b0485 0xae2049c95f0bf5)) (q (w 0x76c066c211050a 0x221c2c7892f0ac2 0x134049859b0066 0x1a74468868b0e8e) (w 0x2214429821f170e 0x223416987f91026 0x13642087c302ea 0x72e4448a470b59))))) (q (q (q (q (w 0x24bc60d85f10041 0x72c01988870b1e 0x1a7434f87470e7a 0x214c14b83011b3a) (w 0xb4c3fc8813110a 0x72e42087c302ea 0x293c0f3c06b10e1 0x174430284a51102)) (q (w 0xcc443892f1836 0x1a7c6bf87470e7a 0x24c1158b870d3a 0x220c0ba804d0396) (w 0x1fe4409888510a6 0x1f0c446884105a6 0x7d427481e68067 0x15a44ec8602809b))) (q (q (w 0x257c56a89ed1556 0x72e16988551112 0x784443858f1b4d 0x72c2cd80cd03b6) (w 0x35fc468868b0e7a 0x204c5c3869d0d3e 0x87c44682d30ff2 0x1fe43e18841009a)) (q (w 0x72e00d882b0066 0x257c56a858918ad 0x266a100c8551112 0x24bc4a78c1b0ad2) (w 0x3340ed81e1110e 0x1a7c468868b0e7a 0x8041158b870d3a 0x13416988131afe)))) (q (q (q (w 0x22343e188410396 0x6c41580330ff2 0x234434580cc8067 0x9fc1408392809b) (w 0xb4c026869d11e6 0x80602e875e8397 0x10c42268a0102ad 0x11c0218a43180a)) (q (w 0x14645df8a7d0016 0x90e2c8801b10aa 0x21c42c88d311809 0x2204083885500d6) (w 0x10c45214275823e 0xe1c56c8a7d0016 0x1d7c5b6833f07de 0x175c035805d10e2))) (q (q (w 0x2154497858f1836 0x9ee409801b0ff2 0xdd6444895f0791 0xe1e37e86bf06fd) (w 0x26f40d7839f094a 0x26a439d89bb0aaa 0x27a415c868f0d16 0xdd42b58223044e)) (q (w 0x1f7c4428853043e 0xe1c0d7422390e2 0x327c2aa83a9094a 0x1cec2b882090c0e) (w 0x16841f18b3c8413 0x904444856b138e 0x16821c3c7df110a 0xdd42b589bb18da))))))) (q (q (q (q (q (q (w 0x1a3c4d48209070e 0x84406681bb037a 0x1c6443885950b66 0x304460240cd809a) (w 0x2f2c44086ff035e 0x1c2c15e8107023e 0x88c0668679122e 0x174438875f0b2a)) (q (w 0x221c031806700d6 0x21543ef885304f6 0x20ac446801b0ff2 0x33640985b30066) (w 0x21c41218b6d1495 0x24bc60d85d700d6 0x204c00d87f910aa 0x88e08b8d968413))) (q (q (w 0xa22121c56b0b41 0x188c4f482230d0a 0xa5c15982271aae 0x84410f830b06ea) (w 0x204c3ef888510a6 0xe1c4dd8374844f 0xafc347897f1352 0x188c33a8223035e)) (q (w 0x214c14281bd041e 0x21c403387df110a 0x6f602e875f00d6 0x83e444824106e9) (w 0x1bfc3128bcb15b9 0x83c4dd81af0dfa 0x89c33c89170e16 0x21c43af8191037a)))) (q (q (q (w 0x18c033806b00ba 0xb543d18209110e 0x214c06682cd05ae 0x6c3fc88130fbe) (w 0x16cc019882b111a 0xcfc2a48020819b 0x306c2c785d7183e 0x76c0f08887125e)) (q (w 0x204c4158855019a 0x86441801b0ff2 0x35fa066c2230c45 0x863e188130042) (w 0x21c43af819d1b29 0x1fe43e1806b00ba 0x8600d80330042 0x1812019c2af061d))) (q (q (w 0x1a7417f41bd894a 0x8ac6cf404d809a 0x221c0f0804d0413 0x9fc4a6892f009b) (w 0x3072107c5d50492 0x842113c813125e 0xae4347867b0412 0x83c113888703c2)) (q (w 0x132104c5d51026 0x175410482270502 0x6c3fc88131056 0x21044098d7f0042) (w 0x13652684d68037 0x35fc42a85d51756 0x6c16887a3059a 0x84409882b1082))))) (q (q (q (q (w 0x18446358c668037 0x32942ea8d4505de 0x204c6bf80210036 0x19c03186248037) (w 0x319c6358baa8043 0x150a107cca50413 0x8142d185a106c6 0x355c3e1422783fe)) (q (w 0xa0615885f684f7 0xa16630851b0a75 0xa26252811f1511 0x32da185c1db196d) (w 0x24d414443758096 0x167c15e4289823e 0xe4e1bc8a9c870f 0x15521cecb630c05))) (q (q (w 0x7842b58c9d0d1a 0x8ac181869d0e8e 0xf4460643a985a6 0x244413a8ad9179a) (w 0xc0c351897f0d3a 0x16440ba82d30456 0x100464b4275871a 0x10fe0128d92882b)) (q (w 0x6a23dc1e10571 0xc2c15c4505854a 0x1a2c0e1828f0492 0x223416983030d3a) (w 0x254a287c01b1056 0x1414287854f843e 0x24a287c01b0ff2 0xf7c1c040938a0a)))) (q (q (q (w 0xaec03380630122 0x23245de8a9d1906 0x1a2c46084a5023e 0x1a94482869d1222) (w 0x1586169822b0606 0x15342b082751101 0x1f7c4158883111a 0x2104287809303ce)) (q (w 0xea404941e78f86 0x221442981e7110e 0x143c44688831056 0x162444440939082) (w 0x79c1d489f683cf 0x214c04985970ff2 0x2234441882b110a 0x5d43e140939082))) (q (q (w 0x220c420809303cf 0x9d618582bc8127 0x2324185caef0575 0xc0c34e88c10d16) (w 0x257c4d6450f823e 0x13722b0c0930036 0x18442bf8d1309ae 0x178c13485490c1e)) (q (w 0x21542828ce7135a 0x9a463a44dd8036 0x14140e1828f0bc6 0x1fe42b0859b09ba) (w 0x121a26ec0930036 0x1a2c48882bd1526 0x1e8c16883030d3a 0x130c26b888113f2)))))) (q (q (q (q (q (w 0x16922b0c49f10aa 0x101c2d8456787b2 0x62c0aa44078a8e 0x146c2d986628a8f) (w 0x5c04a85390c4e 0x84415e82b90376 0x1a74468868b193a 0x26b22bdc1e10606)) (q (w 0x167600d858d8a8a 0x178c2a485610c19 0x1674444822b135a 0x20ac420809309ba) (w 0x27cc2d045618036 0xa942b085690c16 0xc0c351897f0036 0x1674444822b059a))) (q (q (w 0x158642084dd0126 0x16822cfc5e30c1d 0x25fc2cf85691726 0x135c4db45a98d46) (w 0x15fc4d68549067e 0xc0c16887a30b3e 0x6c41588550b52 0x1674444822b0ac2)) (q (w 0x158626e88410126 0xf643d1811506fd 0x169417985570ada 0x19842a085bf0b42) (w 0x189431086c10af6 0xaf415c8017012a 0x1d1c64e897f0422 0x1a7435188d10d16)))) (q (q (q (w 0x1f7c42982cd0606 0x784115801b04fa 0x31d21bfc82b110e 0x22241bf857b8bc6) (w 0x13742b088830b3a 0x17ea1bfc0931082 0xdfa26ec2ab0a92 0xdfe420888303ce)) (q (w 0x18e22b0c5970ff1 0xdfc2b0c5610b2a 0x9a4137828e86ff 0x16762a78b868aff) (w 0x9d22cfc4e51b1d 0x9d600d882b0d16 0x6c13a869d0b39 0x1fe22cec82b05a6))) (q (q (w 0x21c42ce85a980d6 0x1864274859f0f86 0x2104415888d06fe 0x16ae2a783028b3b) (w 0x70c5fb82670529 0x182e1bc89ae8be3 0x6c13a869d0b55 0xdfc30c859f1082)) (q (w 0x178c5d242759056 0x21044158275059a 0x21c42d4837f0b3a 0xdfc30c84e90f86) (w 0x101449542758ac2 0x16760cc850c8ac3 0x1f42cfc2a31995 0x17dc2f28c788b57))))) (q (q (q (q (w 0x6c42a82ab0a26 0x1e0c0b8875f02c2 0x9d41bf87c302da 0xac2cf460f9082) (w 0x183c26784d3067e 0x5b43d1875f0f06 0x21543e1816702e2 0x5841bf88410036)) (q (w 0x59c3e1427584ea 0xd4103863686ff 0x181c05d80bf0756 0x1cf451c8143057a) (w 0x1bbc32c864d0c62 0xd608682d70dee 0x2fe13a85051595 0x1f421d5c05f107d))) (q (q (w 0x1740ad450580ba 0x183e0f48b4c8b3f 0x48631086450241 0x1e82310c06b10fd) (w 0xb9c163462b80d6 0x191602f88748c6f 0x19c6328873d1b01 0x17461384ed0ec1)) (q (w 0x13ec22e88d48ceb 0x116457046859482 0x1294346c68508ae 0x41c0958c370d1f) (w 0x96c31b46bf88aa 0x1edc40f86bf0c6f 0x24fc0b085ed0bd2 0x1b065fb815a8d7f)))) (q (q (w 0x1b0e2f48a650df1 0xaac4be86c584c2 0x147450886c28e6b 0xa4414780d7175e) (w 0xaac4be81270e6a 0x1afe35f8735971a 0x1fe637a8d090d85 0x207a46ac2611921)) (w 0x57a479c5ed0bd2 0x1a1416e84590ce2 0x11542f68c370f2e 0x11f3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,14794586003383372562438),(13,117660227911766),(16,14942159963120948469778),(20,7416311777694326096007),(25,12953551008),(26,480499473145944359174848778923432426545168),(29,792376528217830102324822147098),(31,18777313061998336828591735116642123802),(38,1139544860975972509),(39,12953551024),(42,76472675504782428916056208),(54,139104530342072),(56,15237280853301016084503),(61,139104530170013),(67,8302034753247082307778),(73,9298167937126775603286),(77,127242468005662085500534803),(85,16617155289764583561958757454873444358),(86,16616891588724640494861850376637980693),(88,64383048328715367900954771),(89,990894733097410707),(95,963872585577373782),(102,2028404386283632045547957453545478),(114,117659959230615),(115,1094492920844198035),(128,11584825526706189361181),(144,1825580289944514897476308764278790),(152,914332989407846546),(154,119859250954395),(155,1013426478418354370),(173,1425454),(196,123158188392481),(199,20771215915279992755492794126762762269),(213,163425616307353245215308726278),(215,23757471843),(220,1819509227992186914),(222,14020088509750865256508),(223,91284746309640615218200616),(228,8781668101465398689926),(229,37781330205429361757511722),(241,35559384453395444274871632576056328223),(242,10994520702001000833034),(243,963823652343128097),(248,1094504467595215022),(249,131406874632330),(250,8191318186330660544543),(256,963849490866233375),(260,1139544312495554748),(263,139104530333884),(267,1071953480082833451),(273,117570471193471488694116358),(274,14905419607257471377442),(275,13578424996242584346664),(289,13577366650333239771184),(296,282270278225568409042769109002),(298,101167351906451),(302,869298093920854161),(306,1099011912359174291),(314,117660630597718),(317,963870386016665623),(320,1999001),(322,133056477839526),(324,8458542304514273450104985848602655),(335,30225248662408704074989592),(364,136123914217848281091900132054675910377478),(382,123315045737123898500644930),(388,1094498417932353582),(389,94907466065759236446699543),(409,14499591248083033849922),(410,1135039612953829577),(417,16617114724944771795730637837180223498),(418,309519165813032273038830600224),(419,1468216364308684806),(420,1468220762355195910),(425,968388282987135111),(428,963883583378350214),(436,111225787599529900205940815),(437,8781708649257690808459),(442,111612712575115),(443,4237620762786894641120604019055049312187973658),(445,130855911104678),(446,16309428425),(447,963817603619627037),(448,262466865186225991416331452422),(449,827043686533867342118183862342),(451,63145348290970494991996903881989120026),(457,104576031414278396255363103),(458,71032730812578761746538634),(459,1053955576194228362),(460,1053962173263995018),(462,14020354227077420752956),(468,20771479611373918284407259527203119136),(469,927847080649809937),(471,121510196502728),(472,16309428408),(477,15771516958),(483,114363102478534),(484,1085495067438088337),(494,8265069165717538734161),(502,1085484072456282306),(505,134156727763091),(510,2332724719933924086383570313297926),(513,8929224050653896777929),(515,1085498365570318481),(522,1085484072456175761),(524,2028466291749516060052333485178886),(526,12470512451469814947858),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(543,7674638254519522304135),(553,9003002017000365203609),(567,122060220686486),(573,11585037196439035723823),(576,102816686727318),(609,1139532216458084546),(611,76472749431397803013767362),(619,1139532215182966941),(622,13490380953),(623,1135030266232520860),(624,309519165923789311318398599185),(640,2535581007247682056356713288040480),(642,138546786983953),(644,1071980970021085319),(647,3732416480631746550397719739105311),(651,999917329071677587),(653,16242262243),(654,124804368777350),(661,139104597278907),(673,197919140020264),(675,66497856761726133561598092),(677,819738705199775883),(679,130854166061105),(685,27808651491857247890653210),(686,71939757259224254481219755),(687,309514329630174497402702397472),(688,9335065932723253690513),(689,8892402629445827535018),(691,13577312602189237706800),(697,111234162421339913628229664),(699,2271899778577775247328590166507581),(700,2515288693821595332952751874785324),(701,139104328958140),(702,8966135553199758000274),(703,12685074598),(706,9298244511517399384240),(707,128107333386434),(710,16980517047),(718,1013431976714248337),(719,11677196305),(723,936828446482432033),(724,963865983540912159),(725,63173126380420457586434193),(726,16175169712),(734,1990839),(738,16309174459),(745,204517015437396),(759,213862662717494),(760,12282355862),(773,109411771653779054783848495),(775,846779546028187787),(781,14351864145614343323654),(782,37783101309053563100954672),(783,14499438098204019736582),(784,1135020364116910111),(785,1747451633954258978),(786,14942159955973048975366),(787,15089733908562725388294),(788,1842027226129039394),(789,927827288299659292),(790,3023169),(791,3514655),(792,3547451),(793,1288114707726852118),(794,117653516181551),(795,133603213418650),(796,117661569302575),(797,1787984030600593442),(799,11621863147636018077725),(800,3449113),(801,3547417),(802,1008919572671356945),(804,3416349),(805,3514653),(806,3547421),(807,3023135),(811,783706608773414958),(812,3547423),(813,1805998429110075426),(814,14315123807345938333762),(815,215511930159158),(816,222108999925814),(817,224308023181366),(818,16980533432),(819,6125535304632931208008994249834530),(820,10883876259756947619846),(821,3350823),(822,18777373921608059924081185397051629602),(823,122060220735638),(824,1292634256514449468),(825,3350827),(826,1004381887781003295),(827,1445681871819456550),(829,3481903),(830,3547439),(831,34458075451054093767082002),(832,101167351906343),(833,47690395093958506553139019626842423322),(834,240188176272918695814698885146),(835,1292586425543950368),(836,1990840),(837,3383611),(838,29319845736439717038383130),(839,37782510941182858356842522),(841,309519165923766777377276010522),(844,3350845),(845,80273610948675),(851,3547457),(852,3187015),(853,64684431138816591129526358),(854,3219811),(855,129205167055014),(856,14942313105852063088706),(857,15052993570294320398402),(858,3219787),(860,3318087),(862,1288112508703596570),(863,76169226443171067316674647),(864,101167351906350),(865,73146801312747044432068695),(866,463045192032749055187742703703),(867,37783211921949166198521888),(869,3481935),(870,2974031),(873,282280555275775397087943393298),(875,3383639),(876,3449175),(879,80273610948709),(880,12802603372845937917984),(881,2842911),(883,3514715),(885,129204361674891),(889,3023201),(890,80273610948638),(892,1089951383434608754),(893,1080944184179867760),(896,106115422724249),(900,2974017),(901,3416427),(902,7822338328239730204809),(907,702641815480746012),(910,1139544862318485724),(911,32342381650910976496230442),(912,1099011914909311159),(916,35365286531782854316458018),(917,1053922586415644778),(918,657604719695413264),(919,26296350451642499535708185),(920,1013431975909368011),(921,2842959),(922,842273746169569367),(923,11585118278274758623261),(924,11806208973589243494429),(926,3416445),(927,1873533183140954144),(931,3383659),(936,1094498419207758029),(970,9003105606939157643476),(986,8191340771957957787802),(1001,940939013525403965817992208413),(1015,1094498968963268755),(1018,133606435119305),(1019,106115489857689),(1020,463045192032631957748603084830),(1022,1103505068974784608),(1023,37783101313559912312864800),(1024,12765561280206010048535),(1025,1094478076094898330),(1027,1661881594719895584),(1071,127558517186767),(1115,133605361377478),(1116,13429788191944845393964),(1117,8855301942176215605295),(1118,12322934001327489499206),(1119,1071978770998051017),(1120,3383583),(1121,2629919),(1122,1445673074652561430),(1123,37782510927659966457446429),(1124,10551947470165694996502),(1125,34156139369260888915304480),(1126,1292568830941724704),(1127,8264979067335235330075),(1128,3383599),(1129,12986944725439260139551),(1130,842273747645423646),(1131,1080943081916342302),(1132,247613398103517356856353030178),(1133,100617260548153),(1134,8781650092016235274438),(1135,130853629116459),(1136,954878033860771985),(1137,7822351843989569159307),(1138,828762948495417479),(1139,11806425149669892284448),(1140,8855139778499468304443),(1141,828762948696744083),(1142,101167352135703),(1143,8855364996965891448886),(1144,73449401725068866288173190),(1145,16241836119),(1146,2629947),(1147,309514328670813196232205615135),(1148,2431031704704993002655837771640969526816006170),(1149,1071984269831102639),(1150,139104530088114),(1151,851266649557827642),(1152,3121505),(1153,963850593868234838),(1154,3514721),(1155,2892097),(1156,1445708812874547232),(1157,29319845686888028321480733),(1158,3121473),(1159,707150362641645626),(1160,3383643),(1161,2892123),(1163,3416379),(1164,2580767),(1165,981864992377716826),(1166,3121499),(1167,1134987379708313724),(1168,864771402066083904),(1169,1008886590141939808),(1170,837749804301860922),(1172,118211460325578),(1173,1139534415615557826),(1174,29319845722916825407553568),(1175,129207851728951),(1176,107214867234971),(1177,122060556427459),(1178,1414228693312036890),(1179,105565330792512),(1180,117660630564928),(1181,14362787870),(1182,819735405792378934),(1183,138550679928919),(1184,100617260753046),(1185,2892119),(1186,103366643826827),(1187,8781708627814328426662),(1188,133055269830720),(1189,14899863727),(1190,139104530219186),(1191,133606502391978),(1192,1843407),(1193,130854166069423),(1194,3383631),(1195,3416411),(1196,138554102481008),(1197,1071978771534971087),(1198,16980533480),(1199,128107466850390),(1200,1548472),(1201,12953518240),(1202,123708011634841),(1203,990912328639307915),(1204,130854166061226),(1205,8191291231261269811339),(1206,1134992872366907451),(1207,8929061886975671803965),(1208,2072808),(1209,15973507238),(1210,927821796849270862),(1211,8265123215508995563547),(1212,999917329071653011),(1213,7121285486749557317799),(1214,842274297670213779),(1215,3481969),(1216,1135030266030686301),(1217,1080987070167130256),(1218,8191322751511597211786),(1219,130853629116465),(1220,34156139382775536758947882),(1221,9335147005763554705602),(1222,14056981996249688064074),(1223,12550873242),(1225,19647258443769736931311642),(1226,2028448957264014187361744988487686),(1227,247607956756593337525648572422),(1228,8781650092566124880007),(1230,1445688469694529562),(1231,8781708647057862475915),(1232,1071985919098314891),(1233,129207314800838),(1234,1071985916481241263),(1235,123154966773807),(1236,3481963),(1237,32644945066126123295170586),(1238,16980443319),(1240,122060489121946),(1241,132506252443855),(1242,1139544860908855483),(1244,1080959577744744497),(1245,109412398870107956040917039),(1246,14020088508102268911676),(1247,1998953),(1248,1071980420332642505),(1249,1013428127551529110),(1250,1094495120404332698),(1251,13577366650333239574576),(1252,14430101706),(1253,1013431426891710658),(1254,7084252354570109820987),(1255,1071953480082743435),(1256,7084387452663326171179),(1257,8191349782455881629831),(1258,232),(1259,8781650092566124912779),(1261,309514329630138465305336471574),(1262,860217),(1263,1053945679448522926),(1264,999912930287337647),(1265,684627416971264024),(1266,12953452704),(1267,12953477280),(1268,16616688732438838669006218255830958086),(1269,8302034750498369962134),(1270,1085491219483205826),(1271,1094477526070509718),(1272,123709957972128),(1274,1094477526070542490),(1277,8781650092015765119115),(1278,1094477526070411414),(1279,1094496769940316310),(1280,133605831188693),(1281,12986944727638752886809),(1283,819750799357165599),(1284,1292586425544015904),(1285,29319845722898681519357974),(1286,999919527894032538),(1287,10551929440923711389721),(1288,1094498968359362743),(1289,27808651491856696322809878),(1290,4612208486017445355549),(1291,1292566082363932698),(1292,8633918497494601515146),(1293,70730351792736862400528588),(1294,1999037),(1295,11806479192865420607517),(1296,76473413581743948660539586),(1297,1135039612953796816),(1298,309519165923766794971811274812),(1299,73752592532275843088703636),(1300,13356005721448725102666),(1301,132507124760752),(1302,132506118127792),(1303,12986944727638752886807),(1304,8966203109941605433489),(1305,104576031414278396255133725),(1306,16443203754),(1307,29319698112917294823981078),(1308,10551803340134145040406),(1309,5756068777307792465944),(1310,12765709902292852490266),(1311,1990849),(1313,16309305554),(1314,16309305527),(1316,13577312604388730871887),(1318,1999049),(1320,72842392754699580916334624),(1321,1013431975908941969),(1322,10551785325185745502233),(1323,73450951463258936370118850),(1324,8892402623949276045510),(1325,122060220809351),(1326,16376062105),(1327,1999027),(1328,1053958323832209555),(1329,596759034633943281110413172768),(1330,101167351931015),(1331,1508768004824694864),(1332,8377184876669514799278993988771914),(1333,15200626076827052007456),(1334,13577312604388260962352),(1335,16309379282),(1336,1562802403186180128),(1337,10551929453568162258970),(1338,1507445),(1339,130307229204685),(1340,950360688727310483),(1341,1925342),(1342,71939757254709658328088714),(1343,16980541660),(1344,134156727894201),(1345,1990882),(1346,1990891),(1347,37783212016548400826384464),(1348,1032515441575152628765896966170),(1349,1999089),(1350,139104530301148),(1351,1855536378965262368),(1352,8560307185777238417582),(1354,11584965138294637936671),(1356,16980345019),(1357,130855172120675),(1358,12765561280205473407007),(1359,100615380738099),(1360,16376553682),(1361,4908892835657731691631724427624587),(1362,76473561182725834091962572),(1363,1071986469458690123),(1364,14430126287),(1365,16175169744),(1366,16309354680),(1367,96718234826095207838384153),(1368,101167352135815),(1369,16376144055),(1370,123709823836368),(1371,109411771653769707727052827),(1372,34156139261156903793066016),(1373,104576695564619044209549341),(1374,999917327058411603),(1376,6788964831208191524912),(1377,1914091971287842864),(1378,1818831),(1379,1745080),(1380,1974494),(1381,106115221422237),(1382,76171219038350535755956428),(1383,133605831139541),(1384,8377184878184582828580199610146858),(1385,4612172457219889520669),(1386,16309428437),(1387,1441249191900184608),(1388,129207314809039),(1389,282280554205729115229970071570),(1391,134156726722611),(1393,8966171565502290649262),(1394,10551947485558790660121),(1395,132506319511759),(1396,16376463417),(1397,19647258430245742634549270),(1398,1139544860908806301),(1400,1712329),(1402,1049456924771541142),(1403,1445724207648178236),(1404,13577366650333239771216),(1405,958521),(1406,15772426447),(1407,67103463572353292891824282),(1408,122060220793039),(1409,34155991687204313848217632),(1410,12765709898993713274909),(1411,139104396075228),(1412,122059751022727),(1413,29319845722916825407553565),(1414,100957333602311148436799560),(1415,15089945614032249954338),(1416,106115490046112),(1417,4317051569790144544834),(1418,134156727763133),(1419,11806353092076122865689),(1420,1878069771875745884),(1421,14020088509751939129436),(1422,122060219768903),(1423,122060220784721),(1424,8929224050653896802502),(1425,132506319511753),(1426,134702792401050),(1427,1558361475721682970),(1428,130857052070089),(1429,100617260572822),(1430,8892402627796627103889),(1431,9298253519816232632522),(1432,133606502392010),(1433,1139544311555875029),(1434,999917328065290393),(1436,15973703895),(1437,118211795673241),(1438,3874266655027114606626),(1439,122060220809417),(1440,8781668110263102259334),(1441,1950076232918056982),(1442,29319845722916825340444701),(1443,122060220317831),(1444,102816082509963),(1445,29319845686869884500394006),(1447,2072817),(1448,1135039063466533059),(1449,1089993170245837001),(1450,123709488152726),(1451,1094477526137757862),(1452,15975290227836303171606),(1453,995415927595483293),(1454,138554573168861),(1455,76171182144862937690120394),(1456,63140865383266934065693321275441217602),(1458,106115490046128),(1459,37782916796570231252451357),(1460,12282282134),(1461,1094496769671618707),(1462,15168299209),(1463,122060220588167),(1464,106115221397657),(1465,12953297049),(1467,241),(1468,201),(1469,13023964328122020233296),(1470,15570837657),(1471,11806479192865622130720),(1472,8597182655675776819350),(1473,1071980970021150855),(1474,105),(1475,11806479192865622065184),(1476,70126036465887136915595438),(1477,1794255),(1478,102816619405466),(1479,16980344989),(1480,14430109903),(1482,129207046365323),(1483,14430101651),(1484,134152700878999),(1485,15973703887),(1486,1067469673946742978),(1487,1589832797848731696),(1488,9298167905236373741599),(1489,71939388301819284595196098),(1491,1072111691360620170398830813226),(1492,2072760),(1493,139104530170044),(1494,1914131004286173232),(1495,116009685147786),(1496,130853696299143),(1497,999917328668999815),(1498,57128644878783260614418486),(1499,4612122915974116933661),(1500,1058448728716075162),(1501,873792346357121158),(1502,309514329630138468605683433504),(1503,1094505567106973866),(1504,14020088505352482938909),(1505,106390084321065885076029457),(1507,309519165923712737481087778833),(1508,927841582420713503),(1509,123615100291544634567647238),(1511,122407096840658888262115334),(1512,1013431425616593053),(1513,1139513521471725722),(1514,927841582420582417),(1515,1071984819653968047),(1516,132502896590993),(1518,15973671119),(1519,8781704123664878059658),(1520,1085498363825406097),(1521,1589821252104241226),(1522,29319845736440270149992480),(1523,9298086833846011830353),(1524,16309305531),(1525,8043694750228364476572),(1526,954876934147858626),(1527,702614870398582801),(1528,19647258443765338347929626),(1529,873796744135131270),(1530,133605831172311),(1531,101167352111254),(1532,67103463608387038451679386),(1533,65894168840314705865482287),(1534,11806208973588706598929),(1535,6789122481387425939603),(1536,67707557569739948162424879),(1537,124259244040358),(1538,8781636581217151762586),(1539,968390481809039554),(1540,8338896709048270700678),(1541,76473561110659443088392348),(1543,14430101654),(1545,1711436584052031545),(1546,9003020029747459407968),(1547,132507124908198),(1548,68010268703100948240924829),(1549,16376553698),(1551,1071985919098724522),(1552,131951059927119),(1553,102259883458577),(1554,9664323631),(1555,13825605679),(1556,13577312602188029493265),(1557,123151745409071),(1558,8264843975289668640829),(1559,1013423729169260689),(1560,927843788289327131),(1561,123159664394295),(1562,12987070831177165439005),(1563,119861130215514),(1564,138552827887740),(1565,123159665098848),(1566,13825851536),(1567,7600923311624432263215),(1568,113262583087151),(1569,11812593799),(1570,8929021365024385925136),(1571,133605830893746),(1572,129205167063215),(1573,932336392398241927),(1574,1094505567106941094),(1575,995415378779332754),(1576,1080977166776803345),(1577,1134992874514653275),(1578,113811266068650),(1580,8264979100320718872634),(1581,12322906976431257542726),(1582,70730351788228314701971594),(1583,16376193191),(1585,1135026963334570077),(1586,76170628670473785576784028),(1587,139104530301116),(1588,122059683872966),(1591,1058448728514551943),(1592,1135028616763613340),(1593,1053911039865626654),(1594,1139544862251368636),(1595,8191322758107861549202),(1596,1013426478418247825),(1597,1071953480082710663),(1598,8191345281055142944907),(1599,16443203723),(1600,117660160565278),(1601,12987016787981905813536),(1602,7416311777694326096017),(1603,16980476091),(1604,12214755358),(1605,16241836062),(1606,16980443356),(1607,12214525982),(1608,16241057822),(1609,981843547941068830),(1610,12765628834750780792858),(1612,8191345281055680061597),(1613,155186539079191546771280519075977541050402),(1615,13355929156955920621615),(1616,981853444753825822),(1617,120410953367702),(1618,16980533483),(1620,7600761199081552486428),(1621,106115154460838),(1622,15570837687),(1623,1080981022584717456),(1624,9298212923638247186507),(1625,7896134288640320413774),(1626,134702523932838),(1627,12282355882),(1628,8929233021562488823895),(1629,15772401839),(1630,114908629901446),(1631,58639839069350577686372486),(1632,1818799),(1633,109411071762566),(1634,134703866249410),(1635,123709756276893),(1636,109961297395849),(1637,828750302903738504),(1638,8458230325792717672424338740191258),(1639,927841588460568607),(1640,12987016787981637378080),(1641,87971467567240),(1642,37782916841612276182507549),(1643,106114684493969),(1644,309519165923789313519502458912),(1645,13356005721448725102634),(1646,869283245211238416),(1647,1099011915781652647),(1648,15570804920),(1649,6936696433977169379421),(1650,128658095661235),(1651,101167352135855),(1652,133603012305071),(1653,123159664549984),(1654,12765628834200420999194),(1655,13355924648408021327914),(1656,15101288623),(1657,981870491076845706),(1658,846779546229465235),(1659,968375087236792473),(1660,959382731724619954),(1661,15101190319),(1662,1094496769940316295),(1663,1012654900665982928595003260938),(1664,102816619511962),(1665,842273747042017419),(1666,129758144315562),(1667,1094478076094898346),(1668,1094477526137757831),(1669,842274297670189191),(1670,2292159898610742275262897157709858),(1671,8855306447427124600989),(1672,102816619552907),(1673,16980287672),(1674,15680241428791619756111),(1675,14027399352),(1676,6936818046012461760659),(1677,1058470170803429546),(1678,648580472037040158),(1679,698140964632444958),(1680,968375087236792467),(1682,14362239006),(1683,16308322334),(1684,7651278878),(1685,1013416031379914905),(1686,16376463553),(1687,139100771729562),(1689,1094495120404078731),(1690,8154447284910453022918),(1691,122609975640142),(1692,981870484633411611),(1693,16376537272),(1694,1085498367248089262),(1695,16980517048),(1696,139104530268344),(1697,8265123242997524987979),(1698,16980517057),(1699,132506319241390),(1701,963853886832238615),(1702,119858982183002),(1703,123157517066336),(1704,85768014356507),(1705,6862891406993494630427),(1706,963872585039691799),(1707,963870386016215063),(1708,1008885483583037465),(1709,102264245534767),(1710,117661569540174),(1711,133055269945422),(1712,133605361377430),(1713,1094495120404390089),(1714,119859855179931),(1716,1008919572671488031),(1717,123159127523375),(1718,11806425149670160719904),(1719,11806208974138932191257),(1720,117570950840342602533978122),(1721,7932973734145591230602),(1722,12416376971),(1723,134703195054263),(1724,8265145765942725566495),(1726,10588994098295986184221),(1727,16242098231),(1729,72543223887199210361200780),(1730,1990851),(1731,999917328870563987),(1732,117657408553007),(1733,212947450041573385342862573574),(1734,7895909093815544946774),(1736,8781704123664877830279),(1738,123708950970513),(1740,8302034748847827452049),(1741,7895909072372517560347),(1742,133055269748822),(1744,8302034738949941076113),(1745,1990897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56a48ac2dd0f41 0x1a4090492780d6 0x43c47c412180ca 0x23e63cb84b7102a) (w 0xc0c0e88231053d 0x320c37b86a7143e 0x13b44088a51103a 0x12dc3ea881911f2)) (q (w 0x5842f6879705ba 0x3ae15886bf01d6 0x207214fc4b70f21 0x3ac64748f98a8a) (w 0x17a43d740eb927e 0xb3416e8d07127f 0x116434288969323 0x2e414882610bd2))) (q (q (w 0x11c4c8867102be 0x41c27689810266 0x1c5c47289269323 0xa424cdc97d0f42) (w 0x19c40af80b90d8a 0x12dc08382ab12fa 0x13c4097899b05ba 0xaac4be84551322)) (q (w 0x2a24115873e8d8b 0x2944130815b0f9a 0x17a402387cf196e 0x41c27687c50266) (w 0x1fe239fc79105ba 0xa7c39f84f1025e 0x25f40b084550d8a 0x98449f46c58556)))) (q (q (q (w 0x1cfe16682dd058e 0x1fe61558961058d 0x43c0af84590d09 0x19c42f488970f9e) (w 0x13b44c0873f127e 0x1b142de82ab02c2 0x1b1603587908d0b 0x21f449381e912d1)) (q (w 0x25f42f486c30f9e 0x1a162de86850556 0x1a142de85e91169 0x56a075c6bf01d6) (w 0x3ac49b46859882 0x17dc63f89208d7f 0xaac4be829101ae 0x1cfc13089488e7f))) (q (q (w 0x3ae07586bf08aa 0x3ac35fc5ed102d 0x191632287c68e7f 0x2a2458284171141) (w 0x227a49bc65112ae 0x1cd439f49699a76 0x26462f488a08e6b 0x26420d2c7350349)) (q (w 0x13b46b4473584c2 0x1cf44c086049337 0x248c32885d1025e 0x35c083815f0bee) (w 0x1cd414887f90172 0x1f1c155897d02c2 0x21140c587a705ba 0x1cfc07581a51146))))) (q (q (q (q (w 0x6962f68a0681d7 0x14e239fc26d0bed 0x1d2a29ccd3b0b86 0x1a2447947f980ba) (w 0xf643b449af8566 0x1daa4dbcc510eba 0xb8416349d98bd2 0x6345598c7f0266)) (q (w 0x26bc12982a712fa 0x1ac4bd815a831b 0x35c5598c7f12ea 0x13b41298291051e) (w 0x26bc153897d031a 0x25ee02f876a831b 0x63407549f390fa 0x27de0878a0a831b))) (q (q (w 0xb1c16280d71775 0xb843df88d50522 0x26bc153897d031a 0x151429c40eb81d6) (w 0x14e602f887c831b 0x21f246ac5ed0ea5 0x17b440e49af80d6 0x28162f6877693f3)) (q (w 0x282e3c0806b0ee1 0x17b4520cbc90f6d 0x355c0638770948f 0xa740dc40c788aa) (w 0x293e03587809497 0x2a4e43f806b0fa1 0xa0254bc05d0ed5 0x1743ab4abf8bc6)))) (q (q (q (w 0x3aa570c7bb15bb 0x1a32577c617157e 0x2cde2538af3821e 0x1b1a100c18b0401) (w 0x19c40af828314ea 0xb740878883094e 0xe941c04b4d8f46 0x13f403380630192)) (q (w 0x78c0af8a3d0286 0x23044888649120a 0xc0434e869f0d4a 0x129c3ef8b4d052e) (w 0x1e8c16e810f1106 0xe0631685a083c7 0x346068861f0c79 0x78c27782010f85))) (q (q (w 0x220442083bf02c2 0x80627787c309da 0xaac31ecd770bed 0x56c44682011026) (w 0x2afc2778aef10aa 0x27de25389f68403 0x29b25a6c06b0f99 0x2eb43514a6d8456)) (q (w 0x2d8e11583d90606 0x2dd615580d71a15 0x320a5c9c06b0de9 0x2eee5368ba58de6) (w 0x2f1664186f31491 0x16945e4c22b1881 0xf6464186f112fe 0x2e7c6414bcd969a)))))) (q (q (q (q (q (w 0xde451e4b9f87b2 0x3036141815e97b7 0x1e8416e86c70ce2 0x21fc3e08811107e) (w 0x307627586389823 0x31463b684a50ec1 0x315e0ad8201184d 0x1f043d0810f1821)) (q (w 0xb743384c119a6e 0x2f362a28bcc98c3 0x22ca635cca10fa1 0x2252636c7ad05ba) (w 0x239a64bc7ad021e 0x2c9264ecc83120e 0x17446084b2585ce 0x1872608c2b10bee))) (q (q (w 0x1f343e583d90456 0x17ac3e78a51150a 0x1f443db879105ba 0x17ec2a08bcc9943) (w 0x13c44c08c110562 0x315c0c58d6b183a 0x56c577820102c2 0x12d425886b2979b)) (q (w 0x12d655f8bcc8963 0xa4c59d843515e9 0x33dc06d85fb04c2 0x80431c4af589d6) (w 0x25f457a8aef02b6 0x1a32100c4b50556 0x17b440444b5823e 0x2bbe02e8c508c73)))) (q (q (q (w 0x8040d2c1a504e9 0x2bd61008275191e 0x129c59dc5ed0f2d 0x13b431c8c37096a) (w 0x323c5e6c2750d7e 0x9d40b08af50316 0x1ac3dc4af58402 0x1f3260ec8291823)) (q (w 0x291c0ad4c57969e 0x2bd6100827515ea 0x1a32647c05d0ea9 0x20a2653c11f094e) (w 0x13b46204d0b80d6 0x8046ad815a9a47 0x352657987989a63 0x20b462ccc5915e5))) (q (q (w 0x1e6413a816109da 0x3046608815a9ab7 0x62c3dc8d5b1a15 0x34c6100815b1a62) (w 0x17433a8c510969 0x27626adc4ed02b6 0x276628782cd1756 0x26e42f4806d0ed5)) (q (w 0x19d425a849f13b2 0xaac0ad816100ba 0x80413a81611ab6 0x28e2036cd3115ea) (w 0x23b6338824911da 0x215c3d28899031e 0x25b425a88910fc2 0xc2c51c49b99302))))) (q (q (q (q (w 0xc0c34e88c10d16 0x2766086830b85a2 0x8ac5fd8a2d1129 0x2764276815b043e) (w 0x24fa4ecc4ed0f4a 0x2fee28782cd1756 0x8ac3d683fb1459 0x127c2538bfb043e)) (q (w 0x26e44ecc9d9096a 0x584276806d0316 0xaac100827502b6 0x28e2036cd3115ea) (w 0x230448284b7145e 0x1a74352887f0f42 0x28be4b6830300d6 0x1e8443d84b714c5))) (q (q (w 0x8ac035861710fe 0x1b461e4a2f945e 0x1e84618830a97f7 0x21f2185c06b0556) (w 0x21442f48d679462 0x8ac10f806b10f6 0x2fec0c5830b8616 0x9d40ad816100da)) (q (w 0x1b66988af50402 0x2a143e683a90f95 0x31ac2f487cf14c6 0x1f243de86170fa2) (w 0x19946484bfb89da 0x2fee0b08bfb1af7 0x12dc5b18a630f99 0x25b43c887c10fa2)))) (q (q (q (w 0x58430b8c270316 0x4543d04d818556 0x35ec6c04d8f90e6 0x34c403682ab17f6) (w 0x8040ad827515ea 0x8ac516889e80db 0x28b6287821f1802 0xaac0b088a305a6)) (q (w 0x56c55f84ed111e 0x804036882f15ea 0x1f1c036815b1ad2 0xaac69f406d80da) (w 0x62c653879a95eb 0x584276884315ba 0x211413a815b1882 0x1eec100806d1046))) (q (q (w 0x13bc61e406d80da 0x83415e4add80da 0x2fee35286910606 0x110c04583a50155) (w 0x50c46484fd09f6 0x192c31789050282 0x1e8416884a717f6 0x1f7443b8d371b1e)) (q (w 0x19c0358063109e 0x58468584eb09de 0x1b4277820102b6 0x56c6b48add0316) (w 0x315a045c06d09de 0x35443db8ca1007e 0x1f143c884a705a2 0x17ec2a287cc807f))))))) (q (q (q (q (q (q (w 0x13ac01f82ab16c6 0x1e4416884ef0f82 0x1f1c3dc8add0316 0x8040ad81610116) (w 0x1b42778c4100da 0x15142fd403f82b6 0x15f44a2851c80db 0x1d7a045c2611a12)) (q (w 0x56c055c05d11aa 0x94c4a286c28403 0x22c1d2c2ab12fa 0xb9c3af82ab12fa) (w 0x13b40ad820100ba 0x1d2a100c15b184e 0x167c3af8761166e 0x804613817509da))) (q (q (w 0xe8c2bb420182b6 0x14da1d1c6010c0a 0x360a221c325063e 0x175c19f83ef00a6) (w 0x2d4428c8c1b16da 0x13b461b45778c2e 0x106620c845e8b3f 0xf8c1ef86d7068e)) (q (w 0x129427d85010dda 0x19741ef87fe8c97 0x1aec325847308e2 0x4642b5861b0c4e) (w 0x12942bb868d1036 0x20343ea88190bfa 0x166c0ad806300ce 0x2084175820e8c97)))) (q (q (q (w 0x56c2cd822b0c96 0x23cc2f6859f02ea 0x1b0e12d89de8c97 0x185c69e851905ce) (w 0x2ed45d588208fff 0x207256ec49f094a 0x1a340ae87ff0c96 0x167c2f688f315ba)) (q (w 0x2c942fb459f82ea 0x1a0c0af464b8562 0x15dc44388130bd6 0x239c14b8665111a) (w 0x5d40af88c10d3a 0x1ffc44484ed1102 0x56c6bf864b020e 0x15dc44346839026))) (q (q (w 0x13b444085fd06ee 0x15241b843778ffe 0xbac5d584d707ea 0x1cf44828377111a) (w 0x1a7434f86a51222 0xd54341828311ce 0x49c0918903004a 0x1ffc444864b020e)) (q (w 0x5d40ad8d7f0bd6 0xd562cf881310aa 0x30dc3cb8add15e5 0x13b40ba85ed11e6) (w 0xdc601f820106aa 0x204c0f18abf1119 0xfc1aa83711102 0x13b4100817502b6))))) (q (q (q (q (w 0x8062f6881083c7 0x22a0f1c1e310e2 0xe92045c97d05ce 0xaac045c08b05ce) (w 0x49c325435589da 0xd545ba890306e3 0x17d21aac2ab12fa 0x15f41928d770a52)) (q (w 0x1eba1bbc26116ae 0xddc2f4889715e6 0x318c155897d02ea 0xdde27681e306aa) (w 0x31840af80b90901 0x22043d1888d021e 0x13b40ba8c6306ee 0x2afc0f183550556))) (q (q (w 0x35c0e38c4a86ab 0x49c3554377804a 0x140038132874b 0x15de1298d2e800f) (w 0x25d22cfc12b1719 0x18f22fac12f025a 0xa8c1aa81e310a2 0x20820f1c92703c6)) (q (w 0xd562f68c370d1e 0x334c0158cc50bed 0x1a0e08f88088c97 0xd562f68c3706aa) (w 0x78c13a817509da 0x1a3e0f182750402 0xbcc32584d90c21 0x20a355c2b10bc6)))) (q (q (q (w 0x290c47947ff8056 0x69256ec3250646 0x1a3c13a8add0d56 0x5620d2c1e3007e) (w 0x2d40a8468f84ee 0x56c03581a495bb 0x56c6ad8c8e834b 0x28c4754af382ea)) (q (w 0x225c4ed88b491d7 0x3fc05c85e9106e 0xfd419f80b70bae 0x360c1f785f707a2) (w 0x34ea592c4ed02ea 0x192c2b18a230d1e 0x2bcc59283fb016a 0x23ac09c80470082))) (q (q (w 0x9d401f86171aca 0x13b40d282ab03c6 0x1a3e25284b48ac7 0x3c48f891b124a) (w 0x23ae0ba8009001a 0x360a325c2ab0c95 0x14c56e83b91556 0x23ac579864b07de)) (q (w 0x9d401f84ed0ac6 0x5422b1c1a503c6 0x192a475c4c5016e 0x2d407d464b90a2) (w 0x4944ba80d7004a 0x13240298add0252 0x158c2788c3d0c96 0x3ee0d282ab007e)))))) (q (q (q (q (q (w 0x17dc2f084dd067d 0x17439645638556 0x192e004800d001e 0x136405a82f300a9) (w 0x54a02ac64b0ac6 0x127c05a864b85e6 0x3594492891b096a 0x1aac004800d001e)) (q (w 0x5d40ad84ed00aa 0x21443558c2680ab 0x56c01f80fb00aa 0x1ac0d281e304ea) (w 0x5d45e6405582b6 0x80207dc1e300aa 0x56c07d81a580d6 0x20b207dc1e304ea))) (q (q (w 0x26e463181751a92 0x28bc41446ab82ea 0x1aac276892702ea 0x1d2a355c2ab02b6) (w 0x323c02e8761194e 0x246e276817502b6 0x5d44168c590f31 0x56c276891b13b2)) (q (w 0x56a48dc2ab02ea 0x246c61e830b1a16 0x56c02a80fb0d56 0x1560f1827502ea) (w 0x21f407dc2970d11 0x78e27788110bd6 0x21e4185c51917d1 0x213c1ef8b610ad6)))) (q (q (q (w 0xd861b0887d10ee 0x13f41b08da310f5 0x1a9439e890509f6 0x21f40f183050d3e) (w 0x5d443f84a50bd6 0x2afc27788111a6e 0x2afc43f41e380aa 0x21442f58d6686c3)) (q (w 0x8ac114887b0eba 0x56c40881e3043e 0x3fa0f1c05509de 0x36c155829104d6) (w 0x1ac02a803f03c6 0x1ac69b403f82b6 0x1cfc67b41e382b6 0xb4c1b046ab8556))) (q (q (w 0x84112830286c3 0x232403880c90d3a 0x47c0ba8bfb0c5e 0x1f7443b881106c2) (w 0x13bc0ad8829109e 0x245c34e803a80e3 0x1c201dc6511182 0x15401f81e300d6)) (q (w 0xfe02a86ab02b6 0x299413089451245 0x1564be85e91142 0x30ea038c99b02b5) (w 0xaac02a41e3807e 0xfc44182cd03c6 0xaac045888280ab 0x2e449b815e8117))))) (q (q (q (q (w 0x228c4c087350522 0x25dc3d3888f0556 0x8943328990844b 0xaac02a88830116) (w 0xfc03881e3007e 0x12a41b18b1280ab 0x168430185a30956 0xdc449140718c0e)) (q (w 0x78c155897d16ea 0xfc02a81670f4e 0x2514558801080ab 0xb4c1558a2c8117) (w 0x1842112c4ed111e 0x21742b184d90ffa 0x1d1403843619146 0x7842b58ba70e46))) (q (q (w 0x2912038c22b05a6 0x1ff469d43718a32 0x1c6038889f0953 0x17a44508371113a) (w 0x220c42d815b0556 0x78c1b084ed111e 0xd8601f8055105e 0x143a255c03f1865)) (q (w 0xaac57a889f0456 0xb44276888f02b6 0x228c3d38167105e 0x59c2558817044a) (w 0x20bc0ad83610f4e 0x228a112c03f00aa 0xaac417885b00e2 0x22841b8889d05e6)))) (q (q (q (w 0x223c441815b0bd2 0x89401f805509da 0x8ac4b4407183c6 0xaac450850f0baa) (w 0x1e9c17a81670bd2 0x89416681e300e2 0x220c0ad84ed111e 0x15601f8055105e)) (q (w 0x35a2038c2ab00d9 0x15601f815b00aa 0x78e155825319ed 0x56c01f8d7900a9) (w 0x15627687c4807f 0xfc49d42258f82 0x22c13087ce85eb 0x25f43e187bf0bd2))) (q (q (w 0x34c37a408b8556 0x1ee401f808a86c3 0x2a1a045c03f05ea 0x17443e6856b07b2) (w 0x17ec2fb85410a8a 0x1f4415884ef0f82 0x1f2c55f84eb18d6 0xeee2f583ba8957)) (q (w 0xff624383fd0909 0x121e3db83bb0955 0x22c24381e30f71 0xac4344408b807e) (w 0x12ae12d82c6890f 0x21ea26cc5450b09 0x320a2b1c8790ad6 0xba46504735920e)))))))) (q (q (q (q (q (q (q (w 0xb9c3c88181094e 0x13ac3dc87c10f8a 0xfc0ad82f509de 0x15ac56042f58116) (w 0x60452887cd0456 0x1f2c1738791053e 0x32042f487cf150a 0x241e16687c30fa2)) (q (w 0x241a48dc93f0f45 0xfc174815b03c6 0xfc3dc82f50116 0x229443288d88117) (w 0x129444941e38fce 0x1c43e642f5915e 0xfc0ad822b1276 0x241e640866491b3))) (q (q (w 0x271a492cc8100d9 0x1f344de83a909ee 0x2e9c3918745124a 0x78448387d105a6) (w 0x32043e78a850f96 0x23643de87c91276 0xfc0ad82750bd2 0x1d3227bc08b056a)) (q (w 0x8ac11487cd1462 0x2afc3e881cb043e 0x17ac3e587cf03c2 0x1aac3df87b70776) (w 0xfc0ad808b09ee 0x310201fc03f0f8e 0x1a12045c84109de 0x13bc49c44f7807e)))) (q (q (q (w 0x1e6a27bc03f09ee 0x78454a468582d2 0x241e0b489f691b3 0x1aac15586891291) (w 0x28ca01fc03f09ee 0x1b3451444f7894e 0x249648e86008d9b 0x1f2a49bc197184d)) (q (w 0x1ac3e2493f80d6 0x25de31a84eb12d3 0x1d8a4c8c06b1915 0x24fc43c46458c8a) (w 0x25a64b488729337 0xfa4dccd45007d 0x5cc3a549d985de 0xbbc63a4a2d82d2))) (q (q (w 0x28c65a6887a945f 0x30f2519cd1d0f99 0x9dc2e54a958482 0x118407f4add84d2) (w 0x2bd6608882895e7 0x22aa592cba10fa1 0x1fda59bc83503c2 0x2fbc3a64b4d85c2)) (q (w 0x146456e4a2d945a 0xfa5a8c01b11e6 0x5a451c4b6392c6 0xeee1dd87b696db) (w 0xfc0ad893716c5 0x1db402f87d0926f 0xfc156893696c7 0xc340cb8244926f))))) (q (q (q (q (w 0x5943d34245861e 0x2e865428c9096eb 0x366c4154bb58f86 0x17d45c98656979b) (w 0x2e4e55882c7128a 0x1db25f7c2771a75 0xd5449d45058a0a 0xfc1898c0182c2)) (q (w 0x24dc27684ef0036 0x269c01f8d450566 0xc4e01f815b19ae 0xfc189830717dd) (w 0x1e446a88692860f 0xc4e02a87cb0f72 0x2c9418981691675 0x13b44c084ef0036))) (q (q (w 0xc4e18987d0934f 0x26044fc89a706aa 0x13bc00d82ef05da 0x56c18386bf09da) (w 0x24dc277801b007e 0xacc33288f2860f 0x24dc277801b007e 0x6c60087f686ab)) (q (w 0x269e35f84ed09de 0x6c01f830706aa 0x1f1a183c93709de 0xacc12249f980ba) (w 0x2d42122c03f13b2 0xc1e49b830709de 0xc1c27789a70035 0xc1e01f893706aa)))) (q (q (q (w 0x3622122c9b90489 0x185c187819701d6 0x13bc1aac2e10566 0xc1c01f815b126e) (w 0x23cc6ce4307848a 0xb1c4a2813291e7 0x269e25a8d488267 0x1b2075c0eb1699)) (q (w 0x26e601f8307054e 0x13b46358ba10625 0xa9c5b884ef0f86 0x1f0c4dc80eb0f9a) (w 0xc1c49b84ef0c2e 0x258a075c245007e 0xfc18382a702c2 0x63c16b88ec8627))) (q (q (w 0x22443f0885711db 0x26e641687a51132 0x214c44288ed1055 0x269c3d1888d0fbe) (w 0x3ac15383131372 0x13bc1838b731302 0x24dc2768245007e 0x24dc277824506aa)) (q (w 0x65c4b140eb807e 0x1f1c153805d0ec6 0xfc0ad80eb060e 0x5d40b7877a807f) (w 0x5d40c3877081d7 0x208c47f8802848b 0xa9e34684b5020e 0x2524153849f00f5)))))) (q (q (q (q (q (w 0x11d44fb879b0bfa 0x1dec07588410186 0x82c01f88430f76 0xa9e27784ed09e6) (w 0xa42183c2a91751 0x94c163894519e6 0x5bc0b4876e8627 0x1dc40bd879086ab)) (q (w 0x9040d0417b86aa 0xa9a1aac30f061a 0x33d45c942a7860e 0x309a346c2530522) (w 0x1f7e150830f0322 0x3102476c2a51751 0x20a2153c2a7060e 0x21c2415c82b09de))) (q (q (w 0x24de4bb88ff9a6e 0x26042758d8d1119 0x13bc440497789e6 0x283a49bc93709da) (w 0x21fa4ecc7811862 0x1d22592c7a1096e 0x323c08f805d141e 0x63427087cc969b)) (q (w 0x78410881bb051e 0x17a43e78a850f96 0x1dc43dc874d08ea 0x13bc6c48b4d0fa2) (w 0x1bdc33e8659184e 0x13cc105803f0c2e 0x1514656418d843e 0x13ec5778c6a89c3)))) (q (q (q (w 0x2f0c3a44aef88fa 0x11d4270878b0f1e 0x309c2778d8915de 0x13cc105803f031a) (w 0x1f7c33a8054831b 0xc3c0b08191031a 0x1eb20c6c2a1061a 0x2c92270c8b3096e)) (q (w 0x32ca33ac4fb00d6 0x82c01f867500d6 0x320a33ac45509e6 0x1f443e087cd053e) (w 0x1f7c33a89368fbf 0x260450188808ceb 0x19d427684ef0f0a 0x19d6279820b007e))) (q (q (w 0x280e32c806b13b1 0x15a44cd81f10f9d 0xf642d185010bd2 0x1f043e6829f08ea) (w 0xfc50187d10ee2 0x7c610f84f30416 0x13b402a89811371 0x1bc44bf893703e2)) (q (w 0x15627986750dee 0x21fc16b86711191 0x1f7c0358c1d0f42 0x11d43b841f198a6) (w 0x284c3e14671934e 0xf1c1b986711056 0x2e40f883bf09de 0x9b414782910a5e))))) (q (q (q (q (w 0xfc27d8cad1566 0x7c662984f30416 0x1e8443f87dd0069 0x33343c8403580d6) (w 0x121418d80350fa2 0x314c5058c1d1aa2 0xd637689110dde 0x22343d18bcd1999)) (q (w 0x19c662989a71056 0x1ee43c88d511999 0xefc27786710fa2 0x314c0f886ef006a) (w 0x684037807f00aa 0xc340b0818d06aa 0x82c01f82a1061e 0x1a34189403589e6))) (q (q (w 0x64418940558322 0x1e3c23a888c80ff 0x82c02a830e831b 0x2ac40714055984e) (w 0x2e3412981230522 0x13cc105803f0342 0x15427684ef00fe 0xd601a82a1061e)) (q (w 0xd402ac2771565 0x1fe0358872806b 0x6160b981850ee1 0x6143a6816f0e91) (w 0x6862b1887e830b 0x181a0f8c5191065 0x3102189c87f0ac6 0x283a1aac2a7006a)))) (q (q (q (w 0x24c08f84a51412 0xd5427684ef1086 0x3ac411877b109a 0xfc15380350f76) (w 0x20fa049c4f30416 0x2104277835580d6 0x1eec3bd809308ea 0x82c01f82a7006a)) (q (w 0x167c3cd409389e6 0x167e25284b71086 0x1e6c32c86331719 0x30c27d89f70dee) (w 0x348c421808b08ea 0x3ac3bd884d0b3e 0xfc15380350f76 0xd604984f30416))) (q (q (w 0x25a2045c191017d 0x32b2049cc1d1192 0x2aca05fccab0a5a 0x186405f82a784da) (w 0x2d94687830e817f 0xbdc01a80be8a5b 0x20e408f8898817f 0x1d8408f87548b3f)) (q (w 0x1472338c15f00ba 0x4233ac0dd01be 0x22ba346c3210722 0x1f2a3efc83903c2) (w 0x354415d482b94f6 0x25a65628c26926f 0x1e9212ac0d304a9 0x2c424cdca391192))))))) (q (q (q (q (q (q (w 0xe3c00849a785c2 0x12dc65449b98642 0x11d444449f797ce 0x26f444a4a038f16) (w 0x282e2b58b669413 0x22ea509c4eb19f9 0x163c5df48bb8416 0x31e13e80c695df)) (q (w 0x23ea045c08b04e9 0x162420348fb8b2e 0x27e04f8cf4880f 0x2cf24a9c59712a5) (w 0x14842bc451f8a3e 0x2cf60c58da08af3 0x63a57fc9b115fd 0x6cc113418f82d2))) (q (q (w 0x6b60d689e8844f 0x231a2edc5db1549 0x162453148c78302 0x298e2b5889c93d3) (w 0x1722552c0c31471 0x32443e14b4d8646 0x1ec608a87b096a3 0x1dc25b8c16b0e95)) (q (w 0x58c3d64a3b9476 0x58c5b84b938f9a 0x4543494b719476 0x2e862cb815a8d27) (w 0x2a943d64bbf8c32 0x56a5e6c78b0f9a 0x2dd43e34bef92a6 0x20d25baca2d0ec6)))) (q (q (q (w 0x1e2a5e6c889179a 0x6746134b939726 0x30460b187a69803 0x125260dc19d1841) (w 0xb5c0804c21884e 0x1f1425686929867 0x1a4e3dc87cb0f22 0x11be23789eb18f1)) (q (w 0x56a349c6930f99 0x2cfc19f49eb92d2 0x29661a88a58967f 0x28ec3c881770e99) (w 0x27643e0417796e2 0x28ee02f875493b3 0x1dc45b8c05f0e91 0x320c4898c949877))) (q (q (w 0x1f12625c115094e 0x3482629cd511a72 0x84c1624c5984be 0xa3a109c253051e) (w 0x318e0e18c6184a6 0x31d607582450f75 0x1de25e4cbc90421 0x151a647c823030e)) (q (w 0x4a457f454780a2 0x32861ec8c5a9923 0xc0a30ac5690c29 0x201c2d246778cee) (w 0x329e31688e6900f 0x2bc01584d70c95 0x1a1634287ba8c97 0x53a1b5c1ed06d5))))) (q (q (q (q (w 0x5d43c84cad8316 0x1a163428ccd8302 0x334e41f81750f81 0x211c4218ced107d) (w 0x24840ba86f499af 0x1fbe13187ee99e7 0x29e267ac73318b5 0xfb41e64a79814e)) (q (w 0x343e16882bc99fb 0x26921e2c3ed0789 0x2942e749a5843e 0x32543e04d1d8146) (w 0x280426d4d218f96 0x245c16982889a47 0xc0454f82ba9a5f 0x11ea54fc6a50d22))) (q (q (w 0x16645ef4d318492 0x5b43c045998382 0x34f60f482ca9a6f 0x2a8e005812f1545) (w 0x119a69fc38b0929 0x126a6a4c323063e 0x300a6adc38f13ae 0xd445cb89850a3a)) (q (w 0x34fe69f8a1a9acb 0x20a26b3c22b0b41 0x35de3e087a11866 0x2aa25cacb950a35) (w 0x87c10b4d798842 0x2a8e1c78aa2842f 0x20a063c0c704f5 0x34d4285405780ae)))) (q (q (q (w 0x34d616e89bc84f7 0x301e45b8d49180d 0xbfa6bdc5e51515 0x41c15d4d818c5a) (w 0x3f413881029b07 0x33d667a8c949b13 0x22bc43f8c951131 0x1ec63d888989b1b)) (q (w 0x1214504ca091125 0x364e39e89571b1a 0x196a6cbc05f0e95 0x7e429186d503a2) (w 0x181421e841d170e 0x15ac66a441d8602 0x211c41f884d0dab 0x3356424879b1086))) (q (q (w 0x1f2c3c886d50f99 0x107236ac7c50f82 0x59c3a540998132 0x47c242441d82e2) (w 0x367646486e31b37 0x1f1a0e5c1e10395 0x6160c287871ab2 0x211a669ccd310e9)) (q (w 0x210a6acc89d02ea 0x47c67a4d9f82ea 0x19fe048867e99eb 0xaec0e882310506) (w 0x18c45c383011192 0xc4c3a286a70cb2 0x21cc41f811f05a6 0x36963e0887710f6)))))) (q (q (q (q (q (w 0xb4c54e891d1379 0x223c44e8d430f8e 0x1f126a1c845113e 0x35643e54d9f9b3e) (w 0x369e17680329ab3 0xc0a6d4c9111929 0x24345bf4dab85a2 0x33565e88cd49b5b)) (q (w 0x36be1bc8d510ab5 0x1e6c3bd81630f75 0x36ce0b6876e9b63 0x36d608a82d70ab5) (w 0x61c3c44db786f2 0xf642804db9908e 0x1ca2280c55f1092 0x1f9c452843d0ae2))) (q (q (w 0x26f40de860703a2 0x2ada21ec2d316fe 0x10f442489bd0ad6 0x32541bc84830a02) (w 0x1d1c48886f70d4e 0x13ec377873d0dda 0x210c1698a08887b 0x21fc6698da48a03)) (q (w 0x22541c987cc9413 0xde455b8c948727 0x20f255bc7471222 0x27b45114da582da) (w 0x139c5644dbb95aa 0xee450084e29b7b 0x36ba6dfca570a32 0x36be169893f03c2)))) (q (q (q (w 0x23166b780c11189 0x136a49ac9351511 0x36f451183b315aa 0x2a2601f86189447) (w 0x348a6b7cd9f111d 0xee652b85190772 0x1a7434f868b1269 0x348e14b8b7e926b)) (q (w 0x23d615d88f516fd 0x37066de83b91445 0x370e41f82d30625 0x316a6d7cdaf177d) (w 0x1cec23389550682 0xf6451289bd081e 0x371e20285109b8b 0x2e1c46481d10cfd))) (q (q (w 0x139c53d467f96fe 0x17ca6e5c3b91b93 0x161e26784d30b0e 0xaf414181fd0cfd) (w 0x266c50f81431aee 0x59c32c864d0c62 0x21dc6e187a10e8a 0xb4c6a886d5056a)) (q (w 0x335416989351b5e 0x127c6388dbf1aa2 0x19fe2738dc10b66 0x17ec29b85971711) (w 0x2cfc2a4834f0b82 0x14de269858717a2 0x139c33f86d5899e 0x33561b2851e8cff))))) (q (q (q (q (w 0x364c15e80990575 0x320c37b86ef0c62 0x1b4a04ccc831202 0x120c27e890187ae) (w 0x1a743528911120a 0x2e1c0e887289aef 0x10f42208d7716fe 0x18142b7857106f2)) (q (w 0xf4c48044418c0e 0x241424184fd0872 0x110439d87431222 0x335221ec379087a) (w 0x271c27c836903aa 0x2adc1ec86ed0e32 0x212442388450ad6 0xb4c16a87d9107e))) (q (q (w 0x18c404882ba85ab 0x1ba432888c9087a 0xe4c08f8d2f02ea 0x16cc3f388a50f9a) (w 0x11546e280919092 0x5d449a80988727 0x22ac42387cb023e 0x2a6a04cc5b30fca)) (q (w 0x316c2a883690682 0x1d044aa874712fe 0x26f42b583d90e76 0x185c048843d86f2) (w 0x350c50480990726 0x115433f83b905aa 0x2466e085b3093e 0x2662b589251929)))) (q (q (q (w 0x325216ac2ab19ed 0x2e221c9c9bd123a 0x15241a78d170b82 0x2f442c38b3f0a22) (w 0x110626784d3032a 0x1722144c9170511 0x1f32267c5f30a4e 0x28fc04844d398e6)) (q (w 0x139c66084408123 0x2e1c1158bbe8883 0x133c23344f982c2 0x139c224844f0adf) (w 0x1d1435384f88ae3 0x127c6df8c650a02 0x15c429b8843112a 0x13e60488dc109ce))) (q (q (w 0x1d0c4828d9f1905 0x13e444783b90a02 0x370444a8873093e 0x1ac34944f98122) (w 0x11046608dbf02b6 0x2444398dc1056a 0xca220c4e709f2 0x15ac5bd8c8302c2)) (q (w 0x127c1dc82ed1126 0x223c1ec84df09f2 0x24444a88730882 0x58463240919b82) (w 0x208413f85710602 0x1f7c15d815b196e 0x156c353863103b6 0x22bc6c683790dd2))))))))) (q (q (q (q (q (q (q (q (w 0x127c6df87b112da 0x24443f8899056a 0x29c454e44418daa 0x22bc1bc87d102ea) (w 0x13e645183b907b2 0x226443f849f0882 0x370404888b3109a 0x110427384f88883)) (q (w 0x213444c887f093e 0x11066e080911166 0x1f4427cc06b177d 0x2d8a280c09110fe) (w 0x2dcc3c74537833a 0x24443768c8302de 0x47c1dc887f1b1a 0x139c26f88a30fa2))) (q (q (w 0x226445984410a02 0x24624f8dc10122 0x227a1dcc1671b65 0xa5c58b444194c6) (w 0x156e2b5860a8a03 0x161e43983d91129 0x294a33fc3791451 0x36e444e4693880a)) (q (w 0x1d0e0238cb68e53 0x21143d381670f8d 0x8ac5f746858d0a 0x1f6611f84068f63) (w 0x1f7e05780d501f9 0x1f323f2c21f17dd 0x24aa480c7c107b2 0x24762ea85f30a92)))) (q (q (q (w 0x2496224826f1815 0x24742ea86650ade 0x152426b49358122 0x17542f989351413) (w 0x32ec0ad49358122 0x118413388fc94a7 0x149c492846a94c7 0x17cc235c4e71502)) (q (w 0x28243328a630baa 0x24d404885d50be6 0x24964888a6a8123 0xbfa49ac19d1b8d) (w 0x23a442442ff843e 0x2826615815a91d3 0x354449b8adf0909 0x1bb448886f70c62))) (q (q (w 0x2466c28090926f 0xee43b881790f21 0x245443f43b99b62 0x29ae10f8952922b) (w 0x139c6608c010611 0x2a6e0878a549503 0x1f0254ecdbb09bd 0x1f2a55bc7a1160a)) (q (w 0x2adc1bc87ab160a 0x43c46247ab8906 0x1e043e08811122a 0x207255bc83f0f42) (w 0x35b450f878b0536 0x17442b74adf85ba 0x1cf43d58605081e 0x2b7c34e869f1222))))) (q (q (q (q (w 0x2adc62086c505ba 0x309c0cc85bd1526 0x31c424f8cc10612 0x137c0b08a9d09ce) (w 0x1eae4868d6c8adf 0x330416e8d350612 0x1e944218893112a 0x31c424f856f1132)) (q (w 0x58454e84df09ce 0x31c42b88c651502 0xc266df84df09ce 0x23c226fcd8718ed) (w 0x3645a3456f8c1e 0x23c609180108ae3 0x24360e380df13dd 0x341c401804711e1))) (q (q (w 0x2a062738cc093df 0x1b52549c1230a39 0xbec4e346d589ce 0x1d1c48287191906) (w 0x1c6217dc3d90e1e 0x7944e3803d1b52 0x6bc37f8673161e 0xb6c17d8a290aaa)) (q (w 0xde421e856b07b2 0x20e44118835105e 0x1f5c41488331062 0x154a01ec5970416) (w 0x79643f88790ac6 0x227445587291905 0x26a437681e50e3e 0x121437289110562)))) (q (q (q (w 0xb1c162810703b6 0x17042fb82e70a2a 0x127c2e2840f0b8e 0x16cc36a803d0daa) (w 0x71429f4673893e 0x15ba37fc59706ae 0x2fa22b7c60f11e2 0x16cc24f803d0ce6)) (q (w 0xc2436a8a230122 0xf6417d861c807b 0x20bc0ad867f0456 0x20cc41c8823106a) (w 0x49c54942fb9052 0x14542e282fa8ce7 0x110622088a28e53 0x1ca624f80910e51))) (q (q (w 0xbec39485c713bd 0xf424f80910a2a 0xb9c51183090daa 0x24424f851505f6) (w 0xf418486d51446 0x323c01f8a6885f7 0x15ac4e38bbb0e32 0x56c1bc822b07b2)) (q (w 0x20e44118835105e 0x25d2394c8291066 0x26f2455c1270246 0x2fa439447ab8f56) (w 0xf417d849f0daa 0xf651183090122 0x2e9217dc9051905 0x14f42a08a491b3e)))))) (q (q (q (q (q (w 0x165c2b78357038a 0x2254449856b05ce 0x1fec6cf8bba838b 0x15ac36a888f038a) (w 0x20b44218893112a 0x127c01e88731132 0xf651183090122 0xb343dc825d1475)) (q (w 0x20bc57a8597087a 0x20a44198839106a 0x12ac0a28032838b 0x127c0e2814585c6) (w 0x51441641c58daa 0xc24048803d038a 0x171201ecdcb1446 0x7b433a41458892))) (q (q (w 0xb8e48e803c838b 0x56c6608a6308d5 0x2a2c14b8835193a 0x1e640c086650be6) (w 0x1754411882f093e 0x20a401e85d5009a 0x29c2184c09105c6 0x1e643dc84f702d2)) (q (w 0xf64419882d093e 0x20a401e8d45106a 0xc242ea804d0122 0x244171882f007a) (w 0x1d32026c03d194a 0x1eda048c79102fa 0x1c420bec81702ea 0x324c3e542e38cb2)))) (q (q (q (w 0x5141748c0a8613 0xf448e85d5009a 0x135c2ea8a4c809b 0x341a01ec03d009a) (w 0xf2026c803008e 0x1074048403d9b0a 0x5165a98bd08123 0xa5414b82491325)) (q (w 0x87220ec1c317ee 0xabc563446b8a5e 0x14f6035880489ef 0xc945a6472990fa) (w 0x355c06387b68ff7 0x23c62568db4818f 0x24aa4d4c16b0ead 0xdf62ea87fb06fa))) (q (q (w 0x26c2511c06b0f7d 0x288c4284a3b9262 0x57c4648d529447 0x27ce4f987ce949b) (w 0x298e0f58beb1a35 0x168c534c2050a3d 0x107c44b4a938b4a 0xfbc5a5833f021e)) (q (w 0x38458483d107ea 0x21ac5548b9708da 0x13bc3c68c8b0182 0x2a7613e8d7f06a2) (w 0x43c55bcb39112d 0xf640ad8b4b0b2e 0x30454e887d00d6 0x228464587af0f1a))))) (q (q (q (q (w 0x35fc0ce8191032e 0x2f7254ec16104fa 0x2b7e6bf8ac78b2a 0x264443e4b17935e) (w 0x9f42cb880515be 0x2cfe27385109323 0x322a4b1c2b312c5 0x258c0cb876b00be)) (q (w 0x258e56f887d04fa 0x57a4f9cadf13e5 0x1a9c32c8303027a 0x2e7c58187230506) (w 0x2ada5a6c3d90b4a 0xb743024ab7894e 0x42c0848d7096f7 0x2e26141815f0c46))) (q (q (w 0x1cf45bd85e31169 0x228455b8c830dde 0x27cc0c581990f5e 0x212c4c88adf10fa) (w 0x1b4458816112c6 0x27ce6bf85f70ba2 0x28e414382831325 0x1ebc4b7810d0076)) (q (w 0xac44f94993906e 0x12dc3438b8893e7 0x9e42fb46878532 0x2ade4f982b101fe) (w 0x294418087351161 0x20da39acadf10fa 0xb7416987af0c1e 0x1cfc1614b89859a)))) (q (q (q (w 0x25ea161c2e703d2 0x322c4f9814f00a2 0x35437c8adf10fa 0x9f46bf8ab701b2) (w 0x2e9602881508e7f 0x17e42a4802d16b6 0x276c44b873f04ee 0x2e443582c3106e)) (q (w 0x2adc06c80d50df2 0x22c4035815b07b2 0x21f413e8c8b00da 0x27cc66580b515be) (w 0x225a161cd7f0562 0x41c0948b4b094a 0x1be405c8c8b0586 0xf6455b80d901aa))) (q (q (w 0x35fc158806d1162 0xb0e56f887d04fa 0x1bc42ba82311585 0x12dc39a8c830d0e) (w 0xf643f48869114e 0x1eba2bacadf10fa 0x56c5c485750586 0xac403688b100d6)) (q (w 0x2adc06a80d90df2 0x212c6bf8adf10fa 0xb0e13e8c8b12c6 0x119c37c81e908d5) (w 0x112428b899302b6 0x274c19f8bd100d6 0x14444f889d515e2 0xb0c45084e70a1a))))))) (q (q (q (q (q (q (w 0x21f413e886b1916 0x212c4c88d7f15be 0x146a0f4c9f312c6 0x2afc45a42c394f6) (w 0x2cf20f4c1e908d7 0x22843b587af09ce 0x322c0ba817102ce 0x21ac4b1884b03d2)) (q (w 0x5120f4cd7f04fa 0x2a046bf45758982 0x1a1e56f887d0a7a 0x16c41da8d7b067d) (w 0x15143ec823f0b5a 0x2c5c0ad859710d6 0x343239ac27d1916 0x1aca39fc47708f2))) (q (q (w 0x265a3ecc47708f2 0x3c40328069011a 0x28dc27f86f70c86 0x2e1458149638182) (w 0x1cfa4c8c3d902da 0x1a1c45089910fd2 0x21f40f4878d0536 0x1cfe453886915be)) (q (w 0x25fc58683a11491 0xf6437686f112aa 0xe9c5338b0c8743 0x150c1d08c83073e) (w 0x2c3c1ec86bb0e0e 0x1fa42f6816d046e 0x1a1c45088b11322 0x21f40f4878d0536)))) (q (q (q (w 0x11e439f88a715be 0x7a43c686871142 0x8c411b89631162 0x1cd445883d91322) (w 0x21f43f48869114e 0x1e340b6829b15be 0x322c34388a103d2 0x2b7c43e897b04fa)) (q (w 0x14e20f4c27d1916 0x13dc19f439f95be 0x90459684070802 0x16242a2839f0ed6) (w 0x31144f2439f90d6 0xe86425806b02b6 0x225c2758cc10a79 0x2a7445087af094e))) (q (q (w 0x21f46bf819d0322 0x212c1cf88b115be 0xe8413e8c8b03d2 0x322c0f48adf10fa) (w 0x21f402f876b04fa 0x7a613e8c8b15be 0xe7e14b85411605 0xe8610f822d17dd)) (q (w 0x10061818d6d0fc9 0x101e3e78951135d 0x13de1528cb50bed 0x1aee0ad86878386) (w 0x101e0f4881f080e 0x21f2383c2530529 0x25e239ac06b12b6 0x8ac425473f81ba))))) (q (q (q (q (w 0x22840f4881f017e 0x115c36947e5880e 0x2eb432a44398872 0x129423546d382be) (w 0x29a2235c4071142 0xc0c2d185a503ae 0x1bc4353897f060a 0x212c23584fd0dee)) (q (w 0x43c41b87af0e02 0x5cc3f486d3023e 0x1b445883e70742 0x22840f4881f0556) (w 0xe3c37c4701880e 0x13b42ca83cb1612 0x10344dc8bf892b7 0x256c4c1843306f6))) (q (q (w 0x14e4203859509da 0xa3c06b8bf3008e 0x56c0e18cb717ee 0x1dac380889700ba) (w 0x207c155806d10d6 0x7b428d440d83d2 0xa3c06b8bf31682 0x165c0e18cb717ee)) (q (w 0x21ac43e806b02b6 0x13da219c1e9103e 0xaac2fd83c70a5e 0x1f9412188b48a5f) (w 0x1b9440285e112fe 0x120c4568cb7067e 0xdcc346804b0712 0x1be40f4881f10d6)))) (q (q (q (w 0x14bc1f78cc48487 0x17dc26e85410486 0x1b4458886b0bf6 0x207c1bb846b0556) (w 0x115c5c5889703d2 0x11cc65c8459081a 0x1f3c22a84071142 0xaac22a87cf0866)) (q (w 0x7a440f84071972 0x13f41d385a28487 0xdde1ef86ed0e32 0x28e43d7818b17fd) (w 0x186c32e83771182 0x21a4453806700c6 0x25f441b80890fd2 0x5d403688b10fca))) (q (q (w 0x2fdc40280bf1096 0x7a440f82ab01a6 0x201454b84071142 0xaac12180d317ee) (w 0x11cc65c847108b2 0x101c45081e9103e 0x37c5d942438f9e 0x2fc35d437789de)) (q (w 0x207c42584071142 0x37437c43a783d2 0x103624f89bc87df 0x207a1f7c0df07dd) (w 0x189a219c1e90d0e 0x4ac680446b8176 0x14e621987288a5f 0x1786002800b01c5)))))) (q (q (q (q (q (w 0x2284346c1750f9d 0x14f235dc3a7080e 0xa94036453d8866 0x1c060f4881f0dcb) (w 0xd7c010809708bd 0x75c1028a930372 0x117a102c8070b46 0x1ac401083470826)) (q (w 0x225a209c0670d72 0xf344ad83410832 0xa743c6803f01a6 0x104c38282270372) (w 0x18c10283e307be 0xc14181815f00ce 0x1a9c32c86d712fe 0x229c37b86ed0de2))) (q (q (w 0x7a440f87e910d2 0x21f42ca87e5074e 0x1aec3e7824300d6 0x228421988050172) (w 0x25c4ca4419880e 0x46444b443b8876 0xf3435b84ed0c3e 0x1fa44348341068e)) (q (w 0x256c44b434790fa 0x842044c0890232 0x6e415b86b7839a 0x1c0c17e822705be) (w 0x187c31380210d2a 0xc0c09e80890006 0x1a9c33e897f060a 0xd1c22f86dd0db6)))) (q (q (q (w 0x57c03380630876 0xe9c3f48869114e 0x1ac43e85950fca 0x13ec21988050172) (w 0x106427f83df07c6 0x228435d87cf0486 0x241c16f4003880e 0x22e44ad81e1112e)) (q (w 0x168410880d30bfe 0xa740eb81cd0f1a 0x1c1438a82270372 0x21a445384130d2e) (w 0x21f40f4881f0fd2 0xf8c27d80b900d6 0x90c20c84ff07be 0x1b6420388a10f9e))) (q (q (w 0x195433d897f0ca6 0x230434e8303060a 0x10cc40287e50006 0xc0a001c3a70d76) (w 0x1b5c4bf8305040a 0x1bdc37686f10d4e 0xc1e884ff146e 0x90c38088b10fca)) (q (w 0x1fa443488a71116 0x20141d384071142 0x1f3c35d80b90866 0x19845e786d28007) (w 0x225c28d8c03051a 0x21a44e4838f0722 0x115435d80b90fd2 0x19c0f4881f07de))))) (q (q (q (q (w 0x1f943e7806b10fa 0xfec21988051162 0x1ac43e800307a2 0x863e78433100a) (w 0x13bc01085950e69 0x10cc402806b10fa 0x1f3c54b80030f9e 0x222a001c433100a)) (q (w 0x186c0658021981e 0x1fa443488a70c46 0x1a0410840898006 0x20140f4881f03f6) (w 0x1e32065c0030866 0x10cc203829d1512 0x162c1d386a7060a 0x87c2a283c8827b))) (q (q (w 0x10cc40282290ed6 0x162451541cd874e 0x2f3c5cd889683f7 0x4f404481b902be) (w 0xa5c065806700c6 0x19640e6892d060a 0x13ec37b86a70cfa 0x22843f48869114e)) (q (w 0x10cc40283a7080e 0x225a044c5390b16 0x22d425280cb9716 0x22840f4881f0b1a) (w 0x1f3c0448539080e 0x222c0018c0e8113 0x1f3a044c0890486 0x2244d7413d8a7a)))) (q (q (q (w 0x22621988050f9e 0x22e20e6c2a50901 0x82102c1e1170e 0xa5c2fd40218486) (w 0xade35383050487 0x13fc17ec5410dee 0xe9c20388a1100e 0x201404488b10fca)) (q (w 0x75c28f43478866 0xf2614b848083af 0xfbe0f4881f0006 0x22d43d781270aed) (w 0x1be444b84a5094e 0xa4c68c81c712b6 0x207c00184071142 0x11144ca43fb83d2))) (q (q (w 0x3cc07a80bd018a 0x222c1fd82ab0f1a 0x84401c81db181e 0x21a445381d9039e) (w 0xc0f4881f0fd2 0xf7c1f183d10fca 0x19041a383d910fa 0x1a9448284fb0d42)) (q (w 0x201404488b111ce 0x101c45083a70866 0xccc25080ca817b 0x229c05e85430e06) (w 0x21f41ef83e310d2 0x13ec166834707b2 0x22c447386a5120a 0xe9c21988050112)))))))) (q (q (q (q (q (q (w 0x22d205ec4071142 0xb342b485ff0c26 0x2f42d040c5893e 0x1a9448284fb018a) (w 0x1f941d383ef11ce 0x101c4508433100a 0xc1205ec0891162 0x1c8c35380c58792)) (q (w 0x1f9400183a7017a 0x2244588433100a 0x31205ec1e9103e 0x207c05e88d10d3a) (w 0x1f9400183a703d2 0x2244588433100a 0xa441368610817b 0x31600181e9103e))) (q (q (w 0xb340f4881f054a 0x2f441b82d3116a 0x199a065c49f074e 0xa7431d40f58d6e) (w 0x81426e87130f1a 0x3d406285a109ae 0x25fc182829703ae 0x1bdc37886a70cfa)) (q (w 0xb3c45a80cb09f6 0x2f441b896f05a6 0x1fa4453886b059a 0x1f941d381e9103e) (w 0xf7c1f18433100a 0x22c420388a1068e 0xe3444b40bd8112 0x17f42bc8d050942)))) (q (q (q (w 0x3162b488ad10d2 0x157c44b838d1a09 0x22842b480c5116a 0x22c43f283a7080e) (w 0x78445681db0112 0x22d2062c433100a 0x2b6444b855f135a 0x22b406285a10a82)) (q (w 0xe9c0f4881f03c2 0xf4421988050fca 0xd1c1ec887d07c6 0x22445884071142) (w 0x19dc01b8250818b 0x21a406282bd0572 0x228449681e90fd2 0x1a7434587e5080e))) (q (q (w 0xe9c6b686a312fe 0x10cc40280891162 0x25400b8668818b 0xae433b81bf006e) (w 0x3140d981dd057a 0x1f940f487e910d2 0x35b434e868b11a2 0x201404488b1074e)) (q (w 0x6ec38340178866 0xe9c3f280030cee 0x10cc40280891162 0x2f4a04ac1e9103e) (w 0x2b9450787af020e 0x222c3c687cf112e 0x2b14277803f09da 0x1be2062c433080e))))) (q (q (q (q (w 0x356c58482cb014e 0x225c276812b1932 0x22d45db84a50f5e 0x20dc04a81db018a) (w 0x1a7424f88c1002e 0x165405e8d6d125a 0xd1c1e883d910fa 0x1f941d384071142)) (q (w 0x10cc40280891162 0x4f4010887c802f 0x57a001c003002e 0x5e05d80f1011a) (w 0x22841d3868d0005 0x5240414003880e 0x2260fc86288043 0xc0c53682cd0c29))) (q (q (w 0x1bdc37886a712fe 0x2361ec822b09fe 0x35b204ac1990a25 0x27416540a785ba) (w 0x28462e40bd84be 0xb3420640c5825a 0x3c60e1853e8197 0x298a09ec0351089)) (q (w 0x13a427283950c1e 0x103c20b8c148293 0x7662768644839f 0x29fa0eec6e314a9) (w 0x2a6413a42058bc6 0x97e371848884a3 0xae62a285890885 0x14321a3c2eb1755)))) (q (q (q (w 0xe9e26a838d8326 0x21521e4c06907f9 0x293441643ef9a92 0x5b446243fb9336) (w 0x10361158b02880f 0x295c26686090f29 0x146427384e509d2 0x146456e81488827)) (q (w 0x93612688108293 0x1a2427484e71abd 0x10ce0b68a0e8833 0x21c42f682a51021) (w 0x106620c84e909ce 0x249a21dc45d02bd 0x2c5210cc6170432 0x84c186444384ee))) (q (q (w 0x70c0ad421385c2 0x2102240c06b088b 0x79c441437f86fe 0x220c4b2878283cf) (w 0x1e8c00d816902c6 0xca045c08b0f86 0x584045803385c2 0x53a1bfc37f0117)) (q (w 0x32fc07e44cd85ce 0x2cc5e8814d0056 0x2bc42a8275099a 0x1f0c0b687831206) (w 0xdfc3d1808b1082 0x7d420c85a902c2 0x2ce04588410f86 0x1e8c02881610999)))))) (q (q (q (q (q (w 0x2d4045827506fe 0x1e0c1bf87a30166 0x22c42087c302da 0x53601285a68167) (w 0x1e0c05b8c790166 0x22c42087c302da 0x147e42a837f0f46 0x31e428f814b0129)) (q (w 0xdfc3d18855016e 0x21043e1816d0f06 0x263c082451f8116 0x1e0c05980250a3e) (w 0x9d40b087c302da 0x562059c08b1082 0x56c63d807905ce 0x185c0b080fd00d6))) (q (q (w 0x1e0c01281f50832 0xe9442087c302da 0x9d41bf87a30166 0x5b43c180950116) (w 0x1e604588410f86 0x58403c85030041 0x5b43c1802503ea 0x2cc1d288410f86)) (q (w 0x22c13a837f0f46 0x51c63c80828043 0x1e0c0128021016e 0x2cc1d287c302da) (w 0x210413a816110aa 0x79c1bf87a30116 0x2102010c08b1082 0x1d7c3e1817116e6)))) (q (q (q (w 0x5943e140798042 0x843af80790f46 0x1e0c0b587c280f3 0x86010875f00f2) (w 0x54203cc4a509f5 0x17b440d408b815e 0x9bc67040b3910e 0x17140528010828f)) (q (w 0x7d6173801a83cf 0x2a6c08387a30956 0xc1434e88c102be 0x1e0c0638c370536) (w 0x165430c803f09da 0x84035887112a2 0x82c00d88131afe 0xc2c443437f8f86))) (q (q (w 0x22341a387a28617 0xd1e24f84a5094e 0x41c242840f0b89 0x6c4098d7f0956) (w 0x196460683048a3f 0x41c28f86e90d4e 0x35fc010801b0956 0x10e228fc7c31026)) (q (w 0x43c242815f0192 0x13f43d183e307be 0x2304488890503ea 0xc0c496869d0d4a) (w 0x84442851f059a 0x220c3e188130bd6 0x7d617e8b9e8193 0x220427688711906))))) (q (q (q (q (w 0x56c66080210192 0x12aa064c88306fe 0x18ca17ec303059a 0x196418282fd0506) (w 0x368c444451f8d4e 0x3264098d7f0192 0xa5c0958d4112ed 0x1514660830505fa)) (q (w 0xac46a0858485fb 0x1d7c5ec823f03d6 0x6c0af805f018e 0x165c4098d7f0042) (w 0x25da29cc5450f86 0x14e408382510c6e 0x8417e869d1182 0x13b4438849f05ee))) (q (q (w 0x220c06483471102 0x6c1bf815b1982 0x1c8a128c8131afe 0x271c18542b7856e) (w 0x168c2b48a8d1872 0x13b443883d9093e 0x6c66083471102 0x12aa17bc8131afe)) (q (w 0x2d3416687a30256 0xadc35385410606 0x94444482f70e46 0xd1c44084ed10e2) (w 0x8444187c30192 0x6c1bf815b1982 0x2232064c8131afe 0x9462b4856b190e)))) (q (q (w 0x257c28f87230b42 0xade6bf80210a82 0x9442a8851517d1 0x30dc4a8887106f2) (w 0x3240a480b309ca 0xdfc0ad8d7f1982 0x2224388801b1026 0x1a9c4098d7f1b46)) (w 0x2cc15b8243060a 0x330406481490f86 0x35fc010837f02b6 0x64c01b1026)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874194599633979097127),(1,1982578),(3,119857237680263),(11,708186330525489717430808944659),(13,117660227911766),(16,14362001441),(20,7416311777694326096007),(25,12953542816),(26,1004403328727646255),(29,86742825904327642453377050),(30,1094496220117393614),(31,123160269013145),(38,1094478076094898315),(39,12953551024),(42,12953559223),(43,62871669612204502599942280),(54,1974456),(56,16174735513),(60,12987070831177367224352),(61,139104530170013),(63,981897974504611871),(67,8302034753247082307778),(68,15089887039198071160866),(69,66496823744058005826723980),(70,42041784819369028507202486142413168672),(72,85771571175457),(73,708167596529302768272017711126),(74,1013430876397314193),(76,309520072839559989372977274906),(77,127242468005662085500534803),(79,103366643605651),(83,96718677764131256539545629),(85,963870385479475231),(86,16616891588724640494861850376637980693),(88,64383048328715367900954771),(89,128657223237738),(94,842273747041968275),(95,106115153797167),(98,579423041849148329194480099466),(99,117659959230487),(100,963870381587308592),(101,14020520895449146466411),(102,2028404386283632045547957453545478),(104,1744450650320982378149293051691014),(114,117659959230615),(115,1094492920844198035),(117,864774697848676383),(120,1071980969417171119),(122,6125535305539846938154099674529826),(125,1990713),(128,11584825526706189361181),(144,1825612478804273427332050008104978),(152,914332989407846546),(153,8043627195683594010770),(154,119859250954395),(155,1013426478418354370),(158,8265145753304180457519),(162,599230989282827160048140566685),(163,1900733),(166,7674534665130150518817),(173,1425454),(187,85772108693537),(189,85772108308513),(190,1008906376451637281),(194,123155504037921),(196,123158188392481),(198,9298122867041077305433),(199,2535548817783202240660741470543901),(208,9298240005716868702286),(210,927841584635306015),(213,163425616307353245215308726278),(214,2028404386284037923462673126735878),(215,23757471843),(220,1819509227992186914),(222,14020088509750865256508),(223,91284746309640615218200616),(226,71032767692543465094471831),(228,8781668101465398689926),(229,37782879758955350617096239),(230,12550856854),(231,73752739939530917873901651),(235,472917547118067746),(236,1008928926775509088),(238,12802288102178310799385),(241,72539681625894416395108392),(242,896344759624742151614636867626),(243,8965991420965292163206),(244,16241279031),(248,1094499516503900218),(249,131406874632330),(250,874019823468965312253410017312),(253,16174940336),(256,113261912186958),(258,2072796),(260,1139544312495554748),(263,139104530333884),(265,869297544769233071),(267,1071952929722081323),(268,1004399485336018975),(273,117570471193471488694116358),(274,122601586933790),(275,1657522582549143597),(290,83569393803297),(294,7600878276727670267955),(298,101167351931027),(302,869298093920854161),(303,1292583126337929242),(306,1099011912359174291),(314,117660630597718),(317,68010268694095948949348550),(320,1999001),(322,133056477839526),(324,1032515439619671655611281924127),(335,702630267856855070),(339,12953510067),(348,1974467),(353,16242204894),(362,118209782366361),(364,136123914217848281091900132054675910377478),(369,2973983),(378,9298212975316300472413),(381,15827815375333176762400),(383,1441249191900184632),(387,16980123831),(388,1053962164874338334),(393,940910601039015841510602686524),(409,14499591248083033849922),(410,1135039612953829577),(417,16617114724944771795730637837180223498),(418,309519165813032273038830600224),(420,1468220762355195910),(425,968388282987135111),(426,927847080649941023),(428,963883583378350214),(432,6752197464743073595422),(436,111225787599529900205940815),(437,8781708649257690849419),(440,16309379255),(442,111612712575115),(443,118211393020039),(445,130855911104678),(446,1139544312562589917),(448,1445717610041507888),(449,827043686533867342118183862342),(451,63145348290970494991996903881989120026),(454,1013431976714281105),(457,309519165923766794971609792538),(458,71032730812578761746538634),(459,1053955576194228362),(460,1053962173263995018),(462,14020354227077420752956),(463,70426754796810164681179168),(464,100612897644561),(465,517249969260297448407461202620828797698114),(466,7896048723000072126550),(467,1139534415682314385),(468,20771479611373918284407259527203119136),(469,927847080649809937),(471,121510196502728),(472,16309428408),(476,105563586494497),(477,15772074014),(482,596759038213129608598327443650),(483,114363102478534),(484,57491443542417847953778846112267100186),(494,8265069165717538734161),(502,1085484072456282306),(503,14899765334),(505,134156727763091),(509,86446239720617418101612566),(510,57491443542417847953778846112267059206),(512,11806740428032691372064),(513,8929224050653896777929),(515,2398346975798534291481),(518,34155991687204313848209440),(521,76473524266714740599529666),(522,1085484072456175761),(524,15101321294),(526,453138950417373309717425946650),(535,1089990970954121427),(536,981902380739747986),(537,10551929459065653248025),(538,1089990970819895442),(539,1089990970954113170),(540,34458075608697675058839570),(541,10551929468961325047834),(542,4827523004835021350212966113992764),(543,7674638254519522304135),(544,9298240005718076661856),(545,16309174461),(546,12282290222),(553,9003002017000365203609),(565,1012654900665982928595003195398),(567,68010268676080447706546321),(573,11585037196439035723823),(576,100616521768991),(579,1990809),(596,8892339572452430823520),(600,123314123386407213708361757),(602,29319845736439718850330655),(609,1139532216458084546),(611,76472749431397803013767362),(614,6899802945829750341772),(615,134156727763143),(617,1080992561818869790),(619,1139532215182966941),(620,1135039613222338736),(622,13490380953),(623,8191322758107861770392),(624,9298239962829606887517),(635,1499302),(636,14898815007),(640,11806749426435853090841),(642,138548129792047),(644,1071980970021085319),(647,3732416480631746550397719739105311),(651,999917329071677587),(653,16242262243),(654,124804368777350),(655,1072129523164055954567947616287),(661,139104597278907),(662,72542670466868099667050653),(663,986391135013650589),(667,9298172429179449999439),(673,197919140020264),(675,66497856761726133561598091),(677,819738705199775883),(679,130854166061105),(685,896306371543924372040243961903),(686,71939757259224254481219755),(688,9335065932723253690513),(689,8855491110951476633678),(691,13577312602189237706800),(695,73449401725068867697614982),(696,122060220342407),(697,111234162421339913628229664),(698,73148314121438862109065373),(700,307042076882487431396084695084),(701,139104328958140),(702,8966135553199758000274),(703,12685074598),(707,8855419053355559501905),(716,70729798237272470224715911),(718,1013431976714248337),(719,9298140900131283918875),(725,63173126380420457586434193),(726,16175169712),(734,1990839),(738,16309174459),(745,204517015437396),(749,76473524289237686672859340),(752,117657945956491),(759,213862662717494),(760,12282355862),(762,8080601748622762098766),(773,109411771653779054783848495),(781,14351864145614343323654),(782,37783101309053563100954672),(784,1135020364116910111),(785,1747451633954258978),(786,14942159955973048975366),(787,15089733908562725388294),(789,927827288299659292),(790,3023169),(791,3514655),(792,3547451),(793,1288114707726852118),(794,117653516181551),(796,102266795909178),(798,106665178759351),(799,11621863147636018077725),(801,3547417),(804,3416349),(805,5131929998821941100668092343787657),(806,3547421),(807,3023135),(811,783706608773414958),(812,3547423),(813,1805998429110075426),(814,14315123807345938333762),(815,215511930159158),(817,224308023181366),(818,16980533432),(821,3350823),(822,18777373921608059924081185397051629602),(823,122060220735638),(824,708167595791243854139286085654),(825,1022419930287661190),(826,1022435325195247754),(827,19647258394225192691089440),(830,3547439),(831,109412398870107956041179215),(833,6863008500583537827867),(834,123158188490785),(835,1499311),(836,1990840),(837,3383611),(839,37782510941182860168790047),(841,1013431975439179921),(844,3350845),(845,80273610948675),(851,3547457),(852,3187015),(853,14429905049),(854,3219811),(855,129205167055014),(856,14942313105852063088706),(857,15052993570294320398402),(858,3219787),(862,1288112508703596570),(863,123157516910679),(864,101167351906350),(865,1094503364929478830),(866,85767208951836),(867,37783211921949166198521888),(869,3481935),(870,12359881541468409315402),(874,8966131051249465311389),(879,80273610948709),(880,12802603372845937917984),(882,1974455),(883,3514715),(885,129204361674891),(889,3023201),(890,80273610948638),(893,1080944184179867760),(895,124259243778183),(900,2974017),(901,3416427),(902,7822338328239730204809),(907,702641815480746012),(910,1139544862318485724),(911,32342381650910976496230442),(912,1099011914909311159),(917,1053922586415644778),(918,657604719695413264),(919,26296350451642499535708185),(920,1013431975909368011),(921,2842959),(923,11585118278274758623261),(924,11806208973589243494429),(926,3416445),(927,999917329071923347),(929,100617059262603),(931,3383659),(936,1094498419207758029),(981,309519165923766780676683456544),(984,824255496415879217),(986,8191340771957957787802),(1001,940939013525403965817992208413),(1004,123314123386405014953541657),(1007,7932820613957418115208),(1015,1094498968963309715),(1018,133606435119305),(1019,106115489857689),(1020,702640709861367836),(1021,16376553667),(1022,1103505068974784608),(1023,7674750846159474008204),(1024,12765561280206010048535),(1025,1094478076094898330),(1027,34155991763778153507848224),(1045,14899036190),(1071,127558517186767),(1109,7600900817820719300686),(1115,133605361377478),(1117,1080969473349263407),(1118,12322934001327489499206),(1119,1071978770998051017),(1120,3383583),(1121,2629919),(1123,4612122915974116999197),(1124,10551947470165694996502),(1125,34156139369260888915304480),(1126,1292568830941724704),(1127,8264979067335235330075),(1128,3383599),(1129,12986944725439260139551),(1130,100065222516752),(1131,1080943081916342302),(1132,94904624852840169098043423),(1133,100617260548153),(1134,8781650092016235274438),(1135,130853629116459),(1136,954878033860771985),(1137,7822351843989569159307),(1138,828762948495417479),(1139,11806425149669892284448),(1140,8855301932278463569979),(1141,66196547657538609962229900),(1142,2072759),(1143,8855364996965891448886),(1144,4612095886679368613917),(1145,16242098358),(1146,309504657079788838461712367642),(1147,309514328670813196232205615135),(1148,128105319366710),(1149,127558516924591),(1150,139104530088114),(1151,1004415972641783886),(1152,1080977166776803358),(1153,963850593868234838),(1154,3514721),(1155,3579078226246335963158),(1156,1445708812874547232),(1157,29319845686888028321480733),(1158,1094492919501873287),(1159,707150362641645626),(1160,3383643),(1161,2892123),(1162,9298086840439994327101),(1163,3416379),(1164,2580767),(1165,133055269535772),(1166,1139544311488815298),(1167,1134987379708313724),(1168,864771402066083904),(1169,1008886590141939808),(1170,12802549347244810297376),(1171,11677589535),(1172,118211460325578),(1173,1139534415615557826),(1175,129207851728951),(1176,107214867234971),(1177,122060556427459),(1178,1013431975439507601),(1179,874059421176295198406792937531),(1180,117660630564928),(1181,14362787870),(1182,819735405792378934),(1183,128649974636591),(1184,100617260753046),(1185,2892119),(1186,103366643826827),(1187,8781708627814328426662),(1188,133055269830720),(1189,14899863727),(1190,139104530219186),(1191,133606502391978),(1193,12282364079),(1194,3383631),(1195,3416411),(1196,138554102481008),(1198,16980533480),(1199,128107466850390),(1200,1548472),(1203,990912328639307915),(1204,14899347503),(1205,8191291231261269811339),(1206,1134992872366907451),(1208,2072808),(1209,15973507238),(1210,927821796849270862),(1215,3481969),(1216,1135030266030686301),(1218,8191322751511597211786),(1219,130853629116465),(1220,34156139382775536758947882),(1221,9335147005763554705602),(1222,14056981996249688064074),(1223,12550873242),(1227,247607956756593337525648572422),(1228,8781650092566124880007),(1230,1445688469694529562),(1231,8781708647057862475915),(1232,1071985919098314891),(1233,129207314800838),(1234,1071985916481232945),(1235,106115422937248),(1236,7084198277837396107289),(1237,32644945066126123295170586),(1240,122060489121946),(1241,132506252443855),(1242,1139544860908855483),(1243,1080977169931051089),(1245,109412398870107956040917039),(1246,14020088508102268911676),(1247,1998953),(1248,1071980420332642505),(1249,1013428127551529110),(1250,1094495120404332698),(1251,13577366650333239574576),(1252,14430101706),(1253,1013431426891710658),(1254,7084252354570109820987),(1255,1071953480082743435),(1256,7084387452663326171179),(1258,232),(1259,8781650092566124912779),(1260,708163969013839111175342243872),(1261,309514329630138465305336471574),(1262,860217),(1263,1053945679448522926),(1264,999912930287337647),(1265,684627416971264024),(1267,12953477280),(1268,72842392754699580916326432),(1269,14899593360),(1270,1085491219483205826),(1271,73449401725068868234485894),(1272,123709957972128),(1274,1094477526070542490),(1275,76169927396920719559073873),(1276,123151745146897),(1277,8781650092015765119115),(1278,1094477526070411414),(1279,1094496769940316310),(1280,133605831188693),(1281,8855401009271242760281),(1282,100065759387672),(1283,819750799357165599),(1284,123156980039759),(1285,309519165923789306921090285597),(1286,999919527894032538),(1288,1094498968359362743),(1289,133605361377415),(1290,4612208486017445355549),(1291,1292566082363932698),(1292,8633918497494601515146),(1293,70730351792736862400528588),(1294,1999037),(1295,11806479192865420607517),(1296,76473413581743948660539586),(1297,13826023471),(1298,309519165923766794971811274812),(1299,73752592532275843088703636),(1300,13356005721448725102666),(1302,85771571437601),(1303,1139544862251368641),(1304,131955220676655),(1305,1080943078694838302),(1306,16443203754),(1307,29319698112917294823981078),(1308,10551803340134145040406),(1309,999919526887243932),(1310,12765709902292852490266),(1311,1990849),(1312,113261911916591),(1313,16309305554),(1314,16309305527),(1315,113261912186927),(1316,13577312604388730871887),(1317,122105197422657603369189401),(1319,927825089276403736),(1320,72842392754699580916334624),(1321,15772401710),(1324,8892402623949276111055),(1325,122060220809351),(1326,16376062105),(1327,1999027),(1328,1053958323832209555),(1330,101167351931015),(1333,12282355761),(1334,111225344855148633803726895),(1335,16309379282),(1336,1562802403186180128),(1337,10551929453568162258970),(1338,1507445),(1339,130307229204685),(1340,116010826260627),(1341,1925342),(1342,71939757254709658328088714),(1344,15101255855),(1345,1990882),(1346,1990891),(1347,37783212016548400826384464),(1349,1999089),(1350,139104530301148),(1351,1855536378965262368),(1352,8560307185777238417582),(1354,1085480772847411374),(1356,16980345019),(1357,10551947467966604615705),(1359,1059731987518848873676346228762),(1360,16376553682),(1361,73148203427459772142018699),(1362,86441406101644783734988825),(1363,1071986469458690123),(1364,14430126287),(1365,16175169744),(1366,16309354680),(1367,96718234826095207838384153),(1368,101167352135815),(1369,16376144055),(1370,123709823836368),(1372,34156139261156903793066016),(1373,104576695564619044209549341),(1374,999917327058411603),(1375,2072729),(1376,6788964831208191524912),(1378,1818831),(1379,1761487),(1380,1974494),(1381,106115221422237),(1382,76171219038350535755956428),(1383,133605831139541),(1384,8377184878184582828580199610146858),(1385,4612172457219889520669),(1386,16309428437),(1387,1441249191900184608),(1389,282280554205729115229970071570),(1392,105562780467247),(1393,8966171565502290649262),(1395,132506319511759),(1396,16376463417),(1397,19647258430245742634549270),(1398,1139544860908806301),(1399,133606435012778),(1401,67405547493827958780666004),(1402,113262181335098),(1403,1445724207648178236),(1404,13577366650333239771216),(1405,958521),(1406,15772426447),(1407,8191340768109532520602),(1408,122060220793039),(1409,34155991687204313848217632),(1410,12765709898993713274909),(1411,139104396075228),(1413,29319845722916825407553565),(1415,15089945614032249954338),(1416,106115490046112),(1417,4317051569790144544834),(1420,1878069771875745884),(1421,14020088509751939129436),(1422,122060219768903),(1423,122060220784721),(1424,8929224050653896802502),(1425,132506319511753),(1426,9298086840441269624910),(1427,1558361475721682970),(1428,130857052070089),(1429,100617260572822),(1430,8892402627796627103889),(1431,9298253519816232632522),(1432,133606502392010),(1433,1139544311555875029),(1434,999917328065290393),(1435,8855491099955487432747),(1436,15973703895),(1437,100066027823132),(1438,8302034738949739716753),(1439,123709488234656),(1440,8781668110263102259334),(1441,1950076232918056982),(1442,29319845722916825340444701),(1443,122060220317831),(1444,102816082509963),(1445,29319845686869884500394006),(1447,2072817),(1448,16242098206),(1449,1089993170245837001),(1450,123709488152726),(1451,1094477526137757862),(1452,15975290227836303171606),(1453,995415927595483293),(1454,138554573168861),(1455,76171182144862937690120394),(1456,63140865383266934065693321275441217602),(1457,138548129792079),(1458,106115490046128),(1459,37782916796570231252451357),(1460,12282282134),(1461,1094496769671618707),(1462,10551974491763392094230),(1463,122060220588167),(1464,684626313499369496),(1465,12953297049),(1466,123155772473377),(1467,241),(1468,201),(1469,14020088509750529499165),(1470,15570837657),(1471,11806479192865622130720),(1472,8597182655675776819350),(1473,1071980970021150855),(1474,105),(1475,11806479192865622065184),(1477,1794255),(1478,102816619405466),(1479,16980344989),(1480,14430109903),(1481,1080949682677350433),(1482,1089995918823514251),(1483,14430101651),(1484,134152700878999),(1486,1067469673946742978),(1487,34155991763780352463994912),(1488,1957934),(1489,71939388301819284595196098),(1490,66496823744058005491163275),(1491,1072111691360620170398830813226),(1492,2072760),(1493,139104530170044),(1495,116009685147786),(1496,130853696299143),(1498,15772336158),(1499,4612122915974116933661),(1500,1058448728716075162),(1501,279807093454708262015361998880),(1502,309514329630138468605683433504),(1503,1818670),(1504,14020088505352482938909),(1505,106390084321065885076029457),(1506,34156139369260889183739936),(1507,309519165923712737481087778833),(1508,91281500304216125042147366),(1509,123615100291544634567647238),(1510,708174245916458613843268861984),(1511,122407096840658888262115334),(1512,1013431425616593053),(1514,927841582420582417),(1515,1071984819653968047),(1517,104576695564622343550132250),(1518,15973671119),(1519,8781704123664878059658),(1520,1085498363825406097),(1521,1589821252104241226),(1522,29319845736440270149992480),(1523,9298086833846011830353),(1524,16309305531),(1526,954876934147858626),(1528,19647258443765338347929626),(1530,133605831172311),(1531,101167352111254),(1533,129357461045743320324898842),(1534,11806208973588706598929),(1537,124259244040358),(1538,8781636581217151762586),(1539,8966117539351071719628),(1540,8338896709048270700678),(1541,76473561110659443088392348),(1543,14430101654),(1544,8264843959342521901081),(1545,1711436584052031545),(1547,132507124908198),(1548,68010268703100948240924829),(1549,8855450571410420662351),(1550,113262180384815),(1551,1071985919098724522),(1552,8966117539901095993546),(1553,102259883458577),(1554,9664323631),(1555,13825605679),(1556,13577312602188029493265),(1558,8264843975289668640829),(1559,1013423729169260689),(1560,927843788289327131),(1561,11585118260681968443421),(1562,12987070831177165439005),(1563,119861130215514),(1564,138552827887740),(1565,83572548034584),(1566,13825851536),(1567,7600923311624432263215),(1568,113262583087151),(1569,11812593799),(1571,133605830893746),(1572,129205167063215),(1573,279806791223248854758038175773),(1574,1094505567106941094),(1575,995415378779332754),(1576,9298140877039728304144),(1577,119857236893723),(1578,113811266068650),(1579,16979460126),(1580,968376736571383955),(1581,12322906976431257542726),(1582,70730351788228314701971594),(1583,16376193191),(1584,102816686727334),(1585,102816686727343),(1587,139104530301116),(1588,122059683872966),(1589,1135026959375114270),(1590,9298239962829606625341),(1591,1058448728514551943),(1594,105563317608481),(1595,8191322758107861549202),(1596,1013426478418247825),(1598,8191345281055142944907),(1599,16443203723),(1600,117660160565278),(1601,12987016787981905813536),(1602,7416311777694326096017),(1604,12214755358),(1605,16241836062),(1606,16980443356),(1608,8191340768109532520587),(1610,12765628834750780792858),(1611,8855419025868774957083),(1613,155186539079191546771280519075977541050402),(1615,13355929156955920621615),(1616,100949475383920686996774982),(1617,120410953367702),(1619,13614206068893428342816),(1620,7600761199081552486428),(1621,106115154460838),(1622,56825306493165181198278796),(1623,1080981022584717456),(1624,9298212923638247186507),(1625,7896134288640320413774),(1627,12282355882),(1629,15772401839),(1630,114908629901446),(1632,1818799),(1633,109411071762566),(1635,123709756276893),(1636,109961297395849),(1637,828750302903738504),(1638,85768417058849),(1639,927841588460568607),(1640,12987016787981637378080),(1641,1008919579114192929),(1643,856725237389638869256136818714),(1644,309519165923789313519502458912),(1645,13356005721448725102634),(1646,869283245211238416),(1647,1099011915781652647),(1649,6936696433977169379421),(1650,128658095661235),(1651,101167352135855),(1652,133603012305071),(1653,123159664549984),(1654,12765628834200420999194),(1655,13355924648408021327914),(1656,15101288623),(1657,7084207325725359611937),(1658,264946977058590268120166260767),(1660,959382731724619954),(1661,15101190319),(1662,72846562281876172924567746),(1663,1012654900665982928595003260938),(1665,842273747042017419),(1666,129758144315562),(1668,1094477526137757831),(1669,927843781712404511),(1671,11584848044703789326362),(1672,102816619552907),(1673,16980287672),(1674,15680241428791619756111),(1675,14027399352),(1678,133605830647955),(1679,698140964632444958),(1680,104580717400684026562592794),(1681,11806749441829015871520),(1682,14362239006),(1683,16308322334),(1684,7651278878),(1685,1013416031379914905),(1686,16376463553),(1688,11585361481450796834863),(1689,1094495120404078731),(1690,114852565058373786924490781),(1691,7600743148397011410975),(1692,981870484633411611),(1693,16376537272),(1694,842270998598467723),(1695,70730351792736862400528523),(1696,139104530268344),(1698,16980517057),(1699,132506319241390),(1700,14899929283),(1701,963853886832238615),(1702,119858982183002),(1703,123157517066336),(1704,85768014356507),(1706,963872585039691799),(1708,1053965470992777249),(1709,71939277612351491441025163),(1710,117661569540174),(1712,133605361377430),(1713,1094495120404390089),(1714,8191322756459399299206),(1715,13577312604388730609711),(1716,1008919572671488031),(1717,123159127523375),(1718,11806425149670160719904),(1719,1008926176184057889),(1721,7932973734145591230602),(1722,12416376971),(1724,133605092925647),(1726,10588994098295986184221),(1727,16242098231),(1728,1661864000654606384),(1729,1414215499172503602),(1730,1990851),(1732,87971199107208),(1733,212947450041573385342862573574),(1735,8043708243427744768027),(1736,8781704123664877830279),(1738,123708950970513),(1739,702640712008851484),(1740,8302034748847827452049),(1741,12765561280206010277919),(1742,27808651527885493341773846),(1744,8302034738949941076113),(1745,1990897),(1746,878307482668359705),(1747,12953321629),(1749,11806208973588706623517),(1750,14056981969858187427872),(1755,309517351981630540618521722909),(1758,16175079639),(1764,15772426455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fa0a4c2af1559 0x3244208813147e 0x9944a280108193 0x2ec42ec825b028e) (w 0x165c064821f10aa 0x90e00d88131afe 0x35fc1218bd717d1 0x32410f801b1026)) (q (w 0x51c4ef42438b2e 0x13a128c25b12be 0x944115884105c2 0x90c0ad8be9125e) (w 0x6c6bf80c9043e 0x18d420c401b9026 0x3262528c82809f 0xf2c1e6838517d9))) (q (q (w 0x1a4c495424391c2 0x29421842518b3a 0x143215bc4490922 0x11cc35942f79396) (w 0x7fc4cb42fd88e2 0xc1400b81d30026 0x4c424c401381e6 0x16544e040f3892a)) (q (w 0x74e0b387388263 0x2d5a009c0130601 0x37c37d41ff8386 0x47c41a40dd81ba) (w 0x3ac422430b912a 0x846115821081d7 0x30ca1a3cd7d1535 0xa84109437f9232)))) (q (q (q (w 0xe163168a6c8427 0x2c0968a6118b9 0xe161c28d6c8957 0x321229cc0c11685) (w 0xf54358453d8316 0x15de2c989a48abf 0x3aa013c0270105 0x31d43c387c702da)) (q (w 0x16162f4800281d7 0x271a2c6c4750e91 0x2f441c645a78456 0x12fc2688398871b) (w 0x18262c48c168b53 0x211444f84411acd 0x184616e87aa8c1f 0x10d2307c3690c1d))) (q (q (w 0x119429f46158896 0xc0a232c6171682 0x21ea30fc84918da 0x18542fb4629987e) (w 0x18d663587c68c5b 0x227a31bcc2d1089 0x300a1eec9b707ba 0x139c027463b972a)) (q (w 0x248c05f8656809f 0x2ac41488945013e 0xa8410982e104a6 0x2ce45ee803c85c3) (w 0x16bc48046418c2e 0x339a2d7c61707a2 0x1f1a153c2a1054e 0xa842544645817e))))) (q (q (q (q (w 0xa9c0ad80bf054e 0xfe4428833e8953 0x10ec5824657880a 0x10ee48888c1021e) (w 0x181c21d8a8509a5 0x161434e869f0e7a 0xb742e88a8b095a 0x10ec39e87bb16f6)) (q (w 0x1986256869d0d3e 0x10043e6858909b1 0x161422a893b150a 0x1f5226cc303043e) (w 0x1c9432d87e70802 0x148c2e885d31a76 0x2dec3038207088e 0x191c39d81430282))) (q (q (w 0x17b426c810f0876 0xa5c25685fd0bd2 0x287c16e830303a2 0x1c844788822840f) (w 0x2cc428c81db06e6 0x2a2c4244447929e 0x174422388470ad6 0x12b430386050ad2)) (q (w 0x13400381e6888f 0xb3416b88231006 0x1eec21d873b088e 0x1984103880b107a) (w 0x11f42c285ed0276 0xfb41d58756800f 0x2aac56a883d082a 0x79e2b4856b1092)))) (q (q (q (w 0x1b9c0af845d0911 0x79c1b88846840f 0x1eec2f6880b0b0a 0xeae493883e83cf) (w 0x17b440583710b09 0x1c3c32c820686e3 0xeaa103c5550e22 0x1d5a1d5c5970b2a)) (q (w 0xdcc02e88bf071a 0x78441f820709d2 0xeac08f883d00d6 0x25ac1fb82468877) (w 0xde441f84e9185e 0x86c0ed804b040e 0x70c4238cb717be 0x10ec3f885ed1016))) (q (q (w 0x47c34783ab108a 0x2d5a103c847056a 0xeae0e18247854a 0x9841d582e713bd) (w 0x79c1b882071046 0x17b43cd880b0f76 0x75a0f3c0070b0a 0x1464361420786c6)) (q (w 0x1c2466d437197d2 0x87c14b881d060a 0x76c6218cf91b46 0x15bc13282c50862) (w 0x145428c881b06e2 0x176412d8be90b8a 0x11543cb880f05ce 0x9962c2847d0bda)))))) (q (q (q (q (q (w 0x28442be827314f1 0x16121b8c2610e42 0x14642c243ab8756 0x9dc69d87ac87ef) (w 0x19dc115826f05ce 0x15fc0ed82cd0376 0x9844ef815b13ea 0x28d42fc443b8b0a)) (q (w 0xb04123852904de 0xeac1fb89df0876 0x9941b8858504c2 0x1c23e858508aa) (w 0x170c2fb41e783ce 0x99615283b0848f 0x2022160c2ab0bf5 0x16142f681e70b7a))) (q (q (w 0x254c47c85fa83cf 0x87c118822102b6 0xeae46e83ce8443 0x27aa1bfc37f1471) (w 0x15458843b19982 0x21d41d8819d00ab 0x33040ad80bf158a 0x92405c837e8763)) (q (w 0xfde1548cab0526 0x6f221dc3ab067d 0x25845b241bd8b76 0x8f454a44478542) (w 0xec425484e9088e 0x367412481ce847b 0x1e9c4c0816306fe 0x73e45180c3111e)))) (q (q (q (w 0x111e15082ed0a59 0x73c1778d131815 0x13bc3e38883088e 0x21d43c387fd09da) (w 0xfc05f82a1105e 0x8f420c82a702b6 0x73e17080bf8762 0x25a2109c213017d)) (q (w 0x674109815b0832 0x2fe05f81cf134e 0x28420e7cd370f81 0x84e008851d0646) (w 0x7cc508409f813e 0x2f600580bd0142 0xa544fe85331a39 0x186205ec261017a))) (q (q (w 0x311c13082950a66 0x15fa0f9c2610522 0x1864130827719be 0x5b44668432847b) (w 0x1f043c088710456 0x56c2ca887b107e 0x35c06f82971982 0x134083809f1a12)) (q (w 0x18640f9823d1006 0x16c206fc0bf1592 0x162c1e241f3847e 0x10b421380e2847b) (w 0x1394673803e852b 0x1eec0b287568543 0x7a2170c0910f36 0x35c1b041e98bd6))))) (q (q (q (q (w 0xd862c9836a85df 0x17221b5c4eb1841 0xfc409843b18baa 0xf161ff86568263) (w 0x2a92219c33d0bb5 0xa8c12a444782c6 0x11762ca8bb084ab 0x261204fc04d013d)) (q (w 0x13b46ad44a99a92 0x148e4b38d3e89b3 0x36da296c4ed1545 0x2c062457d895a) (w 0x15fe0cc8d94818b 0x35922c9cb931799 0x139c23745b189de 0x16ee2758c0688df))) (q (q (w 0x310a21ec4a50879 0x4bc69e45c9843e 0x191e276894a8bb7 0x300c1a880050951) (w 0x2e741e546579812 0x1704233465b917e 0x199e2e08aa88cc3 0x1912334c1950a19)) (q (w 0x338a322c15b00d6 0x19ee2448483020e 0x2fa29bc5371145 0x134a340c0551836) (w 0x1f4416b860314f6 0x1c6c39e805f0f22 0xe842e885411852 0x2fc2738ab30bf6)))) (q (q (q (w 0x1a0402a81950552 0x2ed42698ac08d1b 0x1e443e882d70742 0x1a0402a81950552) (w 0x308c05f805f0d1a 0x70c61e43a1817e 0x1db466e83f70d03 0xefc1d0874b0eaa)) (q (w 0x6740b084f3017e 0x31821d0c055032a 0x67415483a10d02 0xc1c05f83bf00aa) (w 0x282a02ac0bf0c8a 0xa9c02a40bf87b2 0xa9e2a0836880ab 0x156154806d00a9))) (q (q (w 0x133a154c2670b99 0x30443c343078bae 0x320c62b43a182f6 0x14046a043f78f8e) (w 0x29244da85410f76 0x2d3c49b87cd0f72 0x2a345d58569059a 0x1a9c3c884a70baa)) (q (w 0xfdc378897f0dee 0x1f1c3c884a70f82 0x2bec5bd43f78f8a 0x1bbc353873d143e) (w 0x29443e644cf8dee 0x1eec16e84cf1906 0x1f4425387c100aa 0x13bc0bd864107ee))))))) (q (q (q (q (q (q (w 0x1f1427387c70f22 0x1f32280c77109d6 0x1b1c64185d11516 0x1edc16e829b099e) (w 0x133c51f87ba899f 0x1f443e084a70a02 0x13bc0bd864107ee 0x1f1427387c70f22)) (q (w 0x1ee21fbc77109d6 0x2052267c40f0b8a 0x562280c7850182 0x10609c81350082) (w 0x1eea09ac9250909 0x1f143dc87d1177a 0x21cc08f88288273 0x47c67645d58f82))) (q (q (w 0x1a0665888988c8b 0x5560b081550d09 0x21d2153c2a71129 0xb4c203468d9412) (w 0x1754414883f0f02 0x2d6438846959022 0x22bc3c78cef0182 0x21fc44c88211072)) (q (w 0x349c0f08cee8d2f 0x1a863e087c50f72 0x1ade3e682390e99 0x4e609c86b98f76) (w 0x1f4235dc4a510fd 0x1f1c69387cd087a 0xeea21ec7c10f8a 0x9407e46c380aa)))) (q (q (q (w 0x139c01f82e70ade 0x81207ec18b016a 0x18cc0ab456f8c82 0x1d8c38880530cb2) (w 0x227c19f805f0cfe 0x14646d18549113a 0x3ac06083470f4e 0x9c415888170f0e)) (q (w 0x17cc2fb85bd04de 0x14542078421147e 0x1f1c42e85cb0b9a 0x19042ec84ef10ea) (w 0x13ac447856f1146 0x18ce2ec8a5f09ce 0x9ac2e684610205 0x2a2081c10504f2))) (q (q (w 0x10ac1f940a981aa 0xfec400850084d7 0x4cc34e88c11222 0x17dc14b826f0602) (w 0x28fc34285cd081e 0x1764135848707ee 0x139c275856f1302 0x20e21f9c5d914be)) (q (w 0x1b4e4b6879905ba 0xb34369825b0265 0x9ac2b784eb07e6 0x103c55041338bb2) (w 0x1dec3cd884d068e 0x4cc2ec880b1086 0x13ac24383f70ade 0x9b452f4133947e))))) (q (q (q (q (w 0x106020815284d7 0x1ee416989e90879 0x9b631a87d10c2e 0x103c38f83bb0f95) (w 0x76c5f485c50a2a 0x18d413682e7058a 0x9b63e087c50f76 0x147a1a3c6bb10e5)) (q (w 0x310c423881b043e 0x1ac374815b03d6 0x14540ed84850e3e 0x2d2c6d1858683d7) (w 0x14e43c043bb8a02 0x12140f586e91022 0x17142078be90776 0xf642e48b0283d7))) (q (q (w 0x213428c895913be 0x345444a43bb8a82 0x101c6d186550bfe 0x210c280878502be) (w 0xd1c1dd84a5102a 0xb1c08382c503d6 0x17dc158829717d2 0x19cc2ec85f30a82)) (q (w 0x9b417382c717d2 0x4cc320807b04d6 0x13ac2738633147e 0x3ec5bf41eb89de) (w 0x1ec4218899105a 0x13ac51f81330c82 0xde40f840fb83d6 0x20d20f8cd9b0906)))) (q (q (q (w 0x3043c542c59b46 0x17cc6d188f90562 0x320c16288c90bee 0x1ba448886590dda) (w 0xa0434a41f183e2 0x173420781f110fe 0x1ec135826d0b96 0x18cc51f81330c82)) (q (w 0x7ac27784eb09ce 0xbec44a41f18bb2 0x20b407d89e90d4a 0x7c443988431132) (w 0x28fc31984eb09de 0x7ac320813300f6 0x17cc6d182a683e3 0x172c4bf851905ea))) (q (q (w 0x226407d85d90d46 0x1ec0f8834704d6 0x13ac31986410266 0x237c34b40fb89de) (w 0x1ac158852902b6 0x145428c85f70be6 0x3ec25285d90b96 0x9b40f581f1068e)) (q (w 0x139c27584ef0c2e 0x4cc03d8a3f0c66 0x40a07dc26b0c82 0x177c13980530e1a) (w 0x9ac22185cd02b2 0x361405a818902c2 0x139c51f80fb01d6 0x102081c6410266)))))) (q (q (q (q (q (w 0x2bcc07e81eb84de 0x361408184610856 0x5840c480eb016a 0x13ac51f813301f6) (w 0x3ee2de864109ce 0x16942d083d90341 0x40e1c78c9081fb 0xa8c12a88e50021)) (q (w 0x9d402a801a8267 0x956115815a83e3 0x9ae42483d9107d 0x23f2136c3d91069) (w 0x188a13ac0a50146 0xc040e886070406 0x347c23441d18606 0xd2c67e420394b6))) (q (q (w 0x10141c642818b16 0x11245d142a7967e 0xb162ca83511552 0xf341f883af1551) (w 0x3ec2ca83511392 0xbd625d85ba858f 0xb1e163803d097a 0x1eec3c883b9143d)) (q (w 0x1bf42af8c5a85f7 0x120c0d7845b0822 0x13043e283790cfe 0x2554488874705f6) (w 0x2c6c3a2873b0d4e 0x17cc3e882970ba2 0x13742a4895d0bf6 0x16cc3e487bd06b6)))) (q (q (q (w 0xbee02a8d27093e 0xb7456984cf1449 0x1f443c883790ad6 0x272c4958bd10f8a) (w 0x1543dd849f0f7e 0x24217dcd2705f6 0x1e4400381611b2a 0x24ac5e887c50fa2)) (q (w 0xbec3e081311396 0x1f0c49d80550f76 0x2463e687bf058e 0xaac5c042c784ca) (w 0x26f441542fb81b6 0xee4200869f0e7a 0x27545a884e705f6 0x127c1638b770f9a))) (q (q (w 0x1e4402a87bb05ba 0x1efc49587d117a2 0xf43338ae6858f 0x2442a2893b0be6) (w 0xd6e16387bf1396 0xebc09b8929085d 0x322a1c6c9cb0892 0xfba163c2c706b6)) (q (w 0x1e421adc85509ce 0x4dc5c843af80ba 0x139c2c281f08777 0x43c6a8879887e7) (w 0x101e41e892a87ef 0x104626a879f1255 0xfde69c83f71059 0x23ca217c0551275))))) (q (q (q (q (w 0x82221ec4e711da 0x9bc332420986fa 0x1fec209820906fb 0x7c2104c43d0bba) (w 0xb4441f44138bd2 0x78443c443d8f42 0x116e1be83f28887 0x11863cf81671079)) (q (w 0x2eaa25dc2d10801 0xfce1f9820908b6 0x139c0f884e90401 0x202c0b887528403) (w 0x12f6341881488b7 0x8261f982091531 0xfce3e681670f59 0x168a267cd810b45))) (q (q (w 0x73c41f45018456 0x147e1558a64839f 0xc0c0fe808f15b5 0x1a9c0a181410602) (w 0x271401e408f8c9a 0x7e410681aa8283 0x271c00c81130222 0x25fc62d8c950aaa)) (q (w 0x1bc44aa89110e8e 0xf742b58c830dda 0x12dc1df87590ed2 0x1da462583790ec6) (w 0x28443a941118ec6 0x1d1c51485ed0a2a 0x34d4512873b081e 0x1d54256875705ba)))) (q (q (q (w 0x44e1bc856b15a6 0x44e089805511a9 0x3ec5648b750221 0x17ac2f680030ebe) (w 0x44602a87530276 0x1d7c01e80fb0a19 0x44423e83bf0226 0x4ee07d8ac88227)) (q (w 0x1da43a985ed0ebe 0x17ac02a876b0226 0x2aea089c0550ea6 0x1d343a4810f03ba) (w 0x1d4c08881130336 0x29743a4411180aa 0x1d9413e808f02f2 0xbfc2d6408f8eae))) (q (q (w 0x16e4047875304fe 0x1cec39b86050ba2 0x24443b486a70c62 0x32541c985690dd2) (w 0xde42be811515a6 0x4443ab82dd095a 0x16b41da81fa811f 0x1f2c36187ba8223)) (q (w 0x12dc1f3861d1216 0x28cc3e887cd05ae 0x27e41d7806f00ba 0x50e1be8baa8227) (w 0x74a0d5c5191a39 0x31320eec2d1133a 0x1a4c4e541f98b1e 0x7bc33a81cc83fb)))))))) (q (q (q (q (q (q (q (w 0x163c5af8b5d1a0a 0x105c20d8d8a83df 0x32542418019006e 0xde44aa89110786) (w 0x1da40b887cc8033 0x116c3db40379092 0xd441c889e085ff 0x47c244437d8b62)) (q (w 0x105e2ca8b82875f 0x71c22dc2a518c1 0x71c123828e8a73 0x7c42c282a5082e) (w 0x2322123c3770a72 0x166220bcb7f1186 0x8ac403455f800a 0x58423785108adf))) (q (q (w 0x11be34284e705c2 0x15f602a83b901b6 0xee4342857f05c1 0x59c38b457f80aa) (w 0x1a4c17b45999242 0x82412842f789ca 0x1f345e387ba84a3 0x177e1b989c88b93)) (q (w 0x17b400d80fb14f5 0x17fe13e85eb0006 0x2c8a303c0fb0c31 0x2b3419f83670cc2) (w 0xcfc3fa858901f6 0x44456a8a8b12ba 0xa088c5450572 0x17b400d85eb0276)))) (q (q (q (w 0xb4c01d413b84fa 0xa1c14188f48077 0x1876169803b1192 0xc1445982390ed9) (w 0xea4490463396fe 0x1bec36f869b0e56 0xd4421d4641923e 0x3ec55484210877)) (q (w 0xaa615485f88c9b 0x198621380fb01e5 0x3ec19f830708cd 0x3c62cb80f08ccf) (w 0x16e0af805b0445 0xfa153c193054d 0x11ac3ec467389ca 0x70c4e480e888d7))) (q (q (w 0x1174005821b0096 0x1a0e260850c88bb 0x287c34ac2970bed 0x174457c87230d4e) (w 0x58416e856b0c06 0x26fc69a849f0a1a 0xb742b586030ba2 0x287c0b387be8d2f)) (q (w 0x17ec2eb829718f2 0x25fc57c85410be6 0x1a5c3a287410d4e 0xc044ee8af88d2f) (w 0x1d143a086a712fe 0x144424f81611a6a 0x1a5e16e86970a16 0x1a6e12b82a519cd))))) (q (q (q (q (w 0x1aee02a86870fe1 0x76c24d80cb0591 0x15ac514855306e6 0xb2603587748197) (w 0xa022a9c2a70e91 0x139c52c42818676 0x67461d46c38b12 0x1b661248ce68daf)) (q (w 0xf236dc91d0285 0xb1627382c505ea 0x143217acd631395 0x15d428646dd89aa) (w 0x139c3bf81610772 0xe412780d08dbf 0x28e461982bd002a 0x2e141a24015821a))) (q (q (w 0x1d24285823907a2 0x543b782a70aea 0x100434e88c10d16 0x1df43b9878f05a6) (w 0x1e2c27384550efe 0x1ddc3b8877b1b7a 0x23b400186df0bd6 0x1de400185eb0eee)) (q (w 0xee40b88552802b 0x1dc43bd84e70efe 0x127c0a1878e8073 0x47c4648d9d0076) (w 0x103c3c287770172 0x296c5098b6f168e 0x10cc28c8b3281a3 0xb1626882c4849f)))) (q (q (q (w 0x21c63c8c250f01 0x1dfc12782c50a16 0x2a043ba84e7002a 0x23243c2424f9b7a) (w 0x303c55480b9052a 0x1a74460806b0f02 0x8ac127878f170e 0x1dec0688a810eea)) (q (w 0x5401c87790ee2 0x562738dbd0f16 0xe61698c1316fd 0xc0c3c4857702b5) (w 0x1cf434e89bd1ada 0xee40af86511182 0x139c4ff84c10172 0x1dc43bd8dbd0f16))) (q (q (w 0x1932068c49f002a 0x34401e85950262 0x2aa2068c78f0efe 0x7a43bb4131871a) (w 0xe4c53d8788849f 0x1dfc5a981310f02 0x127c6de878b09ce 0x346068878f0f0a)) (q (w 0x1e240708c6f02b5 0x1a744de8401014e 0x57c32888c10e7a 0x11b423380b90142) (w 0x272c3b783b9069e 0x139c3bf80d10982 0x1dc43bd8dbd0f16 0x3463c7849f002a)))))) (q (q (q (q (q (w 0x1cf44de81ef0f11 0x123c12784010d3e 0x127c3c5834f08ce 0x13044e583b90f1e) (w 0x1dec6de84e70efe 0x5143b74131802a 0x1dfc0988785021e 0x4c6068877109ce)) (q (w 0x2dac13085db13c5 0x2ee406241459426 0x56c0a28c7709be 0x272c1a5878100d6) (w 0x1e1445b842713fe 0x1dc43bf876f021e 0x1b542738107002a 0x3463bf80d10262))) (q (q (w 0x34416e86d50edd 0x15d43bf878f0ef6 0x1e3c06882dd0ede 0x3463bd84e70efe) (w 0x1dfc49584e716a5 0x16a2098c0d1097e 0x384002835315fa 0xfc407389c301be)) (q (w 0x12fc098803d077e 0x139c3bf80d11256 0x29ec2c140d1802a 0x67c175861314ee) (w 0x142c6de877f18f2 0x5427380d10a1a 0x67c2f38aec81cf 0x5427380d10a1a)))) (q (q (q (w 0x1dfc510413181ce 0xcf419d80d11b7a 0x32ec16440e781ce 0x4c41fc878101ce) (w 0x139c068850b0ee2 0x1e046bc813681cf 0x1a5c3b741318efe 0x36f43c5877f054e)) (q (w 0xf44073878f0ef6 0x1e2427380d10a16 0x1dc40988b711b92 0x4c606884e70a16) (w 0xc140ad829718c5 0x271c39186a700ba 0x34440ad41458472 0xb744f18ab90456))) (q (q (w 0xa9c63c876f0e7e 0x1e242b581450e92 0x7a43bb8b6f14f6 0x14341e881610262) (w 0x1dc43bd877f0a16 0x139c6de878b002a 0x5606880e70f1e 0x1432068c2f50079)) (q (w 0x139c3bf80d10dae 0x1ddc0f48781002a 0x1442068c01500aa 0x139c3c080d10dae) (w 0x139c58040d1802a 0x10840f440e781a2 0x34407381371552 0x5402a87770efe))))) (q (q (q (q (w 0x3460fc8002802b 0x39e25084a30cb9 0x16ea098c2450f0d 0xa0a2c4c9098a) (w 0x154479419f8512 0x3514172820e83d3 0x30400a41e983d2 0x351c0a4851a83df)) (q (w 0xa0fcc0550a8a 0x1584286420f8b9e 0x916104819d0a22 0x2a32127c5dd145d) (w 0x7bc6a54289807a 0xa562f6801a83df 0x17ac4a4857d1015 0xf42ce42c58b66))) (q (q (w 0xb266ca82f709ce 0xb1400185bd1272 0x1a141dc82e102c2 0x58417b42c5907a) (w 0x17da175c3b905c2 0x144c6408c790bae 0x58404887bf0592 0x17b42de879685eb)) (q (w 0x59c3cf82c90042 0xee4170816105ea 0xb166d182c50d0a 0x24e409ec13d0d75) (w 0x1e84003887085eb 0x56a17bc87f10e6 0x1f421a2c06b0d36 0x1e443e187c5000e)))) (q (q (q (w 0x82427280fb058a 0xb141a282f68697 0x139407d820909d2 0x1c3cb42f78696) (w 0x6c2f68c39186e 0xb14272820905ee 0x369c0bd400781f6 0x332408242f782c2)) (q (w 0x17dc68b827901fe 0x23ca13cc2b10a0e 0xd6a1a5c4e70556 0x17dc2f28c790bd2) (w 0x121c13c80030696 0x1ee40c185c884f3 0x1dc43dd87d10e9a 0xd4e2f4801a8697))) (q (q (w 0x1d405280230a39 0x54c294852700a2 0x1c2e585cd02b2 0xabc2c285070a06) (w 0x6c137827104ce 0x9e427382a501ca 0x1612011c2730be6 0x102c1db8159000e)) (q (w 0xabc283850309d2 0xa9400d826f04e2 0x9cc2f9836d09ce 0x8e1398a8b0046) (w 0x13c0ad41598d12 0x7c400d8c610386 0x8c27381590b0a 0x1d340b687488047))))))) (q (q (q (q (q (q (w 0x60c0b88770809f 0xb4c15d404f809e 0x253c0014159823e 0x9e62f588108307) (w 0xa1c6c4270005 0x96c001425784ae 0x102e2ec800284b7 0xa213c5dd0005)) (q (w 0x146400144338b9a 0x13462d9851a8993 0xa26fc5c30005 0x170400145038b8e) (w 0x10d62d984348a0f 0xa210c4210005 0x16cc21b4425884a 0x10b62168002886f))) (q (q (w 0xa215c42b0005 0x175c001426184c2 0x98e13180028a33 0xa28dc6890005) (w 0x290c0014553938a 0x15de54680028ac3 0xa2c1c7510005 0x16cc590458594de)) (q (w 0x170656a80028b53 0xa2e1ca010005 0x1fd400145c7959e 0x172e59880028b93) (w 0x100a2e6c8b70005 0x16f400144038b66 0x173e5fa80028b7b 0xa2ebcb2f0005)))) (q (q (q (w 0x284c00145d9929a 0x177668480028bb7 0xa2f2cb570005 0x361400145e798ce) (w 0x17162e280028d13 0xa34bcd330005 0x3584001469b9316 0x1b5e5d580028dab)) (q (w 0xa332c6650005 0x2bbc00146df948a 0x1be62d9891a8dc7 0xa37dccdf0005) (w 0x16cc29646fd8fde 0xf601e80028a5b 0xa380c90d0005 0x134001436b86d6))) (q (q (w 0x1c1e4f78002809b 0xb0a2ddc5bb0005 0x16cc14242c38b66 0x1c264fa8002850b) (w 0xa1d8c3b10005 0x28fc001470d92ba 0x7fe0ff80028e27 0xa0a4c1490005)) (q (w 0x99400140df81be 0x18b62d9862c84cb 0xa109c2130005 0x27c001471593fa) (w 0x2f605e8002813f 0x185231dc5b30c75 0xc1c00146158b66 0x2460488002860f))))) (q (q (q (q (w 0xa13ac2750005 0x50400146a18d42 0x1ee03d80028283 0xa38bca830005) (w 0x3ec001471f95c6 0x181e303800281f7 0xa330c6610005 0x199c00141ab8356)) (q (w 0xaa615480028ccf 0xa326c64d0005 0x27fc00141438286 0x44608880028e43) (w 0x15d21b8c3710005 0x33a400145758b66 0x1b6e36d80028b67 0xa0a2c1450005))) (q (q (w 0xa24001424f849e 0xb2616480028513 0xa162c2c50005 0xd140014487890e) (w 0x1e0038002868b 0x1672001ca850005 0x8c28941fd83fa 0x23a441a47258a1a)) (q (w 0x208c46c88468e53 0x133a395c8430f76 0x227c451844105a6 0x641af8c5a8e6b) (w 0x15ac3768bc512aa 0x207440d882109fa 0x1f5440b8811102a 0x317200cc5eb101a)))) (q (q (q (w 0xb5c1c3435f871a 0x1cda08ac115095a 0x103c32243878c7e 0x1cde4e484128c7f) (w 0x16820cdc19b03dd 0x19b2103c5a3040e 0x61c09843e387c6 0x61e2f588088263)) (q (w 0x2042336c5eb1015 0x1cee40d881d1942 0x1eda3a0c2510ea5 0x58c3db475182de) (w 0x205c26a875f8f2e 0x205a3a8c7770ea2 0x203c0b481650e82 0x1dae3a887418f6e))) (q (q (w 0x5f440582f10fed 0x1dac3cb84d505e3 0xbc23a8c1610ea2 0x946407825102c2) (w 0x94612887410f2d 0xbc6128875f0eed 0x5bc40b8209074d 0x9443bb82f10f6e)) (q (w 0x5cc392881682df 0x1d4c3a881610f6e 0x5a43db416f82de 0x8c2ce4173902e) (w 0x205c3a98095812a 0x58c0b481650eee 0x1e5a128c7970f6e 0xab4082417382e6)))))) (q (q (q (q (q (w 0xacc69542f180fa 0x144463c845105e2 0xbc60b0880f09ce 0xe9e00d85e90e25) (w 0x5943a9825105e2 0x1e5c0b981630eee 0x59c3db41738f6e 0x5ce3cb81731016)) (q (w 0x5f60be8b731015 0x29043f6425182e6 0x5cc4078b3c85e3 0x2b2a0bec17302fa) (w 0xbfc156817302c2 0x17a4243417d82fa 0x5f412884e70036 0x5b46d3880a82fb))) (q (q (w 0x5cc0be87770f6e 0x2de45e8417382c2 0x8c0c9880f0a26 0x5f60c98da08047) (w 0x2cfa011c80f0046 0x6543348bd107e2 0xbfe60c872484a3 0x17dc2f98239073d)) (q (w 0x1b0c043844b103a 0x139c0b9880f1552 0x202c5ea8ab507a2 0x139c2ba87530cd2) (w 0x203c2f4801b0046 0x130401e42398f6e 0x8c67d8a06873f 0x1edc0118ccf0f6e)))) (q (q (q (w 0xfc61048cc08047 0x240068cf310b9 0x5be2f5816e88a3 0x822bac5e90041) (w 0x1540b7459d8bda 0xee426a80eb02df 0x5ec3e344d582de 0x17ce0b782e082f7)) (q (w 0xb1c0b3816f080d 0x135410486930822 0x5bc34241678be6 0x8ac1c0416782ce) (w 0x274390416f9ada 0x126402485db127a 0xdae1c680fb06d6 0x173a1c0c38d1551))) (q (q (w 0x28e43db44078992 0x5cc30287450cb2 0x3ec39080b9093e 0x20845ad879705ae) (w 0xdac2e6834f0986 0x63c3db4411901e 0x10442e884330492 0x20343ea88191012)) (q (w 0x205c5ad8797071a 0xd3c26188211396 0xd3e407836b0b9a 0x1a5c035821d0fd9) (w 0xd3c06287b7127a 0x176c2e784070a6a 0x204407d87210b9a 0x173c2e685310702))))) (q (q (q (q (w 0x97612e8cce869f 0xdae09281291279 0x25fc1b4856b0739 0xe06377873d0de2) (w 0x13f21cec23f03f5 0x228c3b68be702fe 0x101e2f4878282ff 0x2f9c4ac81f31165)) (q (w 0x7b426841f387a2 0x10464b980111682 0xf7226ac58d0ec5 0x1422298c3d103f6) (w 0x273442645098b2e 0x127c64145358da6 0x24c426089328b1b 0x1a5e0c986828be7))) (q (q (w 0x10da361ccf31245 0x1d061df80df0a5a 0x1d46050824701c5 0x13b4218844b14ba) (w 0xaac2d9475f8142 0x1c8a3b5c0a1086e 0xb4c11585a1174e 0x1f443e685410ad6)) (q (w 0xaac0a185c10bf2 0x1543dd815b03c2 0x10dc225876b1a52 0x1d043dc8c4f0862) (w 0x1686050875f05de 0x16843a1804b1809 0x165465b832305de 0x14242ae855e8ed7)))) (q (q (q (w 0x1dac0718539003e 0x1d7c2ca80a1196e 0xe3c3af8c688a13 0x14e63a885a105de) (w 0x8a4602810717e1 0xe3c2ca83230e9a 0x34a4284815b03c2 0x1e4416887c7199a)) (q (w 0x349429c834d0206 0x1ee402a87bb0b42 0x1d7c3a882ef0e82 0x168421282430142) (w 0x1d443af85950646 0x146404341039a4a 0x40c0368a5d0122 0x1d7c3a88d251902))) (q (q (w 0xc8c1dd80878646 0x8a6277850a8207 0x1ae434a89bf1605 0x8a41e883f9009e) (w 0x112c22489b30f9a 0x36c02a87bb0206 0x2e6431d4103810e 0x1bd4114c4210896)) (q (w 0xbbe04380a106ee 0x8f21a6cbe309f9 0x8f6277828111c6 0xa0627788e11601) (w 0x2c041ddc36d0e19 0x1c2414088d70696 0x12419f84350f96 0xe241c783910096))))))))) (q (q (q (q (q (q (q (q (w 0x15408187c709de 0x1bd4177823d01b6 0x21c23180a106ee 0x21e04389c90646) (w 0x97a081c8e1078d 0x1d54338825f823e 0x26a400a42818ec2 0x1932177c189009e)) (q (w 0x37a1a5c63b06f6 0x17414682810c5a 0xefc2d8838f0696 0xbbc1b9840f0646) (w 0x27242ca83cd00aa 0x284043837701b6 0x2322146c4ef0172 0xdd4008425f84be))) (q (q (w 0x56c05083770646 0x3aa146c9c9051a 0x8a447042ef8a22 0xa342778323079a) (w 0xc8c1bb80110b2a 0x109419f42298142 0x26641d584d106f6 0x14fc19184ed1346)) (q (w 0x91c28e428d8b2a 0x2ebc05085950a7e 0xdde27686828697 0x6241e383f50f69) (w 0xe3c2bf812906ee 0xdde0b0805509da 0x1440a8804918d1 0x15416281610312)))) (q (q (q (w 0x11402481508757 0x58428683aa87eb 0x5442d589ce8757 0xfc0c483c700a2) (w 0xfd41d5861709d2 0x10c421b844d058a 0x1540b08377189e 0x416151810486ef)) (q (w 0x117462a42a380fa 0x178401f86170546 0xb408242a389d2 0x113419d80050546) (w 0x8a42f080a10862 0x3e42d9402d8696 0x28421b83c7005a 0x13a411485e1007e))) (q (q (w 0x13a401f83750696 0xb6114834b0bc2 0x343a082c3750695 0x224c41687a503c2) (w 0x245c4ab84891086 0xa8e1fd83f70ca2 0xfd40c5805d0501 0xe44082815b0546)) (q (w 0x15420780b906e6 0x313c04385e106ee 0xb43a08431089a 0x31a405082290696) (w 0x13b4634402d805a 0xb61a5802d071e 0xc8c082c5951809 0x211a114c491071e))))) (q (q (q (q (w 0x1fe428289c7014e 0xfb42bb88bb0c3e 0x1b8c26c865b07a2 0x25fc34e85950486) (w 0xb140af86551182 0x1d0c023812902b6 0x1094114849b020e 0xe3c27680550646)) (q (w 0x13b43a081f10bd2 0x118c05080870172 0x62c5d24087805a 0x10c42258a5c8317) (w 0x28400f80e3010e 0x42043c02d08c6 0xb400f80870646 0x1b4c411402d8142))) (q (q (w 0x7414640878a6a 0xb405080e9003e 0xf441b9834c81c7 0x7e00f8999079e) (w 0x3940718437090d 0x722071c02d0142 0x1644277837d0992 0x118c016832301b2)) (q (w 0x129400f40e581c6 0x118c00e80d0803f 0xb407280e101c6 0x367441740e58142) (w 0xc8c6b940e989fa 0x20820e4c0e30142 0x164400f82298bd6 0x3942078d4d1a9e)))) (q (q (q (w 0x28401681c901c2 0x183200fc0e309de 0xf3c00f8c030ab2 0x112405086150b22) (w 0x13bc23180e50b52 0x5ca00fcbaf01c6 0xb400f81c98bd6 0x118c277899f01ca)) (q (w 0x118c4d1859101c6 0x2ebc601401f81c6 0xb44f0865681cb 0xe34268846309de) (w 0x392140c01f01c6 0xe342688281071e 0x10ea072c01f01c6 0x118c1e68baf06f6))) (q (q (w 0xa0627783230b2a 0x1c340c482cb0271 0xdb442f850316fa 0x272421d804b0092) (w 0xf442ca87c709de 0xc8c21088e107da 0x1084140800501c2 0xf3401680e50142)) (q (w 0x38c277859508c6 0x20e2024c02d1912 0x202209cc89904be 0x17da146c81504be) (w 0x28430a84a91aea 0x39407184ef08c6 0x5841fa86848547 0x13441518c028697)))))) (q (q (q (q (q (w 0xb2a151c01f01c6 0x12c1b6885f0a06 0x16541e683cf0c9a 0x16544fd84ef0646) (w 0x38c23182a309de 0xcfc1dd84da8597 0x13bc2ca83cd0766 0x27821b6c3230842)) (q (w 0x19c4241815b06e6 0x1bdc37686591222 0x8cc31140e981d2 0x2be44e3805b03aa) (w 0x1bc42cf865912fe 0x13f45a581430dee 0x223c3b0882d112a 0x215c3f088911126))) (q (q (w 0xf341e888e101d2 0x8f4277840f0b2a 0x210a02dc3230842 0x22646288bc70e26) (w 0x16541e6814311c2 0x224c447882d112a 0xc8c210823d09de 0xa8c165836d00b6)) (q (w 0x118c00f80e50092 0x97a074c0b901c6 0x50c41c41d58bbe 0x3a40ea882f094a) (w 0xb2c1b6805b081e 0x7c07280490546 0x2c7c05c80e308c6 0xcfa00fc0e309de)))) (q (q (q (w 0x40c1c480450ffe 0x3304604404591c2 0x62415985f70a0e 0x38400f8161008a) (w 0xb40508323000a 0xa8c210846309de 0xa8c210828101c6 0x4dc13d401f81c6)) (q (w 0x1162778323083e 0x1261e387310731 0x1241f583991391 0x38c23184ef008a) (w 0x13bc53d4045803e 0x38a022c0e3008a 0x3e439240499722 0x107c21084490c5a))) (q (q (w 0x38c1918049026e 0x11400280e1003e 0x117a00fc0a1005a 0x2f0a016c4ff1286) (w 0x5ca022c9c70de6 0xf9c0224049852a 0x16e21a803c808b 0x214a050c0fb1981)) (q (w 0x3862f580fb0bda 0x1fca071c06b0f79 0xc641d740e580d6 0x38c3f940e98636) (w 0x17b4563885281f3 0x2a3a07cc0f9109e 0x22f41ec818112aa 0x12fc265885b0f3a))))) (q (q (q (q (w 0x40e18c8317093e 0x1862074c0e90f79 0x38607c859701c2 0x203407cc4c90dbd) (w 0x38c06f418181c2 0x21944c68d3483ab 0x130443683350f3a 0xc6424f89cb097e)) (q (w 0x15441d831d062a 0x8ce43080e1101a 0x1fcc07081d51019 0x15ac2bb886c83ab) (w 0x84400089890ad2 0x7842ab87110cfa 0xc6411581d5104a 0xcac1938329063a))) (q (q (w 0x38440680551076 0x21920eac8610fe6 0x60411981d504ca 0x330427280e1101a) (w 0x2e2c427418189ca 0x15a4081857683ab 0xc74514855110da 0x38440680551076)) (q (w 0x216c45e86c90e16 0x40e18b83190302 0x40c0c0c0f910c1 0x2194070880d03aa) (w 0x39442741039592 0xa942d940e589da 0x1ef408180e503ab 0x2032072c0e1101a)))) (q (q (q (w 0xd32081c0e104ca 0x27b2108c31b0632 0x29743be42338b82 0x8f6070880d08ea) (w 0xf4443686cd0785 0xc6418b8ab50286 0xf40818865063a 0x21b212fc0e5077e)) (q (w 0x4c410884a50286 0xf412f885b07b2 0x215c02a883b05aa 0xefc130810310ca) (w 0x2034430861701be 0x1792081c0e501c2 0x40c1b88533054a 0x40e070880d01ca))) (q (q (w 0x40e081861714f5 0x40c30c41318c0e 0x20341a287bc8207 0x127c295421181c2) (w 0xc64213823d17ca 0x4c442988570636 0x20ec3de817501ca 0x216c070880d00aa)) (q (w 0x8f608182110832 0x5d411e81e710d9 0x84420c885b0f7a 0x20ec09888530206) (w 0xad4072885700aa 0x2032081c0e1101a 0x3a2098c0e103aa 0x7842ab870f0dce))))))) (q (q (q (q (q (q (w 0x40c412831d0632 0x1fcc0c080e510ae 0x396070880d0262 0x392074c5e910a5) (w 0xb4408041038bd2 0x213c56380e88203 0x1692071c0e501c6 0x1c2c38c8557042e)) (q (w 0x22f41ec86c912aa 0x18241a88865109e 0xc6418b85e910a6 0x165c0e1885b063a) (w 0x134447d854101e2 0x38440680e50a9a 0xc12098c0e30fe6 0x1d620c0c6a7130e))) (q (q (w 0x17c0eac86517c2 0x214c563884f117a 0xc6418b86cf0bd2 0x70c3de885b01ca) (w 0x1fcc2cb80e1101a 0xf6c0ea421181c6 0xc6418b83c3117a 0x21940eb856683ab)) (q (w 0x2f8418182cf060a 0x86c3ac8825043e 0xc9c3ed805f0d5e 0x218441d87bd02ea) (w 0x1c6410886a70262 0x70c2cb81d512aa 0x15442d80e30fe6 0x1fca098c0e1101a)))) (q (q (q (w 0x38440680e30be2 0x300c31d867483ab 0x213c0ea810310a6 0x38c3f981c30262) (w 0x386070880d01ca 0x38e66080e30fe5 0x39407184e701d1 0x10c65640e181c2)) (q (w 0x3ec17a4043808e 0x4f440540e38bd6 0x2ec67f40e381c6 0xf40a140e581c2) (w 0x40e144893881d3 0x13c2098c4e7054d 0x68c02b41d581f6 0x68e518815a80af))) (q (q (w 0x11a2058c4230161 0x57a108c4db0892 0x185c4a34217942e 0x97e2f68172847b) (w 0x1eea024c0550091 0x13c3bd875702d6 0x1efc6d2877e809f 0x9ee007845084cb)) (q (w 0x2d1a0bcc1790e71 0x3ec53d428181f6 0xa8e17387068513 0x20fa0ecc4e503b1) (w 0x2cac02a82490202 0x2db453980b91022 0x2c92153c6590c62 0x174a159c4fd169e))))) (q (q (q (q (w 0x63c2e88a5d049a 0x5fc39382d70c0a 0x11c427a8b4f0d62 0xf941f087dd10ee) (w 0x21fa126c0e10eba 0xacc1268c35169e 0x17a40a1424d8f42 0x13f424f8b250567)) (q (w 0x1bdc3a2824d07ba 0x20a43d08c31054e 0x7c4276847d044a 0x7642728b7509d6) (w 0x12dc6cb829e849b 0x127c159829f96c6 0x13ac0f881d9049a 0x18142f485d2854f))) (q (q (w 0x1c9c55f817f05ae 0xf4c3aa87650d62 0x11cc2388ca907b6 0x1d1415384fb09fa) (w 0x2dd427581f109da 0x38412681d909ca 0x2e45958cce82ff 0x4345b6824914e6)) (q (w 0x1d343a78765031e 0x32a41ed8be70eaa 0xa7c27e418f81c2 0x13ac0f884ed031e) (w 0x9340ec84e516ea 0x5fe55f817f0cb2 0x2cac3ab82490201 0x29cc05c8ccf00aa)))) (q (q (q (w 0x1d343a5810d16da 0x87c5fe41018eaa 0x24ec10586bb12a6 0x1ee4272803f09d6) (w 0x404353824d00be 0x5fc37b86590c62 0x7c42728b7503b2 0x1e420c7c4ed09d6)) (q (w 0x4040c7829f80be 0x5fc37b86590c62 0x7c427681d9049a 0x4062728b7509d6) (w 0x1adc0bfc29700d9 0x1eea0c7cbfd0e72 0x1bdc353818f085e 0x1dc41ed847509fe))) (q (q (w 0xa7c02f87c70f72 0x13ac0f884ed13b2 0x63e272810116ea 0xf6c0ecc47509fd) (w 0x8963e382250ee2 0x8bc11a80ad027d 0x19241688bfd00e6 0x384460869d0ca2)) (q (w 0x1bb402f822480e7 0x2dd4080818f1182 0x11f427284eb03e2 0x1cc6a2883e815b) (w 0x30d41f083e510fe 0x20a461881d9136e 0x32cc3c088770fba 0x7c427680ad10ea)))))) (q (q (q (q (q (w 0x4042728b7509d6 0x1ce0c788c10dda 0x1e9c65481d90edd 0x63c46086ed00e6) (w 0x2dd427581f109da 0x14c2039c10109ca 0x35143ab82d115ae 0x1a7437684fb13ee)) (q (w 0x111c51b88c107ba 0x1d343a5810d0186 0x1d8c26a87490eaa 0x13b45ba810100e6) (w 0x1ce27581f109ca 0x222056c5451919 0x74c3978303053a 0x40624f80ac8113))) (q (q (w 0x87c04383031099 0x4044ac81fb165a 0x1ca404441018c2e 0x12c440e8055027a) (w 0x139408087e7114a 0xf5c1ec83d100e6 0x1bb461a84fb0d3a 0x13ac0f885ed1182)) (q (w 0x2d3c3e8408981c2 0x20e2080c4ed1202 0x4040448835015a 0x1bb427d8c35093e) (w 0x56a044c3d91182 0x1ee4056c06b073a 0x90458587ba827f 0x2f042b485af043e)))) (q (q (q (w 0x30d416b86ef0e7a 0x4fc2238101096e 0x7c427680890b26 0xf641e8807309d6) (w 0x1e4405687ac8113 0xf641e880730112 0x127c58387888113 0x2d145f881e10f1e)) (q (w 0x1dec0ad82d1176e 0x2b610f8241047e 0x1dc43c5810d03f6 0xf6404487790ede) (w 0x1dea044c07307a2 0x86402a81db1a1e 0x43451c80ad018e 0x13ac3bc876f0ee2))) (q (q (w 0x35143e840ad80e6 0x15a40bc8b670f76 0x40603685ad052e 0x87c1208dab0f75) (w 0x196435384470202 0x18e2080c4ff0dee 0x1ac0ad823f12a6 0x1cc27581f10f72)) (q (w 0x2f840e18b3a827f 0x4043c8806b02b6 0x7c430b80ad027e 0x18c432c807309d6) (w 0x1ce04484ff0dee 0xb3c03486251495 0x100408b811b0026 0x30c51b806b0d76))))) (q (q (q (q (w 0x1ea43cc87930f2e 0x1a9c27581f10f22 0x13fc37b86430cb2 0x12ec09e40ad81c2) (w 0x111c49d810180aa 0x1a416c8012827f 0x4f420081090216 0x35544048a3700aa)) (q (w 0x4fc41887b90fae 0x190c35384e5015a 0x196427581f10bda 0x2b607084ff0dee) (w 0x1de43b781010eed 0x1cc2c985ed015a 0x13fc37b86a70cb2 0x13ac0f884e50112))) (q (q (w 0xe544d08b4880e7 0x3841a140898c2e 0x741ab80d0815b 0x17a413a401d8502) (w 0x1bb427d84e11112 0x4b450185931182 0x1f3409287ad02d2 0x4062f5881c81a3)) (q (w 0x2cdc0ee8283042d 0x1f3408385eb0356 0x4b439487ad106a 0x426092884907e6) (w 0x6ac59b88db03b9 0x1f34051809d020e 0x212409687ad106a 0x56c084881d024a)))) (q (q (q (w 0x17a465188888213 0x42608480a5013a 0x1da4085c4e503f9 0x2e4c0b48165113e) (w 0x2222096c7ad0f9a 0x27409fc5ed0e42 0x20742f58055103a 0x4fc40e416580aa)) (q (w 0x59408489410202 0x342084c0a3013a 0x227c2f6881d1656 0x42427584e51112) (w 0x328a051c09d0146 0x346444842901ba 0x28342648b97072d 0x37627585cf0aa6))) (q (q (w 0x10b4131840b0865 0x17a4068881c8213 0x424068c00b0bd6 0x17b406e88888213) (w 0x3442168109103a 0xdfa051c0a30016 0x3463e687ad025a 0x2dfa06ec5950485)) (q (w 0x1862084c4a51212 0x339c0ad40bd817a 0x57c03280e4825b 0x19402c83e8827f) (w 0x596070862480b3 0x19720b4c0e10c4d 0x384359417981c2 0x6ae0708332831f)))))))) (q (q (q (q (q (q (w 0x2d820e9c0e10c35 0x38458941fd81c2 0x8660708bce842f 0x326a112c0e11795) (w 0x3841d4422f81c2 0x6b607081ac846b 0x15e2111c0e10445 0x3841d1424181c2)) (q (w 0x4860708120849b 0x4a131c0e10fb1 0x38417e401381c2 0xa0607083e284eb) (w 0x39a066c0e10199 0x38423540e781c2 0x18642ca81a281c3 0x7c214fc0a101f6))) (q (q (w 0x15409e42a7874a 0x5ee1d0817a827b 0x313a128c4e704a1 0x13ac1af405b80b6) (w 0x13f425182628567 0x149c57442cb91a6 0x2cdc22785c303ba 0x16543718243079e)) (q (w 0x4a43d6805d0ed2 0x125424e8107008e 0x154424838f10ce 0x13b41df80df106a) (w 0x16544eb41dd8f9a 0x1f3402e876911c2 0xb563a1815b001a 0x11640af84d30a09)))) (q (q (q (w 0x24142bb844109fe 0x2ae434e86a51182 0xb5e0f8815b1ada 0xb5c16686130da5) (w 0xf4409b88bb15c2 0x1b8c1e5865b0486 0x41c1c7800d0b2a 0xb1416a8491008e)) (q (w 0x37c212812900aa 0xe343a1815b077e 0xfb41e542d589da 0x3427682d50b16) (w 0x41216ac425071e 0x22fa082c38f001a 0xb5e276838f0b2a 0x20d441c87ab1065))) (q (q (w 0x100442242d99046 0x1a2c482869d09fa 0x77416c82bb0d22 0x272c24f82c5020e) (w 0x1b8c02a84c7010e 0xf440238cb702b6 0xcfc22784330492 0xe3c2ca83cb0766)) (q (w 0x4a407982d7001a 0x13b41df80df0016 0x113c545810505aa 0x16541e583b3067e) (w 0x4a416a80f305ae 0x13b41df80df020a 0x2e1c7800b001a 0x3ce005838f0e6d))))) (q (q (q (q (w 0x14b20eec2a50bf5 0x2e00580f3158e 0x1e42079c425060d 0x29e3dd87d1014e) (w 0x1a6c3a981131011 0x90c32d83ed026e 0x56c00685ed01e6 0x22fc09781290c8e)) (q (w 0x13b42ca83cb079e 0xe3c00589c90036 0x272400d85e9020a 0x249a005c00b071e) (w 0x185c43f83d903e6 0xb3c110830281e7 0x1a414b829d019a 0x1a9c32c86430026))) (q (q (w 0x234c51b86f70236 0x1e3c0c680c301e6 0x21fc3f588a904fa 0x21340ba82b503e2) (w 0x104412b401380aa 0x147c5fb82a101a6 0x185c1558cb70386 0x30e2066c67309d6)) (q (w 0x70c22d40f389d6 0x4c41c8105924e 0x1f4427580f3019a 0x139445184ed10fe) (w 0x3361c684988027 0x7400285971b21 0x4c00381d4800b 0x10cc37d801f0c32)))) (q (q (q (w 0x1794148827705ce 0x76137826100aa 0x9842ee809f0521 0x7600e82a5003f) (w 0x13da04fcc410d75 0x2cf43c540f3838e 0xdc0ba816d113e 0x21243e6886707e6)) (q (w 0x74c3688058806f 0x128425180e70356 0x44e4e8884680b3 0x46e41181750f71) (w 0x4de3e881751099 0x29f20b6c6890021 0x203c07881f70b1e 0xc8418f851d0bd6))) (q (q (w 0x27220b6c16d0022 0x17a44818a230642 0x3c40ad816d0426 0x63628e8011063e) (w 0x17ac191825b041d 0x24f428e801102da 0x3ec6a4416d831a 0x13942f989b081f7)) (q (w 0x24cc2658a3a831b 0x5b6007816c83e7 0x2e7c2a081dd1911 0x1f0427581d50f9a) (w 0x87c27387c709de 0x1eec0bf830483bb 0x774644821f00aa 0x13ac0ea86f70d4e)))))) (q (q (q (q (q (w 0x32220bfc4ef09ce 0x5fc27e89010dca 0x1f1c27784eb03aa 0xc1409e417f89ce) (w 0x129c5c7879083bb 0x18d424f87c70f8a 0x5fe27384eb02fe 0xa420fbc8ed1911)) (q (w 0x7dc0ea420f854a 0x7de27784eb09ce 0xc14668836503ad 0x1f320ebc69d0dda) (w 0x1543dd86e50f62 0x13bc0ea8c8902fe 0x1a7a109c4e709d6 0xc142e885691632))) (q (q (w 0x322409e8a8b0b5a 0x31ac0bf84ef03aa 0x1f4427387c709d6 0x88614b821303ee) (w 0x1bdc64486a703b9 0xa5c11087cd1906 0x7dc63582130f82 0x139c27581d50f8e)) (q (w 0x94c4a241dd89de 0xc0c0e38011059a 0x1ee43538c5918c2 0x1efc27e8bbd0dee) (w 0x31ac3e882130f8a 0x4f40ee87c703ee 0x13ac27781d51912 0x7ec48041dd89ce)))) (q (q (q (w 0x1f1c0bf81dd07a2 0x8f20bfc4ef09ce 0x17c2044c0890a52 0x19d20eec1c308ca) (w 0x1bfc0ee41f78dd6 0x17ac40884d103bb 0x139c27584ef03aa 0x88627781dc8427)) (q (w 0xa940fbc1f717ed 0x20440e182130442 0x139c27581d50bd6 0x7dc268421389de) (w 0x13ac27781d50386 0xa2c5d441f789ce 0xb4c43f8b69041e 0x20a42f58811006a))) (q (q (w 0x84c0ad84eb03aa 0x88627384ef10ea 0x17ac40882a50a1d 0x8ac0fd887a847b) (w 0xb2c1e8823d043e 0x3941108a9f120a 0xd43ee88770172 0x20a42ea85eb1022)) (q (w 0x115447f803f0f02 0x13bc43a84eb03aa 0x56c0bf806309ce 0x23b443f42218426) (w 0x57c3178bfb05a6 0x17ac40880350442 0x7540bf88290baa 0x21d4109815b09d6))))) (q (q (q (q (w 0x17da01ac4e709de 0x31640e3897518fe 0xa94277803518c2 0x13ac27781d504f2) (w 0x4640b4403589ce 0x4640e9421380d2 0x2ddc10288b28443 0x8f627d8079093e)) (q (w 0x1a405d805907f9 0x2e34185405982be 0x90e275817f020e 0x325a02cc3d700b1) (w 0x1f9c02c82438486 0x1bb432c891116ee 0x13bc0ea823d0dee 0xd40bf84e709d6))) (q (q (w 0x8f62f8815a80b3 0x19640af806b0172 0x90c12dc4ff0dee 0x2ddc275803502fe) (w 0x7dc0ee405980b2 0x56c0e18181052e 0x13bc0bf861700d6 0x1bdc273805501c6)) (q (w 0x16602c803519a2 0x1c8c62d82410b45 0x232416f41818d9e 0x1964181830501da) (w 0x57a076c1810d4e 0x150c08c85a50c9e 0x6c40d980e502d2 0x1a64381834901da)))) (w 0x39c13181ab0d52 0x11dc25284a70946 0x1a403283d908f2 0x1cb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3874194599633979097127),(1,1925234),(2,968376186211197042),(3,1013432524591038578),(5,14698537099),(9,138553432170620),(10,123709487775768),(11,708186330525489717430808944659),(12,343044507442818028933417495343861007515680),(13,14362787926),(14,1135009922716500082),(15,846779546632380530),(16,14362001441),(17,123707273224246),(19,7674750846158937096327),(20,7416311777694326096007),(22,240186967199498103152342990870),(25,12953542816),(26,122609975541792),(27,1080985969245421601),(28,114859759342597481028870176),(29,86745039536134485736423450),(30,995415378846400626),(31,123160269013145),(32,544759510679549847462585991314),(33,56825823015510043947835531),(34,309519165923789312967666040849),(36,14362877985),(38,846779546564911218),(39,105563317993505),(42,1581239),(43,4543774795936617945874049187004552),(44,4523509711143261251141667853172761),(45,8154442781860782784658),(54,1974456),(56,16174735513),(57,4523519615572336181932372437622816),(60,12987070831177367224352),(61,139102986150002),(63,981897974504611871),(67,1135012671697158205),(68,581902246621351036207490269359),(69,66496823744058005826723980),(70,42041784819369028507202486142413168672),(71,356564514194065579107261063184),(72,1080987620459036702),(73,708167596529302768272017711126),(74,123709823328401),(76,309520072839559989372977274906),(77,127242468005662085500534803),(79,113262584062016),(80,14429839474),(81,131956093378672),(83,792357794553531445545344958494),(84,64987511238522682488291475),(85,963870385479475231),(86,2028456387322359838346022978994186),(88,64987621918987124745617555),(89,128657223237738),(94,999901933895573618),(95,309519165923789306371334471709),(98,70730351788226114403623059),(99,117659959230487),(100,106390084321065885076414496),(101,63145672581771598898732953907856498786),(102,8191345281056015335538),(104,4868320581252266096779788510707734),(110,8191340773607560724625),(111,999901933895303246),(112,16617317561419300461217300369379508230),(113,123160269160512),(114,10322970482954440877665377641899041991668630020121),(115,14315123814493904920648),(116,1139530566922256498),(117,123158188458017),(120,124258102993071),(121,1499271),(122,6125535305539846938154099674529826),(124,15772082290),(125,14430003314),(126,7464550728467797728579036809797680),(128,131953610088560),(129,626468994545467945446198362176),(130,102816618766367),(132,309514329630138468605683499040),(133,1013430325701976209),(136,132505580994674),(137,8633941019883402027051),(138,940939013525403961419945697309),(141,864793389546553377),(144,222853085496281290389990891538),(150,101167352135726),(152,1013428126678753425),(153,873798944769122442),(154,279803768724232379098615513114),(155,1135012667535925281),(156,5111707018196975146580953457221654),(157,1974327),(158,123160269086784),(159,1012721393246282214481181491225),(160,8154429267762761384050),(161,16980344946),(162,995415928601813106),(163,1900733),(164,15570837618),(166,7674534665130150518817),(170,67707963330606158870315041),(172,94905288935630121780789279),(173,1425454),(178,1823976541990764550),(179,1139532212229529633),(180,1841990940500246534),(182,107213860454534),(183,34156139369243294849949728),(185,12214255649),(187,85772108693537),(188,1747451636638908488),(189,123155772538913),(190,1013431974969450641),(191,122609975164958),(193,129758144053362),(194,123155504037921),(195,102266796138554),(196,123158188392481),(197,66496713050082214595928203),(198,123709756563642),(199,1837523629186318408),(205,8301904116411758010391),(207,1032479775902164654429017956383),(208,9298240005716868702286),(209,131955221184624),(210,927841584635306015),(213,1769969634775760968),(214,247605841542286926641138581510),(215,23757471843),(220,1819509227992186914),(222,940872213031940002235445379123),(223,91284746309640615218200616),(226,71032767692543465094471831),(228,12214755361),(229,37782879758955350617096239),(230,12550856854),(231,927847086555775009),(232,64475265903537215234865257122017591328),(233,1751918947952836614),(234,1008928926708908146),(235,68457533955205107709237806143256150048),(236,12986944724889504055321),(241,72539681625894416395108392),(242,896344759624742151614636867626),(243,7084112724291507142688),(244,139102583791803),(245,544759510605758367568120414354),(247,1013393482733314071),(248,14362820694),(249,1139532766213857466),(250,874019823468965312253410017312),(252,132506856202414),(253,16174940336),(254,7707625168855826912316079257256008),(255,842274297670393970),(256,1013432524188598350),(257,8191322758106049495070),(258,2072796),(259,111225344855126641490624546),(260,16980386015),(263,12282380438),(264,623989487837079861888829456534),(265,123616022718820312592637962),(267,526983834202898504),(268,14942272545964605792262),(272,117571393418083533951418374),(273,14351832620417824284678),(274,15089702383366206349318),(275,1657522582549143597),(276,138550679928947),(279,18943669318712983088976300106284654626),(281,1085491219281756274),(282,2535581007247792759326507889188896),(284,1013409982253522998),(286,12282150958),(289,4868330492028312274519237054423067),(290,1139534413803561105),(291,13893034119),(294,63140865388219903370051416335550390344),(295,1139542662825123954),(296,8302003220901657059485),(298,95665095450673),(299,12282388594),(301,453115374076562123746493849626),(302,510089633793168602180895555615),(303,12214525985),(304,102816619585650),(305,15052993577442018426905),(306,107215269855265),(309,8855365002463449587776),(310,8855274878243026100282),(314,15052993577442018517068),(316,113261912416334),(317,123158390112289),(320,279804675603033005059505266722),(322,127556637737075),(324,15772344434),(326,4422025862299828705672540457263126),(330,14362787895),(335,131955824672880),(337,7158178974345475440754),(339,963856642323038294),(340,134155989565554),(345,70730241089747271422132338),(347,121510397894811),(348,1974467),(352,15570755737),(353,15235530867),(354,105563586183201),(355,123709890822174),(356,68010010327060885093359730),(368,105563586428961),(369,2973983),(373,8302021228153206439969),(375,8191291223013388910625),(376,113261912899638),(379,106113073422369),(381,1049460773397913753),(383,8302034746099048382621),(388,1053962164874338334),(393,940910601039015841510602686524),(418,100612964999199),(419,9298140911124588765262),(421,67707963380147953391984673),(423,986406528108871734),(425,14362787955),(426,927847080649941023),(428,963883583378350214),(429,15101091926),(432,1058470171944280203),(436,111225787599529900205940815),(437,8080493645739030790198),(448,874041282935375731036481249340),(449,827043686533867342118183862342),(450,279807093454649707523289243680),(451,37782326473739374294351901),(454,120410953375858),(457,309519165923766794971609792538),(463,8302030246898272804978),(467,14362878134),(472,139103389237362),(476,105563586494497),(482,1013426478417846350),(484,57491443542417847953778846112267100186),(503,14899765334),(504,16980385967),(506,8117481711128026448011),(507,981886983817388059),(509,86446239720617418101612566),(510,57491443542417847953778846112267059206),(512,11806740428032691372064),(513,8191336271657335070835),(515,117657945661464),(517,2007154),(518,34155991687204313848209440),(521,14362820723),(522,1085484072456175761),(523,309512515282083774287235506198),(526,453138950417373309717425946650),(528,118211795902578),(530,120410819158130),(531,16980549746),(533,118211661160562),(537,134154512908402),(538,981901281160478835),(540,34458075608697675058839570),(542,7600923335263932358715),(543,7674638254519522304135),(544,9298240005718076661856),(545,8634004010904221769771),(546,12282290222),(552,1008913531800797217),(553,9003002017000365203609),(560,878307490922766367),(567,968379483471134753),(573,11585037196439035723823),(576,100616521768991),(579,1253490),(597,70730351788226114403811475),(602,29319845736439718850330655),(606,8043618185727237677083),(609,1139532216458084546),(612,15772442738),(614,6899802945829750341772),(615,34156139261156903793131568),(616,15705333875),(617,1080992561818869790),(619,1139532215182966941),(622,13490380953),(623,134705409581170),(636,14898815007),(640,13577312604387119996975),(641,124808731189362),(643,134705409843314),(651,999917329071677587),(652,16443416690),(653,1507442),(654,124804368777350),(655,12282175623),(657,8634076146574324023435),(663,986391135013650589),(667,9298028296396704841807),(670,7416298266895443984529),(675,66497856761726133561598091),(677,819738705199775883),(679,130854166061105),(685,896306371543924372040243961903),(688,15168323698),(689,8855491110951476633678),(695,279805884528870633537433624608),(696,122060220342407),(697,111234162421339913628229664),(698,14362239009),(699,139104060407922),(701,139104328958140),(702,118209782186017),(705,1013430327111688306),(706,15772303474),(707,8855419053355559501905),(710,12987503185538090393632),(716,58034195383254618657267743),(718,14361747489),(723,111225787599529898595065903),(724,8191336271657536372851),(733,986406530122874994),(734,1499250),(738,14094393458),(739,124259244089458),(740,129207046316146),(741,129758144315506),(742,120410953269362),(743,124259512541298),(747,9298240006266491060338),(748,139103388975218),(749,120410952753266),(752,117657945956491),(755,139104060145778),(759,213862662717494),(760,12282355862),(762,8080601748622762098766),(767,1925175),(773,109411771653779054783848495),(775,4103680161037077476063644573151854575995183151),(776,309519165923766780675810918429),(778,1103501769634365555),(782,309512515282083773737479692314),(784,1135020364116910111),(785,1747451633954258978),(788,8855365002462174257199),(789,927827288299659292),(792,3547451),(793,792357796324364807038459904032),(794,1135030266030170142),(795,8265006121920630620221),(798,106665178759351),(799,104579868404599722252656671),(800,343044507442738779007729504566237886537760),(801,3547417),(802,104576031409769848825667615),(805,5131929998821941100668092343787657),(812,3547423),(815,215511930159158),(816,66499000721085074328666226),(817,224308023181366),(818,16980050034),(819,7933045819780464394354),(820,1013431976714576029),(821,3350823),(822,105565331021888),(823,122060220735638),(827,19647258394225192691089440),(829,856711332602670283501880361034),(830,3547439),(831,109412398870107956041179215),(832,9298212975317508284491),(833,1013431976647196829),(834,123158188490785),(835,1499311),(836,1597554),(837,3383611),(838,123159128162400),(839,37782510941182860168790047),(841,1013431975439179921),(843,1013431976647172241),(848,896334482500680606894753439774),(851,3547457),(853,14429905049),(854,3219811),(858,3219787),(862,1288112508703596570),(863,123157516910679),(864,101167351906350),(865,8265006116423945207841),(866,85767208951836),(867,37783211921949166198521888),(869,3481935),(874,120410952876146),(875,139102986403954),(876,101167352111155),(877,139103321997426),(878,1139534415682338973),(880,12802603372845937917984),(881,129206173646962),(882,1974455),(885,129204361674891),(889,3023201),(890,80273610948638),(892,117658214096924),(894,1017933924591100018),(895,124259243778183),(896,968376736503881842),(901,3416427),(902,16980443250),(905,1581170),(906,842273745968218226),(907,1851506),(910,1139544862318485724),(911,8633923006042635354226),(914,15101296800),(917,777497074875311477968066723887),(918,657604719695413264),(919,26296350451642499535708185),(921,2842959),(922,41875550224953368170963243486224515120),(925,6774919089568276229852973167591478),(926,3416445),(927,999917329071923347),(931,3383659),(981,309519165923766780676683456544),(1001,940939013525403965817992208413),(1007,7932820613957418115208),(1109,7600900817820719300686),(1120,3383583),(1123,4612122915974116999197),(1124,10551947470165694996502),(1125,34156139369260888915304480),(1127,8264979067335235330075),(1128,3383599),(1129,12986944725439260139551),(1139,11806425149669892284448),(1141,66196547657538609962229900),(1142,2072759),(1143,8855364996965891448886),(1147,309514328670813196232205615135),(1148,128105319366710),(1149,127558516924591),(1152,1080977166776803358),(1154,3514721),(1155,3579078226246335963158),(1159,707150362641645626),(1160,3383643),(1161,2892123),(1162,9298086840439994327101),(1163,3416379),(1167,1134987379708313724),(1168,864771402066083904),(1171,11677589535),(1178,1013431975439507601),(1180,117660630564928),(1181,14362787870),(1183,128649974636591),(1194,3383631),(1195,3416411),(1200,1548472),(1208,2072808),(1210,927821796849270862),(1215,3481969),(1216,1135030266030686301),(1223,12550873242),(1237,32644945066126123295170586),(1245,109412398870107956040917039),(1246,14020088508102268911676),(1251,13577366650333239574576),(1253,1013431426891710658),(1258,232),(1260,708163969013839111175342243872),(1261,309514329630138465305336471574),(1262,860217),(1263,1053945679448522926),(1267,12953477280),(1272,123709957972128),(1282,100065759387672),(1285,309519165923789306921090285597),(1286,999919527894032538),(1290,4612208486017445355549),(1292,8633918497494601515146),(1293,70730351792736862400528588),(1294,1999037),(1296,76473413581743948660539586),(1297,13826023471),(1298,309519165923766794971811274812),(1299,73752592532275843088703636),(1302,85771571437601),(1304,131955220676655),(1307,29319698112917294823981078),(1310,12765709902292852490266),(1312,113261911916591),(1315,113261912186927),(1319,927825089276403736),(1321,15772401710),(1326,16376062105),(1333,12282355761),(1334,111225344855148633803726895),(1336,1562802403186180128),(1338,1507445),(1341,1925342),(1347,37783212016548400826384464),(1349,1999089),(1352,8560307185777238417582),(1356,16980345019),(1357,10551947467966604615705),(1363,1071986469458690123),(1367,96718234826095207838384153),(1370,123709823836368),(1372,34156139261156903793066016),(1373,104576695564619044209549341),(1374,999917327058411603),(1375,2072729),(1378,1818831),(1379,1761487),(1384,8377184878184582828580199610146858),(1385,4612172457219889520669),(1397,19647258430245742634549270),(1402,113262181335098),(1403,1445724207648178236),(1404,13577366650333239771216),(1405,958521),(1407,8191340768109532520602),(1415,15089945614032249954338),(1421,14020088509751939129436),(1422,122060219768903),(1426,9298086840441269624910),(1427,1558361475721682970),(1428,130857052070089),(1430,8892402627796627103889),(1434,999917328065290393),(1439,123709488234656),(1440,8781668110263102259334),(1445,29319845686869884500394006),(1450,123709488152726),(1453,995415927595483293),(1465,12953297049),(1467,241),(1471,11806479192865622130720),(1474,105),(1478,102816619405466),(1480,14430109903),(1487,34155991763780352463994912),(1488,1957934),(1492,2072760),(1501,279807093454708262015361998880),(1502,309514329630138468605683433504),(1503,1818670),(1508,91281500304216125042147366),(1512,1013431425616593053),(1517,104576695564622343550132250),(1528,19647258443765338347929626),(1550,113262180384815),(1551,1071985919098724522),(1555,13825605679),(1563,119861130215514),(1564,138552827887740),(1568,113262583087151),(1572,129205167063215),(1577,119857236893723),(1581,12322906976431257542726),(1583,16376193191),(1584,102816686727334),(1589,1135026959375114270),(1595,8191322758107861549202),(1596,1013426478418247825),(1598,8191345281055142944907),(1604,12214755358),(1608,8191340768109532520587),(1610,12765628834750780792858),(1615,13355929156955920621615),(1619,13614206068893428342816),(1623,1080981022584717456),(1627,12282355882),(1630,114908629901446),(1632,1818799),(1633,109411071762566),(1635,123709756276893),(1637,828750302903738504),(1639,927841588460568607),(1640,12987016787981637378080),(1641,1008919579114192929),(1643,856725237389638869256136818714),(1644,309519165923789313519502458912),(1646,869283245211238416),(1650,128658095661235),(1651,101167352135855),(1653,123159664549984),(1654,12765628834200420999194),(1656,15101288623),(1658,264946977058590268120166260767),(1665,842273747042017419),(1669,927843781712404511),(1675,14027399352),(1680,104580717400684026562592794),(1681,11806749441829015871520),(1682,14362239006),(1684,7651278878),(1686,16376463553),(1688,11585361481450796834863),(1693,16376537272),(1698,16980517057),(1700,14899929283),(1702,119858982183002),(1703,123157517066336),(1708,1053965470992777249),(1710,117661569540174),(1715,13577312604388730609711),(1716,1008919572671488031),(1717,123159127523375),(1718,11806425149670160719904),(1719,1008926176184057889),(1722,12416376971),(1729,1414215499172503602),(1732,87971199107208),(1735,8043708243427744768027),(1738,123708950970513),(1740,8302034748847827452049),(1741,12765561280206010277919),(1744,8302034738949941076113),(1747,12953321629),(1750,14056981969858187427872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6407281f509f9 0x13f448983fc81db 0x56c2a780ec8303 0x26a076c61700d6) (w 0xa5c0778ce70492 0x70c10d821f060a 0x106c32988c10d3a 0x56c07081d302be)) (q (w 0x39c251806b00ca 0x474110409b88f2 0x1a423c80e70136 0xd402a80e30c2e) (w 0x13ac27781d502fe 0x1faa04dc05909ce 0x127c252809b040a 0x5fc27582428137))) (q (q (w 0x3b423c83c90dca 0xd402a80e300b2 0x13ac27781d502fe 0x1bb4488845509ce) (w 0x1f9a04dc09b09fa 0x164076809b0dca 0x5fc01a805501c6 0x22ca04dc45509ce)) (q (w 0x16dc1268b7711da 0x255c39e8485192a 0xf4c131813f0ca2 0x38c076809b09ea) (w 0x11dc23c845500aa 0x7540bf803500b2 0x38627384eb09de 0x5fc070811d0425)))) (q (q (q (w 0xd404d83d304c6 0x2ddc3f3409b80b2 0x38c02c80ed0136 0xd40bf845500aa) (w 0x23e44ea405989ce 0x6462488088137 0x87c2f585fd16fe 0x31242bd40e1860a)) (q (w 0x1a405d816481db 0x3b440488c90372 0x8c416680e11042 0xc040ad821f046e) (w 0x1f5414b88e7060a 0x2ee032859b0bd6 0x208430282f901c1 0x1694115815b1752))) (q (q (w 0x17dc2fd85d10a82 0x19644bf873d0176 0x1bdc37886ef0d4e 0xf642cd85eb09fa) (w 0x129410288208177 0xd40bf80bb093e 0x7542f580590136 0x26e27384eb09de)) (q (w 0x56c01c80891011 0x87c11586a70e7a 0x2e7c00c86f70dde 0x17ac41084a509fa) (w 0x662a083d90b36 0x1cf418682cd0c09 0x13f45cf86ef043e 0xf645d48821094a))))) (q (q (q (q (w 0x17ec40e85d10a82 0xabc01cc06d0bee 0xd402c809b01c6 0x13ac27781d50bd6) (w 0x1a1c493405989ce 0x2054044c17f006a 0x13bc0ea85eb00b2 0x78a02cc4e709d6)) (q (w 0x1b62528bbb00da 0x56c03688ed1151 0x148401a82a50d0e 0xcb40da81b7065e) (w 0x206409e88910662 0x13bc0ea85eb00b2 0xfa02cc4e709d6 0x208a036c4e70d0e))) (q (q (w 0x1dda04dc843023e 0x16455f80bb8bd6 0x13bc27584e703aa 0x6440540e18112) (w 0xac42fd803911f2 0x2ec2f5881501c2 0x75401a80590112 0x6627384ef09d6)) (q (w 0x205a01ac1fb1039 0x13bc0ea85eb0d0e 0x1a3400c84e709d6 0x66273801909de) (w 0xe607580550391 0xe42f5806d102d 0x139c27581d50032 0x2dcc516403989de)))) (q (q (q (w 0x1660b083110476 0x1b606c80251b11 0x13ac0ea81331911 0x1efc27384ef007e) (w 0x17ac0e187b68113 0x185c0448043043a 0x1a1405a84eb03aa 0xe401f80590312)) (q (w 0x10e00c84e709de 0x164021817501c5 0x6401c84e7007e 0xfc13b8a1c807f) (w 0x139c17b80ea807f 0x6600c8039007e 0xe613982670865 0xd6a01fc0150f0d))) (q (q (w 0x64660404388aa 0x1efc0b5875a80b3 0x2ee0b08da68113 0x642868935058d) (w 0x56c6ca862a81c3 0x584070816300b2 0xbdc01f80bb02f6 0x2241288c268177)) (q (w 0x6140bb82f7007e 0xfe02c815b0176 0x1665e88403073d 0xc3c01f82ad12c1) (w 0xfe0b0803f055a 0x2bfa014c0d90051 0x14440c440898716 0xfc0b08019029a)))))) (q (q (q (q (q (w 0x144c0138bd08177 0x58405d80eb009e 0xbba013c009007e 0x2ee01f81610032) (w 0x144c5e8814b0051 0x1b40c440298012 0x58401380bb0052 0x14443424027807e)) (q (w 0xfc0b08019004e 0xa608d882e804f 0x1b61dc8131009d 0x6241708bd10a19) (w 0x2401f81610032 0xee2013c02706de 0x9c01280eb0262 0x1b2012c009007e))) (q (q (w 0x3622013c009007e 0x940b0802701b2 0x642b880ea804b 0x125a012c025007e) (w 0x9e00c8429024a 0x640138c7d0d85 0x9e01f8685004a 0x17ac0b980db0cdd)) (q (w 0x2d6c00581290282 0x9400c84510d86 0x9c01f868501d6 0x2bc29e8b5a8017) (w 0x9c005800f01aa 0xfc0c4868501d6 0x9e09b88a28017 0x119a05dc0b50315)))) (q (q (q (w 0x20c1b380bb091e 0xe2c475833f0056 0x3ac0b0801900a2 0xc8401f81890d0a) (w 0x2d6c01587de8177 0x364134815281b3 0x1b0c05784290152 0x3ac01281610176)) (q (w 0xc8401f81890d0a 0x4a409286c28153 0xfc342800b0152 0x584286400b804a) (w 0x2a600580190982 0xee4170800d0215 0x166437a40bb807e 0x9401f80a90176))) (q (q (w 0xfc17540a98016 0x2c0548683001e 0x1432005c1610032 0x6402cc2ff00b2) (w 0x2ee0b08b3e8153 0x4c206cc22b0395 0x15f40e440e3801a 0xfc07180ed858a)) (q (w 0x3b601f80ec81c7 0x6463c873f0021 0x3be00c8d49004a 0x17ac07680fb0261) (w 0x38e07180ef02e6 0x940b08cbd0fbd 0x1cb40b8892081df 0x58402c40fb8dea))))) (q (q (q (q (w 0x3bc07d800d0016 0x6402782e1004a 0x120a02cc03f01c6 0x1b244ab86450c6a) (w 0x10d2071cc5b06f2 0xcf41d983b70116 0x2dc0c586c28117 0x22c19f82110e7e)) (q (w 0x1a1401281610032 0xfc07580db0312 0xcf45bb84088237 0xa2408d80a5086a) (w 0xf442fe80e31ab2 0x334c0058d6f0052 0x1641b3831f0682 0x102208dc40f007e))) (q (q (w 0x10d430a833d0e3a 0x1f7c052864a823b 0x47608e8288824b 0x1b244ab82f30cf5) (w 0x4746ac8c5b06f2 0x135c09286c300a2 0x584207811b004e 0x35bc0c4868507a2)) (q (w 0xc7c1a08cd30016 0x1640758367004a 0x6406d8469007e 0x46e01f805901d6) (w 0x5cc23185eb0b09 0x29421a411d8236 0x2ddc204833d0116 0x6408e84690512)))) (q (q (q (w 0xd9c34280eb02c2 0x22e02c803f0016 0x1a426782370359 0x110444f827f03be) (w 0xaec15e889b0f8e 0x4ec1bc82d3147a 0x11fc4de87cc823b 0x1b0c018811d023e)) (q (w 0x255c39e846901aa 0x1b2409d840f0c62 0x356462d80e30d9e 0x6401382d30116) (w 0x35bc01480eb07a2 0xfc02c8cd30016 0x46c0b980250682 0x4762f581428117))) (q (q (w 0xc7c1b3817309ae 0x46c02c803f0d0a 0x1084233408b8116 0x6459a411b8032) (w 0x4c62f5811a824b 0x3ac092813b02e5 0x35d46654133807e 0x60c6ac407d80fa)) (q (w 0x41c023848906f2 0x3dc2048151076a 0x58403e80810056 0x1a140288cd301d6) (w 0x289469441378312 0x188a09ec7cd0c6a 0x1cd40e981df046e 0x1b8c13f824b1ab2))))))) (q (q (q (q (q (q (w 0x1a40ac82bd008e 0x3dc318815107ea 0x1f409b80810dd2 0x47c3f1889b113e) (w 0x9c169813d02ea 0x5842d4805b023a 0x334c0058d6f07a2 0xc4075812502e6)) (q (w 0x4cc0c4868500a2 0x11b401480250d86 0xfc02c8467081e 0x5cc098808b0032) (w 0x164075808b024a 0x3542364031807e 0x3ac00c808b0062 0x11a2018c03f00b2))) (q (q (w 0xcfc1d98151014a 0x643ef853d00ea 0x3ac05780d502c2 0x16413d81890d0a) (w 0x36c336405b807e 0x2c00c843508d2 0x2af40814075807e 0x12944ab802719ae)) (q (w 0x356462d8cf50d92 0xeb41da80750b96 0x641a08367067e 0x35bc01480eb07a2) (w 0x2c04d884519a6 0x16c13d80310f76 0x356203ac03f00b2 0xed416685cb144a)))) (q (q (q (w 0x3dc19f83f50082 0x129403e80810056 0x35bc0b0811d004e 0x1054424884519a6) (w 0x1b0c028803104f6 0x624342802500b6 0x164075812502e6 0x11b4005803d007e)) (q (w 0x1d400c8467081e 0x2c00c80750b52 0x17ac03881728063 0x114a02dc03f01d6) (w 0x16c01e84210a32 0xc419d833d0812 0xfc02c80eb0d0a 0x2ec018cac70016))) (q (q (w 0x16e132806c80b3 0x3fc052826f029d 0x3540b0801908d2 0x3c19f8053015e) (w 0x35429e80190a2e 0x330c3ef406d815e 0x584036818916aa 0x11bc06a8025007e)) (q (w 0x722036c03f01aa 0xf400c89d505f6 0x3fa038c00b158e 0x11a421a80b703d6) (w 0x2c0b0801901b6 0xfc03680590d0a 0x46a03ac1c900e2 0x8fc0ad407d944e))))) (q (q (q (q (w 0xef42b485811356 0x9bc07f807d067e 0x3564179837904ee 0x20c04286e30056) (w 0x1040838047059a 0xc40b081510696 0xa400c845507de 0x2b1c669800b1ade)) (q (w 0x9403686c300a2 0xfc02c81890d0a 0x1a1405a807500e2 0x3aa005c03f00b2) (w 0x2e01f800b00b2 0x49c015c0b50999 0x2c01f80eb0d0a 0x48c015403182c2))) (q (q (w 0x940b080310d86 0xfc34280eb0016 0xcfc12c80b08057 0x48c06a80af0a7a) (w 0xac02880530d86 0x3ac342818904f6 0x2e0058025007e 0x3662015c4610f7d)) (q (w 0x11541f781610a2e 0x5f42cc40318032 0x11541f780310dea 0x2c012803f0032) (w 0x3ec07785108063 0x58400c803105c2 0x16c0058025007e 0x2a2012c00b007e)))) (q (q (q (w 0x6428880ed198e 0x94006800b02c2 0x960548b3e8017 0x148a018c0690449) (w 0x284059403f893e 0x10602a881b0bd6 0x11e02a8ac70165 0x199c029c33b0b75)) (q (w 0x21e4020892680b3 0x101a020c7cb008e 0xadc2e240478032 0x130a02dc019131e) (w 0xa9431e406d8a92 0x281402385bc80e3 0x17da023c0190f06 0x102c2498075931e))) (q (q (w 0x1c400d407d8b8a 0x1c600c885503e2 0x33ac040c04708ea 0x220c35f85bd0032) (w 0x1c32040c0190102 0x1c2036c14300da 0x642ba40718bd2 0x3cc15180068107)) (q (w 0x6c0f8885500aa 0x1c41a240858032 0x28603885bc8117 0x115c05983790519) (w 0x21400c80030bda 0x2841008c3709ca 0x139404280190186 0x24ea052c08100e2)))))) (q (q (q (q (q (w 0x6405280a98b7a 0x1c4c0f340a580e2 0x21410480191872 0x6461b85bd056a) (w 0x20405285bd09ca 0x22c3bb40a580e2 0x1dc400c87830bda 0x20427480a50f02)) (q (w 0x1541a281ce8117 0x22c038808109d2 0x64045802104be 0x204050893a8103) (w 0xb3c18140818032 0x286265807a8117 0x640f881050035 0x1be41538b8c814b))) (q (q (w 0x13a41238883120e 0x6c04080a510e2 0x29600c85e903e2 0x7c400d848118c1) (w 0x21c415280190bd2 0x6c052888109da 0x6a052c0190bd2 0x29405c81f1039a)) (q (w 0x1d2052c0190bd2 0x1d654c85e3091a 0x241c12382a30f45 0x2204042888309e2) (w 0x21540f8801b0102 0x7fc49340858032 0x21c400d81f1054a 0x21600c808509da)))) (q (q (q (w 0x98404280b9041d 0x29400c801b03e2 0x20a43eb8120810b 0x19643218b7f002e) (w 0x76451b86f70d4e 0x56a00bc8c70186 0x2942de40af8c82 0x16c25a88088163)) (q (w 0x205403d8665093e 0x2d634781e680b7 0x1e5c05a805b1871 0x20400c8817120e) (w 0x1a02dc5ed102a 0x28403940078046 0x1d427688110102 0x1c061805b102e))) (q (q (w 0x29404285ed0162 0x20741c08cd08047 0xd203ac0811a76 0xf441ec81a700ee) (w 0x124c245815702a6 0xe41378271002e 0x1cc1698075052e 0x205c49c80811012)) (q (w 0x4c276881108fa 0x17b4003805b0046 0x2cc20580850186 0x2c400c80a50006) (w 0x17b4003805b00fa 0x29404280c30162 0x1c00c8d24800f 0x5e2a0856e8027))))) (q (q (q (q (w 0x4c00380190151 0x97a009c083000f 0x1c00c80210b7a 0x1541d340078026) (w 0x1e02380070032 0x34ea009c8cf111d 0x121a00cc2b10816 0x2072003c00700e2)) (q (w 0x20243cb881b017e 0x18fc23440239022 0x20ca01ac0071036 0x13e201cc82f17b6) (w 0x2e420e4047800e 0x56414b86d880b7 0x23243288917082e 0x16e08f82d300b6))) (q (q (w 0x1c6067828903e1 0x7c2039c00714f5 0x21c57540758bda 0x2c2ce407787ee) (w 0x32da040c17300fb 0x20e26885f1038a 0x8f2042c0071589 0x1c66040a180d6)) (q (w 0x1692054c15b014b 0x198a058c3d903ae 0xb3c0588b0f04ea 0x128c4bf869d0802) (w 0x2d2c51b86551182 0xf6408f827d1192 0x2de587818e816b 0x13f205dc0b90be1)))) (q (q (q (w 0x294a05fc3d30966 0x1c6405840c380d6 0x3b600386188163 0x22e34e808b0161) (w 0x57a058c0f102b5 0x1c06e40ef8076 0x88c448862281bb 0x6f46cd40f3823e)) (q (w 0x1a2c488873d02b2 0x3de169869d0d3e 0x204207fcaf70601 0x40e40a881b19da) (w 0x23ba01bc007006d 0x4165bb85eb11da 0x41608288ed1a9d 0x12f208dc5eb11dd))) (q (q (w 0x128c05b411d8bd6 0x11dc034818101ca 0x2afc3bb40b788f2 0x11542f587d5016e) (w 0x4862f5881881cb 0x103c2938aa70911 0x2444234846d006a 0x17ac37680b90ad2)) (q (w 0x3944698a371196 0x1c09085410b2e 0x23b40c3811d1a9a 0x414476810112e2) (w 0xd6476827916ee 0xd40ad806b04f1 0xd620988ed1a9e 0x20d4072c05b124d)))))))) (q (q (q (q (q (q (q (w 0x1002080c3d91166 0x21fc1a382d301ee 0x40407bc87b1052 0x39445141018b0e) (w 0x4164178875111e 0xc1208eca6b0b49 0x150408e4121846e 0x47404188fa823b)) (q (w 0x13f4378897f124e 0x20b441c8835094a 0x225407288b28107 0x2ee05d8a3681cb) (w 0x2ec05b86ab0f1d 0x115402d88a90fd6 0x107205bc927023e 0x1e1413180310d7a))) (q (q (w 0x249c44887e10d56 0x230448288d3017e 0xb4c200869d0d4a 0x20c07280b71132) (w 0x20e07b88728063 0x40404180310825 0x24445934031820a 0x13f405c86ed08d2)) (q (w 0x1a3c25289db03e2 0x8a46a68007023e 0xc46a7811b030e 0x20a2018cb77006a) (w 0x1ec3d0403584da 0x11c25a849f094e 0x342c07481f100fe 0x1ee052815b1ad2)))) (q (q (q (w 0x1fe459805b0345 0xb4c200819f0d3d 0xd403f83d910fe 0x150447d40838b0e) (w 0x30742648b9f02b6 0x1d1c33f8833161e 0x13f435686ed035e 0x12940f3865f0cc6)) (q (w 0x1f5c41c8829106a 0x39a05bc27d1062 0x2d2c3c788a908f2 0x2e406d89db146e) (w 0x9f42f780a1023e 0x9545de40a188aa 0x116412d405b80b6 0x1fac05080b503e2))) (q (q (w 0x47c02d887f1152 0xe0a02dc0b700fe 0x6ac1ae836515f2 0x88c0af407f8d6a) (w 0x11cc22c806902f2 0x2fc257807f0cbe 0x25fc48288d309fa 0x1a8c35288c112aa)) (q (w 0x225416984010d3a 0x1f8444888731132 0x414041805b105a 0x2ddc018807b04fa) (w 0xa0c3708a3c80b7 0x22cc01d88c90782 0xc4a03fc11f07b2 0x232403882831b5a))))) (q (q (q (q (w 0x21fc169811f0076 0x161c01a807f068e 0xa64090403b91de 0x6e411381d080ff) (w 0x46410c81d30e0a 0xe40388b4a8107 0x19403f80690106 0x1a9c488897f0e7a)) (q (w 0x1bdc37686f10dde 0x20d440484a509fa 0x20c43eb88391052 0x7c4144881a8073) (w 0xb4c34784a50726 0x47c4108811103a 0x42414189da80ff 0x307c0f6891e8107))) (q (q (w 0x171c2b0833f0856 0x165c43784c90b92 0x4e458e83c28143 0x56c00280a10d02) (w 0x232432a806b0d96 0x38a050c0070106 0x11a4236840f0682 0x28405c8071115e)) (q (w 0x20c61c80070106 0xe403f808310fe 0x3ca01cc07b0076 0x8dc11880ef00d2) (w 0xa24449856b1572 0x20b416988950fc2 0x76c62f821480ff 0x87c07f88f70ba2)))) (q (q (q (w 0x2ae40ad8283050e 0x224c2b5823508da 0x224403f80b900e2 0x20b41698895102a) (w 0x21cc44c8c37000e 0xc403d803b0072 0x205a01cc05b16ee 0x223c00988a30c3a)) (q (w 0x1ec02d8039105e 0x29457a40138062 0xe60038a908063 0x1a2c56885bf08f5) (w 0x15ec16684010d3a 0x784428887b0986 0xe201dc00710f2 0x33040ad803b0a92))) (q (q (w 0xa0201dc00709a2 0xc4c57c80fd095e 0x23ec39e897f0a82 0x10040ad869f0d46) (w 0xec43f82d3046a 0x21dc03984d110f2 0x11c20987dd10f6 0xee018801316ee)) (q (w 0x16e00381f300d9 0x222029c33900a5 0x2ba038c0070252 0xae40f980f10bae) (w 0x340078321066e 0x1c1928009063e 0x12cc257821680f7 0x241418986030ae6)))))) (q (q (q (q (q (w 0x1a8c352873d12fe 0xb4c2b184010d3e 0x2ddc43d806d10fe 0xec03d80f9008e) (w 0xb2018c0130062 0x57411280ad04ea 0xb60328069022e 0xee51b8b0f04e9)) (q (w 0x1a32032c4271515 0xc601880071982 0xb0a034c0071a91 0x130c102407b800e) (w 0x7cc03d85971652 0x17ac4088927000e 0x1fe20980130062 0xbc5ad840900ad))) (q (q (w 0x27406a8499141a 0xd84008842908d2 0x2bec301402f800e 0x1c6c353873d16fe) (w 0x27542a083690e46 0xbc40d856b05a6 0x165c03d8b290dfe 0x17c3a9806b02b6)) (q (w 0x20444048821103a 0x1a403f8b770026 0xbe20985eb0062 0x2745a5849f0cc1) (w 0x16ec5068107121e 0x2e429382a90a32 0x11f436a85db0b9a 0xd400385cf071a)))) (q (q (q (w 0x1b1c13f80d0806b 0xaa424f81450ba2 0x2e428e85270a46 0xe3436a85db0b9a) (w 0x22cc16980a30992 0x147202bc00700b6 0x41c04e8b4b007e 0xaa428c85bb141a)) (q (w 0x1b542e680b90a4e 0xfe00384c9071a 0x176c01f4005800a 0x1ac002815a807f) (w 0x360a002c05707b2 0x1d1413f8a0d0c62 0x146430180ff0b76 0x173429382a90ba2))) (q (q (w 0x15e00382d3071a 0xd4002887f0ac6 0x173c02d84c916ee 0xc40098689069e) (w 0x10fc0634005805e 0x41c1b583ad0076 0x206424c84951436 0xd6003821f0faa)) (q (w 0x15043538d230bf1 0x116466888cb0dee 0x103c283802d0076 0x127c25784b3006a) (w 0x8c2b58cd91572 0x1f5440c84c90166 0x1b441082d3199e 0x7c44048689103a))))) (q (q (q (q (w 0x17b438b881111de 0x4c00281f116ee 0x138a002c02f0062 0x14344f880250892) (w 0xfbc05c819b08d2 0x92011c00708aa 0xfbc01183fb032a 0x272a011c00708aa)) (q (w 0x1c0ce850d126a 0x1f4c1228820804b 0x16e41c3402d999e 0x333a01aca15095a) (w 0x103c01a8821048a 0x1e5c40a880f08d2 0x20242f481f10472 0xb201ac00700aa))) (q (q (w 0x194448b89570e7a 0x1e5c01a80b907f6 0x8e440788151012 0x8a016c0550bd6) (w 0x14da011c0690db6 0x1d2c3b08767011e 0x1b6c00184f300be 0x14340ce866900d2)) (q (w 0xb42f681f1007a 0x4543d04035800e 0xd4439887f10f2 0x19a403486db0006) (w 0x1cf44ab8917007a 0x17b40f880230ca2 0x1e6201ac007005a 0x20a441988391576)))) (q (q (q (w 0x19444ab8035105a 0x1a401186db0cd2 0xc2f681f1007a 0x2042011c007005a) (w 0x1c02a802309f2 0xe342c180588047 0xb40d281f0805b 0x154678818d02b6)) (q (w 0x333a01ac5eb0046 0x8c01a880f004a 0x1e42c3402380aa 0x17ac389403589fe) (w 0x129409a881c8077 0x166207882116ee 0x205408187330e75 0xd0402c8d450186))) (q (q (w 0x2054234846d081e 0x16600380551022 0x16242a28b2d0ea5 0x20441e888ef07b6) (w 0x15412e405f80aa 0x129c3cb82ed124e 0x16405c805f1696 0x204425e85e903e2)) (q (w 0x1c4c01d8817102a 0x7c2011c02300aa 0xee05c80cf0daa 0x7840af82e303c9) (w 0x2834020810703f2 0x14c33385150992 0x1a241c685cf00b6 0x1c4148cc102b6))))))) (q (q (q (q (q (q (w 0x17ac023803b00ea 0x29417840238046 0x17da011c02300aa 0x2b14011403b8a32) (w 0x2c0244023800e 0xf7c0fe40238046 0x1e7c26084968093 0x41c08f810d10b2)) (q (w 0x14e00383210646 0x1663e881f909a5 0x7c202dc9e70bb1 0x11202fc5ed158e) (w 0x17c3db4045845a 0xc3a03ac02300aa 0x1ee2a282af028e 0x34b203fc0070ae1))) (q (q (w 0x186402d84270a4a 0x2efa02dc5eb000e 0x369c3c8408380c2 0x24043e88a0b0113) (w 0x1d401187b90f9a 0x1f1c2ff805b0082 0x1eda02dc07b0046 0x16e02d80550046)) (q (w 0x1d62f585ff049d 0x282c1e88b911201 0x20c3e0407b8f9a 0x644003874d158e) (w 0x1f4449d807b0f22 0x1d401180550f72 0x1f1c2ff804100b6 0x1c28840418046)))) (q (q (q (w 0x1d6003850a80b7 0xf3a03dc0070935 0x1c2344083800e 0x27600389f0811f) (w 0x1a4a050c00718ed 0x1c50d40a3800e 0x2b600380c4814b 0x37a057c0070955)) (q (w 0x1c6cc40b3800e 0x2de0038202816b 0x32a05cc0071b41 0x1c34b40bb800e) (w 0x2f600380bc8187 0x332062c0071921 0x1c36e40c7800e 0x15142f58148800f))) (q (q (w 0x56a020c0410197 0x1bac0ad40cd8382 0x3461058a18819f 0x2ba06dc20b13bd) (w 0x33c40ad40af8416 0x38e105871e81bf 0xe2072c3f102b5 0x82c02c40398416)) (q (w 0x24006816c80b3 0x86005802081cf 0x3252020c07d0081 0x1043db40ef94e2) (w 0x2152020c02300aa 0x3ce02180f18bda 0x104072805f184d 0x37a072c041048a))))) (q (q (q (q (w 0x96012874d00c2 0x1f141848ad30111 0x963e884d3004a 0x9466e80610151) (w 0x13cc01187b90f82 0x10407285ff00be 0x1edc02080f30196 0xb12011c0550046)) (q (w 0x584003872502ce 0x960118c40800f 0x1ee2020c1930171 0x8c411882f005e) (w 0xc84073856480bf 0xb6c1034061864a 0x16342bb40898ad6 0xe143528569120a))) (q (q (w 0x15a45dd40cb9ada 0xb3436b85e7093e 0x2b1c00d40cb8196 0x2b1c60e40df8bda) (w 0x9f405485ed0036 0x3104011800481cb 0x8c05480ed0b2a 0x2a407685951ad6)) (q (w 0x1f3406587c081cf 0x214079c7bb0f8e 0x17ac01180e701ef 0x173a07fc07d0152) (w 0x1294077403f807e 0x9ac01f88430136 0x24e43dd8ac7107e 0x17fc42385eb04fa)))) (q (q (q (w 0x8c42280ff109a 0x13142128452807f 0x24e204dc0dd0a32 0x8c13e803f0016) (w 0x3765638c40807f 0x1f44002cac70009 0x8c00240ef8046 0x9f42f6801b007e)) (q (w 0x37e13e80de8203 0x18d402bc0570b9d 0x134c06f87c119b2 0x3bc16981011a52) (w 0xfc07f85eb0bfe 0x9f42f6801b01ca 0x37c00287cc81bf 0x9f401185ed0036))) (q (q (w 0x15c0094005807e 0x1afc00d87c7158e 0x8c00284411146 0x3fc07285eb04fa) (w 0x1603e803f0bfe 0xf40548095184d 0x17ac021802d158e 0x9f42f6801b000a)) (q (w 0x64c34e86328027 0x7bc04980771182 0xf439286db0046 0xb456380250536) (w 0x2a42f5804301ca 0x6c0028013002a 0x1f42009c27d0bda 0x4c3e687cb01b2)))))) (q (q (q (q (q (w 0x10c56386db004a 0x17ac13e85ed0036 0x17fc054800501ca 0x4e01d80b4800b) (w 0x1609d807d0009 0x44a00ac5e90041 0xaac33240218046 0x1edc0178816807f)) (q (w 0x21400280231016 0xe62a48038805f 0x2140178023013d 0x103414e81be80af) (w 0x11e413180010cd6 0x6115800508ee 0xe6c00085e30119 0x1de1ec84c31442))) (q (q (w 0x15b429d8001002d 0x1f1462d860b0682 0x1dc45e481bb00ee 0xe446889550e8e) (w 0x1f44692808b0d56 0x2a40f0822b046a 0x1f343e387cb07b2 0x1ecc3e487bf0f82)) (q (w 0xbc02f80570062 0x214039802309a2 0x8d407987d08003 0x1eec3e687c70f96) (w 0x2a407387b90f92 0x21401180730002 0x21422188288003 0x5c21e8bf0802f)))) (q (q (q (w 0x21401188291b1e 0x1a2c698828e805f 0x19dc34e82970376 0x7841158d6d045e) (w 0x28c16380948063 0x140428a4080af 0x1de0428c1c80bf 0x9203ec041184d)) (q (w 0xb44362408b810a 0xc40d48676811b 0x292018c1e10456 0x2ad463c83ff083e) (w 0x24e00080851396 0x8ac5f881e1127d 0xbc03b8c53011a 0x1cc26880390126))) (q (q (w 0x2a4020808b0456 0xbe00085e903e2 0x1c6447389dd0b49 0xbc61340398d3a) (w 0x792017c0a9010a 0x1d1c350806b002e 0x6bc11583d10072 0xf43568025156a)) (q (w 0xb432f86db0006 0x2a4042800508aa 0x1e6a001c02f0002 0x1eec3bd80210e5e) (w 0x1d200bc0231046 0x2443e889c707a2 0x25fc4ec806b0f96 0x35b434e86a31182))))) (q (q (q (q (w 0x1b6c04380170456 0xc0f880850046 0x2a402f802f01f2 0x66400940038002) (w 0x17c02080030556 0x309c054802f0002 0x2a2001c0850152 0xe04280031462)) (q (w 0xc41d882d310dd 0x7c403988630bd2 0x209c43380b10086 0xc8c18f880f107a) (w 0x8c0008003064a 0xe00a8001800a 0x4e06b80cd0525 0x297404a844f0169))) (q (q (w 0xcfa00bc0b90772 0xaac6578d17013a 0x8c0c4804f00b6 0x40b98161010a) (w 0x33c6724021800a 0x4c5a080d30022 0x2e8422286c1025a 0x3ac155800b010a)) (q (w 0x1400081730046 0x2d6c2a482a88027 0xb3416981550e56 0x18c415f847b020e) (w 0x140c26f8c9f0e22 0x1a1401f80270a2a 0x784002817301d6 0x92401180291ab2)))) (q (q (q (w 0x1d1c38c860e804b 0x1c42a08d6f0ab6 0xec1ac833f0a76 0x44028802509ba) (w 0x2c149828f01a6 0xaac0428cd30052 0x35642b5851f0026 0xc01f802700e6)) (q (w 0x3ac01080370d0a 0x4011800502e6 0x17e42e88b1a8023 0x31403d8549093e) (w 0xdcc37e86c30252 0x156c2aa85151ade 0x19e4385873d1376 0x15ac00881bb1792))) (q (q (w 0x147c0398d5903c2 0xaac0428cd30052 0xc01f80270026 0x5cc07580370d0a) (w 0x5c0008023000a 0x5cc0b080230042 0x182001c0050002 0x26454388630ad2)) (q (w 0x21bc42c83d1093e 0x16c39285d10a82 0x297416080070186 0xac13280fb00a6) (w 0x584011827b0f7e 0x209c002800102e6 0x214006885110ce 0x2ddc0018009001e))))))))) (q (q (q (q (q (q (w 0x2001c2b50003 0x4bc000400585d2 0x260958000800f 0x2006c2e50001) (w 0x17d4000400f84a6 0x4e17380008023 0x200bc8ab0001 0x13400040218e02)) (q (w 0x9606880008047 0x2013c0ad0001 0x36c00040298a5e 0xbe05780008057) (w 0x2001c00303cd 0x2cc00040319a06 0xe638a8000806f 0x201dc0e30001))) (q (q (w 0x2ec000403f83d2 0xce01980008087 0x2026c0bd0001 0x7c000401d803a) (w 0xee4020804e8003 0x30e40018c36803f 0x3104054404f8036 0x1f1c66e80e080a3)) (q (w 0x2b1c1a9405380de 0x16e05485eb1482 0x17e11582dd1571 0x16a030c07d0151) (w 0xd5c142406f91da 0x12c0184071838e 0x180424f8b2500f6 0x25d400880430b6a)))) (q (q (q (w 0x4643c887f005e 0x5a42db81190909 0xd41a382631636 0x1e04038801110e6) (w 0x14042a083df0582 0x1c44391874501fa 0x19c03186e90dee 0x21e443b88750342)) (q (w 0x21fc02a883f0c52 0x29d458d40118fba 0x76c39e8029068e 0xa5c04480f50e36) (w 0x1004473891505b6 0x9f400886a70cfa 0x20fc43f87dd10ee 0x21d405480550c52))) (q (q (w 0x16c0358d5d10f2 0x28c403780730152 0x1401540118152 0x2e146b3400f801e) (w 0x1d7402089148057 0x1c8c353805d0802 0x11c41f81a10056 0x1cc0548055001e)) (q (w 0x2a4518805b0022 0x239c0ed80f4801f 0x1e44353867d0052 0x17c391863505b6) (w 0x15ac2d38bbb070a 0x1f1c480806f0fa2 0x1f043e487b304fa 0x1eec11580730f96))))) (q (q (q (q (w 0x3c3e6805b00aa 0x142bd40118152 0x1a9c03080a68053 0x1f442b5802b0e46) (w 0x1eec03987cb0052 0x2a400787cd00aa 0x2145bb801100b6 0x461aa80a8801f)) (q (w 0x1842007c015001d 0x11c01b4015896e 0x291c00d402b801e 0x106007806c8063) (w 0x2a4018800f01d2 0xacc013854a8087 0x7f401a40278daa 0x41c1ef8027068e))) (q (q (w 0x24140af89c70ae6 0x1a94460873d12fe 0x2abc34e869f0d46 0x2a414f86290342) (w 0x21dc02880eb001e 0x1cc43c887f10ea 0x2ddc40887810182 0x2a40188043008e)) (q (w 0x10e03280f2806b 0x29b2025c00f0152 0x2a4269829f194e 0x1c05b405b801e) (w 0x10e2003c38d004e 0x34842418479012e 0x1f1431a830900f2 0x244448280bf000e)))) (q (q (q (w 0x87c182869d0d4a 0x12c3e8805b0222 0x1f240758073001e 0x1edc14d87c70f82) (w 0x24ec01a877100a2 0x10843334007806a 0x2ad41e2840507fe 0xb402e803d0eba)) (q (w 0x1c054800f008e 0x1402013c0a90062 0x8cc269829f194e 0xf43e8807507a2) (w 0x3c49d802d0db6 0x1edc3b8829b0152 0xc4005893a8063 0x1cc00380270f76))) (q (q (w 0x10c013c02b000f 0xc6075800f0152 0xe1414b82cd0001 0x2a4269829f00b6) (w 0x1f1c5bb800f006e 0x3342000c00f003a 0x134c3e68a6d0de6 0x43e1847516ee)) (q (w 0x9c3b887bb0f8e 0x2a40758031003a 0x3c003803700e6 0xc601387ba8003) (w 0x2a400780050075 0xf441668ab8800b 0xf437a8ab50046 0x8ac026802d0042)))))) (q (q (q (q (q (w 0x1f2c002801d0ad6 0x3c5bb829f0056 0x1c01880a90016 0x92002c00100e6) (w 0x95c05480390bc2 0x85c301400b801e 0xd8c1ea873d0972 0x17c34f87ab02de)) (q (w 0x243c880a705ba 0x7426980030f8a 0xdc05487cd0052 0x7c5bb800f0f96) (w 0x1cc003800b0002 0x1401387c30062 0x155410689c68003 0x1bb4378874712fe))) (q (q (w 0x21400040038192 0x1b5c020803c8003 0x401f800d001e 0x1e0298c26800b) (w 0x2e613819d0065 0x2a4017838d0141 0x1cc0008055001e 0x2d2c39e8048801b)) (q (w 0x241c087865108f2 0xcc0c887a11536 0x21cc1a380450eba 0x21dc060800f0152) (w 0x3414a401d90fe 0x402a8875003a 0x2c039800510f2 0x1402381a110f6)))) (q (q (q (w 0x3b42c480a900e6 0x2e0548a4f0002 0x343e283090005 0x143e887cb0152) (w 0x24ec3e083d900e6 0x2a2001c00100aa 0x1f34001893b000e 0x1402a80a900b2)) (q (w 0x4076858900e6 0xc0058a408007 0x21400080a900aa 0x600080550102) (w 0x421580d5011d 0x2b1c49c4003801e 0x51406340058022 0x21fa003c009001e))) (q (q (w 0x21e448a8b250f56 0x3c563829f008e 0xa5401480098152 0x6c56388748017) (w 0x2c006c6bf00d6 0xa52005cb770152 0x1cc002800b000e 0x17404d8752800b)) (q (w 0x2044000800f0152 0x2a400a879700d6 0x206c40e80291042 0x400780188017) (w 0x202c5bb800a8023 0x160398005102e 0x1402780dd0151 0xa4004804e8017))))) (q (q (q (q (w 0x1eac44f400980e6 0x244518637113a 0xa400580a91302 0x151a004c073000a) (w 0x1143d5875d059a 0x5c439887912ea 0xf4310806b068e 0x2b1c001829f00fe)) (q (w 0x13c054800f0002 0x2400680730052 0x1cc05480290016 0x2042001c13b000a) (w 0x207400780cb010a 0x2b1c40840098152 0x12942b58bbb009e 0x202c40e80091042))) (q (q (w 0x2a4039881b102a 0x1400188170022 0x3c07b80a88007 0x31ac5dd40058006) (w 0x1e4456380070f82 0x1f4426980151276 0x1eec05487cd000a 0x1cc00187cb0f8e)) (q (w 0x3c28d400396ee 0xc002c0010556 0x2a2003c0810007 0x1c009800f0076) (w 0x1cc0078003058a 0xc00786da8007 0xb408580aa800f 0xc000800f0152)))) (q (q (q (w 0x664164804e8013 0xc0008007001e 0x365638c268017 0x13c004800b0152) (w 0x24ea003c0070012 0x2a40008057001a 0x140408003000e 0xc0cb80328007)) (q (w 0x2140548c270002 0x2001c3250003 0xc840004005863e 0x265118000800f) (w 0x203c07880690001 0x1400080090162 0x165404140018006 0x380050002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h79 h90 h95 h108 h115 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4029,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1088 18),Z2053,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z400 u71 71),Z4114,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u59 Z1350 59),Z2294,Z3560⟩,⟨(R Z615 u108 108),(R (R Z1629 u31 31) u64 64),(R Z2461 u64 64),Z3793⟩,⟨Z793,Z1875,(R (R Z2801 u86 86) u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,Z2093,Z3321⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 Z1421 90),Z2330,Z3616⟩,⟨Z643,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R Z825 u79 79),(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4068,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,(R u34 Z2131 34),Z3434⟩,⟨Z518,Z1481,Z2359,Z3665⟩,⟨Z694,Z1746,Z2647,Z3877⟩,⟨Z960,(R u7 Z1962 7),Z2946,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4093,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1274,Z2209,Z3493⟩,⟨(R Z559 u79 79),(R u90 Z1527 90),Z2379,Z3733⟩,⟨Z777,(R u34 Z1810 34),(R Z2748 u125 125),Z3908⟩,⟨Z1038,Z2026,(R u124 Z3003 124),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1100,Z2058,Z3220⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,(R Z1362 u31 31),(R (R Z2302 u47 47) u61 61),Z3582⟩,⟨Z619,Z1644,Z2476,Z3801⟩,⟨Z797,Z1882,(R u127 (R u115 Z2837 115) 127),Z3935⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,Z1190,Z2103,Z3328⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R u124 Z1427 124),Z2335,Z3620⟩,⟨Z653,(R u34 Z1715 34),(R u115 Z2624 115),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),Z2898,Z3953⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,(R u98 Z2148 98),Z3452⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),Z2364,Z3682⟩,⟨Z706,(R Z1770 u51 51),(R u124 (R u115 Z2681 115) 124),Z3895⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2007 u71 71),(R (R Z2959 u123 123) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4097,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u90 (R u82 Z1319 82) 90),(R (R Z2219 u108 108) u123 123),Z3505⟩,⟨(R Z564 u79 79),(R u90 Z1533 90),(R u127 Z2416 127),Z3741⟩,⟨Z781,(R u98 Z1828 98),Z2753,Z3914⟩,⟨Z1063,Z2034,(R u63 (R u59 Z3030 59) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4038,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1151 u31 31) u55 55),Z2065,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),Z2309,Z3595⟩,⟨Z625,(R (R Z1656 u95 95) u128 128),(R (R Z2486 u108 108) u128 128),Z3809⟩,⟨Z817,Z1894,(R u127 Z2846 127),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,Z1197,Z2112,Z3339⟩,⟨⟨Z489,Z4162,Z489,Z489⟩,(R u124 (R u90 Z1436 90) 124),Z2342,Z3639⟩,⟨(R Z665 u79 79),(R u34 Z1726 34),(R u115 Z2632 115),Z3856⟩,⟨(R u18 Z886 18),(R u98 Z1937 98),(R Z2910 u128 128),Z3960⟩⟩,⟨⟨⟨Z275,Z4080,Z275,Z275⟩,(R Z1259 u26 26),(R u98 Z2161 98),Z3462⟩,⟨Z536,Z1503,Z2369,Z3690⟩,⟨Z719,(R u115 Z1789 115),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨(R u18 Z981 18),Z2011,Z2965,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4103,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u90 (R u82 Z1328 82) 90),Z2224,Z3524⟩,⟨Z588,Z1542,(R Z2430 u79 79),Z3761⟩,⟨Z785,(R Z1850 u108 108),Z2762,(R Z3919 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2042,(R u124 Z3112 124),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1179 u71 71) u95 95),Z2077,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1399,(R Z2325 u125 125),Z3604⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),(R u115 Z2525 115),Z3826⟩,⟨Z821,Z1903,(R u127 Z2852 127),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1202,(R u34 Z2119 34),Z3385⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),Z2348,Z3649⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),(R (R u115 Z2642 115) u123 123),Z3868⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1948 98),(R u59 Z2916 59),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4084,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u90 Z1267 90),(R u59 Z2180 59),Z3467⟩,⟨Z547,Z1514,Z2375,Z3719⟩,⟨Z723,Z1794,Z2732,Z3904⟩,⟨(R u18 Z986 18),Z2019,(R u124 (R u90 Z2995 90) 124),Z3987⟩⟩,⟨⟨⟨Z395,Z4109,Z395,Z395⟩,(R u90 (R u82 Z1334 82) 90),Z2241,Z3538⟩,⟨Z597,Z1617,(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z789,Z1866,Z2778,Z3924⟩,⟨(R u18 Z1077 18),Z2046,(R u124 (R (R Z3121 u108 108) u123 123) 124),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),Z2054,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z401 u71 71),Z4115,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u59 Z1351 59),(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨(R Z616 u108 108),(R (R Z1630 u31 31) u64 64),Z2463,Z3794⟩,⟨Z794,Z1877,(R (R Z2802 u86 86) u114 114),Z3929⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4050,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1186,Z2094,Z3323⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u90 Z1423 90),Z2331,Z3617⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R Z826 u79 79),(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4069,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1230 u84 84) u86 86),(R u34 Z2132 34),Z3439⟩,⟨Z519,(R Z1494 u95 95),Z2361,Z3668⟩,⟨Z695,Z1751,(R (R Z2671 u51 51) u60 60),Z3878⟩,⟨(R u115 Z961 115),(R (R Z1979 u47 47) u55 55),Z2947,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4094,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1277,Z2211,Z3495⟩,⟨(R Z560 u79 79),Z1529,Z2380,Z3735⟩,⟨Z778,(R u34 Z1811 34),(R Z2750 u125 125),Z3909⟩,⟨Z1043,Z2028,(R u124 (R u90 Z3004 90) 124),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2060,Z3221⟩,⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1369,Z2303,Z3589⟩,⟨Z620,(R Z1653 u95 95),(R (R Z2482 u108 108) u128 128),Z3803⟩,⟨Z814,Z1887,(R u127 Z2840 127),Z3936⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1191,Z2106,Z3333⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u124 Z1430 124),Z2337,Z3632⟩,⟨Z654,(R u34 Z1716 34),(R u115 Z2626 115),Z3850⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),(R Z2906 u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,(R u98 Z2151 98),Z3456⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),Z2365,Z3684⟩,⟨Z715,Z1777,(R u124 Z2690 124),Z3896⟩,⟨(R u18 Z971 18),(R Z2008 u71 71),(R (R Z2960 u123 123) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4098,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u90 (R u82 Z1322 82) 90),(R (R Z2220 u108 108) u123 123),Z3506⟩,⟨Z565,Z1536,(R u127 Z2420 127),Z3756⟩,⟨Z782,(R u98 Z1829 98),Z2755,Z3915⟩,⟨Z1064,Z2039,(R u63 (R u59 Z3031 59) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1156,Z2068,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),Z2315,Z3596⟩,⟨Z627,(R (R Z1657 u95 95) u128 128),(R (R Z2487 u108 108) u128 128),Z3813⟩,⟨Z818,Z1898,(R u127 Z2847 127),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1198,Z2114,Z3341⟩,⟨⟨(R u90 Z491 90),Z4164,(R u90 Z491 90),(R u90 Z491 90)⟩,(R u124 Z1439 124),Z2343,Z3641⟩,⟨(R Z666 u79 79),(R u34 (R Z1729 u2 2) 34),(R u115 Z2633 115),Z3857⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),Z2912,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,(R u90 Z1262 90),(R Z2166 u108 108),Z3463⟩,⟨Z541,Z1504,Z2370,Z3697⟩,⟨Z720,Z1790,(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u18 Z982 18),Z2013,(R (R Z2989 u26 26) u60 60),Z3981⟩⟩,⟨⟨⟨Z369,Z4104,Z369,Z369⟩,(R u90 (R u82 Z1329 82) 90),Z2228,Z3525⟩,⟨Z590,(R u90 Z1545 90),Z2435,Z3762⟩,⟨Z786,Z1852,Z2767,Z3920⟩,⟨(R (R Z1072 u81 81) u86 86),Z2043,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1180 u71 71) u95 95),Z2083,Z3317⟩,⟨⟨Z429,Z4133,Z429,Z429⟩,Z1400,(R Z2326 u125 125),Z3613⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u81 81) u114 114),Z3827⟩,⟨Z822,Z1905,Z2859,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4065,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1216,(R u34 Z2122 34),Z3405⟩,⟨Z513,(R (R Z1470 u31 31) u61 61),Z2356,Z3651⟩,⟨Z671,(R u98 Z1736 98),(R (R u115 Z2644 115) u123 123),Z3873⟩,⟨Z917,(R u98 Z1950 98),Z2922,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4085,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u90 Z1268 90),(R u59 Z2184 59),Z3488⟩,⟨Z548,Z1515,Z2376,Z3721⟩,⟨(R u7 Z726 7),Z1799,Z2739,Z3905⟩,⟨Z1023,Z2020,Z2997,Z3989⟩⟩,⟨⟨⟨Z396,Z4110,Z396,Z396⟩,(R u90 Z1337 90),(R Z2247 u60 60),Z3540⟩,⟨Z612,Z1620,(R (R Z2458 u47 47) u64 64),Z3767⟩,⟨Z790,Z1867,Z2781,Z3925⟩,⟨(R u18 Z1081 18),Z2047,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2055,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z403 u71 71),Z4116,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u59 Z1356 59),(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨(R Z617 u108 108),(R (R Z1631 u31 31) u64 64),Z2465,Z3799⟩,⟨Z795,Z1880,(R (R Z2804 u86 86) u114 114),Z3930⟩⟩,⟨⟨⟨Z172,Z4051,Z172,Z172⟩,Z1187,Z2096,Z3325⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u124 (R u90 Z1424 90) 124),Z2332,Z3618⟩,⟨Z651,(R u98 (R u65 Z1695 65) 98),(R u115 Z2621 115),Z3847⟩,⟨(R Z827 u79 79),(R u34 Z1918 34),(R (R Z2884 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1231 u84 84) u86 86),(R u34 Z2135 34),Z3445⟩,⟨Z521,(R (R Z1495 u95 95) u125 125),Z2362,Z3670⟩,⟨Z701,Z1764,(R u124 (R u115 Z2678 115) 124),Z3879⟩,⟨(R u115 Z962 115),Z2005,Z2948,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4095,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1280,Z2214,Z3496⟩,⟨(R Z561 u79 79),Z1530,(R u127 Z2411 127),Z3738⟩,⟨Z779,(R u34 Z1813 34),(R Z2751 u125 125),Z3910⟩,⟨Z1044,Z2029,(R u124 (R u90 Z3007 90) 124),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1132 7),Z2063,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1375,Z2306,Z3591⟩,⟨Z621,(R (R Z1654 u95 95) u128 128),(R (R Z2484 u108 108) u128 128),Z3806⟩,⟨Z815,Z1892,(R u127 Z2841 127),Z3937⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4055,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1192,Z2109,Z3335⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u90 Z1432 90),Z2339,Z3633⟩,⟨Z663,(R u34 Z1721 34),(R u115 Z2627 115),Z3852⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R Z2907 u128 128),Z3957⟩⟩,⟨⟨⟨Z262,Z4078,Z262,Z262⟩,Z1248,(R u98 Z2152 98),Z3458⟩,⟨Z529,Z1500,Z2367,Z3686⟩,⟨Z717,(R u115 Z1778 115),Z2700,(R Z3897 u79 79)⟩,⟨(R u18 Z972 18),(R Z2009 u71 71),(R (R Z2961 u123 123) u125 125),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4101,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u90 (R u82 Z1323 82) 90),(R (R Z2221 u108 108) u123 123),Z3517⟩,⟨Z575,(R u90 Z1538 90),(R u127 Z2422 127),Z3758⟩,⟨Z783,(R u98 Z1837 98),Z2756,Z3917⟩,⟨Z1065,Z2040,(R u63 (R u59 Z3037 59) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2070,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2323 u125 125),Z3602⟩,⟨Z628,Z1659,Z2488,Z3816⟩,⟨Z819,Z1900,(R u127 (R u115 Z2849 115) 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4061,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1199,Z2115,Z3372⟩,⟨⟨(R u90 Z497 90),Z4166,(R u90 Z497 90),(R u90 Z497 90)⟩,Z1447,Z2344,Z3642⟩,⟨(R Z667 u79 79),(R u98 Z1730 98),(R u115 Z2636 115),Z3861⟩,⟨(R u18 Z893 18),(R u98 Z1943 98),(R u59 Z2914 59),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4082,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 Z1264 90),Z2170,Z3464⟩,⟨Z542,Z1509,Z2371,Z3703⟩,⟨Z721,(R u115 Z1791 115),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨(R u18 Z983 18),Z2014,(R u124 Z2992 124),Z3983⟩⟩,⟨⟨⟨Z392,Z4105,Z392,Z392⟩,(R u90 (R u82 Z1331 82) 90),Z2230,Z3527⟩,⟨Z591,(R Z1550 u86 86),Z2446,Z3763⟩,⟨Z787,Z1854,Z2768,Z3922⟩,⟨(R (R Z1074 u81 81) u86 86),Z2044,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u71 71) u95 95),Z2088,Z3318⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1411,(R Z2328 u125 125),Z3614⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z823,(R u34 Z1906 34),Z2875,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4066,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,(R u34 Z2125 34),Z3424⟩,⟨Z516,(R (R Z1471 u31 31) u61 61),Z2357,Z3661⟩,⟨Z681,(R u98 Z1739 98),(R (R u115 Z2645 115) u123 123),Z3874⟩,⟨Z922,Z1955,(R u59 Z2926 59),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4086,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u90 Z1271 90),(R u59 Z2186 59),Z3489⟩,⟨Z554,Z1516,Z2377,Z3724⟩,⟨(R u7 Z735 7),(R u34 Z1801 34),Z2745,Z3906⟩,⟨Z1025,Z2021,(R u90 Z2998 90),Z3993⟩⟩,⟨⟨⟨Z398,Z4111,Z398,Z398⟩,Z1341,Z2276,Z3543⟩,⟨(R Z613 u108 108),(R Z1627 u31 31),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z791,Z1868,Z2782,Z3926⟩,⟨(R u18 Z1082 18),Z2051,Z3177,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),Z2056,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z404 u71 71),Z4119,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u59 Z1357 59),(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨Z618,Z1643,Z2470,Z3800⟩,⟨Z796,Z1881,(R (R Z2805 u86 86) u114 114),Z3931⟩⟩,⟨⟨⟨Z174,Z4052,Z174,Z174⟩,Z1189,Z2102,Z3327⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1426,Z2333,Z3619⟩,⟨Z652,(R u34 Z1714 34),(R u115 Z2623 115),Z3848⟩,⟨(R Z828 u79 79),(R u34 Z1922 34),Z2897,Z3952⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1234 u84 84) u86 86),(R u34 Z2137 34),Z3451⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2363,Z3680⟩,⟨Z702,(R Z1769 u51 51),(R u115 Z2679 115),Z3881⟩,⟨(R u115 Z963 115),(R Z2006 u71 71),Z2958,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4096,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u90 (R u82 Z1316 82) 90),(R (R Z2217 u108 108) u123 123),Z3498⟩,⟨(R Z563 u79 79),(R u90 Z1532 90),(R u127 Z2414 127),Z3739⟩,⟨Z780,(R u98 Z1826 98),(R Z2752 u125 125),Z3913⟩,⟨Z1046,Z2031,(R u90 Z3010 90),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3594⟩,⟨Z622,(R (R Z1655 u95 95) u128 128),(R Z2485 u128 128),Z3808⟩,⟨Z816,Z1893,(R u127 (R u115 Z2843 115) 127),Z3939⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4056,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1196,Z2111,Z3337⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R u124 (R u90 Z1433 90) 124),Z2341,Z3635⟩,⟨Z664,(R u34 Z1724 34),(R u115 Z2630 115),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R Z2909 u128 128),Z3958⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4079,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1254,(R u98 Z2160 98),Z3460⟩,⟨Z531,Z1502,Z2368,Z3688⟩,⟨Z718,(R u115 Z1780 115),Z2710,Z3898⟩,⟨(R u18 Z974 18),(R Z2010 u71 71),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z353,Z4102,Z353,Z353⟩,(R u90 (R u82 Z1325 82) 90),(R Z2222 u123 123),Z3521⟩,⟨Z581,(R u90 Z1539 90),(R u127 Z2425 127),Z3759⟩,⟨Z784,(R u98 Z1838 98),Z2761,Z3918⟩,⟨Z1069,Z2041,(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1177 u95 95),Z2076,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,Z2324,Z3603⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R Z2512 u51 51),Z3823⟩,⟨Z820,Z1901,(R u127 (R u115 Z2850 115) 127),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1200,Z2116,Z3375⟩,⟨Z498,Z1455,Z2345,Z3644⟩,⟨(R Z668 u79 79),(R u98 Z1731 98),(R (R u115 Z2641 115) u123 123),Z3866⟩,⟨(R u18 Z896 18),(R u98 Z1944 98),(R u59 Z2915 59),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4083,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u90 Z1265 90),(R u59 Z2173 59),Z3465⟩,⟨Z546,Z1510,Z2374,Z3716⟩,⟨Z722,(R u115 Z1792 115),(R (R Z2726 u55 55) u61 61),Z3903⟩,⟨(R u18 Z985 18),Z2016,(R u124 Z2994 124),Z3985⟩⟩,⟨⟨⟨Z393,Z4106,Z393,Z393⟩,(R u90 (R u82 Z1332 82) 90),Z2236,Z3536⟩,⟨Z593,Z1606,Z2450,Z3764⟩,⟨Z788,Z1860,Z2776,Z3923⟩,⟨(R Z1075 u81 81),Z2045,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2091,Z3319⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1418 u26 26) u60 60),Z2329,Z3615⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R Z824 u79 79),(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4067,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,(R u34 Z2126 34),Z3427⟩,⟨Z517,(R (R Z1473 u31 31) u61 61),Z2358,Z3663⟩,⟨Z692,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u115 Z2646 115) u123 123),Z3875⟩,⟨(R Z941 u51 51),Z1958,(R u59 Z2927 59),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4089,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1273,(R Z2192 u47 47),Z3491⟩,⟨Z558,(R Z1525 u26 26),Z2378,Z3730⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),(R Z2747 u125 125),Z3907⟩,⟨Z1032,Z2025,(R u90 Z3001 90),Z3995⟩⟩,⟨⟨⟨Z399,Z4113,Z399,Z399⟩,(R u59 Z1345 59),Z2283,Z3553⟩,⟨(R Z614 u108 108),(R (R Z1628 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z792,Z1874,Z2787,Z3927⟩,⟨(R u18 Z1087 18),Z2052,Z3197,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
