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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14630469699) (lf 548871) (lf 548871)) (lf 35737416605713) (lf 7852499029) (lf 3244315)) (node (lf 936845490254913676) (lf 1515673) (lf 68725718605909) (lf 3539279)) (node (lf 50031738740763) (lf 1679561) (lf 16040648871) (lf 9663922192)) (node (lf 1008911880453062800) (lf 15906480269) (lf 7852679219) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 128656685744206) (lf 13355901063) (lf 13355901063)) (lf 11289920815357025861650) (lf 14967038163) (lf 3326245)) (node (lf 46731190542357) (lf 68723839311931) (lf 121510733389981) (lf 3440993)) (node (lf 85835946946058649289785356) (lf 7896134315035445444742) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 3825541159) (lf 53331750412305) (lf 2007283) (lf 117659421818926))) (node (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (lf 1515669) (lf 1761481) (lf 3522871)) (node (lf 30238650327047) (lf 16980091037) (lf 14967070935) (lf 3506539)) (node (lf 1318945) (lf 50033081294923) (lf 132507057873101) (lf 100066027552796)) (node (lf 129205167055019) (lf 132505178595473) (lf 1711436585663037532) (lf 12214640694))) (node (node (lf 5301985297) (lf 828762948696850582) (lf 122610379350227) (lf 3547567)) (node (lf 10268893333) (lf 581699) (lf 1859683) (lf 3211639)) (node (lf 35736342700049) (lf 8043708269824413548682) (lf 16040714415) (lf 12214255646)) (node (lf 1433647) (lf 120410953392339) (lf 3227907) (lf 138550948364346)))) (node (node (node (node (lf 1597575) (lf 15704342595) (lf 1597575) (lf 1597575)) (lf 62126769446929) (lf 14832804051) (lf 3522845)) (node (lf 5570224147) (lf 1414163272303001642) (lf 53332555767837) (lf 3359063)) (node (lf 102814874558603) (lf 1630279) (lf 130857454583974) (lf 105562780467216)) (node (lf 417827) (lf 5436465227) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 40134926082057) (lf 119861129461846) (lf 40134926082057) (lf 40134926082057)) (lf 12550824083) (lf 14967038103) (lf 3244331)) (node (lf 117108525703317) (lf 68723839311917) (lf 139103322218701) (lf 3539297)) (node (lf 103914654638235) (lf 4899528713) (lf 1071986469458690250) (lf 13087473688)) (node (lf 7046832169) (lf 62128917192777) (lf 2072821) (lf 128654538260526))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 2007189) (lf 1745049) (lf 3473723)) (node (lf 118209782161559) (lf 35738221944865) (lf 1843297) (lf 3342701)) (node (lf 53328528793629) (lf 58829979607051) (lf 131957302051020) (lf 13087506460)) (node (lf 128655344124075) (lf 132506252353737) (lf 139104664527037) (lf 138550679928886))) (node (node (lf 3154370567) (lf 35737953558569) (lf 122610245066907) (lf 3293509)) (node (lf 6789122479188201341064) (lf 1630403) (lf 827491) (lf 3449251)) (node (lf 88521223381137) (lf 6241755211) (lf 1657386792527921200) (lf 1597470)) (node (lf 97318524510375) (lf 133605361377491) (lf 3350935) (lf 117660629778496)))) (node (node (node (node (lf 106662426919046) (lf 16241279043) (lf 106662426919046) (lf 106662426919046)) (lf 132504104607889) (lf 2007253) (lf 3473695)) (node (lf 10403111059) (lf 846779546229620890) (lf 68725718556701) (lf 3359067)) (node (lf 120409073868939) (lf 12027628456416746422278) (lf 1621353596925313064) (lf 119856431841296)) (node (lf 1368103) (lf 1071971074416656582) (lf 134156727894194) (lf 16241279011))) (node (node (node (lf 109961364447366) (lf 131955757547606) (lf 109961364447366) (lf 109961364447366)) (lf 133603213631667) (lf 122609976533143) (lf 3359023)) (node (lf 47830433718291) (lf 106115557187741) (lf 139103053652125) (lf 3342691)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1941613) (lf 123155503644696)) (node (lf 32438747504683) (lf 123709085573325) (lf 712759) (lf 102266795671606))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 3825655847) (lf 1646745) (lf 3309885)) (node (lf 963853893275631750) (lf 1441187618644951072) (lf 1585320401323032608) (lf 3457393)) (node (lf 35736342749201) (lf 129206509478091) (lf 1974511) (lf 123155772080156)) (node (lf 4094009387) (lf 1728595) (lf 139104060407996) (lf 113262180548666))) (node (node (lf 1187857) (lf 12953526455) (lf 999920078253801626) (lf 3342663)) (node (lf 32437673631771) (lf 598083) (lf 16040927459) (lf 3391869)) (node (lf 123705863938193) (lf 7315496973) (lf 132507057856689) (lf 15033171998)) (node (lf 130853629149350) (lf 8043744303020015894674) (lf 3383707) (lf 128655746220096)))) (node (node (node (node (lf 581639) (lf 117661569302606) (lf 581639) (lf 581639)) (lf 1466419) (lf 5839151175) (lf 3195173)) (node (lf 14161240211) (lf 102816283967642) (lf 123709890977949) (lf 3539291)) (node (lf 981886983818403978) (lf 14430101703) (lf 1925227) (lf 133050571571216)) (node (lf 12282355879) (lf 1712209) (lf 2007157) (lf 105564793733166))) (node (node (node (lf 221195) (lf 14630559834) (lf 221195) (lf 221195)) (lf 1548467) (lf 14430150809) (lf 3162419)) (node (lf 47830433718279) (lf 139100906021021) (lf 9298167940976811278492) (lf 3342697)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 68727060930637) (lf 138548666662936)) (node (lf 90067113590792198824411146) (lf 132505178595529) (lf 1908921) (lf 113261912113206))) (node (node (node (lf 2080514059) (lf 138554572243056) (lf 2080514059) (lf 2080514059)) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3440961)) (node (lf 10330320810210796666888) (lf 106115490054304) (lf 15101321425) (lf 3277173)) (node (lf 53328528777241) (lf 129207314800843) (lf 16040943823) (lf 133051376877596)) (node (lf 7315267629) (lf 63228026216531) (lf 1949918) (lf 12483076154))) (node (node (lf 114910844559501) (lf 12953526455) (lf 53332555817045) (lf 3293515)) (node (lf 32437673615379) (lf 696393) (lf 15637995687) (lf 3539325)) (node (lf 123708011454617) (lf 14832771277) (lf 1085498367650955440) (lf 16241279006)) (node (lf 62125695688745) (lf 1744981) (lf 3375385) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 6241820693) (lf 3375389)) (node (lf 1204243) (lf 12953526425) (lf 68725718605901) (lf 3293521)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 130857454813382) (lf 95667175669776)) (node (lf 1008911880453030032) (lf 8707854109071898132620) (lf 7718330419) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 12550856883) (lf 14430134471) (lf 3162407)) (node (lf 1243039678521843730) (lf 68723570860077) (lf 139103053766813) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 130307900334283) (lf 100065759117336)) (node (lf 7046766631) (lf 62127843434513) (lf 139104664576213) (lf 119858445107246))) (node (node (node (lf 11476770955) (lf 128657893703776) (lf 11476770955) (lf 11476770955)) (lf 2007225) (lf 1761433) (lf 3211577)) (node (lf 47832447049751) (lf 1135012671898730652) (lf 14967070927) (lf 3539307)) (node (lf 18144022470681) (lf 58829979639883) (lf 139104127639757) (lf 102265050841116)) (node (lf 129204361715851) (lf 132506252353741) (lf 1711436585663037500) (lf 128655075131446))) (node (node (lf 3154370571) (lf 101167352037526) (lf 122610379350171) (lf 3178821)) (node (lf 10805780631) (lf 614467) (lf 13060808269526108487714) (lf 3252619)) (node (lf 53328528744465) (lf 8634004080183119200394) (lf 1974385) (lf 12482723870)) (node (lf 3288719403) (lf 133605092925651) (lf 3260675) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 15705071722) (lf 1204363) (lf 1204363)) (lf 106114751783057) (lf 16443416787) (lf 3359007)) (node (lf 3422773267) (lf 1414163272303001626) (lf 68725987057741) (lf 3424599)) (node (lf 120407060603019) (lf 47834058006599) (lf 130857051930790) (lf 9664225296)) (node (lf 811043) (lf 1504246261309063238) (lf 134706483585203) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 16308986035) (lf 14430036119) (lf 3309867)) (node (lf 954848893111279762) (lf 68723839311901) (lf 123709890863261) (lf 3162467)) (node (lf 121506840682651) (lf 7047094345) (lf 1071986469458690218) (lf 113259898847256)) (node (lf 7046897705) (lf 53331750363153) (lf 2007253) (lf 131953073193006))) (node (node (node (lf 13624500363) (lf 16107044965) (lf 13624500363) (lf 13624500363)) (lf 1098981675520901268) (lf 1843401) (lf 3506491)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 53332555735073) (lf 3285391)) (node (lf 18144022437905) (lf 99739700883462732043010058) (lf 138554371817676) (lf 113260167282716)) (node (lf 128654538793098) (lf 123709085524113) (lf 139104597410012) (lf 105565599039546))) (node (node (lf 5301854215) (lf 35737953558553) (lf 120410684874907) (lf 3342661)) (node (lf 1269787) (lf 1663171) (lf 860261) (lf 3187075)) (node (lf 106113677893785) (lf 6241787981) (lf 1657386792527724592) (lf 13825064990)) (node (lf 1071953480082866342) (lf 120410953375891) (lf 3482023) (lf 119859653066816)))) (node (node (node (node (lf 73735) (lf 16241942642) (lf 73735) (lf 73735)) (lf 131954281685166) (lf 1745045) (lf 3490079)) (node (lf 12013723795) (lf 103366643826858) (lf 123709890978005) (lf 3391835)) (node (lf 837755303000948874) (lf 12027664485213765386246) (lf 1974505) (lf 123154966773776)) (node (lf 30239724216359) (lf 1071978771065200842) (lf 134156727763122) (lf 16912449571))) (node (node (node (lf 109961364504713) (lf 133055269191766) (lf 109961364504713) (lf 109961364504713)) (lf 133602945163411) (lf 999917328870719638) (lf 3408175)) (node (lf 17044108140551) (lf 139101174472891) (lf 9298167940976811344076) (lf 3178857)) (node (lf 8117414157133615939732) (lf 1646791) (lf 68727060930667) (lf 128653061865496)) (node (lf 58827831877675) (lf 132505178595533) (lf 205616325509174) (lf 105565330604086))) (node (node (node (lf 112709673787531) (lf 133056611369066) (lf 112709673787531) (lf 112709673787531)) (lf 3825655831) (lf 1008923978503880856) (lf 3350935)) (node (lf 963870385950048390) (lf 106115557171377) (lf 193520556703776) (lf 3482023)) (node (lf 53328528793617) (lf 113813212455051) (lf 16175194319) (lf 10469810204)) (node (lf 7315234859) (lf 50033618231379) (lf 1139544861982818492) (lf 117660227125306))) (node (node (lf 5435957261) (lf 12416639129) (lf 990912328639266970) (lf 3424585)) (node (lf 50029859676187) (lf 630851) (lf 15638225095) (lf 3416479)) (node (lf 123708011454621) (lf 14027432139) (lf 1085498367919587536) (lf 827422)) (node (lf 1450033) (lf 8929188018558074372242) (lf 3244301) (lf 131954281152576)))) (node (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 32439284424723) (lf 5839151127) (lf 3227941)) (node (lf 14161436819) (lf 1548349) (lf 139103053766869) (lf 3318163)) (node (lf 981886983751221386) (lf 118211393151111) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 11745419399) (lf 62127843434573) (lf 1675403390463279188) (lf 11677491246))) (node (node (node (lf 352267) (lf 128657491050586) (lf 352267) (lf 352267)) (lf 1466517) (lf 15101255881) (lf 3309875)) (node (lf 47832447000599) (lf 12953559197) (lf 15101321435) (lf 3359083)) (node (lf 2214846491) (lf 1908937) (lf 68727060930605) (lf 10469228572)) (node (lf 90068884478223274941366282) (lf 114912858284177) (lf 16376463544) (lf 117659958689846))) (node (node (node (lf 2080514055) (lf 138554706460786) (lf 2080514055) (lf 2080514055)) (lf 100617327796375) (lf 1558296054712647706) (lf 3473729)) (node (lf 10330428900450345598996) (lf 106115489988768) (lf 15101321377) (lf 3309941)) (node (lf 35736342732817) (lf 120410416439435) (lf 16040943791) (lf 138548935098396)) (node (lf 7315365933) (lf 50033618214931) (lf 3162371) (lf 128655343566906))) (node (node (lf 114910844690577) (lf 12416639129) (lf 53332555817037) (lf 3342667)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 16040878279) (lf 3383707)) (node (lf 123708011454609) (lf 15906513101) (lf 1990771) (lf 16912449566)) (node (lf 35737416622097) (lf 6241820755) (lf 3424537) (lf 13826023502))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 35737416572945) (lf 7852433429) (lf 3391773)) (node (lf 1812111379) (lf 1531963) (lf 68725718605853) (lf 3162451)) (node (lf 102814874558611) (lf 1745101) (lf 130857454813350) (lf 100065222246416)) (node (lf 319523) (lf 1695823) (lf 7718199347) (lf 548899))) (node (node (node (lf 891803995751907463) (lf 133054732320846) (lf 891803995751907463) (lf 891803995751907463)) (lf 12282388627) (lf 14430134423) (lf 3309863)) (node (lf 86321931657363) (lf 68723570860061) (lf 139103322218709) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 130307900334251) (lf 102264782405656)) (node (lf 3825606697) (lf 62128917192781) (lf 16980549875) (lf 123156980039726))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 1548437) (lf 1843413) (lf 3359035)) (node (lf 100615582834835) (lf 1581121) (lf 14967038159) (lf 3244397)) (node (lf 18144022470673) (lf 50033081278475) (lf 139104396091597) (lf 105563585773596)) (node (lf 129205167022219) (lf 123709085556881) (lf 1711436585662906428) (lf 131953610063926))) (node (node (lf 5301854219) (lf 100617260679318) (lf 121510733439131) (lf 3195205)) (node (lf 10268893321) (lf 680003) (lf 16309379299) (lf 3309943)) (node (lf 53330676293657) (lf 8634058123378647646346) (lf 62129722499121) (lf 12885426206)) (node (lf 3288719399) (lf 133605361361107) (lf 3293443) (lf 13087801408)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (lf 132504104607919) (lf 14295916693) (lf 3408159)) (node (lf 5570256915) (lf 1414163272302936090) (lf 53332555702301) (lf 3473751)) (node (lf 120409073885339) (lf 43435608825863) (lf 1908841) (lf 113259361976336)) (node (lf 368681) (lf 8781650092566125297862) (lf 133605898215603) (lf 15704342563))) (node (node (node (lf 110511187435657) (lf 14362124374) (lf 110511187435657) (lf 110511187435657)) (lf 16308920467) (lf 122609976631495) (lf 3326251)) (node (lf 1237015) (lf 11658900734477227884572) (lf 139103322218653) (lf 3195235)) (node (lf 121508719763613) (lf 5436416009) (lf 1071986469458493610) (lf 117657945423896)) (node (lf 7046766601) (lf 62128917192721) (lf 942167) (lf 133052584837166))) (node (node (node (lf 42333143965709) (lf 16241279077) (lf 42333143965709) (lf 42333143965709)) (lf 1499191) (lf 15101141145) (lf 3522875)) (node (lf 118209782145159) (lf 1441187618913452064) (lf 193520556802128) (lf 3375473)) (node (lf 35736342749209) (lf 99740291179273090748661770) (lf 138554573168844) (lf 117658213859356)) (node (lf 128655344099466) (lf 132505178546321) (lf 139104597409980) (lf 12482797626))) (node (node (lf 5301985287) (lf 35737953443865) (lf 999920078253867210) (lf 3211591)) (node (lf 17044376608787) (lf 1728707) (lf 893029) (lf 3219847)) (node (lf 123705863938201) (lf 7315628109) (lf 1657386792259289136) (lf 14362001438)) (node (lf 130853696299178) (lf 133605092909203) (lf 3514795) (lf 123158187999296)))) (node (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 131953275027600) (lf 16443482325) (lf 3522847)) (node (lf 14161207443) (lf 103366643826842) (lf 123709890977997) (lf 3473755)) (node (lf 981870491076804746) (lf 13893181639) (lf 16175145161) (lf 128652524994576)) (node (lf 10846928731713944436742) (lf 1071978771065200838) (lf 1099011914909499570) (lf 100067235512366))) (node (node (node (lf 106507) (lf 138552827412566) (lf 106507) (lf 106507)) (lf 133603213598867) (lf 15101255893) (lf 3457327)) (node (lf 30238650343447) (lf 12685107357) (lf 8265136760400524181660) (lf 3211625)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 62129722712141) (lf 131951596797976)) (node (lf 58827831894059) (lf 114912858316945) (lf 2007273) (lf 12214362166))) (node (node (node (lf 112710479126669) (lf 138554169589866) (lf 112710479126669) (lf 112710479126669)) (lf 3691405351) (lf 1794139) (lf 3375425)) (node (lf 1253401) (lf 869298094524989600) (lf 15101321437) (lf 3506545)) (node (lf 53330676293663) (lf 129207314784459) (lf 16175194287) (lf 128653330300956)) (node (lf 4094042157) (lf 47834460741651) (lf 1139544861982818492) (lf 119859250413626))) (node (node (lf 44533509398541) (lf 1515703) (lf 999919527894007962) (lf 3162443)) (node (lf 32437539397643) (lf 696387) (lf 15638225063) (lf 3473789)) (node (lf 106113677861009) (lf 14832738507) (lf 1085498367919587504) (lf 15704342558)) (node (lf 35737416622125) (lf 8929206032956583854226) (lf 3293453) (lf 133053792796736)))) (node (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 63225878470707) (lf 5839052823) (lf 3260709)) (node (lf 1220629) (lf 35738222026797) (lf 121510733455517) (lf 3375457)) (node (lf 1286173) (lf 13893165191) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 12282290311) (lf 53331750412361) (lf 16980549875) (lf 13087653934))) (node (node (node (lf 2885902347) (lf 131956025983066) (lf 2885902347) (lf 2885902347)) (lf 2007219) (lf 1843415) (lf 3359031)) (node (lf 30238650327059) (lf 16980123837) (lf 15101321431) (lf 3391851)) (node (lf 2080595991) (lf 1646729) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 90068884532266470469812234) (lf 132506252353743) (lf 2072701) (lf 119858981978166))) (node (node (lf 3154370577) (lf 101167352135846) (lf 1558296054712582170) (lf 3506497)) (node (lf 10330428900450345598984) (lf 106115221553312) (lf 15101206689) (lf 3342709)) (node (lf 53328528777233) (lf 129206509461643) (lf 1958095) (lf 286750)) (node (lf 7315234829) (lf 63228026183699) (lf 3187075) (lf 131953878499386))) (node (node (lf 792721505079361672) (lf 12953526425) (lf 68725987057755) (lf 3359055)) (node (lf 32437673615371) (lf 1646787) (lf 16040878247) (lf 83572547584016)) (node (lf 864779649611399312) (lf 15906611405) (lf 7852679267) (lf 11677319203)) (node (lf 62126769446959) (lf 7852433491) (lf 3490073) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 1745107) (lf 3490077)) (node (lf 3422740499) (lf 33539064422427) (lf 68725987057749) (lf 3277139)) (node (lf 120407060603027) (lf 116561924391106) (lf 127558517047462) (lf 102264245534736)) (node (lf 352291) (lf 44535523139655) (lf 134706483716307) (lf 13825064995))) (node (node (node (lf 40133852209159) (lf 138552290541646) (lf 40133852209159) (lf 40133852209159)) (lf 16308953267) (lf 14967038151) (lf 3162411)) (node (lf 10537345173) (lf 35738221912093) (lf 123709890928797) (lf 3514795)) (node (lf 88521223397525) (lf 7047028807) (lf 129207851638955) (lf 105563317338136)) (node (lf 3288670217) (lf 53331750395921) (lf 16980549845) (lf 11677769774))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 2007229) (lf 15101239449) (lf 3391803)) (node (lf 100615582834823) (lf 35738222010417) (lf 1008928926708973774) (lf 3309933)) (node (lf 35736342749213) (lf 58829174300683) (lf 138554573168874) (lf 10469531676)) (node (lf 102266259726474) (lf 132505178579089) (lf 1711436585126035516) (lf 133053121708086))) (node (node (lf 5301985291) (lf 1515577) (lf 122610245066955) (lf 3227973)) (node (lf 10805780629) (lf 811075) (lf 133056612294850) (lf 3342711)) (node (lf 53330676293649) (lf 1679437) (lf 1657386792527921232) (lf 548894)) (node (lf 1360113478899417126) (lf 133604958691475) (lf 3326211) (lf 113262583201856)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 132503030849681) (lf 1810645) (lf 3440927)) (node (lf 5570453523) (lf 1414162721943142426) (lf 68725987057693) (lf 3539287)) (node (lf 120409073868947) (lf 47834057990151) (lf 62129453998121) (lf 117657408552976)) (node (lf 1315106069726691362) (lf 999913480378728646) (lf 134156727894226) (lf 16107044899))) (node (node (node (lf 109960827576454) (lf 128657222615126) (lf 109960827576454) (lf 109960827576454)) (lf 102816619585683) (lf 118211661586583) (lf 3375405)) (node (lf 17044108140563) (lf 12953559227) (lf 139103053717661) (lf 3309923)) (node (lf 6936696433977169445004) (lf 12101532530700077023240) (lf 1071985919098699946) (lf 119856968712216)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 942135) (lf 138550143057966))) (node (node (node (lf 9887797121270329483274) (lf 16912449637) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825655859) (lf 1843353) (lf 3277117)) (node (lf 819738705199775878) (lf 1441187618913386528) (lf 193520556802080) (lf 3408241)) (node (lf 53328528793625) (lf 120410416455883) (lf 16175194347) (lf 119857237147676)) (node (lf 3288703019) (lf 8855446076609772716176) (lf 139104597278908) (lf 13087752250))) (node (node (lf 5301985311) (lf 1405154423445192728) (lf 999920078253867162) (lf 3293511)) (node (lf 17044376608779) (lf 1859779) (lf 958565) (lf 3375485)) (node (lf 106113677893777) (lf 6241755149) (lf 13577312604388730732592) (lf 14630469662)) (node (lf 130853696299174) (lf 133605361344659) (lf 3547567) (lf 12885729344)))) (node (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 131954281685136) (lf 1761367) (lf 3178789)) (node (lf 12013756563) (lf 103366643761306) (lf 139103322218715) (lf 3490139)) (node (lf 981886983818403986) (lf 14430052551) (lf 1908937) (lf 131951059927056)) (node (lf 100617059360903) (lf 1071978770998051014) (lf 133605831098546) (lf 102266258800686))) (node (node (node (lf 2885787659) (lf 123159932829786) (lf 2885787659) (lf 2885787659)) (lf 1515699) (lf 1761493) (lf 3522863)) (node (lf 47830836387863) (lf 16980091067) (lf 9298167940976811344028) (lf 3309929)) (node (lf 8117414155484147122316) (lf 1712329) (lf 68726792478765) (lf 133051108442136)) (node (lf 58827831861259) (lf 123709085573321) (lf 16443580601) (lf 13087719478))) (node (node (node (lf 112159850864778) (lf 133057014022256) (lf 112159850864778) (lf 112159850864778)) (lf 3691405335) (lf 50033349713947) (lf 3408193)) (node (lf 31337759301653) (lf 106115490054320) (lf 123710025212065) (lf 3539313)) (node (lf 35736342732825) (lf 120410282221707) (lf 1958123) (lf 131951865233436)) (node (lf 3288702989) (lf 63228026200147) (lf 1958111) (lf 123157785346106))) (node (node (lf 97317584773261) (lf 106115288719513) (lf 1810525) (lf 3244363)) (node (lf 50031738724379) (lf 630857) (lf 16040927399) (lf 3506557)) (node (lf 123705863905425) (lf 15906480331) (lf 1085498367919390896) (lf 16107044894)) (node (lf 62125695688749) (lf 8929206034056095482002) (lf 3277077) (lf 138551351017536)))) (node (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 11289920813158002606098) (lf 1540278906820018198) (lf 3309861)) (node (lf 15944596496403) (lf 35738222026781) (lf 139103053766861) (lf 3408225)) (node (lf 51131384569883) (lf 14430036103) (lf 1630362445917274154) (lf 10200793112)) (node (lf 100067236438150) (lf 62128917192783) (lf 16443662549) (lf 113261375242286))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 1548473) (lf 15101255833) (lf 3408183)) (node (lf 47830836371475) (lf 139101174472861) (lf 15101321423) (lf 3457387)) (node (lf 1288047087694594070) (lf 1663051) (lf 139104396091627) (lf 95667980976156)) (node (lf 102816082649227) (lf 123709085573265) (lf 68726792364093) (lf 123157516910646))) (node (node (lf 5301854225) (lf 101167352135830) (lf 1558295504352788506) (lf 3522881)) (node (lf 10330428900450345582600) (lf 1597507) (lf 1013431976714698912) (lf 3162487)) (node (lf 53330676293661) (lf 129207314768011) (lf 1958063) (lf 11677319198)) (node (lf 90673421238059478307651596) (lf 102158438002440724053245970) (lf 3195139) (lf 133053390143546))) (node (node (lf 936836693155217544) (lf 1581241) (lf 53332555816989) (lf 3408207)) (node (lf 50029859659787) (lf 1679555) (lf 15235342503) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 14832738445) (lf 7852679251) (lf 12214255651)) (node (lf 62125695688721) (lf 5704933397) (lf 3522841) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6242ec4ed0a79 0x1c2242fc1ff0412 0x218642f870303fa 0xc1a431c39f0715) (w 0xcc41c94865866e 0x1bec3054867872e 0x4fc435c65510d3 0x21be37d865490db)) (q (w 0xe4a438c101027d 0x17bc32f4873876a 0xb442f6865c8cbf 0x4043eb48758c26) (w 0x21e6272850290ef 0x134a43dc6fb0c61 0x21a434e487d82aa 0x191637d864490ff))) (q (q (w 0x22063bb83ad0e01 0x63c334869b0c3d 0x21bc318488385f6 0x221629383968c63) (w 0x2192443c26704bd 0x222e1ca888986e6 0x1b32446c3730729 0xeec183488f8df6)) (q (w 0x17bc30a43bb876a 0x199c37186c48c2b 0x7c229ec2fb0a7a 0x6bc14b48918382) (w 0x22560fe82d09127 0x225e41e847f0ead 0x97a44cc29f0ead 0x2b412f489b818a)))) (q (q (q (w 0x222e4458396913b 0x227e0aa81510e25 0x18e2450c2350021 0x63c10f86170dd6) (w 0x228e15082ca8c73 0x15ca452c6450ca9 0x101c44448a78a7e 0x12ec238846f09be)) (q (w 0x22ae0cc85049153 0x1f82456c59d0b25 0x1f2a457c7f70562 0x22be45782bf0572) (w 0x22c637886f30d3d 0x1bba459c7ff0021 0x1a9c35248b58be2 0x134445cc65d116f))) (q (q (w 0x182a45ec2cf1177 0x21fc268460b916a 0x1bc43798656916b 0x230637d8690917f) (w 0x17b432548c38d3a 0x231e3798646918b 0x231434b48c98c1a 0x200e4018010918b)) (q (w 0x42465c8c10ddd 0x1f9400848cd902e 0x23464038010919f 0xe32469c7cf0021) (w 0xec426f48d58632 0x113422383070952 0x129418348d7897e 0xd3c23848d98952))))) (q (q (q (q (w 0x22e416748db893e 0x18d62f5863491bb 0x45e08c800b022d 0x44a08cc3b1060d) (w 0x11b246fc00d001e 0x18f2470c2eb05da 0x238e32a863d8df6 0x1a2a472c2190515)) (q (w 0x1bec344468b8dd2 0x239e2d887b28d13 0x16c43b648e98fd2 0x42476c76111d7) (w 0x17bc31b48ef8f6e 0x23c62d887c88c6f 0x1a72479c49f060d 0x1bcc37848f58d12))) (q (q (w 0x17b62f686128de3 0x63c32186ed0c31 0x23de33182fa8c27 0x17a60c785e90c41) (w 0x188614a80470525 0x23e617482ed0865 0x1fd247dc1c10a59 0xb5a47ec7e90b5a)) (q (w 0x231c31f48ff841a 0x24062ce85908c7f 0x1762481c4e50a55 0x6640f74905897e) (w 0x19f637d867c920f 0x1bcc34949098d3a 0x243628988589217 0x20c2487c3190729)))) (q (q (q (w 0xdd426f49118a26 0x8e412e49138726 0x157c28449158332 0x6640f849178332) (w 0xa8414f875a9233 0x1d6414f87de9237 0x1cfc15587ae923b 0xba4177850a923f)) (q (w 0x184e309826e9243 0x42491c79d0021 0x128409849258ff6 0x1d440798836924f) (w 0x24ae0df81ec9253 0x24b615782230525 0x24be062822f04bd 0x24c619b833b0af1))) (q (q (w 0x20da499c5eb0da1 0x24d63a88849090a 0xf3e1818305079d 0xa3237dc6fb0d75) (w 0x7ba49bc2a5036a 0x223c35d493983e6 0xa5235dc51d0ad2 0x1bec377488f845e)) (q (w 0x8dc11f82949277 0x24fe452828a927b 0x1bac2ed4941859a 0x63c00186171287) (w 0x251e19e802e928b 0x176e2ee85db0005 0xe522eec6f10d9d 0x16642e146cf8042)))))) (q (q (q (q (q (w 0x191c37986329293 0x252e452828c8c8f 0xe5a4a6c26b0f61 0xee4183494f869e) (w 0x17be2f7864c8773 0xe5a326c6450ddd 0xd641cb495186ba 0x17ae2f5865a92a7)) (q (w 0x1b424aac1af03e1 0x14fc2e545eb8bd6 0x126e24d88f28da3 0x1dc4479c05d0e25) (w 0x2566087846e92af 0x19244adc6d30d7d 0x174412385ca92bb 0x25860da851e92bf))) (q (q (w 0x174235ec6f30d79 0x15ca4b1c29b0a62 0xbb423a49658a2a 0x1bac342496785d6) (w 0x1bac33a46858cc6 0x19d617d834b0cc6 0x173a4b4c2b30b9d 0x7ec38b496b8b4e)) (q (w 0x7840fe896d8f56 0x25b6430896c92df 0xe524b8c5330b8d 0xfa423a4973862a) (w 0x25de299856a92eb 0x25e62ae8319072d 0xc1a46ac55d11a9 0xa943a2497b892a)))) (q (q (q (w 0x7c011843292fb 0x2606207830692ff 0xc1a4c1c04703d9 0x7c221ac4350876) (w 0xc6c21949858ac2 0x261e22583068637 0x25ea4c4c1b50f95 0x1241c944938926)) (q (w 0x262e0e181f092f7 0xb6a08cc3b70231 0x171a4c6c2dd047e 0x198a2f8c5f10dde) (w 0x250e17d80031286 0x263e11b823905b1 0xc1a4c8c21b1289 0x13842c843c98792))) (q (q (w 0x265611882649327 0xa624cbc50d0b75 0x155c41749998462 0x267610a82dc9337) (w 0x267e41480f70e99 0x133a4d0c3330641 0xc1425c48dd91ba 0xeb426944b7896e)) (q (w 0x268e35386d48973 0x8c414a823f04bd 0x269e20a858e934b 0x26a63ca805d0e09) (w 0x7b2481c5571205 0x21fc26749ab8416 0x11dc4d7c13f135b 0x11ba4d8c46d01d6))))) (q (q (q (q (w 0x4fa4d9c47506ea 0x8c42cb49b5816e 0x26e6379860c936f 0x26ee0bd83c509bd) (w 0xd061a083451285 0x26f619c83310a11 0x3c44da88c90519 0x11b40248362937f)) (q (w 0xaac16649c188de 0x27161be854a9387 0x17c622c85f10d21 0x15e24e3c5330a35) (w 0x272e2eb89c98a26 0x1a4a4e6c16b05b1 0x117443886939372 0xf4c4a149b98202))) (q (q (w 0x111c18343d387b6 0x11144c343db889a 0xf261e183c8930f 0x273e1a180f308b9) (w 0x1a524e2c9c50ae5 0xa4a35fc6bf0da6 0x134a369c23d048e 0x3c409f49d190fe)) (q (w 0x131418c843293a7 0x275e23e845c93ab 0x133a4ecc33f0725 0x277622d89db9186) (w 0xd342f386530cf5 0x268c352434d8006 0x268e11885908d4b 0x277e2c7823d0b2d)))) (q (q (q (w 0xe2a4f0c2270b21 0x1c0a484c4d31212 0x274409f49e380be 0x279e1cf856693cb) (w 0x133a4f4c39f0f55 0xae439f49eb8d3e 0x19ae33582fa93db 0x14124f7c2bf1399)) (q (w 0x15642ec49f18046 0x27d645f85c693e7 0x27de1508165059a 0x270a4fcc87f027d) (w 0x19024fdc6a90cbe 0x1a9426646418cc2 0xa4c3cb49fd8ace 0x137a4ffc29b054a))) (q (q (w 0x4044f24a018282 0x8c01082629407 0x281e1cf856a940b 0x277a504c39f13f9) (w 0x230c2684a0b89ca 0x283e2a785d8941b 0x198a508c0c3027d 0x198e17d86ab0dd6)) (q (w 0x1762509c09504bd 0x5543af4a158aae 0x28660e3852e942f 0xc1c1f883770016) (w 0x1e7c2868a089437 0x282621684c50a06 0x286c04a80991349 0x286e2ab84e507e2))))))) (q (q (q (q (q (q (w 0x1e842d88795080e 0x1e7422a847d1412 0x155c2728a0b0a62 0x27862d089e09413) (w 0xfa43d085b10f2a 0xc1a50ec4e51416 0x28862a18a1f880e 0x1e5450d83050a99)) (q (w 0x287425e87a10b62 0x286e3ce8a0b1442 0x1ebc50d8a090f49 0x285450e87a31442) (w 0x28263d58a0b0f3a 0x1702333c66705f5 0xc8250dc5670bba 0x287628185050046))) (q (q (w 0x287a510c31d0a15 0x282c3ce8a090a82 0x287e1cc89d89413 0x1342511c59d0b95) (w 0xcfc2964a258d3a 0x4041474a27835e 0xd5424a846c9453 0x168411385929457)) (q (w 0x16ec13d8452945b 0x28c6080845c945f 0x1e5a334c66905f5 0x27b608080f313da) (w 0x1a5a342c68505f5 0x44423a46978d4e 0xb3443786909467 0x21be4fd84ce8d23)))) (q (q (q (w 0x14ac294804b06c1 0x129625285ca93f7 0x11dc23e85cb0f5d 0x28de46c85ca946b) (w 0xb4251cc5130ae5 0x7c12e4a3b84d6 0xbb41f84a3d84be 0xc86174832087e3)) (q (w 0xd821fac2ed07e9 0xbb41f9436185d6 0xfde17683f687e7 0xd8a1b2c2eb06c9) (w 0xbac444436385d6 0x236e26188da9113 0x23524bac4c112e9 0xb144b648d5898a))) (q (q (w 0x268617489a092db 0xc4a0ddc1870375 0xb8c1a5431385c2 0x6f60c381bc8697) (w 0x166a288c4eb0a21 0x624110459b89de 0x87e0c4821e8443 0x6e21efc2e507bd)) (q (w 0x6140ca41b9830e 0xc461708310832b 0xc6a0c5c18b09c5 0x1584439431b898a) (w 0x18e60c4863889c7 0xd32439c2d31229 0xb8c1a0434d85c6 0xf4e17283d28683))))) (q (q (q (q (w 0xa51fc14b10e1 0x179c00145e58bca 0x177e2ef80028bcf 0xa2f0c5e10005) (w 0x185c0c740038bc6 0x185e30c818e8bc7 0x63a30cc61b031d 0x187c0c7461b8c3a)) (q (w 0x77e31781de831f 0xcba17dc66505f5 0x1b842d9432f8ce6 0x187e37285b28c3b) (w 0x16ca317c6e70b65 0x1bcc30245b38dbe 0x17ee37485fa8c0b 0x17f2197c6e9065d))) (q (q (w 0x1a9c30345fd8d4e 0x17fe33085fe8c0f 0x1aaa304c6610c11 0x1bac31146618dd6) (w 0x189e37586268c47 0x1ab22d9c6eb0b65 0x1bb42ef46658dda 0x185e37686168bbf)) (q (w 0x178217dc6ed05f5 0x1b8c30c45e18dc6 0x199e37186668c33 0x186a001c6cb0005) (w 0x1a6c2fa461b8d96 0x19be34d866e8beb 0x1a0a339c69b0cf1 0x1a6c2f246798d36)))) (q (q (q (w 0x19a634d86688bcb 0x179a316c6530c59 0xb9c0c545e78ca6 0xbbc008418b89d2) (w 0x194e16f801089d3 0x42341c55b1315 0x204c008469b8ed2 0x1aae40780108d4f)) (q (w 0x42356c7490021 0x50c4df46cb9016 0x67c121825e8dbf 0x26c19085910a16) (w 0xc141f88007012a 0x12f425f84bb06c2 0x155c294804b142a 0x282450584e51206))) (q (q (w 0x1b8e463828a8dc3 0x1b9636b8615147d 0x137a373c64d0b85 0xa7c16646e988ee) (w 0x1bb602f879e8dd7 0x11c0e546f38e06 0x262e0e582988e93 0x147a4dfc00b0132)) (q (w 0x17ac2b54a41850e 0x179431d4a43859e 0x98a10fc21f0c77 0xd3c3794a458322) (w 0x3ac39f847102e2 0x125405b89b513a6 0xd3c1c946f38282 0x1b8e371860c948f)))))) (q (q (q (q (q (w 0x165a4d3c409134d 0x278a205c5910816 0x15742ec4a498422 0x1762526c79f1497) (w 0x29463d58a4f8aa2 0x1292529c54b0ae5 0x24ec4e344a58a92 0x171c465845c9277)) (q (w 0x2956152848501ee 0xc3e187830b1285 0x295e15085eb059d 0x261a52cc485139d) (w 0x27d41674a5b8f3a 0x1e5411889fe93eb 0x147c2d885c7035e 0x29544ad86ef0f2e))) (q (q (w 0x12144e786951182 0x2541f849ff8686 0x271628989c494bb 0x1e844ff85311471) (w 0x298604d83f094bf 0x1ac2531c19d04c5 0x2bc532c18b0bce 0x4fc4e3806b00ca)) (q (w 0x1a6434a861512b6 0x121407989cf0286 0x5c426f4a678686 0x278c534c4ab078a) (w 0x113c3908a670e7e 0x1eac2bd877d0f36 0xa6c2e349e38f52 0x29ae2d8879494cf)))) (q (q (q (w 0x1b8452d89e30ebd 0x1afc22f49e3949a 0xa6c07581348d7f 0x1e8413c8a6a826b) (w 0x29b615d82d894d7 0x27fc39f84db14d6 0x1e7c3d487ab0a66 0x12f43d086e1097e)) (q (w 0xb3a535c9e30ebe 0x29c60408a6f83e6 0xa54381829b00aa 0x18544da80eb00be) (w 0x1642539c14d0cbe 0x271c2708a1d0b6a 0x1e741188a730d86 0x18e2539c79f0f42))) (q (q (w 0xb3404781b3034a 0xa2c146845f059e 0x21a4463890b0caa 0x40415088710c1a) (w 0x16c43ca8a730f2e 0x2dc5358799029a 0x27fc39f844f0e42 0x1e843cf875f0686)) (q (w 0x12f425f84d909b6 0x1eac29989e30bae 0x1ea452d857b0f4e 0x278e527808f8dc2) (w 0x8644ffc3d10b25 0x1e7c52489ca94d7 0x1d7c52d83c3097e 0x26d2524c08f13c6))))) (q (q (q (q (w 0x197c30a82cf026a 0x13840a6851b0d86 0x7cc39085310702 0x272c2278573143a) (w 0x1cfc52487990a26 0x1e7c3af834314be 0x12fc26d84d50f42 0x15441e189e3097a)) (q (w 0x1ea452d879d011e 0x27c31c408f8dc2 0x6e4027828b0242 0x62c28d851d0692) (w 0x198431385f50e7e 0x80c2f1818f02e2 0x16c40d2886110be 0x1af432a82cf059a))) (q (q (w 0x18344348605118e 0x1e9c05b89ed027e 0x1e640a0829b0efa 0x113c39082bd0ebe) (w 0x15141bd87ab09be 0x167451185cf0a62 0x1ea41b3857b0f42 0x23c3d784a90dc2)) (q (w 0x1d24149409f94b6 0x17d61188135852a 0x26d204fc43d013d 0x8644c9485f81e6) (w 0x231c35e828b0a36 0x1cfc0a189b50c1a 0xa6c15982bf0f2e 0x1c0c32a8a709327)))) (q (q (q (w 0x5344da805f10d2 0x113c39089930f32 0x1e7c1a184bd0f42 0x14c437087a9097e) (w 0x27b414d837b0702 0x27c3af859d0b9e 0x1ebc52d84a91446 0x23e04f84db011e)) (q (w 0x27e2dd84f504b9 0x27d2443c219110d 0x15cc2bc853103e6 0x67449149938a26) (w 0x278e118811104ba 0x1bb6376855d148d 0x27d606580cd1245 0x1cfc150810d0f2d))) (q (q (w 0x2672523c9c3059a 0x16c43ca84dd04f2 0x12ec24a89bb0786 0x1374376875e89bb) (w 0x125425d89bb0e06 0x5844da875e89bb 0x113c39046ed81d6 0x15ac36b86150dda)) (q (w 0x11c43d5896d0a66 0xf141b983c30e06 0x125425d87a90732 0x100444143c38f5e) (w 0xa342e385c30366 0x1e7c3cb830b0542 0x1e6c3d3855d13c6 0x9b42ec80eb0efa)))))))) (q (q (q (q (q (q (q (w 0x195420f8a4704ce 0x21a446386f10d16 0x2dc4da860d0c1e 0x11c41e883ef01d6) (w 0x16642c741b388da 0x247c27085c30ddb 0x1af43788171138e 0x26d402f860d0e06)) (q (w 0x50425d89b301d6 0x26624f1c7af0a66 0x100447b41cb8396 0xa842e385c30cc2) (w 0x271c20f818b0616 0x183c35e86f10d16 0x1e6c3d386f30c1a 0x2dc29984bb06ce))) (q (q (w 0xc2c0e587968617 0x1e7c4f183d108d6 0x6cc19f8357069e 0x14cc2d887950ebe) (w 0xd9c3d4857b0f56 0x125426f81410f5e 0x113c3908a4f0976 0x12ec26e87990786)) (q (w 0x146c1c383ae8367 0x19842b3818b064a 0x63c2f1850d0cf2 0x99c13682030b76) (w 0x195420f82cd059e 0x1c435e868b1266 0x1834307861110d2 0x50405b89b502fa)))) (q (q (q (w 0x1c8415e87990ebe 0x4a41e880eb089e 0x11b423884df0536 0xddc1bd85cf0f56) (w 0x288c2ce85310a8a 0x125421e87a10366 0x1e9c04787a30976 0x1ea42bd84c90efa)) (q (w 0x23e52d83670dc2 0x17c2094c31f0865 0x1e820bec5330686 0x72e3d681b38b5a) (w 0x159a185c13f0ebd 0x22721c3c5cb0a62 0x14cc2b343af8432 0x1006075813e8787))) (q (q (w 0x11ae2d385490b95 0x137619f80eb08e1 0x15b22f8c33f08d9 0x116a33cc2d10bd6) (w 0x1742370c0f3090a 0x7cc16d46f3848e 0xafc13b82d893c7 0x5540a787990e42)) (q (w 0x15142d28a34948f 0x296e0af88dc9493 0xc4a342c68507bd 0x297e43183138032) (w 0x19c2538c8b70999 0xf7401c80190bce 0x116422e886314be 0x12bc258830694bf))))) (q (q (q (q (w 0x27b439f85d114e7 0x11743af879d01e6 0x14a419f845894eb 0x282c272855707a2) (w 0xc4e189838a94ef 0x29d253cc2390b25 0x29d6266869d1182 0x170253dc1650599)) (q (w 0xf4422d4a7d8a66 0x2a0615f879894ff 0x5040a48a470e7d 0x2a0e139825e948f) (w 0x15e243cc55710f1 0x2345324a858422 0x116428d80390032 0x230437d838b08ba))) (q (q (w 0xd0c266869d0cfa 0xf7c17c831294cb 0xc2ef86870cda 0x116401c8019011a) (w 0x19f4460838b08ba 0x1e5a189c4cd0d3a 0x139429448939126 0x163a544c557150f)) (q (w 0xb6a545c5a307c6 0xaf416c4a8d82de 0x5040af8799151f 0x15041aa85289523) (w 0x2a5626085d89527 0x11c41f5810b1245 0xb7254bc4c108da 0x9f43904a998422)))) (q (q (q (w 0x57c0ac8a910f32 0x229e2a788a69537 0x133a54ec5e90d71 0x2a862e28a9f9162) (w 0x1532551c4c1149d 0x155c5438a090602 0x2a9e2cc8590954b 0xcd628583350a09)) (q (w 0x296a554c10d0529 0xdd44fd4aab853e 0xa5a4fdc4e5150e 0x4fa556c2990472) (w 0x42414b48b5916a 0xfca558c1c5155f 0x28ac559c4710132 0x12ec182849506aa))) (q (q (w 0x26fe04d89be892b 0x159a515c54d0a51 0x145452945398a72 0x97255ac3010aa2) (w 0x13845534ab78462 0x2ae62f486dc954f 0xc1a55dc2670599 0x16ea24ec4a1093a)) (q (w 0x17141338abd8b32 0x1a7c32f86f1059a 0x264c1cc84d10d52 0x186431481ba9327) (w 0x264e2898992957f 0x171a560c27905ad 0x123c15284d11162 0x8e011819e9163)))))) (q (q (q (q (q (w 0x140a561c5450b95 0x98a011c5050046 0x2712562c265046e 0x2b1e3d589c58aa2) (w 0x1cfa564c399073e 0x6e419188b1093a 0x1ae431483470a22 0x17a430c89c70a3a)) (q (w 0x171c0d481d50afa 0x14cc2b3856b0b82 0x1bec3be87a70f3a 0x1bc435189330d3a) (w 0xd1e23b84d10d3e 0x222235cc26705a1 0x99c2dd4acb880e 0x2b3e2a08528959b))) (q (q (w 0x2b462208437060d 0x2872569c5170a05 0x1ae256ac5030666 0x112418346b98cbe) (w 0x2dc4f24ad788a2 0x11cc39080eb029e 0x273256cc4070892 0x2b761418adb8576)) (q (w 0x1eb450a84c10365 0xa0c16e4adf8f46 0x103c1bc886495c3 0x2b8e2a0857290cb) (w 0xb32559cab308d9 0x41c2374ae58542 0x2a5c1ab892307d6 0xa841674a978982)))) (q (q (q (w 0x144c5518ad495cf 0x1e7427383850aa2 0x108c2f889089547 0x16ea2f8c4c10612) (w 0x247c2cc879904f2 0x1cfc24785c70b82 0x17c4283819d152e 0x1e542b38ad10a1a)) (q (w 0x16bc49986f10f42 0x134c351869f0b5a 0x2a5e1cf87af0f3a 0x53c39084430365) (w 0x1eac2998a9715d3 0x1e7427387ad1546 0x1e943d187af0f52 0x15ca54bcadf0ebe))) (q (q (w 0x10dc23685451112 0x2b5421184c115a2 0x22262a885130a06 0x2a8e1cf8ae909a5) (w 0xe1e28685b5070d 0x2ba62d482750b75 0x24cc2d78795070e 0x1eac1cf8aa30d46)) (q (w 0x22261c2879d1112 0x2a5a312c5e50c49 0x1e943d187ad1112 0x2b7c3ce84e70ebe) (w 0x53c1a38ac69113 0x16b43d084430e42 0x21943d787a91592 0x1e821a3c7ad0f3a))))) (q (q (q (q (w 0xd1c24f85ad15a2 0x1eb43ce8adf1112 0xd1e3af87a50f46 0x16a4444c2b70b9d) (w 0x2a8e2868502952f 0xd1c563c43d0365 0x223c49143478f5a 0xad41118294911f)) (q (w 0x2b7e16085ce9593 0x14345744aeb8b52 0x295e52b856c95db 0x1b342be86fb138d) (w 0xe7c29985671436 0x1eb428685130f56 0xd1c23e87a90686 0x4ec05180d89437))) (q (q (w 0x28e056875f01e6 0x4ec09e82c701b9 0xa6c16b875f0f32 0x297c2bf83290b8a) (w 0x1e6c4eb84590716 0x1aa42ff85ad0efa 0x1bc434e88c10cfa 0x11f41cf84cd0d3e)) (q (w 0x2b418540d983e6 0xb1e27a82628277 0xcfc50a84290a52 0x14c4499856d01b2) (w 0xe7c26689fd0d46 0x286c28985570f56 0xd1c23e850d0b72 0x110c39085af0f2a)))) (q (q (q (w 0x3663d685ad0f42 0x17dc47b83290145 0xf7400185db0866 0x6401c83d107ae) (w 0xe2c4eb84590612 0x1a742ff867d1182 0x1e6c3d384cd0d52 0x16b43d0847d0efa)) (q (w 0x28e111825e8033 0x9d428187970856 0x7cc27388dd0542 0x2b442b985790a82) (w 0x2a143cc81650f3a 0xc2e22187210aa2 0xe7c1d087ab0e06 0x2ac444743298732))) (q (q (w 0x1cfc3cb85c50536 0x3cc08080eb0afe 0x275c22c84e7033a 0x109c28185090ebe) (w 0x1e843ce80190bae 0x1eb42d787950b5a 0x1a7c378869d1182 0xcba00cc47d099a)) (q (w 0x1864013830d0a1e 0x6ec31485e10cce 0x115c2e0828f0a76 0x15fc1eb83dd0b0a) (w 0xd0c3be879b0f4e 0xa8446e4027868a 0xd0c50a87a8861b 0x7144fa80a2865f))))))) (q (q (q (q (q (q (w 0xa5c2988a66838b 0x9d40e243458a5a 0x1e5c298852d038b 0x1e842bf80270b82) (w 0xcfc2d787950b5a 0x9e1a187a90aae 0x4043cb81c50689 0xc2a0e2c55701d6)) (q (w 0x9c38187ab078e 0x1d7c0e2845b00be 0x6419f83430f52 0x1a842f788c10de2) (w 0x1334354869d0d3e 0xd9c39080d90652 0x1e843ca8ad10886 0x1e7423e85ad0b5e))) (q (q (w 0x1fa00cc7ad068e 0x2b7c39f40278282 0x1e5206cc47708fe 0x29d20e2c5af15d2) (w 0x24cc1c3847706fa 0x1eac1cf84d30d46 0x11043ce8ad10a26 0xca6461845c8617)) (q (w 0x1d7c523830b15d1 0x1e9400c87af068e 0x16b43d085af0f2a 0xd1c197830b8f5a) (w 0xb1e2dc82c6865f 0x14a4197842915d2 0xd0c3d485570a86 0x1e54568830b067e)))) (q (q (q (w 0x1e742d685af0f42 0x643d783470f5a 0xf2457140198f4a 0x1eb456380188617) (w 0xe7c34f84cc8033 0x144c53b87ab1216 0xcec23e832f9412 0x1e8c1aa8a88868b)) (q (w 0x28242038307068a 0xd163ce833b1416 0x155c56a84231415 0xd1e3ce887909ca) (w 0xd1600c8385068a 0x1eba1eec3ef0b2d 0xcba1a2c7a5068a 0xd1c19d8a09146a))) (q (q (w 0xcbe3d2859d070a 0x28241a3c49b1445 0xcec43c450f8f3a 0x1e8c287853b8666) (w 0xcbe00c8345065e 0x1e6c189851313d1 0x14cc4fe43458efa 0x144c3d5450f873e)) (q (w 0x1ea42fbc50d0a1e 0x1ae42dd462988fa 0x59426785a10d52 0x2a142bc879903e6) (w 0xe843d587030aa2 0x1e6c1898399073e 0xc4e00c857b0efa 0x1c82333c2a10d21))))) (q (q (q (q (w 0xd0c20b84430626 0x18a6314847d0f52 0x11f41cf853314c9 0x1a8615089928d23) (w 0x293a35cc3371569 0x1a443d58455098e 0x1e6c3be857b0f52 0xcbc3d786290032)) (q (w 0xd12314c3850f4a 0x22e4269434581b2 0x1e640b282cd0d23 0x1eac14d82bf073e) (w 0x11fc52485cf0e7e 0x16ec189826708ee 0x2b442218721068a 0xd0c2bd879d082e))) (q (q (w 0xc4e00c859d0f52 0x2304431841908b1 0xe7c266869d0cfa 0x2ba428987ab01b2) (w 0xc4c3d085b10f2a 0x1e9400c86290b3a 0xc4e19787a90686 0x14421a2c6a509a1)) (q (w 0x1b6435a859b05f2 0x6a40ea861b0c2e 0x15ac2e085c70353 0x1a8c34f89330de2) (w 0xe7c299850f099a 0x2d409f44198af6 0xdf41bb846c8a1f 0x1e9c20c8a508c53)))) (q (q (q (w 0x6426087a90efa 0x223e24f8a228e07 0x2b4431487030f5e 0x643ce83e90982) (w 0x1e5c1188aa88e07 0x264c14d82a1123e 0x9e4390879902ca 0x15443d7801904f6)) (q (w 0x247e2d085ba9173 0x1e9c20c87ab1172 0x16c43ca80190efa 0x1c0c3d087af0bee) (w 0xcbc3d483130f46 0x14c44fe44198f4a 0x126c3d58a23073e 0x1e74286833b0a26))) (q (q (w 0x16c43ca841915d2 0xcbc3d287030f42 0x106600c83130f46 0x17c44f280ad0865) (w 0x17c6260846f01d6 0x53c2f8839f14a1 0x130422187210ebe 0x31c22945f187d2)) (q (w 0xb1c3af892315b2 0x271c19f84730216 0x164c2c7823309c2 0x16d419d87a10f4a) (w 0x198e331818a8bef 0x1e62381c0c714c5 0x114c3af887d15b6 0x1bec45b85f7080e)))))) (q (q (q (q (q (w 0xcec2b386cd0daa 0x16c43ca850d0b72 0x123c39f85f10f42 0xc4c3d1841908ee) (w 0x14cc3d2839f0032 0x1e522fbc32f0f52 0x17c43d085b1145a 0xc4c3d1841908ee)) (q (w 0x1e5245cc7a50032 0x17c43d085b104ea 0xc4c3d1841908ee 0x3424f4c7a50032) (w 0x11c41ab830708a2 0x9740ce89230216 0x162c56a85d704be 0xfbc4f485bb0b0e))) (q (q (w 0xe143ce88b9080e 0x17c43d085b10f2a 0x106423b848f0e7e 0x1e9400c83130f46) (w 0x22dc360458b8bee 0x101c2c38a2e8bef 0x154456a86b91172 0x1e542c587ab0a26)) (q (w 0x1ebc2f887a10b62 0x1e9400c83850f3a 0x11dc18987a3065e 0x18a4568432f8832) (w 0x134a2c3c3e90982 0x1cfc36a8a91116e 0x1eac160839f070e 0x1e5457485b90a26)))) (q (q (q (w 0x173c2c387a10b62 0x11dc197859d1446 0x1e8c3d2879d0832 0xc1a189c0190626) (w 0x8c414a432f86f2 0xf0a20cc797070f 0x8ac2c9458b873e 0x161c44745f18b42)) (q (w 0x29842c8458795a2 0x112c047488f8b1e 0x33a00cc3130032 0x64526408f800a) (w 0x22e62a083068627 0x27a62ae83190a05 0x172a01fc03f0ce9 0x27d646a837506ee))) (q (q (w 0x2b5a0e2c1c50f59 0xd441834a1b8a8a 0x11ae2358306945f 0x15aa51ac3590725) (w 0x12742384a478d4a 0x29362a1895e9493 0xd445674a51860e 0x15744874a5f8ab2)) (q (w 0x298e2ae839494c3 0x299610182070bd1 0x29da533ca810e7d 0xf445054a099412) (w 0xcfc1ac87a308b2 0xf9c1834a75954a 0xc7418a89231416 0x7cc2b44a778f3a))))) (q (q (q (q (w 0x2a062dd82d70a1a 0x6a62b381a90ad5 0xb62548c16f05b1 0x1b6c2cd4aa984f2) (w 0xdd44c046db8cd2 0x6a41d286da9563 0x1ea429985c70b82 0x1df43cd87a714ea)) (q (w 0x1eac2bd80190f3e 0x24cc34e88c10f5e 0x29d634f86f10d46 0x248c2d8819d0f29) (w 0x145c505830707ce 0xd7453b88790a16 0x1e742728aa506a2 0x2ae42cd43e78aba))) (q (q (w 0xfbc08784749417 0x23541bb857294ef 0x2a961d985530a26 0xe4a55cc9930f31) (w 0x2b1e183857306ee 0xee2567c5b5111d 0x13140e543b38766 0xc4c0e5c0190f3e)) (q (w 0x641f3879e8773 0x643cf84c50f42 0x404449851c87cf 0x223c4ee84e101d6) (w 0xea453a83f907fa 0x170414d85990352 0x1bec49986f10b8e 0x133c34e86a30d3e)))) (q (q (q (w 0x15ec3d1877d0f4e 0x1ea43d787ab0a66 0x130c3af84c507ce 0x28220d4c0190f3e) (w 0x133c34e88c10a76 0x13840d7852087cf 0x115c11889b70532 0x21c409f879701d6)) (q (w 0x1aa430a83d10836 0x16c43ca869d0df6 0xa6c1588ab887f3 0x1cfc3cb8231052a) (w 0x277437080eb0202 0x23042d8879507f2 0x1ea43d784cf0d3a 0x1e8c1dc81a907ce))) (q (q (w 0x13143d0875f0986 0xc4c2eb80190f3e 0x9f416c41a98f4a 0x53c39081410773) (w 0x1cfa1f3c1550f32 0x524390879915ba 0x1e940d4814f02aa 0x101c44741a98ebe)) (q (w 0x72c2ce84e50b1e 0x643cf84c50986 0x106222bc3130352 0x1e5407589ed0202) (w 0x133c1fc85b113ba 0x13143d084570f52 0x1e7c26187a30ebe 0xc4c0d481cb0032))))))))) (q (q (q (q (q (q (q (q (w 0x299c1f341cb8f4a 0x6a40e581550292 0x134a0d4c7a50ebe 0xc4e2b381cb8d4a) (w 0x14221f3c19d1441 0x298a1fcc19d063a 0x130c5254419863a 0x1e8c00c879f08af)) (q (w 0x6a43d287af08fa 0x17541bd89f48e43 0x71456885b50582 0x101c1fa41c58f3a) (w 0x1574262890e8bab 0x157426289508ebf 0x2444ea477d8632 0x7143d047978132))) (q (q (w 0x1c8423b80190f3e 0x6a43d1847f0e7e 0x7163d685ad0f4a 0x1e9e2ae84c312a5) (w 0x1ea600c879f0632 0x11bc4ea80eb0275 0x253c183413b8986 0x130c3ce813b07c2)) (q (w 0xce44e883190aba 0x139c4f48a610732 0x11dc3d2879d0f52 0x1e7c0e284c30352) (w 0x4ee3d681b30032 0x6ce2ae831515a5 0xc1a0e2c4c30bb1 0x167406c433986f6)))) (q (q (q (w 0x1e940d487210276 0xe644f240d98f46 0x1e7c22b80d88277 0x1a942b640d98032) (w 0x1e761d684b907c3 0xafc16c82430b9d 0x1ea450b87988f53 0x1c8454d873f0282)) (q (w 0x1e940d4847701b2 0x6a6450829481b3 0xa32390c4bf12e5 0x241406c473f918a) (w 0x1e7c2ae80190f3e 0x236452840198032 0x1e7e10c825c81b3 0x23623d4c5a90b9d))) (q (q (w 0x1ebe26f87ab8896 0x15ca449c5a50b9d 0x261a462c30706fa 0x16d42b943b18762) (w 0x12e24a7c5450b96 0x2a8225cc3ad148e 0x116a4a8c48f02ba 0x254008495381ee)) (q (w 0x66c0f74973803e 0x1f2415c874093a3 0xc324f6c47d08fe 0x123c437430d88fa) (w 0xaac24788dc90df 0x11f445d8ae693eb 0x285e272852e9413 0x291e1cb83b506c9))))) (q (q (q (q (w 0x7b2528c2a50b8d 0x298e1468a61835e 0x1ee2533c5eb12ed 0x3f42f34a7580de) (w 0x252c5734a9b81f2 0x3fc2f24ab98542 0x129c1834ad381f6 0x11fc55544a78956)) (q (w 0x2b7e02f870495b3 0x2a8a571c47f13b9 0x101c2c74aa389c2 0xae414b4aef8822) (w 0x2bce02f87b895e3 0x7b257ac4f503dd 0x70414b4af7841e 0x40419484cc95f3))) (q (q (w 0x2bee2728aee8653 0x173a57ec40707e1 0x13142ec4aff8472 0x2c0e0e681f09603) (w 0xc2e222830b130d 0x2972582c20f03dd 0xdcc1b24a5d880e 0x133c4618458960f)) (q (w 0x14ac1bb83609613 0x8d414a43618a5e 0x2c3624787409617 0xc1a543c54d150d) (w 0x2bec56a8b0f8676 0x1642588c4e50aae 0xa4a589c22b0b42 0xc1a58ac297012e)))) (q (q (q (w 0x57439d4b17862a 0x24dc326897082bb 0x126c237464d854a 0xc1c207846e926f) (w 0x252e4a582ce9633 0xcba58dc0930021 0xcbe23a84710812 0xe52583cb070729)) (q (w 0xfa42cb4acb9596 0x2c7e1f489de963b 0x2b9a58cc9b31631 0x98a533c20914ce) (w 0x67c2854b218332 0x20f41e08710833f 0xb3a591c1fd03f6 0xc6a592c29f02b6))) (q (q (w 0xf043894b27880e 0x2ca60fe81fb108a 0x142a323c6470511 0xcc41974b2b8632) (w 0x25da197c3970726 0xdf425a4331868a 0x2cbe2e785cd165b 0x28ea598c5310a59)) (q (w 0x2b2c4ea4a3b83fa 0x79a565c31912f2 0xcfc29046318c62 0x2cd618c85089667) (w 0x13a59bc0610e25 0x2862027c5e10be6 0xc5c58c45f38a9e 0x2cc218bc8f90866)))))) (q (q (q (q (q (w 0x11c258cc56b035e 0xfce51983f30812 0x79c14481910f3d 0x211a3cfc6370bde) (w 0x144c2824b318b26 0x244e48989869673 0x268a45cc9311171 0x2c3c2dd4b3b8b3a)) (q (w 0x8e42e64b0f846e 0xbb45874b3d8a86 0x16742c8858f167a 0xddc2974b3d95de) (w 0x1bc3804b3f8a56 0x1743864b4180c2 0x2d065a08b438ed6 0xc4a5a2c3a30ad9))) (q (q (w 0x1bc3b84313873e 0x1d940a98708968f 0x26840cf4b498fda 0x15a25a5c1c7000a) (w 0x1d2a5a6c6a31266 0x2d3e3e8876b01e2 0x1f743bb80f10ead 0x2d4e2d8882a96a3)) (q (w 0x2d345aac48f099d 0x2d3618988270e96 0x2d4c5a685b11221 0xc4c3df4b4d8a1a) (w 0x2d343dc87c516af 0x8400e80e90282 0x66c0f7850b03e6 0x4dc5a581c30022)))) (q (q (q (w 0x114c11c822b0476 0xe04180850d0b72 0x2a1c2978ad50a62 0x118425d84c31512) (w 0x1084447846708d2 0xbb459e8a150aae 0x2bbc2c8858f0136 0x223c5498b0e803b)) (q (w 0x74507854f0842 0x16442c782ed15de 0x1ef42d88828803b 0x2a1e4788834941f) (w 0x62587cb530f7d 0x7f43f34b4b9682 0x2d660af873a969b 0x2d6e3f3806f0ec9))) (q (q (w 0x2d760dc85e50c55 0x2d7e38c820b0fe9 0x9925b0c19703e1 0x16425b1c197018e) (w 0xdec2a54b658486 0x922a5c5750af2 0xcd41904025863a 0x2d9e272850a866b)) (q (w 0x2da611b823f0525 0x2dae1d083ad1045 0x2db623e847f0eb5 0x15e21a2c3450ad9) (w 0x11fc3a14b6f8792 0x1ac40c54b718fae 0x2dd61a1838a96e7 0x11d623a89b306c5))))) (q (q (q (q (w 0x14221b0c55b06c1 0x123c4204b778aae 0x17325bccb6d0e9e 0x15741cb4b7b8b3a) (w 0x15261be854896fb 0xd825bfc50d0a09 0x156c44843618382 0x2e060e0852e9123)) (q (w 0x27fa5c1c01f1121 0x2de449a49ff8b32 0x2dfe2708b7e926b 0x2c2e58580990b25) (w 0x173a5c2c5330ee9 0xc1a5c3c5cd0a92 0x7ba5c4c3c50796 0x126c25a4b8b803e))) (q (q (w 0x1b4c0238294971b 0x1d82369c23d048e 0x2e3e3b685b104f6 0x2ad25c8c39f09a1) (w 0xbf618182fd0792 0xc0e29f86f30da1 0x15d2368c55112c9 0x44a379c5130aa2)) (q (w 0xadc2e649658092 0x16bc3b04b938b52 0x16ea5cbc779172b 0x2e6e2d48b99847e) (w 0x1da42a28ad111d5 0x2e6c2e68ae90ec2 0x1d82475c5130b52 0x16b43bc4b9b8b62)))) (q (q (q (w 0x16a45cc85ce973b 0x2e7e1a1876e9733 0xc1a5d0c34308b9 0x43423743cd879a) (w 0x5c045821e9747 0x79c144828d043f 0xb2c32a887b0c8a 0xe41464ba5836a)) (q (w 0x2e9432a8ba78c8a 0x2e9a5d2c1b50596 0x6d428e4ba7836a 0x2eae23e876e9753) (w 0x2eb62c882270039 0x2cf25d7c5a109ca 0x14541834bb189ca 0x153429545158a82))) (q (q (w 0x12408d4bb3967e 0x12fc1df8392976b 0xe3c2eb8390976f 0xe462a98578871f) (w 0x9725dcc27904b9 0x157c48c4bbb847a 0x1c041d68344977b 0xb5c3bb81f30416)) (q (w 0x2ebc3bc434591fe 0x16ec20888b891ff 0x50c28748b98a96 0x2efe2af85d88a1f) (w 0x188c17d80010329 0x68c28886b30d6a 0x59c3b8400189d6 0x1ee20b3c89f0e02))))))) (q (q (q (q (q (q (w 0x22a2359c7c5073e 0x1664125489f8932 0xa2c2e2809d0432 0x181446386f10246) (w 0x2bcc382409d854a 0x2f0e1cf84d29783 0x22f614f815f1179 0x114a5e2c43b0925)) (q (w 0x139a5e3c301060a 0xbb44b944e785de 0x2f262128a5c92e7 0x23ea549c54f1525) (w 0x154451c48fb8ab6 0x25e626289789473 0x2ac20b3c1671691 0x15845db4ab185d6))) (q (q (w 0x27ce26189f29693 0x217a595c55d1655 0x23844e0485f8286 0x1a1617286849383) (w 0xc2a36dc4ef0db5 0x1314565430b8a9e 0x2b2e0c38b5c8a9f 0x27424fac15f13e9)) (q (w 0x130c1974b5d8abe 0x264e2a88992865f 0x153a11ac2351615 0x155c4fd454f8aba) (w 0x21240a4875a93f7 0xa9c13685e29617 0x27c419042a78bb6 0x133a4f8c87909ca)))) (q (q (q (w 0xaf416b4bb7916e 0x1c6a5e6c2711797 0x1d2a5e7c8270742 0x7b25e8c6ff0742) (w 0x8e412f4bd3839a 0x1a7c378897097ab 0x2f66299851c97af 0x2f6e3b8817b0e01)) (q (w 0x71a5eec9a7111d 0x14ac2948bdf8096 0x240c5ef8a888a53 0x28605088828a57) (w 0x1642441ca9d0a21 0x91c2dd4a9d89fa 0x1c4c1d1881c97bf 0x2f8625685ce8747))) (q (q (w 0x2f8e2dd823d04bd 0x9725f2c22709cd 0x66412e4be7844e 0x142a5f5c22717d3) (w 0x14cc25c4335866a 0x2fbe1a1852097db 0x4525f8c4bb177d 0x12ec2384bf38122)) (q (w 0x2fde048829497eb 0xabc49687490529 0x326064825e8e93 0x2c5414b80490229) (w 0x2c562b08904925b 0x14c429988fb0f85 0xbac17f8a2a91f7 0xfa42c742ff85de))))) (q (q (q (q (w 0x2fe65eb8b909457 0x25da5fdc0b30bcd 0x2bda2eec9710bba 0x88c14c4af78aaa) (w 0xad4111829097fb 0x30062ab852c97ff 0x97a601c2310525 0x30161188ab7003e)) (q (w 0x19aa603c01f0145 0x5bc10a4c0994ca 0x23e419989809817 0x113c06849818866) (w 0x4245ff4c0d887a 0xa44048825e97ff 0x156c2974291845e 0x303e0ff87008a5f))) (q (q (w 0x1712608c0cb04bd 0x1bbc4ffc45b13fe 0x16b43b64c138d2e 0x28d62618a34982b) (w 0x1de460bcbaf0ee9 0x24162ae89049833 0xa5260dc27f0b75 0x12f41904c1d856e)) (q (w 0x26fc2c94c1f920a 0x1304262881a9843 0x3096112825c9847 0x1d3a055c0e70155) (w 0x144c2dd40e781e2 0x30a62898022984f 0x2af2615c5a9184d 0x16742dd4abd8a1a)))) (q (q (q (w 0x20741a18836985b 0x39e08080e6985f 0x26e2618c27f1855 0x15440114c338686) (w 0x6bc0f54c358a26 0x6261bc19103d7 0x2d43964c398aaa 0x18fc1474c3b8186)) (q (w 0x1ec40da87c28c7f 0x2f4e0028bd2987b 0x30fe07b81010e75 0x1f4a620c0f30e85) (w 0x310e3928763016e 0x30ec39180b70f75 0x52c0a787129877 0x1c1c02e8762988b))) (q (q (w 0x31262d68818988f 0xf041c84c4b904a 0x13041f483168723 0x34007811a862f) (w 0x313e078850e989b 0x2072628c22b1201 0x2d1c40e4c5380de 0x315e0fe82ce98ab)) (q (w 0x3166135814d0599 0x42603cc0704c5 0x7c12386d317ee 0x8f4121825d04be) (w 0x16b42d088468da7 0x131462a4c5b9056 0x314a3d2c7a518b6 0xed41c74c5b898a)))))) (q (q (q (q (q (w 0x1d3425185ce98bb 0x20ca62fc8351052 0x1fca630c5af0b62 0x2ea2430c96f10c2) (w 0x1ffc1ed496f8a66 0x12ae21f874d0956 0x277a631c2130101 0x164a632c2ef05da)) (q (w 0x1cfc22e4c678462 0x28d62ac8a348e7f 0xa7c41a8be10e99 0x1743b64be18542) (w 0x197c53d4c698e1e 0x14e61d2853898d7 0xa220dec03b0379 0x6f40f34a6194c2))) (q (q (w 0x122c24386da837b 0x31b629989710b86 0x31be24584870cd5 0x98a323c64703cd) (w 0x66c5104c71818e 0x79c00b81949443 0x8a61148294832b 0x121c2be83a90cc5)) (q (w 0x25c42e189770916 0x195c32d86f11266 0xea42694663859e 0x198e299866298e7) (w 0x206463ac06f0ed9 0x121c1cf867498ef 0x25dc639847d0916 0x1bc449988b712e2)))) (q (q (q (w 0xb3c32b865b0cba 0x31e608288b28ceb 0x188e2f186230329 0x206263dc0ad027d) (w 0x31f61cc839f146a 0x256263fc4e518c1 0xdb429e4c8187de 0x171c2b284d086db)) (q (w 0x195c32e86f1116e 0x11f4268453d859a 0x320e247874c8acb 0x321641481010ed9) (w 0x1482643c19b1605 0x191437d828d09ba 0x1eec63f859089bb 0x3f42ed4c89905e))) (q (q (w 0x31842d08c889917 0x17c40c4c898f76 0x323e078874c991b 0x324641889110a95) (w 0x1ae4203828108a5 0x31b235cc831184e 0x1bec45b86ef18e6 0x31b6299851d0d82)) (q (w 0x1ff426481550d72 0x1ae628c81af0b7a 0x142848c1f0bb1 0x324417e81cd03d2) (w 0x22a260fc8311222 0x11dc414874d02da 0x1cb4075810101e2 0x1bbc62c828d12e2))))) (q (q (q (q (w 0x1b0c37d865f0bde 0x20ac60f85330a3a 0x164c2af84e10d72 0x16f43dd87ff0b22) (w 0x6bc3b687e90542 0x15ec3e98c890a32 0x1ae63dd8c610b42 0xd64414810113ad)) (q (w 0xd442964c1f867e 0x168400e45418a82 0x322641787bb18fe 0x3224648cc610f75) (w 0x324e53483da9913 0xe4c51c837714a5 0x20a426185130b7a 0xe6443e4a5388fa))) (q (q (w 0x5544c98a53192b 0x121c23e803e94a7 0x271c6368c730916 0xe14529883112e2) (w 0x15ec28c882d0ffa 0xe8443e403f82aa 0x157c2bc820f0e1e 0x21f2636cc950a26)) (q (w 0x31b66368831073e 0x138429989490b21 0x2064529803f1062 0x1bec37888b718da) (w 0xb3432a86570cba 0x157c28c882b02aa 0x1bec4ec89c6807f 0x27663ff81190caa)))) (q (q (q (w 0x3164529c44f0e59 0x13841f289d9192f 0x2b1a4ecc5910b26 0xbf42898445077a) (w 0x21c21dec4bf0abe 0x116c12b84771402 0x21a432288c10516 0x5043744a018202)) (q (w 0x195437782cd12e2 0x299a374c2a11402 0xe641df870f02a2 0xf4437488289403) (w 0x12fc150859313b2 0x197c64b49d99402 0x27642cc85c30df2 0x1ffc1de88310a66))) (q (q (w 0x146415085bd0f76 0x17c38743bd8abe 0x11145b7820f13b3 0x28062af87ff0a26) (w 0x3ac2278c3b027d 0x25c419f847717ea 0x21a437d86f1138e 0x2b1e16686550cae)) (q (w 0x51c26f84ab0e59 0x20a45638141029a 0x12ae15087bb0dd2 0x299c38784451711) (w 0x1d32374c3990ffe 0x1cb4563c70f1926 0x1ba40a68151028e 0x146a255c7ff0956)))))))) (q (q (q (q (q (q (q (w 0x20a408083430d7e 0x13841e884ab0976 0x168429985910b26 0xef440c8a011062) (w 0xfe3b682a1007e 0x309a1dec6dd0b35 0x13d40f844ab8b42 0x1afe2af85910b76)) (q (w 0x14e40c5834b138d 0x220c358867b13ce 0x31cc1018a650072 0x22dc1678871027e) (w 0x197c30a86fb1266 0x1be437786f50dee 0x14cc35f85990b86 0x55412984ab1062))) (q (q (w 0xa843c4882d1056 0x113c13482670af6 0x1eec01f826b0e5a 0x3184644876d0fd2) (w 0xfe3e987bb0d72 0x5440a38ac71055 0x53439687ff02aa 0x19ee1048b448a73)) (q (w 0x1ae62cb840b07e1 0x30ea35fc1af1355 0x11f44d646dd95ba 0x192c3228c128dd3) (w 0x1ba443882570516 0x265a4d5c10108fa 0x1c3c5a285a104fe 0x7cc106820b1062)))) (q (q (q (w 0x1bc448589fe9403 0x2b1e0b9898c93ff 0x28044ff84850e9a 0x206430686111266) (w 0x82c4c64bf5962a 0x30ec38781791827 0x2fd2644c87100be 0x2c5440c8c890202)) (q (w 0x26ae3dd89ab1056 0xa3a36ec6dd10e1 0x11f4267421b8436 0x206450082da97eb) (w 0x2fd44158b1502e6 0x21a434e86111266 0xa6c152874d0dba 0x1b763b688291356))) (q (q (w 0x1d3424c81731151 0x22a63ff80eb01e2 0x26324d5c20b13b1 0x17c38789d982de) (w 0x3c43a68a019356 0x2b82644c03f0fa6 0x30ec3878c9982ea 0x298a64dc13f00be)) (q (w 0x26ac64d860d118e 0x175c26188191912 0xfc36e876d177e 0x280440c49ab8fa6) (w 0x1d3401f8bbf0986 0x1b744d587d3054a 0x1b763b6803f0fa6 0x31824d5c3ad0bb9))))) (q (q (q (q (w 0x1cb236ec7bb0dba 0x53c500c74d15ba 0x5145004a638292 0x2806105870f0296) (w 0xfc50081411319 0x20a201fc76d0dba 0x159236ec1011152 0x130c6464565875a)) (q (w 0x9a410089449153 0x4fc16682cf017a 0x16c02c85ed0caa 0xa84145864b0c8a) (w 0x16e63f8bb280b3 0x157c63681c51031 0xb3c32e88b71056 0x85a644c14103e6))) (q (q (w 0x5c411b823d184e 0x3c4414874d1912 0x1954322828b0202 0xfc10c81f3059e) (w 0x1f4c3b687e90542 0x22a42ec4c898282 0x1c3c02c81011052 0x20b43c487bb0432)) (q (w 0x299c4174c8d8ffa 0x15842ad883116d6 0x8f46134c9b8aaa 0x326c6464c9d846e) (w 0x5b40b4882b0e1e 0x5b60a087d3007e 0x157c12c8c370511 0x316432a863d0c8a)))) (q (q (q (w 0x1eec3968c3b04d6 0x164387463d8542 0x22dc5aa882b02ee 0x1d34078828b0c96) (w 0x504644863d02da 0x1eec3c4882d0ffa 0x1fa4150803f0432 0x271a02cc7d30eda)) (q (w 0xcfc1ac882f0cc6 0x157c64e8831065e 0x20b43fe8c6d1032 0x197445b86fb0ffe) (w 0xa2c080882901d6 0x7cc16786550c8a 0x1f4c01f82190542 0x5b444f882a82db))) (q (q (w 0x40407888290e9a 0x1954322828b01d6 0x8643ff81f3059e 0x5b63e982a1007e) (w 0x6bc129853d1571 0x264c0f688711062 0x20a4080847d0dd2 0x2b5a29ec76d0542)) (q (w 0x31b244fc9cb078e 0xa84167865d116e 0x19543228a60986f 0x1a746364a618542) (w 0x1ac2ed4c6d90d2 0x31b409f80f901fa 0x298416682530bc6 0x20c461b8203040e)))))) (q (q (q (q (q (w 0x14f42618819113e 0x20b43fe8c8d0bb2 0x8643dd87ff0f12 0xfc2af876d0542) (w 0x1db43e9805902da 0x113c415453d8fd2 0x298229ec53d14c3 0x1db43f4853d02aa)) (q (w 0x5340b6863c8a7b 0x1f4c02c853d0e5a 0x1db43f4803f0432 0xa2c5db864a80b3) (w 0xa94078848f02db 0x18f61058a8c8a7b 0x2762454c8a91051 0x8344e549d98416))) (q (q (w 0x29861cc83ad1062 0x2a36080847d1169 0x1c3c5df8a611152 0x1d3456e8c3b13b2) (w 0xfc10c8a630a7a 0x22a63b680590fa6 0x1b7636e86e3027d 0x1b724ecc23705b1)) (q (w 0x5cc61d89d90536 0xfc10c87d315ba 0x22a4415876d00b2 0x30ec0bc898e93b3) (w 0x22a441580590dba 0x27643a682a50eda 0xfe01f82190fa6 0x1d340a18ae10e59)))) (q (q (q (w 0xfc0a08a01158e 0x1643b688a91056 0x1661608834807f 0x169405382810495) (w 0x1b761be8ad682f3 0xfc41a805902f1 0x16601f805882f3 0x22a601f88931069)) (q (w 0x30224ecca7f0b25 0x242c4ec4a01874a 0x172c2b88c2c93b3 0x135c2ec45718b4a) (w 0x60610781810ae2 0x179c41781b70519 0x20a41d4866b18fa 0x2b6443e848d0912))) (q (q (w 0x274c05e80c11556 0x21a432288b7036f 0xb3c41586550cba 0x604418821702ee) (w 0x20b43fe823f0abe 0x3c43f4829f0f12 0x7cc3e9876d0e9a 0xa7c46e882a8303)) (q (w 0x2241ff868489af 0x20a4026895310e2 0x236424b870f0646 0x49409184d702ee) (w 0x2304302889308ee 0xb3c32a865710d2 0x1eec3ff882d0302 0xa7c01f88350af6))))) (q (q (q (q (w 0x5e43a680f10fd2 0x1360f987d30eda 0x914074801b128d 0x1cc45e401b847e) (w 0xb3c32b8605024a 0x140e64073853e 0xcf401781f10606 0x1cc074801b08ee)) (q (w 0x195443489d3015a 0x3c414f882b059e 0x91411f81f30fa6 0x236200dc20f0e1e) (w 0x1ffc00d8571089a 0x20aa00dc23f0eda 0x1e2441687fd036e 0x1954322886901e2))) (q (q (w 0xa7c167865d116e 0x157c00d8831089e 0x5e43a6804d03e6 0xfc41a87e90eda) (w 0xd0200dc7d30f76 0x28c405e80c107fe 0xc8c41489d312a6 0x236424b81231032)) (q (w 0x21a4460860511ae 0x11dc32a865709ae 0x13400d8893059e 0x1ffc3c4882d03e6) (w 0xa7c01f88350f76 0x5e43a680f10fd2 0x30b200dc7d30eda 0x157c480828115ea)))) (q (q (q (w 0x30b2017c03f106a 0x6c017404d8a26 0x21c44ec860c8037 0x11dc25188290202) (w 0x1f4c02c859d0b9e 0x1db461d803f106a 0x195462c402f8036 0xa7c078850f10d2)) (q (w 0x6c396802f0e9a 0x1db43f487bb0fa6 0xbe16088928037 0x324202cc47f12a5) (w 0x3c414540738036 0x32442ce8afe82f3 0x1ce01f8073106a 0x86410e801b1065))) (q (q (w 0x5b200dc7bb0fa6 0x12b4414882b0202 0x5b623b876d0946 0x176a0c0c0f1127d) (w 0x274c05e80c1006a 0x17b409281d70bc6 0x9a4145864b0c0e 0x20b43fe82cf059a)) (q (w 0x11dc3f487bb0f12 0x5b43a6818101e2 0x114453940358eda 0xd414f874d017b) (w 0x21c201ac7e90ffe 0x20a441580c1935a 0x5b623b84a3095a 0xa7c07886e3189d))))))) (q (q (q (q (q (q (w 0x1cb461d816d0e9a 0x1f4c00d8073006a 0x1fa401f88350f76 0xb04454401b8eda) (w 0x20d40a3874d095a 0x6c0aa882b007e 0x1eec630876d0fd2 0x137c2238b888037)) (q (w 0xb34127828a806b 0x5b64498c6080e7 0x1cb461d8a3f1051 0x20d20c0cadd0946) (w 0x6de00d803f057a 0xfc41a87bb02da 0x5fc36e85cc82db 0xb6435486150302))) (q (q (w 0xaf42d4827f09a2 0x1ffc105870f075a 0x298c618883108ee 0xb5a0c0c76d1056) (w 0x6040db81d784fe 0x20d40b6801b0fa6 0x1ffc3d5401b807e 0x5b401f88350036)) (q (w 0xa84331896e8037 0xcb4637403f83fa 0x1a443e80dd1536 0x1cb461d8993027e) (w 0x20b43fe82810426 0x17ec32a88690f12 0x2b9c32e88b70cb2 0xa84133815503e6)))) (q (q (q (w 0x5b63b687a10fd2 0x21f429883991471 0x20c461385990b86 0x79c12a82888303) (w 0x31fc5d981af036f 0x158c01f882f0aae 0x1bc445b816d0302 0x197443d86450df6)) (q (w 0x7cc57386550cae 0x1e843dd882d0ffa 0x1db40aa88350542 0x32542bc416d8fd2) (w 0x7c641889110aa2 0x31fc00e85b70045 0x7c401f882f0aae 0x195432e86fb116e))) (q (q (w 0x1ff413382cd1922 0xa843d087bb105a 0x7c63f4876d02aa 0x244437985511171) (w 0x206210ec7ff1062 0x20a44f9824580de 0x742cc85c508fa 0x1bc401f882f18fe)) (q (w 0x195432b8c610df6 0x7c410e81fd15ce 0x1ff4415815502da 0xa843d087bb105a) (w 0xfe3b688350fd2 0x5b629c84bf0489 0x30a441784e11751 0xf2451c85310616))))) (q (q (q (q (w 0x20c44888551088a 0x16a0f8c7a10ffe 0x6bc0da882f0aae 0x1bec0f88563036e) (w 0x2b9c32a887b0c8a 0x20d415087a10f76 0x1db43f4816d03e6 0x6c3e9803f0f42)) (q (w 0x11142a88b6e80b7 0x7c63ff88311222 0x240c00e85311291 0x6bc0da882f18fe) (w 0x21ec32286f1036e 0x7f457386550cae 0xa843dd8c6103e2 0x1db43f4805b02da))) (q (q (w 0x1f4c01f87a1106a 0x19140db403f8036 0x944323405b90f6 0x16c32a88a3049e) (w 0x174387416d8542 0xc2e3a6816f03e3 0xfc420689a7026d 0x11c02189df065e)) (q (w 0x139450b8a190016 0xcf62ac801b0ffe 0x20642ac8c1f065d 0x20a407587ff00de) (w 0xfc44ef43418202 0xd4451a8a190016 0x1c3c0d98307076a 0x167c037805d1032)))) (q (q (q (w 0x1ffc63f8557003a 0xffe3dd801b0f42 0x10365d48aa70b85 0x111e41889110721) (w 0x135e35786730695 0x25c40c5836908fa 0x256c377896f0a3e 0x264414486490c8a)) (q (w 0x111c29981f703f2 0x1e2441687fd03e6 0x135c0c541f79032 0x2ea428f836f08fa) (w 0x1bbc29b81df0b8e 0x15a41d4888283bf 0x844418853312ee 0x15a21b4c789105a))) (q (q (w 0x111c299896f16fe 0x19244ad81df06d2 0x79c0db81910326 0x1b3440c855d0af6) (w 0x2ccc19741b780b6 0x2a6c41486b10316 0x1af414680eb0202 0x7dc0db8633118e)) (q (w 0x17440c870f0aba 0x20bc031806900de 0x1ffc3c487fd07fe 0x1f4c41a801b0f42) (w 0x6de3dd857b007e 0x206419e81b3145d 0x31fc00e859f00de 0x1eec00d87a10ffe)))))) (q (q (q (q (w 0x7de07c8c8a83bf 0x26440fb863f04b1 0xa0c0fc8c3b0bc6 0x7cc16a844704ce) (w 0x1e2441687fd03ce 0x25bc22342d58f76 0x1924499895b06d2 0x19840fb818b051e)) (q (w 0x9540c981e50bc6 0x1a43c4882d0ffa 0x174387806f1032 0x20c410884468327) (w 0x179454d821a867b 0x25bc0c586af0d62 0x18cc46386bd067a 0x1c3c0b7819305aa))) (q (q (w 0x1a4037805d1032 0x1d340ef882f00c6 0x6dc14d82a50546 0x1e843dd87890ffa) (w 0xfc3e988350036 0x145c01141938af6 0x155c2cf8b3f060e 0x6d44178c7f003a)) (q (w 0x1f4c3ff8193035e 0x20ac00d87a10f76 0x64e0fb85e28047 0x1db43dd802318c1) (w 0x5ec1df89128047 0x206438784bf0aba 0x1db43ff806f00ba 0x6c01f80230f42)))) (q (q (q (w 0xfe13f82d88047 0x20c20dbc47d0b89 0x14c40f981fd0de6 0x20bc0da851d03ce) (w 0xb2a0efc4e109ca 0xc1a02dc05b0caa 0x1bcc49884070a8a 0x7cc0fe88310aa2)) (q (w 0x31fc41781b500b6 0x86412789010b26 0x2cf210dc59d0ffe 0x2b52127c7bb18fe) (w 0x24443878551088e 0x7cc0fe81fb1062 0x18d44ad81e703be 0x20bc0da82890c92))) (q (q (w 0x1eec3ff821b049e 0x1bcc50d872c83bf 0x7f432a883114f6 0xa2402d864503e6) (w 0x93c128882f036a 0x1f4c3ff81df0436 0x8c00d87a10f76 0x1fa43dd8c611056)) (w 0xb7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,14794586003383372562438),(12,1425454),(13,963872587053916246),(14,1099011915513610422),(17,1135024766325276758),(18,932336392398241927),(19,936828446482432033),(23,139104530170013),(26,68010268698590199506215057),(31,12953551008),(38,139104530342072),(39,1541626551262151097847801211600902),(44,12765583798204147130397),(45,67707741969676176722673724),(57,792376528217830102324822147098),(71,819738705199775883),(78,8458230325792717672424338740191258),(79,1099003115997683890),(80,16616891588724640494861850376637980693),(81,102816686727318),(85,954851642158784658),(94,1139532214780010649),(96,29319845736424323875594262),(100,968375087236792473),(108,9335110970918752026818),(115,981870484633411611),(139,119859250954395),(140,1013426478418354370),(148,999917328870326407),(154,1053945679448522926),(157,7711175889568714145814),(174,702614870398582801),(179,123158188392481),(182,37781330205429361757511722),(188,11584825526706189361181),(190,309519165923766794971811274812),(192,517287688092532255661716031998934536126495),(197,23757471843),(199,1819509227992186914),(201,2028404386283632045547957453545478),(202,91284746309640615218200616),(207,8781668101465398689926),(212,73449401725068866288173190),(217,15168299209),(219,14020088509750865256508),(220,10994520702001000833034),(221,10994736874783114616842),(222,747805852612901954708832616486),(226,15973703887),(229,202866405539872),(235,12953551024),(239,42041764522124997948563888390833299494),(245,1071953480082833451),(248,963849490866233375),(251,117570471193471488694116358),(270,9298122884636753133654),(271,282270278225568409042769109002),(272,1378164162030886930),(276,103366643630227),(282,1099011912359174291),(290,963883575726694431),(295,9335147005213463199830),(328,6936818046012461760659),(339,136123914217848281091900132054675910377478),(355,128108339847318),(381,14499591248083033849922),(382,1135039612953829577),(383,1135039063466533059),(385,139104396075228),(389,64684652517721934894719004),(390,37782510941170765541015584),(391,16617114724944771795730637837180223498),(392,1468216364308684806),(393,4169450606599229530144),(395,1094495120403939478),(397,968389382498336903),(400,963883583378350214),(404,29319845736435871566487583),(407,8781636581217151762586),(408,309519165923789313519569469472),(410,8781668110263102259334),(412,1067469673946742978),(416,57493877713830588970700690086066118683),(418,3914970574576588225931615683215390),(419,9335147005763554705602),(421,12175256455500821782538),(422,262466865186225991416331452422),(432,71032730812578761746538634),(433,1053955576194228362),(434,1053962173263995018),(438,2515288693821595332952751874785324),(451,1094478076094898330),(455,114363102478534),(456,1085495067438088337),(465,8265069165717538734161),(471,101167351095319),(472,123709085573314),(473,1085484072456282306),(476,106115489857689),(477,954878033860771985),(478,224308224737364),(481,13577366650333239771216),(484,1085491219483205826),(486,8892285521561663324305),(487,1080987070167130256),(489,2028466291749516060052333485178886),(493,123708749922457),(494,1094498968963268755),(495,12470512451469814947858),(496,1589832797848731696),(499,1071980970021150855),(504,981902380739747986),(505,4908892835657731691631724427624587),(506,1089990970819895442),(507,1089990970954113170),(508,1071984268556034183),(512,1288114707726852118),(517,133605831123122),(518,63145672633752686771464434882573721647),(524,122059751022727),(538,123709488201922),(555,1794255),(565,76473413581743948660539586),(570,70730351788228314701971594),(585,1013431426891710658),(586,8929282601297611768013),(589,1139532216458084546),(590,995415927595483293),(594,76473561182725834091962572),(595,1013431425616593053),(597,16309428408),(603,1135030266232520860),(604,4169450602747650113553),(622,8377184878184582828580199610146858),(625,8191286726563405881489),(627,16242262243),(628,124804368777350),(647,10551785325185745502233),(648,197919140020264),(650,8892398125847945052354),(660,8781713157805590397102),(661,1094504467595215022),(663,1058470170803429546),(668,8191318186330660544543),(669,16309379273),(670,37782510797047329315872797),(672,8892402629445827535018),(676,131957302051037),(677,9298244511517399384240),(679,14430101654),(690,106390084321065885076029457),(707,1139544311086112962),(709,111225787599529900205940815),(717,204517015437396),(729,213862662717494),(746,133055538421906),(749,14351864145614343323654),(750,37783101309053563100954672),(751,14499438098204019736582),(752,14647012050793696149510),(753,1747451633954258978),(754,14942159955973048975366),(755,15089733908562725388294),(756,1842027226129039394),(757,3023169),(758,3514655),(759,3547451),(760,16309174459),(761,72846451619420630209118346),(762,8966171565502290649262),(763,2974049),(765,3449113),(766,3514649),(767,3547417),(770,3416349),(772,3547421),(773,3121439),(777,30225248662408704074989592),(778,3547423),(779,1769969632091111458),(780,1787984030600593442),(781,1805998429110075426),(782,215511930159158),(783,222108999925814),(784,103366643826827),(785,6125535304632931208008994249834530),(786,10883876259756947619846),(787,3186987),(788,1067475172176052429),(790,3350827),(791,224308023181366),(792,1445681871819456550),(794,3481903),(795,3547439),(796,34458075451054093767082002),(797,11326598117525976858630),(798,869298093920854161),(800,3547447),(802,3383611),(806,309519165923766777377276010522),(809,80273610948675),(815,3547457),(818,3219811),(819,12802603372845937917984),(820,14942313105852063088706),(821,15052993570294320398402),(823,3318087),(826,1393950400318465135298120220238428231199621130),(828,34155991687204313848217632),(829,13577312602188029632529),(830,3383631),(833,129204361674891),(836,3383639),(837,3449175),(840,176478126473248),(841,2842911),(843,3514715),(845,80273610948638),(848,596759034633943281110413172768),(850,3023201),(851,1089951383434608754),(853,1080944184179867760),(854,702641815480746012),(857,8855364996965891448886),(860,8966135553199758000274),(861,34156139382775536758947882),(862,3416427),(863,1071962825931497515),(869,1053922586415644778),(871,8781650092566124880007),(872,132506990543049),(873,134703195054263),(877,4317051569790144544834),(879,26296350451642499535708185),(880,12765709898993713274909),(882,111526764432600378628030481),(883,1418702609883955260),(884,1292601819042373664),(885,11806208973589243494429),(886,133605831098485),(888,3416445),(889,16175169712),(893,3383659),(897,101167351931015),(912,1071980420332642505),(927,27808651491857247890653210),(932,8633945524040772239534),(943,14430109903),(958,129207046365323),(971,118211392790675),(974,4169432588349140631569),(975,1072111691360620170398830813226),(978,1103505068974784608),(979,129207314800838),(980,16980345020),(983,9335065933272942395552),(1025,981864992377716826),(1070,13429788191944845393964),(1071,10551947485558790660121),(1072,8855301942176215605295),(1073,12322934001327489499206),(1074,14832771266),(1075,1071978770998051017),(1076,3383583),(1077,2629919),(1078,1445673074652561430),(1079,4612122903329129103389),(1080,10551947470165694996502),(1081,869298644213702831),(1082,1292568830941724704),(1083,8264979067335235330075),(1084,133606435258566),(1085,3383599),(1086,1585320400517603359),(1087,2892063),(1088,1080943081916342302),(1089,3874266655027114606626),(1090,71939757259224254481219755),(1091,100615380738099),(1092,139104597278907),(1093,8781650094765148520642),(1094,8781650092016235274438),(1095,9003105606939157643476),(1096,129205167055014),(1097,139104530170044),(1098,11806425149669892284448),(1099,8855419025868775497821),(1100,8855139778499468304443),(1101,828762948696744083),(1102,101167352135703),(1103,8892335052909347807377),(1104,8965991420966902775942),(1106,2629947),(1107,1139543212648366288),(1109,1071984269831102639),(1110,139104530088114),(1111,851266649557827642),(1112,37782916796570231252451357),(1113,963850593868234838),(1114,29319845686869884500394006),(1115,3514721),(1116,623994626362181099710737481904),(1117,1445708812874547232),(1119,3121473),(1120,3383643),(1121,2892123),(1122,596759038582105025218346549442),(1123,3416379),(1124,2580767),(1125,3121499),(1126,1134987379708313724),(1127,864771402066083904),(1128,1008886590141939808),(1129,837749804301860922),(1130,118211460325578),(1132,1139534415615557826),(1133,1139531116141191322),(1134,3579082717203525926944),(1135,107214867234971),(1136,122060556427459),(1137,2629943),(1138,1414228693312036890),(1139,105565330792512),(1140,117660630564928),(1141,16980516894),(1142,14362787870),(1143,819735405792378934),(1144,138550679928919),(1145,1008885487811026975),(1146,2892119),(1147,14315123807345938333762),(1148,122060220686486),(1149,500184299868763656465291255862),(1150,133055269830720),(1151,15771516958),(1152,139104530219186),(1153,133606502391978),(1154,1843407),(1155,130854166069423),(1156,3579028681705518579744),(1157,3416411),(1158,138554102481008),(1159,1071978771534971087),(1160,128107466850390),(1162,103916198355119),(1163,127556637876399),(1164,130854166061226),(1165,1134992872366907451),(1166,8929061886975671803965),(1167,16309354680),(1168,15973507238),(1169,783706608773414958),(1170,927821796849270862),(1171,66196252509633430609363084),(1172,8265123215508995563547),(1173,1071959527463968907),(1174,8043694750228364476572),(1175,842274297670213779),(1176,132507124703408),(1177,3481969),(1178,1135030266030686301),(1179,76472749431397802879500442),(1180,130853629116465),(1181,14056981996249688064074),(1182,12550873242),(1184,19647258443769736931311642),(1185,2028448957264014187361744988487686),(1186,247607956756593337525648572422),(1189,19647258443765338347929626),(1190,6863008486290155315225),(1191,9335137999663878766797),(1192,4612208489314503598097),(1194,130853629116459),(1195,123154966773807),(1196,8191345281055680061587),(1197,3481963),(1198,2974011),(1199,16980476124),(1200,13355929156954310008879),(1201,139102985756733),(1202,914332989407846546),(1203,122060489121946),(1204,1139544860908855483),(1205,139102986608828),(1206,1080959577744744497),(1207,109412398870107956040917039),(1208,14020088508102268911676),(1209,116009685147786),(1210,1094495120404332698),(1211,13577366650333239574576),(1212,14430101706),(1213,8781650092566124912779),(1214,7084252354570109820987),(1215,999917328870465671),(1216,8191349782456284315798),(1217,1071953480082743435),(1218,113811198918822),(1219,15101165762),(1220,7084387452663326171179),(1221,8633918497494601515146),(1222,12953452704),(1223,12953477280),(1225,72842392754699580916334624),(1226,1094477526070509718),(1227,16376070249),(1228,1094477526070542490),(1229,131406001684566),(1230,8855306451275415290000),(1231,8043744272225300602907),(1232,117661570228358),(1233,1099011914909311159),(1234,1094477526070411414),(1235,133605831188693),(1236,819750799357165599),(1237,309519165923789313518227292177),(1238,157786428899360),(1239,3579082699059637731350),(1240,4503237213223936543161776636944406),(1241,999919527894032538),(1242,10551929440923711389721),(1243,1094498968359362743),(1244,27808651491856696322809878),(1245,8302034753246612430993),(1246,130855911104678),(1247,1053958323832209555),(1248,70730351792736862400528588),(1249,11806479192865420607517),(1250,1135039612953796816),(1251,13356005721448725102666),(1252,132507124760752),(1253,132506118127792),(1254,869298094524833945),(1255,104576031414278396255133725),(1256,130853696299143),(1257,10551803340134145040406),(1258,118211594543254),(1259,12765709902292852490266),(1261,190771777732640),(1262,3579082731498653351962),(1263,16309305554),(1264,16309305527),(1265,106115489857585),(1266,3579028655864109285398),(1267,13577312604388730871887),(1268,127558517186767),(1269,228704928890912),(1270,57128644878783260614418486),(1271,1139516820946133145),(1272,73451025250241278253842632),(1274,563003284097728541),(1275,309517654397557380915957006361),(1276,1589788262728417302),(1277,73450951463258936370118850),(1278,4169450606599229636688),(1279,1032515441575152628765896966170),(1280,18777373921608059924081185397051629602),(1281,29319808793396580555415574),(1282,109413756493959),(1283,13577312604388260962352),(1284,309514329630138468605683433504),(1285,35365286531782854316458018),(1286,1562802403186180128),(1287,119861130215514),(1288,10551929453568162258970),(1289,950360688727310483),(1290,1925342),(1291,1094505567106973866),(1293,1139543212782272665),(1294,71939646574251814482936002),(1295,1071978770997059659),(1296,1071980970021085319),(1297,139104530301148),(1298,1855536378965262368),(1299,1071986469457453099),(1300,11584965138294637936671),(1301,1099011914909573335),(1302,16309174455),(1304,12765561280205473407007),(1305,8191340772507713495179),(1306,129207314809039),(1307,9335151509363584729282),(1308,16175169744),(1309,96718234826095207838384153),(1310,101167352135815),(1312,109411771653769707727052827),(1313,34156139261156903793066016),(1314,101167351906343),(1315,4827792908710909829262290019557514),(1316,67103463572353292891824282),(1317,1818831),(1318,139103993299149),(1319,1974494),(1320,14020088505352482938909),(1321,123709420126232),(1322,4612172457219889520669),(1323,309519165813032273038830600224),(1324,104576695564619044209549341),(1325,3579082717203525926941),(1326,119861130453143),(1327,1085496717980852429),(1330,15089945614032249954338),(1331,309519165923712737481087778833),(1332,1013431975707648145),(1333,134156726722611),(1334,106115221422237),(1335,1441249191900184608),(1336,235851754471504),(1337,1139532215182966941),(1338,927841582420713503),(1339,8966117539350199099539),(1340,134156727763133),(1341,11806353092076122865689),(1342,14020088509751939129436),(1344,111230178284951948858630252),(1345,100617260572822),(1346,8892402627796627103889),(1347,138552827887740),(1348,133606502392010),(1349,1139544311555875029),(1350,309514329630138465305336471574),(1351,139101174431904),(1352,869298094524833937),(1353,1085496717980950733),(1354,15973703895),(1355,16980345019),(1356,1085473625417711761),(1358,1099011915781652647),(1359,209463475404832),(1360,4612208489316651335712),(1361,130855172120675),(1362,132505581248717),(1364,106115490046112),(1365,3579082717203458818077),(1366,12550750362),(1367,846779545692643467),(1368,14832722120),(1369,73148203431966121018425546),(1370,1135039612953690313),(1371,1094477526137757862),(1372,37781330205425513064038426),(1373,1441253589946695712),(1374,12348989545),(1375,262473513171289620815049670666),(1376,106115490046128),(1377,1139544862318362829),(1378,12282282134),(1380,102816619405466),(1381,163425616307353245215308726278),(1382,16376463417),(1383,8966167082795464835284),(1384,14430077122),(1385,122407096840658888262115334),(1386,8781695138458473447618),(1387,13691797657),(1388,3579078213603831447581),(1389,106115221397657),(1390,12953297049),(1391,819734302320672799),(1392,106114684551321),(1393,3579078222947868188698),(1394,11806479192865622130720),(1395,11806479192865622065184),(1396,16980443319),(1397,16980344989),(1398,16980041833),(1399,16309305557),(1400,1139513521471725722),(1401,927841582420582417),(1402,1071984819653968047),(1403,132502896590993),(1404,1058449279075868826),(1405,16309379285),(1406,119861130453138),(1407,139104597278899),(1408,15973671119),(1409,8781704123664878059658),(1410,1085498363825406097),(1411,589330189051624733917589323914),(1412,3579082731498653696032),(1413,9298167905236373741599),(1414,6715317473098133643318),(1415,123159665098848),(1416,8966176083396844421314),(1417,16309305531),(1418,15101190319),(1419,954876934147858626),(1420,911195808671186456657644617771),(1421,873796744135131270),(1422,1094498968963571890),(1423,133605831172311),(1424,101167352111254),(1425,65894168840314705865482287),(1426,11806208973588706598929),(1427,968391031765778567),(1428,67707557569739948162424879),(1429,124259244040358),(1430,8744765618765524795548),(1431,76473561110659443088392348),(1432,9003020029747459407968),(1434,1071984269093101734),(1435,1008885487811289135),(1436,132507124908198),(1437,1139544311555645623),(1440,13825605679),(1441,113259361976367),(1442,13577312602188029493265),(1443,123151745409071),(1444,1013423729169260689),(1445,13825851536),(1446,7600923311624432263215),(1447,927843788289327131),(1448,1080966175620202523),(1449,123159664394295),(1450,1585335794820972573),(1451,554652147894093435380278149152),(1452,702614872546091038),(1453,113262583087151),(1454,11812593799),(1455,8929021365024385925136),(1456,1071957328373563527),(1457,824256600088977543),(1458,133605830893746),(1459,1094505567106941094),(1460,12550873258),(1461,1080977166776803345),(1462,1134992874514653275),(1464,8264979100320718872634),(1465,27381350499),(1466,12322906976431257542726),(1467,129208187142310),(1468,1135026963334570077),(1469,139104530301116),(1470,122059683872966),(1472,8781708649256550097071),(1473,1058448728514551943),(1474,1053911039865626654),(1475,1139544862251368636),(1476,1013426478418247825),(1477,1071953480082710663),(1478,626465367878716594196974157980),(1479,117660160565278),(1480,12987016787981905813536),(1481,16980476091),(1482,12214755358),(1483,16241836062),(1484,16980443356),(1485,12214525982),(1486,16241057822),(1487,981843547941068830),(1488,12765628834750780792858),(1489,8191345281055680061597),(1490,155186539079191546771280519075977541050402),(1491,15237492523033526919179),(1492,13355929156955920621615),(1493,981853444753825822),(1494,134156727967970),(1495,1990891),(1496,16980533483),(1497,9298240007917839073450),(1498,981896331680506002),(1499,235851754471456),(1500,106115154460838),(1501,134702523932838),(1502,12282355882),(1503,1818799),(1504,927841588460568607),(1505,1585329197751590944),(1506,1013431426891833538),(1507,123159665287320),(1508,14631461015),(1509,139101174431920),(1510,139101174423728),(1511,9298086833846011830353),(1512,7600761199081552486428),(1513,8781704123664945242247),(1514,103916198355094),(1515,13023964328121953124412),(1516,13356005721448725102634),(1517,869283245211238416),(1518,9003105606939359002838),(1519,15570804920),(1520,604182749144672084602846158907),(1521,127555698352278),(1522,128658095661235),(1523,133603012305062),(1524,101167352135855),(1525,133603012305071),(1526,37783101309056309732311057),(1527,13355924648408021327914),(1528,15101288623),(1529,981870491076845706),(1530,1585335794821455904),(1531,846779546229465235),(1532,309519165923789313519502458912),(1533,1012654900665982928595003260938),(1534,102816619511962),(1535,842273747042017419),(1536,129758144315562),(1537,1094478076094898346),(1538,1094477526137757831),(1539,842274297670189191),(1541,8855306447427124600989),(1542,123705192759430),(1543,648580472037040158),(1544,968375087236792467),(1545,106114617442449),(1546,14362239006),(1547,16308322334),(1548,7651278878),(1549,16376463553),(1550,139100771729562),(1552,73753441168057331587858579),(1553,122609975640142),(1554,101167352037523),(1555,16376537272),(1556,1085498367248089262),(1557,16980517048),(1558,139104530268344),(1559,8265123242997524987979),(1560,16980517057),(1561,264946977058585753522872246294),(1562,132506319241390),(1564,16175194158),(1565,963870386016215063),(1566,8633913996085943459883),(1567,85768014356507),(1568,6862891406993494630427),(1569,963872585039691799),(1570,1008885483583037465),(1571,102264245534767),(1572,117661569540174),(1573,133055269945422),(1574,119859855179931),(1576,139104530219195),(1577,1008919572671488031),(1578,123159127523375),(1579,11806425149670160719904),(1580,11806208974138932191257),(1581,8265145765942725566495),(1582,932357836365152401),(1583,73752371049700833052246044),(1584,16242098231),(1585,72543223887199210361200780),(1586,1990851),(1587,1099011913835569335),(1588,117657408553007),(1589,15975317252734481530905),(1591,123315045737123898500644930),(1592,828762947891437703),(1593,1585329197751541792),(1594,117653516181551),(1595,117661569302575),(1596,64684431138816591129526358),(1597,1288112508703596570),(1599,129207851728951),(1600,8966117539901095764115),(1601,7895909093815544946774),(1602,981902372282785819),(1603,8781704123664877830279),(1607,7895909072372517560347),(1608,133055269748822),(1609,8302034738949739716753),(1611,792349635115590507680313565215),(1612,106114684493969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea40b28bb70d81 0x139456b882f0e5a 0x12c4251888f09c2 0x224c2988477095e) (w 0x20ac3ff859d16f6 0xa7c3a6829b18c2 0x1eec3e987e900b6 0x16e011801b0f42)) (q (w 0xaf42e7854916f5 0x173a10dc59d1862 0x2ec410d42a38936 0x1eec630802300b6) (w 0x1a403185e480b7 0xd44279838e8437 0x2dec2a488928597 0x144219ecbb105ab))) (q (q (w 0x76c2b585690656 0x30ec3b6435183aa 0x1d341608c5e86d3 0x16742de80f10202) (w 0x224c256874c86df 0x77a1ffc29b053e 0x77e1ff87bb04aa 0xa2c3228655192d)) (q (w 0x1eec1b783ff03be 0x1f4c630876d0fd2 0x8c00d87a10f76 0xaf4449401b80b6) (w 0x1ffc4c384a903bf 0x6e00d805b0046 0x8e5bb84e70a0d 0x27fa00dc01b1921)))) (q (q (q (w 0x2ef212ac47d0202 0x239412a436f835e 0xd0c51842558202 0x111e55e85c287ff) (w 0x14cc5d386750a3d 0xb3c32a86fb036a 0x2c62254c2a103fa 0xd0451a8ab90732)) (q (w 0x196c49986551182 0x55415081fd059e 0xf321a0c3590ab2 0x6d414443cd878e) (w 0x1bc445b8180895f 0x1a0a26bc6570cba 0x9d400d44df8332 0x8641b782888a93))) (q (q (w 0x1954322819904ba 0x1f4c41a82a1059e 0x7cc48345598036 0x1e842a485590ae3) (w 0x15240c045598036 0x195c32e86f1116e 0xa8441581f3059e 0x1db43f487d3106a)) (q (w 0x6042a4821c8303 0x21c1d2834c8303 0x2e44145806900c6 0x4044388a091462) (w 0x2304322886908fa 0xb3c32e88b70caa 0x20a21a6c2a103fa 0x20d428c834d0682))))) (q (q (q (q (w 0x9143c487d31056 0x1db43f485590302 0x20ac26b82ce8303 0x7cc10e43418542) (w 0x1f4c41a85490682 0x1db40c0882f0952 0x20ac3e9882d0ffa 0x6063f48559106a)) (q (w 0x266a10ec5511061 0x157c3d0821d0952 0x1f4c41687fd0302 0x6063f488351056) (w 0x60410ec1550ed9 0xa320c0c82b0fd2 0xebc145434186de 0x21a43228871069b))) (q (q (w 0xdbe08082cf0caa 0x60400d891115d1 0x224c19d8a72875f 0x29cc5c644d7985a) (w 0x17342e78543081e 0x2ba42d482390a2e 0x6c3ff854917d2 0x16a411c8b868ab3)) (q (w 0x15642a4819904ba 0x6c3d083af0ac6 0x289c22e43af8302 0x195432288c1051a) (w 0x267c3a6829f059e 0x1ffc24d8a731052 0xe7c2b6455988ee 0x139c2bd862e8b6f)))) (q (q (q (w 0x5c04585050bce 0x79c14682890322 0x195443d8645174e 0x2ba2303c1b5059e) (w 0x191e00d863f8a26 0x16a428b85590b95 0x191c41881fd15d2 0x1f4c3f48181075e)) (q (w 0x265c2b445598036 0x9d42ac85310b92 0xb3c32d89330036 0x191c41881fd0536) (w 0x15663f483af0302 0x15a22e5c5a90b99 0x24cc2e5853115da 0x29cc4b546498cb6))) (q (q (w 0x150c5748517060e 0xb3c14f874d0b96 0x6c3e987ff0c92 0x191c41881fd0ab2) (w 0x15661d787e90302 0xe7c3a680f70695 0x15b416085210a6a 0x187c28685830ad2)) (q (w 0x17942f086770c0e 0xa3414480170116 0x1bec5d3893303ce 0x195432d887b0c8a) (w 0x1e243fe829b059e 0x6d40fe801b049a 0x2e1a1a5c7d3105e 0x20c41a585358b52)))))) (q (q (q (q (q (w 0xebc2ac882b0c8e 0x20ac10e81810fd2 0x157c3d0434b8fd2 0xebc2ae8c76875f) (w 0x9721a5c34b075f 0x2b9a2acc239047e 0x12ec64245cb8ae2 0x1f4c32283408c0f)) (q (w 0x19542e543418036 0x1f4c150801b0682 0x191e03787a08b97 0x181c3b688190b96) (w 0x20d41a585d9097e 0xb3a2e5c7e90fa6 0x8dc13245718ae2 0x2582324c1991642))) (q (q (w 0x19542b846618686 0x181c3f4801b0682 0xd063e9834b0bb2 0xd0414d85a917c1) (w 0xd2c2e587e90fa6 0x12fc3b688190c8e 0xd061d7834b0bb2 0xd21d7c3cb11b1)) (q (w 0x534529403582ee 0x1fa41a0834b0eda 0xd060a3876c82ef 0x13a1a5c8b90ae9) (w 0x2cc1b8803703ba 0x49414685c7015e 0x18242f786f113a6 0xa94354869f0c2a)))) (q (q (q (w 0x1524536403781e2 0x18ec110404f82ee 0x88602e877a8167 0x2aba1e5c05d0031) (w 0x18040814549837e 0x1bc41341038bc2 0x15d6037874a8ae3 0x20722e5c2b50529)) (q (w 0x180626185e180be 0x7bc00c4607906e 0x7960f9819103ca 0x2ce0c4808b0165) (w 0x1745a084c30e21 0x133c20d89f88313 0x191e23e863b93ba 0x105c075810d141e))) (q (q (w 0x172e11585ca8cc7 0x16c438284c315e5 0x1f1c33185ca8ce7 0x5042d885ad0ec2) (w 0x2c8400c466391e2 0x16b438186a68ceb 0x9ec49782310cef 0x13a44db86768d0b)) (q (w 0x97c12e80c712e6 0x9ec49781090d0a 0x1abe02181368d0b 0x198e33186851591) (w 0x1a162d885ad0f8d 0x1b7620b863b141d 0x62371c2ab0e95 0x1ac081478980de))))) (q (q (q (q (w 0x3cc36e410380ca 0x1b763a0848f0f7a 0xb3c0d282030c25 0x2e44354865f1386) (w 0x130c3dc89930f8a 0x123c3bf87c10dba 0x5042d887410556 0x2542309c66301aa)) (q (w 0x1cea36ec5bb0b32 0x144c3e247a1891e 0x23c43098b9a8f57 0x20b62d687588c27) (w 0x8c4451c0e304bd 0x9ec45148a984f6 0x22f6079863a9173 0x20b42d6883f0ef2))) (q (q (w 0x22a40a084c3126a 0x1e240df891891af 0x16b433b8779104a 0x22a446b827b125e) (w 0x62309c6630c26 0x184c473466396b6 0x22e411888fc9153 0x184e30988a9082e)) (q (w 0x184c454c5b10f7d 0x17862f0877091af 0x27fc37083d9108d 0x2112472c60d1216) (w 0x16b442348e7984e 0x314a485c23111e3 0x242c45c49138986 0x1c5a309c8d70c26)))) (q (q (q (w 0x16c44d448d780ba 0x24fe02e871a9233 0x141661385890a09 0x1d024a3c05d0dfd) (w 0x24d42d88a0f117a 0x19cc0a0816b082e 0x1c5a339cb9b02ea 0x25265b5870d073e)) (q (w 0x228a4a8c5ad0e31 0x19ce339822304ee 0x184a4a9c05f0e31 0x3cc4d746738ce6) (w 0x1416289850492c3 0x18824b5c6731151 0x97c06388d1055e 0x25ac1118277125e))) (q (q (w 0x2092309c6130ce6 0x1a4569467380be 0x26462d8870492d7 0x1f124cdc06f1049) (w 0x16c4391499f8b62 0x103c19d8452935f 0x1bc38f433b8b76 0x29d43b049d98e56)) (q (w 0x27e6037882293e7 0x1c7a4ffc5b113e5 0x2ee20b8c3b0176 0x1de250cc26d031d) (w 0x1bc3954a2780de 0x28fe037877a945f 0x1c22530c05d0e31 0x16744474a6380ba))))))) (q (q (q (q (q (q (w 0x224c5968b7a94eb 0x2a6e0b489a894ff 0x1d04553c47f1179 0x16c450787611536) (w 0x22a426184c50282 0x9ec45182231537 0x5a40f848a39536 0x4fc129886e83e3)) (q (w 0x3cc415847f135a 0x8ac6304a9b8e9a 0x15a2557c4c50f76 0x88c5574abd8bd6) (w 0x7c43b64aaf9146 0x1fa40a08a9b098a 0x13143b684c31052 0x7c445c87ba83e3))) (q (q (w 0x13144518019106a 0x308457e41f1955e 0x3184127859d0b26 0x22e426287bb0986) (w 0x7c64518aaf03e2 0x224a127c47f12c1 0x126c16788a38536 0xc4c36b87fb0cbe)) (q (w 0x16ec28684510ad2 0x22e60fe859d0a62 0x67a4b0c2b70a69 0x151456b800905d2) (w 0x184c11584e712c2 0x1bc3fd419f8bae 0x640cf854315ae 0x2b5a0cfc5d70c26)))) (q (q (q (w 0x118424f858f05de 0x67c342859d1446 0x175c3098417098e 0x11a460e419f83e2) (w 0x131c342859d0b26 0x7c42eb8613082e 0x1dda0cfcb9b033e 0x16b4412496180de)) (q (w 0x9ec0a088b9155f 0x14fc1118134958f 0x64563882315db 0x281e0fe8a06958f) (w 0x1bc3bb88b90ef1 0x2b1c576827b0b5a 0x2b1e15b80190282 0x7f41cf8691059d))) (q (q (w 0x2b1e5638b928d23 0x2bb613d80c7180d 0x315400c8ac716b5 0x6420b84c7033e) (w 0x67e0f885d70c26 0x2e42563c06f0d35 0x2c665038af38d4a 0x2e42599c1fd16b5)) (q (w 0x275a1f0c39f07c2 0x130463b4b3d8686 0x1c6c23e8710967f 0x2dbe5d5877a96d7) (w 0x2dde3ab82ab10b1 0x7c459f8443098d 0x19aa0cfc019033e 0x2a0a0f8c48d0912))))) (q (q (q (q (w 0x40431d44898446 0x2cfe2d887b0891b 0x5da5bfc05d16d5 0x5dc5cd819f1232) (w 0x16c43a04919833e 0x283c246847f171b 0x5dc45484c3167e 0x24640b48b9b174f)) (q (w 0x24660cf81770282 0x1f445cdc06f0ec5 0x2ede47587769757 0x27fc00c4be183fa) (w 0x24660cf81771232 0x18ea603c05d0e0d 0x1f42604c10108fe 0x130c5ad4c1f80de))) (q (q (w 0x67c62380189843 0x311e45e8742986f 0x1f545b8cb711179 0x1d0c0bb81410986) (w 0x2e6e5cd8018989f 0x5a43b18c4f183d 0x30de0cf8019186e 0x1740c48b6b0919)) (q (w 0x317e2618019189f 0xdbc14d889312a1 0x16b4026871892a3 0x123423b895112da) (w 0x640a0805d0312 0xbbc447404d84f6 0x25462ce84d70892 0x5dc0a0804d18bd)))) (q (q (q (w 0x13661b8919033e 0x26b410c889d13a5 0x1d3c420889d8a7a 0x31b649a848d12db) (w 0x21a4322834d13a5 0xd3614f82cf0caa 0x272c41e4c7d81e2 0x640f981fd1646)) (q (w 0x130c3a78c7d0986 0xa6c449882c9647 0xf044e54c7d86de 0x31f40f981fd0eae) (w 0x2c8c246847708fe 0x1340b48c6d1647 0x5dc00c81410986 0x30dc48c827b033e))) (q (q (w 0x1d2c45b8b54809b 0xb3c037865d104e 0x123c3504c7d9236 0x175c413874b1046) (w 0x31f663e81fd00de 0xd32642c04d1695 0x1bc13d874b169e 0x208c3fd889e869b)) (q (w 0xd340fe81f300de 0x1346428169069b 0x24640cf80190282 0x12a43ba404d986e) (w 0x1de43508baf0eee 0x175c3bd8b6f0b5a 0x227e26187730ece 0x30b4642c50d0f39)))))) (q (q (q (q (q (w 0x1c04644cbb7173a 0x2b6439d4c8b8282 0x227c5f08c8b02d2 0x227e0a084c30ede) (w 0x123c34886a10eed 0x246c39d876b0ef6 0x5042eb8b4102d2 0x1c045f08c888d43)) (q (w 0x3dc3a54c898282 0x32243504c8b9036 0x30dc026827b113e 0x67c00c81771232) (w 0xa7c3488bb69913 0x32240b4873b0ed6 0x30dc026889f0d42 0x67c0bb80190282))) (q (q (w 0x2112026c91904f6 0x7cc59481fd1396 0x2124150869186de 0x130c41b827b0282) (w 0x211450d85768d43 0xdbc0f98b2903fa 0x23cc0b48751053e 0x175c26188370d42)) (q (w 0x246413d80190282 0x67c02687d7100e 0x1dc4026801918a6 0x17c389404d809a) (w 0x227e13d8c2a8d43 0x298c0b48c090e89 0x2d6c0a084c30fd6 0x1f2c3f681770032)))) (q (q (q (w 0x1343b2819f009a 0xb3c0f1828c809b 0x1320cfc65d0c96 0x1884274404d8886) (w 0x23ce1188c050d72 0x6402e89910e1d 0x88c31086769233 0x23cc33bc27b125e)) (q (w 0xad4387827b125e 0x130c00c891900ba 0x319a48cc0191682 0x1bfa4c8c59d15fa) (w 0xf2c3878711154e 0x24645a081550986 0xba428143cb8032 0x154631491985de))) (q (q (w 0x6cc2cf8307076a 0x175c17f84e5003a 0x6ce2618a0e803b 0xc4417fc3d3083d) (w 0x1a741d483a50d12 0x19c423e84cf0662 0x18ec3e180fb0bce 0x1f042de847d003a)) (q (w 0x18c03487b50efe 0xcf200ec5630032 0x7f400e87c90572 0x6cc0aa80190ac6) (w 0x4d200ec6850b62 0x30a427282b50456 0x224c3e443d38bae 0x158e23b847d13da))))) (q (q (q (q (w 0x4f41e9801d0f89 0x16c434285630c76 0x2b5a00ec1550366 0xad4099812f06fe) (w 0x1ba409f41b3814e 0x19c63ff81b28b3f 0xa6c4a8859f1069 0x195444a82cf04ce)) (q (w 0x20a40aa813f10d2 0xf4c41881fd0986 0x64630867101d6 0x2fd4414459f8f76) (w 0x2f444946718986 0x22dc33888350572 0x167c12988950cba 0x6463083d31062))) (q (q (w 0x743dd87ff02aa 0x2f62248a7e803b 0xf4e0fe88dd0536 0x283c3a085631179) (w 0x130c0aa85b10d0a 0x158e02683cb003a 0x20a43a6847f07a5 0x20c41408c2687a7)) (q (w 0x20d4630859d07a6 0x158c41487bb1536 0x55400c804d003a 0x1ee200ec4c30796) (w 0x7440c83d38b62 0x24bc15a88f2803b 0x158c15a86768ac7 0x167e261827b0ac7)))) (q (q (q (w 0x22cc0d9c1090365 0x24bc2cf87ff15da 0x13d42dd459f84f6 0x2adc35c82ef0da6) (w 0x22f43ac46718462 0x19c433bc5ad107e 0x2de413d892f02aa 0x130c026801d0b3e)) (q (w 0x4fc05680a28ce3 0x20a43a680f3135a 0x130c0aa8b790ce2 0x13400e859f04f6) (w 0x19de26186768ce3 0x16b441f847f0eb1 0x19de26181550cee 0x1d3405180ad049d))) (q (q (w 0x19c44c886771052 0x13413d892f0b3e 0x167e261801d02aa 0x31c012c19d0049) (w 0x42463c46718056 0x1400381148cef 0x28f411d80e8917b 0x3072479c02b018e)) (q (w 0x43456449518446 0x23ce13d88f29397 0x27b6088810f1249 0x309c072821300f9) (w 0x1b4c14c80430912 0x24944f687fb0446 0x7426388f3125e 0x9cc2cf804d0796)))))))) (q (q (q (q (q (q (q (w 0x46a00ec789003a 0x1f22021c005000e 0x9ce2d88a0f0c8e 0x283c13981010f61) (w 0x55426182738b62 0x5dc1e9801d02ee 0x12c42e743cb803a 0x12262d482c115ae)) (q (w 0x4c2016c02d00fd 0x277c342459f80aa 0x5dc24482ef05da 0x4e21e5c01d0796) (w 0x29c0984647848e 0x6403783ca8263 0x6462f8c068797 0x25c44d46d382aa))) (q (q (w 0x318c1da8ad69137 0x27143238c2691e7 0xf040538ad70a82 0x11c02086d311e6) (w 0x175c626889b0236 0x9ec00e8177009a 0x12321e0c4c30796 0x200c469854188fa)) (q (w 0x24006800f119a 0x28e4631464782aa 0xed402a813106fa 0xf0432386d315ae) (w 0x740bb804d0986 0x191e3fd8ad68783 0x31c01580a701d1 0x4c40858107124a)))) (q (q (q (w 0x2d2c32384a100aa 0x9ec02683c1098e 0xb0409940e98796 0x200c2468477014e) (w 0x340078c4d11a6 0x55426184890012 0x41c3fd8488820f 0x740bb804d01d2)) (q (w 0x2e9a074c01900de 0x41e00e80e902aa 0x64083806f07a5 0x1f52083c01d02ee) (w 0x31b45bc8155188e 0x31f43e8413182aa 0x4c4261878902aa 0x1bfa098c27b0032))) (q (q (w 0x301c02e87111812 0xf0626181550032 0x5543ea8b710e85 0x6426183c11646) (w 0x621e0c27b02aa 0xf045a5834d183e 0x6407481070262 0x7600e817702aa)) (q (w 0x72074c4e51625 0x1954039401d8886 0x1ce3068869118e 0x1c0c118862111a1) (w 0x41e49785ad108e 0x2c3a098c9130031 0x9ec083434d803a 0x74415829b069a))))) (q (q (q (q (w 0x9ec2b1882a820f 0x2b4472813e8783 0x212449a890b04be 0x24a43a8883704f6) (w 0xf2c4c888f08797 0x24bc083882b0782 0x4c41a6801d04f6 0xcac36d4107803a)) (q (w 0x170c2b584830902 0x2342098c5c70ad2 0x24bc4038aed0366 0x51c3a8834d04f6) (w 0x13600e804d020e 0x41e3108a3d0021 0x20dc150827b0d21 0x1e942e741b38986))) (q (q (w 0x21244038ad70962 0x1b5c37c81308783 0xa840da85330f3e 0x31435c413183fa) (w 0x13944f043cb84be 0x120e3d28c268903 0x210c098c131108a 0x9ec2d688470902)) (q (w 0x20dc41588050032 0x1f5c1a683c10986 0x2d4a1e0c01d009a 0x7f41b74563803a) (w 0x6413d889f108a 0x1f5c14f84c3106e 0x6cc4248751028e 0x1d440a385630f7e)))) (q (q (q (w 0x1343eb80190782 0x4c442441b3803a 0xb0413d87d7100a 0x16b442384811086) (w 0x130c41b882b0032 0xd340d9801d009a 0x16740fe88e68263 0x16b413d884706de)) (q (w 0x4c43a882c3028e 0x20dc0d9829b069a 0x1f5c41580190986 0xd2a026c01d009a) (w 0x9ec2eb81318a26 0x640268c528367 0x88c064404d803a 0x7462d804c8587))) (q (q (w 0x130c3b7401d8032 0x23b21a6c76b009b 0x14945ee43c1803a 0x1de22b1c5cd0b9e) (w 0x1da42d681070462 0x41e13d892f0eda 0x41a323c0c50d35 0x741e08763003a)) (q (w 0xf062d788fe820f 0x20c2083c443020d 0x8ac14a46918b62 0x200e289854a8da7) (w 0x226e41085331045 0x240c1cf85dd0f85 0x1a142d887c50f72 0x1ddc0fe88dc913f)))))) (q (q (q (q (q (w 0x1cec3d0815f1326 0x239614d877b056a 0x62416c82d0e99 0x41c00e82b711ca) (w 0x1d2a083c01d0ec6 0xbac2f948e582be 0x1dda2f9c2ef001a 0x2f843b488ed0366)) (q (w 0x7400c81f303fa 0x2b5c029807c8367 0x13d4447407d81ca 0x2f9c072c5bb0892) (w 0x239e5c7859d11da 0x12241a38b591171 0x309c3bb88e70986 0x11445c787690b3a))) (q (q (w 0xf1c0b384d28913 0x170c2988a390732 0x1da4613859915ae 0x132c4bb48b9971e) (w 0x22e43bb89710952 0x1e7c35486d70df2 0x6d4244877b0542 0x2e3c3bc8baf0eea)) (q (w 0x6cc3b3877311da 0x7400c81770b5a 0x1dc42218107050a 0x13145ad401d803a) (w 0x7433141078fd2 0x163c04d8afc8367 0x247a244c59d1202 0x23a2265c5130502)))) (q (q (q (w 0x198e00e81b3098a 0x1d1245cc5890b75 0x6d451448e78292 0x23ce22188fc91e3) (w 0x28b247fc149049d 0x1224163890b9792 0x110c13d88f3185a 0xf4437685c08913)) (q (w 0x1bbc3f9845b0a66 0x192c32284cb0d2e 0x8c43e5810111e2 0x1d9413d83cb0432) (w 0x130c3f587ed08fa 0x23c44ae896e8797 0x2adc12e87cb0432 0x1bb42d080e48ddb))) (q (q (w 0xf2c27084cb0fe6 0x9ec24487f711fa 0x1e643b286630886 0x6cc26187eb0fe2) (w 0x120447e41b3803a 0x198c00e84430366 0x6ce23f89ce803b 0xb741e5c1751681)) (q (w 0x12261e582d88903 0x1dba265c06f0ee9 0x31d4260866380de 0x1ee40378b968ddb) (w 0x23ce00c88f18b5e 0x23cc4128a270031 0x17862f0871291e7 0x1c52489c2111681))))) (q (q (q (q (w 0x132c410495d80ba 0x198e331881a9323 0x2a3a4efcc310039 0xf2c00e8a1b84fa) (w 0x72513c01d0032 0x54c37f4a29857a 0xaf45c34a638292 0x25864b0882294ff)) (q (w 0x2d2a54dcc0f0eed 0x91c2c84aa78422 0x244c16e4aed8472 0x7413e801d0032) (w 0x244e00c801d0796 0x227a587cadd0039 0x16c54385b1161a 0xa6c0f98b0f0886))) (q (q (w 0xb6457085470392 0x289c489801d0506 0x227e5cd87d08393 0x722489cb0b0ef5) (w 0x72600c801d0796 0x724585c2af0771 0x6400e83cb003a 0x164c2108b528393)) (q (w 0x9f43d282d90472 0x6400e83cb003a 0x7260e487bf11e6 0x2d2c479c1751531) (w 0x2c3600e81c904ee 0x576531815d0e01 0x2d3c5a8839f12ed 0x231c1468b4f147e)))) (q (q (q (w 0x1e7c0f386d70c66 0x6444c88bab036a 0xa6c0f98add0ab2 0x640ba82d905ba) (w 0x289c00e81c904ee 0x2d143ee4a27961a 0x645138b40947f 0x1d261118748944f)) (q (w 0x289e513801d0392 0x2d04586c1751615 0x9dc4798b36961f 0x1202591c01d0032) (w 0x15f4423448184ee 0x1be45d4840d0b86 0x21243cf85330d86 0xb6450d829b0472))) (q (q (w 0x7cc0da827702ea 0x2cdc42187d70902 0x20745918845003a 0x72651380190392) (w 0x7243b88b0d0d41 0x72600e8a27103a 0x16c34284e515d9 0x7416c81c9081b)) (q (w 0x5244e944818886 0xf061e087608d43 0x7400c83cb0901 0x1c6c02f877a8797) (w 0x7413e83ca8903 0x74587801884fb 0x5d410a427d84fa 0x1d421e5c2d905ae))))))) (q (q (q (q (q (q (w 0x2ebc5ce479f828a 0x15d2513c76d1437 0x15d600c8a270292 0x274c586c48f1359) (w 0x289c03788270e96 0x640e485751756 0x8e412f8c55015a 0x9f413b82bd15ba)) (q (w 0x3220e4c019003a 0x9f413b81c90472 0x31400841c9803a 0x1f4a2bac25f147a) (w 0x7242444a27991e 0x7413e82770032 0xb0e16184c68393 0x18844f68ac71245))) (q (q (w 0x88c244ca3d052a 0x72449782af0586 0x72600e827d04ee 0x1c6a13ec247184d) (w 0x9cc47642218442 0x7416e82c38282 0x72426184c500b6 0x255c00e8c310506)) (q (w 0x24be00e80191932 0x7449782d304f9 0x1cec61f864c84fb 0xb4e02687750ec6) (w 0x244c16981491719 0x130c49a84c500b6 0xb4e169877a9227 0x24d44cf891304e6)))) (q (q (q (w 0x131402d82bd0576 0x6413e88a90986 0x724262805b003a 0x244e14182d684e7) (w 0x2cfa497c4c511d9 0x24bc0ae84c3189e 0x27ba489c9130422 0x2f4342492f8506)) (q (w 0x7449781c90986 0x9cc0e484c500b6 0x24be14189cc817b 0x131402d82c30771) (w 0x2f4161c8a90986 0x131402d801d04e6 0xb2c25a40bd8392 0xecc453852915ba))) (q (q (w 0xaf42e885cd082a 0x17cc26185d70a7e 0x9f4497801c84e7 0x1314489805a8597) (w 0x7405e82730032 0x22a4165827d0392 0x9ce0e484c500b6 0x7451482830795)) (q (w 0x1032139c27304fb 0x2f60e480bd098a 0x2f426282c300b5 0x16e00e81c904e6) (w 0x31a205ec9df04f9 0x175c16c81750c26 0x1314139c2af0506 0x16c00e80190392))))) (q (q (q (q (w 0x1a14648405b817a 0xa54310811484fb 0xa0e2468c46822b 0xa94161c5130db9) (w 0x184c58542cb8e76 0x1d8a206c5d70773 0x23cc380840d0596 0x2f43bd84c50eda)) (q (w 0x7402d827715b6 0x286c16942cb8392 0x13143b684c316de 0xee43bb827715b6) (w 0x13142eb876d0596 0x2f400e805b0392 0x91c072882c8597 0x5040a482d90ab2))) (q (q (w 0x9dc2628add0596 0x724261801d00b6 0x10364b687d481cb 0x1d3441a889d0fa5) (w 0x9dc072840d0506 0x16c56e89350596 0x130c05e801d098a 0x131405e82730392)) (q (w 0x3172072c01d0392 0x15d456b84f906ba 0x156412382390b76 0xb64422864d1086) (w 0x174389817511e6 0x24a449a880704ee 0x130c4248add0ea2 0x64072805b0ee2)))) (q (q (q (w 0x16e00e81c9017a 0x175c02d83b90fad 0x6407284c51056 0x7600e81c9017a) (w 0x16e2d4833b0b9d 0x2f639a81650fe5 0x3960aa814f0e4d 0x7260aa81650e3d)) (q (w 0x3ac3e588af070d 0xba139c63b091a 0x16f447e827308ee 0x1fa405b824f0e8a) (w 0x1fac3b2872701ca 0x130c26481e1003a 0xaf402d4273898a 0x78400e84c904f2))) (q (q (w 0x2fcc12f405b8992 0xb2e11182950c42 0x1c721aec4c500b5 0x1cea1dcc14f0292) (w 0xee61dc871f02b2 0xb6416b821102fd 0x9ce1ae8272882b 0x88c12f8bf70911)) (q (w 0x173421b8b2c86bb 0xaf426085a90b9e 0x2d0202dc4c900b6 0x122613882d902de) (w 0x9cc5ad805b057e 0x1f4c26287d080b7 0x13e6611881884e7 0x320c41a453f8dda)))))) (q (q (q (q (q (w 0x15d626489350982 0x14fc26184c51051 0x1cac5a789b48a7f 0x1d2c24788268be7) (w 0x1744da86fc8c27 0x1dda31dcc070202 0x64412e850517da 0x2ebc3ba81b503ce)) (q (w 0x1d8c38085ad0ef2 0x1314634863b0ef6 0x1aa431b86151682 0x13240f0801d0bae) (w 0x11f45e7463b83e6 0x2dba342c4d3099e 0x18ec22a84cf16fe 0x12240c4804c8c77))) (q (q (w 0xb640a0816f0c76 0x184a0c4c27105ae 0x2e42244c4cf00de 0x1dec3b587770f42) (w 0x24d4267463b8912 0x18ee264863b0986 0x1b7630a806f0be5 0x14c44c8852b0ef1)) (q (w 0xe7c2b583310b5a 0x1dec3b587770f42 0x13240f0801d0dba 0x24d4206452b83e6) (w 0x14ac261804d081b 0x1aa435189330a7e 0x133a295c4c90c76 0x1e1c01b453f96da)))) (q (q (q (w 0xde037874b104e 0xdc3bd809d0e75 0x2eac61f845b05ca 0x230434f8b6d13b2) (w 0x289c04e40378d3a 0xa0c13988350e9a 0x30fc04e427396da 0x9cc3bd87630e76)) (q (w 0x1a7c01b8385098a 0x1c42958b6d0a7e 0x5040c4841502fe 0x7413882d905ae) (w 0xb2a0c4c4c903c2 0xb2a139c16f06ba 0x9cc16c428382de 0x342139cb4103c2))) (q (q (w 0x88c082825f147a 0x78400e817f1592 0x130c26282830992 0x62413882d904e6) (w 0x11cc29483628313 0x101c00580910a9a 0x131c068833b060a 0x309c28b842908a6)) (q (w 0x97c51e85bb09ea 0x175c11c82470ab2 0xa0e30984ce84e7 0x2642165c4c90819) (w 0x9ca1aec77712e2 0x62426481e1003a 0x130c165804c84e7 0x93c1698776809b))))) (q (q (q (q (w 0x13d45d9882d009a 0x13142eb85bb184e 0x164c26184c9126a 0x3440058095038e) (w 0x156412f8a3d015a 0x7415d8239048e 0x13140c484c903c2 0x9c40c482af04e6)) (q (w 0x13415d83b8809b 0x62426481e1003a 0x6260b782dc809b 0x1c7a139c06f1035) (w 0x1bf20a9c15302c6 0x58e0a98701029e 0x171a165c89b104d 0x2d6a169c8271136))) (q (q (w 0x26d21b1c05b009a 0x604080847d135a 0xd8c26184c50fd6 0x3943e587270fee) (w 0x7402d804d0eca 0x31ea0c0c4c903c2 0x3c404e825f0c1a 0x14c419b86d0813b)) (q (w 0x166420885c108a6 0x272c3a24337984e 0xd8e23e848f0fd6 0x1d1430a84011591) (w 0x2dc267824f0d52 0xd8c61087eb020e 0x1d9407287270fee 0x78400e805b009a)))) (q (q (q (w 0x29b2026c1810992 0x41e4a4805b82de 0x12220c0c283149e 0x17642a88777020e) (w 0x134c0c0839f09a6 0x16c5a0410784e2 0x3543b585f30303 0x1bc0c0873a8507)) (q (w 0x60635486150506 0x292c247810704f2 0xd8e1388a6c820f 0x41c206c1410772) (w 0x9c4141410781aa 0xcdc1ae428380de 0x6043bc82a5175e 0xa0c3b182790b5a))) (q (q (w 0x185406a84170992 0x133c34f86f10d52 0x3542068a4b020e 0x17642ae8570820f) (w 0x2a42083c1070ef6 0xcec0ef4181857e 0x9e44cd82838b3a 0x16b420b80d50992)) (q (w 0xb1402685d90aba 0x41e162804d020e 0xcde162804d1495 0x9e455b84fd13c1) (w 0xb1402685d91336 0x41e19b81070b5a 0xd76162804d1429 0x2ee420ac4fd0b2d))))))))) (q (q (q (q (q (q (q (q (w 0x122627888b888e7 0x140613185010865 0x96c294c42b0a0d 0x11cc2448a2b0b6a) (w 0x105412e447387d2 0x9141f48227082b 0x14ae162804d0bb2 0x14fe09f806f169d)) (q (w 0x14ae13c81070a55 0x14aa027c16f009d 0x21c4331452b866e 0x2f2412f454d9756) (w 0x98a31dc2790ae3 0x8f42dd842509ee 0x18ee13c85d90c76 0x12242c785b50a51))) (q (q (w 0x18ec280841504b6 0xb6220ac5d904f2 0x912244cac11816 0x1342958107082a) (w 0x5bc0404415858a 0x13fe27f84328a03 0x30623e814f0181 0x13a220ac3370829)) (q (w 0x2b02294c0cb019a 0x267410a817f0576 0x184c04e874a8a57 0x16c03787d1104e) (w 0x13dc2dd852b048e 0x13242ec8a4b149e 0x9e40f082c5009a 0x3c4326463b9772)))) (q (q (q (w 0x1b2c35686d1891e 0x1aae46988cd0d56 0x18ee0a780d50c75 0x20d43e9853d0615) (w 0x26cc1ab89b08617 0x133c01b86628a7b 0x34568853d126a 0x14ac038816f0d56)) (q (w 0x13240f08c271656 0x2aa413c82c5009a 0x139c18580cd084a 0x8e411e8aa906ba) (w 0x18ec10c809304b6 0x1054083814f01aa 0x1345274037815a 0x9e45f14071858a))) (q (q (w 0xc2e27b85d884b7 0x13413c826304b6 0x215201bc037058a 0x11c212dc7e1036a) (w 0x28543a4441586ee 0xb1402681e10a57 0x133a01bc0370c77 0x2f22331c48f17ae)) (q (w 0xa0c131858f08e6 0x167461684f709e2 0x206c127874a8507 0x1762127c897073e) (w 0x14f408942838506 0x11042128ad1126e 0x93c06580ad11c2 0x1a7426784d308ee))))) (q (q (q (q (w 0x1340c0853f10d2 0x9e40568b41058a 0xdc083814f048a 0xbac445410780e2) (w 0xc642ae89790227 0x1345258106849f 0x8f453f4107858a 0xdc50a810704be)) (q (w 0x9e403882c5009a 0x62439d40378c76 0x25dc45881f31536 0x1dd2083c7770a66) (w 0x13413c8107142a 0xe7c3bd8763058a 0x24cc01b876b0eee 0x1ddc1cf84d30d46))) (q (q (w 0x103401b876b00e2 0x5bc1b1410781aa 0x54e1dc81530e02 0xa0a083c337020d) (w 0x16a4151418984f2 0xa0e3b48441057a 0xd0c23f8c3f08b9 0x60439d82830ede)) (q (w 0x16b4460876d1682 0x1dac1cf84d30d3a 0x30ac3bb81530ec6 0x1de450a877504f2) (w 0x13406a81070312 0x292c01b84c9058a 0xa2a01bc2c5009a 0x18ec01b4107987e)))) (q (q (q (w 0x89c247809c806f 0x276554816f0e3a 0x27436882bb0e39 0x1ccc39a805d0dfa) (w 0x27601b87250e72 0x12e438386d10dfd 0x235c4ae893f0a66 0x2b0455481f302ea)) (q (w 0xc2c2dd4153939a 0x6262d085590303 0x293c50a809d02a6 0x268204ec2c5009a) (w 0x2aa2141c0210856 0x2740a081898312 0x2d0204ec2c5009a 0x2b7453142a39496))) (q (q (w 0x44e08983968617 0x1b4437e805b0e39 0x1ce439a873300ba 0x91c0c0405b8e4a) (w 0xb1402681530ab2 0xdc1ae807100b6 0x524221882c82a7 0x1c402d8add02a6)) (q (w 0x16e01b809d06ba 0x16c01b8add0e3d 0x1ddc54d89aa80e3 0x27624787010586) (w 0x1dd404e81750311 0x1d8c39d82a5175e 0xb1402680710ef6 0x1c602d80370e3e)))))) (q (q (q (q (q (w 0x1c43bc84431829 0x9c402d80370e3e 0x1c7c2ae8a2e80b7 0xdc162804d0bb2) (w 0x9dc15e83ca806f 0x1d3a038cc3103c2 0xda04ec9d310e2 0x134295805b00e2)) (q (w 0x2aa201bc1e1058a 0x123c5e8405b855e 0x25c441e4071979e 0x60629988b082a7) (w 0x285a0c4c1e110c1 0x93405d42778aae 0x13e02781768177 0x2f8a161c55f1155))) (q (q (w 0x155c4f8433784ea 0x24e0498bf686bb 0x93a1b1c55f120d 0x8fc5ea424f898a) (w 0x103627588828797 0x14121b6c4ed06d9 0x259c52444738bae 0xd460c6835089db)) (q (w 0x163a03ec00d00f9 0x168c25244f789ca 0x14160af886e894b 0x2b8a03ec0e300f9) (w 0x169c229452b81ee 0x14fe1388a8e8a7b 0x274a2d1c5331085 0xbb42c745a7816e)))) (q (q (q (w 0x1aae5ce876c8c77 0x1ab63bb81430ead 0x62326c0f70c99 0x1b462ec86cb8abe) (w 0x1cd43bb85a70ead 0x1bb61b180188dbb 0x574389879f0ee1 0x20c436e87dc82bb)) (q (w 0x1ab635687348dbb 0xa323a4c1430ea1 0xfa4236479f835e 0x218615281788fa7) (w 0x1cec3b784850c99 0x19363bb87630eea 0x241a437c2a30031 0xe5a2aac20d0aaa))) (q (q (w 0xa22441c2e905d6 0x82c16b488b835e 0x22762f9876a912f 0x2e82453c05f0e0d) (w 0x3dc23f8b911186 0x30fc073876e9157 0x22e61178c10915f 0x88c12e81e90525)) (q (w 0x2336111825c9187 0x7243b248d38332 0x2ccc0f348d781ca 0x1f2c0b2872491e7) (w 0x244e45b8bc2920f 0x24a623e8a9f036d 0x2dd2497c10b09d9 0x14c42e94937873e))))) (q (q (q (q (w 0x18c631882ce927f 0x22520e5c1cb0ad9 0x239c3b249578bd6 0x25760b4812e91cf) (w 0x25b60af81550e75 0x5543b548e791ce 0x55434d49918fce 0x8cc1ee469b919e)) (q (w 0xf760c181328467 0x2bfa4cec09b1425 0xa7c146499f847a 0x26ae4d384b29343) (w 0x26b646382a104a9 0x192c16688870515 0x864257464b8cba 0x65c2b08b02910f))) (q (q (w 0x2c9c1fa831a9363 0x16e413043f5800e 0x2cac2ae858d0a12 0x272e44d85c284c3) (w 0x262a4e6c1bf0531 0xfca4ecc10f045e 0x29421f9c00b0222 0x206c3a587d1090a)) (q (w 0xd6c4bd847093bf 0xfae1f5895892f7 0x277a4acc1fd0ad1 0x1df427349df9136) (w 0x27c605a873293df 0xfca0f5c1f303d5 0x2b409443f386b6 0x2ee05d83689427)))) (q (q (q (w 0x1f121b4c2ab12e1 0x19ee3dc87050cf6 0xc1a50bc365072d 0x299c3d84a1b901e) (w 0x54c41d4a278e0a 0x28a602f86fe82a7 0x13bc34381a50c35 0xff41ef8ae7039e)) (q (w 0x1bfa1efc2cd0b8a 0x1c42343c151028e 0x40422d4a2b80be 0x298e43886931493) (w 0x1dc20b6c1b502d9 0x58e0b18731188a 0x30ca533c20d1695 0x2a3440d4a6d816a))) (q (q (w 0x2a344214a8f903a 0x264440e4a919866 0x210c0aa87f09323 0x2b1e0aa87ea953f) (w 0x80c12980870c71 0xb34438828b034a 0x197c30a85ef15ce 0x40415082d30df2)) (q (w 0x207c411881b0fce 0x232c4b840878ed6 0x30bc3b882a11462 0x1fb442288371086) (w 0x2b1e563876e95b7 0xfa54fca9f0ee9 0x1afc00c4ae38576 0x256c389806f0a3e))))))) (q (q (q (q (q (q (w 0x14cc518869500be 0x20dc4218c2f0ee2 0x23045d046bf908a 0x2c2e14f82ce95ff) (w 0x1d92587c8bf15c9 0x2c8e3a287270286 0x1cfa593c14d0e39 0xcc2596c0f7054a)) (q (w 0x2cce18687f3073e 0x212c1fe85371415 0x6dc2e381a50f1e 0x6de1508ae512e2) (w 0x1fcc4b885331481 0xd0c22c8b33036e 0x2304354865f1742 0x1a7c378869d0df6))) (q (q (w 0xa840a941b7899e 0x29c437b43fd8fd6 0x20f41fe839f0a6f 0x209c4c8808687fb) (w 0xa3404483de810f 0x4044388a490542 0x6dc3ba878d0fe2 0x18542f788c10de2)) (q (w 0x1aa434e869f0cbe 0x14dc4b84089899e 0xa840aa8777073e 0x1d941cf8328836f) (w 0x2a7c1a181b70fe6 0x22626483fd0112 0xb4c0dbc29b007d 0xca6267869f0de2)))) (q (q (q (w 0xf7e14d89e30661 0x2d40f98ac10f71 0x1cac4998a8f0ad6 0x5bc0b586a31292) (w 0x11dc19484cf025a 0x209c44d84c9096e 0x2b74395412d9046 0x12dc3b5812d029e)) (q (w 0xffc3bb412d8992 0x29045d0416b907a 0xca637d88c10686 0x1f921fec16f1455) (w 0x12f452743ff829a 0x1bde61c85d88a6f 0x1e3662c80b510d9 0x1bda436cb430031))) (q (q (w 0x742ec46f79682 0x282e563883693c7 0x27ec272837d1355 0xa2c4528ae49357) (w 0x844106886c914b 0xde4108850090db 0x15ec043437f86fe 0x26ac25e8a14810f)) (q (w 0x162c1848aa28a03 0x1bec4998b750a36 0xe7c37786f50cfa 0x1bd61a189710a66) (w 0x2e82064c27b0191 0x952465c9711196 0x2d40604a2b918e 0x290605a8a908183))))) (q (q (q (q (w 0x1c52538cb850eed 0x29c4080805f1742 0x1a7c46086f10b82 0x1afc4a484d10d3a) (w 0x1b42547c14102de 0x51c5934a9180de 0x11dc52780869547 0x2b6a043c43d1356)) (q (w 0x21c52780898112 0x26ac2bd8477082e 0x168c4224087887a 0x26444d689ea8b47) (w 0x99c53d49ad8ed6 0x206c4d687e693d7 0x168c33049ad903a 0x210c5df89c50032))) (q (q (w 0x1dc4518869512b6 0x2074421834308ee 0x103c2598379106e 0x198629986608d2b) (w 0x1ee4560886d0259 0x95409f829b016a 0x1aa434f86150bde 0x1dac0a78101099e)) (q (w 0x1bda096c4770e56 0x3043e2437f86fe 0x132a060c7350eee 0x133434e86fb0cc2) (w 0x2efc00c80c1073e 0x30401b86d08183 0x12dc23b812d06fe 0x110c34a840f0966)))) (q (q (q (w 0xe7c1fe83de8183 0x1bc44e2883d02a6 0x1dbc0a784cf0d3e 0x30440d872f1076) (w 0x12dc23b86950886 0x103c21e84b306f2 0xe7c41e4087810e 0x140404340c19036)) (q (w 0x15ec04489ac810f 0x2074096881a8113 0xdfe2eb86be825b 0x271a0b5c16b10a1) (w 0x29043e143df8686 0x5ac1ef87750e66 0x163c46086fb09c2 0x1a144a485990d3a))) (q (q (w 0x5ae0a0816f151e 0x1ddc3e2814f14d9 0x1bd2342c73510a2 0xca63ba8a710652) (w 0x17bc19481b704a9 0x1334354869d0d3e 0x175c0b58685073e 0x13433a416b86fe)) (q (w 0xb141bf816b04f2 0xb6c14d815282d7 0x1a7c1fe81f30de2 0x53c1cf84cf0662) (w 0x20dc41d876f107a 0x10a40b584770e5e 0x2714044812d096e 0x105c23b842110ca)))))) (q (q (q (q (q (w 0x26ac04384d50886 0x276a043c08709aa 0x11dc3bd8a31029e 0x209c42088550686) (w 0x21244d584430e72 0x2ef2043c087087a 0x51c3b84089808e 0x4b647387ed0ea2)) (q (w 0x1bb20b5c1fd0dd9 0x2a2c25a41b783e6 0x9564fd84e506fa 0xb6e3b5839f0eed) (w 0x952194c9e71079 0x10ec46c437f897a 0x1a1647287e687fb 0x6234ac8990fe5))) (q (q (w 0x10845df46bf968e 0x6414582190b26 0x1cfc34c81b50bde 0x1d4461780f71742) (w 0x167421e881d1086 0xdf41bc8a388d33 0x1bb621e840f096a 0x1334342839f0179)) (q (w 0x29ac22d40bd899e 0x1aa42f78c3f020e 0x2f2342c69d1182 0xde422186851472) (w 0xa6c34c84b506fa 0x10f42ce840f165e 0x29fa05ec477010e 0x167405e84b59862)))) (q (q (q (w 0x5ac41e40bd810e 0x29ec13587bd0dda 0x133c0f986a90cbe 0xa6c23b87eb11ba) (w 0x21c2ce840f165e 0x110c397874f02b2 0x12d421e80bd106e 0x21c53980870b3a)) (q (w 0x10f412a40bd8882 0x110453980bd010e 0x1cea043cc65010e 0x2c8c551871f02ae) (w 0x9563718826817b 0x1caa25ac1af16d1 0x1dea34cc74b0286 0x209c3ad8855139e))) (q (q (w 0x143e079850e8dc7 0x1bb63a586e10ed5 0xd0c3aa86e10ee9 0x315a22cc4590dda) (w 0x10f425b46ed917e 0x6a62a481a88def 0x262a39fc1050021 0x3344ca48519142)) (q (w 0x11c39f4855833a 0x2712436cc03070e 0x14dc20784b306f2 0x14de25e8bbe8967) (w 0x25da44cc10509d1 0x22dc3668b910592 0xb261cf86c10df6 0x25dc01e8aff0d99))))) (q (q (q (q (w 0x1ac43168a650372 0xb244e3851f0316 0x1bd4299839f0552 0x1f2c3ee87d70686) (w 0x1f443ed87d90fc2 0xf62af81e10f02 0x209c410889b0a39 0x2efc21085f08373)) (q (w 0x11dc2bd843d007a 0xc7c0cd850a807b 0x1cfc0d4462d8abe 0x21c01e41a98a92) (w 0xb242ee403d8966 0x641ef81fd073e 0x1f843e587dd0fae 0x2262164c7d10fb6))) (q (q (w 0x17c416445dd8212 0x168c42446b189c2 0x11dc04386b08b47 0x1ac42c681348d63) (w 0x11dc04384e10592 0xad4259843d007a 0x21c23b84e10592 0xf437b843d0966)) (q (w 0x2c6422189068593 0x1f743eb80190a66 0x1f443ed87e10f96 0x1ac637689708b1b) (w 0x11dc21e8b130b19 0x12cc043803d0592 0x279c5638af2807b 0xc7c0cd85090a1a)))) (q (q (q (w 0x14cc15a855f0352 0x2c620d4c83d1076 0x20dc0d487a3158e 0x20ec41e8533087a) (w 0x206c42087d50fd6 0x1bdc0438477007a 0x18f4453403d8966 0x157c37a829b0ec6)) (q (w 0x1f843ee87d7113e 0xfa0d4c7d10fb6 0x4ae15886d30256 0x6a621e84770352) (w 0xf40d4812b0fa9 0x140425986f7010e 0x4ae20485f0807b 0x31aa0d4c3fd0079))) (q (q (w 0x1c94354829b04d6 0x103c22184cf165e 0x1f5c3a1815f08ee 0xb262ce87cb0f62) (w 0xb24259c4b115a1 0xb2604381a9007a 0x14060438bbf113d 0x1d8c0d981491419)) (q (w 0x1f6c3ea84770e86 0xf461887dd073e 0xb2425980870fa2 0x21c0d487d7007a) (w 0x1c020d4c03d1762 0x1d820adc73b02b6 0x1b0a0d9c7bf02aa 0x2e7c3ba42c98c2a)))))))) (q (q (q (q (q (q (w 0x4ac15b8b2e8a13 0xf41fe859d0352 0x6a621088ac8257 0x4ae01e84b30255) (w 0xff61c380471805 0x1434189458d856e 0x1d8c4ed89ce8c7b 0x12cc3a146ed8fa2)) (q (w 0x1f5c3b181550dda 0x11dc3ed8501097a 0x21c3e587d5007a 0x12cc1bf8500810f) (w 0x13a2043c03d010e 0xfb459d88550b1a 0x2dea1bfc59d18ce 0x21c568837d057a))) (q (q (w 0x319401e812b06fe 0x21e343815a807b 0x99413382191281 0x1eb2095c1991642) (w 0xdfe412815b80de 0x1d82280c2ef0c75 0xb5a05dcc3b0176 0x15c42ca458d8472)) (q (w 0x16562428b2c8ae3 0x1da231dc5a1111d 0x237c4b3468780de 0x1a1e34387fa8ddb) (w 0x1bd609f88711881 0x14be0e0892d0a5d 0x15b42b581db0819 0x1cfe1a788d48def)))) (q (q (q (w 0x2b4447f83b5107e 0x2e5c05a8c611026 0x20fa3d1c737049a 0x22d42af80f3152a) (w 0x2094037839f0032 0x1d6439b80b50f46 0x5bc0ba8847172e 0x5041268c6102f6)) (q (w 0x31842ae8b008f47 0x318244cc99b10ab 0xaac2e248a18886 0x56c29b8c60914f) (w 0x2b4245fc855104a 0x83c379857906f6 0x157c63088130a26 0x9345cb88990032))) (q (q (w 0x1ac04289449133 0x1aa42ff80db00ca 0x81c05a89e509a6 0x1e44408884d0406) (w 0x228439b814d04d6 0x209445f8847073e 0x22dc43e48df90aa 0xb44473c65d11cb)) (q (w 0x1cdc0a6826b11be 0x22fc423839f1142 0x226442b8855104a 0x20944a9824d172e) (w 0x22661268b9710aa 0x2b42339c8550ce5 0x19cc38c8a85078e 0x318440985510a26))))) (q (q (q (q (w 0x645af898c878f 0x56a339c7f500de 0x11fc41f84c1177e 0x5bc3d188470eb2) (w 0x21544128c6102f6 0x22643fa83c710ae 0x2094339824d172e 0x9345cb889910aa)) (q (w 0x2154412805f0e32 0x9621e3c24d172e 0xb4409f81e50166 0x197c30a864115ca) (w 0x6da059c26b016a 0x266a0dbc2cf18ae 0x62320c779120a 0x216a29bc6410a6e))) (q (q (w 0x20fc2e681011572 0x6bc28584950a4a 0x145b08021039a 0x88c11e80d10fbe) (w 0x974227898703e6 0x30942ac8b2106c6 0x157c3bc881304ea 0x1f1c32080190332)) (q (w 0x1cda24ac537078e 0x1de424a814d089e 0xd8c02f8b5e892b 0x12540ad83c70f8e) (w 0x56e3bc8905104a 0x99224ac4e70a15 0x243c41245378446 0x7f43fa464180de)))) (q (q (q (w 0x211c1e387c7006e 0xd6c353467382b6 0x130c2ae83930832 0x50464285ba8f47) (w 0x2d7c4398aa9047a 0x6641b1825d03e6 0x56c42380370032 0xf1c3e387f504f2)) (q (w 0x21542aa885690ab 0x56c42380370032 0x21561e387c70fea 0x1f1a44cc47712e1) (w 0x2b5a450c3c706c6 0xc3442d44e389c6 0x138c2618b87107e 0x8f40688c27042e))) (q (q (w 0x12c3ef855912f2 0x2ef412e81bf0386 0x1f1c16288130332 0x55445081f3078e) (w 0x56c42388550ef2 0x280a0dfc00b000a 0xe3c3ef883f0732 0x139c29382230f4e)) (q (w 0x2c6c18e8b610a16 0x15840df819904ba 0x5541e387c71026 0x56c42388550ef2) (w 0x174c42d41bf815a 0xf841cf847714ae 0x14942ac823d0fbe 0x144c273822310ae)))))) (q (q (q (q (q (w 0x2d8448b850b0a1a 0x66412e8b1b0042 0xf1c3e388130abe 0x1de40aa88a103e6) (w 0x20940ad884710aa 0x137c27344e3837e 0x1f1c2af8199066a 0x142a292c005078e)) (q (w 0x2ef40e184e70856 0x138c292855f0332 0x2c841e387c7037e 0x1f1c13a83c70f8e) (w 0x4345fe41bf878e 0xdfe0df837e89c7 0xe3c285852709cd 0x1400580d08a4b))) (q (q (w 0x22860aa87788ba7 0x22fe42a815b108e 0x6fc3d683911335 0xdf409c48df8ef2) (w 0x114c18380e30702 0x1bc1c78824920f 0xccc55a85030a46 0x1d641e68a39120e)) (q (w 0x91c2d5824913ea 0x9d45748c2710b6 0x154428988df03e6 0x211c1e387c71026) (w 0x6fc3d6885502b6 0x23420f42498ef2 0x1bdc0c783270436 0x72c2b581ab03b6)))) (q (q (q (w 0xc441ea841e879b 0x1a433786690436 0xc2417f883e87ab 0x7406283950f46) (w 0xd440c7826d0e6e 0xea41d283d50d6e 0x4fc0348063079a 0x1a2449982d1059e)) (q (w 0x1a74351865f0c2a 0x1e44408884d0d52 0x19cc42a83c70f8e 0x1de403788250aba) (w 0x6fc3d680ad117e 0x250a17fc15b108e 0x20fa046c3fb011a 0x19b426185df01f6))) (q (q (w 0x20441848311072a 0x20fa188c8250f22 0xfee04180fb0f46 0xa1c291c1a103cd) (w 0x31bc1a882ad031e 0x179c10d864f0d6a 0x47c1fd80030bbe 0x18dc49982d1059e)) (q (w 0x107c347868d0cbe 0x1a4031808d0622 0x1e44408884d027e 0x20942ae867310aa) (w 0x6fc3d680ad00de 0x134c1d283a9099e 0x211c45f877905fe 0x23fc156400382b6))))) (q (q (q (q (w 0x21743d181b5107e 0x15a40f380c50b7e 0x9b40d581a10e6e 0x1adc3638351031e) (w 0x204442683d50ca2 0x20941e387c70f22 0xea426780ad00de 0x1de417f84d3074a)) (q (w 0x183c345815b108e 0xb4430886351266 0xc4348655059e 0x22fc0df87ad0ce6) (w 0xf34167400390aa 0x197c344893305a2 0x2794354869d0d46 0x19cc001839909a6))) (q (q (w 0x2134419824910ae 0x56c42387911022 0x2b40df87ad10aa 0x2b42001c779117e) (w 0x209400183b51026 0x1de40df87ad00de 0x100c0428942811b 0x2342ae8640823f)) (q (w 0x1eb40378825098a 0x29840018779037e 0xe0df87ad0ef2 0x176c05f854f1065) (w 0x1e44408884d0bc6 0x29140f3408d8006 0x1eb41e387c703a2 0x1cda0d0c003037e)))) (q (q (q (w 0x6fc0ad826d13c6 0x154c42a865f05a2 0x7cc28983908437 0x6fc3d681fb0e32) (w 0x15444e4424990aa 0x2b4c0e2883e850f 0x86c046818f027e 0x99c0d0806900c6)) (q (w 0x185412488dd05a2 0x133c354865f0c6e 0x211c3c88811109a 0x6fc3d6885502b6) (w 0x20fa046c37f0aa6 0x216c23e81a188ae 0x211c1e387c70c7e 0x1de4046837f02b6))) (q (q (w 0x71613a80a2811b 0x86e0da8ae710b9 0x14cc42d853d0b99 0x19cc0ad8285037a) (w 0x291429881bf0f5a 0x9bc06a821b0fbe 0x16cc3648643082e 0x185c19182f70c4e)) (q (w 0x188c37b85e30bd2 0x99c0d5829b03b6 0x24cc16882cf0ad6 0x1aa4351865f0c6e) (w 0x1e4442681cb09a6 0x56c42383c70f8e 0x215c339800310aa 0x6f60df87ad011a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874194599633979097127),(1,16241582194),(12,1425454),(13,117660227911766),(14,123160269013145),(17,133056477839526),(18,932345738247078023),(19,936828446482432033),(22,7674750846159474008204),(23,139104530170013),(26,8302034753245873905809),(27,106115153797167),(30,1094496220117393614),(31,12953551008),(33,119859250946183),(38,1004403328727646255),(39,963872585375948886),(44,12765583798204147130397),(45,106115422937248),(56,76169927396920719559073873),(57,86742825904327642453377050),(62,792717657191358603),(67,85771571175457),(68,100617059262603),(70,133057081131040),(71,819738705199775883),(73,103366643605651),(78,86446239585456102966550550),(79,1099003115997683890),(80,16616891588724640494861850376637980693),(81,102816686727318),(85,954851642158784658),(89,4828435305066688435821559202729874963916996614),(93,117659959230487),(94,105563586494497),(96,8855419053355559501905),(100,118209782366361),(108,9335110970918752026818),(114,864774697848676383),(115,981870484633411611),(116,16309379259),(129,1825612478804273427332050008104978),(131,11585257889863274291250),(137,1071978771333636294),(138,8043627195683594010770),(139,119859250954395),(140,1013426478418354370),(143,16617236399593237087901235419493253126),(148,999917328870326407),(149,453138950417373309717425946650),(150,123158188490785),(152,9298244511514714636464),(154,1053945679448522926),(157,7711175889568714145814),(169,940906974040123966614305194044),(173,16242188402),(174,123155772473377),(177,123155504037921),(179,123158188392481),(181,824255496415879217),(182,37782879758955350617096239),(187,117660630597718),(188,11584825526706189361181),(190,309519165923766794971811274812),(192,309519165923789306921090285597),(196,1080969473349263407),(197,23757471843),(199,1819509227992186914),(201,2028404386283632045547957453545478),(202,91284746309640615218200616),(207,129357461045743320324898842),(208,133054799429722),(212,1139544311354548402),(217,1008906376451637281),(219,11806740428032691372064),(220,896344759624742151614636867626),(221,10994736874783114616842),(222,133048558026784),(223,16241778802),(226,12550856854),(228,83569393803297),(229,4169432588351288246304),(235,12953551024),(239,139104530170049),(242,15972311079),(245,1071952929722081323),(248,123314123386407213708361757),(251,117570471193471488694116358),(269,495504297567688632768814535452146192965664),(270,963823652343128097),(271,282270278225568409042769109002),(272,138548129792047),(276,103366643630227),(281,1094498968963309715),(282,1099011912359174291),(290,963883575726694431),(295,14430142671),(298,9298086840439994327101),(301,9298212957725321977899),(304,601703846640957453011344736406),(313,981897974504611871),(315,133606435012778),(318,16242098358),(321,13826056343),(323,16174940336),(328,6936818046012461760659),(337,14899347503),(339,136123914217848281091900132054675910377478),(353,127558516924591),(355,128108339847318),(356,2973983),(357,9298240005716868702286),(361,940910601039015841510602686524),(362,1139544312495554748),(365,1080977166776803358),(381,14499591248083033849922),(382,1135039612953829577),(385,139104396075228),(389,7121132342366221639711),(390,37782510941170765541015584),(391,16617114724944771795730637837180223498),(393,4169450606599229530144),(395,1094495120403939478),(397,968389382498336903),(400,963883583378350214),(404,911196412506483622154473259087),(407,8781636581217151762586),(408,309519165923789313519569469472),(410,8781668110263102259334),(411,15570755734),(412,1067469673946742978),(413,9003020035797189853336),(414,139104530333884),(416,963817603619627037),(418,3914970574576588225931615683215390),(419,9335147005763554705602),(421,76171219038349433693995184),(422,122601586933790),(424,1657522582549143597),(430,8966176093292985958600),(432,71032730812578761746538634),(433,12282364079),(434,1053962173263995018),(436,114852565058373786924490781),(438,307042076882487431396084695084),(439,3732416480631746550397719739105311),(451,1094478076094898330),(455,114363102478534),(465,8265069165717538734161),(471,9335065932723253690513),(472,123709085573314),(473,1085484072456282306),(476,85772108308513),(477,954878033860771985),(478,224308224737364),(480,15772074014),(481,13577366650333239771216),(483,16241279031),(484,1085491219483205826),(485,12685074582),(487,1080987070167130256),(489,113261912186958),(493,123708749922457),(494,4543804502870635766708869174296720),(495,109412398870107956041179215),(496,34155991763780352463994912),(499,1071980970021150855),(501,8191345281056015605907),(504,981902380739747986),(505,73148203427459772142018699),(506,8929206034605582499975),(507,1089990970954113170),(508,1071984268556034183),(510,1094478076094898315),(511,878307482668359705),(512,1288114707726852118),(517,133605831123122),(518,472917546245619746),(522,8744756611016581292186),(524,122059751022727),(538,123709488201922),(547,14020354227077420752956),(555,1794255),(556,856725236946691794672770834514),(565,76473413581743948660539586),(569,8966203109940934369446),(570,70730351788228314701971594),(576,138548129792079),(577,8892339572452430823520),(580,72542670466868099667050653),(582,29319845736439718850330655),(585,1013431426891710658),(586,1090001967412461734),(589,1139532216458084546),(590,995415927595483293),(594,76473524289237686672859340),(595,1013431425616593053),(596,20771479611373918284407259527203119136),(597,16309428408),(599,11585037196439035723823),(601,1139532216189599901),(602,12550873131),(603,1135030266232520860),(604,4169450602747650113553),(613,128649974636591),(619,9335146982671730016413),(622,8377184878184582828580199610146858),(623,129204898619531),(625,986391135013650589),(627,16242262243),(628,124804368777350),(630,8191340768109532520602),(635,134156727967954),(636,1004415972641783886),(639,8375821726793006899350),(640,16376553667),(642,563003284097794077),(644,1053962164874338334),(647,10551947467966604615705),(648,197919140020264),(650,8892398125847945052354),(657,11142090152090762821673),(658,73148793673726686051786918),(660,1022435325195247754),(661,3579078222949680152605),(663,71032730812568866141888668),(666,139104328958140),(667,102816619479190),(668,8191318186330660544543),(669,16309379273),(671,139101174423712),(672,37782510941182860168790047),(676,846779546028187787),(677,9298244511517399384240),(678,708167596529302768272017711126),(679,14430101654),(682,132504104657071),(684,12685074598),(689,626471413319574997075018350763),(690,106390084321065885076029457),(696,73753441132045577401852082),(698,9298163401634934923350),(707,1139544311086112962),(709,111225787599529900205940815),(710,106115221577904),(714,4612095886679368613917),(717,204517015437396),(719,66498483964537087903039633),(721,9298240005718076661856),(723,86441406101644783734988825),(731,13577312602189237706800),(741,133603213418650),(745,117657945956491),(746,133055538421906),(749,14351864145614343323654),(750,1022419930287661190),(752,123159127916640),(753,1747451633954258978),(754,14942159955973048975366),(755,15089733908562725388294),(756,1842027226129039394),(757,3023169),(758,3514655),(759,3547451),(760,16309174459),(761,5801279234161369998748403661799455),(762,8966171565502290649262),(763,2974049),(765,3449113),(766,3514649),(767,3547417),(768,8265145768141748690961),(770,3416349),(771,8265145700521380929553),(772,3547421),(773,3121439),(777,9298086840441269624910),(778,3547423),(780,1787984030600593442),(781,1805998429110075426),(782,215511930159158),(783,222108999925814),(784,103366643826827),(785,6125535304632931208008994249834530),(786,10883876259756947619846),(788,1067475172176052429),(790,124259243778183),(791,224308023181366),(792,19647258394225192691089440),(795,3547439),(796,34458075451054093767082002),(797,1094498968896454868),(798,8596691704486682026016),(802,3383611),(803,6752197464743073595422),(804,12282355862),(805,1059731987518848873676346228762),(806,594281949061048159196651315230),(809,80273610948675),(815,3547457),(816,896306371543924372040243961903),(817,37783101309056310537617437),(818,3219811),(819,12802603372845937917984),(820,14942313105852063088706),(821,15052993570294320398402),(824,932345738448478343),(825,1089933789570146351),(826,101167351906350),(827,7896048723000072126550),(828,34155991687204313848217632),(829,911196412064095052748571549750),(830,3383631),(833,129204361674891),(834,874059421176295198406792937531),(835,13826023471),(840,131955757547575),(841,2842911),(842,8855301932278463569979),(843,3514715),(844,7600761203478323535903),(845,7084207325725359611937),(848,10551974491763392094230),(850,3023201),(851,1089951383434608754),(853,16242098206),(854,1080949682677350433),(855,66497856824778177679360139),(856,309519165923766780676683456544),(857,8855364996965891448886),(860,8966135553199758000274),(861,34156139382775536758947882),(862,3416427),(863,123156980039759),(869,1957934),(871,8781650092566124880007),(872,1818670),(873,133603280773274),(877,4317051569790144544834),(878,708174245916458613843268861984),(879,26296350451642499535708185),(880,12765709898993713274909),(881,856730678146122925657738149979),(882,111526764432600378628030481),(883,1418702609883955260),(884,1292601819042373664),(885,11806208973589243494429),(886,999919526887243932),(888,3416445),(889,16175169712),(890,86445058993852977741291542),(893,3383659),(897,101167351931015),(912,1071980420332642505),(927,986406529854464205),(932,8264843959342521901081),(943,14430109903),(958,129207046365323),(964,11677589535),(966,19647258425742143007178777),(971,118211392790675),(974,4169432588349140631569),(975,1414224295265525786),(976,702630267856855070),(977,8929210534356919140466),(978,1103505068974784608),(979,129207314800838),(980,16980345020),(981,128105319366710),(983,9335065933272942395552),(1001,8966117539901095993546),(1025,1135039613222338736),(1046,133055269535772),(1064,601709588411321238805166506118),(1066,16241279040),(1071,10551947485558790660121),(1072,11585118260681968443421),(1073,12322934001327489499206),(1074,14832771266),(1075,1071978770998051017),(1076,3383583),(1077,2629919),(1078,73449401725068868234485894),(1079,14899593360),(1080,10551947470165694996502),(1081,869298644213702831),(1082,1292568830941724704),(1083,8264979067335235330075),(1084,133606435258566),(1085,3383599),(1086,1585320400517603359),(1087,2892063),(1088,1080943081916342302),(1089,130856783569091),(1090,71939757259224254481219755),(1091,11585361481450796834863),(1092,139104597278907),(1093,1414224295265525810),(1094,8781650092016235274438),(1095,9003105606939157643476),(1096,129205167055014),(1097,139104530170044),(1098,11806425149669892284448),(1099,869298094524981393),(1100,14020520860263969022012),(1101,8855491110951476633678),(1102,708163969013839111175342243872),(1103,113262181335098),(1104,1089933788496535585),(1105,139104530169917),(1106,309504657079788838461712367642),(1107,14020088509750529499165),(1108,123157516910679),(1109,279806791223248854758038175773),(1110,139104530088114),(1111,119857236893723),(1112,37782916796570231252451357),(1113,963850593868234838),(1114,29319845686869884500394006),(1115,3514721),(1116,968376736571383955),(1117,1445708812874547232),(1118,119857237680263),(1120,3383643),(1121,6936818046012461818031),(1122,596759038582105025218346549442),(1123,3416379),(1124,2580767),(1125,309519165923766794971609792538),(1126,102816686727334),(1127,864771402066083904),(1128,1008886590141939808),(1129,102816686727343),(1130,118211460325578),(1131,105563317608481),(1132,1139534415615557826),(1133,1139531116141191322),(1134,3579082717203525926944),(1136,122060556427459),(1137,2629943),(1138,1932097571825131551),(1139,1445708812069117983),(1140,117660630564928),(1141,16980516894),(1142,14362787870),(1143,819735405792378934),(1144,1089984371736076335),(1145,91281500304216125042147366),(1146,2892119),(1147,14315123807345938333762),(1148,122060220686486),(1149,500184299868763656465291255862),(1150,133055269830720),(1151,436899193714614294),(1152,139104530219186),(1153,133606502391978),(1154,1843407),(1156,3579028681705518579744),(1157,133605294006423),(1158,138554102481008),(1160,128107466850390),(1161,1932106369059119136),(1162,103916198355119),(1163,127556637876399),(1164,15973810371),(1165,1134992872366907451),(1166,8929061886975671803965),(1167,16309354680),(1168,15973507238),(1169,783706608773414958),(1170,927821796849270862),(1171,66196252509633430609363084),(1172,4612208489316584226848),(1173,1071959527463968907),(1175,8191340768109532520587),(1176,132507124703408),(1177,3481969),(1178,1135030266030686301),(1179,100949475383920686996774982),(1180,130853629116465),(1181,14056981996249688064074),(1182,12550873242),(1183,1139544860908814445),(1185,2028448957264014187361744988487686),(1186,247607956756593337525648572422),(1187,702640709861367836),(1188,1080977169931051089),(1189,19647258443765338347929626),(1190,6863008486290155315225),(1191,9335137999663878766797),(1192,139100771770522),(1194,130853629116459),(1195,13614206068893428342816),(1196,13577312604388730609711),(1198,56825306493165181198278796),(1199,16980476124),(1200,131955220676655),(1201,139102985756733),(1202,914332989407846546),(1204,1139544860908855483),(1205,122407096840666035289055259),(1206,85768417058849),(1207,109412398870107956040917039),(1208,14020088508102268911676),(1209,116009685147786),(1210,1094495120404332698),(1211,13577366650333239574576),(1212,14430101706),(1213,71939277612351491441025163),(1214,7084252354570109820987),(1215,999917328870465671),(1216,8191349782456284315798),(1217,1071953480082743435),(1218,113811198918822),(1219,15101165762),(1220,7084387452663326171179),(1221,8633918497494601515146),(1222,12953452704),(1223,12953477280),(1224,1008919579114192929),(1225,72842392754699580916334624),(1226,1094477526070509718),(1227,16376070249),(1228,1094477526070542490),(1230,116010826260627),(1231,16980345011),(1232,11584848044703789326362),(1233,1099011914909311159),(1234,1094477526070411414),(1235,133605831188693),(1236,819750799357165599),(1239,100065759387672),(1240,70729798237272470224715911),(1241,999919527894032538),(1242,10551929440923711389721),(1243,1094498968359362743),(1244,27808651491856696322809878),(1245,8302034753246612430993),(1246,130855911104678),(1247,1053958323832209555),(1248,70730351792736862400528588),(1249,11806479192865420607517),(1251,13356005721448725102666),(1253,940906974040069923420387262524),(1254,842270998598467723),(1255,104576031414278396255133725),(1256,130853696299143),(1257,10551803340134145040406),(1258,118211594543254),(1259,12765709902292852490266),(1260,70730240963633838814290058),(1262,3579082731498653351962),(1263,7707909931336695899347639442841678),(1264,16309305527),(1266,3579028655864109285398),(1267,13577312604388730871887),(1268,127558517186767),(1269,11806749426435853090841),(1270,8080601748622762098766),(1271,1089995918823514251),(1272,8633760831917237985303),(1273,113261911916591),(1274,563003284097728541),(1275,309517654397557380915957006361),(1276,1080977167783157791),(1278,4169450606599229636688),(1279,113261912186927),(1280,18777373921608059924081185397051629602),(1281,29319808793396580555415574),(1282,109413756493959),(1283,111225344855148633803726895),(1284,309514329630138468605683433504),(1285,1008926176184057889),(1286,1562802403186180128),(1287,119861130215514),(1288,10551929453568162258970),(1289,999917328870203415),(1290,1925342),(1291,589330189051624733917656432778),(1292,122105197422657603369189401),(1293,1080980472493310064),(1294,71939646574251814482936002),(1295,1071978770997059659),(1296,1071980970021085319),(1297,139104530301148),(1298,1855536378965262368),(1299,30908242657111673064529238687224348704),(1300,702640712008851484),(1301,1032515439619671655611281924127),(1302,16309174455),(1303,927825089276403736),(1304,12765561280205473407007),(1305,8191340772507713495179),(1306,129207314809039),(1307,9335151509363584729282),(1308,16175169744),(1309,96718234826095207838384153),(1310,101167352135815),(1311,911196411325873973292039536657),(1313,34156139261156903793066016),(1315,4827792908710909829262290019557514),(1316,12765561280206010277919),(1317,1818831),(1318,139103993299149),(1319,1974494),(1320,14020088505352482938909),(1321,123709420126232),(1322,4612172457219889520669),(1323,309519165813032273038830600224),(1324,104576695564619044209549341),(1325,3579082717203525926941),(1326,119861130453143),(1327,1085496717980852429),(1329,27808651527885493341773846),(1330,15089945614032249954338),(1331,1085480772847411344),(1332,1013431975707648145),(1334,2170445636063934492872013892542489),(1335,1441249191900184608),(1336,1080992561818869790),(1337,1139532215182966941),(1338,9335147000265929572564),(1339,8966117539350199099539),(1340,134156727763133),(1341,11806353092076122865689),(1342,14020088509751939129436),(1343,1139544862251368641),(1344,111230178284951948858630252),(1345,100617260572822),(1346,8892402627796627103889),(1347,138552827887740),(1348,133606502392010),(1350,309514329630138465305336471574),(1352,14898815007),(1353,1085496717980950733),(1354,15973703895),(1355,16980345019),(1356,1085473625417711761),(1357,1080943078694838302),(1358,1099011915781652647),(1359,1053965470992777249),(1360,4612208489316651335712),(1362,132505581248717),(1363,1085480772847411374),(1364,106115490046112),(1365,3579082717203458818077),(1366,12550750362),(1367,133054732099662),(1368,14832722120),(1369,73148203431966121018425546),(1371,1094477526137757862),(1373,1441253589946695712),(1374,1445717610041507888),(1375,262473513171289620815049670666),(1376,106115490046128),(1377,1139544862318362829),(1378,12282282134),(1380,102816619405466),(1381,163425616307353245215308726278),(1382,16376463417),(1383,8966167082795464835284),(1384,14430077122),(1385,122407096840658888262115334),(1386,8781695138458473447618),(1387,13691797657),(1388,3579078213603831447581),(1390,12953297049),(1391,819734302320672799),(1392,106114684551321),(1393,12953321629),(1394,11806479192865622130720),(1395,11806479192865622065184),(1396,16980443319),(1397,16980344989),(1398,16309305533),(1399,16309305557),(1400,1139513521471725722),(1402,1071984819653968047),(1403,132502896590993),(1404,1058449279075868826),(1405,16309379285),(1406,119861130453138),(1408,15973671119),(1409,8781704123664878059658),(1410,1085498363825406097),(1411,589330189051624733917589323914),(1412,3579082731498653696032),(1413,11806208973588706623517),(1414,1292601819041890333),(1415,14056981969858187427872),(1416,8966176083396844421314),(1417,16309305531),(1418,15101190319),(1419,954876934147858626),(1420,279807093454708262015361998880),(1422,1094498968963571890),(1423,133605831172311),(1424,101167352111254),(1426,11806208973588706598929),(1428,67707557569739948162424879),(1429,124259244040358),(1431,76473561110659443088392348),(1432,9003020029747459407968),(1434,1071984269093101734),(1436,132507124908198),(1438,104576695564622343550132250),(1439,102266795909178),(1440,13825605679),(1442,13577312602188029493265),(1443,123151745409071),(1444,1013423729169260689),(1445,13825851536),(1446,7600923311624432263215),(1447,927843788289327131),(1450,1585335794820972573),(1451,554652147894093435380278149152),(1453,113262583087151),(1454,11812593799),(1456,1071957328373563527),(1457,824256600088977543),(1458,133605830893746),(1459,1094505567106941094),(1461,9298140877039728304144),(1463,1135026959375114270),(1465,27381350499),(1466,12322906976431257542726),(1467,9298239962829606625341),(1469,139104530301116),(1470,122059683872966),(1472,8781708649256550097071),(1473,1058448728514551943),(1476,1013426478418247825),(1477,1071953480082710663),(1478,100066027823132),(1480,12987016787981905813536),(1481,16980476091),(1482,12214755358),(1483,16241836062),(1484,16980443356),(1488,12765628834750780792858),(1489,8191345281055680061597),(1490,155186539079191546771280519075977541050402),(1492,13355929156955920621615),(1493,113262180384815),(1494,134156727967970),(1495,1990891),(1496,16980533483),(1497,9298240007917839073450),(1498,981896331680506002),(1499,16979460126),(1500,106115154460838),(1501,134702523932838),(1502,12282355882),(1503,1818799),(1504,927841588460568607),(1505,1585329197751590944),(1506,1013431426891833538),(1507,123159665287320),(1508,14631461015),(1509,139101174431920),(1510,139101174423728),(1511,9298086833846011830353),(1512,7600761199081552486428),(1513,8781704123664945242247),(1516,13356005721448725102634),(1517,869283245211238416),(1519,15570804920),(1522,128658095661235),(1523,133603012305062),(1524,101167352135855),(1525,133603012305071),(1527,13355924648408021327914),(1528,15101288623),(1530,1585335794821455904),(1532,309519165923789313519502458912),(1533,1012654900665982928595003260938),(1535,842273747042017419),(1536,129758144315562),(1538,1094477526137757831),(1540,29319808824921777947009053),(1542,123705192759430),(1544,968375087236792467),(1545,106114617442449),(1546,14362239006),(1547,16308322334),(1548,7651278878),(1549,16376463553),(1550,139100771729562),(1551,927843781712404511),(1554,101167352037523),(1555,16376537272),(1558,139104530268344),(1560,16980517057),(1562,132506319241390),(1566,8633913996085943459883),(1567,85768014356507),(1569,963872585039691799),(1572,117661569540174),(1573,133055269945422),(1576,139104530219195),(1577,1008919572671488031),(1578,123159127523375),(1579,11806425149670160719904),(1580,11806208974138932191257),(1584,16242098231),(1586,1990851),(1587,1099011913835569335),(1591,123315045737123898500644930),(1592,828762947891437703),(1593,1585329197751541792),(1595,117661569302575),(1599,129207851728951),(1600,8966117539901095764115),(1603,8781704123664877830279),(1605,8043708243427744768027),(1609,8302034738949739716753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a0d5c1ab0819 0x1f1c001824984ce 0x4244a8426f878e 0x11f423f885b0eb2) (w 0x6743d186a7107e 0x56c42382630522 0x4261e387c70006 0x2c405c84031285)) (q (w 0x9ec39b80dd01be 0x6bc2a788330212 0x6b40d181e70076 0x1f1c3c88811109a) (w 0xe643398003078e 0xe7c41283a50752 0x133c32c85fb037a 0x215c44a865d116e))) (q (q (w 0x21540df87ad011a 0x68201dc15b108e 0x144435a82fb08f2 0xea4408884d0076) (w 0x6f41cf8825074a 0x197445b84cf0536 0x1eb40468857112a 0x56c4238855037e)) (q (w 0x16fc2e8885a8077 0x2c623b829b0a62 0x133c058803b0ad1 0x9bc44a865d116e) (w 0x6fc3d6867310aa 0x23442b815b108e 0x2c612482d08077 0x215401d86d70cbe)))) (q (q (q (w 0x6fc3d686730006 0xf1c3e3808d10ae 0x21ec32a80b08077 0x21541e387c70076) (w 0x6fc3d686730006 0x173a01dc08d10ae 0xf1c3e3825f047a 0x1f1c13a80b18006)) (q (w 0xa8442d829b078e 0x11dc42a803b0fbe 0x37e29186228173 0x1b1439b826d0c31) (w 0x15a4539821b08a2 0x99c0d580df0162 0x197c31b893305a2 0x2e426786a90d46))) (q (q (w 0x2474150829d10b6 0x204c14d803b0fbe 0x21541e38791109a 0xea40df87ad0ce6) (w 0x56c42381bd074a 0x20fa01dc08d10ae 0xdb4600847906b2 0x14c442988110b7a)) (q (w 0x20fc1ac8c008163 0x14c4058885b061a 0x19cc42a815b108e 0x214c0d7808d10ae) (w 0x2c60df87ad036a 0x20fc1868ae910b5 0x2c42b4850d146a 0xf1c3e381b510a6))))) (q (q (q (q (w 0x6fc3d6867310aa 0xe7c41283a90732 0x215c0ad8847037a 0xe410f40b1811a) (w 0x2c414682890c62 0x23741e387911022 0x1914339815b108e 0x315c32d89330caa)) (q (w 0x1eb4046885710aa 0x5c31240b1837e 0x18c40ca80390116 0x6340d8828d0512) (w 0xf1c3c888110162 0x1954322887b0ce6 0x23442b885518ae 0x14da00bc1bf0f5a))) (q (q (w 0x19cc00186310322 0x1eb4046885710aa 0xe1e387c7037e 0x26d43ac80eb15e1) (w 0x1cdc3bc883f10be 0x131400e84c31066 0xe60df815b1496 0x106414c809b0d4d)) (q (w 0x130c0868ba312f6 0x27d423e8759107e 0xc0d7803910b6 0x11dc43480170fbe) (w 0xec62b88dd0caa 0xe641cf88250aba 0x21540ad8847037a 0x1eb404688570ce6)))) (q (q (q (w 0x21409f4003837e 0xa00bc0af01b6 0x56c42388551142 0xe60e785e88007) (w 0xb3c503829b127d 0x1aa4351865f1266 0xee1cf81fd09a6 0x1492042c2ab18ad)) (q (w 0x2d84068408d83d2 0x43c04a84748137 0x2e606688ce8163 0x142a084c29b1131) (w 0x1343f6415b8332 0x65608784c6831b 0x12ec1b085490a5d 0xf6459841a1897e))) (q (q (w 0x130c2f041a387a2 0x6f654b8176835b 0x24620dfc69308bd 0x224a0f4c5130aa2) (w 0x246450e421f8572 0x27437a87d48493 0x9be0a6878c813b 0x6862728aed0341)) (q (w 0xa4625f84bd1895 0x12f440c827907a5 0x224c4134299897e 0xab61668ae50536) (w 0x26d43dc827b0e55 0x12b43a542b99422 0x2b94156829f104e 0xae44348655059a)))))) (q (q (q (q (q (w 0x9ec1e942b984ce 0x1f9c15c814d0e56 0x40425e88190532 0x12fc40d876b0fa2) (w 0x277a14cc2910976 0x209c34c85f30c16 0x223c15e82bb09ca 0x168426d844505b2)) (q (w 0x1dac25e88190976 0x35414c8291097e 0x35625f844f0e56 0x209c27282a11395) (w 0x16ec6168ad50b32 0x2f9c3dc42b98ff6 0xab4447826b09ea 0xae42d084d5088a))) (q (q (w 0x183443486f10caa 0x20642eb814d136a 0x1dac3e88101097a 0xa6414884bb1036) (w 0x35625f80d50fce 0x12fc06a844f0e55 0xa460a689b481ab 0x20642d882750f71)) (q (w 0x214214cc4bf097a 0x97c2e980d10122 0xd742c48c0517d2 0x2b542d6882507a6) (w 0xa642dd844f0896 0x12f440c87fb0bae 0x2ada156c0d5097e 0xab42d887b909ea)))) (q (q (q (w 0x12fc25e881901aa 0x12ec2228ace81ab 0x2abc15680d5097a 0xa6425f84bd1032) (w 0xa6620d813e81ab 0x7b62eb81ed0f11 0xb5a156c24714f1 0x6215cc2af1186)) (q (w 0xbee03782f78332 0x1fa20cdc19b1121 0x1541ed42ff8682 0x20aa1a0c07f0623) (w 0x294c415421d843a 0x1db43a681490286 0xabc01f404f809e 0x13e0a0804f007f))) (q (q (w 0x167c1ed42ff85fe 0xad4097435d89aa 0x14e43ff835c86db 0x53439688b3014a) (w 0x1d3402787e90eda 0xdb2052c14105fe 0xbfc3a680510282 0x294053804f02ee)) (q (w 0x53439682ff0e9a 0x29602787e90eda 0x2e24052802b004d 0x1db40a6872d0152) (w 0xbfc3a6804f0fd2 0x1d343ff83110ffe 0x1db40a6872d05fe 0x1cb41ae804f0fd2))))) (q (q (q (q (w 0x1ffc3b68539029a 0x1d3402787e90282 0x136429c402785fe 0xd0402787e90eda) (w 0x1cb401581410ffe 0x19dc3f4876d029a 0x5dc17f874d004e 0x13c3f4821d009e)) (q (w 0x54456e87e8804f 0xae013870f0eda 0xac3a681450ed9 0x1db2015c0270e1e) (w 0x1c3c015872d0296 0x16c43e14027804e 0x8fc5ef402b905e 0x17c404c8010809f))) (q (q (w 0xb4412881e6814b 0x6a054c65f0c6e 0x3ac3a686d3056a 0x1954434813f0a1e) (w 0x2ec507826b05a2 0x176400e84c30e5a 0x1bc40c89050aba 0x6c3dd8c61004e)) (q (w 0x20ba0a2c76d03c2 0x87c3a640e981d2 0x11dc23e847f106a 0xb3c14d86d2843b) (w 0x94601384ce843f 0xb4410f82530801 0x1aa417fc65f0c2a 0x3184013801b04a2)))) (q (q (q (w 0x946415876d0f76 0x99c0868c2d0ae9 0x144c5df82d1043e 0xa04616854a843f) (w 0x1c3c57b820f0382 0x6c09f805f0176 0x157c3dd8c61004e 0x15d2188c5130eda)) (q (w 0xc4407581bd0b96 0x9c10f865510d2 0x130c40c8477058a 0x20ac128821d1052) (w 0x6c0a28019177e 0x1b520dec7bb18c2 0x25dc074421f91ca 0x15ac2988a23150e))) (q (q (w 0x130c40c839f08ee 0x6c5df821d1052 0xe7c10f87bb18c2 0x130c40c81bd1062) (w 0x1db4128821d1052 0x51400c8bbf1056 0x6f63dd8c610036 0x14c42998b931069)) (q (w 0x244417f86d70ad2 0x87663080270a1a 0x13c10fc23515f9 0xac10e85f10b42) (w 0x2efc25d876d0342 0x31840a28019037a 0x247a0a2c01b0f76 0x11a457e41a184fe))))))) (q (q (q (q (q (q (w 0x2efc36985f10132 0x49c05541bd855e 0xb644df8407052a 0x17c42d0822b0496) (w 0x146415781bd04fe 0x1fa400d87bb18c2 0x7422940ab828a 0x318405580e8824f)) (q (w 0x42055c01b0f76 0x8ac02782350c42 0x7cc3ff89d10b42 0x1eec630855f0156) (w 0x2bd458940e98036 0x6c3dd8c6101d2 0x3a62af80ab03e6 0x8ac488804f0269))) (q (q (w 0x6f615781d6828b 0x31fc0a281fd0fd2 0x7cc07480191626 0x1eec00d8c610156) (w 0x26423483f08037 0x2bb414a85970816 0x11f45c840ab8456 0xe541a78b1681d3)) (q (w 0x11720a2c3bb0726 0x2641f841d788fe 0x1eca04cc40908ca 0x3dc0eb421d8cf6) (w 0x4c0ea894483af 0x3741688017034e 0xe541998ab0834f 0x2594237424b8726)))) (q (q (q (w 0x1574390425188da 0xbfe0a386ea858b 0x2ada0d3c1a70599 0x4043ee43118332) (w 0x3943f64341907a 0x79e0fe81e681cb 0xae21aec8c910c1 0x238c57242b984e2)) (q (w 0xdfe2f58a0686db 0x2c08789bf08e9 0xdfe1bf8c56821f 0x1aaa1c8c55b1701) (w 0x53407243b580de 0x39646b87310ee2 0x9121e3c5ad0005 0x7f44bb43cd8b5a))) (q (q (w 0xf66534898687ab 0x25621edc5511671 0xfc63f688450b46 0x49c19d830508d5) (w 0x162c1f843fb8b6a 0xcd4218850a87e3 0x2ddc16744018bae 0x2d3441144038fe6)) (q (w 0x102e5b787708813 0xe8e4a483a31089 0x248a20dc9ef1655 0x188404988d1006e) (w 0xabc1118a3d04be 0xf2218c2710572 0x11ae2eb8a951602 0x269c2c78461111d))))) (q (q (q (q (w 0xe642bb82da895b 0x9c448a45118bae 0x149643886068a47 0x20dc0808955051d) (w 0x149430688c70c02 0x2c8410c80ad0ee2 0x504389819917d2 0x148c56082d90416)) (q (w 0x10c43eb85d704e2 0xb7443982d88a47 0x14961388b2085bb 0x28fc38340e381c6) (w 0x17bc499828f0fa2 0x3ac26986a90d46 0x15c04681371292 0x145c2298305079e))) (q (q (w 0x6bc48b850d0676 0x3442e9809b0042 0x309443985230862 0x8f410c820d03e6) (w 0x5fc5f482270476 0x82c0a0852501c6 0x9c40cc85d706c6 0x9c416e85250852)) (q (w 0x169c464810680af 0x20ac3a88771106e 0x1dc2046c7d70e62 0x9c4241409b806e) (w 0x15c00c803700ae 0x3cc14c86e081c7 0x29c214cc8c110d2 0x1bc42e38299175e)))) (q (q (q (w 0x12141e386550cae 0x11141e4857285bb 0x154428987710a62 0xaac16e89930b8e) (w 0xa6437887650ed2 0xb7624286550cae 0x6dc3bb85511005 0xf1c20b88ed175e)) (q (w 0x1dfa1e7c2cf03e6 0x1b6430d878f036e 0x13bc2cc859b184e 0x229c2e381dd080a) (w 0x180c37781250246 0x16c41e780f30532 0x99c24285bd0b5a 0x270c15582cf034a))) (q (q (w 0x268c2ca87ca879f 0x2a2427281af067e 0xa406e44839206 0x99c13d8727016e) (w 0x1fc429987f3184e 0x1b6c36c861b0906 0x101429885990b36 0x171c2e281dd06e2)) (q (w 0x1e0c24281250246 0xa607987ef0fc6 0xe1c1fe88bd0149 0xa414d82a50f96) (w 0xa642fc86030dde 0xf3c3d987e50eca 0xf1c2d8811d05ba 0x2ada014c4550b5a)))))) (q (q (q (q (q (w 0x6aa052c19904ea 0xc1450b411d8656 0x168410f85f0824b 0x16c420b8741056a) (w 0x26720eec3c708aa 0x268c4db86b90486 0x2941e3421f8462 0xb7627283c68533)) (q (w 0xb7409a890b0795 0x87c1e382310532 0x11541e3841703ba 0x13d448f41358052) (w 0x9d45f341dd84ea 0x16c43d883c703ba 0x9d42554299826a 0x89c2d0857085bb))) (q (q (w 0x4d43d8829904ea 0x4d622a83c70b62 0xd2a14cc1e9101d 0xd8c3e287ab185a) (w 0x7d400c855f0532 0x114a0fac1f30406 0xa1c20889310792 0x159a14cc551184e)) (q (w 0xe5a192c325064e 0x15645544327911a 0xd761ae89d28697 0x21ba1b8c17b0a7d) (w 0x10f462543c9977e 0xd2c02784f513c2 0x20741e4817b1552 0x2efc00c80371496)))) (q (q (q (w 0x864056835c8793 0xf2e13c8bb904c6 0x26321e7c5a914fd 0xf2407183c909b6) (w 0x10141068aa6880b 0x38e1e480e3097e 0xd7453182190345 0x20dc3a889350286)) (q (w 0x12220d1c849016e 0x173a138c2710576 0x68c15e8b2f081e 0x13143b8882b04e2) (w 0x207439887a50986 0x6400e80370fae 0xf2407180d500ae 0x68a138c4310347))) (q (q (w 0x35415142b98572 0x16c0bd82b90032 0x16e07181a304e2 0x4427482ed136d) (w 0x17620d1c09301c7 0x2d94118826509fa 0x1562132c23104be 0x17641188247153a)) (q (w 0x53443a829084e3 0x1dac395881903fa 0x642ae88230fce 0x31c0668267177e) (w 0xff407581a3180a 0x17641328271070e 0x15e2132c05b149e 0x2c4ec4271841e))))) (q (q (q (q (w 0x2c741f484fe8547 0x12ec5f4801c8573 0xf260638646870f 0x163a202c4c10fa5) (w 0xedc16244318b3a 0xede26083ea858b 0x12921f5c46b0959 0x50c2d34483860a)) (q (w 0x68e1fe81a2890b 0xfca1fec4c312f5 0x2c05843f38986 0x122635686dc8163) (w 0x2752252c187157d 0x74c10d426184c2 0x2ce0a680b28437 0x2732130c31904c1))) (q (q (w 0xdf45bd44ab8222 0x145c15b83070b9e 0xce41c944ad8b3a 0x1bc04d433990ce) (w 0x157c24a409b8032 0x16c1c282270506 0xe4e13c82631772 0x6421e83b500b5)) (q (w 0xd2c27a89e10332 0x1b421a5caa9009e 0x16c1a5806109b6 0x12560cc8b4a876b) (w 0x1c1c38d8bdb0796 0x16c1c283b50dfe 0x5cc0bd81410992 0x125446641738696)))) (q (q (q (w 0xd2c0bd827902e6 0x8520b9c05b070a 0x28521a5c17306e2 0x66429f839309b6) (w 0x5cc5e681730696 0x26e02d809b02e7 0xde01b8b4700b5 0x26c0b98057177d)) (q (w 0x20dc3728b4480af 0x1f5c38987310ee2 0x155402b409b908a 0x2a6201bc0370032) (w 0xe14533417382f6 0xdc13c817300b6 0x1544098403780ae 0x15c618803703d2))) (q (q (w 0x1d24398403784f2 0x2e445db40578772 0x27ac616405b8ee2 0x279c4b4850d0eca) (w 0x23ac34287770ec6 0x288c44985310536 0x197c39d847f0b3a 0x16c35189330d52)) (q (w 0x1dc439d847f0ed6 0x319c3b1405b8ede 0x24a42cc86850842 0x12f43b8847f17ea) (w 0x1d9415584c10ede 0x16c3bd873b006e 0x1dc426283b908d6 0x5ce38f84c1097a)))))))) (q (q (q (q (q (q (q (w 0x9e61e885f10ec5 0x23041a1845903ae 0x2fd41e0869d0eea 0x11fc02d877b02e6) (w 0x1dbc3b8873b0772 0x1304262876b0e3e 0x1f0a02dc46b097a 0x5ce4e788ff13e2)) (q (w 0x643f5820b0379 0x1ac059809d0e22 0x2d402f806f00ca 0x5cc400872f0f7a) (w 0x1a7446086a90c2a 0x264c0a940b3899e 0x1a7c37887eb0556 0x35c09141538982))) (q (q (w 0x1fc4155850501af 0x273c07988ff0e66 0x15ec059803702a6 0x1aa430484c10bae) (w 0x15c267869d1182 0xab2059c4bd00b6 0x1b8c22d889307a2 0x48e34e88c101e6)) (q (w 0x2b442868ac30651 0xa6c53d8267185a 0x1fac51188930a62 0xdc09188410e5e) (w 0x16c23584c1098a 0x24cc354865f0a02 0x25a43f541238d46 0x2d414d809d18b2)))) (q (q (q (w 0x210439787bd1126 0x1304059812302e6 0x1aa430a865f08d6 0x15c267869d1182) (w 0x2b2a059c4bd00b6 0x146c0e9806f00d6 0xf442c784e117de 0x28c458480fb01fe)) (q (w 0x1d543a783431742 0x230426080b30e8e 0x15c267869d0df6 0x187a059c4bd00b6) (w 0x5405783490bca 0x143c07988ff08ba 0x206c3c3872b0e96 0x105c05988210ff2))) (q (q (w 0x185426084c50af6 0x133c34e88c10d52 0x5625e805b00ae 0x240c28a899f1765) (w 0x18b443c80110386 0xfb421683e30b22 0x175c23584f709ca 0x2d43de40b38a02)) (q (w 0x10409c41238e5e 0x1d92020c11b022e 0x1dbc3b1877b1412 0x206c08087d0822f) (w 0x17c5b5411b8ed6 0x5ce35f881c82a7 0x1bf438a8a6d0e0d 0x54c0dec05f0e0a))))) (q (q (q (q (w 0x74e1298ae482a7 0x1d9438f826b13ed 0x1d843bd840b0ec6 0xca63bd8a710ee2) (w 0x1cac1a4c2a104dd 0x1ee408d87d10fce 0x1ddc10487008697 0x45e08b87650413)) (q (w 0x6a21b8c47d104d 0x164a0d4c46b133e 0xed62d083938842 0x26a1e5c3490fd9) (w 0x1cc405a850d0a26 0x1d440b787bf0ee2 0xb640f9814106ba 0x1cc405a83cb0b1a))) (q (q (w 0x1efc22185bb0202 0x89c11b82390fae 0x21241da82190456 0x20dc40e85a10352) (w 0x12f426084c50ee2 0x1c6c0b7875a8137 0xb6405a805f11fe 0x108422182ad0e72)) (q (w 0x1dec42087c9104e 0x130426281a904fe 0x144c10a435d8136 0x102c02d834502de) (w 0xb5c0d0850d0b7a 0x108415682d90282 0x12f404d835d04fe 0x15bc411405b8982)))) (q (q (q (w 0x5bc0de83a31136 0x24cc61384f7002a 0x143423e8bf50d46 0xb640a085f10342) (w 0x108415682d703e6 0x26c1ae85a104fe 0x16e02d84c5097a 0x20f441d85330625)) (q (w 0x16c40d8c2709ee 0xb640a081a10a1a 0x168413f8421055a 0x1314260809b06ba) (w 0xabc11a811480b7 0x110c02d41bd8456 0x5421084f680b7 0x24d42d084430136))) (q (q (w 0x5625e84c10352 0x246c3a182ab0fc1 0x151c1c18ad08353 0x260c5da820f00f6) (w 0x54c0288139026e 0xbc04d84c10bae 0x8ec115846b002a 0x8f4280822d0472)) (q (w 0x9620a9c06f0032 0x21043ea826b06da 0x1ef43f5872f0246 0x54c643801084b3) (w 0xbc26085d704b2 0x8ac10c846b002a 0x640598501045a 0x110c11e805b00de)))))) (q (q (q (q (q (w 0x175c0a98b0284b3 0x2cc12c81910456 0x110c11e806f0032 0x20f406086788167) (w 0x143413581e508e6 0x1fac22185bb0e5e 0x9640c880b30f7a 0x26c26084c50bae)) (q (w 0x26e11b823d00b6 0x131441384430695 0x54017805b0982 0x4ca059c22b08d6) (w 0x26c05940418082 0x8e411680410282 0x11ac00a822b0476 0xf0419440418982))) (q (q (w 0x10422185bb0a26 0x130411e822b046e 0x54017805b097a 0xdc440d401588d6) (w 0x168400a83928083 0x16e30a809c802b 0x5600a84211459 0x15b42b4839f0595)) (q (w 0x58c56e815c8137 0x2ce1ad892e813b 0x2acc600854315a1 0x11b42388407008e) (w 0x71c600415386be 0x127c0a983550a86 0x82c13f8bca82a7 0x103c43288c482c7)))) (q (q (q (w 0x5dc01b801a838f 0x7960fe801882ef 0x8b63f9839f0fcd 0x2eb212cc39f0fb9) (w 0x7642f143298b42 0xb3c16681a50b8e 0xd42268ab083b3 0x10d21a2c4bf1692)) (q (w 0x21941ca434b94d2 0x543b4855d0632 0xd745e2803c86bb 0x9e40be435d8ed2) (w 0xd0c29982ab14aa 0x129c3b7877b0e76 0x11dc3b4849311b2 0x305c22580370eca))) (q (q (w 0x21c1a280bc82fb 0x1cec32680290032 0x2364253876f0ef6 0x35413282c50926) (w 0xdc3b2817d0ed6 0xd743b688ed175e 0xb74043c7770ed2 0x5f421e86aa82fb)) (q (w 0x1da428981c682fb 0x5f45cb80870aa2 0x5f6349885e810f 0x8ac16a85630525) (w 0x24c08a41c7856e 0x12f41e381768127 0x3cc61f8742822b 0x23b2073c0e70faa))))) (q (q (q (q (w 0x213431c40f3806e 0x3444b98083115a 0x174c10c8a3d04ba 0x192c1678107039e) (w 0x231c2f6829f0dbe 0x26d443486550c1a 0x13d42ac408382ee 0x41e4498c2d14ea)) (q (w 0x135425d84bd0fbe 0x41c3ac4279888a 0x39c26a82790106 0x1114136826b017a) (w 0x20e13384bd0976 0xe040f980810439 0x261c28682cf129e 0x30b414f84d909b6))) (q (q (w 0x1d043d887b71446 0x135425f85d70f8e 0x19543088933017a 0x242c325410790d2) (w 0x20c3a7883f053e 0x99c135810704f2 0x12f40bb89b50bda 0x20e05e84bb01ce)) (q (w 0xb3414d88931239 0x21a432a84d50106 0x39c25e8177136a 0x5dc2d680bd0976) (w 0x16b40bb4083897a 0x1562083c4bd01cf 0x7764498aed03ba 0x20c08387f511d2)))) (q (q (q (w 0x1c8a041c4bd09aa 0xf1c0bb85b103ba 0x12f40bb84d50106 0x1d2c14f87e68107) (w 0x8760da8820820f 0x6da041c44f0105 0x30c5e04279853e 0x1aac0ee88ec8527)) (q (w 0x20e25e84d50106 0xf1c04184d503bd 0xba041c4bd02ee 0x20e041811509aa) (w 0x2a5a08ac5b115bd 0x1d5a041c08309aa 0x15aa0a3c777028e 0x23340bb41dd83fa))) (q (q (w 0x9ec38141df878e 0xd164ba803c858b 0xa1a1aec015149d 0x47a1afc6f306f6) (w 0x155c5b3411f865a 0xdb62268492865b 0x167456b89870675 0x1c5c0a8877686e3)) (q (w 0x9ec63843818fe6 0x2bec29d83068727 0xf062ae83f8876b 0x645c581f30f39) (w 0x157425f818d0fda 0xf0428987f30a1a 0x52c01285d9006e 0x157416287270066))))))) (q (q (q (q (q (q (w 0xdc38483c10a2e 0x14842fb84d2804b 0xcfc0da87ed01ca 0x2c0c00c8399077e) (w 0x99420c83970f96 0x157428584e1070a 0x67419687f10ce2 0x2c0a019c037063a)) (q (w 0x12fc0c68019014a 0xcb43b280250066 0x23f42ae819d063a 0x267a012c037119e) (w 0x392019c25d0676 0x40422f40a5806e 0xf8e2ae83e6877f 0x6741f3c2751199))) (q (q (w 0x6a446e808c87db 0x1e4097408d926a 0x149c1f1407980f6 0xdc10b8079071e) (w 0x15642b081ef130a 0x9d412e823b140a 0xcec1ee4079832e 0x156401b8079160a)) (q (w 0x10c12e823b047a 0x15845818a050f4e 0xfb40028275032e 0x7bc0f98025011a) (w 0x97410c8007014a 0x2c0c13a8a050f4e 0x140cb856107da 0x9d412e823d0066)))) (q (q (q (w 0xce0cb8393032e 0x1ddc1a082910e69 0x1ee28983c080f3 0x130c1b28305024d) (w 0x72c1cc8419071e 0xf0428b832d0a1a 0x940fe819d063a 0xcc00c8005000e)) (q (w 0x228c0cf408d8992 0x39424685ed08ee 0xb14422801900f2 0x1c01280370066) (w 0x5dc1e387dd000a 0x1ec1f68341107a 0xe341bb8a1a8067 0x12fc2418a370232))) (q (q (w 0x1574004859d0066 0xc74196807b0a2e 0xfb40bb83c7033a 0x157419340338782) (w 0x12fc50b84bf063a 0x1e618e855d000a 0xb1442280e50a81 0xdc019885900f2)) (q (w 0xf1c0ce831d065a 0x20f41f687dd02ee 0xce03d877700f6 0x14294826107e9) (w 0x114a03cc3e3033a 0x157400282c5024a 0x1e41e08517063a 0xec420c411988ae))))) (q (q (q (q (w 0x67419680090232 0x2340194119863a 0x1e425f8703014a 0xf042dc811908ae) (w 0x2ca452b88488067 0xe6401987d7108a 0xfec1828365071e 0x2c0c05284530032)) (q (w 0x16e408c84bf0e06 0x143428b855d0012 0x1e401283ed0782 0x14003807b08ae) (w 0xf1c18e819d065a 0x115c03c83ed02ee 0x2b944358870804b 0x1e600289b08067))) (q (q (w 0x285203dc1fd0395 0xc2d8801b002a 0x1762046c24d0b5e 0xd7c56840a5802a) (w 0xa092c1e90233 0x16c400d85af06ba 0xa840394127849a 0x95c12988a480e7)) (q (w 0x4be150807310e2 0x16420e5c0b513c9 0x21c20f4c59d0472 0x7a44494239816a) (w 0x56e2af815a83d3 0x7060e0855b1765 0x261a11ec4bb0039 0xdc5ad42579376)))) (q (q (q (w 0xa4613a8be884c3 0xa42196c03711f9 0x2e4562435d844e 0xdc5de81c3044a) (w 0xd7419682910332 0x56a05cc0370f32 0x2cac47e42258506 0x66405c84e7044a)) (q (w 0x66456280370f32 0x1e6205cc0370f32 0x2e605c803706ba 0xa5a112c55d1669) (w 0xcfc0d784710212 0x42629989c70a3a 0x2c42141c21917d1 0x23da148c4e51526))) (q (q (w 0x1cc214bc47908f6 0x128456841c98392 0xd965158002865b 0xe3617782eb0721) (w 0xcf213ec03704f9 0x9f613e8c310566 0x144c61a81a109cd 0x165c001433d806e)) (q (w 0xb5616a80028723 0xc48084f11859 0x1ebc1d782568727 0x29fa1d7c08302f6) (w 0xf451143b18b4a 0xf1e2d8801a8783 0x4b41eec44f0179 0x1fac01487f687c7)))))) (q (q (q (q (q (w 0x543f484bb0106 0x6360c680b887eb 0xf8c1fa83f991d2 0x20621fac0150e8a) (w 0x209c40d874b0052 0x1bc1ae801887f7 0x1dbc014877a86bb 0x541f1873b0eda)) (q (w 0xfea207c0830976 0x20c25f83e306ba 0xfee20784bb002a 0x2a1c50780290e81) (w 0x20c1fd801b0b62 0xa600a83e30976 0xfe21fdc1c90e4d 0x541fdc3fb02ca))) (q (q (w 0x50457183b8881f 0xfec264801d0843 0xfee2648015003a 0x103e21084c9081d) (w 0x2b84105830b0ec1 0x9c2d88141006e 0x9c2d881b28617 0xfec207830b07f2)) (q (w 0x2faa185c0150992 0x103c1fd830b04f6 0xfe61058ae08617 0xdc1fdc5ad0035) (w 0x1c040a686fc881f 0x5840a8871e885b 0xa841454151885a 0x5240c041618202)))) (q (q (q (w 0x4e411d8592885b 0xfa40b780550576 0x133c40d874b08ee 0x1daa15dcbf516aa) (w 0xaea226c72b029e 0x26c41386d5116e 0x20742268baf0762 0x10f456882151046)) (q (w 0x6842218c270a1a 0x16c400d827f0b42 0xdc0f087fb0f72 0x25bc3ba42bb83e6) (w 0x2c7c2f884e11756 0x2ebc264840b07d2 0x22dc26688ed0ef6 0x26c36686d50df6))) (q (q (w 0x14340378037073e 0x7cc3bb81a1175e 0xec2226c2bb00de 0x684289844d175e) (w 0x23b421e8770889b 0xaec0378037089a 0xaec47880028577 0x16bc3dc42bb806e)) (q (w 0xfa61f48002889b 0xa113c2270005 0x1684001422b8456 0x116e2d2800288b3) (w 0xa22ec58f0005 0x1394001446b8b26 0x11ce2bd84e688db 0xfda1f2c3e50005))))) (q (q (q (q (w 0xfbc00143f78af6 0x8c6118800287df 0xa23dca230005 0x161c0014483932a) (w 0x129e4478002892b 0xa266ca770005 0x2c7c00144e595de 0x8d611a800289cf)) (q (w 0xa277c9010005 0x2adc00144f7980a 0x143e5bd800289ff 0xa28acc650005) (w 0x17c4001451d985a 0xd1e1a380028a47 0xa18bc3170005 0x224c001452598a2))) (q (q (w 0x135e26b80028a4f 0xa297c9e10005 0x9dc00145399762 0x14ee640800284ef) (w 0xa29ec57b1059 0x8cc001453f953a 0xfce2bd83f28467 0xa01ec03d0005)) (q (w 0x21b40014405880a 0x8e2bd80228a8f 0xa2a5c9990005 0x10c400145538c76) (w 0x140628080028863 0xa055c0ab0005 0x68400143118622 0xab615680028343)))) (q (q (q (w 0xa132c2650005 0xfac00142dd85ba 0x12b6256800287d7 0xa071c0e30005) (w 0x68c0014555934a 0x7d60fa80028347 0xa2abc57b0ba9 0x15ec20d42b98572)) (q (w 0x77e2bd81de8837 0xa0e3c1c70005 0xbc0014345868a 0xca61948002805f) (w 0xa2adc5f50005 0x5400141bd837a 0x54e2bd8152802b 0xa052c0a50005))) (q (q (w 0xdc400141e983d2 0xed61da800286e3 0xa10fc21f0005 0xa44001456197d6) (w 0xec61d880028523 0xa1e0c3c10005 0xd7400143f587ea 0xa6014800286bb)) (q (w 0xa185c30b0005 0xdb401a4003975e 0xdb61218bba806b 0x249a2b1c6950fb9) (w 0xfa423a456782d2 0x15be02386ae88eb 0x15c63dc8b570f55 0x4762b5811d0ad1))))))))) (q (q (q (q (q (q (q (q (w 0x7222b4c3a91401 0xe7c484416582ca 0x1f1449b87b88393 0x6bc600456b8f86) (w 0x2e842c287c3051e 0x127c3de80f700b2 0x1661ba837d08ee 0x1f0c2c0888b1801)) (q (w 0x1f2415281811542 0x1f143dc839f00b2 0x28e446a85ef1182 0x56426786a90d3a) (w 0x1c8c1be83750f7e 0x1ec42218ad1087a 0x1d043db886508ee 0x2a0425a8bd880b3))) (q (q (w 0x1ecc25ac5990afa 0x25c41b48a7d0536 0x1f1450a87c30a66 0x12dc3e484c11472) (w 0x1edc568837d10ca 0x1a8c499869d0df6 0x564267869f0de2 0x11dc3a084430e46)) (q (w 0xdf45c9843d0f7e 0x1ef225bc7b715a2 0x2d7437088ef076e 0x1a742bf88c11256) (w 0x123c5aa81f31542 0x2a5c3e482ab13ea 0x15c25b87410abe 0x10f43df87610886)))) (q (q (q (w 0xaac2478992876f 0x9fc44b817e8ae7 0xedc3d982af007e 0x1f120bfc43d0886) (w 0x12dc54b43b786be 0x15d626289f2896f 0x93c2be83df0f71 0x15d450a87c314fa)) (q (w 0x12d453e45758032 0x130450a87c30a66 0x2143d985750f7a 0xaec3d944b58032) (w 0x1f142b9835f154a 0x1edc568817f0032 0x1efc0ac84b70f92 0x1d042218723087a))) (q (q (w 0x12d415787b28577 0x24cc37882bb010a 0x1a8c34f865f0df6 0x123c5aa86a90d3a) (w 0x1efc0ac84b70f92 0x110c21b843d0e46 0x5fe0bf80190e82 0x1ee2157c4731869)) (q (w 0x3ac45b88db1786 0x2b644a5865d0f7a 0xabc3e281fd18ae 0x1ec43a0829f02be) (w 0x640bf8c3d0f92 0xaee21e87be855f 0xc0406c42af855e 0x7f41db40d9860a))))) (q (q (q (q (w 0x293423b8a5b03e6 0x6415780d90f7e 0x1ec43a0829f0f6e 0x16206cc7c902fe) (w 0x1662a1895f02fe 0x140a157c54512bd 0x235421187b90c7a 0x14c41bd83770c52)) (q (w 0x157c15787c512be 0x11dc23f87bd0982 0x1d040af805908e6 0x3c406b86a080b3) (w 0x185430482cd0ec2 0x16426786a90cbe 0xa7c0af84430e46 0xaec0bf87b10e82))) (q (q (w 0x2b4202cc7c901b2 0x3d425240d78f6e 0xa2c0fe820312e2 0x1f142f786f10512) (w 0x15cc354869f0b02 0x27d45aa8aa1034a 0x1f040af848f0a0a 0x5fc3d88741053e)) (q (w 0x16615d80d700b2 0x1bec26e89631751 0x3ac20a85d081af 0x160c144828f0536) (w 0x1aa434e85ef01ae 0x93c61e87b91786 0x1edc24d8bbf0032 0x35e26087c30f62)))) (q (q (q (w 0x35c3e482a50cc5 0x1efc0ac817f0f62 0x1edc5688741087a 0x35e3e18441086e) (w 0x3661af820d1869 0x1ef4455824f0f71 0x11cc06c87c501ae 0x5640bf87b10f86)) (q (w 0x2b443a0843d0f7e 0x1643d984370f6e 0x17c0b1870481af 0x2efc26287610f72) (w 0x6bc19f8c0081b3 0x17bc460828f03ae 0x161426786a90d3a 0x3d607b852b08fe))) (q (q (w 0x3d43de84c102a5 0x5fc3d8854301b2 0x1efc0ac80590f66 0x1edc5688741087a) (w 0x21843b0405981ae 0x1aa455085ef0b02 0x1f241528b55091e 0x1ec43a0815900b2)) (q (w 0x16621e87bf02fe 0xfec02c84430e45 0x35e21e83fa80b3 0x2a5a06cc44307f5) (w 0x23ec00c40f58962 0x2c243e2833f18ae 0x171c3d9857f1326 0x11f414d82b11252)))))) (q (q (q (q (q (w 0x1a7c37886a90cbe 0x5243b040f797ea 0x1c8a0a4c7410f7e 0x1d043b08143089e) (w 0x2b743d941438292 0x1e520a4c1430366 0x113c0a4415393e6 0x56610c846a8293)) (q (w 0x1eca0b1c46d07d5 0x1c8c3b0814d15c6 0x50e0a081430292 0x1b0c32f8ae70269) (w 0xc27087c307be 0x83c3d985530f8a 0x6c0a181f30416 0x111402a80810f7a))) (q (q (w 0x13640b887b7130e 0x12ec25e84bf0f72 0x12fc0a980830f92 0xf6425e801b0b5a) (w 0x2c544d440818f6e 0x2045e087610102 0x11b40e040818ec2 0x5c60418bbe8293)) (q (w 0x201a04ec09d02cd 0x36004800d0d36 0x9a0bfc5ad004d 0xee43b841b38b62) (w 0x315c0fe8abc8383 0x123c1cf88b483af 0x11ec51c87c90f8a 0x2b415d87610286)))) (q (q (q (w 0xdcc3dc831f0866 0x3ac2028629069e 0x545d1874108de 0x4ec20c420b87d2) (w 0x11bc075846d1382 0x139c0a180ad0277 0x1efc1f48761002a 0x8363db820b086a)) (q (w 0xc6c4e0889102a5 0xfa44bf820b041a 0x54094420b802a 0x2f0c3e2412987d2) (w 0x106431487b91472 0x1a744f283990276 0x4fc04088690f7e 0x4a4056876104a2))) (q (q (w 0x139c0a180070416 0x541f4846f01d6 0x27cc5818794800f 0xd3c1aa82b909f6) (w 0x11ac1998411060e 0x14ec04880970866 0x11bc024800711de 0xfa400a87b7080a)) (q (w 0x16640ac400789ce 0x1ec41528aa10516 0x22d2024c7c90286 0x44427487611426) (w 0xd140758049099a 0x127424d8ab10e82 0x11dc27383e9002a 0x2f0c35485ef073e))))) (q (q (q (q (w 0x1edc0038bc50f7e 0x1f1422081430f72 0x127c02487408123 0x4fc05689810942) (w 0xfa400a80eb0ec2 0x133c35485ef0c2a 0x50c3db8bc50f7e 0x2b42024c00708ee)) (q (w 0xfa400a80491366 0xdd456840498f6e 0x1e5204bc0070f6e 0x25fc38289f3160a) (w 0x133451984e900be 0x15440248761012e 0xfa400a87b90122 0x54125404989ce))) (q (q (w 0x12400387b710ca 0x6a003c0490aba 0x1263db85ad15a2 0x124048c305049d) (w 0x25e0a985ad0036 0xd8457c819b0bb9 0x14342c587aa8253 0x4a43e184730a06)) (q (w 0x3dc35185491266 0x1ee42eb814317ea 0x3d43e440f78f7a 0x1314260842701ee) (w 0x12406b87bf00b2 0x83c1af4059812e 0x114c02c8bbe81eb 0x124182830101ae)))) (q (q (q (w 0xa2a02cc0d9012e 0x7242c2832512c6 0x230435485ef08be 0x2f0c35189330d3a) (w 0x14b414d879e81b3 0xd0c3e185430ba2 0xa5c3e480d9067e 0x1ed43e0847708fa)) (q (w 0x2f0c35485ef0f62 0x7440dd40d98286 0x2e842c2828b051e 0x179431580d91492) (w 0x2bc2f788c10bb6 0x2f0c4f286a90d3a 0x19407a87c5073e 0x93c3dc8bc100d6))) (q (q (w 0xc140a187b50efe 0x110c391855f0202 0x1d8402c87b107f6 0x35c3df804903c2) (w 0x14cc2234049812e 0x1bc435189330b16 0x2efc04b40598d3e 0xfec02487bd0982)) (q (w 0x25e10782868093 0x216206bc5ad0e59 0xe645e7890d04e2 0xcd40e1847281b3) (w 0xe8a07bc9210022 0x2882094c399050e 0x25f43fb413b8abe 0x11dc5c841598352))))))) (q (q (q (q (q (q (w 0x6ee34d88d08337 0xe1413283f307ed 0x25401280d08387 0x2542618afc8393) (w 0x82e13d856083a3 0x2974044804b065d 0x15745de82ed0792 0x4ec4428078841b)) (q (w 0x83406883ed0042 0x7442ae8095177a 0xd6c0e88b7c80f3 0x3460e48a5d0792) (w 0x7ec19780eb1295 0xd6c2ae82ed0e02 0x306403c8019036a 0x1cec14f877112da))) (q (q (w 0x305406883150166 0x1d8c01b876514ba 0x7440e483c90386 0x29741f28145012a) (w 0x30540e8855d05da 0x2540e480c7181a 0xeec1c74079884a 0x21c408081be8167)) (q (w 0x26f41f2830681a3 0x1e9c367832708e6 0x157428582ed0986 0x142c01284e88277) (w 0x6fe4b980950aba 0x2f241ad84c316f9 0x157419741bf837e 0x726232835b05da)))) (q (q (q (w 0x8844bb80850fe1 0x11ec0c48403128e 0xff419c83990766 0x19542ae814504ee) (w 0x4fc30888691266 0x11c085801907c6 0x72423880eb0112 0x130c01b82ed07ca)) (q (w 0x70c0bb85ad06b6 0x25403c80ad0986 0x25457e81bf085e 0x42023c1bf085e) (w 0x6fc010804705da 0x6a43e54047812a 0x7c09d407982b2 0x11c04a80d30042))) (q (q (w 0x7e212809515fa 0xc1a023c5af0285 0x2cc1a98045005a 0x6043fb402d8776) (w 0x1fb43f887f30f96 0x23d420f40458e8a 0x1a942b2408989a6 0xf1c0a1409592ee)) (q (w 0x2561d680948167 0x131421584390225 0x157c052801a81a7 0x2efa089c5af0b62) (w 0xdc089413b802a 0x1efc2d780148227 0xdc3df83c7006e 0x16c413a87be82b3))))) (q (q (q (q (w 0x201c28e8ad11056 0x626293850f06fa 0x6260c4851305a9 0xdac06d811f01b9) (w 0xdc089876081b7 0x542d887fc8227 0x1bc3b3411f8b5e 0x6fe037879a8353)) (q (w 0x70e2368a5f0769 0xefa0e4c06f0ff1 0x1e6a0e8c2e505c6 0xc9c56841fb8352) (w 0x15743fe820d8632 0x1fe416f85b1023e 0x19f451241fb83f6 0x1d1c431839f02be))) (q (q (w 0x11dc24b84a3100a 0x5220afc2e305c2 0x1d9a0a4c46d0a4a 0x47c2ec41d183a2) (w 0x14ba08fc1fb0abe 0x47c3da81fb88da 0x92e0d482648443 0x1d1c406893b06d1)) (q (w 0x125c24c881505fa 0xb7c17184770926 0x1ed401b87e305ce 0x1ed2128c809023e) (w 0x92e3cd811f0496 0x14c4299847b1029 0x18dc0f380010d76 0x1f340da85210d86)))) (q (q (q (w 0xb9c17181fd0496 0x1f8c17a82f105e6 0x1e6c08f87b5006e 0xb7440640019012) (w 0x1ed411082510002 0x12ec5df84bb023e 0x88622b87f88003 0x2054298815f08f5)) (q (w 0x1f8c17389c70a36 0x1af408f87b5006e 0x440288630cfe 0x2022000c2e105c6) (w 0x884000815f83f6 0x293c406811f0f6a 0x130c0df87f88003 0x92e13a8560837f))) (q (q (w 0x1ed43b38001037e 0x70c1484001823e 0x47c16e87b4837f 0x94627284a68387) (w 0x9c622d8ac315a1 0x20141cf81651211 0xb8c17080c9087a 0x70c40680370fc6)) (q (w 0x1ed42eb82650462 0x9d427f4165823e 0x40b2821f09fa 0x2940b2c11f0f6a) (w 0x5960b285d8814b 0x47c3da835d0ecd 0x2c2423b8888843f 0x200417282e308b6)))))) (q (q (q (q (q (w 0x1f8c3b381550002 0x201408f87b5006e 0x5940e1821f01aa 0x9dc09a881484ef) (w 0x354402876702aa 0x2943fe8165043e 0x440080370fc6 0x47c3da82850386)) (q (w 0x47c12587b4814b 0x1b0434b81d081ab 0xb9c17181b50a42 0x440080a50f9a) (w 0x1ed406a879b02be 0x16b43fe4001823e 0x3562d68000814b 0x5e20afca4f1019))) (q (q (w 0x153c0524165853e 0xb9417180d1015a 0x1f8c3b381550002 0x201408f87b5006e) (w 0x16b44bc87fc81a3 0x34440083590002 0x3463b381c90f9a 0x24f20bcc1a90441)) (q (w 0x155c1178c110f2e 0x47c3da800113aa 0x5e40d487f9014a 0x194a068c0d10002) (w 0x1ed406680cb0efa 0x1fe400080a5023e 0x57a052c0d10352 0xe54286839900f6)))) (q (q (q (w 0x1ff418c84c513d2 0x1f8c3b3815501aa 0x1ed42ae8805006e 0x40528473023e) (w 0x15b2052c7670392 0x1af4366852103d6 0x218c1cf867f0cfa 0xf6c18c880d0ff2)) (q (w 0xb8c17085ad0ffa 0x157c0cc880505ce 0x11cc161850d02b6 0x47c3da80010a32) (w 0xb1a065c0a50f36 0x137c3da40cd8a52 0x33411240d1823e 0x1c2a066c1991656))) (q (q (w 0x17c0afc80d160a 0x34406687f910c6 0xb8434085ad0ffa 0x1d9c402800105c6) (w 0x157c08f87b50332 0x32c40480a50f36 0x218c1d0815e819b 0x34617182e10716)) (q (w 0xb4440681ab0b6d 0x7cc58282cf053a 0x22440f7870b0f9a 0x554178878500be) (w 0x32c40487e30ece 0x19f436680cd0cbe 0x1e6c0cc855f01a2 0x1ed401b8805014a))))) (q (q (q (q (w 0x19243cd40cb823e 0x33608f87b5014a 0x1ff4595841b0a51 0x32c3fc80cd01aa) (w 0x4052879b0332 0x1ff2000c11f0f6a 0x600080d5087a 0x29600080af17f5)) (q (w 0x9c2065c2b50451 0x12f41a540cd807a 0x35600a84c681a3 0x50a08fc9610031) (w 0xdc059415f8b62 0x1c240a5876482f3 0x1ca20a5c1510e4e 0x320a8c76907fe))) (q (q (w 0x220408b400d801e 0x6a600a8250822f 0xc34168894d0e49 0x6ae5fa86a90cbe) (w 0x28520abc1570dd5 0x25ac09f41c3802a 0x265c4f341c98002 0x151a0e8c5310b92)) (q (w 0x12ec0d641eb856a 0x8640b287e6835b 0x2b43dc8a83006e 0x18542f786a11422) (w 0x11dc4a78ad6843f 0xe645aa84cf104e 0x1fec3a585d709a6 0x8961d184d28443)))) (q (q (q (w 0x2d3c10f86a90442 0x11541a687d10e96 0x57426081770986 0x1e8210fc1ad0976) (w 0x886240848f1452 0x12ec0ae84c30449 0x14045618ad6844b 0x11dc11085ad08b6)) (q (w 0x5dc0d6821f044a 0x12ec0ae84cf0982 0x8640b24221835a 0x2f0401b8a830e12) (w 0x3c43508a11015a 0x59638387010dfe 0x2e41b181f31649 0x7426088ed03c2))) (q (q (w 0x87c02f87630976 0x18542f781650cbe 0x5740d682210d52 0x130c26081770976) (w 0x8a602f873a844b 0x18542f78165044a 0x6b410f82210d52 0x57426081770986)) (q (w 0x99c14c41658976 0x2c94375820903e6 0x3cc3b241ad8ed2 0x134c354865f035a) (w 0x17c3b887630742 0x5dc261889d0452 0x12ec0b2815d0982 0xd341d084d281e7)))))))) (q (q (q (q (q (q (w 0x28409041ad8ee2 0x2c9403a8201040a 0x19543068605053e 0x6b203ac00110d2) (w 0x3cc434869d00be 0x28622a84bb02ba 0x209c03a8c310fcd 0x25245aa83a70756)) (q (w 0x1e1c3e88b4f09a6 0x28440e872b103e 0x59425d815d0986 0x1d607988690d3a) (w 0x1d43a88bd109a5 0x130c07988690d3a 0x4a203ac4bb02ba 0x30c4384829f14de))) (q (q (w 0x195434e84cf00e2 0x12144f288690746 0x1c0437f80f1016e 0x1d438986fd0e0e) (w 0x12ec261815d02ca 0x2e62038c4c102ee 0x9b401c40758a26 0xe617f86df059e)) (q (w 0x1fda050c47700e9 0x2a140f98079059e 0x175c050890d050e 0x6342b180388143) (w 0x212c0f887c5006e 0x1c425d80a10f1e 0x19541ce839f0732 0x21a434e8b55099e)))) (q (q (q (w 0x426081770b62 0xb6c475877a8073 0x1d43f040a18986 0x11dc05080390fba) (w 0x21a434e84cf16aa 0x25c00c4039873e 0x25e3b1807580de 0x7cc1088a5b0ec9)) (q (w 0x1bc452885310a22 0x123c5aa82a50d3e 0x122404b84850142 0x13040bb84c30072) (w 0xe61cf839900e2 0xe439d80750ead 0xe61cf839900e2 0x1ce423b83030e65))) (q (q (w 0x27d4555894b036a 0x83c3938019053e 0xa1c03ac1f30422 0x1c7438f873501e2) (w 0xe641cf80390e4a 0x2684393403980e2 0x2ec0f68037035e 0x1c7c07889d300ea)) (q (w 0x1c426087250e3a 0x1d94618877a80eb 0x99c29881571162 0x25e3b482990de6) (w 0x7cc1088b0b0ec9 0x185432f8485012e 0x2cfa04bc4d30d52 0x1bc00c820f06c6))))) (q (q (q (q (w 0x1c426081770ec6 0x2c140cc8b8c8143 0x25c39d806f0032 0x5dc2eb80750142) (w 0x17bc30a80710982 0x1c601c84d30d52 0xa7403585e51431 0x6dc07c80fd034e)) (q (w 0x2dc4f2806f0172 0x1d4c3a1873d0e82 0x197c26081770e76 0x134c35485ff0c2a) (w 0x9e40c640758002 0x12144768097806e 0x1ac15381a68143 0x6340db80ed01de))) (q (q (w 0x310c3d889e5006e 0x2843ec87630f02 0x17fc32f84bb00ea 0x185426081770b62) (w 0x1d600084d30d52 0x1c9438e80970e45 0x1c424485b100ea 0x134c354865f0c2a)) (q (w 0x13040bb84bb0072 0x1c60ba83f88073 0x2c1a03ac001061d 0xd204bc9790aba) (w 0x15740a240358976 0x11f445d8ae48143 0x1f741a0834881db 0x3c65f4801881df)))) (q (q (q (w 0xa6c15f826f0fe5 0x2fd423b88590a4e 0x21a43ab869d099e 0x53c05a813f11fe) (w 0x48600085e481e7 0x19a2094c0010bcd 0x433541458002 0x57600085da82af)) (q (w 0x2b4a0d6c0010db5 0x45d241ed8002 0x8060008c6e83e3 0x7da102c0010951) (w 0x408141f78002 0x69e00081a68207 0x64a104c0010ad1 0x414b41938002))) (q (q (w 0x600080da841f 0x542ec855d023d 0x19dc0bb40db8276 0x5600a80aa8423) (w 0x702055c0370319 0x30c41e7405780ae 0x70622d81c6831b 0xcda0e3c4c108e9)) (q (w 0x289c3e2421f8856 0x16c4474802b150e 0x10b43df42218036 0x1f0c3d887410f92) (w 0x1dec042873a844b 0x3643c440858eca 0x3662eb8827073e 0xa7416785ad03e9)))))) (q (q (q (q (w 0x1ac133826d0326 0x197c30a85ff034e 0x21f44f286a901fa 0x93439c80b701b2) (w 0x5dc4138793109e 0xdc3fb8155050a 0x31407b822681b3 0x6641628b21070e)) (q (w 0x13042eb827b177a 0x130454340f7847a 0x1e240cc83e681fb 0x3dc06c87e10327) (w 0x209c3bd84c101fa 0x36625d88490986 0x35207bc3e908dd 0x7c2ec80d90052))) (q (q (w 0x91c15a846b0a7e 0x8c401b84ff04be 0x68c12f401f847e 0x9d407ec23109ee) (w 0x2d6c05c401f803e 0x135411d81328173 0x156413a84db147a 0xa40ce84bb0086)) (q (w 0x12f40bb80370b5a 0x16b41228c148087 0x142a0d1c4bd097e 0x6740108b8308e6) (w 0x175c0d180190a6e 0x11aa010c19d0086 0x120c118836d1792 0x8402184bb033a)))) (q (q (w 0x211464987348043 0x51c1c08155029a 0x10e3f98777101e 0x134c00980ff0001) (w 0x22dc06e813f099e 0x2d40a785fd0bda 0x4e4c487f08003 0x3763e581550ec5)) (q (w 0x3fe3bd81550fed 0x1bb20a3c2eb12f1 0x245a0a6c8e10946 0x2e5401b8213043e) (w 0x3543bb83e10a1a 0x1dc4262876b0982 0xa7c1f3097a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8701401337294232373236341236031513),(1,1925234),(3,986406528108871734),(6,123158390112289),(9,8633941019883402027051),(10,124259780747378),(11,86448526531346436739768339),(12,1425454),(13,14362787926),(14,123160269013145),(15,1135009922716500082),(16,123710024900743),(17,127556637737075),(18,13893034119),(19,14362001441),(20,1013432524591038578),(21,128657223237738),(22,524949145873950733104911097995),(23,139102986150002),(25,309512515282083774287235506198),(26,1013430325701976209),(27,1581239),(28,552187453072794944083541483552),(29,5132053810958133362690667242184736),(30,995415378846400626),(31,12953542816),(32,9298140911124588765262),(33,1080985969245421601),(34,41875550224953371713215537228148113440),(35,12214755361),(36,12214755382),(38,1004403328727646255),(39,1900733),(43,123155772538913),(44,874041282935375731036481249340),(45,130874263591455040272064534),(56,106114617385105),(57,86745039536134485736423450),(58,2028456387322359838346022978994186),(60,1135012671697158205),(61,34155991763773754454695968),(62,792717657191358603),(64,123707273224246),(65,16980386015),(66,792357794553531445545344958494),(67,123709890822174),(68,29319661228462737555980310),(70,1925175),(71,819738705199775883),(72,14430101709),(73,8043627195683594010775),(74,309519165923789312967666040849),(75,70730351783727463921139850),(76,121510397894811),(77,7464550728467797728579036809797680),(78,15033565217),(79,1099003115997683890),(80,8191340773607560724625),(81,102816686727318),(82,15089589791725851959306),(84,130868618297737561342558240),(85,123160269086784),(88,70730351788226114403623059),(89,14362787873),(92,113262584062016),(93,117659959230487),(94,105563586494497),(96,8855419053355559501905),(100,118209782366361),(101,102814874550419),(102,76473450403171753396813938),(104,1013428126678753425),(105,1071974922706952343),(106,1008928926708908146),(107,117657945661464),(108,138553432170620),(109,131955824672880),(110,864793389546553377),(111,6125535305539846938154099674529826),(113,6899906522572792053874),(114,123158188458017),(115,14362820723),(116,106390084321065885076414496),(118,309514329630138468605683499040),(119,4868318102953192130084776423186457),(120,101167352135726),(121,4868060589058859995867738594820121),(122,132504909897873),(123,8191345281056015335538),(126,846779546632380530),(127,1135012667535925281),(129,222853085496281290389990891538),(131,7600923335263932358715),(132,63145672581771598898732953907856498786),(135,70730351788226114403811475),(137,12953444382),(138,819734302857748511),(139,5111761497232619485836955430944798),(140,132505581142192),(141,981897980947316763),(142,111225344855126641490624546),(143,131955221184624),(144,1823976541990764550),(145,8043600154838469697559),(146,16174997680),(147,1974327),(148,1841990940500246534),(149,453138950417373309717425946650),(150,123158188490785),(151,309512515282083773737479692314),(152,9298244511514714636464),(154,7084112724291507142688),(157,14429839474),(161,12214255649),(162,1824012830304206920),(163,14430101699),(164,1080993115735974002),(165,105563317993505),(166,1139532766213857466),(167,72543777393105857780383774),(168,107215269855265),(169,113261912899638),(171,1837523629186318408),(172,123160269168736),(173,124258102993071),(174,1751918947952836614),(175,12214525985),(176,94905288935630121780789279),(177,1099007516661751922),(178,8228234247457905778832),(179,123158188392481),(181,824255496415879217),(182,37782879758955350617096239),(184,16980385967),(185,123159128162400),(187,14362820694),(188,14362877985),(190,12802450262551355957273),(191,14362239009),(192,309519165923789306921090285597),(196,9335106466767757525088),(197,23757471843),(198,16980459713),(199,1819509227992186914),(201,102816618766367),(202,67708074110159690749141139),(205,12987503185538090393632),(207,129357461045743320324898842),(208,15570837618),(212,1099002568859402354),(213,3772978842397303845547784043626528),(214,526983834202898504),(217,14361747489),(219,11806740428032691372064),(220,896344759624742151614636867626),(221,8265006116423945207841),(222,9002992998804450672754),(223,8892389109851322073202),(224,9335133485068732293234),(225,15772344434),(226,12550856854),(227,70730241089747271422132338),(228,1002817873374779577945752330262),(229,29319402852422124786892825),(232,911200342216738480051609935951),(233,96718677547955176427749399),(235,34156139369243294849949728),(236,64475265903537215234865257122017591328),(238,13577312604387119996975),(239,963871487609323635),(242,95665095450673),(243,11142342363015744405542),(244,139103389319282),(245,7158178974345475440754),(246,14942272545964605792262),(248,18943669318712983088976300106284654626),(251,14351832620417824284678),(253,15772082290),(256,15053106169082507141192),(258,2535581007247792759326507889188896),(260,279804675603033005059505266722),(261,100617059246194),(262,1071978771534962882),(263,14315123814493904920648),(264,963856642323038294),(269,60486364449180741304786930597185806368),(270,8634004010904221769771),(272,41875550224950349398666514953157607456),(274,41875428505725463853129035966985977887),(275,12282388594),(277,12550824050),(278,8855365002463449587776),(280,102816619585650),(281,1017933924591100018),(282,1098981675721973874),(284,86441553675610017862246425),(292,8781695138458473447624),(295,14430142671),(298,9298086840439994327101),(299,8302034753245874233489),(300,8855274878243026100282),(301,9298212957725321977899),(304,113261979107375),(306,999901933895303246),(311,2398346975798534291481),(313,981897974504611871),(318,139102583791803),(321,101167352111155),(323,16174940336),(329,7600878292671192621079),(337,8634062617631083839635),(342,14094409842),(353,127558516924591),(354,12282175623),(356,2973983),(357,9298240005716868702286),(361,940910601039015841510602686524),(362,1139542662825082994),(365,1080977166776803358),(379,12282290222),(381,100616521768991),(383,11806208973589243486237),(389,122603197702177),(392,842274297670393970),(393,4169450606599229530144),(395,986406526230118514),(400,963883583378350214),(403,1071978770998075590),(404,15772434546),(406,995415928602116253),(408,309519165923789313519569469472),(410,8781668110263102259334),(411,15570755734),(413,9003020035797189853336),(414,132506856202414),(419,9335115471219039158386),(424,1657522582549143597),(433,12282364079),(434,1032479775902164654429017956383),(439,3732416480631746550397719739105311),(440,76472712515388358385926258),(447,279807093454649707523289243680),(454,129205704024239),(456,124258908258418),(457,1139542109713743986),(465,1080987069696835665),(471,1139534413803561105),(472,1139542662825123954),(478,224308224737364),(480,9335115470670290075762),(481,13577366650333239771216),(483,14362787895),(484,824242854582894622),(485,4543735157975533664551676160458777),(486,963883577672851487),(489,113261912186958),(490,111225787599529898595065903),(492,1013431974969450641),(494,123707944304673),(495,109412398870107956041179215),(496,34155991763780352463994912),(497,12886179873),(498,120410819158130),(500,120410953375858),(501,1099002568859426930),(502,12550856839),(503,120410684416114),(504,4103680161037077476063644573151854575995183151),(506,1004408280489803840),(509,14362787955),(512,8338932737294459920518),(514,990912328974811250),(516,8855365002462174257199),(517,1135030266030170142),(518,472917546245619746),(519,14362878067),(524,122059751022727),(528,106113073422369),(536,139103389237362),(538,123709488201922),(550,113261912416334),(556,2007154),(557,16980549746),(558,134155586912370),(565,134154512908402),(566,15772442738),(569,15705333875),(573,139104060407922),(582,29319845736439718850330655),(585,1013431426891710658),(586,1139531116677972082),(589,1139532216458084546),(590,995415927595483293),(597,986391134678147211),(598,9335101956571463639154),(599,11585037196439035723823),(601,1139532216189599901),(604,4169450602747650113553),(613,128649974636591),(619,9334926302991185322098),(622,8377184878184582828580199610146858),(625,986391135013650589),(627,124259512541298),(630,8191340768109532520602),(631,139103388975218),(636,1004415972641783886),(642,563003284097794077),(644,1053962164874338334),(647,139104060145778),(650,1597554),(657,14094393458),(659,139102986403954),(660,1022435325195247754),(663,15168102514),(666,139104328958140),(668,16980467826),(670,117658214096924),(672,37782510941182860168790047),(677,842273747041992818),(678,708167596529302768272017711126),(679,14430101654),(682,842273745968218226),(685,8633923006042635354226),(691,542279700448223087761007190156),(693,6774919089568276229852973167591478),(695,8117414163180929843339),(696,576947765753763900217899794464),(709,111225787599529900205940815),(745,117657945956491),(753,1747451633954258978),(756,1842027226129039394),(758,3514655),(759,3547451),(767,3547417),(777,9298086840441269624910),(778,3547423),(782,215511930159158),(784,103366643826827),(790,124259243778183),(791,224308023181366),(792,19647258394225192691089440),(795,3547439),(802,3383611),(804,12282355862),(805,1059731987518848873676346228762),(815,3547457),(816,896306371543924372040243961903),(818,3219811),(819,12802603372845937917984),(826,101167351906350),(830,3383631),(833,129204361674891),(835,13826023471),(840,131955757547575),(850,3023201),(856,309519165923766780676683456544),(857,8855364996965891448886),(862,3416427),(869,1957934),(872,1818670),(879,26296350451642499535708185),(883,1418702609883955260),(884,1292601819042373664),(888,3416445),(893,3383659),(927,986406529854464205),(943,14430109903),(964,11677589535),(980,16980345020),(981,128105319366710),(1076,3383583),(1080,10551947470165694996502),(1083,8264979067335235330075),(1085,3383599),(1086,1585320400517603359),(1087,2892063),(1089,130856783569091),(1091,11585361481450796834863),(1098,11806425149669892284448),(1101,8855491110951476633678),(1102,708163969013839111175342243872),(1103,113262181335098),(1108,123157516910679),(1111,119857236893723),(1114,29319845686869884500394006),(1115,3514721),(1116,968376736571383955),(1120,3383643),(1123,3416379),(1125,309519165923766794971609792538),(1126,102816686727334),(1129,102816686727343),(1132,1139534415615557826),(1134,3579082717203525926944),(1139,1445708812069117983),(1140,117660630564928),(1141,16980516894),(1142,14362787870),(1145,91281500304216125042147366),(1148,122060220686486),(1151,436899193714614294),(1161,1932106369059119136),(1170,927821796849270862),(1175,8191340768109532520587),(1177,3481969),(1178,1135030266030686301),(1180,130853629116465),(1182,12550873242),(1189,19647258443765338347929626),(1192,139100771770522),(1195,13614206068893428342816),(1198,56825306493165181198278796),(1200,131955220676655),(1207,109412398870107956040917039),(1211,13577366650333239574576),(1218,113811198918822),(1221,8633918497494601515146),(1223,12953477280),(1224,1008919579114192929),(1239,100065759387672),(1241,999919527894032538),(1244,27808651491856696322809878),(1245,8302034753246612430993),(1251,13356005721448725102666),(1259,12765709902292852490266),(1262,3579082731498653351962),(1266,3579028655864109285398),(1270,8080601748622762098766),(1273,113261911916591),(1274,563003284097728541),(1276,1080977167783157791),(1278,4169450606599229636688),(1279,113261912186927),(1281,29319808793396580555415574),(1283,111225344855148633803726895),(1284,309514329630138468605683433504),(1285,1008926176184057889),(1286,1562802403186180128),(1287,119861130215514),(1290,1925342),(1295,1071978770997059659),(1303,927825089276403736),(1309,96718234826095207838384153),(1313,34156139261156903793066016),(1315,4827792908710909829262290019557514),(1317,1818831),(1319,1974494),(1322,4612172457219889520669),(1324,104576695564619044209549341),(1325,3579082717203525926941),(1330,15089945614032249954338),(1336,1080992561818869790),(1342,14020088509751939129436),(1343,1139544862251368641),(1345,100617260572822),(1347,138552827887740),(1350,309514329630138465305336471574),(1352,14898815007),(1355,16980345019),(1357,1080943078694838302),(1359,1053965470992777249),(1366,12550750362),(1373,1441253589946695712),(1380,102816619405466),(1382,16376463417),(1384,14430077122),(1387,13691797657),(1390,12953297049),(1393,12953321629),(1394,11806479192865622130720),(1396,16980443319),(1397,16980344989),(1406,119861130453138),(1409,8781704123664878059658),(1414,1292601819041890333),(1415,14056981969858187427872),(1420,279807093454708262015361998880),(1424,101167352111254),(1438,104576695564622343550132250),(1440,13825605679),(1453,113262583087151),(1457,824256600088977543),(1463,1135026959375114270),(1465,27381350499),(1466,12322906976431257542726),(1478,100066027823132),(1480,12987016787981905813536),(1482,12214755358),(1488,12765628834750780792858),(1492,13355929156955920621615),(1493,113262180384815),(1503,1818799),(1504,927841588460568607),(1505,1585329197751590944),(1507,123159665287320),(1513,8781704123664945242247),(1516,13356005721448725102634),(1517,869283245211238416),(1522,128658095661235),(1528,15101288623),(1530,1585335794821455904),(1532,309519165923789313519502458912),(1535,842273747042017419),(1540,29319808824921777947009053),(1545,106114617442449),(1546,14362239006),(1548,7651278878),(1549,16376463553),(1550,139100771729562),(1551,927843781712404511),(1555,16376537272),(1560,16980517057),(1572,117661569540174),(1577,1008919572671488031),(1578,123159127523375),(1579,11806425149670160719904),(1580,11806208974138932191257),(1593,1585329197751541792),(1595,117661569302575),(1605,8043708243427744768027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e542898429066d 0x12f426080d5029e 0xb44055414f898a 0x11fc575873a82ab) (w 0x102c23b87710ede 0x53e25e84c1029e 0x24c0d1c27504bd 0xa7c3b18b950446)) (q (w 0x1cec23f8a5b0536 0x12f406a87710ede 0x1ea2049c4c50982 0x24c0d3c2c10966) (w 0x1a745e140938ed2 0x1d9401b8b9483eb 0x131406a80930427 0x352049c4bd0982))) (q (q (w 0xd8c5ca42138426 0x3543bb81fd0032 0x12f40a780930426 0x24e47584c50982) (w 0x175c3b482750261 0x1dda098c093029e 0xdc3b2813102d6 0x131406a8b95029e)) (q (w 0x462098c4bd0982 0x55208cc14f0ed2 0x2e443548b950cbe 0x1dac13381190eee) (w 0x1dc40498b6f0262 0x131425e84c101aa 0xa6c11186208233 0x2334167819d0022)))) (q (q (q (w 0x1aa43b1865f1172 0x1dbc3b484d11412 0x24c5b7877b0262 0x2e5405581190ee2) (w 0x12f426084c501aa 0xe6414382da8127 0x12f43b8814f0126 0x10043244093898a)) (q (w 0x1a0c29440ab8332 0x2ae31680aa8233 0x3542d787b908e6 0x4c625e84c1098a) (w 0x2c82055c4c50155 0x4c405582750232 0x3542d787b90332 0x2ae26284bd0982))) (q (q (w 0x41c15081a7104d 0x1ee402680370ff6 0x130406a87d10b5e 0x131440e80ab0032) (w 0x9d41b74119897a 0x208a098c5af0f72 0x4c40f981fd050e 0x192c45b887d0732)) (q (w 0x1ee402680ad0232 0x13e43e8811b0b5e 0x207426080d5082e 0x6404984bd098a) (w 0x4640cf41318156 0x134098813f0bda 0x1f4408d85af0f72 0x6426080d50126))))) (q (q (q (q (w 0x12f4262881d0156 0x13421480a2809b 0x131406a844d04ea 0x62026c4bd0982) (w 0x4fc03780ad0c92 0x28e26986a90c2a 0x1e24055c4291641 0x136049804d04ea)) (q (w 0x12f400e827b0155 0x1fac08087ca8127 0x4662d780488157 0x131426080d5009a) (w 0xa1c3e2404d897a 0x39401b80468263 0x16bc04987be808f 0x130406a804d008e))) (q (q (w 0x392023c4c5097a 0x11c22184bd0842 0x8dc2354047809a 0x504571404d8486) (w 0x10d404389ba8127 0x15a043c0470876 0x15e2218093087a 0x13b2049c0d30a9d)) (q (w 0x3743eb40d386ae 0x2f4068814a81bb 0x34621f800900ae 0x3440a7c44301c9) (w 0x3fc42440d180ae 0x55621f814a81ff 0x5b2018c03100fd 0xf1421a407f83fa)))) (q (q (q (w 0x5ac21f815082d7 0x53c02b815500ae 0x154018414f80ae 0x2f40a5843b086a) (w 0x53c22180e502a2 0xc606880570282 0x1420c831d148d 0x16bc09d802a800b)) (q (w 0x83202bc0370f86 0xdc01580471016 0x15c3c440d18aba 0x15e3ba80d11042) (w 0x148a068c04701ad 0x266023893d0132 0x5fa06bc11112a1 0x7ac014413b808e))) (q (q (w 0x5dc3ff80370042 0xba010c0470036 0x64c00d414f8946 0x2b220aac04702ee) (w 0x20ac47f853d0422 0x55440c84bf004a 0x11c2d681770036 0x6c17d88cc82ab)) (q (w 0x9d402385ad02ee 0x55441484c31032 0x55602385ad0036 0x2b40bb81c50035) (w 0x55602385ad02aa 0x16a4231893d0675 0x5ae25d8047152e 0x23fc01281eb0e99)))))) (q (q (q (q (q (w 0x20a4010882b098e 0x11c3ff81770036 0x9d418887888043 0x130c40c801b02ee) (w 0x68a010c0470042 0x5dc1188021015a 0x860aa80470036 0x11642978227013d)) (q (w 0x1e04081402584ea 0x17fc57280170fa2 0x2794354865f0c2a 0x5e28280b709a6) (w 0x1ec204fc1550049 0x135c23b8099091a 0x1ef43db82c1005e 0x40e2a081348133))) (q (q (w 0x1d040818099150d 0x1ef402387bf11fe 0x20401440998b62 0x1ee40a780388053) (w 0x2643df816b0986 0x16c404f8029016e 0x2f0a081c1550042 0x53e61387c500b2)) (q (w 0xe7c0c180770261 0x118409b81330732 0x8fc120801708d2 0xa840a78267009a) (w 0x1efc47487b10072 0x36426187b908aa 0x16c401480990206 0xac22c8021016e)))) (q (q (q (w 0x27c02381550006 0xa5428b804e802f 0x2f1c23483e5060e 0x11c00b85230456) (w 0x16c401480990f6e 0x55401080b7013e 0x5c0238c14802f 0xa6286807a8043)) (q (w 0x5c023802511d9 0x8609d80178042 0x11c013802502bd 0x23b200bc021002e) (w 0x24d426786a900b6 0x26142b781cc8043 0x564010816f042a 0x148c15682d705b2))) (q (q (w 0x63422984070826 0x145c28984f50676 0x68413f80030352 0x2ec26385ad08b2) (w 0x5c02380370036 0x5c023840e8043 0x116c29c8a7e8073 0x15c2026c0171862)) (q (w 0x14343d580570a66 0x16c401b81a10006 0x5c01b80470036 0xe402680d90986) (w 0x5f452c40218042 0xac04087b90e82 0x23b450785b1150e 0x12fc04180030036))))) (q (q (q (q (w 0xe400b8037008e 0x6c0af80210976 0x5e0238017006e 0x1cb44d7802501a2) (w 0x77a00bc017008e 0x74023827b0332 0x21dc41b4021802e 0x11c01083fa804b)) (q (w 0xe608280ca8043 0x11c0bb827b11a5 0x31da026c5ad002e 0x6401084bf008e) (w 0x11c1fd85ad009a 0x504609809c8043 0x5a026c017003a 0x1d0202dc0210416))) (q (q (w 0x283c3df87b11812 0x16c03bc1770b62 0x20600b801d008e 0x20e1408459184d) (w 0xb5204cc021002e 0xbc160845b02c6 0xb4581409d8042 0x13d40f7821702d2)) (q (w 0x11240d485bb09e6 0x175c22c82810006 0x7401080d50132 0x20428a802d802e) (w 0xb41f140818042 0x23b2016c081001a 0x5c00e804700b6 0x2b7400b402d805a)))) (q (q (q (w 0xdc02380768103 0x23b40168081009a 0xb6023802d006e 0x2372026c3a30441) (w 0x8d427a829b1272 0x70457e85bb126a 0x148c00a84590502 0xf8c01680470bae)) (q (w 0x74010809907ea 0xe457e4077802e 0x1dc01080470a46 0x16c4544039805a) (w 0x20ac00b8077803a 0x6f201cc039008e 0xe4016802108b2 0x15c2016c0390102))) (q (q (w 0x2e3201cc50d0b62 0x8943e2408193ea 0x14c1c183990b62 0xfac23383ef0022) (w 0x7bc5e984f508ba 0x364538808103e6 0x16ec01c8531068e 0x264140845115ae)) (q (w 0x16c28a800308b2 0x5dc261801d0bae 0xf8c00b8165008e 0xe6016802107ea) (w 0xe4023807702ed 0x11a41564039802e 0x5a402a85670272 0x27424e830b009a))))))) (q (q (q (q (q (q (w 0xc04c845115ae 0x29c01684c3008e 0x7402d85150072 0x16c4548021002e) (w 0x11c0bb8017003a 0xe601080e28007 0xe406281950aa9 0x11c11884ab16c6)) (q (w 0x130c00b801d0042 0x6fc0a44039805a 0x740108047071a 0x6a026c02d002e) (w 0xc0238039022a 0x13845ec80d880a7 0x8400a822b183a 0x3ac37d8aad035e))) (q (q (w 0xe7c5e189e50d3a 0x1edc56b80f50f8a 0x5c00e85b10056 0x11c01c801b005a) (w 0x560018053009a 0x1434256858b01b1 0x5c22c82810b76 0x2f0c35189330042)) (q (w 0x112456b80f50f8a 0x30c3db87c30526 0x130c00b801d002a 0x11c01c801b005a) (w 0x130c1e98003009a 0x11c01c801b005a 0x11c01c88ed0006 0xe400d88a90006)))) (q (q (q (w 0x2ca00ac0470006 0xc00a80470072 0x44c2d88bc08007 0x130c00b801d00e2) (w 0xc01b801b005a 0x113c00b4003808e 0x2cf43ed40038006 0xc54840158fae)) (q (w 0x760018a4e802f 0xa0a010c0ad0255 0x231c019816104ce 0xa8401088710c1a) (w 0x70c0bb40218202 0xc50a402d8186 0xe600188828067 0x6ca023c5b102ed))) (q (q (w 0x14e0a1804d8062 0x2efa02ac0031495 0x1c600c805b8006 0x1de0c784790289) (w 0x24c04b800b019d 0xc2ae80050a9e 0x2e00185d8800b 0x4fa040c15b0031)) (q (w 0x79c3c7409380e6 0xc0504097830a 0x7dc41c85e28133 0x287c4dc409d8202) (w 0x27e001847d151a 0x133a021c0030085 0x21c4057815d041e 0x18c0348869116e))))) (q (q (q (q (w 0x1e1c39586550cba 0xea444a881f0fa2 0x6c403b40a1873e 0x277203bc94b11ba) (w 0x17a40ab83d708f2 0x2841368077053a 0x1f443c3811b0e56 0xe941d481fd103e)) (q (w 0x315406089f9073e 0x110c00e805b0032 0x1b2410d407781ce 0x1e1c39580a501be) (w 0x76c5d5806f00c6 0x225462b81dd09d6 0xd9c4fc81fd00f6 0x153405688f915a2))) (q (q (w 0x197c31b86151266 0x110c43e86a90d46 0x6462a807b8006 0x464073824d00b6) (w 0x1e2203bc01d00ee 0x207441b88490042 0x81c16840a58fae 0xa8447381b6814f)) (q (w 0x2ce12c87d0815b 0x2de0018a911045 0x75c050850d1599 0x14c400c84430536) (w 0xf41e08bbf0a4e 0x1d2a050c00308b6 0x123423b847f005e 0xe7c0508177005f)))) (q (q (q (w 0x28606080b3016e 0x5dc1398017005d 0x314c0508c1f00f6 0xbe126805b0032) (w 0x1a4422180f30e69 0xa6c137872a80f7 0x11c01e85270886 0x2cc080807b073e)) (q (w 0x11a03dc6b30182 0xa6c13787310886 0x14e401287bf0312 0x9ac00086c08143) (w 0x14c439284e10a36 0xf41e0844303d2 0xd0c3d887810fb2 0x1f6c02387d50fa2))) (q (q (w 0x17a431740b78f62 0x94c0c381cf0f82 0xb3c166828d034a 0x2794354865f0bde) (w 0xf4293829b10fa 0x19f42b540bb882e 0x27942d8869d083a 0x40405d817710fa)) (q (w 0x239c62c40b7816e 0x110c293872f0536 0x2dc3de8a0f007a 0xbc29c80a100f6) (w 0x2164010811e805f 0x6dc1b2865680f7 0x1ec1cf88270542 0xb0a050c0c10166)))))) (q (q (q (q (q (w 0x11b41f080190a1a 0xf7c3ed8a651756 0x199434e818b0df6 0x4d430e862f09a2) (w 0x1f843e887dd08fa 0x2de12687d90f02 0x8601081e51411 0x40401080a3104d)) (q (w 0x20f2010c0b700f6 0x843ea8841015a 0x1dc01780a50142 0x199c4eb4021803a) (w 0x1cc438838904a6 0x1ee080839f10b2 0xb41298b0f05a5 0xa84080807310e2))) (q (q (w 0x2cc03d8041104e 0x29a039c6b30182 0xd440ec407b84d2 0x7b40ae86b7031e) (w 0xb445a40a181f6 0x1ec03580a1002a 0x230449986f100ca 0x1a74351869f0cbe)) (q (w 0x1ec423e84d10d52 0x1e043f087d10fba 0x70c3e140158fb2 0x150423e88cb02ee) (w 0x1f243dc87c50542 0x94c546402d8202 0x110c39c407b81da 0x2a1c03d8a03016a)))) (q (q (q (w 0x1cc00a802d00f6 0x1ac04e4015805e 0x290c10382030126 0x1e2c0e1883b0a66) (w 0xb63ea82a1107a 0x1ef401684430245 0x5440d8841141e 0x7403b802f00e6)) (q (w 0x4bc3df40158042 0x1f5c41b80251092 0x1dc0178021002a 0x16c44f4015803a) (w 0x13742c184ae8043 0xa6c0db86550c8a 0x1fec411849b0a6a 0x11040018821036a))) (q (q (w 0xb60018bbf0032 0xf0c04d84870411 0x1bc4499850d05a6 0x6432b865b0586) (w 0x209c1508205036e 0xcc2398821005a 0x39c3c38823103e 0x8400a801d002e)) (q (w 0xc0a68494805b 0xc08580d2805f 0x128c08388dc80e7 0x14340eb407788ee) (w 0x11ec14d853115d2 0x640fe80770a4e 0x121c0d6407780b6 0xb4c2e18c730916))))) (q (q (q (q (w 0x195c32e86f1116e 0x209c150889b036e 0x5c00e882300ee 0x54010802d03f6) (w 0x3ac373828a8043 0x117423782190b32 0x222016c0030722 0x19407c813d00ea)) (q (w 0xc5df817280eb 0x110c06740218042 0xc004800f11f2 0x3e01081188013) (w 0x26cc05a80eb13c9 0x110c568872500ef 0x1c1f485150166 0x3ac137407b8006))) (q (q (w 0x2b4439a80899366 0xfa442c82a10886 0x1ce2049c003005e 0xfa42218ad100ee) (w 0x279203bc003005e 0x1aa4075865f03a6 0x1dc5688bc31366 0xc1f48093073e)) (q (w 0x2b44044872a80ef 0x1dc41382a10886 0x1c017801d00f6 0x8400a851507d2) (w 0xbfa003c003001e 0x127c1b8874104ce 0x2aec0e840778946 0x1dc293847b0536)))) (q (q (q (w 0x1aa4351865f1266 0xc8c12440779786 0x4a418982010a1a 0xf4403a89e5017e) (w 0x11dc243848b005a 0xca4015853317f2 0x1f24150877f0f82 0x1ec428a87c500ee)) (q (w 0x642af806500d6 0x1ee4359817713e6 0x2b941338058805b 0xac5e186a90cbe) (w 0x1f24150802d08da 0x14543dc87c500ee 0x5dc00e85b10f62 0x3c0108015000e))) (q (q (w 0x16c421e8176800f 0xb654887b88057 0xae00180370056 0x1662698bf50181) (w 0x207441386e910e1 0x19601580171036 0x1caa035c2bd0a4d 0x2d400b80758886)) (q (w 0x19601e806b00ca 0x18542a68c130031 0x2fd43a186a902de 0x1f4402f870711fe) (w 0xf403587e10faa 0x1c92015c02b0fae 0x19401580b50886 0xdc016402b808e)))))))) (q (q (q (q (q (q (q (w 0x16bc015c02b0006 0xb401b8048805b 0x1d40bb402b8056 0x6e2016c0c3016a) (w 0xcf40da813f0592 0x11b44d9805701d6 0x139c0178ad109c2 0x2efc00c851507d2)) (q (w 0xb402380030fa2 0xae01585af002e 0xac01b805b02a5 0x2dca015c0031496) (w 0xc40bc402d8252 0x112c249402b8056 0x29c2017c00304ae 0x13ba023c77b067a))) (q (q (w 0xde42024049931e 0x2b4202dc73f069e 0x16c40bb805f8122 0x1ae0ff809480cb) (w 0xac01b80650ec1 0x9fc02782d880eb 0x13c460d404f8a26 0xc2ec804908b6)) (q (w 0x2b8c39d40498b5e 0xb6c3bd818100ef 0x1d401587630eee 0x1dc4046804900ae) (w 0x1b02024c04f0056 0xac3b0404f9226 0xac3b48049006e 0x16bc04683b08093)))) (q (q (q (w 0xe643af82da80eb 0xef203dc7770302 0x2a6c368408985f2 0x1cec0b787010972) (w 0x1dec53888ed00f6 0xac01b87630eee 0x15c02480750006 0x1260158771011a)) (q (w 0xe5a02bc00308e1 0xc4d940758006 0x24600184dc80f7 0x43a049c0030161) (w 0xc13240958006 0x2860018326813b 0x422051c00307b1 0xc49740a58006))) (q (q (w 0xe00180f6814f 0x2b628985af0341 0x65c00c40498092 0x2ce34180188163) (w 0x25205bc1e11315 0x2fc400c409583c2 0x2fe0f082a28177 0x62060c1e10ab5)) (q (w 0x784023401982e2 0x9e0188026808f 0x2e82024c04d0091 0x1243b040c3941a) (w 0x192024c02b006e 0x1ffa01cc55d0072 0x32e21e80658b62 0x12400c80391681))))) (q (q (q (q (w 0x2ea00cc049075e 0xbe017870100c2 0x1dbc2848a5500ed 0xbe3bd8a71005e) (w 0xbc5ed806100e1 0x132401587630ed6 0x12400c808d0072 0x1d8402480cb015a)) (q (w 0x2d6c00cc0370056 0x1f2c00787628057 0x51c568402f8032 0x6408b87708073) (w 0x1fdc04f87ea8093 0x1c3eb40778fda 0x25a04fc0190f96 0xaa408e4097830e))) (q (q (w 0x66c23d40ad8a66 0xdfc32e8531116e 0x14c458c40bb98ae 0xa6c293850f08ee) (w 0x93c3e880bb8176 0x9342d8801b086e 0x1f7400c87cb0b5e 0x1f52065c7d700e2)) (q (w 0x2b4402d84430356 0x93404f85b10036 0x1f5c0fe87cf0b5e 0x1f7403880cb0fc2) (w 0x27e3b180190f96 0x32e2d8843d0035 0x27e026824d013e 0x282067c019000d)))) (q (q (q (w 0x33c5ad40a18632 0x64038800b0aba 0x1c4005855d18aa 0x1ddc05d876a81a3) (w 0x154069c7650ee2 0x1c42d7801901a2 0x1fc42440d5809a 0x1c9c05a807680ff)) (q (w 0x1b2c01c844300b6 0x3ac0e587268073 0x1f9419680030886 0x11f406140038032) (w 0x11400187eb0156 0x1d9401c87e7045a 0x27c2d7824d11d2 0x3543fb808d0fe2))) (q (q (w 0x262001c0190fda 0xc447440398892 0x641268003008b 0x2fd443f82388007) (w 0x110c02d87270fd6 0x23a45ad87e515a2 0x3543fb87ed0006 0x6412685af013e)) (q (w 0x6402280190eca 0x2845684003849a 0x643bd8045800e 0x1de12680090d96) (w 0x1b2c00180190089 0x9342d8801b0012 0x16c0028048808b 0x16bc0468ad10632)))))) (q (q (q (q (q (w 0x16c400d800901aa 0x13c4e34005849a 0x139c20284e1067e 0x1dac5fc84770816) (w 0xa840228c19000a 0xc06a85af00ee 0x9342d8801b013e 0x1cd402d80ee800b)) (q (w 0x1ddc003844315a2 0x6c004800510b2 0x16bc12680190b62 0xf2a002c00301aa) (w 0x2b44398805b004a 0x27c2d780190886 0x1e06a8849100e 0x1cc403d80eb0795))) (q (q (w 0x541f4844315a2 0x22a400d8771000e 0x6400288071092 0x35404f85af049a) (w 0x205c02f40058006 0x1c5e18826800f 0x35412d80a90d52 0x1400181fd011a)) (q (w 0x1e12685b10036 0x306200ac80b00bd 0x1c0b68015019e 0x9340fe85b10036) (w 0x14001809f0b5e 0x203c02f4007811a 0x540678776802b 0x93400385b10036)))) (q (q (q (w 0x1fc42140078006 0x2340028007108a 0x13400180d5013e 0xc12680ca8007) (w 0x1624a80cc8007 0x9a001c1270005 0x6400940078b5a 0x9ec16084d68027)) (q (w 0x1ecc0078760802b 0x3e02a80030032 0x15400780190171 0x126c2d4803a804b) (w 0xc240148506804f 0x644013876f16ea 0x110443d867d11e6 0x8143bd8c1503ea))) (q (q (w 0x1dd41cf8071036a 0x1da43b587770ee2 0xbc01280210ee6 0xcc00c8473001e) (w 0x34c3bd400f80aa 0x1ddc3b88775040a 0x3443b187730eca 0x64019800f00e2)) (q (w 0x8743e8400f80aa 0x41c4a5402180aa 0x643e88c8b0042 0x221c12e402180aa) (w 0x195413381910c8a 0x7f462b81f10c62 0x1544f94025836a 0x15401540278006))))) (q (q (q (q (w 0x940c286308053 0x3a012c1b503fa 0x6d4265402b887a 0x5da017c1fd1296) (w 0x1d1201dc5ad0056 0x1d9439380130dbe 0x1e2009c0190f96 0x11600c829b0a4e)) (q (w 0x252c048808b0059 0x19c03681b5095e 0x2eac04b806f0eea 0x21a443d8645113a) (w 0x4c0fe8c570caa 0xd42258493008a 0xac0bb80550146 0x3c038802703f6))) (q (q (w 0x1c402a8b410076 0x1e446c80448027 0x22bc017402b8032 0x112c010802b1756) (w 0xa40fe80550146 0x3c01381fb0026 0x1c45a080710076 0x2584038401380aa)) (q (w 0x205a009c0550026 0x16b401284310542 0x10f40bb80331016 0x1f943e7880f0102) (w 0xbbc17682e90f6e 0xc00c800f0026 0x98a009c007001f 0xf72010c0c70162)))) (q (q (q (w 0x113c0a540258146 0x9e007801902ce 0x31400880b317c9 0x19d40788021066a) (w 0xc402a86cb05ee 0x50c00c80e504f6 0x2572010c003001e 0x12bc075829b01c2)) (q (w 0x2ea436185ef051e 0x6d4072812d09c2 0x86400c80dd153e 0x1bec36683f08053) (w 0x1cc2868a0b0cc2 0x112419083070a0e 0x44028802908a2 0xc4131825d018a))) (q (q (w 0x9ec02a899101ba 0x2a7c29982c50042 0x4c00a80ff0066 0x3940138043025a) (w 0x3c00c80030286 0x6ec22880a68023 0x1384505833f0466 0x1af44b786610a3e)) (q (w 0x440c888f30c66 0xcc54f81b50a66 0x1544c880dd058a 0x4c00a80ff0042) (w 0x50c0728043025a 0x9400780190006 0xe0078019004e 0x64006844f02a1))))))) (q (q (q (q (q (q (w 0xe00e8003001e 0xadc001400d850a 0x460888002801f 0xa009c10d0005) (w 0x2a5c00140158566 0x8629180028033 0xa012c9ed0005 0x2dc0014027856a)) (q (w 0xae2a580028053 0xa016c0930005 0x254001402f89c6 0x3600681348063) (w 0xa01acbff0005 0x2334001403b813a 0x1162aa80028087 0xa024c0bf0005))) (q (q (w 0x9f4001404d8182 0x1460528002809f 0xa01fc03f0005 0x7c001405b87da) (w 0x17e07e8002803f 0x52a001c0d70005 0x283a033c0bd0146 0x1b600d8a87001a)) (q (w 0x1dc2039cb5b00e1 0xd440c74077810e 0xaac52140798d6e 0x16c492407b83fa) (w 0xe03880490006 0x207426784770031 0x48405781c88033 0x6dc44a826d00f2)))) (q (q (q (w 0x1a8c32f86151266 0xc40d80190d52 0x1e1c395806300d2 0x9842218017103e) (w 0xf3401980710232 0xe038896100e2 0x660ce831f0045 0x184c02b804b0069)) (q (w 0x1442be85c108ee 0x209c0188925004a 0x143400c80591042 0x1b0c36b86f90136) (w 0x102440e82cb0d52 0x16200cc827006e 0x1b540d788b7005e 0x95415480ad01be))) (q (q (w 0x197c31b81b7112a 0x1e1c40f824d0032 0xdc20487e7104e 0x3124410881d00e2) (w 0xcc038811900de 0xe03889610006 0x5c2d6843d1031 0x1aa45e140038006)) (q (w 0x6dc14d85348033 0xdc3b280190cbe 0x37a00cc1190eee 0x18dc0178895035e) (w 0x102c154873b0cbe 0x2c641bf807b0dae 0x643bd853307aa 0x1d74126877105b6))))) (q (q (q (q (w 0xcc3ba876b0ee6 0x46401b876503fa 0x6603880030eee 0x3052007c00f0a69) (w 0x7400c8003087a 0x10a001c00700aa 0x5c01d400784f6 0x27fc00d40198006)) (q (w 0x1cac13587b88037 0x9600184948047 0x197401280011035 0x1cac3dc80231476) (w 0x5c40f8787103a 0x14001807101b6 0x394038801b0006 0xb4047400180e6))) (q (q (w 0x164016c317038e 0x21a445b813f01d6 0x36c51d86550cba 0x1cc072800300e2) (w 0x2d40198827103a 0x133a017c7b90e56 0x8445b83e90082 0x4940f982d10cba)) (q (w 0x5c40e8023005e 0x4001807301ca 0x34a000c0710036 0x160018071000a) (w 0x29c406d8957140d 0x1cea010c00300e2 0x8e016801313ea 0x22dc0118bf50edd)))) (q (q (q (w 0x4940f982d10cba 0xc002877b0042 0x1dc43b580e50066 0x1c7c039876104d6) (w 0x10f400088ed0002 0x64000c0710036 0x1400e80d2800b 0x6e072800300e2)) (q (w 0x1ddc50386a51785 0x1d943b8801d14e2 0x39400d801f000a 0x401d803300e2) (w 0x143b2401b8006 0x8e21e801a8043 0x1c402285d30051 0x170a014c003044e))) (q (q (w 0xe6c3788491035a 0x195c35881d70656 0x1cec04282ab00f6 0x29c4006876f0026) (w 0x1c43bb800f003e 0x7400187750076 0x4014801b00ce 0x143b680210066)) (q (w 0x78c4bb40018046 0x1a8c37d89330a3e 0x2002c0e90d3a 0x9401e400180aa) (w 0x13c00a80030a4e 0x1dc5a040158002 0x2d040bd803e8037 0x4fc586874a803b)))))) (q (q (q (q (q (w 0xc01680eb0026 0x209c0198001006e 0x23fc3a54021802a 0x1ac386803f02de) (w 0x209c05a80711036 0x8c01083c68047 0x2d40008037103a 0x7401980151042)) (q (w 0x154403880171046 0x1c451780010016 0x17a40448a7c802f 0x7540fc86f1081a) (w 0x27f45fc83310d3e 0x4c39d848f1786 0x1c40008037005a 0x1dd43b9875d0006))) (q (q (w 0xe7c01980150ef6 0x142400240138ed6 0x1dd403880130ede 0xe7c01980150ef6) (w 0x401b88ed0ed6 0x23b400d8070800b 0x1c40238777000a 0x15440198015006e)) (q (w 0x27ca002c0010016 0x1c401b8005002e 0xdc02980550002 0x1622180018002) (w 0xe43824013878e 0x1ee4000807100ba 0x20a00ac07100de 0x5200bc0010006)))) (q (q (q (w 0x1403640138026 0x49c019800f0026 0x2ec02a87b8800b 0x3e03887c50006) (w 0x4007844300d9 0x143df80170f66 0x110c47640058026 0x2a002c0050002)) (q (w 0x89c000827b0726 0x64002400b8006 0x1c040f9807c801f 0x40d780610c62) (w 0x4e14d819100e2 0xac008800d0edd 0x17c3b6801f0026 0x1c064800b0792))) (q (q (w 0x89c0008a8304f6 0x3c3b280030076 0x1e0298005800a 0x9c001804d00e1) (w 0xcc00283e3000e 0xc22780008007 0xc0ba803e8007 0x1540388b410002)) (q (w 0x2001c2ef0003 0xbac000400585d2 0x2e3438000800f 0xc00080810011) (w 0x2043db8065000a 0xc00280010016 0x42ae80748003 0x7000a))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1196,(R u34 Z2134 34),Z3445⟩,⟨(R Z403 u71 71),(R u124 (R u90 Z1436 90) 124),Z2335,Z3688⟩,⟨Z634,(R u98 Z1735 98),(R u115 Z2639 115),(R Z3897 u79 79)⟩,⟨(R Z827 u79 79),(R u98 Z1950 98),(R u59 Z2916 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1260 u26 26),(R u108 Z2197 108),Z3496⟩,⟨Z472,Z1504,Z2364,Z3760⟩,⟨Z692,Z1794,(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u18 Z972 18),Z2020,(R u124 (R u90 Z2995 90) 124),Z4023⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4132,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 (R u82 Z1328 82) 90),(R u124 (R u108 Z2257 108) 124),Z3579⟩,⟨Z529,(R u90 Z1545 90),(R u127 Z2420 127),Z3808⟩,⟨Z777,Z1854,Z2782,Z3944⟩,⟨Z1064,Z2047,(R (R Z3198 u61 61) u64 64),Z4042⟩⟩,⟨⟨(R u7 Z310 7),(R Z1391 u123 123),Z2303,Z3620⟩,⟨(R u108 Z595 108),(R u34 (R u1 Z1663 1) 34),Z2488,Z3852⟩,⟨Z794,Z1900,(R u127 Z2852 127),(R Z3964 u79 79)⟩,⟨Z1129,Z2091,Z3321,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1202,(R u98 Z2148 98),Z3458⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),Z2342,Z3716⟩,⟨Z652,Z1746,(R (R u115 Z2645 115) u123 123),Z3903⟩,⟨(R u18 (R u1 Z838 1) 18),(R u7 Z1962 7),Z2947,Z3995⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,(R u90 Z1267 90),(R u108 Z2203 108),Z3521⟩,⟨Z498,Z1515,Z2369,Z3764⟩,⟨Z700,(R u34 Z1803 34),(R Z2747 u125 125),Z3927⟩,⟨(R u18 Z983 18),Z2028,(R u124 (R u90 Z3004 90) 124),Z4029⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1334 82) 90),(R u124 (R u108 Z2265 108) 124),Z3594⟩,⟨Z548,Z1620,Z2435,Z3817⟩,⟨Z781,Z1872,(R (R Z2802 u86 86) u114 114),Z3948⟩,⟨(R (R Z1071 u81 81) u86 86),Z2054,Z3221,Z4049⟩⟩,⟨⟨(R u7 Z317 7),Z1399,Z2315,Z3639⟩,⟨Z612,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z814,(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),(R Z3968 u79 79)⟩,⟨Z1156,Z2102,Z3328,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4097,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1228,(R u108 (R u98 Z2157 98) 108),Z3464⟩,⟨(R u65 Z443 65),(R Z1494 u95 95),Z2348,Z3733⟩,⟨Z664,(R Z1769 u51 51),(R (R Z2671 u51 51) u60 60),Z3908⟩,⟨Z917,(R Z2007 u71 71),(R (R Z2960 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4120,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1274,Z2214,Z3536⟩,⟨Z516,Z1529,Z2375,Z3774⟩,⟨Z719,(R u98 Z1826 98),Z2753,Z3931⟩,⟨Z1025,Z2039,(R u63 (R u59 Z3037 59) 63),Z4034⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,(R u59 Z1350 59),(R u124 (R u108 Z2269 108) 124),Z3603⟩,⟨(R Z560 u79 79),(R (R Z1631 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z785,Z1881,(R u127 (R u115 Z2837 115) 127),Z3952⟩,⟨(R u18 Z1081 18),Z2064,(R (R Z3227 u125 125) u128 128),Z4053⟩⟩,⟨⟨Z353,(R u90 Z1421 90),(R Z2326 u125 125),Z3651⟩,⟨Z621,(R u34 Z1714 34),(R u115 Z2621 115),Z3874⟩,⟨Z818,(R u34 Z1924 34),Z2898,(R Z3972 u79 79)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2112,Z3341,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1235,(R u59 Z2184 59),Z3489⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z2359,Z3741⟩,⟨(R Z668 u79 79),(R u115 Z1789 115),Z2700,Z3915⟩,⟨(R u115 Z961 115),Z2011,Z2965,Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4125,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u90 (R u82 Z1319 82) 90),(R u108 Z2253 108),Z3553⟩,⟨Z521,Z1536,Z2379,Z3800⟩,⟨Z723,(R u98 Z1837 98),Z2767,Z3939⟩,⟨Z1044,Z2043,(R u124 (R u108 Z3117 108) 124),Z4038⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4164,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R Z587 u44 44),(R (R Z1655 u95 95) u128 128),(R u108 Z2466 108),Z3847⟩,⟨Z790,Z1892,(R u127 Z2846 127),Z3958⟩,⟨(R u18 Z1089 18),Z2076,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4057⟩⟩,⟨⟨Z395,(R u124 Z1427 124),Z2330,Z3668⟩,⟨Z630,(R u34 Z1720 34),(R u115 Z2630 115),Z3879⟩,⟨Z822,(R u98 Z1942 98),(R Z2910 u128 128),(R Z3978 u79 79)⟩,⟨Z1189,Z2117,Z3432,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,(R u34 Z2135 34),Z3451⟩,⟨Z406,(R u124 Z1439 124),Z2337,Z3694⟩,⟨Z643,(R u98 Z1736 98),(R (R u115 Z2641 115) u123 123),Z3900⟩,⟨(R Z828 u79 79),Z1955,(R u59 Z2927 59),Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u90 Z1262 90),(R u108 Z2198 108),Z3498⟩,⟨(R (R Z484 u2 2) u26 26),Z1509,Z2365,Z3761⟩,⟨Z694,Z1799,Z2732,Z3923⟩,⟨(R u18 Z974 18),Z2021,Z2997,Z4024⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 (R u82 Z1329 82) 90),(R u124 (R u108 Z2259 108) 124),Z3582⟩,⟨Z531,(R Z1550 u86 86),(R u127 Z2422 127),Z3809⟩,⟨Z778,Z1866,Z2787,Z3945⟩,⟨Z1065,Z2051,(R (R Z3199 u61 61) u64 64),Z4045⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1392 u95 95) u123 123),Z2306,Z3632⟩,⟨(R u108 Z598 108),(R u34 (R u1 Z1666 1) 34),(R Z2512 u51 51),Z3854⟩,⟨Z795,Z1901,Z2859,(R Z3965 u79 79)⟩,⟨(R u7 Z1132 7),Z2093,Z3323,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1216,(R u98 Z2151 98),Z3460⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),Z2343,Z3719⟩,⟨Z653,Z1751,(R (R u115 Z2646 115) u123 123),Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),Z2948,Z3997⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R u90 Z1268 90),(R u108 Z2205 108),Z3524⟩,⟨(R Z507 u66 66),Z1516,Z2370,Z3765⟩,⟨Z701,(R u34 Z1811 34),(R Z2748 u125 125),Z3928⟩,⟨(R u18 Z985 18),Z2029,(R u124 (R u90 Z3007 90) 124),Z4030⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4145,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 Z1337 90),(R u124 (R u108 Z2266 108) 124),Z3595⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),Z2450,Z3823⟩,⟨Z782,Z1874,(R (R Z2804 u86 86) u114 114),Z3949⟩,⟨(R (R Z1072 u81 81) u86 86),Z2055,(R (R Z3224 u125 125) u128 128),Z4050⟩⟩,⟨⟨(R u7 Z318 7),Z1400,Z2320,Z3641⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z815,(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),(R Z3969 u79 79)⟩,⟨(R Z1177 u95 95),Z2103,Z3335,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1230 u84 84) u86 86),(R u108 (R u98 Z2158 98) 108),Z3465⟩,⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),Z2356,Z3735⟩,⟨(R Z665 u79 79),(R Z1770 u51 51),(R u124 (R u115 Z2678 115) 124),Z3909⟩,⟨Z922,(R Z2008 u71 71),(R (R Z2961 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4121,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1277,(R Z2222 u123 123),Z3538⟩,⟨Z517,Z1530,Z2376,Z3793⟩,⟨Z720,(R u108 (R u98 Z1827 98) 108),Z2755,Z3935⟩,⟨Z1032,Z2040,(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4035⟩⟩,⟨⟨⟨Z277,Z4159,Z277,Z277⟩,(R u59 Z1351 59),(R u108 Z2271 108),Z3613⟩,⟨(R Z564 u79 79),Z1643,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3830⟩,⟨Z786,Z1882,(R u127 Z2840 127),Z3953⟩,⟨(R u18 Z1083 18),Z2065,(R Z3228 u125 125),Z4054⟩⟩,⟨⟨(R u7 Z357 7),(R u90 Z1423 90),(R Z2327 u125 125),Z3654⟩,⟨Z622,(R u34 Z1715 34),(R u115 Z2623 115),Z3875⟩,⟨Z819,(R u98 Z1932 98),(R Z2906 u128 128),(R Z3973 u79 79)⟩,⟨Z1182,Z2114,Z3375,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1247,(R u59 Z2186 59),Z3491⟩,⟨(R u65 Z452 65),Z1500,Z2361,Z3756⟩,⟨(R Z670 u79 79),Z1790,(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R u115 Z962 115),Z2014,(R (R Z2989 u26 26) u60 60),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4128,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u90 (R u82 Z1322 82) 90),(R u108 Z2254 108),Z3560⟩,⟨Z522,(R u90 Z1538 90),(R u127 Z2411 127),Z3801⟩,⟨(R u7 Z726 7),(R u108 (R u98 Z1839 98) 108),Z2768,(R Z3940 u79 79)⟩,⟨Z1046,Z2044,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4039⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4166,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨(R Z588 u44 44),(R (R Z1656 u95 95) u128 128),(R u108 Z2468 108),Z3848⟩,⟨Z791,Z1893,(R u127 Z2847 127),Z3960⟩,⟨(R u18 Z1094 18),Z2077,Z3317,Z4060⟩⟩,⟨⟨Z399,(R u124 Z1430 124),Z2331,Z3670⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),(R u115 Z2632 115),Z3881⟩,⟨Z823,(R u98 Z1943 98),Z2912,(R Z3980 u79 79)⟩,⟨Z1190,(R u34 Z2122 34),Z3434,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1199,(R u34 Z2137 34),Z3452⟩,⟨(R u1 Z411 1),Z1447,Z2339,Z3697⟩,⟨Z650,(R u98 Z1739 98),(R (R u115 Z2642 115) u123 123),Z3901⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,(R u59 Z2928 59),Z3989⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4111,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u90 Z1264 90),(R u108 Z2200 108),Z3505⟩,⟨Z486,Z1510,Z2367,Z3762⟩,⟨Z695,(R u34 Z1800 34),Z2733,Z3924⟩,⟨(R u18 Z981 18),Z2025,(R u90 Z2998 90),Z4025⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 (R u82 Z1331 82) 90),(R u124 (R u108 Z2261 108) 124),Z3589⟩,⟨Z541,Z1606,(R u127 Z2425 127),Z3813⟩,⟨Z779,Z1867,Z2793,Z3946⟩,⟨Z1069,Z2052,(R (R Z3200 u61 61) u64 64),Z4046⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1393 u95 95) u123 123),Z2309,Z3633⟩,⟨(R u108 Z600 108),(R u34 (R u1 Z1668 1) 34),(R u115 Z2525 115),Z3856⟩,⟨Z796,Z1903,Z2875,(R Z3966 u79 79)⟩,⟨(R u7 Z1135 7),Z2096,Z3325,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1217,(R u98 Z2152 98),Z3462⟩,⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),Z2344,Z3721⟩,⟨Z654,Z1753,Z2647,Z3906⟩,⟨(R u18 Z890 18),Z2005,Z2958,Z4007⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,(R u90 Z1271 90),Z2207,Z3525⟩,⟨Z512,(R Z1525 u26 26),Z2371,Z3767⟩,⟨Z713,(R u34 Z1812 34),(R Z2750 u125 125),Z3929⟩,⟨(R u18 Z986 18),Z2031,(R u63 (R u59 Z3030 59) 63),Z4031⟩⟩,⟨⟨⟨Z262,Z4147,Z262,Z262⟩,Z1341,(R u108 Z2267 108),Z3596⟩,⟨Z558,(R (R Z1629 u31 31) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3826⟩,⟨Z783,Z1875,(R (R Z2805 u86 86) u114 114),Z3950⟩,⟨(R (R Z1074 u81 81) u86 86),Z2056,(R (R Z3225 u125 125) u128 128),Z4051⟩⟩,⟨⟨(R u7 Z319 7),Z1411,(R Z2323 u125 125),Z3644⟩,⟨Z619,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z816,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2106,Z3337,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4101,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1231 u84 84) u86 86),(R u98 Z2160 98),Z3467⟩,⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),Z2357,Z3738⟩,⟨(R Z666 u79 79),(R u115 Z1778 115),(R u115 Z2679 115),Z3913⟩,⟨(R Z941 u51 51),(R Z2009 u71 71),(R Z2962 u123 123),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4123,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1280,(R u108 Z2250 108),Z3540⟩,⟨Z518,(R u90 Z1532 90),Z2377,Z3794⟩,⟨Z721,(R u98 Z1828 98),Z2756,Z3936⟩,⟨Z1038,Z2041,(R u124 (R u108 Z3111 108) 124),Z4036⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R u59 Z1356 59),Z2276,Z3614⟩,⟨Z565,(R Z1653 u95 95),(R u108 Z2462 108),Z3831⟩,⟨Z787,Z1886,(R u127 Z2841 127),Z3956⟩,⟨(R u18 Z1087 18),Z2068,(R Z3229 u128 128),Z4055⟩⟩,⟨⟨Z369,(R u124 (R u90 Z1424 90) 124),(R Z2328 u125 125),Z3661⟩,⟨Z626,(R u34 Z1716 34),(R u115 Z2624 115),Z3877⟩,⟨Z820,(R u98 Z1936 98),(R Z2907 u128 128),(R Z3976 u79 79)⟩,⟨Z1184,Z2115,Z3378,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1248,(R u59 Z2190 59),Z3493⟩,⟨Z459,Z1502,Z2362,Z3758⟩,⟨Z671,(R u115 Z1791 115),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u115 Z963 115),Z2016,(R u124 Z2992 124),Z4021⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4129,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u90 (R u82 Z1323 82) 90),(R u124 (R u108 Z2255 108) 124),Z3572⟩,⟨Z524,(R u90 Z1539 90),(R u127 Z2414 127),Z3803⟩,⟨(R u7 Z735 7),(R u108 (R u98 Z1840 98) 108),Z2778,Z3941⟩,⟨Z1048,Z2045,Z3177,Z4040⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨(R Z590 u44 44),(R (R Z1657 u95 95) u128 128),(R u108 Z2479 108),Z3849⟩,⟨Z792,Z1894,(R u127 (R u115 Z2849 115) 127),(R Z3961 u79 79)⟩,⟨(R u18 Z1095 18),Z2083,Z3318,Z4061⟩⟩,⟨⟨(R Z400 u71 71),(R u90 Z1432 90),Z2332,Z3680⟩,⟨Z632,(R u98 Z1730 98),(R u115 Z2633 115),Z3895⟩,⟨(R Z824 u79 79),(R u98 Z1948 98),(R u59 Z2914 59),Z3981⟩,⟨Z1191,(R u34 Z2125 34),Z3437,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,(R u108 (R u98 Z2145 98) 108),Z3456⟩,⟨(R u1 Z420 1),Z1455,Z2341,Z3703⟩,⟨Z651,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u115 Z2644 115) u123 123),Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,Z2946,Z3993⟩⟩,⟨⟨⟨Z150,Z4113,Z150,Z150⟩,(R u90 Z1265 90),(R u108 Z2201 108),Z3517⟩,⟨(R u90 Z497 90),Z1514,Z2368,Z3763⟩,⟨Z698,(R u34 Z1802 34),Z2745,Z3925⟩,⟨(R u18 Z982 18),Z2026,(R u124 Z3003 124),Z4026⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 (R u82 Z1332 82) 90),(R u108 Z2262 108),Z3591⟩,⟨Z546,Z1617,(R Z2430 u79 79),Z3816⟩,⟨Z780,Z1868,(R (R Z2801 u86 86) u114 114),Z3947⟩,⟨(R (R Z1070 u81 81) u86 86),Z2053,(R (R Z3201 u61 61) u64 64),Z4047⟩⟩,⟨⟨(R u7 Z316 7),Z1394,Z2313,Z3635⟩,⟨(R u108 Z604 108),(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u81 81) u114 114),Z3857⟩,⟨Z797,Z1905,(R (R Z2880 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2100,Z3327,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1218,(R u108 (R u98 Z2154 98) 108),Z3463⟩,⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),Z2345,Z3724⟩,⟨Z663,Z1764,Z2666,Z3907⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R Z2006 u71 71),(R (R Z2959 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4119,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1273,Z2211,Z3527⟩,⟨Z513,(R u90 Z1527 90),Z2374,Z3773⟩,⟨Z718,(R Z1824 u44 44),(R Z2752 u125 125),Z3930⟩,⟨Z1023,Z2033,(R u63 (R u59 Z3031 59) 63),Z4033⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4151,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u59 Z1345 59),(R u124 (R u108 Z2268 108) 124),Z3602⟩,⟨(R Z559 u79 79),(R (R Z1630 u31 31) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3827⟩,⟨Z784,Z1880,(R u127 Z2834 127),Z3951⟩,⟨(R u18 Z1077 18),Z2063,(R (R Z3226 u125 125) u128 128),Z4052⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1418 u26 26) u60 60),(R Z2325 u125 125),Z3649⟩,⟨Z620,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z817,(R u34 Z1923 34),(R Z2885 u64 64),(R Z3971 u79 79)⟩,⟨(R (R Z1180 u71 71) u95 95),Z2109,Z3339,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1234 u84 84) u86 86),Z2170,Z3488⟩,⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),Z2358,Z3739⟩,⟨(R Z667 u79 79),(R u115 Z1780 115),(R u124 (R u115 Z2681 115) 124),Z3914⟩,⟨Z960,(R Z2010 u71 71),(R (R Z2964 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4124,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 (R u82 Z1316 82) 90),(R u124 (R u108 Z2252 108) 124),Z3543⟩,⟨Z519,(R u90 Z1533 90),Z2378,Z3799⟩,⟨Z722,(R u108 (R u98 Z1836 98) 108),Z2762,Z3937⟩,⟨Z1043,Z2042,(R u124 Z3112 124),Z4037⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4162,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u59 Z1357 59),Z2294,Z3615⟩,⟨Z568,(R (R Z1654 u95 95) u128 128),Z2465,Z3832⟩,⟨Z789,Z1887,(R u127 (R u115 Z2843 115) 127),Z3957⟩,⟨(R u18 Z1088 18),Z2070,(R u127 Z3260 127),Z4056⟩⟩,⟨⟨Z393,Z1426,Z2329,Z3665⟩,⟨Z628,(R u34 Z1719 34),(R u115 Z2627 115),Z3878⟩,⟨Z821,(R u98 Z1937 98),(R Z2909 u128 128),(R Z3977 u79 79)⟩,⟨Z1186,Z2116,Z3417,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1259 u26 26),(R (R Z2192 u44 44) u47 47),Z3495⟩,⟨Z460,Z1503,Z2363,Z3759⟩,⟨Z681,(R u115 Z1792 115),(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),Z2019,(R u124 Z2994 124),Z4022⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 (R u82 Z1325 82) 90),(R u108 Z2256 108),Z3574⟩,⟨Z525,Z1542,(R u127 Z2416 127),Z3806⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,Z2781,Z3943⟩,⟨Z1063,Z2046,Z3197,Z4041⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R Z591 u44 44),Z1659,(R Z2485 u128 128),Z3850⟩,⟨Z793,Z1898,(R u127 (R u115 Z2850 115) 127),(R Z3963 u79 79)⟩,⟨Z1100,Z2088,Z3319,Z4062⟩⟩,⟨⟨(R Z401 u71 71),(R u124 (R u90 Z1433 90) 124),Z2333,Z3682⟩,⟨Z633,(R u98 Z1731 98),(R u115 Z2636 115),Z3896⟩,⟨(R Z825 u79 79),(R u98 Z1949 98),(R u59 Z2915 59),Z3983⟩,⟨Z1192,(R u34 Z2126 34),Z3439,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
