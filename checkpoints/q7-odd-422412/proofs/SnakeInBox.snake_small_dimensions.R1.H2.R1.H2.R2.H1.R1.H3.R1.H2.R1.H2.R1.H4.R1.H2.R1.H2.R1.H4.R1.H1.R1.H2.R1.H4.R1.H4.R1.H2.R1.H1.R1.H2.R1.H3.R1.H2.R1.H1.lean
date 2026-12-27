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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 130853696299178) (lf 5973385237) (lf 1958111)) (node (node (lf 936845490254913676) (lf 133057014022256) (lf 936845490254913676) (lf 936845490254913676)) (lf 12953526455) (lf 8191345281055680184474) (lf 3473729)) (node (lf 7969822190145161576596) (lf 116561924391106) (lf 1013431976446263456) (lf 3342711)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 1958095) (lf 12214255646))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 5839151127) (lf 3211535)) (node (lf 12013756563) (lf 1548349) (lf 139103322218715) (lf 3359055)) (node (lf 50031738707987) (lf 7047028807) (lf 130857454813382) (lf 100065222246416)) (node (lf 1008894837687255184) (lf 62127843434513) (lf 7852679267) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 123159127523406) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 1777753) (lf 3440927)) (node (lf 30238650343447) (lf 12953559197) (lf 9298167940976811344028) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 100067236438150) (lf 132505178579089) (lf 16980549875) (lf 123156980039726))) (node (node (node (lf 5301854225) (lf 128657491050586) (lf 5301854225) (lf 5301854225)) (lf 11437233557518980268054) (lf 123709622493337) (lf 3506479)) (node (lf 963870385950048390) (lf 1597507) (lf 1585320401323098192) (lf 3457387)) (node (lf 1318945) (lf 8634058124478159274122) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 128654538793098) (lf 118211795902611) (lf 66528306077785) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 16443416787) (lf 3195139)) (node (node (lf 5570207763) (lf 16912449656) (lf 5570207763) (lf 5570207763)) (lf 1531963) (lf 999919527894007962) (lf 3178821)) (node (lf 1269787) (lf 13893181639) (lf 16309379299) (lf 3219847)) (node (lf 53330676293649) (lf 114912858300615) (lf 62129722695761) (lf 1597470))) (node (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (lf 131953275027600) (lf 122610110881991) (lf 3277079)) (node (lf 1220629) (lf 68723570860077) (lf 139103053766861) (lf 3539279)) (node (lf 120407060603027) (lf 14027399367) (lf 1908841) (lf 13087408144)) (node (lf 352291) (lf 101553901283135817486237712) (lf 134706483585203) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 2007219) (lf 53332287348761) (lf 3178789)) (node (lf 30238650327047) (lf 1581121) (lf 15101321435) (lf 3490145)) (node (lf 86322065875085) (lf 129206509478091) (lf 130307900137643) (lf 13087473688)) (node (lf 7046832169) (lf 132506252353681) (lf 991319) (lf 133052584837166))) (node (node (node (lf 3154370567) (lf 128657893703776) (lf 3154370567) (lf 3154370567)) (lf 101167352135830) (lf 1008925627771322520) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 811075) (lf 12986944727638820388896) (lf 3309933)) (node (lf 53328528793629) (lf 7315529805) (lf 139104396091597) (lf 13087506460)) (node (lf 4094009387) (lf 133605092909203) (lf 1711436585663037532) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 128655746220096) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 14564368533) (lf 3326211)) (node (lf 5570256915) (lf 1414163272302936090) (lf 68725987057755) (lf 3293509)) (node (lf 50029859676187) (lf 13490512007) (lf 893029) (lf 3473789)) (node (lf 106113677893777) (lf 1071978771065200842) (lf 1657386792259289136) (lf 15033171998))) (node (node (node (lf 1138699) (lf 16107724912) (lf 1138699) (lf 1138699)) (lf 12282388627) (lf 122609976631447) (lf 3522841)) (node (lf 10268876947) (lf 68723839311901) (lf 123709890928797) (lf 3293523)) (node (lf 120409073868947) (lf 14564335817) (lf 13282196222757233557544) (lf 123154966773776)) (node (lf 368681) (lf 123709085573321) (lf 134156727763122) (lf 100067235512366))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 1548437) (lf 66526963769417) (lf 3309861)) (node (lf 118207768879251) (lf 1441187618913386528) (lf 14967070927) (lf 3195235)) (node (lf 121508719730829) (lf 129206375243915) (lf 1071985919098699946) (lf 123155503644696)) (node (lf 58827831894059) (lf 8855446076609772716176) (lf 712759) (lf 105565330604086))) (node (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 1558296054712582170) (lf 3473723)) (node (lf 101715631349911) (lf 1859779) (lf 123710025179345) (lf 3408241)) (node (lf 35736342749201) (lf 14027432139) (lf 138554573168844) (lf 123155772080156)) (node (lf 7315267629) (lf 8929188018558074372242) (lf 139104664527069) (lf 113262180548666)))) (node (node (node (node (lf 581639) (lf 138551351017536) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 1761367) (lf 3547567)) (node (lf 14161191059) (lf 103366643826858) (lf 68725987057741) (lf 3293511)) (node (lf 50029859659795) (lf 14430036103) (lf 15637995687) (lf 83572547584016)) (node (lf 123705863905425) (lf 53331750412365) (lf 1085498367919587504) (lf 16241279006))) (node (node (node (lf 352267) (lf 16912449603) (lf 352267) (lf 352267)) (lf 16308920467) (lf 999917878962176150) (lf 3490077)) (node (lf 117108525703317) (lf 139101174472891) (lf 139103053717661) (lf 3473755)) (node (lf 981886983818403986) (lf 14564270217) (lf 59930564976683) (lf 9664659472)) (node (lf 100617059360903) (lf 123709085573265) (lf 68727597867123) (lf 13087653934))) (node (node (node (lf 112160656171146) (lf 133055269191766) (lf 112160656171146) (lf 112160656171146)) (lf 1499191) (lf 119311441764505) (lf 3326251)) (node (lf 118209782145171) (lf 106115490054320) (lf 53332555800657) (lf 3309929)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 62129722712109) (lf 138548666662936)) (node (lf 129205167055019) (lf 63228026183699) (lf 8121131065) (lf 117659958689846))) (node (node (node (lf 97317584773257) (lf 16912449637) (lf 97317584773257) (lf 97317584773257)) (lf 35737953443865) (lf 121510733439131) (lf 3350935)) (node (lf 119309428072601) (lf 1745091) (lf 1013431976714764496) (lf 3539313)) (node (lf 35736342732825) (lf 14832771277) (lf 16175194287) (lf 10469965852)) (node (lf 3288719403) (lf 5973385299) (lf 139104597409980) (lf 12483076154))))) (node (node (node (node (node (lf 1138823) (lf 12885450816) (lf 1138823) (lf 1138823)) (lf 130853696299174) (lf 7852433429) (lf 1949918)) (node (node (lf 1204243) (lf 16107110512) (lf 1204243) (lf 1204243)) (lf 12416639129) (lf 999920078253867162) (lf 3506497)) (node (lf 7969822186296669536392) (lf 1630279) (lf 1013430876934635680) (lf 3424633)) (node (lf 35736342700049) (lf 1695823) (lf 1958063) (lf 12482723870))) (node (node (node (lf 891803995751907463) (lf 14630469699) (lf 891803995751907463) (lf 891803995751907463)) (lf 132503030849681) (lf 122610110882003) (lf 3424531)) (node (lf 14161240211) (lf 35738222026797) (lf 123709890977949) (lf 3408207)) (node (lf 50031738707979) (lf 5973352521) (lf 130857454813350) (lf 102264245534736)) (node (lf 1008911880453062800) (lf 62128917192781) (lf 7852679251) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 13825253454) (lf 13624254603) (lf 13624254603)) (lf 1515699) (lf 53332287348821) (lf 3473695)) (node (lf 47830836387863) (lf 16980123837) (lf 9298167940976811278492) (lf 3408225)) (node (lf 85837127663781805736280076) (lf 50033081278475) (lf 131407546245291) (lf 100065759117336)) (node (lf 3825541159) (lf 132506252353737) (lf 16443662549) (lf 11677769774))) (node (node (node (lf 5301985297) (lf 131956025983066) (lf 5301985297) (lf 5301985297)) (lf 101717107957911) (lf 123709622395033) (lf 3522863)) (node (lf 1253401) (lf 581699) (lf 1585320401323098144) (lf 3506539)) (node (lf 18144022470681) (lf 1679437) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 128655344099466) (lf 133605361361107) (lf 66527500640313) (lf 131953610063926)))) (node (node (node (node (lf 1597579) (lf 119859653066816) (lf 1597579) (lf 1597579)) (lf 62125695688749) (lf 14295916693) (lf 3227907)) (node (lf 3422740499) (lf 33539064422427) (lf 1810525) (lf 3195205)) (node (lf 17044376608787) (lf 113812943986823) (lf 133056612294850) (lf 3375485)) (node (lf 88521223381137) (lf 8781650092566125297862) (lf 1657386792527921232) (lf 13825064990))) (node (node (node (lf 110511187435657) (lf 15704342595) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 122610110881943) (lf 3375385)) (node (lf 1243039678253408274) (lf 68723570860061) (lf 121510733389981) (lf 3211601)) (node (lf 102814874558603) (lf 14564270279) (lf 66528037642313) (lf 113259361976336)) (node (lf 417827) (lf 123709085573325) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 909820593553113227) (lf 13825409102) (lf 909820593553113227) (lf 909820593553113227)) (lf 1548473) (lf 66526426882073) (lf 3195173)) (node (lf 47832447049751) (lf 35738221944865) (lf 15101321431) (lf 3514795)) (node (lf 121506572230797) (lf 113813212455051) (lf 1071986469458690250) (lf 113259898847256)) (node (lf 7046897705) (lf 8855446076609906966728) (lf 991287) (lf 11677925422))) (node (node (node (lf 5301854215) (lf 131956428636256) (lf 5301854215) (lf 5301854215)) (lf 828762948696850582) (lf 1794139) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 123710025212121) (lf 3342701)) (node (lf 18144022437905) (lf 5436448781) (lf 138554573168874) (lf 113260167282716)) (node (lf 7315234859) (lf 133605361344659) (lf 1711436585663037500) (lf 105565599039546)))) (node (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 16443482325) (lf 3350935)) (node (lf 5570453523) (lf 1414162721943142426) (lf 53332555816989) (lf 3342661)) (node (lf 32437539397651) (lf 14430101703) (lf 958565) (lf 3506557)) (node (lf 123705863938193) (lf 1071978771065200838) (lf 132507057856689) (lf 827422))) (node (node (node (lf 106507) (lf 16241942642) (lf 106507) (lf 106507)) (lf 16308953267) (lf 118211661586583) (lf 3244315)) (node (lf 117108257235091) (lf 11658900734477227884572) (lf 139103322218701) (lf 3342675)) (node (lf 120409073868939) (lf 15638077641) (lf 16175145161) (lf 128652524994576)) (node (lf 1315106069726691362) (lf 132505178595529) (lf 1099011914909499570) (lf 102266258800686))) (node (node (node (lf 112710479093899) (lf 14362124374) (lf 112710479093899) (lf 112710479093899)) (lf 2007229) (lf 53332287234073) (lf 3326245)) (node (lf 100615582834823) (lf 1441187618644951072) (lf 14967038159) (lf 3309923)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 1941613) (lf 128653061865496)) (node (lf 58827831861259) (lf 1728595) (lf 1684412238985347126) (lf 12214362166))) (node (node (node (lf 97316510998665) (lf 15704342629) (lf 97316510998665) (lf 97316510998665)) (lf 35737953558553) (lf 1558295504352788506) (lf 3506491)) (node (lf 119307280507017) (lf 696393) (lf 123709890961617) (lf 3457393)) (node (lf 53328528793617) (lf 14832738507) (lf 16175194347) (lf 10469810204)) (node (lf 7315365933) (lf 8929206032956583854226) (lf 139104664527037) (lf 117660227125306)))) (node (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 5973401683) (lf 3383707)) (node (lf 10403111059) (lf 103366643826842) (lf 68725987057693) (lf 3342663)) (node (lf 32437673615371) (lf 7896134315035445444742) (lf 16040878279) (lf 85771570872336)) (node (lf 123708011454617) (lf 53331750412361) (lf 1085498367919390896) (lf 983070))) (node (node (node (lf 614411) (lf 16913031292) (lf 614411) (lf 614411)) (lf 102816619585683) (lf 972895731106496662) (lf 3522845)) (node (lf 1237015) (lf 12685107357) (lf 139103053652125) (lf 3490139)) (node (lf 981886983818403978) (lf 15638012041) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 12282355879) (lf 132505178595473) (lf 68727597867093) (lf 113261375242286))) (node (node (node (lf 2080514059) (lf 14362280022) (lf 2080514059) (lf 2080514059)) (lf 3825655859) (lf 123709622509769) (lf 3359023)) (node (lf 118209782145159) (lf 106115490054304) (lf 53332555800609) (lf 3342697)) (node (lf 8117414155484147122316) (lf 8043708269824413548682) (lf 68726792478797) (lf 10469228572)) (node (lf 129204361715851) (lf 102158438002440724053245970) (lf 8121032793) (lf 119858981978166))) (node (node (node (lf 114910844559497) (lf 131957099724906) (lf 114910844559497) (lf 114910844559497)) (lf 66524816023593) (lf 121510733373595) (lf 3375425)) (node (lf 119309428007049) (lf 1679561) (lf 8302034753247350751392) (lf 3309941)) (node (lf 53328528777241) (lf 15906513101) (lf 1958123) (lf 138548935098396)) (node (lf 1360113478899417126) (lf 6241820755) (lf 139104597278908) (lf 128655343566906))))) (node (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 130853629149350) (lf 14564368595) (lf 3162371)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 106115288719513) (lf 999920078253801626) (lf 3522881)) (node (lf 7969822190145161576584) (lf 12027664485213765386246) (lf 1859683) (lf 3449251)) (node (lf 53328528744465) (lf 5436465227) (lf 16040714415) (lf 12885426206))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 119311441748167) (lf 3178773)) (node (lf 14161436819) (lf 35738222026781) (lf 139103053766869) (lf 3457359)) (node (lf 85231410240267290920763402) (lf 5436416009) (lf 130857454583974) (lf 105562780467216)) (node (lf 1008911880453030032) (lf 62128917192777) (lf 134706483716307) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 1548467) (lf 53332287348809) (lf 3490079)) (node (lf 30238650327059) (lf 139101174472861) (lf 9298154428528259072156) (lf 3440993)) (node (lf 103914654638235) (lf 99739700883462732043010058) (lf 130307900334283) (lf 102264782405656)) (node (lf 3825606697) (lf 123709085524113) (lf 16980549845) (lf 128654538260526))) (node (node (node (lf 3154370571) (lf 14630715482) (lf 3154370571) (lf 3154370571)) (lf 101717107859607) (lf 1008925627905638600) (lf 3162419)) (node (lf 48932092846103) (lf 614467) (lf 1585320401323032608) (lf 3539307)) (node (lf 18144022470673) (lf 5436448843) (lf 139104396091627) (lf 105563585773596)) (node (lf 1053944579064422538) (lf 133605361377491) (lf 13872496542763149099064) (lf 133053121708086)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 14832836821) (lf 3260675)) (node (lf 5570224147) (lf 1414163272303001642) (lf 53332555817045) (lf 3227973)) (node (lf 17044376608779) (lf 14430052551) (lf 827491) (lf 3391869)) (node (lf 106113677893785) (lf 999913480378728646) (lf 1657386792527921200) (lf 14362001438))) (node (node (node (lf 109960827576454) (lf 15705071722) (lf 109960827576454) (lf 109960827576454)) (lf 11289920813158002606098) (lf 119311441649815) (lf 3424537)) (node (lf 1243039678521843730) (lf 35738221912093) (lf 139103053766813) (lf 3162451)) (node (lf 120407060603019) (lf 15638012103) (lf 66528037642281) (lf 117657408552976)) (node (lf 811043) (lf 132505178595533) (lf 134156727894226) (lf 983075))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 1515669) (lf 66526963769429) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 1441187618913452080) (lf 15101321423) (lf 3539297)) (node (lf 121508719763613) (lf 129207314784459) (lf 1071986469458690218) (lf 117657945423896)) (node (lf 1400875) (lf 8265082710607389065360) (lf 942167) (lf 138550143057966))) (node (node (node (lf 5301985311) (lf 133055940280416) (lf 5301985311) (lf 5301985311)) (lf 101167352037526) (lf 1558296054712647754) (lf 3359035)) (node (lf 84628054252200188107194376) (lf 1663171) (lf 123710025212113) (lf 3285391)) (node (lf 35736342749209) (lf 7315628109) (lf 131957302051020) (lf 117658213859356)) (node (lf 4094042157) (lf 8929206034056162730178) (lf 1711436585662906428) (lf 12482797626)))) (node (node (node (node (lf 188423) (lf 133053792796736) (lf 188423) (lf 188423)) (lf 62125695688721) (lf 16443416725) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 103916399648923) (lf 68725718605853) (lf 3162439)) (node (lf 50031738724379) (lf 118211393151111) (lf 15638225095) (lf 3539325)) (node (lf 123708011454621) (lf 1071978770998051014) (lf 132506789224625) (lf 15704342558))) (node (node (node (lf 2885787659) (lf 983107) (lf 2885787659) (lf 2885787659)) (lf 12550824083) (lf 122609976533143) (lf 3375389)) (node (lf 10537312403) (lf 12953559227) (lf 123709890863261) (lf 3359067)) (node (lf 837755303000948874) (lf 14027399305) (lf 16108036296) (lf 131951059927056)) (node (lf 1368103) (lf 114912858284177) (lf 133605831098546) (lf 105564793733166))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 2007189) (lf 66526963769369) (lf 3162407)) (node (lf 118207768879239) (lf 106115557171377) (lf 1008928926708973774) (lf 3342691)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 68727060930667) (lf 131951596797976)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 8121131113) (lf 13087719478))) (node (node (node (lf 114908697043081) (lf 16107044965) (lf 114908697043081) (lf 114908697043081)) (lf 66524816023607) (lf 122610379350227) (lf 3522875)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 123709890961569) (lf 3482023)) (node (lf 53330676293663) (lf 15906480331) (lf 1974511) (lf 128653330300956)) (node (lf 7315234829) (lf 8929206034056095482002) (lf 139104664395965) (lf 119859250413626)))) (node (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 5973401623) (lf 3244301)) (node (lf 12013723795) (lf 103366643761306) (lf 123709890978005) (lf 3162443)) (node (lf 50029859659787) (lf 1646665) (lf 16040878247) (lf 9663922192)) (node (lf 123708011454609) (lf 62128917192783) (lf 1085498367650955440) (lf 16912449566))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 999917878962077846) (lf 3359007)) (node (lf 17044108140563) (lf 16980091067) (lf 9298167940976811344076) (lf 3539291)) (node (lf 981886983751221386) (lf 1663051) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 11745419399) (lf 132506252353741) (lf 13724918087124272316500) (lf 117659421818926))) (node (node (node (lf 5301739527) (lf 138552827412566) (lf 5301739527) (lf 5301739527)) (lf 3825655831) (lf 123709622509721) (lf 3408175)) (node (lf 819738705199775878) (lf 106115489988768) (lf 53332555735073) (lf 3359083)) (node (lf 8117414157133615890572) (lf 8634004080183119200394) (lf 68726792478765) (lf 10469269532)) (node (lf 129205167022219) (lf 120410953392339) (lf 8121032761) (lf 123157516910646))) (node (node (node (lf 936836693155217544) (lf 15704457322) (lf 936836693155217544) (lf 936836693155217544)) (lf 66524816023577) (lf 122610245066907) (lf 3408193)) (node (lf 6789122479188201341064) (lf 1745097) (lf 1013431976714764448) (lf 3342709)) (node (lf 35736342732817) (lf 14027432077) (lf 16040943823) (lf 286750)) (node (lf 97318524510375) (lf 7852433491) (lf 139104060407996) (lf 131953878499386))))) (node (node (node (node (node (lf 1597575) (lf 113262583201856) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 14832804051) (lf 3187075)) (node (node (lf 1812111379) (lf 16241328242) (lf 1812111379) (lf 1812111379)) (lf 12953526425) (lf 990912328639266970) (lf 3547567)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 13060808269526108487714) (lf 3187075)) (node (lf 53330676293657) (lf 1504246261309063238) (lf 1974385) (lf 548894))) (node (node (node (lf 110510650499207) (lf 15033172035) (lf 110510650499207) (lf 110510650499207)) (lf 105564995960976) (lf 119311441748119) (lf 3277077)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 121510733455517) (lf 3490127)) (node (lf 102814874558611) (lf 7047159881) (lf 130857051930790) (lf 9664225296)) (node (lf 319523) (lf 62128917192721) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 1466517) (lf 66526963769431) (lf 3522847)) (node (lf 47830836371475) (lf 16980091037) (lf 9298167940976408625308) (lf 3473761)) (node (lf 121506840682651) (lf 120410416455883) (lf 130307900334251) (lf 105563317338136)) (node (lf 3288670217) (lf 132505178546321) (lf 991347) (lf 131953073193006))) (node (node (node (lf 5301854219) (lf 138553095848026) (lf 5301854219) (lf 5301854219)) (lf 101167352135846) (lf 977398781112287384) (lf 3309875)) (node (lf 48932092846101) (lf 680003) (lf 1585320401054597152) (lf 3244397)) (node (lf 35736342749213) (lf 7315497035) (lf 132507057873101) (lf 10469531676)) (node (lf 3288703019) (lf 120410953375891) (lf 2072701) (lf 12214796342)))) (node (node (node (node (lf 106662426919046) (lf 12885729344) (lf 106662426919046) (lf 106662426919046)) (lf 62125695688745) (lf 16443449557) (lf 3293443)) (node (lf 3422773267) (lf 1414163272303001626) (lf 53332555817037) (lf 3260741)) (node (lf 32437673631771) (lf 118210990497927) (lf 860261) (lf 3416479)) (node (lf 123705863938201) (lf 1071971074416656582) (lf 1657386792527724592) (lf 14630469662))) (node (node (node (lf 109961364447366) (lf 16107044931) (lf 109961364447366) (lf 109961364447366)) (lf 12550856883) (lf 122609976631495) (lf 3490073)) (node (lf 86321931657363) (lf 68723839311917) (lf 139103322218709) (lf 3277139)) (node (lf 120409073885339) (lf 13490512009) (lf 62129453998121) (lf 119856431841296)) (node (lf 368675) (lf 114912858316945) (lf 134156727894194) (lf 16912449571))) (node (node (node (lf 9887797121270329483274) (lf 119861129461846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 2007225) (lf 53332287332377) (lf 3260709)) (node (lf 100615582834835) (lf 1441187618913452064) (lf 14967070935) (lf 3162467)) (node (lf 121506572181645) (lf 120410282221707) (lf 1071986469458493610) (lf 119856968712216)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 942135) (lf 102266795671606))) (node (node (node (lf 9961593105863934033926) (lf 15033368672) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 100617260679318) (lf 1558296054712647706) (lf 3391803)) (node (lf 88520954929289) (lf 1728707) (lf 123710025212065) (lf 3375473)) (node (lf 53328528793625) (lf 7315496973) (lf 138554371817676) (lf 119857237147676)) (node (lf 3288702989) (lf 8043744303020015894674) (lf 1711436585126035516) (lf 13087752250)))) (node (node (node (node (lf 319495) (lf 12885884992) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3514795)) (node (lf 10403094675) (lf 846779546229620890) (lf 68725987057749) (lf 3211591)) (node (lf 32437673615379) (lf 13893165191) (lf 15638225063) (lf 3383707)) (node (lf 106113677861009) (lf 1712209) (lf 1085498367919587536) (lf 16107044894))) (node (node (node (lf 221195) (lf 1597560) (lf 221195) (lf 221195)) (lf 16308986035) (lf 999917878962176198) (lf 3391773)) (node (lf 10537345173) (lf 106115557187741) (lf 139103322218653) (lf 3391835)) (node (lf 981870491076804746) (lf 15638143177) (lf 1925227) (lf 133050571571216)) (node (lf 10846928731713944436742) (lf 132506252353743) (lf 2007157) (lf 11677491246))) (node (node (node (lf 112159850864778) (lf 131955757547606) (lf 112159850864778) (lf 112159850864778)) (lf 1098981675520901268) (lf 123709622509781) (lf 3211559)) (node (lf 118209782161559) (lf 106115288670369) (lf 1843297) (lf 3211625)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 62129722712141) (lf 10201530392)) (node (lf 102816082649227) (lf 63228026216531) (lf 8121131097) (lf 113261912113206))) (node (node (node (lf 114910844559501) (lf 983141) (lf 114910844559501) (lf 114910844559501)) (lf 66524279136281) (lf 121510733439179) (lf 3326269)) (node (lf 119309428007061) (lf 1646787) (lf 123709890896033) (lf 3506545)) (node (lf 18143888220177) (lf 13758980237) (lf 16175194319) (lf 131951865233436)) (node (lf 1433647) (lf 1744981) (lf 139104597410012) (lf 123157785346106)))) (node (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 5839151175) (lf 3162383)) (node (lf 14161207443) (lf 102816283967642) (lf 123709890977997) (lf 3195211)) (node (lf 50031738740763) (lf 5973286983) (lf 15235342503) (lf 95667175669776)) (node (lf 864779649611399312) (lf 53331750412305) (lf 1990771) (lf 11677319203))) (node (node (node (lf 10403029131) (lf 119860592590926) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 999917328870719638) (lf 3408159)) (node (lf 17044108140551) (lf 139100906021021) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1286173) (lf 50033081294923) (lf 1630362445917274154) (lf 10200793112)) (node (lf 12282290311) (lf 123709085556881) (lf 139104664576213) (lf 119858445107246))) (node (node (node (lf 3154370577) (lf 123159932829786) (lf 3154370577) (lf 3154370577)) (lf 3691405335) (lf 119311441666201) (lf 3457327)) (node (lf 963853893275631750) (lf 106115221553312) (lf 53332287299617) (lf 3391851)) (node (lf 1288047087694594070) (lf 8634058123378647646346) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 102266259726474) (lf 133605092925651) (lf 8120901689) (lf 12214640694))) (node (node (node (lf 936845489248239752) (lf 138554169589866) (lf 936845489248239752) (lf 936845489248239752)) (lf 11511308765289750265880) (lf 999920078253867210) (lf 3440961)) (node (lf 7969714099905612644488) (lf 1745101) (lf 1013431976714698912) (lf 3252619)) (node (lf 53328528777233) (lf 15906611405) (lf 16040943791) (lf 11677319198)) (node (lf 1071953480082866342) (lf 7852466261) (lf 1139544861982818492) (lf 12483231802))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1582445c3e5086d 0x8743da488d8a22 0x84c3924215842a 0xe1a10ac2150e3e) (w 0xcc4180488f873a 0xe5419483909123 0x225638b863c9127 0x22660af88978cf6)) (q (w 0xb4244dc7170cf5 0x1d5244ec15f112e 0x227e441886b08aa 0x5d4450c11f02bd) (w 0x228e432879b0ffe 0x1a0a342c6190d09 0x229632282d30c2e 0x19fc381c7050e05))) (q (q (w 0x22a62848520914f 0x196a455c45f0601 0x5d4273465b8e2e 0x22be44a86c0915b) (w 0x1c72336c7170cd9 0x1942458c797074e 0xbd40d986910d7e 0x22d61a9847e9167)) (q (w 0x224245bc27104d1 0x22ee1c988b986e2 0x1bba45ec3710725 0xed418048bf8e2e) (w 0xd2c18048c1875e 0x191e30c86469187 0x158434686ff0dcd 0x764102456185ea)))) (q (q (q (w 0x34c0dc826c918b 0x23261cb8392918f 0x1dda465c21305a5 0x9a2466c8630926) (w 0x17243de48cf8176 0x17443f348d18f96 0x172c3ec48d38b92 0xe523ecc8d310b6)) (q (w 0x5c439848bb9176 0x178c2c848d582ea 0x1b0437782d309ce 0x90400745e38cf6) (w 0x1924383866491af 0xb32332c1b3045a 0x14b42c648d9854e 0xcc421e420f841e))) (q (q (w 0x19b433d48db8652 0xa9c167828d11bb 0x15942cb48df82ea 0x13fc20288b891c3) (w 0x1324242848309fa 0x23960dd852291c7 0x239e386870f0d85 0x1b22474c821001d)) (q (w 0x23b634188eb8d96 0x23c616888ef89ca 0x1402352c6f50d49 0x1b2c35348f38786) (w 0x23d645784e48d4f 0x23de386870f0cf9 0x23e6094812d001d 0x1b0447dc7170d69))))) (q (q (q (q (w 0x23fe30b867291fb 0x18fc337c70f0cdd 0x23fe47f86ba9203 0x23e63f788f90fe9) (w 0x4ac412c825001d 0x23e647c812f024e 0x3a481c8fb0e15 0x201400749059076)) (q (w 0x2426414800e920f 0x193a485c7ef001d 0x2ac0d986270dda 0x189e189838a8157) (w 0x243625984af0601 0x22aa487c1d10f29 0x23b416848ab88b2 0x197e30a865e9223))) (q (q (w 0x4e609d80090271 0x4d209dc3ab0601 0x11fa489c00b001a 0x19a248ac2ed05de) (w 0xa3a334c67b0e2e 0x172444449178456 0x22fc31e491990ba 0x246e2e587d68c7b)) (q (w 0x17443e8491d9096 0x17443c6491f9012 0x1f5400749218f02 0x198e30c86629247) (w 0xc02492c1bb04dd 0x1c3c38649278952 0x191630b86448e1b 0x6cc33587090c95)))) (q (q (q (w 0x21442e4886e8cd7 0x24ae34482f49253 0x24b63f985c90ffd 0x24be3c685c90f35) (w 0x1e6a498c45d0fb1 0x24d63c089338b96 0x184e0d986130ca5 0x194e14d80450531)) (q (w 0x10fa49bc3e70871 0x205249cc2eb05de 0x205a49dc8170b8e 0x21ba49ec7d10b96) (w 0x139449fc7dd0b96 0x205230bc6170d92 0xb6240ac8090b9a 0x14242a649418442))) (q (q (w 0x251626686029287 0x8844a3c1bb0405 0x252e38b86a09293 0x1c3c35b494d8d82) (w 0x254628485b4929f 0x99a4a9c3130725 0x11fa4aac1bb048a 0x160c292495786aa)) (q (w 0x6ec10249598376 0xa9c152877a92b7 0x1d7c15887cc92bb 0xbac178852692bf) (w 0x21dc335827e92c3 0x19ae3dc800e84ff 0x8024b1c81d001d 0xf8421c496583ae)))))) (q (q (q (q (q (w 0xa624b4c45912cf 0x9a24b5c2b5045e 0x16724b6c0cf0476 0xf424b7c331066e) (w 0xe4c1ca833106e2 0x25c630a86f287a3 0x25ce3de84470f95 0x1dc4438849510bd)) (q (w 0x1c5e38b86dc92eb 0xaac4bbc1d10521 0x25ee103820292f3 0xb3c36ec89b0db9) (w 0x25fe47b82ce92fb 0x2606121824b0535 0xa3a4c1c67b059d 0x18124c2c2cf11ba))) (q (q (w 0x432489878e0e 0x81c2cd49898366 0x181c30280009317 0x181e38686f08c0b) (w 0x80a378c01f0725 0x9d43ab401b8036 0x2374167498d84e6 0x237646e8290931f)) (q (w 0x26463ff81d10f95 0x264e3d882750f69 0x19d21d9c3b30601 0x19b438546198c32) (w 0x26561ab83948ceb 0x265e02280470aa1 0x1a824ccc3530729 0x185434046a1917e)))) (q (q (q (w 0x22fe0ec82008c2b 0xb4c30ac6150de5 0x15942fb46f38b1e 0x249e25289269337) (w 0x17c398499d88fe 0x120a4d0c791133f 0x1bd437049a38262 0x17da4d3c671134b)) (q (w 0x17ea4d4c5fd04a6 0x74429f49ab8586 0x14fc4d38290935b 0x1b7e38786de934f) (w 0x12224d7c5330b2d 0x1ab24d8c2ed05de 0x1a72356c6890e0e 0xbd41a286890e0e))) (q (q (w 0xede1db84f88d3b 0x205a4d9c5550bdd 0xc241c9427784ee 0x116c183843c936b) (w 0x26e61f28488936f 0xe524ddc5550b1d 0x189a4dec5810626 0x127c18046278b02)) (q (w 0x27061558764937f 0x270e00e8021087d 0x10e44e2c40d0601 0x8024e3c37911b6) (w 0x103c18049c9808a 0x115c22d83009397 0x273e18a843e939b 0xc024c5c5531315))))) (q (q (q (q (w 0x12744df49d1880e 0x2756023839093a7 0x4ea4ebc1db0409 0x16141ca413b8762) (w 0x276e3a4800e93b3 0x277616f824b05b9 0x186e30d870b0bdd 0xbd400089870d11)) (q (w 0x10e420384fc930f 0x27861e1830093bf 0x13f24f1c23d04dd 0xa7a4f2c50106f2) (w 0xcc427e49e7847a 0x103c2fb49e989fe 0x27b611482de93d7 0x130a488c91109c5))) (q (q (w 0x139a260c4c105fe 0x11c1ca44c3874e 0x27c636586f693df 0x8f414d824b04d1) (w 0x27d61f2843893e7 0x138a4fbc4130b59 0xcac21c49f98892 0x17c39049fb887e)) (q (w 0x15ec4a149fd8f62 0x27fe10f82009287 0x57c500c8af09c5 0x11fc084848b1407) (w 0x28161f284cf1372 0x281e24483730905 0xa5605082950269 0x16d2504c0c302bd)))) (q (q (q (w 0x8c41344a0b847a 0x283e387863e941b 0x28460ce83bf09fd 0xcfe19f8343130d) (w 0xd0e19983290a49 0x2824480c9010521 0x11c1ae4a13821e 0xb3a50ac48308fe)) (q (w 0x64c1e74a178562 0xbfc17e84f909fa 0x11b430d86b4879f 0x10cc21684168c37) (w 0x286e2aa853a9433 0x1ada50ec18d05b5 0x11c445086b7941e 0x11841804a0f823e))) (q (q (w 0xef44f04a1f88c6 0xd040888470877b 0x1b8437a86b893c3 0xd042a0846d0dc3) (w 0x92412982988deb 0x288e45784e69443 0x1cf2512c10f02bd 0x10fa513c71902ca)) (q (w 0x11c2514c4d30626 0x23f42714a2b8922 0x1b22517c46f145b 0x86c2c646c993e2) (w 0x28c611e85ae93e3 0x16d2296c52d13e1 0x16b24f8c5ad0492 0x25341c34a338b86))))))) (q (q (q (q (q (q (w 0x18438f494d89ce 0x288e511815e946b 0x139a51bc39d0b15 0x11542714a398736) (w 0x28f616282da9477 0x138a51fc16f0e81 0xafc3af4a418d86 0x124424987cd1487)) (q (w 0x1a4e34982f4948b 0x2872523c1010e81 0x842914a49858a 0x29362be86029497) (w 0x1402527c0d70e81 0x1843bf4a518332 0xa1c16f4a538e3e 0x295e457815e94ab))) (q (q (w 0x1b3452cc685142d 0x10dc00f843894b7 0x162c36484e094bb 0x29860cd82da94bf) (w 0x163a531c6a10b15 0x14244f84a65873a 0x29a647e84e494cf 0x13e2535c0cb02bd)) (q (w 0x1d02536c37f06f6 0x1c1c3444a6f8332 0x2952344c2f50d9e 0x1ed438f8741044a) (w 0x5840ba817302de 0x29c604f826894ab 0x1542539c57b0c05 0x90c2d74a7583be)))) (q (q (q (w 0x1a3634682f494ef 0x175c2c586070bd1 0x1b0427046078bb6 0x148c010831a94f3) (w 0xc5c2934a7b8a42 0x29fe29a852094fb 0x2342540c5290b15 0x29fc5338a73085e)) (q (w 0xa6a541c5090af6 0xf7c4684a8584a6 0x2a0c2b38301150f 0x1392544ca670f72) (w 0x28fc3bf4a8b8d82 0xa4e08f8292947f 0x16c2546c3bf14a5 0x47c2384a8f8466))) (q (q (w 0x10fc06b84689523 0x1a4417a4a93886e 0x2a5628285ac8d23 0x2a5e13e8179059d) (w 0x47c0888a430f65 0x1ab635682f49487 0x5cc3da82250e3d 0x1b2c35d4a9982ea)) (q (w 0x2a6e09984888d77 0x105a35ac89b0d69 0x296c271489b8172 0x152c024835a94b7) (w 0x9f45274a9d8a9a 0x17da4c9c7b51326 0x17dc3e64a9f895e 0x10ea550c48b0922))))) (q (q (q (q (w 0x17da551c3030176 0x13341db4aa5921a 0x2a9e1898436876f 0x2aa63da819d0e3d) (w 0x2aae134801d04cd 0xc6a1f7c2ef07dd 0xbbc1f9431b85d6 0xd6e176835a87e7)) (q (w 0xfc21f6c2ef07d9 0xbbc1fa43f185de 0xd7e176835e87eb 0xd821aec2ed06b9) (w 0xbb445c436185da 0x26e626789b89173 0xc12313c4d30c4d 0xb941a2430585c6))) (q (q (w 0x14c62878530868b 0x8b22dec5130b79 0x14442b1422d8356 0x157e288855e8ac7) (w 0x7521edc2e707b5 0x69c0db41d58352 0x6de0d68506834f 0x2592283c0d112d1)) (q (w 0x13444ab49658b0a 0x25a626989ce92af 0x22d24dbc4cb136d 0x6ac33248b589a2) (w 0xb5616a89548357 0x271a13fc7ad04fd 0x12c41e746659272 0xcfe172833e879f)))) (q (q (q (w 0x2307c60f0001 0x182400046118c22 0x182e30580008c13 0x252000c60d0001) (w 0x19240d940958c46 0x188e32581b28c1b 0x6ca324c64d0365 0x19440d9464b8c9e)) (q (w 0x193634582f48367 0x174a17ac68f05e9 0x1c3c31b45d38e02 0x18b6382862c8c6f) (w 0x18ba04ac7050129 0x1b2c31c462f8d96 0x18c634386308c73 0x1b3a31dc6870c75))) (q (q (w 0x1c1c34a464f8e0e 0x187e383861e8ca3 0x1b4232ac7070ca9 0x1c2434f46878e12) (w 0x182638486088d17 0x1932311c7090c45 0x1bfc305464d8e12 0x192637f86488c17)) (q (w 0x2346c6ff0d19 0x1bb432540018dda 0xbd637682f48c97 0x1ac2347c6bf0d31) (w 0x1afc30746958d7e 0x1a4635f86908c1f 0x19da32cc6790cb1 0x19e430846778cf2)))))) (q (q (q (q (q (w 0x143417481b68c23 0x1436178800e836f 0x275a33cc2e1001d 0x1e2400746998afe) (w 0x1ac6419800e8d3f 0x3a35fc831001d 0x20dc00746cb8ed2 0x1b46394800e8d9f)) (q (w 0x9a2376c1631425 0x16bc29381c1049e 0x1404f80a50636 0x13241ad82ff07de) (w 0x12453984cb099a 0x14244a1857b0a96 0x1a8a37fca8914ce 0xa941674701929e))) (q (q (w 0x1c1e1bf859a8e0b 0xb4a384c0610f75 0x1140f0470f84fa 0xa6c02281369067) (w 0xa2e145853e92ab 0x271e16886150b1d 0x199a4e7c19d14a5 0xe424ebc22d0c1e)) (q (w 0x101c4fb4a13868e 0x16bc20485b493ef 0x2abe20c88d0955b 0x1eec558c5810c05) (w 0x2ad62ba86029567 0x146c3014ab78f8e 0x2ae655787bd086e 0x2aee206840713ee)))) (q (q (q (w 0xc0455c845711a1 0x22843bf4ab98f72 0x172c3d8823d0f66 0x2ec1c386a90c8e) (w 0x1ef421b84390606 0x28543df83410b92 0x13e41cb87cb0f76 0x2aec20784fd02c2)) (q (w 0xc0455c85ad155a 0x2aee37f87c50f72 0x103c55d8aa711a1 0x1ee41808ab90b5a) (w 0x2a1e3dc8301150e 0xb4254fc56d153d 0x11c255cc21512be 0x125408a85ef1206))) (q (q (w 0x132c4684abb8556 0x2782543ca87157b 0xf4c54a4abf892a 0xe4254ac4730a76) (w 0xac45544ac186e6 0x23ec38585ef00c2 0x27942aa877f13c2 0x2adc25a875f0916)) (q (w 0x2aa454684f89553 0x2aa6282853a951b 0x85413e83a10de5 0x63c0c987410e3e) (w 0x2a1a379c1610f6a 0x2a3637f87c5151a 0xeac2c08ac109f1 0x2a365438a8d0f76))))) (q (q (q (q (w 0x28d255bc09f07dd 0x2a32560c75f0326 0x2941f74a8d957a 0x2b1628285b49587) (w 0x2b1e0db86110da9 0x286c0358067017a 0x1ae432389a502be 0x4444f081630d7a)) (q (w 0x13fa564c341092a 0x12d41df8acb8326 0x2b243af8a35159b 0x1edc468845d0e82) (w 0x1f143e3859f0f3e 0x1bfc5468a870efe 0x189c3dd4a359566 0xb6a546c33d0682))) (q (q (w 0x2af451a4ac98582 0x2b3e30886b2946b 0x16c251acab51469 0x2b4e1158ad187a6) (w 0xa6251acabd1469 0x1eea56ac29b1066 0x2a1c1df83ab14a6 0x1c7c558870895af)) (q (w 0x2b662598a110efe 0x2f41fd852b130d 0x11cc2f28067002a 0x23ec381815f08e2) (w 0xb3c33d867f112a 0x17f42db82a11486 0x1edc3e187b9154a 0x1f3425983630f3e)))) (q (q (q (w 0x2b6e13e8a87146a 0x19ec47d87171529 0x154c15085f3059e 0x2a5611e8ad48be7) (w 0x14ec11583d31589 0x23ec38b828f08e6 0xa94167867b0cda 0x172c3d88a950f66)) (q (w 0x1bcc3af81110be6 0x16043dd8adb0aa6 0x5842208a8d0c06 0x2b643da827d09fe) (w 0x11743a087cb0f8a 0x2a1c2598ad709f2 0x1f1c4688a350f9a 0x17922f9c77f0dfe))) (q (q (w 0xa8429482cf114e 0x2a942fe85970b6e 0x9f42f985750ad2 0x5843a08ad90f6a) (w 0x13e427f844108ba 0x12cc3dc87cb15ae 0x23445438a350f9a 0x47c3bf45f3957a)) (q (w 0x22de11588b6914f 0x14ea51ac5551575 0xae42fe4a8d8dbe 0x11fc1a38708957b) (w 0x1c7c3bf846707ca 0x13fc17f8a110336 0x66e264849f09f2 0x1c7c38485811425)))))))) (q (q (q (q (q (q (q (w 0xbfc23381990efe 0x132424f84f909fe 0x2a1c2f987bf15ae 0x1b9452c875e88cf) (w 0x5842aa8a1b0de6 0x36c33546f38f6a 0x165c28a843f01b2 0x1ec437987c70aea)) (q (w 0x1f344f885050b96 0xe1a379c7cb0f8a 0x10fc29d83030b12 0x57c2da80bb0a0a) (w 0xa56084877f052a 0x165a2c4c3190cd5 0x14a414a87c70aea 0x252c38b87030bca))) (q (q (w 0xb3c33d867f112a 0x17f42db82a1028a 0xdd43dd86f3154a 0x9f419e834f068e) (w 0xf943a08a0708fe 0x66c3da846708ba 0x13fc27c81610882 0x132437f87c50f72)) (q (w 0x2a1c2f987bf093e 0x10e20a2cad70f96 0xfa421f419b81ae 0x119e18c843e852b) (w 0xe1a2f9c3d9067d 0x1a1416746f38606 0x1c262e387ca8dff 0x29660a28a138f92)))) (q (q (q (w 0x186a543ca8d0d45 0x11ba546c5550682 0x225c1674aa58d6e 0x1a841c34ac582be) (w 0x10540ab46a18b16 0x290c08885fb0ebe 0x9f452344158212 0x291e3da82711326)) (q (w 0x233a56bc0bb0879 0x1a4437448cf8456 0x1ba60f9855f8abe 0x10e452e809b0cd5) (w 0x26c023866a95b3 0x10e452e847f0906 0x2b760c98a5295b7 0x293256fc5550b15))) (q (q (w 0x92c2fd4a4d899a 0x2b8e084815e95c3 0x2b9616986150b21 0x2b9e088849508dd) (w 0x1ed410a870f0e81 0x1c3e0b08195031e 0x1c3a574c2530bf9 0xa1450e470f8326)) (q (w 0x2bb610382dc95d7 0x16fc5508a890ad9 0x2b3a577c7b90602 0x74c04883db0032) (w 0xe1c3d9846d08e2 0x141411e83410a82 0x299c2d685b10f8a 0x23442e487b107be))))) (q (q (q (q (w 0x252c47d87170b96 0x16fc57784e10d82 0x1edc3dc830107ee 0xe743e487cb0f3e) (w 0x2a8c5114acf8f8e 0xb6a551c39d129a 0x1ed43a082c5050a 0x2a8a578c17502de)) (q (w 0x17dc2fe85a51486 0x1c5c282853b0aa6 0x139c18186c114fe 0x18043bf8af1129a) (w 0x2a8e1a087c7073a 0xc0c06b8a3f1299 0x28fe1ce84370872 0x424521805302b1))) (q (q (w 0x23ec06d84730cd6 0x139c18186c1087a 0xfa43bf8af1129a 0x1ec45518a3f07a6) (w 0x122c249875f0b96 0xd043e587c7073a 0xbcc1ed40538f7e 0x184434d86b3060a)) (q (w 0x11c400c80370122 0x23ec51fc88f08da 0x14c27086c11296 0x1f243cf87b70682) (w 0x1efc56787c7073a 0xd442c440538832 0x15ec1f4854b14fe 0x1f145448a670a12)))) (q (q (q (w 0x2b3c3e488d100a6 0x1dfa029c7bb0f7e 0x77c2a645899486 0x2a842fe85a5148a) (w 0x7ac2b14a458916 0x2aa2551c5410a76 0x17045504aa98aa6 0x1bfa579c569159f)) (q (w 0x1d04372818704fa 0x141405c853b0f6a 0x105c2a982a1058a 0xf7c55085fb0b5a) (w 0x1d7c57983010b7e 0x105e3dc848b0926 0x1ed437fc1811221 0x166c3af82070586))) (q (q (w 0x17e41bc84bb0542 0x17042b485750bee 0x1ab635683da95eb 0xc042df83df151d) (w 0x1ec420b8af5151f 0x1f243dc83410b96 0x16941a8854a95ef 0x266a522caa1148a)) (q (w 0x14242a583730b82 0x299c2b983df0602 0x1ee457b87c51512 0x11b2550c7c90f96) (w 0x2a844684af78682 0x1f343df87bb00a6 0x2a8600c830480a7 0x23ac2704af9911e)))))) (q (q (q (q (q (w 0x166c54c877e95f7 0x138427183971533 0x1f042e3805295fb 0x184434d40538f96) (w 0x12ec1804aff8032 0x2c0e2fe8b018972 0x5d43af87b5058a 0x1d7a582c7b902d2)) (q (w 0x10564f084150972 0xa8452382550bf1 0x8943da82d105a6 0xe7c2cd871f040e) (w 0x1d7a523c4e5072e 0x1ee40888a431606 0x11b2521c4710efe 0xc0c47d843b07a6))) (q (q (w 0x162c35080d70dde 0xd042e585db0f62 0x1d042a98a890f8a 0x11b2350c39d08aa) (w 0x15ec1e9854b067a 0x290a581ca670a12 0x290e58187c50682 0x1394582cb050efd)) (q (w 0x1a84521894f0d86 0x11c2350c7bf073a 0x14ec37186bb082a 0xf7c2d685050efe) (w 0x1f1418083410b7e 0x1ee42a98a890ad2 0x1b0c5828a46882b 0x290c35e894f0d0a)))) (q (q (q (w 0x1a843e384150aea 0x1f2c4b987bf0f76 0x10563e687090f92 0xd042ed8a6315f1) (w 0x11442a98a890f8a 0x15ec52246a1888e 0x29163e48aef14ce 0x2be416786850d51)) (q (w 0x29143e283410bbe 0x17f415082c50f6a 0x1f2422387c70d42 0x1d7c26c84db0916) (w 0x123c32686970926 0x114422687b70f86 0x16fc1ef889a89b7 0x291655083869137))) (q (q (w 0x226c523caf30601 0x122c249875f09b6 0x1d0438487c9082a 0x1ee4029897308aa) (w 0x1efc3dd87cb0f82 0x24430840538f9a 0xf400c84158d36 0x223c2368471007b)) (q (w 0x14ac1a0853f15f2 0x154c5448a5f0f8a 0x226e1ce879f0f6e 0x23ec4a585c91486) (w 0x171c3e486c10e2e 0x1f04220839d09c2 0x298e3e687cb0f8e 0x1b4c57c81b7150d))))) (q (q (q (q (w 0x2a1e32686910d2e 0x23ac2738af10efd 0x2a1c295858b0dee 0x1f141a085cb0f62) (w 0x1edc3e185531512 0x1f1c1ce87cd0f96 0x119456787c90832 0x1c243e48aef05fe)) (q (w 0x123c24684930ebe 0x1f343dd87c114c6 0x10344f544658882 0x298e12285b093d7) (w 0x16fc20684050bf6 0x2b3e3dc85690602 0x27ac180844115e9 0x1c243e487b9159e))) (q (q (w 0x14c23287cd0f82 0x25f429d4acf8f7e 0x1d04282818704fa 0x2bbe3dc88ab0b5a) (w 0xa8416287b511a2 0xd042df84050bf6 0x2a242b487c50602 0x1eec3e587b90aa6)) (q (w 0x2bd63e687c90f7e 0x1f2457a89eb148d 0x122c249875f0e12 0x1ee40298465159e) (w 0x14e3e687bf0f82 0x19341c386971541 0xb3a232c45109b2 0x10bc53f49eb830e)))) (q (q (q (w 0x171c54187c8948f 0x10da541c7cb0f8a 0x11b4550c30307a6 0x27c1f94acf911e) (w 0x148257ac43d086e 0x2be618685750a66 0x11ba52aca550efd 0xb72582c10907a6)) (q (w 0x2bc43af4b07844a 0x1dfc578c16102d2 0x162c37b88eb09ca 0x154c2e585db0f62) (w 0x5845344b09873a 0x135c1c180531486 0x1c243e487cd08d6 0x1f142848a9c9617))) (q (q (w 0x1b0447d846d0682 0xf4c3bf8af109ca 0xc3421e843b0c02 0x1ec406b8b0b05f6) (w 0x1ee43e68b090b96 0x25cc220846b0706 0x11543a087090f92 0x2bc63e3839d0f96)) (q (w 0x15ec54182fb1539 0x154c2aa87c50a12 0xe0c3dc8af10c0e 0x1c243e4846b0f96) (w 0x2be2541c7c7073a 0x2441ed4af18a12 0xcb419485969613 0x166c1998598961b))))))) (q (q (q (q (q (q (w 0x2c465788a88961f 0x2a3e3dc8569151d 0x6dc1ed86950da5 0x28ac236853b0122) (w 0x17a438588fb0e2e 0x2c4e14182688d2b 0x2be4186843b0b56 0xd0434a87cd151e)) (q (w 0x1f242a98b110f8a 0x6fc2934a8f81ae 0xd441f4866b0632 0x14242a58a9d14ce) (w 0x1ed21a8c5750f72 0x2c56103822505a6 0x1af42cd871f0d0a 0x290c1cb84df073e))) (q (q (w 0x177c3e487cd1616 0x172c3d88a8f0aea 0x11543a08a830bae 0x25cc3e58447089a) (w 0x11b2521c7090882 0x1c7a584ca2b1612 0x137c1cf859b162a 0x1a143528a45072e)) (q (w 0x1abc58486bd0d72 0x156c32682f50d2e 0x15d43db87c30d2a 0xa1411342f58682) (w 0x165c2d583c704d2 0x2c3c2998af90876 0x1f1417a8a43161a 0x15d406b8a8f06a2)))) (q (q (q (w 0x172c2ef85d70f62 0x1144220846b0706 0x1f244b9844d088e 0x1f2c22a87410e12) (w 0x81c16942279506 0x11362bd88a885eb 0x11c4447803d1489 0x1f141a0853f08da)) (q (w 0xc741868529089a 0x1edc2a9889b14be 0x28fa01ec39d0f3e 0xf458187c50682) (w 0x1b044a588fb0e2e 0xe7427088d10b92 0x1f243e5879f0f6e 0x167201ec2270e12))) (q (q (w 0x15a43e644df844a 0xfdc1fe83010bd2 0xd422adc5530f72 0x24456343519622) (w 0x11b429d80370032 0x23ec38b838708e2 0xd0427086c11296 0x282c45387b28d2b)) (q (w 0x1c2c38b853b0a0a 0x2441e986ad0ab6 0x1edc3e1847108da 0x17a22adc5530f92) (w 0x1b4c02986910b76 0x14ec27181b702c2 0x23ec4d286c30e16 0x1f0c2ad86b9129e))))) (q (q (q (q (w 0x1f1426b87cb0f6e 0x154c23587c906a2 0x23ac52a84e28ab7 0x2be4282853b0dc6) (w 0x1a541cd83990ab6 0x89c3cf87b70aa6 0xd443e283410b92 0x23443e585cb0f62)) (q (w 0x1c243e4803d0f8e 0x29122adc38308d6 0x1abc34b83db05e6 0x6404880010c12) (w 0xe1c238846d006e 0x1384360894b11f6 0x16ee119826885e7 0x8942f282711326))) (q (q (w 0x1f2c2cb859b0a52 0x2bf436287030aea 0x11b404886ad07fa 0x15d43db87c308e2) (w 0x1ec41a887c50682 0x23ec1c1846b0f92 0x1c7c54c84e30d82 0xe5c1cd8399073e)) (q (w 0x1f141a0855b05e6 0x17243d8857506a2 0xf43e385cb11a2 0xe0c3cf87b7044e) (w 0x1c243e4846b0f96 0x89e284854a807b 0xd043e282f38af6 0x1edc3e18465067a)))) (q (q (q (w 0x156e223848d091e 0xcec0c580b701fd 0x1f14030844d0e3e 0x252c232877f0682) (w 0x1a842c5830d0dde 0x1104249875f0aa6 0x11543a084d9088e 0x1f0c228864d0d2e)) (q (w 0x1796246848f0f6e 0x136e24884db0f99 0xf4c23985890bf9 0xd0426d830d0876) (w 0x162c2c881f1111a 0x1a8c4a5894f0dde 0x122c3e385e50ab6 0x136422084910f9a))) (q (q (w 0x114434686e70f92 0x123424787b70f86 0x1a8c36f8aa289b7 0xd443e2834108ca) (w 0x1ec406b84db0b0e 0x1b4c2e585db036e 0x1a3434887410dce 0x25cc228844708aa)) (q (w 0x1f2c1c187b70f86 0x123c38487c908d6 0x119601e848d0922 0x103c26dc3df0b59) (w 0x141457c84170602 0x2c443e283410a76 0x1f3457987b90aa6 0x16fc26d455b8922)))))) (q (q (q (q (q (w 0x62c015810489b7 0x264c13e874108be 0x1ed416982710f6a 0x14cc2ce8207044a) (w 0xa8457745898aea 0xf7c0c885fb0f6a 0x105c18080530b7e 0xe7c26e871f0b12)) (q (w 0x122c26b87b9072e 0x1f3457984930ebe 0xd443e283410922 0xe0c23585cb0f62) (w 0x156c37286850aa6 0x1c243e4803d11a2 0x35c21e43518f96 0xd4452a84e6882f))) (q (q (w 0x11942ad86e311d6 0x1f243e588d1007a 0xb1c2fe43518e12 0x1d7c245835109bb) (w 0xf424887cd0926 0x11343778a8086a3 0x2a1c52287c51296 0x193434b839d0f92)) (q (w 0x16ba2adc7b70f86 0x179611985898b82 0xd043e2868d8a12 0x1f2418e830d0ab6) (w 0x584029455b8aa6 0x162c37b88eb09ce 0x1f141a08a870a56 0x1f0c2a9855b1512)))) (q (q (q (w 0x11ac26b83830f6e 0x123424787090f92 0x119401e84910f9a 0x172c3d885c911a2) (w 0xd443e3839d0f96 0x124c3e6875f09ba 0xf601e848b0922 0xb6a029c19105b9)) (q (w 0xd342a543518586 0x133c30144658ace 0x156e11282de8a57 0x119a34ac57311c1) (w 0x3ec03e46a181b6 0x11a4135837701f2 0x147c38f88b9142a 0x18420785090656))) (q (q (w 0x1dfc2d885b5087e 0x1a8433580a101b2 0x11fc241804715b2 0x171c3d887c907ca) (w 0x1f2c1c187b90b96 0x2344267848b09ae 0x2b6a07cc03d0f7e 0x1b6a07dc4cf07ca)) (q (w 0xc3421b43778c26 0x17b447384e28d5b 0x1b4e2678ab48d8b 0x1b6e16788ed09c5) (w 0x162c37bc5d50bd1 0x1c3453387c50aaa 0x138436386c312e2 0x3e436987c7073a))))) (q (q (q (q (w 0x1f2c2e387c907ca 0x1c0e01e87bf11a2 0xbfc19e86f31525 0xe0c50a847f05f6) (w 0x1244f346f3899e 0x289450281090f66 0x1dfc335816f02be 0x22ac05d80d90e82)) (q (w 0xc343af8437087e 0x1bcc49384a9095a 0x1b04323894b14ce 0x1f1c1ce84e10d9a) (w 0x1a8438187cd0da6 0x171c3d887c907ca 0x1ee446884cf0b96 0xf43df84d70f96))) (q (q (w 0x35c4fa40f981f2 0x172c2e387b10f92 0x25cc22a84cf0e82 0xf43df80f90882) (w 0x16dc2d7403d8f96 0x149c196852281f3 0x1bce15c829c8da7 0x2a7237fc2a50dfd)) (q (w 0x1c0e284822706e6 0x57a384c3190879 0x4ac14e479f91ea 0x86c13d88d88f67) (w 0xd6c00483ee8f73 0x223656e84c48f87 0x2a5a44dcab90f69 0x226a453c75f12be)))) (q (q (q (w 0x1c7c3af87b502fa 0x226c4538a6e9137 0x15543e2489b8f6a 0xca410a858f089a) (w 0x5141cb83c50666 0x1c3e387889a8f8b 0xf0e27c83c314b1 0x226e17e832915e9)) (q (w 0x229e17e830d15e9 0x172c0c18a4f0f61 0x8544c9868505a6 0xf1446d86f90e3e) (w 0x5143da84cb0f8a 0x1dfc5738ac0842b 0x23ec186843707a6 0x85427d870f0cf6))) (q (q (w 0x3ec1e187bf0f8e 0x116c26587cd0f96 0x1f044688a13028a 0x85428040fb807a) (w 0x1f343e588f30f8e 0x284c0a2845b0996 0x85601e87c111a2 0x116c26583e50d59)) (q (w 0x1f044688a13028a 0xbf417d888d007a 0x3ec10a8a13028a 0x294a07dc03d0f82) (w 0x132c2808215878a 0x2344509814508b6 0x273c1e1c03d0f82 0x3ee01e87c101f6))))))))) (q (q (q (q (q (q (q (q (w 0x99a27dc5330d29 0x141407c4695847a 0x1c3e22d88d081f3 0x2344265821509f1) (w 0xf43e08a13028a 0xf43e081450e1e 0x2a940af42159426 0x2ec3bf81110e1f)) (q (w 0xc3421b843d07a6 0x284c0a28aaf0f7a 0x13d4277848b02c2 0x1efc25b875f0786) (w 0xf43e082150942 0x184c37e403d81f6 0x12ac253830081f7 0xc3e187843c842b))) (q (q (w 0x7021e1c2250b35 0x15a42fb44f58042 0x148c27a85208dfb 0x9bc121826c89eb) (w 0x1d7e20288b88e3f 0x22423bfc0db0e11 0xb3a3e2c40d06f2 0x4a424147c7854e)) (q (w 0x223615382d08f9b 0x9ba448c5290a41 0x8bc14d48a98476 0xf542f948e18576) (w 0x17ce153891087ab 0x11c2473c16100f9 0x25fc2f648f391fa 0x24461f585b491eb)))) (q (q (q (w 0x257e19583370899 0x25ce1ce855514bd 0x25fe4a588fb159d 0x11fa4c9c0c102bd) (w 0x6da4e7c37f06ea 0xde418046898d12 0x284e11e829a940b 0x16ba51fc39d15bd)) (q (w 0x1482521c5ad1586 0x193c3064a4f8652 0x295601e8ab294a7 0x29662c083130a41) (w 0xe421a4c3490601 0x8542424a6f86a6 0x2a0e2c089529503 0x29a543c5810725))) (q (q (w 0xbf425f40b38166 0x85c10d86129513 0x2a5e0c882da951f 0x1bee34886fb0b79) (w 0x228254cc3731389 0x3ec2de4aa38c8e 0xffe1ff86fa81f7 0x16f61f480d90871)) (q (w 0x12221ffc3ff0bd1 0xeca552c3eb0262 0xdcc4e843ad875a 0x295426988d08767) (w 0xb6a01ec03d0f76 0x1b2427347bb850e 0x29f252ac58b11a3 0xfac3e64a7d837e))))) (q (q (q (q (w 0x6fc18b85248f9b 0x2a1e18b8a86955f 0x254a559c4d11561 0x265255cc58109a6) (w 0x2b06189858109a6 0x134c21e809f154d 0x26c5144ac38626 0xcdc53f4ac78146)) (q (w 0x13444cc4acf8a42 0xdec18049998b02 0x2b6e1cb8a2295b3 0x17ea56ec6c90b21) (w 0xfa421b4aef849e 0x235c14d4af3860e 0x26d626689b495fb 0xa42581c13b0725))) (q (q (w 0x8ac13348ff91fe 0x2c2e0608a0e9613 0x11ba586c5c10bf5 0x142453f4b0f822a) (w 0x7404f800e9623 0x2c5e0de8202962b 0x17ca58cc3150879 0xc4c3ec45f38922)) (q (w 0x100404480aa9637 0x11bc0e281ef01ce 0xb3c16881430282 0x1b04342863b11f6) (w 0x22ca055c2a50d9a 0x7140f7836b0802 0x10f20f7c1430282 0x126c52d4b1d88ba)))) (q (q (q (w 0x2c7e13e87e694b7 0x3a590c1d9053d 0x23bc4464b23808a 0x14242a848ef8922) (w 0x2c9e15887e8964b 0xd7a594c21f0405 0x26ea595c395075e 0x1b43eb4b2d8c2a)) (q (w 0x2cc60368780965f 0x2cce22a827d0db5 0x184259ac06d0f61 0x183259bc1170236) (w 0x223259cc209041a 0xc0259dc2a711ba 0x1bfa59ec4b50962 0x2c9c3b04b3f8926))) (q (q (w 0x2242593c4b50966 0x10142d648918a0a 0x1843eb4b41881e 0x2d1628b82029687) (w 0x8025a3c1db0095 0x23cc2704b498446 0x14245a04b4b823e 0x2d3e20283ee969b)) (q (w 0x165a5a8c2450bf5 0x134c3014b538a2a 0x26fe20689be96ab 0x80a0f1c1e30409) (w 0x58416e4b578446 0x2d6e24584e296b3 0xd7a202c405156d 0x23f42364b5d86e2)))))) (q (q (q (q (q (w 0x15341ba835a96bf 0xb043dd4b618aa2 0x2d96120829a96c7 0x55a5b3cacd143d) (w 0x57205ac0b5024e 0x89a04bc159012e 0x17842f442278ae2 0x2da608a89788bc3)) (q (w 0x1d6a5b5c3090601 0xc541c6417f82fe 0x25e433a89b2862b 0x2c5421e46758556) (w 0x10342414b6d886e 0x23741684b6f8602 0x2dce04e800e96e3 0x122424284071409))) (q (q (w 0x2d765ae8392940b 0x1d7e1c9875f0879 0x27c25bac3e50b69 0x281c5b74b7787ca) (w 0x2de60dd826c96df 0x1d3a0e0c1c10a4d 0x5f41684b7b830e 0xc4c2934b7d854a)) (q (w 0xe441948a0496ff 0xc341804b81872a 0x2e1618981c09707 0x13a64dd86c909d1) (w 0x17ec2fc837f097d 0x2e2624d8674970f 0x28a25c5c66303f5 0xc4c3afc9bd0ebe)))) (q (q (q (w 0x2e3e0318730971b 0x13e305861d009d 0x10fc21c830d16dd 0xc3421e461d9272) (w 0xfc4203848496df 0x6d458443f19536 0x198c30c81fb051a 0x2c26258813a8cc7)) (q (w 0xdd62a683750aa1 0x1fc439180610f05 0x18c036871c9723 0x1e2c02f872a9727) (w 0x29525cbcb93172b 0x1b43c84a55873a 0x1e140b987249733 0x43c3b54b9b901a))) (q (q (w 0x1dda5cec7f10f16 0x2e7e3fe8797021e 0xf25d0c49b09c5 0x1b43c24ba3972e) (w 0x160c1004ba5900e 0x6e4069826e974f 0x2eae12785ae9753 0x16642ce837b0add)) (q (w 0x8e18b80228adf 0x149a2ccc6d30635 0x92c14c4bad8a12 0x2ec620383ee975f) (w 0x2eba5d9c02901fd 0xe9c4234baf8486 0x124c3bd4bb5873e 0x16141004bb78922))))) (q (q (q (q (w 0x1de422a873c9773 0x219422a874e9777 0x2efe1de859c977b 0x2f063fb84930ec5) (w 0x2f0e30986d5036d 0xd721c3c341070d 0x9ba5e2c489140e 0x126c4334bc78372)) (q (w 0xe525e4cbb70ede 0xad416d4bcb8b02 0x2f3e1bf856c979b 0x74462c57f1189) (w 0x2b462db8ad097a3 0x2f4e17d82fd0989 0x16c24bacbc912e9 0x1e525b2cb650146))) (q (q (w 0x2f3c2fd4bd58aaa 0x11e45d84bcf8bf2 0x10e452e80dc97af 0xefc1e2830097b3) (w 0x2f7600e820297b7 0x4b42424bdf8c02 0xf3617f83cc97c3 0x94c51080450535)) (q (w 0xe742724be38492 0x2d661038b5897cb 0x2c725f3c02b01fd 0x2ba44cd4b1d8996) (w 0x15d44d74ae98aca 0x2fa62ba859a935f 0x4d25f5c4c91429 0x173c3c04bed808e)))) (q (q (q (w 0x17343cc4bef8f32 0x2fce1a0878e97e3 0xc025fac34108e1 0x23c4eb4bf7878e) (w 0x7ec1468291002e 0xb3433d865b0cda 0xdc14849d783a2 0x275c33d8bf98cda)) (q (w 0x2fe24ebc1d1059a 0x74429e4bf983a2 0x2ff6248878e97f7 0x24d25ffc313125d) (w 0xc644974c01847e 0x30060248c010d3e 0x300e18d800507dd 0x301618c83e90d3d))) (q (q (w 0x301e180834d1805 0xc4454e83eb0d3d 0x2ab46028c0705f6 0x15240248c010b6a) (w 0x2ffc284857b0f12 0xfac1ac869e953b 0xc3418889f10f86 0x2a741ba8bff05fa)) (q (w 0x28ca188c5090af6 0xdd4188830107c6 0x14243c4857b153a 0x28ce1ef8a328f87) (w 0x1f0c1ad80030636 0x2a741ba83110602 0x2ffc284857b0f12 0x1f0e2848a328623))))))) (q (q (q (q (q (q (w 0x8cc519cbab04d1 0x27c4219853509ea 0xc6c3e183010ace 0x2ffc3c4800303b6) (w 0x15ec188855105e6 0x30144f843118a12 0xc46188892f0a12 0x24ba03fc20700fd)) (q (w 0xc02188c311061a 0x89a2a8c5670a66 0x17042a8853505f6 0x70411985af155a) (w 0xc02481db05e6 0x1134284857b0f12 0x6f40ef45678622 0x16bc05282370d3e))) (q (q (w 0x9a449a47c38b5a 0x92412789f1162a 0x142429387890f86 0x159e2bd85670622) (w 0x24d23e1c48b0bf9 0x17042d78a9d8466 0x15c42a64bff8a12 0x15ec2b38c0186ea)) (q (w 0x2ab25ffcbff0a12 0x1e245ff8551153a 0x159c2a68311089a 0x4f2188c57b0a12) (w 0x18041c74567808e 0x112c3a2438d871a 0xccc29a438f8ffe 0x111c2258750953b)))) (q (q (q (w 0x1d5c224886e97ff 0x11543a64c0597fe 0x301442d8c0790a2 0x1d2c224883c980b) (w 0x302e12482669813 0x17fa4adc58312b5 0x17fe17f84af0ada 0xb2606c57f0c05)) (q (w 0xc443cc4c0f866a 0x58c4c94c118b8e 0xa740eb8b729327 0x160c3014c138536) (w 0xcbe197802c982b 0x235438e81890f21 0x238e25188e291ab 0x305e27f84570275))) (q (q (w 0x8a260cc9cd0a01 0x41a1dec3bd17b6 0x16dc12b4c1b816e 0xa3c2f680a90456) (w 0x18dc337870d0282 0x2d0c39040a98556 0x30761ce84e69687 0x23c22e2c5c50601)) (q (w 0x26fa478c2a50302 0xbc428549bf88b6 0x2c561778b148a17 0x222a202c4270809) (w 0x15cc232488b899e 0x26f626989bc88cb 0x2d8a46ac8d51735 0x2ffc6034b63831a))))) (q (q (q (q (w 0x2a661768a989737 0x2a9a1d9c2ef0765 0xaec05a4aa789a6 0xc562698314816b) (w 0x2f1a5bfc58116fd 0xcc444d4bc781b6 0x285648a8a149137 0x2e3237dc5130df5)) (q (w 0x26c45024b8d89a6 0x2e162c08b84940b 0x2e025ffc583162d 0x1241ad4b8189a2) (w 0x2bca603c54b0a9a 0x9045b24af389a6 0x2e362c08b8c96cb 0x1c0a113c57b044d))) (q (q (w 0x61c59947038af6 0x2c462bd8b109667 0x1832055c1150155 0x307e30282ad04f2) (w 0xc6a610c2b111e9 0x292e22685091496 0xb62611c8eb09c5 0x1cea612c2810586)) (q (w 0xb62613c84d073e 0xd0455d4c298502 0x148c36985349857 0x1e440ce871c8a47) (w 0x77a616c39d0742 0x152e2a6854b0092 0x16ba1bbc3770a61 0xcf41c6454d8a3a)))) (q (q (q (w 0x1cc41d08840985f 0x30ce0dd82669863 0x16642934c358466 0x30de1a084728b33) (w 0x16ca61cc3410a81 0x132460a45b38b86 0x30f604d81369877 0xa6a61fc09b0535)) (q (w 0xad44b588339066 0x310e06b82689883 0x2732370c6e10a81 0x133427f4c45896a) (w 0x1de424a8864988f 0x25ac0fe82d89893 0x16144a2496b856a 0x313626884889897))) (q (q (w 0x2972627c3e50b59 0x2fc3084c5187ca 0x3156097848498a7 0x1a7a0cdc3d30335) (w 0x2d2262bc96d118e 0x8bc14f4b498af2 0xaec117829698b3 0x316e11e8298852f)) (q (w 0x8f434a801d04d1 0x317e0c8822898bb 0x10fc49c832b1389 0x75c4ad4c618872) (w 0x160c18c852498c7 0xc2e185838c98cb 0x9a214bc12b052d 0x3641344c678136)))))) (q (q (q (q (q (w 0x11bc56885ec98d3 0x31ae2e6878c95a3 0x1e52537c4d114dd 0x31be3cc8c6d8622) (w 0xa6a638c5811289 0x2a145184c73857a 0x11402489b8950b 0x133c269883e98eb)) (q (w 0x31e6118826698ef 0x2e8a63dc10f0edd 0x7444d34c7d8af2 0x21041a0885e934f) (w 0x31ee08f8c7a98ff 0xa62507c341141d 0x15e401e4c818572 0x1ac42e386ce9907))) (q (q (w 0x321e2e787da990b 0x15a644c5cf0fb9 0x15e0ae8157007e 0x322e44385cf0fcd) (w 0x322c2e385cb0fc9 0x45408f875a9917 0x323e0888762991b 0x1d143c180c30fe5)) (q (w 0x5ac0b787309923 0x32562e3886c9927 0x187264bc05f0f35 0x222a30ec4cf07ca) (w 0x222a64cc32d066e 0x222a198c3290662 0xc0454c89f70a2a 0x281c4d889b91932)))) (q (q (q (w 0x14561f284cf0906 0x231264dc2370b11 0x1b44204c9d8372 0x32865cc8840993f) (w 0x3a651c21305a1 0x329e0688ca581aa 0x94c5f18c3f001d 0x93c1338269003a)) (q (w 0x134c64f4ca98492 0x32b635b8ae69957 0xb72657c55517f5 0xbbc4f84cb1843e) (w 0x8f42d84cb385e2 0x32de04e8438996b 0x29ba65cc8ff08e1 0x22543154a6f8afa))) (q (q (w 0x32f62e4884e9977 0x2b40764cbf823e 0x18143498625064a 0xa4427380390c22) (w 0x1234336862d11d6 0x19fc3418493091e 0x5b41678b330cf6 0x2bba01cc0bf017a)) (q (w 0x23ac27180ad8916 0x86403740ed8d06 0x18243068b390c42 0x2f405f803b0c0a) (w 0x191c47d815f1522 0x5b427186cd0d82 0x217407682d3015a 0x9c415082a70546))))) (q (q (q (q (w 0x214c40f838302da 0xe444c403b8f4e 0x2144427803b059e 0x5b440f88530f4e) (w 0x32fc26a80e31736 0x56201cc5c904e2 0x17c3c6403b8916 0x9f44f540ad8e5a)) (q (w 0x126424b86fa81db 0x8662aa89b30bd6 0x188624c84970d25 0x2f0a312c4511471) (w 0x5c0d345b98b72 0xe94344401783f6 0x26ec24c84970b42 0x1c344b889b30bd6))) (q (q (w 0x69e168867d0d02 0xe942c5832709cd 0x69e2aa81a68c5b 0x1e322f0c5e109c1) (w 0x1a2641e867f80da 0x126424b839d0d39 0x26cc4dd862d0922 0x1a0c386897111d6)) (q (w 0x1554168867d0d02 0x126609388e8892f 0x19563068655002d 0x216234ec4411159) (w 0x1bee42d85c70a12 0x1a6a44cc3eb1345 0xdb42b0469b951e 0x15860288b4686db)))) (q (q (q (w 0x22b6427811f0f19 0x2c524d1c1bd03c5 0x177c6114a3986aa 0x17b447a871315df) (w 0x17642eb86da968f 0xd541c846db968e 0x2e6e2a8859a968f 0xb425e1c10f0ed9)) (q (w 0x8624c5c5ef1316 0x23ac377870b0c5a 0x155429e86e30e2e 0x14f610382008433) (w 0x18b626683b90a01 0x2f6a5b3c4cd16ce 0x32fe28084fd0962 0x1db4660cacd143e))) (q (q (w 0xac1804cc38e5a 0x59c6618850998b 0x20840b0817502e2 0x23a2661c16d0e9a) (w 0x2ab41f74cc7808a 0x73429e4cc98b6a 0x8045ee8cc68a7b 0x14e42384cc78136)) (q (w 0x7344ff45398bde 0x1c344a78ad093ff 0x332e10f89dc95a3 0x2772666c5790c05) (w 0x2f6c28049dd8322 0x33460648604999f 0x261a1d5c3ab143d 0x21400a89878646)))))))) (q (q (q (q (q (q (q (w 0x17b41b580330806 0x5040af84e309ca 0x1914475870b0286 0xa3c339866d0c72) (w 0xce155810f0936 0x2502029c21f00a5 0x1f0a669c2450486 0x23ac2c784e50aa6)) (q (w 0x1f0e340868312e2 0x335619d83350b39 0x13e266bc2c71619 0x124c5874cd98276) (w 0x13fc2308bda99b7 0x96c147446189fa 0xa1c5304cdd859e 0xa9c0d38cae94c3))) (q (q (w 0x1b441e41a78426 0x25bc1bf830099bf 0x17c3964ce18b36 0x2fec07c85ea99c7) (w 0x33460628cd081f3 0x1b8a672c4910bd9 0x11453a4c239846 0x20f41a98b251702)) (q (w 0x15ec3de882100da 0x10346704ce78a12 0x33a6266868899c3 0x33ae248811f15a1) (w 0x2cda676c1cd12b5 0x237a59bc15f00d6 0x2ec137822b19da 0x20f43128621166e)))) (q (q (q (w 0x12444278c1509a2 0x225447586db0376 0x5d4167867b0d06 0x21443d38853103e) (w 0x1f6442d87f3054e 0x18963778a3e8c43 0x215a310c6210f19 0x29cc55a8855034e)) (q (w 0x69e3f98853103e 0x83410481170355 0x7444eb88df0522 0x12444278ce710aa) (w 0x1e9c429881f0db6 0x1f642cf885b04b2 0x19ec33686210f7a 0x21741538175059e))) (q (q (w 0x337a310c8510fe6 0x18843c648df89a2 0x2cde2e388588c43 0x1662310c85b0c42) (w 0x1244ad4ce78a12 0x4b42d5848719df 0x30cc0698b730b32 0x1db426881bb16f2)) (q (w 0x122c248849b109e 0x208460a86010db6 0x1d3413887f3054e 0x5d43ec885b04fa) (w 0x215a243c8510f1a 0x2ad438b88550c4a 0x20f42ee81a714e6 0x121c3de86030b02))))) (q (q (q (q (w 0x214442d878d02ea 0x213c46f885d0c42 0x121c3de86db0922 0xa9c428878d02ea) (w 0x216c31087f310ba 0x21642e3885a834f 0x216c0d38b36890f 0x47c48b8cea834f)) (q (w 0x19ec33e866d0c43 0x237e1a08a908c4b 0x15545fc84970a7d 0xb4433d871703a2) (w 0x2fda24bc2a70426 0x23c0d543c18782 0x2282047c291051a 0x81c4a349178176))) (q (q (w 0x69e0d3880897ef 0xa42675c1750f19 0x233c1474ced99da 0x225433688a1119f) (w 0x33c608f82d10cf6 0x33ce127824b0bf1 0x17ec3a684750071 0x90c12582830b62)) (q (w 0x180c3ec87f3049e 0x1e3442d8b3710b6 0x11d42038ab68073 0x8cc2e085b104d2) (w 0xe461a8b3688eb 0x1f6201cc85b0fb2 0xe44044ab7928e 0x1bec4724039834e)))) (q (q (q (w 0xe601c87bc91cb 0x69c3ec868d166d 0x1a2c1a2468d90b6 0x150432b8365070a) (w 0x23ac00b84e7167e 0x177c32d871717f2 0x1db433d868304f6 0xa8416382d113ae)) (q (w 0x1f6412c87a7103e 0x138a1a2c7f303a2 0x1a1447582d30bbe 0x122c5fd86e50dc6) (w 0xd142fc85fb0aa6 0x1fcc2e085e50a0a 0x158a1a2c59f0fb2 0xd965fd854106ce))) (q (q (w 0xd1642d834510a1 0x19ec13d866d011d 0xd9e0e882d113ae 0xd1642d8345166d) (w 0xa3414881130355 0x19c44d283648227 0x14143b686eb0226 0x214c2f282c70c26)) (q (w 0x179c3ec82590f4e 0x44e2cf87f303a2 0xa3629983c70b39 0x17e42fd856913a1) (w 0x8cc2e081130b62 0xa342c387d91042 0x15a42df83008227 0x1db458085fd0bf6)))))) (q (q (q (q (q (w 0x44c41082a1054a 0x1cb459b828d0fe6 0x81c108820d0412 0x44e42a885b068a) (w 0x1564108c5dd0b19 0x171c4b8836713ae 0xd1610982d10d02 0x154c2ef8b5b0bf9)) (q (w 0x23ac33d8bfb05a6 0x1974330865b0dbe 0x1b5432b81b7002e 0x167c0e886130c46) (w 0x15041848c2e802f 0x148c2fe85051602 0x83c41e81b50aa6 0x25c41cb839d03f6))) (q (q (w 0x1a043e1865b0e2e 0x5c13d82d30cf6 0xa8410981d11042 0xd14152876d0546) (w 0x1f6412c885b10ae 0x207c42987a70fe6 0x1a3442a8113166e 0x69c428880910b6)) (q (w 0x1b7c2a040178072 0x214467580168073 0x160c3de40179012 0x44c2c086888227) (w 0x99a00bc0170227 0x22321a2c2450496 0x17542c6436597ee 0xe1626488ac86cf)))) (q (q (q (w 0x33b21e3c4a31595 0x15663ec87f30cda 0x1f642ac867b06c9 0x1ef21b2c7f3054e) (w 0x20f41b2855980da 0x180c26683850f1a 0x20243f9885d002e 0x2de4121826e86cb)) (q (w 0x2ec3de83858376 0x1f6444a88a100da 0x16363f9884f107a 0x81c55b8ce90f79) (w 0x20242c6867b05a2 0x5c26484cd0f1a 0x7345a4458d8c06 0x216c66b8b368c27))) (q (q (w 0x1fcc152876d096e 0x16341b280171012 0x16361a089ac86cb 0x1182089c11306c9) (w 0x251400b43658332 0x188e661878c88c3 0x251a32bc1131012 0x1f642ac865b8446)) (q (w 0x5c43968461107a 0x118608988090f1a 0x1f2345c2831835 0x574122826901e6) (w 0x287c02a8283016e 0x1a2a079c8210a06 0x2a74472468d80f6 0x331c0aa46eb8fb2))))) (q (q (q (q (w 0x1f0e080810700ea 0x1bac46c8b2d10a9 0x2e434687c304e2 0x3cc1cb84f117b6) (w 0x5843ec87f31042 0x1db4230885710ba 0x1d340b8872d02ce 0x5c32b878d02da)) (q (w 0x20f42ac88090226 0x5c32b878d099a 0x2e414187c28dd7 0x1ef407984f117b6) (w 0x208437582070426 0x118442b81610fb2 0x5c439681670eda 0x195c3c6816d0e9a))) (q (q (w 0x11864048113002e 0x12d4180802b0d15 0x1d3423084eb0962 0x5c40b6876d0e5a) (w 0x208432b878d02ce 0x58400b88090fb2 0x3cc3ec44618226 0x59c3b68161002e)) (q (w 0x5b43a681710e5a 0x3ce40481130f1a 0x41c03a82c702b9 0x13c45ed80b90506) (w 0x1cb43a680f31042 0x59c0b8816d0eda 0x20243ec86570f1a 0x11840898161002e)))) (q (q (q (w 0x195e0b3878c81e7 0x118407984b70eda 0x5e08980171012 0x202400b86010c45) (w 0x7d402740178226 0x2f405f836f006a 0x28940a182910bde 0x191c31d86190e1a)) (q (w 0x43c15586cd0d86 0x1f641408016806b 0x3ce00b8ac9009f 0x13e00b804f06a1) (w 0x44e2e485cd110d 0x124443241f5847a 0x184403436f9112 0x1b3a311c78508c3))) (q (q (w 0x1f2c4b282030372 0x1e6c4b684d500be 0x1344030884a8c77 0x10642e4879b0c76) (w 0x1a2e02f803c8c77 0x99c47c81fd18b1 0x138c248822f1752 0x75c3d946eb8512)) (q (w 0x34c2e686b08f67 0xa7411e81fd04da 0x1ac214ec96d0536 0x9a4136823d0372) (w 0x57c23780bb07ae 0x25b4248829d0212 0xa5e0eb8296853b 0x18441284d112c5))))))) (q (q (q (q (q (q (w 0x25b43d98c57053a 0x191c47d82bb118e 0xa7637586cd0d82 0x231c14e82971209) (w 0x1a2c497429d92da 0xa7631d829d0832 0x25b446382970d9d 0xa74223879b0d16)) (q (w 0xa5e0b081a311a6 0xa5c14ec5c90e71 0x18ee2e48816852f 0xa5c375c28311a5) (w 0x225405d8ae2852f 0x8bc33d8269053e 0x75c100820705a2 0x1de43cd86cf0562))) (q (q (w 0x25b446385c91112 0xe341dd88828f7b 0x147c43e884b0432 0x774024806d0a0a) (w 0xa7c0078a85039a 0x44c11e869518ba 0x1ef401e896d0b9a 0xac43cd8837106a)) (q (w 0x62c2e488890ef2 0x2b4431f421982c2 0x2ec099815f10ca 0x8f462e8269001e) (w 0x8640898109106e 0x1de43cd849b0562 0x62c0b085c91112 0xa5c469863b12da)))) (q (q (q (w 0x18442042198dd6 0x106410c8928852f 0x2e5c268872e8433 0x108452b46eb80be) (w 0x1c3a3deca2f09c6 0x1c3e3de841b083a 0x1daa3dec23d17e1 0x1b442247c38562)) (q (w 0x22b6036803c904b 0x1d6a463c49b0eb5 0x2e9401e48d980da 0x23e62e887dc91cb) (w 0x1cd214bc2970f21 0x253c573490580be 0x17c39d49458836 0x1c6c030876a92cb))) (q (q (w 0x1cac1ce8734935b 0xad414d49d1976a 0x25ae4b5803c94af 0x18fa542c0610e6d) (w 0x2194088815f128a 0x295a4a2c4470ef2 0x1b34323815f0212 0x9a405d894509c6)) (q (w 0x25aa4a2c1f512ea 0x280a4b5c267172e 0x219c2238a038222 0x25d44a2877b1112) (w 0x9a405d896b09a2 0x65c0c6816103ea 0x251610c88d3050a 0xa6c14c80d31645))))) (q (q (q (q (w 0xad43c487bd04d2 0x234c142896d128a 0x23e647c87bd8432 0x34c48482b50ca5) (w 0x8bc142896d04d2 0x86610c87bd11f2 0x212a3dec06d1091 0x51c14d48f980da)) (q (w 0x17c39c4147829a 0x12441cf883e829b 0x1cfa4a2c4e309ce 0x295e3a5896b80da) (w 0x1d0a55bcb2f0f01 0x1d1a565c98d163e 0x6ca13bc98d04ee 0x9c417a498d84f2))) (q (q (w 0x2c7e036879885eb 0x1e72596c06d0e95 0x2cde4268b2f80da 0x1c9239bc05f0e6d) (w 0x1c3a5adc78500be 0x2fe62498bb58222 0xb4413d82ad0365 0x21f2156c2131196)) (q (w 0x234a617c8830aca 0x172443241f583ea 0x44a62cc4d118af 0x49c0f085471992) (w 0xa6c14c86530bfa 0x17e2663c147057e 0x1de2654c2bd1952 0x2fe60b0879b17f2)))) (q (q (q (w 0x2fe2501c4931405 0x7d462c8cc70b92 0x180410c84d109a6 0x1b6a0fac4d31252) (w 0x134c3ec4bf98562 0xf40fa80ac98b3 0x13403f4cc789a6 0x19ec150814305a2)) (q (w 0x22541cb86530c6e 0x57c3cf88e90c7e 0x2ec07780d3019e 0x1db4088849302c2) (w 0x1e34268884f0316 0x216411e8b1309a6 0x216c62c8cc70b8e 0x134c0fa88511012))) (q (q (w 0x1fe0368796809b 0x2992077c06d0f35 0x1b434f41f58426 0x331e2e4884a94cb) (w 0x331c676c06d125d 0x13401e8cf58832 0x7d43648be499ef 0xe7456e8be483eb)) (q (w 0x1cec248872e8d93 0x2ff65fe879c95bb 0x33e63bb82b11109 0x33ee3bb811110c5) (w 0x2f9467ec8ed1195 0x3406456893499ff 0x2472681c06d1269 0x34160268d019a02)))))) (q (q (q (q (q (w 0x33dc01e804d0d11 0x1dbc5fc88668d13 0x341e11e8b1299ef 0x35c42585c71092) (w 0x341e06b8d069a13 0x1e62589c22f1625 0x1e6c6838d0b8b8e 0x1a240268d09115a)) (q (w 0x47c387404d9a0a 0x341603687828d13 0x124c3874d078fe2 0x234c00b4d09823e) (w 0x343e03687f09a1b 0x1d8a688c4d11749 0x341401e4bb5976a 0x20fc08a876a9a0b))) (q (q (w 0x3456026892c9a27 0x53267bccf710c9 0x17243bc414d8b92 0x315c34484931a2f) (w 0x58468a814d0316 0x13440268017007a 0x1b46634d159252 0x5c68dc03d1a33)) (q (w 0x1cc268acd15009a 0x34544974d1d80c2 0x34542698ba29a2b 0xb440fc82909a3f) (w 0x261a0fcc6830ce6 0x138c200808506d6 0x5040a188a109ca 0x7e431c864511d6)))) (q (q (q (w 0x344c3b582a50926 0x206c3d2884318ee 0x134c034806d00ca 0x172c3bc4069899e) (w 0x1a468740858ec2 0x134c026803d02c2 0x327c68f818b1a2a 0x1a668a84d3007a)) (q (w 0x8ac1478aef0ce5 0x243a0a1c2711886 0x19ec33682911822 0x1e6c49a8143059e) (w 0x1d6c64682a50926 0x1e0c3c78d1f0316 0xf40b080690f22 0x2e9468a84cf009a))) (q (q (w 0x13601e8d1509a6 0x317466486530a19 0xa743964069847a 0x1ba214ec68b0287) (w 0xda62f485ed06d2 0xdae17882eb0a41 0x1f2200c23715a9 0x1434664463980aa)) (q (w 0x2272374c23d18ba 0x1a413482a10176 0x1e7a034c175047a 0x81c05d8081072e) (w 0x1a611e806904d2 0x9406981bf0045 0x126609584988047 0x8f466480230a19))))) (q (q (q (q (w 0x8e093812b09a2 0x8c44ec113090d 0xaf4329402391c2 0x5d4034490f845e) (w 0x5d43878c5680d3 0x1a4387c4871792 0x2f2467b49879792 0x4dc01f806895df)) (q (w 0xa0c08484d112da 0x13440848bc90e1e 0x25b4487813680d3 0x8c14184d100d2) (w 0x1a6026829d0fb2 0x25b436785c911d1 0x2aac12380fc921f 0x2e2a67bc02501a6))) (q (q (w 0x139467d86cd0426 0x261c1c683970776 0x73402080490a3e 0x1a54664829f036a) (w 0x25b42688bc9047a 0x243e0ba8cf7121e 0x4444c3cd170ed9 0x5d4487870f15de)) (q (w 0x8c01e828309a2 0x1a4026829d0fb2 0x13611e8c728047 0x2272387c6e91909) (w 0x1f640348023009a 0x13609788e08047 0x1a6099813112c5 0x8c487ccc71079)))) (q (q (q (w 0xac44444023915a 0xac03e4aef8ef2 0x2f2602a81549717 0x1a22639c0b702a9) (w 0x2e40aa4c858922 0x2ec56d44a7894e 0x33de1638156998f 0x343e096812912c5)) (q (w 0x17244328c851111 0x13440ba8d15925a 0x26464c8887c9a2f 0x33c268fc2a11619) (w 0x44c68f81750506 0x5d4344848b1a2e 0x95a68fc4d110ca 0x16fc14182c70466))) (q (w 0x44c14683010172 0x220c1dd859b0ad2 0x1de468f82070426 0x20dc43286890926) (w 0x345c268814d0c02 0x24b42e48175007a 0x5360118d0d002e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,117660630597718),(13,1071953480082595975),(17,37222907389215630917161391803781881887),(25,20771215915279992755492794126762762269),(26,480499473145944359174848778923432426545168),(28,1878059875062857770),(29,6936696433977169379421),(30,1425454),(38,120409074098333),(39,1139528365952467030),(41,869298093920854161),(43,66498447197151379519078544),(52,8080601748622762098766),(63,131948912173103),(66,12215091228),(71,6368958896100940945218756199923752),(74,127242468005662085500534803),(75,8117414157133615882380),(84,8458230325792717672424338740191258),(85,58654213782778251633642296189116481565),(86,117657408553007),(89,64383048328715367900954771),(90,990894733097410707),(118,11806461196059701379097),(119,8053710895),(121,963872585577373782),(124,63145672633752686771464434882573721647),(125,297140974715023048830106271778),(137,1982551),(156,119859250954395),(157,1013426478418354370),(161,14362476560),(162,1094498417932353582),(163,995398333932773533),(166,37222907389220164573452387400282546207),(191,702614870398582801),(205,8191327264456335106131),(211,9298167937126775603286),(213,34458075451054093767082002),(217,1819509227992186914),(219,23757471843),(224,8781668101465398689926),(234,10994520702001000833034),(241,8781704123664878059658),(247,212523165492200682788326650029407069528578917757329434),(250,279807093454708262015361998880),(252,129357461045743320324898842),(263,13577348635934796931113),(264,13577348635934797013040),(266,995415927595483293),(268,623993719151244479538979348567),(275,9298253519816232632522),(278,1378164161762451474),(315,105563317280823),(319,4427475312558819573784),(325,109411771653769707727052827),(326,1085498365570318481),(329,11584965138294637936671),(330,8966117537150907105427),(331,123159127523345),(334,117659422294047),(342,67132504457827065467285634022837059613),(362,869298644213702831),(377,133606502392010),(378,1441253597462929440),(386,1468220762355195910),(389,936862535504175239),(391,8191327264457543041159),(392,16309379102),(394,968388282987135111),(397,963883583378350214),(407,109411071762566),(408,1094495120404390089),(415,2028466290842674116885172300431366),(417,130855911104678),(418,12685074598),(420,8670924591577570017474),(424,139101174431904),(429,981897982156300426),(430,1053955576194228362),(431,1053962173263995018),(432,1053962173398212746),(434,8302034753245873905809),(435,13577348638134156230704),(436,517249969260297448407461202620828797698114),(437,15973810371),(438,2515288693821595332952751874785324),(439,1135026960918650973),(442,1071985919098724522),(443,36271648855093902355791906),(450,12282355862),(451,12322906976431257542726),(454,114363102478534),(455,837753099548024890),(469,8302012229201295851673),(470,1085484072456282306),(473,121510196502728),(475,1085491220020134095),(478,8301989711202286444718),(480,1085484072456175761),(481,8892402629995650359441),(483,8302034752697057648785),(486,8265100726655300206736),(487,72543851211628798608523421),(488,594283158208390865837534789776),(490,2332724719933924086383570313297926),(493,12470512451469814947858),(502,1089990970954121427),(503,981902380739747986),(504,4908892835657731691631724427624587),(505,1089990970819895442),(506,1089990970954113170),(511,517249969341432039186687935647780430217282),(512,1094503364929478830),(514,119861331779735),(522,98832748210268439733944326),(523,8191327264457341984921),(550,133606435258566),(560,927847080649809937),(562,1085496717980950733),(563,999917328870326407),(570,76473524212669345443545271),(579,16242098262),(587,20771479611373918284407259527203119136),(588,7896048723000072126550),(595,66196547657538609962229900),(608,1135030266232520860),(609,12987016787981636993041),(621,1139544311555875029),(622,139104060407965),(623,8892402627796627103889),(628,2535581007247682056356713288040480),(634,1071984269831094446),(637,1139543212648169673),(643,999917329071677587),(645,16242262243),(646,124804368777350),(650,1094502817254269082),(657,131957369094310),(661,15973703895),(662,13577348635934797078569),(664,1621361843598065704),(668,7708172341677700124820318760296474),(670,130853628157995),(677,8781713157805590397102),(678,1099011915781652647),(680,8892398125847945052354),(684,963865983540912159),(685,1085473625417711761),(687,2271899778577775247328590166507564),(688,71031845175181499461410955),(689,13429788193594314162220),(691,981896331680506002),(695,9298244511517399384240),(708,139104530219186),(710,109411771653779054783848495),(716,8781668110263102259334),(729,1094498968560877746),(732,309521584144376938896866738210),(733,133603012305046),(734,8966117537701804040339),(738,1139545409590984898),(745,1837534626315943990),(752,7708187196958688130282974519984208),(753,1020099166546597742856454406176),(754,139104530219191),(761,309514329630174497402702397472),(767,76473561182725834091962556),(770,14351864145614343323654),(771,37783396483989137116569680),(772,14499438098204019736582),(773,14647012050793696149510),(774,1747451633954258978),(775,14942159955973048975366),(776,15089733908562725388294),(777,132502896386091),(778,3023169),(779,15828315321621059076128),(780,3547451),(781,37782916774058281973399612),(782,1094495120403939478),(783,3186959),(784,8458542304514273450104985848602655),(785,113262583087121),(786,794830952076878642830650073119),(787,118211460325578),(790,1013428677307007121),(791,3514649),(792,3547417),(795,3416349),(796,7674768860558251925640),(797,12885614656),(798,3023135),(802,3514655),(803,3547423),(804,1787984030600593442),(805,1805998429110075426),(806,14499591248083033849922),(807,3187043),(808,3187015),(809,103366643826827),(810,6125535304632931208008994249834530),(811,963817603619627037),(812,3350827),(813,1085498364362350737),(815,3481903),(817,1072111691360620170398830813226),(818,8191349782456284356758),(820,2629943),(821,783706608773414958),(822,3383611),(823,3416379),(826,309519165923766777377276010522),(827,3350845),(828,80273610948675),(831,117653516181551),(834,3547457),(835,3219811),(836,29319845736439718850330655),(837,11677196305),(838,534853270097664699214008098961),(839,3318087),(840,14942313105852063088706),(841,15052993570294320398402),(842,1094477526137757862),(844,129204361674891),(845,12064679585943883489314),(846,12987485162342346924063),(847,80273610948638),(848,999917328870596743),(850,3481935),(851,3514703),(854,999917878962176201),(856,1089951383434608754),(858,2842945),(859,2842911),(861,3514715),(863,1080944184179867760),(866,37783211944482009621430304),(868,34155991763780352463994912),(869,702641815480746012),(871,80273610948728),(872,657604719695413264),(873,130857051955366),(877,37783396411922745173442592),(878,2974017),(879,3416427),(880,1562807901146923050),(884,601704753445912548736354107530),(885,1004381887781003295),(886,26296350451642499535708185),(888,8781650092566124880007),(889,1139516821147566234),(890,32342381650910976496230442),(891,14020088512500382638172),(893,129207851728982),(894,1139544862318362829),(895,29319845722916825340444701),(896,2842959),(897,73450951463258936370118850),(898,11806208973589243494429),(899,8892402621749313249456),(900,999917878961684615),(902,3416445),(903,539806541559686229030786384006),(907,3383659),(911,12282282134),(923,1089950282311655455),(943,8781650096414415962262),(959,999917878961954951),(975,29319845686869884500394006),(985,846779546028187787),(988,96718677800186443045756969),(989,106115489857689),(990,1089984367172116511),(993,7600761188634916823101),(994,121510599205058),(995,11806479192865622130720),(998,8966117539901095518355),(1004,1753270),(1034,133055269830720),(1042,1053955569616281631),(1049,8633923006042299809963),(1093,1094495120471548102),(1094,11806479192865622065184),(1095,12322934001327489499206),(1096,130855172120675),(1097,1071978770998051017),(1098,3383583),(1099,2629919),(1100,8966117539901095764115),(1101,8929224050653896777929),(1102,1982678),(1103,1080987066072694873),(1104,10551947470165694996502),(1105,86446239720597631254667286),(1106,1292568830941724704),(1107,8929224050653963935945),(1108,842273746773524627),(1109,977399330331181209),(1110,11677589535),(1111,2892063),(1112,1080943081916342302),(1113,247613398103517356856353030178),(1114,1058466873409683663),(1115,100615380738099),(1116,119311240405195),(1117,71939277598836844201033922),(1118,8781650092016235274438),(1119,1071985916481241263),(1120,954878033860771985),(1121,7822351843989569159307),(1122,129205167055014),(1123,702630267856855070),(1124,1071978770998018129),(1125,11806425149669892284448),(1126,8855419025868775497821),(1127,94907466065759236446699543),(1128,1661881594719895584),(1129,1491031),(1130,123158188392481),(1131,8965991420966902775942),(1132,85767208951836),(1133,999917328803635350),(1134,1445688469694529562),(1135,104576031414278396255363103),(1136,102816619405466),(1137,8302021228151058964634),(1138,113262583988288),(1139,936828446482432033),(1140,963850593868234838),(1141,3514721),(1142,2892097),(1143,309514329630138468605683433504),(1144,29319845686888028321480733),(1145,1589821252104175642),(1146,37783211921949166198521888),(1147,3121473),(1148,113257751109663),(1149,3383643),(1150,2892123),(1151,1562782060006162458),(1152,1292566082363932698),(1153,3121499),(1154,1080943082922696735),(1155,864771402066083904),(1156,1008886590141939808),(1157,837749804301860922),(1158,1139534415615557826),(1159,14362984526),(1160,1094498968963268755),(1161,107214867234971),(1162,122060556427459),(1163,10552217703737335218207),(1164,16913186940),(1165,113261912465486),(1166,13825917006),(1167,117660630564928),(1168,14362787870),(1169,819735405792378934),(1170,100617260753046),(1171,1139532216458084546),(1172,15034138720),(1173,14315123807345938333762),(1174,14362820666),(1175,1753118),(1176,123709622239385),(1177,450590),(1178,1490974),(1179,8191340775807120490643),(1180,122060220686486),(1181,16241918016),(1182,12886392896),(1183,15033876576),(1184,1085473625686343855),(1185,133606502391978),(1186,871575681714698272472981307409),(1187,130854166069423),(1188,1085498365033504943),(1189,3383631),(1190,29319698112943136233275424),(1191,3416411),(1192,133606435078322),(1193,1071978771534971087),(1194,65893393987040003142942866),(1195,990912328639307915),(1196,127556637876399),(1197,12282355882),(1198,1134992872366907451),(1199,133606435135689),(1200,15973507238),(1201,927821796849270862),(1202,1134986279256449055),(1203,8191327264458348347539),(1204,968389382498336903),(1205,83568185696280),(1206,842274297670213779),(1207,1085498366644265136),(1208,3481969),(1209,309519165923820841466545766479),(1210,1135030266030686301),(1211,11585037196439035699226),(1212,94905289007684416478355482),(1213,130853629116465),(1214,1634842402890383392),(1215,68625898512183373512982781257176440906),(1216,12550873242),(1217,1855518784631537696),(1218,19647258443769736931311642),(1219,14362574876),(1220,247607956756593337525648572422),(1221,63144820767615710193695396619493015584),(1222,122105197422657603369189401),(1223,1418669620776599584),(1224,1053944579064004651),(1225,10551785325185745502233),(1226,8781708647057862475915),(1227,1071985919098314891),(1228,129207314800838),(1229,1139544862318485724),(1230,76472749431397803013767362),(1231,1008885487811026975),(1232,123154966773807),(1233,8781704123664877830279),(1234,3481963),(1235,32644945066126123295170586),(1236,16980476124),(1237,139104597278913),(1238,927827294809219100),(1239,132506990543049),(1240,122060489121946),(1241,14020088508102268911676),(1242,1071980420332642505),(1243,1013428127551529110),(1244,1094495120404332698),(1245,13577366650333239574576),(1246,14430101706),(1247,8302030249098034733250),(1248,7084252354570109820987),(1249,999917328870465671),(1250,995414828352340162),(1251,34156139261156903793066016),(1252,1071953480082743435),(1253,1103501219409232066),(1254,1013429227600052418),(1255,1067475172176052429),(1256,1080977169931051089),(1257,1013431426891710658),(1258,8781650092566124912779),(1259,155186539079191546771280519075977541050402),(1260,999912930287337647),(1261,684627416971264024),(1262,106114684526737),(1263,68010268680587349425651862),(1264,104576031414278396255133725),(1265,1094477526070509718),(1266,1013431976446238880),(1267,1094477526070542490),(1268,1013431976714641568),(1269,11806353092076122865689),(1270,8855306451275415290000),(1271,8781650092015765119115),(1272,16309305554),(1273,1094477526070411414),(1274,8966117539351138853014),(1275,133605831188693),(1276,12986944727638752886809),(1277,999917328870744214),(1278,819750799357165599),(1279,1071962825931497515),(1280,1292586425544015904),(1281,29319808829410534100279318),(1282,8191340771957957787802),(1283,999919527894032538),(1284,10551929440923711389721),(1285,1094498968359362743),(1286,101167351906451),(1287,264946977058585753522872246294),(1288,8302034753246612430993),(1289,1094478076094898330),(1290,70730351792736862400528588),(1291,11806479192865420607517),(1292,73752592532275843088703636),(1293,13356005721448725102666),(1294,869298094524833945),(1295,1013429226861772953),(1296,16443203754),(1297,29319698112917294823981078),(1298,10551803340134145040406),(1299,5756068777307792465944),(1300,118211594543254),(1301,12765709902292852490266),(1302,1562802403186245664),(1303,29319845736440270149648410),(1304,1099011914909311159),(1305,1094498966547349654),(1306,37783101309053012942479389),(1307,13577312604388730871887),(1308,8080624277619236724887),(1309,12987052816778924392473),(1310,1139516820946157725),(1311,111225787599529900205940815),(1312,1873550777474809888),(1313,9003105606939157643476),(1314,100957333602311148436799560),(1315,72544330844992961991303368),(1316,1139516820946133145),(1317,73451025250241278253842632),(1318,15772426447),(1319,1071984269831315657),(1320,8302034751047790174353),(1321,1598832846251032610),(1322,34156139369260888915304480),(1323,113259898593304),(1324,127558517186767),(1325,37782510927659966457446429),(1326,999917878962176135),(1327,34156139369260889183813712),(1328,123708011675801),(1329,134156727763133),(1330,657601420891643951),(1331,16309379282),(1332,1562802403186180128),(1333,10551929453568162258970),(1334,1067476821644869837),(1335,129207314809039),(1336,950360688727310483),(1337,1925342),(1338,71939757254709658328088714),(1339,134156727894201),(1340,1855536378965327952),(1341,71939646574251814482936002),(1342,1071980970021150855),(1343,1080994767620866246),(1344,67103463572353292891824282),(1345,122060220793039),(1346,1089950282311917599),(1347,122059751022727),(1348,8265136760399987286172),(1349,1855536378965262368),(1350,309519165923766794971811274812),(1351,15089945614032249954338),(1352,12765561280205473407007),(1353,554664240915893805352257896631),(1354,8966171565502290649262),(1355,869298094524833937),(1356,121510599155912),(1357,8191340772507713495179),(1358,16108036305),(1359,76473561182725834091962572),(1360,999917878961135687),(1361,15975290227836303171606),(1362,8966117539350199099539),(1363,118761685926095),(1364,1630433372470599754),(1365,101167352135815),(1366,133605831123122),(1367,1071984268556034183),(1368,1818831),(1369,1794255),(1370,1974494),(1371,113261911916591),(1372,14430109903),(1373,4612172457219889520669),(1374,1139540462862344379),(1375,104576695564619044209549341),(1376,129207046365323),(1377,118761685901459),(1378,19647258430245742634549270),(1379,118211392790675),(1380,106115221422237),(1381,100065759207481),(1382,1013431975707648145),(1383,1080994767621005510),(1384,1032515441575152628765896966170),(1385,134156726722611),(1386,1053945679448522926),(1387,999917878962077719),(1388,1067469673946742978),(1389,63169953139549035506647062),(1390,9298140877039728304144),(1391,13577366650333239771216),(1392,139104597278905),(1393,1288114707726852118),(1394,34155991687204313848217632),(1395,12765709898993713274909),(1396,139104396075228),(1397,869298094457725081),(1398,106115489857585),(1399,1134992876057927741),(1400,1094507216374522057),(1401,8966090515553747280019),(1402,73148203422957272563351750),(1403,12765628834750780817487),(1404,132506319511753),(1405,1932097572630626384),(1406,73449401725068866288173190),(1407,12064490416065755627530),(1408,1139532215182966941),(1409,71939388301819284595196098),(1410,1558361479949549659),(1411,1085473625686147217),(1412,8302030243599805333661),(1413,227808473021290068920909422617),(1414,139104530170044),(1415,12765561280206010277917),(1416,1094506666618585286),(1417,102816619372694),(1418,116009685147786),(1419,130853696299143),(1420,8191327264457945694343),(1421,13893165238),(1422,1013428126947156118),(1423,133048558018607),(1424,1058448728716075162),(1425,873792346357121158),(1426,1094505567106973866),(1427,68010231737541454230691894),(1428,1071962825931669649),(1429,4827792908710909829262290019557514),(1430,927825089276403736),(1431,138546787246127),(1432,100060860170287),(1433,4464548965583463874585),(1434,819750794995089439),(1435,138552290541615),(1436,14315123796898765725730),(1437,37781330205425513064038426),(1438,1013431425616593053),(1439,29319808829428677921341469),(1440,133605831155925),(1441,927841588460568607),(1442,1071984819653968047),(1443,8781650098613506400395),(1444,132502896590993),(1445,240188176272918691969226989599),(1446,133606435135701),(1447,981904030141407378),(1448,139104597278899),(1449,8892402629996925550791),(1450,15973671119),(1451,1085498363825406097),(1452,106115488948257),(1453,105562780467247),(1454,589330189051624733917589323914),(1455,1589821252104241226),(1456,71939757254718455763255434),(1457,12953297049),(1458,1099011912359174291),(1459,68009715179155706009034897),(1460,94905289007702009469853725),(1461,954876934147858626),(1462,67103352950434546278785162),(1463,999917878962102422),(1464,19647258443765338347929626),(1465,873796744135131270),(1466,1094498968963571890),(1467,133605831172311),(1468,101167352111254),(1469,8043465016613079097377),(1470,11806208973588706598929),(1471,124259244040358),(1472,8781636581217151762586),(1473,968390481809039554),(1474,8338896709048270700678),(1475,76473561110659443088392348),(1476,309519165923789295375412863002),(1477,7674750846159474008204),(1478,14430101654),(1479,1008885487811289135),(1480,113262181089338),(1481,9664323631),(1482,113259361976367),(1483,13825605679),(1484,123151745409071),(1485,596759038692839532856132255920),(1486,927843788289327131),(1487,1080966175620202523),(1488,12987070831177165439005),(1489,13825851536),(1490,113262583087151),(1491,11812593834),(1492,824256600088977543),(1493,133605830893746),(1494,1094505567106941094),(1495,12550873258),(1496,995415378779332754),(1497,65289410570967669760229511),(1498,3772914452891313473939676049178655),(1499,1134992874514653275),(1500,113811266068650),(1501,702645111263797276),(1502,981868288160776281),(1503,72846562326919316359364784),(1504,8264979100320718872634),(1505,7895909072372517560347),(1506,70730351788228314701971594),(1507,968374537145409671),(1508,66498483964537087903039633),(1509,122059683872966),(1510,106115422945440),(1511,1139544862251368636),(1512,1058448728514551943),(1513,1135028616763613340),(1514,1053911039865626654),(1515,995413179554291858),(1516,67103352950441142543122578),(1517,1013426478418247825),(1518,1071953480082710663),(1519,1004399485672153223),(1520,8191345281055142944907),(1521,16443203723),(1522,12987016787981905813536),(1523,65289410570967669760229521),(1524,132506990543024),(1525,579423948580465087757011222722),(1526,914332989407846546),(1527,16241836062),(1528,16241057822),(1529,981843547941068830),(1530,12765628834750780792858),(1531,130854166061105),(1532,37783396411922745173213213),(1533,13355929156955920621615),(1534,1135026959375114270),(1535,11812593799),(1536,9298240007917839073450),(1537,65894353330339971014918343),(1538,123159664853081),(1539,71939794188743398680805580),(1540,7896134288640320413774),(1541,134702523932838),(1542,15772401839),(1543,114908629901446),(1544,15771574302),(1545,58639839069350577686372486),(1546,1818799),(1547,557140121178954527386537312416),(1548,68010268676079900903882912),(1549,7969822190145430036616),(1550,12987016787981637378080),(1551,136123914217848281091900132054675910377478),(1552,37783211921949165929889821),(1553,1634859997224173600),(1554,139101174423728),(1555,9298086833846011830353),(1556,106115490046128),(1557,37782916841612276182507549),(1558,7121168354119737008158),(1559,1139541005906608234),(1560,8265069165717538734161),(1561,101167352135855),(1562,133603012305071),(1563,12765628834200420999194),(1564,13355924648408021327914),(1565,15101288623),(1566,981870491076845706),(1567,846779546229465235),(1568,8633945524040772239534),(1569,968375087236792473),(1570,8302030247998388715677),(1571,1013430876397756576),(1572,981870489063325789),(1573,15101190319),(1574,986403781008244890),(1575,1099011914909573335),(1576,8966117539351138852999),(1577,1012654900665982928595003260938),(1578,8191345281055143190685),(1579,14630469719),(1580,14966972598),(1581,1094478076094898346),(1582,1094477526137757831),(1583,8855306447427124600989),(1584,8191349782456284315798),(1585,102816619552907),(1586,1044953322795352199),(1587,828762948696760467),(1588,968375087236792467),(1589,14362239006),(1590,16308322334),(1591,7651278878),(1592,1843407),(1593,8117288054694580789388),(1594,1094495120404078731),(1595,122609975640142),(1596,101167352037523),(1597,981870484633411611),(1598,132507191853200),(1599,8265123242997524987979),(1600,1139516821147631786),(1601,16175194158),(1602,37782510941182860168790047),(1603,119858982183002),(1604,123157517066336),(1605,1982646),(1606,85768014356507),(1607,6862891406993494630427),(1608,963872585039691799),(1609,1008885483583037465),(1610,133055940337760),(1611,8053448721),(1612,1094502817254269129),(1613,139104530219195),(1614,1058448729051619463),(1615,1008919572671488031),(1616,123159127523375),(1617,11806425149670160719904),(1618,7932973734145591230602),(1619,968380582781444234),(1620,1139540461117464759),(1621,8265145765942725566495),(1622,10588994098295986184221),(1623,109412398870107956040917039),(1624,869298093920878737),(1625,1990851),(1626,1099011913835569335),(1627,8191327264458147258515),(1628,27808651491857247890653210),(1629,2351385),(1630,119861129715802),(1631,68010268680575800996765841),(1632,68010268581477917295583377),(1633,8191318186330660544543),(1634,7822338328239730204809),(1635,63171945428472179177283610),(1636,8966135553199758000274),(1637,106114617442449),(1638,16175055023),(1639,68010268680585698883141777),(1640,117570471175457090184601610),(1641,132504104624303),(1642,1085498365570318473),(1643,139104530170013),(1644,68010268698602297624223938),(1645,12765583798204147130397),(1646,792376528217830102324822147098),(1647,963883575726694431),(1648,72846562277375322143342768),(1649,963849490866233375),(1650,14020088509750865256508),(1651,73451025250231382111993990),(1652,1013432526066860079),(1653,963823652343128097),(1654,14361944111),(1655,111612712575115),(1656,3732416480631746550397719739105311),(1657,16980476089),(1658,13825138735),(1659,9335043381186522202260),(1660,9298239962829606625341),(1661,8855419025868774957083),(1662,13023910258534722691104),(1663,279803768724178326555694850080),(1664,13825917102),(1665,12214460463),(1666,102266258972730),(1667,113262180384815),(1668,29319808824921777947009053),(1669,16241336350),(1671,8080601732130087682126),(1672,1004423126312288303),(1673,8043708243427744768027),(1674,623987674153044842249711779871),(1676,113255536517151),(1677,113261375315999),(1678,1008885487811289119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346a686c8f90079 0x8e0118017029a 0x53601184d31a19 0x337268bc5c71091) (w 0x18fc44a866f0cf6 0xa0c1198c4299bb 0x1b4269891a9a37 0x346c424491b807a)) (q (w 0x246c03684d30b8e 0x8e01e8023029a 0x2aac007414d90de 0x17240a6491b8ca6) (w 0x33220a6c02310a2 0x21a268fc269019e 0x32ac0a64d2198fe 0x1e3a011c03d0046))) (q (q (w 0x32ae3c5814d89a2 0x24430586330249 0x49635a846c8123 0x182e3b583410ee9) (w 0x1c6a319c60116c1 0x24ba0c4c1810312 0xf542374b618046 0xe432e43d588e2)) (q (w 0xe60da81fb0a0a 0x211a691c2370535 0x212a692c8450aaa 0x220a693c7d704ea) (w 0x6043b54d2997ca 0x21d441788b29a57 0x18042a548b38f56 0x171c68d87988a97)))) (q (q (q (w 0x8c5b089350f36 0x20242698ba48047 0x34b601188e496c3 0x1d92697c2fb1621) (w 0x7441494d3182d2 0x34ce0b48a028527 0x278269ac5c91011 0x1b845484d378926)) (q (w 0x134c69a46e183a2 0x8e01188171a5a 0xb7c696c197172d 0x34ee69682da9a73) (w 0x1e3a69ec06d0f29 0x19fc2678d3f80da 0x1f5c0368bee8cff 0xf25f7c03d0b9e))) (q (q (w 0x2c7e5f78849163e 0x2e5a14bc2970e61 0x34f44224bef844a 0x350e69f883e9a83) (w 0x8c6a2c28706a1 0x351e011803d1a5a 0x21946a4c5cb0fb5 0x5a40b9871a9a97)) (q (w 0x1fe03f88469a9b 0x353e12282530b5d 0x354621884230201 0x1de43cd810f12f1) (w 0xe024bcc7ff1112 0x1fc2039c07b00e6 0x35442d84d059a0a 0xb6c122825304a2))))) (q (q (q (q (w 0x2c7c01187d9050e 0x2c7e01e80231a5a 0x34b63f485cb1111 0x17ea3ddc2b50f75) (w 0x227423ac5c108ea 0x156e0cb855a9aa7 0x8c58f82851746 0x35340bf871c9aab)) (q (w 0x2e7c1ce89ba82ff 0xa445ce8b2f173a 0x7ec37c865d0cde 0x350468381d10cc6) (w 0x81c5b18345036a 0x65c16d82df0542 0x8c58f8285007a 0xf45cb8d551a8e))) (q (q (w 0x19761178c4085bf 0xb7e16f8023163e 0x337a5cfc1970f75 0x351e06b878d01ae) (w 0xf4142855b171d 0xa1469c4d4d8046 0x17ac2d0886c9a73 0x1b9438a8bfb01f2)) (q (w 0x91443886630aaa 0x65c16d8d450542 0x34e410381d1050a 0x8c5c788690fee) (w 0x2c7c4208d4d10d6 0x347207cc2df007a 0x210407c8791173e 0x353a07cc02305be)))) (q (q (q (w 0x5a451242df8a12 0x198e2e587fe8b43 0x5943b8486d8f9e 0x1e341888bf0963f) (w 0x340407c8d471a32 0xa141228269007a 0x310a07cc0231a02 0x340414280f9048a)) (q (w 0xcc3b540f98046 0x2f0c3f94b8f909a 0x206c4218b8e973f 0xf407c8d3a971f) (w 0x3e60118d01050a 0x194c0348a650cd5 0x3e2034caab0536 0x65c4cf466b98b2))) (q (q (w 0x29962e08bce933f 0x18040cb82190159 0x2fc6269892e9787 0x17c38d8d090e45) (w 0x156c0bf803d0dd6 0x19ac5f882851492 0x1c3a524c02301f2 0x2c4c11780d30ca6)) (q (w 0xb0c2698a4912da 0x19ac14280f909a2 0xb0c23a84870046 0x134c3358023050a) (w 0x194c09b447581f2 0x1a245da41378536 0x11d411482d88e1f 0xa1416182db032e)))))) (q (q (q (q (q (w 0xb6a0cbc0230cd6 0xa143c882c3133e 0x65c3e080230cd6 0x180410c87ba832f) (w 0x11d65f880f88433 0x5fc375870f19c5 0x1f0410c8ce28f83 0x25d423a82850ab6)) (q (w 0x8c269866b16c6 0x86607c84d1032e 0x261a2adcbc30f75 0x2d8c38747bb82d2) (w 0x1bec68f47c198ae 0xcc42a84870456 0x215c3f98b9f1712 0x21743d3881f10a6))) (q (q (w 0xa143dd87c10eda 0x19ac5b1897508ea 0x13440cb802309a6 0x134c2ad821901f2) (w 0x8e07c81970046 0x8c0cbc4d31251 0x1d1a011c0f9007a 0x1cfa07cc17502de)) (q (w 0x220a10cc175030e 0x202223ac7e30b96 0x156e26984878c76 0x1d5a335c28105b5) (w 0x1e9e3a686fb8b92 0x1eee2e480c30ead 0x1f0616182811aa5 0xa6c3298c3d04d1)))) (q (q (q (w 0x134c3e04853845e 0x5bc0b4873c8f83 0x1cfc0bd875a92db 0x8940d0417b92da) (w 0x156a4b6c2db05b2 0x1724441455b8f82 0x267e68c8cde8f83 0x8bc1348c3f00d1)) (q (w 0x1d2c22a884a80d3 0x16ea589c06d1493 0x171c50188490176 0x1b43b5884b18ee) (w 0x267c0fb80231626 0x342a5c4c28109ae 0x163c2a985f90b82 0x115427386c712e2))) (q (q (w 0x1e6c26b80230e7e 0xb643cb8207185a 0x135c011896d05b6 0x2e243c582810586) (w 0x7dc011817b03ee 0x11543ff4b8989ae 0x1ce422a8718976b 0x138c2728a49073e)) (q (w 0x30b60c88b969787 0xb14621c28105b6 0x156e2ad8ba51712 0x2e542698ce317e1) (w 0x1fcc26987f09713 0x2fc420c8d14972b 0x22225f8c41909aa 0x350262bc75908aa))))) (q (q (q (q (w 0x2fd462cc79b1822 0x1b0447d8c8d00da 0x2c4c62c4ce39a0e 0x29245dd8abb0682) (w 0x2ed65da874498b3 0x154c1cb83c3113d 0x31645e184e517ca 0x134c524860119c6)) (q (w 0x7dc0118bb5180a 0x7dc0118c5709ae 0xf0e23584d712ea 0x19fc62ccc771079) (w 0x342620c8cec8cff 0x135c60284cf1779 0x1344269884e9a2b 0x2e74504467f8cfe))) (q (q (w 0x30c2d04d198e96 0x13443a787f50ede 0x191c6848cab1a32 0x7dc011867f0d9a) (w 0x1b446345a189ae 0x126c4264b2f965e 0x2cbe5978cab8ed6 0x135c5f88b931711)) (q (w 0x12446134b8988d6 0x5325f8c4e709c6 0x6445c48c430dd6 0x53614082db02c2) (w 0x1bae442849b0eed 0x2e26271806d1955 0x8c5c4806d1811 0x2e2620c84d703ee)))) (q (q (q (w 0x1e2c3cb88c717c9 0x2e2433f48c78f3a 0x27e4427467f918e 0x1344269874f12ea) (w 0x135c0fb80230cfe 0xf0c271467f8b42 0x1e9401a43c3976e 0xd6036876b109a)) (q (w 0xd43ce80a90eb5 0x341c646846f05ce 0x23ec3618bb714ae 0x2e7c05440358d82) (w 0x1c3c5ca885d0eda 0x3234054470f976e 0x1c3c3ce87830eb6 0x1b0c01a838309a6))) (q (q (w 0x1c433f8bb70786 0x5840a6896d0342 0x7dc011828105b6 0xd7c185403589ae) (w 0x644034885280e3 0x2f0c2488c5680d3 0xc2e0c88852829b 0xb6a0a6c14d17e1)) (q (w 0x1a65cb81f700d2 0x49c1348aab01bd 0x8c0d088e1045e 0x134c18584d703ee) (w 0x1a616d806909a2 0x2192185cd171095 0xa04034467f997a 0x2cbc2714035806a))))))) (q (q (q (q (q (q (w 0x135c0fb80231a2a 0x338c3c540698786 0x191c5db8d071142 0x2ec03486cd0b42) (w 0xd4160824504d2 0x27c2d8889c80d3 0x94c1348aab01be 0x135c0fb8023048a)) (q (w 0xad403484d3006a 0x5ea034c281006a 0x7dc01180690582 0x227a01ac03509ae) (w 0x13945248069873a 0x1cfa1e1c4d709c6 0x1c620c2c173030a 0x6160c2871d02de))) (q (q (w 0x1fea2d0c7c110ad 0x34942f7470f8a12 0xd45d247c1909a 0x280450448538ab6) (w 0x202c0d3811f0922 0x206442984d109a6 0x1e1407c87eb0e8e 0x7dc011855b006a)) (q (w 0x1b440341a789ae 0x69c224880909a6 0x156c01a87850e8e 0x69e26b81f70046) (w 0x126c405804d0ec9 0x2b8c470449b8922 0x280c36687650c8e 0x2d8422480c309c6)))) (q (q (q (w 0x206424d8d111016 0xd43c280f90e8e 0x135c0fb80230ab6 0x6445644035834e) (w 0x126e1408ac8834f 0x2c1a2adc16102f6 0xb1454b48538322 0xb2401a8ab0918f)) (q (w 0x29ca500ccf513f3 0xf0a52bc2c9006a 0x424245815f115e 0x14742da48af88fe) (w 0x22bc2444a9784ce 0x22be1198a968913 0x180c66f8ae387ca 0x2e72583c2c9006a))) (q (q (w 0x2c1a597c15f00da 0x93c2d84b079402 0x2d042344b6187ca 0x10fc21c830d0a36) (w 0x337c1f28b6104c6 0xd458384d70c06 0x2c1e50080e30592 0x2c1a079c19101e5)) (q (w 0x2ef44a24b0793f2 0x2f0c0a68add10ce 0x350c08f8a2e829b 0x135c4ba8b131a0e) (w 0xb6a4a2c16f01c6 0x16bc1298c2918be 0x8cc2ba82670a3a 0x2c1c0fb83d3128a))))) (q (q (q (q (w 0xa0416480350c06 0xb2401a8603115e 0x147c21f48af8502 0x200408f8866928b) (w 0x22be4fc88ae960f 0x12f25b0cacf0879 0x47c3914b8986f2 0x57c02f872f172b)) (q (w 0x2ede17f8468973f 0x2fc611e8a731881 0x302606c80db0a19 0xd40fb8bf1115d) (w 0xb0461448af8592 0x6864f682290342 0x2ad24f6c97910f9 0x22025f8c2c9006a))) (q (q (w 0x139c2e38cab073a 0x19bc36089ed0786 0x27b6597863f112a 0x18fc22a866f12f1) (w 0x69c4128b2f13da 0x2ec0b780e3172e 0xd45f88ab1115e 0x1ce24bcca570592)) (q (w 0xa044bc49ed8b8e 0x139c1ce86ea92f3 0xd5c00746eb9956 0xf9c5144c2785da) (w 0x222401987789853 0x1ffc41a87ad10ee 0x341c0d48b8e9883 0x138a5c7c1fb00da)))) (q (q (q (w 0x2e3c33088eb0dd6 0xb6c16c8191040e 0x684134822b048a 0x68626b81f70502) (w 0x3102330c06d1a2d 0x6d40d08455034e 0x2fc4134826d0456 0xa04071816f12f2)) (q (w 0xc4c5b041a1972e 0xd40d08581034f 0x295c44e850b0592 0x686457897917e2) (w 0x9b640081d110fd 0x2a9c4538a390c4d 0x29645678a7f153a 0x23e2375c5230626))) (q (q (w 0x29cc32e46618cc2 0x22be164803503ee 0x2b0460441a18342 0x25e6189843c91f3) (w 0x1224241804716e5 0x2ec48a83e5152e 0x280c3b5448981b6 0x1224466839d107e)) (q (w 0x1b0427184e70916 0x2e5c4638b2f112a 0x180c55880bb19be 0xa042dd82c9006a) (w 0x2fc4500816f01c6 0xcac23441a18342 0x2c4a244c439087e 0x38c16480351562)))))) (q (q (q (q (q (w 0x22ea0d0c6610342 0x16044de85bb85da 0x2ac40d048bb8626 0x2b5a0d0c2c9006a) (w 0x2f043fa48cd861a 0x68645781a09403 0x83c0db820b14a5 0x1e542aa8caf1376)) (q (w 0x25c43cd85c71822 0x139c36086c70e2e 0x1df45f88797073a 0x1e2c3c1879d0f26) (w 0x82e071855b0342 0x68410584550f35 0x171c3cd420b93f2 0x156e646828e841f))) (q (q (w 0x338a4fccae30c05 0x1d6c4fc878f0926 0x139c4978b97118e 0x1e2c1ce879b08aa) (w 0x180c2ba87970b02 0x68410582c9006a 0x58451e817a93f3 0xa0410580e313f2)) (q (w 0x22bc0d0879b1a16 0x82e5588b968343 0x1d5a2ddc5bb0729 0x33c50648af8b8e) (w 0x1de40b48c40819f 0x1cfc2c08b2c93f3 0x68416480350c06 0x280e03087388343)))) (q (q (q (w 0x346c4cf4a0d9096 0xb2401a81a11562 0x2894450876e9473 0x1b45c6830a947b) (w 0x28e40d0889d01ae 0x342c68d892e9473 0x68651c81a10f36 0x218a0eec1dd001d)) (q (w 0x18c4254a399366 0x133c6284a538e72 0x2a5e2bd8b2494af 0xa32079c0f3002d) (w 0x15ec525428d8aea 0x27604e8c3e9497 0x80a56bc583128d 0x134c45d4ae38c02))) (q (q (w 0xdde28783769177 0x16e2287c5110abd 0x62c5b341ad835a 0xdb6288836c8abf) (w 0x2a02288c18b1981 0x5a401945b99362 0x69e26981a68067 0x16b2375c4d30dd5)) (q (w 0x16fc54f4a818a12 0x6b628981ac953f 0xf3252dc18114b5 0xa041a843cd85fa) (w 0x2c4e6388b9686a3 0x2892592c05f0285 0xbbc2d64b2d8186 0x2d861408bcc965f))))) (q (q (q (q (w 0x1dea1c7c38f0fe5 0x5ac38d47f3822a 0x289e513873e96cf 0x127c5ed8a1f0a01) (w 0x2d9a5c7c365093a 0x180a5b3ca2702c6 0x8cc12983450a9a 0x2ac4676890e9783)) (q (w 0x21542258752979b 0x30462c1803c97e3 0x160c2914c3f8c06 0x2b5c01e4c438376) (w 0x317e4a4803c98a3 0x33540164cab8aea 0xb5616a866a995f 0x5fc3988b1f0f21))) (q (q (w 0x19ae5e68c3e82ff 0x2e5a16ac2d515ad 0x58c3b84b1f833a 0xbac17c8a92979b) (w 0x32f6030873285f3 0x2c3a620cc4110dd 0x19b447d828f15a6 0x6540c889a095a7)) (q (w 0x32560d08c949983 0x69e2c086eb034d 0x142c0d38b1f1929 0x310c01e866b14e6) (w 0x1972375ca730a16 0x197653986030b06 0xcf464ac3e508fd 0x19d44d3848b12ea)))) (q (q (q (w 0x21a4155810f0aaa 0x33563b887f70f22 0x68466a819d0415 0x1bac539865d007a) (w 0x674482420b8cd6 0x684105879710d6 0x6744b2420b807a 0x68410588710f3a)) (q (w 0x342a105cc15007a 0x142c0d386618cc2 0x309c4de46eb807a 0x91463486eb0cc2) (w 0xb6c01e8345037e 0x1986140820b0cd6 0x24e45ed89cd13bd 0x2f0416d46eb877e))) (q (q (w 0x82c33089058502 0x684660820b982a 0x1ab41804661807a 0x82c330849a8d5b) (w 0x34343cd420b982a 0x19ac539850b034e 0x67448246618416 0x6844378c970e72)) (q (w 0x3054330820b0f96 0x198632389168417 0xa4a105cab50415 0x5dc38e466b8456) (w 0x5de5b38a270eb6 0x1fc4482c0610e45 0x277e030871892cb 0x23f45fa4a278e7e)))))))) (q (q (q (q (q (q (q (w 0x4542498be516cf 0x309e08a8bf49783 0x68430185811941 0x2c4c01e4c97807a) (w 0x82c1a88c97033a 0x8ec6344b13982a 0xbdc17782f88477 0x6ec117826685f3)) (q (w 0x325e11f8c6884cf 0x1e1249bc0d9126d 0xe42660c0f90432 0x32cc0074cd58092) (w 0x16e609685b899c7 0x33b60eb82bd18b5 0x164267ac6851195 0x177467a48d191a2))) (q (q (w 0x84c27388d10d9a 0x7e635d81f899eb 0x177c2c886151195 0x33da30ac2130bb6) (w 0x33de057802b1602 0x5a684cd310f09 0x342e22084470872 0x3341fb80e30911)) (q (w 0x4359862907b6 0x228400a808d0c22 0x28bc36683d30c8e 0x608f84d709c6) (w 0x54037861f0c19 0x2f9410e821b042e 0x191c36082d31142 0x11bc35e88fb0d0a)))) (q (q (q (w 0x17742c8406f823e 0xf7c2d840cd85a6 0xfde0c581528437 0x1d6a17cc2f9001d) (w 0x1226684818102ea 0x187e40381750f15 0x201a314c4ad0905 0x3426408880b186e)) (q (w 0x344648381750d3d 0xa4268bc2a51665 0x8fc4884d199322 0x3476569867a9223) (w 0x1b6a380c701070d 0x34c62488d1f854e 0x2d42052c0a514e1 0xeb41c94a718492))) (q (q (w 0x34e6152829096a3 0x22fa1c5c3ad0715 0xbe447448bf840e 0x15e0d2805685f3) (w 0x34ee05080a30b69 0x35063ca8bf50f15 0x2d1a6a1c9f70979 0x18825a3c5770776)) (q (w 0x18726a2c66f054e 0x22dc1474d4781b2 0x22de3418673059e 0x2e5a6a6cbdb172d) (w 0x7845d74d538326 0x355e15887629aab 0x86a6acc1d7053d 0x8cc2d9421b8b7e))))) (q (q (q (q (w 0x8fc1f485b48b67 0x2409983f09ab7 0x35761a7847e87e3 0x357e17782eb086d) (w 0x2b0c5b6850d16fd 0x302414a4ac38626 0x285214ac50b0a1a 0x154c4e34d5d9aba)) (q (w 0x358e1ef8aa69ac3 0x119a1f8c35507e1 0x115c45d4d658176 0x218433a87f49acf) (w 0xbfc1f18a148ceb 0x35ae15889b29ad3 0x2e0e4458d5f1705 0x1fec3fe8d6b1001))) (q (q (w 0x20c41804d6d8ec6 0x3fc12681049adf 0x35ce2b28c069ae3 0x1d8a6bac95b0079) (w 0x34b26bbc74502f2 0x2fd26bcc0850556 0x9dc3e847018e02 0x21345fa886684ef)) (q (w 0x1fcc4334d7b90fe 0x263e4c782908fe7 0x192a51cca3910c1 0x79c28986af038a) (w 0x17b41fe83db111a 0x744412464b859e 0x155461546af9676 0x20444038819104b)))) (q (q (q (w 0x2cee40987651016 0x1e543ad88250f2d 0x2e8a412c78f0f16 0x147c1014c2b8406) (w 0x5c40b3871a9afb 0x1b4594803c8e37 0x35fe030872e9653 0x2cf26c0c5cb10f9)) (q (w 0x47c2374d83861a 0x361e45086b71b0b 0x23ba6c4c2a71665 0x21a44088733073e) (w 0xf361e68b889b17 0x294c5c4c5cb0e41 0x36043f0406380c6 0x31fc585879094a7))) (q (q (w 0x2c2e3ee88690ea2 0x1e143cd8d890e7d 0x1e426c4c7911b03 0x6160c287511926) (w 0x2102649c0c1141d 0x5d449e461f8c3e 0x21a40ba88109b1b 0x36460ba880a9b1f)) (q (w 0x6aa380c11f0e01 0x71410b825d0116 0x223416788a1051e 0x1c5434286470c32) (w 0x201c08f82a70f82 0x1e2c4218847107e 0x2a4448189b2842f 0x21a463f8791054e)))))) (q (q (q (q (q (w 0x364e406886b10be 0x365605d86bb116d 0x1e526c8cd910f1d 0x27fc01e4d979b1e) (w 0x2694398806d0a7e 0x155454886b900c2 0x217c4348c7f0f22 0x1c3429c49ff90d6)) (q (w 0x1f1c33d867d11f6 0x2cf413e8d13131e 0x116c153884b0e96 0x213441f880708ba) (w 0x14e62458841108a 0x1c924c7c8fb17e9 0x2da4030803d0446 0x81c44687650f0a))) (q (q (w 0x206415282d096d3 0x1a1430c8b690ef6 0x81c6468bf50d7a 0xf4111872e96d3) (w 0x202c63d86af00c2 0x3666103878f10ce 0x18401e82230e65 0x1e5443f88110d5e)) (q (w 0x81c6cc8c8d16d2 0x13cc22d8ce1167a 0x5e43b546af8916 0x117422d8b3d0e96) (w 0x11d25b4c841100e 0x366647d870b1366 0x366e1a08c8d1971 0x366c3c781670edd)))) (q (q (q (w 0x58c3c24d9d92ba 0x36726cfc7650e8e 0x59c3ba4d9d83a2 0xf46cf8d9d0f2a) (w 0x338459e81770446 0x122c279845d08b6 0x36760e8803c89e7 0x47c6708cb90446)) (q (w 0x1e4446a8379054e 0x217c434880d18fe 0x122c27984bd10e2 0x1cf2279cb69081a) (w 0xaac65c4da182da 0x2c4c6964da3822a 0x2dee5bd880a9b4b 0x17cc409839d09d1))) (q (q (w 0xff42ae80fa89d3 0x17bc0e287ab10ea 0xa9c3e389b319ca 0x26cc2aa828a87fb) (w 0x11b427483fd1026 0x1b343428bf50682 0x1c34360871711f6 0x28e21fec4e30d86)) (q (w 0x1c4a274c80b054e 0x13a41ce855d95f6 0x187c10b45f390c6 0x34c43c24217909a) (w 0x23ec1a083fd1522 0x192a1fec4e30d82 0x36141538291011a 0x1ea4408811f1142))))) (q (q (q (q (w 0x23ec38683fd0f2a 0x1b0c34286470c32 0xff627186cd0d82 0x1e5c1ce855d1365) (w 0x2d2a2aec2a702ea 0x15744098785073a 0x17cc1fe8d970682 0x2c4c48e43fd89ae)) (q (w 0x192e5898a528abb 0x2bee43188df0f2d 0x23ec1a0828b17e9 0x6446bf428b8e2e) (w 0x369e2e587ce9697 0x2ad26d4c16d1009 0x27dc2624dab8996 0x36b6381850906fe))) (q (q (w 0x366a641cc830c05 0xa9c69e8daf83a2 0x7446d188d89a7b 0x333246cc64b0682) (w 0x1843924da38996 0x12f26d9c7851b63 0x320a6dac2fb05fa 0x1b6c4254c83972e)) (q (w 0x1b6c5014db79082 0xa9c6db893f1b73 0x36ee46a8935127a 0x23ec6a28d211521) (w 0x223433d867d126a 0x36ee2458dba9a43 0x36226dec2a71b6d 0xd0468d88fb1522)))) (q (q (q (w 0x81c4468d8b0cf6 0x122c0dd8dbd0406 0x2e5c01e8c7d11aa 0x36cc4034d899b76) (w 0x1c344c54d899b12 0x139436686c30d0a 0x202c39782a7073e 0x1f1a4c5cc7710be)) (q (w 0x21046938d450cfa 0x320c6c4898a98ef 0x122c1e688d518fa 0x263c43e43cd9b56) (w 0x17bc49f86db0e16 0x81c5f4811f0aa6 0x122c690893518ee 0x185c339498b854e))) (q (q (w 0x24d4115811f051e 0x12f420384130b62 0x122c4c5839706f2 0x34c43cd4617854e) (w 0x1b46db498b8f22 0xf24c5c2a71316 0x122c4c5898f8cb6 0x2fa61118ad69317)) (q (w 0x36ac30b8dab1315 0x7e46c24617879a 0x15d430b41f9823e 0x217c36d88648c2f) (w 0x36ac24582a70c2e 0x17a42eb83fe8c2f 0x15e4111859b0aa6 0xf41cb83990736))))))) (q (q (q (q (q (q (w 0x1c2c03684e509c6 0x47c5fa88fb0d82 0x200c40687851022 0x185c407880b100e) (w 0xf346d5859f0916 0x88c4a3893487ff 0x185c01186028c2f 0xffc1e687911982)) (q (w 0x101c25e46179b56 0x154c2cd85b106f2 0x17bc111822b0b6e 0x1c2c01e828f0bda) (w 0x1af447d81d10c32 0x47c1a08bf51972 0xf3430b848b1b1e 0xa9c6d583ff0c3e))) (q (q (w 0x251c49e459b8aea 0x239230bc8e50446 0xf342cd86170af2 0x166e6c8885e879b) (w 0xf366d583ff079a 0x1c0c284837f1a85 0x185e1bc870687ff 0xf366d583ff0799)) (q (w 0x24fc5078d9517e9 0x3612383c11f10d2 0x32aa407c11f11fe 0x1e4449a88e58342) (w 0x262e1e68dab11ff 0x21040368c5f127d 0x23943eb4c5f8aea 0x31de62f884b0b96)))) (q (q (q (w 0x214e16088530e41 0x89639c822513b9 0x8942e588e510a5 0x130462f8c7700c2) (w 0x126e24d893e844b 0xf346d582251315 0x88c4a38d2c879b 0x1cec036803d0af2)) (q (w 0xf34426879d00c2 0x201c15387c0879b 0x23966cc8bf490a7 0xf4c0428d83086d) (w 0xd042aa8a8d1576 0x24f423a82a714a6 0x1ab24c5c4cb0916 0x12d41538a8d07a6))) (q (q (w 0x1e5c3c287950962 0xf34245878b104a 0x24c0d548258996 0xa441478d85039e) (w 0x1a1430c88fb0f72 0xa9c2e587150e16 0x2114403884b10a6 0x167c2458843108e)) (q (w 0x34f461f4093823e 0x1ee6265848b039f 0x203c0e6806d1ae9 0x12c425a86ad07a6) (w 0x132c24582a70f72 0x1414621803c8f73 0x1ae44d2853b0b1a 0x20441a0855517ea))))) (q (q (q (q (w 0x24c4c587b91026 0xf342458825023e 0x2ec0dd826a8127 0x2894115803d04e2) (w 0xa3c33a8167142e 0xa9c1448c7b0ede 0x5b413e87c68b1b 0xc3421e80d70e9e)) (q (w 0x352c3c7858d167a 0x1c5434286470c32 0x218c40584e910ca 0x132c1e6848b0126) (w 0x85e2cf82168127 0x10dc4a58303070d 0x2a344d983d30e16 0x24fc23a8a53073a))) (q (q (w 0x294c6cc88de8b1b 0xe743034675926a 0x1e543cb879b0aaa 0x1b6c3618d288f73) (w 0xff43dc8d4502ea 0x106415382171b26 0xff2412c48b0b3e 0x20441ce85550c0e)) (q (w 0x201c4068813102e 0x167c2458419104a 0x25c42ed8a3e8c0f 0x219443085f30e22) (w 0x217c41f886309d2 0xf3424580930c0e 0x25c457689ba8127 0x11b430d86b90542)))) (q (q (q (w 0x1ab428083d3072e 0x21425884b5032a 0x155448e83411576 0x132c589864b08ea) (w 0x17ce04983cd0916 0x1b0c52f870d0ded 0x6344e8814d1492 0xf416a81610322)) (q (w 0x211c425891d0342 0xdda303c8411a4a 0xc9c0e485e10f5a 0x1c2c270858b1376) (w 0x155414586c10dde 0x11d452982a9073a 0x162e589858d127e 0x1bbc2728b591375))) (q (q (w 0x1554150828b0d82 0x11d45298675073a 0x6341e1458d927e 0xf436082d502c2) (w 0x21ac57d81a111f6 0x2a443dc84e08c37 0x1c2c38988fb11d6 0x17542eb89728def)) (q (w 0x27fc1ce86f70bd2 0xd042c6861b0aaa 0xc841bb45d78c0e 0xaa451f89bb0392) (w 0x1bdc35c89b312e2 0x220c1ce8a910e02 0x175c437879b0f5a 0x32f20e4c6070682)))))) (q (q (q (q (q (w 0x68401e82d50322 0x16340e488690f2a 0x1304303858b0c02 0x24c1e6848b0be6) (w 0xc865898d4a8393 0x2d2c3c7458b8996 0x352c0d0803d05aa 0x20fc2c584c110be)) (q (w 0x1402049c0930392 0x132c53941c9878a 0x24c1ff80930b1b 0x175e2c683fe8127) (w 0x14ec51f83031121 0x252c38b8971070e 0x15541ce870b0e22 0x2fd22f9c3411366))) (q (q (w 0x1882303c9b31206 0x188631f861b8cde 0x141430c866b0b5d 0xd045fa86e10d7a) (w 0x2f543cb466b823e 0xf44ad8d2c8dc3 0xd0465c81cd04da 0x36b43f9895d10fe)) (q (w 0x213443382890916 0x5b46c3426d8126 0x2ec06b87590f3a 0xc341e9843d1a5a) (w 0x12c425a8b3d0d5a 0x24c433848b04da 0x5d45348a9084db 0x21fc1a0879d0def)))) (q (q (q (w 0x1c0643883ff073a 0x219c426848b04da 0xf3404988851032 0x1c4e1a086f684db) (w 0x122c13684cb0e01 0x221440c8867109a 0x30fa136c3cd0126 0x21343ce870180da)) (q (w 0x2d8c3ac47b98126 0x23ec3608be502de 0x47c1ff884d1af6 0x132c26088710f3a) (w 0x219c442826d0f72 0x24e24583cd0126 0x1aba136cb690a71 0x135c136857509e6))) (q (q (w 0xf340e78b3a879b 0x135c6d6826d0916 0x2ad427441cf8126 0x5e450b867d0e1a) (w 0x1d3c405876f04fa 0x122c6d681cf10ca 0x24c622809308ba 0x9b60b38da0839f)) (q (w 0xc8460a88d90079 0x73c2458dad0aba 0x85a0e7c093188a 0x73c1ff848b156a) (w 0xc861fe8d92842f 0x122c20c8217156a 0x73c1ff84410b3e 0x351452042178126))))) (q (q (q (q (w 0x20fc403878b0c3e 0x2bdc3ca43cd9082 0x13a6589893e87fb 0x23fa279c55d042d) (w 0x8960e78217044a 0x15541ce828b14f1 0x89423a8a530cea 0x85c2748b1309e6)) (q (w 0x122c0498441039e 0x85e10b8b131a96 0x89641f839d10c5 0x73e10b81cf07fd) (w 0x33841118d1b1b75 0x122c20c83cd0642 0x1f1430084410b3e 0x13ac6da84690046))) (q (q (w 0xffc049840d039e 0x36d4260846916c6 0x24c20681cf09d6 0x85e57d887a839f) (w 0x35ea145c3411435 0xb3c33d88fb1b5a 0x122c4ae827d02f2 0x2062190c7f30ef6)) (q (w 0x22243ac83211b4a 0x24c265845d188a 0x28b45484321839e 0x21fc1a0879d02ea) (w 0x20644388867109a 0x24c220848b07fe 0x11a20e7c321039e 0xc846da84c116c6)))) (q (q (q (w 0x24e0e78093081a 0x1e2a031c063187d 0x24d20e7c83f1b0e 0xc866a58a53141e) (w 0x1e5c34282a51945 0x361c35e875b0f0a 0xf469f8c8d08de 0x10f405d81cf182a)) (q (w 0xf36356830d07a6 0xf340b081c902ed 0x35c19081ce879b 0xc341e9843d0176) (w 0xf1452843218d5a 0x1e2c0b8872a87ff 0x35c03184f3900e 0xc840b0850111b6))) (q (q (w 0x122c55a83cd07fe 0x12dc48684af0966 0x309c52940638126 0xc8647d8d4b010a) (w 0x24fc49e81810109 0x14e6022895a879b 0x2145298bc1127d 0xa9465c455d88ea)) (q (w 0x1dc463f81d1022a 0x185467a467590d2 0x1d945e088128c2b 0x25fc36046af9022) (w 0x294c49f834117ca 0xa944c147b988ea 0x24f41908acb0fe7 0x177c0374825810a))))))))) (q (q (q (q (q (q (q (q (w 0xc41e9800103f2 0x16f406b89630872 0x24742e5874b0efe 0x187c42382a51666) (w 0x201c425876b0f16 0x2104421881b0f4a 0x1c1a000c59f0832 0x20343b88791054a)) (q (w 0x21f468b875280df 0x1b0447d8bf50eea 0x177c16741f98786 0x2f943bb8883054a) (w 0x1af447d86850d82 0x10e41e9846f145e 0x1bc35781f901ae 0x1e42383cc8d0aba))) (q (q (w 0x1224406877102ce 0x122438380008913 0x2ec45b8d4a8003 0xe745f2879f11d6) (w 0x1e3c43182a518f6 0x20fc405876f10be 0x122c55a84890002 0x2334507400180c6)) (q (w 0x210443487911602 0x233458047078916 0xff20e7c48b039e 0x2dbc6b743fd9b0a) (w 0x1b041e18be501ae 0x73c3dc83fd11f6 0x12e435683d30e0e 0x73e24580930976)))) (q (q (q (w 0x5b418684170ea1 0x24fc40687911602 0x35c6c689348e0f 0x3304580830d087a) (w 0x18c04981cf0e0e 0x3142000cab50002 0x25c406682070426 0x1b343638d4b0d0a)) (q (w 0x218c6c8839d17ca 0x20fc432880b10be 0x122c0318ab50002 0x18e03788408003) (w 0xa945998d1b0e95 0x201c425876b123a 0x1cfc06b88b680df 0xa945fa8b330d76))) (q (q (w 0x1e143cd8795126a 0xb420e7cc8d0eb6 0x19ec0118d9b0a7a 0x294c1908825054a) (w 0x14f63008085127a 0x2ccc3a9865b0045 0x1dd443e8733054a 0x80a383c4cb0c02)) (q (w 0x2de434281bb05ea 0x1b405d86bd007a 0x18043838a0f17ea 0x263a17acc8d00c2) (w 0x14f417a8725006a 0x18c03781cf00c2 0x1be26586010916 0x9c42d38d1d059d))))) (q (q (q (q (w 0x6ec5bc8c4304de 0x2ccc3a5802301ae 0x212c3b5891d054a 0x73e64684cb100e) (w 0x157468d81f90d5d 0x122c0378063039e 0xa32031cc8d0996 0x198421d406f8446)) (q (w 0x28bc27183d30d9a 0x346c52441cf823e 0x2474580830d039e 0x132c24588410f16) (w 0x9bc2d5852683f3 0xf4186843b0376 0x2c04507806d0176 0x122c49f88690f22))) (q (q (w 0x150422a8c22851b 0xf401181d10e7e 0x14cc57c89590a0a 0x24d45808341061a) (w 0x132c245879b0f2a 0x2be455489ae85eb 0x1ae41cb89a51602 0x294c1a08bf50dee)) (q (w 0x14f608f848b127a 0x14cc2d3c9591159 0xa3417a853d061a 0x291217ac6010996) (w 0x252c4b880cd0d36 0x1b3436086c70d0a 0x1e5c1a0839d17ca 0x1e6c3c9877d0f2a)))) (q (q (q (w 0x1c4a066c4190f0a 0x11d449e8a53073a 0x1ea4439833e8a7b 0x2a4403583f9011a) (w 0x23ec3cf8d8517ea 0xf0c44f86c1073a 0x47c0e7853d1a36 0xc7418682f5019a)) (q (w 0x7e4146848b1602 0x24c03186010996 0x34407f40cd8002 0x346c3a842f5815e) (w 0x24fc406879102da 0x14f449a433f8996 0x132c011806f1a36 0x122419f8cc11602))) (q (q (w 0x122c066861f11aa 0x1be00084cb0126 0x1d3c066cd1b1a95 0x21943b782a51666) (w 0x314219fc4cb10be 0x1b2467a853d840e 0x346c4318d15073a 0xc342d385290a66)) (q (w 0x364419f8b011a96 0x2194405885f0f1e 0x4265806f107e 0x29cc000c0930916) (w 0xdfc26d84be80df 0x24c330c7030a12 0x14242f2893e8d37 0x403784cb0126)))))) (q (q (q (q (q (w 0x1b2617d8a888d5f 0x1c1e3c5839d0f2d 0x1a6a187c0db061d 0x28dc431471389ae) (w 0x23ec4b88d85107e 0x40c1e186c10d8e 0xcec1e98431048e 0x2a042d782430a52)) (q (w 0xc342a985f1089a 0x1c0c284831115e2 0x12ec25c83010916 0x4357806f0e26) (w 0x1a40e7433b8126 0x2ec21a80d70f3e 0x306a034c11f09ae 0x1c0c28485f114ee))) (q (q (w 0xc043578cc10056 0x235424484bb0972 0xcec0b0806f0996 0x1e42000c0930002) (w 0x21a442f88410cd6 0x73e265866080df 0xcee2ba8bef0c2d 0x24d225cc55d1a95)) (q (w 0x1b42335c91d0e02 0x2c4c33546af82ca 0x740e047938002 0x142418686d3087a) (w 0x6740e447a98af6 0x1ee66be843a8393 0x185c25f8cd30435 0x209626586010442)))) (q (q (q (w 0x12fa429cd031239 0x340219dc5bf0676 0x1e4c0498001104a 0x24d40b4855c8b7f) (w 0x352c49f8085123a 0x132c2df869b0abb 0xff40fc45bf8f26 0x16c436083d311f6)) (q (w 0x17046698b0b1786 0xb740b08191031a 0x1e4c265848b0442 0x24c00085bf058a) (w 0x1a6e2f885b0831b 0x6366a5818d1a01 0x20960b08cb10309 0xb1453248738786))) (q (q (w 0x24c00085bf031a 0x15942e085f8831b 0x25c42948a368bf3 0xc3436385530a42) (w 0x11d443987030a12 0x2d8c245893f123a 0xb1458085f90996 0x8a2290c0930c02)) (q (w 0x17c453b82d9118e 0x17e429087030a12 0x16fc0c68093058a 0x25220c6c7930002) (w 0x68403742298c02 0x122c114803d0676 0x217a037c4cb0126 0x198403742298342))))) (q (q (q (q (w 0x2ca2037c4cb0126 0x184398833b8376 0x11c2290c8410f22 0x1b0447d8ad30c16) (w 0x17d4290817b0786 0x32343008a650542 0x1cba290c48b0996 0x20fc3c780610676)) (q (w 0xcee3008d1b0a42 0x148601e80351941 0x198426582c90676 0x132c000809300de) (w 0x3092037c18d0f26 0x58424d433b8442 0xb2401a8841051a 0x63419d803d0996))) (q (q (w 0x1e4c000806f0c02 0xb142fc449b8126 0x16fc24d82288b7f 0x4049833b007a) (w 0x1bc0c687930996 0x48457f8a448453 0x35041a083870246 0xff4173877d0f2a)) (q (w 0xc3421d433b873a 0x2c0418e833b00d2 0x23ec1fe821707a6 0xa3443986c11296) (w 0x122c20c882503f2 0x132c0c68aeb0c02 0x8a4000806f058a 0xb2429080930f26)))) (q (q (q (w 0x1e4c265818d0002 0x7e62848c4280d3 0x63416480690a42 0x1e4c26582290002) (w 0xf40298d7e80d3 0x20fc42f878f0342 0x63403782c500d2 0x24c00087930996)) (q (w 0x1a622d890c8003 0x201a037c6751019 0xc84360418d9a56 0x8a61e6891d09c6) (w 0x2be410380390a49 0x2c0467083370656 0x15d40e883410f8a 0xe601e8a53123a))) (q (q (w 0x7fc34282070599 0x6ec35e81cd04e2 0x2fd465c8b790b06 0x454152803d01ae) (w 0x1bc49f846918fe 0x21a4420880d0ee2 0x1a4206848b0d92 0x22da037c0930002)) (q (w 0x63415284e311d6 0x6364038d130ed6 0x1dd443d8213167d 0x2d9c27141ff9022) (w 0xf40ff8489191a 0x8a406b818d182a 0x2ad4220848b00de 0x1a420686c908d2))))))) (q (q (q (q (q (q (w 0x1a433080010126 0x2de2037c0010126 0x9d43ed818d81ae 0xf434282cf04e2) (w 0x1bfc27182130d9a 0x1dbc4318181054a 0x1bc432880b10be 0x122c03486c908d2)) (q (w 0x420684410126 0x2e6401e406f956a 0x210449f895903ff 0x2c0419b832b0453) (w 0x1bc25b800104eb 0x6a42a0428d8126 0x4843438609036e 0xb8c00c86970246))) (q (q (w 0x1c5c4478a4517ea 0x1384360894b11f6 0x247423a8341073a 0x33f401e401994a6) (w 0x61c13e895909c6 0x201c42588470e96 0x1b419d82168243 0x138c360894b11f6)) (q (w 0x2e9424584190432 0x640908959007a 0x11a418e83370656 0x11042cf848b0832) (w 0x2ad400088ab081a 0x24c03784bb096e 0x257c2344123851a 0x409188ab081a)))) (q (q (q (w 0x24c03784bb096e 0xf44ac8d4a8247 0x1d3c13e81a999fe 0x22ac19b832b16f6) (w 0x202c42f88631602 0x12ec091883f10ca 0x122c55a806f096e 0x18a037c0010126)) (q (w 0x13ac24480930cc2 0x202a031c06f0002 0x1bc2458063067e 0x48e19b822880c7) (w 0x8cc49e8acb05a5 0x165c10385f10b62 0xf2114c7c519c2 0x169c19d428d92b2))) (q (q (w 0x8a400c8121042e 0xc74300859f0832 0x252c3668685066e 0x330427186c111f6) (w 0x12ec45581230882 0x13ac21180631602 0x24c000806f0852 0x18c580895f0916)) (q (w 0x218a090c0010126 0xb4c1038ce10352 0x138c13e86cd0d0a 0x202c42f8d910e9e) (w 0xcdc090883f10ca 0x18c25d8b011156 0x180421484eb0f8a 0x1104049848b00de))))) (q (q (q (q (w 0x346c49f40638002 0x1a420686c908d2 0x1a413a80930002 0x3382037c0930002) (w 0x2ad430080230442 0xde4364846900c6 0x135c000840d097e 0x346c2ae412180de)) (q (w 0x103436484690242 0x48603784d70002 0x46668b130071 0x48e03180930242) (w 0x88401e80350071 0xb24091860112de 0x24c0318b0100de 0x6201cc0010242))) (q (q (w 0xd414640198b3e 0xcac01c80191626 0x484580831d066e 0x4220848b0832) (w 0x1bc04980630592 0x64389806e8033 0xe44af8b008073 0x6600080930032)) (q (w 0x103436480cd08d1 0x64049800100d2 0x1e3c2d38d4a8073 0xe458083370656) (w 0x640498001107e 0x36ac26040019966 0x27c4282828a8033 0x1c2c1e987170073)))) (q (q (q (w 0x1ff41588d6d151a 0x1fec40087630fd6 0x35ac04240638fe2 0x1c346968a5308ea) (w 0x24f456582cf0cfa 0x2c9c2e58aee80df 0x1be245806f127a 0x9f450b8ad10cf9)) (q (w 0x1ddc3aa879719f6 0x1b437040939106 0x19f438687c10bde 0x24e049821305a2) (w 0x1d943c281110c0d 0x24c40388131022 0x20cc62d4093966e 0x1bc11e80930542))) (q (q (w 0x18c60a8145098a 0x2f4c265848b0002 0x1d6a037c4c10032 0x367c136873f02f2) (w 0x2132037c06f0127 0xac469640cd8f86 0x34b44728a528243 0x4440424123923a)) (q (w 0x212091c9350246 0x122c49e81230242 0x10f428f8a328243 0x48411e80d704de) (w 0x1bc260845d0996 0x122c00c800100c6 0x1304265860280c7 0x27dc22b84370a36)))))) (q (q (q (q (q (w 0x13042658063080e 0x30540a240639b5a 0x13042658bd31946 0xac451c87150d0a) (w 0x122c40588670ede 0x59c3c7406f90c6 0x202c3b7801900de 0x369a031cdad00c6)) (q (w 0x132c00087ff0416 0x2e22037c4c100c6 0x2c7c0a2412180c2 0x2f4c26084cb182a) (w 0x14fc0e68bae8247 0x366415089a505b6 0x15541a089e10d72 0x11d4042891d126a))) (q (q (w 0x19740918d2d0c96 0x6426084cb0916 0x352a00cc06300de 0x18c26580190416) (w 0x4444c940198982 0x666d6801880c7 0x2f62037c1251195 0x1ecc57e4123996e)) (q (w 0x5e606a8708824b 0x2fd401b805d0121 0x139436088fb08da 0x21b202ec341073e) (w 0x1e0c030872317d2 0x1c72048c0010fe2 0x1e543c3877d00ba 0x6a65c4873880bb)))) (q (q (q (w 0xa5c48e805d00c2 0x646d1813f0916 0x75c5d7405d8002 0x1a5406c8ce3042f) (w 0x8f40dd8bc704de 0x176048805d0453 0x4ac136c127001d 0x9d415d812484eb)) (q (w 0x17414bc223162e 0x17600c80910aea 0x24402e829711a9 0x17600c8da30aea) (w 0x43fa82291a95 0x4682805d80ba 0x17602e8d008123 0x8a60df80db13c5))) (q (q (w 0x316c509804504d9 0x8a4190c2bb052f 0x24400c805d066f 0xa5c15086da80bb) (w 0x1fd44328d4b0452 0x104c66985b08123 0x132c30b84bd080e 0xcee66682210af2)) (q (w 0x36ac3fb81a11b4d 0x402e833b007a 0x100219fc0010ffe 0x17419d833f056e) (w 0x14b40d6405d8032 0x2694385828b0bd2 0xabc35c88fb12e2 0x15541a08a8d08da))))) (q (q (q (q (w 0x12d462286ac835b 0x28fa157c4cb0962 0x23ac377870b0bc2 0xe742aa86e30e2e) (w 0xabc3fb80390677 0x1ff43ff81ad07a6 0x1fc43fd88010fd6 0x132c60a40398916)) (q (w 0x354c6a68500835b 0x311425881ad007a 0x14d463242af8996 0x49c286433f837a) (w 0xaec19f87b3024a 0x291c4f843cd8072 0x34042c18c15079a 0x6402e82af1b6a))) (q (q (w 0x17401c83370002 0x26ea01cc0010032 0x23ac3778be50596 0xabe1ce86e30e2e) (w 0x160c18c81bd0a4d 0x1ecc13681248597 0x7d637081f4824b 0x3522136c229052d)) (q (w 0xa5c6a54337861e 0x311459e83370576 0x24219bc8650996 0x122c19b885f1b22) (w 0xe440587f510ce 0x260201cc0190002 0x24615b82db04ea 0x132c62283bd0a01)))) (q (q (q (w 0x21b415b82dd0962 0x132c0ca8b13182a 0x242c01881d484eb 0xb2c36a83e90cb2) (w 0x14140db81e913e2 0x17cc19d8a1b0a7e 0x1ffc3fb83410aaa 0x1fc43fd88010ffa)) (q (w 0x160c0fb859f0916 0xadc19f81248063 0xc613a803103ab 0x1fdc01e81a110d9) (w 0xf4616809083d3 0x9d46da803103d2 0x6401c800100ba 0xf411488528123))) (q (q (w 0x36d4018800103d2 0x17401c801904ea 0x352a018c0910002 0x217c0ea87bf0342) (w 0xc43fa858b1b6a 0xe402e80190002 0xc60eb800e8033 0xe620384131969)) (q (w 0x21b200cc5d70031 0x257c3d4405d8002 0x24742e580ee8123 0x2cc42658c15007a) (w 0x24742658c15007a 0x235c0eb8b4881df 0x2c5c30b84bf0436 0x18439c81d58446)))))))) (q (q (q (q (q (q (w 0x214c2e589350f96 0x3bc02e80190aea 0x172c43241e9923a 0x2f9447e8d3684eb) (w 0x294c23a8085126a 0x122448e8275127e 0x7a6077848b03d2 0x1b439081d50f61)) (q (w 0x7562ba878100c2 0x1e0213acc150f61 0x2f9436088fb13c2 0x1f440c081d50fc6) (w 0x1f5c3b087dd0fc2 0x6424581e90fb6 0xc02077c0ef00ba 0x132c2598c150122))) (q (q (w 0x64284866109b6 0x1c72077c0ef0123 0x1e6a0bec75b02fa 0x1e020eac86f02ea) (w 0x29920f4c7dd02ea 0x4940de8c650a66 0x2c0468082b7857e 0x3be00c805d01de)) (q (w 0x17407785091935 0x255464040ef8032 0xfa42d483378572 0xcfe5f987948677) (w 0x185c25f82370435 0xb5e15c896d05ae 0xb5c16e82210801 0x299426586010572)))) (q (q (q (w 0x6402e80ef0572 0xa1c4a042d78cd6 0x8c53282b9077b 0x17407782b905ae) (w 0xb5e33584cb0032 0x17416b82b71601 0x3bc15c84010032 0x24415bc01900ba)) (q (w 0x326c2a38cf28123 0x32040a382db05af 0xadc04882370572 0x17600c805d01de) (w 0x1ab401e83d300dd 0x35dc3a2827d182a 0x1fec3ff87eb0682 0x36ac3fe84cb0fe2))) (q (q (w 0x132c1ff8b9080df 0x12bc034890d00de 0x1ff2037c48b0966 0x23ec3608be517d2) (w 0x2e4468389e1007a 0x6043f887fb0f06 0x1bc3fb87eb0ec6 0x1fd402e80190916)) (q (w 0x2fa4456406f8002 0x2463c180610e46 0x11b4033806b0829 0x252c47d8a4517ea) (w 0x1ff41ce8be50d82 0x10643c181750122 0xd043f587ed0f46 0x2c0418e87f70ff6))))) (q (q (q (q (w 0x1fd43f8806f096e 0x17400c80010916 0x316c1878b2280df 0x94c48680691426) (w 0x2f3a048cd5b1462 0x1a435685a5057a 0x6425980910aea 0x1bc02e86030072)) (q (w 0x284c0228c5a80d3 0x8a417c82bd0123 0x1bc03480190832 0x146c14a406980ba) (w 0x1a400280091ab6 0x32a2034c05d0c06 0xe426584bf06fe 0x174037801900d2))) (q (q (w 0x2445e381e080d3 0x1a415f829718b6 0x17400c806f047a 0x62037ca7300d3) (w 0x132c03480ef8cc2 0x14a452a429580de 0x11342a987fd176a 0xc343818af11a36)) (q (w 0x132c3fb87f100ba 0x5d414a8b010002 0x1bc26587f70f06 0x1a400c80010fd6) (w 0x3be26580ee852b 0xa5c62d82d718b9 0xa5403780ef057e 0x1a602e801900d2)))) (q (q (q (w 0x34dc3b182c500a5 0x5bc27186c111f6 0x1c8c68d8745176a 0x1e0c01a8061007a) (w 0x122c58984cb0fee 0x2c4a037c7f10592 0x1fd403787fb039e 0x402e80690032)) (q (w 0x3bc2df81f881df 0x132c3fb8035007a 0x1fd403787fb1626 0x1a400c82c90002) (w 0x2c4c02e400180ba 0x11a421d406f80d2 0x356c45482850a3e 0xcdc19d823b01b2))) (q (q (w 0xe411e8b870d92 0x51c1a840398572 0x1a403784cb0072 0x174000823d0032) (w 0x1c6c0be40019966 0x172c2e788868033 0x1762e387e68073 0x1a659e8c45114d)) (q (w 0x9bc5e380d9001d 0x3be620879a80df 0x9bc138822b1309 0x2cba0a3c1bb16f2) (w 0x5ac392417d85e2 0x7e60368788839f 0x207211dc9131361 0x228464741f983f2)))))) (q (q (q (q (q (w 0x7cc1bb428582be 0x140214ac5910b1e 0xac42f642b78996 0xb1602881548573) (w 0x1a4a034c4a300d1 0x14f2164c44f08a6 0x149a16bc2d11946 0x6fc18b8a730a16)) (q (w 0xbe6117826e85b7 0xa0c5bc430f8376 0x254c424433781ae 0x8c4634433b80da) (w 0xf3606c896686a3 0xff626980db1631 0x10061cc848f09c9 0x105606d80d90d61))) (q (q (w 0x1f92214c2231509 0x1842234c03912b6 0xe143f2449b817a 0x10a442444b18072) (w 0x1e6428589bd1886 0x10540ed82030092 0x160c0dd84690962 0x10a601c87e5113a)) (q (w 0x11a6001800901bd 0x21620e1c1c303f5 0x142c0d341fb8226 0x1f9420a89bd06ae) (w 0x1e6403688490072 0x7ec1dd84290f92 0x10a43e4806d1092 0x160419d44158f32)))) (q (q (q (w 0x1b442484d3082a 0x7ec3cc84290f92 0x10a43e487990e6e 0x7ec5c6889c83f7) (w 0x1e6421487c90f7a 0xcee269897883f7 0x19521bbc1cb06ed 0x21c0af41c38386)) (q (w 0x1f2043c0bd01d2 0x3d403e414b8296 0x287c281441582ba 0xac465144298332) (w 0x12ee5ae89d88963 0x12f6098809f1789 0x1bd225fc0db120d 0x6ec29344c18a0a))) (q (q (w 0xd601a880c898b 0x11ca270c34110f9 0x335402545218d6e 0xa42025c35513aa) (w 0x9da0f5c1f303d6 0x64c27e41f39596 0x1ac1ea4277896e 0x14b66af88208a53)) (q (w 0x14f6005800d0da1 0x151e51e82850fe9 0x243a2aeca4f14f5 0x290a2bcc4cd0996) (w 0x133438184af0be2 0x162e28484cb0992 0x28222cbc21d0b1d 0x319c37445a582da))))) (q (q (q (q (w 0x172443e45a7847a 0x1086210815e8b53 0x22b22dfc25314c5 0x227414082331866) (w 0xd4e1a98c4c8baf 0x21422f0c6571011 0x175c2bc45f199d6 0x1f640b488510416)) (q (w 0x3cc027878d0eda 0x1f640b08b6102c2 0x287a079c5e1009f 0x54a105c4eb1792) (w 0x304c07f45d78576 0x2d459e81510056 0x208410580170bae 0x1d3447480af1986))) (q (q (w 0x13c404878d02da 0x15640b080f30eda 0x20243c68cc30af2 0x5842eb40b5809e) (w 0x5c079876d00a2 0x1db405a80b7009e 0x1e340b6874d01e6 0x239a05ac04f1012)) (q (w 0x2f6c05a8151804a 0x1e340b6874d0172 0x3cc3b6804f1012 0x53c21445599042) (w 0x2e45ed855900aa 0x1d34079876d1042 0x13c404878d02da 0x82c4c081068ab3)))) (q (q (q (w 0x1d3405a80250ab2 0x20843c68cc302da 0x13c404801702c2 0x57205ac0f30eda) (w 0xf45ee80770576 0x58427880ff00da 0x9466185790c02 0x20243c6816d0e9a)) (q (w 0x3cc3b680b50932 0x10a203bc04f002e 0x58441080770c72 0x1e340b6874d004a) (w 0x1db405a84991012 0x1de027801701e6 0x58403b84ed0295 0x5b43a680251986))) (w 0x2d424c88090f1a 0x13c00b80f30eda 0xef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(11,117660630597718),(12,85771571175457),(13,1071953480082595975),(17,123160269013145),(24,7158178969948368552070),(25,2535548817783202240660741470543901),(26,8265145753304180457519),(28,1982519),(29,6936696433977169379421),(30,1425454),(37,71939277607841844432044171),(38,120409074098333),(39,963876432860856353),(41,869298093920854161),(43,4543804506497560939118584090755216),(46,12214755382),(49,10551947467966604615705),(52,73148314121438862109065373),(55,64986920965243517535568010),(56,579421832517504857892526833799),(57,71334740848004539675189385),(59,8301998684863147458593),(63,131955220676655),(66,12215091228),(67,708186330525489717430808944659),(71,6368958896100940945218756199923752),(72,1094478076094898315),(73,105563586494497),(74,127242468005662085500534803),(75,8117414157133615882380),(78,103366643605651),(82,116010826260627),(84,8458230325792717672424338740191258),(85,58654213782778251633642296189116481565),(86,117657408553007),(89,64383048328715367900954771),(90,8301998688161682341921),(102,9298086840439994327101),(103,101167351931027),(118,11806461196059701379097),(119,76170591614821960536965152),(121,963850040621932573),(124,864774697848676383),(125,297140974715023048830106271778),(137,1982551),(144,819734305139449887),(145,67103352950441142543343768),(146,73449401725068867697614982),(155,8043627195683594010770),(156,119859250954395),(157,1013426478418354370),(161,14362476560),(162,1094498417932353582),(163,453138950417373309717425946650),(166,871585958027251676400140951584),(168,7674534665130150518817),(187,85772108693537),(188,999917878961709191),(189,85772108308513),(190,16376553667),(191,123155772473377),(194,123155504037921),(196,702640713217089569),(198,968375087236767897),(203,123160269283424),(205,8191327264456335106131),(208,106115153797167),(211,1090003066387357903),(212,12214992912),(213,34458075451054093767082002),(214,15101255855),(217,1819509227992186914),(219,23757471843),(224,8781668101465398689926),(225,6125535305539846938154099674529826),(228,8302034751047320739985),(231,7084198277837396107289),(234,123153355907105),(238,8670843515787013144710),(241,8781704123664878059658),(244,1008906376451637281),(245,1414190210337841178),(247,212523165492200682788326650029407069528578917757329434),(249,105565331324985),(250,326709954698558637939305040810972184576030),(252,13826023471),(253,1982578),(255,123156980039759),(263,942110),(264,13577348635934797013040),(266,995415927595483293),(267,102816753770635),(268,83569393803297),(269,1139544310817661106),(274,8855419053355559501905),(275,9298253519816232632522),(276,1094492919501873287),(278,1378164161762451474),(285,999919526887243932),(307,102816686727343),(310,73450176515342111824339101),(314,122058004938798),(315,9335065933273478963345),(319,4427475312558819573784),(322,86445058993852977741291542),(325,109412398870107956041179215),(326,127556637876270),(329,94904624852840169098043423),(330,7464223873908349414736343473651746),(331,73449401725068868234485894),(334,117659422294047),(342,67132504457827065467285634022837059613),(343,7362824205291480153206371719323709),(347,1013428677844271264),(348,14020088509750529499165),(354,66496823744058005491163275),(356,123314123386405014953541657),(357,124259243778183),(362,106115154436256),(363,11806740428032691372064),(365,8929296110446420877447),(367,16309379261),(377,133606502392010),(378,65289927079803932852248712),(380,102816619479190),(386,1468220762355195910),(389,16242032718),(391,102816619552918),(392,16309379102),(394,968388282987135111),(397,963883583378350214),(400,8965991420967171367046),(407,109411071762566),(408,1094495120404390089),(411,118209782341785),(413,118761685901462),(415,1053962164874338334),(417,130855911104678),(418,12685074598),(420,8670924591577570017474),(424,118209849516179),(425,1058466323049865370),(429,981897982156300426),(430,1053955576194228362),(431,1053962173263995018),(432,1053962173398212746),(434,8302034753245873905809),(435,13577348638134156230704),(436,517249969260297448407461202620828797698114),(437,15973810371),(438,307042076882487431396084695084),(439,1135026960918650973),(442,1071985919098724522),(443,4427691495237410455586),(450,12282355862),(451,12322906976431257542726),(453,596759038213129608598327443650),(454,114363102478534),(455,963872585039945786),(469,8302012229201295851673),(470,1085484072456282306),(473,121510196502728),(475,1085491220020134095),(478,1085473625686270105),(480,1085484072456175761),(481,106394327491067840591265824),(483,8302034752697057648785),(486,8191327264458348617875),(487,72543851211628798608523421),(488,594283158208390865837534789776),(490,57491443542417847953778846112267059206),(493,12470512451469814947858),(502,1089990970954121427),(503,981902380739747986),(504,73148203427459772142018699),(505,1089990970819895442),(506,1089990970954113170),(507,56825306493165181198278796),(510,972895730905047175),(511,8302034751047320412305),(512,12986944727088460570656),(514,119861331779735),(522,4462667441651496664702395689869452),(523,8191327264457341984921),(528,10551929468961325047834),(532,68010194857576208979402897),(550,133606435258566),(560,927847080649809937),(562,1085496717980950733),(563,999917328870326407),(564,117657945956491),(570,16107618416),(579,14362869824),(580,123158188490785),(587,20771479611373918284407259527203119136),(588,7896048723000072126550),(589,1012654900665982928595003195398),(595,66196547657538609962229900),(600,96718677764131256539545629),(604,4868357728522675958292263637311520),(605,589330189051624733917253591178),(606,579423041849148329194480099466),(607,64986847178252377344000064),(608,68610488280743178509344810),(609,12987016787981636993041),(610,1071980969417171119),(621,1139544311555875029),(622,139104060407965),(623,8892402627796627103889),(624,1053908289609916491),(628,123160202059872),(633,927847086018904097),(634,1071984269831094446),(637,1139543212648169673),(643,999917329071677587),(645,16242262243),(646,124804368777350),(647,277331515939597768003812868140),(648,8302034738949739716753),(650,1094502817254269082),(656,1292583126337929242),(657,131957369094310),(660,57491443542417847953778846112267100186),(661,15973703895),(662,122060287795286),(664,1621361843598065704),(668,100617059262603),(670,107212048482320),(675,86446239720617418101612566),(677,8707921672963121168558),(678,1099011915781652647),(680,8892398125847945052354),(685,11585257889863274291250),(686,71939646574251814684311746),(687,8301967184955329159313),(688,71031845175181499461410955),(689,13429788193594314162220),(691,981896331680506002),(695,9298244511517399384240),(700,15101321294),(708,139104530219186),(709,76473524266714740599529666),(710,15772426455),(715,13577312604387119996945),(716,8781668110263102259334),(717,1008926176184057889),(720,16107880560),(722,10551929459065653248025),(723,601704753445912548736354181258),(724,15704342615),(729,1094498968560877751),(732,8191340768109532520587),(733,8781650097514263208134),(734,8966117537701804040339),(735,16309174461),(738,1139545409590984898),(745,1837534626315943990),(747,6899802945829750341772),(753,1020099166546597742856454406176),(754,139104530219191),(760,1008923970047057953),(761,4827523004835021350212966113992764),(767,76473561182725834091962556),(770,14351864145614343323654),(771,309519165923766794971609792538),(774,1747451633954258978),(775,14942159955973048975366),(776,15089733908562725388294),(777,132502896386091),(778,36574175444396339576037408),(780,3547451),(781,1032515439619671655611281924127),(782,1094495120403939478),(783,1008919579114192929),(784,710651029405472784137509625887),(785,113262583087121),(786,794830952076878642830650073119),(787,118211460325578),(788,9335052420824926757018),(790,1013428677307007121),(791,3514649),(792,3547417),(793,71032730835103358228185226),(795,3416349),(796,7674768860558251925640),(797,12885614656),(798,3023135),(802,3514655),(803,3547423),(804,1787984030600593442),(806,14499591248083033849922),(807,3187043),(808,3187015),(809,103366643826827),(813,1085498364362350737),(815,3481903),(817,12482723895),(818,8191349782456284356758),(820,2629943),(822,3383611),(823,3416379),(827,3350845),(828,80273610948675),(831,14631485530),(834,3547457),(836,29319845736439718850330655),(837,11677196305),(838,534853270097664699214008098961),(839,3318087),(840,14942313105852063088706),(841,15052993570294320398402),(842,1094477526137757862),(844,129204361674891),(845,9335147006313444819122),(846,12987485162342346924063),(847,80273610948638),(848,999917328870596743),(850,3481935),(851,3514703),(855,44131105699797611298676765),(858,2842945),(861,3514715),(863,1080944184179867760),(866,37783211944482009621430304),(869,702641815480746012),(871,80273610948728),(872,657604719695413264),(873,130857051955366),(877,37783396411922745173442592),(878,2974017),(879,3416427),(885,68010268676080447706546321),(886,26296350451642499535708185),(888,8781650092566124880007),(889,1139516821147566234),(890,32342381650910976496230442),(891,240188176272882659873069162527),(893,10201260056),(894,1139544862318362829),(895,29319845722916825340444701),(896,14898815007),(898,11806208973589243494429),(899,1080977166776803358),(902,3416445),(903,1094499516503900218),(907,3383659),(911,12282282134),(943,8781650096414415962262),(959,999917878961954951),(975,29319845686869884500394006),(979,14362542104),(988,589328073210065970280592171158),(989,83568722436119),(992,940910601039015841510602686524),(994,121510599205058),(995,11806479192865622130720),(998,8966117539901095518355),(1004,1753270),(1017,15200409883151800991773),(1031,27808651527886044909617183),(1034,133055269830720),(1078,12483739706),(1093,1094495120471548102),(1094,11806479192865622065184),(1095,12322934001327489499206),(1097,1071978770998051017),(1098,3383583),(1099,2629919),(1100,8966117539901095764115),(1101,8929224050653896777929),(1102,1982678),(1104,10551947470165694996502),(1105,86446239720597631254667286),(1106,1292568830941724704),(1107,8929224050653963935945),(1109,977399330331181209),(1110,11677589535),(1111,10201489432),(1112,1080943081916342302),(1113,72539681625894416395108392),(1114,1058466873409683663),(1115,1059731987518848873676346228762),(1116,119311240405195),(1117,119311441756367),(1118,8781650092016235274438),(1119,1071985916481232945),(1120,954878033860771985),(1121,7822351843989569159307),(1122,129205167055014),(1124,1071978770998018129),(1125,11806425149669892284448),(1127,94907466065759236446699543),(1128,34155991763778153507848224),(1129,1491031),(1130,123158188392481),(1134,1445688469694529562),(1136,102816619405466),(1137,8302021228151058964634),(1140,963850593868234838),(1141,3514721),(1142,2892097),(1143,309514329630138468605683433504),(1144,29319845686888028321480733),(1145,1589821252104175642),(1146,37783211921949166198521888),(1147,3121473),(1148,8670992149970295382167),(1149,3383643),(1152,1292566082363932698),(1153,3121499),(1154,837748700830187551),(1155,864771402066083904),(1156,1008886590141939808),(1158,1139534415615557826),(1159,14362984526),(1160,1094498968963309715),(1162,122060556427459),(1163,10552217703737335218207),(1164,16913186940),(1165,58639839069355527435075730),(1166,13825917006),(1167,117660630564928),(1168,14362787870),(1169,819735405792378934),(1170,100617260753046),(1171,1139532216458084546),(1172,15034138720),(1173,14315123807345938333762),(1174,14362820666),(1175,1753118),(1176,123709622239385),(1177,450590),(1178,1490974),(1179,8191340775807120760979),(1180,122060220686486),(1181,16241918016),(1182,12886392896),(1183,15033876576),(1185,133606502391978),(1186,8375821726793006899350),(1187,130854166069423),(1189,3383631),(1190,29319698112943136233275424),(1191,3416411),(1192,133606435078322),(1195,990912328639307915),(1197,12282355882),(1198,1134992872366907451),(1199,133606435135689),(1200,15973507238),(1202,927843787483856927),(1204,968389382498336903),(1205,83568185696280),(1208,3481969),(1210,1135030266030686301),(1211,11585037196439035699226),(1213,130853629116465),(1214,1634842402890383392),(1216,12550873242),(1219,14362574876),(1220,247607956756593337525648572422),(1222,122105197422657603369189401),(1224,1053944579064004651),(1226,8781708647057862475915),(1227,1071985919098314891),(1228,129207314800838),(1229,1139544862318485724),(1230,76472749431397803013767362),(1231,117661568983071),(1232,123154966773807),(1233,8781704123664877830279),(1234,3481963),(1235,32644945066126123295170586),(1236,16980476124),(1237,139104597278913),(1238,927827294809219100),(1241,14020088508102268911676),(1242,1071980420332642505),(1243,1013428127551529110),(1244,1094495120404332698),(1245,13577366650333239574576),(1246,14430101706),(1247,8302030249098034733250),(1248,7084252354570109820987),(1249,999917328870465671),(1250,995414828352340162),(1251,34156139261156903793066016),(1252,1071953480082743435),(1253,1103501219409232066),(1254,1013429227600052418),(1255,1067475172176052429),(1256,1080977169931051089),(1257,1013431426891710658),(1258,8781650092566124912779),(1259,155186539079191546771280519075977541050402),(1260,999912930287337647),(1261,684627416971264024),(1263,684626313499369496),(1265,1094477526070509718),(1266,1013431976446238880),(1267,1094477526070542490),(1268,1013431976714641568),(1269,11806353092076122865689),(1270,9664618512),(1271,8781650092015765119115),(1272,16309305554),(1273,1094477526070411414),(1274,8966117539351138853014),(1275,133605831188693),(1276,76169189527144577037123615),(1277,999917328870744214),(1278,819750799357165599),(1280,8265123232005697019962),(1281,79172890910751),(1282,8191340771957957787802),(1283,999919527894032538),(1284,10551929440923711389721),(1285,1094498968359362743),(1286,113259362320415),(1287,264946977058585753522872246294),(1288,8302034753246612430993),(1289,1094478076094898330),(1290,70730351792736862400528588),(1291,11806479192865420607517),(1292,73752592532275843088703636),(1293,13356005721448725102666),(1294,869298094524833945),(1296,16443203754),(1297,29319698112917294823981078),(1298,10551803340134145040406),(1299,83572548034584),(1300,118211594543254),(1301,12765709902292852490266),(1304,1099011914909311159),(1305,1094498966547349654),(1306,37783101309053012942479389),(1309,12987052816778924392473),(1313,9003105606939157643476),(1314,100957333602311148436799560),(1316,927825092632322126),(1317,8966176093292985958600),(1318,15772426447),(1321,15704965226),(1323,1094495120471548039),(1324,127558517186767),(1325,4612122915974116999197),(1326,999917878962176135),(1328,123708011675801),(1330,1139544312495554748),(1331,16309379282),(1333,10551929453568162258970),(1334,1067476821644869837),(1335,129207314809039),(1336,16980345011),(1337,1925342),(1338,71939757254709658328088714),(1339,134156727894201),(1342,1071980970021150855),(1343,1080994767620866246),(1344,134156727967954),(1345,122060220793039),(1347,122059751022727),(1349,1855536378965262368),(1350,309519165923766794971811274812),(1351,15089945614032249954338),(1352,12765561280205473407007),(1353,554664240915893805352257896631),(1354,8966171565502290649262),(1355,133606435012778),(1356,121510599155912),(1357,8191340772507713495179),(1358,16108036305),(1359,76473524289237686672859340),(1360,999917878961135687),(1361,15975290227836303171606),(1362,8966117539350199099539),(1363,118761685926095),(1365,101167352135815),(1366,133605831123122),(1367,1071984268556034183),(1368,1818831),(1369,1794255),(1370,1974494),(1371,113261911916591),(1372,14430109903),(1374,1139540462862344379),(1375,104576695564619044209549341),(1376,129207046365323),(1377,67103352950439494080872582),(1378,19647258430245742634549270),(1379,118211392790675),(1380,106115221422237),(1381,100065759207481),(1382,1013431975707648145),(1383,1080994767621005510),(1386,1053945679448522926),(1387,12282364079),(1388,1067469673946742978),(1389,63169953139549035506647062),(1390,9298140877039728304144),(1391,13577366650333239771216),(1392,139104597278905),(1393,122607359090854),(1394,34155991687204313848217632),(1395,12765709898993713274909),(1396,139104396075228),(1400,1094507216374522057),(1401,8966090515553747280019),(1402,73148203422957272563351750),(1404,132506319511753),(1408,1139532215182966941),(1409,71939388301819284595196098),(1410,1558361479949549659),(1411,9298140900131283918875),(1412,8302030243599805333661),(1414,139104530170044),(1415,12765561280206010277917),(1416,1094506666618585286),(1417,14899749047),(1418,116009685147786),(1419,130853696299143),(1421,13893165238),(1422,1013428126947156118),(1424,1058448728716075162),(1426,117657408233503),(1429,4827792908710909829262290019557514),(1430,86441406101644783734988825),(1433,4464548965583463874585),(1434,819750794995089439),(1436,14315123796898765725730),(1438,1013431425616593053),(1439,29319808829428677921341469),(1440,133605831155925),(1441,927841588460568607),(1442,1071984819653968047),(1443,8892330563055696093323),(1444,132502896590993),(1446,133606435135701),(1447,981904030141407378),(1448,72846562281876172924567746),(1449,8892402629996925550791),(1450,15973671119),(1451,1085498363825406097),(1453,105562780467247),(1454,589330189051624733917589323914),(1455,1589821252104241226),(1457,12953297049),(1458,1099011912359174291),(1461,954876934147858626),(1462,67103352950434546278785162),(1464,19647258443765338347929626),(1465,873796744135131270),(1466,1094498968963571890),(1467,133605831172311),(1468,101167352111254),(1470,11806208973588706598929),(1471,124259244040358),(1472,8781636581217151762586),(1473,73450434882364529484398796),(1474,8338896709048270700678),(1477,7674750846159474008204),(1478,14430101654),(1479,68010268694086599878844561),(1481,9664323631),(1482,6862837363796154212368),(1483,13825605679),(1485,596759038692839532856132255920),(1486,927843788289327131),(1487,708167595791243854139286085654),(1488,12987070831177165439005),(1489,13825851536),(1490,113262583087151),(1491,11812593834),(1492,824256600088977543),(1493,133605830893746),(1494,1094505567106941094),(1495,12550873258),(1496,995415378779332754),(1497,65289410570967669760229511),(1498,837753100084912186),(1499,1008925627301560472),(1500,113811266068650),(1501,702645111263797276),(1502,981868288160776281),(1503,72846562326919316359364784),(1504,279806791223248854758038175773),(1506,70730351788228314701971594),(1507,968374537145409671),(1508,66498483964537087903039633),(1509,122059683872966),(1510,8264843959342521901081),(1512,1058448728514551943),(1515,995413179554291858),(1516,67103352950441142543122578),(1517,1013426478418247825),(1518,1071953480082710663),(1519,1004399485672153223),(1520,8191345281055142944907),(1521,16443203723),(1522,12987016787981905813536),(1523,65289410570967669760229521),(1525,579423948580465087757011222722),(1526,914332989407846546),(1528,8634040080387332194393),(1530,12765628834750780792858),(1531,130854166061105),(1532,37783396411922745173213213),(1533,13355929156955920621615),(1534,1135026959375114270),(1535,11812593799),(1536,9298240007917839073450),(1537,65894353330339971014918343),(1538,123159664853081),(1539,71939794188743398680805580),(1540,1022435325195247754),(1541,134702523932838),(1542,15772401839),(1543,114908629901446),(1544,1957934),(1546,1818799),(1547,557140121178954527386537312416),(1548,68010268676079900903882912),(1550,12987016787981637378080),(1551,136123914217848281091900132054675910377478),(1552,37783211921949165929889821),(1556,986406529786888339),(1557,1071969972824359056),(1559,1139541005906608234),(1560,8265069165717538734161),(1561,101167352135855),(1562,133603012305071),(1563,12765628834200420999194),(1564,13355924648408021327914),(1565,15101288623),(1566,981870491076845706),(1569,131956563435695),(1571,1013430876397756576),(1572,981870489063325789),(1573,15101190319),(1575,1099011914909573335),(1577,1012654900665982928595003260938),(1578,8191345281055143190685),(1579,1134990677303369817),(1580,1004415972641783886),(1581,1094478076094898346),(1582,1094477526137757831),(1584,8191349782456284315798),(1585,102816619552907),(1586,1044953322795352199),(1589,14362239006),(1590,16308322334),(1591,7651278878),(1592,1843407),(1593,8117288054694580789388),(1594,1094495120404078731),(1596,101167352037523),(1597,981870484633411611),(1602,37782510941182860168790047),(1603,119858982183002),(1604,123157517066336),(1605,1982646),(1606,85768014356507),(1608,963872585039691799),(1609,2170445636063934492872013892542489),(1610,8966117539901095993546),(1611,1094492919300546707),(1612,1094502817254269129),(1614,1058448729051619463),(1615,1008919572671488031),(1617,11806425149670160719904),(1618,7932973734145591230602),(1619,968380582781444234),(1622,10588994098295986184221),(1623,8892402597006006100102),(1625,1990851),(1626,1099011913835569335),(1628,27808651491857247890653210),(1629,2351385),(1631,68010268680575800996765841),(1632,105563317608481),(1634,7822338328239730204809),(1635,63171945428472179177283610),(1636,8966135553199758000274),(1637,106114617442449),(1638,16175055023),(1639,68010268680585698883141777),(1640,117570471175457090184601610),(1643,139104530170013),(1644,68010268698602297624223938),(1645,12765583798204147130397),(1646,86742825904327642453377050),(1647,963883575726694431),(1648,72846562277375322143342768),(1650,14020088509750865256508),(1651,73451025250231382111993990),(1652,1013432526066860079),(1654,9335146978823103701131),(1655,111612712575115),(1656,3732416480631746550397719739105311),(1657,16980476089),(1659,5131929998821941100668092343787657),(1660,9298239962829606625341),(1661,8855419025868774957083),(1666,113262181335098),(1667,113262180384815),(1668,856725237389638869256136818714),(1669,549708853132626086393535012953),(1670,113261375586335),(1671,8080601732130087682126),(1672,7084207325725359611937),(1674,1004386286297628761),(1676,777497073694638756173210673178),(1677,133605092679833),(1679,37783396411922745173434400),(1681,133603280773274),(1686,16912924796),(1687,1094506666618626246),(1689,3579078226246335963158),(1690,117660630065216),(1692,11584848044703789326362),(1693,133605830647955),(1696,104580717400684026562592794),(1698,1032515439619671655611617468447),(1699,8966104026351018393747),(1701,14631223386),(1702,8301989711203091890223),(1703,16309305533),(1704,67405547493827958780666004),(1706,1053945129558458506),(1707,6862891425685662310458),(1708,842270998598467723),(1710,70730351792736862400528523),(1711,122060287959235),(1712,71633024136651145304473632),(1713,1094493471136981199),(1714,999917328870203415),(1715,123709622509775),(1716,73450877617735296687448270),(1717,114852565058373786924490781),(1720,972865490711134344),(1721,626470506440742849764356899020),(1724,1135007172124975163),(1728,58034047714703893999345694),(1730,12765561280206010277919),(1731,27808651527885493341773846),(1739,1053965470992777249),(1742,95664692748331),(1748,878307482668359705),(1749,16175079639),(1751,386269634417324117662334672943),(1752,864770298594459679),(1756,2920976497255507568501557727330335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e40a48bdb00f9 0x5b43a6802500ee 0x208405a84990f1a 0x13c404801702c2) (w 0x20242f880f30eda 0x2d8c404404f809e 0x13c396878d02e2 0x1db40b2878c80ef)) (q (w 0x1de027872d00ee 0x1dc3a6816b0f19 0x138a027c04f0e5a 0x2bc0aa40778922) (w 0x1e3c5e08794816b 0x1e2c3c187910f2e 0x11f41f740f38eb6 0xa6c2da8aad0146))) (q (q (w 0x2daa0a4c2371a9e 0x23041c88393068e 0x82e23183fe8297 0x11c21ffc365121a) (w 0x14cc5df44998926 0x16c2278c90d095e 0x2d9411b8d2317ae 0x15664e984fc8a67)) (q (w 0x110e22184450d25 0x2240af8cbb01d1 0x1262044c3db011a 0x7b44c4408d822a) (w 0xb4c04381c70026 0xcac54c401381d6 0x120a043c3910726 0x26d2074c47f17da)))) (q (q (q (w 0x59c382447f8b02 0x4e00982ce8933 0x20c410b806f0b41 0x85e187826304ca) (w 0x85e10b81bb0d29 0x98e06c80db0d7d 0x98c2f0c5cd10ad 0x318c10b8881061e)) (q (w 0x2a641dc8c46842f 0x1de2187c62d08c6 0xe422f8c81702ce 0xc3c1dc84cd0b02) (w 0x218c08f87fc861f 0x3e607c880c8beb 0x1f1a031ccad00c5 0x62c5f345f98cd2))) (q (q (w 0xf3e1e783ca8c13 0x27122bfc57f117d 0xce607e81010672 0x3382013c02700f9) (w 0x5b407c460b8f8a 0x3e666087510f22 0x185e16888f719c9 0x192e25084b306bd)) (q (w 0x149a32ac40907e5 0x10d63008599086a 0x16664098cf905a1 0x21aa32bcbfd0f21) (w 0x7d232cc9d11862 0x1e443c2879d0cae 0x37a0fac7970f16 0x2b232ec02309a6))))) (q (q (q (q (w 0x33a2056c4d30226 0x2d5400046618996 0x251a295c6010a56 0x142c6214669843e) (w 0x6ec61986990466 0xa045bc466b8502 0x19ae335800e8ceb 0xa0461982331139)) (q (w 0x1a1c06d866a8d0f 0x258456b8c790442 0xa0430086750376 0x19ae0d087908503) (w 0x2254088842115cd 0x19ec3cd842191f6 0x100c07d46758b92 0xf40a082b90412))) (q (q (w 0x108456b86350e16 0x1f9c43b87ad0222 0x17242e685d10f36 0xb440e28207092a) (w 0x19d440b8a170562 0x118439240fb8b92 0x42444a8a088283 0x1e6c4c087570cf6)) (q (w 0x9c4141820705a6 0x160c0dd86950406 0x332412780a48573 0x100e11e8a311416) (w 0xae608985c90571 0x1de2210c5090225 0x8f456a85c90576 0x100c15c84210226)))) (q (q (q (w 0x11ac089841911a6 0x17243ff863b01f6 0x10864a1887c8573 0xc04230c8bd0729) (w 0x19d605d879e8c6b 0xf40d081971081 0x65e58985790502 0xc4c1f480d9087d)) (q (w 0x8400f89e28343 0x14341778a0a8d0f 0x1ab604e8697801e 0x8f4137851d0c05) (w 0x1ac611e82691756 0x8f4129854d0689 0x22942d2454d8c06 0x20f4109816d0d6f))) (q (q (w 0x211c403878b0e96 0x9c460a803d0b02 0x1ab462e80d301b6 0x153450980910212) (w 0x65c55a86030d62 0xe2e2bb838a8a9b 0xfae1f583e501bd 0x1ac65ba83e51289)) (q (w 0x1d943c281650e49 0x13445a340198032 0x1b2626789368d7f 0x11fa36ac4cf1929) (w 0xbfc54f447f8762 0x1ba60b18b2c8dc3 0x2c5a067c283019d 0x24435647038b02)))))) (q (q (q (q (q (w 0x1c266af8b6c8d5b 0xfc2389c9571ab9 0x2425e43f189a2 0x12e2c2804a897b) (w 0x1972187c199061d 0x134c561465d899a 0x15761b5855c8e37 0x306225dc5850975)) (q (w 0x15d427847318996 0x1bae26586ea89e3 0x12a1e7c2fd079d 0x15cc6b9404b89a2) (w 0x1cde2678b828ae7 0x17ca1e7c2ff079d 0x4cc6ac45f38922 0x15445580fe8e9b))) (q (q (w 0xc45d87088eeb 0x1e4e5c28b7f0626 0x1ea64498ad90721 0x19aa3d9c19509f9) (w 0x2c4c140803d00da 0x132c4974281832e 0x1ef658982810cd7 0x65c3dfc0610285)) (q (w 0x2c4c26587bd033a 0x2afc43e47bd8502 0x1f0e444877910ca 0xf23e4c2c31619) (w 0x65c1c18b9705aa 0x180433442d58f7a 0x19aa16ac2d51626 0x65c16a803d00da)))) (q (q (q (w 0xea0cbc2811626 0xee239846d0212 0xa060bd8bcd0ea1 0xb563c88a3b0f35) (w 0xd0404688fb0d82 0x1d6c249878b0f2a 0x279a046c78f0f22 0x14fc0848935039a)) (q (w 0x350407983410a7f 0x124c3c5831118da 0x23ec3c787910eb6 0x65c3c043118e2e) (w 0xa8407685cb0f0a 0x14fc3c140ed8bfa 0x1e540468d410682 0x3b42a983110aca))) (q (q (w 0x1a1447d87170f36 0x1e2c16a86cd0d82 0x1e3c3c8875b0926 0x65c5fc8784811b) (w 0x1e74249879b126a 0x1e443ad817b011a 0x133c269873f0f1e 0x3002046c52b0996)) (q (w 0x76c4a1855114e2 0x16bc165844d001e 0x14241f4842f07be 0x5f4300852b1502) (w 0xa9c312888c81db 0xc462b88c0685ab 0x10be0b081570125 0x14fe3a780c10fb5))))) (q (q (q (q (w 0x34b436d895d1aad 0x1896077893d0aa3 0x4f409c803f02b9 0x19a6456808c8273) (w 0x1ef63a2827d0ffd 0x1d1a3e5c2b11279 0x1f963ac87570db6 0x205a412cb331279)) (q (w 0x1f94412888911ea 0x172c3a147e583e6 0x23bc3c248258eae 0x20ce3c787830f3a) (w 0x1e2c41f811f0fe1 0x214608f8c369093 0x20fc42082d50fe1 0x1d2c2498b3290a7))) (q (q (w 0x20fc420884b0ed6 0x8c01e8669006a 0x65c26584cf09a6 0x21ce4cb813c90b3) (w 0x9061f482410b69 0x213430f8497108d 0x206c4218841108a 0x10ba24bc06d1a0e)) (q (w 0x7d2217c1610272 0xac46dc41f5892e 0x7560ea8816892f 0xd042f982af1435) (w 0x34b448e8a530922 0xabe49e84751a96 0x195c2f9c06115b9 0x220447984e49103)))) (q (q (q (w 0x7fc42048818682 0x1ccc649872283ff 0x17cc03087210e32 0x213442988068be7) (w 0x47c44047338f16 0x23543f5880b1022 0x2c1c440887e90a7 0x1c1c419487f90ce)) (q (w 0x1fc46a288068e0f 0x1845ca88809067 0x22046a287fa9103 0x1394361883310a6) (w 0x2132429cd4b0922 0xca429c85310fe 0x21ec3bb8a0f04be 0x1f8c41788750f56))) (q (q (w 0x1f1a12fc39d0ffa 0x19f431f8a2504ba 0x1fc440388330ed6 0x14ea12fc25f0fae) (w 0x352c48e8a530682 0x19f6157893e8a77 0x1e0a372caa30dc9 0x1e443ce86571b02)) (q (w 0x1e5c10e871c9067 0x21ee45582f490eb 0x1dd243fc4911099 0xaec092815d004a) (w 0x2dc26580230a56 0x132c49f41258316 0x93c21885b08eeb 0x22061198c33124a))))))) (q (q (q (q (q (q (w 0x132c269877503fe 0x14ac4d58d2c8eeb 0x221c2e08d2c910f 0x87e10f88ac910f) (w 0x2246127825305b2 0x24d4269891d0242 0x212c4488a02913f 0x2246269889f0f36)) (q (w 0x18a10fc21f0f35 0x90c3bc85b107a6 0x18e16e82d90322 0xb042a386210ffd) (w 0x87c03182a1056a 0x1d5c0b780c1141a 0x1e6c43287e71096 0x1f3a0c8c5cb00c7))) (q (q (w 0x87e15082b50c36 0x1b46bc80530079 0x16c2029c5e70c36 0x1f3c11b829b160a) (w 0x1b0c47d821f00a6 0x5bc22a80770d82 0x6443ed87430922 0x2474031812100c6)) (q (w 0x1dd44438891126a 0x4da029c4d3099e 0x2d146a7406396ca 0x11d41de82210b3a) (w 0x1b042728be5072e 0x3b45298abf11f6 0x24746a58935010a 0x25d43ba84d30c02)))) (q (q (q (w 0x8c5b188870bce 0x133c44884cb00a6 0x584665817e8243 0x14c0118b630242) (w 0x3b412f40538996 0x132c2f389750912 0x134c267877500a6 0x1ce03988aa8243)) (q (w 0x91c121810101fa 0x28ac1e9833d0b62 0x4443cf80bb15ce 0x139436088fb0a56) (w 0x163c2a980850eea 0x1b1c34289710b32 0x1dd409084e50d9a 0x25d465980230446))) (q (q (w 0x81c02984890bce 0x23c2090c4cf0996 0x202c3b787f5044a 0x179c4ba87070242) (w 0x12243ba84cf09a6 0x8c111820700a6 0xa946b041218996 0x1fd443182251352)) (q (w 0x5fe40588670ede 0x64612582511aa1 0x14ac53885fb0b62 0x2cfc0558be4843f) (w 0x25d43bd88851002 0x21343d788791032 0x134c090817f043e 0x12243ba852b099e))))) (q (q (q (q (w 0x8c111820700a6 0x142433e40ab8996 0x5fe4f881218a0a 0x93c12a85c11aa2) (w 0x133c26986010156 0x132c011822300a6 0x15ac1b080728157 0x329c0ec810101fa)) (q (w 0x17045f18a211966 0x133c269824f04aa 0x132c01182230a56 0xfa40c8813680e7) (w 0x2ac11b80730b62 0x10c40814073899e 0x17ec09040ab8846 0x18042df85ad0207))) (q (q (w 0x14c29584cf09a6 0x4842d741918996 0x2ac12882470bf6 0x133c26986010322) (w 0x64626580530a56 0x644125810314ed 0x14ac26784d30c02 0x5fa081c4cb00a6)) (q (w 0x93c12a85c10156 0x88c03980790206 0x14c26784d30c02 0x41a039c4cb0046) (w 0x41203cc0fd0856 0x91c2d884230862 0x21203cc07904aa 0x34b449a893d092e)))) (q (q (q (w 0x12243ba84d30e66 0x132c267897500a6 0x3544128813681fb 0x8dc2d8810387d2) (w 0x81c267821f01fa 0x14c26580730346 0x40422f802c820b 0x2f8c09b8ca7000a)) (q (w 0x94c12a8249099e 0x214158861682ff 0x17046968d4b127a 0x1dd426781050b6e) (w 0x14c26582070912 0x3f41f48136820b 0x92c121821f0b62 0x1cc0d18105049e))) (q (q (w 0x132c02984cf040e 0x93c125806280e7 0x8dc0814063846e 0x5fa07ec4cf00c6) (w 0x1e407e85b11966 0x3f6267823700c6 0x1b12053c0d1014d 0x34b449e80850562)) (q (w 0x32bc28482ae8207 0x40c220810117ba 0x9546a885b50a0a 0x134c30085b70492) (w 0x1cc01184890eea 0x68c03c84cf12ea 0xaba082c0530996 0x134c3008caf01da)))))) (q (q (q (q (q (w 0x5fe0298775099e 0x3ca00dc6010035 0x32bc076865910a6 0x180403c81050036) (w 0x12243ba84cf09a6 0x68c07e80730046 0x5fa07ec0530996 0x108c21880ff0036)) (q (w 0x9345d585b10a0a 0x8c07e824f0486 0x14c26581a300e6 0x6c2e0821e8037) (w 0x6e02984cb0346 0x139436087170a75 0x1fc437a87fa81fb 0x3f607e8225101e))) (q (q (w 0x3f450084b91239 0x7340ed86fd01e6 0x941008301001e 0xf4c1f480ab0056) (w 0xaf412582510a0a 0x86c2d885530542 0x29c44d485fb0b12 0x14ac26784d30c02)) (q (w 0x8c02984890eea 0x5f400d80730996 0x145c2b781208037 0x3b401140ab8406) (w 0x134c30080ab0996 0x132c0118053099e 0x1892055c01b00e6 0x2ac2d7822b046e)))) (q (q (q (w 0x25d402984890eea 0x6e26584cf0036 0x1de44fc825b1841 0x24d469685510fce) (w 0x3443dc40ab927a 0x2ac09b83e90482 0x94c12480730c02 0x8c4ba81030882)) (q (w 0x6c2e085b7099e 0x1dd402984cb0912 0x315c3e58bba8037 0x22b2039c7e50206) (w 0x1cc2db891d01da 0x14c244877509a6 0x133c4ba801b011a 0x1ad455f40738996))) (q (q (w 0x24f40428a53142e 0x1cc6a5891d1a5a 0x132c24484cf09a6 0x6c02981f3011a) (w 0xb3c36e853a80e7 0x7cc282893d0a12 0x17ec2c485530542 0x1cc2e08a711352)) (q (w 0x122429584cf09a6 0x6e00d84cb00a6 0x25743b182b11001 0x1f4416a87ce80e7) (w 0x2ae16a8662811b 0x1d1c3f58c931021 0x34b4248808d0156 0x1440ad89c9040e))))) (q (q (q (q (w 0x1dd426786010be6 0x8dc295801b19ae 0x1b401e8245048e 0x17e4130408d80a6) (w 0x14fc43387f504e6 0x2ae3ed880b0e9e 0x2ac04689a3001d 0x6c66b84cf0c02)) (q (w 0x8e411b822b0a56 0x1b401e80ed02fa 0x6a2055c24900a6 0x347a079c1390316) (w 0x1c8c39c873b15ba 0x3cc0ab818b0e4a 0x914123823700c2 0x133c05580f38472))) (q (q (w 0x14ac00d8cd70eea 0x2340f140ab80a6 0x2ac0da82370c02 0x924036803d01da) (w 0x335c3ba84cf01e6 0x352c029852b0036 0x134c48e408d899e 0x3b609c81568157)) (q (w 0x3b40b0808d0155 0x8dc12382450472 0x24d4267852b0036 0x2ae43f883e811b) (w 0x2fd41e9895114a5 0x130452940f388de 0x10ec0ec82cb07a6 0x2ec0368441007a)))) (q (q (q (w 0x191c360815f00ee 0x124407986bd11f6 0x24746a58d2d0632 0x335c49a8cb3001e) (w 0x134c26787750a56 0xa6c09381090ca6 0x6c15d8299039a 0xd0438740fd811a)) (q (w 0x9fa081cd8508da 0x1b6c0e2825d01ca 0x7ac15387c705aa 0x47c29d8d2d127a) (w 0x21b445085050a12 0x18644d286c109c6 0x1af435c88fb0c8e 0x247408186b50206))) (q (q (w 0x24d42d785b107a6 0x6c2958cd7011a 0x134c267877500a6 0x240c672410381fa) (w 0x21b408f82a701e6 0x16dc48e8d2d127a 0x335c04689350206 0x1dd4029801b0a56)) (q (w 0x133c6a580fd09a6 0x3f62678d4a81e7 0x3cc07e84911a59 0x14ac00d8cd70eea) (w 0x154662807881e7 0x16c40ae85c3049e 0x23540b0808d0b7e 0x3cc07c8cb3016e)))))))) (q (q (q (q (q (q (q (w 0x14ac00d84cb00a6 0x23612580ec80f3 0x10c41f48d51024a 0x3e405b8cb300f2) (w 0x6c079816111aa 0x14ac26584cf00a6 0x92c177826c8037 0x6c119843104d2)) (q (w 0x81c036873280a7 0xd40fa83c10b3a 0x22042848517007a 0x3e426784d30c02) (w 0xbbc26581971a36 0x92c2fd826f07be 0x9a412785af0a56 0x14c00d82330862))) (q (q (w 0x14c0768833034a 0x346c0cb84cb099e 0x92c2fd824d07d2 0x8cc2188269049e) (w 0xd2029c52b0036 0xf442c8669019a 0x346c26584d31102 0x14ac12785fb032e)) (q (w 0x10c4134824b00a6 0x151a029c01b0466 0x53407686cd0c8e 0x2a203cc0f9034a) (w 0x34545da8c570222 0x225436084e31776 0x2a64ba85470c7e 0xb9c1fc82a90a1d)))) (q (q (q (w 0x33942008a0f0bd2 0x292462b858708de 0xf0c1918d15176a 0x1c344a7879f09c6) (w 0x57c44a86c10c7e 0x2ac44088ac819b 0x1440ad8109019a 0x302441980790152)) (q (w 0x325c134891b0176 0x93c12a85c11966 0x16fc2d885b50b6e 0x8cc68d80f900a6) (w 0x14ac3ba801b032e 0x6e26984cf0996 0x1f62029c3550b71 0x5e00b8079832e))) (q (q (w 0x2dcc04d850d0b69 0x29741ac84390906 0x2a600d86d507ca 0x2ae39f827d0f35) (w 0x3363ad82a50ab5 0x2d42079c32303dd 0x238a07ec577060e 0x8441664103825e)) (q (w 0x1c54388868512e2 0x2f6c1e483ce820b 0x9dc4f489ca8243 0xee40904125896e) (w 0x4865668731139a 0x2c0a09cc01b0341 0x16041898aa7080e 0x1f141d98aa6829b))))) (q (q (q (q (w 0xc4c4de83930762 0x24bc00d80010b02 0x1e244e9820f0f32 0x4ec31383ec82ff) (w 0x6464e984070766 0x343c486af0d95 0x29820d0c0070016 0x1adc3c741a38586)) (q (w 0x4ec55c41a59016 0x91c05881368353 0x132c33f41b5820e 0x1a6c2a741d98992) (w 0x8ac19e8799039a 0xf4c1eb8d410522 0x45415280cd08e2 0x1d6c3c18785161e))) (q (q (w 0x33647d866d0916 0xb4a04ec09d026d 0xa0c070411582ce 0x16400180091ae2) (w 0x12cc25b84cb00fa 0x16627584ef09da 0x16c40f5c113002d 0x91c05881b507de)) (q (w 0x164083825104aa 0x12bc25b84c90996 0x1efa02cc4eb09de 0x13340a041ef8996) (w 0xa940da89648283 0x45416882710542 0x2ec0af88950cf6 0x133408881411ae2)))) (q (q (q (w 0x76427584ef0992 0x16410384b70032 0x16425b84cd135a 0x33433d8b7c822b) (w 0x5063c2875b0f06 0x6d608382510369 0x35c412582430139 0x1e3438e8141036a)) (q (w 0x13343008207022a 0x13bc25b84c90996 0x27602c81d909d6 0x2c41f785b10225) (w 0x13240838255048e 0x5c27584ef095e 0x1c143e740b18996 0x9942e887610fa2))) (q (q (w 0x225433d8c2b04e2 0x93407f80bb050a 0x133430080170162 0x76427584ef0996) (w 0x27425b80590032 0x13345d140b18cd6 0x35c461e898081ff 0x3fc10081d7036a)) (q (w 0x1324300809d0162 0x12dc02c84eb09de 0x1e0c06687f280b3 0x7aa04ec75b0f0a) (w 0x32343b140b18996 0x201448640cd8222 0x12dc3b4890c81ff 0x6d63f7890c822b)))))) (q (q (q (q (q (w 0x1e0c0da802b1209 0x6d602c84cd0fe2 0x15e402c802b03dd 0x81c657887483d7) (w 0xa40f5871d0282 0x12dc26686010056 0x132c00b805903b2 0x32e4309803c8283)) (q (w 0x15cc41683411b5e 0x14d440e82f1191a 0x13344868007005a 0x12dc259848b0992) (w 0x18041b5890c83d7 0x50408a82a503d6 0x4560da805903b2 0x1e1407f802b1b61))) (q (q (w 0x1642668115100e 0x20840a4811281ff 0x3fc265890d05e2 0x33e06787d8822b) (w 0xa417b84cb001e 0xce20a0c059022a 0x91c117824301c2 0x50400482bd026e)) (q (w 0x12cc25b84c90996 0xa417b80ff09de 0x1fd2014c059022a 0xa202ccc7b019a) (w 0x132c3ec40298346 0x21f207fc197019b 0x19fc3dd892d141e 0x227208ac0170b92)))) (q (q (q (w 0x170429941378996 0x50626582bd026e 0x122c04e8115121d 0x1d3a04ec0170126) (w 0x5c049809d034a 0x27402c892e813b 0xfbc04c825704e2 0x1f6204cc5c10b62)) (q (w 0x13c410380990466 0x3fc266860114ca 0x5040be84b70052 0x12bc26484cb0b82) (w 0xfbc05287d88053 0x132c014824b0b7e 0x5f42c584af0992 0x3a014c1370b82))) (q (q (w 0x8ac0d58aab0106 0xb442ad81e708d2 0x1de415286ed116e 0x1ef443b883710ca) (w 0x18fc337864503e6 0x5c50488950cf6 0x9cc138809300b2 0x1324265827d04f2)) (q (w 0x1de424c87fe8107 0x225433d80830b92 0x16426580171412 0x5c2e680930992) (w 0x173400b40838996 0x5c041863a8133 0x1bec00b40838996 0x201a041c4cb0106))))) (q (q (q (q (w 0x2c204ec76b054a 0x33c1f740a585be 0x132404184cb0b7e 0x29605280b10dc2) (w 0x2c32067c2a505ad 0x2960588029014a 0x1f6207fc3c90851 0x3fc5cb803d1866)) (q (w 0x17042fd817d0496 0xa4266856914e2 0x29405880830996 0x132c49780291352) (w 0x20c01487c88107 0x20e26580170226 0x20c058802919ad 0x1f440b887208107))) (q (q (w 0x20e15e8082814b 0x1dda058c6870635 0x165a07fc79702ce 0x20c58641138742) (w 0x163a014c029026e 0xa453940838426 0x4de4e688a6822b 0x5063cd844b0e7d)) (q (w 0x138a0bec24f15c1 0xb4416784e501e6 0x225431b867b0d82 0x51a079c2a50c7e) (w 0x65c40b82a5021e 0x57c05d87790ffe 0x68e3bc87ff021e 0x29ac00b801b1915)))) (q (q (q (w 0x1ffc08781a30fce 0x1ba43ab41a38ef2 0x134c266885b0046 0x68c01e806d1096) (w 0x20d1c7790ffe 0x6c55a41a59372 0x8fc04d89248357 0x7662848d3a836b)) (q (w 0x1b3c3ec81bf0a45 0x764284857b132e 0xf8c2d941e7913a 0x21cc0f384650602) (w 0x6fc36985270d0e 0x15ec4cb81d90d9e 0x20dc44e87d90a12 0xa9446e849883cf))) (q (q (w 0x19b4467815e83d7 0x1f64496810f112a 0x7d62d2827e83df 0x154c61785eb1111) (w 0x8040e684208403 0x8ac28485af0b6e 0xa4414781d11322 0x8240fa863f0cde)) (q (w 0xb441678ca3041a 0x43c0f7867b0e16 0x65c40b8259113a 0x24b401e885b0fb2) (w 0xf7c22c843883df 0x1c2436941f58036 0x142400d830d12be 0x15ec5d642018af6))))))) (q (q (q (q (q (q (w 0x84610589d2841b 0x204c39a81710f2d 0x2960528780843f 0xc4c110c35713b1) (w 0x257c180422f8e36 0x16045574241969a 0x9460cb8486848f 0x29f212ac11f08e5)) (q (w 0xbfc02b42578b02 0x101c2058063068a 0x32d45d48c4b07de 0x6e40cb8c5d047a) (w 0x1d4a02bcc5d049e 0x18e42a87950b4a 0xe0c2a6858105b5 0xbec199807084b7))) (q (q (w 0x355462e40718006 0x97600182570a16 0x97412b80570a15 0x227202bcab3000a) (w 0x834056425f841a 0x327401e81bf062e 0x1e6a02bc25b00ae 0x972056c75702da)) (q (w 0x96e0df831704be 0x2d5c12380710a69 0x96c2c281b9118a 0x228202bc0571566) (w 0x2342038c7c7112e 0x36c4b441b98426 0x5843758500848f 0x24c22e84cb0032)))) (q (q (q (w 0x24c06b825b8912 0xc3c00c425d832e 0x97e0cb80930912 0x98648381670d95) (w 0x996264820b0ab1 0x13f2136c02907fd 0x26f2137c4ff0756 0x6c3014273867a)) (q (w 0x6ae0d581fa84ef 0xc4c52c85950725 0xa9c66e427f8aea 0xc4c00d8392850b) (w 0x30445042998002 0xa6e18986348183 0xaa600d8aa707be 0x3322157c5830989))) (q (q (w 0x256c3f342b58466 0xb0e4c881cd1266 0x482166c2bf18b5 0x4942ff41218326) (w 0xa427f8acd17b6 0x81c3054125896e 0x276402484ba85ab 0xb6e24d82c885b3)) (q (w 0x1240dd89bd01c1 0x38638180090406 0x2f6a16ec4a309f9 0x122c1dc8c491ad2) (w 0x285c2ec82df906e 0x14dc56f86f90d0a 0x58415885550bd6 0xc3e6b5848b09fa))))) (q (q (q (q (w 0x17ac18785d505bd 0xac42aa85371ad6 0x2ac6b487c285bf 0xee4425819909ee) (w 0x1f62187c83717b6 0x13f44e9800115ae 0xf142f38a17061e 0xc3e41b88fb0772)) (q (w 0x5840b3817f09f9 0xc3e1e2830f02cf 0xc3c2ee8167142d 0x26ec56f8145040e) (w 0x1c4434289710106 0xf1416f87150e16 0x2b2a041c5550a6e 0x1c5434282cf05ae))) (q (q (w 0x122c0b081991ad6 0xac404184f90a02 0x5165d78c328107 0x256c0ed806f090d) (w 0x59e0cb81bb100a 0x59a16fc1971029 0x12fc38f430f8466 0x65c4ad81db0462)) (q (w 0xc3c16f81670376 0x24ea0b3c1970f6a 0x26f469a4231832e 0x205c03786230092) (w 0x1c944ad82510466 0x65c3da81bb100a 0x1b9461c42df8462 0x6944058807085e)))) (q (q (q (w 0x1140248c75137a 0x1e143f5895b039a 0x2f1c06c8c090d5a 0x2ec1a281671022) (w 0x14141268283124a 0x8cc61981bb0a46 0x1ed411185830462 0x205c69a82df032e)) (q (w 0x65c3da8ad7032e 0x8c62bd8ce682cf 0x1d02126cd670e95 0x132c1268c1512d6) (w 0xb7e0908718849b 0x289a07ec2fd01f9 0x8ac619419d833a 0x424e8736861f))) (q (q (w 0x274a0a6c4cb029a 0x22bc0fd43238662 0x24c0b882de8663 0x1cfc3a384cb0e92) (w 0xce63bf882485bf 0xdae370850909b5 0x1d2a0a6c4b30299 0x13e466c8bdb1726)) (q (w 0xcc43a4836b029a 0x6b43a084cb049a 0x22843a7414d9b56 0xcec55380bb07d6) (w 0x19ec44a806d0e96 0x84c0a68759111a 0x1d1c19c81ad0e82 0xcc416f87450e7e)))))) (q (q (q (q (q (w 0x132c1268dab0eaa 0x1d4c2bf803c829b 0x19ec4d98ca305a2 0x57c31f88950e1a) (w 0x27d425180bb0126 0x36ac3aa824d0996 0x122c0a6873f0e8e 0x160423f82a8835b)) (q (w 0x9343a481ad0002 0x64455341ad8eb2 0x181c53987528323 0x1d2445381910e96) (w 0x36ac3aa824d0996 0x6b43ac874f0916 0x3745e8803c8323 0x26cc16b84b10ea6))) (q (q (w 0x18fc44a870d0cf6 0x10dc05d809f02be 0x1cf4049830d087a 0x1d240c884a313a6) (w 0x36ac3aa824d0996 0x122c0a6873f0e8e 0x1d344ed41918eb2 0x6b652b85bd047a)) (q (w 0x2f640918b210979 0x1d2c036803d035a 0xf944fa89d3060e 0x1cf4088874f1116) (w 0x4240a6873f0e92 0xa62091c4cb049a 0x2cf400085810762 0xcc409181ad8946)))) (q (q (q (w 0x1cf2091c7490322 0x1d1c09182b1035a 0x1cf403487490eb2 0x1d243ac81230562) (w 0x4da034c7470996 0x1d2448684cb0966 0x192a091c0690942 0x3740018315149a)) (q (w 0xec457989b70a9a 0x128409180010706 0x132c3a48069121a 0x15b2034c14d049a) (w 0xb342fe8a6d0a86 0x86c5ed819f057e 0x1d244128603047a 0x13f427c814d1b56))) (q (q (w 0xcc42658069049a 0x1d2c6b1813a8247 0x1cf209bc24d0e92 0x1d543a481210106) (w 0x48c3ac87471b56 0x132c03484f9072e 0x277c2c68753049a 0x132c27c873f026e)) (q (w 0x99a041c24d00d2 0x17c169803d04e2 0x8744dd86f90d0a 0x84c631803c826f) (w 0xf3415889db138e 0x1c640908bdb0e7a 0x29cc3a98555026e 0x20c01c87430efe))))) (q (q (q (q (w 0x13e427e839702c2 0x53439f87470e92 0x1d642658dab0eaa 0x1a612680690246) (w 0x1a042f5897106cd 0x2041c2d1020a 0x67427e41058646 0x9342658749020a)) (q (w 0x1d0c01c874b00d2 0x1402091c069032e 0x132c3a58123033a 0x2a0a091c069049a) (w 0xe209bc1230996 0x4dc09d8aa707be 0x1d0c12687490246 0x7ea01cc069032e))) (q (q (w 0x123c4954123841a 0x8643a84137891a 0x64612080a8829b 0x1e6c39c817310dd) (w 0x6762da81fa82e7 0xd920cfc5c90be1 0x117431682650002 0x13245c741ad8996)) (q (w 0x836049801902c2 0x67e497819f009d 0x866265852d0359 0x5840cf841908ba) (w 0x67e24480930032 0x206210cc4190431 0x1324014880b01f6 0x59a10dc01b1012)))) (q (q (q (w 0x93648f8035806a 0x6c3b2819f0436 0x1dac07d883c8437 0x1cb2132c84d107e) (w 0x18442b803d0cb6 0x1f6442a860700da 0x44407d82b1092a 0xa400d86011232)) (q (w 0xa4132821b0cfe 0x67c00d84cd0992 0x1e72132c01b130e 0x1d6c3c6878f01f6) (w 0x6c0cf826501f7 0x3ea132c0290992 0xa4264801b033e 0x2b5c0f7898681f7))) (q (q (w 0xb44167820704e2 0x17240d188950cf6 0x86c0398017033e 0x99428484030052) (w 0x3ee07d84c90036 0x29fc6038593174d 0x3c17e82ff03b6 0x180412482391486)) (q (w 0x6c11885190a12 0x180469783108347 0x6c0a441db8a12 0x3ec3ec41498a12) (w 0x1efc49740fb8036 0x5b438c41ef8996 0x5c439f421b8e3a 0x243a0c1c21b0306))))))))) (q (q (q (q (q (q (q (q (w 0x7be26684cb03de 0x86e00b84030fb1 0x133430085350ab9 0x7bc1e283c90996) (w 0x47c153828e8463 0xa66284889c84cf 0xa32166c4cb0462 0x1f640588a9d0cc2)) (q (w 0x7bc1e483c5002e 0xb3428584cd0996 0x6fc190428d8462 0x2c407d8a9d0a4a) (w 0x132c2668601032e 0xbc40f783c50792 0xe1a058c2310a16 0x1a9c35d8473083e))) (q (q (w 0xd0449686e3023e 0x33405885a90516 0xe5c2bc866b0a0a 0xa3411882cd0996) (w 0x168426484cb0cfe 0x246426581ef0792 0xa42058c0290996 0x250c0fd41ef854e)) (q (w 0xa2e1f281fa8463 0x7ea119c23303f5 0x8e40fd4237846e 0xa362e081fa8473) (w 0x7ea166c5b103f5 0x167c28542df8a12 0xc462d581fa860f 0x7ea18ac59f07e5)))) (q (q (q (w 0xf8c0fd432187be 0xcc62cf83f48647 0x7ea19cc3e903f5 0x8fc0fd423d847a) (w 0xd9e2cf893a847f 0x7ea1b5c9b903f5 0x278c0fd43a193e2 0xece37081fa8757)) (q (w 0x2bd21deca6703f5 0x2bc40fd43c58b3e 0xf3e22681fa8793 0x7ea1ebc9f703f5) (w 0xbcc0fd43df955a 0xf8e44581fa85e7 0x7ea1f2c59f1135 0x16f40fd43e99486))) (q (q (w 0xfb655281fa87d7 0x7ea1f9cb1103f5 0x1f340fd43f59682 0xffe5bb81fa87f3) (w 0x7ea113c22703f5 0x295c0fd44019496 0x108662781fa883f 0x7ea211cc5d03f5)) (q (w 0x1a540fd442b98b6 0x10c665981fa885f 0x7ea21dcc7503f5 0x18740fd443d8a2a) (w 0x11fe64c81fa889b 0x7ea243c5e503f5 0x2a5c0fd44979992 0x12be51981fa8937))))) (q (q (q (q (w 0x2272258c89903f5 0x167c0d344b38b3e 0xc2e2cf830a834f 0x7ea25bc91103f5) (w 0x351c0fd44b999da 0xfc62cf83f08977 0x7ea25fc59f1915 0x8a40fd40018002)) (q (w 0x13066b481fa8453 0x7ea262c6d503f5 0xa5c0fd40918122 0x136e39b81fa852f) (w 0x7ea275c9e703f5 0x14cc0fd44ed8b4e 0x13c650981fa89df 0x7ea27bc54d03f5))) (q (q (w 0x27cc0fd45098d2e 0x143e35681fa8a17 0x195228ac6b103f5 0x2a40fd45198b3e) (w 0x6960d281fa8153 0x7ea291ccd703f5 0x6c0fd4525952a 0x4e609c81fa8037)) (q (w 0x7ea13bc27703f5 0xad40fd42018402 0x7660ec81fa856b 0x7ea120c24103f5) (w 0x27d40fd42a98552 0x7d60fa81fa8a57 0x7ea0dac1b503f5 0x30d40fd44038806)))) (q (q (q (w 0x41608281fa8a67 0x7ea0c8c19103f5 0x67c0fd41ad835a 0x86610c81fa833f) (w 0x7ea132c26503f5 0x76c0fd41a38346 0x5260a481fa83b7 0x7ea07dc0fb03f5)) (q (w 0x8441b241fb8436 0x86e1278c0a8423 0x171229ac28b1789 0x14de2fe85fb0ad2) (w 0x26229dc3d310a1 0x4f40ac4099937a 0x336c3bc4097812e 0x61c0a6415990de))) (q (q (w 0x14fe1ce894c829b 0x2eda2a1c5cf0fa1 0x5bc3c0454d85f6 0x1f740b487808aa3) (w 0x10a405883648ab3 0x15662ac87608853 0x5843ea805d0359 0x1d0c0b287210fb2)) (q (w 0x1e043b0855902c6 0x7a45b187d080bb 0xb320d6c05d02cb 0x2adc3d841e98142) (w 0x1743ea85108ab3 0x2b220b2c05d02ca 0x156e143805d02c2 0x6b2052c165014a)))))) (q (q (q (q (q (w 0xb32052c0a5019a 0x15443ee41658456 0x1f620d6c0a50e86 0x6b43ea85518242) (w 0x1d0c3c0816b0e42 0x6b4066805d014a 0x1f440f9801280bb 0x6b60c98cbe814b)) (q (w 0x3363ea80cd0aa1 0x1743e881f30f8d 0x65460b87b28aa3 0x12d41d887308abb) (w 0x6560ca855d167a 0x1f440f982a1059d 0x1f6425f80008763 0x15762518000896b))) (q (q (w 0x27f22b4c45d09f9 0x2d0c3c080cd1896 0x1f62066c781019a 0xa460a45739506) (w 0x2c68888288aff 0x3443d4585800e 0x5ee0bd87908b13 0x1294254824109b5)) (q (w 0x2ad43f144a58faa 0xec42fe458b9436 0x19ec2c587e9157a 0x57c31f88950dbe) (w 0x10fc05d80d500ba 0x273c1a687e10632 0x131419e83ff0a0a 0x1e0400d84830212)))) (q (q (q (w 0x2b6c54343b18516 0x120c08482df142a 0xffc02e80bb0b17 0xa2c3c0801b0882) (w 0x1f541d889cd0fba 0x23142ac458d883e 0xec42c68969142a 0xec600d828b1386)) (q (w 0x119e145801b08cd 0x3343ee854d0b15 0x2ec06a878101d2 0x107c22083b108ce) (w 0xa2c1ff805d000a 0x78c3d843b18036 0xd3428a851b156e 0xcac2078301068e))) (q (q (w 0x28421f852b059a 0xec449184b10136 0x1f542628483008e 0x26e1ff828b0036) (w 0x1b1414785b702c9 0x1fa402e87cf0556 0x1e046b2879e8143 0x2841f681330a1a)) (q (w 0x2a643b081a50212 0xa2c00d8215124e 0x18641ce848b07fe 0x26fc3ee8c1d0d9a) (w 0x11043eb87d50136 0x319459a416580ba 0x4cc28687811386 0x1f4415687b0851f))))) (q (q (q (q (w 0x2914379868f182a 0xdac29a833d0876 0x131c25284bd051e 0x10643d087df027e) (w 0x1a141ce840d07fe 0x3074360894b0d9a 0x1f5c3ea89bf0fba 0x11fc18e805d0882)) (q (w 0x59417d8c610fce 0x4fe145801b0136 0xcf450d82410fc1 0x12b409787e906d6) (w 0xffc282813f0ec2 0x1f7460e86c10e2e 0x11043eb87d5137e 0x59404d82fb00ba))) (q (q (w 0x286c16f87e0825f 0x4fe3f185050fd2 0x1f842a081d104e9 0xffc282813f094a) (w 0x1f7460e86c10e2e 0x11043eb87d5137e 0x1f3c00d809b00ba 0x1e02097c7e3025e)) (q (w 0xcf40d281090f3e 0xbec63080bb025e 0x1743f1839d02ca 0x1f74245828b0036) (w 0x1f5c3ea809b137e 0x12a40508760825f 0x57c05d8c610956 0xa2c00d81090f02)))) (q (q (q (w 0x138c36686190c8e 0x1743ea89bf0fba 0x28604d848b0882 0x12b426f85510fd1) (w 0x289403087610e42 0x2ec455878100ba 0x28421e844d140e 0x1f14145801b0f9e)) (q (w 0x138c36686470d0a 0x1743ea89bf0fba 0x1f5c04d848b0882 0x292050c12f0aea) (w 0x18401b872109be 0x22ac05d874302be 0x11ec1b9843d089a 0x1f143e987a10fbe))) (q (q (w 0x1b3431886470d0a 0x1f544df87dd09c6 0x26c245844100ba 0x4bc2ba87810fae) (w 0x2adc5ab87b0806f 0x143403089c30e42 0x1e0401b83ed1536 0x1f5c09785750142)) (q (w 0xde1ff828b0036 0x1f543e2801b010d 0xdc2c080370136 0xdc1458aa6806f) (w 0x28616f83fe810f 0x1c543238a250f01 0x2ec245805d0bda 0x1d84155801b0a56))))))) (q (q (q (q (q (q (w 0xc3449387e9042a 0x1f5404d803707c6 0x8ac0198780814b 0x1f3c05285b7059a) (w 0xa2c3e987a10fbe 0x274c3ee82150ec2 0xf8c18689270fd2 0xce3ea809b006e)) (q (w 0x10ec03682050f61 0xcc25e87811246 0x107c1ff80a10a3e 0x6c01b852b07c6) (w 0xf8c28d80870fae 0x2b8a019c3ff006e 0x270440c40378376 0x64c16e408780e6))) (q (q (w 0x28626483c68137 0xcc2052cd111211 0x4be1c184f707e2 0x4fe17781a9125d) (w 0x4fc0b2c20f0641 0x594497413f925e 0x6a65af84e482cb 0x134c07e88c30715)) (q (w 0x134c4608a82840b 0xa3e30a879a84eb 0x9d4458895b007a 0x3e43c887850092) (w 0x1e5c06b8197027e 0xff434f8165040a 0x24bc219809f084e 0x4fe49789bd05de)))) (q (q (q (w 0x14820b2c8c10719 0x1c8c5cf8205823e 0x73c01c42758e5e 0x13da0e7c8d50306) (w 0xd5402f827513da 0xf4c17783830e36 0x26f40cb81cf067a 0x4fc21383fd01ae)) (q (w 0x22820e7c4d30176 0x33bc0074205840a 0x27c21383fd05de 0x73e4de81cf007a) (w 0x69a155c50101f1 0x23041dd8321060e 0x73c26982ef0726 0x3c2c089bd06ae))) (q (q (w 0x27c177842707fa 0xd0c1918300839f 0x26643788461060e 0x160429382ef09a2) (w 0x30142738928855b 0x225426683970d82 0xd7c4508395071a 0xbfc091867f125a)) (q (w 0x34c15683ef0662 0x1604293850d00ae 0x73c09f809f0176 0x2845a742ad962a) (w 0x60c26681ad0772 0x27c17780f90126 0x24242af86d08143 0x5c405080d304c2))))) (q (q (q (q (w 0xbbc12882ad02ea 0x73c09f8197013e 0x1344251826e8143 0xe341da8a0484a3) (w 0x97c096825111aa 0x5840cb84d106aa 0x5540238bca84a3 0x67c0b088d500a2)) (q (w 0x11c0aa425f832e 0x13f412f40478086 0x1a344e4425f82c2 0x23541c6805102aa) (w 0x97c30084cd0046 0xcc4205819f008e 0x9445a78bb107de 0x9460cb82ef02c2))) (q (q (w 0x1ec083c283020d 0x1ec0708bb880f7 0x133423480230c02 0x1ec016810680f7) (w 0x102c17e8b4f0006 0x73c234809f07de 0x3c4299402d8142 0x27c198838d005a)) (q (w 0x13340e784690046 0x13340118cef0142 0xb60e780a108d2 0x34e203dccef0141) (w 0x21843fa876f03a2 0x19bc4a784731016 0x3862a380590c7e 0x11c0c5805f04e9)))) (q (q (q (w 0xd5c03d803d01c2 0x65c1e980bb067a 0x2ec409f846904a2 0xb409783ef0816) (w 0x2f2c04f81cf0142 0x13445e5402d805a 0xb6050802d06aa 0xbbc03dc5811701)) (q (w 0x2c92050c47906aa 0x14e401e85810296 0xbbc19180a1090a 0x5c2e6835509a2) (w 0x27c09f84d1025e 0xb12050c02d0866 0xc401140e18316 0x151c27b84eb18e2))) (q (q (w 0xe0c0af810901c2 0x41e631802281e3 0x4be00b842909ee 0xe0c27b8c71020d) (w 0x1140708158820f 0x8c4ad8865125a 0xeec2b6418b899a 0x3841c885f703ce)) (q (w 0x361c0ac833d06de 0x21944968929040a 0xbfc1e982ef0852 0x24b20acc4090816) (w 0x66428141cf9a32 0x7540ac41e78772 0x41c2c081970316 0x102c5a781e70b92)))))) (q (q (q (q (q (w 0xfbc17f812f07a6 0xe0c1778bb10662 0x191c0ea80f0820f 0x17240cb81070d7a) (w 0x4bc2058b4f03ce 0x2ec419883ef05fe 0x14ca078c38305de 0x3c414e81078506)) (q (w 0x4fc05d80a10662 0x10cc04f801f01be 0xbbc00740a1805a 0x27c016801f0142) (w 0x21c03987ea805b 0x2864518816810f 0xe541cb833d0351 0x1f6206fc01f0de2))) (q (q (w 0xb7c0e040f1805a 0x3542be84d3045e 0x10cc213802d05de 0x124406f412f81e2) (w 0x10cc00e812281bf 0xb409780dd01e2 0xbbc652412f813e 0x1fa209fc0f1013e)) (q (w 0x32242be80df0b9e 0x37409783d3190e 0x134c04f802d027e 0x15142fb40df81e2) (w 0x15f41ca80df16fe 0xf14203809f0a32 0x134c2138433025e 0x17206fcb1501e2)))) (q (q (q (w 0xb406f813f8b9e 0x10cc2698995025e 0x10cc4cc857d01e2 0x2c545bf40df81e2) (w 0xb44ec8792825f 0xc1c1ee843309a6 0x56606f80f10516 0xc1c0ac8355025d)) (q (w 0x4be06f80f10516 0xe4c58a83430535 0x134c17785810866 0x62e016893482b3) (w 0x2e1413f82d91771 0x740d3830709a6 0x10cc06f8307005a 0x122200ec12f01e2))) (q (q (w 0x2dfa023c161008e 0x37c0788307003a 0x2964188829e803b 0xe5415480490666) (w 0x134c17785810726 0x109c269858113de 0x37e0788433003a 0x4be016812f1a95)) (q (w 0x4bc43682730409 0x3c40c580df07a6 0xc0206fc0bb005a 0x5941a580431716) (w 0x172c0b9412f9182 0x37c0b0805d025e 0x27c177800301ba 0x741908433005a))))) (q (q (q (q (w 0x74190815901e2 0x12fc190401d81e2 0xb42b982ef0276 0x7607884d3003a) (w 0x134c21684590b75 0x27e05b8152805b 0xcea06fc01b1829 0x1e1a00ecaa7003a)) (q (w 0x1b43db40f180da 0xb9c1728254825f 0xc0420981908277 0xb7c1e484650842) (w 0x56633a866482a7 0x20d2078c0f11035 0x252c54541658b96 0x1d9c447839d0302))) (q (q (w 0x122c25084ad104e 0x1e1a0b9c2e505c6 0xd1c07841818276 0xb844e689bf098a) (w 0x2a438940f18f6e 0x1b24186867913a6 0x1a8461d80f107c6 0x5943e982e10516)) (q (w 0x172441a40a98992 0x2a40c5c81f01e3 0x7441528b708153 0x4b40cf87ed0ece) (w 0x65c40181090266 0x64641581650fa6 0x19e43c3869d07d5 0x286c41c81730e26)))) (q (q (q (w 0xe740cb88031056 0x252c36086a30dbe 0x2a4413888f0d42 0xba441782e305ca) (w 0xa2c0b287d30036 0xd6424d41738316 0xb7c25b86790876 0x5943e986a102e6)) (q (w 0x5ce0c5828b0036 0x566245839702b1 0x4243c3817514de 0x65c40188b506a6) (w 0x2a441381650fa6 0x206c0c5828b0036 0x84c0c841a982e6 0x12240ac804b0f6e))) (q (q (w 0x42401f812d0f0e 0x19e41aa871306d6 0x206c0d48139048e 0x62c00d828b02e6) (w 0x1f4c0cb8803105e 0xfe054882702ca 0x4244ea81590f0d 0x255c029836b0312)) (q (w 0x15dc07e86bf06aa 0x1f4c0cb880305c2 0xfc054882702ca 0x1eda025c28b0036) (w 0x184393806d1692 0x206c21d8787007e 0xb840a9404b8096 0x1a843e94053807e)))))))) (q (q (q (q (q (q (w 0x3f600d828b02ca 0x10fc4e7837116a5 0x36425b857506ba 0x14c07e86790272) (w 0xfc0b287d3098a 0x14e025828b0036 0x1fb43b382d50dfd 0x4c409485750882)) (q (w 0x200c17083eb0976 0x209c0b287d3032e 0x122c00d803f0152 0x31842558134807f) (w 0x270c06d844d0756 0x6c0b287d30cf2 0xfc029804b0516 0x172440f403f80a6))) (q (q (w 0xfe41a803f0097 0x12a029c0b10c05 0x13da054c8350356 0xb7c41540fd8af2) (w 0x11cc35c89a51436 0xb9428584af0212 0x2a441782e705d2 0x20e40b287d3047a)) (q (w 0x256a098c03f1046 0x1e1c03687b70062 0x13dc09880db01b2 0xb84078881f0036) (w 0x4ba018c1650fa6 0x36433c87870972 0xc40b287d301b6 0x1d9a078c8350096)))) (q (q (q (w 0x111c2878d33057e 0x209c3c3881f00ae 0x206c27b80fd09a6 0xfc41181650fa6) (w 0x3c405d8031106a 0xeac28e827681e3 0x1f4c0788031090e 0xc641a804b02ca)) (q (w 0x150437186bb0301 0x1fb417482e503a2 0x12e01f88230062 0xc4c4ad822105b1) (w 0x206c01f81650fa6 0x1eda078c18b0036 0x2b04415404b8096 0x3c40c5881b0096))) (q (q (w 0x2e346048ace8097 0x12c2c0801d0626 0x5943e9881b0316 0x7340f7404b8152) (w 0x200c2bf895b1072 0x1af430c811f032e 0x2a4417888f104e 0x1ae4352806d0f6e)) (q (w 0x1fb401f88230276 0xb94171804b0062 0xc63c381650fa6 0xfe00e87c50c4d) (w 0xc601885c71069 0x12e342897b05a5 0xc4c00e84570b75 0x29d2054c4cd0b02))))) (q (q (q (q (w 0xfa417f835b0292 0x180c00d84970492 0x6f416f857b149a 0x3c600180050246) (w 0x15ec16f8c0d0381 0x4be00d80fd81e2 0x10c416f81a3092d 0xf7c5cd81da8263)) (q (w 0x2431981fd0472 0x133401484310262 0x70409780fd0162 0x48c1e782df0af6) (w 0x15242a540f181e2 0x6c2018a750c66 0x3f400482b481fb 0xb7c2bd801b099a))) (q (q (w 0x29cc09180f10376 0x241f783a081e3 0xc04184830d06b6 0xb7c2bd83750936) (w 0xc6a07ec0f105d6 0x15c41db835b0006 0x90424d82310642 0x3c4175857b06ea)) (q (w 0xb7c07e83d705fa 0x300a07ec115077a 0xc241a44123884a 0x48c1de412f85d6) (w 0xce4007412381e2 0xbec1de8c030632 0xb7c2bd812f180e 0xbcc02480f105d6)))) (q (q (q (w 0xe2427c404981fa 0xfd41eb8c07099a 0x15ec179804905fe 0x29d2024c0f105be) (w 0x842c981490406 0x6c18d84010006 0xbf4078857b09f2 0x45417f8227076e)) (q (w 0xf5c07e80490a92 0x15ec02982df07ea 0x300c00d84f88043 0xdfc1bd8123077a) (w 0x12407882eb0602 0x240ef40538042 0x92427a84970806 0x89c5df83e903fa))) (q (q (w 0xbec369832d061a 0x3c417582df0af6 0x3f40248549022a 0x13343d441158042) (w 0x1524010811500a6 0x3c417580fd0092 0x6c12640218af6 0xd43e840498b9e)) (q (w 0x2f462940498092 0x132c09040538062 0x3f600d84d481e3 0x1ff208ac2bb0855) (w 0x2f6c2814123842e 0x1fe03f803c825f 0x3e404981210305 0x2ce1f080b28243)))))) (q (q (q (q (w 0x1e12098c90102bd 0x60c3a3872502d6 0x1e246d48748826b 0x52600685848277) (w 0xfca0a9c0d91851 0xc18c8201156a 0x6c53941598036 0x5ce38b8c3882cb)) (q (w 0xb340be80a31761 0x606146823304d2 0x23a0c1c2bb052d 0x186412c86890586) (w 0x144c00d80170b92 0x17bc0f881c50bda 0xb4424886c30e1a 0x5343668685059e))) (q (q (w 0x24b426b8197006a 0xa9c15c408f8036 0x53400d8017011e 0x23e26b8197006a) (w 0x261c14b8bff0a49 0x13b413882d3040e 0xa84158809109e2 0x6c235840305e2)) (q (w 0x145c2b785a08123 0xb5c1388207085e 0x100c04882cf05a2 0x18043668685011e) (w 0x5342f3846b0036 0x23e26b8197006a 0x23c00d8c0509c5 0x135c0cb8035029a)))) (q (q (q (w 0x172400b408f8922 0x53622484e68123 0xa8c035860f1319 0xb5c08b811b0026) (w 0x30c511806d02ce 0x1dcc3b1875d0ec2 0x1a1426780170eb6 0x139c36686310c8e)) (q (w 0x33c01a41178062 0x33e3748921032e 0x4340358c1f0025 0x65c01a82d70216) (w 0x1e8c64887cf1446 0x45c06787f90f06 0x174431886850992 0x1b3432384cf002e))) (q (q (w 0x2d72067c03109ce 0x842085c9bd0b02 0x118c59e410d8992 0x2c2427e411784de) (w 0x63c08b81898a02 0x57c0338052822f 0x19c02d83a88317 0x63e018860e80b7)) (q (w 0x1a420c8c0310c21 0xc434941a38062 0x6ae018864c8353 0x275a0dec0310c09) (w 0xc466841c18062 0x38b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(9,239478555724302879372056982676053456799775627191435274),(11,14362820694),(12,105563586428961),(13,14967038066),(14,14497276111),(16,129207717544050),(17,123160269013145),(19,7674750846158937096327),(20,16980386015),(22,8781627578416278741143),(24,67),(25,986406528108871734),(26,1008928924963889216),(27,122607828861103),(28,123709487775768),(29,856711332602670283501880361034),(30,1425454),(31,995413729042055362),(35,67707963380147953391984673),(36,123160269160512),(37,130875001411683892525989920),(38,120409074098333),(39,14362001441),(41,15089589791725851959306),(43,963884132261617799),(44,981886983817388059),(45,101553901283134717705838603),(46,12214255649),(49,86446830142526372316717082),(52,1013428126544494616),(55,64986920965243517535568010),(56,309512515282083774287235506198),(57,1135009371148263485),(59,12987070831177367224352),(60,1753281),(61,986402131405193370),(63,131955221184624),(65,309521583996838996413585424416),(66,12215091228),(67,1135012671697158205),(68,460080703361113733852280054855622233112601),(70,544759510605758367568120414354),(71,579423342752194431077464154203),(72,14362820729),(73,105563586494497),(74,127242468005662085500534803),(75,544759510679549847462585925770),(76,113813010989171),(77,8302034752697594519697),(78,7600923335263932358715),(79,6936696433977169485964),(80,86446239747655514446372886),(82,8265006116423945207841),(83,64987511238522682488291475),(84,15101255887),(85,83567246254110),(86,83570937307169),(88,15101321425),(89,64987621918987124745617555),(90,66496823744058005826723980),(96,86441553675610017862246425),(102,123707273224246),(103,2486831207897302556640617885380480355736485913),(111,14429839474),(112,66496713050082214595928203),(116,67103500542408130997485714),(118,544759510679549847462585991314),(119,76170591614821960536965152),(120,1013428126678753425),(121,390660774542806199975480254115423709274138),(124,123158188458017),(125,1013432524591038578),(126,1008928926708908146),(127,1080949679992610849),(129,8302021228152870928541),(130,68010231782592303374811250),(131,100617059246194),(133,70730351783727463921139850),(134,1013430325701976209),(137,13577312604387052888081),(138,842273747042017394),(139,8302034746099048358041),(144,67103315962367505330610209),(145,1080964527627829306),(146,5132043911673191955881274715119761),(151,68010194893609404044935313),(152,18136064199188913963876374),(154,105563317993505),(155,117269494288334069109948482),(156,968387731620257906),(157,107215269855265),(159,12214755361),(160,83568857112606),(161,14362476560),(162,842273747579035818),(163,453138950417373309717425946650),(164,123158390112289),(165,71939277607844043455742097),(166,12986944724889504055321),(168,7674534665130150518817),(169,986406529787158675),(172,129207045775474),(178,15772344434),(179,12281446446),(185,15237492543926395592746),(187,85772108693537),(188,999917878961709191),(189,1008892088638775326),(190,16980345017),(191,123709890822174),(192,76472601834912368639000690),(193,7158178974345475440754),(194,123155504037921),(196,68010268680582950104072349),(197,1012721393246282214481181491225),(198,968375087236767897),(199,1823976541990764550),(200,1841990940500246534),(202,68010268676079350476972189),(203,1581239),(205,8191327264456335106131),(206,124258908258418),(207,105563586183201),(208,107212853870625),(209,1824012830304206920),(210,8154429267762761384050),(211,1080988169812959347),(212,1837523629186318408),(213,1769969634775760968),(214,8302034751046850683025),(217,1819509227992186914),(218,824254949479309426),(219,23757471843),(220,279805884528870633537433624608),(222,1751918947952836614),(224,18943669318712983088976300106284654626),(225,6125535305539846938154099674529826),(226,14351814606019314769930),(228,8302034751047320739985),(231,777497074727710497187314499610),(234,123158188195873),(236,129203019341938),(238,8670843515787013144710),(241,8781704123664878059658),(244,1098993768202395762),(245,19647221536763092773609498),(249,105565331324985),(250,968391028141899890),(252,13826023471),(253,1017933376915390550),(255,123159128162400),(258,27506087995559712257204246),(261,1013431975439179921),(262,8302021228153206439969),(263,942110),(266,995415927595483293),(267,1080966727188471920),(268,68010047315124624687243378),(269,16443170982),(271,1080969473349779489),(274,8855419053355559501905),(276,968376736503881842),(278,1378164161762451474),(283,12550824050),(285,999919526887243932),(286,102816619585650),(287,100617327632498),(299,124258706972807),(301,968379483471134753),(302,118209782186017),(304,58034195383254618657267743),(305,8855405529915917942896),(306,8634089659020661194866),(307,94905288935630121780789279),(310,1139534413803233425),(320,1008892088638775327),(322,86745039536134485736423450),(325,120410953375858),(327,34155733432787281310384158),(329,94904624852840169098043423),(330,7464223873908349414736343473651746),(331,58639839069354975934070898),(332,15772442838),(333,71939277589829644946309314),(341,67103352918906048070484001),(343,124258102993071),(347,1013428677844271264),(348,7084112724291507142688),(356,123314123386405014953541657),(357,124259243778183),(358,134154512908402),(363,11806740428032691372064),(364,70730351783723065270460587),(365,136129065463146919049809389030130734678022),(367,15772442738),(377,129758144315506),(378,65289927079803932852248712),(380,102816619479190),(386,1468220762355195910),(387,15705333875),(389,13825368142),(391,101167352111155),(394,981901281160478835),(400,118211795902578),(401,120410819158130),(407,109411071762566),(411,118209782341785),(412,118211661160562),(415,1053962164874338334),(418,12685074598),(424,118209849516179),(432,1053962173398212746),(434,8302034753245873905809),(435,12885844032),(436,517249969260297448407461202620828797698114),(438,307042076882487431396084695084),(443,4427691495237410455586),(450,12282355862),(451,12322906976431257542726),(455,963872585039945786),(464,15168323698),(469,842273746773524594),(470,1085484072456282306),(473,9335133493865563725938),(480,1085484072456175761),(481,106394327491067840591265824),(486,8191327264458348617875),(488,594283158208390865837534789776),(490,57491443542417847953778846112267059206),(493,12470512451469814947858),(498,8191336271657335070835),(504,8080637788417044865139),(505,1080993116608577650),(507,56825306493165181198278796),(508,8191345281052122964082),(513,8338910223695779127410),(514,119861331779735),(522,4462667441651496664702395689869452),(523,8191327264457341984921),(529,842274297670066290),(535,842274297670320242),(536,1597554),(538,8338932737294459920518),(541,986406527370879090),(545,123314123386405015691821122),(550,986406526230118514),(564,117657945956491),(570,16107618416),(580,123158188490785),(588,11806208973589243486237),(589,129206173646962),(595,66196547657538609962229900),(601,1753203),(602,121510666289334),(607,1491059),(608,70730351792736862601855090),(609,12987016787981636993041),(610,990912328974811250),(621,8080646800016024371314),(622,139104060407965),(624,1053908289609916491),(628,123160202059872),(631,9003006521148272238706),(632,846779546565034098),(633,927847086018904097),(635,999901933895303246),(637,1139543212648169673),(643,999917329071677587),(644,6899906522572792053874),(645,842273745968218226),(646,124804368777350),(647,6936818045460558168178),(648,8302034738949739716753),(650,67103463630887991607738482),(652,1103501769634365555),(657,139102986150002),(658,8633923006042635354226),(660,57491443542417847953778846112267100186),(661,8191340775807120490610),(662,122060287795286),(664,1621361843598065704),(665,101167352111218),(667,9335137989766931824828),(668,100617059262603),(669,104579868404599722252656671),(670,107212048482320),(671,34155733468823776722993184),(673,105565331021888),(685,869294793908731937),(686,8302030246898272804978),(688,71031845175181499461410955),(689,13429788193594314162220),(691,981896331680506002),(692,8302034753247283249305),(700,15101321294),(703,16980385967),(708,64987289796530653948436616),(717,1008926176184057889),(720,16107880560),(745,1837534626315943990),(747,6899802945829750341772),(752,131955757572208),(753,1020099166546597742856454406176),(762,8855419042361449373723),(772,65289410557456870878118033),(774,1747451633954258978),(778,36574175444396339576037408),(780,3547451),(783,1008919579114192929),(788,9335052420824926757018),(791,3514649),(792,3547417),(796,7674768860558251925640),(797,12885614656),(798,3023135),(803,3547423),(804,1787984030600593442),(807,3187043),(808,3187015),(811,1135030266030170142),(814,8228180197664971964550),(815,3481903),(818,8191349782456284356758),(822,3383611),(823,3416379),(827,3350845),(831,14631485530),(834,3547457),(836,29319845736439718850330655),(837,11677196305),(844,129204361674891),(847,80273610948638),(848,999917328870596743),(850,3481935),(871,80273610948728),(872,657604719695413264),(891,240188176272882659873069162527),(893,10201260056),(896,14898815007),(902,3416445),(905,8634076146574324023435),(907,3383659),(943,8781650096414415962262),(975,29319845686869884500394006),(979,14362542104),(980,71939831023677053624467650),(990,837753097937174585),(992,940910601039015841510602686524),(994,121510599205058),(1004,1753270),(1060,981897980947316763),(1064,104576031409769848825667615),(1078,12483739706),(1081,71939757254718454420955282),(1097,1071978770998051017),(1098,3383583),(1104,10551947470165694996502),(1109,977399330331181209),(1110,11677589535),(1111,10201489432),(1113,72539681625894416395108392),(1116,119311240405195),(1120,954878033860771985),(1124,1071978770998018129),(1125,11806425149669892284448),(1129,1491031),(1130,123158188392481),(1136,102816619405466),(1140,963850593868234838),(1141,3514721),(1142,2892097),(1148,8670992149970295382167),(1149,3383643),(1155,864771402066083904),(1159,14362984526),(1162,122060556427459),(1163,10552217703737335218207),(1164,16913186940),(1166,13825917006),(1169,819735405792378934),(1172,15034138720),(1174,14362820666),(1175,1753118),(1176,123709622239385),(1177,450590),(1178,1490974),(1180,122060220686486),(1182,12886392896),(1183,15033876576),(1189,3383631),(1191,3416411),(1197,12282355882),(1200,15973507238),(1208,3481969),(1211,11585037196439035699226),(1214,1634842402890383392),(1216,12550873242),(1224,1053944579064004651),(1226,8781708647057862475915),(1229,1139544862318485724),(1230,76472749431397803013767362),(1231,117661568983071),(1232,123154966773807),(1234,3481963),(1235,32644945066126123295170586),(1236,16980476124),(1246,14430101706),(1247,8302030249098034733250),(1254,1013429227600052418),(1255,1067475172176052429),(1257,1013431426891710658),(1258,8781650092566124912779),(1266,1013431976446238880),(1269,11806353092076122865689),(1277,999917328870744214),(1286,113259362320415),(1287,264946977058585753522872246294),(1288,8302034753246612430993),(1292,73752592532275843088703636),(1294,869298094524833945),(1297,29319698112917294823981078),(1298,10551803340134145040406),(1300,118211594543254),(1306,37783101309053012942479389),(1321,15704965226),(1325,4612122915974116999197),(1337,1925342),(1338,71939757254709658328088714),(1343,1080994767620866246),(1347,122059751022727),(1350,309519165923766794971811274812),(1351,15089945614032249954338),(1352,12765561280205473407007),(1353,554664240915893805352257896631),(1356,121510599155912),(1360,999917878961135687),(1368,1818831),(1369,1794255),(1370,1974494),(1372,14430109903),(1378,19647258430245742634549270),(1379,118211392790675),(1381,100065759207481),(1383,1080994767621005510),(1391,13577366650333239771216),(1394,34155991687204313848217632),(1396,139104396075228),(1404,132506319511753),(1408,1139532215182966941),(1421,13893165238),(1422,1013428126947156118),(1429,4827792908710909829262290019557514),(1436,14315123796898765725730),(1438,1013431425616593053),(1444,132502896590993),(1453,105562780467247),(1464,19647258443765338347929626),(1468,101167352111254),(1478,14430101654),(1483,13825605679),(1486,927843788289327131),(1488,12987070831177165439005),(1490,113262583087151),(1497,65289410570967669760229511),(1498,837753100084912186),(1502,981868288160776281),(1508,66498483964537087903039633),(1512,1058448728514551943),(1517,1013426478418247825),(1519,1004399485672153223),(1520,8191345281055142944907),(1525,579423948580465087757011222722),(1528,8634040080387332194393),(1530,12765628834750780792858),(1531,130854166061105),(1533,13355929156955920621615),(1538,123159664853081),(1540,1022435325195247754),(1542,15772401839),(1543,114908629901446),(1544,1957934),(1546,1818799),(1550,12987016787981637378080),(1561,101167352135855),(1564,13355924648408021327914),(1569,131956563435695),(1573,15101190319),(1578,8191345281055143190685),(1579,1134990677303369817),(1580,1004415972641783886),(1589,14362239006),(1591,7651278878),(1593,8117288054694580789388),(1602,37782510941182860168790047),(1615,1008919572671488031),(1617,11806425149670160719904),(1635,63171945428472179177283610),(1638,16175055023),(1639,68010268680585698883141777),(1647,963883575726694431),(1656,3732416480631746550397719739105311),(1657,16980476089),(1659,5131929998821941100668092343787657),(1661,8855419025868774957083),(1666,113262181335098),(1667,113262180384815),(1668,856725237389638869256136818714),(1669,549708853132626086393535012953),(1670,113261375586335),(1671,8080601732130087682126),(1679,37783396411922745173434400),(1686,16912924796),(1689,3579078226246335963158),(1701,14631223386),(1702,8301989711203091890223),(1711,122060287959235),(1720,972865490711134344),(1739,1053965470992777249),(1742,95664692748331),(1752,864770298594459679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xda20edc03106d9 0xc416441df8062 0x4e018801283cf 0x3ca0f7c0310885) (w 0xc409b40f38062 0xc601882da826f 0x6c301858100fd 0x1fe10b807e83e3)) (q (w 0x69c06fc0df03e1 0x7c44ca830683e3 0x1fc32e83130b02 0x36c06c821701be) (w 0x133c295407f84c6 0xd60cb803481b3 0x65206dc28102f5 0x65c685417b8996))) (q (q (w 0x7c62678514832b 0x2e320fec5810535 0x16044ea407f80fe 0x1e5c02f87351182) (w 0x17e29c803d0016 0x328c33d866d039d 0x73e00b85c9007a 0x73c15085fd00e5)) (q (w 0x126c3d4814b16b6 0x4241aa800b0b02 0x67c02f8479008a 0x13dc191812d032e) (w 0xa2c29c803d0706 0xeb41c8405f89a2 0x2c268805f0aee 0x1ea02fc32306aa)))) (q (q (q (w 0x224a039c3550016 0x1ee26883550b02 0xb3411585c901dd 0x5c1bc83010826) (w 0x274c2c089bd0722 0x3a40cf807b133a 0x13dc039812d00be 0x2400584d10706)) (q (w 0x26202fc19706aa 0x1212039c05f06aa 0x13440998355007e 0x2c02f807307e2) (w 0x17c4de87d880bf 0x133c48c405f86aa 0x1ee145848280e7 0x246204cc06d09ed))) (q (q (w 0x5140eb81bb00de 0x262037c23d1076 0x1bc01e89190036 0x143c134406f8f3a) (w 0x1b6204cc23d0846 0x72c2ab85310346 0x22b2077c5910b1e 0x1804259802103c6)) (q (w 0xc2bc84cb0992 0x4ce265892f037e 0x65c0a2cba502cd 0x59a0e5c4cd0297) (w 0x337c63541cf80da 0x75e26584cd0b9a 0x7c5e883070a4d 0x75c01e82f9037e))))) (q (q (q (q (w 0x7e0df81330c02 0x18c3c5833f0a81 0x19ec44a871702be 0x1014281816105a6) (w 0x86c08482cd09de 0x2f7c103834511c2 0x8f40e584cd0162 0xeac06980bb0042)) (q (w 0x14140df842f04e2 0x73426584c90806 0x7c07d8133022a 0x8408a81e1032e) (w 0xc0cb801f01f6 0x1d5200fc1330992 0x5d40b6886b0a22 0x1e5c41880ff043e))) (q (q (w 0x2dc1fb40639026 0xa842e384f08163 0x57c4f581090bea 0x18ac31788950d06) (w 0x65c409846b02de 0x211c03f85e081a7 0xf423585f500da 0x1fe3cb811f0246)) (q (w 0x1fe03f80df0b41 0x71c247848d1165 0x1b0416984e303da 0x2b1419288950cf6) (w 0x3ac03f8a2302be 0x11543cb816f01a6 0x16a03fc1971026 0x4dc0d581bd0d56)))) (q (q (q (w 0x1e0a02dc48d091e 0x2062069c7eb02ea 0x3a075c79d02ea 0x15ec53a40ff8862) (w 0x173c3ea82af03ca 0x3c17682eb0a1a 0xbb44de40ff81fe 0x14242e688e903f2)) (q (w 0xbac157803d01fe 0x672091c50d001e 0x372099c2ef046e 0x67649c8d5f08ba) (w 0x3c07f85cf0265 0x3fe09189230a1a 0x8ea00dc01b0339 0x3f2091c915095a))) (q (q (w 0x132c26984cf041e 0x307419383768267 0x67633d86c105a6 0x6fe0dd84350709) (w 0x14da0e3c6991811 0x6fa0e5c2c71602 0x71c5bc41bf8596 0x134c07e81bb060e)) (q (w 0x3f20e3c4cb099e 0x134c26584cf0616 0x1ac08c819083af 0x79608c81bc83c3) (w 0x72c0f6c30715f1 0x133c26980fd15d2 0x171c41b87790996 0x132c26784d301fa)))))) (q (q (q (q (q (w 0x134c07e85c71112 0x220a0e5c4cb099e 0x133c26980fd0b8e 0x122c24981cb0996) (w 0xf5203bc4e300ee 0x57c03580bd00b6 0x124424981ca80b7 0x44429442018916)) (q (w 0x2c0427d81ec8423 0x1de441b88890396 0x133c26980fd0b8e 0x23843ff41cb8996) (w 0x14a40f6c109023e 0x1eb410082110ef2 0x3f42e381d70266 0x80626584cf09a6))) (q (q (w 0x4cc08488e10be9 0xe6c02d4217899e 0x16c10b8cfa80b7 0x191c47d82010f56) (w 0xe6c03b86cd0d82 0x132c26784d301fa 0xf202dc1d70266 0x80605d8077870a)) (q (w 0x191c0af821780da 0x4ca10dc4e70d9a 0x134c07e85c703da 0x86c0f6c4cb099e) (w 0x1de210fc1d70266 0x75c2e3821b0222 0x133c26980fd0266 0x16e02d821f0996)))) (q (q (q (w 0x12c13881c7037d 0x1804036803d0376 0x65c02484d30266 0x75c60e86cd0996) (w 0x76c2c7405b80b6 0x44635486f9070e 0xb4c07288a10565 0x444342864705a2)) (q (w 0x164431e815e81cb 0x14c0c885310232 0xc1407281af0362 0x6ac32886770dae) (w 0x124c247813703ce 0xe74229844f0922 0xa52029c06b00ce 0xb4416982790f5a))) (q (q (w 0x1b34363868512e2 0xe74229805309ca 0x1804036803d17ee 0x8ac04a40538b8e) (w 0xb4c13880e71866 0x19ec0dd8203040e 0x57c1ec8641112a 0x19c01e8031037a)) (q (w 0x114c09b848f00da 0xc408e81e48063 0x18040358453026e 0x4cc0eb81970092) (w 0x132c26784d301fa 0x3f42e387ad00b6 0xc626584cf09a6 0x14a410881ed0ef1))))) (q (q (q (q (w 0x75c02d84530b8e 0x133c26980fd0266 0x139436088fb0996 0x3f42e387ad0062) (w 0xc626584cf09a6 0x33cc1a881dd1769 0x72c2b280f30a9e 0x180441b887d18ae)) (q (w 0x134c07e85c701c6 0x132c0cb8049099e 0x168c19e81df1106 0x11bc5fa84710022) (w 0x18fc4a7870d07aa 0x79c1cb85c70316 0x14c01884d90732 0x114c20c81970092))) (q (q (w 0x4cc0eb805b089e 0x132c26784d301fa 0x12611187388023 0x4cc008811d03c1) (w 0x75c018839903ce 0x3f42e387ad00b6 0x12fc26584cf09a6 0x132c26784d301fa)) (q (w 0x134c07e85c710ca 0x21da008c4cb099e 0x134c07e80110b8e 0x1faa008c4cb099e) (w 0x8a018c80b023e 0x14e06b84cb070a 0x133c26988af01f9 0x12fc02980110996)))) (q (q (q (w 0x132c26984cf01fa 0x3f42e3886e8023 0x14e26584cf09a6 0x65c09f40118022) (w 0x3540128d7080b7 0x2562e381d480d7 0x2540cb85cf0ab5 0x132c26784d301fa)) (q (w 0x172c0ea40e58022 0x1d5c0b7879a81cf 0x4462e5805c81e7 0x3e4079c0f3032e) (w 0x4402980e50996 0x93c12182cc8023 0xe601c875080a7 0x1ca2072c0111829))) (q (q (w 0x24e208cc78902d6 0x3c4003800d01ba 0x4427481970022 0x58c042411d81e6) (w 0x5fc5084133832e 0x1e24008845b139a 0x13f40e4817e82bf 0x36c099801102be)) (q (w 0x474079803902c2 0x4640bd8b9681b7 0x6140bb80f30072 0xe6072803d01b6) (w 0x36e59e83e50ab9 0x13f4251850102f6 0x11746af801108ba 0x7408240e58022))))))) (q (q (q (q (q (q (w 0x4422e850109fa 0xe407281a100b6 0x173c10c405b82c2 0x58401c845d00b6) (w 0x287202dc19700ba 0xe61608039050e 0xe40b481970109 0xe602d801109d2)) (q (w 0xe40cb893300b9 0x2e34016801c8073 0x117c06a8bb2805b 0x39619c81e880b7) (w 0x440a8850111a9 0x2cf2079c03902c2 0x3e409a8503004e 0x1c01c816101e6))) (q (q (w 0x58400882aa804f 0x53c02d40f38072 0x16e0038503167a 0x3cc02d806b11a9) (w 0x9e01c8161004e 0x4401385010911 0x1fda013c03902c2 0x9431c405b81a6)) (q (w 0x1174455848911aa 0x9c003803902c2 0x1ae0788134804f 0x9c07c80d38126) (w 0x13f2013c0070072 0x235400c845d167a 0xe40b08011026a 0x3ce0138335000e)))) (q (q (q (w 0x9407c80f10125 0x96003803901e6 0x3ce003803901a5 0x3cc06a845d1ae1) (w 0x3e2012c02502c2 0x9401c801102f2 0x58409e8c7281e7 0x1f14001837d0912)) (q (w 0x3cc4558005004e 0xe401280f9000e 0x4662e384c4820b 0x22e40ea87c5020a) (w 0x1c07c80f308b2 0xaec0128039004e 0x41601c80250912 0x10fc18a80990221))) (q (q (w 0x3540028c550632 0x116400888b903aa 0x1f14082815d01ee 0x1c455837d02c2) (w 0x3e40798489004e 0x25a002c039004a 0xdf408280050232 0x116445581d51172)) (q (w 0x3e424480f30f8a 0xc0038027004a 0x1202002c03902c2 0x9600883e70252) (w 0x440128be10149 0x9601c8489000a 0x17c09680950349 0xe42448005014a))))) (q (q (q (q (w 0x22ac3044027804a 0x3406880af042a 0x3e401284ab004e 0x9601c88d50912) (w 0x382013c0eb10e1 0x11dc21b4097816e 0xac03e8329012e 0xd3c25388ab0602)) (q (w 0x3e40b0801100a2 0xbb401c88d50912 0x8540158588812f 0x9140ab40998956) (w 0x2bc1f380a70132 0x140b08097014a 0xe446a848901f2 0x4a4052409785da))) (q (q (w 0x12240128097025a 0x26a012c0050072 0x5b4368806908ba 0x44483869f02e2) (w 0x15a204bc0050072 0x9400884a302c2 0xe404b800b00d6 0x2c086406b804a)) (q (w 0x25e01c80930032 0x1ac04b82610d3d 0x1ae01280050072 0x25e00680390419) (w 0x3c427e845d0269 0x1ac00680970946 0xe40b08011004a 0xbe017807c804b)))) (q (q (q (w 0x1ae0c480db09f9 0xada04bc011139a 0x2d2401e409982c2 0x29e00580f08137) (w 0x3560cf825d027d 0x35206dc039014e 0xf3400740eb8072 0x140088bdb139a)) (q (w 0x11746af40f3877e 0xe400880f30276 0x3c4006801a81e7 0x36c07580f3000a) (w 0x36c079805d0b9e 0x58460782f48037 0x241a06dc45d000a 0x3ce34f86d102e2))) (q (q (w 0x1174012816100d5 0x1406d80f30016 0x6c00881350032 0x195c236401b8072) (w 0xd04351894f10a2 0x2d418a406b870e 0x2d617f837906fa 0x1ac6cb809502c9)) (q (w 0x166c02d83970bce 0x6c181861f004a 0xf2a035c3d30072 0xc5428c82ff1336) (w 0xbd40518cf681ef 0x3de07b8164820b 0x1a8c4a782c70075 0x3dc6cb83870682)))))) (q (q (q (q (q (w 0x2c0408280a500a2 0xf4c212806b004e 0x2354244839702c2 0xc0c30f80250b36) (w 0x3e4194800505d6 0x17aa01dc0390036 0x18c2aa8adf0baa 0x148c0ea8027054e)) (q (w 0x252c2e3870d0dde 0x12241cb83870d46 0x187c012859b00b6 0x11641e086650606) (w 0x10e40ea82eb11aa 0x3e406b80110076 0x59201dc0390036 0x75401d8d970b8e))) (q (q (w 0x39a01dc0390036 0x28c18a406b8072 0x4440ea40b5816a 0x6c01c803b01cf) (w 0x3de008843e8077 0x195c08f89a700ed 0x365c1a08555151a 0x9c1e9859b02ca)) (q (w 0x18c035805d0072 0xe40088027054e 0x58407b80b509ba 0x23541e087c50912) (w 0x3e4455837b08b2 0x35c08840278072 0x187c02d8025004e 0x6c07c81d50076)))) (q (q (q (w 0xc8421b40278072 0x4420b405d8022 0x9c07c80e700c7 0xec01c801b0292) (w 0x5540518438804f 0x182403a830106f2 0x3440b0801105ea 0x73c2a1403b815e)) (q (w 0x1ac12980e480d7 0x55401387850c3e 0x22ac1be87c502ba 0x3e405781610292) (w 0xec01c801b0912 0x52446a848901f2 0xd9a01dc0390036 0x2dc076406b8072))) (q (q (w 0x1d624480f902c2 0xa4449e81d102cd 0x365c68486bd0c32 0x2a4c49e40b587e6) (w 0x1d415080b507a6 0xc402d801100d6 0x9c1e08785004a 0x1f1422f88d50076)) (q (w 0xe400d814901f2 0x59c30c8976816b 0x365c1c3893d0d52 0x16c03a82f30542) (w 0x1e14018861f0b36 0xdec05a830306ce 0xe5c45c88ab0f8a 0x9c0a4802501f2))))) (q (q (q (q (w 0x1d601c801b0076 0xc5421c80d70a85 0x2d601c80250022 0x253c684819b1279) (w 0xbcc6cb83870d46 0xc041b8837b016a 0xe5c00883030652 0xc430f859b01f2)) (q (w 0x5240138785004a 0x1d401c801b0076 0x18c013893c8077 0x1d401c801b01f2) (w 0x35c49e403b8076 0x9c01d806b03ea 0x6e01c801b01f2 0x23541d788ab0039))) (q (q (w 0xe400d814901f2 0x3cc0058116804f 0xee409a801901b6 0xe4008801b004e) (w 0x9e04c801b800a 0xba01dc0ad102d 0xbe22d89cd00aa 0x2f22031c13b01a5)) (q (w 0x141c21c83010146 0x1ae00880d1015e 0xfc03ac0950001 0xe459e830106e6) (w 0x44283800d004a 0x28e22f86088133 0x269c01e81b50221 0xd841a083810aa6)))) (q (q (q (w 0x42400481d91b2e 0x7542e3861f0b36 0x117456382a100b6 0x154035815502ba) (w 0x58405183010132 0x3400d80250072 0x2bc008850701a2 0x2c7419782f480d7)) (q (w 0x58403588d508ba 0x96c06880050072 0x1d2035c03901a2 0xe40138025003a) (w 0x2e4046810080eb 0x4406b8439062a 0x9c244802502c2 0x4fc03a803900d6))) (q (q (w 0x17650c805c811b 0x15ac4d382230079 0xc041c080998aa6 0x94c125810100ba) (w 0xac6cb82c70682 0xa8403e80810936 0x11c0768109008a 0x14b400d816102aa)) (q (w 0x166c02d80110832 0x14400e861f004a 0x1224002806b014a 0x1d401c802711aa) (w 0x9c24480b7011a 0x58420a402b8072 0x25202ec8d50912 0xfc000803908ba)))))))) (q (q (q (q (q (q (q (w 0x117c00d805d1532 0x2940288149004a 0x2354244800500d6 0xfe01c802b08ba) (w 0x4241c083410131 0x59407080471b2e 0x1224028859b0002 0x171c01c861f11aa)) (q (w 0x1f404080f5058e 0x14401f82a103fa 0x524052830103aa 0x117c24488d500b6) (w 0x1ac015845d08b2 0x1401c81610022 0x9a000c01b004a 0x4ec0498135005e))) (q (q (w 0x58400d800101f2 0x175a000c0050072 0x1224095801b816e 0x584000803901f2) (w 0x294093801a804b 0x40028161004a 0x6e01c848901f2 0x182418082350165)) (q (w 0x22ac09380d1015e 0x6c0288055014a 0x3e424488d50292 0x6e00080050072) (w 0x14b40b08507199d 0x9622e80110832 0x9434f81ad04c1 0xe400884190a5a)))) (q (q (q (w 0x9600d845d000a 0x6407980db0a01 0x584008845d004a 0x18c00d80050072) (w 0x34a002c01b0072 0x14005801b01c6 0x29c00240258072 0x9e01c80d50036)) (q (w 0x9c3c28db109e5 0x9c00c81890072 0x44012806908ba 0x2c00d803902c2) (w 0x40c04b4019800a 0x117428089e501d6 0xe40b080110242 0x14005801b0002))) (q (q (w 0x443af40018032 0x2a1c18b8b2a800b 0x65c15c40038006 0x6e0088c048033) (w 0x2fc2012c0110965 0xb3c14c867b02e6 0xa5c13e81cd0542 0x141407d8809022a)) (q (w 0x7ec41e8197003e 0x1f6442d8017109e 0x10c426684c90022 0x812013c01b004a) (w 0xe3c20d802109c2 0x212c0a080250022 0x6c2648865099a 0xa400c88888057))))) (q (q (q (q (w 0xa24264844b10ca 0x504061802b11a6 0x6600d80270896 0x6600c80110f4d) (w 0xec00dc19711a5 0x4400c804f0896 0x4437d804e804f 0x4a00cc0270032)) (q (w 0x46c34286470c62 0x4e0a68a230d9a 0x142a013c2bf052d 0x1db469980bb0302) (w 0xa64047885d004e 0x6407e878d00ae 0x5c42781fb1042 0x148a015c0250022))) (q (q (w 0x1a243bc89190916 0x19fc4968d33190a 0x9400c80110b92 0x24ba017c02b0186) (w 0x9c3bc40398022 0x19fc15c8d3300de 0xbc414481970b92 0x30c01780570806)) (q (w 0x6400880fd0072 0x122013c02b004a 0x9c40098203073e 0x21dc30081bb0a66) (w 0x1ffc0cb88170f5a 0x4442d80190186 0x134442588ad0027 0x12b4291402b8f36)))) (q (q (q (w 0xac441839d019e 0x134442580250032 0x23b416b402b804e 0xf40098883183a) (w 0xac03982a700da 0x205c01280190ffe 0x1e6c268884b032e 0x11f40294013804e)) (q (w 0x22b411e8c331302 0x94425879b0026 0x5f2009c02709a2 0x12c36684e30916) (w 0x6430081bb1866 0x1e340cb8809115a 0x8f4268846b18b2 0x1db2015c011002e))) (q (q (w 0xac0398a5b009a 0x202413e80270032 0x4400b8013032e 0x4e00985c9004a) (w 0x4c00cc0111251 0xd40c380188027 0x4e00887d90026 0x4c26480250041)) (q (w 0xa844be8c388033 0x45414b8505039a 0x9f42e381fb04ca 0x21540cb801f1012) (w 0x5c410884f107a 0x4402787d910b6 0x1734013c4cd0992 0xda015c0130032)))))) (q (q (q (q (q (w 0x1b4678803d040e 0x60c3ff402f854e 0x22244328431005e 0x1c415c402f8fce) (w 0x1f9c00f802f04e2 0xa444484c910ca 0x1e6c06184cd1096 0xec2e88265102e)) (q (w 0x4c00c80270056 0x4c00c80270036 0x4c00c80270b92 0x1e2009c0110f4e) (w 0x443ec40198022 0x9408380128037 0x444698016804f 0x8c013801a8053))) (q (q (w 0x9c01440138026 0x44266899e8037 0x24bc00d803d0026 0xbc40c1401b8022) (w 0x1324008801f0806 0x443ec80250026 0x9400980fb0036 0x4e66680118032)) (q (w 0x22b200cc0111819 0x44380401b8026 0x8e0088ab4803f 0xc3a012c0bb028d) (w 0x19bc038826704e2 0xa9c01288a10c7e 0x59400b4025823e 0x4453940278196)))) (q (q (q (w 0xae00f830a8053 0xbe00882d912b5 0xd602c80871589 0xc1a017c313005d) (w 0xc2c4568c430032 0x29cc09240198046 0xf4201bc0110326 0x23e45c640398022)) (q (w 0x8c25981a7060e 0x245c1c2403f8056 0x11e169867b112a 0x12fa024c0111561) (w 0x144401d403f807e 0x13605480168077 0x1fa029c06d00ed 0x218c3aa827d042e))) (q (q (w 0x8c441847510d6 0x15406b805280ab 0x8c42384750b42 0x942bf888480a7) (w 0x14c23a806d007a 0x8c42387fd10c6 0x12e02586cc80a7 0xf402ac0111829)) (q (w 0x1fdc1ce861500af 0x164202cc7f10ffe 0x174a02dc39d033a 0xa8c02d8a8f03de) (w 0x123c4b8867b05ae 0x1e7c5118643112a 0xe7408f82591142 0x1eb4425886f042e))))) (q (q (q (q (w 0x81c023405b90ee 0x35c3a5820304fa 0x1761c281bb0b06 0x138c0d9848d0345) (w 0xe8c1d285df04f6 0x17401e86151196 0x19ec36082d70546 0x199a02ec7a51086)) (q (w 0xa4c045822d031e 0x21141c2803d00ca 0x228400a80bb02ca 0x210402e88950cda) (w 0x172400b801f0f4a 0x16612c805900b6 0x1b3c439833d0ac1 0xe841e98339040a))) (q (q (w 0x16e2c182df02b2 0x21f44288aa1070d 0x253c352808500b6 0x18fc32184930882) (w 0x24fc450879f1446 0x44436811f0fb2 0xe1c18f8c1c80b7 0x1ae447d86a50d82)) (q (w 0x4dc35983db10a2 0x123403381c50322 0x31443e83410dee 0xf402d80270192) (w 0x1eb43f38a0d00da 0x24fc1ce88d310ee 0x6a2013c86d123a 0x11442f1805b951e)))) (q (q (q (w 0x288c44a848d091e 0x17608f88a10f3e 0x177c228805b15c9 0x1bdc247848d0bb6) (w 0x14ec21f405b873a 0x14fc360830311f6 0x1f841a0805b183a 0x1e8402e80bb02ca)) (q (w 0xe7401385cb0fbe 0x24fc48e87d910da 0x3072013c01100b2 0x1d3c5de827d0096) (w 0x6ec2c1833710ca 0x352c1128615007a 0x20fc432885f0cfe 0x14c01f8023004e))) (q (q (w 0x9c40c687bc804f 0x1c8c07880348097 0x1fbc2bf804b00c2 0x341201acd05004e) (w 0x24b401a80bb070a 0x21c078873a806b 0x258448c82d700c2 0x160c0dd80250afe)) (q (w 0x22b401a802700a6 0x2282012c8950cf6 0xd4012806d0402 0x3054345872a804b) (w 0xa9c04e884d006e 0xd6008881d0542 0xa4405d81d100ed 0x19ec44a866d1142))))))) (q (q (q (q (q (q (w 0x2124422803505ae 0x14c01180250fe2 0x9601f80270042 0x155410182070105) (w 0x6ec2bf8867054e 0x218443287f50b06 0x9441f88ad0042 0x9601f802700a6)) (q (w 0x3c40f984990ef1 0xa1433d8d2d04da 0x1f9c41b87d9112a 0x6640fa812e806b) (w 0x22843ab80bb1262 0x1f9c50680350182 0xd608f87d9106e 0x1254565826d1a59))) (q (q (w 0xa9408f8a0f158a 0x2a441fd80888097 0x64447d86b310a2 0x2fc220867b03a6) (w 0x13e424c81eb017a 0x9b45ed81f30e86 0x1f5408f83410766 0x4406687610f42)) (q (w 0x16451a87e880b3 0x33439087610096 0x18401a85cb0faa 0x234c25a886d0682) (w 0x945298d4b123a 0x8c02980270042 0x2ec0024025807e 0x110455c83971446)))) (q (q (q (w 0x1684435801d0626 0x1852002c5810bea 0xbc013c03d1192 0x741898acf05be) (w 0x16043ff87f7125a 0x111407740358022 0x8741d384c3008e 0x2254360864312e2)) (q (w 0x11a2023c689091a 0x78c02280410162 0x11c39c895b070a 0x16040dd802f002e) (w 0x1de4150887d10ee 0x225433d82d7054a 0x84c0e188ca8083 0xa8c020803d1322))) (q (q (w 0x225432f867b05ae 0x1eb443b82590c86 0xe9429781b88083 0x6f415181370c1a) (w 0x31c109806516e2 0xf44c8841d0d12 0x545c68385002e 0x21bc02080a10176)) (q (w 0xd408f88770f5a 0x8c01f8025000a 0x56c3b840158052 0xa8415285670086) (w 0x10445b889bd0216 0x268443488c103a2 0xbc410986150f8a 0x2ae4567803d072e))))) (q (q (q (q (w 0x741898139005e 0xa400a85c9002e 0x8c0028035023e 0x440128581007e) (w 0x5605485a0800b 0x1ce201ac0a91259 0x1de401b8c4b0d16 0xa8415382a51112)) (q (w 0xe144c84037906e 0x2284020c2910176 0xb5c33d88950cda 0x13201bc11f006e) (w 0x5401a80370b92 0xfc01180050042 0x440134005804a 0x54054885e802b))) (q (q (w 0xc4c56782df005e 0x2194431867f003a 0x160401f8023000a 0x2406e4005804a) (w 0xc5c6802d0216 0xe2001c0110b02 0x2c6c2c080031636 0xb7c05487d9003a)) (q (w 0x1f6458d801d159e 0x942c0803f0046 0x73c49e4003800a 0x2032002c003100e) (w 0x2a45c68393198e 0x160400e83130882 0x205c01880910022 0xea001c0050006)))) (q (q (q (w 0x17244948143106e 0x5d40cf8001009e 0x27a002c01102e2 0x1140288469068a) (w 0x160c0f1895b070a 0xfc00240098376 0x2445640058006 0x13c002863a802b)) (q (w 0x2892001c0030002 0x19ec44a866d0082 0x1ffc08782a505ae 0x1b3c0a984b2800b) (w 0xc02f830704ae 0x3a00ec4bf0052 0x8612b805f02a6 0x7601585c70039))) (q (q (w 0x960088c151a19 0xa2c0108c091451 0x2acc001402180be 0x78a012c025004f) (w 0x160c0dd895b0876 0xa44968d07007a 0x3672016c003003a 0x2e7404e81310026)) (q (w 0xb4014801b108a 0xd8c2b18bfa805f 0x22ac3738ba1036e 0x19244d288eb0c9e) (w 0x19cc1048b390e96 0x2dc413d827d0ce2 0xf40e881eb0522 0x21143b5809d028e)))))) (q (q (q (q (q (w 0x42400d88430f4a 0x2ec06c844d032a 0x94014823b005e 0xc1458587005a) (w 0xe8200dc011003a 0x441fc87130a1a 0x122c68f884c805f 0x1b4687807b0c52)) (q (w 0x9400d8013007a 0xc14586a1005a 0x7fa00dc011003a 0x94048801b0026) (w 0x7441098b708027 0x21145ce809d108e 0x1c4c007401b80da 0x4414584ad07f2))) (q (q (w 0x48c14586a10036 0x15401e80910022 0x2132007c0290006 0x1c3403687c1054e) (w 0x27ec06b83c30d86 0x6c017848b042a 0x172400b828b0d42 0x3c2188055007a)) (q (w 0x9400e80030052 0x3e0088013005a 0x3e0078c9f00ad 0x23540ba800903fd) (w 0x3c0b080010912 0x172c01940098052 0x3c00487d8801f 0x24012801d0006)))) (q (q (q (w 0xc00787d88013 0x22007c025003a 0x4e0a28009804e 0x10c400980210121) (w 0x2440b8003003a 0x26a2004c009127a 0x10c41458beb139e 0xf44cf80110942)) (q (w 0x64004802900aa 0x26fc26d40138006 0x9aa00dc49d093e 0x8fc07281f1049e) (w 0xbc1d080e91812 0x1a8400d807b0e26 0x6e00884310516 0x44c0a181930029))) (q (q (w 0x15543bc868112e2 0xa9c43e800505ae 0x24b42d089190b92 0x4c00d8017121e) (w 0x6400480290046 0x13fa002c1450006 0xf400881611a9a 0x67c25184c100aa)) (q (w 0x2400280190862 0x12400880290006 0x7c48e4003801e 0x2ac4004c197000b) (w 0xbac53f400f8022 0x24ca009c2f105ee 0x3c0cb8781001e 0x560088394801f))))) (q (q (q (q (w 0x82a00bc01106c9 0x4427b40198022 0x6e0fb85248023 0x7600780031265) (w 0x1e02010c001125d 0x52c00e800f0006 0xa3c02b40258092 0x1e2c3cb8791073a)) (q (w 0x12400780250006 0x640bf8016804b 0xa940e040178f12 0x5c07880ab0eb6) (w 0x84c6378b970efa 0x1e5c3c187850b8e 0x12400e879b125e 0x15c0078003004a))) (q (q (w 0x3c0018788802f 0x3c0018021002e 0x3e15e80038046 0xa00bc2290005) (w 0x440014019852e 0x6e00d80028023 0x15a001c06f0005 0xac107401d974a)) (q (w 0x7c00840218092 0x1449a40118042 0x6a00fc011000b 0x3e02b8021001e) (w 0xac400b80190eb5 0x15543cd80830542 0x443ca800f0006 0x8c06f801d0426)))) (q (q (q (w 0x1401080570002 0x7c49740018052 0x24000c0490002 0x1240008197126a) (w 0x2001c0070003 0x2c000400585d6 0x260068000800f 0x3fa005c2ed0001)) (q (w 0x1e00380030012 0x4a004c1f90001 0x2600480011822 0x1840fc809b0a79) (w 0x1c004881d0f12 0x52000c0030002 0x2c00280010b02 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h79 h90 h95 h115 h124 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1179 u71 71) u95 95),(R u34 Z2132 34),(R u127 Z3260 127)⟩,⟨⟨(R Z403 u71 71),Z4162,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u90 Z1421 90),Z2324,Z3617⟩,⟨Z614,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2486 u128 128),Z3857⟩,⟨Z793,Z1955,(R u127 (R u115 Z2849 115) 127),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R u59 Z2186 59),Z3384⟩,⟨(R u65 Z449 65),Z1500,Z2358,Z3680⟩,⟨Z637,(R u34 Z1802 34),(R (R u115 Z2641 115) u123 123),Z3901⟩,⟨(R Z825 u79 79),Z2021,(R u59 Z2914 59),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4105,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,Z2223,Z3463⟩,⟨Z518,(R u90 Z1538 90),Z2378,Z3758⟩,⟨Z694,Z1866,(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R (R Z964 u81 81) u84 84),Z2053,(R u90 Z2998 90),Z4025⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4128,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1362 u31 31),Z2262,Z3542⟩,⟨(R Z564 u79 79),Z1659,(R (R Z2456 u47 47) u64 64),Z3806⟩,⟨Z777,Z1904,Z2778,Z3944⟩,⟨(R (R Z1072 u81 81) u86 86),Z2094,Z3085,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,(R u98 Z2151 98),Z3319⟩,⟨⟨(R u1 Z415 1),(R Z4167 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1447,(R Z2328 u125 125),Z3632⟩,⟨Z618,(R u115 Z1778 115),(R u115 Z2525 115),Z3868⟩,⟨Z797,Z1985,Z2871,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,(R (R Z1231 u84 84) u86 86),Z2201,Z3427⟩,⟨Z459,Z1509,Z2363,Z3688⟩,⟨Z651,(R u98 Z1826 98),Z2647,Z3905⟩,⟨(R u18 (R u1 Z836 1) 18),Z2034,Z2948,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 (R u82 Z1323 82) 90),Z2230,Z3488⟩,⟨Z529,Z1606,(R u127 Z2411 127),Z3762⟩,⟨Z702,Z1881,Z2736,Z3927⟩,⟨(R u18 Z983 18),Z2057,(R u63 (R u59 Z3024 59) 63),Z4031⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4136,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1390 u95 95) u123 123),(R Z2275 u124 124),Z3572⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),(R Z2461 u64 64),Z3816⟩,⟨Z781,(R u34 Z1917 34),Z2793,Z3948⟩,⟨(R u18 Z1081 18),Z2106,(R (R Z3198 u61 61) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1190,(R u98 Z2158 98),Z3327⟩,⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),Z2332,Z3639⟩,⟨Z622,(R u115 Z1782 115),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨Z817,(R Z2008 u71 71),(R (R Z2884 u55 55) u64 64),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z194,Z4096,Z194,Z194⟩,(R u90 Z1264 90),Z2209,Z3439⟩,⟨(R u90 Z488 90),Z1516,Z2368,Z3704⟩,⟨Z663,(R u98 Z1836 98),(R Z2671 u51 51),Z3909⟩,⟨(R u18 Z890 18),Z2042,(R (R Z2961 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,(R u90 (R u82 Z1331 82) 90),Z2240,Z3495⟩,⟨Z542,(R (R Z1630 u31 31) u64 64),(R u127 Z2422 127),Z3767⟩,⟨Z717,Z1888,(R Z2752 u125 125),Z3931⟩,⟨Z1038,Z2063,(R u63 (R u59 Z3037 59) 63),Z4035⟩⟩,⟨⟨⟨Z353,Z4140,Z353,Z353⟩,Z1394,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z597,(R u98 (R u65 Z1695 65) 98),Z2466,Z3827⟩,⟨Z785,(R u98 Z1932 98),(R (R Z2805 u86 86) u114 114),Z3952⟩,⟨(R u18 Z1089 18),Z2114,Z3220,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,Z2170,Z3339⟩,⟨(R u65 Z441 65),(R (R Z1495 u95 95) u125 125),Z2343,Z3649⟩,⟨Z631,(R u115 Z1792 115),(R u115 Z2630 115),Z3895⟩,⟨Z821,Z2013,(R Z2907 u128 128),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4101,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u90 Z1271 90),(R Z2219 u123 123),Z3456⟩,⟨Z498,Z1530,Z2374,Z3738⟩,⟨(R Z667 u79 79),(R u98 Z1840 98),Z2710,(R Z3916 u124 124)⟩,⟨Z960,Z2046,Z2966,Z4021⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4121,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1341,Z2253,Z3525⟩,⟨Z554,(R (R Z1654 u95 95) u128 128),Z2446,Z3799⟩,⟨Z721,Z1898,Z2757,Z3939⟩,⟨Z1064,Z2083,(R u59 Z3075 59),Z4039⟩⟩,⟨⟨⟨Z396,Z4151,Z396,Z396⟩,Z1411,Z2309,Z3613⟩,⟨Z610,(R u98 Z1732 98),(R Z2482 u128 128),Z3832⟩,⟨Z789,(R u98 Z1942 98),(R u127 Z2841 127),(R Z3959 u124 124)⟩,⟨(R u7 Z1132 7),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4065,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1180 u71 71) u95 95),(R u34 Z2137 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z406,(R Z4163 u124 124),Z406,Z406⟩,(R u90 Z1423 90),(R Z2325 u125 125),Z3618⟩,⟨Z615,Z1746,(R Z2487 u128 128),Z3860⟩,⟨Z794,Z1958,(R u127 (R u115 Z2850 115) 127),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4083,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1218,Z2197,Z3405⟩,⟨(R u65 Z450 65),Z1502,Z2359,Z3682⟩,⟨Z638,(R u34 Z1810 34),(R (R u115 Z2642 115) u123 123),Z3902⟩,⟨(R Z827 u79 79),Z2025,(R u59 Z2915 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 (R u82 Z1316 82) 90),Z2224,Z3464⟩,⟨Z519,(R u90 Z1539 90),Z2379,Z3759⟩,⟨Z695,Z1867,Z2730,Z3923⟩,⟨(R u18 Z972 18),Z2054,(R u90 Z3001 90),Z4026⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4129,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1370,Z2267,Z3543⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R (R Z2458 u47 47) u64 64),Z3808⟩,⟨Z778,Z1905,Z2779,Z3945⟩,⟨(R (R Z1074 u81 81) u86 86),Z2096,Z3091,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4069,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1186,(R u98 Z2152 98),Z3321⟩,⟨(R u1 Z420 1),Z1455,Z2329,Z3633⟩,⟨Z619,Z1779,(R (R Z2539 u81 81) u114 114),Z3873⟩,⟨Z814,Z2005,(R (R Z2880 u55 55) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,Z1235,Z2203,Z3432⟩,⟨(R (R Z483 u2 2) u26 26),Z1510,Z2364,Z3690⟩,⟨Z652,(R u98 Z1827 98),Z2664,Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z2039,Z2958,Z4009⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4112 u124 124),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u90 (R u82 Z1325 82) 90),Z2233,Z3489⟩,⟨Z531,Z1620,(R u127 Z2414 127),Z3763⟩,⟨Z706,Z1882,(R Z2747 u125 125),Z3928⟩,⟨(R u18 Z985 18),Z2058,(R u63 (R u59 Z3025 59) 63),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4137,(R u7 Z318 7),(R u7 Z318 7)⟩,(R Z1391 u123 123),Z2276,Z3582⟩,⟨Z590,(R u98 (R u65 Z1689 65) 98),Z2462,Z3817⟩,⟨Z782,(R u34 Z1918 34),(R (R Z2801 u86 86) u114 114),Z3949⟩,⟨(R u18 Z1083 18),Z2109,(R (R Z3199 u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R u98 Z2160 98),Z3328⟩,⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),Z2333,Z3641⟩,⟨Z624,(R u115 Z1789 115),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z818,(R Z2009 u71 71),Z2898,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4098,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u90 Z1265 90),Z2211,Z3445⟩,⟨Z489,(R Z1525 u26 26),Z2369,Z3706⟩,⟨Z664,(R u98 Z1837 98),(R u115 Z2679 115),Z3913⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2043,(R Z2962 u123 123),Z4018⟩⟩,⟨⟨⟨Z282,Z4116,Z282,Z282⟩,(R u90 (R u82 Z1332 82) 90),Z2241,Z3496⟩,⟨Z546,(R (R Z1631 u31 31) u64 64),(R u127 Z2425 127),Z3773⟩,⟨Z718,Z1892,Z2753,Z3935⟩,⟨Z1043,Z2064,(R u59 (R Z3042 u51 51) 59),Z4036⟩⟩,⟨⟨⟨Z391,Z4143,Z391,Z391⟩,Z1400,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z600,(R u34 Z1720 34),Z2472,Z3829⟩,⟨Z786,(R u98 Z1936 98),(R u127 Z2834 127),Z3953⟩,⟨(R u18 Z1094 18),Z2115,Z3221,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R u59 Z2173 59),Z3341⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2345,Z3651⟩,⟨Z632,Z1794,(R u115 Z2632 115),Z3896⟩,⟨Z822,Z2016,(R Z2909 u128 128),(R (R Z3979 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1273,(R Z2220 u123 123),Z3458⟩,⟨Z512,(R u90 Z1532 90),Z2375,Z3739⟩,⟨(R Z668 u79 79),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R u115 Z961 115),Z2047,Z2977,Z4022⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4122 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u59 Z1345 59),Z2254,Z3536⟩,⟨Z558,(R (R Z1655 u95 95) u128 128),Z2448,Z3800⟩,⟨Z722,Z1900,Z2761,(R Z3940 u79 79)⟩,⟨Z1065,Z2088,(R u59 Z3079 59),Z4040⟩⟩,⟨⟨⟨Z398,Z4158,Z398,Z398⟩,Z1412,Z2311,Z3614⟩,⟨Z611,(R u98 Z1735 98),Z2483,Z3848⟩,⟨Z790,(R u98 Z1943 98),(R u127 (R u115 Z2843 115) 127),Z3960⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1181 u71 71) u95 95),(R u98 Z2145 98),Z3317⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1426,(R Z2326 u125 125),Z3619⟩,⟨Z616,(R Z1770 u51 51),Z2488,Z3861⟩,⟨Z795,(R u7 Z1962 7),(R u127 Z2852 127),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,Z1228,Z2198,Z3412⟩,⟨(R u65 Z452 65),Z1503,Z2361,Z3684⟩,⟨Z639,(R u34 Z1812 34),(R (R u115 Z2645 115) u123 123),Z3903⟩,⟨(R Z828 u79 79),Z2028,Z2946,Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 (R u82 Z1319 82) 90),Z2228,Z3465⟩,⟨Z524,Z1542,Z2380,Z3760⟩,⟨Z700,Z1874,Z2732,Z3924⟩,⟨(R u18 Z981 18),Z2055,(R u90 Z3010 90),Z4029⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4131 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1375,(R Z2270 u124 124),Z3553⟩,⟨Z575,(R u34 (R u1 Z1666 1) 34),(R (R Z2459 u47 47) u64 64),Z3809⟩,⟨Z779,(R u34 Z1906 34),Z2781,Z3946⟩,⟨(R Z1075 u81 81),Z2102,(R Z3097 u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R u98 Z2154 98),Z3323⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),Z2330,Z3635⟩,⟨Z620,(R u115 Z1780 115),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z815,(R Z2006 u71 71),(R (R Z2881 u55 55) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4094,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1259 u26 26),Z2205,Z3434⟩,⟨(R (R Z484 u2 2) u26 26),Z1514,Z2365,Z3697⟩,⟨Z653,(R u98 Z1828 98),Z2665,Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z2040,(R (R Z2959 u123 123) u125 125),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,(R u90 (R u82 Z1328 82) 90),Z2235,Z3491⟩,⟨Z536,(R (R Z1628 u31 31) u64 64),(R u127 Z2416 127),Z3764⟩,⟨Z713,Z1886,(R Z2748 u125 125),Z3929⟩,⟨Z1023,Z2059,(R u63 (R u59 Z3030 59) 63),Z4033⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4138,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z591,(R u98 (R u65 Z1692 65) 98),Z2463,Z3823⟩,⟨Z783,(R u34 Z1922 34),(R (R Z2802 u86 86) u114 114),Z3950⟩,⟨(R u18 Z1087 18),Z2111,(R (R Z3200 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1192,(R u98 Z2163 98),Z3335⟩,⟨Z429,Z1479,Z2339,Z3642⟩,⟨Z628,Z1790,(R u115 Z2623 115),Z3879⟩,⟨Z819,(R Z2010 u71 71),Z2904,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4099 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 Z1267 90),Z2214,Z3451⟩,⟨(R u90 Z491 90),(R u90 Z1527 90),Z2370,Z3733⟩,⟨(R Z665 u79 79),(R u98 Z1838 98),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3914⟩,⟨Z917,Z2044,(R (R Z2964 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,(R u90 (R u82 Z1334 82) 90),Z2242,Z3498⟩,⟨Z547,Z1643,(R Z2430 u79 79),Z3774⟩,⟨Z719,Z1893,Z2755,Z3936⟩,⟨Z1044,Z2070,(R u59 Z3073 59),Z4037⟩⟩,⟨⟨⟨Z392,Z4145,Z392,Z392⟩,Z1401,Z2303,Z3596⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),Z2474,Z3830⟩,⟨Z787,(R u98 Z1937 98),(R u127 (R u115 Z2837 115) 127),Z3956⟩,⟨(R u18 Z1095 18),Z2116,Z3222,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,(R u59 Z2180 59),Z3375⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),Z2356,Z3661⟩,⟨Z633,Z1799,(R u115 Z2633 115),(R Z3897 u79 79)⟩,⟨Z823,Z2019,(R Z2910 u128 128),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,(R Z2221 u123 123),Z3460⟩,⟨Z513,(R u90 Z1533 90),Z2376,Z3741⟩,⟨(R Z670 u79 79),Z1852,(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u115 Z962 115),Z2051,(R Z2989 u26 26),Z4023⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4123,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u59 Z1351 59),Z2256,Z3538⟩,⟨(R Z559 u79 79),(R (R Z1656 u95 95) u128 128),Z2450,Z3801⟩,⟨Z723,Z1901,Z2762,Z3941⟩,⟨Z1069,Z2091,(R u59 Z3080 59),Z4041⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4160 u124 124),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1413,Z2315,Z3615⟩,⟨Z612,(R u98 Z1736 98),(R Z2484 u128 128),Z3849⟩,⟨Z791,(R u98 Z1944 98),(R u127 Z2846 127),(R Z3961 u79 79)⟩,⟨Z1156,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u98 Z2148 98),Z3318⟩,⟨⟨(R u1 Z411 1),(R Z4165 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u90 Z1432 90),(R Z2327 u125 125),Z3620⟩,⟨Z617,Z1777,(R Z2512 u51 51),Z3866⟩,⟨Z796,(R (R Z1979 u47 47) u55 55),Z2859,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z174,Z4085,Z174,Z174⟩,(R (R Z1229 u84 84) u86 86),Z2200,Z3417⟩,⟨Z455,Z1504,Z2362,Z3686⟩,⟨Z650,(R u34 Z1813 34),(R (R u115 Z2646 115) u123 123),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,Z2947,Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1322 82) 90),Z2229,Z3467⟩,⟨Z525,(R u90 Z1545 90),Z2381,Z3761⟩,⟨Z701,Z1880,Z2733,Z3925⟩,⟨(R u18 Z982 18),Z2056,(R u63 (R u59 Z3019 59) 63),Z4030⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4132,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1389 u95 95) u123 123),(R Z2273 u124 124),Z3560⟩,⟨Z581,(R u34 (R u1 Z1668 1) 34),(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨Z780,(R u34 Z1911 34),Z2782,Z3947⟩,⟨(R u18 Z1077 18),Z2103,Z3177,(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4071,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1189,(R u98 Z2157 98),Z3325⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),Z2331,Z3637⟩,⟨Z621,Z1781,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z816,(R Z2007 u71 71),(R (R Z2883 u55 55) u64 64),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4095,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u90 Z1262 90),Z2207,Z3437⟩,⟨Z486,Z1515,Z2367,Z3703⟩,⟨Z654,(R u98 Z1829 98),Z2666,Z3908⟩,⟨(R u18 Z886 18),Z2041,(R (R Z2960 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4114,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u90 (R u82 Z1329 82) 90),Z2236,Z3493⟩,⟨Z541,(R (R Z1629 u31 31) u64 64),(R u127 Z2420 127),Z3765⟩,⟨Z715,Z1887,(R Z2750 u125 125),Z3930⟩,⟨Z1032,Z2060,(R u63 (R u59 Z3031 59) 63),Z4034⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z4139 u124 124),(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z596,(R u98 (R u65 Z1694 65) 98),Z2465,Z3826⟩,⟨Z784,(R u34 Z1924 34),(R (R Z2804 u86 86) u114 114),Z3951⟩,⟨(R u18 Z1088 18),Z2112,(R (R Z3201 u61 61) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4077 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,Z2166,Z3337⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),Z2341,Z3644⟩,⟨Z630,(R u115 Z1791 115),(R u115 Z2624 115),Z3881⟩,⟨Z820,Z2011,(R Z2906 u128 128),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4100 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u90 Z1268 90),(R Z2217 u123 123),Z3452⟩,⟨(R u90 Z497 90),Z1529,Z2371,Z3735⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),Z2700,Z3915⟩,⟨(R Z941 u51 51),Z2045,Z2965,Z4020⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4120,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 Z1337 90),Z2250,Z3500⟩,⟨Z548,Z1649,Z2435,Z3794⟩,⟨Z720,Z1894,Z2756,(R Z3938 u124 124)⟩,⟨Z1063,Z2076,(R u59 Z3074 59),Z4038⟩⟩,⟨⟨⟨Z395,(R Z4149 u124 124),Z395,Z395⟩,Z1404,Z2307,Z3604⟩,⟨Z607,(R u98 Z1730 98),Z2476,Z3831⟩,⟨Z788,(R u98 Z1938 98),(R u127 Z2840 127),Z3957⟩,⟨Z1129,Z2117,(R (R Z3224 u125 125) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R u59 Z2184 59),Z3382⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),Z2357,Z3663⟩,⟨Z634,(R u34 Z1801 34),(R u115 Z2636 115),Z3900⟩,⟨(R Z824 u79 79),Z2020,Z2912,Z3981⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,(R Z2222 u123 123),Z3462⟩,⟨Z517,Z1536,Z2377,Z3756⟩,⟨Z671,Z1854,(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R u115 Z963 115),Z2052,Z2997,Z4024⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4124,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u59 Z1357 59),Z2258,Z3540⟩,⟨(R Z560 u79 79),(R (R Z1657 u95 95) u128 128),Z2453,Z3803⟩,⟨(R (R Z747 u31 31) u47 47),Z1903,Z2776,Z3943⟩,⟨(R (R Z1070 u81 81) u86 86),Z2093,(R u59 Z3081 59),Z4042⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4161,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1418 u26 26),(R Z2323 u125 125),Z3616⟩,⟨Z613,(R u98 Z1739 98),(R Z2485 u128 128),Z3854⟩,⟨Z792,(R u98 Z1948 98),(R u127 Z2847 127),(R Z3963 u79 79)⟩,⟨(R Z1177 u95 95),(R u34 Z2131 34),(R Z3229 u128 128),(R Z4063 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
