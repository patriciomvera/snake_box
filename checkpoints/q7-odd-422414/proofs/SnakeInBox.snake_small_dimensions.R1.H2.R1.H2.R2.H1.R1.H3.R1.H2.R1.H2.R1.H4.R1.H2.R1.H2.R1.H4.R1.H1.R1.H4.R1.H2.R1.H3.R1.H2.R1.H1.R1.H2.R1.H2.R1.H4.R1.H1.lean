import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2538263 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 114363102478478) (lf 17314234378) (lf 17314234378)) (node (lf 120407194837147) (lf 14832738461) (lf 120407194837147) (lf 120407194837147)) (node (lf 11879686285) (lf 3227907) (lf 11879686285) (lf 11879686285)) (node (lf 103366643826858) (lf 3424615) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43432789811215) (lf 133055269994707) (lf 43432789811215) (lf 43432789811215)) (node (lf 87971601793174) (lf 127558852591782) (lf 87971601793174) (lf 87971601793174)) (node (lf 3288670225) (lf 3359007) (lf 3288670225) (lf 3288670225)) (node (lf 21475328048) (lf 100065222246416) (lf 21475328048) (lf 21475328048))) (node (node (lf 7674638256168252850312) (lf 1540278906820018198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11745435815) (lf 1990771) (lf 11745435815) (lf 11745435815)) (node (lf 7852171315) (lf 3309875) (lf 7852171315) (lf 7852171315)) (node (lf 127008023109831) (lf 1294366) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 47830836371475) (lf 120410684874907) (lf 47830836371475) (lf 47830836371475)) (node (lf 15637749927) (lf 25233883240) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135846) (lf 3342661) (lf 101167352135846) (lf 101167352135846)) (node (lf 129207314800843) (lf 1687630) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1368207) (lf 5436465229) (lf 1368207) (lf 1368207)) (node (lf 119857371906203) (lf 2883664) (lf 119857371906203) (lf 119857371906203)) (node (lf 1360113478899417102) (lf 3326211) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1548349) (lf 3482023) (lf 1548349) (lf 1548349))) (node (node (lf 43433863536651) (lf 7852433491) (lf 43433863536651) (lf 43433863536651)) (node (lf 88521357631633) (lf 1925227) (lf 88521357631633) (lf 88521357631633)) (node (lf 97318457376912) (lf 3522847) (lf 97318457376912) (lf 97318457376912)) (node (lf 1745097) (lf 100066027552796) (lf 1745097) (lf 1745097))) (node (node (lf 3422740499) (lf 118761685926086) (lf 3422740499) (lf 3422740499)) (node (lf 15503532199) (lf 134706483585203) (lf 15503532199) (lf 15503532199)) (node (lf 12685058227) (lf 3506487) (lf 12685058227) (lf 12685058227)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665))) (node (node (lf 14429905047) (lf 120410617757850) (lf 14429905047) (lf 14429905047)) (node (lf 15637881001) (lf 942171) (lf 15637881001) (lf 15637881001)) (node (lf 100617260679318) (lf 3342675) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241755211) (lf 128657491050586) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 1630375) (lf 114912858284177) (lf 1630375) (lf 1630375)) (node (lf 51131384569877) (lf 16242229475) (lf 51131384569877) (lf 51131384569877)) (node (lf 96768768688294) (lf 3514795) (lf 96768768688294) (lf 96768768688294)) (node (lf 4094074909) (lf 3375481) (lf 4094074909) (lf 4094074909))) (node (node (lf 13892722831) (lf 14832804051) (lf 13892722831) (lf 13892722831)) (node (lf 1417385) (lf 129207851638955) (lf 1417385) (lf 1417385)) (node (lf 102816619602099) (lf 3309861) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834058006599) (lf 1277980) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 3557007381) (lf 14564376788) (lf 3557007381) (lf 3557007381)) (node (lf 15503646887) (lf 134156727763122) (lf 15503646887) (lf 15503646887)) (node (lf 1499191) (lf 3440961) (lf 1499191) (lf 1499191)) (node (lf 14564335817) (lf 1490998) (lf 14564335817) (lf 14564335817))) (node (node (lf 1269787) (lf 6241755165) (lf 1269787) (lf 1269787)) (node (lf 129205167038635) (lf 745531) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531963) (lf 3539287) (lf 1531963) (lf 1531963)) (node (lf 15906480331) (lf 1917034) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 112161730035853) (lf 133605092925651) (lf 112161730035853) (lf 112161730035853)) (node (lf 157232243359766) (lf 1612345298024710182) (lf 157232243359766) (lf 157232243359766)) (node (lf 1450033) (lf 3490073) (lf 1450033) (lf 1450033)) (node (lf 12685107357) (lf 3187075) (lf 12685107357) (lf 12685107357))) (node (node (lf 113811198828687) (lf 16443482325) (lf 113811198828687) (lf 113811198828687)) (node (lf 1368103) (lf 129207784521898) (lf 1368103) (lf 1368103)) (node (lf 102266796671155) (lf 3440943) (lf 102266796671155) (lf 102266796671155)) (node (lf 13893181639) (lf 117658348077086) (lf 13893181639) (lf 13893181639))) (node (node (lf 3691241495) (lf 6241869907) (lf 3691241495) (lf 3691241495)) (node (lf 3288670217) (lf 1675403390463148084) (lf 3288670217) (lf 3288670217)) (node (lf 101717107957927) (lf 3547567) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663051) (lf 1523770) (lf 1663051) (lf 1663051))) (node (node (lf 50029859676187) (lf 14832853197) (lf 50029859676187) (lf 50029859676187)) (node (lf 11879686315) (lf 1941693) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648939) (lf 3440993) (lf 103916399648939) (lf 103916399648939)) (lf 1504246261309063238)))) (node (node (node (node (lf 1237129) (lf 114363102445710) (lf 1237129) (lf 1237129)) (node (lf 120409073885339) (lf 995415378645057692) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906250925) (lf 3260675) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826842) (lf 3506535) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43433863553039) (lf 133055538430163) (lf 43433863553039) (lf 43433863553039)) (node (lf 87971601793166) (lf 127008761233574) (lf 87971601793166) (lf 87971601793166)) (node (lf 97318524493969) (lf 3440927) (lf 97318524493969) (lf 97318524493969)) (node (lf 2621488) (lf 113259361976336) (lf 2621488) (lf 2621488))) (node (node (lf 7674638256168252833928) (lf 119311441748167) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005338443943) (lf 7852679251) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074901) (lf 3326259) (lf 4094074901) (lf 4094074901)) (node (lf 14430101703) (lf 1425454) (lf 14430101703) (lf 14430101703))) (node (node (lf 47832447049751) (lf 120960977617098) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416589993) (lf 3080308) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135830) (lf 3359055) (lf 101167352135830) (lf 101167352135830)) (node (lf 119860593524939) (lf 126458199326806) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 1630351) (lf 5436465225) (lf 1630351) (lf 1630351)) (node (lf 1286173) (lf 1859683) (lf 1286173) (lf 1286173)) (node (lf 1360113478899384334) (lf 3350935) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 4094124085) (lf 3309941) (lf 4094124085) (lf 4094124085))) (node (node (lf 43433863667727) (lf 7852499029) (lf 43433863667727) (lf 43433863667727)) (node (lf 10805821596) (lf 130307900334283) (lf 10805821596) (lf 10805821596)) (node (lf 97318323159184) (lf 3178789) (lf 97318323159184) (lf 97318323159184)) (node (lf 1745101) (lf 102265050841116) (lf 1745101) (lf 1745101))) (node (node (lf 5570224147) (lf 118761685926038) (lf 5570224147) (lf 5570224147)) (node (lf 12282355879) (lf 133605898215603) (lf 12282355879) (lf 12282355879)) (node (lf 16443154611) (lf 3522871) (lf 16443154611) (lf 16443154611)) (node (lf 7047028745) (lf 119858981978166) (lf 7047028745) (lf 7047028745))) (node (node (lf 117659959279767) (lf 1810525) (lf 117659959279767) (lf 117659959279767)) (node (lf 8560118009301034123400) (lf 942139) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416630964) (lf 3359063) (lf 12416630964) (lf 12416630964)) (node (lf 6241787981) (lf 1785946) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 891803995751956616) (lf 1728595) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 121506840682651) (lf 16242262243) (lf 121506840682651) (lf 121506840682651)) (node (lf 96768768688270) (lf 3547567) (lf 96768768688270) (lf 96768768688270)) (node (lf 4094009373) (lf 3424633) (lf 4094009373) (lf 4094009373))) (node (node (lf 11745353871) (lf 16443416787) (lf 11745353871) (lf 11745353871)) (node (lf 1482921) (lf 129758144512202) (lf 1482921) (lf 1482921)) (node (lf 133602945179827) (lf 3326245) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630687948871) (lf 100066161770526) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 5704491029) (lf 14564376776) (lf 5704491029) (lf 5704491029)) (node (lf 1035927981531660455) (lf 133605831098546) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 170427993702438) (lf 3473729) (lf 170427993702438) (lf 170427993702438)) (node (lf 15638077641) (lf 113262180548666) (lf 15638077641) (lf 15638077641))) (node (node (lf 17044376608787) (lf 12839352759550854397980) (lf 17044376608787) (lf 17044376608787)) (node (lf 129205167055019) (lf 2007261) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094124083) (lf 3244381) (lf 4094124083) (lf 4094124083)) (node (lf 14832771277) (lf 1982578) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1171471) (lf 133605361361107) (lf 1171471) (lf 1171471)) (node (lf 157232243359758) (lf 127008828350631) (lf 157232243359758) (lf 157232243359758)) (node (lf 3288719405) (lf 3522841) (lf 3288719405) (lf 3288719405)) (node (lf 851282596235411612) (lf 3219847) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 6493974569610265067656) (lf 188022327492678) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 56628540203047) (lf 15906726093) (lf 56628540203047) (lf 56628540203047)) (node (lf 133053122248883) (lf 3457327) (lf 133053122248883) (lf 133053122248883)) (node (lf 127008023060679) (lf 119857371365406) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 5838725143) (lf 6241869851) (lf 5838725143) (lf 5838725143)) (node (lf 7046832169) (lf 16443662549) (lf 7046832169) (lf 7046832169)) (node (lf 101717107957911) (lf 3178821) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410416455883) (lf 119860592590926) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 50031738740763) (lf 121510733389981) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992683) (lf 134156258083004) (lf 12684992683) (lf 12684992683)) (node (lf 103916399648923) (lf 3490145) (lf 103916399648923) (lf 103916399648923)) (lf 1504246261309063182)))) (node (node (node (node (lf 1368201) (lf 113813011087502) (lf 1368201) (lf 1368201)) (node (lf 120409073901723) (lf 2883676) (lf 120409073901723) (lf 120409073901723)) (node (lf 26941189316623) (lf 3285391) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366643761306) (lf 3539303) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 25840603750411) (lf 1744981) (lf 25840603750411) (lf 25840603750411)) (node (lf 87971601760398) (lf 1908841) (lf 87971601760398) (lf 87971601760398)) (node (lf 97318457409704) (lf 3473695) (lf 97318457409704) (lf 97318457409704)) (node (lf 178126521466952) (lf 1179664) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1812111379) (lf 119311441748119) (lf 1812111379) (lf 1812111379)) (node (lf 12282306727) (lf 7852679219) (lf 12282306727) (lf 12282306727)) (node (lf 7852236853) (lf 3359031) (lf 7852236853) (lf 7852236853)) (node (lf 15503843527) (lf 102266795671606) (lf 15503843527) (lf 15503843527))) (node (node (lf 12282224791) (lf 120960977617050) (lf 12282224791) (lf 12282224791)) (node (lf 11879653513) (lf 3080296) (lf 11879653513) (lf 11879653513)) (node (lf 828762948696850582) (lf 3457359) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 128656686547147) (lf 1753174) (lf 128656686547147) (lf 128656686547147)))) (node (node (node (lf 1368215) (lf 5436465169) (lf 1368215) (lf 1368215)) (node (lf 33537051025429) (lf 133606435250403) (lf 33537051025429) (lf 33537051025429)) (node (lf 1360112928808026126) (lf 3449251) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 4094124077) (lf 3342709) (lf 4094124077) (lf 4094124077))) (node (node (lf 10671497359) (lf 7852433429) (lf 10671497359) (lf 10671497359)) (node (lf 10805805200) (lf 130307900334251) (lf 10805805200) (lf 10805805200)) (node (lf 1466419) (lf 3195173) (lf 1466419) (lf 1466419)) (node (lf 14228750536) (lf 119857237147676) (lf 14228750536) (lf 14228750536))) (node (node (lf 3422773267) (lf 118761685827734) (lf 3422773267) (lf 3422773267)) (node (lf 127005875364007) (lf 134156727894226) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685090997) (lf 3350935) (lf 12685090997) (lf 12685090997)) (node (lf 14027399367) (lf 126456051843126) (lf 14027399367) (lf 14027399367))) (node (node (lf 18790662164) (lf 6241869853) (lf 18790662164) (lf 18790662164)) (node (lf 1400875) (lf 876635) (lf 1400875) (lf 1400875)) (node (lf 12416630952) (lf 3424599) (lf 12416630952) (lf 12416630952)) (node (lf 14027432139) (lf 128658296356966) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 110512261177481) (lf 12470512453668838203410) (lf 110512261177481) (lf 110512261177481)) (node (lf 121506572230797) (lf 1892455) (lf 121506572230797) (lf 121506572230797)) (node (lf 96768768655502) (lf 3383707) (lf 96768768655502) (lf 96768768655502)) (node (lf 12685107381) (lf 3449251) (lf 12685107381) (lf 12685107381))) (node (node (lf 13892837519) (lf 14832836821) (lf 13892837519) (lf 13892837519)) (node (lf 1482925) (lf 129758144512170) (lf 1482925) (lf 1482925)) (node (lf 133603213615283) (lf 3211559) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211393167559) (lf 102265185058846) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1237015) (lf 14564360392) (lf 1237015) (lf 1237015)) (node (lf 1384489) (lf 2007157) (lf 1384489) (lf 1384489)) (node (lf 170427993702422) (lf 3506497) (lf 170427993702422) (lf 170427993702422)) (node (lf 15638143177) (lf 119859250413626) (lf 15638143177) (lf 15638143177))) (node (node (lf 17044376608779) (lf 14832853205) (lf 17044376608779) (lf 17044376608779)) (node (lf 128654538801323) (lf 2007229) (lf 128654538801323) (lf 128654538801323)) (node (lf 4094124059) (lf 3318163) (lf 4094124059) (lf 4094124059)) (lf 15906611405))) (node (node (node (lf 17043571204107) (lf 133605361377491) (lf 17043571204107) (lf 17043571204107)) (node (lf 157232243326990) (lf 127558852821190) (lf 157232243326990) (lf 157232243326990)) (node (lf 3288719401) (lf 3244315) (lf 3288719401) (lf 3288719401)) (node (lf 21475328048) (lf 3383707) (lf 21475328048) (lf 21475328048))) (node (node (lf 7674566190327676371080) (lf 188022327492630) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1324114368627277863) (lf 15906726061) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 133053390684339) (lf 3506479) (lf 133053390684339) (lf 133053390684339)) (node (lf 14430052551) (lf 126454441230366) (lf 14430052551) (lf 14430052551))) (node (node (lf 5838921751) (lf 6107586587) (lf 5838921751) (lf 5838921751)) (node (lf 11879653543) (lf 16443662517) (lf 11879653543) (lf 11879653543)) (node (lf 101717107859607) (lf 3227973) (lf 101717107859607) (lf 101717107859607)) (node (lf 129206509478091) (lf 126457662455886) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 85232590957988797898440714) (lf 14832853149) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15906218155) (lf 3162371) (lf 15906218155) (lf 15906218155)) (node (lf 103916399583387) (lf 3514795) (lf 103916399583387) (lf 103916399583387)) (lf 1504245711217672206)))) (node (node (node (node (lf 1237135) (lf 1712209) (lf 1237135) (lf 1237135)) (node (lf 102265185861787) (lf 23623073872) (lf 102265185861787) (lf 102265185861787)) (node (lf 1360113478899417126) (lf 3293443) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 102816283967642) (lf 3285391) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 43432789794827) (lf 6241820755) (lf 43432789794827) (lf 43432789794827)) (node (lf 87421510402190) (lf 15638003880) (lf 87421510402190) (lf 87421510402190)) (node (lf 97318457409680) (lf 3490079) (lf 97318457409680) (lf 97318457409680)) (node (lf 1679561) (lf 86871887822876) (lf 1679561) (lf 1679561))) (node (node (lf 3422724115) (lf 118211661586583) (lf 3422724115) (lf 3422724115)) (node (lf 127005875314855) (lf 134706483716275) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416622771) (lf 3424567) (lf 12416622771) (lf 12416622771)) (node (lf 15503909063) (lf 113261912113206) (lf 15503909063) (lf 15503909063))) (node (node (lf 14429708439) (lf 120960977551514) (lf 14429708439) (lf 14429708439)) (node (lf 15637815465) (lf 942187) (lf 15637815465) (lf 15637815465)) (node (lf 101167352037526) (lf 3539279) (lf 101167352037526) (lf 101167352037526)) (node (lf 128657491853515) (lf 126458467762266) (lf 128657491853515) (lf 128657491853515)))) (node (node (node (lf 1630359) (lf 114912858316945) (lf 1630359) (lf 1630359)) (node (lf 51131384569883) (lf 15705358563) (lf 51131384569883) (lf 51131384569883)) (node (lf 97318524510375) (lf 3482023) (lf 97318524510375) (lf 97318524510375)) (node (lf 4094124061) (lf 3252619) (lf 4094124061) (lf 4094124061))) (node (node (lf 11745239183) (lf 14564368595) (lf 11745239183) (lf 11745239183)) (node (lf 160532187676712) (lf 130307900137643) (lf 160532187676712) (lf 160532187676712)) (node (lf 11289920815357093109778) (lf 3260709) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1630279) (lf 128653330300956) (lf 1630279) (lf 1630279))) (node (node (lf 5570256915) (lf 118211594469526) (lf 5570256915) (lf 5570256915)) (node (lf 15503581351) (lf 134156727894194) (lf 15503581351) (lf 15503581351)) (node (lf 16443187381) (lf 3375425) (lf 16443187381) (lf 16443187381)) (node (lf 14564270279) (lf 128655075131446) (lf 14564270279) (lf 14564270279))) (node (node (lf 18790662152) (lf 6241820701) (lf 18790662152) (lf 18790662152)) (node (lf 102816082665643) (lf 876603) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416614568) (lf 3490135) (lf 12416614568) (lf 12416614568)) (node (lf 14832738507) (lf 1884262) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1812062219) (lf 120410953392339) (lf 1812062219) (lf 1812062219)) (node (lf 1302559) (lf 1612345848116297766) (lf 1302559) (lf 1302559)) (node (lf 96218677297294) (lf 3424537) (lf 96218677297294) (lf 96218677297294)) (node (lf 12685107373) (lf 3539321) (lf 12685107373) (lf 12685107373))) (node (node (lf 13892968591) (lf 16443449557) (lf 13892968591) (lf 13892968591)) (node (lf 12081004712) (lf 129758144315562) (lf 12081004712) (lf 12081004712)) (node (lf 133603213631667) (lf 3359023) (lf 133603213631667) (lf 133603213631667)) (node (lf 127007486189767) (lf 113260301500446) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 2080563219) (lf 1794139) (lf 2080563219) (lf 2080563219)) (node (lf 3288670247) (lf 7852679221) (lf 3288670247) (lf 3288670247)) (node (lf 170427993604118) (lf 3522881) (lf 170427993604118) (lf 170427993604118)) (node (lf 14564270217) (lf 128655343566906) (lf 14564270217) (lf 14564270217))) (node (node (lf 32437673631771) (lf 121510733455517) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094042157) (lf 1941725) (lf 4094042157) (lf 4094042157)) (node (lf 3959840795) (lf 3375457) (lf 3959840795) (lf 3959840795)) (lf 1695823))) (node (node (node (lf 25840603766799) (lf 119861130461395) (lf 25840603766799) (lf 25840603766799)) (node (lf 88521357582479) (lf 127558852821158) (lf 88521357582479) (lf 88521357582479)) (node (lf 3288719377) (lf 3326235) (lf 3288719377) (lf 3288719377)) (node (lf 2621500) (lf 86871082516496) (lf 2621500) (lf 2621500))) (node (node (lf 7674638247921714299016) (lf 188022327394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100617059377319) (lf 130307833036972) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074931) (lf 3277107) (lf 4094074931) (lf 4094074931)) (node (lf 15503794375) (lf 128653464518686) (lf 15503794375) (lf 15503794375))) (node (node (lf 30238650327059) (lf 121510733439131) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416524455) (lf 134706416484532) (lf 12416524455) (lf 12416524455)) (node (lf 100617327796375) (lf 3293509) (lf 100617327796375) (lf 100617327796375)) (node (lf 129207314784459) (lf 128656685744206) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 102815008792731) (lf 14832803997) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685025453) (lf 3187075) (lf 12685025453) (lf 12685025453)) (node (lf 102816351084699) (lf 3539297) (lf 102816351084699) (lf 102816351084699)) (lf 114363102478534)))))
set_option maxRecDepth 65536 in
private def p2538263 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b21fac21d0491 0x73410043f783a2 0xe7419043f9840a 0x2641fdc34f0643) (w 0xffe1ca833887fb 0xd5a200c39d069d 0xc441aa43578626 0x60a201c3270346)) (q (w 0xe541c9440580e2 0x952204c351080f 0xa3414e440b83a2 0x103e003824c881b) (w 0xe541bc44118406 0x105614484138726 0xdda20bc20705c6 0xe741c844198642))) (q (q (w 0xc341c982e28837 0xb8c20481a28727 0x74c0048202883b 0x6de0db82a3053a) (w 0xd12200c401066d 0x784131441b8836 0x108607082a6883f 0x80c1fbc1ed07ed)) (q (w 0x109610881ac8847 0x105c100420f841e 0x6e400581ad03ba 0xca2213c2db05aa) (w 0x77421243138626 0x77601882050406 0x32c212c0f3022d 0xf0c08f841c8853)))) (q (q (q (w 0xb5420b8203006e 0x107601b8428882f 0x61220bc427082d 0x4dc0c0442980e2) (w 0x77420b83a48857 0x77616d83f1084e 0xa8c07081b7054d 0x9b41d841b7853a)) (q (w 0xe24192426d87d6 0xbc41ec44178676 0xbbc1ea442787d6 0x108c10243d585da) (w 0xa8407481608847 0x33c150442d818e 0x7340e8824c885f 0x10ce20b809a8863))) (q (q (w 0x67c04d81890809 0xc54187834f064a 0x27218ac3370676 0x8bc1fb433780b2) (w 0x101601c80a287ef 0xd541bdc37d06f5 0xd961c48364886b 0x99a186c30d068d)) (q (w 0xcea0edc27903b6 0xc3e1a9810b061e 0xb8a19dc39d0689 0xcec1a743458812) (w 0xd221c4c15706a7 0xc9c0ab84098622 0xdb61ca836c886f 0x10ee11f84398646))))) (q (q (q (q (w 0xe4421ec39d06d5 0x11061868322887f 0xdda221c2790359 0xc441934445887a) (w 0x4bc182833e8623 0xd6c0d24305865e 0x2bc1858332864f 0xcbe04280a68617)) (q (w 0xada199c0f30221 0xe4053435b81e6 0xddc1ce8362888f 0x11261b2832486c7) (w 0x2721a3c3ff068d 0xbc41f443ff8876 0xa821eac3d507ae 0x105c04e40cd819a))) (q (q (w 0x2cc0b5410b8216 0x47c0d1416b82da 0xf5e0f681e682db 0x99413481ef03c9) (w 0x112e0e1820487d3 0x11360a3814d0305 0x4195839905f9 0x106c171432b815e)) (q (w 0x42420081a08733 0xbfc17e80008837 0xbfe007820285fb 0xa62227c08504c9) (w 0x78410244518176 0x1156079811288a7 0x98c13ac2750885 0x115e11b82de8887)))) (q (q (q (w 0x11660cf835302a9 0x116e07d80ff0225 0x9a222ec0dd0225 0x47c1d2445f83c2) (w 0x9a2231c3c308c3 0xe541c04465843a 0x119e0e082048703 0x11a60068011049d)) (q (w 0x92a235c0110499 0x7bc132446d839e 0x4ae05a812a88df 0x93a1fbc3f70499) (w 0x2c40b744718386 0x4a4058812688e7 0x4a616a82e0824f 0xb3a23ac0390409))) (q (q (w 0x4dc0b444778516 0x11ee09b818688f3 0x92a00ac0150359 0x7840ff447d843a) (w 0x11b6236824e88ff 0xb14182c305015d 0x8741f544818282 0x120e17582f107e6)) (q (w 0x121604c84390479 0x262237c46f04d1 0x4dc169448780b6 0x74c0e682a08913) (w 0x554220809c8917 0x52c16482de891b 0xd161a2819e891f 0x61a248c0850305)))))) (q (q (q (q (q (w 0x124e04282690562 0x8fc222c4450511 0x26c20c8288892b 0x12660e0824e892f) (w 0xaca22ec45d022d 0x4dc167449b8576 0xa241b181f8893b 0x1026204836e893f)) (q (w 0x8f2250c44102a9 0xca41b5809904ba 0xdfc1bb8359073a 0xca621d809884bb) (w 0x6921b5c20b0511 0xdf41b7436186c2 0xd2e1ac834a86df 0xe76124800f0495))) (q (q (w 0x7fe100800b03fd 0x4421dc00f02cd 0x58400681628947 0x129e0318098894b) (w 0xb641af83750715 0xdb411e438b834a 0xd740d244a986f2 0xa7421082a286bb)) (q (w 0x6961af81a48843 0xaca1afc06302a9 0x70412444ab83c6 0x86010809a8493) (w 0x2183c3070001 0xc0400043098612 0x618180008603 0x2ba181c32d015d)))) (q (q (q (w 0xe5418b40af8662 0xc661be8318862f 0xc0a18dc3590635 0xe3c18043038736) (w 0xcb61c7835c8603 0xc1a000c3870001 0xdd40d2430786ea 0xc7e1a6831e834b)) (q (w 0xc22198c34d0685 0x8cc2474309869a 0xd3600481688687 0x60a1acc18f033d) (w 0x3ec07a435d8112 0xd021bac1870306 0x10fc11e4341860e 0x8cc169437d85c6))) (q (q (w 0x112404d4387859e 0x1fc0c1438f83fa 0x2740308308872b 0x10fe07482a68737) (w 0x1212224c12d08ed 0x71c127447780b6 0xdf602e837c891f 0x292256c05d0479)) (q (w 0x76413144af805a 0x1c425344b18426 0x12d6005824e8967 0xaca0d5c1ab04a9) (w 0x86416642b3851a 0xb7416744b785b6 0x7ac0f481f88973 0x7960f881e483d3))))) (q (q (q (q (w 0x7e6196837304e5 0xa1225dc21d0739 0xa8a21ac19f086a 0x6fc21f44bd837e) (w 0x6fe151829f02ce 0x60a254c4a90509 0x7bc25544bf8106 0x932159c28d0566)) (q (w 0x52409d44c1838e 0x6aa261c187030a 0x4d416741ab834e 0x84c11d44c585ba) (w 0x582264c43d098f 0xc2c1c644cb826e 0x9ec13b81ac899b 0x9ee0de824c84ef))) (q (q (w 0x126a267c0690981 0x4ec0c0449b83be 0x134602c80988277 0x60a0f9c1f30359) (w 0x4dc25244d3826e 0x1356117841e894b 0x812208c1c30821 0x1d41cd44d7838a)) (q (w 0x8d426a439b8136 0x13661a182fa89ab 0xa1226dc1e103fd 0x6a414144138826) (w 0x137e031809c89bb 0xa82270c2d505a1 0x88a271c0d1038a 0x75421044e5845e)))) (q (q (q (w 0x34126429d853a 0x6d60da83f48843 0xa3a1fac0590919 0x139e0798115019e) (w 0x135a274c067014d 0x70c12644d783c2 0x13b61ab81a289d7 0x3cc0c344ef86fe)) (q (w 0x13ce006811489e3 0x67a27ac28d0571 0x13e60c784f786ae 0x70c126822f0845) (w 0x13bc14244fb88e2 0xf3c17683ca89df 0x13f615881168797 0x13fe08d811d015d))) (q (q (w 0x5260c28149030d 0xb32280c0830309 0x452281c237045e 0x3cc0c24505805e) (w 0x142614685028a0f 0x80a1ffc05b07fd 0x133416c450b8072 0xad40f881e2899b)) (q (w 0x7ea286c2b903e3 0x6a412941fb86c6 0x30c088425184a2 0x1e603c809a8187) (w 0x94e0e180310405 0x9921b1c27504c9 0x11be23781ad046a 0x143e127824b039e))))))) (q (q (q (q (q (q (w 0x7ca1c4c3890345 0x73413482670462 0xb340a58138839b 0xf5c10141f385a6) (w 0x80a23ac47507af 0x87416943f787ee 0xb340a582d28a23 0x4e4169414b843a)) (q (w 0x9520a5c21d0296 0x8bc1264513837a 0xa8a0e1c1c308e2 0x73410045158382) (w 0xfdc24c41cd840a 0x41a1fbc1c108ce 0x98412741078802 0x2c1514401856e))) (q (q (w 0x6ec12644678012 0x145e00782a28933 0x88228cc06502cd 0x86c1b142218462) (w 0xb541a2451b835a 0x147e0bf81688a3b 0xac1cf4521822e 0x7c1d1439f8046)) (q (w 0xa221cfc39f076e 0x18c11e41fb83f6 0x148e031848c8747 0xf841f781b303f9) (w 0x44c00481108a4b 0x149e07780b68227 0xa8a209c41305c5 0xa3414f4529851a)))) (q (q (q (w 0x14b60a681808a57 0x14be07180df0221 0x87a09dc1970275 0xaf415a45318462) (w 0x3bc22d81848a67 0x14b60a3852c88b7 0x29a106c20d07c1 0x5a229ac0670066)) (q (w 0x2140c245378196 0x14ee0d983c68a73 0x143229ec1950301 0x3cc15c450d81e6) (w 0x150601981168a7f 0x45212fc25f0a61 0x3042824543819e 0x13ce00384f28a0b))) (q (q (w 0xa9a280c1990a01 0x10322a2c0e903aa 0xa9a206c1d5039e 0x7841004547834e) (w 0x15260e982a68403 0x38607380e10229 0x14da1e4c05b0791 0xe423a453780d2)) (q (w 0x3f607e82be88eb 0x9922a5c0070969 0x7840e6454d84d6 0x153e0038166839b) (w 0x154614f84bd054d 0x92a28cc0cb0a31 0x4c405b42338466 0x155610e82cc8aa7))))) (q (q (q (q (w 0x1ce03a80730611 0x58a2abc08304cd 0x156600680c50aa6 0x153a2adc1c70541) (w 0x84c2a6454f8012 0x59c06385528a9b 0x1a40b340c782c6 0xede0d983b68abb)) (q (w 0xf1a0cec30f0339 0xf221eec3dd0176 0x87428743c980b2 0x6cc01581fc8a1f) (w 0x158603181568abf 0x1122289c513049d 0xb840a9829705aa 0xa5e203830d0702))) (q (q (w 0x10aa170c0f10a65 0x1c050438181e2 0xcc41c640a38146 0x49607181248663) (w 0x11ca224c13705a1 0x30408a4473816a 0x28e03f80a28a67 0x38614f80e10aa1)) (q (w 0xa8a2b1c3c90771 0xa7c2a880e90876 0x122416d821e81d3 0x344074429f893a) (w 0x10ee0ef82b681d3 0x87e1698387043d 0xade07c8103056d 0x1f21a0c341025d)))) (q (q (q (w 0x432180c301063a 0x45218ec09d082e 0xc7c1b44387806e 0x1f6027821500fa) (w 0xd0210ac1150785 0xdc2a1404d809a 0x48609081a2863f 0xd0603184a1094d)) (q (w 0x12521b4c2590909 0x45a0d8c1b10416 0x8341d24417806e 0x1256015809c841b) (w 0x50402644a180b6 0xf6c17683de809b 0x47c011841a87b7 0x79615781e48047))) (q (q (w 0xd821efc2e707e5 0x54a1b0c27104de 0xd821a3c10d068e 0x96c1b443098612) (w 0xa3a12ec25d050a 0xbb41f5436981a2 0x3e405b441b87e2 0xefc17783b481f3)) (q (w 0xfb417683e6876b 0xf1417783ce8a87 0x97602d825c879f 0x6122a8c1b307dd) (w 0xbbc1ec456580fe 0x6cc1ff456787e2 0x15a6003847887ff 0x93a2b5c02b07fd)))))) (q (q (q (q (q (w 0x1524101429b8536 0x15b60e0824c8a93 0x92a2b7c48307b1 0x704211424b8a26) (w 0x115c11982de8a27 0x42621981088467 0xb7e10382030419 0x152a219c065095d)) (q (w 0xa341664457843a 0xede1db83bc859b 0xa22199c0bf0665 0xbac1ec44af86f6) (w 0xfc22b8c3f305d7 0x41c0d0457385ce 0x84c13584a8820f 0xb420d0c26904ce))) (q (q (w 0x9f413244a98432 0x66e045819a8aeb 0x15de109826b04c5 0x45408b80e30a4d) (w 0x594063813c8af3 0xa9c2a280b30162 0x31e16d84a88163 0x54a09ec05d0ac5)) (q (w 0x5961e883ef0176 0xf402081010031 0x1060b283c2807b 0x103a080c035014d) (w 0xbb41df440f8016 0x1641fe43bb8776 0x12dc14143bf833e 0x12a6159828d03ea)))) (q (q (q (w 0xfaa26ec1a709b9 0x1a413d454585e2 0x6ec21084bc84f7 0x11ac23c41bb851a) (w 0x60c09a852688d7 0x1a423c4527830a 0x1fc274456381a2 0x15f608c81128af7)) (q (w 0x7d60fa81ef06b5 0x8d611882350739 0x8c611882390891 0x8e61f780bb07a1) (w 0x12520ddc40d0375 0xdec1424437886e 0x160602c84368aff 0xde414245838176))) (q (q (w 0x12424082e28b0b 0x101c186816502ae 0x13bc08e811b0b0a 0x151413583ef0176) (w 0x15f40d1416587a2 0x7d40b283c289df 0x106c25482350506 0x160c1e04165884e)) (q (w 0x106a0fac3d107de 0x12d211ac2f70566 0x15ec0c1809f0596 0xf840fa807f0146) (w 0x12ac0f1835b0786 0x66414082350836 0x27e17b8165084e 0xa0417b81e306b5))))) (q (q (q (q (w 0x12742b1828e82cb 0x7d604f83d505e6 0x8d612a806908d5 0x8d2140c1970701) (w 0x27c213823109ba 0x118408483c08463 0x14004803b073e 0x3b41e18479024a)) (q (w 0x24c04a8069094a 0x134c215807100fe 0xa04118819902ca 0xee04f81f5084e) (w 0x24e0af8007022d 0x2561e4813d0765 0xf3204fc4390481 0x4f61f183bd0a46))) (q (q (w 0x2620afc06909d5 0x11602b806d008a 0xf0c02bc0f308b9 0x7d624d81ac82cb) (w 0x8c616c8331025d 0x8d6191830d0ac1 0x73e0e881cf08fd 0x90605b85530a79)) (q (w 0x1294224814f0af1 0xace10984488507 0x59a17bc3d70409 0xb5415943318196) (w 0x7bc0f142b3847a 0x7be189809a83c7 0xe221adc1970309 0xd4c2b0438180b2)))) (q (q (q (w 0xe7e07984ee86a7 0x6021e4c05b0479 0xe7c1e143d78332 0x100e201809a8873) (w 0xb42224c0cf082d 0x2cc09a852704be 0x3dc0a1832a84bf 0x68c022806d01b2)) (q (w 0x21c13240d980de 0x14bc07f80b68287 0x8207fc14d0222 0x68c1a783210852) (w 0xf8408880ff0232 0xe9401983c1006e 0x4c40658579005e 0x3cc2b940218662))) (q (q (w 0x32c23c83f30042 0x67a010c0cb02d2 0x38c27940d981b2 0x8207fc0b70042) (w 0x84c23b4111800e 0x11341f980710506 0x1941f283c105ce 0x44421283f10a6e)) (q (w 0x840ad815d01fe 0x4461fe819e81ff 0x58407fc47301fd 0x24e01080930196) (w 0x3fc1ef800d0995 0x24c07983f10042 0xfac03d83d88043 0x540e8803e80f7)))))))) (q (q (q (q (q (q (q (w 0x62c0574015835a 0x2be02a80988127 0xfe207fc27d0aad 0x6642b2414d83c2) (w 0x6540cb80b682b7 0x62e17483ea82c3 0x6641ca41d187e6 0xb0e161823c8507)) (q (w 0x47c00f830f02d9 0xba60bc82fa85cf 0xf9c1de825d07c5 0xad607982b4861f) (w 0xe5606f844d016d 0x80a1efc05d047d 0x11e20f6c20503da 0xa9a1f1c011001e))) (q (q (w 0xa9e21682a10916 0xb3c13082f509a5 0x4dc0f3828f0912 0x61c0cc808883cf) (w 0x114c10f82b10856 0x7b410282a703ce 0x1a403280070406 0xa9e1f18137001a)) (q (w 0xac42968281016d 0x4dc0b480c5094a 0xfe40ee82ce87f3 0x7b410281e70552) (w 0xa9c0b4800901a2 0x15a20f3c3e3026e 0x79c1f042a78012 0x11ec07d839483cf)))) (q (q (q (w 0x4dc0b1816909a6 0x4ee05a813a81f7 0xb0a021c0ab0085 0x85c1b142c3887a) (w 0x15cc1f943958352 0xff616282e287f3 0x67a214c1b3098d 0xfe2216c06d0122)) (q (w 0xd3c0cf446b894a 0xacc17144778642 0xd3c1a8843d080e 0x62408883b9033e) (w 0x1c4034806507f2 0x1541fc842b08f6 0xbec2a382be8567 0x3d4147825f019a))) (q (q (w 0x2cc05a82dd0972 0x3d205ac3f907c6 0xa9c235815d0af2 0x1a40be80b507f2) (w 0x2d623584730566 0x2d4226857906e9 0x11ac0ae83f9054e 0xda4262816e816b)) (q (w 0x11ac05a847901be 0xa3a05ac56707f2 0x336288821d0536 0x5d400b808d0601) (w 0x67c04e804500da 0xdc41ab83130636 0x11602d8485047a 0xeba046c06902d1))))) (q (q (q (q (w 0x12fa06fc3ab05de 0x754058415d8332 0x93c0e3828e8163 0xf9402a821d0a22) (w 0x7561fc84a70132 0x5c1af804d05c5 0x97e01b8532809b 0x8f414dc4f706e1)) (q (w 0xb4410981830312 0x1540c183f905ea 0x8c2159c033014e 0x5540a0822d008e) (w 0xc6c02e82e300da 0x10f41c883710696 0x45407380b6845b 0xcc06782a105ba))) (q (q (w 0x8c61fc83ed05a2 0x139c07382dd016d 0xa8c150803305a2 0x8c417683e7019e) (w 0x84c23a83db0366 0x8b411f823d035e 0xfe40b882c101de 0x2d404283cb00ba)) (q (w 0x55c05c85408463 0x6240cf834f0676 0xf2c02e82310302 0x8c605a82b3010a) (w 0x12440c3819701e9 0x3d6118841b010a 0x994216808101bd 0x84c13583570636)))) (q (q (q (w 0xb8c1be8413072e 0x55206fc05d07aa 0xd5c1a5819f02e6 0x84c11e8371045a) (w 0x17406f82d505a2 0x3d41e783f90582 0x1ac00940df816a 0x95c109804481eb)) (q (w 0x8c606f83b507aa 0x13c00b813f0655 0x5541d180f701ae 0x68c25384df02ae) (w 0xd5c189834b087a 0xd1417183970722 0xfe411882d105aa 0xf3c06f83b500c6))) (q (q (w 0xdc2a4404f816a 0x714217831f01ce 0x60c18984b281ef 0xd141718189072e) (w 0xb5405a83c107a2 0xfe406f804f05a2 0x60e05a83d0827f 0xd2c1c8804d09bd)) (q (w 0x12141b8843d0626 0xb040c180630746 0x84c027817107f2 0x13606f83c1027e) (w 0xe3416c822b0509 0xb9417180db0616 0xfe416083770722 0xd741ea404f8346)))))) (q (q (q (q (q (w 0x2f414a828f0a22 0xc1419a8153020a 0x1341f282c10606 0x33408a40bd87f2) (w 0x2f408e83c30836 0x26c02a805f0036 0x13c190833b0132 0x6240c881930232)) (q (w 0x1341f2819f0346 0x13e04b808b07f2 0x9c142836b0611 0x87414783f707b6) (w 0x6c16a82d1059e 0x26c171805500be 0xc84203837b0132 0x13c1a7835106aa))) (q (q (w 0x9e1fc804d07ca 0xf541a2821d09c1 0x1341f28171031e 0x154247404f87f2) (w 0xb8c1cb83130132 0x1444168828f05aa 0x13c01383cb043a 0xfe405a804d07ca)) (q (w 0x17e10e848e804f 0x35c182804700d9 0xc6c023c15702aa 0x15402f408b8696) (w 0xb0424883b30116 0x17c02a80468117 0xd2c0d1808b079e 0x6440c983570636)))) (q (q (q (w 0xb8c1a283970312 0xb4414782d5009e 0xf94160821d0a22 0x9c1fc80b5009a) (w 0xbb41d640278836 0x11e1ea8283075e 0x1444147806700bd 0xfe402683e5008e)) (q (w 0xf3c0ea83b4808f 0x7541d4404f816a 0xc4c027815d074e 0xb4416a82e3072e) (w 0x2d402683e5043a 0x9e013804707f2 0x7e08f801f0211 0x106a023c20f04a5))) (q (q (w 0x144c2104027804e 0x13e28a84670382 0x1c4132826b0825 0x87416882d5004e) (w 0xfe402683e50836 0x2d409b83d4804f 0xccc07184ca80bf 0xac1f0408b817e)) (q (w 0x8ea05ec3c1016b 0x2a421940bf8366 0x99c1108268819b 0x37e2ba80ac81af) (w 0xf82082c0110849 0x18c1de41098aa2 0x8ec1d1853b079a 0x47e11d83b7047a))))) (q (q (q (q (w 0x13b209fc0370299 0x4d4013418388c2 0x4417b418f87f2 0x7d20c9c039022e) (w 0x73c0d641c1839e 0x10340d641d589aa 0x9dc20f41f58a12 0x6a40e6821b010e)) (q (w 0x8860328100810f 0x8c60fb81e703a1 0x9a60fb81e707f1 0x7dc0f3841d07f1) (w 0x886042822084ef 0xae4076801f0749 0x7e03883c30522 0x122c229843f0a9d))) (q (q (w 0x7fc06881c509c6 0x7c06b41ff83c2 0x9a40ff83c103c2 0x8840fb81e704ee) (w 0x3c28f82b8803f 0x114c06b82910022 0x7dc0f381e103fe 0x7dc0f383f90062)) (q (w 0x2ac01e401f803e 0x7e00f82308063 0xbfa01ec05f03a1 0x4dc2b3405f800e) (w 0xf0a055c3f9004e 0x1a423840d788ba 0x8862058251045e 0x4fc10881830785)))) (q (q (q (w 0x114c165834c827f 0x6b40d780550936 0x84c10d823b047a 0xddc21e813f0886) (w 0x7841f2828906fe 0x8840af8207084e 0x109a09fc5710156 0x4fe055813f09b6)) (q (w 0x88c0ff82910381 0x1a423881c303ce 0x7dc09f801f02be 0x13cc1e1413f8156) (w 0x2ce059812a82bf 0x382095c00d0a2d 0x6fa070c467019e 0x148405341bf81a2))) (q (q (w 0x70603280330196 0x70e1fc845f03a1 0x10920e8c1b3047d 0x1f20ffc00d000e) (w 0x374150407d802e 0x14a41f940e781ce 0x88628883f28423 0xfca111c05d07a1)) (q (w 0x11a408b422f85a6 0x87610e83f28463 0xfca099c13307e5 0xb3c1f94135826a) (w 0x9a616883f284a3 0xa4a13bc28d07e5 0xb1c1f9428d8582 0xa5616583f28527))))))) (q (q (q (q (q (q (w 0xfca151c2db07e5 0x8641f941dd83ba 0x86e10d83f28433 0xfca159c2c907e5) (w 0x11941f94137826e 0xa461608290857f 0xfca163c47907e5 0x140c1f942c9896e)) (q (w 0x6d60da83f28597 0xfca0a5c14b07e5 0x12ec1f942cf8a36 0xb4e2aa83f285a3) (w 0xfca16cc4a507e5 0x7cc1f942db8856 0xb7623e83f283e7 0xfca176c50f07e5))) (q (q (w 0x87c1f942f5898a 0xbde27a83f2843f 0xfca119c2c10465 0x31c1f942cd859a) (w 0x2c616080b0818f 0xfca01dc03b07e5 0xa041f942ff8a4e 0xa5e14b83f28503)) (q (w 0xfca180c52b07e5 0x3ec1f941e783ce 0xc0e16084c281f7 0xfca184c2c109c9) (w 0xb0409d42a7854e 0x22e04583f28277 0xfca0ddc1bb07e5 0xb040e141f583ea)))) (q (q (q (w 0xa7e14f83f28387 0xfca043c08707e5 0x75c00942c188ae 0x4e12582550486) (w 0x2da121c4250835 0x44c14780ef05ea 0x5840c0424b88aa 0xdfc1ab839e84ab)) (q (w 0x14d4042841b050a 0x2dc08182fa8617 0x9540bd81350686 0xc2c135824b021e) (w 0x30421084690612 0x14d404280cf0022 0x14d404282430066 0x8741f441038066))) (q (q (w 0x1240a08304821f 0x9420bdc15302ae 0x45a121c17f055a 0x3cc125c033019e) (w 0xc1414680e0860b 0xfc056428d8786 0x1ae09f806a807f 0xc160358219008d)) (q (w 0x5ac07582e1016d 0xc2621382f5024e 0x49c0b580eb04a9 0xc2421382b1052a) (w 0x8140068003060a 0x1c0f681ad03a6 0x4fc2088219048e 0x105a001c06b048a))))) (q (q (q (q (w 0x77412840eb8562 0xe1c15480b30272 0x814006830501d6 0x7fc0358247000e) (w 0xe0c5813f0006 0x91c001800708a5 0x15cc10e400380d6 0xc20d800300d6)) (q (w 0x8f410384448007 0x84c02a83e500be 0x17c033800280bf 0x17e02e81568007) (w 0x1ae12480030ad9 0x842059c2a50251 0xb2c02740eb8192 0x6d2027c27700d6))) (q (q (w 0x8740f08443039e 0x7fc01b84fa824f 0x8dc13f82fa8253 0x5ae19483c08273) (w 0x53c1b7842904d1 0x31414c80b70706 0x5ac02a81690172 0x9dc18783e50366)) (q (w 0xb6409b829f0516 0x62c0f3803d01e2 0x53c12182fa82d7 0x1a40b480c5016e) (w 0x4fc038816b0076 0x62c16c817d026e 0x15620b5c03d01e2 0xb141c941b581e2)))) (q (q (q (w 0x4341a38339039f 0x7b604284e883a7 0x19c102c02d014d 0xbaa121c0850433) (w 0x91600d818b065e 0x2f2123c2610605 0x9142b9818b03c2 0x32c12384688493)) (q (w 0x9241e180f3084a 0xbac00d85730316 0x14fc0678290848f 0x112c05e4249884a) (w 0x91c12483c3048a 0x9162b9801b05d6 0xf0a018c40b0061 0x3c22981ff017a))) (q (q (w 0x15cc12280670036 0xaec21d41ff8316 0xbaa122c5730316 0x52405b41ff83fe) (w 0x15e079805708b6 0x1002123c1b50ab9 0x4ec15e80690946 0x15cc078818b0ae6)) (q (w 0xab416481ac8277 0x5ac07d42558576 0xf820b5c18b00d2 0xe7213fc3c1086e) (w 0x8e413f80030846 0x1a4033800707a2 0x6a407983c300aa 0x1e0de818b0376)))))) (q (q (q (q (q (w 0x9fc18e801b09f5 0x1c07683c100b2 0x3cc1e1823907a2 0x13ea13fc18b0376) (w 0x12bc19e4299806a 0x6c016810d041a 0x37400a80ac8577 0x2942bd80d30032)) (q (w 0x9fc14c82bb0026 0xf0c07880ed0472 0x9340dd81a901e6 0x69c0de818b000e) (w 0x29400c803e8027 0x5ac15381250506 0x75c0098247026e 0x6f40038431049a))) (q (q (w 0x62c07880f3034e 0x2f423b8078800f 0xec407983c30782 0xb401183a48027) (w 0x5f40098067014e 0xf0c07681890332 0x104a009c3e101e6 0x4c17d82d504da)) (q (w 0x62c12a803b07d6 0x6ac2074015800e 0xa8c0d680150af6 0xec1f5801305f6) (w 0x56003818b04aa 0xb8c12d81ef072d 0x541e080bd0826 0xec00982fb05aa)))) (q (q (q (w 0x9541f580f30786 0xbea009c0070316 0x124240401583ba 0x1040ab80db0236) (w 0xd5c1a582970346 0x104c142837f06f2 0xf440b8801504d6 0xf0c027823907de)) (q (w 0xaa412a813f01e6 0x41c0238460802b 0x540c48179018e 0x4c09f804f0472) (w 0xf0c076818b000e 0x2cc128400781e6 0x2e401382770602 0x101c0aa8157025a))) (q (q (w 0x8742474013861a 0x7d424c40158836 0x6ac2604023835a 0x5413b82c90046) (w 0xa7414a824e802b 0xbf2011c4c1038e 0x1c402b402d8052 0xee26f84a70036)) (q (w 0xfe0aa84410131 0xba203cc26b0509 0x2c415040b3855e 0x540e380d10982) (w 0x1c140824081a7 0xb1c0628469043a 0x9ca06dc0ab00d2 0x10d41b984730336))))) (q (q (q (q (w 0x8240c4832d02ce 0x4cc24f82fb0416 0xb2c11b80c70556 0x7640ef81ad044a) (w 0x9d422181af0022 0xbc416e846d049e 0x36c1ec84270ade 0x2ac034813f07c2)) (q (w 0x1c40ec838e81b7 0xd8c22181af0782 0x12d4236824f065e 0x90c02140dd87c2) (w 0x140410680190087 0x75c059812503f6 0x10c413d823308e6 0xf840ec81df035a))) (q (q (w 0x7fc0c58069027e 0xbac09880ab0042 0x5fc15c40b381b6 0x85c14880b304ce) (w 0x1a417581ff01ba 0x36c0c5813f0156 0x13b402184628167 0x11cc1bf81250032)) (q (w 0x10c413d828503ae 0x9ac13e827504f2 0x34c05940198042 0x62c03481670032) (w 0xd6a00cc0db05d6 0x56405b81b50276 0x2ac0988019018a 0xc200cc0db05d6)))) (q (q (q (w 0x4341d280ed048a 0xcbc1e0831505ce 0x440048217049a 0xf0c0ff800508d2) (w 0x2e40c5815d0042 0x36c175801902d2 0xa4000400580d2 0x46c097819d067e)) (q (w 0x55c0bd80490282 0xd141a7833b02a6 0x3541e183e1033e 0x22405b81030532) (w 0x6240cc8195032e 0x87400381870302 0x2e40b8800507a2 0xf0a000c00d08d2))) (q (q (w 0xf4413082490b02 0x62c22983e1000a 0x3b40e940198782 0x6427883030786) (w 0x40c581ff065e 0x3423480110012 0x605c800507a2 0x1c11082b1057d)) (q (w 0x71c1084009830e 0xa61eb80888033 0x6040c4826d0869 0x26004802900fe) (w 0x10941e182390b01 0x88424982c10782 0x6400283d1043a 0x22014c3e10002))))))))) (q (q (q (q (q (q (q (w 0xa62004c029000e 0xe041c483c100aa 0x11c1e184630472 0x406380190252) (w 0xa22000c00507a2 0x5b41d28253040e 0xd2419d837b069e 0xf0c027823902a6)) (q (w 0x409683d10252 0x620d80050316 0xa12014c0bd07e9 0xc61a4837b04da) (w 0x106c003815b0082 0x2409680050206 0x1060c5841b0002 0x141e880290785))) (q (q (w 0xa61e08009025a 0x143414a854b0461 0x1c00080090052 0x6020841b0316) (w 0x1e00a800d0031 0x620d818b0002 0x17a004c207050d 0x4213400d8176)) (q (w 0xcdc00b80988003 0xd5c189831b01b2 0x9ac1e8828506fe 0xbb4132805500d2) (w 0x2441424017843a 0xc8418b837700da 0x1641df84d10646 0xa609b808c8033)))) (q (q (q (w 0x1c404180190761 0x11a401483d1002e 0x7b41e04017843a 0x600082c1002e) (w 0x5e031809f094d 0x5e00b82130885 0x13ea00cc21d04c9 0x1534142402980d2)) (q (w 0xd5421e837b047a 0x9dc0f94041869e 0x12608483de8087 0x13e03581ab03a9) (w 0x1ae0a7814704d1 0x3e203fc0f70785 0x22608a811701c6 0x52046c46d0359))) (q (q (w 0xd2c0aa409180aa 0x72c0f5838a813f 0xb8c172805300a2 0x1b40378289050a) (w 0xcec18c837b0722 0x15cc09681550692 0x3bc1e14051804e 0x1b622d83c280a7)) (q (w 0xa1420982c306ed 0x2ce07083c280df 0x2740ba808f00f9 0xe5c1138313090e) (w 0xb5417183450826 0x16c0228213059a 0x16e0098378808b 0xea03ec09f06e1))))) (q (q (q (q (w 0xee1e1839f07f6 0x36202bc0570785 0x23e18c8311069e 0x47a04fc06307a1) (w 0x8d426f40c7887a 0x4840c6809281a7 0x129a049c307033e 0xd44191819f02ea)) (q (w 0x1141f240d58026 0xbac2138257000e 0x10e10d8042800f 0x1160cf801306a1) (w 0x2aa06cc0070ae5 0x18c06a40db800e 0x37617683e481ab 0x15401f81750089))) (q (q (w 0xf440138015025a 0xf9406a83ce81c3 0x36c06c83d901c2 0x1a41764007800e) (w 0xfbc14d80be81ab 0xec42ba821307c2 0x1dc03880d507ca 0xbac003813f02ea)) (q (w 0x37206ac3d900f6 0xea422c805500c6 0x36e14d811e81b3 0xf9406d81e107e1) (w 0x15d413380190426 0x5d406a80d904fa 0xf64177807702ee 0x1c04b807100f6)))) (q (q (q (w 0x74049407785d6 0xcc40658088803b 0x1ec099816880f7 0x5cc01f407b8196) (w 0x4e404640938222 0x6240a181df0556 0x67c14782750886 0x8740a582dd08da)) (q (w 0x74402a807a811b 0xa2410683ef005e 0xddc191836d027e 0x84c1e440d58642) (w 0x1e429281d904c6 0xdb400283e5027e 0xddc19283650646 0x1ea06cc09b0642))) (q (q (w 0xac1e180d5015e 0xf9406c83e10036 0x1dc003813f000a 0x2fa03dc42705d6) (w 0xf62057c2850aee 0xd3c04680550126 0x25c04d8321011b 0x25c04640d587a2)) (q (w 0x4427e408d87a2 0x154236824f0886 0xf0c04683210132 0x52c06a801b0056) (w 0x7441f7408d843a 0x27c04c832306da 0x1dc003808d07ca 0x236175842700f6)))))) (q (q (q (q (q (w 0x49c1e980590125 0x27c04940d587a2 0xf4204fc3c707a6 0x136a049c3d90126) (w 0x83a06cc289040e 0x7410083a1010e 0xd5c189809b0036 0x1841e280d906fe)) (q (w 0xf9404f809300c6 0x1ec03b808d01aa 0x7604b82eb084e 0x52c096834107c9) (w 0x741478027079e 0x1c03b842700f6 0xbc1e1400785d6 0x26403881a0803b))) (q (q (w 0x1de068855a805f 0x78406c8419005d 0x1ee135857e805f 0xf0a043c0f30785) (w 0xdc1e1408d8196 0x24e06783c2806f 0xf0a04bc0c10785 0x45c1e140338066)) (q (w 0xe601c83c28133 0xf0a04fc1230785 0x11d41e140c189ce 0x30e06183c28197) (w 0xf0a067c1130785 0x111c1e140d58a1a 0x37628c83c281b7 0xf0a070c50b0785)))) (q (q (q (w 0x141c1e140e385fe 0x3be27883c281db 0xf0a078c4050785 0xad41e140218042) (w 0x3de22483c281e7 0xf0a07cc25f0785 0x4141e141078a0a 0x22e04583c2820b)) (q (w 0xf0a086c1930785 0x92c1e141118382 0x40e08183c28227 0xf02044c0890785) (w 0xb7c1444007800e 0x85405280110152 0xddc0d1811902be 0x6bc2644011869e))) (q (q (w 0x53422983770886 0xf9401a81e101b2 0x1c1758427024e 0x2641588442814b) (w 0x52c033846908da 0x109c01983d90906 0x4561ac83b081b3 0xdc421e83570022)) (q (w 0xcc06c83e50092 0x54405282eb07b2 0x13e41c24011800e 0x6bc04084510762) (w 0x93c236828b08de 0x120c0a582d100ce 0x20621383d902a2 0xfbc00684090091))))) (q (q (q (q (w 0x1c1f7808107ca 0x4600880a505d6 0x7e2024c2770165 0xd6417181eb0456) (w 0xd3c1c88289050a 0x2061a4833b06f6 0x4b40b9851d04a1 0x12f405c808102a6)) (q (w 0x10c24d81ad0392 0x44175827704ae 0x4621383d902a2 0x52021c1f105ed) (w 0x442b3401580ce 0x4409f83d08023 0x29600883d08103 0x22205cc0cd0229))) (q (q (w 0xcc06e81690266 0x294003808d00ca 0x9dc0df408985d6 0xd5c05c8182811b) (w 0x29600883d107b2 0x89c0fe802d064d 0x8ec0ec81e90096 0x42405781d1050a)) (q (w 0xdac002842707ca 0x2941b3837106fe 0xf441f0800707de 0xb604080890022) (w 0x159c008808d07a1 0xf4403282eb005a 0x13fa003c0070022 0x5c40034011834a)))) (q (q (q (w 0x4640ff8402805b 0xec03880cf07ca 0x21c1e883c10606 0xec1f2404b800e) (w 0x1c1e880010782 0x1c010804b0077 0x15d40f284d88097 0x66407f815d04fa)) (q (w 0x1a040c0070106 0x21c0034089826a 0x20e0418006810f 0x1a042c085000d) (w 0x604003408d82fe 0x2be0c28006814b 0x1a05cc199000d 0x14c00340cd826e))) (q (q (w 0x3660bc800680a7 0x1a06ec197000d 0x30400340ff858e 0x45629c80068183) (w 0x1a06ac0d5000d 0x1404003406d80da 0x46616d8006822f 0x1a08fc2f5000d)) (q (w 0x3b400340e381c6 0x3be077800681db 0x1a090c44f000d 0x3cc00340218042) (w 0x48e0b2800681e7 0x1a092c439000d 0x574003412783ce 0x4be0b080068253))))))) (q (q (q (q (q (q (w 0x1a098c2e1000d 0xc0c00340fb81f6 0xb6016822c8267 0x1a09ac18f000d) (w 0x22c0034105820a 0x44608880068117 0x1a09bc29f000d 0x524003401f803e)) (q (w 0x4ee14080068273 0x1a051c0a3000d 0xa3400341038206 0x50e19780068283) (w 0x1a02bc057000d 0x400341478482 0x1b406b80b68003 0x12c2b940078272))) (q (q (w 0x3f415982fa81af 0x4a413e81db0aea 0x62041c0830172 0x3d200cc2d305e6) (w 0x6407282cf0372 0xdc07c809703b6 0x4d401380b7011a 0x14c06b804b051e)) (q (w 0x884046810e8033 0xa240638376812f 0x31e04f81068173 0x84c063820d0171) (w 0x9c05b808d07d2 0x25c1f28053026a 0x12c14780d70032 0xb0423480988033)))) (q (q (q (w 0x25e00c80d7043a 0x1c4057818908b1 0xf441e0834100c6 0x25c1f28027025a) (w 0xa200cc0190096 0x6200fc01f006e 0x15ca00cc04b0156 0x640c54029810e)) (q (w 0x6401d841a806f 0x2340134037806e 0xa4400f80d48077 0x46200fc0370032) (w 0x21c00f808b025e 0xdc00c803d006e 0x3cc17c80ec8033 0x641488573010a))) (q (q (w 0xcc02b401f8316 0x57c04f80de806f 0xc1178089016e 0xe407880db00da) (w 0x7c0428037051e 0x15403e403d8032 0x84c0198143095a 0xdc08183e507d2)) (q (w 0xf41e8812d010a 0x640428037004e 0xdfc1ab8124806f 0x41407082070512) (w 0xbea01cc0190072 0x2dc15e82b703c6 0x4bc05280890526 0xe406a80330246))))) (q (q (q (q (w 0x7c00c8087019e 0x23410f4039806e 0x40c00780db051e 0xdc01c810d0196) (w 0xf7a01ec019003e 0x150c0d9804b805a 0x40c1f283cb07b6 0xe401e8037003e)) (q (w 0x44400c401f8032 0x31c05b4019803e 0x3bc013401f80a6 0xe6042818a806f) (w 0x8c0e380e702bd 0x18c02d82888047 0xf9410683bb0796 0xa541f480230032))) (q (q (w 0x38c03f80b3003e 0x21c06c80290112 0x4cc00fc0370032 0x7c06e80ae8047) (w 0x30c00580e68053 0x22401480b7000e 0x7c00c8023006e 0x7e1a9819e800f)) (q (w 0x1e043803b000d 0xb92011c01901ee 0xa84152820d082a 0x24c04c801d0016) (w 0x8400c80070046 0x30400780e6800f 0x2dc01980b3014e 0x44c003801900a6)))) (q (q (q (w 0x4d2005c0070032 0x6400581410092 0xec089400b800e 0x6400581410092) (w 0x16041f04007800e 0x2ec02c810a8017 0x7341f0400f800e 0x3c00cc01b0056)) (q (w 0xf0400385730316 0x11c005400f87de 0x2ec06983e5072a 0x64003846107de) (w 0x3c003818b0ae6 0x125a005c3d10782 0x3e26d820700e2 0x5341f281af002d))) (q (q (w 0x3c00d81ff08a6 0x3e0c5807103c2 0x2ec1f08581000d 0x2c007800707de) (w 0x2e2b983d10782 0x27424681cf0645 0x148a007c3c100b2 0x137c191840707fa)) (q (w 0xf0405a800e802f 0x13c0c5400f800e 0x66007800b0ae6 0x641f280170781) (w 0x6c26b818a802f 0x3c0058573002e 0xe6402f400b87a2 0x133c0588076801f)))))) (q (q (q (q (q (w 0x5e1f280d100d2 0x100a00cc081022d 0x101c17182d709fe 0x6941cd80730646) (w 0xdac138826f06c2 0x128200ec3e1050a 0xf8400e837f0626 0xec40038017017a)) (q (w 0xf040c5800b0032 0x16002800a802f 0x157c05f80790961 0x761b3837106fe) (w 0x13b2010c191033d 0x1d4183802109fe 0xc4c24a809b00c2 0xfbc1d8801d06ae))) (q (q (w 0x6405e83e107ca 0x1400b80070316 0x16005813f0782 0x70a005c0a90145) (w 0x2b200bc1010006 0x864050801d8032 0x42011c00500ce 0x9c413781a30042)) (q (w 0x88c0d8806f0082 0x8c1f280190762 0x5c0c5800707c2 0x460028039000a) (w 0x284080801d0315 0x440028065040a 0x55a002c0050072 0x15ac09e401187ba)))) (q (q (q (w 0x760028000802f 0x2f41e8823901a5 0xe4417240218782 0xa940d7823f087a) (w 0x2dc06483010422 0x8413b811f0262 0x1c00e83e5012a 0x9dc0744021800a)) (q (w 0xffc1f74023800a 0x41e080bd07ca 0x8c0028127000e 0x4c1e840018042) (w 0x1400384950646 0xf8400280910027 0x25400983e08043 0x4b400b40138042))) (q (q (w 0xf94003802b009a 0xcec012808e802f 0xf7400880d30692 0xf9404a8017078e) (w 0x40038013003a 0x600080ab0782 0x14042806501f5 0x87c04680428023)) (q (w 0x119c0958143014e 0x12a009c00504ee 0x4c00283d10212 0x4e00e83e50002) (w 0x106c00c80510761 0x741f283d10446 0x1400a40138026 0x4c0088000802b))))) (q (q (q (q (w 0xab429882fa8023 0x51c097814f00d6 0x3fc0b180c502de 0x4ec00e813700ca) (w 0x1400980cd0002 0x600980ab0022 0x96405d841f07cd 0xa14109815704d6)) (q (w 0x10f41bd823d07a2 0xf941a783550676 0x97401783ea8023 0x4e04a83e50782) (w 0x4c405b81c501d5 0x5e0028277023e 0x140fb81270025 0x22009c01d0002))) (q (q (w 0x9941bd820304d6 0x71403883490036 0xa5401f8155091a 0x26002804d025a) (w 0x106c00481c5036d 0x2541f283d10782 0x7dc093801d0026 0x1332004c0050002)) (q (w 0x4741d18229028a 0x7c016800f0236 0xf041e882390702 0x741f280070012) (w 0x1400081f7024e 0xec404181148013 0x11402881890836 0x5c00a83e500ba)))) (q (q (w 0x7dc093800907a2 0x402007c0050002 0xd40e64013810a 0x560048001010a) (w 0xfbc00580310019 0x17400881a308c2 0x1c0078009002a 0x7dc093801d07ca)) (q (w 0x49c1e880050002 0x1e002800103ee 0x554090807b0691 0x4b400980550006) (w 0x400480270836 0x7dc09383d1000e 0x50002 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2538263 : (runProg 5 (evenMask 217) (s2538263,get4 s2538263 0) p2538263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h55 h56 h59 h61 h67 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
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
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u16 := (R u48 (R u32 (R u12 Z796 12) 32) 48)
  have u28 := (R u60 (R u32 (R u12 Z1413 12) 32) 60)
  have u44 := (R u60 (R u48 (R u12 Z2242 12) 48) 60)
  have good : Claims4 f s2538263 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z2008 u111 111) u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z648,(R u126 Z2375 126),Z648,Z648⟩,⟨(R u82 Z1114 82),Z3321,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3787,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z309,(R (R Z2114 u73 73) u97 97),Z309,Z309⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2645 u119 119) u123 123),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u32 Z1199 32),Z3460,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3901,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨Z404,(R (R Z2196 u47 47) u59 59),Z404,Z404⟩,⟨(R u67 Z949 67),Z2912,(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R u18 Z1297 18),Z3560,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1789,(R (R Z3977 u56 56) u120 120),Z1789,Z1789⟩⟩,⟨⟨Z525,Z2320,Z525,Z525⟩,⟨(R u82 Z1000 82),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3641,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1892,(R (R Z4110 u56 56) u120 120),Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u48 Z2013 48),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3327,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1500,Z3830,Z1500,Z1500⟩⟩,⟨⟨Z316,(R u34 Z2125 34),Z316,Z316⟩,⟨Z805,Z2700,Z805,Z805⟩,⟨(R (R Z1233 u96 96) u120 120),Z3467,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u98 Z1736 98),Z3944,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2217 u111 111) u123 123),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u67 Z953 67),Z2948,(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R u82 Z1319 82),Z3578,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1799,Z4039,Z1799,Z1799⟩⟩,⟨⟨(R u67 Z558 67),(R (R Z2328 u111 111) u125 125),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u82 Z1011 82),(R u63 (R u61 Z3136 61) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3706,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1910 34),Z4128,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z2044,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z690,(R (R (R Z2538 u81 81) u97 97) u114 114),Z690,Z690⟩,⟨(R (R Z1177 u95 95) u119 119),Z3337,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1512 32),Z3858,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u67 Z333 67),(R u98 Z2148 98),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u82 Z906 82),Z2745,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1262,Z3495,Z1262,Z1262⟩,⟨Z1751,(R (R Z3957 u56 56) u120 120),Z1751,Z1751⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z2272 u76 76) u112 112) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u67 Z963 67),(R (R Z2961 u123 123) u125 125),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1341,Z3616,Z1341,Z1341⟩,⟨(R u98 Z1836 98),(R (R Z4046 u56 56) u120 120),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z618,(R u48 Z2344 48),Z618,Z618⟩,⟨Z1058,(R u63 (R u61 Z3140 61) 63),Z1058,Z1058⟩,⟨Z1447,Z3724,Z1447,Z1447⟩,⟨(R u98 Z1937 98),(R (R Z4158 u56 56) u120 120),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z2093,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2620 u55 55) u59 59),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1182,Z3437,Z1182,Z1182⟩,⟨(R u126 Z1536 126),Z3866,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z346,(R u98 Z2160 98),Z346,Z346⟩,⟨Z917,(R (R Z2752 u119 119) u125 125),Z917,Z917⟩,⟨(R (R Z1282 u73 73) u81 81),Z3539,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u67 Z1779 67),Z3970,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨(R u12 Z518 12),(R u61 Z2282 61),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u18 Z982 18),(R (R Z2990 u50 50) u62 62),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1369,Z3620,Z1369,Z1369⟩,⟨Z1852,(R (R Z4061 u56 56) u120 120),Z1852,Z1852⟩⟩,⟨⟨Z622,(R u126 Z2363 126),Z622,Z622⟩,⟨(R u82 Z1103 82),(R u128 (R u126 Z3218 126) 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1478,Z3760,Z1478,Z1478⟩,(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z2009 u111 111) u119 119),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z654,(R Z2377 u112 112),Z654,Z654⟩,⟨(R u82 Z1115 82),Z3323,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3791,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z310,(R (R Z2115 u73 73) u97 97),Z310,Z310⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2646 u119 119) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1214,Z3463,Z1214,Z1214⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z3906,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨Z405,Z2198,Z405,Z405⟩,⟨Z950,(R u61 Z2918 61),Z950,Z950⟩,⟨(R u18 Z1305 18),Z3561,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u67 Z1790 67),(R (R Z4030 u56 56) u120 120),(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z531,(R (R Z2323 u111 111) u125 125),Z531,Z531⟩,⟨(R u82 Z1007 82),(R (R u60 (R (R (R Z3094 u28 28) u44 44) u59 59) 60) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3680,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1900 u69 69) u97 97),Z4118,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u48 Z2016 48),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z671,Z2488,Z671,Z671⟩,⟨(R (R Z1154 u31 31) u55 55),Z3328,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1501 32),Z3848,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z320,(R u34 Z2134 34),Z320,Z320⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z2732,(R (R (R Z826 u76 76) u96 96) u112 112),(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3488,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u98 Z1739 98),Z3945,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2219 u111 111) u123 123),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u67 Z960 67),Z2958,(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u82 Z1323 82),Z3579,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1815 34),Z4040,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z2329,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨Z1021,(R u63 (R u61 Z3137 61) 63),Z1021,Z1021⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z3716,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u34 Z1916 34),(R (R Z4129 u56 56) u120 120),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z2064,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z701,(R (R (R Z2539 u81 81) u97 97) u114 114),Z701,Z701⟩,⟨(R (R Z1179 u95 95) u119 119),Z3339,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1514 32),Z3860,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨(R u67 Z343 67),(R u98 Z2151 98),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u82 Z907 82),(R (R Z2747 u119 119) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1265,Z3496,Z1265,Z1265⟩,⟨Z1763,Z3964,Z1763,Z1763⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z2274 u76 76) u112 112) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z965 u81 81),(R (R Z2964 u123 123) u125 125),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3617,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z4053,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z619,(R Z2354 u62 62),Z619,Z619⟩,⟨Z1064,(R u128 (R u126 Z3215 126) 128),Z1064,Z1064⟩,⟨(R u61 Z1454 61),Z3745,(R u61 Z1454 61),(R u61 Z1454 61)⟩,⟨(R u98 Z1942 98),(R (R Z4162 u56 56) u120 120),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨Z300,Z2096,Z300,Z300⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2636,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u32 Z1184 32),Z3439,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1547 u96 96),Z3868,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z400,(R (R (R Z2191 u44 44) u47 47) u59 59),Z400,Z400⟩,⟨Z935,(R u126 Z2787 126),Z935,Z935⟩,⟨(R (R Z1285 u73 73) u81 81),Z3540,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1780,Z3971,Z1780,Z1780⟩⟩,⟨⟨(R u12 Z519 12),(R u61 Z2286 61),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u18 Z983 18),(R u126 Z2997 126),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1370,Z3632,Z1370,Z1370⟩,⟨Z1880,Z4104,Z1880,Z1880⟩⟩,⟨⟨Z634,Z2364,Z634,Z634⟩,⟨(R u82 Z1107 82),(R u126 (R Z3228 u125 125) 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1479,Z3762,Z1479,Z1479⟩,(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z2010 u111 111) u119 119),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z660,(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),Z660,Z660⟩,⟨Z1135,Z3324,Z1135,Z1135⟩,⟨(R (R Z1497 u95 95) u125 125),Z3792,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z314,Z2117,Z314,Z314⟩,⟨(R (R Z775 u95 95) u111 111),Z2647,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1230 u96 96) u120 120),Z3464,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3914 u56 56) u120 120),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u1 Z411 1),Z2200,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u67 Z951 67),(R u61 Z2919 61),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R u18 Z1306 18),Z3572,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u67 Z1791 67),Z4034,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z2325 u111 111) u125 125),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u82 Z1008 82),(R (R u60 (R (R (R Z3096 u28 28) u44 44) u59 59) 60) u64 64),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1391 u123 123),Z3684,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z1901 u69 69) u97 97),(R (R Z4120 u56 56) u120 120),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u48 Z2020 48),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z677,Z2525,Z677,Z677⟩,⟨(R (R Z1155 u31 31) u55 55),Z3333,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1502 32),Z3849,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨(R u67 Z331 67),(R u34 Z2137 34),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z2733,(R (R (R Z829 u76 76) u96 96) u112 112),(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨Z1235,Z3489,Z1235,Z1235⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3951,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2221 u111 111) u123 123),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z961,(R (R Z2959 u123 123) u125 125),Z961,Z961⟩,⟨(R u82 Z1325 82),Z3613,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1826 98),Z4044,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u48 Z2333 48),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1023,(R u63 (R u61 Z3138 61) 63),Z1023,Z1023⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z3719,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u98 Z1932 98),Z4153,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨Z186,(R Z2089 u33 33),Z186,Z186⟩,⟨Z706,Z2594,Z706,Z706⟩,⟨(R (R Z1180 u95 95) u119 119),Z3341,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u126 Z1533 126),Z3861,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R u67 Z344 67),(R u98 Z2154 98),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u82 Z910 82),(R (R Z2748 u119 119) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1268,Z3500,Z1268,Z1268⟩,⟨Z1777,Z3965,Z1777,Z1777⟩⟩,⟨⟨Z512,(R (R (R Z2275 u76 76) u112 112) u124 124),Z512,Z512⟩,⟨Z970,Z2965,Z970,Z970⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3618,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨(R u98 Z1839 98),Z4055,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z620,(R u126 Z2361 126),Z620,Z620⟩,⟨(R (R Z1072 u69 69) u81 81),(R u128 (R u126 Z3216 126) 128),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u61 Z1457 61),Z3756,(R u61 Z1457 61),(R u61 Z1457 61)⟩,(R u98 Z1948 98)⟩⟩,⟨⟨⟨Z302,Z2102,Z302,Z302⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z2641 u119 119) u123 123),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u32 Z1187 32),Z3445,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z3881,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨Z401,(R (R (R Z2193 u44 44) u47 47) u59 59),Z401,Z401⟩,⟨(R (R Z940 u3 3) u17 17),(R u126 Z2788 126),(R (R Z940 u3 3) u17 17),(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3542,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u67 Z1781 67),Z3975,(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩,⟨⟨(R u12 Z522 12),(R u61 Z2295 61),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u82 Z997 82),(R u126 Z2998 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1375,Z3635,Z1375,Z1375⟩,⟨Z1881,Z4108,Z1881,Z1881⟩⟩,⟨⟨Z643,(R u126 Z2365 126),Z643,Z643⟩,⟨(R u82 Z1109 82),Z3317,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1481,Z3763,Z1481,Z1481⟩,(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2011,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3325,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3823,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z315,(R u34 Z2122 34),Z315,Z315⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1232 u96 96) u120 120),Z3465,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u98 Z1735 98),Z3940,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z414 1),Z2211,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z952,Z2947,Z952,Z952⟩,⟨(R u82 Z1316 82),Z3575,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u67 Z1792 67),Z4038,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨(R u67 Z556 67),(R (R Z2326 u111 111) u125 125),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u82 Z1009 82),(R u63 (R u61 Z3135 61) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3688,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1903 u69 69) u97 97),Z4127,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2041,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z681,(R (R (R Z2537 u81 81) u97 97) u114 114),Z681,Z681⟩,⟨Z1156,Z3335,Z1156,Z1156⟩,⟨(R u32 Z1503 32),Z3854,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u67 Z332 67),(R u98 Z2145 98),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2736,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1260 u17 17),Z3493,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1746,Z3956,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2222 u111 111) u123 123),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u67 Z962 67),(R (R Z2960 u123 123) u125 125),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1329 82),Z3614,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1827 98),Z4045,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u48 Z2342 48),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1051,(R u63 (R u61 Z3139 61) 63),Z1051,Z1051⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z3722,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u98 Z1936 98),(R (R Z4154 u56 56) u120 120),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2091,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z724,(R (R Z2616 u55 55) u59 59),Z724,Z724⟩,⟨(R (R Z1181 u95 95) u119 119),Z3434,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u126 Z1535 126),Z3864,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z2157 98),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2750 u119 119) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,Z3536,Z1274,Z1274⟩,⟨Z1778,Z3969,Z1778,Z1778⟩⟩,⟨⟨(R u12 Z513 12),Z2276,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u18 Z971 18),(R u60 Z2969 60),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3619,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨(R u98 Z1840 98),Z4060,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z621,Z2362,Z621,Z621⟩,⟨(R u18 Z1087 18),(R u128 (R u126 Z3217 126) 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u61 Z1466 61),Z3758,(R u61 Z1466 61),(R u61 Z1466 61)⟩,Z1958⟩⟩,⟨⟨⟨Z308,(R (R Z2112 u73 73) u97 97),Z308,Z308⟩,⟨Z755,(R (R Z2642 u119 119) u123 123),Z755,Z755⟩,⟨(R u32 Z1190 32),Z3449,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3897,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨Z402,(R (R (R Z2195 u44 44) u47 47) u59 59),Z402,Z402⟩,⟨Z948,(R (R Z2802 u114 114) u120 120),Z948,Z948⟩,⟨(R u18 Z1293 18),Z3559,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u67 Z1782 67),Z3976,(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩,⟨⟨Z524,Z2309,Z524,Z524⟩,⟨(R u82 Z998 82),(R (R Z3015 u114 114) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1381,Z3639,Z1381,Z1381⟩,⟨Z1886,Z4109,Z1886,Z1886⟩⟩,⟨⟨Z647,(R u126 Z2374 126),Z647,Z647⟩,⟨(R u82 Z1113 82),Z3318,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1490,Z3764,Z1490,Z1490⟩,(R (R Z2005 u111 111) u119 119)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2538263 ok2538263)
