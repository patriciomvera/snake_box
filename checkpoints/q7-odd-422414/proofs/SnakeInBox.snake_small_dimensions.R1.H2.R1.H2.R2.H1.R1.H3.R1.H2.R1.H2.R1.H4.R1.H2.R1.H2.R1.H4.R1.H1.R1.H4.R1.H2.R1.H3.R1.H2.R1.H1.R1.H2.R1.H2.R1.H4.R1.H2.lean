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
private def s2538730 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14362001475) (lf 155659) (lf 155659)) (lf 15906218155) (lf 119861130461395) (lf 3309861)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 121510733439179) (lf 3424599)) (node (lf 51129237069845) (lf 12684992669) (lf 7047274537) (lf 100065222246416)) (node (lf 1876137) (lf 129207314784459) (lf 1693419988130267192) (lf 12214255651))) (node (node (node (lf 11342585993) (lf 133054732320846) (lf 11342585993) (lf 11342585993)) (lf 96768768655502) (lf 16443416787) (lf 3277107)) (node (lf 46731190542357) (lf 828762948696850582) (lf 14832853205) (lf 3162467)) (node (lf 1302559) (lf 1876181) (lf 130307900137643) (lf 11677319192)) (node (lf 127005875314855) (lf 14832738507) (lf 1810621) (lf 11677491246))) (node (node (node (lf 112161730035853) (lf 14630715482) (lf 112161730035853) (lf 112161730035853)) (lf 97318524493969) (lf 119311441748119) (lf 3408193)) (node (lf 14429708439) (lf 66524816023577) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 18144022470673) (lf 127008023109831) (lf 202317388120112) (lf 95667980976156)) (node (lf 15637749927) (lf 113813078204559) (lf 3449251) (lf 119858981978166))) (node (node (node (lf 11745353871) (lf 133056342933606) (lf 11745353871) (lf 11745353871)) (lf 133603213631667) (lf 66526426865689) (lf 3162443)) (node (lf 32437673615379) (lf 103366643826858) (lf 57731273252903) (lf 3449251)) (node (lf 53328528744465) (lf 15638012103) (lf 133605898215603) (lf 95668115193886)) (node (lf 128654538801323) (lf 114912858316945) (lf 3424537) (lf 126456320278586)))) (node (node (node (node (lf 1368201) (lf 1876035) (lf 1368201) (lf 1368201)) (lf 15906349229) (lf 1744981) (lf 3309863)) (node (lf 1812111379) (lf 16443187381) (lf 120960977617098) (lf 3211609)) (node (lf 51131384569877) (lf 1441187618913452064) (lf 128108608430249) (lf 113259361976336)) (node (lf 125356406571176) (lf 128657491853515) (lf 942187) (lf 13825064995))) (node (node (node (lf 1812062219) (lf 14362124374) (lf 1812062219) (lf 1812062219)) (lf 3288719405) (lf 14564368533) (lf 3359031)) (node (lf 14228553877) (lf 101167352037526) (lf 14832853149) (lf 3309923)) (node (lf 1288047087694561294) (lf 56630151028807) (lf 129758144315562) (lf 548888)) (node (lf 15503581351) (lf 15906513101) (lf 134156258083004) (lf 11677728814))) (node (node (node (lf 43432789811215) (lf 15704342624) (lf 43432789811215) (lf 43432789811215)) (lf 97318323159184) (lf 118761685926038) (lf 3522881)) (node (lf 31338296188951) (lf 1531963) (lf 133056343867619) (lf 3457393)) (node (lf 35736342749209) (lf 1646665) (lf 7852679267) (lf 10469531676)) (node (lf 12416524425) (lf 114363102445710) (lf 3383707) (lf 126456051843126))) (node (node (node (lf 927837191354318991) (lf 16241328242) (lf 927837191354318991) (lf 927837191354318991)) (lf 1482805) (lf 103972048106303450790821912) (lf 3391821)) (node (lf 50031738740763) (lf 1548349) (lf 1612345298024710182) (lf 3162491)) (node (lf 10805821596) (lf 15638143177) (lf 133605831098546) (lf 10603749406)) (node (lf 4094009387) (lf 1728595) (lf 3326235) (lf 548928)))) (node (node (node (node (lf 1630351) (lf 983107) (lf 1630351) (lf 1630351)) (lf 1360113478899417102) (lf 7852466261) (lf 3309867)) (node (lf 3422740499) (lf 30239992635415) (lf 1810525) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 614467) (lf 7315742819) (lf 9664503824)) (node (lf 56628540203047) (lf 5167996941) (lf 876603) (lf 1876003))) (node (node (node (lf 5033517067) (lf 133055269191766) (lf 5033517067) (lf 5033517067)) (lf 4362477615) (lf 1761367) (lf 3522871)) (node (lf 30238650343447) (lf 35737953558569) (lf 53332555800657) (lf 3457383)) (node (lf 87421577519247) (lf 12027736546106405347394) (lf 13429720636300764741676) (lf 786456)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 3227907) (lf 128654538260526))) (node (node (node (lf 43433863536651) (lf 15436914790) (lf 43433863536651) (lf 43433863536651)) (lf 63225475784723) (lf 53332287348821) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 3959840811) (lf 860261) (lf 3359091)) (node (lf 53330676293663) (lf 4899528713) (lf 64329148424243) (lf 10469769244)) (node (lf 1400875) (lf 53331750412361) (lf 3457297) (lf 12482773050))) (node (node (lf 82209907429036952849072136) (lf 4094107701) (lf 1794139) (lf 3490127)) (node (lf 120409073885339) (lf 35738221977629) (lf 127558852821158) (lf 3277179)) (node (lf 417827) (lf 1663051) (lf 13724918087124272316468) (lf 10603986974)) (node (lf 3288702989) (lf 50033618214931) (lf 3440927) (lf 786496)))) (node (node (node (node (lf 891803995751956616) (lf 13825253454) (lf 891803995751956616) (lf 891803995751956616)) (lf 97318524477583) (lf 7852433429) (lf 3457327)) (node (lf 5570453523) (lf 1396146124410372118) (lf 51133398229021) (lf 3473761)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 7181459499) (lf 9664659472)) (node (lf 100617059377319) (lf 7315628109) (lf 2007261) (lf 983075))) (node (node (node (lf 24740957921293) (lf 15369715802) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 1540279456911474710) (lf 3244349)) (node (lf 47830836371475) (lf 66524279136281) (lf 1585320401323032608) (lf 3342697)) (node (lf 87971601760398) (lf 13893181639) (lf 1067481769849749676) (lf 15704342552)) (node (lf 7046897705) (lf 1504246261309030414) (lf 3318163) (lf 12214337590))) (node (node (node (lf 13892722831) (lf 16242221170) (lf 13892722831) (lf 13892722831)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3162439)) (node (lf 17044376608779) (lf 103916399648939) (lf 1908965) (lf 3342709)) (node (lf 35736342732817) (lf 7047159881) (lf 13651113095330339110962) (lf 128653330300956)) (node (lf 129204361732267) (lf 5436465169) (lf 3277077) (lf 119859250413626))) (node (node (lf 114909770817677) (lf 7852236853) (lf 6241869851) (lf 3293523)) (node (lf 119859250954395) (lf 103916399599773) (lf 127008761233574) (lf 9663873040)) (node (lf 434221) (lf 50033081278475) (lf 16443416757) (lf 128653464518686)) (node (lf 7315234829) (lf 133605092925651) (lf 3178789) (lf 15704342592))))) (node (node (node (node (node (lf 548875) (lf 14630469699) (lf 548875) (lf 548875)) (lf 12685025453) (lf 133055269994707) (lf 3326245)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 121510733439131) (lf 3473751)) (node (lf 33537051025421) (lf 851282596235411612) (lf 8121032777) (lf 102264245534736)) (node (lf 1482925) (lf 129207314800843) (lf 1693419988130136120) (lf 12482723875))) (node (node (node (lf 13490069641) (lf 13825409102) (lf 13490069641) (lf 13490069641)) (lf 96218677297294) (lf 14295916693) (lf 3309875)) (node (lf 10182981059645284720658) (lf 101167352135846) (lf 121510733455517) (lf 3195235)) (node (lf 17044242358287) (lf 125358554317000) (lf 129207851638955) (lf 12214255640)) (node (lf 15503532199) (lf 15906480331) (lf 16443613405) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 827488) (lf 1171471) (lf 1171471)) (lf 97318457409704) (lf 118211661586583) (lf 3440961)) (node (lf 118209782210711) (lf 12416630964) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 35736342749213) (lf 14430101703) (lf 202317387923504) (lf 100066027552796)) (node (lf 12416589993) (lf 114363102478534) (lf 3482023) (lf 12214599734))) (node (node (node (lf 13892837519) (lf 15436021862) (lf 13892837519) (lf 13892837519)) (lf 102266796671155) (lf 66526963769417) (lf 3244363)) (node (lf 50029859659795) (lf 103366643826842) (lf 1612345848116297798) (lf 3473785)) (node (lf 53330676293657) (lf 14564335817) (lf 134156727894226) (lf 100066161770526)) (node (lf 128655344107691) (lf 114912858284177) (lf 3490073) (lf 128655343566906)))) (node (node (node (node (lf 1630345) (lf 15435874371) (lf 1630345) (lf 1630345)) (lf 1433647) (lf 6241820755) (lf 3326247)) (node (lf 3422724115) (lf 16443220149) (lf 120960977617050) (lf 3359067)) (node (lf 85835946946058649289785356) (lf 1441187618913386528) (lf 128108541542600) (lf 117657408552976)) (node (lf 1368103) (lf 1679437) (lf 942171) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 15369683030) (lf 2885804043) (lf 2885804043)) (lf 35737416622121) (lf 16443482325) (lf 3424567)) (node (lf 1237015) (lf 100617260679318) (lf 14832803997) (lf 3342691)) (node (lf 1288046537603203086) (lf 56630687899719) (lf 129207784521898) (lf 13825064984)) (node (lf 15503646887) (lf 14027432077) (lf 3162371) (lf 11677769774))) (node (node (node (lf 43433863553039) (lf 16241279072) (lf 43433863553039) (lf 43433863553039)) (lf 1466419) (lf 118761685827734) (lf 3547567)) (node (lf 48930482233367) (lf 4094124083) (lf 133056612303075) (lf 3482023)) (node (lf 53328528793625) (lf 5436416071) (lf 7852679251) (lf 113260167282716)) (node (lf 15637881001) (lf 113813011087502) (lf 3211529) (lf 128655075131446))) (node (node (lf 1187857) (lf 3825639475) (lf 14564376788) (lf 3359055)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 128108608643271) (lf 3187075)) (node (lf 10805805200) (lf 14564270217) (lf 2007157) (lf 113260301500446)) (node (lf 3020251149) (lf 50033618231379) (lf 3391773) (lf 13825065024)))) (node (node (node (node (lf 1368215) (lf 117661569302606) (lf 1368215) (lf 1368215)) (lf 1360113478899384334) (lf 5973385237) (lf 3326251)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332555817045) (lf 3375457)) (node (lf 103914654638235) (lf 680003) (lf 7315742795) (lf 126453501706256)) (node (lf 10846928735012546469922) (lf 6241787981) (lf 745531) (lf 15435874339))) (node (node (node (lf 1155085) (lf 14362280022) (lf 1155085) (lf 1155085)) (lf 3288719377) (lf 48934106587159) (lf 3359035)) (node (lf 47830836387863) (lf 35737953558553) (lf 53332287299617) (lf 3506535)) (node (lf 720663361889681550) (lf 12027736550504451858498) (lf 15906726093) (lf 827416)) (node (lf 3825606697) (lf 1695823) (lf 3252619) (lf 133052584837166))) (node (node (node (lf 43433863667727) (lf 15704342629) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 66526426882133) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 3959840795) (lf 893029) (lf 3178869)) (node (lf 18143888220177) (lf 5973352521) (lf 7718330419) (lf 10469810204)) (node (lf 32438747504683) (lf 5436465225) (lf 3490065) (lf 12482797626))) (node (node (lf 82209907429036952849055752) (lf 3825639445) (lf 6241869907) (lf 3539279)) (node (lf 120409073901723) (lf 35738221912093) (lf 1044962122311188646) (lf 3342715)) (node (lf 811043) (lf 50033081294923) (lf 13724904574675183108148) (lf 10604027934)) (node (lf 7315267629) (lf 63227757748243) (lf 3473695) (lf 827456)))) (node (node (node (node (lf 40133852274697) (lf 15369617486) (lf 40133852274697) (lf 40133852274697)) (lf 792729753094504590) (lf 102762974726248130400632852) (lf 3506479)) (node (lf 82814444134824463330082835) (lf 101717107957911) (lf 53332555767837) (lf 3490145)) (node (lf 121506572230797) (lf 1679561) (lf 7181262891) (lf 10469212184)) (node (lf 11745435815) (lf 7315496973) (lf 2007229) (lf 100067235512366))) (node (node (node (lf 42333143965709) (lf 126458467762266) (lf 42333143965709) (lf 42333143965709)) (lf 4362477609) (lf 1540279456911376406) (lf 3277117)) (node (lf 47832446984211) (lf 35737953542169) (lf 1585320401054597152) (lf 3178861)) (node (lf 87421510402190) (lf 127008023060679) (lf 7315726385) (lf 16241279000)) (node (lf 7046766601) (lf 1504245711217672206) (lf 3326211) (lf 12214362166))) (node (node (node (lf 96217938927759) (lf 983141) (lf 96217938927759) (lf 96217938927759)) (lf 102816619602099) (lf 66526426882121) (lf 3211591)) (node (lf 32437673631771) (lf 103916399648923) (lf 1941733) (lf 3252619)) (node (lf 53328528777233) (lf 7047028745) (lf 134706483716307) (lf 133051376877596)) (node (lf 129205167038635) (lf 6510223437) (lf 3293461) (lf 12483035194))) (node (node (lf 114910844690577) (lf 7852171285) (lf 6107586587) (lf 3342675)) (node (lf 119859250970779) (lf 12685107373) (lf 1908841) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 1103514964915290292) (lf 133051511095326)) (node (lf 11879686315) (lf 133605361361107) (lf 3195173) (lf 16241279040))))) (node (node (node (node (node (lf 1161964990027153418) (lf 786499) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 11879686285) (lf 133055538430163) (lf 3162407)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 121510733373595) (lf 3490135)) (node (lf 51131384569883) (lf 35738222010417) (lf 8121032745) (lf 9664200720)) (node (lf 1876141) (lf 119860593524939) (lf 1693419987324829752) (lf 524323))) (node (node (node (lf 13490266249) (lf 119861129461846) (lf 13490266249) (lf 13490266249)) (lf 1450033) (lf 14832836821) (lf 3326259)) (node (lf 10182981059645553156114) (lf 101167352135830) (lf 14832853197) (lf 3228003)) (node (lf 1288047087694594070) (lf 1630279) (lf 129758144512202) (lf 12482723864)) (node (lf 12282355879) (lf 13758980237) (lf 16443613373) (lf 117659421818926))) (node (node (node (lf 17043571204107) (lf 1876064) (lf 17043571204107) (lf 17043571204107)) (lf 97318457409680) (lf 118761685926086) (lf 3473729)) (node (lf 14429905047) (lf 12416630952) (lf 133606435250403) (lf 3375473)) (node (lf 53328528793629) (lf 15503843527) (lf 202317119488048) (lf 102265050841116)) (node (lf 11879653513) (lf 936862535504150670) (lf 3514795) (lf 12214640694))) (node (node (node (lf 13892968591) (lf 133056611369066) (lf 13892968591) (lf 13892968591)) (lf 133053122248883) (lf 53332287234073) (lf 3293515)) (node (lf 32437673615371) (lf 103366643761306) (lf 1612345848116297766) (lf 3506553)) (node (lf 53330676293649) (lf 15638077641) (lf 134156727894194) (lf 102265185058846)) (node (lf 1417261) (lf 114912791199944) (lf 3522841) (lf 133053390143546)))) (node (node (node (node (lf 1237135) (lf 15704342595) (lf 1237135) (lf 1237135)) (lf 26941189316623) (lf 7852433491) (lf 3162411)) (node (lf 5570207763) (lf 16443154581) (lf 120960977551514) (lf 3539291)) (node (lf 85837127537679366701088780) (lf 1441187618644951072) (lf 128108407095464) (lf 119856431841296)) (node (lf 30239724216359) (lf 6241755211) (lf 942139) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 3288719401) (lf 16443416725) (lf 3473719)) (node (lf 17044108140563) (lf 1515577) (lf 14832738461) (lf 3359079)) (node (lf 88521357615255) (lf 56630687948871) (lf 1941613) (lf 14362001432)) (node (lf 1384489) (lf 15906611405) (lf 3187075) (lf 15369355310))) (node (node (node (lf 25840603750411) (lf 983136) (lf 25840603750411) (lf 25840603750411)) (lf 32439284441139) (lf 118211594469526) (lf 3178821)) (node (lf 31337759301641) (lf 4094124075) (lf 1876069) (lf 3506545)) (node (lf 35736342749201) (lf 5973286983) (lf 7852679219) (lf 117658213859356)) (node (lf 15637749897) (lf 1712209) (lf 3293449) (lf 133053121708086))) (node (node (lf 44532435656719) (lf 4094074931) (lf 14564376776) (lf 3440975)) (node (lf 102815008792731) (lf 35738222026797) (lf 127008828350631) (lf 3219847)) (node (lf 319523) (lf 15638012041) (lf 66528306159701) (lf 117658348077086)) (node (lf 7315234859) (lf 63227757764691) (lf 3359007) (lf 14362001472)))) (node (node (node (node (lf 1630359) (lf 119860592590926) (lf 1630359) (lf 1630359)) (lf 1360112928808026126) (lf 7852499029) (lf 3359023)) (node (lf 3422773267) (lf 1396146674501828630) (lf 53332555817037) (lf 3408225)) (node (lf 121506840682651) (lf 811075) (lf 7315742763) (lf 128652524994576)) (node (lf 10847144907794660253730) (lf 7315529805) (lf 1702423338423107642) (lf 15704342563))) (node (node (node (lf 15944059559947) (lf 14630518874) (lf 15944059559947) (lf 15944059559947)) (lf 35737416605713) (lf 48934106488855) (lf 3440955)) (node (lf 47832447000599) (lf 66524816023607) (lf 1585320401323098192) (lf 3539303)) (node (lf 87971601793174) (lf 118211393167559) (lf 15906726061) (lf 1875992)) (node (lf 3288670217) (lf 1504246261309063238) (lf 3285391) (lf 11677925422))) (node (node (node (lf 10671497359) (lf 15705350250) (lf 10671497359) (lf 10671497359)) (lf 63225878470707) (lf 53332287348809) (lf 3293509)) (node (lf 1269787) (lf 3959775259) (lf 958565) (lf 3277173)) (node (lf 35736342732825) (lf 7047094345) (lf 7718199347) (lf 15369207836)) (node (lf 90068884532266470469812234) (lf 6510223439) (lf 3522833) (lf 113262180548666))) (node (node (lf 88520417992845) (lf 7852204085) (lf 6241869899) (lf 3162451)) (node (lf 102265185861787) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 3416479)) (node (lf 368681) (lf 43435877294091) (lf 16443662549) (lf 15369224222)) (node (lf 4094009357) (lf 102158438020455122562727954) (lf 3490079) (lf 1876032)))) (node (node (node (node (lf 1188989886728896521) (lf 126457662455886) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 96768768688294) (lf 14564368595) (lf 3522863)) (node (lf 15944596496403) (lf 101717107859607) (lf 53332555702301) (lf 3514795)) (node (lf 8117414157133615939732) (lf 1745097) (lf 130307900334283) (lf 10603446296)) (node (lf 127005338443943) (lf 100344827939109294114947084) (lf 1941725) (lf 102266258800686))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4362477585) (lf 1540278906820018198) (lf 3350935)) (node (lf 47832447049751) (lf 66524816023605) (lf 1859683) (lf 3244397)) (node (lf 1318945) (lf 14430052551) (lf 7047094321) (lf 983064)) (node (lf 11879653543) (lf 114912858300615) (lf 3350935) (lf 113261912113206))) (node (node (node (lf 113810124972175) (lf 1876088) (lf 113810124972175) (lf 113810124972175)) (lf 133602945179827) (lf 66526426882073) (lf 3293511)) (node (lf 50029859676187) (lf 103916399583387) (lf 2007269) (lf 3375481)) (node (lf 53330676293661) (lf 14027399367) (lf 134706483716275) (lf 10469965852)) (node (lf 129205167055019) (lf 6510223433) (lf 3326229) (lf 12483076154))) (node (node (lf 6493974569610265067656) (lf 93091568025198314593337364) (lf 6107521051) (lf 3391829)) (node (lf 1286173) (lf 12685107357) (lf 8121032807) (lf 86871082516496)) (node (lf 1417385) (lf 120410416455883) (lf 66527500640313) (lf 10604183582)) (node (lf 12684992683) (lf 133605361377491) (lf 3227941) (lf 983104))))) (node (node (node (node (node (lf 1237129) (lf 827459) (lf 1237129) (lf 1237129)) (lf 15906250925) (lf 133055538446547) (lf 3211559)) (node (lf 1543675923) (lf 12685090997) (lf 120410684874907) (lf 3539287)) (node (lf 51129237020685) (lf 1441187618913452080) (lf 108807751456828358694338600) (lf 9664225296)) (node (lf 1876149) (lf 128656686547147) (lf 13872496542763149099064) (lf 548899))) (node (node (node (lf 2885787659) (lf 14362083414) (lf 2885787659) (lf 2885787659)) (lf 35737416622125) (lf 16443449557) (lf 3424565)) (node (lf 117110136348821) (lf 828762948696850582) (lf 121510733389981) (lf 3260771)) (node (lf 1288047087694594062) (lf 47834058006599) (lf 129758144512170) (lf 524312)) (node (lf 127005875364007) (lf 14832771277) (lf 16443482301) (lf 119858445107246))) (node (node (node (lf 25840603766799) (lf 15435874400) (lf 25840603766799) (lf 25840603766799)) (lf 97318457376912) (lf 972895731106496662) (lf 3506497)) (node (lf 117659959279767) (lf 12416614568) (lf 128658297356515) (lf 3441009)) (node (lf 18144022437905) (lf 15503909063) (lf 1990771) (lf 10469507100)) (node (lf 15637815465) (lf 114363102478478) (lf 3547567) (lf 15369420854))) (node (node (node (lf 113811198828687) (lf 15704457322) (lf 113811198828687) (lf 113811198828687)) (lf 133053390684339) (lf 66526963769369) (lf 3342667)) (node (lf 50029859659787) (lf 102816283967642) (lf 1612345848116068390) (lf 3539321)) (node (lf 88521357631633) (lf 14027399305) (lf 134156727763122) (lf 10603724830)) (node (lf 3288703019) (lf 114912656949392) (lf 3244315) (lf 12483231802)))) (node (node (node (node (lf 1368207) (lf 16241279043) (lf 1368207) (lf 1368207)) (lf 1360113478899417126) (lf 6241853525) (lf 3244331)) (node (lf 1812127763) (lf 1499191) (lf 120410617757850) (lf 3244381)) (node (lf 85837127663781805736280084) (lf 581699) (lf 1925227) (lf 9664462864)) (node (lf 56628003282983) (lf 7315497035) (lf 876635) (lf 786467))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 9003002018649834406036) (lf 3506487)) (node (lf 47830433718291) (lf 35737953558581) (lf 995415378645057692) (lf 3424615)) (node (lf 88521357582479) (lf 12027664488512367419458) (lf 7315742797) (lf 14630469656)) (node (lf 3288670247) (lf 14832738445) (lf 3219847) (lf 126455514972206))) (node (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 63225610018867) (lf 1777753) (lf 3195205)) (node (lf 31337759285257) (lf 4094124059) (lf 827491) (lf 3539313)) (node (lf 53328528793617) (lf 7047028807) (lf 64329148555347) (lf 119857237147676)) (node (lf 8560118009301034123400) (lf 5436465229) (lf 3293453) (lf 12214796342))) (node (node (lf 82209907429036952849072140) (lf 7852171315) (lf 14564360392) (lf 3457359)) (node (lf 120407194837147) (lf 35738222026781) (lf 127558852821190) (lf 3244411)) (node (lf 352291) (lf 8560262142083443769480) (lf 66528306159669) (lf 119857371365406)) (node (lf 4094042157) (lf 47834460741651) (lf 3408159) (lf 14630469696)))) (node (node (node (node (lf 1630375) (lf 13825212494) (lf 1630375) (lf 1630375)) (lf 97318524510375) (lf 6241820693) (lf 3440943)) (node (lf 5570256915) (lf 1396146674501730326) (lf 53332555816989) (lf 3440993)) (node (lf 103914386186389) (lf 696397) (lf 7181459531) (lf 133050571571216)) (node (lf 10847144912192706764834) (lf 5436448781) (lf 2007277) (lf 16241279011))) (node (node (node (lf 42333143932939) (lf 14630559834) (lf 42333143932939) (lf 42333143932939)) (lf 4362477613) (lf 1540279456911474758) (lf 3473723)) (node (lf 30238650327059) (lf 66524279136297) (lf 1585320401323098144) (lf 3211625)) (node (lf 87971601793166) (lf 127007486189767) (lf 15906480301) (lf 15435874328)) (node (lf 7046832169) (lf 1504246261309063182) (lf 3293443) (lf 102266795671606))) (node (node (node (lf 11745239183) (lf 16241279077) (lf 11745239183) (lf 11745239183)) (lf 63225610002451) (lf 66526963769431) (lf 3342661)) (node (lf 17044376608787) (lf 11584825526706189451290) (lf 1876195) (lf 3309941)) (node (lf 53328528777241) (lf 5436416009) (lf 63228563054643) (lf 126454307012636)) (node (lf 102816082665643) (lf 53331750412305) (lf 3391763) (lf 117660227125306))) (node (node (lf 97317584773261) (lf 4094074901) (lf 51133398212635) (lf 3277139)) (node (lf 119857371906203) (lf 12685107381) (lf 127558852591782) (lf 3383707)) (node (lf 434217) (lf 58829979639883) (lf 16443662517) (lf 126454441230366)) (node (lf 7315365933) (lf 120410953392339) (lf 3522847) (lf 15435874368)))) (node (node (node (node (lf 1188989886728962057) (lf 128656685744206) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 96768768688270) (lf 14832804051) (lf 3162419)) (node (lf 29139004497941) (lf 100617327796375) (lf 12839352759550854397980) (lf 3539297)) (node (lf 8117414155484147122316) (lf 1745101) (lf 130307900334251) (lf 286744)) (node (lf 12282306727) (lf 14027432139) (lf 1941693) (lf 11677466670))) (node (node (node (lf 112161729937549) (lf 133055537627226) (lf 112161729937549) (lf 112161729937549)) (lf 97318524526737) (lf 119311441748167) (lf 3375425)) (node (lf 12282224791) (lf 66524816023593) (lf 63229100089443) (lf 3309933)) (node (lf 18144022470681) (lf 15503794375) (lf 202317388120144) (lf 86871887822876)) (node (lf 12416524455) (lf 114912858300559) (lf 3416479) (lf 117659958689846))) (node (node (node (lf 113811198713999) (lf 128658296356966) (lf 113811198713999) (lf 113811198713999)) (lf 133603213615283) (lf 66526963769429) (lf 3342663)) (node (lf 50031738724379) (lf 102816351084699) (lf 1892455) (lf 3424633)) (node (lf 35736342700049) (lf 14564270279) (lf 134706483585203) (lf 10603487262)) (node (lf 102266259734699) (lf 6510223377) (lf 3375385) (lf 15369453626))) (node (node (lf 7674566190327676371080) (lf 12416622771) (lf 12765561280206010400794) (lf 3359063)) (node (lf 33537051025429) (lf 12685058205) (lf 7047274569) (lf 95667175669776)) (node (lf 1482921) (lf 129206509478091) (lf 1693419988130267224) (lf 11677319203)) (node (lf 11611234445) (lf 1089990970954121427) (lf 3260709) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c2435c3fd0889 0x8f43cf486d89a6 0x8c4382486f8466 0x14c2438c86f0dfe) (w 0x21ce29f854503e6 0x21ca43ac3d50769 0xc8a439c53f09a6 0xf241bf887786c6)) (q (w 0xf341e348798796 0x21ee1c5837f10e6 0x21f61e5835d078d 0xf8c2a2823d0e31) (w 0xc94271487f879a 0xc8c43f83c91103 0x21ee36486b110f6 0x84243fc8710a89))) (q (q (w 0x1bdc3564883808e 0x17b2443c63f110b 0x222e31f88898dee 0x1b8430b488d824a) (w 0x83c448c6af111f 0x1ed40c884e91127 0x213244ac8630f9e 0x1cda44bc84709fa)) (q (w 0x226e27e889988ce 0x49244ec6f70c7d 0x1df43f3815101d2 0xf841e3489f9082) (w 0x16042e186e29143 0x1f0c27182b50d62 0x1922451c847109a 0x229618686498b8e)))) (q (q (q (w 0x229e35786e10be1 0x22664318899108d 0x17d418685c50c8d 0x22ae06a82e29153) (w 0x17242f68125113e 0xacc11e830d0c7e 0x1df439e871902a2 0x1b8436f489f8f9e)) (q (w 0x1604457c643115b 0xad411e830d1163 0x1c7439186f902a2 0x22ce44f84fd08ce) (w 0x22d636f86e10d8d 0x8f42c088b78a8a 0x1f0c3878897056a 0xf341f188b3109a))) (q (q (w 0x30427c83c91132 0xc8c00980c5001a 0x156c055852506fe 0x21ac222844b0abe) (w 0x15ac26e844f0686 0x22ce2ba859b0b2e 0x1c3c45cc23d0619 0xf243b883e30292)) (q (w 0x1f6a45dc00d0182 0x22ec19148bd81d2 0xd8c23748bf86fe 0xf0c2ad84451183) (w 0x230e2ba85970a4a 0xdfc19182c11175 0x131427748bb89ba 0x231e27d8897118b))))) (q (q (q (q (w 0xf24464c00d0895 0x23361b283691197 0x1643d488710421 0x112c43c804300ca) (w 0x165c29381d11176 0x190c36e85c90c2a 0x231c2c386df0b82 0x22cc39882c10ad6)) (q (w 0x230c26e8575109a 0x156c45f844c9177 0x1b7c2e086431176 0x1cc416088c30b0e) (w 0x22cc2ba856b09ba 0x185245dc8c7109a 0x84436e88bf8dee 0x1cdc39084fd0afe))) (q (q (w 0x161c27e87ae919f 0x170430a86df0422 0xc3431f86430b92 0x233e46781630582) (w 0x1df439e80b1113d 0x233e43888cf0f9e 0x233a468c8890db9 0x164031800f0556)) (q (w 0x21e4220804300ca 0x1a5a467c56b09ba 0x12ec469c6df0dc2 0x12ea46bc58311ab) (w 0x8f42a248d982a2 0x23643bb86fd09fa 0x161a46dc6970d8e 0x1ddc38e84fd0582)))) (q (q (q (w 0x237627e857e8b0f 0x237441d80e90fc1 0x17b409280d505c6 0x54446c86930b92) (w 0x236c2e086df0b0e 0xdbc1e683e3113e 0x2ac00380c50182 0x15ac2af88cf0896)) (q (w 0xe0c45d88b30b36 0xdfc19188cd09de 0x74446184dd0aea 0x21e21b7c5970a4e) (w 0x161e222844d001a 0xdbe2ba84dd06de 0x4a443cc8890d25 0x22ce2c987e6913f))) (q (q (w 0x164c3b248bb9082 0x1bdc36e48c38ede 0xdbc2ad8586919f 0x160a1b7c57509ba) (w 0x160a2c3c7370582 0x237246fc5c10dbe 0x1a4a46dc8db115a 0x221436e48e18dee)) (q (w 0x13f446e84e311c7 0x18ce37b863291cb 0x1ac2473c3df0e25 0x8c444a48e98b86) (w 0xd0c1b748eb8f6a 0x23b62c987d686df 0x98c0c881dd0f49 0x98447648ef8f7e)))))) (q (q (q (q (q (w 0x13f427388ef91de 0x237436e85c90d5a 0x130c47784e491e3 0xcbc32d85af0d46) (w 0x1b742e486ad11e2 0x1e2c2a384fd11ba 0xf22351c8291002 0x13bc1b288ef801e)) (q (w 0x20b4478c33709f2 0x15dc1d9856b0d46 0xe0c41285271066 0xdfc191834906de) (w 0x13742ba85970a4a 0x1a8c20085688d47 0xdbc29283830aea 0x227430a46a38b2e))) (q (q (w 0x23ce4678628913b 0x1a8c47ac4670e59 0x1a8e1b788271066 0xf2a47bc8f511b9) (w 0x23ee29188f9801a 0xaac47d82e111d9 0x138c27283250316 0x23dc36e85c90d5a)) (q (w 0x1222476c4fd097a 0x77417048f78706 0x6442c987a50fae 0x1b742e486ad09ca) (w 0x1efa47ec2b50b02 0x23dc41288fd11da 0x156c2ae882d09fa 0x209c35184bd098a)))) (q (q (q (w 0x16642b5836f1066 0x119c46c436f8b36 0xf0c39c8779079a 0xf2a351c4430186) (w 0x62c2738325001e 0x4a2476c4fd0556 0x1ce43bc804302c6 0x2ac22180c30796)) (q (w 0x23b62f686ad11da 0x1a8c2c082ad0549 0x23b42e486930dba 0xd9428646a389fa) (w 0x13e427783c30342 0x1374351885f0682 0x1a8e42488670ad6 0xd94476c1c10a19))) (q (q (w 0xd0427c84ef0786 0x1941e6887e91fb 0xd0c1e583c300b2 0x160436f85c10d8e) (w 0x15a435187cb056a 0x217c43384fd0ad6 0xdbc26e882f11fa 0x23fe46083c28d47)) (q (w 0x119c39c4901888a 0x54425b490391ba 0x17422f84930ef2 0xf741e387150632) (w 0x1aec43983cd07be 0x130c35085ad0c9a 0x1ab434b86c709c6 0x1b7436f85c90b82))))) (q (q (q (q (w 0xcd4191838b1206 0x1a8c2af8901064a 0x1e542ba85470ad6 0x13f44248853101a) (w 0x20bc47e885f10ce 0x1222351c36f09ba 0x1a8c41e887387fa 0x1a8e1b7882f0b32)) (q (w 0xf2447ec39f10ed 0x1114226800d1203 0x15d426e83431207 0x2416351836f105e) (w 0x113c1ef88db10bd 0x3c225871509f2 0xf24006805900c6 0x1bdc36248db873e))) (q (q (w 0xd0c46d8388920f 0x15ac351890507fa 0xdbc417884910ce 0x111448188fe8d47) (w 0x1a8c263855b0682 0x15d426e836f105e 0x69c10987b086df 0x13ec3e584f70316)) (q (w 0x160c2bf885f056a 0x170430a86df11ba 0x12ec34986970b92 0xc8a351c165047a) (w 0x23fe1f088db87c6 0x10c1e686a30e2a 0x15ac26e83cb0786 0x6240f2817a9207)))) (q (q (q (w 0xaa42dc81a10c02 0x140c18c87cb0caa 0x6e415682b5057a 0x15fc1f580ab10be) (w 0x10dc21d88dd0b06 0x17242e0867f0dbe 0x59425d86930d2e 0xc8c1c583e10e2a)) (q (w 0x15ac26e83cd06ba 0x115c429880d0f2a 0xec419145b9864a 0x1bc42f8033066e) (w 0x170c36f85d111ba 0x12ec34b86990b82 0x15ac26e8165047a 0x49c23d84368067))) (q (q (w 0x1724482c5ed0cfe 0x1de40a888d90d26 0x115c019871500ba 0x1ce2019c043064a) (w 0x18fc18689098582 0x8c40a889050b92 0x17c02e87b10ef2 0x10c01983df0e2a)) (q (w 0x240c19285b9078e 0x16642cb8489107a 0x219c22b85770aea 0x160a019c36f1092) (w 0x16e62b586dd1212 0x2394482c34510bd 0x19342d686a10986 0x15ac1ee83db0632))))))) (q (q (q (q (q (q (w 0x214c40687950a8e 0x23744824909864a 0x12ec34b85c10dbe 0x19fc21b83eb1212) (w 0x115c2b585b90b92 0xc941b7884910ce 0xdf419c83228b73 0x1de400a8138920b)) (q (w 0x20f42dc813d02a2 0x15d426e83c1120a 0x1a8a1e0c0331092 0x10c02c871507be) (w 0x13dc0d587ca8b73 0x23742c1885f056a 0x12ec34b85c10dbe 0xf8c1b2871502ca))) (q (q (w 0xf241e6839f0646 0x16e62b584dd0b72 0x115c2ba80330782 0xce1b7884910ce) (w 0x1b921e0c5b91205 0x217c34288dd0b8a 0xf041928345086e 0xcc1f484570ad6)) (q (w 0xdbc2ba88671092 0x59415a88d68067 0x115c47287130f92 0x16e644b88a28783) (w 0xf0447581dd1175 0xf8447b82ab0b72 0x12f42ad855d079a 0x14a429283c703a2)))) (q (q (q (w 0x54008832306fe 0xc941a28339002e 0x15d42cc856b09ba 0x19444a43c18b2e) (w 0x16e629483cb03a2 0xd9e1df83670031 0x22ca1dfc5c70bed 0x23dc420852305c2)) (q (w 0x1a8e2cd85990ab6 0x23ac35181d10a4d 0xc8c1b383c900ca 0x165c26e85b906fe) (w 0xd9e155823d0aea 0x236a2dcc3830801 0x1641e583c906fe 0x225636d86bc8d47))) (q (q (w 0x228e0bd85310bfa 0xc6429888950ca1 0x114424a81f7112b 0xc2c25d84b90a86) (w 0x22ce31f86930d8a 0x1b342e9c69d0ba5 0x7d400f854300e6 0x9c417a817503ee)) (q (w 0x7d611e830d0616 0x14c400f81f900e5 0x1b2443d85430a02 0x7d432285c30ba2) (w 0x16cc2e586390d7a 0xc6432786510b5e 0x11642288495092e 0x164c40884bb0972))))) (q (q (q (q (w 0x216c0b2823d07be 0x10e423d810c83eb 0x7c22c80cd019e 0x14c424b803b00e6) (w 0x172c31c86bd05ea 0x17ec2fe85af0b66 0x140413881f702f6 0x15142a1830d0616)) (q (w 0x17ac2e886c90c8e 0x1a6c2df85c30b8a 0x19fc0fa86950d32 0x164c40888b30b92) (w 0x216c0b2823d07be 0x77411140738f32 0x83a086c1a5019f 0x1ed43e781f58322))) (q (q (w 0x15a40e881dd04c2 0x172425e86150a4e 0x1f9c40888b300e6 0x59411e83df0b26) (w 0x744172407390b6 0x1854093821101aa 0x1ed445985c90bda 0x10c03180650efa)) (q (w 0xd242c987e700e6 0xdfc20088410646 0x216c40884310706 0x1ce1ef823d02ca) (w 0xcac10888bf1165 0x23dc1b387b51082 0x15740218065001e 0x74447d84bd0ab6)))) (q (q (q (w 0x1cc29485250796 0x1c640b2823d07be 0x204442d8863109a 0xf04351859b0b32) (w 0x15d4019859706de 0x22dc46e407389ba 0x15ac27e823d07be 0x1b7c2c3432b88ae)) (q (w 0x239c25d86970b82 0x59422b856b0656 0x12242ad85248657 0x16642cb838306cf) (w 0x436032810c8a03 0x15d41e086a30655 0xb943ed432b89ba 0x84406a80e903a2))) (q (q (w 0x1dc43d4814d024e 0xf24021806300ca 0x18543638545079a 0x1b7c2e485c10bda) (w 0x1b122c3c23d0dba 0x117439845af917e 0x20d42c388dd0b67 0x15ac19588c7108e)) (q (w 0xcae1e085010b36 0x49c2c3c0d505c9 0x84437e81d102a2 0xf341e4804300c6) (w 0x16fe43886ff0a8a 0x774293855d05c1 0x165c2c987030b7e 0x1404386870f0b36)))))) (q (q (q (q (q (w 0x18e613082e08b7f 0x17b430a86c70b7d 0x1b7436f85c90b82 0x1c4c22b84fd0afe) (w 0x15ac039832b0e1e 0xcc1b783c10d46 0x1432039c4dd0aea 0x13bc27c81c111e2)) (q (w 0x13741e08073098a 0xc32019c36f0066 0x1b2c2f940738462 0xc941e5432b8c32) (w 0xf0619283c886df 0x20d22dfc5931075 0x164c3e845ed8b26 0x12ec0b0872690f7))) (q (q (w 0xce4351870507be 0x237436f85c10d2e 0xdfc191856b0fee 0x15d43fc85970a4a) (w 0x1fc43fe845709ba 0x185410a48b38066 0x76402185c90f3e 0x15fc0c483c90dba)) (q (w 0x13ec0e083650316 0x22cc19b84ef09f2 0x1fc42bb856b08ae 0xc8c29381d10ffa) (w 0x1fe42cb852506fe 0x185626e85750066 0x22ce1ef81610975 0x1a5c45986a30e09)))) (q (q (q (w 0x119c46e86df0b82 0x233427787270fee 0xc8c30a87ed066a 0x15ac26e852506fe) (w 0x1fe43fe85750b2e 0x21ea30ac0330fe2 0xf0a351c52305c2 0x882351c6a311fe)) (q (w 0x894437876700ce 0xf7c25d8545029e 0x13940c586a30e0a 0x170435686970d8e) (w 0x1b7436f83250b92 0x15ac26e88dd11ca 0x1c9a351c4fd097a 0x15743fb86a308ce))) (q (q (w 0x14043f78615098a 0xcc3f887f90ffa 0x1f62019c5750b36 0xf2a280c58f0b22) (w 0x72c15146159202 0x21fa351c1a109ee 0x534387487b89fa 0x115c47a487f82a2)) (q (w 0x151245bc13d0976 0xc3425d857d8afa 0x231e31f86930d8a 0x20ea466c1a909ed) (w 0x187a46dc8250682 0x30c09d461f8dd6 0x23ae15a829291cf 0x8b611685050a81))))) (q (q (q (q (w 0x23c61ae83630895 0x23ee29f89070d59 0x1614480c8b50a81 0x241619581269207) (w 0x24260a580b10251 0x1d3c3a583830eb1 0x243620e88fc9217 0x4a2487c1a709e1)) (q (w 0x244e18589119116 0xb8a48ac2fd0fa1 0x19c09b491785fa 0x246e34e869a9233) (w 0x247e25c891d8c8e 0x19c2337c6cb0cdd 0x248630d86718d3a 0x12e2491c5c10c55))) (q (q (w 0x1bdc345492590f2 0x247e48f830a8d17 0x180c18c85bd0cad 0x24a61a083c2924f) (w 0x24ae252837d0919 0x84c30cc5c30c31 0x1bdc314492d8c8a 0x24c64578582925f)) (q (w 0xa5c499c92f0c7d 0x24de2e2862e926b 0x1a0249cc5f5052e 0x24ee2f886818dc2) (w 0x1bdc33f493d8876 0x17c24a0c6dd127f 0x171c36749439246 0x24dc14c49458a8a)))) (q (q (q (w 0x185c10949378bea 0x171e2e3861c928f 0x20ca4a4c6810cd9 0x252e3f687bf056a) (w 0xc8a4a6c1a70555 0x115c3e7494f894a 0x1a4a4a8c7c30f7e 0x17142fa4953927e)) (q (w 0x17d615a884c8b8b 0x18824aac7c30fe2 0x16d62ff82590b6a 0xc624abc82b0311) (w 0x16f430149598c9a 0x9cc32b85bd82f6 0x13742b242738632 0x1a4a4adc4d70c07))) (q (q (w 0xc2a4aec213117e 0x3cc09d495f923a 0x258e0ee821c92c3 0x4ea4b2c1dd0a51) (w 0x1314293496780ce 0x25ae496830a92d3 0x1a4c4b6c6f70cd5 0x139a4b8c3b912df)) (q (w 0x19bc2f949738d5e 0x25ca4bbc3b912eb 0x23a434145c18b82 0x18ae447862a92e7) (w 0x20f2447c93d0251 0x25e628087e30b26 0x13da4bdc6e10cd9 0x69c111497d834e)))))))) (q (q (q (q (q (q (q (w 0x1d6c17787e492ff 0x260e27e84e69303 0x158a4c2c8a90251 0x4a24c3c4d709ba) (w 0x1d5a4c4c2130656 0x262e3f0877701b6 0x1ed24c6c5c30d91 0x14a24c7c7a508ae)) (q (w 0x1612104c1fd0412 0xf224c8c53f116a 0x5fc1614993868a 0xe7c1c442c3858a) (w 0x1b4637b86d0858b 0x122c24783a1070d 0x1f040c8883a932b 0x266612582e0932f))) (q (q (w 0x16124cdc3430795 0xf341e4499d8dba 0x9fc14382e2933f 0x268e07981369343) (w 0x8524d2c1630e59 0x1bac2d5462b8c56 0x5ec00285f9134f 0x26ae27d85809353)) (q (w 0x1c0a4d6c56d0b05 0x26be3ea876500ba 0x26c607980550e19 0x1cc24d9c4670b05) (w 0x18fc18549b58582 0x84444e830a936f 0x16b42d580049373 0x172431482948b57)))) (q (q (q (w 0x172600a83c88b5b 0x26ee14b88f30b09 0x1cb24dec1fb03c5 0xba418449bf8582) (w 0x270e171863f1383 0xacc4e2c2b50e79 0x1e6c15a879e938f 0x272e079848a9393)) (q (w 0x77a4e6c2b90e39 0x160a4e7c0f100ca 0xe0c29249d18572 0x26ce15c89b293a7) (w 0x13224eac19109d1 0x18c09c44c989ae 0x27662e1862c93af 0x7444edc52d0a4d))) (q (q (w 0x277e1c183ca93bb 0xc344f0c93311d5 0x279615a830c93c7 0x279e1ef82330a89) (w 0x19aa4f4c4fd0b09 0x27ae2a28907920e 0x8822e1c5c30c89 0x77410f49ed802e)) (q (w 0x170e2e186c893df 0xae439549f1861a 0x27d61ef854493e7 0x12244a7c4a1129d) (w 0x27e6213857a93ef 0xc244fdc9330529 0x7f4101821e93fb 0x28060de821e93ff))))) (q (q (q (q (w 0x100a4ecc9d90d61 0xf8c0b54a038842 0x281e2d78210940b 0x160a33ac6eb0ce9) (w 0x1bac3304a098ad6 0x282e1c1848e8cc3 0xb8a506c4fb0b09 0xd1427949c19382)) (q (w 0x283e49f86c489e7 0x4ea508c2b90ff9 0x28560318a138026 0x4ea50bc3350895) (w 0x3bc0b54a19890e 0x28761fe848e9437 0xf2a50fc6e10d5d 0x5c2264a218682))) (q (q (w 0xc8a512c0131447 0x19c1e34a27884a 0x28ae03187ea9453 0xf2a516c0170895) (w 0xd7c2244a2f802e 0x233e467866a9463 0x922519c3a10915 0x24342254a358306)) (q (w 0xae415487b8921b 0xd0c2264a37855a 0x28ee0be82c69473 0x160a51ec41f0645) (w 0x5f41224a3f88ba 0xdf41e24245848e 0x139c4ec8296848f 0x27662b58580878b)))) (q (q (q (w 0xf2a503ca070a85 0x251430e4a4180ce 0x251636385448c3b 0xc6400289a70c99) (w 0x290e25e8564934f 0xb9a522c2610555 0x249c0bd4a4784c2 0x29260c88736924f)) (q (w 0x12da263c4d7098d 0xf7c25d495f92be 0x293634e86cc9497 0x1232527c3fd0891) (w 0x158a528c4a50702 0x294e1fd848b0856 0x12da52ac3830785 0x28c42264a5788b2))) (q (q (w 0x16d62da817a9463 0x20252cc26f0a9a 0x10e21d7c3a7075e 0x12da52dc1251276) (w 0x28cc2474a5d90f2 0x297e05981249467 0x13da530c2610ad1 0x1222531c36506ba)) (q (w 0x250c0944a65870e 0x157c2bd4a67852a 0x24c41844a69850a 0x29ae07982e29263) (w 0x158c27d856b0afd 0x254c25d4a6d89de 0x269a538c43b14df 0x123a539c3f107d6)))))) (q (q (q (q (q (w 0xa2c1704a75870e 0x21e425d428b850a 0xf5c53cc12714ef 0x36c0924a7b8092) (w 0x119c46a858494fb 0x116449e48d589fa 0xe1253fca5f0166 0x1132540c32307ee)) (q (w 0xcc2b34a838682 0x28065008222950b 0x164c54282610f39 0x14cc2924a878b1e) (w 0x1a6a545c37f1513 0x292c43d8a4d949a 0x1e7c37f83df02ca 0x2a3e1be88a0951b))) (q (q (w 0x4da548c2610ac9 0x2a4e02e816701da 0x159a54ac0ef026d 0x52c3904a978496) (w 0x2a6e4b783b49533 0x15ac54b4a9d8976 0xb9254bc583052a 0x250c14a4a9f85d2)) (q (w 0x2a8e05a87209543 0x19fc092847b0871 0x1a4c32586f70bee 0x17de05e847b8d3e) (w 0x492552c93b0251 0xf5429f4a7794ee 0x24f649e8124954f 0xf4425d4aa9817a)))) (q (q (q (w 0x2ab60a287409557 0x2abe35484c309c5 0x1d02558c5930f39 0x12da559c49705fa) (w 0x2a643b045f78bee 0x2ad623387209533 0xc6255bca4d0a7d 0x32439046578cae)) (q (w 0x2ae625b843b0193 0x1e7c55dc1630e41 0x3c45568124957b 0x15d42b14aad81aa) (w 0x1612560c4c5157f 0x2b0e27e84e311c6 0x23843144ac58f5e 0x238647d84e28c53))) (q (q (w 0x23ee27e83d51321 0x264605a816314e1 0x2382563c13d0269 0x1a12564c4fd07aa) (w 0x12f456446858d3a 0x14b419685750ac6 0x2b3628e8abe9597 0x13f446e88b50a7d)) (q (w 0x192c31848b58f5e 0x111400a84488c63 0xf1c00883c2959f 0x28e41a188f895a3) (w 0x1e6c062844c91f3 0x23ec56482b9064a 0x1e8c3d487210f6a 0x23e656788f9089e))))) (q (q (q (q (w 0x1641e5832511c1 0x13f456883cd07ce 0x238456587a291c3 0x1e9418f87a90f6a) (w 0x15d42b184bd11f2 0x2386566852d0f5e 0x12d245ac3d51169 0x161a47cc53f149a)) (q (w 0x241c29f458785d2 0xa6247dc3d510ea 0x2b044704acb8c62 0x1bfc02e876091c3) (w 0x2b4e00a82a8959b 0x238456ac5330645 0xf542a148e18f5a 0xa8c00982a495af))) (q (q (w 0x14fc507843695b3 0x12ea507c3d5065a 0x1a642c284390192 0x1b2436586e30d06) (w 0x2b441e680c98a7e 0x1e944c78a0f0f46 0x13f4299832307f2 0xfa429687ad0f6a)) (q (w 0x2b6e3d487af11c2 0x239456282750ae5 0x1aa436b83250986 0x195402c86910792) (w 0xf7c1ed83190dfe 0x1dfc3d083cd07ba 0x1e8c06487af0f56 0x1ed44c784fd141e)))) (q (q (q (w 0xfa4296850f0a8e 0xc8c1fc87a50812 0x1ebc47087ad0746 0x492064c7a915b6) (w 0x3cc3b04adb817a 0x2b7e160872095bb 0xc6435086eb0c99 0x195434886d68c9b)) (q (w 0x138a570c3190ae6 0x70c1544ae389fa 0x1a5c340843895cb 0x2ba60d084f095cf) (w 0x2b52328c6510631 0x5c2784aeb8f5a 0x13ba577c4ef15db 0x2bce2868af1868a))) (q (q (w 0x13e257ac4c515e1 0x2bd40e08af7868a 0x13ec5774af395e6 0x2bce2628af295eb) (w 0xc943658683086d 0x70429f84f90d92 0xf5457784fb0a1a 0x1e944c78af30f46)) (q (w 0x14b43d68aeb07f2 0x32426288e107d2 0x13bc47684f88193 0x32606487a88d93) (w 0x1bdc33f8aa30871 0x23b60608a9891c3 0x16dc27f8691155d 0xde41f8800514e6))))))) (q (q (q (q (q (q (w 0x19ac33f8875086e 0x1a4c34e86f70d66 0xf5419684b50d36 0x13fe32a831886f3) (w 0x19562b584bd0ac5 0x19fe25a847510e9 0x1bdc37086930cda 0x1a6e1ea86ad0d5e)) (q (w 0x14c437081f31289 0x15fc45a86bb0dbe 0x158c350856b0dd6 0x1dfc3d084bd0986) (w 0x13f428785470f56 0x138a298c3d50f5e 0x1aee3d784fd0d36 0x27da36fc46f159d))) (q (q (w 0xf8454648b58702 0xf863d7837f15a2 0x1e8c19685310d75 0xe2c3d7898f07c2) (w 0x22d43d287a70f6a 0xc8c36f87a90f5a 0x7cc44a43e18f5a 0x1b7e469857e8a63)) (q (w 0x2b3245ac9c90611 0x12e24a2c15102ca 0x12ea539c3b712de 0x2f414a497192e2) (w 0x21d446788dc9533 0x22d645a879e919f 0x1b2c34986831571 0x138c35686b10dee)))) (q (q (q (w 0x1ab63d784fd158a 0x1aea2fbc1510bed 0x1e6a358c7af065a 0x1e7c3d485f7150e) (w 0xb040b188d48bef 0xc941e48721079a 0x17dc3b086ad00ba 0x1ea4546879f0f4a)) (q (w 0x2acc55845f78f5e 0x1e8c2fb84910b52 0x12f43d4898f0d62 0x1e943da80c90ac6) (w 0x1ab61c285248bef 0x17da358cadf0f3d 0x1eba2fbc3e10aea 0x2b3c2fb46bb95c6))) (q (q (w 0x161445783088bef 0xba41608163150f 0x113c21285a90e42 0x1ea43cf84fd0bee) (w 0x1ed41f080c90aea 0x57454e45f78f5e 0x45c19683d50e82 0x16a43cf83710f46)) (q (w 0x10bc244848b11ee 0x263c3d780c90942 0x17dc3d387a50f52 0x45e1f0857507c2) (w 0x1aec43a897b0d5d 0xdc43d1832d0d5f 0x122447b84bd0f52 0x45c21384250ac6))))) (q (q (q (q (w 0x1ed41f087af0f4a 0x29da08bc5f70f4e 0x2ac06087610296 0x3543578325089a) (w 0x1224245872106e2 0x2b3c1ea844f084a 0x45c3d487b50f46 0x12f41f085f70f4e)) (q (w 0x128447b497b8ac6 0x17dc3d383e112f6 0x17dc2138ace8bef 0x21d208bc3e1022e) (w 0x13ec2bf43e1865a 0x17de3da8aef131e 0x45a4bdc3410889 0xd1c2fb4a8d9582))) (q (q (w 0x21d433586f70dba 0x1e8c3d686c9064a 0xc8c1bf85630ad6 0xdc43d687a9151a) (w 0x32408b84c50a4a 0x17de4a08436822f 0x49a335c2c11261 0xc941dc46f78092)) (q (w 0x2a8e159830c951b 0x25de0248977024d 0x14e22bdc4dd0af5 0x1364285453989b6) (w 0x143626c850c8a17 0x29a24fcc4dd13f1 0x13542b84a6989ba 0x15ce26a85728ae3)))) (q (q (q (w 0xdea199c30f0665 0x5bc0ea437b8622 0x141e268850683ab 0x64a12cc17104b1) (w 0xc4c1fa419382da 0x65e0b6819687eb 0xcc20cac16d0329 0xc3c1974331861e)) (q (w 0x13060b984c0865f 0x28da261c1730985 0x135452c4a378582 0x264622c899094b3) (w 0x122dbc5b70009 0x16c400245bb8b76 0x26e2eb809a800b 0x5ea2d8c5f902f5))) (q (q (w 0x17f40bd45d78bf6 0x17ee2ff817a8bf3 0x9f20bdc60102f5 0x193c18c427d8c4e) (w 0xc6632983188bfb 0x106a1cec6690739 0x1bbc2ca441b8cfa 0x180637885948bff)) (q (w 0x1652313c6f30b29 0x1bd42f545958dd2 0x26e37a809a8bd7 0x106a1cec6f50739) (w 0x1b842f0441b8dea 0x9f6370827c8bc3 0x178a2e8c6cb0ba1 0x192c2ea45e38d3a)))))) (q (q (q (q (q (w 0x179632585e48bab 0x1962325c6eb0d41 0x1bac302464f8dd6 0x1836375860c8c0b) (w 0x175a2cac6eb0b29 0x1bb42fe45d78dda 0x194e36d86a48bfb 0x17e2002c6db0009)) (q (w 0x1b6c32845f98db6 0x196636186a68ca3 0xc622fdc6c30bf5 0x1a442e643198d86) (w 0x173e34885ce8b9b 0x19722edc6910bb5 0x1a44332465d8d22 0x19a634886788ccb))) (q (q (w 0x13fa2dbc6910b6d 0x18f42ee44ff8d22 0x17a631e85e88bbb 0x184a305c63d0c15) (w 0x18f431246138c7a 0x16ee31e85ba8c4b 0x130a260c3150981 0x133c26044c3862a)) (q (w 0x130e26784c28983 0x29a2265c4d70995 0x5c452c44cf8842 0x19e60a78a7a8c7b) (w 0x13fa33ec14b14fd 0x2a2348c45b08a6 0x17dc46e40a98506 0x1a760d582628bef)))) (q (q (q (w 0xb8a350c2ef0611 0x7f40f046a581ee 0x150a353c2e705c6 0x1b2e18586c38b86) (w 0x10e2311c5b70c45 0x2b4236dc5831282 0x37456d46e186fa 0x159421085688dd3)) (q (w 0x1bb64ba81268dd7 0x49c3b046ef8776 0x1bce1c483c28de3 0x1b2237ac0ed05c5) (w 0x26342a14941864a 0x29a62c787b094b3 0x143253dc1ab0551 0x2abe1548a7f8396))) (q (q (w 0x1612558c2250615 0x2b061868ab9915e 0x13ec562c18b09ed 0xeda575c325159b) (w 0x1241ec86ed8dda 0x290e1258a4295e7 0xf641db85130a85 0x263431f896d0092)) (q (w 0x2cc52d4af98c8a 0x2bf61a3844c95f7 0x162c3d34aff8182 0x1b6e05a86da9603) (w 0xc32581c0c30ec1 0x1b243d74b0595be 0x2c2605a8438960f 0x4e236dc2b90db5))))) (q (q (q (q (w 0x10c1e04b0b80aa 0xc941968b068783 0x121c5684b078f5a 0x2c3e34886a8961b) (w 0x4e2588c0bf0271 0x3542454b138156 0x2c5e06a848c962b 0x2c661f483710911)) (q (w 0x151258dc0d515b5 0x2c1258ec30d0b86 0xc942264b0590e2 0x2c86008844c963f) (w 0x1b22591c7ad0311 0x2c963d684c5068e 0x13c2593c33310e9 0xc8a594c4fb0316))) (q (q (w 0x19ca595c4ab095a 0xc7c2374b2d8c92 0x2cc60b18308965f 0x13e2599cab50f69) (w 0xccc1da4b358356 0x2ce6112830c966f 0x21d259dc4c50a49 0x1ab41b8831b1282)) (q (w 0x25061d984c50a4a 0x2cf62c282750ae5 0x2cfe2ba83f90ac5 0x159259ecb3d0afd) (w 0xe341da4b418aee 0xb42dd4b438726 0xfd25a2c3b9076a 0x2d1e21b843b0126)))) (q (q (q (w 0x24c1fa8b450cf5 0xe1a049c4370876 0xfec08b4b498746 0x127a5a5c7ad0646) (w 0xdea24fc6510d1e 0x1a3e1dc83b5005a 0x11ba5a6c3a500fd 0x31457e4b4f8636)) (q (w 0x15141cc853096a3 0x2b3a298c4fd0a7e 0x16f435c4b5387fa 0x2cec19f80c88d73) (w 0x247425b40c98902 0x2b144754b558612 0x160c2c2854d09f6 0x4d2562c79b1392))) (q (q (w 0x4f43b08b5781e6 0x10e425d88d90156 0x1b74372893f1236 0x2b16562879e96b3) (w 0x12741ba80370739 0x13fc05782f50b56 0x17ec0bd84390c76 0x14ec2a585030b62)) (q (w 0x26b413c81ef0476 0xc2418685830b0a 0x1a5c324893f115a 0x12ec34f86930d2a) (w 0x1e7c39081630582 0x1dfc3d087ab07aa 0x16344c787a50f6a 0x2d1433340378f66))))))))) (q (q (q (q (q (q (q (q (w 0xe76142857a815f 0x12340218371076d 0x2f43b080f30276 0x2ab43b0453b8156) (w 0x10e41f4848b01e6 0xefc4b6893f0a76 0x13e229dc69f0d26 0x13ec4624b45867e)) (q (w 0x13140d58b4496b7 0x14fc1928b5a96bb 0x1a6449f898d086e 0x62c5654b5b8d26) (w 0x2f453684f90dce 0x2984125879b067e 0x29b626281170ad2 0x158c1428b5d04c5))) (q (q (w 0x2b2e26281170ad2 0x13c4154833f14fd 0x6ac05f8b5d89f2 0x10dc1928b3496bf) (w 0x1d8446c8693127e 0x13144c787a516be 0x3c5094b3587d2 0x121c5a5833f09f2)) (q (w 0x77a509c4c50702 0x284c59d852b0a6a 0x2b9a509cacb098a 0x284c3b088d9017a) (w 0x2b2c1f48b350f36 0x284e3cf898f0f4a 0x29b62458a6d15b9 0x2d644e48af50b09)))) (q (q (q (w 0x284c53683e9166a 0x1e943da83d50f3e 0x284e01b84c5131e 0x29b626285990ac5) (w 0x14b427d83d511f1 0x12040648b3b118a 0x263c509849114da 0x6ac52240c9806e)) (q (w 0x29dc29d80ab0f36 0x1d840a283d50976 0x35407880f30e82 0x1ec42c8879d0916) (w 0x32401b898f0f4a 0x2b2e50684f69427 0xa8c00a8add855a 0x2cd613081ab148a))) (q (q (w 0x127c246838b070d 0x1d840ae841501e6 0x236425d84b50a06 0x272429d85850b06) (w 0xf545ac8b350f36 0xecc3d087ab0f3e 0x11c44c787a50f6a 0x3243d885910f3a)) (q (w 0x14ee01b8a1307d2 0x1d840a28a5d15b5 0x1e6c53a80d501e6 0xecc2cc856704c2) (w 0x1e7401b898f0f4a 0x1d0425284910b22 0x3243d8853b0952 0x159c2d382e29427))))) (q (q (q (q (w 0x9842d082e294bb 0x2b9e57384b694eb 0xf5425a88e10d25 0xfa42418a750f36) (w 0x1e7429d84911426 0x1e9406487b10b22 0x233a064c037131e 0x12241b886af0caa)) (q (w 0x3243d7832d0f5e 0x1ed43d2898f006e 0x10dc20688dc8a77 0x25b449f88ad0126) (w 0xf5425a86930d2e 0x3c41714655865a 0x23862488654919f 0x151c06487af0a76))) (q (q (w 0x1e944c78471006e 0x14ee3d0877f0f6a 0x284e246837107c1 0x2d0c35486650d1d) (w 0x1aec1ea86550986 0x151c238877f0f42 0x10dc34188e90cde 0x19563d7832d07d2)) (q (w 0x1996341866f1425 0x126c1e8804f134d 0x12dc25d81271686 0x1d8455681450172) (w 0x35407880f30e82 0x19542c8879d0cca 0xefc3bf87a10f56 0x1a5c341866f0d0e)))) (q (q (q (w 0xcb41f484370d02 0x14ec01b87b50f5e 0x23843d280c9131e 0xdc2a380c90f5e) (w 0x1ed43bf87a108e2 0x1ab201bc98f0f4a 0xc6c26285630b2e 0x234c59e40c9822e)) (q (w 0x162c23983eb096a 0x16a455984b487d7 0x1a042b5852d0d2e 0xfac21b85f7141e) (w 0x138c261864b0da6 0x1ebc19684fd0d36 0x1e741d983d50192 0x1ec42c587b30b26))) (q (q (w 0x19fa064c7a70b1e 0x1a0c340866f0d2e 0xc7420043eb886e 0x162c3d984c5160e) (w 0xf541f5858f0f62 0x1e9c3da80c907d2 0x14ee3d2898f006e 0xfac29d832d0f5d)) (q (w 0x1ed406483e907aa 0xdc3d3898f0f4a 0x25042d185628193 0xdcc1f0453b898a) (w 0x25b429d87af06f2 0x1eb41ea84b50d26 0x1e943bf87a10f56 0x1ec42c587b3131e)))))) (q (q (q (q (q (w 0x124401b87a70b1e 0xe8435643798192 0x2d6a29dc4c51676 0xcb43d7853b0a5a) (w 0xfa41ea84b507d6 0x263c3d283b306f2 0x163c3d8858b0f66 0x32424880370f4e)) (q (w 0x326055844c806f 0x2a7453b8379864a 0xdc43a08761028a 0x122406a80f101e6) (w 0x2b7415443eb8916 0x22b456280c50356 0x12ec34f86970c62 0x168e1a3879f1576))) (q (q (w 0x16c427286050325 0x7cc2a4856f056a 0x14fc46e85850476 0x22144c688ad0a8a) (w 0x12ec34986990d2e 0x1ebc27e8abd0f3e 0x1ed43bf87ab0b46 0x195601b87b307aa)) (q (w 0x992332c3470895 0xb9c172867f8502 0x1ed455a86548d37 0x30453b87608cab) (w 0x113405588ed07aa 0x16443d8811706be 0xfaa08bc0d5089e 0xff45a9844f07aa)))) (q (q (q (w 0x238618d8b2e87d7 0x122c08b83eb0f39 0xdc32a83fd16a6 0x21b418b8b3c822f) (w 0x9d42de86c10db2 0x23742c281f30366 0x1a5c4c688ad0a8a 0x13f425a88f90d32)) (q (w 0x9d6492812483e7 0x1ebc1ea8ab503e5 0x1ecc3d883fd14da 0x1dfc3d5858d0b22) (w 0x153414a43eb8922 0x29dc5818ac48cab 0x34446a80ff0f5e 0x2ac35887210612))) (q (q (w 0xf5455e844d0f3e 0x1ebc2a488dc8d83 0x1b04192833b0d76 0x17943188885115a) (w 0x1a7c34986970c92 0x1aee55a83d5096a 0x167429285a30991 0xf543d985890f62)) (q (w 0x1d0435d8481156a 0x1eb43d9894f0952 0x1ed401b81170922 0x1e6c15c82948b47) (w 0x159a35dc24b04c2 0x18c435d86c18b32 0x2ac25a87210d3e 0x1244222844d089e))))) (q (q (q (q (w 0x1444357444587aa 0x1eac0f988f90a26 0x1ebc27e83d50efe 0x1114192833b156a) (w 0x168c2a383fd129e 0x45c24883eb0f3a 0x45e01b87b50f5a 0x1b1c36b88ad1679)) (q (w 0x1254249853109fe 0x2ad41f5c4fd03e6 0xca455e8a9c888b 0x1eac0f983eb08ea) (w 0x163c2c5877f0f42 0x2c943d78ab507aa 0x163c3d887b5006e 0x45c3d3858b0f66))) (q (q (w 0x15dc12f856483e7 0x142429a8b2307d7 0x131419d88c50d5a 0x11143d745a38636) (w 0xf540f983490b46 0xecc3bf87a10f56 0x164c3ce80370f6a 0x163c3d8858b0f66)) (q (w 0x13ba01bc1170f4e 0x10da08bc4fb064a 0x111649f81f387d2 0x29922d1c3870919) (w 0x98415146af8806 0xde01b87a88d77 0xc8a3bfc0ef0e81 0x1992251c4a70946)))) (q (q (q (w 0x23b409a44a78182 0x23b609e87a50ec2 0x1986347866112b1 0x150a4a0c33d0895) (w 0x9fc1334a0f920e 0x6ac509c2ab0552 0x113c25d4a6d817e 0x2ab6156830c94eb)) (q (w 0x4ec22580431519 0x2ad606286649567 0xfa455dcb1515b5 0x10941d38876958b) (w 0x2b76201848890ef 0x652544c3811511 0x9941704b038c0e 0x52c0598a70960f))) (q (q (w 0x2c8e52684b8962b 0xc8a592c0b10249 0x124458b4b2f874e 0x2d0e13082e2962f) (w 0x4da326c64d0985 0x5443a0876101e2 0x158a5acc13d02ba 0x98456c4b5b8802)) (q (w 0x130c32585b096c3 0x1740b3813696c7 0x1d843bf88ec96cb 0x13ba3bfc14b02ae) (w 0x107447b48ed8682 0x10c03186f096cf 0x2da61be8adc8de3 0x77a5b5c37f0645))))))) (q (q (q (q (q (q (w 0xd0c4654b6d8402 0x10ac21088f69197 0x2c2622c8b0896df 0x1c825b4c31f16d1) (w 0xd141e5477f8efe 0x2d625b9c94516e3 0x3543784945928a 0x2dd6526854296b3)) (q (w 0x10da5bbc4a30919 0x10945b34b798662 0x2dee26785a896cf 0x1232580cb010f65) (w 0x23c25bec38316b2 0x2df44a78b7f801a 0x2af425c869f077e 0x24a41e68a210f5a))) (q (q (w 0x1ea401b87a30706 0xe0c5684b819602 0x14fc55e8b229707 0xf3429687af09fa) (w 0x2e0426485251706 0x1ed43d48b010706 0x1232591c0370f46 0x2e061c188f7161a)) (q (w 0xe0c1e18337129e 0x1ecc3d6858b0f4e 0xdba5c2c0370f46 0xfa406a84370de2) (w 0xdbe1c188f7091a 0xdbc4a783e31609 0x19243d6879f16e6 0x1e9c1c1869f077e)))) (q (q (q (w 0x12d4349893f0b16 0x2e1401b87a3079a 0x2e02582c7a50f66 0x2dce1c185250b3a) (w 0x2dcc1e684fd11f1 0x1e9c1c185250a5a 0x2c143d784c90b16 0xdc3d18b23131e)) (q (w 0x23e63da87b30f52 0x12da582c34111dd 0x10c43bf48d391a6 0x2c8e2fe865a8eff) (w 0x23e45b9c5890f61 0xc7425748f98f66 0x8dc11d85bc970b 0x15462a88294970f))) (q (q (w 0x289a5c4c0bd0251 0xda44654b8b8742 0x131446286c906ca 0x12da5c6c3410f5a) (w 0x272454b4b8f957a 0x1a7c34b8631115a 0x1dfc25b4a978f36 0x2a0c05580c5152e)) (q (w 0x1ec42c787a707fa 0x23e43da87a9171a 0x1b223bfc0370f46 0x13143d6831d068a) (w 0x2a5c0198b5a952f 0x1e8c54bc50f098a 0x2e465348471006e 0xcdc46283650785))))) (q (q (q (q (w 0x13141c18a891696 0x13dc27d89f49697 0x16400786ff10e2 0x1e8c34c898d0792) (w 0x13ec27b49f5806e 0x23ac56685849727 0x92c130879b1392 0x2b7c2c14acd8f3e)) (q (w 0x1e7c2b3856b15bf 0x257c0818740972b 0x1bfc43884a900de 0x2d6402c86f1091a) (w 0x1e7c4a283cb0086 0x21c44e4830c8207 0x298c1f181ab0de3 0xfec081839f0646))) (q (q (w 0x27d41e68acd172a 0x17541df86490f5a 0x1a5c456869f0c62 0x16443ce879f128a) (w 0xdc3d18b4b0f62 0x40e01b87a3068a 0x1bfc4a2c0591325 0x40c25a83cd07be)) (q (w 0x1e8c3bf8b910f4e 0x23e43da87a9006e 0x22b435885848207 0x13f45c786b18d2e) (w 0x1ea43da81030f5e 0x1dfe1bf88a08207 0x40e3d48b330205 0x98a450c8a50d3d)))) (q (q (q (w 0x15ac2b348f98502 0x22d617488b49393 0x12ea5c7c4ff0dad 0x2e5629f8b91949a) (w 0x267a5cbc4570975 0x24fc1b74b99864a 0x12ec34f8693077e 0x12445c083cd0f52)) (q (w 0xdbe01b87a30206 0x13da4cfc99f14ed 0x2e760d58b9b868a 0x14c25cfc41d0809) (w 0x1b225d0c4b108c6 0x12ea5d1c4ef06d2 0x29d433246df8dbe 0x2df4444800d0d26))) (q (q (w 0x2e041c183cd0796 0xd0408184910f52 0xf2a53ac0370f46 0xc8c1be892b16b2) (w 0xd043d68a2507ee 0x2df6009844a96b3 0x222434984bb089e 0x2c141e6836516b2)) (q (w 0x29d426588ed09f2 0x1e8c58087a90682 0x263c1b74a75806e 0x29d43d28b010f52) (w 0x2ada53ac7b316e6 0xf3429284bb0a5a 0x13f45b98b810706 0x1ea401b87a30f6a)))))) (q (q (q (q (q (w 0x132458081030922 0x29d63d98a750f5e 0x138a55bc3a90645 0x2ccc3d44b01865e) (w 0x22145804a7594ea 0x115c5d084c30d8a 0x29a2580c4fd08c6 0xdc3d18a75171a)) (q (w 0x2a5c5344b058f4e 0x29d401b87a3160a 0x130c4404a698f4e 0x221402c858f0792) (w 0x192c36b8b3d0dba 0xf7437f895909fe 0x1ac425d8a4b079a 0xdc3d187a10f56))) (q (q (w 0x124c24a8a750a8e 0x13f43d481030f4e 0x1ac63da8a690f5e 0x192c327858f1601) (w 0x124c24a846312b2 0x1ed453487af0d62 0xdc3d087ab0f4e 0x29d42a381030f52)) (q (w 0x1ac61e68a768c97 0x304006899f0ec1 0x3541a08a830156 0x49446889b28f57) (w 0x2ac06287610f36 0x15ac19a844d0182 0x131c59f856308de 0x1ed406a87210f56)))) (q (q (q (w 0xff4227848b11ee 0x40c24887a916a6 0xdc3d1864b14ea 0x24ac58684888e43) (w 0x16437f47ab86fa 0x267e1e489f51496 0x1eb43d58323066e 0x192c08184910f52)) (q (w 0x267a3d5c0370f46 0xdc3d187a9068a 0x16a459a88b4933f 0x1ec42c8879d0752) (w 0xef456648b59696 0x1bc24fac4890ace 0xfec1918b3507c6 0x16443ce88b513ea))) (q (q (w 0x1a5c3248631115a 0x267c1e684bb0d3e 0x40c24887a90f5a 0x2d2c3cf87b50f62) (w 0xdc3d1864b14ea 0x1a5c4568ade8de3 0x15d43d583cd0976 0x1ed43cf86f10ad6)) (q (w 0x1ea44c78a750f52 0x29342a246f18e42 0x1eae1ef8a4b0f3b 0xf2237fc6ff10e2) (w 0x22d61f187b18672 0xfec02c8a8f0646 0x16445a499f8f5a 0x158c1be85750646))))) (q (q (q (q (w 0x13f437f899f0912 0x1eb41b784c70f6a 0x29d408184910f52 0x1ebc01b87a30c96) (w 0x263c39087a50de2 0x1ea455e87a90e42 0x40e27e8544806f 0x299a1b7c33510d5)) (q (w 0x2dd4525464b8162 0x71c28646f187be 0xe9401f46ff86d2 0x8840d484c68e43) (w 0x30409d47a383ba 0x1ebe1c18b708f5b 0x1f323dac3430895 0xfa425e854f0ac6))) (q (q (w 0x237421b84e30ad6 0x1efc3e7895109fa 0xc941a283430f92 0x18fc442893f0792) (w 0x1e6a2a7c643115a 0x22d611282310442 0x13ec27e84f70f91 0x12ec34c898d0a8a)) (q (w 0x263e3e187cf12a2 0x1f024cfc1630e45 0x1f2a4fac7b70b26 0x228425d4a698b1e) (w 0x119c3914a758582 0x104c1394a978f9e 0x43c0d981f1072e 0x267c4c741f18222)))) (q (q (q (w 0x1f0c1eb82330f72 0x443de879b0e02 0x18c0308055001e 0x164c3db42738862) (w 0x1f3c22e8722957b 0x2b7e16087ce959b 0x1f3c327887b0665 0x7a413881b10b62)) (q (w 0xc2c18682110426 0x1c41dc83510f72 0x171c2ea896d131a 0x1a7c34986990c92) (w 0x1e0409a813d0976 0x113c10580430f8a 0x9cc3df800d0896 0x18c3de83d70022))) (q (q (w 0x15438082330f86 0x26c2a6857090f7 0x28416080cd0836 0x1b5400f803d0936) (w 0x16ac2e685cf09fe 0xd442d8817b0bf6 0x9c40d880270722 0x1c41dc83b703d2)) (q (w 0xc34108821300de 0x171c2ea896d0616 0x1a7c34986950c92 0x1e043dd899f0976) (w 0x1ee411983d70f8a 0xfa4225844f01aa 0x443df800d089a 0x18c3de80550e02)))))))) (q (q (q (q (q (q (q (w 0x21ec02182730f86 0x113c1928970803f 0xb9a01ec449089a 0x1843cd409b83ba) (w 0x4c110401f803e 0x894119879b019b 0xd460ab872284e7 0x721c8c4c50a55)) (q (w 0x6ec1c985fd0b96 0x12ec25b8355081a 0x10e42c2858301a6 0x24fc45685e11236) (w 0xc3431f86430c8e 0x1f143dd87cf0582 0x1f0c3df845902c6 0x1ee439180c10156))) (q (q (w 0x106e24b87c28377 0x15c63dc801f1169 0xc220ddc1bb0026 0x1c8c09e864915be) (w 0x59c3a187b705de 0x7c0dd81390f72 0x119c3e745cd8e02 0x153c3de45cf8976)) (q (w 0xb04184854f87aa 0x1c8c2e783cd0f9e 0x1edc177813d0f86 0x4e43dc81670e86) (w 0x1a7c380801f0376 0x18522e6c0f30b9a 0x28e41a1844b083a 0x87c0ee8a688d2b)))) (q (q (q (w 0x1ee407c82310f36 0x17343e08167044a 0x1c0400f81bb0272 0x21ee54b87c28b9b) (w 0x1a7c3248adf0619 0x1c8c20d887b096e 0x1ee42e681670e86 0x4e409e87010f86)) (q (w 0x1ef220dc01f0376 0xf342a7487b87aa 0xc2c323891b0b9e 0x1f0407987b705de) (w 0x59c3a187230836 0x1c043e187b90b9a 0x7c0dd8139027a 0x5ac0768abc8377))) (q (q (w 0x292a20dc1bb00d6 0x286c3e0454f9142 0x106e0dd806b0836 0x9cc3e782c10a9d) (w 0x3043df84590376 0x7c20d81390e46 0x27a43e442738f72 0x9ce13987c28837)) (q (w 0x9cc391815f0f71 0xf2443d41bb8376 0x6ec09d8015079a 0x4f42b8898f003e) (w 0x30400a8013026e 0x1f0c00f81bb0276 0x1f2c2c787c0803f 0x119c1608b548377))))) (q (q (q (q (w 0x153e44e821084e7 0x15c607080e50b75 0x89e113822b0b61 0x13e42e6c5230445) (w 0x39c2db45cf8352 0xa0417348b581c6 0x3c4172498f85ca 0x109c20e8562933f)) (q (w 0x29a602b82209437 0x29c254bc19d09ed 0x2cc3914abd8246 0x2c160ee82e49603) (w 0x1d8a599c4c51435 0x254c46c4b35803e 0x2d5600b82229697 0x26f611089bd0445))) (q (q (w 0x13c2447c0b3111d 0x19c1e44b59833a 0x267649f899c96e7 0x2dd629383a30709) (w 0x221c2724b818a56 0x25be4b783b6910f 0x11ae235831d08d9 0x622236cb8f1679)) (q (w 0x17c1104b3d8f8e 0x8c427e8ac0971b 0x161447184e69583 0x8725c7c4fd11c7) (w 0x3740934ba1833a 0x9bc36b8572974b 0xed41c7853e974f 0x1b143598671079e)))) (q (q (q (w 0x56c39f4ba9910a 0xd0c02c83c89757 0x2ebe4a7848a975b 0x2ec619184250915) (w 0x13e427d818b1375 0x18741094bb389de 0xd7c5198bb08c3b 0xc325d8c44d0892)) (q (w 0x2e7c2254935926a 0x123420f8b2e976b 0xd761ae8b2f891e 0x15a42b1828504c5) (w 0xb1616283c8976f 0x24341e44bb99482 0xd0c51c8a41121b 0x2ef645685809777))) (q (q (w 0x15a25dfc3fd0ad1 0xa161fe8563050a 0x15a25e0c1e91351 0xa161fe828504c6) (w 0xaa25e1c33d08dd 0x3045dd4bc5834e 0xacc49a4bbb80ce 0x2f1e0b1872e926b)) (q (w 0x2f260c882ab0f85 0x112a5e5c1550e61 0x2f361a18a39083a 0x264a588c0631621) (w 0x2db42924bcf80c6 0x2f4625e8b6d8a56 0x13e2479c8f30529 0xd741e34bd38682)))))) (q (q (q (q (q (w 0xcec191435d8796 0x2f5e1c1852a97ab 0x1c0a0c7c18f1351 0x14b42944bd98466) (w 0xcba5eec37117b7 0xf9a591c30f1646 0x171c1074bdf874e 0x2f8e12a829297c3)) (q (w 0x135c26c88ed10a1 0x2a8e1188aa297cb 0xd04510890d1505 0x107421f8614921b) (w 0x2fa644e820e97cf 0x112a5f5c34109ed 0xa4a5f6c36906c2 0x2db25f7c63f125e))) (q (q (w 0x4427c4bf18992 0xcec2254bf3801e 0x2fde17489b897eb 0x112a5fccbed0a15) (w 0x12a42464bfb889e 0x5427c4bfd81de 0x30060e88bda97ff 0xaa2601c56b11b9)) (q (w 0x107c2014c05817e 0x30260c88846980f 0x302e19183fb175d 0x88c606c2df0555) (w 0xd401c89a8981f 0x149c1d1852a806b 0x1d941ec89768073 0x1bf2608c7d50e06)))) (q (q (q (w 0x1c22609c04b00a6 0x304e609876b008e 0x151260ac32d0771 0xf545ca4c1787b2) (w 0x302660487c2972b 0x25be1ea896f0975 0x1c1260cc0bd0871 0x306e3f88767029e)) (q (w 0x1f543b580db0e95 0x307e0588984983b 0xeda610c0bd14cd 0x8c43f54c2387aa) (w 0x17062e0866c984b 0x1d9a613c32d07c2 0x21d2614c7eb00a6 0x149c1b8852d141e))) (q (q (w 0x622507c3d50a56 0x1f7c0c44c2b90b2 0x30be07982e6985b 0x30c610f800f0439) (w 0x622619c7750311 0x30de3fa8c3583ae 0x160a61cc7f50311 0x131427c4c3b91a6)) (q (w 0x1fdc19687ec987b 0x310626284f0987f 0x872621c28705c1 0x1392622c1c3037e) (w 0xbec5834c47910a 0x312e20f84009893 0x764626c5350a4d 0x75c4ff82e4989f))))) (q (q (q (q (w 0x310e13f8c4298a3 0x314e3ae84670e35 0x315642084670e5d 0x315e0b083df11a9) (w 0x31663ed84970e89 0x316e06080610275 0x6941554c5d81e6 0x31860d2822298bf)) (q (w 0x1ef2631c0f305c9 0xeac0204c65865a 0xb821d5c07d0106 0x13ec2784c6785ee) (w 0x2e060ee8b8098d3 0x88a635c1dd0a55 0x13645774c6d80c2 0x2592638c4d718df))) (q (q (w 0x120c6254c738a5a 0x119c0b086f08907 0x31de0d4822098eb 0x66c5344c7997e6) (w 0x66c02b821a98f7 0x2fbc1834c7d8482 0x33600680cc98ff 0x12e2640c4670e39)) (q (w 0x13f42a04c8387aa 0xed2643c231190b 0x267a4a4c4371292 0x162c3b7499f85fa) (w 0xacc38e4c898ef6 0x32360b1871c9917 0x122a647c2251149 0xda42864c9181e2)))) (q (q (q (w 0x55c38e4c938396 0xd7c4624c958e7e 0x27342c04c9786d2 0x15dc55782629933) (w 0x5c1c2831f16b6 0xcfc1a38aef002a 0x2afa557c4c5068a 0xe0455fc32307f6)) (q (w 0x13143ba833f155e 0xe045298322955f 0x2a725adc4c50eea 0x1dc40b283df08ae) (w 0xe9404086fd0ece 0x71c5ad8385073e 0x2c619876d15de 0x76c1a3833f17e6))) (q (q (w 0x1314557825f05be 0x1df41a2876b064a 0xe042004aaf86e2 0x1bac1a3833f0646) (w 0x13143ba8aaf0ad2 0xe419f8abe955f 0xe142628775155e 0xd142628aaf0072)) (q (w 0x2b542628b3e8073 0x2abe01c8b3b0eea 0x14fc1e983cf08d9 0x1a0c49f898d0dba) (w 0xfa438e845d086e 0x2b5420485750ac6 0x2abc3b68aef09f6 0x151c3b987690eea))))))) (q (q (q (q (q (q (w 0xd143b58325098a 0xe459d852d0efa 0x2abe12e8b408073 0xe236dc45d0db5) (w 0x6a40ef4039867e 0x143255fc56504be 0x15dc55f4ad58636 0xe426284f90306)) (q (w 0x1a7634e84f8957f 0x83c30b88ad1931 0x2043b186fd0466 0xd941b68bf30356) (w 0x15942b5877d0a1a 0x7640ed87610d3a 0x2afc61981fb03fe 0x7040c584fb03a2))) (q (q (w 0xe446284c509f2 0x118436c85728103 0x16142c082290b7a 0x263436e8541045a) (w 0xae4149862d125e 0x62c3b9875f0e3a 0x1d820ffc76309f2 0x92c12e81ff0352)) (q (w 0x30cc13485770aca 0x13ec2a385350efa 0xe446284f90382 0x131404085270a5a) (w 0x2061c183c68073 0x1f9c0ffc45d0e49 0x8b61b2850c8453 0x2132230c4570b65)))) (q (q (q (w 0x16ce230873d08b2 0x20cc34ec8f5104d 0x116440947618b66 0x116442548f58e56) (w 0x99c1514abf8e76 0x2cee22b87fc95df 0x1c7201cc0390ef5 0x7041104b5b816a)) (q (w 0xe2443e4c99838e 0x4fc5924c9b8636 0x7543098666964b 0x5943b84c9d86f6) (w 0x1ef243fc87f0dfa 0x2c043df4c9f80a6 0xbbc0ae891e9603 0x21fe43f8c1a923f))) (q (q (w 0x2e9a230c4610d39 0x31462f469d8a9a 0x2c5622c8b14974f 0x9ca0c7c16d031d) (w 0x19c5dc427382c6 0x306e10085389773 0x284a62fc00d1641 0x13145764ca1834a)) (q (w 0xe0c1ae48c5918a 0x1bec1eb874a86bb 0x328e19684e695db 0x1dc2652c39f0709) (w 0x341544ca78976 0x55e0ab87469953 0x32ae2788b450a19 0x141a656c6070325))))) (q (q (q (q (w 0xc9427b46b98d72 0x32c60d28c04995f 0x32ce38783d9102d 0x21a265ac0650b91) (w 0x219a65bc86109fa 0x62265cc85f09fa 0x13242934cbb90ba 0x32fe0ee8c30997b)) (q (w 0x1122660c8d30b09 0x15ac5de4cc38842 0x331622e871c977b 0x622663c4d70311) (w 0x17ec31d4cc984b6 0x332e07b82e48c77 0x2dc2666c4fd0b01 0x27c01a4b7180ca))) (q (q (w 0xd6088810f013a 0x16ea04ec3fd0ac5 0x1232667c0d901ae 0x25fc2644cd181e2) (w 0x335602b822299a7 0xa9266bc2411991 0x3366009819f1992 0x289a66dcb870cad)) (q (w 0x289e224844d06be 0x131c66ec34709ed 0x3386196843c99bf 0x1502654c00f1951) (w 0x175c6564ce38a5a 0x33960d382a2995b 0xa9415481a11991 0x33a606282a899cf)))) (q (q (q (w 0x24a675c32d0ed5 0x2d44dd4093865a 0xa524ddc2b908ba 0x3114663425584aa) (w 0x546734ced9886 0x68427884f90396 0x33c617b82e299df 0x622679c8550311)) (q (w 0x6443de4cf59036 0x22441094cf7903a 0x224644884e499f3 0x1d3a449c89309c9) (w 0x12dc4254cfb81b6 0x3a467d4cfd8b12 0x28f651e8ace99f7 0x33fe2c685890fc5))) (q (q (w 0x340605e80b10e59 0x1f5a1e2c1910789 0x340e39287650166 0x1cda580cd011601) (w 0x34160c88d018162 0x622683c8450311 0x6444c4485190a2 0x1f843b280b1008e)) (q (w 0xeda684c7250e06 0x218a490c2111242 0x2ec2685c7cf0322 0xda44354bb187fa) (w 0x2e2c5a9436186c2 0xff42458a1d06c2 0x343e02983ba9a1b 0x2f02688c0bd052d)))))) (q (q (q (q (w 0x344e109820f0056 0x286c5e1cbc30899 0xb7c1428b53018a 0x22a437b4d15977e) (w 0x205c387887f055a 0x88c03280571952 0x308268bc771034a 0x10c62f88270bea)) (q (w 0x2f449b45f58286 0x62c512882715b6 0x1d440a185f50446 0x345c3e18bb701e2) (w 0x894125877101aa 0x12222fac5691862 0x130a68bc5630b32 0x2b8c46e83cf161e))) (q (q (w 0x19bc47488ad076a 0x209c31b8635065a 0xdc40e88d1505ae 0xcc68b8527102e) (w 0x164c2c888351092 0x92c2a38843100a 0x165c06a856b0ad2 0x2372587c84d0ac6)) (q (w 0x345e42688ad08c2 0x150268cc4611099 0xbac1768b8710da 0x1aac3298b0f0d7a) (w 0xfa425e84c30916 0xf3c68c85f711ca 0x345c33686c7076a 0x21343c7884306e2)))) (q (q (w 0x225c3f88593106a 0xcb42cc856b09be 0x16440198817104e 0xda2fbc58d1096) (w 0x31411187c30322 0x1134272818b18be 0x239436e8325110a 0x137c44b884d0afe)) (w 0x12f42fb83fd0ad6 0x165c2cc83670a46 0x164c41a85911092 0x35ec58d1096)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(15,12215115830),(25,134706483552362),(26,3166841946425577600608726120165309177573613585),(27,1425454),(28,1058472916629209118),(30,532377691032703401500782886926),(57,1441187618644942880),(64,1058466322915647630),(73,3813882065134531181969828853543102339344777250),(77,1058448728716075162),(78,1099011914909573335),(84,14228545685),(87,827043987806042008848248881170),(100,118211594469399),(102,11812593815),(103,1058448728514674830),(129,1657391190238691376),(134,1058459724436398255),(139,127008760471623),(171,702614872478982169),(189,14905419600110310195234),(199,2089335797133173826439968242941962),(201,1324087980348211239),(202,1324114368627277863),(203,1324114369164148775),(221,128657491673142),(234,10994736881380184383498),(248,212523165492200682788326650029407069528578917757329434),(249,1540347076943732806),(250,11142297321521979711530),(255,837736057117794362),(260,129206173802669),(275,117269494144196338226946082),(276,102260554784826),(278,15638077608),(290,11879694480),(291,8080610766820489085070),(298,11437499272096421175318),(300,11289920815357093109778),(313,4464548965583463874585),(314,29319845686869884500394006),(318,127243722429311588778786836),(322,8966135553749580988598),(325,134702725243050),(353,1515702),(354,8634058125027915120782),(396,14794739153262386675778),(405,2482463),(407,1468220762757857351),(408,1468229558850879559),(409,1468229559387750471),(424,819708462119526429),(430,8670996655768945770638),(432,1094502817254269129),(435,74055672631994579234283722),(439,8966104026902922125513),(444,118211593429015),(445,12175328519691929477130),(456,1094503917571096746),(462,134706416484531),(469,53199082463666751791022216),(471,8154384215269987958920),(479,3547423),(480,114363101405199),(482,31435871654542306642878486),(496,12322888965331752706122),(501,133605830910133),(506,12470512453668838203410),(525,113647513365770707357073462),(546,1860102650487038022),(560,14362288217),(565,1777878),(566,62476170255734852596722090179832643650),(573,106691061284777037918363670),(577,121510397894811),(591,247616118703174372530829410332),(593,1026942225773822109),(595,127008090284191),(608,194620672491619),(609,194621209395299),(611,15705358563),(612,16242229475),(613,16242262243),(615,16443400371),(633,1044962122311262374),(639,14942313105852063088706),(640,14631256171),(643,13282196222757367775272),(645,15638249672),(646,15638003880),(664,61146942240142593863819813062277922882),(668,130307833036972),(669,73450951463264434129682638),(679,1445681871819456526),(680,93696068076206599713513494),(696,15089733922307694649371),(697,1675403390463148084),(701,134706416484532),(702,13577348622738778431536),(707,102815746203675),(714,1751962934324183098),(721,8634067138824441004186),(725,1751936541212688394),(726,1860017436120989718),(727,3023151),(728,14315123789751604543522),(729,729175),(730,2312442300355490579888528234397714),(731,1823994135250616330),(732,8670933601526140756171),(733,1842008533760098314),(734,15089887040847405711394),(735,126458467762235),(736,1508763056686546982),(737,3023169),(738,3514655),(739,3547439),(740,114363102060686),(742,8670992143371077992590),(743,8671010157771131052174),(744,3481873),(745,3514641),(746,3547409),(747,14499591230488700059682),(749,3318037),(750,3350805),(752,3449113),(753,3514649),(754,3547417),(756,3350811),(757,3416349),(758,14630518843),(762,40379884738818457186621404579111895105),(763,9039868478045280796731),(764,14647165183078376472610),(765,14794739135668052885538),(766,14499591248083033849922),(767,1783488131715776570),(768,1801502530225258554),(769,133606032556210),(770,3186983),(773,3350823),(774,3186987),(777,3350827),(778,8412692695292820635790),(780,3481903),(782,3837283081693209870350),(783,3186995),(785,1382641371768307722),(786,3350835),(787,1837531327244222522),(788,2892087),(789,1400645325454360590),(792,3547447),(793,3383611),(796,1094478076094898346),(797,11695686131284848214050),(798,4316799350066922192914),(804,3547457),(805,16926990841650492131713038),(806,282282369181081207639739269186),(807,3187015),(808,14647165200672710262850),(809,3252579),(810,11437508310082001494038),(811,15052993570294320398402),(812,3285347),(814,3318087),(816,454634856505781752285016908601761049657410),(818,127008090284182),(820,3318099),(821,36574286084320138514137113),(823,3481935),(824,3514703),(826,3187027),(828,3579064710499651502097),(830,3579060201952221806617),(831,133053592027315),(832,3449175),(834,3514711),(837,3383643),(839,827043686533867342118183862342),(840,122408203798455938494070850),(842,1026938926433222798),(845,1089973926376063130),(846,222109201236019),(848,11806208973589243494429),(849,1040440377856114857),(850,8043627195683594027164),(851,1053945129088696474),(854,8707921672962785788108),(855,599233709292125307270466224332),(856,63169953139549035506647062),(860,2434149150677748454006948261855266),(861,1094477526137757862),(862,9039926969864385396795),(864,133605495554226),(865,176478864670768),(868,1040456873416392902),(869,3984857043629607616544),(872,3383667),(877,4464634531228745654297),(879,36574286156395326617550880),(880,120410483581133),(884,86441553801710807428620317),(885,133605831123122),(886,24181431311140196295327758),(887,23879015370781403396653070),(888,3984933617466851196945),(889,8634058125577939419334),(890,846779546229530781),(891,10551893412126692425745),(895,15638143153),(912,111611974123661),(944,1753177),(959,1058459725644046478),(974,194070782279728),(977,8375664079363223412878),(981,3837359664877174784017),(982,118208171557006),(983,1058472920723611790),(984,114363102470286),(986,118761685901462),(1064,1035926881885814886),(1077,1094495120471548102),(1078,1639370194860736556),(1079,11677343761),(1080,11678122033),(1081,1094495670428688586),(1082,1504255607157899334),(1083,125359158403281),(1084,2892063),(1085,927841585306673206),(1086,113813011112078),(1087,10604380193),(1088,1612398074985767010),(1089,11142049619144025038865),(1090,3383655),(1091,1445712661903589414),(1092,3383583),(1093,2629919),(1094,1445673074652561430),(1095,26599578080260235488075790),(1096,1364647868610920486),(1097,31435871780638697625829414),(1098,269902968788159846498022473772),(1099,15435898976),(1100,15435874393),(1101,1035894441795919961),(1102,2629935),(1103,1589788262728384526),(1104,1589806406348177440),(1105,269902968788123804504984715298),(1106,1950094376537817120),(1107,2941215),(1108,1292568830941724704),(1109,103366643826715),(1110,3449209),(1111,3088705),(1112,1445722008624889912),(1113,1585320401054146577),(1114,14942272563556993196059),(1115,12987471686730588627024),(1116,1441187618644819985),(1117,14631256184),(1118,837722313356206107),(1119,3383599),(1120,14564360401),(1121,119859250970654),(1122,133606435258599),(1123,124523823969265791388745760),(1124,118761685827727),(1125,118761685909711),(1126,127558852591791),(1127,986391685037965469),(1128,3088671),(1129,1697910392007360544),(1130,36573806509514864780902425),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,8043712770668483002454),(1134,1693419988130259032),(1135,1896081971361808440),(1136,1777869),(1137,36573843430029008950460454),(1138,4464634540025912688710),(1139,968374535870169230),(1140,3481959),(1141,11437526296992653131814),(1142,1044962122311327951),(1143,114363102445735),(1144,118211527385238),(1145,1697887849535651862),(1146,963883576465236046),(1147,1058466873409683663),(1148,103916332564659),(1149,3984965147614125834310),(1150,1026940026280878283),(1151,1026937277300465809),(1152,207265190445104),(1153,4464598511777978187824),(1154,1364608281359892494),(1155,3023183),(1156,10551974489564368805902),(1157,7490080713748104462364),(1158,8523422700980246069390),(1159,1044962122311065775),(1160,1445673074652528654),(1161,19647258394216945615552526),(1162,103914385440826),(1163,102816283861146),(1164,932341340871843994),(1165,3514721),(1166,2892097),(1167,29319845686888028321480733),(1168,24181431311148993462222862),(1169,3449143),(1170,1292586425543950368),(1171,2028448957264014187371642338213922),(1172,1040449725382910154),(1173,120410416455834),(1174,1445681871819423758),(1175,3383607),(1176,36574286084320138514333728),(1177,2629943),(1178,19647073926779507122053142),(1179,1292563332980850710),(1180,1292563883072208918),(1181,2810143),(1182,26599578080260235488083990),(1183,3383639),(1184,118761685852310),(1185,2547999),(1186,127007553347729),(1187,1891538234929102862),(1188,26599578134329822517215302),(1189,117659958689849),(1190,1040432131183337622),(1191,125359158419656),(1192,117659958714422),(1193,2892119),(1194,12214599737),(1195,963869287847886934),(1196,14315123807345938333762),(1197,16309330098),(1198,1589797059895279630),(1199,29319845722916825407553568),(1200,986391133402873998),(1201,1058448728581857446),(1202,1062978718233223343),(1203,932341340804694166),(1204,1094504467595583658),(1205,19647258394225192422604814),(1206,3383631),(1207,3579064710502537232398),(1208,29319698112943135964528654),(1209,2941271),(1210,2744607),(1211,24181431293125797785845777),(1212,15705260218),(1213,1040450275608510671),(1214,1044962120432017583),(1215,1040432130981970062),(1216,8929061886975671803965),(1217,1612355193964904486),(1218,19647110820264355939139598),(1219,16309330130),(1220,14508844000472858901004302),(1221,8486340030308973068315),(1222,3481969),(1223,102816485294234),(1224,29319661219450040407744537),(1225,127007553347726),(1226,1053962723422486682),(1227,8486484158686758821927),(1228,103366643761203),(1229,118211393175694),(1230,1544801199621603384),(1231,120409073991837),(1232,102816753819802),(1233,986391133470056590),(1234,963823652343128097),(1235,247613398103517356855681761290),(1236,247607957051759260403119570954),(1237,1693481561117065272),(1238,13872496542212319518776),(1239,6862832853051513225232),(1240,6899798441129872670736),(1241,13872496542762679066649),(1242,66526896463929),(1243,1855518784631472160),(1244,19647258394225192691040270),(1245,4464580488031405129753),(1246,1053944579131490446),(1247,963836846482661433),(1248,96720965453179301778620448),(1249,124526259304315772796862496),(1250,35737953558552),(1251,4362543159),(1252,133604757094517),(1253,990912328639144095),(1254,711635265403674654),(1255,66196326350660617758793871),(1256,13872496542762075086873),(1257,1062978719844098255),(1258,13208332681418425950255),(1259,113810192195734),(1260,1693488158186733624),(1261,129207784259693),(1262,129207783759915),(1263,1058466322848465038),(1264,11843354666614263267366),(1265,299601136617913825975664427040),(1266,11806461178466844147744),(1267,1657381843986931729),(1268,1693419987257720888),(1269,184175177629744),(1270,109413219557518),(1271,1058448728581857422),(1272,1661864000386105376),(1273,927808048926761015),(1274,119859251167286),(1275,1026941125658230984),(1276,134706416525492),(1277,1445686270402904086),(1278,19647258430258388293386262),(1279,103915594293390),(1280,96218677321870),(1281,134706416500947),(1282,941366135064109212),(1283,3984857034282886316046),(1284,1693488158186602552),(1285,1058466323049865370),(1286,1693481561116835896),(1287,71032730596346049000423472),(1288,35188197744665),(1289,1089973376687325334),(1290,113810661957786),(1291,972895730905194646),(1292,8080624275417260540046),(1293,133605831155925),(1294,1094495120404332698),(1295,3449191),(1296,1040449725315760270),(1297,118211594215574),(1298,14430126247),(1299,8412710711340798935190),(1300,936862535503962271),(1301,87420771614784),(1302,118761685573782),(1303,113813010833550),(1304,118211594494102),(1305,120410617782426),(1306,99517681959056),(1307,747680009636225049),(1308,118211594543254),(1309,12416614573),(1310,8412710711890890293448),(1311,13872496542762007986201),(1312,932356186829086879),(1313,134156726853683),(1314,1094477526070509718),(1315,1094477526070542490),(1316,1035858154019414040),(1317,1585320401054203921),(1318,3023201),(1319,1094495120471548054),(1320,129207314784410),(1321,1094498968963555482),(1322,1058466322915647686),(1323,12986944727638752886809),(1324,233653469315120),(1325,26599578134303431016529942),(1326,8966113030801762697370),(1327,10551929440923711389721),(1328,1094498968359362743),(1329,127007620407462),(1330,8634067138824709456076),(1331,16926990841650492131688462),(1332,96768768655505),(1333,986391685037965471),(1334,1089998115900416159),(1335,1544788004408262688),(1336,29319698144468883111936022),(1337,29319845686895725909377038),(1338,299610809205174961963494801433),(1339,29319698112917294823981078),(1340,29319698112917294823981070),(1341,127005942538390),(1342,10551803340134145040406),(1343,15638003897),(1344,68916704768358342830153928),(1345,1040449725517127830),(1346,1094490172064940138),(1347,36573843362462369485094944),(1348,129207784661197),(1349,129207784562893),(1350,1504311682318065678),(1351,986402131606118542),(1352,1099011914909311159),(1353,932347937874485393),(1354,986376289995956366),(1355,1044962120431952041),(1356,11437373169657520209951),(1357,1589814654229102662),(1358,29319698112943136233275424),(1359,102815746965565),(1360,1292563883072307222),(1361,11806208971389616259097),(1362,1544752266454679566),(1363,1657384043480358991),(1364,26599578080272879938953242),(1365,12986944725439193096224),(1366,1441253589946597408),(1367,133605830877365),(1368,1441249191900184608),(1369,827009236169709322316370542671),(1370,127008090284215),(1371,1067478470241165512),(1372,1445722007819452472),(1373,708168201471936029885886365727),(1374,1967611635298214628990811881299983),(1375,133048558100567),(1376,36573806468974221797482528),(1377,4464575990481306566712),(1378,708168201471382084932696539167),(1379,87421510402081),(1380,36573991003987097997140038),(1381,113647550331341190040584248),(1382,100061531529270),(1383,14497276114),(1384,13960339658),(1385,109413756493990),(1386,15638044840),(1387,1657384043010449456),(1388,12349530290),(1389,10551929453568162258970),(1390,8929215044004330766538),(1391,819690870134980633),(1392,289712427268365160154757873716),(1393,1612355193965133894),(1394,824256049930616982),(1395,29319845722928921511723030),(1396,1044962122311065769),(1397,127000640020519),(1398,7600761199081552486428),(1399,8929061902373466046630),(1400,127558852821199),(1401,2914918847612801204241),(1402,15503999081),(1403,127008761307302),(1404,11843291623915591557137),(1405,26599578134303431016529945),(1406,127008023134358),(1407,127008023134367),(1408,117659958239255),(1409,1765467132109586471),(1410,1058449279075868826),(1411,8929070911221921120426),(1412,12618009843415447429145),(1413,87971601760401),(1414,986404330831208603),(1416,113811735707807),(1417,87971601694743),(1418,3579060207452397232153),(1419,120410079993883),(1420,120960976576587),(1421,10552235715936553009183),(1422,3837283091039662768160),(1423,118211594076231),(1424,118211594076303),(1425,30226318708691662164000839),(1426,10551785325185745502233),(1427,827042477460505303395259203656),(1428,127008760471591),(1429,125359158263965),(1430,2744641),(1431,8412701700842472407194),(1432,11806353092076122865689),(1433,1094503917571219669),(1434,12214255646),(1435,827042477460455760500823244872),(1436,1441249191900151840),(1437,53332287348800),(1438,819754099772031030),(1439,133605831139541),(1440,133605830860978),(1441,1094478076094898330),(1442,127008761258150),(1443,846853145309220565352855535686),(1444,130307833053387),(1445,12654903332112488210463),(1446,62871706699349633019265160),(1447,14564360397),(1448,127008023134391),(1449,133605361385687),(1450,109413152407694),(1451,986391133470056598),(1452,1044962122311000233),(1453,711616573571579927),(1454,1040455771018805398),(1455,127008761110687),(1456,133603213639863),(1457,282282369181081190045405478946),(1458,932332544577454225),(1459,1058466323519676623),(1460,8929215044004330725581),(1461,8670996651920655474888),(1462,1058470170803519662),(1463,1103511116020621519),(1464,127007486197935),(1465,936862535235526815),(1466,8670987648019868508330),(1467,8412701696994047139994),(1468,846849518089030855946956030024),(1469,1062970472500002995),(1470,118761685827751),(1471,118211527385231),(1472,8670987648019868377263),(1473,129207314809039),(1474,995415378108162204),(1475,15089887047994768236578),(1476,10551929453568162258958),(1477,1026942225639629000),(1478,932341891634348177),(1479,4464575984982540353574),(1480,1661881594719895584),(1481,127006881923177),(1482,3984965147614729855008),(1483,12987052816778589241376),(1484,113808983597127),(1485,127558852665510),(1486,127558852665527),(1487,133055538471123),(1488,1040428282691272873),(1489,1040456873416532166),(1490,10551947455322220896270),(1491,118209782366383),(1492,1616849446132883526),(1493,5829873742162616893457),(1494,118211460325521),(1495,1026941125658214554),(1496,8966144560948835467414),(1497,571996609764109550677930729494),(1498,8929206034605851328662),(1499,1094498968359354550),(1500,8634058125027579388063),(1501,1026938926433427615),(1502,1896150141418405944),(1503,1094498968963571890),(1504,2028404386888390116774549011972106),(1505,977399330868183190),(1506,1040432681274695830),(1507,981838051121045537),(1508,53803323967480045242802215),(1509,52780920479773),(1510,118211795869846),(1511,127007553347743),(1512,1058456975590146147),(1513,1040455773166624934),(1514,8523422700980582056135),(1515,1058470171944542378),(1516,837748699420827695),(1517,129206173646957),(1518,129204025663563),(1519,121510062260368),(1520,1950085030084952102),(1521,11437499272096421175334),(1522,125908511481958),(1523,8412692696942356586638),(1524,1445681871819456550),(1525,1044962121573064870),(1526,128107534688406),(1527,1445686270402904102),(1528,8929282604045249757358),(1529,15503999119),(1530,1040450275608436886),(1531,57124143269719434202447886),(1532,128108541436054),(1533,118210788769881),(1534,120410080534685),(1535,127008760971415),(1536,129206173147179),(1537,1693488158186725464),(1538,101167352037535),(1539,133055739773139),(1540,1035927976296177703),(1541,8966144560948097646746),(1542,6899906536318566621334),(1543,56524034363536096271450254),(1544,510087517066008437640422227994),(1545,927828394320977935),(1546,12322888959833724805134),(1547,1657381842778980369),(1548,12617969311018801094687),(1549,130307833036971),(1550,7600896314770914394139),(1551,160949132097932079029763121166),(1552,26296202859679909463449614),(1553,1504255607157899278),(1554,113254932553775),(1555,31435871776156540622946342),(1556,927828388952268815),(1557,1089970077414260850),(1558,837768498281513018),(1559,986391134678106271),(1560,11812593834),(1561,810742502202261534),(1562,8412557569709665771688),(1563,6899893027719043416128),(1564,98967590600768),(1565,36574286124867380446691360),(1566,1094503917571063974),(1567,1035945567341568064),(1568,1094503917638443174),(1569,102816753819818),(1570,101716571013289),(1571,1860043827621675046),(1572,8929066404873380405418),(1573,121510666354899),(1574,129207784284330),(1575,129207784300717),(1576,842269349196808334),(1577,85768417255452),(1578,119853277724761),(1579,4464575989929402900497),(1580,837755298839748666),(1581,118209245339802),(1582,986406528444915871),(1583,14430126223),(1584,100617059385486),(1585,986391685037899935),(1586,7600878270131204579382),(1587,102816485359786),(1588,127008760971369),(1589,1058470170803527855),(1590,96218677297311),(1591,15504023778),(1592,1892581),(1593,1058456975657263213),(1594,4464598507927002882065),(1595,127005405601934),(1596,127008761053359),(1597,96768768680081),(1598,96218677321873),(1599,19647258430258388293517350),(1600,711635268088307742),(1601,1585320401323024416),(1602,1657391190574424112),(1603,13577348633185682464815),(1604,133055537987614),(1605,711604479078096926),(1606,711622071800832030),(1607,1950155949793017888),(1608,990912328639144093),(1609,15638143161),(1610,711654509541335070),(1611,1094503917571219657),(1612,128104850071694),(1613,1053962173465305230),(1614,262470491963684848499740205066),(1615,7600878243190485016591),(1616,1089973376687399062),(1617,13208337187767973437478),(1618,119860794867915),(1619,12987219445016529469470),(1620,12349530255),(1621,127008760987814),(1622,247604330274309425914276274210),(1623,127558852329543),(1624,101167352111263),(1625,113259362123857),(1626,114363102257303),(1627,133056342933609),(1628,128658296356969),(1629,98967590600824),(1630,1090000867968204970),(1631,129205167063215),(1632,36573843403009611417452576),(1633,1103500670391722134),(1634,711635267551420446),(1635,124806650757288),(1636,8412557571359201657000),(1637,8043627195683057156252),(1638,1693419988130259000),(1639,15089733908563597959195),(1640,990912328102273181),(1641,8929246549407895470222),(1642,96218677297297),(1643,564557181948514961897437888657),(1644,8412557571909225906343),(1645,2028448957264014187378789700739106),(1646,127558852731046),(1647,1053969871388991654),(1648,12618036865013211848726),(1649,202326045163568),(1650,1040432681274720431),(1651,69823878640316744065187990),(1652,118209849516198),(1653,7600770183740147687454),(1654,8375664084311025746090),(1655,69823878815958778800079017),(1656,102816485359770),(1657,1053941280395296874),(1658,927840490828922958),(1659,8486430115490425069607),(1660,1616818657659502606),(1661,981870484633411611),(1662,12987597757831394820128),(1663,15704998003),(1664,1035883993079472151),(1665,963872585442344983),(1666,8485749997727039873047),(1667,98967590600800),(1668,4665414770292381157280229200617504),(1669,1035927977906790439),(1670,8966167083895043580058),(1671,12322780866295170981919),(1672,11437373169657520111647),(1673,411077715929231053555777641852316439298066),(1674,73450582456316569069117595),(1676,14362083417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538730,get4 s2538730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c35e8d150a4d 0x17dc1fe848b159e 0x212c2cb859906ce 0x21242c988350b1a) (w 0x2c7c56145f78b22 0x1cc413182c1018a 0x121428e85a90502 0x3d2242c4bd0fe2)) (q (w 0x12942548a270182 0x121642284850912 0x1f0c4aa88f30b09 0x12145d880ab018a) (w 0x212442682c9108a 0x27426f88970b22 0x20d41fe85670496 0x17dc2c6884b0b26))) (q (q (w 0x12142278ace890b 0x20d42c6884b07fa 0x1af668c84858b26 0x62c1568c0512a9) (w 0x23a445684e50b0a 0xbbc16b86370c6a 0x14a43a880f503a2 0x123c2ce84a901aa)) (q (w 0x1fc442682c90912 0x92c2b184bd112e 0x17dc2c6884b0ace 0x20d42c888490d7a) (w 0x11b231ac4df0b26 0xed421b83d3081a 0x2ea433886850dba 0x2b8c47286b3110a)))) (q (q (q (w 0xdc41c18817065a 0x158c25e86bd0c6a 0x212c4268843100a 0x21242c988350b1a) (w 0x17dc26f88970b22 0x16122fbc485104e 0x10dc49f86dd136a 0x137c44b87f1109a)) (q (w 0x17dc1f48485104e 0x205c19684610c6b 0x1644424884d0706 0x164c41a8485104e) (w 0x8f447f870e8c6f 0x211456883cd0a8a 0xc8c032887c8d0b 0xda479ca8916da))) (q (q (w 0x3444284e51792 0x12f42b08065001e 0x1a1447983cb0d8a 0x18d4192832d102e) (w 0xb2442286370d7a 0x225c3f885911092 0xfec242882709be 0x20d42c6884b0bee)) (q (w 0x27c464344858b26 0x6f468345f78462 0xa0410f822318a2 0x31fa140c2e705ca) (w 0x1fc43e189550322 0x305a31ac7f10462 0x8f440b83090b86 0xa04387806502b2))))) (q (q (q (q (w 0xb6431a87a918fa 0x13f43f8824b05b6 0x341c1748955109a 0xbf43a882f705f6) (w 0x3da140c4850fb6 0x30c424381bd18da 0x18d60ee809b12ca 0x8c40c88887060d)) (q (w 0x12f426386350f52 0x137c14085650ace 0x1f0c42684fd0fe2 0xbf42cd82e912aa) (w 0xbdc17d8d070b3e 0xc1a140c4850fb6 0x1ea4118819117d2 0x212429381d103ba))) (q (q (w 0xa0442584c90b12 0x1f6c26f82e90b3e 0x25543e187f1090a 0x16042a484e48503) (w 0x18de4568a1f0c6b 0x1b1c10789dd0a81 0x162442486370c2e 0x13f426f884b0992)) (q (w 0x1a163f88231109a 0x145425e85271091 0x23a42a084e50a5a 0x92c149862d131a) (w 0x12143ed81d105c2 0xa044aa884d09fa 0x1f0c0c887f10462 0x221e2b58a428d7b)))) (q (q (q (w 0x287c2c088eb09ca 0x185c479c8ad1246 0x64434286bd041e 0x213427e87f10462) (w 0x212a35ec9550f86 0x160447584e5110e 0x22b44918a1f0c6e 0x1f0c42684fd0fe2)) (q (w 0x50c56d463792aa 0x2efc3a88771104e 0x20d442580f101e6 0x774424858f0b12) (w 0x221e17182e101aa 0xcb402b83c9102d 0x8f41e688270e1e 0x20d42a0853f10d6))) (q (q (w 0x13f43f8858f0a22 0x338a4eec325109a 0x7746188527044a 0x15244ee884a9487) (w 0x23a442484e709ca 0x16142c0844f1486 0xa4c316892f0dba 0x12143ed88870496)) (q (w 0x1f0c42684fd0fe2 0x1af43d4828112aa 0x18de31b86c70be2 0xb84318824b11d5) (w 0x131c27281dd0d6a 0x1f6c26f8637097a 0x213427e87f1090a 0x1af43d482810f86)))))) (q (q (q (q (q (w 0x21fc4f88c168c6f 0x15c03088170e1e 0x33c618822500ca 0x209a4eec7f103ba) (w 0x17d40a18c2107fa 0x92c02187510ee2 0xb94111899f18c6 0x131c3e187f105c2)) (q (w 0x212c2c7883509be 0x62c4ee88490b12 0xa0435e87a90c6e 0x1f6c42684fd12aa) (w 0x2be418645f5890a 0x1c3c43f8771047a 0x19402b8061102e 0x10d441349f18fe2))) (q (q (w 0x144414a8b5315c6 0x16142a0824b089e 0x2214456898d110e 0x190c3228889125e) (w 0x131c3e187f10c7e 0x212c2c7883509be 0x27c411082250b12 0x13f414089dd1092)) (q (w 0x255424287db109a 0x18dc0c586bd0f52 0x9044d1887e8503 0x894140830d027a) (w 0x20d43f889f10442 0x212c1f58d070b1e 0x277426388490b12 0x13f44aa86370316)))) (q (q (q (w 0x17d40eb84df109a 0x12143ed86bd0f52 0x10d60d289dc8503 0x2d840eb81c31a0d) (w 0x212c111822107d6 0x2124263858913e2 0x21344da81a5086a 0x52456044358fe2)) (q (w 0x1cc43b082c10beb 0xaa460280c50ee2 0xa0421a87a90fe2 0x12143ed884d09fa) (w 0x1d842fa463789be 0x31405f87710e62 0xe0c19e8a808beb 0x11842928acf0896))) (q (q (w 0x17dc560852d089e 0x5245ab87708d7b 0x211439886bd027a 0x13242c588351512) (w 0x291442585891092 0x1ea431b82ad0bea 0x1fc426f84fd086a 0x12143ed8281109a)) (q (w 0x18de0ed8c4c8beb 0x131c30b8bbd1521 0x18e40e881db041e 0x12f444946bd85f6) (w 0x341c6218b4103a2 0x1a141308b610d7a 0x13f421a87a90462 0x137c24287db109a))))) (q (q (q (q (w 0x17d40cf818b0fe2 0x18dc42444358502 0x336442584c90b12 0x17d421a82ad16c2) (w 0x12143ed84df108a 0x76c31c42818502 0x317c51280ce886b 0x3409a448587fa)) (q (w 0xc2a342c1370beb 0x52439846bd8462 0xacc0a483088f53 0x224e66c82a8910f) (w 0x205a129c2530531 0x14c4c449a380a6 0x27763d487f0936b 0x90a4f8c6250db1))) (q (q (w 0x9842b34a438386 0x2a4428f86389587 0xacc4fd8aa295f3 0x28ee0c18a3a93f7) (w 0x29d2587cb271025 0x1cb441388330ec2 0x2c7e0cd822094eb 0x204a593cc870fd9)) (q (w 0xb045984b578706 0x24bc04882969663 0xc1c63f863f04b2 0x1cb6598872c8123) (w 0x22be2c288af060d 0xf6c3264bbd937e 0x26342c085450a92 0xc1c3218645115a)))) (q (q (q (w 0x16e2326c46308be 0x204c29285630812 0xf54296883108da 0x15ac2a483dd07b6) (w 0x263446e85450a82 0x20043218645115a 0x13f441784bd1052 0x2ef22dcc8271066)) (q (w 0x2ef641984fd0ec2 0x2d8a5e4c1dd133d 0x335a5b1c58d05da 0x149c61882e10a6a) (w 0xaf45b187d703ba 0xc3438582bf1296 0x1d842dc89a50f56 0x20a44138bbd05d2))) (q (q (w 0x20bc25e878b1056 0x1a125b1c83309fa 0x19344574bbd81da 0x130c2c588248c9b) (w 0x204c29286a90706 0xf6c1ea852d09fe 0x20a44008545190e 0x117c27e882f097a)) (q (w 0x19142dc898d08c6 0x22be48085808b73 0x16e641385b91065 0x209c2dc89a50619) (w 0x20cc4df8b630f4a 0xf6c29884b88b73 0x117c23186571203 0x1aa448084fe96c7))))))) (q (q (q (q (q (q (w 0x117c23185490986 0x263448d85850b02 0x190c3228647115a 0xaf417584fd0612) (w 0x163426186ab0b7a 0x209c4d28cbf0fae 0x8c411b823b0f4a 0x20a440085b9044a)) (q (w 0x1fb441788330f16 0x1644f683c88b73 0x27b63b085849203 0x313618684b30b09) (w 0x9e42b98b870db1 0xc242c2858108be 0x1db45de874c98ff 0xc3409e815102ba))) (q (q (w 0xab45b0894a99af 0x15042e18cd699c7 0xf3448088128b87 0x31fa68ac53f154e) (w 0x1b3c3638649115a 0x1c2c4d28d159a2a 0x894118823d0f4a 0x14443eb8ce30b86)) (q (w 0x13f441387ed0b22 0x20c4419878b1052 0x100225fc5b9097e 0x7522dcc2e301e6) (w 0x9044ab402b8056 0xac1094d17847e 0x118c555402b841e 0x2bde0d48af69557)))) (q (q (q (w 0x69c655817d19dd 0x34660668bc499df 0x83a68dc9bf0619 0x72c68c4d1d832e) (w 0x243c0d38cab038e 0x12fc41684bd1a3f 0x16f40f289569a43 0x23ac125824d1682)) (q (w 0x1414278818b033a 0x1634326883109f6 0x12f43c588291002 0x1aac3df8833105a) (w 0x18fc49784bf0982 0x2694690894b061a 0x2f8c2b941e5904e 0x16142c0818b08be))) (q (q (w 0x16f40d685051956 0x22b40f282ed05d6 0xc3431f8643125e 0x20b425e878b1052) (w 0x1efc41389a51066 0x1b543558d211296 0x79625f84c10cb2 0x18fc497819511d5)) (q (w 0x2e1c175824d0612 0x1aac30581e50476 0x12fc3c588290982 0x209c4d2820b1066) (w 0x1644690894b0f7e 0x283c5ab41e58fae 0xc9410781d10a56 0x12f427884ef0316))))) (q (q (q (q (w 0x283e41384bf105a 0xafc68e81d30b79 0x13ec32682bd056a 0x22fc2c98825141e) (w 0x209c3c588291002 0x1e9411887d71066 0x1aac305882f03ca 0x1cb25abc4bf0982)) (q (w 0x20cc4138b570c7e 0x1b1462685448e5b 0x185c45f88ad0c7e 0x32ac0c582cd041e) (w 0x16f40d682bf0a0a 0x1aac39682ed05d6 0x12f43c588290982 0x20cc41384bf105a))) (q (q (w 0x7943d282310fae 0x33a0f2c7d70b22 0x92c475818b17e6 0x167c31f82e1125e) (w 0x1efc4a58527061a 0x12f44158cef03ba 0x269441984bf105a 0x165c57c472d904e)) (q (w 0x24429387bf0b3e 0x162c0bc81d11062 0x62c412802b041e 0x193427d84f1141e) (w 0x20b425e88291002 0x184c1648833104e 0x12fc26086ab0c4a 0x20bc39687a5117e)))) (q (q (q (w 0x6b4655409183ca 0x184c01585bd0316 0x9e44d584f08c4b 0x184c01586250316) (w 0x170c594820e8057 0x24401581f703d2 0x20a41868643115a 0x20cc41684bd0f16)) (q (w 0x1aac41389a50592 0x1cb43d284bf0982 0x26fc45f81e5105e 0x26fc66b402b9066) (w 0xac260c63f0123 0xae41381e51066 0x8941188cbf0f49 0xae0f2882f0056))) (q (q (w 0x13ec309c1a909e1 0x252c28885c30c4b 0x20b425e882b19de 0xac41381e5097e) (w 0x62c63485c28c9b 0x1464418820f19c6 0x12f445f85890a22 0x79441384bf105a)) (q (w 0x130432687a50056 0x130641381e51066 0x12fc41684bd0c49 0x20a42c485111a2a) (w 0x209c4d288330f16 0x8f438582250056 0x8c43d28cef1296 0x12fc41681e50982)))))) (q (q (q (q (q (w 0x32aa015c82b097a 0x1db20f2c4f11932 0x2b4c27c44bf9602 0x13062788cab0396) (w 0x127a015c02b0fd9 0x12ec177839908be 0x246c194830b1906 0x1b3c36688750c92)) (q (w 0xf54463854512da 0x164c41283831026 0x14940ee83710fae 0x20a4400852d0a4e) (w 0x144641389a509fa 0x150436786491a35 0x269441984fd0a22 0x146668f882d104e))) (q (q (w 0x2a4466b856b1161 0x16243eb883119c6 0x209c28c882f0b22 0x20cc68f882d09fa) (w 0x45c2a245198fda 0xe0c40983d510ea 0x14442c9882d104a 0x14940ee83710fae)) (q (w 0x18fc4b6852d0a4e 0x26941868645131a 0x20c208bc82f104e 0x2094125858b0dd6) (w 0xcdc04082930646 0x13bc545805f0316 0x20b4409870b09e2 0x13f41e683d507be)))) (q (q (q (w 0x45c2a0854309f6 0x18fc497882b105e 0x26941868645131a 0x345c4804117904e) (w 0xf541ef88130e16 0x184c4164511879a 0x14442a284fb09fa 0x16243eb883107d6)) (q (w 0x19144c681170b22 0x252c41389a5061a 0x1fb428c87bf1066 0x1514270882c822f) (w 0x62c1ea88750982 0xdc41c1820f1026 0x22fc293852503a2 0x6844ab451192da))) (q (q (w 0x1594416825d0982 0x14b429a8597164e 0x163441288310a22 0x68641988270b26) (w 0x2a4453085750801 0x20942c588310a33 0x6843eb88270a22 0x10c04045118f4a)) (q (w 0x62c41282130c27 0x20c426088130b16 0x2a4441683cd07aa 0x14b42cb8b270a86) (w 0x26340d087d70a22 0x1e944d2830b0c8a 0x189645f8833104e 0x62c0c88cab1059))))) (q (q (q (q (w 0x7440ef820f02fa 0x20b2326c7a50a4e 0x2c9c2a0872d95ea 0x13ec4f649018a5a) (w 0x62c0c8882d09e2 0x20cc29381d1041e 0x263448089ab917e 0xc1c3218645115a)) (q (w 0x1fb431287bf1296 0x189608b87a51066 0x1ca480c1250ed9 0x6843678649137e) (w 0x68641389a51066 0x24636786490121 0x144641988270a22 0x20b4260c1ab0981))) (q (q (w 0x14b40488833164e 0x1e940d087d70a22 0xc8a048c833104e 0x6441fd882d168a) (w 0x20c447585630316 0xb2c2998597104a 0x1f5c32685930b1a 0x68641987a51056)) (q (w 0x14b42e185f70e59 0x335c32188ad1356 0x1efc4a581a1134a 0x22fc49786250122) (w 0x209c08b87a50fda 0x164c41240919066 0x14464d28d1a8343 0x24431f8833104e)))) (q (q (q (w 0x2912048c82f0fda 0x83c092818b0156 0x16e406a81d10eda 0xfec2cd82e305c2) (w 0x20945488a6104c2 0x16242c787d71062 0x16e645f88890b22 0x17de2d886051a39)) (q (w 0x209c3d289a50b71 0x2a3c1fd83228b73 0xf7c40985630e16 0x16042a288750ad6) (w 0x2d1427c84fb064a 0x8440c5804309e2 0x20ac2898515041e 0x163c41285891062))) (q (q (w 0x189457a85c28c4b 0x190c45688330f4a 0x1f5c66b8645131a 0x13922e1c8270b22) (w 0x189641684fd0322 0x16e43df894b0b86 0xac45f896d110a 0x20cc08b87a50fda)) (q (w 0x162441845b98122 0x1cc2c887d719c6 0x16e431f8827134a 0x1fb408b87a50122) (w 0x45e03280ce8123 0xf341ea8a551025 0xafc1768cac8b73 0x1924186830b057a)))))))) (q (q (q (q (q (q (q (w 0xc942dc85450d9e 0x20b427e8ae309ca 0x16344128831098a 0xac3c588290b26) (w 0x332417045c3934a 0x25f42cf8535038e 0xee41b8832512ca 0x10c40983d51846)) (q (w 0x69c4bf8117043a 0x45e0ee88271056 0xbec0c58ced0d75 0x132427e863909ca) (w 0x1f5c0ee8117105a 0xa3c41388330b86 0x20bc442896d0056 0x17c38541178f4a))) (q (q (w 0x170e1e683df0792 0x204c385805f0101 0x19361e683d507be 0x13142a284fd1059) (w 0x163441288310c9a 0xe0c587472d8b26 0x25644b2864f06e2 0x127424d85030a5a)) (q (w 0x1d342a285430972 0x137c4128bc90c9a 0x200441884c90b16 0x20cc39687d71052) (w 0xf54591472d904e 0x104423183db1057 0x2b8c2c085850a8a 0x1cb4262882d09fa)))) (q (q (q (w 0x191c456898d1236 0x269418686430c8a 0x45c41388331296 0x1fb401588290f4a) (w 0x20bc442896d0122 0x1c2c02c8080822f 0xf341ea83df1026 0x189626286248e5b)) (q (w 0x162c412872d14e9 0x209c4d2882f1062 0x20942dc8a749357 0xc9441389a50b26) (w 0xab43b08ac08b73 0x62c2dc87d70d76 0x20b427e8ae309ca 0xac4d289ab098a))) (q (q (w 0x20cc413882f110a 0x26ae1a288128b73 0x62c19984f70cc2 0x193c43681ed041e) (w 0xe6427f89590d7e 0x12e427d850308be 0x20042a285430976 0x137c4b688bf1052)) (q (w 0x263448d872d134a 0x209466b86450c8e 0x13242c6858b0fae 0x20cc413882f1062) (w 0x16e43df894b0c4a 0x1fb401581171066 0x45e41788850122 0xf341ea8cb51025))))) (q (q (q (q (w 0x132c0d38a4514ea 0x1fb44d28091098e 0x269453a45b9904e 0x10c1e44625904e) (w 0x1afe0c584ed0426 0x1a9c06a80f31201 0x204c35f8a450156 0x1e9431283cd07aa)) (q (w 0x22fc44482610b72 0x24428784c70996 0x1f5c4d2858f104a 0x209c3f681170b22) (w 0x18965cd84c68b73 0x193c59b88130352 0x13ec281845f12b2 0x151425d852f0a26))) (q (q (w 0x137c41488010a86 0x189235fc50f098e 0x204c2e184ed09d6 0x143c26386bf07aa) (w 0x26aa275c833104e 0x62c32784f7166e 0x140c22f820f12b2 0x14bc289851509f6)) (q (w 0x20042a185450976 0x143c26384df1052 0x13ac3d28833104e 0x204c4a2870a89d7) (w 0x13ac1e683d507be 0x1914323898d1236 0x26942dc894b061a 0x25b445f87ed104e)))) (q (q (q (w 0x24408b850f098e 0x18fc28887ec8123 0x24641988270122 0x139208bc05b026d) (w 0x204a0c9c4fd0326 0x1394194818b171a 0xca627e802b15c6 0x13ae2d886050329)) (q (w 0x1e92276c3991129 0x8943f6823118f2 0x117c27645118122 0x16143058b628a5f) (w 0x22b44c6891b0326 0x190c3228647110a 0x64a2dcc4fd0c7e 0x1b742d888850c0a))) (q (q (w 0x16e41848c7f05d6 0x13f411d8231046e 0x170e5b184ba8b73 0x1acc442891b0d8a) (w 0x2e1c2d886050326 0x8c411b85b9057a 0x14bc25c41938476 0x246c19485850a7e)) (q (w 0x191c44288ad131a 0x200431f86430c8a 0x170a297c4fd1052 0x1b945c3898d1236) (w 0xc2463f82eb0dc6 0x19340c982b50a5e 0x13f42c68593104a 0x20a44008511105a)))))) (q (q (q (q (q (w 0x8dc112802b0f16 0x20cc417823d0e16 0x8c43d28827134a 0x20c2288c7ed0122) (w 0x170e26285b98b1a 0x14bc0d0c64d0341 0x8f43858237044a 0x8c43d289a51066)) (q (w 0x170c41687ed0122 0x14be41788270a22 0xca425d83d5065d 0x246c32f8b6315c6) (w 0x1b945c38885131a 0x31fc17586dd0dc6 0x20a4400852f0612 0x1c2c112802b0f16))) (q (q (w 0x8c43d289a5047a 0x20cc27e87ed0122 0x14442e1882d0b1a 0x64a194c82f104e) (w 0x163419482b50342 0x200428885c3105a 0x20bc015878b1052 0x1e9441389a51066)) (q (w 0xae3f680910462 0x8940158cbf0fad 0x1fb404882310f4a 0x64e2c8802b905e) (w 0x20c41f58c7b12ad 0x1f5c61881d70b12 0x8c43d282250326 0x1fb4048823d0e16)))) (q (q (q (w 0x6a453441938056 0x8940c984c70343 0x8f438582310f4a 0xac28787ed0122) (w 0x2461b88c228057 0x8820c9c0651379 0x16aa194c065034a 0xe0429440e581ca)) (q (w 0x144611e8c16865f 0x10062b486eb0801 0x882297c18b0531 0x1a4c64145c38086) (w 0x62c10d46259112 0x19360c588ea8437 0x16c235fc3db19b5 0x164441746eb8c0a))) (q (q (w 0x21f45ef83c68e5b 0x1e961ea88d48f17 0x16aa070c0e101c9 0x1b542b940e5816e) (w 0x20a602685b68f7f 0x8420e9c1d3041d 0x1a24234432b8656 0x81c29444698bfa)) (q (w 0x72c574468983f6 0x1614208857290db 0x66457748958b02 0x252e15a87429203) (w 0x2792311c62304b1 0x227c25d49a5845e 0x142f380ea913f 0x26ae03282208bcf))))) (q (q (q (q (w 0xfd407585e90cf5 0xc4c21e40eb812e 0x88401b45e9861e 0x10c0c5820d0cf7) (w 0x25431149bf844a 0x19463b462382e2 0x283e11c830c93db 0x2a8456d4a758562)) (q (w 0x18ec17a4a8f817a 0x18ee2398a5a85eb 0x3352550c32d13a9 0x62c0674ad383ba) (w 0x11541e88a7095d3 0x19411143d1864e 0xf7c1ea870895df 0xacc05a89fc8e13))) (q (q (w 0x2c3e11f821e95f3 0x327c3b14b2383ae 0x271c56f8722964f 0x271c508872695bf) (w 0x2ca60c58cae9423 0x2d6a5abc78d0bcd 0x4a25adc4311602 0x6641104b6380a6)) (q (w 0x163c4324b8d8482 0x2dac2924bdf8b16 0xbec17b8d0696d7 0x305e623869297c7) (w 0xafc15e82f302f5 0x311e11880730616 0x2e4a626c26f0c45 0x261c42c4b93864a)))) (q (q (q (w 0x31a62c78848930f 0x31de40f85891041 0x31fe40a858f103d 0x326638c82b50e01) (w 0x2d2252cca590be5 0x8c456b4b498a42 0x327e2c4885495af 0x29366418a4d154d)) (q (w 0x320a656c2311851 0x1ca3cec3d50f3a 0xbd2657cc83123a 0x335613881e90362) (w 0x335e24e849b0cad 0xc2432b82f10b79 0x338e2dd8cd699b7 0x18f2273ccf909cd))) (q (q (w 0xf3446c4cef8132 0x1354268857e99f3 0x345e15682a89a2b 0x346e109830d0316) (w 0x347641280bd0f81 0x16c231dc4790c75 0x18ec25b4d2185e6 0x162441f447b88f6)) (q (w 0x2f8231dcbdf107a 0x3a43db483d8462 0x2f86227842e97bf 0x14a2691c26d0c45) (w 0x18ac14c4d258a66 0x349e2c4877a8c57 0x131a694c51b076d 0x24fc0494d2b8356))))))) (q (q (q (q (q (q (w 0x6446514d2d92da 0xad422b85849947 0x34c619684e89a5f 0x208a4a5c94b0eb9) (w 0x32ea699c7bd056a 0x30b269acb3d056a 0x1d2a69bc30105fe 0x200c4934d3982ba)) (q (w 0x1d1a493c8370f1a 0x14cc5b54d3b922a 0x92c14c4b6b8646 0x269a69fc2e11a7b) (w 0x125c3a343ed87da 0x350e2c687d09a83 0x33ca6a2c1fb0311 0x21926a3cc2d0b22))) (q (q (w 0x352667f87e50b22 0x352e4188589105d 0x35363ea8591103d 0x353e42f8ccd10cd) (w 0x35463f08ccd0fcd 0x354e24b89251749 0x35563f3859110cd 0x355e3bc85910ec9)) (q (w 0x35660a2814f0df5 0x356e433858f1081 0x217c6aec58f1075 0x25b469482109abf) (w 0x34a634f86930b8e 0x35863db85910f95 0x2eae6ac8bab0df9 0x35663ea80530ec9)))) (q (q (q (w 0x281a6b1c58d0ef5 0x1d42503c1d10a5a 0x164c3f241418282 0x52c3934d658b16) (w 0x163441f4d6782a2 0x32326b4cd650fb2 0x164c3924c8d82a2 0x162c39d4d6b8e5e)) (q (w 0x116423d4d6d8e5e 0x51438d447b8166 0x208a64acc950296 0x1de26b7c72b08ce) (w 0x20e40c44d279a4e 0x35ce23387e69ae3 0xf5c38c84670df1 0x35d625b84b91ade))) (q (q (w 0x1c926bbc4fd0fed 0xf546b74d739ae6 0x1c326bcc4b70972 0xb926bdc8150096) (w 0xe0c5b64d7d81da 0x3606196888e9aff 0x36026c1c00d1489 0xf3452a4d8180a6)) (q (w 0x1f842c8885e9b0b 0x288e51182a89b0f 0x15846c4cba30895 0x137c541834117ca) (w 0x363602c86949b17 0x1c5a6c7c3cd1251 0x25ba6c8c82107ae 0x2f946c44d9380a6))))) (q (q (q (q (w 0x8b41e44be58682 0x36260098caa845b 0x227a5f2c4df17c9 0x13ba44fc05307aa) (w 0xd042254d9589b2 0x1cb639687d69b2f 0x36663ea85931029 0x18525e1cbc30891)) (q (w 0x31643ec4d9b8682 0x27e4661857a98b3 0x330e06e87d893f3 0x1eaa4f3c4fd13cd) (w 0x16e43eb4d9d8466 0x241648282109b3f 0x1c226d0c3df0df5 0x30126d1c3cd0792))) (q (q (w 0x2fc5854da58356 0x36a61fe8c5e9b4f 0x34326d5c20b10e1 0xa3c5ad4d0d89b2) (w 0x34de17e8d3696b7 0x13b235cc4d10d71 0x200c5ab44ed89a6 0x11b668a846c96af)) (q (w 0x158a01ac1530069 0x5146a94153898a 0x107c18f85a2828b 0x2ed22d1c9950806) (w 0x1bea5dacc5f0022 0x1eaa6a9c70d092e 0xa044234dad89fa 0x33ae67587769b5f)))) (q (q (q (w 0x1c326d8c32513bd 0x1c0a6d9c7170b16 0x36de38b8db58b1a 0x1c926dcc8f71041) (w 0x36f639d8dbb8b1a 0x36fe39c85910e49 0x370638185930e19 0x305253ec0b314f9)) (q (w 0x8a43eb4dc38cde 0x1c340a3872e9b8b 0xf6460a41478ede 0x17a62f488009b8f) (w 0x20be417845d0e71 0x1f5a4b1c19912c5 0x5043b841ff83fe 0x1f6a0a0cbab0e1e))) (q (q (w 0x329a3ebc7e71982 0x1b941df891b0252 0x314c3a84bab8dce 0x24060bf8900994f) (w 0x2f4c5f281c11b11 0x4fc39e41c191da 0x16fe2df87e091db 0x255c65d84571a0d)) (q (w 0x33066b1876497cb 0x30b6616858d1855 0x2184683c58d0fc1 0x1f6c2c6884a9ac7) (w 0x372602189de9b13 0x1df43b88dad0df9 0x372e2c687e69b5b 0x16e40ff4dcd90d2)))))) (q (q (q (q (q (w 0x16e66c48dcd08ae 0x37146aa8591105d 0x37462c888489b9f 0x53c5254dd38fb6) (w 0x375e1928ae29bab 0x1d9a6ecc2c11581 0x1c126edcd67191a 0x32b410a416182c2)) (q (w 0x58c3924cad841e 0x22144404ddd8fa2 0xb9c6788c369103 0x37862c587ee9bbf) (w 0x26da6f1c52d0b51 0x24ac19149b785d2 0x7445fb4de5866a 0x20525fbc2e705c6))) (q (q (w 0x21626f3c8210b16 0x2fa41854c9f993e 0x37a6160873a97d3 0x12341f4849115cd) (w 0x164c3f74ae7891e 0x19240394deb8fa2 0x2e465c885449bdb 0x1c9a6f7c58d0ff5)) (q (w 0x1124015416182c2 0x159a6f8c44f08ae 0x16243fd4df387f2 0x162439d4df58ff2) (w 0x16343ea4df78e72 0x35066a087ee9bf3 0x37ee3f581510ed5 0x1c6a6fec4a90915)))) (q (q (q (w 0x37aa6ffc15d02c6 0xa0c08f4e0182a2 0x283e15f8a0e9c07 0x1cea702c04300fd) (w 0x30fc3f54e079662 0x21842c4885e987f 0x5940b186f89c13 0x380670088c28df3)) (q (w 0x382e3ba81510fe9 0x29521f6c3f307d9 0xc8a1f9c383165e 0xd142644b2f8f62) (w 0x38361c189df16da 0x1c720c9c1a50325 0x70c61a4e0f9bb2 0x239a708c2210446))) (q (q (w 0x1845098e1381e6 0x99a70ac0c5034a 0x5fc0be82a719ce 0xa9e26c850d1926) (w 0x324e5e684051471 0x2b72673c5751be5 0x24b26f9c31f0746 0x2e8a496c0730462)) (q (w 0x8c42a04ba39b2a 0x385e112821c9b2b 0x1a1225fcb5b097d 0x3045854e1981e6) (w 0x386e22e872a9617 0x1fc04182050081 0x38764c68510840b 0x1c525eacbd510d5))))) (q (q (q (q (w 0x14443ea4e1f8a22 0x18c09d4e218e06 0x1492712c0c11c47 0x1d12713c4d709b6) (w 0x1ee2714c72502aa 0x444644e2b9422 0x5340a186fa9193 0x1dbc2c787789c5b)) (q (w 0x37ee6fd88169c5f 0x38c642481510ff1 0x1fba719c1510fdd 0x1dba71ac70d02ca) (w 0x38c43bc4e339c66 0x1dbc0a1874e8ef3 0x2f1e5e387ee9c6f 0x38e63fc81630e71))) (q (q (w 0x1caa5d9c2b91765 0x2c44464e3b8582 0x57c3874887910e 0x1bda37cc6f90e62) (w 0x4e271ec3d7124a 0x38fe06188e7022a 0x2122720c3d51029 0x9cc3974e399c72)) (q (w 0x57441a4e4385de 0x1dc2722c7ef0e9e 0x32543f887510286 0x1fc43d487709c8f) (w 0xb244bc47a99bb6 0x392e49c81249c93 0x14ea721ce430e9d 0x2cfc2574e4d8b3a)))) (q (q (q (w 0x393e29d84c5075a 0x1fba5c2c31b1709 0x12442c988411c86 0x232471f4e438bda) (w 0x394646a872e9c7f 0x27d442082b507aa 0x16fc6f585931b32 0x39241648e4d1c7e)) (q (w 0x1daa71fce430bda 0xaf42d84e5387aa 0xb3c07083091cab 0xc9422580ab04ea) (w 0x14b435684bd15c6 0x263411d82370a7e 0x1a643ce8649110a 0x320c27e869f0d26))) (q (q (w 0x1fbc41d876f07aa 0x20dc3c688151082 0x12b424885931006 0x17b47218e3f1c9a) (w 0x3144a040e19c92 0x1fbc0ae874e9283 0x390e11883069c7f 0x3842f68593178d)) (q (w 0x1be40b087f081c3 0xcec5be8b4482c3 0x34e43f546f9898a 0x39265c2846e9a73) (w 0x392242ac58f10a9 0x25e2724c0e1084a 0xb0446a883b192e 0x2cac1ea8bc70e5e))))))))) (q (q (q (q (q (q (q (q (w 0x205442087ef106a 0xb2472485931072 0x2b7c18640e181c2 0x28b65168a449c93) (w 0x30d272bc1d11209 0x3343324c3584be 0xb9461a82e29cb3 0x6ac0628a44986b)) (q (w 0x39766ee87da9cb7 0x13e272fc3471199 0x1e72730c3470352 0x3b43d64e638462) (w 0x39961128c308f5b 0x399e1d683a112c9 0x39a620f8425159d 0x2242479c2b511e5))) (q (q (w 0x10ac5614891897a 0x53437b441f883e 0x58c1598cae8857 0x118c3248cda9cd7) (w 0x1a7c11b823b08be 0x13f4641879d0fae 0x1f543c184910716 0x5743f387d30fba)) (q (w 0x393c3f087db0e8a 0x39a42574cdb81c2 0x1f4415a897919b6 0x336e07087e70f6e) (w 0xc246a8827905e9 0x8dc11d8649115a 0x320c3ce869f0d2e 0x39343f08e5d09fa)))) (q (q (q (w 0x1f743ea87830922 0x1f4415a87db12f2 0x3f407087e70f6e 0x325c37c4cdb99b6) (w 0x215642a88388df3 0x1fe249cc93916c5 0x8f44c24e6d8b1e 0x17843214e6f8092)) (q (w 0x163c65788489ce3 0x68438a4e73856a 0x19241868225047a 0x163c4248c830d3e) (w 0xad42488e73006e 0x39d60ae88489ce7 0x39ce739858f0eb2 0x89411e81a10e19))) (q (q (w 0x1a7c3d38649061a 0xf540ae84b9195e 0xad4739874f106a 0x1fba3d3c4911ab6) (w 0x31fc3d38e739cda 0x5743fc47a78376 0x235439c4e778eb2 0x217c15a83d51cf3)) (q (w 0x31a42c788670ff2 0x118c22f89269cf7 0x22b4184858505e2 0x1a5c11b823b0c92) (w 0xad4641879d0d3e 0x1fbc41d883509fa 0x249e73d874f1082 0x39142c78e7718d1))))) (q (q (q (q (w 0x2cfc257838b124e 0x12443d38c7f098e 0x23cc321438b8376 0x13f43de8cf700e6) (w 0x13f447947a7903a 0xf64025861c924f 0x1bf2722c7051b56 0x1e9a73dc73f02b2)) (q (w 0xeba3d3c8231a66 0xebe225800b1192 0x225c321819111e5 0xad46578073108e) (w 0x21345088cae9cfb 0x39fe3d384911cfa 0x1f0c3e484fd1cc5 0x1e9c73f87cf1cc7))) (q (q (w 0x3996732830c9cff 0x1d4269ccd39102d 0x124473f4bcb9796 0x39ac0ae871a9cff) (w 0x391c69c801f1796 0x399c01b84911cfe 0xe2c7278e69095e 0x3041d74bcb99b6)) (q (w 0x32b425a8225089e 0x1acc2e3891b041e 0xf5472284e50d6a 0x1ee43f8819109fa) (w 0x2f2c3f587f70ffa 0x149401b81d1097a 0x12bc1d08e670a52 0x336c248859d1cd2)))) (q (q (q (w 0x20d21c5c38b1c9e 0xad465743af98d2 0x31a673c885e9797 0x31a42c78e511075) (w 0x28446ad83af07aa 0x124473e4d3998fe 0x320c029895c9c8b 0x2134685877d0462)) (q (w 0x25747228e6292bb 0x39166ed83ae92bb 0x394642681510ef9 0x398e3e181510ec5) (w 0x8c40298927128d 0x249e42387710322 0x45408d807f0491 0x396461a822303f6))) (q (q (w 0xda4284836d1192 0x14260d48e5f14c6 0xebc6ad8bcb18fd 0x21545958509006e) (w 0x167429d82fd0922 0xe2c66d853b0376 0x6ec69c85098b3a 0x4bc2b08b20928f)) (q (w 0x3b45de87ad05c6 0x259401b87a712ba 0x14244a386ad070a 0x336c17e84ad0922) (w 0x3912097c59d0716 0x4f45de859d0a76 0x14261c5812f19b6 0x14ee1d781511c5d)))))) (q (q (q (q (q (w 0x259401b8ddb124d 0x398c284853b070a 0x4f45de8dfb1ca2 0x336c256859d025e) (w 0x1be4736412f8716 0xe144b245098fde 0x305a29dc4ad0b3a 0x320c27e86f9897a)) (q (w 0xdc0c8859d0d5a 0x14243fb8e6d0a76 0x1fbc66d84ad0922 0x1fc43dc87fd0fd6) (w 0xe2c09787f51656 0x4f45de8dda895b 0x336c09787f1095a 0xf54634412f8716))) (q (q (w 0x1ce42c7872e8717 0xe841d68524895b 0x131a1d6cb3f095e 0x25e42cc8a911cb6) (w 0x62c53444af825e 0x8c42728e21006e 0x1e74442898d044a 0x320c27e86930d32)) (q (w 0x393c25e815d0fc2 0x12443a283ad0fb6 0x1f9c3e887d5095e 0x13f43eb43ad81c2) (w 0x113c3928ddd0582 0x1f6c72687e11282 0x4bc24883ad1656 0x1f9c3e887df095e)))) (q (q (q (w 0x13ec5ca40e181c2 0x142644586bc875b 0x1ab623780c51459 0x1ab221ac2fb0869) (w 0x4bc070841f170a 0x24146d68776883f 0x1f443f8c131b56 0x290c004800f089e)) (q (w 0x74401b8a45145a 0x45408d80c516c2 0x2d0c31c80d501da 0x107c17e853b1cb6) (w 0x4bc25780e1086a 0x4567168e7a81c3 0xa5c11280430435 0xefc318830d0252))) (q (q (w 0x34111411b8c92 0x34630412f853e 0xa7e059873a8437 0x1d8a20fc21f006d) (w 0x1eda257cb01097e 0x64431544bf9a12 0x1ab649d843c8a77 0x20b43bb8c210f91)) (q (w 0x1eb602481288f4f 0x15142a181f70d71 0x249e02381288faf 0x24ee024823d1225) (w 0x12ea4a3c49309d9 0x346401b495d923a 0x1af418482ad044a 0x258c2654a2d8616))))) (q (q (q (q (w 0x28ec66481c310da 0x290e0d38bc50556 0x20c2590c88b024d 0xe642a14bcb957e) (w 0xf6c34986c50972 0x318606287b4982f 0x1cea66dc16900f9 0x34e64348d0988ce)) (q (w 0x12da6d6c0530771 0xcac0944ddb9236 0x37ee17985f68657 0x212c710c1630e75) (w 0x39160d8820e9c5b 0x105e20b8089134d 0x39360398e7101a1 0x23c01781b11781))) (q (q (w 0x4a409382130422 0x2f0613883bf0b8e 0x844047802f0b75 0x222445f8b63024e) (w 0x37a44344e4f80a6 0x1ae60dc86b89cb7 0xc2a2fbce450bed 0x2f06324830d1782)) (q (w 0x2b406880890249 0x19242e38d1a9c8b 0x398e27d8d2e9a37 0x188a734ce210ff5) (w 0x39a44254e6b81ce 0x297c22688309cdb 0xefc39d80ab1cda 0x29dc54e869f064a)))) (q (q (q (w 0x208442583d50976 0x3bc6a4877b0706 0x37f4648837101aa 0x113c736885913ee) (w 0x32da738c41d063a 0xf6c410846d128a 0x1c5c1e683d507ba 0x22b43498a4b0976)) (q (w 0x39b440785f11112 0x10c4235446d90d2 0x39ee65b8b949cf3 0x1a542268821068e) (w 0x10c0558e791062 0x3542368127024a 0x212c2278e6d10b2 0x14c055803c9cf3))) (q (q (w 0x11ac41083d5113e 0x77429087b3078e 0xb9401f807900ea 0x39b473c811f023a) (w 0x10a4204831f089e 0x18ec2d485350a5a 0x39c46b482fd1096 0xfa01ec41d084e)) (q (w 0x2ef408f807982ce 0x14d401e877b01da 0x35a431d82fd0b52 0xc7c21484271ce2) (w 0x39b429686f0807b 0xe761ce85a88853 0x1c5c3d9822f0852 0xb94425816703ba))))))) (q (q (q (q (q (q (w 0x1fec0768bbd05c6 0x39c60ee8a008853 0xbf42144e79806e 0x31742014429889e) (w 0x18ec6fe899f03c2 0x10a6076803d0852 0xb8c17282010739 0xf4076842905f2)) (q (w 0x10a62bd85a885f3 0x235a73ec1830a6a 0xf543fd88691bd2 0x39b42d4884b0ad6) (w 0x47c03c811c9cff 0x212c2778e7a80f3 0x39b473f852d0a3a 0xc8c1b4835f089e))) (q (q (w 0xf544ae4e7b90b2 0x212c4348b311cff 0x1fec740c44f0e76 0xe044108e7b05d2) (w 0x35a46a48bfd0706 0xbe601e8e6d05f2 0x25f43e68ac51831 0xcb41df893f10c2)) (q (w 0x12ec54e869f0d26 0xda46c983d5006e 0xe04410832306be 0x21646b48d490706) (w 0x2b161b8844f1cda 0xb8c17285210739 0x3a0e23d873a9cf7 0xbe43bd8e6d107e)))) (q (q (q (w 0x3a1e2018c909d0b 0x1dec01e8ac51d0a 0x2b16425883105f2 0x2082742c3bf0251) (w 0x35a46a483831d02 0x2e8a740c2e905fa 0x15ac43085a90a3a 0x20841ea88d711aa)) (q (w 0x113c6b48d490706 0x306c1ce4e8990d2 0x3c44cf8e7b05c6 0x10140068a389cf7) (w 0x3a2473d83850792 0xc8c1af873b0582 0x212c01e885911fa 0x2b143fd8e8110d2))) (q (q (w 0x23f601e8b4f1cda 0x24a425d83d51041 0x376432388611236 0xd8c39d82c100e6) (w 0x2b1622788590646 0x39ee299839d05c5 0x212c4348ac50ff5 0x3a0673d8b050f66)) (q (w 0x2084029829f0655 0xd8c17281d10786 0x3a04418832306be 0x1ecc3fd82311cda) (w 0x3a0642c8e7b160a 0x84c1868cd50615 0x17cc44486190c7e 0x8c40298127120a))))) (q (q (q (q (w 0x2e0446684c899ab 0x2b444108cd5006e 0xc8c1b1835f06d2 0x39b43cb885710b2) (w 0x18ec74080d50592 0xbe43bd82fd169e 0xf447e8cd101fa 0x2b1443442f98ff6)) (q (w 0xc0473e4ac59096 0x77c6928ac4969f 0x2182562cd490f66 0x20841ea88d51cbe) (w 0x212c4348a550582 0xc8c1b183690e76 0x5fc2864d2590b2 0x14cc18d85a90af6))) (q (q (w 0x46446083b09cfb 0x13240d484f71cfa 0x2b1469285331512 0x123421f87fb169e) (w 0x35a46a4848915ba 0x39b401e88fd05f2 0x12ec1e68992807b 0x1cc43086471236)) (q (w 0x39b439d82c11bb2 0xf6c57042f980ba 0x12dc281841504f6 0x246c2c285830976) (w 0x39343218647115a 0x1eca13dc2c100e6 0x37a403942f985f2 0xf5425d869f0c92)))) (q (q (q (w 0x21a473682f91042 0xbe64348d090f66 0xfdc1d8ca890645 0x23f642c894f0912) (w 0x3f40768cd50ef5 0xb2406a879710ae 0x34961ea884a958b 0x195c2d48e4f136d)) (q (w 0x150c1a7852d071e 0x34946d683b70a8a 0x1b3c33984090842 0x8c473680531782) (w 0xe3e42b880f0f2e 0x35423e848d107d 0x219429481d1120a 0x14b41b88e6d0a26))) (q (q (w 0x11f416a8626936f 0x393c10881270a36 0x1b3c36285c7077e 0x1e5c40789b70a86) (w 0x25c228dc3b71cda 0xba46f1497187aa 0x19244c6830b15ae 0x8c425d869f0d32)) (q (w 0x378e71089b787aa 0x27c62b989f104b1 0x218454180ab04f5 0x215c434846b1bb2) (w 0x1cec425844f101e 0x10946f18821083a 0x212c734844f084e 0x38862ca89589bc7)))))) (q (q (q (q (q (w 0x113c22b88cb1061 0x17c44918d109cd3 0xd8c1af8a549cfb 0x220e119888286c7) (w 0xaa2740c0b10e75 0x7740cc82a3025e 0x30ac6648c669d13 0x3cc2464e8b90b2)) (q (w 0x1c9c22e87fc9d1b 0xfa449f84389d1f 0xfa45614e918dba 0xb1616283ca9d27) (w 0xeda74ac1a50551 0x15ac7494907920e 0x4aa74bc4391d27 0x37469d4e998d5a))) (q (q (w 0xe841c24d3b81d2 0x1c9c05a87b88743 0x38ae56f8e2a9d37 0x1fc43ed86a10ea1) (w 0x3a7624884b88d43 0x24d605881491269 0x1faa443c149110d 0x8c458e4e9f9c76)) (q (w 0x3a8e0ee8e649d43 0x10e2752cd330fd5 0x2de2753c45d0166 0x7645874ea98cbe) (w 0x3aae0a48a5e961f 0xbcc0d8803b1145 0x84c037854304e2 0x175436280730616)))) (q (q (q (w 0x19cc4b686490b8e 0x9c445145d582b2 0xda756c1f9061a 0x22a40934eaf9d46) (w 0xc3429e84ba9153 0x22b431f86930b0a 0x2442758c5f11112 0x75c5918e650086)) (q (w 0x150c28a88829223 0x8cc2f9898d0c32 0x1cc029854e9107 0x222437b454f8462) (w 0x2a3654684f69d67 0x24d24dfc9bf052d 0xf7c25c4eb58462 0x3ae61ea84ba9d6f))) (q (q (w 0x3aee299838112c9 0x3ada75ec1a915dd 0x26fc0944ebf9236 0x30d42418566937f) (w 0x49a760c17f04be 0x7841704ec3999e 0x3b1e02181269d8b 0x1fea764cae30fed)) (q (w 0x106c3e74ecb9bc2 0x10342a585728837 0x195a766c6d9086e 0x33a1e9c3d3079e) (w 0x116425d4ecf8026 0xfbc057868e9da3 0x24fc6968437062e 0x1a4c2c9859112da))))) (q (q (q (q (w 0x26a2057c32d0976 0x3440da81ef04ee 0x6d6069830d1c8a 0xc2411a82391ca9) (w 0x3d424542358616 0x6d60da830884ef 0xc2218bc1c30199 0x38dc3f743ef911a)) (q (w 0x1f9c15a87d0911b 0x38de05e87b89a5b 0x1fec43482b500e5 0x359c3f84e558f9a) (w 0x3b56118820e9da7 0x21a41ea8e691041 0x235439d4e69879a 0x35a40408d489daf))) (q (q (w 0xc2c16681f49db3 0x20c276dc6490b8e 0xbac0bd4edd921a 0x2ac05e8edc9dbf) (w 0x26cc39d4edd90b2 0xb3c4dc4ee18ad6 0x2c841854ee3920a 0x3b8c16682d51643)) (q (w 0x1422772c23100a6 0x8c47718127059a 0x3ba605581249dcf 0x2d32483c9070a85) (w 0x3a1c6a44b4d873e 0x2164251832314a2 0x173c43043ff87fe 0xc9419680431d0f)))) (q (q (q (w 0x1ecc4a4896f1dd7 0x21a41c784571ddb 0xe0c41083d50ff6 0x3bbe1b883e91cda) (w 0xbf42d48c1b133d 0xc7c5bb8eef1a92 0x2164595884b0842 0x3bbe41883ff080e)) (q (w 0x2ac430886d14f5 0x9ec560851f04ca 0xb8c42588690582 0x1cec55f8c2b05ca) (w 0x16a405387fb0a6a 0x1ecc42b880f085e 0x1dea217c2fd160a 0x212c0ed80791d06))) (q (q (w 0x10bc21682fd05ca 0x39ec191442f863e 0x35a431d82fd085e 0xf4736848b107e) (w 0x1e2217c8591656 0xbf44cf85a90402 0x16a429a807890db 0x39ee77587b294f7)) (q (w 0x1fec2dc89b71dd9 0x35241c188211a4a 0x108c1f48e6d10da 0x2ff41b8831f1096) (w 0x10842038eef0ef6 0x2cac418842f07fe 0x12a466843ff90b2 0x284c0558a5a885f)))))))) (q (q (q (q (q (q (w 0x2ad40d588310b72 0x2f452d486d9cda 0x1eca741c8310b72 0x2df441082231dca) (w 0x3a0c46483471442 0x1fec264886d0f9a 0x3543f28e6d0a56 0x35a424483e9091a)) (q (w 0x3a0c3e64eeb9a92 0x1dec01e8eea9ddb 0x3bae6b484a917fa 0xf4736886d1dd9) (w 0x21b606a8d690952 0x296c3e680ab1941 0x13245b685b91d06 0x39b46a4883110da))) (q (q (w 0x123406a8bfd0ef6 0x35a4254848907d2 0x894233890290db 0x32dc110873b1c56) (w 0x23244a08b7d10d2 0x3a0e19e88610502 0x3a0a4e7c9cf0795 0x132447e85250a5a)) (q (w 0xfdc5a781df007a 0x35a4254848910da 0x2c72741cd491dd6 0x13ec11288211a4a) (w 0x39644e787fb1c56 0x3a0c1a38ab51cbe 0x21b41fb8b4f03be 0x352424684891dd6)))) (q (q (q (w 0x35a4254803d1cda 0xf42438ace90db 0x3a1c3d94e598952 0x212c4348ee511aa) (w 0x34943bd87fb1c56 0x250422580c10e76 0x37f4540833d1192 0x1f9473688591cb2)) (q (w 0x20841c084a9007a 0x35a46a4886d0706 0xffc18e84029cb3 0xffe6b48dfd1cb2) (w 0x1bb47728e7b1539 0x34943fd884b0b72 0x20841b887e51cda 0x20c46b48d490706))) (q (q (w 0xffc06a80ef0ef6 0xffe6b4886d1cb2 0x235a03ec24100f9 0x21b66de8d730582) (w 0x2f8272cccd5006d 0x30b446c8579014e 0x36dc01b82410fa2 0x1b3402480531236)) (q (w 0x1f541ea8543120e 0x12a44fb88f706e2 0x14b411287df1ad2 0x296a053cd490a6a) (w 0x16e43e881511a06 0x29c1f483f71b3e 0x35a406a80ef1982 0x47403b803e814f))))) (q (q (q (q (w 0x29c6fe8423023e 0x35a42548d490a6a 0x1de18f83ff0b1a 0xdc19288cd0fc1) (w 0x29e54e84fb09fa 0x16e40a886df1b26 0xdc41ea8acf1982 0x122c4fb87d501de)) (q (w 0x10845b784270fa2 0x1dc2d48dcd0ad6 0x1f7c6b484a91a92 0x1de6c483ff0b1a) (w 0x5fc264850d1cbd 0x14a42bd81df1512 0x14cc1c085a915ba 0x1f7c2548b4f0646))) (q (q (w 0x1b7c66a80a68d9b 0x2b3c66085b902a2 0x354077837107aa 0x1f4424589f70faa) (w 0x15ac2108b6f084e 0x3f42d48dcd1b12 0x1f7c6b484a91a92 0x3962053c7830fba)) (q (w 0xe0c29087d51862 0x2dbe06a87830fba 0x284c0d281ab17e1 0x296c05580bd0f6e) (w 0xfa41fb8d9f0b72 0x33040a88b6f0912 0x352407e80d501de 0x107a5b7cd891ad2)))) (q (q (q (w 0x4f403a8cc11b26 0x47453d87d5007e 0xe0c29085b9023e 0x12341fb842306e2) (w 0x36243e88b6f1bfa 0x1dc05385350b2e 0x12a46a486cd063e 0xfe1ff858d1ad2)) (q (w 0x36240a88afb1b79 0xfa41fb8d9f0b72 0x38144b740759ad2 0x19e46db802107ca) (w 0x35a447b87d5063e 0x16e203bc1511a92 0xdc403b844f159e 0x36246b487df13ee))) (q (q (w 0x44c08c8cc100ea 0x34dc48a80d501de 0x151203acd690952 0x1b8c01b898d0462) (w 0x13ec0e38d2f043a 0x1a8c27b85230f6e 0xcb43f081a30d92 0x1f541ea8949064a)) (q (w 0x367c2dc82671b12 0xfa41fb83710706 0x373403a8dfd091a 0x1f7c6b484a91a92) (w 0xfc69b891505fe 0x36f203ac3ff0b1a 0x77c5d387b7110e 0x2b742948cc104ce)))))) (q (q (q (q (q (w 0x29441c080d501de 0x245403a83230a66 0xfc17482ff0602 0x1f7c6b484a91a92) (w 0x14a201fc3ff0b1a 0x2e9c22681df090e 0x36f444387b7018a 0x3546a48d69067a)) (q (w 0x36dc021807c80eb 0x3354579896f006e 0x5443c187dd0b72 0xdc41c187d51b12) (w 0x35246b4807515ba 0x330401280d5063a 0x3bc089811904ce 0xfc18e8b4f01fa))) (q (q (w 0xba46b484a91a92 0x163469b891505fe 0x247446c407587fe 0x37346de8d731662) (w 0x37744ae8b3080ef 0x36246e68d7307aa 0x12341c187d51b7a 0x3524174891500ea)) (q (w 0xffc2c68d690952 0x1f6077807880eb 0xe0c3ea83d510d9 0x5446e68d49091a) (w 0x29e6b4807d1982 0x235c089c3d50fa9 0x36f46b982c1139e 0x121c2018529067a)))) (q (q (q (w 0x35a46e6831d1a92 0x47e4368dcc8233 0x46447b87d507aa 0x1f46608151014e) (w 0x15ac3e8857b051a 0x163403a85a91b12 0xc745a7831b07fe 0x35a42548d49007e)) (q (w 0x1f61c1887c80eb 0x127a053c59700e9 0x9cc03b89ad0726 0x1f4c3ee8d651ae6) (w 0xc2432188ad0b1a 0x36f40a48dcd0582 0x192411b830c80ef 0x14142b7869f05ea))) (q (q (w 0xf545ca811f0976 0x373416087830fba 0x4662c68d731b7a 0x21f456e8b7f15a1) (w 0x1dc08c87d50706 0x3f46c487d102a2 0xd2418e8d690952 0x352403a852d007e)) (q (w 0x1f8203ac3ff0b1a 0xcf402180370b9e 0x100c4b789b711aa 0xb046b9816307aa) (w 0x37346c487d11b7a 0x29c01f831d0952 0x1f541b880ef1bfa 0x1d46608bfd0706))))) (q (q (w 0xffc2c68d691a92 0x4dc0b38db2807f 0x171c10880430096 0x2ff41188ad70d9e) (w 0x7445828521006e 0x14b407682fd05ca 0x3b2c290842e8097 0x12c31d40759bea)) (q (w 0x1d41d98b4917fa 0xfc07682fd05ca 0x38d462a86f08097 0x2c14438852d0e1a) (w 0x1d607682fd0c76 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652362),(15,12215115830),(21,1753174),(25,134706483552362),(26,386577386038278515699307387713842374189073),(27,1425454),(28,1058472916629209118),(30,1089992070666625138),(31,16241868957),(37,8929291572208821084239),(57,1441187618644942880),(58,4908929973555682480285056469049434),(60,544755279439118145315935568020),(62,1058466322848489614),(64,1058466322915647630),(72,1504313882482171918),(73,3813882065134531181969828853543102339344777250),(77,1058448728716075162),(78,1099011914909573335),(84,14228545685),(87,155185875094005305429377127046689518272544),(100,118211594469399),(102,11812593815),(103,1058448728514674830),(112,1094496220117393614),(114,117570471175457090184601610),(117,282277532887434866873424109578),(129,1657391190238691376),(134,1058459724436398255),(137,927843784329928762),(138,711654512695713825),(139,788217906391629969),(141,8782716688776668839248514517295126),(151,824257149844930711),(160,86871888756769),(162,3579078221848289452046),(163,981871589849776161),(169,1099011915513651410),(171,702614872478982169),(176,1179681),(189,14905419600110310195234),(199,2089335797133173826439968242941962),(201,1053956124741918895),(202,1324114368627277863),(203,1324114369164148775),(208,127005405601937),(218,239478555724302879372056982676053456799775627191435274),(221,128657491673142),(224,127008761372879),(233,11142099159290017587238),(234,10994736881380184383498),(242,1040455770481934478),(248,212523165492200682788326650029407069528578917757329434),(249,1540347076943732806),(250,11142297321521979711530),(255,963872582959571002),(258,62871669612204502599975048),(260,129206173802669),(269,100617059385495),(275,117269494144196338226946082),(276,102260554784826),(278,1049452525919731854),(282,7870367244415686452791706793541649),(290,11879694480),(291,8080610766820489085070),(297,11437247068317056942099),(298,11437499272096421175318),(300,11289920815357093109778),(313,4464548965583463874585),(314,29319845686869884500394006),(315,8117553796211801309340),(317,164715609117155298699053889915028322328598),(318,127243722429311588778786836),(320,843872),(322,8966135553749580988598),(325,134702725243050),(335,1089933787825168407),(339,599233407466489758337000063126),(353,1515702),(354,1053962173465280654),(378,247606446115881701997610811420),(380,73146432269774778989813825),(395,101716571005079),(396,14794739153262386675778),(404,113811735838895),(405,14508844018487257410486286),(407,1062978719374221482),(408,1468229558850879559),(409,1468229559387750471),(424,819708462119526429),(430,8670996655768945770638),(432,1094502817254269129),(433,1058466323519627465),(435,74055672631994579234283722),(439,8966104026902922125513),(444,118211593429015),(445,12175328519691929477130),(453,579425456084775310560164511776),(455,4908887882084074743848092001755167),(456,1094503917571096746),(462,8929287102147990094003),(464,121510666289355),(469,53199082463666751791022216),(470,8596669180440627240992),(471,15705260128),(472,8670996659618042249416),(479,3547423),(480,114363101405199),(482,31435871654542306642878486),(488,3579060206902842753046),(489,15052993570294656000066),(496,12322888965331752706122),(501,133605830910133),(502,2332724718724998253256492586385418),(503,19647258430245742634549270),(505,71032804604059206840533146),(506,12470512453668838203410),(512,1094498968896454834),(523,2028471240184721324206693776793610),(525,13872987471405342195766),(527,96768432914478),(532,8929287102147990094004),(533,10551893430268634284049),(535,120410080764061),(538,1094503914618151085),(546,1860102650487038022),(560,14362288217),(564,2434136767347830231678982132613144),(565,1777878),(566,10589521032097779351636),(573,3579078225696647274521),(577,121510397894811),(578,8966176086146227331247),(591,247616118703174372530829410332),(593,1026942225773822109),(595,127008090284191),(598,15705260056),(599,117659959279639),(607,4665414777546452971113285337604128),(608,15503999159),(609,194621209395299),(611,15705358563),(612,16242229475),(613,16242262243),(615,16443400371),(627,31435871654537908059422734),(629,252569993078376515249381892130),(630,32947139713123221101887532),(633,1044962122311262374),(639,14942313105852063088706),(640,14631256171),(643,13282196222757367775272),(644,1292568831210151968),(645,15638249672),(646,15638003880),(648,1657381842779119633),(652,8966135553199758074039),(653,55500177711872396021237740444133351438),(663,1396207697397170198),(664,61146942240142593863819813062277922882),(668,130307833036972),(669,31131869222130632009891854),(679,23878683266345928916992031),(680,93696068076206599713513494),(696,15089733922307694649371),(697,1675403390463148084),(701,134706416484532),(702,13577348622738778431536),(707,102815746203675),(714,1751962934324183098),(721,8929278094399113904282),(725,1751936541212688394),(726,1860017436120989718),(727,3023151),(728,14315123789751604543522),(729,729175),(730,2312442300355490579888528234397714),(731,1823994135250616330),(732,133055269781593),(733,1842008533760098314),(734,15089887040847405711394),(735,126458468450406),(736,1508763056686546982),(737,96768768655375),(738,3514655),(739,3547439),(740,114363102060686),(742,8670992143371077992590),(743,8671010157771131052174),(744,3481873),(745,3514641),(746,455995985973440741594506320497503442706446),(747,14499591230488700059682),(749,3318037),(750,3350805),(752,3449113),(753,3514649),(754,3547417),(755,222849156487367541195838472202),(756,188030850195478),(757,3416349),(758,14630518843),(762,87971601793167),(763,411078048925822023393198867443441444667426),(764,14647165183078376472610),(765,14794739135668052885538),(766,14499591248083033849922),(767,1783488131715776570),(768,1801502530225258554),(769,133606032556210),(770,3186983),(773,3350823),(774,3186987),(777,1058466322915647503),(778,8412692695292820635790),(780,3481903),(782,3837283081693209870350),(783,3186995),(785,34456821090472030252523530),(786,1292586425543942176),(787,1837531327244222522),(788,2892087),(789,16624574905800796888285198),(792,3547447),(793,3383611),(794,931039112868091513011654033446),(795,129207784399021),(796,1094478076094898346),(797,16242262234),(798,4316799350066922192914),(804,3547457),(805,16926990841650492131713038),(806,11437733493362508881970),(807,3187015),(808,14647165200672710262850),(809,3252579),(810,11437508310082001494038),(811,15052993570294320398402),(812,3285347),(814,3318087),(816,454634856505781752285016908601761049657410),(818,127008090284182),(820,3318099),(821,36574286084320138514137113),(823,3481935),(824,3514703),(826,3187027),(828,3579064710499651502097),(829,96768164479022),(830,3579060201952221806617),(831,133053592027315),(832,3449175),(834,10738720922),(836,129206173704365),(837,3383643),(839,827043686533867342118183862342),(840,122408203798455938494070850),(842,1026938926433222798),(845,1089973926376063130),(846,222109201236019),(848,11806753962473153822752),(849,1040440377856114857),(850,8043627195683594027164),(851,1053945129088696474),(854,1292580927314640918),(855,599233709292125307270466224332),(856,63169953139549035506647062),(860,297137347494716231541116469282),(861,1094477526137757862),(862,1441187618913378336),(863,16617317549041412627748213487919570978),(864,133605495554226),(865,176478864670768),(869,3984857043629607616544),(872,3383667),(877,4464634531228745654297),(879,36574286156395326617550880),(880,120410483581133),(884,86441553801710807428620317),(885,10884029392041627942946),(886,24181431311140196295327758),(887,23879015370781403396653070),(888,3984933617466851196945),(889,8634058125577939419334),(890,846779546229530781),(891,10551893412126692425745),(892,1589895470011703334),(895,15638143153),(900,113259362132049),(912,111611974123661),(918,128657223270486),(944,1753177),(956,128653464518689),(959,1058459725644046478),(965,995409330659524750),(974,3837359667078278545440),(977,8375664079363223412878),(978,36573806509514315025088537),(979,4665484102188652763256395961466894),(980,1294369),(981,3837359664877174784017),(982,10551893412126692392977),(983,1058472920723611790),(984,114363102470286),(986,118761685901462),(991,1801504180029521972),(1003,61146921947822517541241761887934545954),(1044,122406174417886809864421391),(1045,247617327481420037319375257671),(1047,1053959968669909081),(1054,1950094375933788198),(1064,1035926881885814886),(1066,15705350362),(1077,1094495120471548102),(1079,11677343761),(1080,11678122033),(1081,1094495670428688586),(1082,1504255607157899334),(1083,125359158403281),(1084,2892063),(1085,927841585306673206),(1086,113813011112078),(1087,10604380193),(1088,1860096054491144290),(1089,10588913027453030752273),(1090,3383655),(1091,2398346975798534291481),(1092,3383583),(1093,2629919),(1094,981871590655082529),(1095,26599578080260235488075790),(1096,1364715488643178534),(1097,8412557571909225906326),(1098,113652751966364216383176756),(1099,15435898976),(1100,15435874393),(1101,1035894441795919961),(1102,2629935),(1103,29319698108421941600968726),(1104,1589806406348177440),(1105,269902968788123804504984715298),(1106,1950094376537817120),(1107,2941215),(1108,19647110820264355939172366),(1109,103366643826715),(1110,3449209),(1111,4464634542775094149168),(1112,1445722008624889912),(1113,1585320401054146577),(1114,14942272563556993196059),(1115,12987471686730588627024),(1116,1441187618644819985),(1117,14631256184),(1118,837722313356206107),(1119,3383599),(1120,14564360401),(1121,119859250970654),(1122,133606435258599),(1123,124523823969265791388745760),(1124,14497276047),(1125,118761685909711),(1126,127558852591791),(1127,986391685037965469),(1128,3088671),(1129,1697910392007360544),(1130,36573806509514864780902425),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,8043712770668483002454),(1134,1693419988130259032),(1135,1896081971361808440),(1136,1777869),(1137,36573843430029008950460454),(1138,4464634540025912688710),(1139,968374535870169230),(1140,3481959),(1141,11437526296992653131814),(1142,65972912513053),(1143,114363102445735),(1144,118211527385238),(1145,1042418959786412277015595376678),(1146,963883576465236046),(1147,1058466873409683663),(1148,103916332564659),(1149,3984965147614125834310),(1150,599234011744941140361359196274),(1151,1026937277300465809),(1152,8929061902373466005673),(1153,4464598511777978187824),(1154,14508844018487257410519054),(1155,3984857051327128535054),(1156,10551974489564368805902),(1157,7490080713748104462364),(1158,8523422700980246069390),(1159,1044962122311065775),(1160,3793243927188003799253202512371734),(1161,19647258394216945615552526),(1163,102816283861146),(1164,932341340871843994),(1165,3514721),(1167,29319845686888028321480733),(1168,24181431311148993462222862),(1169,3449143),(1170,1292586425543950368),(1171,10551749296938616537105),(1172,1040449725382910154),(1173,120410416455834),(1174,2398328957002448109582),(1175,3383607),(1176,36574286084320138514333728),(1177,2629943),(1178,2398324453952576544793),(1179,1292563332980850710),(1180,195611453197918226425913270294),(1181,23878683284352080350986257),(1182,26599578080260235488083990),(1183,3383639),(1184,118761685852343),(1185,2547999),(1186,127007553347729),(1187,269902968677519922698748706860),(1188,26599578134329822517215302),(1189,819740898450939932),(1190,1040432131183337622),(1191,125359158419656),(1192,117659958714422),(1193,2892119),(1194,12214599737),(1195,963869287847886934),(1196,14315123807345938333762),(1197,16309330098),(1198,1445708812606111776),(1199,29319845722916825407553568),(1200,986391133402873998),(1201,8670811988390934077609),(1202,1062978718233223343),(1203,932341340804694166),(1204,1094504467595583658),(1205,19647258394225192422604814),(1206,3383631),(1207,3579064710502537232398),(1208,3579064710502268796942),(1209,2941271),(1210,2744607),(1211,24181431293125797785845777),(1212,15705260218),(1213,1040450275608510671),(1214,1044962120432017583),(1215,1040432130981970062),(1216,8929061886975671803965),(1217,1612355193964904486),(1218,19647110820264355939139598),(1219,15369650290),(1220,14508844000472858901004302),(1221,8486340030308973068315),(1222,3481969),(1223,102816485294234),(1224,29319661219450040407744537),(1225,127007553347726),(1226,1053962723422486682),(1227,8486484158686758821927),(1228,103366643761203),(1229,118211393175694),(1230,1544801199621603384),(1231,120409073991837),(1232,102816753819802),(1233,927794302950825999),(1234,96718529974000387191210001),(1235,247613398103517356855681761290),(1236,247607957051759260403119570954),(1237,113811266068646),(1238,13872496542212319518776),(1239,6862832853051513225232),(1240,6899798441129872670736),(1241,13872496542762679066649),(1242,23878056036510077672480790),(1243,604181233670409089257314836512),(1244,19647258394225192691040270),(1245,4464580488031405129753),(1246,1053944579131490446),(1247,767609264619321277598606286870),(1248,96720965453179301778620448),(1249,124526259304315772796862496),(1250,35737953558552),(1251,4362543159),(1252,133604757094517),(1253,990912328639144095),(1254,711635265403674654),(1256,13872496542762075086873),(1257,1062978719844098255),(1258,13208332681418425950255),(1259,113810192195734),(1260,1693488158186733624),(1261,129207784259693),(1262,6442721311),(1263,1058466322848465038),(1264,11843354666614263267366),(1265,299601136617913825975664427040),(1266,11806461178466844147744),(1267,13577348630436500594705),(1268,1693419987257720888),(1269,184175177629744),(1270,127007485984943),(1271,1058448728581857422),(1272,35365286459710967164330002),(1273,927808048926761015),(1274,119859251167286),(1275,1026941125658230984),(1276,1103514964042612886),(1277,19647073935791654179119126),(1278,19647258430258388293386262),(1279,103915594293390),(1280,96218677321870),(1281,134706416500947),(1282,941366135064109212),(1283,8744526850458294542350),(1284,1693488158186602552),(1285,1058466323049865370),(1286,1693481561116835896),(1287,11806461178465904492561),(1288,466999),(1289,1089973376687325334),(1290,113810661957786),(1291,972895730905194646),(1292,8080624275417260540046),(1293,133605831155925),(1294,1094495120404332698),(1295,3449191),(1296,1040449725315760270),(1297,968389380955103382),(1298,14430126247),(1299,8412710711340798935190),(1300,936862535503962271),(1301,87420771614784),(1302,11806956639297712128032),(1303,113813010833550),(1304,118211594494102),(1305,120410617782426),(1306,99517681959056),(1307,747680009636225049),(1308,118211594543254),(1309,1515693),(1310,8412710711890890293448),(1311,13872496542762007986201),(1312,932356186829086879),(1313,73148535509370650542596246),(1314,1094477526070509718),(1315,1094477526070542490),(1316,1035858154019414040),(1317,1585320401054203921),(1318,3984965147614998290464),(1319,1094495120471548054),(1320,129207314784410),(1321,1094498968963555482),(1322,1058466322915647686),(1323,12986944727638752886809),(1324,157787166998576),(1325,26599578134303431016529942),(1326,8966113030801762697370),(1327,10551929440923711389721),(1328,1094498968359362743),(1329,127007620407462),(1330,8634067138824709456076),(1331,16926990841650492131688462),(1332,96768768655505),(1333,986391685037965471),(1334,1089998115900416159),(1335,1544788004408262688),(1336,29319698144468883111936022),(1337,29319845686895725909377038),(1338,11806208971389213605905),(1339,29319698112917294823981078),(1340,29319698112917294823981070),(1342,86441406101644783734988825),(1343,15638003897),(1344,68916704768358342830153928),(1345,1040449725517127830),(1346,1094490172064940138),(1347,36573843362462369485094944),(1348,129207784661197),(1349,129207784562893),(1350,100953866267494516076961806),(1351,26296202859679909463449626),(1352,1099011914909311159),(1353,932347937874485393),(1354,986376289995956366),(1355,1044962120431952041),(1356,11437373169657520209951),(1357,1589814654229102662),(1358,29319698112943136233275424),(1359,102815746965565),(1360,108202661326189092844003375),(1361,11806208971389616259097),(1362,1544752266454679566),(1363,1657384043480358991),(1364,26599578080272879938953242),(1365,12987052816778052313120),(1366,1441253589946597408),(1367,133605830877365),(1368,1441249191900184608),(1369,827009236169709322316370542671),(1370,127008090284215),(1371,1067478470241165512),(1372,1445722007819452472),(1373,708168201471936029885886365727),(1374,1967611635298214628990811881299983),(1375,133048558100567),(1376,36573806468974221797482528),(1377,1099011913835569335),(1378,4908806161114454398808884743888928),(1379,87421510402081),(1380,36573991003987097997140038),(1381,113647550331341190040584248),(1382,100061531529270),(1383,14497276114),(1384,13960339658),(1385,1058448728514674833),(1386,15638044840),(1387,13577290080341602082863),(1388,12349530290),(1389,10551929453568162258970),(1390,8929215044004330766538),(1391,12214345785),(1392,289712427268365160154757873716),(1393,1612355193965133894),(1394,824256049930616982),(1395,542278793642921171429886263318),(1396,1058448728514478119),(1397,127000640020519),(1398,7600761199081552486428),(1399,113811198918822),(1400,127558852821199),(1401,2914918847612801204241),(1402,15503999081),(1403,127008761307311),(1404,26296534923593984359268377),(1406,127008023134358),(1407,127008023134367),(1408,117659958239255),(1409,1765467132109586471),(1410,1058449279075868826),(1411,8929070911221921120426),(1412,12618009843415447429145),(1413,118208238706833),(1414,986404330831208603),(1415,1058442131310518414),(1416,113811735707807),(1417,87971601694743),(1418,3579060207452397232153),(1419,120410079993883),(1420,120960976576587),(1421,10552235715936553009183),(1422,3837283091039662768160),(1423,96768768680078),(1424,19647258394216945615585294),(1425,842269349196734606),(1426,10551785325185745502233),(1427,7600878300365559554063),(1428,127558851551271),(1429,125359158263965),(1430,2744641),(1431,8412670175095660576910),(1433,1094503917571219669),(1434,12214255646),(1435,827042477460455760500823244872),(1436,1441249191900151840),(1437,53332287348800),(1438,819754099772031030),(1439,133605831139541),(1440,133605830860978),(1441,1094478076094898330),(1442,127008761258150),(1443,846853145309220565352855535686),(1444,130305953980587),(1445,12654903332112488210463),(1446,7564079388915934544008),(1448,127008023134391),(1449,133605361385687),(1450,109413152407694),(1451,65889777844154731103141898),(1452,1044962122311000233),(1453,86867257516055),(1454,1040455771018805398),(1455,127008761110687),(1456,133603213639863),(1457,10551893420373096783894),(1458,932332544577454225),(1459,1058466323519676623),(1460,8929215044004330725581),(1461,8670996659617572446408),(1462,1058470170803519662),(1464,127007486197935),(1465,936862535235526815),(1466,8670987648019868508330),(1467,8412701696994047139994),(1468,846849518089030855946956030024),(1469,1062970472500002995),(1470,118761685827751),(1472,8670987648019868377263),(1473,129207314809039),(1474,121510666248348),(1475,15089887047994768236578),(1476,10551929453568162258958),(1477,1026942225639629000),(1478,824254950418817166),(1479,4464575984982540353574),(1480,3837359664879322398752),(1481,127004733939783),(1482,3984965147614729855008),(1483,12987052816778589241376),(1484,113808983597127),(1485,127558852665510),(1486,127558852665527),(1487,133055538471123),(1488,1040428282691272873),(1489,127008761389254),(1490,10551947455322220896270),(1491,118209782366383),(1492,1616849446132883526),(1493,113947088066166841755746318),(1494,118211460325521),(1495,1026941125658214554),(1496,8966144560948835467414),(1497,571996609764109550677863374870),(1498,1089990971020722319),(1499,1094498968359354550),(1500,8634058125027579388063),(1501,1026938926433427615),(1502,102815075917981),(1503,1094498968963571890),(1504,71946493676246668789299004826024402958),(1505,118211728785558),(1506,1040432681274695830),(1507,119853277724705),(1508,1058466321506099357),(1509,133055269191769),(1510,118211795869846),(1511,127007553347743),(1512,1058456975590146147),(1513,1040455773166624934),(1514,601708682971479263127449272524),(1515,1058470171944542378),(1516,837748699420827695),(1517,129206173646957),(1518,129204025663563),(1519,6863008500583537827867),(1521,103916399558752),(1522,963869287847886937),(1523,8412692696942356586638),(1524,19647258394225192691089440),(1525,1044962121573064870),(1526,128107534688406),(1527,1445686270402904102),(1529,15503999119),(1530,1040450275608436886),(1531,463043377573595008880301309966),(1532,128108541436054),(1533,118210788769881),(1534,120410080534685),(1535,127008760971415),(1536,129206173147179),(1537,1693488158186725464),(1538,101167352037535),(1539,133055739773139),(1540,1035927976296177703),(1541,8966144560948097646746),(1542,6899906536318566621334),(1543,56524034363536096271450254),(1544,510087517066008437640422227994),(1545,927828394320977935),(1546,12322888959833724805134),(1547,1855536377958367264),(1548,12617969311018801094687),(1549,130307833036971),(1550,7600896314770914394139),(1551,160949132097932079029763121166),(1552,26296202859679909463449614),(1553,1504255607157899278),(1554,113254932553775),(1555,31435871776156540622946342),(1556,927828388952268815),(1557,1089970077414260850),(1558,1089973376486047912),(1559,986391134678106271),(1560,11812593834),(1561,810742502202261534),(1562,73450656103665879947215002),(1563,6899893027719043416128),(1564,98967590600768),(1565,36574286124867380446691360),(1566,1094503917571063974),(1567,1035945575864393792),(1568,1094503917638443174),(1569,102816753819818),(1570,101716571013289),(1571,8194885798074113179567715988537373),(1572,8929066404873380405418),(1573,121510666354899),(1574,35365286378646173804355594),(1575,129207784300717),(1576,842269349196808334),(1577,85768417255452),(1578,119853277724761),(1579,4464575989929402900497),(1580,981886983817895994),(1581,118209245339802),(1582,986406528444915871),(1583,14430126223),(1584,118761685901495),(1585,986391685037899935),(1586,7600878270131204579382),(1587,102816485359786),(1588,579425456084775310560231620640),(1589,1058470170803527855),(1590,96218677297311),(1591,15504023778),(1592,1892581),(1593,1058456975657263213),(1594,4464598507927002882065),(1595,133056612122702),(1596,127008761053359),(1597,96768768680081),(1598,96218677321873),(1599,128657491869774),(1600,711635268088307742),(1601,1585320401323024416),(1602,1657391190574424112),(1603,13577348633185682464815),(1604,133055537987614),(1605,711604479078096926),(1606,86867928686625),(1607,1950155949793017888),(1608,990912328639144093),(1609,1089990971021189270),(1610,86871888371745),(1611,1094503917571219657),(1612,819734301381173264),(1613,1053962173465305230),(1614,262470491963684848499740205066),(1615,16242262245),(1616,1089973376687399062),(1617,108202698242195238399959087),(1618,119860794867915),(1619,10469711900),(1620,12349530255),(1621,127008760987814),(1622,11142761248908380553254),(1623,29319845682384428492775456),(1624,101167352111263),(1625,113259362123857),(1626,114363102257303),(1627,133056342933609),(1628,128658296356969),(1629,98967590600824),(1630,1090000867968204970),(1631,129205167063215),(1632,133053390503966),(1633,8043618117555973234715),(1634,711635267551420446),(1635,124806650757288),(1636,8412557571359201657000),(1637,8043627195683057156252),(1638,1693419988130259000),(1639,15089733908563597959195),(1640,990912328102273181),(1641,8929246549407895470222),(1642,16616952418619873158892010856570388506),(1643,123314123386407213708361757),(1644,8412557571909225906343),(1645,53198565936812241898799240),(1646,127558852731046),(1647,1053969871388991654),(1648,12618036865013211848726),(1649,2028481148842970340611067096481802),(1650,1040432681274720431),(1651,133605092925618),(1652,118209849516198),(1653,8486430102296889712670),(1654,8375664084311025746090),(1655,4316911943906366947368),(1656,102816485359770),(1657,1053941280395296874),(1658,927840490828922958),(1659,8486430115490425069607),(1660,12987449133545864831007),(1661,981870484633411611),(1662,12987597757831394820128),(1663,15704998003),(1664,1035883993079472151),(1666,8485749997727039873047),(1667,126456320385126),(1668,1089937637928345689),(1669,1035927977906790439),(1670,1094502817254269082),(1671,12322780866295170981919),(1672,11437373169657520111647),(1673,411077715929231053555777641852316439298066),(1674,206716307021912),(1675,100616455241785),(1676,1040432681274704047),(1677,1072111387911702669827462397966),(1678,8043744286519219970071),(1679,127008761110703),(1680,960671696029296936800586317853),(1681,34456821103986127669518346),(1682,133048558035023),(1683,133056611729438),(1684,106691651544554202632413198),(1685,128658095661223),(1686,102258474164279),(1687,113643491624268673533354039),(1688,13208332681419566997542),(1689,927841584031473721),(1690,6715425585332478287929),(1691,103915124400186),(1692,133048558166105),(1693,851230361647308827),(1694,1396214294466838550),(1695,93698687838172068329078806),(1696,981870487184056384),(1697,12483190848),(1698,1026919682966642856),(1699,1053944579467083944),(1700,16242262202),(1701,133056612188246),(1702,128656686399566),(1703,13873005512194010202168),(1704,13872987473606244515896),(1705,8043483056850581823504),(1706,15704998008),(1707,128655343992862),(1708,7600896314764337471503),(1709,15705260152),(1710,126458467803238),(1711,128658297274470),(1712,128655344189494),(1713,133056343523430),(1715,6509830175),(1716,16242131130),(1717,14631256088),(1718,16242130968),(1719,113256207949902),(1720,981883686357368922),(1721,102261091672122),(1722,12987435648586110173216),(1723,126451958227008),(1724,1585380325042389024),(1725,8043708236831480209423),(1726,846779545692659869),(1727,8670987648569691291822),(1728,255042247670909137507758366745),(1729,1094477526070509711),(1730,1058466322848464977),(1731,128658297012326),(1732,16241868896),(1733,8966158069548157657238),(1734,1026938926433222801),(1735,1040449725315760209),(1736,8929151952371149709393),(1737,29319698108436786014584863),(1738,1657384043480096815),(1739,1040450275608486038),(1740,119860593377358),(1741,69823878775441777262977166),(1742,3837359664877107675153),(1744,702640713217220636),(1745,891791900586811473),(1746,127005942538399),(1747,100616052662417),(1748,133605361377423),(1749,9664077871),(1750,12322785372643577421855),(1751,1884256),(1752,1058466322848006215),(1754,102264246001680),(1756,73148683047312037197529166),(1757,12483190808),(1759,15704997912),(1760,119859250855952),(1761,15680196381248863199246),(1762,117660227149882),(1763,12322888959833657188366),(1764,1058466322848464911),(1765,12483231859),(1766,16241868920),(1767,128657223270489),(1768,15704260667),(1769,15704997984),(1770,1585320401054195729),(1771,1612398076126617698),(1772,36573806468974221193379865),(1773,1932097572630626336),(1775,6899884020519587233856),(1776,14630674496),(1777,8929201529900201680943),(1778,68916852360328629752225946),(1779,133055538380878),(1780,1089937637928083513),(1781,14631256128),(1782,1950094376537808928),(1783,16240869435),(1784,945838393240854617),(1785,8929291605748087439565),(1786,16242262080),(1787,16242262040),(1788,113262180851790),(1789,27586980878749665626076606430770404511516331360285),(1790,120410617389210),(1791,85768417058849),(1792,981886983952146465),(1793,66497856869826268782346380),(1795,96722994338300242984181820),(1796,133056612319334),(1797,125904685375521),(1798,73148683042801838890270862),(1799,391225626220649141089316634654),(1800,68915671633582329186009230),(1801,8080642281021287686286),(1802,8929210538203599462559),(1803,96218677297201),(1804,120409073909919),(1805,927808049665204302),(1806,1914087021539237905),(1807,111229809129349007580717121),(1808,2312457168331085211591417321242682),(1809,113810125045910),(1810,118211392823450),(1811,15772459210),(1812,837755296960430113),(1813,1491001),(1814,133048557903905),(1815,128657491476510),(1816,128649974259743),(1817,981871586695659553),(1819,819702965232459799),(1820,15704342561),(1821,927808048926826553),(1822,29319845682366284873023505),(1823,981870487184031777),(1824,981897974974726225),(1825,1441187618913452079),(1826,708186330525489717430808944659),(1827,10604478497),(1828,1441251940679155744),(1829,16926990787607296603275286),(1830,217897094025042689138154979348),(1831,8377647825138995449960361045000223),(1832,86869472190497),(1833,927828391167139870),(1834,11807006178347145617440),(1835,51683349887643250088689678),(1837,133048557903929),(1838,12482723873),(1839,127558852731055),(1840,127008761372847),(1841,113647623771502378138214455),(1842,11806704430571753766944),(1843,1058467422225785007),(1844,1089933788496732241),(1845,282277834454694390589498318875),(1846,16241279009),(1847,23878683266337681841504273),(1848,1058448728514699406),(1849,15705260096),(1850,1053900591283314717),(1851,1053928081825996833),(1852,1058448728111824942),(1854,10588822942266880737311),(1855,1445708812606103584),(1856,1089933785677684759),(1858,1950076232918024206),(1860,8670811988941159653545),(1861,73146911993221933660700786),(1862,990912328102273183),(1863,5973401664),(1864,1697973063901700118),(1865,1094477526070108243),(1866,101167352111254),(1867,846824436014648203379881992214),(1868,26297162157915291007500302),(1869,100061397123095),(1870,1585388571379499040),(1871,113257818472505),(1872,3837283091039662759968),(1873,96722736381154319414001696),(1874,113261912113209),(1875,12618117929806504124441),(1876,1010262438977979510750339252296),(1877,10551929459065653248025),(1878,3568267612491176605112818704635927641689686029),(1879,96722736381093845670412320),(1880,86744892106313027725754400),(1881,15237366406848918536209),(1882,2398324453402820730905),(1883,1585320401322639377),(1884,1585320401054588960),(1885,1058466322714157231),(1886,127007485976746),(1887,1932097572630167569),(1888,4949509651067026421044859769364655),(1889,1012721392766666868564733173774),(1890,8633923006042299809964),(1891,1288108110657085466),(1892,13208904651217364893760),(1893,16242131008),(1894,123323051700608133906350132),(1895,1058448728514551950),(1896,12986944724889504055321),(1897,4295237663),(1898,1360122824748253222),(1899,599199553226488968482791030816),(1900,1089985472926007438),(1901,1072087206259336866963938205728),(1902,599232802117798418224710410263),(1903,1000285777286429109445917474850),(1904,113648067038308898031018039),(1905,160950038534037874867708354574),(1906,2914878330060635635743),(1907,19647221496225198569111566),(1908,1288112508703596570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc455f8e251061 0x1d42c58e6d0e2e 0x2c146f38b6510e2 0x3b417e852d0c76) (w 0x2a2025c04b007e 0x32441d180790846 0x80402584a919a2 0xbf407682e305ca)) (q (w 0x10842d4404b807e 0xbf42548c91073a 0xc7c216807880eb 0x368a03bc39d0b52) (w 0x35d425c80430672 0x2cac45f891b0422 0x39240c3863f0c8e 0x35e203cc49104ca))) (q (q (w 0x10c0318d1b0d3e 0x21c403c80bf0276 0x1a1409e81671d96 0x76c01b80770922) (w 0x12c03a863b160a 0x3b417282e303a2 0x35c2025c03f05fa 0xeda03bcc2b0b16)) (q (w 0x248203cc4b908ea 0xb9423e80a783a2 0xf540298ac519aa 0x11ec4188c931bce) (w 0x1e5c17e82c901fa 0x2ac2c5823110ae 0x320c5e0869e8153 0x308a08cc0530462)))) (q (q (q (w 0xefc4b6812708fa 0x14c641869f0d26 0xacc60f411f9bce 0xa361b88c7284cf) (w 0x11746ec42ff8a86 0x2f04339851a8603 0x215c407879700a6 0x167c29343499cda)) (q (w 0x32fc31d43ff8992 0x3a2458344219ad2 0xf7c0a2875b05fa 0x30ac62282410e2e) (w 0x18ec0ee884b107e 0x1941c241459ad2 0x13241ce897f063e 0x3124103868905c2))) (q (q (w 0x10840a282fb189e 0x5166b4863b03ba 0x35411282b51151 0xb9465f88690f9a) (w 0x5fc0c182f71d16 0x35a431d81dd028a 0x278a0a2c84b02a2 0x1f341258421856a)) (q (w 0xbdc74582e110d2 0x39c442581510306 0x62c0ee821f044a 0x18ec0a28043019e) (w 0x334c62444239ad2 0x39c42118189189e 0x77442c81450086 0x25fa0a2cd690c76))))) (q (q (q (q (w 0x313c62484c900c2 0x184738442383ba 0x1da216cd690c76 0x108e31d8d690846) (w 0x2b4c0d48cb71205 0x92429682b51a12 0x16a443487cd044a 0xbdc1458e8b197e)) (q (w 0x1dec21684230306 0x18ec6b481dd028a 0x3afc32341459096 0xbe403984970e2e) (w 0x3b415a875b1cda 0x20fc74582e50f9a 0x5fc0a280371096 0x35a443482f70306))) (q (q (w 0x283c4f38dfa8517 0x19244c6830b134a 0x125c75b869f0d32 0x231c45f804b0eb6) (w 0x1e5c38b816507be 0xbe4211c77b10ae 0x9a4434828b03a2 0xdc118884b107e)) (q (w 0x212a145c77b028a 0x12e2216c14505f2 0x263448d8543128e 0x2c7432286470a06) (w 0xf7c0bc82bd00e6 0x10b438b842302ca 0x20fc407850f10d2 0x51401b82311096)))) (q (q (q (w 0x5e631d81d10ef6 0x108e2a28da5196d 0x10b61ef842d0e2d 0xba41568b070846) (w 0x19244c6830b061a 0x8c4425869f0d32 0x35a43bd8145006e 0x212a145c28b02f2)) (q (w 0x35f2211c77b085a 0x108c25c442d85fa 0x1d6c24b815d0516 0x35a43bd8179085a) (w 0x35a20bcc84b107e 0x192418582e91996 0x48411884b90d3e 0x51401b849701fa))) (q (q (w 0x212c0bc8151107e 0x104c04389a68517 0x444087804d072e 0x22242f58ba5024a) (w 0x257c31f864106a6 0x37424b81510616 0x21c1748cca810f 0x1e5c6b480fd0516)) (q (w 0x8c441f8857101e 0x5e40908145006e 0xd0c41840879096 0x11fc02184330792) (w 0x22243458127024a 0x2f2a087cad106e2 0x44602183c90686 0xbd430c81b10425)))))) (q (q (q (q (q (w 0x241409381e90be6 0x18fc18682710222 0x1e5c6b482c9021e 0x54408f823110ae) (w 0x1cea087c84b107e 0xefc054c1250152 0x35408784b70d3e 0x5446b482fd05ca)) (q (w 0xf343ad884b107e 0x21c0bc8145006e 0x192472d830c821f 0x43c25c869f0223) (w 0x5440a280370462 0x2a2087c84b02f2 0x20fc43488c71112 0x5440a280370462))) (q (q (w 0x21c3ad884b02f2 0x1342d540a99ad2 0x20c409381250172 0x379c465846d12b2) (w 0x12c401e8d2507ba 0x125424980a9079a 0x215c407879708f2 0x5440a28037107e)) (q (w 0x21c3ad884b02f2 0x246c73484b8807b 0x43c185895f0c8e 0x51401b8231007a) (w 0xf6425817902a2 0x15ac4a288e510c1 0x130c29083250b52 0x1aa417e83c70792)))) (q (q (q (w 0x241427f875b0086 0x143c23c8493092e 0x8c441f8857101e 0x5e40a88145006e) (w 0x18ec6b4803d03a2 0x1c5c1ee83db079a 0x212c1ea8de707be 0x37a4186408790d2)) (q (w 0x39a404384b68153 0x212c0bc81510d3e 0x51401b82310222 0x21e425817902a2) (w 0x151427d8b9b196d 0x83c0c581110d9e 0x21a46f388c7117e 0x51401b82310692))) (q (q (w 0x744425817902a2 0xf67658087007a 0x32fc01b82311d95 0x21e31d8d69044a) (w 0x12da087ccb70a89 0x446323891b1cd2 0x191c088891b0971 0x21c76588690152)) (q (w 0xf601e84911096 0xf601e8e2d1d95 0x5643b7842d0e9d 0x13245c04087829a) (w 0x774120805f1742 0xbfc1db40a99ce2 0xbec03b411187b2 0x32fa08fcd6905ee))))) (q (q (q (q (w 0x5166b4863b044a 0x263431f896d0221 0x1946f341118c8a 0x4446b4863b1ce2) (w 0x1c347388043028a 0x162c6b4863b0152 0x31147444111807a 0xc2c1748b0703ba)) (q (w 0x2a4386815f0222 0x77401e858b02fe 0x5146b68d690c76 0x132452187c08153) (w 0x32240a38b8104ce 0x184569800d00ca 0x35b441c80430432 0xf42c58cbf028a))) (q (q (w 0x313a088cd690c76 0x51e66481a70992 0x18fc3a781550619 0xa4c3b7892f085a) (w 0x51c3e082b3126a 0x92c08880cf0316 0x20e4054811f05c2 0x18ec0ee803d0b16)) (q (w 0x3b2c0a28d6d1ad2 0x4460a4864a8153 0xe841c2831f0739 0x76c29a852900c6) (w 0x9fc31d811f00ee 0x13f458e40779ad2 0x13dc0af83d91076 0x18c008870d1bce)))) (q (q (q (w 0x8c401e858b00aa 0x210405480371d96 0x72c6b6803d0b16 0x1de00782ad00ee) (w 0x65c0ea81ed190d 0xbc2db86090c22 0x222445f81270422 0x261431f86cf015a)) (q (w 0x8c4039892d1a36 0x200c28781ad1082 0x52414782ad0f1a 0xb2431d8d6d058e) (w 0x2a401b803d0b16 0x35a413f8ecb0086 0x1dc64482c30536 0x5246b640779952))) (q (q (w 0x35b41598110815b 0x3b2c02181119912 0x162c03b87c10496 0x2d44fd4145807a) (w 0x21c4128d6d028f 0xb944d88131176a 0xdc6b481450cfe 0x1f041258ecb0152)) (q (w 0x21e01e858b00ee 0x29d42a1839b1d59 0x174c31f86c500de 0x8441ec861b117e) (w 0x36ac6f38ac71372 0x154031800d0e1a 0xdc3c688370a1e 0x1f0476580430152))))))) (q (q (q (q (q (q (w 0x74401e858b00ee 0x35a404382df0c76 0x92c03b87c10222 0x3b2c021803d0b16) (w 0x32240568eca80ef 0xb8406a8e56810f 0x10c6b480ad97ee 0x3b2c1188c8900ee)) (q (w 0x44604380a9006e 0x2fda0a2c3cf06f5 0x18fc444812701aa 0x21c08882e90d7a) (w 0x2a401b8d690462 0x322403b8ecb0086 0xba42848126810f 0x8c45fb80ad01aa))) (q (q (w 0x44615087c0815b 0x1bd20accbc71069 0xacc088415f85fa 0x22fc31f830d055a) (w 0x744007822f0422 0xb8c17089b10262 0x2f742a141118086 0x379c1ec8131876e)) (q (w 0xb744b6898d00c6 0x2fdc31f86451362 0x44417482310d7a 0x1dc0438d6d02b2) (w 0x18ec6b480431d96 0x2a401b803d0b16 0xe340f58c9c80ef 0xf641db806f0062)))) (q (q (q (w 0x2f3c1ff40318a1e 0xaec128827c810f 0x194400285f9082a 0xec08381d50c1e) (w 0x1bc00d802703d6 0x379c04383cd00e2 0x17ac2e880350062 0x1904321864512da)) (q (w 0x8bc18589b90c7e 0x20dc31d850f0592 0x2a401b878d1006 0x6b417e874f05d2) (w 0x56416e80d5023e 0xf42c58ecb1ada 0x1194276401b9ad2 0x150c25d84b903da))) (q (q (w 0xf3447f8409106a 0x18ec2878de7010e 0x263416e88031072 0xc2c323891b0c8a) (w 0x162c6b6815905d2 0x9e6b48ecb007a 0x20d2018c1310c75 0x9c018803587aa)) (q (w 0x18fc322896d131a 0x2a401b830b1372 0x3b2c0ac82dd05d2 0xf42c5801b0e1a) (w 0xef427b401b9ad2 0x4b400c4027994a 0xed40108b4d064a 0x2f3c6f38d7b070a))))) (q (q (q (q (w 0x13ec2948371004e 0x1dc2a185450a5a 0x263431f896d0036 0xdc118830b0c8a) (w 0x564174863b0152 0x47c0d182dd1d96 0x6e6b4803d0b16 0xf345e780351bcd)) (q (w 0x6e00d803d0b16 0x13242cf85270c75 0x6e6b482dd0036 0xacc2a68a3f1081) (w 0x2fc41287c115f2 0x22b42c5813b0182 0x564118830b0c86 0xf42c5801b1ada))) (q (q (w 0xba403b80a9006e 0x152c21c401b9d96 0x76c6648ad88043 0x162c41c8d690c76) (w 0x67c1504027807a 0xc416f813a8063 0x35a403b80bf004e 0x20e40be8892804f)) (q (w 0x35a401e858b017e 0x30140d58cbc8063 0x96c0188d710a6a 0xf42c5802705c2) (w 0x9e6b4863b0036 0x5641598bef1545 0xd1c5cf80c88063 0x644412883b094e)))) (q (q (q (w 0x5644fd8031016a 0xdc170824b1d96 0x35b400d8d690152 0xf42c580270f82) (w 0xc65e78de68037 0x246c25d83cd07aa 0x2a8c41a864718aa 0x162c09c813d1d96)) (q (w 0x1dc0548037007a 0x155436d40359ada 0xd43e0403b8a9a 0xd601e858b004e) (w 0x3b2c551889d1da9 0x2a401b89d7027a 0x162c01387c11ada 0x6e00d81d1007a))) (q (q (w 0x2f1c71587a51081 0x35b400d8de70502 0x1f0405480370322 0x20ec01e858b004e) (w 0x6e01e858b006a 0x18fc2aa893f1611 0xdc7658aa313f6 0x9c3e08d6d0152)) (q (w 0x6c06088250156 0x162c41a803d0b16 0x162c0ac401b807a 0x6e00d8027807a) (w 0xf341ea80311075 0x210462a84bb1582 0xab403986471236 0xdc00d8ecb004e)))))) (q (q (q (q (q (w 0x20d401e858b0152 0x262200dc03d0b16 0xacc14b4027808e 0xd60a689268063) (w 0x2a6422b854d0b05 0xf541e48de680df 0x162c41a8077079a 0xc9c3eb4071807a)) (q (w 0x246c0808a5680ef 0x191c026808916ae 0xc344c28e4d024a 0x8c40a482c11d62) (w 0xb246b680b308b2 0x322405480371ad2 0x210441a8ecb0036 0x379a043c03d0b16))) (q (q (w 0x23641ea807111b6 0x376418686471236 0x210464482c108ce 0x2a401b8ecb0462) (w 0x162c00d88351c66 0x6e6b68087007a 0x320c0938371162d 0x19cc34f88891846)) (q (w 0x14c1ea8d1b118e 0x8c433d403d8462 0x1b740374071844a 0x1be343893f0c62) (w 0x152c24584911875 0x3540378c1907d2 0x1be22b8eb115b6 0x21e26e84db0b51)))) (q (q (q (w 0x22635a86e70c69 0x2a605e86ad1711 0x3b4a064c14d1275 0xe9402041018292) (w 0x4461188766820f 0x343a08fcdab0a89 0x1dda096cb6312ea 0x382c422413180a6)) (q (w 0x5e63848cb282b3 0x1f6a0f5c1dd0a4d 0x222477442518bda 0xa2e1ec83b884fb) (w 0x49214dc3550d71 0x26840c442a18172 0x2d421d42bb837e 0xf2c1cf83c885ff))) (q (q (w 0x7ce19281f2864f 0xdee00b80151489 0x1a8c27b8a630a19 0x121c2cd8b42872f) (w 0xe242638a610aca 0xbf407b438984c2 0x1004291863905ce 0xf2c1cb838913be)) (q (w 0x2fc00683c9064e 0xdec1308013018a 0x310c21a8cc6872f 0xaac0cf8b610a46) (w 0xcc2b2439b84c2 0xf2c1c4850f0736 0xaac00781ab064e 0xe261bd8261072e))))) (q (q (q (q (w 0x3b121cbc00f1b05 0x15dc2cd8a3b1c22 0x296a1cdc2610aca 0x268456180d507d2) (w 0x208c163845d0512 0x9841cd84c70d46 0x204c52280ab1036 0xe6e39587eb0292)) (q (w 0x1a8c40e83011045 0x2d0c4d081fd19ea 0x222475580d5148e 0x33c01b80730c7e) (w 0x204c3b581490736 0x291406280bf0e56 0x2d84156837b04c2 0x3b52180c7eb072e))) (q (q (w 0xa240e88a911122 0x10d467a439b9886 0x207441184fd0736 0x67c0c58b610fd6) (w 0xc040d581a5006e 0x20f4373439b8712 0x18e427e858103a2 0x15942b5859b1046)) (q (w 0xdc40e839b098e 0xc040c581a50356 0x2d8415683890fd6 0x331c301430184c2) (w 0x291c0fe82bb0713 0xa1e14381bf04c2 0x277215dc59b0ac9 0x28fc393439b9ace)))) (q (q (q (w 0x22b431f83090ffa 0x2d0a1cfc5f11112 0x98415282ab050e 0xe967498ea6850f) (w 0x31221dec8b100e5 0x115c42543cf8306 0x39521ffc49119fa 0x222431f828f1cda)) (q (w 0x10267408e6d0252 0x1c5c19c88ff0791 0x10c029804718ee 0x102618e8c9f0812) (w 0xf341ea83c918ed 0x21a4508828111aa 0x104e6fb8e6d0086 0x284414084671d61))) (q (q (w 0x4a46fb8df510d2 0x39b46fb80b10826 0x16941704413867a 0x306c1e785388847) (w 0x104e209802a879f 0xac2098e611c11 0x104e20480370996 0xc32216c1a91689)) (q (w 0x1b9c3248631137e 0x115c15a8d2f1d62 0x37d44348cb70502 0x10ce70480bd1cda) (w 0x102401b84cb085a 0x35413a44098826 0x18ec1d983d50b46 0x212c2488c77053e)))))))) (q (q (q (q (q (q (q (w 0x43a14fce6d1a96 0xf2427c8225079a 0x43e0d280650442 0x2f0441480d70541) (w 0x43c01b8231188e 0xefc4c6829f0672 0x1d6c34f86990c92 0x18ec26584a907fe)) (q (w 0x219442b880f0f2e 0x37d44348d4b1cda 0x1cea14fc4090f9a 0x1cc31f888914be) (w 0x323c36742a19cb6 0x1940878e5b0442 0x3541508037034a 0xa7c357848b0672))) (q (q (w 0x132c6a584031bea 0xc7418d8e6d0c76 0x1c5a087c4090f9a 0x64704805718ae) (w 0x31426581a51cc2 0x38240d584f4853f 0xb0414f80371bb2 0xdac434884b1bea)) (q (w 0x25045f68df7089e 0x1f34087833d018a 0x43e73684cb0812 0xe1c14fcbfd02d5) (w 0x4d409d806300aa 0x992150c0f3017e 0xffe35381e10306 0x168c65a8dfd1409)))) (q (q (q (w 0x317409d81370806 0xa8434d83ff00c2 0xc74087877b01e6 0x43e6a4863b0636) (w 0x190c150c8ad1a5d 0x2bdc184884b196e 0x168c50185a905d2 0x352c73684cb175e)) (q (w 0x43c4a78df5056a 0x1026434863b193e 0x89411e8a690e2d 0x22240c5863f061a) (w 0x349c05e8adb1c96 0xad420480d501e6 0x39b41e788691bea 0x35246a587cd0c76))) (q (q (w 0x10cc11281a08813 0x39b443482b5061a 0x31f461544139bea 0x104a219c2fb05ba) (w 0x2b6c38b88890c7e 0xdc406a8d2715e6 0x2b7463b85a31396 0x102418f8b690806)) (q (w 0x43c4a78e6d1a92 0x352c3e6863b193e 0xffe1ff869a8813 0x18fc72a441381e6) (w 0x35456d84659112 0xdc2098d2707fe 0x39b46a48d4b0812 0x111a1ffc7cd0c76))))) (q (q (q (q (w 0xd0c6f1863f04fa 0xfdc5328df51caa 0x43c4a78e6d0646 0x349c01b83ff193e) (w 0x9f631d8d490826 0x1c5c47f8343048d 0x10c029804718ee 0x91e18f8c9f0c76)) (q (w 0x37d4056867f0739 0x119409344099a92 0xffc736827d048e 0x35242098d27006e) (w 0x102213ec0d50c76 0xfdc19182470746 0x349c13e8baf091a 0x39b46a480370826))) (q (q (w 0x18ec64f810f129e 0xf5476b424787fe 0x1026219842884fb 0x397c425827d1c11) (w 0x37d43e682b518ee 0x9f4730850a84fb 0x43c73684cb10d2 0xf2a13ec24707fe)) (q (w 0x10a6032834306fa 0x91c1ff863b04fa 0x3346c6871684fb 0xf3458e8225047a) (w 0x70415a83c9196e 0x29946fa80650686 0x9f419183f710d2 0x132c3e683ff048e)))) (q (q (q (w 0x327c087894f1cda 0xfdc51c42478c76 0x15e42d4427d818a 0x1c5c5c68d4505ee) (w 0x212c65b84570f56 0x21a413e8d4b1a3e 0x253c26583230a72 0x2bbc0eb863b193e)) (q (w 0x1940d28221044a 0x10a45b443ff9a92 0x43c4a78e6d07fe 0xffe123863b193e) (w 0x694708846f1191 0x3a5418f8ba704b6 0x91c64f810f018a 0xa2415144339a92))) (q (q (w 0x102417b825b0b52 0xdc46938af30e2e 0x37cc56e80d501e6 0x39b418f84330b46) (w 0x18ec64f810f129e 0x31dc12381a51a92 0x144c54e431f87fe 0x32dc22b832d172a)) (q (w 0x349468f884b1c12 0x299443483f71a96 0x39b443284cb0646 0x18ec64f810f129e) (w 0xc7c1ff8c77048e 0xffe02980ac863f 0x113c65b83cd1721 0xdf463081c115a2)))))) (q (q (q (q (q (w 0x5aa204ce6d16d2 0x3cc342804b05f2 0x31dc1ea83490ef6 0x37d4118884b0812) (w 0x327c087894f0996 0xdc6a482470c76 0xe3c693404b863e 0x31dc1c38a651d1a)) (q (w 0xc8c18f80371a92 0x43c4a7804b1bea 0x2b0217ccc9f0c76 0x382400a80171a2e) (w 0xd2602c89450792 0x39b41e683df0e2e 0x115c6fa831f006e 0xbe413e8d4b1096))) (q (q (w 0x12c43482470646 0xe1e64f863b021e 0x2e4427d8af1196d 0x352c4258457070e) (w 0x37d411882f904fa 0xdc025832310d2 0x132c0878247063e 0x12e7368c9f0c76)) (q (w 0x3822087cbef00e5 0x5fc0c581911956 0x132c12582650842 0x9f60fa8e08848f) (w 0x351217cc32d1c11 0x115c25b431f8482 0xe3e0298bc0870f 0x18fc498893f0041)))) (q (q (q (w 0x3141848d4b105e 0xaa416081550156 0x37d4174819f1bee 0x1d6417b82fb19e6) (w 0x12c2c4886705fa 0x39d46fa40219a92 0x12c2c482fd0eb2 0xfdc5d744099a92)) (q (w 0x9cc4244433863a 0x388c2d142738922 0x10e469380ab01e6 0x20bc51f854b1d4e) (w 0x16246a4863b1a96 0x5aa223cdf70096 0x119609d813500aa 0x31dc0298c231091))) (q (q (w 0x11b61b8804b0b12 0x2f4c2278ac11c11 0x1194693846d18c2 0x31415582db091a) (w 0x24fc4568273088e 0xc2431f864312da 0xab40df8df702aa 0x18ec26580370042)) (q (w 0xbec6798df505d2 0x352417e875905ee 0x86025858910ce 0x31f427e8e1f18ed) (w 0x398416c8e0915de 0x219c6fa84cb174e 0xbec67980210332 0x352417b804b0b12))))) (q (q (q (q (w 0xb041848645131a 0x10244338df505d2 0x162439c804b0b12 0xbe463b42738096) (w 0x13ec0798967121e 0x3a9c2c280ab1a4e 0x24fc45684370872 0xc242a5863f0c86)) (q (w 0x37dc41782c11262 0x132c20482731a96 0x35246fa82e90c76 0x84025858910ce) (w 0x2be401d88668043 0x55401087cb1a96 0x12c2c482fd0eb2 0x9ce6a48df505d2))) (q (q (w 0x27f42a689b31091 0x219c62e8d270162 0x190c456863b04e6 0x843e582b30612) (w 0x162417e875902aa 0x35246fa82e90096 0x1624233884884e7 0x12c2c488670096)) (q (w 0x6442788e0885f3 0x153427d88eb0316 0xbe443389310b0a 0x24bc4568273006e) (w 0x554184863f0c86 0x37d417484cb0566 0x1f2c6a482fd0eb2 0x1ce402585890042)))) (q (q (q (w 0x9f2010c04b0b12 0x18fc40f88bf0382 0x1bc039854f0056 0xad40e88d271c62) (w 0x132c3e58b070826 0x219c0108d490c76 0x37d401b82311092 0x1c52139c04b0b12)) (q (w 0x38244f380c51b1a 0x219c64f84cb0382 0x9f602585891092 0xf601e80ab16c5) (w 0x31434a80431781 0x214c64f827d0d9e 0x37d4118880d0f2a 0x9f602585891c62))) (q (q (w 0xf5401e8889118d 0x6ac279403d8462 0x132c27d84fd1c12 0xbe6025858910ce) (w 0x2e4438a83cd0691 0x352c22b82f91b3a 0x38c401e881f04fa 0x8c442488670c76)) (q (w 0xf602585891bea 0x133c0f082010b51 0x3cc63189cb05c6 0xdc139803d1a4e) (w 0x8060108d490c76 0x9ce03080bf0275 0xe8c29c427d81e6 0x12340eb84cf0b52))))))) (q (q (q (q (q (q (w 0xbe617282e30916 0x33cc15183170555 0xc5e0d281d705be 0x32a41ea82ad1639) (w 0x2bbc111822518ee 0x349c71883171862 0x382427e81a504fa 0x219c6fa84cb1a3e)) (q (w 0xbe402585891092 0x18ec6a480210402 0x10a41c58c7684fb 0x39844fc85a9079e) (w 0x349c15a806f0056 0x3cc0788e470f96 0x9f46fa88671092 0x8410082f90996))) (q (q (w 0x12c2c4863b1a92 0x31a41208da2862f 0xc5c00a800d019a 0x1bc679802b1cc2) (w 0x2c1c69382b503ae 0x9f40798e470f96 0x132c10082f901e2 0x37d40108d490c76)) (q (w 0x12c2c4884910ce 0x806758812480df 0xb8c23380b101aa 0x846a482651bee) (w 0x1d640ae87cb056a 0x212431d806f0952 0x12c2c48df510ce 0x3cc13282e284fb)))) (q (q (q (w 0x352431d827d1a4e 0x8f43ce427d8042 0x19402b8c770e2a 0x12a43ac815d0922) (w 0x12c2c488490c76 0x1d843d543179bea 0x90474a8715018a 0x384411182251a8a)) (q (w 0x13f40d283170442 0x132c13e8d1f1c12 0x5744338d49193e 0x18ec03784a90eb2) (w 0x37d402585891092 0x5f41638ca884fb 0x3cc05f81e10276 0x352401e8d2718c6))) (q (q (w 0x9f401b863b0042 0x62c5a28e08807b 0x18fc45f820f03ea 0x2c1c15a81d100e6) (w 0xdc118803d0f96 0x12a43ac815d04fa 0x18ec265806f129e 0x37d40108d49193e)) (q (w 0x12c2c4884910ce 0x54470c8d26807b 0x37d46a4863b027a 0x1be02585891092) (w 0x82c11882471d89 0x60c43380211a92 0x91e02585890f96 0xe5427183531055))))) (q (q (q (q (w 0x15b458e8d2f0b0a 0x353c27e8c850a92 0x10840c58cab1c12 0x18fc44288530996) (w 0x19144c68643115a 0x162443382b5061a 0x6a4655427d8096 0x22b413e854d1a9e)) (q (w 0x2124265830d0c86 0x219c3e582b502fe 0x91c01b804b0b12 0x2c46fb427d9bea) (w 0x15c110818b1c96 0x18ec06a80f31a4e 0x1c5443387cb056a 0x162413e8225047a))) (q (q (w 0x91c01b8d490096 0xc5e6fa803d00de 0x104011813b19b5 0x253c25480cd00ae) (w 0x1c5418b82f9094a 0xdc13e8225047a 0x352464f863b048e 0x12c2c48df50042)) (q (w 0x91e037803d0306 0x1d841568eb114bd 0x2e9c1518d4b1bee 0x3540798d27034a) (w 0x91c12d82e31d8a 0x212401e818300de 0x352431d8df510ce 0x86010804b0b12)))) (q (q (q (w 0xf606881090611 0x12e11e8a590ded 0xfba037cb610041 0x91e3b787ef111a) (w 0x1fb41cf83a50ff9 0x1a0431f83090e4e 0xab409285f11112 0x22b474b858284fb)) (q (w 0x18fc321845d127e 0x1db43b383090efa 0xab4723827d0e3a 0xbf4037802105d2) (w 0x291c06a80c5017e 0x9f605580210c72 0x25f42d48ad50a71 0x2d040f084c71d82))) (q (q (w 0x5fc0c181870aee 0x384218bc02106f6 0xd2611081c30712 0xe5c037829d03c2) (w 0x31416e83170042 0xb760378a3b04fa 0x268435381fd0691 0x841cb82dd1686)) (q (w 0x7f613e806f053a 0xb1a13ec3890311 0x29140df8d2b07d6 0x1be010806f03fa) (w 0x7f63e885910ff1 0x15ac2b48e91147d 0x1f6c0b1827a853b 0x9ea16ec7d30fba)))))) (q (q (q (q (q (w 0x214c40688491c72 0x69c01b82dd0b22 0x30c6e780ab0a8e 0x35541528dbf03fa) (w 0xb7603780210546 0xb74263829d0ac9 0x36fc6aa8dcf0582 0xa9405580c30056)) (q (w 0xa76037802103fa 0x6fc1638d2b1681 0xaaa14ec29d0042 0x371214ec29d017e) (w 0xb7601584571ba2 0x3fc3c187d30bcd 0x391406882cf0052 0xefc2f283090252))) (q (q (w 0x296c21c86870c92 0x179a18bc0b30292 0xb3c01480ff0f06 0x4940948e4501a2) (w 0x24c437383bf0bca 0x159c2b58d550b06 0x2cc18b83e90626 0x5244bc84710042)) (q (w 0xd26037829d1aae 0xb1c0df80c50555 0xac1fe85670512 0x25e401081fd0692) (w 0x6fe156806f1b7e 0x1bc4bc8b530041 0x6fc2278dcf06f7 0xb041a441bf80de)))) (q (q (q (w 0x35546df872d1b9e 0xda1a4c06f03fa 0xc341128d1900e6 0x15ac2c186e70c92) (w 0xdec2638567089e 0xb041a48bbf07fa 0x846aa81fd0292 0x36fc14e8d5712f2)) (q (w 0x159a037c1bf00de 0xf220dfc57507f6 0x299406a83371d8e 0x58c6df429d8916) (w 0x1d6219bcdd303fa 0x233a1a4c7450b22 0x3864723437b85fa 0xe2619b813d06f6))) (q (q (w 0xe2e71f858f1ced 0x57c719858f0ef1 0xe2419b83af0716 0xe2609f8a7c866f) (w 0x10ca133c14904cd 0x53c71e439f8642 0x4be16f812e874b 0xfb21e7c14b08f5)) (q (w 0xf6402543ed8626 0xf60aa803c8097 0x9ea08cc1510231 0x534737427b88ce) (w 0x12e0a6804a8813 0x2c82153c369054d 0x131a209c047045e 0xff45df844d068e))))) (q (q (q (q (w 0x2b6c092802b0156 0x2822214c3370042 0xff45a98567089e 0x65444f83308867) (w 0xfd404c829909c2 0x256430586770c9e 0x12742058cd70632 0x160a223c34f096e)) (q (w 0x122a232c43919de 0x160a236c2e30b4e 0x11ee0148a99189a 0x5aa23ec065163d) (w 0x19241848c370482 0x8843b084390d0e 0xb9c6788431066e 0xb8c0378e2b05d2))) (q (q (w 0x842cd856707d2 0x2ac09b82e302be 0x12c6030813b0026 0x9bc20c808b13e1) (w 0xae44e880d1052a 0x18c42f2845d016a 0x138e49f86dd0d0e 0x15dc11081c704f9)) (q (w 0x159c03081a909ee 0x622279c02110be 0x159c3d181c70aee 0x6a427c84f700c2) (w 0x13cc2c788391076 0xfa45dc8c7f065a 0x138c21d8439064a 0x151c0eb8d5b08ba)))) (q (q (q (w 0x2d401082c9066e 0x13ce03780f30376 0x24bc14b818b18d9 0xba415983090c7e) (w 0x2d427982e11ce6 0x12c407984ad0376 0x2a8a258c33700de 0x15ac2c186e70c92)) (q (w 0x10e473983e90ace 0x356c22e82b909c6 0xb2419b80210a8e 0x6ec05a84b1006e) (w 0x782279c4ad00de 0x3cc53582e705f6 0xd220f0c4b109e6 0x1794245803d01de))) (q (q (w 0x1b9c1f484910c92 0x25e451f86db1876 0xa5201ec2b3016a 0x192431883090596) (w 0xfa421c868709c6 0x374c01e856b0ace 0x2d41598d551b9e 0xcdc01085471b7e)) (q (w 0x1bc0f08d610862 0x214c2c887dc807b 0x13ce2c887d28963 0x10545704509901a) (w 0x12dc25d834b0726 0x22b448d84370b06 0x18fc3218647127e 0x2d46df434b88ae))))))))) (q (q (q (q (q (q (q (w 0x78401e81fc8a17 0x7860638018807b 0x36fc18bc45d062d 0x355c4bc847107d2) (w 0x1bc6b082b5007a 0x10c46e7451b83fa 0x5b413689a88a43 0x7bc0d780970052)) (q (w 0x2e2414b82951832 0x18c449f830d15b6 0x1b9c36e8649077e 0x15ac29089310b06) (w 0x8415a851b0ace 0x7f428484b1066e 0x358401e8d57017a 0x331a04bcd5500de))) (q (q (w 0x1cf228dc2fb05ee 0x23fc4c94521910e 0x14c02388230e32 0x14e642e80ad0086) (w 0x27b40e380650459 0xd2116c345119a 0xf3447f87191106 0x24ac597454990ba)) (q (w 0x21745b188230a92 0xba45588b1e8a93 0x314467882e31976 0x2e240218549006e) (w 0x1a1c06a8649077e 0x2f460c83fb14b6 0x1f3c3fe8d5b10ce 0xcdc03780210efa)))) (q (q (q (w 0x16cc1f48097007a 0x192406a89c08a93 0x306405e868714b6 0x15e41ff87bc8af3) (w 0x306405e8aa48b2f 0x165e2cb87b91852 0xc6c532800f0c29 0x15a426384f706be)) (q (w 0x16641af83690042 0x842ba8d5b10ba 0x1c6418f87a286bf 0x308c57980370086) (w 0x217442682e10a72 0xc7c1748520863f 0x208c56d85f30cde 0x122c1b8837d01aa))) (q (q (w 0x1df404b83370912 0x1ff403787cf007a 0xc8c2b484c70aee 0x356c4a785670aea) (w 0xc7e010854910ba 0x159c6ad859914c9 0xc7c18d80210a92 0x14e401b431f8766)) (q (w 0x15a42638337045a 0x25c18f88230042 0x15d401e877d0ffa 0xc7e01085490ace) (w 0x115c3f883ff0ee1 0xc9454b8dde86d3 0x29dc53884fb01aa 0x148622b83d50dbe))))) (q (q (q (q (w 0x38aa29cc9cd0ec5 0xefc5b1454980de 0x14842c180370dce 0x1ee43f880bd08ae) (w 0x15d611889848a43 0x169605e85a380a6 0x244466382410341 0x2f422b84090e1e)) (q (w 0xb8c1df8b1a8ba3 0x24c42c182e90dce 0x16962d280370ba2 0x25443e183d511ad) (w 0x148621885210b4a 0x1dc422b8e5311ad 0xcdc03785490a42 0x15dc2b484c70ad6))) (q (q (w 0x25c18f83b30ace 0x3382290c021007a 0xcb40544577817a 0x174623d8b888b4b) (w 0x10f4304832d0329 0x24fc2db81771a22 0x5c404a8623125e 0xba418489fd0c7e)) (q (w 0x2b6c01480d505c6 0x2f41648b631712 0x106c0d48b92812b 0x24fc45684370b0a) (w 0x3ae401b86930d2e 0xcdc03785970f86 0xecc18f8097007a 0x1bc566852107d2)))) (q (q (q (w 0x18fc59c81a082ef 0x25420488890e1e 0x1fc44028847006e 0x151c22b828106d2) (w 0xc7c04b803d066e 0x2f4010852107d2 0x15e43f4409582ee 0x18c436e8b8908f6)) (q (w 0x296c343893f077e 0x5dc05e80951832 0xb2419b80210a8e 0x14841f4831f012e) (w 0x5de75c8770812b 0x2d6c21c893f0d26 0x2543b18cc507d2 0xc7c01e833700de))) (q (q (w 0x2560378e2b0a42 0x160c2bf82b7088d 0x222445689230d26 0x35456d8aa90be2) (w 0x3244245856b0e8e 0xcdc2a383e90ace 0x2f43f987e908e2 0xc7c22b806f0f72)) (q (w 0x3752140c021012e 0xa0460c893f0d26 0x115c382806f0f72 0x1b0215bc31f0fe2) (w 0x1a4c49f8c1907d2 0x115c15b8491070e 0xc7c19b80210fe2 0x10ea15bc06f0f72)))))) (q (q (q (q (q (w 0xefc49f8b890782 0x23fc22b869f0d26 0x124425087f1070e 0x2f43fa831f066e) (w 0x2543f5806f0f72 0xa043f84369856e 0x10c3d8428186d2 0x24ac6058b8907c6)) (q (w 0x296c34380d5077e 0x2f43fa83371832 0x1fac15b806f0f72 0xa061408021012a) (w 0xc7c14084570fe1 0x2c7446688968503 0x1c3c01a823d006e 0x1ec41e688ff06ca))) (q (q (w 0x255419b8b890086 0x1bc4a880bd08ae 0xd619c8431063e 0xfec01a88891385) (w 0xcdc495848b1816 0x844aa80970502 0xd618f806f08ae 0x10f215bc4e10661)) (q (w 0x225412c82b70132 0x16c432e86d90c3e 0xbcc0d7817b0b7a 0x266184830d04da) (w 0x222445686810c7e 0x2a3c72587510be2 0xd406a80f115b6 0x1e3c4a88955017a)))) (q (q (q (w 0xcdc2a3806f1086 0xa0404a82c90862 0x25c18f845b08ae 0x115c422872b0042) (w 0xd604a831f08ba 0x15e41f48eb11575 0x1bc3de8d33102e 0x25418f8097066e)) (q (w 0x2b6a15bc0350502 0x15ac06a858311a2 0x15e41f485670916 0xc7c04b83370042) (w 0xa72198c0350502 0x131c46b8323079a 0x12242b4856b06fa 0x6fc4ad82b70ace))) (q (q (w 0xc7c01a8eb10042 0x2c3214ec3370502 0x166c46b82e3079a 0x251438043698ad6) (w 0x3aa21bec3cd07be 0x16141788b870a06 0x24fc4568309061a 0x1a7c34986970c92)) (q (w 0x131c26f837d11b2 0xa741f483690aca 0xcc43c087c50e86 0x25418f833700de) (w 0x8415b80350502 0xda14ec09706f6 0xb840e8822d0bee 0x1e04174830505e6))))) (q (q (q (q (w 0x27b21b4c4df0f8a 0x1af41858037044a 0xda62e3864906d2 0x131c3e48c030ac9) (w 0x1a7c34b88ad06d2 0x252c15e83370042 0xc7c15a809706f6 0x164597436980de)) (q (w 0x37541e687010dc2 0xa7415a83690976 0xcdc037895b037e 0xadc01a8281063e) (w 0xad419840358042 0xd43e18281063e 0xbc4690403580de 0x36450785ab046a))) (q (q (w 0x4a409387010172 0x1eec43e804300b2 0x1b020dfc7c50f02 0x19241df81bf0902) (w 0x1d0c4a783870d3e 0x843e387bd0f86 0x25418f833700de 0xd425484910502)) (q (w 0xefc31885d0837f 0x296c5738687100a 0xfa424184811832 0x151c2c1856b0ace) (w 0xb2421883370042 0xad405e8035012e 0xa7618f8281037e 0x2a642f480291a45)))) (q (q (q (w 0x24fc1848b8915b6 0x1b7432483bf0c62 0x842a3829d0dce 0x25c1648431066e) (w 0xa040df82b5017a 0xa4311429d863e 0x2e2456d8a9905e2 0x19241df86310612)) (q (w 0x21f42408a5c856f 0x2e2456d804301aa 0x6fc04b83370042 0xa7422b8845129e) (w 0x2a62198c035063e 0x248c31f8d110132 0xad405e85f11112 0x1a1c37383310133))) (q (q (w 0x20143c78751056e 0xa7422b845b1086 0xb2419b80210a8e 0xd42548095012e) (w 0xc7c14081bf056a 0xe1c15b869e853b 0xa743ff88170e96 0x124425481bf056a)) (q (w 0x842a38281006a 0xc7c04b82c9066e 0x27841844035812a 0x2de4178826f09c2) (w 0x1b5c1f48b470ae6 0x127c2b3864f0cea 0xd542b5895909fe 0x16142c18393082a))))))) (q (q (q (q (q (q (w 0x1a7c37383870976 0xcdc01085470d0e 0x1d9c3b1809508e2 0xd429c87730ed2) (w 0xc7c22b806f007a 0xf745c38cd6837f 0x1da43af83870976 0x23aa140c4570ee6)) (q (w 0x2de405d84e10c7a 0x3b341f4834f0872 0x15ac2de85670cbe 0x22b42c28583036e) (w 0xa043498697127e 0x25c164802105e2 0x2543b9875f0ec6 0xc340f7863108ae))) (q (q (w 0x1d9c0df86490612 0xf418f80350a72 0x1cfc3b8833700de 0x25c01e803506f6) (w 0x6fe0d78464806b 0xc24186845b05e6 0x1a1c373863f0132 0xadc5478e4b1112)) (q (w 0x2f415a80dd0dd2 0x7bc0d782f48503 0x18fc184830d04da 0x2a3c7258adb1112) (w 0x9b617e88ab017a 0x151c140829d8eb2 0x25c16483370042 0x39cc03781bb056a)))) (q (q (q (w 0xf401a8e2f063e 0x163c40688530f2a 0xb2419b829c8503 0xc7c73982b5012e) (w 0xd40dd803d1c5e 0x163c429879500de 0xdcc1f8847e853b 0x188434882590932)) (q (w 0x6bc2fd817b08ca 0xc2418682f105e6 0x1a1c34686e70c7e 0xadc5478e4b1112) (w 0xa0414e80dd0dd2 0x163c3ca8853101a 0xb2419b80210a8e 0xc7c73982b5012e))) (q (q (w 0x6ec01e8e2f017a 0x62206ec06f006a 0x1c3401b891119e2 0xcdc0d682390456) (w 0xc7c73982b5012e 0x6ec01e8e2f017a 0xd406e883900de 0xcdc136874e82f7)) (q (w 0x39cc15a80970592 0x6ec01e8e2f063e 0x37441b878d00de 0x115c1d741ad806a) (w 0xc2431f892f08f6 0xadc37382e305d2 0xad406e8803035a 0x39cc03781bb063e))))) (q (q (q (q (w 0xb2401e80351c5e 0x842a38337012e 0xbcc232422b81aa 0x5ec31f845b0612) (w 0x261461088890132 0x2f406a822b1712 0x1a1c04a88370f1a 0x200c0d682b70dce)) (q (w 0x6ec18f82b501ba 0xd47178e7300de 0xcdc04b82c9007a 0xc320bdc0210a8e) (w 0x26431f845b037e 0x392c56d82f31112 0x1b9c0bd8247151e 0x6b407e82b70d0e))) (q (q (w 0x1e344018837012a 0xad471780bd01ba 0xc7c01a81bb1ce6 0x1bc01e80970592) (w 0xd619b80210a8e 0x15cc20a84b7075d 0x16f42b386d907fa 0x16142c181b70ad6)) (q (w 0xac2a386930dba 0xcdc1868021006a 0x2efc3528978807b 0x8340ca84df098e) (w 0x175c2da86070526 0x8401a802b0a8e 0x217c5df8d5c812b 0xd40158021098e)))) (q (q (q (w 0x2dc11d8094812f 0x22244978125024e 0xba417882f3007a 0x3f419b8309061a) (w 0x200c671403d8242 0xebc25b8aab092e 0x131c4868c7f009e 0x15ac2b3856507fa)) (q (w 0x160c05580b70086 0x22b448d8125024e 0x18fc32186471112 0xac4ad8337007a) (w 0x10a201ec021006a 0x163c3738837077e 0xf601e88531a2a 0x25e449883fd1391))) (q (q (w 0xac19b82c905de 0x2bf204ac021006a 0x1b9c1df81250156 0x159c263856b0b06) (w 0xf40dd83fd177e 0xd40158337012a 0xaa01ec02100de 0x8401a809996a6)) (q (w 0x181c039819481bb 0x6dc17882f30bae 0x1604184830d09a2 0x17c444488ad0c7e) (w 0x170a0bdc1251c96 0x2ac33241ad844a 0xd40158337024a 0x1cc5818292837f)))))) (q (q (q (q (q (w 0x13440db85b50bae 0xc340bd8581016e 0x5ee18482f305e2 0x392c47580b704b1) (w 0x1b5430f85fb035e 0x135420885730da6 0xc3417882f302f6 0x22b4491863f0612)) (q (w 0x137c0df85f11112 0x6ec19b80210a8e 0x3744bc82c900de 0x1a920bdc03d089e) (w 0x25e409080fd05d2 0x190c4568ccc837f 0x25c19b81bf0612 0x8426385650ad6))) (q (q (w 0x5ec01e844f01ba 0x1e342e28428807b 0x1e54475858f0c5e 0xf40b8816d0f02) (w 0xff457e403d80de 0x22c068871c82f7 0xa5c14a81af0b6a 0x1d7c31885e5089e)) (q (w 0x2ac0bd41bf8ee6 0x151c5358763037e 0x34404585b4837f 0xa5c14a8dbf035e) (w 0x12c43c1817b0156 0x18c418681bf1ac2 0xbc417986490bca 0x160c49886e705d2)))) (q (q (q (w 0x131c227856b012a 0xff45df80dd0ace 0xd401583370a8e 0x152401e802100de) (w 0x31fc1d68e5e812b 0x14dc1d48ad11d8a 0xcdc2968c1b0746 0xb841d780350056)) (q (w 0x21dc49441bf92f2 0x16a40708b851716 0x256c253844f037e 0xac2638aff0ab6) (w 0x2b2a0dfc021006a 0x152425381a3089e 0xd1c01a802b098e 0x146c1848643115a))) (q (q (w 0xcdc26381bf05d2 0x25e401a802b0a92 0x129c1a38ba2837f 0x6241128b1e841b) (w 0x19240eb8061061a 0x16041de86e7006e 0xb84106809709fa 0x15244ad83370b36)) (q (w 0x15942b58b4112f2 0x6fc01a802b0042 0x3f401e80951c5e 0x163c3a7403d8a92) (w 0x25e40af80958eb2 0x6fe6fe834882bf 0x2efc26380c102f5 0x8401a802b02be))))) (q (q (q (q (w 0x35842148d5682bf 0x10a43a1417b80de 0xefc0bd837b0e7e 0x113c2b585830dce) (w 0xac1fe80dd0ace 0x1524010806f006a 0x24120bdc03d02be 0x2eb2115c22f008e)) (q (w 0x119c100423991fe 0xcdc1d784ad0162 0x38bc03781bb0a92 0xf601e817b02be) (w 0x39842b58ccd012d 0xd401587a30aca 0x39ca04bc9790042 0x38ac219415f807a))) (q (q (w 0x1d9c21485f1115a 0x8401a802b14d6 0xf4037815f0f72 0x17c471588de82f7) (w 0x169c4e587670852 0x15ac06e844f02f6 0xd401583fd0ace 0x1bc0af87b90042)) (q (w 0xf601e81fd007a 0x374673835f08dd 0xd401583fd0ace 0xf46ad815f8042) (w 0xd046cd8b7c807b 0xf1a0bdcbd317e6 0xf2123c87d156e 0x1a9a136c9791156)))) (q (q (w 0xa064bc803d01aa 0x159421f88cd098d 0x16142b584fb0ace 0xd4015844f1262) (w 0x15241848643115a 0xba401082811ab6 0xa7619b826d1ce6 0x25c0e38cdf0575)) (q (w 0xbdc13e88c90336 0x15241848643115a 0xf406a82e71ab6 0x39cc17482fb0502) (w 0xa7419b897904da 0x25e01a802b0042 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787965338231652362),(13,1982682),(15,12215115830),(16,1982698),(19,14508844000472858901004305),(21,1753174),(24,11437274089914821189654),(25,134706483552362),(26,15704932439),(27,1425454),(28,1058472916629209118),(29,4464630027627306311705),(30,15704932378),(31,16241868957),(37,3984852540028033908753),(55,15704973490),(56,91268995096625),(57,1441187618644942880),(58,8929287101596556484765),(59,4103500469015178422492514847139928739888300066),(60,871610736541923756916582121486),(62,1058466322848489614),(64,1058466322915647630),(67,15369732284),(68,130568453148416927244681254),(72,1504313882482171918),(73,3813882065134531181969828853543102339344777250),(74,128657491460124),(75,15705260210),(76,133605361385558),(77,1058448728716075162),(78,1099011914909573335),(83,51684530623402246461054990),(84,26297162157928485549760526),(86,56523849400633970967961614),(87,155185875094005305429377127046689518272544),(100,2914878330609317625873),(102,11812593815),(103,1058448728514674830),(110,128657559060658),(112,1094496220117393614),(114,117570471175457090184601610),(117,282277532887434866873424109578),(128,2214846489),(129,1657391190238691376),(131,111611974221965),(134,1058459724436398255),(135,19647110851799450009255968),(136,86864707313694),(137,927843784329928762),(138,711654512695713825),(139,788217906391629969),(140,2028481148540997140141485374849055),(141,8782716688776668839248514517295126),(143,1657403834689519663),(150,23879015370789649801011222),(151,6899906540717217112215),(152,8486213898727913283599),(160,86871888756769),(162,99740291233319035324686346),(163,26296534901073237242019865),(169,1099011915513651410),(171,702614872478982169),(172,15369224225),(175,128657558749304),(176,1179681),(187,12987219445016462360606),(188,13825605713),(189,8523422707028097401039),(199,2089335797133173826439968242941962),(201,1053956124741918895),(202,1324114368627277863),(203,1324114369164148775),(208,127005405601937),(214,96218407903247),(218,239478555724302879372056982676053456799775627191435274),(221,128657491673142),(223,8634062630275668721692),(224,127008761372879),(233,11142099159290017587238),(234,10994736881380184383498),(240,64684837079782252080119944),(242,1040455770481934478),(245,1062978719843836079),(248,212523165492200682788326650029407069528578917757329434),(249,1540347084392824919),(250,11142297321521979711530),(254,15704997952),(255,963872582959571002),(256,2454411749008239845541545320333334),(258,62871669612204502599975048),(260,129206173802669),(262,127008761372831),(269,100617059385495),(275,117269494144196338226946082),(276,102260554784826),(277,19646778751849431403020305),(278,15503843503),(282,7870367244415686452791706793541649),(284,1026938926769234065),(290,11879694480),(291,8744783628215493673102),(296,14631256160),(297,11437247068317056942099),(298,11437499272096421175318),(300,11289920815357093109778),(307,2398324453952106733582),(313,100617059295386),(314,29319845686869884500394006),(315,8117553796211801309340),(317,20106885878558995611563099056809123862),(318,1094473677444317352),(322,8966135553749580988598),(323,1094477526070411414),(325,1504245710948802574),(326,1058448728514207819),(333,297137347494756763937762803746),(335,986399379874373776),(336,127243907094933251748798519),(339,73148609309874236937257110),(347,589388002770738417019819339684221330645021),(353,1515702),(354,1053962173465280654),(366,1053959973032108121),(378,247606446115881701997610811420),(380,70730278001239923960963226),(383,12617969311017995788313),(384,133603213631566),(395,3772827794972758805009603550765081),(396,14794739153262386675778),(403,113813212414094),(404,113811735838895),(405,14508844018487257410486286),(407,1062978719374221482),(409,1468229559387750471),(411,15704932385),(420,128655343976476),(421,436942666012363546083359398864183630397472),(424,819708462119526429),(430,8670996655768945770638),(432,1094502817254269129),(433,1058466323519627465),(435,74055672631994579234283722),(439,8966104026902922125513),(444,118211593429015),(445,120409074057373),(451,12987052816778924843040),(452,10551929455767118389273),(453,1053962170041901089),(455,71946493708433412669367604883407241247),(456,1094503917571096746),(459,133603213631631),(461,270367),(462,8929287102147990094003),(463,120410953392282),(464,121510666289355),(466,3579082724898160984081),(469,53199082463666751791022216),(471,15705260128),(472,8670996659618042249416),(478,36574286156377732283752480),(479,3547423),(482,31435871654542306642878486),(487,436899197472727065),(488,3579060206902842753046),(489,15052993570294656000066),(496,12322888965331752706122),(501,133605830910133),(502,284756435391235138336973930506),(503,19647258430245742634549270),(505,71032804604059206840533146),(506,12470512453668838203410),(511,56523849463694262362439711),(512,1094498968896454834),(521,19647258389713345988214801),(523,2028471240184721324206693776793610),(525,13872987471405342195766),(527,96768432914478),(528,36572404367797585294180384),(529,1103512213384478890),(533,10551893430268634284049),(534,127008761258159),(535,120410080764061),(538,1094503914618151085),(546,1860102650487038022),(560,14362288217),(564,2434136767347830231678982132613144),(565,1777878),(566,9039890999897346162842),(574,113811266068649),(578,8966176086146227331247),(591,247616118703174372530829410332),(593,1026942225773822109),(595,127008090284191),(598,15705260056),(599,117659959279639),(607,4665414777546452971113285337604128),(608,15503999159),(609,194621209395299),(611,15705358563),(612,16242229475),(613,16242262243),(615,16443400371),(625,849263441162063704976221536281),(627,31435871654537908059422734),(629,252569993078376515249381892130),(630,32947139713123221101887532),(633,12483125315),(639,14942313105852063088706),(640,14631256171),(643,13282196222757367775272),(644,15704997955),(645,1053944573225000983),(646,15638003880),(648,1657381842779119633),(652,8966135553199758074039),(653,124807254859944),(663,1396207697397170198),(664,61146942240142593863819813062277922882),(668,819742001720664094),(669,31131869222130632009891854),(679,23878683266345928916992031),(680,93696068076206599713513494),(696,15089733922307694649371),(698,19647110815760756311769102),(699,103366957998188231465033759),(701,134706416484532),(702,13577348622738778431536),(707,102815746203675),(714,1751962934324183098),(721,23878683266345928245895190),(722,255041945254986797511415685134),(725,1751936541212688394),(726,1860017436120989718),(727,3023151),(728,14315123789751604543522),(729,729175),(730,2312442300355490579888528234397714),(731,1823994135250616330),(732,133055269781593),(733,1842008533760098314),(735,126458468450406),(736,1508763056686546982),(738,3514655),(739,3547439),(740,114363102060686),(742,8670992143371077992590),(743,8671010157771131052174),(746,455995985973440741594506320497503442706446),(747,14499591230488700059682),(749,3318037),(750,3350805),(752,3449113),(753,3514649),(754,3547417),(756,188030850195478),(757,3416349),(758,14630518843),(762,87971601793167),(763,411078048925822023393198867443441444667426),(765,14794739135668052885538),(766,14499591248083033849922),(767,1783488131715776570),(768,1801502530225258554),(770,3186983),(774,3186987),(777,1058466322915647503),(778,8412692695292820635790),(780,3481903),(782,3837283081693209870350),(785,34456821090472030252523530),(786,1292586425543942176),(787,1837531327244222522),(788,2892087),(789,16624574905800796888285198),(792,3547447),(793,3383611),(795,129207784399021),(796,1094478076094898346),(804,3547457),(805,16926990841650492131713038),(806,11437733493362508881970),(807,3187015),(809,3252579),(810,11437508310082001494038),(811,15052993570294320398402),(812,3285347),(816,454634856505781752285016908601761049657410),(818,127008090284182),(820,3318099),(821,36574286084320138514137113),(823,3481935),(824,3514703),(828,3579064710499651502097),(829,96768164479022),(830,3579060201952221806617),(831,133053592027315),(832,3449175),(834,10738720922),(836,129206173704365),(839,827043686533867342118183862342),(842,1026938926433222798),(845,1089973926376063130),(846,222109201236019),(848,11806753962473153822752),(854,1292580927314640918),(856,63169953139549035506647062),(860,297137347494716231541116469282),(861,1094477526137757862),(862,1441187618913378336),(863,16617317549041412627748213487919570978),(865,176478864670768),(869,3984857043629607616544),(872,3383667),(877,4464634531228745654297),(879,36574286156395326617550880),(885,10884029392041627942946),(886,24181431311140196295327758),(887,23879015370781403396653070),(889,8634058125577939419334),(892,1589895470011703334),(895,15638143153),(912,111611974123661),(944,1753177),(956,128653464518689),(959,1058459725644046478),(965,995409330659524750),(977,8375664079363223412878),(978,36573806509514315025088537),(979,4665484102188652763256395961466894),(980,1294369),(982,10551893412126692392977),(983,1058472920723611790),(986,118761685901462),(991,1801504180029521972),(1044,122406174417886809864421391),(1064,1035926881885814886),(1066,15705350362),(1077,1094495120471548102),(1079,11677343761),(1080,11678122033),(1081,1094495670428688586),(1082,1504255607157899334),(1083,125359158403281),(1084,2892063),(1085,927841585306673206),(1086,113813011112078),(1087,10604380193),(1088,1860096054491144290),(1090,3383655),(1091,2398346975798534291481),(1092,3383583),(1093,2629919),(1095,26599578080260235488075790),(1097,8412557571909225906326),(1098,113652751966364216383176756),(1099,15435898976),(1100,15435874393),(1101,1035894441795919961),(1102,2629935),(1103,29319698108421941600968726),(1104,1589806406348177440),(1105,269902968788123804504984715298),(1106,1950094376537817120),(1107,2941215),(1108,19647110820264355939172366),(1110,3449209),(1111,4464634542775094149168),(1113,1585320401054146577),(1114,14942272563556993196059),(1115,12987471686730588627024),(1116,1441187618644819985),(1117,14631256184),(1118,837722313356206107),(1119,3383599),(1120,14564360401),(1121,119859250970654),(1122,133606435258599),(1123,124523823969265791388745760),(1124,14497276047),(1125,118761685909711),(1126,127558852591791),(1129,1697910392007360544),(1130,36573806509514864780902425),(1131,36574286124865180886564896),(1134,1693419988130259032),(1136,1777869),(1137,36573843430029008950460454),(1139,968374535870169230),(1140,3481959),(1141,11437526296992653131814),(1142,65972912513053),(1143,114363102445735),(1144,118211527385238),(1145,1042418959786412277015595376678),(1146,963883576465236046),(1147,1058466873409683663),(1148,103916332564659),(1149,3984965147614125834310),(1150,599234011744941140361359196274),(1151,1026937277300465809),(1152,8929061902373466005673),(1154,14508844018487257410519054),(1155,3984857051327128535054),(1156,10551974489564368805902),(1157,7490080713748104462364),(1161,19647258394216945615552526),(1163,102816283861146),(1164,932341340871843994),(1165,3514721),(1167,29319845686888028321480733),(1168,24181431311148993462222862),(1169,3449143),(1170,1292586425543950368),(1172,1040449725382910154),(1173,120410416455834),(1174,2398328957002448109582),(1175,3383607),(1177,2629943),(1178,2398324453952576544793),(1179,1292563332980850710),(1180,195611453197918226425913270294),(1182,26599578080260235488083990),(1183,3383639),(1185,2547999),(1186,127007553347729),(1188,26599578134329822517215302),(1189,819740898450939932),(1190,1040432131183337622),(1191,125359158419656),(1192,117659958714422),(1193,2892119),(1194,12214599737),(1195,963869287847886934),(1196,14315123807345938333762),(1197,16309330098),(1198,1445708812606111776),(1199,29319845722916825407553568),(1200,986391133402873998),(1201,8670811988390934077609),(1202,1062978718233223343),(1203,932341340804694166),(1204,1094504467595583658),(1205,19647258394225192422604814),(1206,3383631),(1207,3579064710502537232398),(1208,3579064710502268796942),(1209,2941271),(1211,24181431293125797785845777),(1212,15705260218),(1213,1040450275608510671),(1215,1040432130981970062),(1216,8929061886975671803965),(1217,1612355193964904486),(1218,19647110820264355939139598),(1219,15369650290),(1220,14508844000472858901004302),(1221,8486340030308973068315),(1222,3481969),(1223,102816485294234),(1224,29319661219450040407744537),(1225,127007553347726),(1226,1053962723422486682),(1227,8486484158686758821927),(1228,103366643761203),(1229,118211393175694),(1230,1544801199621603384),(1231,120409073991837),(1233,927794302950825999),(1237,113811266068646),(1238,13872496542212319518776),(1239,6862832853051513225232),(1241,13872496542762679066649),(1242,23878056036510077672480790),(1243,604181233670409089257314836512),(1244,19647258394225192691040270),(1245,4464580488031405129753),(1246,1053944579131490446),(1250,35737953558552),(1251,4362543159),(1253,990912328639144095),(1256,13872496542762075086873),(1257,1062978719844098255),(1258,13208332681418425950255),(1259,113810192195734),(1260,1693488158186733624),(1261,129207784259693),(1263,1058466322848465038),(1266,11806461178466844147744),(1267,13577348630436500594705),(1268,1693419987257720888),(1269,184175177629744),(1270,127007485984943),(1271,1058448728581857422),(1273,927808048926761015),(1274,119859251167286),(1275,1026941125658230984),(1277,19647073935791654179119126),(1278,19647258430258388293386262),(1279,103915594293390),(1280,96218677321870),(1281,134706416500947),(1283,8744526850458294542350),(1285,1058466323049865370),(1286,1693481561116835896),(1287,11806461178465904492561),(1288,466999),(1289,1089973376687325334),(1290,113810661957786),(1291,972895730905194646),(1292,8080624275417260540046),(1293,133605831155925),(1294,1094495120404332698),(1295,3449191),(1296,1040449725315760270),(1297,968389380955103382),(1298,14430126247),(1299,8412710711340798935190),(1300,936862535503962271),(1301,87420771614784),(1302,11806956639297712128032),(1303,113813010833550),(1304,118211594494102),(1305,120410617782426),(1306,99517681959056),(1307,747680009636225049),(1308,118211594543254),(1309,1515693),(1310,8412710711890890293448),(1312,932356186829086879),(1314,1094477526070509718),(1315,1094477526070542490),(1316,1035858154019414040),(1317,1585320401054203921),(1318,3984965147614998290464),(1319,1094495120471548054),(1320,129207314784410),(1321,1094498968963555482),(1322,1058466322915647686),(1325,26599578134303431016529942),(1327,10551929440923711389721),(1329,127007620407462),(1330,8634067138824709456076),(1331,16926990841650492131688462),(1334,1089998115900416159),(1335,1544788004408262688),(1336,29319698144468883111936022),(1337,29319845686895725909377038),(1339,29319698112917294823981078),(1340,29319698112917294823981070),(1343,15638003897),(1344,68916704768358342830153928),(1345,1040449725517127830),(1346,1094490172064940138),(1347,36573843362462369485094944),(1348,129207784661197),(1349,129207784562893),(1350,100953866267494516076961806),(1351,26296202859679909463449626),(1352,1099011914909311159),(1353,932347937874485393),(1354,986376289995956366),(1356,11437373169657520209951),(1357,1589814654229102662),(1358,29319698112943136233275424),(1359,102815746965565),(1360,108202661326189092844003375),(1361,11806208971389616259097),(1363,1657384043480358991),(1365,12987052816778052313120),(1366,1441253589946597408),(1367,133605830877365),(1369,827009236169709322316370542671),(1370,127008090284215),(1372,1445722007819452472),(1374,1967611635298214628990811881299983),(1376,36573806468974221797482528),(1380,36573991003987097997140038),(1383,14497276114),(1384,13960339658),(1385,1058448728514674833),(1387,13577290080341602082863),(1389,10551929453568162258970),(1391,12214345785),(1392,289712427268365160154757873716),(1393,1612355193965133894),(1394,824256049930616982),(1395,542278793642921171429886263318),(1396,1058448728514478119),(1397,127000640020519),(1398,7600761199081552486428),(1399,113811198918822),(1401,2914918847612801204241),(1402,15503999081),(1403,127008761307311),(1404,26296534923593984359268377),(1406,127008023134358),(1408,117659958239255),(1410,1058449279075868826),(1411,8929070911221921120426),(1412,12618009843415447429145),(1413,118208238706833),(1415,1058442131310518414),(1416,113811735707807),(1417,87971601694743),(1418,3579060207452397232153),(1420,120960976576587),(1422,3837283091039662768160),(1423,96768768680078),(1425,842269349196734606),(1426,10551785325185745502233),(1427,7600878300365559554063),(1428,127558851551271),(1430,2744641),(1433,1094503917571219669),(1434,12214255646),(1435,827042477460455760500823244872),(1437,53332287348800),(1438,819754099772031030),(1439,133605831139541),(1442,127008761258150),(1444,130305953980587),(1445,12654903332112488210463),(1448,127008023134391),(1449,133605361385687),(1450,109413152407694),(1452,1044962122311000233),(1454,1040455771018805398),(1455,127008761110687),(1456,133603213639863),(1457,10551893420373096783894),(1459,1058466323519676623),(1461,8670996659617572446408),(1462,1058470170803519662),(1464,127007486197935),(1465,936862535235526815),(1466,8670987648019868508330),(1467,8412701696994047139994),(1469,1062970472500002995),(1470,118761685827751),(1472,8670987648019868377263),(1473,129207314809039),(1475,15089887047994768236578),(1476,10551929453568162258958),(1479,4464575984982540353574),(1480,3837359664879322398752),(1482,3984965147614729855008),(1483,12987052816778589241376),(1484,113808983597127),(1486,127558852665527),(1487,133055538471123),(1488,1040428282691272873),(1489,127008761389254),(1491,118209782366383),(1492,1616849446132883526),(1493,113947088066166841755746318),(1494,118211460325521),(1496,8966144560948835467414),(1497,571996609764109550677863374870),(1499,1094498968359354550),(1500,8634058125027579388063),(1501,1026938926433427615),(1502,102815075917981),(1503,1094498968963571890),(1504,71946493676246668789299004826024402958),(1505,118211728785558),(1506,1040432681274695830),(1508,1058466321506099357),(1510,118211795869846),(1512,1058456975590146147),(1513,1040455773166624934),(1514,601708682971479263127449272524),(1515,1058470171944542378),(1516,837748699420827695),(1517,129206173646957),(1519,6863008500583537827867),(1521,103916399558752),(1522,963869287847886937),(1523,8412692696942356586638),(1524,19647258394225192691089440),(1525,1044962121573064870),(1526,128107534688406),(1529,15503999119),(1530,1040450275608436886),(1531,463043377573595008880301309966),(1532,128108541436054),(1533,118210788769881),(1534,120410080534685),(1535,127008760971415),(1536,129206173147179),(1538,101167352037535),(1539,133055739773139),(1540,1035927976296177703),(1541,8966144560948097646746),(1542,6899906536318566621334),(1543,56524034363536096271450254),(1544,510087517066008437640422227994),(1545,927828394320977935),(1546,12322888959833724805134),(1547,1855536377958367264),(1548,12617969311018801094687),(1549,130307833036971),(1550,7600896314770914394139),(1552,26296202859679909463449614),(1553,1504255607157899278),(1554,113254932553775),(1555,31435871776156540622946342),(1556,927828388952268815),(1557,1089970077414260850),(1558,1089973376486047912),(1559,986391134678106271),(1560,11812593834),(1561,810742502202261534),(1562,73450656103665879947215002),(1564,98967590600768),(1565,36574286124867380446691360),(1566,1094503917571063974),(1567,1035945575864393792),(1568,1094503917638443174),(1570,101716571013289),(1571,8194885798074113179567715988537373),(1573,121510666354899),(1575,129207784300717),(1576,842269349196808334),(1577,85768417255452),(1578,119853277724761),(1579,4464575989929402900497),(1580,981886983817895994),(1581,118209245339802),(1583,14430126223),(1584,118761685901495),(1585,986391685037899935),(1586,7600878270131204579382),(1587,102816485359786),(1589,1058470170803527855),(1591,15504023778),(1592,1892581),(1594,4464598507927002882065),(1596,127008761053359),(1597,96768768680081),(1598,96218677321873),(1599,128657491869774),(1600,711635268088307742),(1601,1585320401323024416),(1602,1657391190574424112),(1605,711604479078096926),(1606,86867928686625),(1607,1950155949793017888),(1608,990912328639144093),(1609,1089990971021189270),(1610,86871888371745),(1611,1094503917571219657),(1612,819734301381173264),(1613,1053962173465305230),(1616,1089973376687399062),(1617,108202698242195238399959087),(1619,10469711900),(1620,12349530255),(1621,127008760987814),(1622,11142761248908380553254),(1623,29319845682384428492775456),(1624,101167352111263),(1626,114363102257303),(1628,128658296356969),(1629,98967590600824),(1631,129205167063215),(1632,133053390503966),(1633,8043618117555973234715),(1635,124806650757288),(1636,8412557571359201657000),(1638,1693419988130259000),(1639,15089733908563597959195),(1643,123314123386407213708361757),(1644,8412557571909225906343),(1646,127558852731046),(1647,1053969871388991654),(1650,1040432681274720431),(1651,133605092925618),(1652,118209849516198),(1653,8486430102296889712670),(1654,8375664084311025746090),(1659,8486430115490425069607),(1660,12987449133545864831007),(1661,981870484633411611),(1663,15704998003),(1664,1035883993079472151),(1666,8485749997727039873047),(1667,126456320385126),(1669,1035927977906790439),(1670,1094502817254269082),(1671,12322780866295170981919),(1673,411077715929231053555777641852316439298066),(1676,1040432681274704047),(1677,1072111387911702669827462397966),(1678,8043744286519219970071),(1679,127008761110703),(1682,133048558035023),(1684,106691651544554202632413198),(1686,102258474164279),(1687,113643491624268673533354039),(1688,13208332681419566997542),(1689,927841584031473721),(1690,6715425585332478287929),(1691,103915124400186),(1692,133048558166105),(1693,851230361647308827),(1694,1396214294466838550),(1695,93698687838172068329078806),(1696,981870487184056384),(1697,12483190848),(1698,1026919682966642856),(1699,1053944579467083944),(1702,128656686399566),(1704,13872987473606244515896),(1705,8043483056850581823504),(1706,15704998008),(1707,128655343992862),(1708,7600896314764337471503),(1709,15705260152),(1711,128658297274470),(1712,128655344189494),(1713,133056343523430),(1717,14631256088),(1719,113256207949902),(1721,102261091672122),(1723,126451958227008),(1724,1585380325042389024),(1727,8670987648569691291822),(1728,255042247670909137507758366745),(1730,1058466322848464977),(1731,128658297012326),(1732,16241868896),(1733,8966158069548157657238),(1735,1040449725315760209),(1736,8929151952371149709393),(1737,29319698108436786014584863),(1738,1657384043480096815),(1739,1040450275608486038),(1740,119860593377358),(1741,69823878775441777262977166),(1742,3837359664877107675153),(1744,702640713217220636),(1746,127005942538399),(1747,100616052662417),(1748,133605361377423),(1749,9664077871),(1750,12322785372643577421855),(1751,1884256),(1752,1058466322848006215),(1754,102264246001680),(1756,73148683047312037197529166),(1757,12483190808),(1759,15704997912),(1760,119859250855952),(1761,15680196381248863199246),(1762,117660227149882),(1763,12322888959833657188366),(1764,1058466322848464911),(1765,12483231859),(1766,16241868920),(1767,128657223270489),(1769,15704997984),(1771,1612398076126617698),(1772,36573806468974221193379865),(1773,1932097572630626336),(1776,14630674496),(1778,68916852360328629752225946),(1781,14631256128),(1782,1950094376537808928),(1783,16240869435),(1784,945838393240854617),(1788,113262180851790),(1790,120410617389210),(1791,85768417058849),(1792,981886983952146465),(1793,66497856869826268782346380),(1795,96722994338300242984181820),(1798,73148683042801838890270862),(1799,391225626220649141089316634654),(1801,8080642281021287686286),(1802,8929210538203599462559),(1803,96218677297201),(1804,120409073909919),(1805,927808049665204302),(1806,1914087021539237905),(1808,2312457168331085211591417321242682),(1809,113810125045910),(1810,118211392823450),(1811,15772459210),(1812,837755296960430113),(1813,1491001),(1815,128657491476510),(1819,819702965232459799),(1820,15704342561),(1821,927808048926826553),(1824,981897974974726225),(1825,1441187618913452079),(1826,708186330525489717430808944659),(1827,10604478497),(1828,1441251940679155744),(1829,16926990787607296603275286),(1831,8377647825138995449960361045000223),(1832,86869472190497),(1833,927828391167139870),(1838,12482723873),(1841,113647623771502378138214455),(1842,11806704430571753766944),(1843,1058467422225785007),(1845,282277834454694390589498318875),(1846,16241279009),(1848,1058448728514699406),(1849,15705260096),(1852,1058448728111824942),(1854,10588822942266880737311),(1855,1445708812606103584),(1858,1950076232918024206),(1862,990912328102273183),(1863,5973401664),(1866,101167352111254),(1868,26297162157915291007500302),(1869,100061397123095),(1870,1585388571379499040),(1871,113257818472505),(1872,3837283091039662759968),(1873,96722736381154319414001696),(1874,113261912113209),(1879,96722736381093845670412320),(1880,86744892106313027725754400),(1881,15237366406848918536209),(1882,2398324453402820730905),(1883,1585320401322639377),(1884,1585320401054588960),(1885,1058466322714157231),(1886,127007485976746),(1889,1012721392766666868564733173774),(1892,13208904651217364893760),(1895,1058448728514551950),(1896,12986944724889504055321),(1898,1360122824748253222),(1900,1089985472926007438),(1901,1072087206259336866963938205728),(1902,599232802117798418224710410263),(1903,1000285777286429109445917474850),(1904,113648067038308898031018039),(1905,160950038534037874867708354574),(1906,2914878330060635635743),(1907,19647221496225198569111566),(1908,1288112508703596570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3443f880ff0611 0x1d4439886490bca 0xcdc2c18c3b0dce 0x2ac2278dfd02be) (w 0x256c24584911762 0x15ac06e803d01aa 0xac04b83fd0ace 0x36fa06ec021006a)) (q (w 0x3742368d610572 0x25c1fe815f0ace 0xd4015803d01aa 0x25e201ec02100de) (w 0x330a037c06f04c2 0x170460a409799f6 0x3b4439340dd865a 0x57e058872a81ff))) (q (q (w 0x9b639780b10f81 0xa0639282c10fcd 0xa765ac81c71741 0x1f5215dcb23006d) (w 0xc7e3b5881501d2 0x2b92198c1d91861 0x39443fe4337837a 0xd7e29c877c869f)) (q (w 0x1df21b4cd2d0f6d 0x23521b9c777199a 0x1e94393437d8582 0x1fc43f587f70ffa) (w 0x1bf415c8c568747 0x1ddc3b1877d0e3a 0x383c3be43a98ee2 0x70c35d43ad8eee)))) (q (q (q (w 0x24e20ccc19912c6 0x268c3b843c18162 0x208c6b78dd887e3 0x1c9a204c81d0e56) (w 0xae43d244118162 0x10a61968436882b 0x62c0c88bd31abd 0x111e15a89fc8867)) (q (w 0xe2c232cbbd1c5d 0x25b41868dad027a 0x2b5c36786c50c92 0x8c44bc85a90a5a) (w 0x1dba236c3d51ce6 0x25b424b8dad1566 0xe2c04a863f195e 0xba416d82fd060e))) (q (q (w 0x112c2af832508da 0x9840dd82b50892 0x356c4bc801b007a 0xebc1ea8e730462) (w 0xe2c0a88464812b 0x24bc463838b827a 0xf5404a80ab052a 0x6ec15a83af0496)) (q (w 0x25e400d803d04c2 0x25673982311ab6 0xe2e739838b12f1 0x10cc263856112f5) (w 0x92c04a810f18fe 0x9840dd8e73056a 0xf41d7838b1ab6 0xb1204ac01b12f2))))) (q (q (q (q (w 0x1b0a232c0650686 0x8942d4830d0a5a 0x157c111822105b2 0x31fc1ea8acf1192) (w 0x39cc15a818b08ca 0xe2c6ad82610376 0x6c4bc803d075e 0x2c7a236c095006e)) (q (w 0x39940eb81891192 0x108449782250c7e 0x25401b846d11d6 0x39cc6ad82b50716) (w 0x9840dd825f0496 0x21544bc801b007a 0xe9c51e4095875e 0x215446488cb1936))) (q (q (w 0x25600d809501c2 0x2a0c31f80ab0b59 0xad4263856100e6 0x119401b8d5b0866) (w 0x39cc13081bb0496 0x25e401e83af0716 0x13f427540e18036 0x16140d7823704f2)) (q (w 0x1354039830d0612 0x1a5c46b8649115a 0xf5475c82b50d3e 0xe2c0708c7f1ab6) (w 0xf413081bb1ce6 0x113c1d789790036 0x1612070c16d012a 0x246c36e84bb0a7a)))) (q (q (q (w 0x108415a862f125e 0x39cc1c58d5b11d6 0xebc04a844f01c2 0x6c12582610376) (w 0x369a04ac03d12f2 0x301c24740e182ce 0x32d450c41af891a 0xbe21c5c067078e)) (q (w 0x1ec240816b05fa 0x5406689bd1482 0x19c1c58967142a 0x121c51789bc85f3) (w 0xbe603382f901e6 0x1ec1d3cdfd02d5 0x259c48c8cb5019a 0x10cc07981fc8867))) (q (q (w 0xe0c43e89f68867 0x10ce03387f50866 0x4c00a89df1379 0x544ef82f888cb) (w 0xbe6219806712ce 0x5c110807b02d5 0x10cc243838b0796 0xbe617c806701de)) (q (w 0x4dc09c80f308c9 0x33a17cc06705f2 0xcdc124438b802e 0x119605a87368867) (w 0x11b63e480bd0eed 0x11ee3db858d0f99 0x61c0c081851859 0x120e6f787d088ff)))))) (q (q (q (q (q (w 0x126641c85930fbd 0x10a421c84650f91 0x12c61ea87ea88cb 0x198226ac14b1b01) (w 0x13861da838d0622 0x35ac0b185ed1cb9 0xd2c18444eb9bd6 0x3064632846c8697)) (q (w 0x10dc6758439086e 0x2074642882288db 0x10a2290c54307aa 0x1f229bceb912a6) (w 0xb043be453980ca 0xa9406185498e3a 0xd4c0f8455b855a 0x113c22b809883e3))) (q (q (w 0x13f44f58c148133 0x15ce4a8841a86a7 0x1fe43e589e510cd 0x1fdc08187fc8af3) (w 0x15fe125803c8207 0x165e27b83251b59 0x150a2d3cbdf0f81 0xb043a345ad8462)) (q (w 0x12e40f884b68b7b 0x18fc349830b0612 0xbbc2f788890bd6 0x16f62de871a83e3) (w 0xac411381d30b61 0x2ec12941d3855e 0x24bc2a88438844f 0x97c01e4253927e)))) (q (q (q (w 0x57439345c18042 0x1d422e1c71b0e62 0x2a3c3b8415582aa 0x370c2f945d18f86) (w 0x174e3d683d70092 0x88c2f3c0170589 0xd8c1d845ed80ce 0x2d9c1b183228763)) (q (w 0x10c57487d08bdf 0x18c4484829704aa 0x1c1212ac0b1077e 0x12c4459808100b2) (w 0x95434f84bb079a 0x1ff4233858b0fde 0x1c9c0808e2b0f72 0x204021864a84ab))) (q (q (w 0x12c42c587ef0a9a 0xf3408086e71366 0x180e1ab84168bf3 0x49406980d1009a) (w 0x17e41df85e51212 0x1fcc25d84b70726 0x40423387850fd2 0x20a434e45f98162)) (q (w 0x391414a89b3135a 0x179431888ad1212 0x17e434f8697077e 0x4040588255006e) (w 0x1c9c23387850fd2 0x40671587b90ffa 0x31d40b5852d00e9 0x1ff43938dab0fe2))))) (q (q (q (q (w 0xdc1558287026a 0x30c02a870500c2 0xa1c3fd8de111ce 0x1d6473800f0186) (w 0x56c4378d290971 0x154382415b8416 0x12c4248874702b6 0x10c3f88e8d17fa)) (q (w 0xddc3f783710766 0xa520adc50f03fa 0xd4c3fe42559c56 0x1fdc3828dab07b2) (w 0x4402a84f906a7 0x10c0308037001e 0xd4a1bbca2b0fda 0x28ac0218377098a))) (q (q (w 0x1fb402a8061006e 0x13f43fe43539b52 0x36ac0c883d90c3a 0x10c6f583970f72) (w 0x28ac0078c3d0fee 0x1543828061006e 0x1c9a1a9c01106a6 0x40ea4377879e)) (q (w 0x79c2d885b50c1a 0xa5c109826b0366 0x17cc49186190532 0x39aa000c12b0be2) (w 0x171414b812b04d6 0x14ec30b861b1246 0xb920d9c191042a 0x40e880d51a76)))) (q (q (q (w 0x1ee405e81910366 0x10c6f58593072e 0x1fa43f9850f0a8e 0x1fbc1a987670f0a) (w 0x4461e87f70fda 0x38da000c037001e 0x53c6f585d3072e 0x1943f887eb0e0a)) (q (w 0x1fdc3f6800100ae 0x1d9c0078011187a 0x158404d400186a6 0x35407487d11702) (w 0x19438287eb0cf2 0x1fbc1a9876700ae 0x34225844f18be 0x6ce00887f10002))) (q (q (w 0xd4c3d48e2b0745 0x3c0088c3d072e 0x79c0ea453b9bd6 0x18442e382150426) (w 0x12ec07388b50d3e 0x1ee40c883df14f2 0x21fc2c987d1072e 0xdc29d80590e0a)) (q (w 0x112c22787f10366 0x143c02187ef0002 0x1fdc00687850fd2 0x4461e83530ece) (w 0x3541f94001801e 0xf34227836314f2 0x263408141b394aa 0x124425c8dab0d32))))))) (q (q (q (q (q (q (w 0x29541e68383091a 0x2cec53c41e78fe2 0x21ac3f681e701aa 0x1fc401b83cd0366) (w 0x10c032805914aa 0x30f41a987670fea 0x6ce000800f0022 0x10c59d888f0e4d)) (q (w 0x30fc3f683530ece 0x4461e80011b52 0x1ea43f881b3001e 0x281c29541b386a6) (w 0x325c19141e78a4a 0x31ec0c443539666 0x14ee4f78b230b82 0x16d607785f51529))) (q (q (w 0x1fe41c183770fdd 0xf2c3fd87f10b12 0x20400d45d380b2 0x2c5439345f580b2) (w 0x1fb42fa83cd0fe2 0x1fb42e98021064a 0x378407984828ba7 0x1d9c05f8e230ff6)) (q (w 0x2c443d445d38ba6 0x16443e845f5827a 0x3fa2fcc3b30602 0x12ea07fcb11027a) (w 0x3fe74780ff0f52 0x3e41c183fb13ed 0x1fd405f80e11c46 0x1c9a070c3b30602)))) (q (q (q (w 0x1d9c3e887470712 0x3a452f872681f3 0x23da074c7d10fde 0x3a41fd83898946) (w 0x17d4070876701f2 0x1fe407f869f077e 0xf341f188ff0bf2 0x3a61d983010fea)) (q (w 0x3843f783770ecd 0x3a41e483391706 0x174c02c87ed0fe2 0x174c1d9830103fa) (w 0xc8c1bf81fc81c3 0x2b441e4833901c2 0x174c18087f101d2 0x1643f687f50766))) (q (q (w 0xfec1c480f481c3 0x388a074c31d06ba 0x5421940f9817e 0x8840ec8deb13be) (w 0x7f403281a515de 0x13f444086c481ff 0x1ff408189df0fee 0x12f424181b3098a)) (q (w 0xe0c56883cd1b56 0x3fc6f580371afe 0xc0400d40ff83fa 0x38407f83778766) (w 0x7446d5821086ff 0x47a1c4c4c90a56 0x18641c48b9d09f6 0x11c09385f3131a))))) (q (q (q (q (w 0x3c407981410ece 0x2b440d783cd01aa 0xdc1bf83830602 0x3fc38283b3021a) (w 0xc04010404781c2 0x38407f811f8766 0x4340104047808e 0x3e2070c3b30602)) (q (w 0x2e40c740f981e6 0x171c1df8ed5024a 0x1b3c02682f105e6 0x21c42a180ad0d96) (w 0x1c1c38586fb0e26 0x8ac29680370e22 0x149429581d105be 0x3fe06a80370992))) (q (q (w 0x298c4ef8a7f1951 0x2b440d58345173a 0xf3407f410d8706 0x6bc078811515a2) (w 0x1f41f340ff8706 0x8bc0f38043022b 0x132454480ff0dfa 0xe0c56883cd021a)) (q (w 0x11c0708037023e 0x38607c83b30602 0x5c00a8c0d0a55 0x4344ef81af0992) (w 0x1641d983010706 0x3841d983010042 0x3fe0b4820481c3 0x10da070c0e106ed)))) (q (q (q (w 0x2e5c423411f88ae 0x6a0a0c82d10c6 0x72c664406f80de 0x81626c82a90556) (w 0x6a115cdd90e61 0x8be26e84d71522 0x1a521bbc00d0b91 0x2f021bfc7f50366)) (q (w 0xb3c0b787dd0fa6 0x49c2e3895f0422 0xe2625b869f077e 0xf9e16a82cd0825) (w 0x19412244139dc6 0x3b8c3be44a380b2 0x186c48d83870fce 0xf9c3be45c98422))) (q (q (w 0x1d921f3c7190fce 0x115c4af8389059a 0x1f6a1c4c5c907ce 0xf9e3b8870f0826) (w 0x104e0c081851a8d 0x17262278c611b9d 0x1cc32188ad0b0a 0x355c6df82c10292)) (q (w 0x7f427d81cb180a 0x9846a3819f1aaa 0x72e010803d04ba 0x8401e82610b91) (w 0x17242fa8ac08b93 0x35540fe8dbf0582 0x174e010803d04c2 0xdc0e58b9d1b0e)))))) (q (q (q (q (q (w 0x8401e82610652 0x17e650080368397 0x128c5ce8d870ba6 0x78c6a381cb038e) (w 0x8401e826104ba 0x5246f686e68397 0x369427d8d570b0a 0xb042e98d87173a)) (q (w 0x7f451d8dbf0b92 0x64c01b81cb1aaa 0x64e010803d04c2 0xda0e5c2311721) (w 0x15140e582250652 0x78e25d8699131a 0x1074251c0c51471 0x16fa20ec8c108d6))) (q (q (w 0x22ec27d84fd173a 0x172422b81e28b93 0xac02388bb04a2 0x31843b045d38bea) (w 0x2f6c2d64607883a 0x27da0efc03703be 0x19429c83cb03e6 0x1a6449f898d03be)) (q (w 0x11c30384bb0d26 0x174c1c185f50056 0x64c1e6841d18c2 0x2a242628dae83bf) (w 0x7ce4fb83fb0646 0x18c01b887107cd 0x1f429c83e30086 0x77c0f9c38303e6)))) (q (q (q (w 0x11c2fa83cd0ba6 0x77e0c9841d18c2 0xe221f3c3670b51 0xf8c021806310e2) (w 0xf9c248894f00fa 0x82429a8329006e 0xe0c0f981df0d12 0xf340c985f50ba6)) (q (w 0x1074630802b008e 0x13f45368d6283bf 0x16e40d781e301ea 0x64c1c184831b9a) (w 0x36242fa801b007e 0xfcc03180f483e7 0x3141a1869511e2 0x77c00d803f03e6))) (q (q (w 0x31820efc193079a 0x174c12881e3089e 0x2e0c2e48deb0bea 0x1ca0f1c19303be) (w 0x7ce160845d1572 0xdc3738c8f1355 0x35ac16081f30b0a 0xf24015801708ae)) (q (w 0xf7c6e08059175a 0x22ec0f185f504a2 0x77c5c185c91bd6 0x13241d841df8326) (w 0x2f341808405021a 0x38463080c51472 0x4360c983b303be 0xe0c00d8a910931))))) (q (q (q (q (w 0x43426b84dd1c4e 0x1184335410d8326 0x77e1e4874a8327 0xf546d08bad0e95) (w 0x33401b41e3879a 0x36844a2874a8413 0x1c2194c3cd07aa 0x37fc3a843898316)) (q (w 0xf9e0bf8a348763 0x2a21f9cacf0055 0x1d72202c3250086 0x4c5ff441d8b7a) (w 0x14e622e871a88c3 0x1bec2de8c570e35 0x8841118d450482 0x17260d2875d0eaa))) (q (q (w 0x36842e9c23d1639 0x15c15685f58df6 0x1d446ff85c91952 0x347c3ab84fd155e) (w 0x13f42e945c98eba 0x15c3ab86fb1b42 0x1d446ff875d17e6 0x190c150874c8c0f)) (q (w 0x1d0c58e830d03c6 0x13f43a88dff1296 0x3ae43a541e38eba 0x164c3a7809913be) (w 0x1a5c29d87450692 0x1c40c5801711e6 0x13f42fa81e3044a 0x37fc3a1875d0eaa)))) (q (q (q (w 0x17244a586070ea2 0x7960d481e48543 0x252c30382a10eae 0x2fcc0f242a18b92) (w 0x15ac15683bc83cb 0x72a1deca9116c2 0x1d2c3a783d50132 0xef43a2810d0b26)) (q (w 0x13f43a881e31bfe 0xa8401b82310eba 0xef60d58b5c83c7 0x13ec3a689bb0e35) (w 0x5c5d184ef0cca 0xef43a1875d0316 0x14ee0f1875708c2 0x144409e83ab0df5))) (q (q (w 0x1b8c324898d00e6 0x14e42c245118dce 0x71c3a5874d0a22 0xd141a384fb02fa) (w 0x13e42788cab0016 0x11841de894b0a76 0xdc0f1875717e6 0x77a005c75d0542)) (q (w 0x1d1a0efc3cd07aa 0x734286400b8016 0x232401541cd86da 0x1d443ae844f08ae) (w 0x17d402c874a83c7 0x1b9448d8dff1d72 0x1d7427e81e30b0a 0x17d20f1c7470ea2)))))))) (q (q (q (q (q (q (q (w 0x13dc39f84fb00aa 0x3c008874d1842 0x98462f87431bfe 0xf41a4824b0ac2) (w 0x2c0f18757098a 0x78e02187470ea2 0x62c0ef80710a89 0x263457184e5064a)) (q (w 0x161436e86e3110a 0x12f43ae84fd194e 0x78c3a387510016 0xc341c488ea83bf) (w 0x192431887430543 0xd2434f824b04c2 0x1d443ae84bb007a 0x1d1a0f1c1e30e8e))) (q (q (w 0xca40f1436d8762 0x2c262836d0ea2 0x1d5a005c75118a6 0x1d742de800b03be) (w 0x113c22b83f28017 0x1d6c2c6874483bf 0x303c09d41e38016 0x1ca194c061034a)) (q (w 0x1d446ff83899cfe 0x324a1d8c747194e 0xec43a580e101f2 0x1d742de80bf0016) (w 0x3e4194874081f3 0x127a07cc1e3017e 0x12ec25b835507b6 0x22b448d89ad0b0a)))) (q (q (q (w 0xc342c586430c8e 0x1d441b683b18462 0x1d6c3ae87490ea6 0x3e44a58ca70016) (w 0x192445c43f38e8e 0x1bec57684bb0d3e 0x13c6653805b00ce 0x1d140798ecf0275)) (q (w 0x1d6c00d80210b1a 0x1d441b684f10016 0x1d043a380f91296 0x2043a540f987e6) (w 0x246c25d8eb9079a 0x8475186470ea2 0x329c00581e30036 0xdb63ae85bd0e8e))) (q (q (w 0x1d743a487530761 0x1d44653800b0eb6 0xdb43a0841d0763 0x242c246436d8e8e) (w 0x2c1448d85a11d72 0x49c75180d50c8e 0x6c010858b0b12 0x1d043a881e31d62)) (q (w 0x1d74005875b0762 0x3e439f8747194e 0x1d742de836d0086 0x1ff2005c0f91c8e) (w 0x4c34a40f99c92 0xdb6058873c83c7 0xec613188f91c05 0x86602182191519))))) (q (q (q (q (w 0x1f0c39889bb1099 0x1a7433483f487e7 0x107649a873a87eb 0x6a278c0bf0651) (w 0x208227cc0211416 0x12ec75c83cd1706 0x191c01085119236 0xb040b187b300e6)) (q (w 0x14e639d84670ff6 0x21a229dc0b116c5 0x14e6425801b0a72 0x122c1b8849114e5) (w 0x3a74244448f891e 0x1bb444483710d26 0x16f624780d5024e 0x215c407849b1c41))) (q (q (w 0x6c23880210a1e 0x17d601f89808b93 0x1f92303c8c710d1 0x14142d8460b960a) (w 0xbc417988ad112a 0x16543ad86430da6 0xb240ee899f1d46 0x11c43fd82c10bea)) (q (w 0x1e5c434873b0036 0x39b4287853910ae 0xe561ca88a28a0b 0x1656009800d019d) (w 0x20fa307c2b9052d 0x216406a80df06ba 0xbfe22e82fe81bf 0x10c03381270ef5)))) (q (q (q (w 0x3b74092445d8a72 0x34e425d461b88ba 0x208422e8ed88c3b 0x7c448f83cd07aa) (w 0x1244254884b0eb6 0xb2442b880f0f2e 0x3b6222ec01b0ff6 0x22c051461f80be)) (q (w 0x119c0fc85dd0216 0x2aac75c84ed19ae 0x190432385eb1236 0xc2c36582d70936) (w 0xfc3ad8981123e 0x215c40788c70c66 0x21a428782690ff6 0x3494051c84b0592))) (q (q (w 0xb2429c861f1042 0xad41a588308217 0x141442583e907ee 0x43447f88f70f9a) (w 0x42c1e680a31042 0x203c00d886908ba 0x9a43fd885910ae 0x8941248c2b0042)) (q (w 0x86419285ce8147 0xc744b6850d076a 0x5e4425857b118e 0xe0c43485a91042) (w 0x13241b8801b08ba 0x81c0108c4f0a52 0x60c0fd8203047e 0x1fec11285390146)))))) (q (q (q (q (q (w 0x16a44568ee08147 0xc0c3e686430a5a 0xfc480830b0d96 0x5f40bf85390a0a) (w 0xf7c43487fb1096 0x1c5c0e182251096 0x117416485390482 0x28e01080a3044a)) (q (w 0x14e401082cf0c15 0x3aa085c2e901aa 0x90461540eb8052 0x25320bec539047e) (w 0x193c19941f984fe 0x127429889590cc2 0x12ec25c8aab08be 0x191c4b6898d1236))) (q (q (w 0x8661ea863f0c8a 0x285a16bc9ed0a71 0x132454488fd0bde 0x6c1c1885905ae) (w 0x208429c80cd0042 0x1d6c4348e070432 0x215c40785f5007e 0x11c4010850f1cda)) (q (w 0xb5e21887fb0036 0xb5a199c10d04c9 0xb5e29c8021197e 0x3464410853710c1) (w 0xd2c15a87cd021a 0x39b429c8857101e 0x3ae42488db888bb 0x6c0108e6d070e)))) (q (q (q (w 0x1a7c3248e068a0b 0x17d422e83e90a0a 0x246c282445d90d2 0xc241a5864707d2) (w 0x215c407845d055a 0xd2e43485f51cda 0xaf418485110c8d 0x17d443485b90696)) (q (w 0x1fec010801b1cda 0x8465f82d71062 0xbdc0be42d78a72 0x5fc124434b85ae) (w 0x2444b2417f8406 0x1b2c303852d12da 0x30ac73887fb0086 0x84736853902fe))) (q (q (w 0xd2c10182e9044a 0x1322048c2d707aa 0x20841c18c6b1d7a 0x840ee801b0122) (w 0x3acc30340918a72 0x3843fd83df1042 0x39b40be8b070e2e 0x2c1406a82d7044a)) (q (w 0x7740488c630ef6 0x5fe00d85390042 0xe941e8838d0b91 0x1c5c4108d91076e) (w 0x33c5698aef0086 0x248c33782990316 0x2f456d85f10be6 0x10c40bf825b0f9a))))) (q (q (q (q (w 0x92c06a82c91cda 0x774631877b05c2 0x24458280f10eb6 0x5fe00d85390042) (w 0x19e424e834d0b91 0xb2473683a512ee 0x774631877b01aa 0x24458280f10eb6)) (q (w 0xf5400d85390042 0x2b4c0c5841c8697 0x8429c87170ff6 0x1941e5438d844a) (w 0x1f321d2c3830686 0x1c5c0be825b071a 0x20c41d288210696 0xb84631877b02fe))) (q (q (w 0x8429c81dd0122 0x1fea048c2d70036 0x894736817d8616 0x246c30e417f85ae) (w 0x39b4085817f0c8e 0x115c10c410b87aa 0x203c323891b0976 0x842878e6d10ae)) (q (w 0xfc3ad801b08e2 0x96e1ea809110d2 0x42c0bf82cd0145 0x2443f282d71cda) (w 0x18fc0be410b84b6 0x14ac264861b1112 0x36c05181d1059a 0x1f9416b82251cda)))) (q (q (q (w 0xe0c048803f0eb6 0x4343e6801b0042 0x2bba0bec10b1042 0x37c05181d1002e) (w 0x5f43bd80671482 0x1d6c08588210706 0xb5c04887e5007e 0x39b429c80210036)) (q (w 0x10ec5cc84ba8123 0x17c444486810d26 0x71c0de84f68147 0x246048884a81bf) (w 0x3394170820319d9 0x27aa085c1a7043a 0xf6427b83b709f6 0x8fc1b887050022))) (q (q (w 0x1fd40e18cc90d12 0x87411280cf0086 0x7740d38aef0fd6 0x5f60d380cf1952) (w 0x7740be821b1299 0x5461e848282fb 0x5fe0be81a7129a 0x351461c820712d1)) (q (w 0x131412e8c79038e 0x5fc0d387f51882 0x5f63cf817d0906 0xe5c0fe417f8042) (w 0x7f20dec17f02fa 0x5f412481c30d76 0x8844bf81fb02fe 0x6f63cf81a7037a))))))) (q (q (q (q (q (q (w 0x90461c825d0079 0x5fc0be879f047e 0x1e7c0de81a1037a 0x5fe4918d3c82fb) (w 0x25620decc3d0121 0x13aa0fdc493092a 0x1cc4646813d177a 0x1cba10dc4710b86)) (q (w 0x170c09e821b0b6a 0x24210dc731191a 0x1243de4249977e 0x124411425b8e02) (w 0x19cc1dc42d78e32 0x1c640a7884c8697 0x13f41f9438d8efa 0xe5e4268c09108e))) (q (q (w 0xfce5258d53096d 0x155c20ec5690121 0x12fa22ec3e9097a 0xdc4053448397b2) (w 0x371a053c5250a4e 0xb7c01e44bf8092 0x78c577450583ba 0x78e032885d0a0a)) (q (w 0x21744ef8bbb01f5 0x78c6aa834300ca 0x78e476875c81f7 0x2b6c2f8817f0079) (w 0x3c43be81e3017a 0x5fe06a82c501e6 0x17c44918d371a7d 0x48405e8adb01ee)))) (q (q (q (w 0x277c50082c901aa 0x62c07087cf02fe 0x5c03280fb1066 0x38ac14b417f95de) (w 0x62c185863f125e 0xba410f8223044a 0x43403287cf0ffa 0x24bc31f80f883c7)) (q (w 0x78c170824b0532 0x62c112810d0f9e 0x280207ccaef1862 0x1944ff41e380ca) (w 0x78c4c782e51976 0x4841a7817e83c7 0x2d439e417f83c6 0x275c3e7813d01f2))) (q (q (w 0x3ec00981a51066 0x5fc3be80650446 0x5244fe40f983c6 0x1cf405887fd1c56) (w 0xb943e7877d05d2 0x3ee173824b148e 0x32ea0a4c06113fd 0x3ec03081491402)) (q (w 0x8207dc98f05ca 0x820a4c1a5019e 0x5341ec86cb13b6 0x1df40a480570e32) (w 0x6943fe8e1704e6 0x3e441182e90cfe 0xb9c17280fb0992 0xb9417d8cba81f7))))) (q (q (q (q (w 0x19fa0a4c1dd131e 0xb941738595178a 0x6740e38c41188a 0x7740a480fb1742) (w 0x2bcc146804a8293 0x208c06a87fd029a 0x3e438c877d0292 0x12e030805703ba)) (q (w 0x5260258da90041 0xa2a0a6c04b0041 0x8f406484bf00ee 0xabc4c6866f07b2) (w 0x2e2461085f30562 0x92c13087cf017a 0x5344118799007a 0xe343fe81491066))) (q (q (w 0x12c02180570e32 0x356a03bc0610efa 0x1de03280770096 0x3a6a064c8a709d1) (w 0x1c9a0a4c0b50436 0x5b4315414d8436 0x1f820b8c16f02e2 0x25a4048417f95c6)) (q (w 0x78e640877c833b 0x24210dc3fd0121 0x97c048421f84ba 0x97e2b2809084bb) (w 0x242139c5630121 0x1314048428b8ace 0xd3e2a384ca851b 0x2421c6c55d0121)))) (q (q (q (w 0x151c13243fd8ac2 0xce019809084cb 0x2421fcc3f90121 0x151c20143fb87f6) (w 0x101e2a384068807 0x24225fc55f0121 0x2874048426184c2 0x132e2a38a02898b)) (q (w 0x242264c5470991 0x2914048450594a6 0x144654280908a1b 0x242298cb3f0121) (w 0x151c536453990d6 0x157650d80908aaf 0x2421b7c36f0121 0x151c5094285850a))) (q (q (w 0x158660580908abf 0x2422b1c8c50121 0x274048456596a6 0x159e5b08090813b) (w 0x2422b4ca910121 0x2edc048457b8c72 0x121624280908b6b 0x2422e1ca4f0121)) (q (w 0x2ec404845c99a1a 0xfae1f580908b9f 0x2421b0c3610121 0xe4404844018802) (w 0x17766c580908723 0x36220a9c1530121 0x339c04845eb8a8e 0xa9e2a382a68beb)))))) (q (q (q (q (q (w 0x3832303c5471981 0x151c70a460b8a8e 0x16e62a385b88c37 0x24230ec8730121) (w 0x10d4048461f986a 0x18ae5ea8090886b 0x242319c8f30121 0x151c1ce4635948e)) (q (w 0x18e66208090873b 0x242180c3010121 0xa1c048427d84fa 0x18ee2a3869a850f) (w 0x6a31ec547173d 0x151c010401b8a8e 0x19064ad80908043 0x11ea0d7c547035d))) (q (q (w 0xd9c048447b8a8e 0xfe2a3803e86cf 0x11fa04cc0990121 0x664048447f8a8e) (w 0xd4e1a980908333 0x2420d9c1b30121 0x151c65040018002 0xdfe1bf80908c9f)) (q (w 0x24227cc54709f1 0x3a404845198a32 0x2466d4809081d3 0x1c12199c5470665) (w 0xad445d45479932 0x7b40fa465193ea 0x10fc1b5801883db 0xca21b5cbc308de)))) (q (q (q (w 0x33c04a43298182 0xb7c1f5827c887f 0x27bc61884c703ae 0x146c2cd825e84fb) (w 0x2e022cdc2e108df 0xad417080f907fa 0x7744af8e6505d2 0x197625b869f0c92)) (q (w 0x19741bf84b10205 0x27bc34c8225131a 0x4f46d78095096e 0x113c0d48329003e) (w 0x18f403080c10272 0x2df462d80f3144a 0x81c2d44329802e 0x97426780870312))) (q (q (w 0x9f410b859b05b6 0x289431e83290922 0x6a400b819b16fa 0x10fc0308c5b01e6) (w 0x21e0308c5b01e6 0x2102103c21b1329 0x4aa10bc83508ae 0xa6c2a0412b926e)) (q (w 0xf7435f427d8a86 0xb6e1ea8a9c8537 0x1f0c2f782190f79 0x162c2c48ebb1d46) (w 0x1eec3e2801b0042 0x50c3e784310f8e 0x2b7c3a180870ec6 0x8c472441438f72))))) (q (q (q (q (w 0x12dc34f86490f72 0xca60a18037089e 0xdfe28183dd1721 0x246c3de8d850975) (w 0x13fc62386470432 0x1ee41a3823106fe 0x1e043e280210b12 0x1f3c218844f0f76)) (q (w 0x125c24e849b0f82 0x50c01b87430652 0xca63e1874306a2 0x1f3c2278dd90e45) (w 0x1f0c3dc815d0f72 0x50c01b83290f92 0x13b20a1c47b0e86 0x15142a182f30a06))) (q (q (w 0x50c23543298616 0xd460a58b348287 0x1f0a1bfc2310f71 0x1f421a8c72306a2) (w 0x58c0a6443f9c52 0x6560ca829288d7 0x55224bc4a90035 0x55c3f8415582c6)) (q (w 0x125c0aac14d02aa 0x6c0008e7282af 0x81427b81028003 0x25b463186c505f6) (w 0xdc449083b703a2 0x6c0798075035e 0x4400680430a1a 0x1843cf8dab001e)))) (q (q (q (w 0x28ac02a870507b2 0x24841b8829e801f 0x3cc09a863b03a2 0x248428a890680eb) (w 0x1d40d987f902b6 0x36ac00680430002 0x1c141ec80610f3e 0x60078a2b00aa)) (q (w 0x272007c4fd1375 0x2b8c46e84bd0ad6 0x14e431583250f92 0x38ac20d40758f8e) (w 0x1284252807506a6 0x22b434988850f8e 0xd4424884b70d2e 0x38ac61d40758f9e))) (q (q (w 0xd4422787cf0f86 0x1244263809d0ad6 0x12e20adc21b0916 0x1f0c1a883d51536) (w 0x14e41b783250f7a 0xc8c248837102b6 0x141424584c51466 0x56e3e384c70436)) (q (w 0xd443dc8e2b0401 0x113c05587cf0ec6 0x272c06a85390f86 0x86c22682850916) (w 0x289c1df8ee882c7 0x1f0c25b84a50d3e 0x3cc3b18565089e 0x1f1c142821b06a2))))))))) (q (q (q (q (q (q (q (q (w 0x1d40ad42058922 0x289400a844f09ea 0x1f1c2e785c90aca 0x8120adc21b0f86) (w 0x1f0a0adc15b01aa 0x113c102c7bd05b6 0xdc419285650686 0xd440ad861d02c6)) (q (w 0x2994358899282b7 0x58e24580d5051a 0x113451c83250409 0x18741b8821b06a2) (w 0x1ef2102c565089e 0x113c30e83831d72 0x222434987c30aca 0xd440608763024a))) (q (q (w 0x122c06a82050156 0x23840b1429f8436 0x1d8c3e1829f098e 0x113c10280ab0182) (w 0x56c1a880910aca 0x1f1c4a781638436 0x1d45128cde840b 0xd8422787c302b6)) (q (w 0x159410d8163040a 0x6a0adcb0100eb 0xbd20b1c0210bde 0x72c0fb81b904e2) (w 0xf5456b80730d7a 0x1a644c6869f0c92 0x2f243cd87b91d72 0x8400d81630f7a)))) (q (q (q (w 0x1f14227847b0b1a 0x3f43e383510f02 0x2dda0b1c7c30286 0x8400d80f10702) (w 0xc6c0a187c708f6 0xa0c132414382c6 0x88a08ec2e3023a 0x205a0b1c0610352)) (q (w 0x2ab45e241b991ea 0xa0e0ee8162840b 0xdc141834f03c9 0xa7e15a83088507) (w 0x274a117c22f0931 0x2e3a17ac4db09ae 0x2f9469a8191065a 0x158c3e3885110ba))) (q (q (w 0x137404e856912ae 0x61c0c08c3909b2 0x135c0f58037030a 0xc6e17a881b09b6) (w 0x214419689910e69 0x206c1ea8c3918e2 0x6144ab884505ea 0x123a1b0c181030e)) (q (w 0x4ec201813d0086 0xc8407980bf026a 0x36b2190c2f51036 0x564619838f0ce6) (w 0x30e44048791099a 0xc840c281870302 0xdc4228851065a 0x206c26d84d703d6))))) (q (q (q (q (w 0x61c0c2895705ea 0xd843e38c6f0302 0x135c0f580370462 0x61c0c08c3909b6) (w 0xbd440d83d5030a 0x1dd2190c31b108a 0x29c02180531c26 0x135c0f580370462)) (q (w 0x61c0c08c3909b6 0xbd440d83d5030a 0x171c04440a7908a 0x34d40e884fd03ea) (w 0x21440c8852710ba 0xc8405387c718e2 0x7ac01b82310636 0x60461c84db09ae))) (q (q (w 0x1d52044c185030e 0x5740ac837117fa 0x214419685371292 0x43440d856307aa) (w 0x255c5f283e904c6 0x11fc04e8641130e 0x136426e84d70112 0x6140c381811872)) (q (w 0x1a140ac4089908a 0x149c21082df027a 0x2144118819110ba 0x1f1c638824b006e) (w 0x1264117864103d6 0x136c26b80890036 0x6140c381811872 0xdc07989668113)))) (q (q (q (w 0x2ac0c887751036 0xa541498a990852 0x1b9c36e8631127e 0x34d45f284fd0b0a) (w 0x6144ab8c3910ba 0x21443e38181030e 0x215404e803d0496 0x261c1f48181030a)) (q (w 0x135c26e80210ad2 0x31c40c380890826 0x29e062864e8113 0x15120acc99d0871) (w 0x8cc01341818d8a 0x6165a58438804f 0x8e2063c10d018d 0x61e04480c707f2))) (q (q (w 0x1c344cb814f004d 0x120c12885930ede 0x18dc0c4402790fe 0xfac12282c3039e) (w 0xb820a7c089004e 0x91416181cf0a36 0x53c013852307fa 0x1c0c380ab006e)) (q (w 0xd941e58013037a 0x110c00683270646 0x110408688cb07f2 0x2bba013c089018e) (w 0xcc12f414f8a46 0x26ac28783e704c6 0xf2c0098187029e 0x16540638443001a)))))) (q (q (q (q (q (w 0x9e00d810d004e 0x277a080c1010ecd 0x31c2218027001a 0x31c010821a801b) (w 0x31c0068095001a 0x3040798406801b 0x1a8412c816b0d0a 0x7407e82ef00d6)) (q (w 0x176431085cb014a 0x106404585fb0bae 0x6dc0f7827906b6 0xa7c06980d1052a) (w 0x19242f286311c92 0x10e436d81590d0e 0xfa405585b3109a 0x1fc415988430f1e))) (q (q (w 0x43400687c30e62 0x74060802a803b 0xf34537401d801a 0xac3b083770872) (w 0x32013c3e90156 0x9c00e406b8182 0x2a4c275401d80d6 0x3400e816102aa)) (q (w 0x9c2438136804f 0x3403180150796 0xc8a006c01d027a 0x2244a7401d8112) (w 0x1ae0448a80804f 0x622063c0890c29 0x22443b414f8112 0x6260448694830f)))) (q (q (q (w 0x15820dbc0891775 0x2244fb41ef8112 0x8ce0448be6845f 0x336212cc0891991) (w 0x22451342f58112 0xc8604488928637 0x366a191c0890b9d 0x2246f243278112)) (q (w 0xd96044861e86c3 0x23fa1c7c0891a89 0x2245b543f98112 0x8e60448238880f) (w 0x91a0bdc08902f5 0x2241ae42478112 0xd4e044835286bb 0x17ba074c08901d1))) (q (q (w 0x2d430740898112 0x34430180d28827 0x2f42f444218726 0x116439444419002) (w 0x25ec0068d9688ff 0x123e08f88008907 0x1ca224bc4fb13b1 0x54440244998566)) (q (w 0x4f470c8769094b 0x123a262c7e900e6 0xc3c43a87ff0bba 0x201440883130622) (w 0x25b449f82950156 0x1312247c24b125e 0x1fa415a848f0c7e 0x131601e80211022))))) (q (q (q (q (w 0x1ad431888eb1021 0x1314405819109d2 0x92c3f48315061e 0x163c401850f007a) (w 0xc5418789d4898b 0x133e4cc88ea899b 0x1ffa26bc4830ffd 0x84443a804306ba)) (q (w 0xc3431f88bf12da 0x386407981d1027a 0x8c4188830f18c6 0x24a42278cf889b3) (w 0x1ffc40583830906 0x246c6878441099a 0x191c4b6893f110a 0x1da4252830d0c7e))) (q (q (w 0xc3c00d880509b2 0x204415a82310622 0x343c26b844089b3 0x24fc4b68311061e) (w 0x135e44284cd1016 0x3b5414884a70bd1 0x135c3b48c2f03a2 0x15642c1824b089e)) (q (w 0x22fc15a8313062a 0x133440586d1127e 0xccc3ff4291910a 0x10c09e83bb17ee) (w 0xc3c079813b026a 0x2faa199c01b0622 0x135c3ff844f141a 0xccc3b48d0f0882)))) (q (q (q (w 0x23ac14a818b0156 0x133440582910a9a 0x25b449f8885115a 0x6c31f8643125e) (w 0x136417482f7060e 0xc441878811056a 0x131440687e90462 0x74426742918f42)) (q (w 0x18c472181f505d2 0x2b8c35a86490b8e 0x8c418a830f0322 0x9e44574333856a) (w 0x63431c85b109f6 0x6363c388070316 0x18b44c68af50a81 0x14b41468231099e))) (q (q (w 0x1e84199880b033a 0x754296860d031a 0xc0e881e9033a 0x202c15a82310592) (w 0xba43d0880d0666 0x32e06587288007 0x92c12f856b0b06 0x22b414682970526)) (q (w 0x12cc402418d9246 0x18e427d85450b0a 0x22b4362818d0316 0xa52253c617117e) (w 0x15ac12f824b0196 0x22b449185810b0a 0x20c38340cb851a 0x1b1c2a283cd00da))))))) (q (q (q (q (q (q (w 0x13ec0e681c70196 0x62c02186391956 0xc253820f0422 0x202c14682b50462) (w 0x20343d088110666 0x13ec0654003827a 0x190c0c6818b0c72 0xad41188003060e)) (q (w 0x1e8440883331016 0x123c12f4003901a 0xa3440885810ad6 0x674211825e80db) (w 0x3b5414981d10496 0x1b427d86390316 0x190c45f892f115a 0xa34001830d0c7e))) (q (q (w 0x204415a83331016 0x131440687e90462 0x6f2001c2910f42 0xbfc394406d8346) (w 0x6362c988028197 0x19c40cec8751009 0x202c26681c78d66 0xc3c0c68285051a)) (q (w 0x1f4c3d0828f0622 0x163400184f3101a 0x1f4a107c0030fa6 0xcce00182918b1a) (w 0x32e400830f0195 0x32c341866f0339 0xc44187820f1022 0x108e1468d7e841f)))) (q (q (q (w 0x20342c9880b1006 0x1e842798333099a 0x83c3ff80030fa6 0x47a247c68311d2) (w 0x83208fc313061e 0x1f4117420d851a 0x17410d8383094f 0x279c2c987071006)) (q (w 0x202c26688850d8a 0x204408f8801041a 0x13cc199848f101a 0x1ffc00187d30f42) (w 0x5ea02ec805041e 0x47e14684830aba 0xe0c117836306dd 0x164c401817b8436))) (q (q (w 0xccc247880d0882 0x1ffc02e876909e6 0xe00187d3041e 0x86c1c1836f045d) (w 0x1ed202ec7d3031a 0x176001805d0b2a 0x23241a185650589 0xd0c063405d80ba)) (q (w 0x131c2ae80c780ca 0x62202ec05d0006 0xc2ca818d80ca 0x164c1d28802841b) (w 0xc02e820d0fa6 0x2b8c4b980ca80bb 0x202c18a830f1022 0xe0c635405d80ba))))) (q (q (q (q (w 0xa4400180210036 0x2b8a02ec05d0992 0xc3c40881c7838e 0x1ffc40583150622) (w 0x126408d405d80ba 0x110405e84a50d0e 0x200414187e90ed2 0x46e001805d0416)) (q (w 0xad443a8b2d1d45 0x1fa42528811100a 0xc3c08d80870ed2 0x1f4c01081dd0622) (w 0x1ffa08dc0030b1a 0x1f4c0ee811b1d7a 0x174001858d0042 0x18dc14e814e8237))) (q (q (w 0x83614681dd07d6 0x676188830f0339 0x19bc0ce8af70ffd 0x200c14280cb0d06) (w 0x8343e985931022 0x32e001828f051a 0x10c02b887f0ddd 0x3cc16f87690446)) (q (w 0x7941fe899501aa 0x1ffc188830f0352 0x163c4018003045a 0x32c4068509007a) (w 0xa12001c05d0236 0x252202ec28d041a 0xc4418783d508fe 0x46e40080cb8626)))) (q (q (q (w 0x32c0cec10d0ffd 0x200440280030f76 0x2b8c5a8880a8197 0x21d43368a1f1022) (w 0x1eec18a8311061e 0x32c10d88050006 0x83425187fe841b 0xc3dd80cb0436)) (q (w 0xc06287ba8197 0x83408d8804841b 0xc18087ba8237 0x6ac286411b8236) (w 0x46e00187bb0236 0xc3c08d81c71015 0xc0440883150622 0x1f4a08dc0030f76))) (q (q (w 0x32c401811b0b26 0x5c31e844a8197 0x3bc076855f144a 0xc3dd80c30196) (w 0xf5c2338a9c8237 0x1ca4188830f1022 0x4d40b38707027a 0xc3dd80c30236)) (q (w 0x46e00187bb033a 0x676001810d0f75 0xeec00d80431529 0x1a0c383866f02ce) (w 0xc3c4a4843707ae 0x46c40083130622 0x11fc0ce87ff0196 0x45a08dc11b1002)))))) (q (q (q (q (q (w 0x46c402411782ce 0x43416d87fe8237 0x1fa40ae8311061e 0x57623f80030f76) (w 0x21d41ea85d50e0d 0x1e8402180550462 0x1f4c079808711ce 0x16342c4801b0ffe)) (q (w 0x201c188830f021a 0x1eec06587e90f0e 0x1d240ae88010006 0x1e8208dc8050236) (w 0x1ffc3e9812d0b2a 0x2ac086858d0042 0x1da40a88311061e 0xc3dd87e90236))) (q (q (w 0x20420aec0cb100a 0xc3c0f5852d1592 0x4343ff8021062a 0x16343e980030f76) (w 0x8c468d419d8196 0x14c6878673038f 0x4343ff819d0f42 0x1da40a88311061e)) (q (w 0xc3dd87e90236 0x32c40584c9100a 0x61c494415d82ba 0x6b409441878906) (w 0x67632483bf061a 0x6b6188830f10e9 0x192437785870615 0x8743398043044a)))) (q (q (q (w 0x69c0ee81ad019e 0x1da40a88311061e 0x1ffc40287e90236 0x1f4c0ae8021021a) (w 0xc3dd80cb0b1a 0x19cc05581c68197 0x1e84687812d00a6 0x54408687ff0196)) (q (w 0xc3c402811b0ed2 0xc3dd87e90622 0x14dc2a586de8007 0x10fc1b882da8197) (w 0x6c2c6803f035e 0xac19685b90bd6 0xf5427e80ca8237 0x13c07381268197))) (q (q (w 0x109c25585a8825b 0x313c219821c82bb 0x6b6264802103ba 0xaa4185812f153d) (w 0x2224156863f0546 0x10c11281271152 0x5f40ee80cf043a 0x38720e3c1a70416)) (q (w 0x10ac27b85f309f6 0x30446fc8db5064a 0x4840be81a7038e 0x84105810d0b1a) (w 0x222446385ea841b 0x36d411e842b07b2 0x4346a18df91b96 0x6942ca81ac841f))))) (q (q (q (q (w 0x2b4c010820d041e 0x46a0d6c021034a 0xfc32780c501ea 0x6b4683810d1bf2) (w 0x1c4102411b8242 0x1a7c02180ab0c92 0x5f475c8a7914ee 0x6b61ea81a70416)) (q (w 0x71c6fc85eb1ae6 0x4342c680210236 0x8c424d83288237 0x17ac3a2811907aa) (w 0x1e0c6e58589007e 0x18fc001858d0fba 0x49c2f98889131a 0x4846a18df91ab2))) (q (q (w 0x46c01b810d0b1a 0x248c32a85808237 0xfdc00e41c7915a 0x15602a813a840b) (w 0x864039420d8182 0x162c2f5843f041f 0x1d143ee8dcb0b12 0xa040018d430b1a)) (q (w 0xdc3058df91a86 0x258401f84310042 0xa46021801b0b1a 0x341c14ec4151b75) (w 0xc3411282210352 0x186c23d8d4306d2 0x1f7401f87450432 0x372c2c584310b1a)))) (q (q (q (w 0x841d28df90b12 0x16343ed80030036 0x6c09c813d12c2 0x1232148c0430522) (w 0xcf446640f581ea 0x16745f685250992 0xfc00d80f5004e 0x120418d42a38042)) (q (w 0x37c419282da858b 0x5a403f430f889a 0xc3c03588f10046 0x1243818b0f020e) (w 0x1d946e580431bf2 0xfc72385eb0b1a 0xa44151838106e2 0xa8c1c180210036))) (q (q (w 0x12614880210036 0xe0c6bf8a210991 0x8400d80371ab2 0x12403fc0430b1a) (w 0x121c31d40498522 0x4c60988cf6820f 0xa8e20480530759 0x6ac27785230c75)) (q (w 0x64243844f0546 0x8c5e187a90896 0x10c18e8bed067a 0xe0c61483f11826) (w 0x8e14880210036 0x391c1a3844f0545 0x1ac648844d0892 0xb141f88c290046)))))))) (q (q (q (q (q (q (w 0x6c1c180490702 0x2892011c2910042 0x77406781a5020e 0x8400d8023006e) (w 0x1322011c0490086 0x1ae0678c6b0352 0x1ea422782a307e1 0x266c083c44b1852)) (q (w 0x8c03580370522 0x5c01080430092 0xb1646080fe8547 0x1dac3be835f041d) (w 0x1ca107c0030ee6 0x14c7528ed5113a 0x14cc29481d1041e 0xfc40058e47058a))) (q (q (w 0x19945128c2907ee 0x62c00482a30356 0x10bc21885890b16 0xdc148899b1826) (w 0x124011801b00d6 0x62151c0210086 0x661a384f7039a 0x167419e82050911)) (q (w 0x13245448525020e 0xa444cd82a30032 0x8c00d806b006e 0x6601080430092) (w 0x83c53180530811 0x325400583e51852 0x16242c5802387e2 0x165401b80f10862)))) (q (q (q (w 0x4c021801513be 0x8400c80c50182 0x304c07880ff0036 0x544ef8595006e) (w 0x6406080070086 0xcba024c01b0042 0x1ae010801b0a66 0x8c07f41078092)) (q (w 0x10c42c4858b0047 0x304c0098007018a 0x277c0608595006e 0x3fe0218019002a) (w 0x2a2426480df0485 0x76c0b480490756 0x304c00380f1020e 0x277c0608595006e))) (q (q (w 0x6c0108019002a 0xe7417140498086 0x12452880fe820f 0x3fe17e801b0042) (w 0x3fc0838b490c75 0x544ef80c5091a 0xe7c02180210032 0x8a07fc01b0092)) (q (w 0x12452880ff0952 0x162c2ca80371826 0x30406284310b12 0x544ef8013000e) (w 0x10c00d80210032 0x89410c8e48800f 0x162c0668d430bd6 0x372c06284310b12))))) (q (q (q (q (w 0xfc3a2813f0fba 0x36ec2c680c10eca 0x1c03f8df90006 0x64060801513be) (w 0x1e02180210036 0x39c4628898f029d 0x228475b401983ba 0x124c570402382ca)) (q (w 0x97a024c003092a 0xf41468639092e 0xa5414b824b0316 0x2bf203fc923115a) (w 0x2fd2066c0950436 0x199207fc01d06a6 0xa3429880ff11c2 0xff422640cd819a))) (q (q (w 0x3fe33283471746 0x41e00180510b55 0x1e4a09fc479096d 0x5ce0b681731a62) (w 0x2b6c02180d50031 0x250c09241cd9712 0x96463341db852a 0xd1c0de4205829e)) (q (w 0x2952107c0cd0026 0x104a121c35d080a 0xd5402442918322 0x160c2c284b704de) (w 0x17c444488ad0d26 0x1260928a7703b6 0x16da002c0030009 0xc2dd42a38006)))) (q (q (q (w 0xc3e001849e858b 0x2562188c0030631 0xc32b43138006 0xc6600185fc862b) (w 0x15c218dc0030b55 0xc0c7431d8006 0xca60018cce831f 0x24a197c0031a25)) (q (w 0xc07240938006 0xcce00184ec81cb 0x188a19ec00319ad 0xc5e043538006) (w 0xdbe001841686c7 0x393a13dc00304f5 0xc761439d8006 0x6d600181b4874b))) (q (q (w 0x11a208cc0030231 0xc1e943ab8006 0x2be00180ae875b 0xa6a15bc003056d) (w 0xc0f8429b8006 0x866001821883e3 0x10820fdc00303f5 0x42425b40038006)) (q (w 0x22242f0869301a2 0x2c44438b250be2 0xda084c1510566 0x3f404b40c7818e) (w 0x3f622c84d4812f 0xeee05e86ad15b5 0x90c5c483cd1249 0xf4e12b82988487)))))) (q (q (q (w 0xf5e1dd83e9045d 0xc4a1ecc21b0915 0x26b412b83138636 0x15442c14257852a) (w 0x3140c443e5856a 0xd5c24a836e880b 0x34c06884b70976 0xa431785e31236)) (q (w 0x52c325829503b6 0x39c00143578162 0x246c09284b70976 0x2c40a585e30b8a) (w 0x2942ed869c8007 0x52c068808b0832 0x95c1a9408b84de 0x12ec073849506aa))) (q (w 0x222434f8125096e 0x9bc04585df0bca 0x1b9431789b30b0a 0x52c05883570006) (w 0x388ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102815008677952),(1,164713282907300581937537245383196120678425),(2,218255339962378),(3,14429347855),(5,1277980),(6,14161666199),(7,4464575984431777759257),(12,1058448728514576526),(13,1785971),(14,14228750536),(15,12215115830),(16,1917043),(17,3579082717203257491473),(19,14832853192),(21,1753174),(24,11437274089914821189654),(25,134704066871402),(26,15704932439),(27,1425454),(28,1058472916629209118),(29,4464630027627306311705),(30,1917106),(31,12483534963),(35,117661637206080),(36,1349350269887736214376938461898709597021224982),(37,1058448728514486392),(42,87421510402193),(46,71032915284528045936205938),(53,13758709875),(54,1058472919314014322),(55,15705260215),(56,91268995096625),(57,1441187618644942880),(58,986406528108871734),(59,102816082419832),(60,871610736541923756916582121486),(62,1058466322848489614),(63,127247965455200005283831830),(64,1058466322915647630),(67,118210050777247),(68,1058466323519627468),(72,120410952818802),(73,465561775529117575924051373723523234783266),(74,15705260247),(75,981886975428763675),(76,986354846498824281),(77,1058448728716075162),(78,1099002568590942322),(81,710640149700285549333606301718),(83,968376186748395635),(84,26297162157928485549760526),(86,56523849400633970967961614),(87,18943588268311194510422012578471624736),(99,977399330868158510),(100,1292589724481404966),(101,299616249924842123846734176288),(102,127008022642802),(103,1058448728514674830),(110,31435871731116696058249230),(111,127006882013353),(112,117661637238967),(114,14351814606019314769930),(116,581898015011997952938223976562),(117,282277532887434866873424109583),(122,8117553791813754798236),(124,932347938948333688),(125,8486344543255389225080),(126,31133418915283602346598425),(127,1040449723436286066),(128,8670789456644807598144),(129,1657451112078770224),(131,14351922699557398528015),(132,240186966387719739778397323289),(133,69823841746828046554751146),(134,1695927),(135,19647110851799450009255968),(136,86864707313694),(137,927843784329928762),(138,71032472517629884062892174),(139,788217356501598353),(140,247617327702758439407713533983),(141,6863013017375828336666),(142,544750443698991235197847158899),(143,1058472920455176306),(149,16624574865262352122691598),(150,10551947481160811274251),(151,6899906540717217112215),(152,569514684466311547505743290383),(159,12986944727089064181787),(160,12987543773460409483296),(161,119309226369078),(162,99740291233319035324686346),(163,26296534901073237242019865),(164,819702964628496407),(166,270360),(167,12081004712),(169,1099007517198532722),(170,1277985),(171,14832001057),(172,36573843362474465589395478),(173,8080493622092751953943),(174,1062968823366779037),(175,927784407883046935),(176,1179681),(177,127005338452127),(184,247723820377620494),(185,1612415116274950179),(187,12987219445016462360606),(188,13825605713),(189,1058466323385409650),(190,127005874454574),(191,108207347195519275251580986),(192,226506375299120),(194,240186967199498103152007438358),(195,1040453024387555530),(196,118211392749710),(198,118211392954518),(199,255045873156951779398740230154),(201,64681995983901793487945753),(202,767611684168065468537604784168),(203,1324114369164148775),(204,8670811988390866919538),(206,1072108970650359255324858507286),(208,127005405601937),(214,4685689757391997989962954238582810),(215,986405979695562867),(217,129202213765184),(218,29233222134314316329594321042099601097795785900042),(219,118211392954527),(220,117661569327182),(221,128657491673142),(222,1058472919313989746),(223,8634062630275668721692),(224,127008761372879),(227,127243907144476693860114454),(229,31435650374691410231549984),(230,708172733763010338040922243103),(233,64473683330876377718920003313610309666),(234,10994736881380184383498),(237,16926990841650492131721238),(239,115456841883737),(240,64684837079782252080119944),(241,86867928883230),(242,15503999151),(243,71032730740451889146880014),(245,1062978719843836079),(246,91277921235013572783104045),(247,986400482003206258),(248,47688082829932397421023843468236267546),(249,36573843357958768985112601),(250,11142297321521979711530),(252,8523229028602338467990),(253,14315123814493904920648),(254,15704997952),(255,963872582959571002),(256,2454411749008239845541545320333334),(258,842273747176341672),(259,8634062633025789968498),(260,11812397102),(262,118208171557009),(263,129208120172658),(267,119852807954519),(268,53337727764905306305451261469554638877),(269,120410953375858),(271,100617462112370),(275,11437373171306787553299),(276,102260554784826),(277,36573806505015663804145696),(278,15503843503),(279,120410617757896),(281,977399330801049742),(282,7870367244415686452791706793541649),(284,118211728760977),(289,2620635682577669083426277507141292302430101518),(290,11879694480),(291,1067469673812541582),(292,1017933926738837618),(296,14631256160),(297,1022573837773095336522956595222),(298,1396215943734378518),(300,842273747646120104),(301,7600878292668978028559),(302,102816485367922),(303,134155586650226),(304,102816619585650),(306,100067639189619),(307,2398324453952106733582),(310,981884780364947479),(313,134155586912370),(314,29319845686869884500394006),(315,8117553796211801309340),(317,2454453842597533639476139876622358),(318,7464223872398003729398358012690466),(320,102258943934521),(321,1040434328931033134),(322,8338914727845095194738),(323,842273745968218226),(325,134154512908402),(326,129208120270962),(328,93696215596118192817561625),(333,247617327407619541427951116322),(334,460550268863419865841441103904),(335,11806461178467179749408),(336,6491138638914222472583497078161440),(337,222653386473482),(339,70428452365695938834120819),(347,71946777681974601931646337049015083037),(349,842268247806033966),(353,1515702),(354,224852409729034),(363,927820696128839695),(365,3579064710502537543712),(366,1053959973032108121),(378,842274297670369447),(380,986402129592967232),(383,12618117929805699014681),(384,102816619053134),(391,30226576990133590396829724),(392,1805998431794724936),(393,30226244885683268952932362),(394,1837523629186318408),(395,3772827794972758805009603550765081),(396,1769969634775760968),(397,213857293451274),(398,1842004685469507611),(399,8043708259925788049435),(400,842274297670369430),(401,986406526230118514),(403,8523373161384681005198),(404,1841990941372817435),(405,14508844018487257410486286),(407,50180385232885341968731617219062284306),(408,129204428857517),(409,4021867640762111950892),(411,100617193595030),(414,15052993577442286829597),(420,128655343976476),(421,1945599024791339022),(423,15705333875),(424,12214255649),(425,4206118886174890352650),(430,1058466322848104590),(431,100066161795102),(432,8080642294766793973914),(433,8782530966035846037480816169443342),(434,6936818041063652671602),(435,74055414373065701268734066),(436,102266795671609),(437,8006855318469203902606),(438,65974388908055),(441,13872987458213081710622),(443,13960339607),(444,118211593429015),(445,120409074057373),(446,36573806509514865384882201),(447,100059182407727),(451,12987052816778924843040),(452,29319698108431838816362528),(453,1058455326389821582),(454,134705409581170),(455,98967926169768),(456,1058472919582457970),(458,269902968788146322503121567778),(459,1035927976296505391),(461,270367),(462,1022662088029581465168818470943),(463,120410953392282),(464,121510666289355),(465,1035941168288301088),(466,123623216746345976574484494),(467,986403777920843920),(468,1035927980457721886),(469,297135835857889432578000748568),(470,1837523629186359375),(471,15705260128),(472,66497783087353573571510412),(477,26297162157928485549760538),(478,127008761110678),(479,3547423),(480,195611453197918226425913270297),(482,31435871654542306642878486),(487,436899197472727065),(488,3579060206902842753046),(489,11437499269896189689875),(491,4442347891425088145958004108550170),(492,990912328974418034),(496,12322888965331752706122),(498,7626953570371634206016490975977494),(499,12148154512),(501,124257364779122),(502,284756435391235138336973930506),(503,19647258430245742634549270),(504,927828391099752463),(505,106393515609144217955926048),(506,35365286486746860660088850),(508,116562259992721),(509,120410819158130),(510,124808731189362),(511,56523849463694262362439711),(512,1017933376915914866),(513,117661972979827),(514,118211393020046),(515,1058470171474780360),(516,69520835123291595051753504),(520,35188063330327),(521,11437526309087280939033),(522,36573806509514314957979673),(525,13872987471405342195766),(526,124258908258418),(527,96768432914478),(529,71032915284523648158122098),(532,12618036865563303231567),(534,127008761258159),(535,120410080764061),(538,1058448729051603058),(543,102265050841121),(546,1860102650487038022),(547,36572404390318332344270870),(558,97863179329587),(560,15503999127),(562,103371643899028217363316815),(565,6510092321),(566,846820507706706249576388157522),(567,851283145856974962),(573,102266796138550),(574,113811266068649),(577,127008090284239),(578,8670956121171934175346),(595,8670956118424497504398),(598,15705260056),(599,117659959279639),(600,113256207884352),(607,134704335839346),(608,15503999159),(609,194621209395299),(611,15705358563),(612,15436898419),(613,134704537428083),(624,55497419007054343473973257905663180870),(625,849263441162063704976221536281),(627,31435871654537908059422734),(629,14631256097),(632,102816619552927),(636,115462613713011),(640,14631256171),(643,13282196222757367775272),(645,1053944573225000983),(646,842273746773524594),(648,945869733147590762),(652,8338910223695779127410),(653,124807254859944),(656,13577839579421471416368),(663,1396207697397170198),(664,124259244089458),(667,31133418919791602369683488),(668,986407080079966322),(669,86441110935733452277014553),(675,100065222270992),(676,86865781137438),(679,23878683266345928916992031),(683,1040433780786192499),(685,7932924208287813410846),(690,120411020517490),(691,102816686727282),(697,13872987489003836473398),(698,19647110815760756311769102),(699,103366957998188231465033759),(700,11806970149549589790752),(701,846779546565165170),(702,13577348622738778431536),(703,1916979),(714,129205167054999),(715,827014072463315075702471385119),(721,23878683266345928245895190),(722,255041945254986797511415685134),(723,8043618185727237677083),(726,1657384041869484079),(727,3023151),(728,14315123789751604543522),(729,729175),(730,1017928976990388338),(732,117660227362905),(734,542281209391555010140188172302),(735,126458468450406),(736,15705006261),(737,986407080079573106),(738,3514655),(739,3547439),(740,1049459124130234482),(742,8670992143371077992590),(744,450657930411919904025178538010),(745,3837283091039662637073),(747,14499591230488700059682),(753,3514649),(754,3547417),(755,1053962173465026702),(757,12483190880),(758,8634058125026035843231),(762,118211795632242),(763,411078048925822023393198867443441444667426),(764,93469830922286),(767,1783488131715776570),(768,1801502530225258554),(770,3186983),(771,102265185525790),(777,1058466322915647503),(780,3481903),(782,990912328974811250),(786,1292586425543942176),(787,1837531327244222522),(788,2892087),(792,3547447),(793,1042382087290659613793833115686),(794,842273747041992818),(795,129207784399021),(796,1058473471284396146),(797,842273197286178931),(804,3547457),(806,11437733493362508881970),(808,981886985562497081),(809,3252579),(812,3285347),(823,3481935),(824,3514703),(829,96768164479022),(830,3579060201952221806617),(832,3449175),(836,129206173704365),(839,827043686533867342118183862342),(860,297137347494716231541116469282),(862,1441187618913378336),(885,10884029392041627942946),(886,24181431311140196295327758),(887,23879015370781403396653070),(889,8634058125577939419334),(892,1589895470011703334),(895,15638143153),(912,111611974123661),(944,1753177),(956,128653464518689),(959,1058459725644046478),(965,995409330659524750),(977,8375664079363223412878),(978,36573806509514315025088537),(979,4665484102188652763256395961466894),(980,1294369),(983,1058472920723611790),(991,1801504180029521972),(1084,2892063),(1085,927841585306673206),(1087,10604380193),(1090,3383655),(1092,3383583),(1093,2629919),(1099,15435898976),(1100,15435874393),(1101,1035894441795919961),(1103,29319698108421941600968726),(1106,1950094376537817120),(1108,19647110820264355939172366),(1110,3449209),(1115,12987471686730588627024),(1117,14631256184),(1118,837722313356206107),(1119,3383599),(1120,14564360401),(1121,119859250970654),(1123,124523823969265791388745760),(1124,14497276047),(1129,1697910392007360544),(1131,36574286124865180886564896),(1136,1777869),(1137,36573843430029008950460454),(1141,11437526296992653131814),(1143,114363102445735),(1144,118211527385238),(1147,1058466873409683663),(1149,3984965147614125834310),(1154,14508844018487257410519054),(1155,3984857051327128535054),(1156,10551974489564368805902),(1161,19647258394216945615552526),(1163,102816283861146),(1164,932341340871843994),(1165,3514721),(1169,3449143),(1173,120410416455834),(1174,2398328957002448109582),(1175,3383607),(1177,2629943),(1178,2398324453952576544793),(1180,195611453197918226425913270294),(1182,26599578080260235488083990),(1183,3383639),(1189,819740898450939932),(1192,117659958714422),(1194,12214599737),(1198,1445708812606111776),(1200,986391133402873998),(1202,1062978718233223343),(1203,932341340804694166),(1205,19647258394225192422604814),(1206,3383631),(1207,3579064710502537232398),(1208,3579064710502268796942),(1212,15705260218),(1217,1612355193964904486),(1218,19647110820264355939139598),(1220,14508844000472858901004302),(1221,8486340030308973068315),(1222,3481969),(1223,102816485294234),(1226,1053962723422486682),(1227,8486484158686758821927),(1229,118211393175694),(1230,1544801199621603384),(1231,120409073991837),(1237,113811266068646),(1238,13872496542212319518776),(1239,6862832853051513225232),(1241,13872496542762679066649),(1242,23878056036510077672480790),(1243,604181233670409089257314836512),(1244,19647258394225192691040270),(1245,4464580488031405129753),(1246,1053944579131490446),(1250,35737953558552),(1251,4362543159),(1253,990912328639144095),(1256,13872496542762075086873),(1258,13208332681418425950255),(1259,113810192195734),(1263,1058466322848465038),(1268,1693419987257720888),(1271,1058448728581857422),(1273,927808048926761015),(1274,119859251167286),(1277,19647073935791654179119126),(1278,19647258430258388293386262),(1285,1058466323049865370),(1287,11806461178465904492561),(1288,466999),(1295,3449191),(1297,968389380955103382),(1298,14430126247),(1300,936862535503962271),(1302,11806956639297712128032),(1304,118211594494102),(1307,747680009636225049),(1312,932356186829086879),(1316,1035858154019414040),(1318,3984965147614998290464),(1320,129207314784410),(1322,1058466322915647686),(1325,26599578134303431016529942),(1327,10551929440923711389721),(1331,16926990841650492131688462),(1336,29319698144468883111936022),(1339,29319698112917294823981078),(1340,29319698112917294823981070),(1345,1040449725517127830),(1347,36573843362462369485094944),(1348,129207784661197),(1349,129207784562893),(1351,26296202859679909463449626),(1354,986376289995956366),(1356,11437373169657520209951),(1358,29319698112943136233275424),(1360,108202661326189092844003375),(1361,11806208971389616259097),(1363,1657384043480358991),(1370,127008090284215),(1374,1967611635298214628990811881299983),(1376,36573806468974221797482528),(1380,36573991003987097997140038),(1383,14497276114),(1387,13577290080341602082863),(1389,10551929453568162258970),(1391,12214345785),(1393,1612355193965133894),(1395,542278793642921171429886263318),(1397,127000640020519),(1399,113811198918822),(1402,15503999081),(1403,127008761307311),(1404,26296534923593984359268377),(1408,117659958239255),(1410,1058449279075868826),(1412,12618009843415447429145),(1413,118208238706833),(1417,87971601694743),(1420,120960976576587),(1422,3837283091039662768160),(1427,7600878300365559554063),(1428,127558851551271),(1435,827042477460455760500823244872),(1438,819754099772031030),(1442,127008761258150),(1444,130305953980587),(1448,127008023134391),(1450,109413152407694),(1455,127008761110687),(1457,10551893420373096783894),(1462,1058470170803519662),(1464,127007486197935),(1465,936862535235526815),(1466,8670987648019868508330),(1469,1062970472500002995),(1472,8670987648019868377263),(1473,129207314809039),(1475,15089887047994768236578),(1476,10551929453568162258958),(1480,3837359664879322398752),(1482,3984965147614729855008),(1483,12987052816778589241376),(1488,1040428282691272873),(1491,118209782366383),(1492,1616849446132883526),(1493,113947088066166841755746318),(1497,571996609764109550677863374870),(1500,8634058125027579388063),(1502,102815075917981),(1505,118211728785558),(1506,1040432681274695830),(1512,1058456975590146147),(1515,1058470171944542378),(1521,103916399558752),(1524,19647258394225192691089440),(1525,1044962121573064870),(1529,15503999119),(1532,128108541436054),(1533,118210788769881),(1534,120410080534685),(1536,129206173147179),(1540,1035927976296177703),(1546,12322888959833724805134),(1547,1855536377958367264),(1548,12617969311018801094687),(1549,130307833036971),(1550,7600896314770914394139),(1552,26296202859679909463449614),(1553,1504255607157899278),(1554,113254932553775),(1555,31435871776156540622946342),(1556,927828388952268815),(1560,11812593834),(1565,36574286124867380446691360),(1567,1035945575864393792),(1573,121510666354899),(1575,129207784300717),(1576,842269349196808334),(1578,119853277724761),(1580,981886983817895994),(1581,118209245339802),(1597,96768768680081),(1598,96218677321873),(1599,128657491869774),(1601,1585320401323024416),(1602,1657391190574424112),(1605,711604479078096926),(1617,108202698242195238399959087),(1620,12349530255),(1622,11142761248908380553254),(1623,29319845682384428492775456),(1624,101167352111263),(1628,128658296356969),(1631,129205167063215),(1635,124806650757288),(1638,1693419988130259000),(1646,127558852731046),(1652,118209849516198),(1653,8486430102296889712670),(1654,8375664084311025746090),(1659,8486430115490425069607),(1663,15704998003),(1664,1035883993079472151),(1666,8485749997727039873047),(1669,1035927977906790439),(1671,12322780866295170981919),(1677,1072111387911702669827462397966),(1678,8043744286519219970071),(1679,127008761110703),(1687,113643491624268673533354039),(1689,927841584031473721),(1696,981870487184056384),(1697,12483190848),(1702,128656686399566),(1704,13872987473606244515896),(1706,15704998008),(1707,128655343992862),(1708,7600896314764337471503),(1709,15705260152),(1711,128658297274470),(1712,128655344189494),(1717,14631256088),(1721,102261091672122),(1723,126451958227008),(1724,1585380325042389024),(1727,8670987648569691291822),(1731,128658297012326),(1735,1040449725315760209),(1737,29319698108436786014584863),(1738,1657384043480096815),(1740,119860593377358),(1742,3837359664877107675153),(1747,100616052662417),(1749,9664077871),(1751,1884256),(1752,1058466322848006215),(1754,102264246001680),(1759,15704997912),(1760,119859250855952),(1762,117660227149882),(1764,1058466322848464911),(1765,12483231859),(1769,15704997984),(1771,1612398076126617698),(1773,1932097572630626336),(1781,14631256128),(1788,113262180851790),(1790,120410617389210),(1792,981886983952146465),(1805,927808049665204302),(1809,113810125045910),(1810,118211392823450),(1812,837755296960430113),(1813,1491001),(1815,128657491476510),(1820,15704342561),(1821,927808048926826553),(1824,981897974974726225),(1827,10604478497),(1828,1441251940679155744),(1829,16926990787607296603275286),(1833,927828391167139870),(1838,12482723873),(1841,113647623771502378138214455),(1842,11806704430571753766944),(1843,1058467422225785007),(1849,15705260096),(1852,1058448728111824942),(1854,10588822942266880737311),(1858,1950076232918024206),(1862,990912328102273183),(1866,101167352111254),(1868,26297162157915291007500302),(1869,100061397123095),(1871,113257818472505),(1872,3837283091039662759968),(1873,96722736381154319414001696),(1874,113261912113209),(1879,96722736381093845670412320),(1880,86744892106313027725754400),(1882,2398324453402820730905),(1884,1585320401054588960),(1886,127007485976746),(1892,13208904651217364893760),(1898,1360122824748253222),(1901,1072087206259336866963938205728),(1903,1000285777286429109445917474850),(1906,2914878330060635635743),(1907,19647221496225198569111566),(1908,1288112508703596570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c2045c9f31045 0xa342da40a58636 0x1f440a8876481cf 0x5461ea85bc8297) (w 0x22212bc0ab0531 0x1ae2044c48311c2 0xc3475c827106b2 0x9be31f86930616)) (q (w 0xa4a0fcc1f91789 0xccc55343558316 0xd5e11d82370a0e 0xed41a6831b03f5) (w 0x38e09680e308ee 0x4b6144827f0515 0x720fdc22d006d 0x52c3ed422d8676))) (q (q (w 0x88c0e1838e8297 0x380412841c38442 0x9fe518801c8443 0x582145c05f006d) (w 0xcee09e87a91616 0x11321a6c1671615 0x4e2119c44b0466 0x33209cc067001a)) (q (w 0x94c349436f8156 0xed63188294871f 0xd6c1c983110f7d 0x27442c280a1013e) (w 0x34406984bb096e 0x24bc2f1891b0dba 0x8412582950c5e 0x27e23382b9007a)))) (q (q (q (w 0xda050c1d7006d 0x92c22e40d398a2 0x75e0c88aa10532 0x1fc2188cb63006d) (w 0xbb418541018202 0x7960f2803686b7 0x4a4167810501d5 0x1b9c20583bf14be)) (q (w 0x15ac2c181931876 0xb0418b83e902a6 0x1fc34b40b38166 0x54e1da868681d7) (w 0xda0c9c1cd006d 0x222c0e643179cca 0xda1c9c0371d46 0x73418840198032))) (q (q (w 0x1a041f28438839b 0x6d2188c8ad1246 0x6d62f185c50c7e 0x8521dac8bd1069) (w 0x2f121f2c16f02da 0x8fc19844178386 0x56e05e815a8663 0xc2c184823d0a8d)) (q (w 0x106649f846c8617 0x108664183871045 0x105a213ce7d1711 0xc520fcc1a703f2) (w 0xc392441788be 0x2f4066802a8857 0xbb476f44338156 0xc6c1518235141e))))) (q (q (q (q (w 0x113c2418dc4846b 0xf541378544886f 0x11061468d1e84df 0x46423c84750dd9) (w 0x25e422080371ab2 0x1f743c187db07aa 0xda08cc5930242 0x4646cc445d8882)) (q (w 0x1176772845c8233 0x46440a87d912f2 0x320c0718eb88233 0x17c434b866d024a) (w 0x1f6c1ea843300fe 0x1e0c3f387b706d2 0x4642c9801b0fba 0x492071cd990036))) (q (q (w 0x190c2f8829f059e 0x1f0415a843300fe 0x46407187d91082 0x46608680e38036) (w 0x1fc0248697027d 0xda43ed84370866 0x38c3ee87e70f6e 0x1262c9801b0232)) (q (w 0x49432182cf053d 0xac10b8eb100fe 0xa3421988350382 0x25e442082b50fb2) (w 0x38c08c80490f82 0x882024cdeb0036 0x1c9a024c0490242 0xa0418640e385fe)))) (q (q (q (w 0x46411d80a48233 0x414641869f0c92 0x35c06c82f305e2 0x1e0c08d803f0e8a) (w 0x246c5cb40a58fba 0x28b4082c6470432 0x11c401f8745014a 0xf543f387dd0a1e)) (q (w 0x412052c7d50fb6 0x35c18d410587aa 0x118c19e411981b2 0x105a08dc27514ee) (w 0x1bb453c837508c6 0x46408d80e5009e 0xbc411d8b870b62 0x41414f830d05e6))) (q (q (w 0x1edc1b4803f0e8a 0x143c0248471014a 0xf543f387830fba 0x9ba052c7d50fb6) (w 0x163405240e58d8a 0xdc43398c22814b 0x46611881e706c6 0x1e0c3ee81211ab2)) (q (w 0x3ac5cb411b87aa 0xda409fc02b0866 0xdc220805d0f6e 0x1f9c3ed83d50236) (w 0x176052828d0092 0x17c414f82cf15b5 0xad403f811b8c86 0x1e641ea81188383)))))) (q (q (q (q (q (w 0x117208cc05310b6 0x7ba0f3c05d014a 0x39210cc0d5085a 0x27f2072c63f06b6) (w 0x175c175824d055e 0xd5c11b823b0d6e 0x2224228898d01ca 0x2b6c53b82750be6)) (q (w 0x2a2408c80370432 0x216c3cc87cf07aa 0xf44146850f09be 0x37f414f87428233) (w 0x35406d82cf0c92 0x61453b869f07d2 0x46422b83d51d72 0x12414682850056))) (q (q (w 0x79c142802b02b6 0x174052828d0092 0x1fc08d802a8233 0x1f0c4aa82850866) (w 0x17408c884d08ba 0x176052828d0092 0xac22b80b30e55 0x208c0248471041e)) (q (w 0x176052805d102e 0x172052c3cd0c25 0x2f418840b3821a 0x115c1c3869708f6) (w 0xe0c24881870056 0x46401f80f48233 0x372c2f583830242 0x2ce024805d0166)))) (q (q (q (w 0x2cc1468af71afd 0x350c02ec04900ba 0x6f40c58cac8167 0x1a7c19282d50b8e) (w 0x115c5cb897114f2 0x5f41078c290056 0x12c43fe87d10242 0x2cc02e87eb0fe2)) (q (w 0x18c429781bc8233 0x29dc34f832505a6 0xac22b8b9714e2 0x4643dc82850866) (w 0x12425880b3051a 0x1743f887fd0fa2 0xa345b88d7e80bb 0x12402e83830166))) (q (q (w 0x2ce1fd80e680bb 0x46614f807f0c85 0x17609087a900b9 0x46e26884d3154d) (w 0x35520c3c05d0041 0x69c4de41e780ba 0x10c6ac80370433 0x1f54090821b0b7a)) (q (w 0xdc02182188443 0x16f210cc89f0252 0x7e40218bf307fa 0x14c118836283f3) (w 0x86405581f9006e 0x2e5c01e869f077e 0xf54110802b1b8a 0x1f743c187d50fb6))))) (q (q (q (q (w 0x79c024818700ba 0x86610d8b5083f3 0x6b406a80db037d 0x115c6a6803d07fa) (w 0x6b668f82190056 0x6b401b8ee51a99 0x79c0c3805d0092 0x1ea402e8dd303f2)) (q (w 0x2f40e041ad8242 0x706191802a837f 0x33434b80ab00fd 0x1edc6b981f99d72) (w 0xda41ea813f06d2 0x79c0c387d50f6e 0xb3c08c413f835a 0x33412580ab03b6))) (q (q (w 0x86603a82b5007a 0x86401581bf1ac1 0x79c0c38049027e 0x1746e9805d035a) (w 0x52c2c88778827f 0x174090813f0297 0x6b60b68ed4827f 0xdda0dfc10d027d)) (q (w 0x113c06a8a77079a 0xa5a10cc0ab0906 0x12440c584b70c52 0x8642e483d917d6) (w 0x113c15a8a830156 0x88624180750436 0x9360df805d1ac1 0x24bc29e86dd1a5d)))) (q (q (q (w 0x1a5c54c830d172e 0xf403f824b0c86 0xac12680bd056a 0x6fc09f805d0442) (w 0x374c024818703ce 0x48402e814b00ba 0x12402e81fc8093 0xf541be87248093)) (q (w 0x52e3f0813f8faa 0x8a0c3c0491b96 0x91c02f8703047a 0x3d41b484910942) (w 0xe0c292803f021a 0x48426481871afe 0x17ac2c680490036 0x7dc1ca40238042))) (q (q (w 0xafc1828c850a8a 0x1cdc07ac4fd057a 0x61e16087330e3e 0x4fa011c0231a85) (w 0x16fc45d813f821a 0x1edc1b4842a837f 0x1e0c3ee8097037e 0x1f6c02488bb0fb2)) (q (w 0x6fe1be8d6a812f 0x22ec08683b51c82 0x79e2c980490b7e 0x113c2618dd70895) (w 0x22b418e85850d56 0x18fc32180ab110a 0x169c328829f13fa 0x140401184fd03ce))))))) (q (q (q (q (q (q (w 0xb4c02485bf1176 0x79e2c9878d059e 0x169c68e865113f9 0x85c72080ae83ef) (w 0x43418f83b5042f 0x1e340f3802b03ee 0x25c2c982d3059e 0x8c02481210b7e)) (q (w 0x143c00285fe812f 0x35c0628285098e 0xc8c6fe874501b2 0x1e0c06a84710436) (w 0xf5455e897081af 0xcb43ed81e788ae 0xac3f0810d0faa 0x8c04b87e701ae))) (q (q (w 0x37f43a241f78092 0x56437383e9056e 0x1f6c05e84571a5e 0x7dc3db836909fa) (w 0x1f9c3f080d70056 0x35404b80230092 0x566062832281af 0xac42685b30a6d)) (q (w 0x12a46fe83d907d2 0x354431875d1046 0x79a0fbc10d01b6 0x4844c58c1d065a) (w 0xf5409181848443 0x38ec543412392de 0xdc4091881d09fa 0x12a46fe848d07d2)))) (q (q (q (w 0x56404c802b0442 0x7cc395412381aa 0x48c6d74159806e 0x12408682cf03ee) (w 0x48e06b80970046 0x27f405580bd0381 0x1cf20c2c94b0e86 0x2e5a0e0c7cf15f2)) (q (w 0x1924349829f10f6 0x115c2368687127e 0x32e415a8a8683e7 0x115c0f983830f96) (w 0x56c22387c283ef 0xfa401581c103ee 0x12a46fe848d07b2 0xb4c1678123030a))) (q (q (w 0x25c06b859101b6 0x8c024812101aa 0x36bc09f87e0812f 0x42400140d78fce) (w 0x1e0c3ee87251ae6 0xf7c2e940038fce 0x1edc00187d88213 0x25c06b83690fb6)) (q (w 0x113c53c40038092 0x70a06bc0431192 0x6945d382a9043e 0x11411a4123818a) (w 0x3a540d281c2808b 0x4fc10f82aa827f 0x63401b413f834a 0xf5406b813e830b))))) (q (q (q (q (w 0x3b9401b8daf018a 0x36ba06bc10d1b32 0x366406b802b042e 0x164c3c685bf021a) (w 0xfbc16581da81af 0x27d4328826d031b 0x12400180d70b26 0x9fa001c0970046)) (q (w 0x9dc1c0851d02ba 0x131c013822f05d2 0xa142e18a31053e 0x1f6a06bc21b00ea) (w 0x8bc192837105b6 0x170c518844d089e 0x4343ea821b018a 0x130c32c860082bb))) (q (q (w 0x17c450f817f0a2e 0x24f20bfc1270dde 0x17fc0028dc50172 0x70601587830a1e) (w 0x76e5ca851305b5 0x7043f18daf0132 0xcb427e817f009e 0x1f843ea815d0056)) (q (w 0x13e08684710fce 0xfc2091c0910245 0xdc7728ee70812 0x57608681210246) (w 0x218c60a83d51b5d 0x5fe09385f30cde 0x1a4c6d780991d71 0xac0bf81c19112)))) (q (q (q (w 0x3ac20bfc12702ba 0x208c6d780991c76 0x5fe086812702fe 0x218c196867d0e79) (w 0x704774813e83ef 0x14c01b8daf03ee 0x38ec10041c18086 0x36bc09f80990156)) (q (w 0x13f40ac810d1046 0x10c0e08823103a 0x4340ae802b02fe 0x8c04b8049009e) (w 0x7c43ae404f8006 0x5660a8884c827f 0x2ac0c681510fb5 0x18fc0ac82b501ae))) (q (q (w 0x86c09081271112 0x113c2b2415980ea 0xdb4092415d9d72 0x21340ae869f077e) (w 0x6340ae87da82ff 0x18fc34980d70156 0x35e03a82b50242 0x113411780170b99)) (q (w 0x222409280ab1462 0x14c01b817f01ae 0x1d414281590086 0x28440c640d78436) (w 0x25c02787e70f9e 0x70622b8eb882b3 0x222434981591b5e 0x35c015815b024a)))))) (q (q (q (q (q (w 0xc02780970092 0x12a409f40d78046 0x4fe3cc885b0922 0xdc0328db11d31) (w 0x56647b83e91dce 0x56421e80431b61 0x21320acc8f707d2 0x17c43408159027e)) (q (w 0x5ec01580bd15b6 0x4fe3f387cf1046 0xad43ea815f0319 0x6320afc07502f6) (w 0x1ef43ea8ea502b6 0x9e45c3415b8046 0x189c6a8829f061a 0x1f743c187b706d2))) (q (q (w 0x222431f85f1115a 0x12441c387c283e3 0x1a4c2f8868102b2 0x6320acc1251112) (w 0x4940f88159056a 0x143c23880230092 0x2e5c1e68b8282b3 0x1c0407483f8831b)) (q (w 0x49c02180450102 0x63434f8649077e 0x1edc3e287810f86 0x56c0ac80bd0172) (w 0x35c09f815f0056 0x8c001804f012e 0x2a3c01540458242 0xa1406bc24b056a)))) (q (q (q (w 0x131c6aa803d1ac2 0x25c001804f008a 0xda001c0230092 0x354573404580ae) (w 0xc6f5404f824a 0xac61f81e680af 0x86c6fe40978fd6 0x35406d8747012e)) (q (w 0xc9476440978fa2 0x2ac142844d097a 0x221401b81250246 0x1a7c3498c29077e) (w 0x48410d815d02a2 0x1fac0118057012e 0x25e00187fd0092 0xaa06dc457015d))) (q (q (w 0x1fac25880db012e 0x1ff43e887850046 0xc3f880490fee 0x25e0d980e88093) (w 0x11c1f483bb0f71 0x1e2c30e88f70056 0x354192809707f2 0xe0c1ae89df0102)) (q (w 0x8c02481b30242 0xc0fe80570006 0x17c5e840038736 0xf0c1e3832515c6) (w 0x171c1f283628047 0xac411d830c808f 0x15e0d58cdc8093 0x112422583f70459))))) (q (q (q (q (w 0x13e43c804e80bf 0xc9c34f80431d09 0xf642488425096e 0x2ac241844f0432) (w 0x13a04bc21b1506 0x13e1c1818d08ae 0xf2a09fce1b1045 0x12446ed415996aa)) (q (w 0xf8c1fd822e82b7 0x1a4c442802307f2 0x72011c383031a 0x90a074c07d01d2) (w 0xd4a0afc3e90922 0x64414c829704d6 0x18c409281290052 0x267417f4029877e))) (q (q (w 0x22c09f89e883cf 0x16120f8c81d1046 0x19c25341f78572 0x138209cc3830272) (w 0xf54641832d0236 0xa1208dc45508a2 0xaa100c15d0df2 0xfd208dc15d0236)) (q (w 0x10340688295011a 0x1a1c3188290811b 0x19c08a8a2881a3 0x120c44c41158706) (w 0x28a401b4217889e 0x2d412989b28433 0x26ca045c72b0116 0x218c15c80b5011a)))) (q (q (q (w 0x5cc05784650e6e 0x24fc44288ad03e2 0x1a4c34b85e50c62 0xac3b084bb0d3e) (w 0x1c940fb87e6811b 0x2c24232872a82e7 0x7660ec803683e3 0xda0eec1dd006d)) (q (w 0x19401b41a5834a 0x6a60d4803680cb 0xda0cdc19b006d 0x87401b406180c2) (w 0x876111803683ef 0xda0d3c1a7006d 0x19c01b405b80b6 0x886120803680cf))) (q (q (w 0x912111c23f006d 0x290401b422d8416 0x8ee4b28036846b 0x2db211fc7a3006d) (w 0x6dc01b42418416 0x90e5dc8036836f 0xda122cba1006d 0x30c401b424d98fa)) (q (w 0x9ae5c0803684a7 0xda067c0cf006d 0x32c401b426d92ce 0x1a6105806884df) (w 0xda13acb73006d 0x33b401b4277890a 0xa4668f803684ff 0x35fa158caef006d)))))))) (q (q (q (q (q (q (q (w 0xd9401b42b78416 0xafe73380368573 0xda0d0c1a1006d 0x26c01b42c1960a) (w 0xb3e62780368137 0xda169c919006d 0x32fc01b41eb83d6 0x4be097803685ab)) (q (w 0xda16dcebd006d 0x11f401b42eb93de 0xbe617c803685e3 0xda182cc7b006d) (w 0x66401b431b8716 0xc762f680368333 0xda18fc4f1006d 0x165401b43279356))) (q (q (w 0xd5e62d803686a7 0xda085c10b006d 0x1dc01b40fb81f6 0x12e025803680ef) (w 0xda07cc0f9006d 0x21c01b416382c6 0x6760ce8036810f 0xda08bc117006d)) (q (w 0x29c01b41c38386 0x48e0918036814f 0x108a09cc139006d 0x56401b420b8416) (w 0xcc6198803682b3 0xaa01bc115006d 0x2bac20941158676 0x1c94114817305fe)))) (q (q (q (w 0x1dfc07442298fce 0x246c0c6887f00b2 0x5ec0158d2f0dca 0x1ddc27e87670ee2) (w 0xc3be86071186 0x24c205842881d3 0x246c75c84b5022a 0x1b74372896d127e)) (q (w 0x1db2049c4fd0b0a 0x24c22784570aca 0x1dac72988c30b26 0x1d7c3b2860701d2) (w 0xd7c3bb877d0ee2 0xc9a074c28f0006 0x8d409c807b002e 0xe0c15b80370432))) (q (q (w 0x19ea01bc4c91516 0x6a03dc18b044a 0xa7201bc0e9006e 0x1f843ea803f087e) (w 0x372c01b858d0fb6 0x5ec011802a806f 0x35cc46981728047 0x5ce3ed834d18b2)) (q (w 0x19ec0b380090105 0x2e5c1128c59079a 0x192448d830d096e 0x7fc69786e70dca) (w 0x1c0c01181730056 0x1f443ed80370212 0x1f9c27e828f06d2 0x397407480670fc2))))) (q (q (q (q (w 0x1cc31986428013 0x13f414783690fa2 0x1512041c1910fce 0xc944c683c9079a) (w 0x34bc4d788e30dc6 0xcec08a816503fe 0x240c882310106 0x1f9c3e8836909fa)) (q (w 0xc14787db0fc2 0x37aa004c3b3006e 0x115c6ce416585f2 0x5ec01187ed0e0a) (w 0x1c9a011c4fd1bd6 0x64401181151376 0x1ff43f884fd02ca 0x8e07480370fee))) (q (q (w 0x1a4c11783250889 0xe0c0c6807d13be 0x2c4c14a416588ae 0x1b9c3a7863102ce) (w 0x34bc17782cb1b82 0xad427e8a870212 0x5942df84570b26 0x8c00481b70056)) (q (w 0x59e6d780e900ce 0x59c09e813909d5 0x13f4319413981d2 0xa3c0bd89970b7e) (w 0x115c56085be82cf 0x246c0b3802b031a 0xad403986430c8e 0x8c00480370b26)))) (q (q (q (w 0x29412841678272 0x225c118892d163a 0xad414781671812 0xc1a052c1390046) (w 0x139417786b50c92 0xadc5fe84bd0ea2 0x225c11882510706 0x29423588471812)) (q (w 0x3a414782b50272 0x16a2052c0230012 0x91c1f383670606 0x5c1fd867b07f2) (w 0x564013822f03b2 0x1f404089df17fa 0xdc03388bb0706 0x25aa013c0a501d2))) (q (q (w 0x13a417783251b92 0x1ad45fe84bd0eba 0x22ec76d8383056e 0x9c685846b0462) (w 0x8c052884d10c6 0x26074828f0012 0x1fc43f584150e4d 0xbbc00540238fee)) (q (w 0x77c1ab8a8701de 0x1ec18640278436 0xb2c324863111d6 0x115c6978a870dce) (w 0x18415a80270056 0x1c4452402789fa 0x86c0ae8a250d3e 0xa3c01b8071811a)))))) (q (q (q (q (q (w 0x2440e83d50b26 0xad40a5802700c2 0x3a400480370046 0x16fc3d28d6a804f) (w 0x8c15a80271b32 0x174c38740238012 0x1d840f3402782f2 0x1ee19688270e62)) (q (w 0x552011c0231b5d 0x4f46f581b3152a 0x205c44b807a8103 0xad4235884700f7) (w 0x8c19d81150102 0x8e0748009006e 0xf543fe806100e1 0x164c45d884d1046))) (q (q (w 0xa3c07480370012 0x1ff44e380230fce 0x1ff4426846b0046 0x36c3f640238046) (w 0x13f40c88deb0402 0x1fdc3f884b10fd6 0x1c614787d10f0a 0x20c0fa82d1021d)) (q (w 0x18fc45f82310322 0x5740a0408180e6 0x20440e85bf07aa 0xdc03986471236) (w 0x1c415a80230012 0x2360118009006e 0xad40468081108d 0x8c004803700e2)))) (q (q (q (w 0x89c002866280e3 0x2ea431886710d1e 0x164c01686b50d66 0x64461380dd1306) (w 0x12c43f58c3f09fa 0x1f443c287f70fe2 0xcec08a846b000b 0x143c004802300e2)) (q (w 0x114c22d8312805b 0x238c05d80511752 0xcb41e284e71946 0x302440b88970462) (w 0xb43c78843108e 0xcec08a8005056a 0x24287828f00e2 0x46c75c40058046))) (q (q (w 0x3b6c339869f0d9e 0x1f9c28788bb0b26 0x1ff411888631046 0x143fe884d08d6) (w 0x1601b80090046 0x221414b837913a9 0x38a004c191125e 0xfc7144023987e)) (q (w 0x57a01bc58d005b 0xd74505848d0086 0x2b6c06a80518706 0xc244998a9880e3) (w 0x2960fd8004811b 0x89411e81a11b69 0x162c3a28105061a 0x1f441b487d5007e))))) (q (q (q (q (w 0x143c3ee87db0fce 0x14052828f0b1a 0x29401687d0814b 0x363c015402d8b1a) (w 0x10dc0c683830976 0x143c3ed81050faa 0x191c48d87e70fba 0x6c01f858b0e8a)) (q (w 0xa3c3e8836900e6 0xdc2c68005005a 0x110c5d9402d9a86 0x2ac0738d730e4a) (w 0xb4146828f019a 0x79201bc7e7000a 0x1401680a5851a 0x22b457a8d2e8177))) (q (q (w 0x1cc01b86430056 0xa3c3e883690fb6 0x14016828d0176 0xa3415b8dea806f) (w 0x2d14125835481bb 0x15ac318801d04be 0x235c34f80b31512 0x1fac2588eb91bd6)) (q (w 0x1fc422b828d01ba 0xb405d820f0056 0xa3c715828f000a 0xb2c1688be881bb) (w 0x62c071c231021e 0x2cc544801d168a 0xb405d828d01cf 0xad401b828f000a)))) (q (q (q (w 0x398c31c40e981ba 0x38c321818b115a 0xad4074825100e6 0x2ec107802b01ba) (w 0xde01b8005005a 0x1f9c14780e71175 0x2ec002802d051a 0x41c10940dd8ffa)) (q (w 0x24bc0c581d3044e 0x740728b45117e 0x82c0598a891d4a 0x213411880dd1176) (w 0x1f9c3fe879910b6 0x83c01584df006e 0x1401680bb051a 0x2dd41c84037851e))) (q (q (w 0x4c243813281bb 0x2d1414685b50482 0x2cc54481b3003a 0x2ec09e805d0072) (w 0xb41478005051a 0x72009cdeb006e 0x9441c080b3067e 0x5243b08bb30482)) (q (w 0xa3408a846b029a 0x1401b833b0176 0x16009802d051e 0x4c002846b1099) (w 0x14b413e4005806e 0x760b781ac8027 0x33fa016c2310af1 0x18c41504037800a))))))) (q (q (q (q (q (q (w 0x34bc02d86e70c92 0xa14084802b0e06 0xdc6c384c709fa 0x1f8c2808d550fa2) (w 0xda4002803d0496 0x16e0018765051e 0x24fc45682290055 0x18fc32180cd125e)) (q (w 0x1f4408c83090156 0xa3c1b480051aaa 0x2ce06080cc80bb 0x8dc37540bb806e) (w 0x18c4024830d032a 0x235c34f82790c92 0x7ec3ea81131d72 0x137c02e80bb1b8a))) (q (q (w 0xc1b4876500b6 0x1f6c01e8d550496 0x143ee8783051e 0xaa02dc0370fa2) (w 0x190c05d807f0a16 0x20c3b280730fc2 0xa3c00187e706d2 0xdc3e8805b000a)) (q (w 0x3bc08b405b9cba 0x1c5454382ef0692 0xa14040810905ba 0x355c15a8cb91c72) (w 0x374c2c889791b0e 0xa3c26381fd1aaa 0xc01b805b000a 0x98c0c1872080bb)))) (q (q (q (w 0x3bc5fe81170762 0x2be46df40818952 0x1644040875905de 0xac01e824b00b6) (w 0x140fe89790176 0x142c03f4081851e 0xac040802d0c86 0x355c15a8e390176)) (q (w 0x1740fe8d550b22 0x16c002828f0006 0xc3034005806e 0xde086801e805b) (w 0xc002810d0ec5 0x7a01bc005006e 0x1423d405b800a 0x211c3b0822a80bb))) (q (q (w 0x18c06081888103 0x264057802a80c7 0xf543bb88c30246 0x1d7c3b587710072) (w 0xc3be87630eca 0x20e0168037000a 0x2ee1098b290771 0x2e42071c0030ecd)) (q (w 0x1df427e88c30132 0x1ddc01b876b07aa 0xc3b880390462 0xb6041802d01c6) (w 0xe01680031aad 0x37e406585570fc1 0xdc6e5858d0b72 0xc02e80a70056))))) (q (q (q (q (w 0x16e02d8002805b 0x3ae2016c02d0bd5 0x1a7c36780730afa 0x44c3a28d1b020a) (w 0x16246fc80070fba 0x372c2c6803f0b16 0xdc0168d430462 0xfe02d80030186)) (q (w 0x37e202ecd1b0695 0xa041c44083806e 0xb4041858d0b72 0xb62f58d43007e) (w 0x9bc155821f0385 0xc0d280bf00c2 0x27d201fc02d00b6 0x288a02dc00500ea))) (q (q (w 0x26410d8093055a 0x1e143e88deb0b26 0x1ff43fb80370fd6 0x20e06180370962) (w 0xab404cc3890811 0x86c2e18a23089e 0xf540df40a78186 0xdc6cc85bf1176)) (q (w 0xb402d8083014e 0x20e01b803f0006 0x12c43fb80db0ff9 0xdc3e887850fd6) (w 0x1f8427e81ca814f 0x1e6206dc7e703fe 0x1d8405781cb09fa 0x61c35e40af87aa)))) (q (q (q (w 0x1a641c48649131a 0x50422b85910d3e 0xf5406d80af10c6 0xfc01680a70812) (w 0x20e041802b006e 0xc02d80c30199 0x2d7a02dc083005a 0x20c0fe80a7851a)) (q (w 0xc00287b9005a 0x62c1668ed4815f 0x22fc32486390d7a 0x231c34f84fb1ac2) (w 0x25443e78eb90396 0x143db87bd10f6 0x16c0418037005a 0x33601f80af0462))) (q (q (w 0xb405380371a99 0xa341de40378006 0xbb416685f6814f 0x171c35e801d04e2) (w 0xa0434f84d10c92 0x16cc1c48eb90396 0x14066803707aa 0x16c015808309be)) (q (w 0x7601f80af0462 0x746e940379b5e 0x1405387c2807f 0x1f0c01b803f017e) (w 0xc016801d000a 0xa00ec7a90007 0x4f46d3402d82c2 0x140018351003a)))))) (q (q (q (q (q (w 0x369c0b04003805a 0xb240014005827a 0xefc00383a4803b 0x118c3678c3f067a) (w 0x2e5455388fb149a 0x35dc3f587f30f0a 0x1ff43f88e470e8e 0x267c1b883830ece)) (q (w 0x13240f5852b0a5a 0x602016c00303ba 0x13944ef88850962 0x130c0c58017044a) (w 0x194c27e821d083e 0x1ff43f887f70366 0x77428784710bfe 0xb6016801d0006))) (q (q (w 0x14fc2b7856d0535 0x22b44c68ccd0a42 0x3abc27e86430c8a 0x208c3c48819102e) (w 0x13240f5852d1a66 0x1c61140378006 0x1b14196896d0056 0xfe27e8aa711f6)) (q (w 0xedc666856d0759 0x22244b688ad074a 0xac31f8643000e 0x1d444aa83931d5e) (w 0x1f0c3b888430f1e 0xfe0018e47007e 0x1b3c41983bf0325 0x8940a88543000e)))) (q (q (q (w 0x2134129848707aa 0xfc3e780fb0efa 0x14ac1b88383006e 0x267c72381eb0a5a) (w 0xc01681dd0992 0xfe0828eae806f 0x211c02dc757056a 0x1f24431884f103a)) (q (w 0x267c1c18e47006e 0x143c23884c90a56 0xde001802d03ba 0x7741c1806502b1) (w 0x9dc40940838006 0x3a943de876b0726 0xaa041c0030106 0xc94196844f0a72))) (q (q (w 0x29e27e8ac9172a 0x1d415a803f0015 0xfe001850f08e2 0xac22b832d1539) (w 0x134c11d8371007e 0xc05383d50a5a 0xcb40648192807f 0x8740bf818b0056)) (q (w 0x3ec3be804b01aa 0x7744cf803f0f9e 0x213c02d403f8006 0x36bc01f87c910c6) (w 0x391c32984c30106 0x143c238899f0bfe 0xc01b802d03ba 0xab41904037803a))))) (q (q (q (q (w 0x1b3c3248eaf06a6 0x7ac29682cf190a 0x241a01fc0030992 0xfc423881d07aa) (w 0x10c03b82251c8e 0x7dc4cf83710706 0x694295852d019e 0xb40ee84c903d6)) (q (w 0x11ba016c003006e 0xb42bd819904c2 0xb600181dd006e 0x12a46fe8b4916f5) (w 0x3c417e842f06f6 0x97400140378006 0x12e17b8002807f 0xa02dc1dd0005))) (q (q (w 0x3cc001408381e2 0x2be16f8002814f 0xa064c0ed0005 0xb9400140cd85c2) (w 0x38e171800281b7 0xa072c2fd0005 0x740ea40e785ce 0x3b6130800281d3)) (q (w 0xa050c0a10005 0xbec00140ef85b2 0x3ce286800281e3 0xa082c01d0c4d) (w 0x8fc00141078476 0x45613580028227 0xa067c0cf0005 0x267c00140d381a6)))) (q (q (q (w 0x46612c8002822f 0xa08dc2f50005 0xfac00141238af6 0x4e613f80028267) (w 0xa0a4cbe30005 0xae4001414b8576 0x56615f8002829b 0xa0aec6350005)) (q (w 0x26c001415f8582 0x5864e580028137 0xa0b3ce8d0005 0xb54001417383d6) (w 0x60673c800282ff 0xa0c1ceaf0005 0xc04001412f825e 0x6261bd8002830f))) (q (q (w 0xa0cac51b0005 0xbac00141a18c6e 0x6de1438002834b 0xa0dfc63b0005) (w 0x7427140ad815a 0x72e1ff80028387 0xa0e9c5c10005 0xc6c00141d58ace)) (q (w 0x6660cc800283b3 0xa0eec31f0005 0x38400141e78a32 0x7ae1a9800281c3) (w 0xa085c10b0005 0x263c00140fb81f6 0x1de03b800283fb 0xa0ffc4350005))))))))) (q (q (q (q (q (q (q (q (w 0x2ef400140f981f2 0x47608e80028403 0xa043c0870005 0x4001420b8506) (w 0x8664b080028003 0xa10fc42f0005 0x64c00140198032 0x81610280028327)) (q (w 0xa113c9170005 0x740144003839a 0xa62fc814e803b 0x820e6c1fd01a6) (w 0x12fc2d44229805a 0x12a44958dfd1836 0x62604180e50312 0x27604e859907b1))) (q (q (w 0x7140f7833903c1 0xbc40cd892b013a 0xf40a780af00ca 0x8a401684c703a6) (w 0x2bc103409d8142 0x106434941c58492 0x208a0f0cb9708ae 0x78443182d70b4a)) (q (w 0x88418241ef82f2 0x1f3c0f7877c8457 0x36bc115817903c2 0x53c057899507d2) (w 0xac05081d3007a 0x131c114809d038a 0x31c2b2409d805a 0x29dc1d440c78a62)))) (q (q (q (w 0x3546d78761095e 0xf24069814b079a 0xac403280170052 0xb426380c703a6) (w 0x872063c09d0452 0x8a410d8091144a 0x2c641dd414b813a 0x1244431832d07c2)) (q (w 0x19bc34984210382 0x2a3c2f988891d4a 0xcb40ed41c195b6 0x1ef43e5895109fa) (w 0x71601587cf0f92 0x394c1af84570125 0x1d7c3b587770efa 0x12c461f8a9c8127))) (q (q (w 0x2b9c22383710fd6 0x3ec06d845705d2 0x24c0e080bd01aa 0xf41258471038a) (w 0x35406d40938056 0x2f422385d105d2 0x1dc442687f112aa 0xf412580930f86)) (q (w 0x8a4016814b0056 0x45a049c0c7013a 0x1ea4049409d8312 0x38403284048127) (w 0x84076803c818f 0xb6016809301c3 0x1df443185771045 0xac236895108ae))))) (q (q (q (q (w 0x52e02d80208127 0x1b9a0c4c02d0035 0x66c05e8d2f033a 0x53c15a802b09fa) (w 0x39cc71780951abe 0x16c05081d30376 0x5320cec05b1ab6 0x391c43f80e50456)) (q (w 0x16c0ce83ae8383 0x6760c481c1005a 0xac4078819b029d 0x66e0ce81fd01b6) (w 0x77c0bc895d0615 0x4541fe80450366 0xaa0e0c2e90032 0x38bc04a82b5011a))) (q (q (w 0x66c0e081bb1ce6 0x39c12582e901f6 0x36c01680e51c8e 0x9a046c189033a) (w 0x255444b87f1049a 0x3c4723814f011a 0x6740fe80db01ca 0x2bc01e40278336)) (q (w 0x3ee013805b011b 0x66e15880650bcd 0x4940558185095d 0x39407b412581aa) (w 0x231c08140f7819a 0x5c11283c9079a 0x2634158825300ca 0x5e07c85f31112)))) (q (q (q (w 0x3dc014c03f0051 0x42437e828b0662 0x1ddc1af876709fa 0x3ec07c8017024a) (w 0x66c01680270036 0x33200bc0fb005a 0x39414583310052 0x66a014ce4710fe)) (q (w 0x5c00d8029005a 0x33200bc02d01f6 0x604512819507fa 0x64c021802b019e) (w 0x1faa014c05b024e 0x39414f8d411906 0x5641c2406585d2 0x148429681070b52))) (q (q (w 0x5fc0668225071a 0x263431f869300ca 0x35401485f31112 0x332032c11500b6) (w 0xcc40ca8b3d007e 0x16c021825b0302 0x49c23a862481ef 0x1f043de80f70dda)) (q (w 0x45406a806510f6 0x2c74112817e80cb 0x394c1af876709fa 0xeaa032c0650eee) (w 0x12ec05e83590926 0x92c14c84e50972 0x305c4918a1f0d26 0x17c44448935019a)))))) (q (q (q (q (q (w 0xf540c58195044a 0x33c0c081a50052 0x1f3c3fe88231082 0x216c3be807710c6) (w 0x12f402d80d500ca 0x5c013802d022a 0x25406b40178312 0xf473981bb1c5e)) (q (w 0x35401680171ab6 0x5e6d787a9004e 0x9e18a8329061d 0x92c158892f0c99) (w 0xad418b80cd0c7e 0x132406381148053 0x452032c017005a 0x66409183b3032a))) (q (q (w 0xb402d8065030e 0x5c016806f002e 0x5cc2cf815e802f 0x5c2648021014e) (w 0x18400c402d8036 0x82411083a68033 0x3420e803f029e 0x19c169826d01a6)) (q (w 0xb40538019098e 0x21c3b04065802e 0x7c4055815280df 0xfa403082191c56) (w 0x64043802b132a 0x1940e2824b014e 0x29c00c806f007a 0x1ea00cc017010e)))) (q (q (q (w 0x1f0c423884d12aa 0x21c01580650032 0x18409b4019802e 0x5c0538019027a) (w 0x19615a81828033 0x76413a83cd0205 0x19244c6806500ce 0x21c45b869f0d32)) (q (w 0x3e41298225003e 0xf3402d81eb13ae 0x5c03381d904ea 0x52401487f080cb) (w 0x19c07c85f900ca 0xa602d8017003e 0x14d434483a10b51 0x33401f838d198e))) (q (q (w 0x4540308181032a 0x5c02d82530052 0x1002014c019005a 0x5413684c7015e) (w 0xa418e8243010e 0x19600b802d0032 0xcb425681c305fd 0x6ec63f8d5f1ab6)) (q (w 0x6401680870056 0x6600b802900ca 0x4f4014c20102a9 0x6600b8019005b) (w 0x5e00c81dd002d 0x66050822b029d 0xf2011c0230ff9 0x88c08c40658136))))) (q (q (q (q (w 0x29c00d40678442 0x1ee1138e4680df 0x3fc1a380df0411 0x2e5c15a80ea810f) (w 0x356c73981bb017a 0xac0bc83af1c5e 0x2654043887f002e 0x7ec0f2801907fa)) (q (w 0x3bc0a5803f029a 0x66032801700b6 0x3c406d4087837e 0x4406f409b8032) (w 0x26c0a781cd048a 0x5c0438065007e 0x6602d808d0032 0x1612032c01705b6))) (q (q (w 0x38ac25787611756 0x13ec37f88c902f2 0x1dc022801109ee 0x6a4129821d0086) (w 0x19600b801900ca 0x6a410e804510fd 0x6600c801700ca 0x36c10181391951)) (q (w 0xd3c067805b03ee 0x5c00c81a70522 0x13dc27d8b1c808b 0x44156887f02f2) (w 0xac4022812f0552 0x7dc085822500ce 0x5f41a7805b019e 0x5c00c8291034e)))) (q (q (q (w 0x4414680e08023 0x4600b80190522 0x4ec089801501bd 0x2840a7806103ca) (w 0x5c0b18011002e 0x2940e940158022 0x4400b80150416 0x2940468162802b)) (q (w 0x4400b80150416 0x5611889b88023 0xfc461481f31045 0x1d9c05e8b890006) (w 0x1a1c32483bf0d7a 0x1ef2001c02b0126 0xc3e489510a6e 0x5408040038056))) (q (q (w 0xe0c1f48003000e 0x16846d785250916 0x74417484c90b3e 0xe00880ef00f6) (w 0xe001826501c5 0x30fc3b380a90f71 0x6a00ac02b1852 0x4c2001c0210006)) (q (w 0x8c476a821103ea 0x6441e08726802f 0x24b200cc0110f72 0x8c413382b51492) (w 0x3ad439540458022 0xc13280e680b7 0xee40a28d0e8007 0xe742258667064a))))))) (q (q (q (q (q (q (w 0x22a431f80ab005e 0x1861188073130a 0x24b2032caa30e39 0x22144ea40679916) (w 0x1cc087863f0aa6 0x33ac64580778322 0xa4a03dc0070056 0x1f3a043c24f055e)) (q (w 0x2363e2878101ea 0x1fda049c0b707a5 0x207204dc863008a 0x44021805306ba) (w 0xc3204dc7770136 0x2c431f8727138a 0x6441098989117e 0x16c3f540a18022))) (q (q (w 0x284021805306ba 0x440c880210036 0x18fc032876680b7 0x440c88213117e) (w 0x1d9c1af80768143 0x1c1ae802b19d6 0x4402d80a10086 0x16e00d80210136)) (q (w 0xfe452a83610055 0x123425087f100a2 0x284400c40518706 0x36ac02887eb0033) (w 0x4404d82310022 0x44402d801b0042 0x63a028c01100b6 0x1d0c04780d905e6)))) (q (q (q (w 0x87c48289b90656 0x1f145eb838303a2 0x151443d87c280b7 0x24b203bc7cf09fa) (w 0x1dc02d896b011a 0x1f1413480470d9e 0x10c1ae8b2680b7 0x16c3dc40778022)) (q (w 0x1624010801b0022 0x1f243b1807706fe 0x132400d802100a2 0x391a028c0110006) (w 0xc0258157023a 0x10f2001c051027a 0xe0c4cd404b83ae 0x1440c8814080a3))) (q (q (w 0x18643498059042a 0x24142f988891b56 0xf340e880d5024e 0x1460088bd71706) (w 0x1f4015832507ad 0x144021800713be 0x6c06a84c90706 0xbcc009852680a3)) (q (w 0x8c40e88045055e 0x1d5c00b80730d7a 0x18644c680110fee 0x4e444863f0be6) (w 0x84c2aa82310029 0x5c400981910256 0x6c02880830022 0x17cc30c80bd0992))))) (q (q (q (q (w 0xc06a802b15b6 0x21c049832e802b 0x1e2435e82310092 0x14c6148cf71032) (w 0x248c30c863f002a 0x2b6c2f885f31112 0x14406a80110056 0x8c400c40158006)) (q (w 0x4c0c88213184a 0x49c2f9861907ca 0x3540088015000e 0xc00d80510106) (w 0x16bc2a140038992 0x7441e6852d03ea 0xe0c5eb8b830a4a 0x1d9c0c880668027))) (q (q (w 0x8c4009807b0022 0xc3bb87670036 0x2b2001c4c90022 0x143c264805b04ca) (w 0x44118801b0f92 0x1f0c0b287ce8027 0x10c0038b270056 0x1d8c00d87b90026)) (q (w 0x1e12001c0110006 0x82009c16f035a 0x113c0bb40038006 0x13dc2218ace802b) (w 0x17c05581c709f6 0x246c321801b002a 0x443b380730c8e 0x12bc01d89fa802f)))) (q (q (q (w 0x5c3b680198e3a 0x22fc10881d100d6 0x1cc496863f0316 0x1d9c118835f0efa) (w 0x5e3b580110006 0x13ec45f896d0175 0x8c40398ea10c7e 0x84460085ac808b)) (q (w 0x18fc32288bf131a 0x2e0c1e680650462 0x4400d80170706 0x1df200bc0210ece) (w 0x1c3b687670032 0x1cc200bc0170022 0x44058804507aa 0x72a00cc0110aea))) (q (q (w 0x6c528806b015e 0x664e38018808b 0x6461282670e55 0x6600180170022) (w 0x2224024c63f00e5 0x14f42cb40519712 0x24e40e3818b09f6 0x17c43fe80111422)) (q (w 0x16609485f30cde 0x17c40e384fb19b9 0x444c4818b0252 0x1645088003002e) (w 0x1ff43f580170822 0x1c9a02cc0030032 0x2e5a01dcc210076 0x284401d405b8962)))))) (q (q (q (q (q (w 0x643fe80590056 0x4fc1884019802e 0xc340158643017a 0x30944118ea5000e) (w 0x5c00c80531852 0x22400d40198022 0xee00c80030042 0x2f400d804f0fe1)) (q (w 0xac00c80210ffa 0x142027c0170076 0xac00b804f138e 0x6a00bc0110076) (w 0x5c01dc0430f5e 0x5e00c80030042 0x17c0558adf1309 0x4400d8231008a))) (q (q (w 0x16c430281968033 0xcac0d882bd03d2 0x1164da89851226 0x18440cb817501d1) (w 0x22a401782a30c12 0xbe118854f125a 0x8c400c8b010089 0x1f143c0814309be)) (q (w 0x443de87cf0f72 0x843b18011164e 0x1f0a00cc0170006 0xd8c00d869f031a) (w 0x1e043b180110462 0x1f3c01087b90f8a 0xc00c84830056 0x6401d80170286)))) (q (q (q (w 0x15a001c0030042 0x6ac0628ab5054e 0x6ba00cc02b002f 0x364c53c837101aa) (w 0x443b083d500a6 0x9c454403b8862 0xf6c1ee8e9f135a 0x1a7c3738421172e)) (q (w 0x1fac3c48819008e 0x208c22b8011184a 0xde01b8116804f 0xca416280b914b5) (w 0x126c1ee831507da 0x115c2108b97093a 0x192474f8072808f 0x9c02680470d3e))) (q (q (w 0x20643c487eb1046 0x2c23880110076 0xab4017400b806e 0x6ac05580b90552) (w 0x21344218231008a 0x205c3c783f10fe2 0x143c14780110016 0x6c001801909be)) (q (w 0x5e00b80028017 0x1df422b85490711 0x1db43b3876b0ee2 0x2e008800b002e) (w 0x1c9c156811b146d 0x5e3fe80c50746 0x23041b5808500d1 0x3540b68061073e))))) (q (q (q (q (w 0x724454892d0a9e 0x33a40b48673055a 0x3140cf8d1b066e 0x4411880370082) (w 0x9e20488168033 0x2b408c80190811 0x36bc54481a1002e 0x143c2c5801b000e)) (q (w 0xc008800b0992 0x6622b80ca802f 0x1fac3fe87f10fda 0x204426402f8fee) (w 0x100c25089b68077 0x1d8401d81510996 0x9c008801b00a6 0x5c005802f0022))) (q (q (w 0xc945fd8eb8802f 0x31468d805d0d3e 0x1e3b38231000e 0x1c3b680190ef9) (w 0x2c3bb80110006 0x1dc400b8e530ed6 0x3652003c021002e 0x1a005c4d109a6)) (q (w 0xe3d48003021a 0x1e711800d09f1 0x22a00bc02d0005 0x190c41187bd115a) (w 0x38ac72483890c7e 0x235a00cc2310b66 0x1d847158b97071e 0x4ec05580c10056)))) (q (q (q (w 0x1ee425887fd0002 0xdc0b540018fe2 0x30410681350043 0x6400040278006) (w 0x2ac2d983108033 0x22fc10880430276 0x1f0c039863f0c86 0xac00c884d12aa)) (q (w 0x40088231004e 0x6c00181bf03a2 0xc0378003000e 0x388c010801a8003) (w 0xc05f8055026a 0x5c001806f0002 0x33dc018872a8003 0x1e196804a8007))) (q (q (w 0x1e9c3e180fd0e45 0x14c03c401794ce 0xf541c481e318aa 0x5200ccdaf0812) (w 0x4140558003073a 0x11c419180750aca 0x24bc00882310002 0x25b448d80130032)) (q (w 0x1cc31f8647117e 0x143c008820f0746 0x4e00087a91c56 0xe240f180531151) (w 0xe8c1188daf0812 0x400980d5041e 0x4e00887a91c56 0x38ac1d18099072d)))))))) (q (q (q (q (q (q (w 0x161441140158f52 0x24fc1df86dd16c6 0x13ec192843b0d0e 0x53c0d18639037a) (w 0xa3401c81330342 0xac2578761002a 0x38ac00080110026 0x14c00140138f52)) (q (w 0x18fc4c2892f164e 0x130200ac0730462 0x75200cc001051a 0x861d1801b855a) (w 0x9e3b881e30711 0x22a40e880d502b9 0x61c01380530a9e 0x6c00882310002))) (q (q (w 0x43d480210002 0x42009c0130032 0x1c39b40198b46 0x1a0449180110566) (w 0x3f43e44007943e 0x17c400387c30e46 0x8a003c01116c6 0x6e39387f701a2)) (q (w 0x4c01e824b04a9 0x14ec2f889230162 0x1c9c3f587b90ece 0x62010c7a90022) (w 0x8e715800106de 0x2c4017c57f13f5 0x44011872b0f7a 0x6671580188047)))) (q (q (q (w 0x64395802f0f79 0x440098023095e 0x24b200cc0210f52 0x14c00c80151a0a) (w 0x1ea40108e2b0022 0x5403a8094802b 0x25200ac0130002 0x2c472580d5040e)) (q (w 0x1cac3de8cf71a66 0x440098001002a 0x5600c80210f52 0x1c01a824b002d) (w 0x12bc015801100a6 0x24bc02681b4800f 0x6e400184270c5e 0x1cac3de8cf71a66))) (q (q (w 0x12bc00388190f12 0x4400c80150056 0xe01087a90026 0x1dac3d480270021) (w 0x1c7401087630566 0xe00980e10006 0x924191824b04ad 0x83c1d14007814e)) (q (w 0xe8a009c0010676 0x119c19d87eb03f2 0x38ac39387f10ffa 0x16a00ac7b90002) (w 0xb43fe87f101d6 0x3a6c71587fd0036 0xc00080150056 0x6da00ac7b90022))))) (q (q (q (q (w 0x5e00080a7017e 0x30c15282ad0025 0x400a80ed0006 0xab40aa83a28027) (w 0x2fc0db82a50192 0x5c00981e7051a 0x400a80ed0006 0x83a009c01501c2)) (q (w 0x7b43e740158002 0x103c1ac889b0666 0xe242908b1d1132 0x22fc1188d7907aa) (w 0x246c322898d0c7e 0x18ca00cc0730c8e 0x3024423884d112e 0x6e00080110f86))) (q (q (w 0x6c00cc0190811 0x1cc321850f002a 0x38ac00980110676 0x100405780dc802b) (w 0x2fcc23082190276 0xe5a010c001051a 0xe5c23580110032 0x4c00180110042)) (q (w 0x540158e2b0a1e 0x6605a802e802b 0x252010c7310f86 0x196c59b837102ce) (w 0xe6420783590632 0x2b5c75c8b1d0922 0x8c421883d5195e 0x191c48d863f12da)))) (q (q (q (w 0x1cc322898d0016 0xdbc017400b8676 0x439887c30047 0x1ef2013c0110676) (w 0x9c005872b0046 0x44009800309be 0x419d8e2b002a 0x1c0c8800a8047)) (q (w 0x6c04a8409003e 0x190c4978023098e 0x419d80730c7e 0x5400880130006) (w 0x643de40079c56 0x1d8401083890e56 0x38ac003802b005a 0x4c0018011002a))) (q (q (w 0x2e00080b2800f 0xd4256824b028d 0x1c00b8002802b 0x22fc0e88ed4802f) (w 0x62c0cf863f040a 0x30c2ad80f300e6 0x7fc07681210022 0x312c2d440218002)) (q (w 0x654144812d0a3e 0xa940cf82c7040a 0x840f380bf01e6 0x3b4009800303fe) (w 0x38400b8001000e 0x1c0018005000e 0x1ff423389e88007 0x2c400e86e71c56)))))) (q (q (w 0x1c9c3dc87f70fe2 0xecc0c3811f0ece 0x1600180110002 0x1e2c18ccd042d) (w 0x8e4225844f07e5 0x24243e740138686 0xdcc00380430e7a 0xcd42b5800d0466)) (q (w 0x47c203825f083a 0x42fa83b3030e 0x844021899a800f 0x4406681d10a46) (w 0x5c0728012802f 0x17d40038511001a 0x1e000850f02f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,206),(2,1058464120535777312),(3,34349213819539783875701112104975654668702753095712),(4,1022603459960624828984276213807),(5,15503909023),(6,14161666199),(7,4464575984431777759257),(8,46),(10,70730203619720849485324320),(12,70725370473688847685517337),(13,1896141899174772801),(14,1072090532207275337998464704534),(15,12215115830),(19,8634116676219707326529),(20,10738720801),(21,1753174),(25,134704066871402),(26,15704932439),(30,1917106),(31,12148170866),(36,1855518784363028512),(49,14430101663),(54,1058472919314014322),(56,5801351044659167882822575827714079),(57,1441187618644942880),(58,986406528108871734),(63,127247965455200005283831830),(65,14698127515),(72,120410952818802),(74,15705260247),(75,571994494771501847447356047391),(78,1053962723220758642),(79,4746383458970722347661785047441430),(81,710640149700285549333606301718),(83,14698143899),(143,1058472920455176306),(153,15168086130),(167,12081004712),(173,1932165742687092768),(176,120960977617055),(195,12281856078),(208,15772434605),(217,129202213765184),(225,103669853657478479409840153),(269,120410953375858),(278,11879448623),(284,118211728760977),(313,134155586912370),(317,2454453842597533639476139876622358),(326,129208120270962),(353,1515702),(459,1035927976296505391),(487,436899197472727065),(510,124808731189362),(515,1058470171474780360),(525,13872987471405342195766),(577,127008090284239),(598,15705260056),(599,117659959279639),(611,15705358563),(664,124259244089458),(697,13872987489003836473398),(889,8634058125577939419334),(944,1753177),(980,1294369),(1092,3383583),(1110,3449209),(1119,3383599),(1136,1777869),(1143,114363102445735),(1144,118211527385238),(1147,1058466873409683663),(1165,3514721),(1175,3383607),(1183,3383639),(1376,36573806468974221797482528),(1383,14497276114),(1505,118211728785558),(1532,128108541436054),(1548,12617969311018801094687),(1664,1035883993079472151),(1790,120410617389210),(1809,113810125045910),(1810,118211392823450),(1813,1491001),(1828,1441251940679155744),(1849,15705260096),(1869,100061397123095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2538730 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2414a8d010eed 0xff4567844f0836 0x92c4978011097a 0x8b40e740098002) (w 0x9411c8bf911de 0x53c006833511e2 0x14c40d08273080e 0xcc003803f0012)) (q (w 0x22fc456801b1236 0x18fc32186471112 0x143c00282311c92 0xb0c7158011023e) (w 0x400183b3030e 0x6cc0518070800b 0x1fc41e784590fde 0xac3b387270f72))) (q (q (w 0xc1d98187095e 0x23dc41d40078002 0xa5c24884730322 0x10e42b984b707d2) (w 0x24bc49f88ad1236 0xac31f86430c8e 0xac1cb800980e6 0x1b2009c761095e)) (q (w 0x4cc0d0814f068a 0x4a00bc001051a 0x61c00880071c56 0xc00b80010766) (w 0x6440074005800a 0x1c9c3dc87f70ffa 0x1fc404b8094800f 0x2441e4400f8ece)))) (q (q (q (w 0x246c25d83cd0de6 0x3c03980270c8e 0x113c1a0801111c2 0xecc0c38e2b0906) (w 0x3e00280010006 0x13f423386e70b09 0x1fdc3fe80b1003a 0x1d9c39387b90fe2)) (q (w 0xecc0c38e2b0022 0xa52009c0010006 0x86c4978bc30156 0x25431f824b00ea) (w 0x440098073007a 0xc1d981871c56 0x3c26385310002 0x37f2007c001000a))) (q (q (w 0x30643a383e90106 0xf3c3f781c3013e 0x1c9c3dc87f10ffa 0xecc0c387670fe6) (w 0xa5449780488027 0x6e00880350496 0x1c8c3e1827b0f9d 0x6c00080110f8a)) (q (w 0x12bc01587610026 0x61c0078e2b000a 0x1ea400080030766 0x3e0018063000b) (w 0x27c739809d0e8d 0x1fc4007802b1d36 0x61c002801f002e 0x1fcc00080030766))))) (q (q (q (q (w 0x42009c7fd0e4e 0x4c005802b0032 0x61c002801f002e 0x2e00080030766) (w 0x29c03f80ab1c45 0x1cf403984ad0c86 0x7c71580110016 0x5c00083b3030e)) (q (w 0x2e0098003000a 0xaa009c0a71c45 0x14008800700c6 0x2c00083b3030e) (w 0x29c71240078006 0x38ac05a8008802f 0x2c1cb8761000e 0x61c007802b0022))) (q (q (w 0x2600080030766 0x2439e8ac10e6d 0x38ac00580110ec2 0x400183b3030e) (w 0x1400f800f000e 0x400183b3030e 0x3e00b80948013 0x18bc3b0815b072d)) (q (w 0x2ac006829502c2 0xf400a824b0026 0x14008800f0056 0xecc0c3800b1c56) (w 0x2400380010006 0xecc0c38005003e 0x12000c0010006 0x813d0052)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h56 h59 h61 h67 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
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
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538730 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4081,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1109 82),(R (R Z2112 u73 73) u97 97),Z3495⟩,⟨Z402,(R u82 Z1319 82),Z2307,Z3719⟩,⟨Z678,(R u126 Z1546 126),(R u56 Z2654 56),Z3901⟩,⟨(R u82 Z909 82),Z1886,(R (R Z3093 u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4111,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3559⟩,⟨Z472,(R Z1388 u95 95),(R u126 Z2361 126),Z3765⟩,⟨Z724,(R u98 Z1742 98),Z2736,(R Z3922 u76 76)⟩,⟨Z952,(R u98 Z1936 98),(R u128 (R u126 Z3219 126) 128),Z4020⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4131 u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1214,Z2200,Z3615⟩,⟨(R u67 Z556 67),Z1413,Z2511,Z3817⟩,⟨Z779,Z1789,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩,⟨(R u82 Z1000 82),Z1997,Z3333,Z4040⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4155,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1274,Z2239,Z3661⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),Z2604,Z3861⟩,⟨Z795,(R u98 Z1828 98),Z2958,Z3963⟩,⟨(R (R Z1072 u69 69) u81 81),Z2041,Z3434,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4088,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1120 82),Z2117,Z3505⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨Z690,(R (R Z1629 u31 31) u64 64),Z2683,Z3906⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1903 u69 69) u97 97),(R u63 (R u61 Z3135 61) 63),Z3993⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4116,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1186 56),(R u98 Z2158 98),Z3572⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z1392 u95 95) u123 123),(R u126 Z2365 126),Z3773⟩,⟨(R (R Z749 u31 31) u47 47),Z1752,(R (R Z2750 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u67 Z962 67),(R u98 Z1943 98),(R u126 (R Z3228 u125 125) 126),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z309,(R Z4136 u112 112),Z309,Z309⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z571,Z1447,(R (R Z2538 u81 81) u97 97),Z3829⟩,⟨Z783,Z1799,(R u61 Z2917 61),Z3947⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3341,Z4044⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4165 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1288,Z2247,Z3672⟩,⟨Z634,Z1500,(R (R Z2620 u55 55) u59 59),Z3865⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z3967⟩,⟨(R u18 Z1081 18),Z2064,Z3449,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4099 u124 124),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3524⟩,⟨(R u1 Z420 1),Z1355,Z2329,Z3756⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R u61 Z2705 61),Z3910⟩,⟨Z935,(R u34 Z1912 34),(R u63 (R u61 Z3139 61) 63),Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4121,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 Z1191 56),Z2170,Z3579⟩,⟨Z518,Z1399,Z2446,Z3789⟩,⟨Z761,(R Z1769 u3 3),(R Z2778 u62 62),(R (R Z3931 u76 76) u112 112)⟩,⟨(R u18 Z972 18),Z1955,Z3321,Z4029⟩⟩,⟨⟨⟨Z316,Z4142,Z316,Z316⟩,Z1245,Z2224,Z3635⟩,⟨Z588,(R u61 Z1465 61),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z787,(R u34 Z1803 34),Z2922,(R Z3952 u112 112)⟩,⟨Z1023,Z2016,Z3395,(R Z4050 u96 96)⟩⟩,⟨⟨Z378,(R u18 Z1299 18),Z2276,Z3686⟩,⟨Z654,Z1512,(R (R Z2642 u119 119) u123 123),Z3870⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R Z2987 u62 62),(R Z3972 u112 112)⟩,⟨(R u18 Z1088 18),Z2077,Z3463,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4106,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1161,(R u34 Z2137 34),Z3540⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2338,Z3761⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),(R u61 Z2718 61),(R Z3916 u124 124)⟩,⟨Z948,(R u34 Z1922 34),(R u128 (R u126 Z3215 126) 128),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z261,Z4126,Z261,Z261⟩,Z1199,(R (R Z2193 u47 47) u59 59),Z3601⟩,⟨Z525,Z1404,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1779 67),(R Z2802 u120 120),(R Z3935 u76 76)⟩,⟨(R u18 Z985 18),(R (R Z1983 u47 47) u55 55),Z3326,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4148,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1260,Z2230,Z3642⟩,⟨Z620,Z1478,(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨Z791,(R u34 Z1813 34),(R Z2936 u59 59),Z3956⟩,⟨Z1053,(R u56 Z2021 56),Z3417,Z4055⟩⟩,⟨⟨Z394,(R u18 Z1306 18),(R u61 Z2286 61),Z3704⟩,⟨(R (R Z669 u69 69) u73 73),Z1534,(R (R Z2646 u119 119) u123 123),(R Z3895 u76 76)⟩,⟨(R u18 Z894 18),Z1867,(R u126 Z3010 126),Z3976⟩,⟨(R u18 Z1095 18),Z2093,Z3488,(R Z4074 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4083,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1113 82),(R (R Z2114 u73 73) u97 97),Z3496⟩,⟨Z404,(R u82 Z1322 82),Z2309,Z3721⟩,⟨Z679,(R Z1547 u96 96),(R u56 Z2664 56),Z3902⟩,⟨(R u82 Z910 82),Z1892,(R (R Z3094 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u67 Z174 67),(R Z4112 u124 124),(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3560⟩,⟨(R Z483 u2 2),(R (R Z1389 u95 95) u123 123),Z2362,Z3767⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,(R Z3923 u76 76)⟩,⟨(R u67 Z953 67),(R u98 Z1937 98),(R u126 Z3220 126),Z4022⟩⟩,⟨⟨⟨Z300,(R Z4133 u112 112),Z300,Z300⟩,(R (R Z1230 u96 96) u120 120),Z2211,Z3616⟩,⟨Z557,(R (R (R Z1443 u76 76) u96 96) u124 124),Z2513,Z3823⟩,⟨Z780,(R u67 Z1790 67),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3335,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4156 u124 124),(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1282 u73 73) u81 81),Z2240,Z3665⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z796,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z3964⟩,⟨(R (R Z1074 u69 69) u81 81),Z2044,Z3437,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4091,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1129,(R u34 Z2122 34),Z3506⟩,⟨(R u1 Z414 1),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z692,(R (R Z1630 u31 31) u64 64),(R (R Z2694 u120 120) u124 124),Z3907⟩,⟨Z917,Z1905,(R u63 (R u61 Z3136 61) 63),Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4117,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1187,(R u98 Z2160 98),Z3575⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3774⟩,⟨(R (R Z750 u31 31) u47 47),Z1754,(R (R Z2752 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨(R u67 Z963 67),(R u98 Z1944 98),Z3317,Z4026⟩⟩,⟨⟨⟨Z310,(R Z4138 u112 112),Z310,Z310⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z572,(R u61 Z1454 61),(R (R Z2539 u81 81) u97 97),Z3830⟩,⟨Z784,(R u34 Z1800 34),(R u61 Z2918 61),Z3949⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3352,Z4045⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R (R (R Z2272 u76 76) u112 112) u124 124),Z3680⟩,⟨Z643,Z1501,Z2623,Z3866⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u98 Z1840 98),Z2965,Z3969⟩,⟨(R u18 Z1082 18),Z2065,Z3452,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4103,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3525⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2330,Z3758⟩,⟨Z700,(R u34 (R u1 Z1668 1) 34),(R u61 Z2708 61),Z3912⟩,⟨(R Z938 u3 3),(R u34 Z1916 34),(R u63 (R u61 Z3140 61) 63),Z4005⟩⟩,⟨⟨⟨Z247,(R Z4122 u124 124),Z247,Z247⟩,(R u56 Z1192 56),Z2174,Z3589⟩,⟨Z519,Z1400,Z2453,Z3791⟩,⟨(R Z772 u111 111),(R Z1770 u3 3),(R u126 Z2787 126),(R Z3932 u76 76)⟩,⟨(R u18 Z981 18),Z1958,Z3322,Z4031⟩⟩,⟨⟨⟨Z320,Z4143,Z320,Z320⟩,Z1247,Z2226,Z3637⟩,⟨Z590,(R u61 Z1466 61),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z788,(R u34 Z1810 34),(R u61 Z2930 61),Z3953⟩,⟨Z1025,(R u56 Z2017 56),Z3397,Z4051⟩⟩,⟨⟨Z379,(R u18 Z1302 18),(R u61 Z2282 61),Z3688⟩,⟨Z660,Z1514,(R Z2643 u119 119),Z3872⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R Z2990 u62 62),Z3973⟩,⟨(R u18 Z1089 18),Z2080,Z3464,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R Z1176 u95 95),Z2140,Z3542⟩,⟨Z429,Z1370,Z2342,Z3762⟩,⟨Z706,(R u98 Z1735 98),(R u61 Z2720 61),(R Z3918 u76 76)⟩,⟨(R u67 Z949 67),(R u34 Z1924 34),(R u128 (R u126 Z3216 126) 128),Z4017⟩⟩,⟨⟨⟨Z262,Z4127,Z262,Z262⟩,(R u56 Z1200 56),(R (R Z2195 u47 47) u59 59),Z3602⟩,⟨Z528,Z1406,(R (R Z2460 u47 47) u64 64),Z3810⟩,⟨(R (R Z776 u95 95) u111 111),Z1780,(R u56 Z2872 56),(R Z3937 u76 76)⟩,⟨(R u18 Z986 18),(R (R Z1984 u47 47) u55 55),Z3327,Z4036⟩⟩,⟨⟨⟨Z334,(R Z4149 u124 124),Z334,Z334⟩,Z1262,Z2231,Z3644⟩,⟨Z621,Z1479,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z792,(R u34 Z1815 34),Z2946,Z3958⟩,⟨Z1058,(R u56 Z2025 56),Z3418,(R Z4056 u112 112)⟩⟩,⟨⟨Z399,(R u18 Z1308 18),(R u61 Z2295 61),Z3706⟩,⟨(R (R Z670 u69 69) u73 73),(R u126 Z1535 126),Z2647,Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R Z3015 u124 124),Z3978⟩,⟨(R u82 Z1103 82),Z2096,Z3489,(R Z4076 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4085 u112 112),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1114 82),(R (R Z2115 u73 73) u97 97),Z3498⟩,⟨Z405,(R u82 Z1323 82),Z2311,Z3722⟩,⟨Z681,Z1617,(R u56 Z2665 56),(R Z3903 u96 96)⟩,⟨(R u82 Z912 82),(R (R Z1900 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4114,(R u67 Z177 67),(R u67 Z177 67)⟩,Z1182,(R u98 Z2154 98),Z3561⟩,⟨(R Z484 u2 2),(R (R Z1390 u95 95) u123 123),(R u126 Z2363 126),Z3769⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,(R (R Z2747 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u67 Z960 67),(R u98 Z1938 98),(R u126 Z3221 126),Z4023⟩⟩,⟨⟨⟨Z302,(R Z4134 u112 112),Z302,Z302⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨(R u67 Z558 67),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2525,Z3826⟩,⟨Z781,(R u67 Z1791 67),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3945⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),Z3337,Z4042⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4159,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1285 u73 73) u81 81),Z2241,Z3668⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z797,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z3965⟩,⟨Z1076,(R (R Z2058 u112 112) u120 120),Z3439,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4093,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1135,(R u34 Z2125 34),Z3517⟩,⟨(R u1 Z415 1),(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3741⟩,⟨Z693,(R (R Z1631 u31 31) u64 64),(R (R Z2699 u120 120) u124 124),Z3908⟩,⟨Z922,(R u34 Z1910 34),(R u63 (R u61 Z3137 61) 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 Z1189 56),(R u98 Z2163 98),Z3577⟩,⟨Z513,Z1394,(R u126 Z2375 126),Z3784⟩,⟨Z751,Z1763,Z2753,(R Z3929 u76 76)⟩,⟨Z970,(R u98 Z1948 98),Z3318,Z4027⟩⟩,⟨⟨⟨Z314,(R (R Z4139 u112 112) u124 124),Z314,Z314⟩,Z1236,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z573,(R u61 Z1456 61),Z2541,Z3831⟩,⟨Z785,(R u34 Z1801 34),(R u61 Z2919 61),Z3950⟩,⟨(R u82 Z1012 82),Z2011,Z3357,Z4047⟩⟩,⟨⟨Z362,(R u18 Z1293 18),(R (R (R Z2274 u76 76) u112 112) u124 124),Z3683⟩,⟨Z647,Z1502,Z2636,Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2968,Z3970⟩,⟨(R u18 Z1083 18),Z2067,Z3460,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4104,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3536⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2331,Z3759⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),(R u61 Z2709 61),Z3913⟩,⟨(R Z940 u3 3),(R u34 Z1917 34),(R (R u61 Z3149 61) u62 62),Z4007⟩⟩,⟨⟨⟨Z249,(R Z4124 u112 112),Z249,Z249⟩,Z1196,Z2179,Z3593⟩,⟨Z522,Z1401,(R (R Z2456 u47 47) u64 64),Z3792⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,(R u126 Z2788 126),(R Z3933 u76 76)⟩,⟨(R u18 Z982 18),(R (R Z1979 u47 47) u55 55),Z3324,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4144,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1248,Z2228,Z3639⟩,⟨Z618,(R u61 Z1467 61),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z789,(R u34 Z1811 34),(R u61 Z2931 61),Z3954⟩,⟨Z1048,(R u56 Z2019 56),Z3399,Z4053⟩⟩,⟨⟨Z381,(R u18 Z1303 18),(R u61 Z2284 61),Z3697⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1525 u62 62),(R Z2644 u123 123),Z3875⟩,⟨(R u18 Z890 18),Z1856,(R u126 Z2997 126),Z3974⟩,⟨(R u18 Z1093 18),Z2089,Z3465,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4108,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3543⟩,⟨Z460,Z1375,Z2344,Z3763⟩,⟨Z720,(R u98 Z1736 98),Z2732,(R Z3919 u76 76)⟩,⟨Z950,Z1929,(R u128 (R u126 Z3217 126) 128),Z4018⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u56 Z1202 56),(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨Z531,Z1407,Z2488,Z3813⟩,⟨Z777,(R u67 Z1781 67),(R u56 Z2878 56),(R (R Z3938 u76 76) u124 124)⟩,⟨(R u82 Z997 82),Z1985,Z3328,Z4038⟩⟩,⟨⟨⟨Z335,(R Z4150 u124 124),Z335,Z335⟩,Z1265,Z2233,Z3649⟩,⟨Z622,Z1481,(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨Z793,(R u98 Z1826 98),Z2947,(R Z3959 u124 124)⟩,⟨Z1064,(R u56 Z2028 56),Z3420,Z4057⟩⟩,⟨⟨Z400,Z1311,(R u61 Z2296 61),Z3708⟩,⟨Z671,(R u126 Z1536 126),(R u56 Z2652 56),Z3897⟩,⟨(R u82 Z906 82),Z1880,Z3091,(R Z3979 u124 124)⟩,⟨(R u82 Z1107 82),Z2102,Z3491,(R (R Z4077 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4087,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1115 82),(R (R Z2116 u73 73) u97 97),Z3500⟩,⟨(R u1 Z408 1),(R u82 Z1325 82),Z2320,Z3724⟩,⟨Z689,(R (R Z1628 u31 31) u64 64),Z2671,Z3904⟩,⟨(R u82 Z914 82),(R (R Z1901 u69 69) u97 97),(R Z3097 u64 64),Z3989⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4115 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1184,(R u98 Z2157 98),Z3566⟩,⟨Z504,(R Z1391 u123 123),Z2364,Z3771⟩,⟨(R (R Z748 u31 31) u47 47),Z1751,(R (R Z2748 u119 119) u125 125),(R (R Z3925 u76 76) u96 96)⟩,⟨Z961,(R u98 Z1942 98),(R u126 Z3222 126),Z4024⟩⟩,⟨⟨⟨Z308,(R Z4135 u112 112),Z308,Z308⟩,(R (R Z1233 u96 96) u120 120),(R Z2218 u111 111),Z3618⟩,⟨(R (R Z561 u73 73) u76 76),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z2537 u81 81) u97 97),Z3828⟩,⟨Z782,(R u67 Z1792 67),Z2912,(R Z3946 u96 96)⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3339,Z4043⟩⟩,⟨⟨⟨Z346,(R Z4160 u124 124),Z346,Z346⟩,(R (R Z1286 u73 73) u81 81),Z2242,Z3670⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z805,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),(R Z3966 u96 96)⟩,⟨(R u18 Z1077 18),(R (R Z2063 u112 112) u120 120),Z3445,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4097,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3521⟩,⟨(R u1 Z417 1),Z1341,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),Z2700,(R Z3909 u112 112)⟩,⟨Z924,(R u34 Z1911 34),(R u63 (R u61 Z3138 61) 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,Z2166,Z3578⟩,⟨Z516,Z1395,(R Z2377 u112 112),Z3787⟩,⟨Z755,(R Z1768 u3 3),(R u56 Z2756 56),(R Z3930 u76 76)⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z3320,Z4028⟩⟩,⟨⟨⟨Z315,Z4141,Z315,Z315⟩,Z1239,Z2223,Z3633⟩,⟨Z579,(R u61 Z1457 61),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z786,(R u34 Z1802 34),Z2920,Z3951⟩,⟨Z1021,(R u56 Z2014 56),Z3378,(R Z4048 u124 124)⟩⟩,⟨⟨Z377,(R u18 Z1297 18),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3684⟩,⟨Z648,Z1503,(R (R Z2641 u119 119) u123 123),Z3869⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2969,Z3971⟩,⟨(R u18 Z1087 18),Z2068,Z3462,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4105 u112 112),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1156,(R u34 Z2135 34),Z3539⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2333,Z3760⟩,⟨Z703,(R u34 Z1723 34),(R u61 Z2717 61),Z3915⟩,⟨(R Z941 u3 3),(R u34 Z1918 34),(R u128 (R u126 Z3214 126) 128),Z4011⟩⟩,⟨⟨⟨Z256,Z4125,Z256,Z256⟩,(R u56 Z1197 56),(R (R Z2191 u47 47) u59 59),Z3594⟩,⟨Z524,Z1403,(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨(R (R Z774 u95 95) u111 111),Z1778,(R u126 Z2799 126),(R Z3934 u76 76)⟩,⟨(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),Z3325,Z4034⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4147,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1251,Z2229,Z3641⟩,⟨Z619,(R Z1468 u31 31),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z790,(R u34 Z1812 34),Z2932,Z3955⟩,⟨Z1051,Z2020,Z3403,Z4054⟩⟩,⟨⟨Z393,(R u18 Z1305 18),Z2285,Z3703⟩,⟨(R (R Z666 u69 69) u73 73),(R u126 Z1533 126),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨(R u18 Z891 18),Z1866,(R u126 Z2998 126),Z3975⟩,⟨(R u18 Z1094 18),Z2091,Z3467,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4109,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3553⟩,⟨Z471,Z1381,(R Z2354 u62 62),Z3764⟩,⟨Z722,(R u98 Z1739 98),Z2733,(R Z3920 u76 76)⟩,⟨(R u67 Z951 67),(R u98 Z1932 98),(R u128 (R u126 Z3218 126) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4130,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1211,Z2198,Z3614⟩,⟨(R u67 Z555 67),Z1412,Z2499,Z3816⟩,⟨Z778,(R u67 Z1782 67),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3940⟩,⟨(R u82 Z998 82),Z1988,Z3331,Z4039⟩⟩,⟨⟨⟨Z336,Z4153,Z336,Z336⟩,Z1268,Z2235,Z3651⟩,⟨Z628,Z1490,Z2594,Z3860⟩,⟨Z794,(R u98 Z1827 98),Z2948,Z3961⟩,⟨(R (R Z1070 u69 69) u81 81),(R u56 Z2031 56),Z3432,Z4058⟩⟩,⟨⟨Z401,(R u82 Z1316 82),(R Z2298 u47 47),Z3716⟩,⟨Z677,(R u126 Z1545 126),(R u56 Z2653 56),Z3900⟩,⟨(R u82 Z907 82),Z1881,(R (R Z3092 u59 59) u64 64),Z3981⟩,⟨(R u82 Z1108 82),(R Z2111 u97 97),Z3493,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
