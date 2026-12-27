import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2557561 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (lf 53330676293663) (lf 103916399583387) (lf 827491)) (node (node (lf 95117487743115) (lf 113260167282716) (lf 95117487743115) (lf 95117487743115)) (lf 6715398561535624495238) (lf 1745101) (lf 139104396091565)) (node (node (lf 14161191059) (lf 113261912113206) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 15906480269) (lf 136904768684216)) (node (node (lf 32437673615371) (lf 131957099724906) (lf 32437673615371) (lf 32437673615371)) (lf 12416622741) (lf 16443449557) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 106115557187757) (lf 127558852591782)) (node (node (lf 43432789794823) (lf 10604027934) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 1035941177416278150) (lf 132506990543024)) (node (node (lf 954862087519248530) (lf 131953878499386) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524526737) (lf 53331750412361) (lf 14020088509751603462204)) (node (lf 12550627467) (lf 12416639143) (lf 66526426865689) (lf 3277117))) (node (node (node (lf 9740205152083657170950) (lf 113259361976336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 319523) (lf 9298023808194401697964) (lf 128108608430249)) (node (node (lf 7600770206283894702214) (lf 1335363) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129205167055019) (lf 15638077641) (lf 68727597867123)) (node (node (lf 12282175639) (lf 827459) (lf 12282175639) (lf 12282175639)) (lf 32439284441139) (lf 132505178595473) (lf 3449251)) (node (lf 103914386186381) (lf 66524816023593) (lf 136904298930377) (lf 3342663))) (node (node (node (lf 5033287691) (lf 113259898847256) (lf 5033287691) (lf 5033287691)) (lf 98967590600866) (lf 1441187618913452064) (lf 130307900137643)) (node (node (lf 114910844690577) (lf 100067235512366) (lf 114910844690577) (lf 114910844690577)) (lf 12684992683) (lf 15772246155) (lf 1117027414004367540)) (node (node (lf 101715094446217) (lf 128657893703776) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 14295916691) (lf 3440927)) (node (lf 10805829787) (lf 7084382990303170461848) (lf 1843297) (lf 3539297)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (lf 35736342732817) (lf 1548349) (lf 1892455)) (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (lf 8486322024707295297670) (lf 12027628456416746422278) (lf 1974385)) (node (node (lf 12013756563) (lf 128655075131446) (lf 12013756563) (lf 12013756563)) (lf 792729753094504590) (lf 1504246261309063182) (lf 1024059)) (node (node (lf 10671595675) (lf 133057014022256) (lf 10671595675) (lf 10671595675)) (lf 16443154581) (lf 14564352151) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 123705863938201) (lf 139100906021045) (lf 66527500755017)) (node (node (lf 113809185431691) (lf 133051511095326) (lf 113809185431691) (lf 113809185431691)) (lf 15637749897) (lf 7047028807) (lf 7852679219)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 62128917192781) (lf 16980541628)) (node (lf 33537051025429) (lf 1515577) (lf 15101272277) (lf 3473729))) (node (node (node (lf 92919001325703) (lf 131951059927056) (lf 92919001325703) (lf 92919001325703)) (lf 1368227) (lf 1581231) (lf 136904835670185)) (node (node (lf 82208726765350394861289480) (lf 15435874339) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8633859947400709554314) (lf 15638012041) (lf 139104933028083)) (node (node (lf 12282224791) (lf 16241279043) (lf 12282224791) (lf 12282224791)) (lf 63225610002451) (lf 132506252353737) (lf 3211529)) (node (lf 720662262378037388) (lf 136901614297269) (lf 9150593986187708924056) (lf 3359055))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 30239724199943) (lf 12953559217) (lf 129758144315562)) (node (node (lf 7674638256168252850316) (lf 113261375242286) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 5167996941) (lf 66528305946681)) (node (node (lf 119309428007049) (lf 138553498501216) (lf 119309428007049) (lf 119309428007049)) (lf 4094107701) (lf 1990867) (lf 3178789)) (node (lf 10671546511) (lf 4094124083) (lf 1585320401054597152) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 53328528744465) (lf 68723839311931) (lf 1612345848116068390)) (node (node (lf 43431850270727) (lf 10940039198) (lf 43431850270727) (lf 43431850270727)) (lf 3825606697) (lf 113812943986823) (lf 1657386792527724592)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 114363102478534) (lf 1702428836518248506)) (node (node (lf 10537361547) (lf 138554706460786) (lf 10537361547) (lf 10537361547)) (lf 30239992635415) (lf 118761350283414) (lf 3424565))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 106113677861009) (lf 106115557138589) (lf 108807456308923179341512744)) (node (node (lf 113810124972175) (lf 11678277678) (lf 113810124972175) (lf 113810124972175)) (lf 32438747488267) (lf 7047159881) (lf 134706483585203)) (node (node (lf 87421443301523) (lf 126456722931776) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 123709085573325) (lf 3162371)) (node (lf 51131384569883) (lf 35737953558569) (lf 16711950553) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 86871619387416) (lf 110511187435657) (lf 110511187435657)) (lf 368681) (lf 1532063) (lf 1117020816129196200)) (node (node (lf 114908697059469) (lf 16107044899) (lf 114908697059469) (lf 114908697059469)) (lf 4094009387) (lf 12175328511995280900106) (lf 139104664576181)) (node (node (lf 48930482233367) (lf 13825253454) (lf 48930482233367) (lf 48930482233367)) (lf 133603213615283) (lf 8855446076609906966728) (lf 3522833)) (node (lf 846764701413179532) (lf 136901614297241) (lf 1654938) (lf 3539279))) (node (node (node (lf 13624270987) (lf 138548666662936) (lf 13624270987) (lf 13624270987)) (lf 96218610196615) (lf 869298094524989600) (lf 68727060930667)) (node (node (lf 1812111379) (lf 128654538260526) (lf 1812111379) (lf 1812111379)) (lf 15906218125) (lf 7315628109) (lf 1693419988130136120)) (node (node (lf 7969822186296669536392) (lf 16241279077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852236853) (lf 1744981) (lf 3309861)) (node (lf 18144022470673) (lf 3959840795) (lf 15101198496) (lf 3539303)))) (node (node (node (node (lf 89070240874630) (lf 3506553) (lf 89070240874630) (lf 89070240874630)) (lf 88521357631633) (lf 35738221912093) (lf 127008828350631)) (node (node (lf 25840603750411) (lf 105563719991326) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 15503843527) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688721) (lf 113813011087502) (lf 8389566525)) (node (lf 102815008776331) (lf 1396146124410372118) (lf 14094483606) (lf 3506487))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 7084274890716363292816) (lf 139101174472861) (lf 132506789404873)) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (lf 129204361732267) (lf 14564270279) (lf 134156727763122)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 132505178595529) (lf 3285391)) (node (lf 88521223397517) (lf 66524279136297) (lf 16711884953) (lf 3293509))) (node (node (node (lf 900812294652502150) (lf 100065759117336) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482915) (lf 864793395251757214) (lf 7315742763)) (node (node (lf 114910844559503) (lf 16643981347) (lf 114910844559503) (lf 114910844559503)) (lf 3288702989) (lf 13758980235) (lf 136905641074869)) (node (node (lf 84122774184073) (lf 133054732320846) (lf 84122774184073) (lf 84122774184073)) (lf 133603213598867) (lf 8855446076609906933904) (lf 3244315)) (node (lf 1288047087694594070) (lf 106115288604825) (lf 68725987057741) (lf 3440993))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 100617059360903) (lf 696397) (lf 132507057873069)) (node (node (lf 3422773267) (lf 138550143057966) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417126) (lf 15906480331) (lf 136905641107641)) (node (node (lf 17044376608787) (lf 131956831289446) (lf 17044376608787) (lf 17044376608787)) (lf 12685058227) (lf 6241820693) (lf 3162411)) (node (lf 35736342749209) (lf 12685107371) (lf 133606435250403) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (lf 18143888220177) (lf 12550824091) (lf 860261)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447522) (lf 14228750536) (lf 139104127393965)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1695823) (lf 1121530463204868280)) (node (node (lf 10404224881745549475850) (lf 133056611369066) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 16443187381) (lf 16443416725) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3244411) (lf 4764852231) (lf 4764852231)) (lf 123708011454623) (lf 106115557187741) (lf 127008761233574)) (node (node (lf 43433863667727) (lf 126454441230366) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 1646665) (lf 132506722107568)) (node (node (lf 1237015) (lf 133053390143546) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 62128917192783) (lf 139104664527037)) (node (lf 6862900449933387776138) (lf 12282388631) (lf 66526963769417) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (lf 352291) (lf 9298010295745849426076) (lf 136905372803273)) (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (lf 129204361715851) (lf 14027399305) (lf 66528306159701)) (node (node (lf 10671546515) (lf 15435874371) (lf 10671546515) (lf 10671546515)) (lf 63225610018867) (lf 132506252353741) (lf 3482023)) (node (lf 103914654638221) (lf 66524816023577) (lf 123709622395033) (lf 3162443))) (node (node (node (lf 2885902347) (lf 123155503644696) (lf 2885902347) (lf 2885902347)) (lf 1368103) (lf 1441187618913386528) (lf 129207851638955)) (node (node (lf 6493974569610265067656) (lf 102266258800686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611234445) (lf 1053955576194228362) (lf 1135041812513849524)) (node (node (lf 119307280490633) (lf 131956428636256) (lf 119307280490633) (lf 119307280490633)) (lf 3825639475) (lf 16309199059) (lf 3473695)) (node (lf 10805829783) (lf 9150449853405433594024) (lf 1585320401323098192) (lf 3162467)))) (node (node (node (node (lf 9518817198302440800262) (lf 3277173) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777233) (lf 35738222026805) (lf 57731273252903)) (node (node (lf 918828891648401546) (lf 133051376877596) (lf 918828891648401546) (lf 918828891648401546)) (lf 1384489) (lf 12027736542807803314182) (lf 62129454063665)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1504246261309030414) (lf 942187)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 9002857885867424759956) (lf 14564253847) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 103916399599773) (lf 66527500754985)) (node (node (lf 87420906365063) (lf 136350046027806) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 5973352521) (lf 7718330419)) (node (node (lf 30238247673863) (lf 113262583201856) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766673) (lf 53331750395921) (lf 16980476092)) (node (lf 51129237069845) (lf 35737953558581) (lf 16711885013) (lf 3506497))) (node (node (node (lf 110511187370119) (lf 133050571571216) (lf 110511187370119) (lf 110511187370119)) (lf 1400995) (lf 1581215) (lf 1117024664621465800)) (node (node (lf 82209907429036952849072140) (lf 15436374118) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913990596238000266) (lf 8560262142083443769480) (lf 136905641320661)) (node (node (lf 12282159239) (lf 16643981379) (lf 12282159239) (lf 12282159239)) (lf 92487031319405306755432466) (lf 123709085524113) (lf 3293449)) (node (lf 846764701413228692) (lf 106115288719513) (lf 14161633435) (lf 3440975))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 56628540203047) (lf 12953559201) (lf 1062978719843958954)) (node (node (lf 7674638256168252850312) (lf 123156980039726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 6241787981) (lf 66527500640313)) (node (node (lf 6789122479188201341064) (lf 15435874405) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639445) (lf 1728659) (lf 3195173)) (node (lf 720663361889681550) (lf 4094124075) (lf 15101264080) (lf 3424615)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (lf 53330676293657) (lf 68723570860061) (lf 1612345298024710182)) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (lf 3288670217) (lf 15503794375) (lf 1657386792259289136)) (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 936862535504150670) (lf 2072701)) (node (node (lf 12550643867) (lf 138555109113976) (lf 12550643867) (lf 12550643867)) (lf 1396146674501828646) (lf 14497235094) (lf 3359031))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 139101174472885) (lf 108807751456828358694338600)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 58827831894059) (lf 5973286921) (lf 133605898215603)) (node (node (lf 100615582834835) (lf 128655746220096) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 132505178595533) (lf 3187075)) (node (lf 51131384569877) (lf 35737953558553) (lf 15101272217) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 10200834072) (lf 110512261177481) (lf 110512261177481)) (lf 10773348927599370633250) (lf 1499311) (lf 1117024664621220008)) (node (node (lf 88520417992841) (lf 16107462768) (lf 88520417992841) (lf 88520417992841)) (lf 3020251149) (lf 13893214411) (lf 134706483601589)) (node (node (lf 84628054252200188107210772) (lf 126457662455886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133602810945683) (lf 8265082710607389065360) (lf 3424537)) (node (lf 1302559) (lf 106115288703129) (lf 14094516378) (lf 3244381))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 127005338443943) (lf 581699) (lf 110016824868412175078228012)) (node (node (lf 3422724115) (lf 131953073193006) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486540) (lf 6241755149) (lf 1693419987324829752)) (node (node (lf 7969822190145161576584) (lf 16643981413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7852171285) (lf 6241853525) (lf 3326245)) (node (lf 35736342749213) (lf 3959775259) (lf 123709555343520) (lf 3211625)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 123705863954589) (lf 68723839311917) (lf 127558852821190)) (node (node (lf 43432789794827) (lf 10603749406) (lf 43432789794827) (lf 43432789794827)) (lf 12416524455) (lf 13893165191) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 12483076154) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 1712209) (lf 8389501021)) (node (lf 10671579275) (lf 12416639155) (lf 1777753) (lf 3522871))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773784) (lf 139100905971869) (lf 132506789404841)) (node (node (lf 113811198697607) (lf 12885426211) (lf 113811198697607) (lf 113811198697607)) (lf 102815948431499) (lf 15638012103) (lf 1099011914909499570)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (lf 8855301943827497320616) (lf 114912858284177) (lf 3293443)) (node (lf 103914654638235) (lf 66524279136281) (lf 136904298930389) (lf 3342661))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 1417385) (lf 1581121) (lf 7181262891)) (node (node (lf 97316510998665) (lf 16644333688) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 15772278987) (lf 139104664330421)) (node (node (lf 101715094462613) (lf 136353267253326) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 8855446076609772716176) (lf 3391773)) (node (lf 1288047087694594062) (lf 136902151184553) (lf 53332555702301) (lf 3473761))) (node (node (node (lf 15944059559947) (lf 102265050841116) (lf 15944059559947) (lf 15944059559947)) (lf 127005875364007) (lf 11953940565911115726914) (lf 139104127639757)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 1360113478899417102) (lf 13758980237) (lf 136905574121688)) (node (node (lf 17044376608779) (lf 133056342933606) (lf 17044376608779) (lf 17044376608779)) (lf 12148170901) (lf 14564368595) (lf 3244331)) (node (lf 53328528793625) (lf 12685107355) (lf 128658297348258) (lf 3342701))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (lf 35736342732825) (lf 12550758555) (lf 893029)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 1630279) (lf 1080994218401956012)) (node (node (lf 12013723795) (lf 12214640694) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 1504246261309063238) (lf 1024115)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 12685058197) (lf 1098997070630109332) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3309947) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 139101174472891) (lf 1908841)) (node (node (lf 87420906365067) (lf 128653464518686) (lf 87420906365067) (lf 87420906365067)) (lf 15637815465) (lf 5436416071) (lf 1990771)) (node (node (lf 17044108140563) (lf 136351925076026) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 53331750412305) (lf 16980541676)) (node (lf 1286173) (lf 12282290327) (lf 53332287234073) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 417827) (lf 1581243) (lf 136905372803241)) (node (node (lf 44532435656719) (lf 13825761358) (lf 44532435656719) (lf 44532435656719)) (lf 129205167022219) (lf 15638143177) (lf 66528306159669)) (node (node (lf 12282159251) (lf 15704342595) (lf 12282159251) (lf 12282159251)) (lf 32439284424723) (lf 123709085556881) (lf 3514795)) (node (lf 103914386137229) (lf 94298575369917379513745432) (lf 136904298930329) (lf 3244363))) (node (node (node (lf 5033517067) (lf 10201374744) (lf 5033517067) (lf 5033517067)) (lf 30239724216359) (lf 1441187618644951072) (lf 129758144512202)) (node (node (lf 7674566190327676371080) (lf 105564793733166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 1679437) (lf 1135043461982617780)) (node (node (lf 119309428007061) (lf 133055940280416) (lf 119309428007061) (lf 119309428007061)) (lf 4094074931) (lf 14295916691) (lf 3490079)) (node (lf 10671579287) (lf 9150449853405299277976) (lf 1585320401323098144) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (lf 53330676293661) (lf 35738222026797) (lf 1612345848116297798)) (node (node (lf 918828892453707914) (lf 138548935098396) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288670247) (lf 13893181639) (lf 1657386792527921232)) (node (node (lf 14161436819) (lf 133053121708086) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 1504245711217672206) (lf 942139)) (node (node (lf 10537361555) (lf 138554572243056) (lf 10537361555) (lf 10537361555)) (lf 1499191) (lf 14161600663) (lf 3277107))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 139100906021037) (lf 66528037642313)) (node (node (lf 96216999387271) (lf 138549069316126) (lf 96216999387271) (lf 96216999387271)) (lf 1400875) (lf 7047094345) (lf 134706483716307)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 62128917192777) (lf 139104597409980)) (node (lf 33537051025421) (lf 31339772813337) (lf 14564368537) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 138548129792016) (lf 110512261111943) (lf 110512261111943)) (lf 1466531) (lf 1532087) (lf 1117024664621465768)) (node (node (lf 82209907429036952849072136) (lf 15704342563) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 1663051) (lf 136905641320629)) (node (node (lf 6715326495144419672198) (lf 16912449603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133602945179827) (lf 132505178546321) (lf 3457297)) (node (lf 846764701413228684) (lf 101717107875993) (lf 1720522) (lf 3457359))) (node (node (node (lf 10403045515) (lf 133051108442136) (lf 10403045515) (lf 10403045515)) (lf 88859811084653856798556166) (lf 12953526449) (lf 129207784521898)) (node (node (lf 7674638256168252833928) (lf 11677769774) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 7315529805) (lf 1693419988130267224)) (node (node (lf 7969714099905612644488) (lf 15704342629) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7852204085) (lf 16309182611) (lf 3227941)) (node (lf 1318945) (lf 4094124059) (lf 123709555343520) (lf 3457383)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 53330676293649) (lf 35738221977629) (lf 128108608643271)) (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 13490512007) (lf 132507057856721)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 114363102478478) (lf 8389566573)) (node (lf 102815008776339) (lf 1396146674501828630) (lf 118761350283414) (lf 3424567))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 123708011454617) (lf 106115557073053) (lf 108807751488355205353373736)) (node (node (lf 113810124955787) (lf 12215148598) (lf 113810124955787) (lf 113810124955787)) (lf 90068884478223274941366282) (lf 7047028745) (lf 134156727894226)) (node (node (lf 10268893331) (lf 131954281152576) (lf 10268893331) (lf 10268893331)) (lf 132503030800529) (lf 114912858316945) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 66524816023607) (lf 16711885001) (lf 3227973))) (node (node (node (lf 756688309946753158) (lf 10939990040) (lf 756688309946753158) (lf 756688309946753158)) (lf 1384611) (lf 1499295) (lf 1925227)) (node (node (lf 97316511015049) (lf 16241279011) (lf 97316511015049) (lf 97316511015049)) (lf 7315234859) (lf 129206509478091) (lf 139104933028053)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133603213631667) (lf 8855378520966094717072) (lf 3490073)) (node (lf 18144022421519) (lf 136902151184565) (lf 68725987057749) (lf 3318163))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (lf 127005875314855) (lf 614467) (lf 139104396091627)) (node (node (lf 1812127763) (lf 133052584837166) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 7315496973) (lf 136905641238745)) (node (node (lf 7969822190145161560200) (lf 16912449637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93091568025198314593337364) (lf 5973385237) (lf 3162407)) (node (lf 53328528793629) (lf 11584825526706189451290) (lf 1859683) (lf 3309929)))) (node (node (node (node (lf 1006706695) (lf 3162491) (lf 1006706695) (lf 1006706695)) (lf 88521357598865) (lf 68723839311901) (lf 127558852821158)) (node (node (lf 43433863536651) (lf 113260301500446) (lf 43433863536651) (lf 43433863536651)) (lf 11342766217) (lf 127007486173319) (lf 132506990739664)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 53331750412365) (lf 8389369917)) (node (lf 12550660251) (lf 101717107957927) (lf 66526963769429) (lf 3211577))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671624773776) (lf 139100905906333) (lf 136904835915977)) (node (node (lf 113811198828687) (lf 12886237248) (lf 113811198828687) (lf 113811198828687)) (lf 129205167038635) (lf 13490512009) (lf 133605831098546)) (node (node (lf 100615582834823) (lf 13825065027) (lf 100615582834823) (lf 100615582834823)) (lf 8855234388183685070992) (lf 132506252353743) (lf 3326211)) (node (lf 86322065875085) (lf 35737953542169) (lf 123709622493337) (lf 3162439))) (node (node (node (lf 1812062219) (lf 105563317338136) (lf 1812062219) (lf 1812062219)) (lf 1482921) (lf 35738222010417) (lf 130307900334283)) (node (node (lf 114910844559501) (lf 16912449571) (lf 114910844559501) (lf 114910844559501)) (lf 7315365933) (lf 13893197963) (lf 1135043461982863572)) (node (node (lf 119307817394327) (lf 138552290541646) (lf 119307817394327) (lf 119307817394327)) (lf 8929043885775664726162) (lf 1745107) (lf 3359007)) (node (lf 1288047087694561294) (lf 136902151184537) (lf 68725987057693) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 127005338427527) (lf 1679561) (lf 139104127639725)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 1360113478899384334) (lf 15906513101) (lf 136905574121656)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 16443154611) (lf 16443416787) (lf 3309867)) (node (lf 35736342749201) (lf 103916399648939) (lf 133056343859362) (lf 3285391))))) (node (node (node (node (node (lf 548875) (lf 3506545) (lf 548875) (lf 548875)) (lf 53328528777241) (lf 846779546229620890) (lf 958565)) (node (node (lf 112711552868493) (lf 128653330300956) (lf 112711552868493) (lf 112711552868493)) (lf 8486322021408760414342) (lf 56630151028807) (lf 1135039063399170220)) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (lf 11745452175) (lf 12322785372643846045710) (lf 1024107)) (node (node (lf 87421711769739) (lf 138554169589866) (lf 87421711769739) (lf 87421711769739)) (lf 16443220149) (lf 14564352199) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3342715) (lf 4765048839) (lf 4765048839)) (lf 106113677893785) (lf 103916399665309) (lf 66528037642343)) (node (node (lf 96216999387275) (lf 131951999451166) (lf 96216999387275) (lf 96216999387275)) (lf 15637881001) (lf 5973286983) (lf 7852679267)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 62127843434513) (lf 139104597409980)) (node (lf 15944730714125) (lf 828762948696850582) (lf 66526963769369) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 128652524994576) (lf 110510650499207) (lf 110510650499207)) (lf 811043) (lf 1581239) (lf 132506789159081)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 6862972516324592599178) (lf 14564270217) (lf 112434676543674628493180980)) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (lf 63225878470707) (lf 132505178579089) (lf 3547567)) (node (lf 6936696433977169445004) (lf 101717107974297) (lf 136903761928345) (lf 3342667))) (node (node (node (lf 10403029131) (lf 126454038577176) (lf 10403029131) (lf 10403029131)) (lf 56628540153895) (lf 12953559225) (lf 129758144512170)) (node (node (lf 7674638247921714299016) (lf 11677491246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 6241755211) (lf 2039929)) (node (node (lf 101715631349897) (lf 136354475212896) (lf 101715631349897) (lf 101715631349897)) (lf 7852171315) (lf 133604958691475) (lf 3522847)) (node (lf 10671579279) (lf 1531963) (lf 1585320401323032608) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 35738222026781) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (lf 3825541159) (lf 127007486189767) (lf 1657386792527921200)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 114912858300615) (lf 876603)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 31339772698647) (lf 14497235142) (lf 3309875))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 139100906021021) (lf 66528037642281)) (node (node (lf 113809185431687) (lf 11677319203) (lf 113809185431687) (lf 113809185431687)) (lf 32438747504683) (lf 5436416009) (lf 134706483716275)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 62128917192721) (lf 139104597409980)) (node (lf 51129237069837) (lf 66524279136309) (lf 15101272265) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 1532079) (lf 1080992019110232232)) (node (node (lf 97316511015053) (lf 15704809578) (lf 97316511015053) (lf 97316511015053)) (lf 3288703019) (lf 43435877294091) (lf 139104664576213)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (lf 102816485367955) (lf 132506252353681) (lf 3490065)) (node (lf 846763051944411276) (lf 136901614297257) (lf 1720474) (lf 3490127))) (node (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (lf 88859811120682653817520134) (lf 12953460897) (lf 1941613)) (node (node (lf 1204243) (lf 126455514972206) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 5436448781) (lf 1693419988130267192)) (node (node (lf 7969822190145161576596) (lf 16107044965) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094074901) (lf 16309182611) (lf 3260709)) (node (lf 18144022470681) (lf 3959840811) (lf 15101264032) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 68723839311925) (lf 128108608643239)) (node (node (lf 43433863553039) (lf 102265185058846) (lf 43433863553039) (lf 43433863553039)) (lf 7046897705) (lf 127007083520135) (lf 132507057856689)) (node (node (lf 117108257235091) (lf 113262180548666) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 114363102445710) (lf 8389566557)) (node (lf 10671579283) (lf 1396146674501730326) (lf 14497136790) (lf 3473719))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 123708011454609) (lf 139101174472877) (lf 136905372803303)) (node (node (lf 113811198697611) (lf 12482723875) (lf 113811198697611) (lf 113811198697611)) (lf 90068884532266470469812234) (lf 14027399367) (lf 134156727894194)) (node (node (lf 87421443301511) (lf 133053792796736) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607889) (lf 123709085573321) (lf 3227907)) (node (lf 85837127663781805736280076) (lf 31339772715033) (lf 14564270233) (lf 3260741))) (node (node (node (lf 900812294115631238) (lf 95667712540696) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417379) (lf 1433759) (lf 7315742795)) (node (node (lf 114909770817679) (lf 16241680498) (lf 114909770817679) (lf 114909770817679)) (lf 4094042157) (lf 15772262603) (lf 139104933028021)) (node (node (lf 88520954929301) (lf 131955220676686) (lf 88520954929301) (lf 88520954929301)) (lf 133602945163411) (lf 8855446076609906966672) (lf 3522841)) (node (lf 10551681742394114621454) (lf 136901614280857) (lf 53332555767837) (lf 3375457))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 127004935774343) (lf 811075) (lf 132507057873101)) (node (node (lf 3422740499) (lf 136351119769646) (lf 3422740499) (lf 3422740499)) (lf 26941189316623) (lf 14027432139) (lf 136905641238713)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 12416622771) (lf 7852499029) (lf 3211559)) (node (lf 18144022437905) (lf 12685107379) (lf 106994141370980030466244642) (lf 3342697)))) (node (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 123705863954585) (lf 95509714816837451367415836) (lf 1044962122311188646)) (node (node (lf 25840603750407) (lf 123155906297886) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 15503777927) (lf 132506990739632)) (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446929) (lf 62127843434573) (lf 68727329366077)) (node (lf 12550627475) (lf 101717107957911) (lf 53332287332377) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671624741008) (lf 7084401006900703232156) (lf 136904835915945)) (node (node (lf 6420178585566483398790) (lf 548899) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204227498123) (lf 14564335817) (lf 2007157)) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (lf 1466419) (lf 123709085573265) (lf 3350935)) (node (lf 103914386186389) (lf 66524816023605) (lf 136903762026649) (lf 3211591))) (node (node (node (lf 2885804043) (lf 10201096216) (lf 2885804043) (lf 2885804043)) (lf 1482925) (lf 1441187618913452080) (lf 130307900334251)) (node (node (lf 114910844559497) (lf 16912769148) (lf 114910844559497) (lf 114910844559497)) (lf 11879686315) (lf 129206509461643) (lf 1135043461982863540)) (node (node (lf 101715094462601) (lf 126458870415456) (lf 101715094462601) (lf 101715094462601)) (lf 8929061901273685835922) (lf 16309199059) (lf 3408159)) (node (lf 1288046537603203086) (lf 136901614182553) (lf 12839492372788570325020) (lf 3514795))) (node (node (node (lf 86321394720907) (lf 10469531676) (lf 86321394720907) (lf 86321394720907)) (lf 127005875298439) (lf 1745097) (lf 139104396091597)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 1360112928808026126) (lf 14027432077) (lf 136905573990584)) (node (node (lf 32437673615379) (lf 138553901154406) (lf 32437673615379) (lf 32437673615379)) (lf 12685090997) (lf 14295916693) (lf 3326251)) (node (lf 53328528793617) (lf 103916399648923) (lf 133056612294818) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ca4cac5690b1d 0xc7c47249978c0a 0xc5c41e49998632 0x14124ccc999106e) (w 0x12fc241499b8a46 0x146425b8514933b 0x268604982fa933f 0x1d723f4c82d0fd1)) (q (w 0x268e3d2875d905a 0x205c3c149a583b2 0x257c3138966934f 0x26ae41687a49353) (w 0x2fa4d6c9a308c5 0x1d1c3d649af80de 0x11943a287aa8f5b 0x205c40a49b18eca))) (q (q (w 0x1bbc4dac7a71367 0x205440b8800936f 0x26ee25f85c89373 0x120a4dec5f90c35) (w 0x20b43c049bf8b6e 0x270e3ae88129383 0x205640a88170fb1 0x271e37889c58bd2)) (q (w 0x1bb24e4c2010bd1 0x1d743eb49cb8c4e 0x1f5a4e7c1dd139b 0x1fa440949d1905a) (w 0x274e31389cb0c1a 0x1dc23cfc82d0f3d 0x275612987b90faa 0x1d0c3f649d788f6)))) (q (q (q (w 0x1e064d5878093b3 0x194a4d5c4db0b99 0x15a42e649db853e 0x277e018851693bb) (w 0x145c4cec4f71339 0x278e41687fe93c3 0x279629a853b0905 0x1d9a4f3c1090d79)) (q (w 0x20443fc47678e8e 0x27a6339876d0ff3 0x11ec33987f90f69 0x1d3e3ef874e8ce7) (w 0x9ac17c47f9900e 0x27b64e087fe93d7 0x1d8a4f7c31708c9 0x22224f8c785100a))) (q (q (w 0x8442f449f3881e 0x4fc2cb49f58a5e 0x27864f0851893ef 0x27e610081fd1085) (w 0x11942f486eb0d25 0x1bae3d287d70ffe 0x27ee12683590031 0xe4a3c5c81f0f15)) (q (w 0xe0c37249fd876a 0xc4c317868e93ff 0x12dc25f85969403 0x281629984829407) (w 0x772503c9f103b5 0xd6a504c1fb0252 0xb943934a0b86ee 0x19d434e4a0d85c2))))) (q (q (q (q (w 0x28462bd899c941f 0x17442e785ef0be2 0x28562dc87009427 0x199250bc6c90d71) (w 0x268c0ee4a198cea 0x108c4934a1b88c6 0x10bc4894a1d9276 0x224a50eca1d0872)) (q (w 0x1f7250fc44b0892 0x288e3d58a218fbe 0x1f3a3e6c8050f99 0x28963c387cf8fbe) (w 0x179a3a0c7410f29 0x64400c4a27939a 0x28a60c988b9031a 0x62515c8df0031))) (q (q (w 0x231c00c48bd917a 0x22e645c8018918f 0x17ba516c4990a21 0x14c42f84a2f8b66) (w 0x17bc2e185bd0906 0x28ce26985d09463 0x118a4dfc5ad137d 0x1d0c3c24a359446)) (q (w 0x28de3d482fd0f0b 0x1e4a51cc5310905 0x26d43784a3b905a 0x28fe51d87a4947b) (w 0x1d143cc4a41872e 0x29163b283971487 0x1c92523c7410ec1 0x292624186e109fa)))) (q (q (q (w 0x292e34987471011 0x290e3b28a430731 0x1e2245ac8b50031 0x20ac41447478e8e) (w 0x1d163a287649053 0x259a3b2c5b90dfd 0x2936481892d076a 0x1dbc1a587390f19)) (q (w 0x293e3d8847a8e73 0x1dca46fc8df04c1 0x275239fc2530e7e 0x17421b5c47b06d6) (w 0x41c2e7477389ba 0x294636486fe93ab 0x62529c56b0b25 0x27a41294a558212))) (q (q (w 0x295e36486b693d3 0x118a52cc5f90ccd 0x20b43e44a5b946e 0x75a52ec7d7105b) (w 0x18dc4c641d7948e 0x1b2437d4a5f92fe 0x298e3e6876294c3 0x1e52532c67f0d41)) (q (w 0x1c405f4795934e 0x1f2a4d3c5170a22 0x13742e64a67902e 0x1044207888c94d3) (w 0x222c207892294d7 0x29be313861094db 0x62538c9b103b9 0x231400c4a739162)))))) (q (q (q (q (q (w 0xbf44f881dc918b 0x16b42b0859294eb 0xa16124828494ef 0x29e614c829f0d45) (w 0x1a8434f84c10ca1 0x12fc26286a294f7 0x29fe3a1880294fb 0x2a0603a86690bfd)) (q (w 0x2a0e17082ef0cd1 0x156a542c4fd0d0d 0x145a543c47f0902 0xc542324a89893a) (w 0x2a364f6868e9517 0x2a3e034806f01c5 0xf8a548c55d0b21 0xce2549c25b04be))) (q (q (w 0x126c01e4a958542 0x2a664df8590952f 0x146254dc55d0905 0xa9c2654a9d8936) (w 0x51c0a18018953f 0x2a8e28d85169543 0x1cc23cac79505fd 0x2c3b48aa5903e)) (q (w 0x1b0c3784aa784a6 0x2aa62d386f08d87 0x2aae17d878108c5 0x1cc639987310015) (w 0x231a399c0390a2d 0xed44374aad832e 0x9241414aaf8766 0x23841da88e48507)))) (q (q (q (w 0x2ace0ce85ce9563 0x120a55ac4850b21 0xeec3784ab78a72 0x2aa61dd8aa89573) (w 0x17f255dc26b0c25 0x1d0c3cb45fd849e 0x1cc03a866c957b 0x2b0626d8518957f)) (q (w 0x1a7c35084c10aa5 0x1bc038866c9587 0x2b1e33a8666958b 0x1ea23e4c9e30f91) (w 0xa8c54b47438e86 0x1d0c40142a38532 0x200e34884650e87 0x278e35f84090e51))) (q (q (w 0x226254bc6750e49 0x2a3417d4ac9876a 0x67c2b585d29597 0x2b3e2c086e0959b) (w 0x118451fca3f0729 0x4a40eb839495a3 0x1afc39441d78776 0x2b560cf85ce95a7)) (q (w 0x2b5e39583870e49 0x38a3f6cabd0fd9 0x19bc3954abd8662 0x1a7256dc40915b3) (w 0x27b417d4add8c72 0x2b7e35f86f093db 0x28aa3e1c81f0f85 0x14f42f54ae1832e))))) (q (q (q (q (w 0x2e405e8a7295c7 0x2b9626d85d2817b 0x2b9e47983151091 0x2b9a574c2f5062e) (w 0xeec49c4ae79332 0x12342d4848295d7 0x174a576c5990b26 0x19c43484aef8ad2)) (q (w 0x2bce40b87ea95e3 0x1462546ca8d05f9 0x1b428a4af58932 0x104e209887c95ef) (w 0x2be601b803b0b31 0x164a57dc48d0a21 0x12e42c94afd8206 0x165a580c4a115ff))) (q (q (w 0xa943284a119422 0x120a328c69d0d42 0x16bc2414b038b02 0xb9c21f4b058b52) (w 0x2c2624d8598960f 0x120a585c5cb0b25 0x17ac2cb84f7096e 0x2c3e2e08482961b)) (q (w 0x1b8a1f2c25b07c9 0x2c4637d87010706 0x144a589c1e10bdd 0x78c2f7451389a6) (w 0x18443f6839683c7 0xea431287008c23 0x2c561bb83e08fdb 0x1bec37f82a70c9d)))) (q (q (q (w 0x28e629b8a38962f 0x1e224f6c9ed0d21 0x215400c47899496 0x292e3a0839490ab) (w 0x11ec0058aa50f61 0xd041a28aa68f63 0x95612a80188683 0x1ada552c5490905)) (q (w 0x12fc2f74b198bea 0x16043924b1b8be2 0x14e0298482963b 0x17a258fca350bc9) (w 0x1f7c4034b218a5e 0x2c962b485929647 0x27da593c4d70ba1 0x158c2e74b29937e))) (q (q (w 0x2cb626d85109657 0x2cbe32485b50df5 0x2cc637d82a70dfd 0x20e257fcaff0b31) (w 0x94a599c8e10126 0x15a44c447398e72 0xffc0d14b358e1a 0xd5435e4b378212)) (q (w 0x8dc2a285f09673 0x130425b86209677 0x2cfe2fc86b4967b 0x138a5a0c2ef0e49) (w 0x2d0e2e785cd00ea 0x2d161ca8a4703b9 0x1b825a3c41d08c1 0x11825a4c37d0d62))))))) (q (q (q (q (q (q (w 0x8b42aa4a3d947a 0x11fc2f58b4b8bde 0xccc34f4b4d8902 0xbc25e8058969f) (w 0x2d4631b86a280b3 0x120a5a9cb3303b9 0x2c3a5aac5c30b7a 0x150c5524b0f8b76)) (q (w 0x27364e685e8954b 0x2542928b5783b6 0x2d6e0be81d896b3 0x189c2d389c50de5) (w 0x20bc0f8884e938b 0x2d7e24c859896bb 0x199257bc07515ed 0x2c8c3ee4b618cf6))) (q (q (w 0x1c142b488f48fbb 0x98433c86529647 0x1ae25b1c6d30d96 0x29742824b65867e) (w 0x1afc5b24b678bd2 0xe525b2c6f1072a 0x27340ec4b69948e 0x2db631d861c96d7)) (q (w 0xa125b7c5210bd1 0x7ec42b4b718532 0x1eee3dd847a96e7 0x2db25bac04302d5) (w 0x9de130868704ee 0x2d8c30d803b0c39 0x1b4c367827704b6 0x9de24085f90d6a)))) (q (q (q (w 0x23923c9c9d10f25 0x8d451849d1943e 0x2db634a86fa96c7 0x238a5bbc2c513f5) (w 0x137c00c4b798e12 0x163c2c984a1020a 0x22c435a86bd0b02 0x1a325bdc5cd0cba)) (q (w 0x23cc31389cb1372 0x1eb45a34b7d91de 0x1ebc3cd4b7f8fc2 0x163c01c85928f37) (w 0x2e0e28d85109703 0x2e1628a80350a21 0x2c2424d80310a31 0x2e262c08b80970f))) (q (q (w 0x2df25c5c65d0d6a 0x17325bec8f30a46 0x178a5bdcb7b1716 0x29525c5c68d0fba) (w 0x1af459585cd00ea 0x22c45bd85f904ee 0x2e04250858e84ef 0x20dc05888928943)) (q (w 0x2dee1e7870094ab 0x2c5a5c6c5230d21 0x16c42f54b8f8b62 0x2e4e2cd85ea9723) (w 0x120c5cac4f90b99 0x804449427784ee 0x2e662af8482972f 0x2e6e41b81ff1125))))) (q (q (q (q (w 0x17aa13bc56904ed 0x1f544064b9d89fa 0x2e7e23d86c70f72 0x1c025d0c6270c19) (w 0x2e8e31f861d0536 0x2e9631f82750c39 0x188a3dac7b508f5 0x276c3114ba7893a)) (q (w 0x18dc37d49db8c36 0xeec11a88569753 0x1c925d5c8e11562 0x2dcc4494bad8d92) (w 0x64550813516e7 0x8544e84aa19162 0x2ec641b8baf83fe 0x120c5d9c4d70b99))) (q (q (w 0x1b341a686b8976b 0x16640a085c8976f 0x1ee423d4bb98b1e 0x1af41be86e48f73) (w 0xb6c3394bbb8d6a 0x2efe40a86ec977b 0x27425e0c1f50bc9 0x29525e1c1fb0426)) (q (w 0x128252ac201042a 0x2ed42c085cd09b6 0x173c2018b78976b 0x2ed439288f90d72) (w 0x46c2c24b7984ee 0x2dfe5bf85e4976b 0x2f164778ba111e5 0x623f5ca670fd5)))) (q (q (q (w 0x22c459581091702 0x1dc35a85810d7a 0x299e24c858e9163 0x17e433288b114b1) (w 0x120a458cb7904ee 0x17e433288b109ae 0x1a72458c27716f2 0x2540ed4b2b8c6e)) (q (w 0x2f1e242850a96f3 0x17ea5e4c3b308c9 0x92414045fb849e 0xa2612482888503) (w 0xd722ffc24f0bfd 0x92c163435d849a 0xb2e12582ca858f 0xa1a164c24b0591))) (q (q (w 0x9341af42878492 0xd6e126835a86bf 0x2b9a505c24d1415 0x2d405e4ae788b6) (w 0xad612182b4817b 0x1b1a318c6030c61 0x11cc24546c78c0e 0x134623a84d08917)) (q (w 0x18ca15bc243056d 0x180c31a46338c06 0xd2e122834a8c6b 0x9b2137c24104dd) (w 0x11cc244426d8482 0x17de12385f68913 0x2a0253bc13514ed 0x1cec0054a81849e)))))) (q (q (q (q (q (w 0x1cf639e800a8e77 0x2a39ac7350015 0x1da4129400b8e6e 0x1da63b582528e6f) (w 0x94a3b5c76d04a5 0x1dc4129476d8ede 0xdd63c8837484a7 0x11ea3b7c7b308f5)) (q (w 0x208c388447b8f6e 0x1e4641287108ee3 0x1c423d9c8270e21 0x20ac3ad4711903a) (w 0x1d4e40b87528eb7 0x1d321bac81706e9 0x1f7c3aa474d900a 0x1d463d787508eab))) (q (q (w 0x1f8a3abc7af0ead 0x207c3de47af903e 0x1dd640f87748f6f 0x1c423bcc81f0ef1) (w 0x208439a4711903e 0x1da641087688e6b 0x1f923b7c8210edd 0x204400547bd9022)) (q (w 0x1dae408876a8017 0x1db23dac8110f69 0x1ff423d476d8ffa 0x1d2e3ea874a88f7) (w 0x1ee239dc7d50e75 0x1e8c3bf47b98faa 0x1cf63d1873c8eff 0x62124c2490031)))) (q (q (q (w 0x93c00c425984b2 0x92e1258018849f 0x62126c24d0031 0x230400c425784ae) (w 0x1f5644880188f47 0x623efc8cb0031 0x234c00c47e391ae 0x1ff643a80188fcb)) (q (w 0x62402c8db0031 0x20d400c4811919e 0x4600882608033 0x98200ac01504c1) (w 0x11dc2fb4017802e 0x15f45a442618c02 0x18060398a808bef 0x22c240bc1ff16b1))) (q (q (w 0x1bc539481d9732 0x15a4458481f8a2a 0x208e13f835a9043 0x164a1cfc39f1415) (w 0x441264825820a 0x103c2304827802a 0x20d633f86509057 0x18a6314862b13ad)) (q (w 0x1e3a315c44511c5 0x15f435e48758e76 0x298c0ed48918d6e 0x224a465c50d1183) (w 0x78c0a648cf83b6 0x164c5c081570746 0x1ae42c280ff0bde 0x1c1c47c40ff8b52))))) (q (q (q (q (w 0x120c47880ff0d9e 0x160453340ff9042 0x1ca4177868482af 0x120c2af80fe91a7) (w 0x235e20d873e81ff 0x299a46dc6cb1751 0x29fc34849d78abe 0x2d2611685f09503)) (q (w 0x5dc0e64b598a8a 0x11944da86f29733 0x1a741858625136b 0x11bc3504bcb8d42) (w 0x5c0088a72979b 0x98c3104bcf802a 0x2306460850897a3 0x2c625e9c0950a4e))) (q (q (w 0x7dc5e94b19867e 0x2f5e27b89dc97ab 0x3fa5ecc4250e55 0x2f344794bdb97ae) (w 0x134c27c88e917aa 0x173c2e68177099a 0x20dc44988570ad2 0x17c459d8223046a)) (q (w 0x2f3627c872a8447 0x29ca5eac70711e1 0x23e25eec1450296 0x102451e4bdf97aa) (w 0x1c945f0c72b0d7e 0x17341e184f917be 0x23942d9856910ae 0x17ac0f6859b0446)))) (q (q (q (w 0x23dc07f88210be2 0x2f5c5c8422397b6 0x166207fc0ff0446 0x16ec46d4223893e) (w 0xf541ed8bce9043 0x2f6e4d1846091b7 0x224a5efc57d0e51 0xb943434be383b2)) (q (w 0x2f9e3328be58cda 0x1bc25f4c1230b2d 0x18c24f1c46113c6 0x29ca318c7690fe6) (w 0x136c2e847f380e2 0x2e040818a7297d7 0x173c03a8bed8b26 0x2fc62ae8bef8b9a))) (q (q (w 0x2e145394bf38906 0x2fca5fac5cb15ee 0x72a5fbc4830b52 0x16a42f74bf98872) (w 0x19f41bf8bce97f7 0x2cc437f87250e52 0x234c3924bfd8daa 0x1c925ffc6d511a7)) (q (w 0x136c5f34c018daa 0x11943a1869297cf 0x30161c3872a9807 0x1662603c3870dc1) (w 0x301c3954c09806a 0x302e27e8c078e4a 0x122a606c20d163d 0x4ec2c940238046)))))))) (q (q (q (q (q (q (q (w 0x304621c872a981f 0x7d4100887711ca 0x3056173872a9827 0x2ed6367855f1769) (w 0xe9a60bc2a902e5 0x2c746034c198282 0x307610988569837 0x186a60fc21308c1)) (q (w 0x165a610c4930c72 0x17e46104c238926 0x12ec25b869c984b 0x1a84260869e984f) (w 0x30ae1c481709853 0x8e28480230a09 0x27da616c30b08c9 0x17e45dd49f7893e))) (q (q (w 0x30c609d81ea985f 0x1b1a619c5f90cc9 0x1ad261ac6f306da 0x30e62c08c378abe) (w 0x1bb261dc6cf186d 0x1b4435b4c35986a 0x19043104c3d869a 0x13ac27385048c83)) (q (w 0x7d410689d0987f 0x310627c84e293a3 0x177a621c451058d 0x2fb22efc7b50fa6) (w 0x173c27084d7137e 0x135c33247d38b9a 0x16045f84c458cee 0x311e33a8a97180e)))) (q (q (q (w 0x127c624c13f0b31 0x141403084d09897 0x13ec07240618a16 0x51c09f8b72989b) (w 0x52c1114aa19542 0x1a4c2788bbc8447 0x165a5b9c6270d1a 0x15a45f74bbd890a)) (q (w 0x313e39f87f697df 0x1792628c9d110ed 0x1882629c4611446 0x124c31c8aff074a) (w 0x26f4262858e98ab 0xb1a62bc8b10926 0x6445774c5985c2 0x31760a08b2498b7))) (q (q (w 0x1aa43128bd113f9 0x238455886f10de6 0x317e27085d097a3 0x2f444724c618342) (w 0x318e266850897a3 0x4dc0c480ab03d5 0x85442b8877106e 0x224c0f68bc3041a)) (q (w 0x1872632ca1f11ca 0x1caa633c6230976 0x1dc1644c6987f6 0x3032635c2e50593) (w 0x17745e04c0d881e 0x64c0ce88771126 0x31b628d869c9783 0x31be24281230b31))))) (q (q (q (q (w 0x7d4638cb6716d6 0x67426688771126 0x173c2e681770326 0x1e6c4d98bd098e7) (w 0x224c4e487e10fb2 0x1c34471844d08a2 0x238c24f844511ca 0x31442f44bd18e1a)) (q (w 0x201c3948a21085e 0x19bc5be868d0d7e 0x23bc3138523180e 0x29cc5e888f711e6) (w 0x23dc639856b0aba 0x318462388f30a46 0x1c2c478870d11c6 0x2df647a870511f2))) (q (q (w 0x165a5e8c49f0b2d 0x19ec2418c47892a 0x29cc2cd870511f2 0x23c438688e318c2) (w 0x120a628c8f50e16 0x301a63acb29092a 0x1574539813f18a2 0x169c42b87d30ad6)) (q (w 0x238c4788c6116fa 0x1c14386870b11f2 0x224a3e9c8f711ea 0x29cc291814716d6) (w 0x48c0818aa111e6 0x12fc2628599141e 0x23e447888b10972 0x5dc2cd87090e1e)))) (q (q (q (w 0x1d743eb8bc096fb 0x48c50781d911f2 0x1314291859911e6 0x22c463984b9097e) (w 0x7d40bb8bef0b36 0x674449819310ee 0x1caa5e0c5690b9e 0x17ec35e8c5187fe)) (q (w 0x172409f8599093e 0x11f424084f911f2 0x2f044788b430e0e 0x2df4471819f14e6) (w 0x2fbc2e785cd00ea 0x178428187d30ad2 0x2df6613858e8fa7 0x203c4cb84791869))) (q (q (w 0xa441b6873f0ff6 0x1a4c4e586f305b6 0x1f6c3ec8a7f1366 0xb6e31385e31716) (w 0x283a23cca2703b1 0xe523fdc4bf098a 0x2ca453949978d52 0x19d43fd8b7c944f)) (q (w 0x23841dd839496fb 0x2f064db84609717 0x309e09f813514e5 0x1a1a639caa50be1) (w 0x31de3368665057a 0x2fda5fdcbfb18e5 0x15262f585490a86 0x23e463cc70511e9)))))) (q (q (q (q (q (w 0x3fc2d78bee98f7 0x31f63e988eb18f6 0x301a63fc4cd0ba1 0x17c45fb84fd0902) (w 0x1f4c4758c7d1636 0x320e38588f09903 0x23d463e8c070cf6 0x19fc6034c858902)) (q (w 0x23ac6428bf6990f 0x11345d54c858fa6 0x1a4440487ad08ca 0x23ac47b88e51332) (w 0x238a5d5c1ed0fa6 0x2eae47a8bab0e1a 0x19bc5d5870d0c55 0x11fc64088f5180e))) (q (q (w 0x152c2a488f30a36 0x321463e85af0bd6 0x17f22a4c7d311d6 0x3ec090462b8c72) (w 0x152207dc17302ea 0x152407f85af17de 0x2f4207fc7d311d6 0x1f0c5274549828e)) (q (w 0xcdc350406180c2 0x186c01d82808fa7 0x166c2f44bab8c3a 0x1c041d08baa98fb) (w 0x215a640c61d1746 0x19dc3324c858b72 0x16d42d584829913 0x323603982c69917)))) (q (q (q (w 0x2f42647c63d0c35 0x15ac2c74c918296 0x13842418a730926 0x16fc2414c9389ae) (w 0x101464645bf8b8e 0x11fc3218b10991b 0x325e33b869c992b 0x188264cc2a1179d)) (q (w 0x2f4424f863d006e 0x324e26b8c930906 0x326e33e8a830e55 0x1cac64ec67b0905) (w 0x326c646866c993f 0xf743804c8d8ba2 0x328e20884609943 0x15ac652c18d0b9d))) (q (q (w 0x32a62088462994f 0x1bf2655c6371901 0x2d82656c6d70792 0x10b43954b6189ae) (w 0x10a43944caf8cfa 0x67c5394cb18dae 0x324c24f8c610ba2 0x18fc380829b0c42)) (q (w 0x2ff46578cb1179e 0x10043354bfd81fe 0x135c593867b0e56 0x324e2b5835c8cd7) (w 0x2fb2659c5cf080e 0x31843308cb30b96 0x1c34471870b11e2 0x1c1447c872311ea))))) (q (q (q (q (w 0xfe43334bed91ea 0x23e46468bed0e56 0x23c438688e30e0a 0x1c041e788f50e16) (w 0x2cc433584830c92 0x32bc6588bcf17e2 0x23c45fe85fd01fe 0x23e438688e30e16)) (q (w 0x31a21e7c8f50e0a 0x322c335cb270cf6 0x238c47883cf01fe 0x1c14386870b11f2) (w 0x130458843cf91ea 0x2545384b1188fe 0x2ff621e872a97db 0xa843804cb38cfa))) (q (q (w 0x32d633a86450d3e 0x2fda60ecc1d11c9 0x2e425fbc47f0902 0x2a945074cb789ee) (w 0x10ec21e8bce9973 0x48c0a48be29977 0x325e5528c9697c7 0x32f645884bb0b1d)) (q (w 0x32f265fcba31755 0x15bc35e4cbd8ad2 0x330e13b8bac9983 0x330c2da8cbd0df5) (w 0x10dc10688e4997b 0xdfc65d8bcf10ee 0x330e31b85fa9977 0x4241cd840306b5)))) (q (q (q (w 0x4a40ec4cc586ee 0x15a45ca8c8a998f 0x16d44588bd49993 0x23e41e780ff0ad2) (w 0x33266648bac9997 0x3fe07f83cf1996 0x2f3c46d83d71839 0x307604180e291b7)) (q (w 0x1a7435186791931 0xf3c07f8bee9933 0xf3e340872681ff 0x26aa665c4990c35) (w 0x2f44674ccd8af6 0x1d9c4f088cf811e 0x15ac2c385e50fc2 0x215c2e681771786))) (q (q (w 0x16e42d584d31466 0x166c07f88e91916 0x13542414ccf91d6 0x334e17282c699a3) (w 0x277e24d89df0b2d 0x335623f86d5162d 0x29ca66bc57d0905 0x179a66cc0af0152)) (q (w 0x20dc44981ff139e 0x146c0478cd903d2 0x23a426d85110a32 0x320c66dc12301fe) (w 0x299c24c856b0b2e 0x337607f88e911ea 0x120a66fc57d1355 0x33744754bff97fe))))))) (q (q (q (q (q (q (w 0x10142e94cdd999e 0x1bc53982c70ad6 0x2fca670c9df0a2a 0x338464684fd1622) (w 0x136c332866d05ca 0x23d407f88e91906 0x2fce60084829623 0x333c66e85fd1621)) (q (w 0x277c3f985169623 0x224a3f9c499145a 0x5dc4674c0183ba 0x1fcc0838596919f) (w 0x30023f9ca670932 0x7a6047812303d2 0x3006241867b180d 0x1452550caa10b2d))) (q (q (w 0x137c336806f80de 0x165c2b58cda999f 0x3fc474849914ce 0x26ac2bd8c0099b7) (w 0x17f46464cdd897e 0x338e26d8a2d19c3 0x338c66e8cdb19c1 0x23a426d8c7911f2)) (q (w 0x2c4658888eb01fe 0x169c2cb8c2710ad 0x13546444c278b36 0x333c4ef8a7298f3) (w 0x17442b588ce9913 0x2fd266dc4db1356 0x26ac2e88bf58216 0x320c47a4cdd89b6)))) (q (q (q (w 0x5145af4b119622 0x120c53982810aba 0x131426984dd0066 0x12643f98a2d0a2e) (w 0x45c0874ce1853e 0x205640a85e4821f 0x134c26e89bf1541 0x2a865e188570a22)) (q (w 0x338e18d831d0e7d 0x339643b84390e51 0x29ca673c51b141d 0x2bbc5c3819f0342) (w 0x136c38488e31646 0x2c4407f88e911f2 0x33ae24688b099d3 0x29cc45885670905))) (q (q (w 0x2392676c49d091e 0x111c22a8b97972e 0x33c6019828099df 0x33ce312830b0d1d) (w 0x1fce5e18c850fe5 0x321647c8ce917a9 0x278265ec6c91979 0x299c5af85ab03d2)) (q (w 0x275c2414ce98932 0x215c29a853b0b72 0x2ebc5e187f3106e 0x275c2b48ce893af) (w 0x275e3f0876711d6 0x17ec674c5690d69 0x1b2407f88e913ae 0x2c4447b8c85197a))))) (q (q (q (q (w 0x336417880e493af 0x32ec264856d0e4e 0x2cc458b86b511b6 0x16e42fd86ff0df6) (w 0x14bc42b87f3106e 0x178c0f68bc30a36 0x3fc47489d70bca 0x321465e86c911e6)) (q (w 0x1fce4758b1111ee 0x236e2228451172d 0x74c0fa8ce508b1 0x2e5e26e89dc93af) (w 0x2f7607f88e917ba 0x2a86550851b0bc5 0x15b426084c51911 0x17e462b89bd13b6))) (q (q (w 0x2ac45b24c578932 0x26cc38788e3088a 0x23843f087d90f36 0x2ac455085e49563) (w 0x15a45af812317ba 0x23ac24c8c5711e2 0x23a458887f30dce 0x329443b4aa181fe)) (q (w 0x2c42b7889303ea 0x2e0c16d4ab199b2 0x2f1432a84db090a 0x1afc35a85f50bf6) (w 0x1f643f489b31396 0x1a9445788ed0fae 0x26fa16dc8ef11e6 0x2ac428a8bef09a6)))) (q (q (q (w 0x146c2978857106e 0xb6c2f285e31786 0x23a42b4871311e6 0x1fcc6428aa101fe) (w 0x145216dcb1111d6 0x336453985e389be 0x15b40a285928fe7 0x157c36586b4915f)) (q (w 0x23be675858e91db 0x14ec28b84910fe5 0x14d440e47f399b2 0x136c66c87f30a2a) (w 0x15bc0cf85d28fe7 0x183c013848891e7 0xb6c2cd8bee804f 0x13e434e42db9622))) (q (q (w 0x12262998637145a 0x135445885870a21 0x322c2da853317aa 0x1442550c0ff11d2) (w 0x14cc55b4b6589aa 0xb6c5508b10956f 0x277c40f4aa191f2 0x9dc24186690a66)) (q (w 0x207e477856d0abe 0x23ba57dc53915f5 0x2c445ea88f91646 0x2a8447c80ff11d2) (w 0x1c043668c989543 0x137c40f4b238df6 0x277c5918a730c86 0x157c55b88ef0ada)))))) (q (q (q (q (q (w 0x2a8447b481f91de 0x11a458f88e491df 0x1a84393830b0812 0x215c299867f1786) (w 0x2a862cd85b91916 0x19d43fd8b1d0905 0x2f1615086a29647 0x3fc47486c91541)) (q (w 0x1b245b68bac9543 0x1a84173872697ab 0x120c1bb867f179e 0x207c2fd8c3b0d6e) (w 0x190c5d48b310dfe 0x2a845ea86c90df6 0x2c4447588f711de 0x207e07f88e905b6))) (q (q (w 0x145c53980330c45 0x333c2418ced0ace 0x159e45885f918f2 0x2d3a458c37906b5) (w 0x15a42cc48ef8c76 0x17943f0876703d2 0x145c2888071184e 0x120a550c0ff11d2)) (q (w 0x2d3e33f85fb1876 0x2a8424c865104ee 0x9de37380ff11d2 0x48c1d18b8b10ad) (w 0xcfc5338b5f137e 0x30ec3cd86b90bf6 0x20743f086cf0abe 0x146c29985e70906)))) (q (q (q (w 0x9de07f88e904ee 0x159e33a85670ca1 0x33642b681350b31 0x2d3c328481d8a2e) (w 0x15042b3881d0932 0x2f0c5d78857106e 0x3fc47486e704ee 0x7a42b48afe84ef)) (q (w 0x309c2f287e10ece 0x123428b851100e2 0x3fc47482770a72 0x159e33a8c2883d3) (w 0x123429c8ab10a2d 0x9dc0f48baf106e 0x23a416d881f190a 0x7a658888eb01fe))) (q (q (w 0x1ca435d83ff0b9d 0x203213bc6cf0ac6 0x1f742f442db8f72 0x2a6a35dc68d07ff) (w 0x173a40ec5330a72 0x2a8c5b5481f8aca 0x2c2401881231543 0x6344498a730936)) (q (w 0x29a42e781770312 0x21dc5f785690b36 0x31ec07f88e90bba 0x2a8e47581e911f2) (w 0x3292558c27f174d 0x41c5334b118ade 0x55a5a7c4990b2e 0x40c5af41578afa))))) (q (q (q (q (w 0x13144ed4b8b8216 0x2efc2f44bcf8c36 0x2f562408c86977f 0x18fc613c3df0e01) (w 0x1f5c63e8bd098af 0x336c539875d0062 0x15ac2e8851900da 0x33744d584db0a36)) (q (w 0x3fc474849911d6 0x5dc5f1828098fb 0x2be62e78b5f15f2 0x134c51988cf0a31) (w 0x2be42ae856b0906 0x1b428c48cf8932 0xdc2698a3314e6 0x2fc45a785970906))) (q (q (w 0x1d743eb85e90b36 0xa7c28d84c1119e 0x17fc665862319c2 0x23a4475849918fa) (w 0x123c64748cf81fe 0x23a426d8c8c95f3 0x233c2fe8aa301fe 0x2f8e27e8482919f)) (q (w 0x233e47a88cf1905 0x18325f8c1010391 0x2a844494027804e 0x48c53981470062) (w 0x5dc24c8b5f1716 0x7644e18aa89543 0x48c5ee889311c2 0x12345398599028e)))) (q (q (q (w 0x1af42e486bf0212 0x2a842fd8c3b0d6a 0x134c0bb89bf10ae 0x29a42e789ab11ee) (w 0x15a42cd8cc90b9a 0x2a8c46788eb17de 0x1732467c0ff11d2 0x23de2698a3317ea)) (q (w 0x14bc59087dd0d25 0x270e24885168fbb 0x1734534850f144d 0x14d429d84830ac6) (w 0x336405e8b9a8a1f 0x137424d8a72817b 0x2c4405e85150a2e 0x23e42ee887718f6))) (q (q (w 0x23a447588cf03d2 0x143c41b40bd81fe 0x2c444678bc310ae 0x23a42ee887718f6) (w 0x7a447588f901fe 0x23ac4678baf017a 0x23a466e8c82817b 0xbc434241e981fe)) (q (w 0x304c4eb81d119be 0x33bc0f68a1f0872 0x2f0c42b84830236 0x4c426e8a728a1f) (w 0x6240f58c650ba2 0x143c47284590402 0x7b40f485350a76 0x2f0c42b88db19de))))))))) (q (q (q (q (q (q (q (q (w 0x233c05e80ff11d2 0x4545fc41e991d6 0x295466c88e5031a 0x215c05e81ed03d2) (w 0x23a447588cf1786 0x1c3c47840bd81fe 0x238c58887f303d3 0x23a405e88db11ea)) (q (w 0x233c4e8887701fe 0x33740f440bd91d6 0x2f446d854111c6 0x23ac46780ff11d2) (w 0x2f646788eb1762 0x71a0f4c13502d9 0x2c142f9450f8862 0x20de2d78c008fe7))) (q (q (w 0x28e42f588f71609 0x2f407f88e917ee 0x3fe36b86fe817b 0x2d1243bc67f1915) (w 0x1b4439448cf8252 0x238e368872691b7 0x1a72472c3db0e01 0x23ae33f87250dea)) (q (w 0x194a478c5810dc5 0x47a47bc4c5054a 0x22a47cc4830b6e 0x17e44ed49d189f6) (w 0xdc083824893af 0x289e24d859693b7 0x295639b8779056d 0xb64277857506d5)))) (q (q (q (w 0x6d60db81b50522 0x24220dbc1851169 0x16cc2cb42918cd2 0x136c2b785d285b3) (w 0x13be2ee8b7e86d7 0x19b22bac3c3121d 0x172c28c4a738bf2 0x165c2bd89e08a33)) (q (w 0x6da550cb090936 0x1c2447d41b7830e 0x2bc63a18af09547 0x2dfe2d383c318a5) (w 0x1cf25cdc78105f5 0x11820bfc17f0302 0x1cda5d7c3bf082e 0x29925d8c30d0622))) (q (q (w 0xc441294a658a8e 0x5445a4bc3861a 0x28b25eec011002e 0x17e461c4bef89aa) (w 0xde61bc872897eb 0x1a725fbc3010d41 0x42c2e64bf98c2a 0x26fc42c4c138ba2)) (q (w 0x3196139861c98a7 0x142263dc6771609 0xb6c61a4a5d94ba 0x10d42188bdc85b7) (w 0xc5c31389b4986b 0xb9c175872a936b 0xa1e14f828698fb 0x320e05780a91169))))) (q (q (q (q (w 0x2f9661985f917c9 0x32161a886cd0d6d 0x22a643c2e70d41 0xbb60e481cb05da) (w 0x32261e983d917b9 0x28cc646c48f0905 0xd2c38486c6991f 0xd9e1b3878f101a)) (q (w 0xecc52685b910c5 0x203610588728f1f 0x326624d80af0a2d 0x165a65dc1231405) (w 0x29ea65ec58f13b6 0xbf266dc25b0646 0x2bec50247898f12 0x13dc2a945118a22))) (q (q (w 0x29065208464940b 0xd6a66ec1050499 0x1af435a8ce186fa 0x279e2b689e699cb) (w 0x1662508ca110a2d 0x33ae2b58b019602 0x1af2676c9b30ddd 0xdf435e4cef8ad2)) (q (w 0x2a9a67ac5690d6a 0x15a46724cf785a2 0xc7c5788ca899f3 0x29061d98a4095e3) (w 0x186c311829f0501 0x103c104846299f7 0x1e3e3c7890299fb 0xc544b185411085)))) (q (q (q (w 0x66c5564cff862e 0x19b46698664955b 0x3406262862099a7 0x188a681c14310a9) (w 0x124c2414d058932 0x342624c8cfa9a0f 0x20ea685c4db0cd9 0x19bc3344d0d8632)) (q (w 0x34463bc87369a1f 0x2d7a5e4c3171791 0x284624c8af51422 0x165a3c0c78105f1) (w 0xe4a689c4c50976 0x188a68ac7a51476 0x174268bc033006a 0xab46874d198312))) (q (q (w 0x346e28d86909a1f 0x173a68ec26b12bd 0x18dc30e4bdf97be 0x1ec03e8aa69a3f) (w 0x1f6321869c80f7 0x1b24645867b0e49 0x19f421687269a43 0x2cc45058377104e)) (q (w 0x1ad40868d210dfe 0x19b2690c6c90d6e 0x2b2a691c66709f2 0x28c4194acb862e) (w 0x24c4204d25812e 0x1a4a693cd25113a 0x148c35d4d298a4e 0x347668e89028d77)))))) (q (q (q (q (q (w 0x29762918a5d0bd1 0x24b444c81ff1079 0x229c0be88889a57 0x17742f24d2d9242) (w 0x34c60948a709a5f 0x120a699c6790ccd 0x148c28448ed91da 0x34de18b892a9a6b)) (q (w 0x34e649580a31131 0x34ee00a80110fc5 0x5c00a80111171 0x4400a87d49a7b) (w 0x5c45e4d3f802e 0x1bc26a0c011002a 0x17e43114815902a 0x35162fc861c9a87))) (q (q (w 0x199a6a3c7e90c1d 0x352e15c8d498cfa 0x1b7a6a6c56b0b9d 0x19e453d46df8e56) (w 0x21e04380ec9a9f 0x27126a8caa50d45 0x14226a9c2110a5e 0x19d434f4d55905a)) (q (w 0x17c427f81d09aaf 0x356e2b68b009ab3 0x35761ea83db0021 0x38c07584ff0119) (w 0x164c5c0814c9abf 0x15142a584829ac3 0x359615c8d329ac7 0x359e27081910ba1)))) (q (q (q (w 0x35a6259801f0081 0xb4c6b4874b04a5 0x15623a5c0cb019a 0x154a2abc55708fa) (w 0x148c2f345598902 0x35ae313868e9ad3 0xcd469f4d6d862e 0x1440b64d6f865e)) (q (w 0x55e0ab8ab69ae3 0x301633a8c05152d 0x321a6b9c6370d3d 0x1a043954c878d02) (w 0x35d41738c289aeb 0x326c4524d778d02 0x10245028aab0566 0x21cc104842d112e))) (q (q (w 0x20cc18a8d27087a 0x35dc39584371132 0x18542c74d798d02 0x22946998d4f0d3e) (w 0x15f436a8aab0566 0x35e455287250b02 0x102412d8d27062a 0x10b444b82e705c2)) (q (w 0x10f443988330412 0x1a0439584371132 0x3c0d185ce9a9f 0x185c18480710182) (w 0x10b41708d331506 0x1cac173869f087a 0x2a9436a8cdb0afa 0x1a046a788930e4a))))) (q (q (q (q (w 0x150c392857d1686 0x2292060c681154a 0x3045028c9b0e1e 0x35dc395842d112e) (w 0x55c53d40c18d02 0x3042998bf30e4a 0x35dc39582e704b6 0x1d40d140c18d02)) (q (w 0x29dc0abc5cd0b9e 0x2efc2d388511507 0x1afc455869f0c4a 0x8345f987250afa) (w 0x153c2a3889f0906 0x10dc43988990182 0x1cac216843d05ce 0x306340851b1aee))) (q (q (w 0x336e36b84290e4d 0x1c926a7caa50bd5 0x31b42f44d7790ee 0x1a7a636c7ab1442) (w 0x83463684630616 0x1cac204842f10e6 0x31b6322859b10ee 0x31b663684451131)) (q (w 0x227c587854311d5 0x1c2c4544c6d98da 0x2cc445286c91af3 0x32c469f8c6d196a) (w 0x35ee38688a898db 0x2cc463688970d92 0x1b5c1bf872898db 0x35fe33a87269afb)))) (q (q (q (w 0x1b5c6becd7d0dfd 0x31b66368d3f1b03 0x35de63686f51aed 0x17a2475c8eb1915) (w 0x2a9444f8215146a 0x166c3958b1d0812 0x1a6441988990a36 0x23ac1858d6f0666)) (q (w 0x1a6443b869e8d33 0x1a666bb8c6d1a7e 0x21dc475c6d70e49 0x120a34ccc6d0d32) (w 0x64c2e748778a9a 0x2c7621d8728946b 0x26f2636c65d19d1 0x334a6bbc4c50972))) (q (q (w 0x9d4139835b0026 0x1b345bb8d3f04eb 0x360e2fc86b50d7a 0x34fc31d82750c39) (w 0x19b45f282e516ee 0x173a13ac5f91866 0x361e0868d858212 0x361c6c4c49f0fa9)) (q (w 0x15b43ea4d8b80ee 0x1af46c7c49f1b1b 0x362e2fc80771b16 0x36462b784e10fa9) (w 0x13842b18d851b11 0x348c24984831122 0x9d26c2c5f91b16 0x157c61d86b50da6))))))) (q (q (q (q (q (q (w 0x9d62fc84811122 0x363c13a8c9d1775 0x361461985f9093e 0x36143368aef00e6) (w 0xc2c07342758bf2 0x327617f82f91a4e 0x142c29386a3114d 0x361607388331a4a)) (q (w 0x360a13ac49304e9 0x34fc31f861d0076 0x9d42fc8c3305ca 0x1b2c2418d2309ae) (w 0x124c2fc82750d9a 0x363c35a403b9b1e 0x296201dc5f90076 0x2e9469f867d141a))) (q (q (w 0x1b2469086b7069a 0x31b43364a0d8bf2 0x17e401d82bf0cce 0x319c1ce870098db) (w 0x1b2c24184b90c7a 0x34fc15f8d2318da 0x9d401d834d174a 0x113c65f439d8bf2)) (q (w 0x348c24184b90c7a 0x1b2c366835b16ee 0xec009800d0bf2 0x17e4674839d04ea) (w 0x36145128c9c873b 0x2a144498299053a 0xb9416180691a7e 0x1a6131889d055a)))) (q (q (q (w 0xe744488d231a0d 0x12140344b778bf2 0x1dc6198ac50932 0xafc69f863f0c3a) (w 0x1b34506803b16ee 0x17e413a839d0d6e 0x120c53e8ba280d3 0x187414c80690cee)) (q (w 0xafc6198d3f0c7e 0x22443668b7700ee 0x9d401d839d0d6e 0x18e4241403b8bf2) (w 0x11f45f240698cee 0x9d636880690ca6 0xd3435b88910d9a 0xafc6198cfb1a7e))) (q (q (w 0xa7c00680770586 0xec4de85f90c46 0x43413e87d4857f 0x321435a86b7058e) (w 0x9f4163439d8d9a 0x1adc08683510faa 0x1b4c13a4b778d6a 0x198469f839d16ee)) (q (w 0x17e4311829f05ca 0x9d615f803b137a 0x2f9613d844d058d 0xd2c3c58bb105f1) (w 0x1e6c1cb839301ee 0xed4377881b0e8e 0x228444784451132 0x1a9444982c707ce))))) (q (q (q (q (w 0xab413189bd0c4a 0x225445586bf06c2 0x97c1ce8b7717ca 0x17e401d8623057e) (w 0x3dc13e8d8c81ef 0x2ddc36986d11776 0x17e4311825f073a 0x1f5207bc2bf0076)) (q (w 0x208e086839d9046 0x224437286f51979 0xaf415f88230d6e 0xa7c07b8d3f0e26) (w 0xec4de85f90c46 0x3c1ab8cfa9047 0x33041cec623073a 0x34fc15e82bf0572))) (q (q (w 0x17e4311829f01ee 0x1a825bbc03b137a 0x2d8c44f40c18182 0x14bc44e88511132) (w 0x1a4c69483bb076a 0x27044d987ff0dde 0x20cc18c82f90f06 0x345c13f80e7112a)) (q (w 0x2ddc26084c90faa 0x22ac06088a70ca6 0x1afc41188ad0d92 0x224c1ce86b70d7a) (w 0xb7c17182b9057a 0xafc13a80f71a7e 0xa7c1318625055a 0xec4de85f90c46)))) (q (q (q (w 0x168440786c68183 0x1bcc377830f0e7e 0x29fc409868f1402 0xeec1c987971476) (w 0x33ec01b817110a2 0x98c450888f05ea 0x364207bc8950c46 0xdec07b889304fa)) (q (w 0x1adc19f834d06ee 0x13241b086d10d6a 0x229c3298bcf1a7e 0x283433a867d1156) (w 0xa7c31286a50e26 0x19b401d89bd0c46 0x17e406086670cde 0x9ec227835a81ef))) (q (q (w 0xc64546427584be 0x137c07388331a4e 0x26f4312839d158a 0x19b401d862304c6) (w 0x17e406086670cde 0xee4688427b9126 0xe4c02f82b7075e 0x1d1c3cd82f905fa)) (q (w 0x20cc18c868f1012 0x225467d8d1701ce 0x224c13d83e706aa 0x1b9435b833f04ea) (w 0x194c23f84c10992 0x1954450888f1156 0x188c14f82630c4a 0x229c337803b137a)))))) (q (q (q (q (q (w 0xbc417582cd04be 0x199c07b8d230d0e 0x23b202fc5f90182 0xec4de805f0c7a) (w 0x17e2fc80c11a46 0x1a469f86d3186d 0x188c14f805f1a66 0x304333803b137a)) (q (w 0xd4c448405f8bf2 0xa7c69980691a7e 0x199c01d89bd0c46 0x3de02f85f90182) (w 0x9d623f86cb13ad 0x2eec13dc63d0905 0x1ad469f867d04ea 0x188c14f810d06a6))) (q (q (w 0x348c333803b137a 0x3dc02f85f90182 0x34fc33e86e480bf 0x97c368868684eb) (w 0x2244241863d04ea 0x348c07b805f0d6e 0x188c14f80c10cce 0xee2fc803b137a)) (q (w 0x22b202fc4db0a29 0x3de44b80c18e12 0x214213ac4c10ca5 0x12042aa42bf8b4e) (w 0x12ec25042cd88fe 0x140404542e38b1e 0x72c0e8872b00ce 0xccc1968d3e869b)))) (q (q (q (w 0x4141d18ce086a7 0x30e42af85930d6a 0xec45443779122 0xe760f78cc68077) (w 0x357400a80171021 0x1c022d0c3db07aa 0x1f1a369c58f0976 0x203e26882b70efe)) (q (w 0x208e2268455112d 0x27e44198215113d 0x23b64df81749127 0x11c40e8808501b6) (w 0xccc1968bdc937b 0x240427d851493f3 0x23c0518b3301ca 0x19ec3954a0d91c2))) (q (q (w 0x17744848911151b 0x1f5c17d85e50566 0x76c3b1875d0f0a 0x2b160fa817d0b36) (w 0x240419880590a2d 0x23c0518b33141a 0x225422488e108de 0x17c448140598896)) (q (w 0x11a4237830b158a 0x112c44a844911c2 0x16e402c844511f6 0x242c2918900941b) (w 0x93c33b8b8516c7 0x174460986690322 0x24242f48d2309ae 0x1f5c17d82ad0566))))) (q (q (q (q (w 0x166c3b1875d0f0a 0x174427d81cc96ef 0x7ec5bb81db02ee 0x283443c85f11206) (w 0x11a4237830b00b2 0x112c44a844911c2 0x16e442c844511f6 0x2dde035808c941b)) (q (w 0x2402506ca0d1915 0x23840518b330a6a 0x76c5cc88788a6b 0x1f843b38535158a) (w 0x13fc48181fb0bd2 0x16e464585b110b2 0xc2c2cd8a0d0a36 0x1124470846908de))) (q (q (w 0x111447d844b112a 0xab41598290941b 0x1a4c404874705f6 0x14d428d84f709fa) (w 0xcac2ad429191c2 0x120c36c85ef17ba 0x130434d890b0522 0x2254224846f0616)) (q (w 0x1bfc22288fb0896 0x283438082a50c4a 0x73443c429188da 0x76c29ac17702fa) (w 0xba434988090ece 0x20e419e81ff0a5e 0x1a6e485830b1666 0x1b34562c70d1219)))) (q (q (q (w 0x111447d8bdd1733 0x1a6e195869a97cb 0x2254224846917ca 0x1bfc22288fb0896) (w 0x11b438082a50c4a 0x283414885f31206 0x1b642414be588de 0x2f944fc86430db3)) (q (w 0x11b450687010dfe 0x2e665cc89f897cb 0x5dc0be81cb10f1 0x2d6c43c4c3383b6) (w 0x1640b789bd0246 0xe245f284691866 0x2e64152825f067a 0x1bfc380846f0522))) (q (q (w 0x111447d846d141a 0x166224844b112a 0x19c44808bef1211 0x29fc349868f0a46) (w 0x28c0ef416f8ec6 0x21e44de88588ce3 0x5bc02c81f503f6 0x1b5c1c4833d1222)) (q (w 0x1894234830b04be 0xa945f2847d0c9e 0x17cc4818b991216 0x1bfc380846f0522) (w 0x111447d846d141a 0x166224844b112a 0x1640b7c69b17b9 0xa442f989031732)))))))) (q (q (q (q (q (q (q (w 0x1bfc3808625054a 0x11a4236846f141a 0x23ec22588950892 0x27e40b74059888a) (w 0x12cc2b987ba82df 0x179c012817f09e6 0x76c06580cd1642 0x1d4451082fd16a6)) (q (w 0x202440387470ece 0x2ccc41c852f0d26 0x22cc47f816f0662 0x27e4485830b120a) (w 0x1e429a416f91c2 0x1d3c3a280cb03b6 0x242452c8ac480f3 0x1a4415682b30cde))) (q (q (w 0x1e43c3880705f6 0x238459988390a5e 0xcac1988bdc80f3 0x1e4313890682ff) (w 0x27e4485830b02de 0x5dc509407982fe 0x15c43b7416f83b6 0x9bc3348777133a)) (q (w 0x189c27a801f0cde 0x334348862d0c5e 0x17c428d86930196 0xab415989090bde) (w 0x1d343c282fb05fa 0x240c0b7876314fe 0xc2c48288ff00f2 0x111447d846908de)))) (q (q (q (w 0x243c4fc890b11c2 0x112c44a8b3300b2 0x1660bf88390892 0x1e627b84fd0cd1) (w 0x7dc4818a2f10b1 0x2254237805903fe 0x1660bf88390896 0x24020b7c11902e9)) (q (w 0x123c59642918146 0x13d604c873c89e7 0x2b1229ac6db1639 0x1c2448887290da2) (w 0x16422288fb08d2 0x15c60518a5c80b3 0x1ca4317c6db0905 0x1a6e12f8a8509fa))) (q (q (w 0x1cac39484fd1605 0xf5c0b749bd897e 0x7940e349f98b7e 0x4640b7816d06fe) (w 0x4c409b88b483cb 0x283621f872a8263 0x2742542c2210be1 0x111c02c49d180d6)) (q (w 0x2c0e0598cd880b3 0x34aa5a9c3cb1911 0x4e409848939126 0x4e636787248263) (w 0xd9a413c017104d 0x16b45da43678d52 0x1e3e22d878e9733 0x792369c5b50da5))))) (q (q (q (q (w 0x180c31441e5842e 0x18a61098b7e842f 0x2dfe4b481f51119 0x224644886e50d6d) (w 0x68a5dac0311811 0x17b25f2c00d001e 0x81c43e4bef9ac6 0x187463386529813)) (q (w 0x25fc31389929867 0x199403b82c6986f 0x2440664c678cce 0x313e62786328123) (w 0x22aa636c3870df9 0x348c3434c898c4e 0x189c4c746878cce 0x189c4c24c9d92f6))) (q (q (w 0x5c4024cbf92ee 0x164a663c011002a 0x40c0a64cd98afa 0x1406280808c99c3) (w 0xf3a695c55d1685 0x3326aec6810dbe 0x5c12747f98ff2 0x9226c1c011002a)) (q (w 0x15f43714d85802e 0x212c29389588dc7 0x1e863b687a09b17 0x1bba6c6c4d31609) (w 0x15a45c04d8f8c4e 0x5ec0bc873c9b23 0x36560c985d09b27 0x1c0236fc6df0e4d)))) (q (q (q (w 0x1ee26cbc4c1097e 0xc644194d9989ce 0x367608187d49b37 0x2bba6cfc3470729) (w 0x340a6d0c07300ee 0x2d043944d03828e 0x5400888109683 0x441254da3802e)) (q (w 0x444624da5802e 0x24026d3c017002a 0x1a7a6d4c95304d6 0x1a8a6d5c6fd0e46) (w 0x19146d6c701137a 0x19fc3954daf8666 0x190c39486d50906 0x1a5c37e4dad9b5a))) (q (q (w 0x2eaa34bcdad0e4e 0x1c2c6d14db18c6e 0x4469d824b158e 0x1b5c6c18017002a) (w 0xcb46d786970d92 0x1c3469e46979b5a 0x295c69d84251b5b 0x10dc00b8d83104e)) (q (w 0x1bf26d7c6970866 0x19146d54db38d92 0x1a5e34b8daf0666 0x368c38784451a79) (w 0xf6c1ea86750d02 0x2b1c2d04dab8d2e 0x92c52b8d3b0e16 0xf541ed8d83049a)))))) (q (q (q (q (q (w 0xf6c1ea80110d2e 0xf541ed80150d2e 0xf6c1ea80170d2e 0x1bdc1e743d58d2e) (w 0x10dc19686970d3e 0x2562196cdab07aa 0x1c2c48f43d5812e 0x9ac30845a18e1a)) (q (w 0x5c00888c68c23 0x4a44334697802a 0x7ec42146f784d6 0x5c69d4dab83ee) (w 0x36be1358a749a77 0x289617d8a250a11 0x36d6487826b12f9 0x173a6dbc5410d45))) (q (q (w 0x13144ca4db98ad2 0x12fc4ca4dbb8976 0x28c4e74dbd896e 0x5f41ce4dbf9ad2) (w 0x1bbc353860e9b83 0x183c35f8b188d4f 0x1d0457986ef13fa 0xaf46a44b199366)) (q (w 0x37162b486b89b87 0x11826e3c31708c5 0x23926e4c3b303f2 0x28c4a748e58c7e) (w 0x37360518a749b97 0x373e18a809314e1 0x266657489991269 0x369a574c2a10675)))) (q (q (q (w 0x2f226e8c3d707be 0xf9251fc3b3147e 0x19d43e943e584be 0xbc417580e88fa7) (w 0x375604981da9ba7 0x307a6ebc5d50f71 0x105c46b4c1f8786 0x17642ea87ba91af)) (q (w 0x3766270866c8bab 0x375a5b7c5a316dd 0x9f45d34dd78bb2 0xbec010826e974f) (w 0xebc39f4ddb85f2 0x1fc0e34ddd8772 0x37860c98bea9bbf 0x1c7e377871f0d1d))) (q (q (w 0x376e39b87751bb5 0x93a6f1c59b1391 0x415b4de59826 0x15bc56a4de784de) (w 0x19ce27886729bd3 0x276a6f5c4db1825 0x136c5c24ded89ba 0x2a426e85149bdf)) (q (w 0x1bf631b86fc9be3 0x19a26f9c54f0d41 0x37de33b8df589aa 0x19dc6fcc4d70cd1) (w 0x2d645aa85ee9bf7 0x194425d869c9bfb 0x1ee03d80ca9bff 0x1cc2700c31f1a51))))) (q (q (q (q (w 0x18ec6ab4e03825e 0x29fc56c86909c0b 0xfc40ec4e078f52 0xfa45254e098eba) (w 0x13f45aa4a4b8ec2 0x383651c85ea9c17 0x383e2f789bd0be1 0x2a5a708c27d0611)) (q (w 0x16043944e138d7e 0x17c42de8d629c2b 0x1b243944e178bde 0x184c25486349c33) (w 0x4b470144a98c1e 0x12a613084a88c6b 0x2ada701c08f05f9 0x17e46904e1b8daa))) (q (q (w 0x387e59e8adc9c3b 0x1cea363c80b0d8d 0x1a82405c09f0132 0x153c5a44e218cea) (w 0x389631a87369c47 0x17c42f78e0b1835 0x389e29e86a29c17 0x1742714c9f105f5)) (q (w 0x19a2715c66d00e6 0x21da716c2df05d6 0xdfc39348778a8e 0x31145f94e2f8706) (w 0x30f62fc8c3c9c63 0x3302719c6470905 0x2c3c2f74cc186ae 0x385e1198e169c6b)))) (q (q (q (w 0xd2a71bc08303a1 0x273c2f4487590ea 0x38e62428620939f 0x60e00587590305) (w 0x7743acc9f105fd 0x38ee28d80e693e3 0x3e612280f910e9 0x286a20fc7a1083d)) (q (w 0x1c144c147a18126 0x107444048758e0e 0x26c05081829c7b 0x390632487009c7f) (w 0xb9c6b94e438906 0xc543d04e4585de 0x15e26480568f43 0xe52723c63f0c41))) (q (q (w 0xecc41747938f26 0xcd43514e499072 0x2252725c5410c8a 0x15d442c42918522) (w 0x2bac42e4575955e 0x98c71c4aeb955e 0x393605181dc9c73 0x1bfa6d2c0151b49)) (q (w 0x364a727c6d707ae 0x19ec6fa4e51813e 0x394e18b89889beb 0x395602783df02e1) (w 0x1f5a668ccd10cc9 0x10641294d479a8e 0x27bc23183c1077e 0xcd44134e57862e))))))) (q (q (q (q (q (q (w 0x1c2c4ac4e59865e 0x25c5554e5b92aa 0x2a043b14e5d862a 0x1dc3308c409503) (w 0x2e3618b8b8c9883 0x381272fc4e10cd1 0xc5c69c4e61866a 0x3f42c181209cc7)) (q (w 0x222420e898c81fb 0x35a451189ee9ccb 0xb44147841e9ccf 0x175c3dd4e6986d2) (w 0xfac17d4e6b8bb6 0x181c30186ec9cdb 0x39be14c869e8c0f 0x28f2738c6370e01))) (q (q (w 0x39d638e8e738e2e 0x38a73bc0830399 0x27bc7324e79809e 0x17744454e6588c2) (w 0x263438489209cf7 0x39fe38689589cfb 0x72a73bc43d1ced 0x122a740c1190876)) (q (w 0x11d446544a5894a 0x166c2c24e8388e6 0x3a1e33d86689d0b 0x5aa3cac7950731) (w 0x8544184e89809e 0xed44ad4e8b841a 0x46c0ba4e8d9202 0x4400b87fc9d1f)))) (q (q (q (w 0x10ec69e4e91802a 0x5c3f24e93887a 0x5ca74ac0150022 0x19ec6684e97853a) (w 0x33547214cd18906 0x3a660fa887c9c87 0x369274dc70d1225 0x7d443d4e9d85be)) (q (w 0x34f43878da29d3f 0x248c38789829d43 0x10dc6ae4ea38b42 0x3a9e38589869d4b) (w 0x3aa648b870f12a9 0x24744908d8f1249 0x10dc2198d829d57 0x3abe2dc8a509d5b))) (q (q (w 0x3ac6492870f1309 0x3ace452870f112d 0x3ad60fa81ff1061 0x247a6cdcd9b114d) (w 0x1c1c4934eb78e12 0x2dfc4564eb98e1e 0x23ec38789089d77 0x229438388ac9d7b)) (q (w 0x3ad440688329d7f 0x245c0518896901b 0x343668689209d6b 0x237a760c1f516b5) (w 0x2642761cd3d0e12 0x3b1e3868ec58e12 0x3b1c49387051245 0xab433789ec9d93))))) (q (q (q (q (w 0x3b2e0f8888293db 0xc6441d817d1061 0x17f46224ecd9a5a 0x3b4627082549d9f) (w 0x3b4e10081fb10b9 0x3b56100821310a1 0x213a76bc43b1a81 0x21ca76cc1fb03ea)) (q (w 0x3b6676c8851040e 0x3b6e43085a712b5 0x24926bccd791149 0xf2407f4edd8b4e) (w 0x3b8631389309dbf 0x3b8e43885a71325 0x214276ecedd10b5 0x20ba772c1ff0422))) (q (q (w 0x3b96772883303f6 0x11c2773c6211239 0x34ea774c22b0656 0x3ae475b4eeb8862) (w 0x3bb626d8cd29d6f 0x295a777c5411095 0x1c3c4904ef1904e 0x97c7524ef39302)) (q (w 0x3bd633a8c669d4b 0x3a9e43a8ea71321 0x261a77bc51b1659 0x25da75cceb91d6e) (w 0x2eea77cc91d0e1e 0x337c4ff4efb9872 0x1b9666f86e49dfb 0x1662774c4351dd1)))) (q (q (q (w 0x2f3c2cb46198c32 0x3c0624085c89dff 0x3c0e0a2814b049d 0x212a782c51b1459) (w 0x264a783c9590a4a 0x3bfa784c9250e12 0x37b45164eff8932 0x332c5e7827514ce)) (q (w 0x273a13acc330932 0x8ac23849cf8a46 0x14946aa4bcf8846 0x37b624c85969aab) (w 0x3612785c2c50cd9 0x24826c2c0150022 0x12e42e44f0d966a 0x2782787c5930b32))) (q (q (w 0x33643704f118932 0x8ac0e54cd9959e 0x2ee62428bb89e27 0x316a78ac2eb0679) (w 0xc643ee4c5b89c2 0x3c6626d8a2c9e2f 0xbea78dc24b0cd9 0x89c2384a07940e)) (q (w 0x3d40c14f1d8846 0x66c6dc4f1f80c6 0xf561ea884a9e43 0x3f2280c2f10a01) (w 0x1c4c75b40fd8712 0x266617a89989d6f 0x3a4a681c13b1a05 0xcb47524e93885e)))))) (q (q (q (q (q (w 0x313e3018c4e9d4b 0x19ca6aec25f1ab9 0x8946fe46058c0a 0x1e860fe87a08ce7) (w 0x366a6e7c1fd1b9d 0x9141a04d9b9d9a 0xb6e30382da8683 0x13ba3a5c2430e95)) (q (w 0x149428444ef841a 0x156623f85589bfb 0x1f72766c2e51b49 0x249441d83190c4e) (w 0x18ba3eec921123a 0x2cb2317c72917aa 0x337c1664f23890a 0x1ca456786e10bd6))) (q (q (w 0x3c9e386883a9e4b 0x1c3442d4f299096 0x216a796c86d1e57 0x20c2797c8690e1e) (w 0x2d744284f3183ee 0x22b40f7888c96bb 0x3cd621884709e67 0x3cc65ae81ef1e61)) (q (w 0x31ce2f785bd18e5 0x17ba524ca490be1 0x26e44e54f379836 0x304c3f14f399ad6) (w 0x210c765889e9e77 0x1c144c6480d901a 0x3cf638289929d97 0x2fa279fc1ef1105)))) (q (q (q (w 0x2c142504f41890a 0x9d27a1c5691766 0x332c6828eff053e 0x21b40f7888a84eb) (w 0x3d1658285ee9dff 0x80c4194f478a8a 0x2d767988b5d10e6 0x34ea6bdcd7b112d)) (q (w 0x2472798cd3d0e1a 0x3d2e4bd8f498e1a 0x3d3648c870d12c9 0x26247a7c70d1241) (w 0x3d4e38689249ea3 0x1c3c4b04f55931e 0x26cc16d4f579232 0x3d66198847085b7))) (q (q (w 0x15a47adc4e10b99 0x3d7e2708aee9ebb 0x3c3a343c24b0d0d 0xd5c0a286b90b02) (w 0x294a7b0c56d115e 0xf0c4da4f63828a 0x22f43f288551ecb 0xf0c42a4f678fbe)) (q (w 0x3b5444c4f69917a 0xa741424f6b9da6 0x846108883c9edb 0x70e07581c301cd) (w 0x398e17c8e6305fd 0x26cc4f78ee10de5 0x17a43f087d90f5a 0x244c109885a9dc3))))) (q (q (q (q (w 0xe9c12e82849edf 0x3ae2372cefd0dca 0x3d847b58f671eba 0x178422380bd08aa) (w 0x3bf6229844d1d92 0x3bf476e87091dc5 0x1c5c58f4efd889a 0x115445347178e32)) (q (w 0x11347644f618402 0x24ec38489129ecf 0x3dce4d58b009ee3 0x3d9c75c81410ad2) (w 0x377a77ec44d1dfa 0x1d740ee4ddf844a 0xc5c29180a30dd6 0x3dde337872c9eeb))) (q (q (w 0x3de62468a330905 0x395c2f285770f71 0x26cc3d287d71396 0x1d843ae85290a5a) (w 0x118a7bdc1d916d6 0x34e44e747818f02 0x22642d387731256 0x21824e7c12310ba)) (q (w 0xf0c42887731eea 0x3b6a7bec123136a 0x169c4288f750ee6 0x3dd44a94f7f8246) (w 0x3dfc7be88a30ee6 0x2f42238149139e 0x1dcc42049cf8246 0x273e0a089ce9eeb)))) (q (q (q (w 0x178a1ffc3ff0d25 0x36e449b4f7d8152 0x1c3449b4f7f8e1a 0x3dfe7bf89129f03) (w 0x13747be8aef1d45 0x1c3c62f89549f07 0x148c7ba8f83122e 0xc5c78b83ff0a36)) (q (w 0x39fc48b4f758c4e 0x15a462f8ea29cff 0x2f47ba859b0b26 0x3e0e2b889529eeb) (w 0x3e162e884cd09ba 0x164c2b4870d12f5 0x24744518f850b36 0x273c22a8f7f1eea))) (q (q (w 0x273e22680bd088e 0x24ca108c21110b9 0x17442708f758e1e 0x13847594f7f9226) (w 0x3dfc10084550ba2 0x273e2268447139e 0x169c42e814114a5 0xdac49b4f7f8b36)) (q (w 0x3e16387870d1266 0x1c342e9856f126d 0x34e44958a5d099a 0x2f422a8f7f1f0a) (w 0x174e22388bd1226 0x13c73b8ed70395 0x20c21e81c69daf 0x5ac1e383cd002e)))))))))) (q (q (q (q (q (w 0x7d443e81151dae 0x3dac44988990266 0x22f42e981ed08aa 0x113477e85e1088e) (w 0x8940b54133939e 0x3cba76bc1150ba7 0x3da44308f2d06d6 0x93412483a686d7)) (q (w 0x17f47768ea29ed3 0x1af457285fa9eff 0x3e167bf83570ade 0x245c3868db912b1) (w 0xdac0a08f691f0a 0xffc1d483c30a46 0x2f43138317136a 0x9646dc8f3086d7))) (q (q (w 0x166c7b1825504ae 0x173a1b5c44706d6 0x1c344bd8f858ade 0x11341b5891d0fbe) (w 0x1f521b5c133139e 0x2c446bd4f8788aa 0x3e1c22a887308aa 0x4cc1b5820d0402)) (q (w 0x24aa099c44d139e 0xdae28d85231efa 0x202c3ce81250789 0x1d9c129876903b6) (w 0x1f841b68313061e 0x2efc77083ff16d6 0x3c5c41e836b0bd2 0x189c45d892f1252)))) (q (q (q (w 0x317442e436b9262 0x22641b5859b0b4e 0x1c3449989370336 0x5dc05e838d0e1e) (w 0x166c2c9436b9226 0x1214596892a86db 0x2efc4e9851b0a46 0x1af435c85f50d7e)) (q (w 0x1c3c3868933126e 0x424081810b06da 0x189c489836b117a 0x64443e436b9262) (w 0xdac22a889903ea 0x1e7674c8898878b 0xf1445e8197031a 0x3dec427436b86d6))) (q (q (w 0x2194429885f10a2 0x48c0a089b50786 0x1c3c02f8846878b 0x39a3eec7dd1082) (w 0xe9a4e7cb711eda 0x256433685cd0d66 0x245c387870d12aa 0xf143ee89cf0a2a)) (q (w 0xffc1d4851b0a46 0x5dc31389b51e2e 0x1cc0338075062e 0xdac03681910336) (w 0x4cc22380bd089a 0x17342b4897a878b 0x1d41e2891d0e1a 0x3cba1e2c133089a))))) (q (q (q (w 0x1f760a08f2d1eba 0x15a42fe866d1d45 0x166c2d387dd0b26 0x4cc03a8073078a) (w 0x50442a43c5889a 0x3c8c4e947dd8206 0x1ae42fa85fb0d7e 0x1e9a4e7cf7f0d7a)) (q (w 0x303423185d705b6 0x24f4440870d081e 0x42408589cf122e 0x3da216dc6270346) (w 0x1f7422a82db031a 0x146c29185290a5a 0x26d41ff83a90786 0xb6e18b87130c4e))) (q (q (w 0x26ac45184cd1f05 0x3be408581971826 0xb6e05e82db0fbe 0x15a445c870d0fc5) (w 0x169c3ee836d0216 0x4cc1b583c505b6 0xb6e2238efd089a 0xf1622a819110e5)) (w 0x11543ea818d10e5 0xb6c1068201078a 0x1134223813306d6 0x267)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14647012050793696149510),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(17,100957333674368742474727496),(19,108210888601076362436526152),(29,1058472916629209118),(41,954875282531164297),(43,1049431081818857606),(44,12953460790),(47,129206576603278),(48,55497419007051623021921723318199173186),(52,8892398125847945208020),(55,936862535503929483),(60,129206643695786),(61,203543699298603833271004418297796624095009789440016390),(62,1121528814205796553),(67,62871706577759590912499848),(72,673463562802440916150167601159),(94,1425454),(96,138549068783646),(123,138550948642846),(124,282270278373146871828672757766),(125,534854176828936409132123234440),(126,134700644655253),(127,1139547609419415733),(135,64383048328715367900954771),(152,716156463526002742),(153,5030631862444458167543035702681697),(156,139104530301141),(171,945858186933665938),(183,65288783476248604570755208),(191,7121262966551994310710),(193,163425615864559321056148537350),(218,212523165492200682788326650029407069528578917757329434),(219,6715331001493094449206),(225,62871116281940435107168392),(235,299598114081900267279946555406),(241,123709554942103),(242,65288672696703320975310984),(244,7969714099905478418568),(264,7084234350619175419937),(267,2454431560583041301546289728946210),(273,127007687368839),(292,91819019944070),(293,94018043199622),(294,98416089710726),(295,124804368777350),(297,14905419600110310195234),(298,92918531571846),(299,95117554827398),(300,99515601338502),(304,194621209395299),(310,10847144907794660253702),(311,10847144912192706764806),(314,1117024664487215311),(315,1139544311555858619),(317,1121524415823773900),(320,819750800968704134),(321,1035927981531660455),(322,1035923583082487942),(323,1049465169229701254),(324,1035927981531652230),(328,7600878300365559554063),(337,7637749276568598986887),(346,10994736874783114616842),(347,10994736881380184383498),(351,5829855740962542395422),(355,837765199746654346),(356,1053953924913266859),(357,1053944578930204810),(358,1080981022584717456),(364,123708346933398),(369,1049465171511754958),(374,61661120465599488792330378),(406,139104932995265),(416,2028404386284037923462673126735878),(421,11289920815357093109778),(422,76471494841104117466824848),(425,8892199937224012447774),(429,837769598330101906),(430,1089971177462849682),(431,1089973376620322962),(435,1819518576525467666),(438,14094090329),(442,127243722429311588778786836),(443,133605831123130),(444,139104596959411),(462,10551785325185745502233),(463,837771247530205330),(487,1139544862318100653),(490,8929151952371149299727),(498,1116998273120706712),(511,34155991763778153507848224),(521,7084252354570109820987),(527,2515266397298923014271456770277404),(572,29319845686869884500394006),(573,14794739153262386675778),(580,1121528813870244045),(581,1468229558448218118),(592,1035946675645563080),(594,1468229559052197894),(596,59822521789457141373682874577469112358),(616,1486246156249423882),(631,4612122915974116999197),(633,1058472919985414345),(634,1012654901145611788608533028870),(640,130302598029450),(647,58337349238422802915295372),(648,1085484072322023622),(649,936862535705477262),(652,950373334117474446),(666,139102516584605),(676,127008089825415),(683,1080987069898670224),(684,1008923428546789520),(691,1139543212648112304),(696,279803768576604378913216659487),(698,1116992773347090489),(720,15704998003),(735,136903761952921),(745,55616380669045303128760456),(746,123315045737123898500644930),(751,307039356319737415769300418588),(753,1058460275534053515),(763,136355885244595),(765,15705358563),(766,16242229475),(767,16242262243),(768,1090000867430719627),(770,307042076882487431396084695084),(771,206716307021912),(776,31435871654542306642878486),(780,1040456322586566806),(788,4464548965583463874585),(789,1090003616613032137),(791,76473708765689469635887285),(792,2271889873848535090615370251567138),(793,13282196222757367775272),(794,117570471175457090184601610),(800,1040442028130115750),(808,9150670557827942711496),(821,139103993176251),(824,10551893420373029634070),(825,123705595469969),(835,623994324019996159026714984582),(843,1008905284121591904),(844,9335174030106943537182),(845,8855504623404659998901),(851,931039112868091513011654033446),(861,34156139369260888915304480),(865,13872496542212319518776),(867,14757953769650516557876),(873,136903292166328),(876,1121531011081502901),(879,9335169527061367193780),(881,1135041812513841332),(882,343045836893947557797137409050663523106950),(885,1020099166546597742856454406176),(891,69518842685763405895426071),(894,1121530463808970936),(904,1751968432419323962),(907,37783248837967956473675808),(911,7627097172625338603273428251639856),(920,14351864145614343323654),(921,936862532081139847),(922,14499438098204019736582),(923,14315123789751604543522),(924,2312442300355490579888528234397714),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,3449143),(929,3023169),(930,3514655),(931,3547439),(933,24846642993039092099235815724867576661325478240270),(934,3481873),(935,3514641),(936,3547409),(937,3449113),(938,3514649),(939,3547417),(940,1292558934397468686),(941,3416349),(942,3383583),(946,136905573728409),(947,3547423),(948,14499591230488700059682),(949,14647165183078376472610),(950,14794739135668052885538),(951,14499591248083033849922),(952,1783493629810917434),(953,13892796555),(954,3186983),(956,3186987),(959,3350827),(960,19647258394225192691089440),(962,3481903),(964,34155991687194967395319822),(965,3186995),(967,8265118726203019632697),(968,1819522426829881402),(969,1589801458478759958),(970,16624574905800796888285198),(973,3547447),(974,7084261378814009409569),(975,3383611),(976,2398346971400487747601),(977,80273610948675),(982,3547457),(983,3187043),(984,2028448957264014187361744988487686),(985,1837536825339363386),(986,14647165200672710262850),(987,3187015),(988,14942313105852063088706),(989,15052993570294320398402),(990,3252579),(993,3187019),(996,3023183),(998,3481935),(999,3514703),(1001,9335137998013805895825),(1002,711649014735487006),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1012,3383655),(1013,2941263),(1014,136903694032953),(1017,123709018439840),(1020,111526358554691710335696904),(1021,1139543212648243401),(1022,702641815480746012),(1025,34156139261156903524630560),(1026,1116972981198831736),(1029,122406174417886809864421391),(1030,1008893188419747873),(1031,32039338462688737824694282),(1032,1053922586415644778),(1034,36574286124867380446691360),(1035,3579064710499651502097),(1038,132505312829647),(1039,14295449747),(1040,9187573055923462873301),(1041,12281397278),(1042,118761350127763),(1043,98968060395688),(1044,3416445),(1045,11806208973589243494429),(1046,3383631),(1050,76473708761179823231574216),(1051,76473708765686172778963156),(1066,684627416971264024),(1082,16242262141),(1083,132505379938449),(1096,9298276039463032750258),(1097,1008911880251637793),(1111,133605159788691),(1112,851282596369686674),(1114,819735405792378934),(1116,837749804301860922),(1118,864771402066083904),(1120,24181431311140196295327758),(1122,927821796849270862),(1123,1008886590141939808),(1125,23879015370781403396653070),(1127,16926990841650492131713038),(1129,1139544862251368652),(1131,123617277192009961460531234),(1133,139104529907893),(1135,1135006073687965820),(1137,1139544312226742453),(1138,1121523315305357481),(1141,139104932954293),(1142,7527100332376132321416),(1143,1085497268072095913),(1144,1135041812513890484),(1145,133604220297363),(1147,1117024664621359281),(1148,8006841803273214795922),(1226,16309223622),(1227,11437508310082001494038),(1228,1080969473349263407),(1229,12322934001327489499206),(1230,119311240405195),(1231,113813011112078),(1232,11142049619144025038865),(1233,2629919),(1234,1445673074652561430),(1235,62871780463815627174445190),(1236,9150621011627119288416),(1237,15772303567),(1238,1292568831210160160),(1239,6420237140058287759494),(1240,1292568830941724704),(1241,3449209),(1243,1445722008624889912),(1244,3088753),(1245,9150593986187708997784),(1246,139102785249468),(1247,14564294809),(1248,3383599),(1249,936862535436583047),(1250,299615645461932312132019552281),(1251,36574286124865180886564896),(1252,12986944725439260139551),(1253,13872496542763753201752),(1254,1292586425275514912),(1256,111611974123661),(1258,10336002195),(1259,74962367014719950362837190),(1260,3481959),(1261,116009685147786),(1262,1990858),(1263,118761216139399),(1264,977397681265098894),(1265,931027632942772622292937015328),(1266,116562259992721),(1267,133605830647955),(1268,2515288693821595256373964144181282),(1269,11142297321521979711530),(1270,71635164107590728847581198),(1271,11806425149669892284448),(1272,14206428078128464511811598),(1273,8855139778499468304443),(1274,12987016787981636935697),(1275,127008089776263),(1276,75263159357832243644145800),(1277,1094477525801844870),(1278,11437526296992653131814),(1279,1135043461982617785),(1280,13577348635934796931113),(1281,14027399318),(1282,8265082710607321956496),(1283,14508844018487257410519054),(1284,10551974489564368805902),(1285,837771247731761298),(1286,76473265818621481326051484),(1287,1139543212648366288),(1288,127007485771918),(1289,15100805274),(1290,136904768422041),(1291,1139547611231568050),(1292,1139543212648317130),(1293,19647258394216945615552526),(1294,851266649557827642),(1295,12952387614),(1296,3514721),(1297,2892097),(1298,24181431311148993462222862),(1299,118761148563591),(1300,86322065752122),(1301,1134987379708313724),(1302,127007553347786),(1303,15100805273),(1304,123708950970521),(1305,13893214362),(1306,14094393501),(1307,1445681871819423758),(1308,123709286916303),(1309,3383607),(1310,36574286084320138514333728),(1311,279794095952431733781381193750),(1312,19647073926779507122053142),(1313,1292563332980850710),(1314,1292563883072208918),(1315,2547999),(1316,626472622208456084261025775776),(1317,10588705850325903794198),(1318,9150593972441799458873),(1319,14315123807345938333762),(1320,1139547611231617208),(1321,14496743571),(1322,2150183023526277184971203076702218),(1323,1139547611231699122),(1324,1094504467595583658),(1325,19647258394225192422604814),(1326,34155733468823776722681870),(1327,9298280537558256320614),(1328,1139547611231748312),(1329,2744607),(1330,1139543210634641553),(1331,127008090243279),(1332,14094557323),(1333,1134992872366907451),(1334,8929061886975671803965),(1335,13208413754460270542886),(1336,19647110820264355939139598),(1337,1094503917571096746),(1338,14508844000472858901004302),(1339,14295441555),(1340,132505111175335),(1341,9150670557827942449320),(1342,132505715417264),(1343,3481969),(1344,1292595222710714416),(1345,7859258833587202654361),(1346,123709018071185),(1347,1080987070167130256),(1348,1040445877024571527),(1349,11806208971939372072977),(1350,139103993176252),(1351,6494024117452704669832),(1352,118761551610006),(1353,1116998273120780461),(1354,7084382987553988771984),(1355,139104597450987),(1356,945868085222645910),(1357,14161641672),(1358,113813010628743),(1359,65289669010057027776749704),(1360,113809520967815),(1361,102266796220470),(1362,132506252378321),(1363,2028404384168011861222355525255174),(1364,13872496542762679066649),(1365,19647258394225192691040270),(1366,1008893738108371040),(1367,1116976274834137143),(1368,1040455772629557383),(1369,14094393503),(1370,118761349890119),(1371,132505379938511),(1372,13872496542762075086873),(1373,13208332681418425950255),(1374,58336906516558436010918024),(1375,129207784136843),(1376,129206509420686),(1377,72846488503903778604712080),(1378,133053121257526),(1379,1139543212648317098),(1380,7084261359569871495198),(1381,34156139369243293977493518),(1382,13557522579),(1383,1117027414004408500),(1384,19647258430258388293386262),(1385,16980082805),(1386,14094393491),(1387,16980476085),(1388,16980082797),(1389,16979435581),(1390,1085497268072218825),(1391,1693488158186602552),(1392,9297875170711779197052),(1393,132506252411087),(1394,129206710821018),(1395,1080959577744744497),(1396,8855301948225745174700),(1397,1116998270905163831),(1398,1013425378772484246),(1399,16309108890),(1400,309519165923712737481087778833),(1401,3449191),(1402,127007486197902),(1403,114363102093451),(1404,1121523315976560841),(1405,132505044336841),(1406,118761349931155),(1407,14094508182),(1408,1035943376841785478),(1409,932325396946477102),(1410,15101272268),(1411,7084401006900703273116),(1412,115462613680263),(1413,118760880169110),(1414,1013428677642903702),(1415,136904298930380),(1416,16308740243),(1417,123709554942107),(1418,7084382990303103352984),(1419,9187577558973267247304),(1420,8539496118570289373311757392994342),(1421,15101141152),(1422,139104596959389),(1423,29319845722916825407553568),(1424,12987016787981636993041),(1425,1139543212648243404),(1426,16309223574),(1427,15772262554),(1428,112163474841735),(1429,1121528814205984976),(1430,129206576603334),(1431,136905573867689),(1432,136905573990569),(1433,6715398548333900587023),(1434,131955556220987),(1435,6973675491067398676618),(1436,1094498968359362743),(1437,123708817023121),(1438,127007620407462),(1439,1099011915513651410),(1440,16980541613),(1441,128656954998988),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,123709018054801),(1445,594279228904270660270693089437),(1446,8855450584058294812829),(1447,127008090218643),(1448,1121528813870252208),(1449,869296444452053046),(1450,123709622419609),(1451,29319698112917294823981070),(1452,123708816728209),(1453,10551803340134145040406),(1454,711654513233231905),(1455,127007687565462),(1456,139103993348301),(1457,8855364996965891448886),(1458,1058460275534569670),(1459,29319698112943136233275424),(1460,1292563883072307222),(1461,29319698112917294823981078),(1462,9187577559523492823249),(1463,12987052816778052313120),(1464,1035925232752582790),(1465,4103505916690493054526937070523963172245274690),(1466,55616491349509745386070151),(1467,918845935957803149),(1468,10551893412126692425745),(1469,1121523865061089449),(1470,1139543212648186057),(1471,9298167905236373741599),(1472,14497235079),(1473,113813011087441),(1474,114363102478471),(1475,115462614106247),(1476,134704470311047),(1477,127007485812883),(1478,111225344855148633803726895),(1479,9187577558973267321032),(1480,16711950544),(1481,15101198425),(1482,15906521293),(1483,16309149835),(1484,1139544310682984601),(1485,1445681871819456526),(1486,130307229155533),(1487,2515308503280075497729613917339700),(1488,13208413754460270772294),(1489,1121523315976634537),(1490,1121523315976364201),(1491,1040455772629491847),(1492,1121530463808970968),(1493,8560329705972183711912),(1494,139104933011692),(1495,11806479223652350337056),(1496,117269494144196338226946082),(1497,15772303565),(1498,14094033031),(1499,1121529911972389045),(1500,74961665912330613857640519),(1501,9298276039463033012434),(1502,14496743495),(1503,36574286156395326617550880),(1504,36574286156377732552261664),(1505,122105197422654854925770786),(1506,1085495067505270953),(1507,1504311682318065678),(1508,96718234826095207838384153),(1509,596758433233301074223644999712),(1510,139101979893948),(1511,7121285486749087408273),(1512,127008089751687),(1513,34155069322960886986653713),(1514,1139547061408899277),(1515,16309166285),(1516,139104060186811),(1517,1292568831210225696),(1518,819754099772031030),(1519,139102516641946),(1520,626471715292262001864601960480),(1521,130306356682952),(1522,837756402579759239),(1523,9298240006267967496396),(1524,14497136663),(1525,15772278938),(1526,195614173317910347790000766993),(1527,1013428677642551441),(1528,7785246661367808811148),(1529,1139547610761756872),(1530,1094503917571219669),(1531,1085497266528444587),(1532,8892393620048891740359),(1533,16175079584),(1534,139104060022941),(1535,9335174029561348849864),(1536,9335169527061300281544),(1537,34155991687204313848217632),(1538,139104396075189),(1539,1139547061408858324),(1540,7084252339176946802713),(1541,9335169527059756753101),(1543,118761349963929),(1544,139104060186781),(1545,1654931),(1546,139104060055725),(1547,70427898814747242860322966),(1548,828762948696850585),(1549,1139547061408858329),(1550,53199119357155448965939336),(1551,11806461196059701379097),(1552,132506655146185),(1553,127008090169494),(1554,1094507216374653129),(1555,1121523865060974745),(1556,132506990485680),(1557,74054676273597726984421512),(1558,1441249191900151840),(1559,76171477315286115515269330),(1560,720663361889706126),(1561,9150666051479267508390),(1562,7121294492848293650486),(1563,9298276032309361516649),(1564,133605831155925),(1565,139104530219221),(1566,9335147005214604058805),(1567,1504253408134668358),(1568,130305953980587),(1569,783720904639373450),(1570,132506923581645),(1571,118760745910407),(1572,115462009725063),(1573,127007687123079),(1574,62871706699349633019265160),(1575,297137347494716228791800496162),(1576,1139540460647637147),(1577,977393281539686424),(1578,1085494517883805879),(1579,1121523315305160857),(1580,851282595832750218),(1581,133606434644107),(1583,15771844747),(1584,15772115083),(1585,1504313881341321230),(1586,1044962122311000233),(1587,8707921672960638042284),(1588,139104060137627),(1589,1067481768171782315),(1590,1121523863249158325),(1591,14093443095),(1592,4259546203733792019200943212191770),(1593,132506251952281),(1594,116561924006023),(1595,76171182131347189529133243),(1596,1085496717980852429),(1597,1085497818096607449),(1598,16979992749),(1599,1261643),(1600,9187523510829668040878),(1601,7637771781922016583734),(1602,1121529913046163637),(1603,1139543210836074669),(1604,9150296691430516383774),(1605,16711885004),(1606,1040448076048335047),(1607,1040448076048294042),(1608,127008090022023),(1609,1089987120515678387),(1610,9298280542513911234761),(1611,8892389116998885998797),(1612,114363102011527),(1613,139103993151661),(1614,9150675058121249792105),(1615,1139539912569716924),(1616,1121523865061171353),(1617,11806479192865622130720),(1618,14094147731),(1619,1286291),(1620,11806479192865622065184),(1621,9187564043226314375342),(1622,1139547610493149365),(1623,139103993028781),(1624,139104932552885),(1625,139103992914077),(1626,9335174030111171870889),(1627,136904298832075),(1628,9335137998015416770772),(1629,14027399191),(1630,118760544723082),(1631,9150639029324163661929),(1632,133605830877331),(1633,1121528814071783651),(1634,12416606363),(1635,1116991675178483832),(1636,139104933011673),(1637,127558852821199),(1638,129207180632271),(1639,1058470171206344843),(1640,9335110971468507898056),(1641,8670987639222433071242),(1642,9335174029561080512725),(1643,134704336044232),(1644,1117027414004105366),(1645,1139547610761617589),(1646,98416425255046),(1647,134705946730703),(1648,6715326496793754263686),(1649,123616834470152191827386402),(1650,8966135548799832473746),(1651,1139543212648366161),(1652,16376553698),(1653,1035941174060408966),(1654,1896081971361939512),(1655,16309305522),(1656,819750800968704143),(1657,1657452767856173164),(1658,16309305525),(1659,16616688737389691836617105506075492358),(1660,1094498966748709010),(1661,8523413684433464967302),(1662,11806208973588706598929),(1663,67707557569739948162424879),(1664,1040450824424702118),(1665,87421308977176),(1666,127008761307302),(1667,127007821758663),(1668,8523413689381267292294),(1669,129207784562858),(1670,8855274904080005603375),(1671,129206173147179),(1672,11031603344631304355874),(1673,15638012054),(1674,1445686270402904102),(1675,127008760782983),(1676,13557293213),(1677,1657439569421631536),(1678,8486511180284925698087),(1679,1121528813870399654),(1680,9335174031210683580598),(1681,129207784546474),(1682,711647911263723535),(1683,927828394320977935),(1684,13577312602188029493265),(1685,128657156325580),(1686,8855274911783164182555),(1687,12987070831177165439005),(1688,160949132097932079029763121166),(1689,1085496717980573866),(1690,12322934001327489499150),(1691,7600923311624432263215),(1692,7600923336362504347663),(1693,1089970077414260850),(1694,837768498281513018),(1695,810742502202261534),(1696,864790096045736000),(1697,1094503917571063974),(1698,1094503917638443174),(1699,1589827849979445286),(1700,1139539913509019818),(1701,1139539913509036205),(1702,1261715),(1703,132506252411092),(1704,1085495068646342832),(1705,36574175471427282584936465),(1706,15237447497483620065294),(1707,1139543212648366256),(1708,8301958174457740894356),(1709,8966153560996902494342),(1710,9335169527061702738093),(1711,435806883542358030672054009992),(1712,7969939295830436675730),(1713,123709286916241),(1714,1085496717980590253),(1715,15771869323),(1716,12987016787981905813536),(1717,13577348635934797389872),(1718,111225640025577860217970735),(1719,8892141388778314014750),(1720,65289410570967669760229521),(1721,1121528814205984944),(1722,139104395690157),(1723,1094503917571219657),(1724,133056611729438),(1725,133053390503966),(1726,1139547611298726069),(1727,1139544862318485692),(1728,139104932790453),(1729,124806650757288),(1730,98967590600871),(1731,1466515),(1732,8523292065250877194270),(1733,8929151952371149840465),(1734,123709622444235),(1735,13872496542763753201720),(1736,16309223559),(1737,123615100178952994481725446),(1738,13557522589),(1739,136903225057464),(1740,122407429003676895716900930),(1741,594267439737468380210417491995),(1742,5829869268256850755614),(1743,11437499272096421175318),(1744,16308854923),(1745,1053941280395296874),(1746,98967590625448),(1747,927840490828922958),(1748,8486430115490425069607),(1749,1008885483583037465),(1750,837768498281513075),(1751,255032272593907155633241767950),(1752,75264524642109965081100456),(1753,1139547611231748280),(1754,9150620988537844391975),(1755,1085495067438088337),(1756,1990810),(1757,16309362889),(1758,16309166281),(1759,279803768724178316658479456278),(1760,10551803352778528759833),(1761,1139539913509134509),(1762,16376553650),(1763,11806425149670160719904),(1764,11806208974138932191257),(1765,8265069139324829949967),(1766,23878056036510077672480790),(1767,2398328957001978265617),(1768,9187406391946964574286),(1769,8744693534779314937998),(1770,10551749296938616569873),(1771,122408351372412926619615298),(1772,129207784259723),(1773,411078048925814595148352666896638757109794),(1774,123617129618052973334986786),(1775,56825306493165181198278795),(1776,129206509330589),(1777,12987485162342346924063),(1778,124808126873734),(1779,49519706133885707933737775932218081319),(1780,16308986003),(1781,15772278931),(1782,127008090218646),(1783,129206576603271),(1784,114363102011531),(1785,1085497267669303441),(1786,1139539912234213546),(1787,1085496716705767594),(1788,129758144340138),(1789,132506923409578),(1790,12322861933837510909966),(1791,9150670557827942711495),(1792,13577312602188029632529),(1793,1360165705768886310),(1794,9335137998015349260457),(1795,11843949209388933840944),(1796,15237276345301798739990),(1797,9335169527060628766873),(1798,123709555376335),(1799,139103321948320),(1800,8523188491806907154567),(1801,139104396075125),(1802,139102785282236),(1803,15100747921),(1804,139104933011644),(1805,9335174032310597722319),(1806,9335174031210683621558),(1807,1085497268072161446),(1808,1139543212648169648),(1809,132506251927697),(1810,16616688722534411402086030355577626634),(1811,1085495068646301872),(1812,1292559484488859662),(1813,129207784521867),(1814,129206173704365),(1815,139104060121269),(1816,76473745654671270997672136),(1817,1085495617529675945),(1818,136904298823840),(1819,6936754982421794029713),(1820,127558851551271),(1821,6493907013966452818001),(1822,7600761188634916823101),(1823,1602473784304346536324238242103311),(1824,1121515067961442473),(1825,626472924366146531820909822121),(1826,1121528813870096557),(1827,1121523314097201318),(1828,6715299469142836846608),(1829,1121528812259319953),(1830,10551893420373096783894),(1831,1139547609419391129),(1832,1012654901145611788609271324687),(1833,8929305058262517162031),(1834,75263602025642968384438417),(1835,67132504457827065467285634022837059613),(1836,1085466478256726161),(1837,133056612122702),(1838,23878683284360327426474001),(1839,129758144053387),(1840,9335137998015349203089),(1841,747778050492341194612722188326),(1842,792357796324418850233786949664),(1843,279803768724178326555694850080),(1844,2515266397298923036788905084207132),(1845,123314123386407213708361757),(1846,11142108172536653406222),(1847,1085497268139008167),(1848,1121528813870317752),(1849,309521583258879161472656015392),(1850,37783396393906147640672288),(1851,9334831712004035788945),(1852,53198971783200660266270860),(1853,8928926761944420720733),(1854,138554572750960),(1855,133054732910670),(1856,9334867740801054752921),(1857,2914887322415409610766),(1858,1098995421160833113),(1859,1139539912099971242),(1860,55616823422429918951276689),(1861,702640713217089569),(1862,9150512902143969075257),(1863,65289853400915678606860424),(1864,810742502202245148),(1865,1139514620849135674),(1866,1080962878159519856),(1867,65288783422209257534333078),(1869,105565599457344),(1870,98967926169768),(1871,6862891410292029530143),(1872,1053944579467083944),(1873,16242262202),(1874,1139543762806513837),(1875,16913416426),(1876,128656686399566),(1877,931005871798895159290219675704),(1878,1139535513248047272),(1879,1139547611231355033),(1880,136355146842232),(1881,128655343992862),(1882,7600896314764337471503),(1883,15704998013),(1884,16913350842),(1885,9298167906338033598497),(1886,128655344189494),(1887,138554169868318),(1888,10551974491763392094230),(1889,1135009372759752872),(1890,138554706378811),(1891,16913416251),(1892,16913416378),(1893,138554572169328),(1894,130304208887976),(1895,1090003616747274445),(1896,1058457524204880006),(1897,864774697848676383),(1898,711652310518341665),(1899,55616380669045303061651592),(1900,711654513232846881),(1901,9150512885652569923662),(1902,9150422813660022513722),(1903,1139547609419407541),(1905,9298275989428407902297),(1906,711652313672720417),(1907,8560181065193173598266),(1908,869295894763380881),(1909,73147133381172415805235314),(1910,8670987641971212140682),(1911,8929309614098476843024),(1912,76473745663672969002844328),(1913,131957100331120),(1914,76473450479738993033724076),(1915,129206509420625),(1916,128658297012326),(1917,9298276039463033053394),(1918,623996742056120849467177902177),(1919,8928926776787827171359),(1920,9150593986187239162008),(1921,124806851911818),(1922,127007486197841),(1923,8929151952371149709393),(1924,138555109621880),(1925,1058470170803527819),(1926,131955556827248),(1927,9150593983438795243670),(1928,1040450825162973326),(1929,7121289975503831335057),(1930,8855504605810728960144),(1932,129208120115407),(1933,8670987639219748421766),(1934,7121285486749087408281),(1935,163425616196627736531044589574),(1936,16308756619),(1938,5132063721132225748185070303608976),(1939,102264246001680),(1940,133053390389264),(1941,102264782872600),(1942,133053390454808),(1943,128655343943704),(1944,1089973376486047912),(1945,9297870667660967288857),(1946,7121271974300937879709),(1947,9335169527061367496864),(1948,36574286196933771584536624),(1949,1089982169760186482),(1950,138555109081203),(1951,8264843959342521901081),(1952,14496096279),(1953,8966176092194212528328),(1954,15101165728),(1955,123709085188241),(1956,126456320385126),(1957,133056343523430),(1958,133055940870240),(1959,131953878524016),(1960,133057014612080),(1961,136351925076083),(1962,136355683713144),(1963,128657894359136),(1964,7121289990348245041297),(1965,15772303499),(1967,133606434619531),(1968,8855261375691554824225),(1969,14497013907),(1970,299615645461891771488432029721),(1971,16913416375),(1973,864778000075071521),(1975,7084387477404552478753),(1976,138551351525440),(1977,1058472370363351174),(1978,128655745876027),(1979,139104597016685),(1980,116562125709466),(1982,1058460275534078091),(1984,133053792387131),(1986,16308715667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2557561,get4 s2557561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2557561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c344c08f5f1311 0x4cc22689210e1e 0x1d459a85cc85b7 0x1134099892105b6) (w 0x1c347c2898885b7 0x1caa1b5c7e51242 0x10fc2e683c58cba 0xea41d3828504b6)) (q (w 0x1afc368840f147a 0x63435e86b91112 0x1c3c38689811312 0x424081810b06da) (w 0x3bf416d87e506d6 0x11344908447126a 0x4cc49a8f610266 0xb0c6ec4133888e))) (q (q (w 0xb6e2af86b8850b 0x24da1b5c225038d 0x3a8a3eec9330e16 0x245a440c5fb1982) (w 0x114c09949b58e1a 0x83410088728267 0x1f523cec79d139f 0x3d524e9c8bd0402)) (q (w 0x3036099844d1b72 0x3dca62ec07513b9 0x317440281030216 0x30342268eb11eaa) (w 0x1dc03741338266 0x201602780e680df 0x392606c8350905 0xb846ae4e99811e)))) (q (q (q (w 0x2242770cef5158e 0x92c12c824d158e 0xa9c1d34efd849e 0x19d46ab8a7b053e) (w 0x2dc61d38b711e2f 0x3c8e56382e11de9 0x2016425880510d9 0x5c21bcc37d06f1)) (q (w 0x21b21bec4b9097a 0x25da25ec8690e16 0x3a8a7aec97b0e16 0x17f4099844d1dc2) (w 0x36e47b0c4531ece 0x24ec2ee887c9ecf 0x3db62268ea29ed3 0x3dce12680750b99))) (q (q (w 0x17ec4f3856919de 0x25727bdcf671ec2 0x3ad40518f7f8e12 0x317477e4f8381ee) (w 0x3d847bd81331ece 0xa8463e8d8298bb 0x2dc63688b711e2e 0x1ae45b886e51601)) (q (w 0x424081810b13ce 0x3dec7b3813318ba 0x20ba372c4531ec2 0x3df25b8c2150426) (w 0x8343fe4c5d8a82 0x3d867c089129e2f 0x3a2c43e820b1079 0x37c62a08df09d17))))) (q (q (q (q (w 0x17f27b3c4cd1195 0x136c5608cd3093a 0x6ec3944f7b801a 0x229c7b288509f03) (w 0xb6e36782da9f0b 0x2bb25c7c6cb171d 0x2bb62988a390abe 0x17327c3c45319a5)) (q (w 0x15fc0b64f8989b2 0x3e360cb881e9f17 0xce27c7c19b0ee5 0x5146754f918582) (w 0x13640d085d099d7 0x2bde57b85d09f27 0xc5c51b4f9589ba 0x2d42f14a3793de))) (q (q (w 0x32f41278d04816b 0x2b522f1c499169e 0x3e245a14b4f8ad6 0x3e5e7ad8b429f13) (w 0x16c458284fd1835 0x3e6e09183949f33 0x19427cec4d51609 0x16bc7ce8a2d18f6)) (q (w 0x13e460d4c7b95c6 0x28b426f85e29f3b 0xb414044df93be 0x18842658a790606) (w 0x20ba2f1c6390d46 0x15a45d949df8412 0x3e7e2d48c01160a 0x3e8624085631685)))) (q (q (q (w 0x3e8e102820f1061 0x1a1a4efc9df109d 0x954619468784ae 0x93c3434fa58492) (w 0x317e0cd8c5e8d0f 0x39407582e90119 0x3e9e683899485d3 0x1bfc5988b150d6d)) (q (w 0x20e4700890a962b 0xb7c7c84fa99202 0x1a84333869d054a 0x3eae10f85ee9f23) (w 0x6643f24fad8b66 0x12dc2c74195832a 0x3ebe0cd87e28333 0x48208fc101023d))) (q (q (w 0x3ec60b681730702 0x277a7d9c4fd0cc9 0x81443d49df9f46 0x2bac47e4fa390b6) (w 0x24c46d788fc9f6b 0x165a6d7c8991a72 0x20c27dbc0350062 0x2fb2418c1fd03e6)) (q (w 0x20ec18f81290766 0x8a4116891310b6 0x227a5f6c1ed045e 0x36ae77288631b56) (w 0x3b964b082011265 0x253c49582151081 0x3eee77288a49f73 0x21f442e81ef1131)))))) (q (q (q (q (q (w 0x3efe0fc884e9f7b 0x26966e481291349 0x2dc4431820f1085 0x3f063228b7a96e3) (w 0x36fa1cfc105073d 0x3efa7e1c1fb0252 0x115c05e4fbf83e6 0x3f1e24a8b289f8b)) (q (w 0x24b444181f3113d 0x29140ec479d8f3a 0x7a608a81e89f93 0x3f2e44e8523114d) (w 0x24b2623c14b188d 0x24d2108cb710422 0x15d423249f393e6 0x214410288729f9b))) (q (q (w 0x25727decfbd1f7e 0x149c6014e3d9c7a 0x22340f9893a9f7f 0x3f461358a5a9f9f) (w 0x3f4e422826b1071 0x34f2412c8251ac1 0x391a7eac32f066a 0x9f43114e4784e6)) (q (w 0xa6c310427d893e 0x3c761ec8f1c9faf 0x22b258cc3b51631 0x9ac4854fd988a2) (w 0x3ad417d4fdb92f2 0x56c0e34fdd862e 0x29165228e4c9fbf 0x1e727f0c7530f4d)))) (q (q (q (w 0x25c3c44fe388a2 0x24d441e89990a4e 0x3f9e0948a449fcb 0x3fa643982091065) (w 0x3fae48182011129 0x3f9a6a3c5f51a8d 0x25dc4348fed84d6 0x19d43954977914a)) (q (w 0x3bc66c18ef09fdf 0x22727f8c6450d39 0x371a7f9c92b14e2 0x20c47f44ff59346) (w 0x23c13183089fd3 0x11940ee83970616 0x3fde3d687670f36 0x7627fcc4530179))) (q (q (w 0xa8469d4ffb8ece 0x1ca41bf8d3a9ffb 0x120c36a8b310dfe 0x1b54392867f0d02) (w 0x282a7ffc47f0b76 0x38b4350439b8736 0x2540ee4a0b8cf2 0x400604981dc9c5b)) (q (w 0x2642801c4d31459 0x142a802c7ad1946 0xe0c37150079e82 0x2f2371cba91ce2) (w 0x16943dd5009889e 0xe0c1f0500b8b3e 0x4036225893687c3 0x115c49b8bc911e9))))) (q (q (q (q (w 0x288c2f4500f8896 0xbf471c850aa023 0x404e4e0882d1c73 0x243280acdc71ff1) (w 0x268c0ed501788aa 0x33f60be8cfd2033 0x120a80dc0a90a2d 0x52c513501d89f2)) (q (w 0x407e11d80e2944f 0x335a810c44d1219 0x335e38086ff0c86 0x1542811c0a30a15) (w 0x298c69a502589ee 0x381e7038464a04f 0x212a7fec2df1ff9 0x38a40ee50298652))) (q (q (w 0x40ae0a0890c9c53 0x273672685231399 0x1ec2816c28f05f1 0x54a2bcc57901e2) (w 0x33da3d8c9ef1fc2 0x3d40318025051e 0x7740ed82fd05f6 0x33de1b487670e8e)) (q (w 0x1cf27f0c56b16bd 0xbec07a802500c6 0x270472681db05fa 0x34ea817c0a30eba) (w 0x1b545d450318d02 0x2cac1758b50a067 0x40d68088a8a85d7 0x313a81bc59b1bd9)))) (q (q (q (w 0x40b46ed4297852e 0x376e6598d3a989f 0x1eb42328cf708c5 0x54c07881d899ef) (w 0x102c22f40f1824a 0xac439d82530756 0xbec1328269055e 0x4963d6874705fa)) (q (w 0x33c69a85671311 0x2c9c0e484cd0906 0x3b247518d191f1a 0x23c0c284510fa2) (w 0x3882129c0b112b2 0x3b247518f8d10ee 0xc2c18b898908a2 0x7ac0478253024a))) (q (q (w 0x25c40778115030a 0x115448688d51292 0x115c47a84511246 0x83444582151096) (w 0x22a40f6821310da 0x2943f141258402 0x6240f542538156 0x212c0928253055f)) (q (w 0x22a4106888b042a 0x3462092c1ed0402 0x492129cea309c2 0x84c454886d0276) (w 0xac680681258402 0x10c40e08abd1a75 0xcc469d4abd886a 0x56c08c80e31dd2))))))) (q (q (q (q (q (q (w 0xf4c69d4f8d82b2 0x40b67c681d0a01b 0x19bc3108f3912f5 0x1afc2c086dd1836) (w 0x23dc0c9835f0716 0x27e40ba898f0b36 0xcc44c48d3b07a6 0x20c55e830b066e)) (q (w 0xd7e44581bd010a 0x11c41c5c3d92019 0x2af4816808306be 0x4f401b802b0072) (w 0x40c0c887e30062 0x222c425886d126e 0x4fc09a87e286bf 0x39e236ec88b00fe))) (q (q (w 0x10d42188d3b0662 0x222c36e8f8d038e 0x248c21c8ec48dbb 0x23de1c58bcf08e2) (w 0xcc469d81190a1d 0x3ba2287c8f7019e 0x143c04184351fbe 0x212c445835f0dba)) (q (w 0x7ec0ff81f510da 0x24dc0f682b11152 0x280c24142b1824a 0x20c21a81cc8a1f) (w 0x11c421c8ec88dbb 0x46469d83311e3a 0x3baa47bc6dd0716 0x23dc0b581c7009e)))) (q (q (q (w 0x34ea47bc6dd0716 0xe2c08c81c51eb2 0x36c79a8d3a93f3 0x23dc4fc816b009e) (w 0x212c44586dd0716 0x112c45481ff03ea 0xac4092893703da 0x11c406d816a8dbb)) (q (w 0x1f8a47bc1c1037a 0x594071806d1f6e 0x164a4fcc161022a 0x27e40e84abd82d2) (w 0xcac04184351dd2 0x6fc7448d3a93f3 0x7425e7c38b0862 0x11c41988d3b0232))) (q (q (w 0x27e41c588f7179e 0x7fc0fa884b1116 0xac4092893703da 0x112c45442b18dba) (w 0x49449b82b10dbb 0x21b40fd86dc8563 0x49609289370562 0x3b22158c0dd03a1)) (q (w 0x2d647a249f9946a 0x259473cc1ed179f 0x7dc36e4e89824a 0x3a264368e891096) (w 0x1b767448eff0db9 0x2594744c1ed0be1 0x16f42f74eeb824a 0x25940f68eeb154a))))) (q (q (q (q (w 0x3b22775c6dd024a 0x302c5aa4eff888a 0x17c42f782cd0b8a 0x3bfc5188eeb1c2e) (w 0x1b74092896503da 0x28c62288ec88dbb 0x58e0e4816301d9 0x302e0928e1712c9)) (q (w 0x4642288a491d91 0x7f445484ff0392 0x302c42582091116 0x17142de8b551636) (w 0x4944b281ed0bde 0x7b42f886dd126e 0x222c0c4812512ca 0x212c0fe88a90412))) (q (q (w 0x16f636e89371816 0x722524c4091eed 0x173a605c07f030e 0x17c46b1857b0312) (w 0x22a4425888b0bde 0x21b40fc820f040a 0x259436e89370b7a 0x21b22dec1ed024a)) (q (w 0x148c63846dd937e 0x26244ac85a912ca 0x3a8c4548a9709b6 0x28d426681770312) (w 0x166c2de85cd0b9e 0x27e62bd89f90b02 0x22a638cc9d0d75 0x11444544eeb8432)))) (q (q (q (w 0x73c77581ca9dff 0x259430d8c709dd7 0x19bc32e8b051916 0x12e42cd85bd0e56) (w 0x2c8c4c48483098a 0x23e608088f89e3b 0x263c60f85232021 0x2c14645886d12ca)) (q (w 0x24dc79ac59b137e 0x262478e84090872 0x136c26b89591646 0x11447648ea31a32) (w 0x262278ec9f90b7a 0x23d433085710d3a 0x3d16266844f080e 0x3d6658285b11f39))) (q (q (w 0x1f8c4c4827d18e1 0x15ac591865d017a 0x25642718e4d0b9e 0x76404781770a2e) (w 0x26742cd85bd03ba 0x12e43378f5912ca 0x278a638c4f90906 0x1d843ae89b30f4a)) (q (w 0x29f472988f493c7 0x16f4232830b08a6 0x13ac2bb85de9ca7 0x288437885e90bca) (w 0x394c3d387ab1366 0x278c6388129121a 0x16f44a489710786 0x3c74454859b034a)))))) (q (q (q (q (q (w 0x263c7ac89650e26 0x21b44fc84830946 0x31c660d84f9137e 0x55400e805d0af1) (w 0x1d5c50481d902a6 0x205440d84eb0ece 0xeec09486f1138e 0x111c394890d0d7e)) (q (w 0x21b463889370872 0x13e424189bf0946 0x25244b8898f1836 0x27e42cd85bd11aa) (w 0x3d644b28f1d1152 0x10bc26b8ea298e3 0x31c464584f90e56 0x394e29789c698e3))) (q (q (w 0x22a41e188cf2041 0x24da7acc33f10da 0x28c7ac8f77888a 0x16f42278f4511ea) (w 0x13144ce88a90b36 0x18a27a2c9650906 0x108c49b83c31ce6 0x25944c78f450812)) (q (w 0x26fc5828c8b10da 0x136c0c984d712b2 0x31c44c88ec91d4e 0x3c744fc859b0b7a) (w 0x39ce6ca8ec898e3 0x28b42f4852312b1 0x3d943d5897b1442 0x21b44c483c313de)))) (q (q (q (w 0x120c4df8b23097e 0x39a42314f458b36 0x1e143d282fd08ca 0x76c50387630eba) (w 0x3652734c3170146 0x4a44e64f5998e2 0x111c596890d12b2 0x262425f886d12ca)) (q (w 0x19d424189bf160a 0x112439588f50cf6 0x22a42cd85bd0872 0x161c7518e731e3a) (w 0x27e46388f590b9a 0x25947a2898e9e3b 0xb1c7438b051916 0x271a743cea311ea))) (q (q (w 0x3cd4291840915a6 0x263c59683c312b2 0x12fc4c4886d12ca 0x2c8c4df8b051916) (w 0x3002569c59b0906 0x2a3421d8d3b1c8e 0x2b4c23e8b610bfa 0x3c7449b8cb31d0e)) (q (w 0x3d6475185cd0b0e 0x16f44fc8c711ce6 0x101c1bd88f893f3 0x15ec0358077039e) (w 0x10bc7c98a351b2a 0x359c7538ea3031e 0x65c3f1407793f2 0xdcc2948b9e91f3))))) (q (q (q (q (w 0x179431687170aee 0x288437986f10bd2 0x1ec43d387ab1366 0xdce18b83c313de) (w 0x136c2e881971f5d 0x2c42288ea31ef6 0x27bc1da90168aef 0x148c2f487e10f5a)) (q (w 0x263c2de857712b2 0x30fc733457791ea 0x12143878061076a 0x11542cb8923121a) (w 0x148c375882d08a2 0xc5c2de894912e2 0x2a8447c46eb8276 0x256405881eb0336))) (q (q (w 0x21b409d821d0dd6 0x166c2d3859d0b46 0x15de47a898f0aee 0x17342ae8b610905) (w 0x148c2f589648dd7 0x5dc2e847178a36 0x260c33482ad140e 0x19bc26685bd0cae)) (q (w 0x196c1f987b28caf 0x1d9c81782fb03b6 0x1a4440487ff0e8e 0x16f446a89490cae) (w 0x16c441b46578a12 0x19a464d8c428f63 0x16a43d848378cea 0x118c5248b8c8f63)))) (q (q (q (w 0x1f843ed87ad14fe 0x49429183170bd2 0x2d7c09183728fb7 0x25c44c78f6512f6) (w 0x1b744b2859b1292 0x120423f8ccd17fe 0x25642f086890af6 0x4942cd85810fb6)) (q (w 0x4945828964824b 0xfec2e741258902 0x2a5c2bd8ea306e7 0x160409289890e52) (w 0x1b7620e8dc6824b 0x137a388c711149d 0x19ec64544df8b36 0x12fc25c8b2c8fb7))) (q (q (w 0x268618c89a091f3 0x14224fcc19d0ba1 0x151c5f947c98f92 0x1a6445545478a9a) (w 0x23c612e88f08a9b 0x1454073806b0a01 0xf7c1eb8da49493 0x2e7e3228bc495a7)) (q (w 0x3ed21a3c3471241 0x8b42f74c3f8aea 0x391e11085ee9887 0x1bea739c21b0bdd) (w 0x19d45a14e8785c6 0x115c6554f1d8cfe 0x163a79ac6750bfe 0x15f454b4f458afa)))))))) (q (q (q (q (q (q (q (w 0x13340bb88c09eb3 0x2db27c6c5cd0b9e 0x5dc4654b6d8daa 0x3e762e685cf099a) (w 0x2ff2718c6751c61 0xf7c50a4bfd8d02 0x17fa7dac6451f5f 0x19145308ba3196a)) (q (w 0x403628d85089fbf 0x369c3408e450e55 0x39165d486d71fbe 0x360c33f8af90905) (w 0x391455b82eb1656 0x2ea48198fdf0dae 0x39163858d3a95f3 0x1a045cf86d71b46))) (q (q (w 0x283c34e87010df6 0x295c7224b9f94c2 0x360c4138da31c8b 0x2e7c32286810cea) (w 0x2b1c7228810a023 0x5400888271b4a 0x2e7c3228d83002e 0x2e7c643872a973f)) (q (w 0x16125cfcd812022 0xe161c282590aca 0x2e7c299853917e5 0x1a5439186fa8a73) (w 0x2ada29ccb9f0a72 0x2e7c29c872b16da 0x369c34087248a73 0x245a2b2cfc11dbe)))) (q (q (q (w 0x1b244ac870d089a 0x38c472d45658aca 0x2db6170872a8d2b 0x15925cfc681158e) (w 0x10b41ad45658a72 0x393c6e8810d079e 0x1b2458a86b50d6e 0xf3e29c856514a2)) (q (w 0x1e0458ac4090e55 0x3ee416088e91b52 0x32e41858877122e 0x190c2b3807d0e1a) (w 0x1a544ac82ad08fe 0x19d44958d21158e 0x1f45d685fc80fb 0x2be429c85650cea))) (q (q (w 0x17ec1e78e5a80fb 0xf3e57c853900fa 0x15961538b411b4d 0x294453086c9190a) (w 0x1a562fd8e5b1d52 0x1b2469083c90ac9 0x22721e4ca5114c2 0x1d041cb812908a2)) (q (w 0x36a418b82f90f06 0x245c15682c111d2 0x199c43089010e1a 0x1c044ac83a91ba2) (w 0x24ac6d3864916f6 0x2fcc66d83cf12ae 0x2564386891716c2 0x199a2b2c6950792))))) (q (q (q (q (w 0x1c3448b8565057a 0x159634a83c912b2 0x2be609481f91481 0x393c6e88e411b4d) (w 0x36a418b8af910c2 0x335448088e90906 0x114444e844d089e 0x1c3448b8b6112ae)) (q (w 0xf3c33e83c912b2 0x159634a85651256 0x1b2458b8dbb0bf9 0xf3c2b285fd14c2) (w 0xf262fc83c88acb 0x18fc5a08cb11b4d 0x396c7548a610d92 0x1c3465789168d2b))) (q (q (w 0x159434a83c912b2 0x124c335848291d3 0x1c0436a829b0c42 0x23a46d3863f1662) (w 0x256438689171962 0xf262b286950792 0x7cc04c863503b1 0x1a560fc89a48acb)) (q (w 0x24aa474c3171805 0xc7c34849a59d1a 0x2c5e2a086a094c3 0x1be637c838307c5) (w 0x17a25a0c63b0d45 0x1f5c37984650d16 0x1d843ae89b30f4a 0x32e608a81c8990b)))) (q (q (q (w 0x1c02636c37f18d9 0xe5a1f0c6fb07c2 0x28c5cd4d2185ee 0x14225cdc31713de) (w 0x1f04097850d094a 0x2e6c8178e4d0cb6 0x20b43ae83170146 0xa22252c9ef0f4a)) (q (w 0xc5c57c47c18066 0x37460ce8a129b77 0x3232720c57d0b9d 0x279428a851709a6) (w 0x391629785e6991b 0x17a2746c3650e71 0x1b5451c4edf8a46 0x1ca27dcc5eb0e52))) (q (q (w 0x38bc36f4fc18dae 0xa5614a86309c5f 0x31ca318c5bf0e05 0x3fbc2ff47038452) (w 0x7740978d92a023 0x100c2e7501783b6 0xb242e846b18d62 0x3ea447e42c9880e)) (q (w 0x40b604781da9f53 0x23f281ccba11261 0x36c0e84af195e2 0xb5c1b78aa6a077) (w 0x3c40a98293003a 0xa4e0ee815508ca 0x14321b7c5af1f3d 0x59c02a4aa79e82)))))) (q (q (q (q (q (w 0x145c14d80d30052 0x17cc38084cb0c42 0xa62e0863d091e 0x156214842d1d29) (w 0x1f92069c29308c1 0x24ca0b3c1450296 0x244a149c88703e6 0xcea2e0c925076a)) (q (w 0x120a19dc25704aa 0xed44f745f394ee 0x29de4868937131e 0x29ea769ced31259) (w 0xbe253dc25b0d02 0x2c8c03e4f41862e 0x25ec64e802680fb 0x1ebc4c1826109be))) (q (q (w 0x25242ce8a4f0f6e 0x256429484ab12e2 0x9e28d898f0a46 0x3a8a26fc9c510d9) (w 0x1984165452980be 0xa1c184806f05ca 0x145c35186a10932 0x212a037cc990a2a)) (q (w 0xa1e2de8b210aee 0x166c14387b112c9 0x3a8c49187091322 0x1eac5108451126e) (w 0x115422b80bd14ee 0xb2e22585bd0dce 0x19bc26d82cd180d 0x146c0f086910ba2)))) (q (q (q (w 0xc5c72385eb0bde 0x114449187091322 0x29dc3d48a7f126e 0x115422b80bd1312) (w 0x301a166c44b0b7a 0x21b43378c0f0aba 0xa1c01385a70d22 0x288416582cd12ca)) (q (w 0x3a8c38787e914fe 0x26443d287a90f56 0x26243848a77062e 0x115422b80bd0b7a) (w 0x112c49b84511246 0x303c43642878dce 0x10242be8a3d0b4e 0x2a5c3958c070d7e))) (q (q (w 0x24341da86e70b7a 0x19d4225893708aa 0x3b242288ea3050e 0x390454b42cb88a2) (w 0x17bc0f08ec9059b 0xa1c172c4511a9e 0x114475182cb12ca 0x15de2288ea28597)) (q (w 0x1afc3f08a972009 0x166c28d89c70bd2 0x2f2c33a8ec88f63 0x248c2de87b11c83) (w 0x115448683b508a2 0x166c143844b126e 0x39023d8c5770596 0x24341da84510b7a))))) (q (q (q (q (w 0xa1c225893708aa 0x39062bb82cb0b36 0x390455281251d91 0xa1c16587b112ca) (w 0x24dc22b80bd08a2 0x3ffc4c842878896 0x11444918aa50e12 0xb92165c287131e)) (q (w 0x11447518b271646 0x3b1416585f103c2 0x10fa0f0c4511246 0x2b5c173883704a6) (w 0x283c6ab84f70e56 0x18dc2bb8b230cea 0xa1c4c78a3108a2 0x3bd2129c44b08ae))) (q (q (w 0x114422b82cb973e 0x114412985fd1d46 0xb2c75142539462 0x28c422b84510bfa) (w 0x1e942668d5485cb 0x1194334884b07aa 0x17fc1858ffd10ee 0x1a7c34e83a90706)) (q (w 0x39c46558ba91e6a 0x140c17290330c6e 0x25945188253079e 0x115c05e85bd03c2) (w 0xa1c4c7844b126e 0x263c26b85be83c3 0x3b7c4b24253850e 0x1eac51084d7161e)))) (q (q (q (w 0x16f4129886d201e 0xa1c4c78455121a 0x94e2cd81e11312 0x403c172c7431719) (w 0x16fc587886d12ca 0x1154486866f0cf6 0x1c244c88287131e 0x248c2de81e11312)) (q (w 0x24dc22b80bd08a2 0x2c9c64545778896 0x15dc143898f0c02 0x94c3348c9b058e) (w 0x114449187091322 0x19a2129c57708ae 0x1e94156882d18c6 0x1cac2048dc71cba))) (q (q (w 0x1d1c73684628f63 0x19bc34888090f5a 0xc5c42583d50f62 0x7844c487091322) (w 0x2f422889230b7a 0x140c225893708ae 0x118c68c8a6c8f63 0x197434888090f5a)) (q (w 0x7844c483170cde 0x115c05e84510b7a 0x18ca41bc44b126e 0x1ee430287f504a2) (w 0x35a427884b10ae6 0x288434886930bd2 0x371c3d487ab14fe 0x259441b872b0812))))))) (q (q (q (q (q (q (w 0x252438b87b11c8e 0x264418b828712e2 0x16f40f089890e12 0x115c05e84511246) (w 0x94c32a844b126e 0x376c53642538c12 0x1eb437f84630dae 0x1a4c47488090752)) (q (w 0x32045d186250e2e 0x264418b8287131e 0x16f40f089890e12 0x115c05e84511246) (w 0xa1e129844b126e 0x319c39582e10ccd 0x264412982870aee 0x115c22889230e12))) (q (q (w 0x115c7c78eec84a7 0x1f8a319c451050f 0x174460981e71ef6 0x114422b84db1f1e) (w 0x1144751825312b2 0x118c1f589ea84a7 0x1a423d8c7ad0e8e 0x1dc33787f58e2e)) (q (w 0x26442048a6d0e56 0x17f431989590e12 0x25ec3d888091d46 0x7844c4831704a6) (w 0x1144491844b126e 0x115c05e8455121a 0x15dc3fa48378b7a 0x1e0415686670cde)))) (q (q (q (w 0x25643d88809106e 0x17f449185bd0c66 0x94c4bd826b1d46 0x24dc18b8455121a) (w 0x2f422581e11312 0x1ba0f0c45108ae 0x150422983290166 0x18545078ec480df)) (q (w 0x248c7768b2d0bfa 0x1be6f8806f0a82 0x40a2129c1231421 0x18940bb8d5716f2) (w 0x1afc2be86ef0b9e 0x78445485bd152e 0x1e9c4d987a50eba 0x35cc2fe8e308aef))) (q (q (w 0x263a319c5670cea 0x1e061d483b519ae 0x1fd621c822f1c1d 0x48c41bc17310d9) (w 0x34ec7608dc10552 0x10dc21987011116 0x78445484670872 0x3482518c447121a)) (q (w 0x21b41d48a090252 0x1a443128ca10e02 0x24340f088a90d1a 0x2e7e22480bd088e) (w 0x34ec504808f1ba5 0x2e8e1ee83db10da 0x2e8c2388cf30e01 0x22a45cf852f1096))))) (q (q (q (q (w 0x19bc223890d03c2 0x21b46e0888a9747 0x14bc42582310456 0x19bc36b8b9f1746) (w 0x784454872b0e52 0x28c25cfc447121a 0x76a518cb9f08d6 0x39ac096812f09ea)) (q (w 0x2a5a27acec102fa 0x26ba5cfcab719be 0x2e7c2948b85060e 0x78426d866900de) (w 0x1be7648ea30cea 0x26be50383ed1555 0xfcc5d1d01908c5 0x318e05189af07d6))) (q (q (w 0x23d41918ad71a75 0x78445485bd18c6 0x1bc4ac86751246 0x283c71082a50616) (w 0x18ba679cea31d92 0x11a47708d3b0c56 0x24dc224832d1d4a 0x388450782a519e6)) (q (w 0x3b1a315cea31d92 0x11a475189231fde 0xdc094883699e7 0x23d4131828114ea) (w 0x9ac3c44837921a 0x20dc310897b193a 0x14ec6cb89590146 0x243447a84c1096e)))) (q (q (q (w 0x1a6c395453b8a36 0xcf469d80df0a76 0x26f44c4830b0b7a 0x2a1c370872881bf) (w 0xa9419887011e4a 0x19f4395433d84ba 0x11244de833d01be 0x11b4234846f088e)) (q (w 0x179401385e681bf 0x1d9c3f48a2109ea 0x235440487ff100e 0x2562013c9711292) (w 0x1a4464e852309e6 0xd7c47b433d8d1e 0x2aa40e881cb10da 0x200401389b31116))) (q (q (w 0xe2424184a3067a 0x116c2de86bf0db6 0x34ec36b898f0186 0x2a3463e866f1e2a) (w 0x112447a87290e56 0x11bc1858447121a 0x37c4c4846d08d2 0x26841f981da804f)) (q (w 0x1a4440487470ece 0x19bc42580930a5e 0x2594013872b0662 0x33cc4c480df0be2) (w 0x16f4185846f08d2 0x23d40f08d7b0e1e 0x3a8c4918ec70892 0x337c4e68958804f)))))) (q (q (q (q (q (w 0x4a44c786e10b4e 0xe2c69d886d07b6 0x1ca439583830cfa 0x2a040ed40c388e2) (w 0x195a06fc0930a5e 0x28c29181db14c6 0x304c12a433d8b7a 0x17c26d8f95006a)) (q (w 0x16c268435f965a 0x9541f9c7c30717 0x17446098a4f17ca 0x133427384a70ae6) (w 0x142428585e90bce 0x1d8c3ae87cd0fae 0x2564051852303b6 0x222c69d817d06be))) (q (q (w 0x252421c8433086e 0x35ec38785bd12e2 0x3b1c751844911ea 0x2392236c1e11246) (w 0x2afc37085fd1916 0x13847cb85d10afa 0x1dc47244f384ba 0x15f40d185fd0dc2)) (q (w 0x17442e68c1319a6 0x974751844903c2 0x28c40918cd889eb 0x1d9c3cd87ff03ba) (w 0x15c43e8882d0b36 0x13cc27a84cd0a12 0x2a3439485bd04ba 0x35ec051850308da)))) (q (q (q (w 0x3b1c22488f503c2 0x13ce2918ea31246 0x1a4411882271b35 0x1d9c3ff886d03b6) (w 0x15c43e8882d0b4e 0x243401380c30a12 0x1cac33785bd088e 0x23d40f08d7b0146)) (q (w 0x3a8c4918ec70892 0x21b227ac9890a46 0x212c4d982311552 0xcf40ed83190ec2) (w 0x13d426685d102ee 0x13cc79886d7131e 0x9c06187090146 0x16f46bd8447121a))) (q (q (w 0x1cac33e87290d7e 0x112447a898908da 0x3a8c4918ec703c2 0x3e5401a8f3a8187) (w 0x2564596805f09b6 0x30e75180c3067b 0x2bc2ad80331679 0x1f8c6fa85fd1ef6)) (q (w 0x248c76382c719a6 0x2bd42fe446d9d46 0x17842368abf00da 0x174464d8c130186) (w 0x248c7638ea30892 0x1f0c1c581a288db 0x139c2ef8a4f034a 0x17a42f384a70ae6))))) (q (q (q (q (w 0x1f343eb85090a16 0x28c0ed87630eba 0x304c0bb846d12b2 0x16f44b889490ba2) (w 0x23d46bd870f0e12 0x146c0f089230892 0x32ec0ee438b8186 0x28c28487d10ece)) (q (w 0x135c26d855112b2 0x30c28d838b099a 0x7846bd85bd0bc2 0x30e751844911ea) (w 0x8dc3e6900d0be1 0x2f4c0ed884b0ec6 0x133426d89590146 0x8dc2f8438b8b7a))) (q (q (w 0x38a236c51b1b16 0x188411b8281053a 0xc6431284851096 0x11b432b868d0a16) (w 0x76c3b18a7f0f9a 0x23d42de85030146 0x2bd44ac42818892 0x17f4300866f0502)) (q (w 0x68c55f806d00ce 0xe2c2e88c1317ca 0x25943fa888b02fa 0x35ec38489890186) (w 0x3b1c22488f503c2 0x9c2238ea31246 0x17f44778eac80cf 0x18cc33a8ee10e56)))) (q (q (q (w 0x3b1c224802700ce 0x23d2013cea31246 0x3e3404780a30612 0x301c69d857d05c2) (w 0x185c3958a97180a 0x16f4319869f1c0a 0x19e28d89590cea 0xc9c1918c051e61)) (q (w 0x16f41858c6311ea 0x7846bd89231d8e 0x256401389371d46 0x30146d240c380de) (w 0x2b1c7708d650503 0x30c3198e0500ce 0x7846bd89231d8e 0x19e315806f1d46))) (q (q (w 0x24341da857708c1 0x1cac24184530812 0x18cc2b3898f1dc2 0x19d401389370b7a) (w 0x17f45b0806f12b2 0x248c7638ea300ce 0xb7c1808ef480df 0x19c2fe8ac700de)) (q (w 0x19e75189231d8e 0x1be26d8e2b1dd9 0x248c47a8c6312b2 0x3a8c0f08d7b0b7a) (w 0x30e1858027126e 0xb7e04d8e2503b1 0xfb4206840b0762 0x20b423184650a12))))))))) (q (q (q (q (q (q (q (q (w 0x20243ff87ad0ece 0x278c5ad438b8d22 0x4a41d9888b131e 0x21b4116859b161e) (w 0x259470b85f10e2e 0x146c236c5231b16 0x136c33789590716 0x19b4333890d099a)) (q (w 0xc2c061830108a6 0x16f44b8894911aa 0x9c49b81e11af6 0x3a8c5b080671312) (w 0x11b2061c9231d8e 0x11b64ac8ec70b7a 0x12141cb85b517d1 0x3274282860b17e6))) (q (q (w 0x187451d882d12f6 0x300c23286250f4a 0x192479844f38b7a 0x16fc5f980ff0e02) (w 0xecc1da886d131e 0xae418284f30752 0x23541c5866f0cce 0x19c4c489711292)) (q (w 0x24347638ea316c2 0x24dc63188f508a6 0x16f40f08d7b004e 0xb7c0ed438b9246) (w 0xfb4206840b0762 0x1eb43b3846308ca 0x199433786911012 0x2434236838b099a)))) (q (q (q (w 0x235463188f508a6 0x35ec2de89711292 0x2624013893703c2 0x3b1c7518b6100ce) (w 0x329216fc9591246 0x11402982550afa 0x1c9421f8f310386 0x199c183872b15ae)) (q (w 0xa140618b61004e 0x248c7638ea31a96 0x39c0dc80ea8817 0x304c0d187e3008a) (w 0x6e606181e10ba2 0x3f1c1da84df12f5 0x1b6c4c78c330906 0x310c58e89650dae))) (q (q (w 0x304c0d187e300ee 0xc1c0dc8d3b0ba2 0x16f40f08661060a 0x19c4c48027126e) (w 0x114c486828516c2 0x248c7638ea31a96 0xfb456841b98816 0x4a41d98fc907e2)) (q (w 0x34ec29a848287e3 0x894075829d00a2 0xc2413183f110da 0x114c4868ec70b7a) (w 0x2b465387e287e3 0x17cc12443f187e2 0xc24073802d00a2 0x1a5443688c1011e))))) (q (q (q (q (w 0x222c5368b7702fa 0xa144ac80c30b7a 0x6e433684cd1a96 0x2d84229890d08da) (w 0x248c0f08d7b1d8e 0x23d4751831f1096 0x19c4c482df062e 0x6e41f88027126e)) (q (w 0xa14486846d1a96 0xc5c42588f508a6 0x7846bd82df063e 0x19c4c48027126e) (w 0x248c7638ea316c2 0x2fc42e7402d8186 0x2b446087e302ee 0x16f404780d101ae))) (q (q (w 0x32f418441b98a36 0x310c2a884b70372 0x6e6266895918e2 0x154425b84bf1979) (w 0x21b40478e170612 0x29b40be86951182 0x35ec2de81b91116 0x30c4918ec716c2)) (q (w 0xe2c18f884b050a 0x2564016851b099a 0x3a8c49b80671312 0x784013838d08b2) (w 0x4a47048ad08373 0x2b4c230886d0f4a 0x130c60382ab0752 0x310c2a8847f0982)))) (q (q (q (w 0x1024798843f18e2 0x1984182872b15ae 0xe2c18f884b0372 0x24dc6bd85bd099a) (w 0x30c5b080671312 0xa14016851b12b2 0x9c1c684591a96 0x248c7638ea303c2)) (q (w 0xecc52586948187 0x3f1c091886d03b2 0x16f425b84c3007a 0x15420dcc5d102ee) (w 0x1f8c03b81b91696 0x248c2e88c130346 0x9c49b81e11af6 0x19b4182830700ce))) (q (q (w 0xe3422c82850186 0x3a8c5b0802703c2 0xb601689231d8e 0x23d4061c31718c5) (w 0x2564016890d08a6 0x7846bd85bd1246 0x19c4c48027126e 0x6e626d8e2a805b)) (q (w 0x334c183899f0dd5 0xb426d866d0372 0xb675189231d8e 0x2bd405d80b71bc9) (w 0x3a8c26d802d0bfa 0x76c1f58ff4816f 0x371a05dc317135e 0x19bc53686910e86)))))) (q (q (q (q (q (w 0x93c28d86011ace 0x2ec0478f7b00be 0xc5c2e88c1302ee 0x16f426d80b711ea) (w 0x3a8c0f08d7b1246 0x19c4c48027126e 0x1df415a40b7805a 0x4b41a0873b07ea)) (q (w 0x76c0ec809b0142 0xc2215ac75d0f3e 0x1c0469d86170572 0x166c4c780ff18ae) (w 0x11842f483a9076a 0x148c15a87a50fae 0x1a544368e1712ca 0x16f44b8894911aa))) (q (q (w 0xc6c18588f50bfa 0xad618f884b063a 0x63432f8e110fc5 0x1024536872b1ace) (w 0x3b1c3878177056a 0x243401685fd1d46 0x256406188f508a6 0x24dc0338989016e)) (q (w 0x16f40f08d7b004e 0x174215cc30b1246 0x3b1c204872b0cba 0xb7e0168ea31246) (w 0xc2456b82731e61 0x32cc2e886630cba 0xb7c15a817d1116 0x3a8c763870f0572)))) (q (q (q (w 0x114c486802d0bfa 0x2dc4ac80c311ea 0x9c49b80671312 0x248c2de81e11af6) (w 0x353412742b58616 0x212c15a80a7015a 0x256406188f5063e 0x24dc0338989016e)) (q (w 0x16f40f08d7b004e 0x39aa15cc02d1246 0x179c2f4850b094e 0xeac4b28ce30a46) (w 0x1f5c43684611c2e 0x1d7434a87cd0f4a 0x76c4458a6d0ec6 0x93c15c8177031a))) (q (q (w 0xad404780a7015a 0x252446a831f1096 0x114c486802d12e2 0x2dc4ac80c311ea) (w 0x9c49b80671312 0x248c2de81e11af6 0xae65d989be856b 0x29b434a886d0b26)) (q (w 0x3a8c0c681030216 0x30c47a8453121a 0x19c4c480b712b2 0x7846bd8027126e) (w 0xc160bb89230b7a 0x15cc27884b10f75 0x179c34886931392 0x1cf470b89650a46))))) (q (q (q (q (w 0x26c050812d1096 0x28840ed81d916f2 0x1eac436875d14fe 0x118c34a87a50f52) (w 0x16f44b8894911aa 0x1d9c09181d8860f 0x1c5c348880917a2 0x64403b866f0fc6)) (q (w 0xc1c2048a6d0e56 0x17f47638177060a 0x23d4229890d005a 0x262405b89590186) (w 0x35ec013893700ce 0xad449185bd03c2 0x3cc41398620860b 0x141456b8625090a))) (q (q (w 0x1c5c266865d0d26 0x222c65980770ba2 0x1ea40be882d14fe 0xb7c23183070f4a) (w 0x114c48682b5060a 0x2dc4ac80c311ea 0x19c4c4802d0bfa 0x35ec7518027126e)) (q (w 0x248c0f085bd1d8e 0x19e3e48690805b 0x275203bc4f71899 0x111401340b78206) (w 0x9ce5968958804f 0x5c215ac2e51b8d 0x8946b842df8096 0xc165a6855085cb)))) (q (q (q (w 0xc1e71082a5141d 0x3cb476e83c3138d 0x1b6c08e8e848717 0xc944898f311392) (w 0x288479480bd0892 0x19c40380950146 0x133448b85230d22 0x19bc18585cd1356)) (q (w 0x3a8c33a89210cfa 0x173c5c08a28823b 0xc221f8c57d0b02 0x17321fac0ad04e2) (w 0x15742e7440b8aba 0x327c1f88728881b 0xfc6016870d1d46 0x1544794804501d9))) (q (q (w 0x12042f0811d102e 0x47648b8ea30cea 0x166c08e8b051e99 0x3a8c26d85cb0b0a) (w 0x35ec51481770902 0x704205840d0312 0x1c8c20681bf0376 0x5d4796411d9d26)) (q (w 0x1afc51e83a90786 0x3a6452e446d8b0a 0x11b459189210aa2 0x120440b8f29008a) (w 0x178475189ab122e 0x166c5c040458402 0x17342668f55008a 0x11479b8f4c808b))))))) (q (q (q (q (q (q (w 0x6ec0e08d7b0aba 0x5dc5148189037e 0x3a4c3898a1d0812 0x1034240811d17e6) (w 0x116016870d07e2 0xaa4153813f02d5 0x1a5424f86211e5a 0x9c45b088fb0bfa)) (q (w 0x19a46bd82c708a6 0x28a40c481bf0376 0x19ec59384d702ee 0x287474980450906) (w 0x1c4c1f88409087a 0x116016870d1d46 0x166416385cb0cd1 0x1a5447d814b08a6))) (q (q (w 0x3a8c7e384951e5a 0x248208ec17708fa 0x3ad473488c119ce 0x245c45b891b0e26) (w 0x9c60b68f2c8377 0x3cb208ec11d1af5 0x4721f8c8fb0d2a 0x1146598a290312)) (q (w 0x1c4c50e84091d46 0xfc208ec02d0e1a 0xfc623e8fc708a6 0x23ec25f869504e1) (w 0x230404784530386 0xc942b389210a46 0x41c08082ed00a6 0x6ec05e83f104aa)))) (q (q (q (w 0x11f40d28c070c92 0x173c749840908fe 0x174426d8917099a 0x8040e98ea3023a) (w 0x28740228b1b1e9a 0x14e016870d0e26 0xfc4080c56b04a9 0x301c32481bb017a)) (q (w 0x11fc0d2805303da 0x1c4c50e8409008a 0x136c26685cf1d26 0x1c34751811d0ba2) (w 0x3eba029c1d3005a 0x38fc0ee41bb8c92 0x1e94568875d0692 0x1c346e481290766))) (q (q (w 0x16d45bd41c383f2 0x6ec79681c311f6 0x22dc48a8c070c92 0x27220e1c47f0e1a) (w 0x3cb476e8c1f1446 0x3f1c45c42719eaa 0x70c02942ed88fa 0x28742048045034a)) (q (w 0x136c48b8e930e26 0x1c34751811d0ba2 0x51c01e4053805a 0x12546458cbd1f6e) (w 0x15ac23e88b9009a 0x14c6bd847f180e 0x114749811d0b9e 0x3baa026c02d0e1a))))) (q (q (q (q (w 0x148c1c540538312 0x136c0458917044a 0x3a8c2e881cf0396 0x14c6bd82011eaa) (w 0x70e1c58f54823b 0x174a026c04d0e55 0x205c5b58f290246 0x166c09f81708717)) (q (w 0x136c25f8b8482e3 0xe2c091891705be 0xe2e0258ea316d6 0x146c2918def122d) (w 0x28a402581710716 0x3a8c100811d02ee 0xe2e23e80531af6 0x3b9a1f8c2291635))) (q (q (w 0xe401b8f39098a 0x28a447b817102de 0xd340e8830b2076 0x244c11384710396) (w 0x32cc1f88f4d0716 0x3a8c33a89210cde 0x1c8c35f802d0e1a 0xe241c18f55009a)) (q (w 0x5be022847f0dc2 0x4a429489cd122d 0x23ec05e80dd019e 0x7ec223844908e2) (w 0x5c626d899e819f 0x148c0ed8917011e 0xf0c0e1838b990a 0x7440bb80cf1226)))) (q (q (q (w 0x3a8c65981cb069a 0x3cb40fd8edd1eaa 0x70c0bb838a819f 0x3d54751811d0786) (w 0x35ec79681fb1dba 0x394a08ec47d00a6 0x8ac47d8f290776 0x33c08e8913088e)) (q (w 0x19d44908edd03f6 0x3d5435f802d0e1a 0xe240298d7b0706 0x32cc02687230dc2) (w 0x11423e8ea308fe 0x40da067c16f1e5a 0x1bc475589170246 0x1d744d98b7903b2))) (q (q (w 0x11940bb87a50f4e 0x244c18f81cf0786 0x7b41178f290116 0x33c7a68b1b045a) (w 0x14c6bd816f1e5a 0x11f47aa86e10712 0x2484022847f1966 0xb43868ea30cea)) (q (w 0x22e02687230d7e 0x245c6bd8bed11f5 0x2c3c7dc821b16f6 0x33e324847d1636) (w 0x107c3a083430729 0x1c340ec86950ec2 0xfd445c411d8252 0x173c2e8856b0cc2)))))) (q (q (q (q (q (w 0xc6c05e811d02ee 0x244c11f8e07062e 0x1c041d483db0542 0x22dc48d8713034a) (w 0x74c14586751242 0x1c345bd88fb03f6 0x3d342918f2d0c92 0x32cc36b8f31019e)) (q (w 0x248402287230116 0x1c34751804d0cea 0x11404585b5005a 0x28a46458fb682df) (w 0x11f426d85d1133e 0x173c08f81ca8387 0x381c18d811d02ee 0x1c041d483db1226))) (q (q (w 0x22dc48d8713034a 0x2dec47d81fb0516 0x148c6598f310e1a 0x1c3475186751242) (w 0x19240b785b51e5a 0x33c7a681c3122e 0x11fc65986d71e62 0x248402287230116)) (q (w 0x1c34751804d0cea 0x47c2e740cf805a 0x33c6bd818900a6 0x11423f8cb308fa) (w 0x1b5c02687231d46 0x1b5c79881bb0116 0x3a8c0228cb30116 0x3f1a045c72900a7)))) (q (q (q (w 0x47651480cf88fa 0x4742e7856b05d9 0x476016870d008a 0x9c436184eb0bbd) (w 0x245448d8edd0c52 0x11843d389b30e1a 0x3cb40fc8f550786 0x17ac18f8d1a82df)) (q (w 0x2c6c11685af1e52 0x1ea453f816f1e9a 0x2cbc7aa83c308c2 0x3cb40fc84a3034a) (w 0x1c4c2048a1d1d26 0x19d4490866f008a 0xb43868ea3009a 0x14c394811d00a6))) (q (q (w 0x47610d8b1a80a7 0x3d5422f83b50261 0x23c0dd87ad03d6 0x19c0f68f6f1012) (w 0x2f418b82b5171a 0x4747a6852308ae 0x102421c8a1d1d26 0x133426d89170116)) (q (w 0x14c6bd81891a32 0x13433786751242 0x3a8c016870d008a 0xab451240458e26) (w 0x35a467b87e0809b 0x34c2029c0a3062e 0x1f4432b408b8766 0x252446a80a319ee))))) (q (q (q (q (w 0x408208ec5bd12e2 0x7e4467416f8766 0x286c1c78a5a834b 0x6961d981a48387) (w 0x71a0e7c51f09a1 0xb4c407422b8316 0x1424065806509ce 0x148c18b8e06847f)) (q (w 0xbb629189c484e3 0x1432070c0e10561 0x19426842b18146 0xac428f8b9b0f8e) (w 0x73c158431ba05e 0x1b5c33d8630839f 0xe5a1c4c3d719b6 0xe3e094838b8766))) (q (q (w 0x1e94416831b2045 0x1a9a18dc31708ca 0x3b21f8c7f11036 0x26b45bc441f8462) (w 0x1aec44f446d863e 0x229c69488328987 0x13ce0fc8ed289bf 0x13d67b58863113e)) (q (w 0x21c428fc70510d9 0x2d641168e348a53 0x229c18b88988a6b 0x130e26188a68a77) (w 0xac22adcd3712ad 0x228a2bbce4d14c6 0x130481245858146 0x2474384897e8ba7)))) (q (q (q (w 0x27bc0ec88a68be7 0xa5a305c7ad0ece 0x42412544ad895a 0x15b40a285988c2f) (w 0x76444c462b8932 0x3dda305c7670c16 0x7743b08741071e 0x18ce4db89ee8c63)) (q (w 0x3a8a32bc9e30739 0xde41ae465f889e 0x15747198d508d37 0x10a421685cf1a76) (w 0x1a9e7538ea307f6 0x1aee2418a7d1a9d 0x4942be8ae31685 0x197c05e86a70e52))) (q (q (w 0x3ddc7538bd50d76 0x4942e446a79d46 0x2c245c0813f14fa 0x2b545a18a690fc6) (w 0x197c5ea86a7017a 0x3a8c22287dd1d4e 0x48c13586308d77 0x165c7ae84bd0146)) (q (w 0x12546108fc71cb6 0x172c53e825915f6 0x120c370819f0342 0x1aec2fb857d0592) (w 0x2f42ff87291aba 0x35e45ea85bd121a 0x3a8c32f8f6d08a2 0x3bbc72d42c99d4e)))))))) (q (q (q (q (q (w 0x23c0518093100a 0x68434a81db011a 0x197c05e8ea302ee 0x36dc1548a488afb) (w 0x24c4258541162e 0x2ca43f145f7811e 0x2d3c2ae8f790c63 0x13742fb8a0910da)) (q (w 0x17de2e885cf121a 0x28246fe851b1009 0x138c051850900e2 0x13345bb85f71cb6) (w 0x1d74416857d0ba2 0x34ec1da84610f4a 0x10a4216842f0fba 0x35e41648409084a))) (q (q (w 0x3a9c7518bd508a2 0x3db4486865f017a 0x1a9c4b2898f0b7a 0xc5404584bc8593) (w 0x21dc4258d270376 0x243432286a31c36 0x120c19687dd0b7a 0x1cac33f87290daa)) (q (w 0x3db416484511af2 0x3a9c751865f017a 0xb24658872b2062 0x1bea2becea31d4e) (w 0x1c8c5978483024a 0x1914351869f09fa 0x32c42be842d1a76 0x3a8c164832d0fba)))) (q (q (q (w 0x49632f80bd1d4e 0x9c486808b0fb9 0xb262de8ea3089a 0x49418580bd0146) (w 0xc2c164457d8cbe 0x36c431742c9824a 0x2be41358f5d091e 0x34ec214844d121a)) (q (w 0xcbc19a85170fba 0x24c4258541066e 0x15f472d82c9011e 0x2f47538ea30bfe) (w 0xb2632f81250616 0x3a9c214848d0c5d 0x16fc1e7457d9d46 0x145469d84d30afa))) (q (q (w 0xcdc19783350a2e 0x24c72d884b0a82 0x2f4753808f0146 0xb24436865f024a) (w 0xcb42dc83ce8afb 0x18747ae43cf9d4e 0x98c13586450bef 0x10242168a5b1a76)) (q (w 0x17fc33f8cdb0e56 0xc2c2de80bd1d46 0x1f742be865f024a 0x1192353cea7065a) (w 0x27043d285930f02 0x9ac6e682fd0246 0x1a9c2df8cab1eba 0x17fc19687dd079e))))) (q (q (q (q (w 0xc2c2de80bd1d4e 0xb24436865f024a 0x164a1e7c90d0afa 0x3d7461086a79536) (w 0x270417e89bf04d6 0x119453887a50246 0x16f405e85ff076a 0x21b432f81250616)) (q (w 0x263c486857d0592 0x2f547518f77079e 0x3a8c2268ea7079e 0x353a092cea31dfe) (w 0x6843f142c9960a 0x29d418b8f76879f 0x4a47e3886c8afb 0x111453b46bb88fa))) (q (q (w 0x3a8c2ff861f0c7a 0xe342de81251312 0x9ac3d28f5d092e 0x7742be875d04c6) (w 0x49435d85bd1312 0x279428b44979d46 0x24c72d884b0922 0x11fc24b808f0146)) (q (w 0x1b7c61587268923 0x124480444979c5e 0x354c42544919d46 0x9f401e8f5d015a) (w 0x4944c485ff04f2 0x9fc30f40ad8296 0x2b405e8f651eba 0x111c4b287dd0786)))) (q (w 0x322c58284c7131e 0x311c68984bd0b36 0x243424a814b1f8e 0x4944c485ff0922) (w 0x3a8c77f847d0b7a 0x15b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14647012050793696149510),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(17,100957333674368742474727496),(19,16241926258),(20,9187519003930297753801),(22,16241868914),(29,1058472916629209118),(34,1139543759115231370),(38,51684530623402246461054990),(41,153824247165833033334017361607349995044895),(42,9335133469124001595504),(43,1049431081818857606),(44,12953460790),(47,129206576603278),(48,55497419007051623021921723318199173186),(51,34156139261164601313984526),(52,8892398125847945208020),(55,1058470171139063982),(59,7564079388915934544008),(60,129206643695786),(61,203543699298603833271004418297796624095009789440016390),(62,76473745654670719161204814),(67,62871706577759590912499848),(69,19647073926776208520060942),(72,673463562802440916150167601159),(86,1089999766174097522),(90,1058460275534192779),(91,1237139),(93,279794096099992167325771186190),(94,1425454),(96,138549068783646),(97,34155069282443334821085215),(103,13490135175),(105,239478555724302879372056982676053456799775627191435274),(111,2292179709579346624818027962777617),(112,7711585796857854591121),(120,708186330525489717430808944659),(123,138550948642846),(124,282270278373146871828672757766),(125,534854176828936409132123234440),(126,134700644655253),(127,1139547609419415733),(128,116009819259014),(135,64383048328715367900954771),(142,40211662173569042025778420885265702943),(143,954879131560116373),(146,133057082114162),(152,716156463526002742),(153,9150666050926625734753),(156,139104530301141),(171,945858186933665938),(177,4401797920247394928487996469682316),(179,1080964526017429616),(183,8929066367482266591257),(184,129206509445262),(191,7121262966551994310710),(193,163425615864559321056148537350),(202,8855279415932480438384),(204,118761350373577),(210,2398324455051618361358),(218,212523165492200682788326650029407069528578917757329434),(219,6715331001493094449206),(220,129207784562827),(221,136902687924377),(225,1318505194271295110744755803512846),(231,55501962298995931146417939957531533322),(235,299598114081900267279946555406),(240,16241647730),(241,123709554942103),(242,65288672696703320975310984),(244,7969714102104837218440),(264,1008911879848984609),(267,2454431560583041301546289728946210),(273,127007687368839),(277,56826413324833400558870668),(287,3724594692983981452022272735066774662526672910),(292,91819019944070),(293,94018043199622),(294,98416089710726),(295,124804368777350),(297,127007485706263),(298,92918531571846),(299,95117554827398),(300,99515601338502),(304,194621209395299),(310,10847144907794660253702),(311,10847144912192706764806),(312,5131915129334377348525698933186592),(313,8929282591950352826446),(314,1117024664487215311),(315,1139544311555858619),(317,1121524415823773900),(320,9335137998011389796520),(321,1035927981531660455),(322,129207784300683),(323,1058470171139063967),(324,1035927981531652230),(328,7600878300365559554063),(329,8633941003393546067999),(330,2271889873848535090615370587144226),(331,297137347494716231541116469282),(337,7637749276568598986887),(343,720663362091008142),(344,12322780866295170981919),(346,279807093454649707523289243680),(347,10994736881380184383498),(348,129207180607641),(351,5829855740962542395422),(355,837765199746654346),(356,132506252378316),(357,9335137998015013798062),(358,1139543212648210586),(364,123708346933398),(365,139104530112690),(367,65289410679054060817121415),(369,1049465171511754958),(370,65289410557456870878118033),(372,515044717463179285298995609736),(373,1121528813870252205),(374,299615645461932311582263738393),(386,594276508710496062912792690845),(387,1139543212648169641),(397,153825243721692025864417567331410237456415),(406,139104932995265),(413,72542633523834856305410182),(414,1090000316399501390),(416,2028404386284037923462673126735878),(419,8855274888140710928435),(421,11289920815357093109778),(422,76471494841104117466824848),(425,8892199937224012447774),(429,837769598330101906),(430,1089971177462849682),(431,129206576603305),(435,1819518576525467666),(437,56825306493165181198278796),(438,14094090329),(439,1139547060939006169),(441,14094409915),(442,127243722429311588778786836),(443,133605831123130),(444,16980025523),(446,7416487435122425118868),(450,73752444949302858809950342),(452,76473745627647470988599449),(453,11437274089914821189654),(455,11437274089914821238809),(461,102266997989522),(462,10551785325185745502233),(463,102266997989527),(482,1139539913576374460),(484,9335174016365330169934),(487,8929066390027691409522),(490,8929151952371149299727),(496,75264192533143952200892568),(498,1116998273120706712),(504,130568453148416927244681254),(505,1751976678219415627),(506,6494042137350382952583),(511,34155991763778153507848224),(517,1745098),(518,1745050),(521,7084252354570109820987),(527,62871263855890825760309384),(566,279798327561780294207553093649),(572,29319845686869884500394006),(573,14794739153262386675778),(580,1121528813870244045),(581,1468229558448218118),(587,5132063721132078088643744392986760),(592,1035946675645563080),(594,1260137761519281789203228564745639159862132767),(596,59822521789457141373682874577469112358),(598,297137347494756763937762803746),(606,133056611680280),(609,4868332949770555592031013840355358),(616,1486246156249423882),(623,911196410293036462894704099358),(631,4612122915974116999197),(633,8265006119715432816665),(634,1008911880251703329),(640,130302598029450),(647,116562259968150),(648,1085484072322023622),(649,936862535705477262),(652,950373334117474446),(655,133051108532248),(660,138554706690072),(666,136904298438801),(668,1139547611097399503),(669,8855301933373747224606),(675,9335174030111238922385),(676,127008089825415),(678,9335137963375833579550),(683,1080987069898670224),(684,1008923428546789520),(685,8855365002462174257199),(690,529526884168629542562048714466003387629583),(691,1139543212648112304),(696,279803768576604378913216659487),(698,1116992773347090489),(699,23879015370789649801011222),(700,16617236399593237087901235419493253126),(706,8486213898727913283599),(720,15704998003),(734,16241279009),(735,136903761952921),(736,9150449853946866901047),(745,8855486617253091852491),(746,123315045737123898500644930),(751,307039356319737415769300418588),(753,72846304000435343800713398),(761,138553901662310),(763,8929278101546744463462),(765,15705358563),(766,16242229475),(767,16242262243),(768,1090000867430719627),(770,307042076882487431396084695084),(771,206716307021912),(773,8782877627634299040958023794376726),(776,31435871654542306642878486),(779,806238351946498182),(780,1040456322586566806),(788,4464548965583463874585),(789,1094501716937072787),(791,76473708765689469635887285),(792,73147539250063987224690802),(793,299616552525263421529146122272),(794,117570471175457090184601610),(800,1040442028130115750),(808,9150670557827942711496),(811,344385861682438966130957630130980118544409),(815,16242262191),(821,139103993176251),(824,10551893420373029634070),(825,123705595469969),(835,9298240006262598221958),(842,2398346975798534291481),(843,1008905284121591904),(844,9335174030106943537182),(845,1139543758846976146),(851,118760947646614),(856,134706483388595),(865,13872496542212319518776),(867,14757953769650516557876),(873,136903292166328),(876,1121531011081502901),(878,96718677764131256539545629),(879,9335169527061367193780),(881,76171514204273961841918163),(882,1117019163707097185),(891,69518842685763405895426071),(892,9039881982802352586920),(894,1121530463808970936),(897,132506251927705),(904,2515301073221988146218706173182010),(911,7627097172625338603273428251639856),(920,14351864145614343323654),(921,936862532081139847),(922,14499438098204019736582),(923,14315123789751604543522),(924,2312442300355490579888528234397714),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,3449143),(930,3514655),(931,3547439),(933,24846642993039092099235815724867576661325478240270),(934,3481873),(935,3514641),(936,3547409),(937,3449113),(938,3514649),(939,3547417),(940,1292558934397468686),(941,3416349),(942,3383583),(946,136905573728409),(947,3547423),(948,14499591230488700059682),(949,14647165183078376472610),(950,14794739135668052885538),(951,14499591248083033849922),(952,1783493629810917434),(953,13892796555),(954,3186983),(956,3186987),(959,3350827),(962,3481903),(964,34155991687194967395319822),(965,3186995),(967,8265118726203019632697),(968,1819522426829881402),(969,1589801458478759958),(970,16624574905800796888285198),(973,3547447),(974,1008911880251736097),(976,2398346971400487747601),(977,80273610948675),(982,3547457),(983,3187043),(984,1072087206259336866963938205728),(985,1837536825339363386),(986,14647165200672710262850),(987,3187015),(988,14942313105852063088706),(989,15052993570294320398402),(990,3252579),(992,1035927981531652239),(993,3187019),(998,3481935),(999,3514703),(1001,9335137998013805895825),(1002,711649014735487006),(1005,1139547610829119705),(1006,133056612008000),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1012,3383655),(1013,2941263),(1014,136903694032953),(1017,123709018439840),(1018,139103321989277),(1020,111526358554691710335696904),(1021,1139543212648243401),(1022,702641815480746012),(1025,34156139261156903524630560),(1029,122406174417886809864421391),(1030,1008893188419747873),(1032,1053922586415644778),(1034,36574286124867380446691360),(1035,3579064710499651502097),(1038,132505312829647),(1039,14295449747),(1040,9187573055923462873301),(1041,12281397278),(1042,7969939295831846011032),(1043,98968060395688),(1044,3416445),(1045,11806208973589243494429),(1046,3383631),(1048,702640711069343775),(1050,76473708761179823231574216),(1066,684627416971264024),(1082,16242262141),(1083,132505379938449),(1088,1053968769125638291),(1096,9298276039463032750258),(1097,1008911880251637793),(1111,133605159788691),(1112,851282596369686674),(1114,819735405792378934),(1116,837749804301860922),(1118,864771402066083904),(1120,24181431311140196295327758),(1122,927821796849270862),(1123,1008886590141939808),(1125,23879015370781403396653070),(1127,16926990841650492131713038),(1129,1139544862251368652),(1131,123617277192009961460531234),(1133,139104529907893),(1135,1135006073687965820),(1137,1139544312226742453),(1140,34155991687204313848209440),(1141,139104932954293),(1142,7527100332376132321416),(1144,1135041812513890473),(1145,133604220297363),(1148,129207180583113),(1211,38884584222152624673024945944762114080),(1226,16309223622),(1227,11437508310082001494038),(1228,1080969473349263407),(1229,12322934001327489499206),(1230,119311240405195),(1232,11142342353119804121105),(1233,2629919),(1234,9150512907648506642489),(1235,62871780463815627174445190),(1236,9150621011627119288416),(1237,15772303567),(1240,1292568830941724704),(1241,3449209),(1242,113262180851790),(1244,3088753),(1245,9150593986187708997784),(1246,139102785249468),(1247,14564294809),(1248,3383599),(1249,936862535436583047),(1251,36574286124865180886564896),(1253,13872496542763753201752),(1254,279803768576604364068803043350),(1255,711654509541597217),(1256,111611974123661),(1257,58034269170230913495998497),(1259,74962367014719950362837190),(1260,3481959),(1261,116009685147786),(1262,1990858),(1263,702645114417717281),(1264,977397681265098894),(1265,86749762154834878104272928),(1266,116562259992721),(1267,133605830647955),(1268,2515288693821595256373964144181282),(1269,11142297321521979711530),(1270,71635164107590728847581198),(1271,11806425149669892284448),(1272,14206428078128464511811598),(1273,8855301932278463569979),(1274,12987016787981636935697),(1275,127008089776263),(1276,13557522591),(1277,1094477525801844870),(1278,11437526296992653131814),(1279,1135043461982617785),(1280,13577348635934796931113),(1281,14027399318),(1282,8265082710607321956496),(1283,14508844018487257410519054),(1284,10551974489564368805902),(1285,1085496716772851885),(1286,76473265818621481326051484),(1287,1139543212648366288),(1288,127007485771918),(1289,15100805274),(1290,136904768422041),(1291,1139547611231568050),(1292,1139543212648317130),(1293,19647258394216945615552526),(1295,12952387614),(1296,3514721),(1298,24181431311148993462222862),(1299,118761148833927),(1300,86322065752122),(1301,1134987379708313724),(1302,127007553347786),(1303,15100805273),(1305,13893214362),(1306,14094393501),(1307,34154552733070276633559054),(1308,123709286916303),(1309,3383607),(1310,36574286084320138514333728),(1311,279794095952431733781381193750),(1312,19647073926779507122053142),(1313,1292563332980850710),(1314,195611453197918226425913270294),(1315,2547999),(1318,9150593972441799458873),(1319,14315123807345938333762),(1320,1139547611231617208),(1321,14496743571),(1322,2150183023526277184971203076702218),(1323,1139547611231699122),(1324,1094504467595583658),(1325,19647258394225192422604814),(1326,34155733468823776722681870),(1327,9298280537558256320614),(1328,13577312604387119996945),(1330,1139543210634641553),(1331,127008090243279),(1332,14094557323),(1333,1134992872366907451),(1335,13208413754460270542886),(1336,19647110820264355939139598),(1337,1094503917571096746),(1338,14508844000472858901004302),(1339,6490985164575116540406651842584608),(1340,132505111175335),(1341,9335169526511208628397),(1343,3481969),(1344,1292595222710714416),(1345,7859258833587202654361),(1346,123709018071185),(1348,1040445877024571527),(1349,11806208971939372072977),(1350,139103993176252),(1351,6494024117452704669832),(1352,118761551610006),(1353,1116998273120780461),(1354,7084382987553988771984),(1355,139104597450987),(1356,945868085222645910),(1357,14161641672),(1358,113813010628743),(1359,65289669010057027776749704),(1360,113809520967815),(1361,102266796220470),(1362,132506252378321),(1363,12323397862193168048142),(1364,13872496542762679066649),(1365,19647258394225192691040270),(1366,1008893738108371040),(1367,1116976274834137143),(1368,1040455772629557383),(1369,14094393503),(1370,118761349890119),(1371,132505379938511),(1372,13872496542762075086873),(1373,13208332681418425950255),(1374,945857636842258569),(1375,129207784136843),(1376,129206509420686),(1377,72846488503903778604712080),(1378,133053121257526),(1379,1139543212648317098),(1380,7084261359569871495198),(1381,34156139369243293977493518),(1382,13557522579),(1383,1117027414004408500),(1385,1121498023584948377),(1387,16980476085),(1388,16980082797),(1389,16979435581),(1390,1085497268072218825),(1391,1693488158186602552),(1392,9297875170711779197052),(1393,132506252411087),(1394,129206710821018),(1395,1080959577744744497),(1396,8855301948225745174700),(1397,1116998270905163831),(1398,1094498418536603798),(1399,16309108890),(1400,31905163606905011477421262028679675921),(1401,3449191),(1402,127007486197902),(1403,114363102478475),(1404,2398324453952576544793),(1406,118761349931155),(1407,14094508182),(1408,1035943376841785478),(1409,932325396946477102),(1410,15101272268),(1411,7084401006900703273116),(1412,115462613680263),(1413,118760880169110),(1414,1013428677642903702),(1415,136904298930380),(1416,16308740243),(1417,123709554942107),(1418,16980475965),(1419,1085497266461343889),(1420,1042418959786412277015595376678),(1421,15101141152),(1422,139104596959389),(1423,29319845722916825407553568),(1424,12987016787981636993041),(1425,1139543212648243404),(1426,16309223574),(1427,15772262554),(1428,112163474841735),(1429,1121528814205984976),(1430,129206576603334),(1432,136905573990569),(1433,6715398548333900587023),(1434,131955556220987),(1435,6973675491067398676618),(1436,1094498968359362743),(1437,123708817023121),(1438,127007620407462),(1439,1099011915513651410),(1440,1085494517749383337),(1441,128656954998988),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,123709018054801),(1447,1532051),(1448,1121528813870252208),(1449,869296444452053046),(1450,123709622419609),(1451,29319698112917294823981070),(1452,123708816728209),(1454,711654513233231905),(1455,127007687565462),(1456,139103993348301),(1457,8855364996965891448886),(1458,1058460275534569670),(1459,29319698112943136233275424),(1460,1292563883072307222),(1461,29319698112917294823981078),(1462,139104060022955),(1463,12987052816778052313120),(1464,1008889889078911009),(1465,4103505916690493054526937070523963172245274690),(1466,55616491349509745386070151),(1468,10551893412126692425745),(1469,1121523865061089449),(1470,1139543212648186057),(1471,9298167905236373741599),(1472,14497235079),(1473,113813011087441),(1474,114363102478471),(1475,115462614106247),(1476,134704470311047),(1477,127007485812883),(1478,111225344855148633803726895),(1479,75264598469620858474897608),(1480,16711950544),(1481,15101198425),(1482,15906521293),(1483,16309149835),(1484,1139544310682984601),(1485,279798327561762288056119066655),(1486,130307229155533),(1487,1139543212648177871),(1488,13208413754460270772294),(1489,19647258394216945615585294),(1490,1121523315976364201),(1491,1040455772629491847),(1492,1121530463808970968),(1493,8560329705972183711912),(1494,139104933011692),(1495,11806479223652350337056),(1496,117269494144196338226946082),(1497,15772303565),(1498,14094033031),(1499,1121529911972389045),(1500,74961665912330613857640519),(1501,9298276039463033012434),(1502,14496743495),(1503,36574286156395326617550880),(1504,36574286156377732552261664),(1505,122105197422654854925770786),(1506,1085495067505270953),(1507,1504311682318065678),(1508,96718234826095207838384153),(1509,596758433233301074223644999712),(1510,139101979893948),(1511,123705796829329),(1512,127008089751687),(1514,1139547061408899277),(1515,16309166285),(1516,139104060186811),(1517,1292568831210225696),(1518,819754099772031030),(1519,139102516641946),(1520,626471715292262001864601960480),(1521,130306356682952),(1522,837756402579759239),(1523,9298240006267967496396),(1524,14497136663),(1525,15772278938),(1526,4564002723181297032928555589623839),(1527,1013428677642551441),(1529,1139547610761756872),(1530,1094503917571219669),(1531,1085497266528444587),(1532,8892393620048891740359),(1533,16175079584),(1534,139104395567261),(1535,9335174029561348849864),(1536,9335169527061300281544),(1538,139104396075189),(1539,1139547061408858324),(1540,7084252339176946802713),(1541,5903674262249404506251),(1542,76473708761179823500034248),(1543,118761349963929),(1544,139104060186781),(1545,1654931),(1546,139104060055725),(1547,70427898814747242860322966),(1548,828762948696850585),(1549,1139547061408858329),(1550,53199119357155448965939336),(1552,132506655146185),(1553,127008090169494),(1554,1094507216374653129),(1555,1121523865060974745),(1556,132506990485680),(1558,1441249191900151840),(1559,76171477315286115515269330),(1560,720663361889706126),(1561,9150666051479267508390),(1562,7121294492848293650486),(1563,9298276032309361516649),(1564,133605831155925),(1565,139104530219221),(1566,9335147005214604058805),(1567,1116998272919207993),(1568,130305953980587),(1569,123709554925713),(1570,132506923581645),(1571,118760746180743),(1572,115462009725063),(1573,127007687123079),(1575,411078048925822023393198867443441444667426),(1576,1139540460647637147),(1577,977393281539686424),(1578,1085494517883805879),(1579,1121523315305160857),(1580,851282595832750218),(1581,133606434644107),(1582,1085496716705276043),(1583,15771885707),(1584,15772115083),(1585,23878683279857277890461727),(1586,1044962122311000233),(1587,8707921672960638042284),(1588,139104060137627),(1589,1067481768171782315),(1590,136904768463029),(1591,14093443095),(1593,132506251952281),(1594,116561924006023),(1595,76171182131347189529133243),(1596,1085496717980852429),(1597,9150670557277851353295),(1598,16979992749),(1599,1261643),(1600,9187523510829668040878),(1601,7637771781922016583734),(1602,710614156725252678529719926816),(1603,1139543210836074669),(1604,9150296691430516383774),(1605,16711885004),(1606,1040448076047851662),(1607,1040448076048294042),(1608,127008090022023),(1609,1089987120515678387),(1610,9298280542513911234761),(1611,8892389116998885998797),(1612,114363102011527),(1616,1121523865061171353),(1617,11806479192865622130720),(1619,1286291),(1620,11806479192865622065184),(1622,1139547610493149365),(1623,139103993028781),(1624,139104932552885),(1626,9335174030111171870889),(1627,136904298832075),(1628,5903665253401217884300),(1630,118760544723082),(1631,9150639029324163661929),(1632,133605830877331),(1633,1121528814071783651),(1634,12416606363),(1635,1116991675178483832),(1636,139104933011673),(1637,127558852821199),(1638,129207180632271),(1639,1058470171206344843),(1640,9335110971468507898056),(1641,8670987639222433071242),(1642,9335174029561080512725),(1643,9187564034978970435768),(1646,98416425255046),(1647,134705946730703),(1648,6715326496793754263686),(1649,123616834470152191827386402),(1650,8966135548799832473746),(1652,16376553698),(1653,1035941176275001478),(1654,1896081971361939512),(1655,16309305522),(1656,819750800968704143),(1658,16309305525),(1659,71946493676246668789299004826024402958),(1660,1094498966748709010),(1661,8523413684433464967302),(1662,160950038533970314825782403086),(1663,67707557569739948162424879),(1664,1040450824424702118),(1665,87421308977176),(1666,127008761307302),(1667,127007821758663),(1668,8523413689381267292294),(1669,129207784562858),(1670,8855274904080005603375),(1671,129206173147179),(1672,11031603344631304355874),(1673,15638012054),(1674,1445686270402904102),(1675,127008760782983),(1676,13557293213),(1678,8486511180284925698087),(1679,1121528813870399654),(1681,129207784546474),(1682,711647911263723535),(1683,927828394320977935),(1684,13577312602188029493265),(1685,128657156325580),(1686,8855274911783164182555),(1687,12987070831177165439005),(1689,1085496717980573866),(1690,12322934001327489499150),(1692,7600923336362504347663),(1693,1089970077414260850),(1694,837768498281513018),(1695,810742502202261534),(1696,864790096045736000),(1697,1094503917571063974),(1698,1094503917638443174),(1699,1589895470011703334),(1700,1139539913509019818),(1701,1139539913509036205),(1702,1261715),(1703,132506252411092),(1707,1139543212648366256),(1708,8301958174457740894356),(1709,8966153560996902494342),(1710,9335169527061702738093),(1711,435806883542358030672054009992),(1712,7969939295830436675730),(1713,123709286916241),(1715,15771869323),(1716,12987016787981905813536),(1717,13577348635934797389872),(1718,111225640025577860217970735),(1719,8892141388778314014750),(1721,1121528814205984944),(1722,139104395690157),(1723,1094503917571219657),(1724,133056611729438),(1725,133053390503966),(1726,1139547611298726069),(1727,1139544862318485692),(1728,139104932790453),(1729,124806650757288),(1730,98967590600871),(1731,1466515),(1732,8523292065250877194270),(1734,123709622444235),(1735,13872496542763753201720),(1736,16309223559),(1737,123615100178952994481725446),(1738,13557522589),(1739,136903225057464),(1740,122407429003676895716900930),(1742,5829869268256850755614),(1743,11437499272096421175318),(1744,16308854923),(1745,1053941280395296874),(1746,98967590625448),(1747,927840490828922958),(1748,8486430115490425069607),(1749,1008893188151312417),(1750,837768498281513075),(1751,38219483530618670629929661365341126678),(1752,75264524642109965081100456),(1753,1139547611231748280),(1754,9150620988537844391975),(1756,1990810),(1757,34154552728566677006180377),(1758,16309166281),(1759,279803768724178316658479456278),(1761,1139539913509134509),(1762,16376553650),(1763,11806425149670160719904),(1764,11806208974138932191257),(1765,8265069139324829949967),(1766,23878056036510077672480790),(1767,2398328957001978265617),(1768,123707608793247),(1770,10551749296938616569873),(1771,122408351372412926619615298),(1772,129207784259723),(1774,123617129618052973334986786),(1775,56825306493165181198278795),(1776,129206509330589),(1777,12987485162342346924063),(1779,49519706133885707933737775932218081319),(1780,16308986003),(1781,15772278931),(1782,127008090218646),(1783,129206576603271),(1785,1085497267669303441),(1787,1085496716705767594),(1788,129758144340138),(1789,132506923409578),(1790,12322861933837510909966),(1791,9150670557827942711495),(1792,13577312602188029632529),(1793,1360165705768886310),(1794,9335137998015349260457),(1795,626454483561248791036602744864),(1797,9335169527060628766873),(1798,123709555376335),(1799,139103321948320),(1801,139104396075125),(1802,139102785282236),(1803,15100747921),(1804,139104933011644),(1806,9335174031210683621558),(1807,1085497268072161446),(1808,1139543212648169648),(1809,132506251927697),(1811,1085495068646301872),(1812,14508844018487257410486286),(1814,10551893412126692392977),(1819,6936754982421794029713),(1820,6775072593529606585026371066912782),(1821,6493907013966452818001),(1822,9298086840439994327101),(1825,626472924366146531820909822121),(1826,12987016787981905428497),(1827,123709554942097),(1828,6715299469142836846608),(1829,1121528812259319953),(1830,10551893420373096783894),(1831,1139547609419391129),(1832,1012654901145611788609271324687),(1834,75263602025642968384438417),(1835,67132504457827065467285634022837059613),(1836,1085466478256726161),(1837,133056612122702),(1838,23878683284360327426474001),(1839,129758144053387),(1840,9335137998015349203089),(1841,747778050492341194612722188326),(1842,792357796324418850233786949664),(1843,279803768724178326555694850080),(1845,123314123386407213708361757),(1847,1085497268139008167),(1848,1121528813870317752),(1849,123709554942109),(1850,37783396393906147640672288),(1851,9334831712004035788945),(1852,123705595404321),(1853,8928926761944420720733),(1854,138554572750960),(1855,133054732910670),(1856,9334867740801054752921),(1857,2914887322415409610766),(1859,9187577553474769535182),(1860,15101198369),(1861,864776900026572833),(1862,2312442301262406305528384630046738),(1863,65289853400915678606860424),(1864,810742502202245148),(1866,1080962878159519856),(1867,65288783422209257534333078),(1869,105565599457344),(1870,98967926169768),(1871,6862891410292029530143),(1872,1053944579467083944),(1873,16242262202),(1875,16913416426),(1876,128656686399566),(1877,931005871798895159290219675704),(1879,1139547611231355033),(1880,136355146842232),(1881,128655343992862),(1882,7600896314764337471503),(1883,15704998013),(1884,16913350842),(1885,9298167906338033598497),(1886,128655344189494),(1887,138554169868318),(1888,10551974491763392094230),(1889,1135009372759752872),(1891,16913416251),(1892,16913416378),(1893,138554572169328),(1894,130304208887976),(1895,1090003616747274445),(1896,1058457524204880006),(1898,711652310518341665),(1899,55616380669045303061651592),(1900,711654513232846881),(1901,9150512885652569923662),(1903,12987016787981637378080),(1904,626472622208528154501192302766),(1905,9298275989428407902297),(1906,8634085138372831223839),(1908,869295894763380881),(1912,9335174031206992150696),(1913,131957100331120),(1915,129206509420625),(1916,128658297012326),(1917,9298276039463033053394),(1918,74962367019223544285446278),(1920,9150593986187239162008),(1921,124806851911818),(1922,127007486197841),(1923,8929151952371149709393),(1924,138555109621880),(1925,1058470170803527819),(1926,131955556827248),(1927,9150593983438795243670),(1928,1040450825162973326),(1929,7121289975503831335057),(1931,47153494035810483368894497),(1932,129208120115407),(1933,8670987639219748421766),(1934,1139543212782403790),(1935,163425616196627736531044589574),(1936,16308756619),(1937,76473450479738993235148974),(1939,102264246001680),(1940,133053390389264),(1941,102264782872600),(1942,133053390454808),(1943,128655343943704),(1944,1089973376486047912),(1945,9297870667660967288857),(1949,1089982169760186482),(1950,138555109081203),(1951,8264843959342521901081),(1952,11142342363015744405542),(1953,8966176092194212528328),(1954,134704671662278),(1955,123709085188241),(1956,126456320385126),(1957,133056343523430),(1958,133055940870240),(1959,131953878524016),(1960,133057014612080),(1961,136351925076083),(1963,128657894359136),(1964,1139543212648210643),(1965,15772303499),(1966,133056612319334),(1967,133606434619531),(1968,133053793386560),(1969,14497013907),(1970,299615645461891771488432029721),(1971,61355900246275644908060686),(1972,9298023790046486437952),(1974,16242262199),(1976,138551351525440),(1977,945854338441560198),(1978,128655745876027),(1979,133053457252416),(1980,116562125709466),(1982,1058460275534078091),(1983,138552290164795),(1984,1139544856949137563),(1985,9298086856938037305359),(1986,39880044870635198900265773264640671774),(1987,8670987639222433144970),(1988,128656954998923),(1989,65289853522512868277403784),(1990,7747992842361058353166),(1992,596758434229898198144056254608),(1993,13758849163),(1995,115462547013771),(1996,1139543761732968657),(1997,1396198901371297842),(1998,7747988333813628657678),(2000,133606367994062),(2001,6862891440529069260833),(2002,74962256293718157952106630),(2003,1094501717541290188),(2004,911196412064140109638250856502),(2005,123709554942105),(2006,15100797081),(2008,534854175943384603354314457224),(2009,1058470171273437386),(2010,136905372278937),(2011,14496686215),(2013,8634085138376321482785),(2014,864778000343957537),(2015,279805883864684250897179738129),(2016,139104932561077),(2017,279803768724178321057532600345),(2018,1302574),(2019,112163676168327),(2020,16926990787607296603275286),(2021,8855364983771751915550),(2022,96723215973969593341706272),(2023,9298023790048297885727),(2024,255035295351214087569393582094),(2025,8486322008206566809616),(2026,8892168412026620747834),(2027,1044962120432033961),(2028,138551015473182),(2029,8855473083357954695207),(2030,6125797787819870336855373083172906),(2031,9335174030110903435433),(2032,127007485771923),(2033,1008911882197893153),(2034,594269252609454745176567570470),(2035,195611453197918226425913270297),(2036,711654512695713825),(2037,8264961087019841667105),(2038,255039526444008785631066185753),(2039,139104396075196),(2040,1121528814205796521),(2041,4178651795082777512440015679045646),(2043,8782716688776668839248514517295126),(2044,1499182),(2045,1950076232918056982),(2048,10551749296938616537105),(2049,127007553347789),(2051,12323397862743259406350),(2052,1531950),(2053,123314123386405014953541657),(2056,1139543762806792380),(2057,1022608598670017849016742961166),(2058,11806740428032691372064),(2059,8296213649545309759541139105619982),(2061,936862535235281035),(2062,130306356633800),(2063,37222278540424197716425408041853223048),(2064,133053457252406),(2065,12322785372643577421855),(2067,10588940058398791647246),(2069,1089955232597557302),(2070,1288108110657085466),(2071,8377647825138995449960361045000223),(2073,9335174030110903435477),(2074,240186966941167111731060932625),(2076,886434588447054839993682411584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2557561 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c4f2849b0a25 0x23c05180931cb6 0x2e444b242798902 0x396c3d28d3514ee) (w 0x2e143ae87d10cb6 0x13f40ed8cf7140e 0x252446a827909f2 0x35e42de898312e2)) (q (w 0xc5c7538c6908a2 0x3a8c0bb84450fba 0x9e60928989017a 0x9e4241855d1711) (w 0x2b475183fb0e52 0x148c4b242799d4e 0x1b8418b811d196e 0x2f6456b87dd0e4a))) (q (q (w 0x120c51984f91cb6 0x9e42e785d10aba 0x21d405e84511af2 0x2b409289891d46) (w 0x1134751844f1d4e 0x67c1e740ad9d46 0x9f668a89ee84f3 0x1f8a13fc10d0b9d)) (q (w 0xf3e75180ad169e 0x3202248cf9317fd 0x131e67d863d0972 0x144e21682bb080d) (w 0x393c00a8649184d 0x35e46dd886d0b8e 0x3d74135898908a2 0x4941e78491098e)))) (q (q (q (w 0x2b417a8ea71d46 0x131e7b6890d0bfe 0x131c12f835d0a25 0x9e475383cf0026) (w 0xf3e7b68ea3015a 0xc5c6b6865913d5 0x173c7c98a9a898f 0x3a8c05682790926)) (q (w 0xbd405685ff19f6 0x1ea453f84c71eba 0x16f453b87a51382 0x24341e7898f08b6) (w 0x260c09289891eda 0x15f640f8c8e8a27 0x35e42be84a51cb5 0x144c3f18cfb08a2))) (q (q (w 0x270453f84c71eba 0x29dc1da87a50f52 0x3db448683cf131e 0x252446a85ff08b6) (w 0x16f409289891306 0xbd475180ad04f2 0x3a8c8048ea31eee 0x49636a8728815b)) (q (w 0x34aa1e7c0a319ed 0x8e429f8d630a8a 0x25842f785eb08a2 0x10bc212814f0b4e) (w 0x2b43858ea71d46 0x15145ff44a58b36 0x114411c854f0a96 0x2552263c5ef0bd6))))) (q (q (q (q (w 0x211c0478f5d191a 0x373c0ee826b1c9a 0x11446bc838f0252 0x12944c28b310daa) (w 0x10a42168da30b36 0x1d7432f80bd1476 0x24241d984610f4a 0x1f7410284091eda)) (q (w 0x3a8c2178887084a 0x1296056870b1d4e 0x1a5409481ab02a5 0x1e9c3a984511af2) (w 0x3db448483b308c2 0x10943ee82050812 0x3a9c751842f110e 0x6ae25280ad0e16))) (q (q (w 0x17944b085b1098d 0x1eac510814f0356 0x3db448483b308c2 0x10943ee82050812) (w 0x3a9c751842f110e 0x6ae25280ad0e16 0x27f4131826b0bed 0x28f437986a90c4a)) (q (w 0x2f425281ab130a 0x1e9c51d89b30cbe 0xecc10284610f4a 0x10943ee84090bfe) (w 0x3a9c751842f110e 0x2b43858f6d1212 0x9ac31285f68357 0x26cc4fe86f304c6)))) (q (q (q (w 0x1aa43d287a71476 0x17fc0f98a3d08c2 0xed421788870812 0x2b43858f6d1212) (w 0x3a8c75384250fba 0x131e2288d78894b 0x113c75180bd094a 0x2b43858ea3130a)) (q (w 0x10b47da8da2894b 0x21a47518ea70852 0x144e056870b0356 0x10b46d18fb50949) (w 0x21a47518ea70852 0x15f6056870b0356 0x293c80b8e510ac9 0x17a46bc852d1cd6))) (q (q (w 0x176c3ae8a2108a2 0x2c7c3d287ab0bae 0x15f44c083171b8e 0x25b4106865f017a) (w 0x1f742048945119a 0x3a8c2178887084a 0x1c2c7b689091d4e 0x24c7e8457d815a)) (q (w 0x35e480485c7862a 0x211c7ae81ed043e 0x171470b8c570bde 0x1024252857d12c2) (w 0x10b46d184250fba 0x24247518ea70852 0x1c2c0d588691eda 0x14ac2f344a5815a)))))) (q (q (q (q (q (w 0x288480b8e6b0f76 0x11843d287ab0eba 0x14ae1da85a30b3a 0x8244b08e17108d) (w 0xdd22bec887041a 0x32c3a581a70d8a 0x1d743a6898503b6 0x1e943d387a918ae)) (q (w 0x2aac0e183911eba 0x24c2e3846314b6 0x211c6bc83150f42 0x17ac70b84510a36) (w 0xa2c443840912da 0x197c05e8f6d1212 0x21a4252859b0afa 0x10a42168da30356))) (q (q (w 0x3a8c21784250fba 0x69e75380ad0e16 0x25b426380930a55 0x2f44438945119a) (w 0x24240d389610cbe 0x21a4252857d1eda 0x2b4385842f0356 0x3a9c21287dd0812)) (q (w 0x38ec2f341c39d46 0x13942ed82a3011a 0x28c0918a4f12aa 0x7642b28811011e) (w 0x5dc0cf81a103b6 0x221c4a288cd12da 0x197c05e8f6d1212 0x10bc21287dd0afa)))) (q (q (q (w 0x10a42168da3009e 0x6ac4348ea31d4e 0x1eea151c0ad0e16 0x28c811851d202e) (w 0x25b42428f791cb6 0x24244438945119a 0x15f432f80bd1eda 0x10943ee81ab10d2)) (q (w 0x2b43858ea3085e 0x1dcc08043759d4e 0x48c09f8e4d12aa 0x10341ba858f0b2e) (w 0x211c2288d790546 0x1d744168a210386 0x167423087a50f56 0x242420483b50b46))) (q (q (w 0x69c4b080bd1eda 0x12942cd857d0cbe 0x10b46d181ab10d2 0x10bc21287dd0852) (w 0x3a9c056870b1d46 0x48409f8e548203 0x11445a78811047a 0x192415480fb0922)) (q (w 0x69c50a851319aa 0x315c1ef842f084a 0x10b46d18101130a 0x21a47518ea70852) (w 0x166c056870b0356 0x3e642f84101894a 0x195c4c241218bde 0x16c40d3c4bd187e))))) (q (q (q (q (w 0x2424753859b0b66 0x7cc0bb845b1eda 0x2b43858193110e 0x6ae751819d1af2) (w 0x70e6b1853f1a55 0x8f62c8849b1685 0x8f4151c55d18e9 0x17ac0e18239027e)) (q (w 0x67422d81ab173a 0x67c0d088110326 0x4040908ea30e56 0x48675380ad0e16) (w 0x16420d5cc8b0a71 0x189409f86a3103a 0x242455486ef10d2 0x126c056870b1eda))) (q (q (w 0x23c28c85908387 0x5dc0ec81db0246 0x1e9461681c2847b 0x8f43b0875d1366) (w 0x35e40c9888703e6 0x40439486bf033a 0x126c09089611d4e 0x3a8c0cf81a11022)) (q (w 0x1c2c7b68909076a 0xe7425e41c3815a 0x70c2cd89bf13c6 0x3a9c0d58985076a) (w 0x7cc0bb8f6d1212 0x2b43858193110e 0x6ae751819d1af2 0x166c2da89bf034d)))) (q (q (q (w 0x116c7b689091d4e 0x64c44381f302ee 0x6746bc80ad0e16 0x4fc16f41a79d46) (w 0x1b84554838310d2 0x2f20e1c6bf130a 0x335c22783a912ee 0x3db44848ea31f8e)) (q (w 0x1c2c2ae84831842 0xb7a11ec5ff015a 0xe740ec88690246 0x70c1c1881b0ece) (w 0x120c0d3823d0dc2 0x6ac72d8f1d0aba 0x20440bb8f6d1212 0x221c0f9819f0342))) (q (q (w 0x3f4395819d1af2 0x64c75381010e52 0x1c2c09089611d46 0x11c80f40fd815a) (w 0x2e042ae84831f8e 0x322c56741a79f6e 0xc5c06f8847034e 0x113c63e825f017a)) (q (w 0x116c07e89810d0a 0x7cc0cf881102ee 0x1ca40ce8d79110e 0x40439585010cde) (w 0x3a8c0c981a11d4e 0x2b4385812112c2 0x2e341e7880881bf 0x2e1405e8e5b062e))))))) (q (q (q (q (q (q (w 0x2514466896d089e 0x7cc0cf81a11022 0x6746bc8193110e 0x13f409089610cde) (w 0x37c33f898109f2 0x3a9c0808ea30e56 0x8ea06fc0ad0e16 0x3a607480e70086)) (q (w 0x3f618f8a8116f1 0x486203844f18d5 0x1744090810d0d35 0x3a9c06f872b0b9e) (w 0x37e7b681011d46 0x3a8c06f84451265 0x244a056c0ad0e16 0x18642fd40df9eea))) (q (q (w 0x60a080ccef0ad2 0x740d488b7122a 0x4365e685cc803b 0x69e7878593160a) (w 0x54c02d83ed0039 0x3c0c0ec81dd02aa 0x1d5c07881a70246 0x28f440d84090ece)) (q (w 0x1afc3648eb10de2 0x33bc2b482db0d72 0x3ae405680df03f2 0x113479784551d66) (w 0x12647c4401d8752 0x36444ca85fb049e 0x2b46778569115e 0x740d4c59b034f)))) (q (q (q (w 0x3324528401d888e 0x742268eb9015a 0x2f44f78ef28357 0x1bc440d87ad08a6) (w 0x69c35c859b0d7e 0x37c0fc83c30ad2 0x2b40d58eb1088e 0x113479784551d66)) (q (w 0x120c2048bcc834f 0x1afc62a8a3d0b9a 0x15a416d85fb0d72 0x3ae40d380ad19de) (w 0xf0c22a8eb303f2 0x37a0d5c44d1e5e 0x3ac40d481ab088e 0x330c52b41ab889a))) (q (q (w 0x740d381ab1b66 0x762268eb9015a 0x3ae405683d11d5d 0x269a0d3c01d089a) (w 0x170c2f541aba036 0x2b9c52d41c38982 0x246211ec0bd1062 0x37c77282010e1e)) (q (w 0x20ec387884685bf 0x28c7548c8d06eb 0xe462fd808f0126 0x306405683a50201) (w 0x28e45a143a5803a 0x170c46985eb0d5a 0x2e4a1e8c0ad08fa 0x20c42e68a3d09ee))))) (q (q (q (q (w 0x102421e86bf0d5a 0x120c341872b0e4a 0x170c6a783d087db 0xf460568e1707da) (w 0x1a8435684f70b99 0x387c2418c7d0e4a 0xdb21d0c6810742 0x173c0ab8a3d0206)) (q (w 0x1afc3568409087a 0x120c34187250e56 0x124635f8dc487db 0x40b428b44a5815a) (w 0x173c5a18177091e 0x146c46989e30d5a 0xfb423e84a5138e 0x37c1e88f5705be))) (q (q (w 0x69c75883a90796 0xe840d484551d66 0x741e683c71d42 0x3ae416d85fb074a) (w 0x17c200ec0ad089a 0x33ba0aec5eb02ba 0x2b200ec0ad003a 0x120a0d3ceb905b6)) (q (w 0x2b45eb80ad1b7a 0x1c3c44341a7834e 0x112c75941a990f6 0x83406f81f50743) (w 0xcc41ec8470874b 0x107c0b081d0878f 0x3a8419582f11dd2 0x1cac39486d1078e)))) (q (q (q (w 0xbc675c80ad0872 0x138c12a80b11385 0xf2e042807f0906 0xcd405580a50675) (w 0xf2c07680e5064a 0x158c7408ea1009e 0x62468c85cf1cee 0x7b417882df1d66)) (q (w 0x6a40568b110bc2 0x37a16fceb9074a 0x8540ff82f18742 0xbc216fc2df06ea) (w 0xb7c797821303f6 0xb7c2f88f5685bf 0x17420d3c1ed034e 0x10bc0c9872b0242))) (q (q (w 0xb7e2128fe28243 0xbc622884450f39 0x69c0f685f10242 0x22640f8883c8677) (w 0x385c1bacfe910fa 0xb7c6e883a19f7a 0xb7e09081ed084a 0x1ca439586cf17c5)) (q (w 0x48416f82f11636 0x69c19d81ed015a 0xbc622281a685bf 0xcee40887071455) (w 0x25a21d2c7071265 0x3b94383893b0402 0xf362408c968797 0xa21e8c6c90d69)))))) (q (q (q (q (q (w 0x53c27940298a6e 0x109615e8d3287db 0x33aa1e3c231078d 0x864605448f801e) (w 0xfd619283f4894b 0x3e5a25eca691f11 0x7e404544c794d2 0x13ce23f8b8e8117)) (q (w 0x33f227cc53d18f5 0x180c14a451383e6 0x1f6196807c852b 0xe120d5c00d0355) (w 0x11fc1824385870e 0x3f629380fc860b 0x1452029c20100a5 0x1b92058c53f0162))) (q (q (w 0x16c41b743878dce 0xc16240830486df 0x24ea07ec1fd01f9 0x7b450943a5874a) (w 0x69c2288ebf0796 0xa4a1e5c2df05e2 0xf2c0c98fcf0e0e 0xb7c17884511d7e)) (q (w 0x16cc6c841a7834e 0x24c18a8ba28527 0xbc62cd8d9085bf 0x33bc2cc849f0bf5) (w 0x2b40ec81230ad2 0x16e46c843cb834e 0x11841da89850a2b 0x21a41e5875d0f4a)))) (q (q (q (w 0x221c484841d0d2a 0x740568933130e 0xcec0c98177034e 0x146675c81a1033e) (w 0x6840cf85150675 0x54a295c0ad1d72 0x36441a5859b01e6 0x1054146876d0f1a)) (q (w 0x4a41ca846505ae 0x21c41d98dc9071e 0x69c05686a50a56 0x64c446893b07ce) (w 0x1d043a9897511ba 0xf2c3ae87a50ec2 0x7428c87071222 0x3ae40d0819f0676))) (q (q (w 0x166c56f452b82ee 0xed42b48d910d72 0x1d844d9852b1326 0x1c1c49d89110796) (w 0x5dc056801d0a32 0x3ae40d0819f0676 0xf641e980108677 0x14ae2228eb88a33)) (q (w 0x15a4295833b0b9d 0x114475f433b815a 0x3f1219dceb90676 0x1c3c48d452b93de) (w 0x1c3c48a453792da 0x360a2bec9450acb 0x27822dac42d0852 0x37a45a182490066))))) (q (q (q (q (w 0x188425c847d097a 0x131405686bd0bf6 0x409c0ee45c38972 0x171e56488948b8b) (w 0x227a2fbc30d0529 0x124437846039dbe 0x187e05688130c33 0x9b430485fb19dd)) (q (w 0x1ce43bb839305ee 0x195e05686a50ed2 0xc243688ecd0e55 0x2f42b481010d72) (w 0x23c32b828b0622 0x76c091812d025e 0x187c3ae8a3b03b2 0x102420a84190616))) (q (q (w 0xcec0d3846108ca 0x28c804461f815a 0x1e9c4d986188caf 0x93a30cc0ad0c3e) (w 0xf2c6dc81a1033e 0x206c3b38cef0c3f 0x2b430c891b0c0e 0x103c2488a3c8c0f)) (q (w 0x93a248c0ad034e 0x6840cf8619893e 0x7640918db90b32 0x1afc378881b0ece) (w 0x15a467786b90bf6 0x69c248860711f6 0x93a303c0ad003a 0x173c2e684d90206)))) (q (q (q (w 0x36442c985fb1f4e 0xcec16d856919de 0x181c2cd84d9815a 0x67c1e5824e8c0f) (w 0x36e43a28cef0342 0x27f43878799116e 0x91412088b3119a 0x181e056801d0c0e)) (q (w 0x3e4c5a78c4b049d 0x33bc26c85fb137e 0x30fc1da8ebd0ad2 0x116c37380ad003a) (w 0x16640d08d888cb3 0x26fa32dc5691b72 0x182c428883314ca 0x1ddc1368153062a))) (q (q (w 0x1ce43b4800301e6 0x116c1cb8395051a 0xc2c3cd87570b36 0x196a001c8a1111e) (w 0xc0918db9033e 0x18243528451112a 0x16640cb86188007 0x9b62b48f211b72)) (q (w 0xa340a980f30e71 0x4ec1cb83951e5e 0x3acc45b826d0246 0x11940018ebd0a6e) (w 0x10643d687570f36 0x1bc451e881b082a 0x17ec2cd86bf0922 0x15a467784d90d72)))))))) (q (q (q (q (q (q (q (w 0x7419d81a70d4a 0xe32c8607015a 0x50c127819b0b9d 0x33bc2fd826d028e) (w 0x93a079c0ad0ad2 0x6a41e58b11097a 0x2b467785691d66 0x48430f88728277)) (q (w 0x1bc440d87670276 0x136435c859b0d7e 0x2b419d856919de 0xe00180f30cb2) (w 0x5b2079c9e51931 0x1caa090c085137e 0xb6c4ee85c3203a 0xcec056856909b2))) (q (q (w 0x2b42b483730277 0x3aa476f8ef284db 0x267426984690d46 0x2e547ab85cd0e56) (w 0x3cbc31289bf0b66 0x26cc3eb8ab90dda 0xe440ed87610eba 0x166c2b4844b1d66)) (q (w 0x37c0568449017a 0x1ae435f826d1d7a 0xc2b48cef09b2 0x7419d82db034e) (w 0x4ec7584003815a 0x2b419d8569142e 0x15a450b8eb106e6 0xe00180ad0676)))) (q (q (q (w 0x12640068f111979 0x766848d051a2e 0x173a09dca790c41 0x2b42b4800302ee) (w 0x69e11785ee8007 0x236a136c55d0591 0x1c2448c428d8866 0x28a443d42c992d2)) (q (w 0x174219dc5dd0ba2 0xf2e036839180e2 0x124676c8f3f10c5 0x136642d83c31249) (w 0x14de31d8e6f0c39 0xd662b683590d79 0x23ea2e1c5c71155 0xed44c545c18b82))) (q (q (w 0x24d2303c90b126a 0x24c449c885d05da 0x22aa176c92d1256 0x2eb2305c8a31f0a) (w 0x20ca30cce1905de 0x3b5a30fc8a7063e 0x26fc0f44659826a 0x196e18f8e0683d3)) (q (w 0x197e35082a50d39 0x3d92342cdcb113d 0x255c430895b1db6 0x28c4ab469b92a6) (w 0x1074493469d914e 0x2c7235dca6b10f6 0x3b3433646c58da2 0x1fac53746db8cca))))) (q (q (q (q (w 0x65c45e46e58a16 0x1f5c2f346eb8336 0x3cc41ed843e8df7 0x2b1447d471786fe) (w 0xb84022843e8e4f 0x19a43958ad700e6 0x2b426b867b164e 0x1d2e64587439d92)) (q (w 0x3b240568d670089 0x1cc3ed8668808b 0x19a23b4c4e10ba2 0x135c33d872b18b2) (w 0x112464587690edb 0x1d2e76480ad0e96 0x1d0c03984490ed9 0x3b2433d8669164e))) (q (q (w 0x35f23a1c0ad09ae 0x1da676486d70e96 0x49433e87170dfd 0x2b42418bf30daa) (w 0x1143a1874b1d92 0x2b46a48f308edb 0x19f45b685fd1d92 0x1db431e86491e62)) (q (w 0x1db63b48ec9015a 0x1da4798867d16d9 0x2fca3bbcec9015a 0x3cc433e87430926) (w 0x1e060568ec90ed2 0x1d2c3c08cbd0c41 0x1ddc33484e10eda 0x2b43b48f310cfa)))) (q (q (q (w 0x1f3415847819d92 0x50c1cb8d7b0f2e 0x95c2b585930246 0x2fcc3a58485092a) (w 0x39fc27084cd0e86 0x19f43bb866909b6 0x17f46a580bd04d6 0x1da47988ec9015a)) (q (w 0x1e063c08f4b0e4e 0x95c21b813f07c1 0x165c2c7856b0e56 0x13843b6874b0f02) (w 0x3cc433e87770cd2 0xea40568ec90ed2 0x3d8c62382568f03 0x1d0c5f9874b0f02))) (q (q (w 0x19f43bb866909c2 0x2b476487691e62 0x1dde3b6874b0e02 0xb1a32dc52f0cb5) (w 0x174403981a308ae 0x1712039c6611826 0x95473f8c13099a 0x23c05380b30252)) (q (w 0x115c18483f51af6 0x39fc28d835e814f 0x2f418b82711c0e 0x2b432d8f29014e) (w 0xc7c40140a79d92 0x17ac2a5851b1e52 0x3e8a053c0a71e9a 0x2ce02285bd0e1a)))))) (q (q (q (q (q (w 0x1cac3378073014d 0x2dec3938f51015a 0xa6c1d4876d0e96 0x4942418f2d0542) (w 0x3b24022825b0e2e 0xf6c7b080b30e86 0x1db4380877707be 0xea438040738e96)) (q (w 0x30a4583872a814f 0x1cc196867517e6 0x3b243a180450ed2 0x2a8c4884073815a) (w 0x193c61e8e1c8167 0x210a12dc25d18da 0x3a2c441892d0412 0xcb62628a5084e3))) (q (q (w 0xf6e438870910b5 0xf7e49a85231255 0x1c021facf7f122d 0x148c49044c5961e) (w 0x193e3668ce88a97 0x196e41d87091099 0x1cc4ee84d71915 0x93c35e46619d72)) (q (w 0x164c2e78cdd0206 0x27742b48b8109c2 0x1cc75c86610d9b 0x21ec384888c8cc3) (w 0x10c10e816c8e2f 0x209c6648b30843b 0x1b2430c800306f2 0x2cc23a5c0730cc2)))) (q (q (q (w 0x1d2c33d86c91916 0x1da60398661175a 0xdfc636832d04b5 0x1d2c33a87691de2) (w 0x198430c8bad1c32 0x1eb46e3407380e6 0x17a429085d484b7 0xf0c455432d8bca)) (q (w 0x12ac0da45d590a2 0x12ae11a8e0a836b 0x19865c08d9d0b25 0x284a3a5c36f0bdd) (w 0x45411547698326 0x358c2a783048457 0xc165ac87f3160a 0x15b431585fb0d79))) (q (q (w 0x1c3444b456d86ae 0x5cc1c0816c8c57 0x1db63648b308703 0x408a3bbc33f0005) (w 0x11b23c0c621090a 0x7f441c446d83fa 0x1db4778478d91fa 0x1e861938e048f3f)) (q (w 0x1a423e4c52714c1 0xf3458247db862e 0x1a4438d85e68fbb 0x1ea43d58a7f1442) (w 0x3c6ad47f388ca 0x20163528c949007 0xd4605683510005 0x333435c8cc50dfd))))) (q (q (q (q (w 0x2adc2e886cb0ac6 0x1fe4349456389b6 0x32a259c4b10966 0x1d3c5108e45035e) (w 0xdfc77841af8a5e 0x1d3e70c8a510eda 0x164a3fcc5f913cd 0x2172403c55f0b5a)) (q (w 0x203e4278863041a 0x2c8a40ec2051105 0x23e4241481f97aa 0x113c4894837999a) (w 0x8402e818290eb 0x76407883971b3e 0x1d9c3ab879b1412 0x1b0469786f11036))) (q (q (w 0x17a428d8a0f1276 0xfb42d388bb1252 0x21d2441c1290bc2 0x21d6094879b1b3e) (w 0x17c41e8c131605 0x24d41ef89f509b6 0x1bcc28d86251106 0x21d43f0881b0bd2)) (q (w 0x23f449c85a705ea 0x21742f083ed187e 0x17c04788ce90eb 0x24ec50783df0d52) (w 0x2aa437986c10c4a 0x17841f685a71036 0x12bc2bc48838a36 0xe5c0108099095f)))) (q (q (q (w 0x28240ec815502a6 0x220c3b387570f36 0x24bc2f485e509d6 0xfb42d388bb1252) (w 0xd9a010c1290bc2 0xe5455486c31016 0x1e6c4d98a0901e2 0x1f843ec87670eae)) (q (w 0x4a443a80bd0042 0x178445d892907da 0x23f449c885d0b4e 0x4fc45e4021987e) (w 0xc1c19c40f1826a 0x15a45da43679c42 0x15e630c874e87db 0x347c6b982991b61))) (q (q (w 0x19944f6866c8c33 0x15e15480568d87 0x120a3a7c78d1129 0x17323c6cbf51aee) (w 0x1f666de8569140a 0x4de055813703d5 0x212c405c09319ed 0x202a43ac9491152)) (q (w 0x15ec0b6480b862a 0x25fc20e88849107 0x234e26a8cd2919f 0x1cca069c09901a5) (w 0x113403947338062 0x23761f68aa091b7 0x220a472c0890399 0x2374056457f8afe))))))) (q (q (q (q (q (q (w 0x197a441c0030746 0x237232fc139156e 0x52c584413d827a 0x236c4dd857b11bb) (w 0x23be6668a388af7 0x220c477813d0af5 0x2e45f2413d944e 0x1140a58aa117d6)) (q (w 0x220c6f78883027a 0x304c12540b9889a 0x4f605c80ad09b6 0x15ee1ab8deb0005) (w 0x4f605c824b027a 0x22e43878d0b1021 0x4f42bd8811849e 0x120a2bdc0b9089a))) (q (q (w 0x37ac056488395fe 0x2e409e88110af6 0x1b4508413d889a 0x2b40dc85fd0ba2) (w 0x4f22bdc13d09ba 0x2b9209ec57b172e 0x3e1a2bdc1070206 0x136c22680b9049e)) (q (w 0x2e5c05cc13d0af6 0x2bd40368bea8af7 0x6e42bd85fd09b6 0xe8c09e40b98172) (w 0x1e7205cc0b90006 0xe86223813d8742 0x2e021d1c6790cd1 0xa9c619457b9df6)))) (q (q (q (w 0xaa432942a78c3a 0x1c6423042a98992 0x179440a87e10f5a 0x33ec2c68ce48ca7) (w 0x36146c18d1e9023 0x33c401b8aa091df 0x1c0247bcd051a12 0x128247cc645178a)) (q (w 0x24ce23f85ab0abe 0x2420ccc1990941 0x8b45e7403f807e 0x25561dd8fe68123) (w 0x2b24bbc44f0059 0x6bc3c3498395ca 0x24c18c89a1140e 0xe741dd8b68835f))) (q (q (w 0x7c46ea49878252 0x31e0638154932b 0x17fc56080a90fc5 0x12646f68135027e) (w 0xcf213ac59b04ea 0x28842f48edf0a36 0x23d44f787ab015a 0x9c49b83c30426)) (q (w 0x37bc79d433d8b4e 0x2f8454b499f89b6 0x2b473a89910cea 0x1c646bf8990934f) (w 0x18a435f8409135b 0x262405689a7102a 0x84c1e185a7067a 0x18a6013893710da))))) (q (q (q (q (w 0x102405686bf1359 0x26b60948e4c934f 0x22a409480d31411 0x235446d890d08a2) (w 0x84c47a89711292 0x5bc013893700e6 0x1d5c0398027126e 0x17943f087ad0ece)) (q (w 0x34e01389370426 0x28241c782f708c9 0x78448688a90766 0x1eb43b3879b089a) (w 0x9c49b821311ea 0x121413942f780e6 0x25ec1358611148a 0xecc31286370252))) (q (q (w 0x78448683e11152 0x24dc47a844d11f2 0x267a139c86d004e 0x26246b489591efa) (w 0x1f842f3851b04e6 0x1cc069859b05ee 0x24dc4368213015a 0x34e314898f004e)) (q (w 0x35d2139c1e11151 0x15044cf42f7885a 0x1134016438f92b2 0x39ea308c90d07c3) (w 0x355c32e89911b2a 0x25ec31b8d1f1ae6 0x9ca3abc26304d6 0x1d744d648f99fce)))) (q (q (q (w 0x11940f087a51152 0x23d447c87570616 0x9c49b83b30426 0x31841c781e1931e) (w 0x236c4868073015a 0x21b4314898f01a6 0x222c0bb839c871f 0x27e46ca85d11152)) (q (w 0x167c2d287108eaf 0x2e3476f87f309e2 0x84c4b889490a46 0x24dc18b80ad0caa) (w 0x1d5a3f9c8f5004e 0x28843f9895909b6 0x1ea43d5875d14fe 0xe3c4c48bc90f4a))) (q (q (w 0xf9c46d890d0766 0x263c06980ad00e6 0x21b410988f50c52 0x24da069c027126e) (w 0xbea0b7c02702de 0x2704416874d047e 0x2a2c73387a50f52 0x263c03983e702de)) (q (w 0x25c0568655067a 0x24dc18a886d0426 0x212c29788f5004e 0x1d743ab416f81a6) (w 0x263c5e480730f4a 0x2e426d833d121a 0x9c49b8213015a 0x21b40b7895911ea)))))) (q (q (q (q (q (w 0x1bf44788e7082df 0xbac5078a950672 0x40d211fcb510c6e 0xcf610983c30b4e) (w 0xcf44c7875700e5 0xecc54587a50eba 0x23d401389370426 0x9ac24c897a871f)) (q (w 0x2cb402f808f05fa 0x1e944e0838f0a36 0x136c48683b31516 0x84c4ac80ad0172) (w 0x34c425831510da 0xe3e47a8027126e 0x1eac51081e10bcd 0x1cc10983b31516))) (q (q (w 0x24dc292833d131e 0x1cc81088f5004e 0x212c292833d131e 0x2b447a8027126e) (w 0x34c0b78989071e 0x9ac70140d390da 0x25ec46d890d00be 0x1e944e08315047e)) (q (w 0x23d401389371516 0x14f45c9416f9096 0xce20f0c0d312ca 0x189433c8e2706be) (w 0x263c0f086f31796 0x2a2c3d389b302de 0x21b4425820f11ea 0x259429e8027126e)))) (q (q (q (w 0xecc308416f81a6 0x24dc436816f03c3 0x78449b416f804e 0xab44d08272847f) (w 0x136c3ed866f0cd2 0x1e943d489c114fe 0x5bc4c4823f1516 0x21b4425820f11ea)) (q (w 0x3b1a0b7c027126e 0x1dfc4c482b70cea 0x134433787c70fb6 0x19427482d30cd2) (w 0x142406582ad099a 0x20b453f874d05f6 0x2a2c3d287a91382 0x9c49b83150caa))) (q (q (w 0x25641ea81e111ea 0x212c10788f502de 0x5be013893710da 0x22c45480b5133d) (w 0x2e402f890d011e 0x21b40b7851b062a 0x212c47a8027126e 0xc540458272816b)) (q (w 0x212c47a8027126e 0x23d405a83d50c22 0x26b413940b590da 0x1e943ae83e1121a) (w 0x21b4013893708ca 0x2e4427c416f91ea 0x153c2de816f12b2 0x5be0698965016a))))) (q (q (q (q (w 0x259462e854f133d 0x259211fc0b501a6 0x243219cc0d317f6 0x1e943ae83e1135a) (w 0x8b4454888b168e 0x8fc4ac83390442 0x5bc1858e211322 0x25942de88f50a9e)) (q (w 0x9c49b886d01a6 0x2c9c582416f816a 0x76c242817717d2 0x23540518e4d0636) (w 0x1e943ae86551292 0x23d40b7898913de 0x24dc06989650b7a 0x22a2116c273004e))) (q (q (w 0x2434058808f0116 0x14fc05c84db00be 0x262418b822d12b2 0x34c4b288f502de) (w 0x2d4013893710da 0x9c49b886d03c2 0x133420540b1815a 0x353c4ac851b0a12)) (q (w 0x24c2d98ae30bd6 0x87c454880b0fa2 0x24dc46a894912e2 0x31cc119884b004e) (w 0x2d647a85bd0162 0x94416980410191 0x1cd43bd8749056e 0x9407a817b0016)))) (q (q (q (w 0x268450d82df047a 0x332005c3170126 0x27043a6800b096a 0x107434987a50f52) (w 0x222c04988090dba 0x8a428d88a910ea 0x17bc2f5884b043e 0x23544c88ec71c2e)) (q (w 0x19540a789711292 0x2c42d985bd015a 0x24dc05a8989062e 0x1c92005c8f5004e) (w 0x25643378a3919be 0x146c404811d0fb6 0x3eac2f588a910ea 0xc5c00587131c2e))) (q (q (w 0x25c446a80b51312 0x2b4013893711ea 0x2e05885b30b7a 0x148c02985dd0239) (w 0x25944b8894911aa 0x9c49b83170016 0x15ac4c1404191ea 0x3b0205ac2790fc6)) (q (w 0x9d40478c8504a6 0x263c2fe80bb076a 0x248c039806f02fa 0x16f44b280b111ea) (w 0x1a2401389370016 0x256405c890d015a 0x126c13c40c98082 0x25640568ac117d6))))))))) (q (q (q (q (q (q (q (q (w 0x2d2066c0c90082 0x32406680af0152 0x2b2020c04112b2 0x34d2054c0451bc2) (w 0x28c1e787d118fe 0x1140c980a912b2 0x252446a80411116 0x2c2de896512e2)) (q (w 0x23d40138937062e 0x2a611281628083 0x174205acf190159 0x2d42fe8cd304f2) (w 0x2b462e84db1bde 0x179205ac0411312 0x1f5c39084610dd2 0x177420e88290f4a))) (q (q (w 0x76c445875f0eba 0x19bc2e881770326 0x2c2de89650cca 0x25640518027126e) (w 0x2b42fe88f5016a 0x2c2064cec91322 0x2a6c25040cd8c62 0x2c44df80cd092a)) (q (w 0x85c30640cd8fc6 0x179c130859d0a3a 0x1cfc6eb87af065a 0xc445e18bb116de) (w 0xf3c3eb8baf061a 0x14343e8882d0f5a 0x25944b8894911aa 0x9c49b800b0b7a)))) (q (q (q (w 0x23d405180ad0caa 0x3362b580cc81a7 0x121428687eb01a5 0x13844df80cd0b22) (w 0x2c44c880c9099a 0x23d405a89590146 0x2b42fe8c4512f6 0x125a064c0411312)) (q (w 0x3a7432884c90852 0x19d45078ee1158e 0x32471083071646 0x17f462286e70162) (w 0x3260208989015a 0x2b1c18582ad1c51 0x138478540cd9c42 0x4fc09a87e301a7))) (q (q (w 0x32409180cd1d92 0x2b42de80b10bfa 0x256405180411312 0x1bba064c8f5016a) (w 0x269c1b2830d052a 0xed45a2846108ca 0x28c020898911aa 0x1d844d980c90c12)) (q (w 0x1d743eb8b6f0f4a 0x25644b288f51c9a 0x24dc00585bd016a 0x2c4091902b004e) (w 0xed473a8652816b 0x120c1628dfa819b 0x15ac2ae84930fc6 0x166c2c9859717a2))))) (q (q (q (q (w 0x25944c88ec9019a 0x24dc056800b0b7a 0x2d41f0890d004e 0x2d606480411312) (w 0x2b7401684290c5d 0xc1c33a832f1a76 0x2b406480b51c42 0xb637380411312)) (q (w 0x21da05acf591f19 0x1044c4802d0aba 0x1d742ee86fa8193 0x5dc0c981db1116) (w 0x264476480c90b9e 0x21dc4ac80a3016a 0x23d4016851b0a82 0x262400585bd12ca))) (q (q (w 0x1c42016c0ad0082 0x25c44a485dd0bae 0x34ea05ac0ad0caa 0x3884183832f1962) (w 0x2d1c0da84628193 0x1f5c05a85e5083a 0x1d7c3ae875b0f4a 0x5dc0c981db1116)) (q (w 0x25944b8894911aa 0x9c49b800b0b7a 0x146c064899107ce 0x2b4016898f00e6) (w 0x14842e780411312 0x23d40518f8d0a3a 0x2d600585bd12ca 0x15046f782791305)))) (q (q (q (w 0x1044c480b512b2 0xb44c78073015a 0x1b8c7678482816b 0x263c2dc855d192a) (w 0x262401680b1015a 0x32205ac0b50082 0x1cc05a86750a8e 0x2624056802d131e)) (q (w 0x15cc6cc402d8082 0x17a42f38791094e 0x1f443f08dfd0a16 0x1c4c5cf89591016) (w 0x25944b8894911aa 0x9c49b800b0b7a 0x23d4016884b0126 0x3c7a020c6550a36))) (q (q (w 0x286c16f8aab004a 0x179c2ee871d14b6 0x24c18a880b0fc2 0xf9c0208991004b) (w 0x23d44b8894911aa 0x9c49b85bd12ca 0x146c016884b0016 0x144c022888a8083)) (q (w 0x24dc18a80411246 0xb44258093004e 0x4fc6f6404191ea 0x174460986010fc6) (w 0x2c843ed859b0cde 0x1b0c3f088090bfa 0x26242ab84db1016 0x252446a851b0082)))))) (q (q (q (q (q (w 0x2c2de896512e2 0x9c49b83150162 0x23d4016884b0126 0xb540d74041815a) (w 0x1c6c27886050bbe 0x39143ed84b30ae6 0x24c18a852f1642 0x388460a83668163)) (q (w 0x3b1c01240b58cea 0x262402080b51322 0x202c3f088090162 0x212c056865511aa) (w 0x2c4b285bd005a 0x25c447a8027126e 0x2bdc05f40259292 0x3c1c02f84db1bde))) (q (q (w 0x74c0058965004a 0x2e02080ad005a 0x961b38c871ab9 0x2e4bb800b04e5) (w 0x1caa013c4ed13d1 0x4268402d9882 0x1edc3e1848b0046 0x176c5b98a4f00c2)) (q (w 0x17a42f38b6f0b3a 0x1eac4168a7f1442 0x8e29187a50f52 0x20d2020c53116c9) (w 0x7dc71640b188fa 0x2d942c38bb2816b 0x277205fc861160a 0x2fc05688611b1a)))) (q (q (q (w 0x2fe2d488611472 0x2fc28185af1e85 0x2fc6008528817f 0x2fe2d885a90b5e) (w 0x2172064c5f91889 0xc2c226846f1f9a 0x206c3d68f2b03da 0x300443886c10dda)) (q (w 0x166c5fd80c90016 0x18942d8886f0b5e 0x2c1433b86a1079a 0x32605f85a9154a) (w 0x147c4eb8587185d 0x16a42d785b10e26 0x21c205fc0c9017e 0x1ca205fc0bf06de))) (q (q (w 0x2c00183f70d62 0x32605f88690e16 0x21a4064870710e1 0x2fe05f8f2f017e) (w 0x662064c6cd0015 0x2b8c2f58d4f0abe 0x3d62ae8f8c819b 0x164c5c0810310a9)) (q (w 0x150c2ae840d098e 0x47605f85eb1a9e 0x39744348beb10c1 0x213c417840f0e1e) (w 0x217405f8e731c8e 0x3cb20a7c45110b6 0x53c15988691ebe 0x114442d845710ae))))) (q (q (q (q (w 0x7b40f181ea829f 0x53e0cd80bf029e 0x1c40368aef1e59 0x3cb20a7c451029e) (w 0x11440a78d03164a 0x7b42f7414f817e 0x2fc3668f2e82c7 0x195c07a416f9e5a)) (q (w 0x214429f8d6310c2 0x17ac28d816302de 0x402207ac14f017e 0xc7c34888091016) (w 0x6642178ad88333 0x17bc41782390a36 0x214c07a81630bd6 0x214442e886510be))) (q (q (w 0x474435816f029e 0x1b3443440f5817e 0x3d443887070a52 0x401c71640f5817e) (w 0x111407a411d812a 0x21c20b1c16f029f 0x350c005416f8e0a 0x6be70c800a8333)) (q (w 0x7ac2b580ab10a9 0x3cba0dacd030b9e 0x62422881b51ace 0x116c5b88ed5101e) (w 0xf6a0dac86303da 0x197460881e1888a 0x111c5888cf90bf6 0x78e2228f2d088a)))) (q (q (q (w 0x2a10bc9dd1e59 0x78c10b421f99de 0x1e3436641e3888a 0x21a45468f2d042f) (w 0x78c0f084390e1e 0x112c42d88510922 0x7860da885d088a 0x24020f1c16310c5)) (q (w 0xd6a116c839012a 0x8e600183791b0e 0x53a11ec44b1149 0x4a40b1414f8252) (w 0x94635e800a847f 0x3f02129cdbd0015 0x16c40d342738866 0x9e6225889484eb))) (q (q (w 0x2c1214ac4391c1d 0x111463342d39676 0x199c266804c85bf 0x285c005404d8cca) (w 0xcbe6458e428637 0x1da207fcc8b01fd 0x200c0054339845e 0xd7e61f8b46867b)) (q (w 0x21721b2c1ed145d 0x7e441741b5836a 0x7f442843679066 0x1e521b3c367041e) (w 0x91612182450482 0x24d21c7ccbf1301 0x296400543cda072 0xf6e2fc864e87ab))))))) (q (q (q (q (q (q (w 0x2a15fc2bf1155 0x1b4400543e18ad2 0x11be35b800a8867 0x2a249c6b50015) (w 0x17e400544978d72 0x12ce35286e0894f 0x17fa264c9fb0015 0x1abc00544e98d4a)) (q (w 0x13c6359800a89db 0xd7227cc6ad0015 0x1b24005435d8d4a 0x147e367800a8a27) (w 0x2a290c55f0015 0xd5400545298ade 0x14be365800a86ab 0x18021abc3570015))) (q (q (w 0x2bbc00545318d4a 0x14fe35285fc8a7b 0x2a2abcb390015 0x2eb4005455f9776) (w 0x15be5db800a8ad3 0x301a2c8cc2f0015 0x208400545af8d4a 0x177e61d800a8b7b)) (q (w 0x2a2fccc250015 0x4e400545fd9732 0x17fe664800a8273 0x2a300c8af0015) (w 0x1a94600460591e6 0x18a63528c1a8c23 0x2a317c6a517a9 0x9dc00546319872)))) (q (q (q (w 0x193e588800a84ef 0x2a329ccf90015 0x33a4005467999ea 0x1abe448800a8d5b) (w 0x3572359cd910015 0xddc00546b58d4a 0x1ade35286de86ef 0x2a35ccdb30015)) (q (w 0x36e400546bd9b42 0x1b2e70e800a8d93 0x2a366ca730015 0x2cfc00546cf9bd2) (w 0x1b763528ec88da3 0x2a36fcf430015 0x1a947a646e19e42 0x13ce279800a8dc7))) (q (q (w 0x2a374ccc10015 0x1a9477042db85b6 0x1bee77e800a8ddb 0x2a37ecaed0015) (w 0x3e84005471193ce 0x1c764ee800a8e37 0x2a390cfa70015 0xf4400547359632)) (q (w 0x1d266a2800a87a3 0x4042358c6b10015 0x40400547578d4a 0x2b635280ac8203) (w 0x1d0a28ac5150015 0x1a9425547438d4a 0x1d6e778800a8957 0x2a3afc79f0015))))) (q (q (q (q (w 0x1b14005428d851a 0x1c9e35287268d8b 0x1123b6c76d0015 0xbc400540458d4a) (w 0x1dfe62d800a85e3 0x2a2b1c5630015 0xd64005456d8ada 0x197e32f800a86b3)) (q (w 0x2a3c8c7f90015 0x1a94012478d8f1a 0x1e56408800a804b 0x2a149c2930015) (w 0x2c9400545798af2 0x1ebe403800a8f3f 0x324a3dbc7d90015 0x15ec00547c38d4a))) (q (q (w 0x1f66499800a8af7 0x2a352c6a5103d 0x33400543ed87da 0x85e10b800a819b) (w 0x2a3f1c8e30015 0x27cc490400b87b6 0x89611281c887b7 0x77a3f5cee312d1)) (q (w 0x8d411f47f39486 0x1a44256868e846b 0x1fe62918b66895b 0x200e21c8e3716a5) (w 0x2254403c44b11f9 0x204622288fc901f 0x225240fc7051221 0x2b2410c1f508a2)))) (q (q (q (w 0x207c64588298cd6 0x20d633d8df8905f 0x3f3462789bf055a 0xc5c4f784150832) (w 0x111448588fd1b8e 0x1eb43a389110d4a 0x17943f08705015a 0x21e42cd88b3120a)) (q (w 0x1824417844f017a 0x18b429683fe9097 0x240477b85e88a5b 0x395c3d580231442) (w 0x127c18b852d0f72 0x111445a890b11fa 0x2b43858c610d4a 0x166c47f88b3120a))) (q (q (w 0x175c5a78911121e 0x21e442585dd0bb6 0x2084417844f017a 0x2cec47e452d90f2) (w 0x18b610182051072 0x2c1438288291221 0x2c2296c52d1206 0x1c1448589110a86)) (q (w 0x113c05e859b1eca 0x14b4483882f121e 0x2c142d981630c5a 0x2b2058c81110f2) (w 0x21647b2890b1646 0x23f4487859b137e 0x240466880ac8a87 0xc5c31383ff0a46)))))) (q (q (q (q (q (w 0x11f4240862f1216 0x83438289110a86 0x2c4481844511fa 0x243c29689070a7e) (w 0x166c22780bd105e 0x11f478040b190f2 0x150e0fa82788a5b 0x20e2058c0b10e4d)) (q (w 0x164238462d9c2e 0x1ee61b780ac80b3 0x284a408c7051222 0x314a410c21b0312) (w 0x242c2668a5d03f6 0x240444a8d950146 0x20dc22880bd1646 0x64c488844f164e))) (q (q (w 0x166c0228705015a 0x2c640889030162 0x216447e83dd00b1 0x1b22417c1fb0402) (w 0x2c8c2a8484b82ee 0x2d0c24180c90b52 0x1c7412983e109ee 0x15140fb883884a7)) (q (w 0x17bc58285b3017e 0x56c50140bf83da 0x11c427e88030906 0xa342fe817f0e56) (w 0x160c25945458872 0x16439483d31006 0x20e421c8545105e 0x7fc47e887910b2)))) (q (q (q (w 0x240c7f581f503f6 0x2fe0f68895017e 0x15160fd8213101d 0x8242c1c62d1205) (w 0x7c42c145fd841a 0x17f447e827903ea 0x39403f81308b07 0x2fc20f45fd83d6)) (q (w 0x2d4c0bf81610106 0x10e402c83d31006 0x385c0f68feb11fa 0x6dc65c88b4817f) (w 0x34606880a50156 0x2ba40b9441f9862 0x4c422b89bd18fa 0x21dc20f8187037e))) (q (q (w 0x5aa20fc44b0236 0x10f40988bdd0542 0x107c0e884a50876 0x87220fc0d101c6) (w 0x6dc0de81c1137a 0x107c03f813103d6 0xa8437c40d181a2 0x4c410e816b0e52)) (q (w 0x1fc0db81bd0382 0x112c07580e50bfa 0x4840e440d181a2 0x4c40db88b5022a) (w 0x34606880a50156 0x6dc73b8e8117b9 0x2fc0688043009e 0x160c43c40bf83da))))) (q (q (q (q (w 0xb4c72340bf817e 0x81c47e88951206 0x216443c820503de 0x208448140d1817e) (w 0x216422588fd0426 0x23f2090c0d1017e 0x7ec0fc8903052a 0x21640688121112a)) (q (w 0x356205fc1ed017e 0x17bc02c8b5502ca 0x7fc21c88591206 0x7b444a874f03ee) (w 0x112c02cc0bf1072 0x21642d98e7281a3 0x23f410a820f1206 0x2fc41c805901a2))) (q (q (w 0x3467d6890280b3 0x7c41058859112a 0x20e402c88790406 0x150c4814059817e) (w 0xd9442c40bf90f2 0x225443c80bf03de 0x385c42c40bf8896 0x240c1048839040a)) (q (w 0x21e405f88fd041a 0x4865aa85ec817f 0x23f20e0c1ed11d9 0x6f40bf85fd1fd6) (w 0x21409081c10232 0x2fc0f680e501d6 0x23f409b8fea8383 0x6f408a8471116a)))) (q (q (q (w 0x2fc03f81ed038a 0x13fc0f688ed03df 0x3a3c6b140dd81ba 0x7b427f80dd16aa) (w 0x10c40bf40dd817e 0x3fac2528130840f 0x5ac070820711fa 0x30c2070c0bf03da)) (q (w 0x23f47f5818903da 0x19cc070811902fe 0x7b40e080dd01c6 0x2ac45a40e1817e) (w 0x2c438e41c1814a 0xc415581730ba6 0x11c405f8c350066 0xce0f68feb11fa))) (q (q (w 0x6fc01983911169 0x7047f588fd08e2 0x46c08a89e510ee 0x2fc33980e101b2) (w 0xc445a403383da 0x81e036810301b3 0x37401981c902d6 0xce07080bf03da)) (q (w 0xc405f86591169 0x37607081ed02d6 0x1c403680b10a79 0x3840f6817501ba) (w 0x23f41828fea80e3 0x22d403f80ed02fe 0x46401981ed0062 0x1c408a8c830382)))))))) (q (q (q (q (q (q (w 0x3faa06ec0e1017e 0x8260bf88fd0b66 0x3b4042812103dd 0x1c401980bf03da) (w 0x70406e81730412 0x3840388119022a 0x742019c0bf03da 0x2fc0f683d9186a)) (q (w 0x21dc574407182ca 0x89206ec0e301ca 0x115c06e81c1030a 0x1c447e8a931fd6) (w 0x16b42dc89bf010a 0x59405f81ed0b66 0x42424b40718066 0x4dc45a40e18216))) (q (q (w 0x4c40b68115037a 0x2fc03f807103da 0x4de08d8bee8243 0x1fc09f81351169) (w 0x7b405f813702da 0x2d4c47e81211fd6 0x1c401980bf0106 0x63c06c80e28243)) (q (w 0xdfc5ee84410542 0x2a4c0e481d10206 0x2fc02c81ed0a6a 0xdac173844081b3) (w 0x61c071845103ca 0x3647f58131014a 0x2fc02c81ed08b6 0xcc0ad812100e2)))) (q (q (q (w 0x38c10381c6814b 0xf4c1ec817f186a 0x3660ad80bf03da 0x48406c80a511f9) (w 0xabc7f540a58066 0x46c09080e51ac6 0x1c40f680a502da 0xa8407640d9817e)) (q (w 0x3fac29a8d6307c6 0xcc22d80d90382 0x45408d83810242 0x1c40f680a502da) (w 0x3edc07140d9817e 0xe0406c88fd02fe 0x1c40f680a50242 0x1b4472850e826f))) (q (q (w 0x3b40718137116a 0xf645a9817f186a 0x46c08a80d911fa 0x484052816d0702) (w 0x2fc0f6803300e2 0x244438286c88067 0x2af4238405980b2 0x23f4081810b186a)) (q (w 0x6dc0368feb116a 0x10c05f81ed00b2 0x19cc01980d5009e 0x6dc6184059817e) (w 0x7b461a88fd1fd6 0xcc0278043017e 0x4c2038c36500b2 0x6dc0f581591bbe))))) (q (q (q (q (w 0xcc02180bf03da 0x11c202cc07100b2 0x7b408c816102fe 0x2d4c23840a5817e) (w 0x2940e8808301b6 0x1c402c8feb11fa 0x2fc0f6803306ca 0x7fc51789028067)) (q (w 0x20e40f6844b112a 0x85406840598066 0x20e402c88fd0e9e 0x24405f40338066) (w 0x2254107880680b3 0xcc42c883903ee 0x1514481405980b2 0xce019885900b2))) (q (q (w 0xcc47e8c3f1945 0x15746c68e0c80b3 0x322038ca351b2a 0x2cc393823906de) (w 0x1024230407180e2 0x1c72052c8fd187e 0x204458280bf89ae 0xf8451a8ebc81a3)) (q (w 0x20e2068c0d11022 0x19c48040d58122 0x19bc26684db1666 0x10bc3958d95089e) (w 0x146c18f8727015a 0x69c2f5883911fa 0x2254485881f1886 0x2442033c8111042)))) (q (q (q (w 0x1c146a78a351eb2 0x19c4088727015a 0x1d74416811c80cf 0x135463286da81b3) (w 0x120c37a8ccf11a6 0x1ab42978e0d1472 0x2e014800b094e 0x69c488851b15e1)) (q (w 0x24242d885790bd6 0x19c47d80330016 0x2e48580911072 0x19c2d884f31c19) (w 0x31fc284400b8016 0x11b43d28177105a 0x225401984111952 0xa618f85271042))) (q (q (w 0x15a45c884fd161d 0x19c01489110af2 0x23f2014c0911072 0x244116802904ea) (w 0x2c4808821112a 0x332005c8fb1216 0xa62d88d4f0b7a 0x352005c00b00ce)) (q (w 0xf842e7817716f2 0x19c41088950066 0x28ba066c0711202 0x1d743d280590452) (w 0x2e47d800b019a 0x2e00580d1034d 0x1c406882530bd5 0x2e005891100ce)))))) (q (q (w 0x1e9202cc0d10bdd 0x238428d8a8b01b2 0x2404019844f0bd6 0x225403880d1187e) (w 0x24441c800b1042 0x164114822f11fa 0xa603380290017 0x1ffc23287ed1f51)) (q (w 0x2c2d880d90f4a 0xc7c41088950066 0x149c02c822f11fa 0xa448580711202) (w 0x5c0911072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(5,123707273224246),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(14,8523413692131724148910),(16,5030619471559233034823523358998559),(17,436943164614871021813957627686583370252317),(18,5132063720829809704225343093735539),(19,2515288693821595278891962281033762),(22,1139523969047036075),(25,12214255649),(29,1058472916629209118),(31,673463562802440916150704545799),(32,1058469621383405766),(34,12483534963),(38,584378731272890501937238499342),(41,18777373921610477701906416211834716191),(42,9335133469124001595504),(43,128102769434758),(47,129206576603278),(48,55497419007051623021921723318199173186),(52,8892398125847945208020),(55,1058470171139063982),(57,2039994),(59,7564079388915934544008),(60,129206643695786),(61,203543699298603833271004418297796624095009789440016390),(62,9335174030111171772494),(67,62871706577759590912499848),(69,2398324453952106733582),(72,15100780689),(82,792356585627860487644071247904),(83,136904768684089),(84,537328847686436063783228153996),(86,1917043),(88,119309226369078),(89,138550948839478),(90,10551893411576533925905),(91,1237139),(92,1695927),(93,279794096099992167325771186190),(94,1425454),(95,15772262514),(96,138549068783646),(97,34155069282443334821085215),(99,5679292590952196048860084468629521),(100,15772352626),(103,13490135175),(105,129207784398987),(110,35228436569034580907816840072040382600),(111,128655746875456),(112,134150821666930),(116,37222603098597377640277616519279640711),(120,864775251229229120),(121,116562125267079),(122,123707944271896),(123,138550948642846),(124,282270278373146871828672757766),(125,534854176828936409132123234440),(126,34156139256653302219358225),(127,1139547608614109365),(128,1053940180547977330),(134,139102315454652),(135,64383048328715367900954771),(143,954879131560116373),(146,139104932765884),(153,9150666050926625734753),(156,139104060350578),(157,8892375605649107108009),(158,105563720744993),(167,8301877089866191462423),(171,945858186933665938),(174,123709018022039),(177,15100739608),(179,1080964526017429616),(183,138548666589208),(184,129206509445262),(193,163425615864559321056148537350),(202,8855279415932480438384),(204,1058472919313989746),(210,2398324455051618361358),(212,128655343976476),(213,7674777888649368551563),(215,139104932561010),(218,1008911879848075288),(220,129207784562827),(221,136902687924377),(225,128108205777049),(231,55501962298995931146417939957531533322),(235,299598114081900267279946555406),(240,123155503128600),(241,10201333784),(244,7526992244335807979656),(264,1008911879848984609),(267,129208120082546),(270,65287861012938631364616327),(271,15168061554),(273,127007687368839),(277,56826413324833400894414988),(282,8301904116411758010391),(284,139103925911734),(286,128655813328926),(287,1013393482733314071),(290,247723820377620494),(292,91819019944070),(293,94018043199622),(294,98416089710726),(295,124804368777350),(296,124258908258418),(297,139102248353906),(298,92918531571846),(299,95117554827398),(300,99515601338502),(301,15975389310328519385120),(304,194621209395299),(310,132506252370124),(311,10847144912192706764806),(312,1008911880117420065),(313,139104932602037),(315,1139534964834394226),(316,106115086336030),(317,1121524415823773900),(318,279794095989347741577211330592),(319,12013748371),(320,9335137998011389796520),(321,1035927981531660455),(322,129207784300683),(323,1058470171139063967),(324,1035927981531652230),(326,139101174407282),(328,7600878300365559554063),(329,123705326887026),(331,297137347494716231541116469282),(337,116012168192135),(339,9150666051479267647654),(340,136355549880457),(343,720663362091008142),(344,12322780866295170981919),(346,279807093454649707523289243680),(347,10994736881380184383498),(348,129207180607641),(351,9150296712870456139806),(355,837765199746654346),(356,138553499009120),(357,9335137998015013798062),(358,1139543212648210586),(361,123709622329489),(364,123708346933398),(365,139102516559986),(367,8707921672961107804332),(369,1049465171511754958),(370,65289410557456870878118033),(372,515044717463179285298995609736),(373,1121528813870252205),(374,41210936217157393979016444960349552672),(376,9060630617),(379,139104395681965),(387,1139543212648169641),(397,1139547609016713330),(406,8276094665860160089353458796740640),(407,76473745650164370754699433),(412,123708011667613),(413,61057616682885269330567226),(414,1035941174060408946),(416,2028404386284037923462673126735878),(419,8855274888140710928435),(421,11289920815357093109778),(422,76471494841104117466824848),(424,15705006261),(425,8892199937224012447774),(426,102816619585650),(427,100617327632498),(428,124257364500594),(429,837769598330101906),(430,819754100241612915),(431,6490985149463174725240368239214621),(434,15100747809),(435,711652313672458273),(438,14094090329),(439,139103993340121),(441,14094409915),(442,864778000343892001),(443,124259109650546),(444,16980025523),(446,7416487435122425118868),(448,7969808679346279465096),(450,7969952810479152873606),(451,1035928528602734689),(452,76473745627647470988599449),(453,11437274089914821189654),(455,9150666053128802877545),(461,102266997989522),(462,10551785325185745502233),(463,102266997989527),(464,100615918420001),(465,1085496716369961130),(466,138554170146880),(482,1139539913576374460),(483,869298093518168209),(484,9335174016365330169934),(485,1171595),(486,886437612163876186140134916160),(487,71946493708433412669367604883407241247),(488,1139547610090717298),(490,1062978720179241074),(493,8855301948774091194429),(495,8855365002463449587776),(496,1728626),(498,1116998273120706712),(502,9597673586),(504,130568453148416927244681254),(505,1751976678219415627),(506,138552291049550),(511,34155991763778153507848224),(517,1745098),(518,1745050),(521,7084252354570109820987),(530,1085496717980688557),(537,139104664068210),(567,134155586650226),(572,29319845686869884500394006),(573,14794739153262386675778),(580,1121528813870244045),(581,1468229558448218118),(583,126457663119507),(584,8264852999535111446559),(585,134155586912370),(587,134154512908402),(592,1035946675645563080),(595,129208120270962),(596,59822521789457141373682874577469112358),(597,9335169517712632389747),(598,61146921975065661993044060364001869858),(599,136128400686889749762659555718424179056646),(601,1117027411990839411),(606,15705194635),(609,4868332949770555592031013840355358),(610,1121523865665241272),(611,14094532747),(612,842271545871089778),(616,1486246156249423882),(620,9150422813657874776121),(623,911196410293036462894704099358),(628,15705333875),(630,134705409581170),(631,4612122915974116999197),(632,124808731189362),(634,1008911880251703329),(636,134705409843314),(640,130302598029450),(648,1085484072322023622),(649,139104933027954),(650,136899466420338),(652,869296444452053127),(655,139104664330354),(656,14295916658),(660,14161174642),(661,11806632341641634447392),(662,1117015867454496920),(663,136905641074802),(664,1062974317032202355),(666,136904298438801),(667,1085497268072366249),(668,1139547611097399503),(669,8855301933373747224606),(670,13557252210),(671,15436898419),(675,9335174030111238922385),(676,127008089825415),(677,8855274878243026100282),(678,9335137963375833579550),(683,1017928977057505394),(684,1008923428546789520),(685,8855365002462174257199),(687,9298276030116244635762),(689,9187564045424196706418),(690,12483125315),(691,1139543212648112304),(692,139104932954226),(694,1053956124540297330),(695,1121511768218574962),(696,279803768576604378913216659487),(698,1116992773347090489),(699,23879015370789649801011222),(700,139104932790386),(701,9298276030116109803634),(702,15704997955),(703,7859263322892843270280),(706,8486213898727913283599),(712,76171477279255118197964914),(720,15704998003),(727,1139547061006008435),(730,1139535512979595432),(735,136903761952921),(736,9150449853955188408377),(737,9150449851754554531870),(738,279803768244540444497489870862),(739,7084369466306188484638),(746,9150296712868308394014),(751,139103389261938),(753,72846304000435343800713398),(761,138553901662310),(763,2271889873847502041422045460684834),(764,1085496718316347506),(765,15705358563),(767,139104932798578),(768,118759537926258),(769,871577493332486215196691660830),(770,111063224967282),(771,9150666030035837517881),(773,41210936217137444710276021427191939102),(776,9335169523211465982067),(779,806238351946498182),(780,75264524664630714949877934),(783,8855148803290908991518),(788,1139547061006049395),(789,102265185525790),(791,1139547061341495411),(792,124259378307186),(793,299616552525263421529146122272),(794,117570471175457090184601610),(800,1040442028130115750),(807,10537295986),(808,9150670557827942711496),(809,1017915782582124658),(811,102809639051279),(812,6789108968389117878408),(813,138550948528144),(815,9335137998563494404210),(816,7969939282636095701022),(821,139103993176251),(824,10551893420373029634070),(828,15168086130),(834,8265069173412978876431),(835,9298240006262598221958),(842,2398346975798534291481),(843,1008905284121591904),(844,9335174030106943537182),(845,41210936217151951820151936521968410656),(846,8855364983772758269967),(850,9335169526511544508531),(851,118760947646614),(854,16376414322),(855,9298276030114096889970),(856,134702725226610),(857,14496620658),(858,9335169526508390031475),(859,9335169523759611019379),(860,1139547610493157490),(861,1135009371148263485),(862,11476754546),(865,581900130225930512271197724686),(866,139100368904306),(867,14757953769650516557876),(868,1261682),(869,9335174026812368273522),(870,1058472919582457970),(871,12550561906),(872,1099007517198532722),(873,136903292166328),(876,1121531011081502901),(877,1058470170803470504),(878,16912957555),(879,8671005666266668662898),(880,10671448178),(881,123157785501792),(882,299615645461855750389538013198),(884,124257096065138),(885,864778550032515136),(886,626472622171607639805522198643),(891,69518842685763405895426071),(893,74962293205176722878677106),(894,1013424829016227954),(897,132506251927705),(904,124255217016946),(907,138550948626460),(909,128657156325490),(910,1654898),(911,7627097172625338603273428251639856),(912,1040450275407134834),(915,102266796138550),(920,14351864145614343323654),(921,114363102060679),(922,1042382087290659613793833115686),(923,14315123789751604543522),(924,2312442300355490579888528234397714),(925,14942159955973048975366),(926,15089733908562725388294),(927,15089887040847405711394),(928,3449143),(929,13758840947),(930,3514655),(931,3547439),(932,1058473471284396146),(933,139103993340064),(934,3481873),(936,3547409),(937,3449113),(938,3514649),(939,1139543212111134835),(940,1292558934397468686),(941,9335173996571838972018),(942,3383583),(943,9335174016363585175666),(946,136905573728409),(947,3547423),(948,123707608793245),(949,14647165183078376472610),(950,1139547609419292786),(951,14499591248083033849922),(952,1783493629810917434),(953,13892796555),(954,3186983),(955,1916979),(956,3186987),(959,129203153494130),(960,827014072463315075702471385119),(962,3481903),(964,34155991687194967395319822),(965,3186995),(966,1058472920589369458),(967,8265118726203019632697),(968,1058472916428152946),(969,1589801458478759958),(970,4685796223563058870448514441199730),(973,3547447),(974,1008911880251736097),(975,14496743538),(976,9335137998015349252265),(977,80273610948675),(982,3547457),(983,117108257243250),(984,1072087206259336866963938205728),(985,1837536825339363386),(986,14647165200672710262850),(987,1008921229321699442),(988,139103322185843),(989,15052993570294320398402),(990,3252579),(992,1035927981531652239),(993,950359589014364275),(996,13577312604387052888081),(998,3481935),(999,3514703),(1001,9335137998013805895825),(1002,711649014735487006),(1004,1121522765348323442),(1005,13577312604387119996975),(1006,1085496718383653081),(1007,1035908187906162790),(1009,1139540460714762354),(1010,1080944184179867760),(1012,3383655),(1013,9298276029012705771609),(1017,16624574865262352122691598),(1018,139103321989277),(1020,34155733468823776722993184),(1021,1139543212648243401),(1022,702641815480746012),(1026,9298280541962477576307),(1029,8782530966338704681682979587874833),(1030,1008893188419747873),(1034,36574286124867380446691360),(1035,3579064710499651502097),(1038,8264843959344669401113),(1041,12281397278),(1042,7969939295831846011032),(1043,98968060395688),(1044,139101979762803),(1045,11806208973589243494429),(1046,3383631),(1048,702640711069343775),(1050,139103993176234),(1051,129207180583116),(1061,933915),(1083,132505379938449),(1088,1053968769125638291),(1089,116562327077014),(1097,1008911880251637793),(1112,851282596369686674),(1114,819735405792378934),(1116,837749804301860922),(1118,864771402066083904),(1120,24181431311140196295327758),(1122,927821796849270862),(1123,1008886590141939808),(1125,23879015370781403396653070),(1127,9298194926832661831741),(1131,123617277192009961460531234),(1133,2039991),(1134,115462613950599),(1135,1135006073687965820),(1140,34155991687204313848209440),(1141,139104932954293),(1143,9187564043223227007144),(1147,8523413689381267292328),(1194,299605367821352953635194265625),(1219,36572035410387666330664985),(1226,10551749296388726538257),(1227,11437508310082001494038),(1228,1080969473349263407),(1229,12322934001327489499206),(1230,119311240405195),(1233,2629919),(1234,9150512907648506642489),(1236,9150621011627119288416),(1237,15772303567),(1238,86441110935733452277014553),(1240,1292568830941724704),(1241,3449209),(1242,113262180851790),(1244,3088753),(1245,9150593986187708997784),(1246,139102785249468),(1247,14564294809),(1248,3383599),(1249,936862535436583047),(1253,13872496542763753201752),(1254,279803768576604364068803043350),(1255,711654509541597217),(1256,111611974123661),(1257,58034269170230913495998497),(1260,3481959),(1261,116009685147786),(1263,702645114417717281),(1264,977397681265098894),(1265,86749762154834878104272928),(1266,116562259992721),(1269,11142297321521979711530),(1271,11806425149669892284448),(1272,14206428078128464511811598),(1275,127008089776263),(1276,13557522591),(1279,1135043461982617785),(1280,13577348635934796931113),(1281,14027399318),(1282,8265082710607321956496),(1283,14508844018487257410519054),(1284,10551974489564368805902),(1285,1085496716772851885),(1286,76473265818621481326051484),(1287,1139543212648366288),(1288,127007485771918),(1289,15100805274),(1290,136904768422041),(1292,1139543212648317130),(1293,19647258394216945615552526),(1295,12952387614),(1296,3514721),(1298,24181431311148993462222862),(1301,1134987379708313724),(1302,127007553347786),(1303,15100805273),(1306,14094393501),(1307,34154552733070276633559054),(1309,3383607),(1311,279794095952431733781381193750),(1312,19647073926779507122053142),(1314,195611453197918226425913270294),(1315,2547999),(1318,9150593972441799458873),(1319,14315123807345938333762),(1321,14496743571),(1322,2150183023526277184971203076702218),(1325,19647258394225192422604814),(1326,34155733468823776722681870),(1327,9298280537558256320614),(1330,1139543210634641553),(1331,127008090243279),(1332,14094557323),(1335,13208413754460270542886),(1336,19647110820264355939139598),(1338,14508844000472858901004302),(1341,9335169526511208628397),(1343,3481969),(1345,7859258833587202654361),(1346,123709018071185),(1348,1040445877024571527),(1349,11806208971939372072977),(1350,139103993176252),(1351,6494024117452704669832),(1352,118761551610006),(1353,1116998273120780461),(1354,7084382987553988771984),(1355,139104597450987),(1356,945868085222645910),(1357,14161641672),(1358,113813010628743),(1359,65289669010057027776749704),(1360,113809520967815),(1362,132506252378321),(1363,12323397862193168048142),(1364,13872496542762679066649),(1365,19647258394225192691040270),(1366,1008893738108371040),(1367,1116976274834137143),(1368,1040455772629557383),(1369,14094393503),(1370,118761349890119),(1371,132505379938511),(1372,13872496542762075086873),(1373,13208332681418425950255),(1375,129207784136843),(1376,129206509420686),(1377,72846488503903778604712080),(1379,1139543212648317098),(1381,34156139369243293977493518),(1382,13557522579),(1385,1121498023584948377),(1387,16980476085),(1388,16980082797),(1389,16979435581),(1392,9297875170711779197052),(1394,129206710821018),(1395,1080959577744744497),(1396,8855301948225745174700),(1397,1116998270905163831),(1401,3449191),(1402,127007486197902),(1404,2398324453952576544793),(1406,118761349931155),(1407,14094508182),(1408,1035943376841785478),(1410,15101272268),(1411,7084401006900703273116),(1412,115462613680263),(1413,118760880169110),(1414,1013428677642903702),(1415,136904298930380),(1417,123709554942107),(1418,16980475965),(1419,1085497266461343889),(1425,1139543212648243404),(1427,15772262554),(1428,112163474841735),(1429,1121528814205984976),(1430,129206576603334),(1432,136905573990569),(1434,131955556220987),(1435,6973675491067398676618),(1438,127007620407462),(1440,1085494517749383337),(1441,128656954998988),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,123709018054801),(1447,1532051),(1448,1121528813870252208),(1451,29319698112917294823981070),(1454,711654513233231905),(1455,127007687565462),(1456,139103993348301),(1457,8855364996965891448886),(1459,29319698112943136233275424),(1461,29319698112917294823981078),(1463,12987052816778052313120),(1466,55616491349509745386070151),(1470,1139543212648186057),(1471,9298167905236373741599),(1472,14497235079),(1473,113813011087441),(1475,115462614106247),(1477,127007485812883),(1480,16711950544),(1482,15906521293),(1485,279798327561762288056119066655),(1487,1139543212648177871),(1488,13208413754460270772294),(1490,1121523315976364201),(1491,1040455772629491847),(1492,1121530463808970968),(1493,8560329705972183711912),(1497,15772303565),(1498,14094033031),(1500,74961665912330613857640519),(1502,14496743495),(1503,36574286156395326617550880),(1504,36574286156377732552261664),(1507,1504311682318065678),(1508,96718234826095207838384153),(1509,596758433233301074223644999712),(1512,127008089751687),(1516,139104060186811),(1517,1292568831210225696),(1518,819754099772031030),(1519,139102516641946),(1522,837756402579759239),(1523,9298240006267967496396),(1525,15772278938),(1526,4564002723181297032928555589623839),(1529,1139547610761756872),(1531,1085497266528444587),(1532,8892393620048891740359),(1533,16175079584),(1534,139104395567261),(1538,139104396075189),(1540,7084252339176946802713),(1542,76473708761179823500034248),(1543,118761349963929),(1544,139104060186781),(1545,1654931),(1547,70427898814747242860322966),(1550,53199119357155448965939336),(1553,127008090169494),(1556,132506990485680),(1561,9150666051479267508390),(1563,9298276032309361516649),(1567,1116998272919207993),(1568,130305953980587),(1570,132506923581645),(1572,115462009725063),(1576,1139540460647637147),(1578,1085494517883805879),(1579,1121523315305160857),(1583,15771885707),(1584,15772115083),(1585,23878683279857277890461727),(1591,14093443095),(1594,116561924006023),(1595,76171182131347189529133243),(1596,1085496717980852429),(1599,1261643),(1603,1139543210836074669),(1604,9150296691430516383774),(1605,16711885004),(1607,1040448076048294042),(1608,127008090022023),(1612,114363102011527),(1616,1121523865061171353),(1619,1286291),(1620,11806479192865622065184),(1622,1139547610493149365),(1623,139103993028781),(1624,139104932552885),(1626,9335174030111171870889),(1628,5903665253401217884300),(1630,118760544723082),(1635,1116991675178483832),(1637,127558852821199),(1638,129207180632271),(1646,98416425255046),(1647,134705946730703),(1648,6715326496793754263686),(1649,123616834470152191827386402),(1654,1896081971361939512),(1659,71946493676246668789299004826024402958),(1663,67707557569739948162424879),(1664,1040450824424702118),(1666,127008761307302),(1667,127007821758663),(1669,129207784562858),(1670,8855274904080005603375),(1671,129206173147179),(1672,11031603344631304355874),(1673,15638012054),(1678,8486511180284925698087),(1681,129207784546474),(1682,711647911263723535),(1683,927828394320977935),(1684,13577312602188029493265),(1686,8855274911783164182555),(1687,12987070831177165439005),(1690,12322934001327489499150),(1692,7600923336362504347663),(1694,837768498281513018),(1695,810742502202261534),(1696,864790096045736000),(1699,1589895470011703334),(1702,1261715),(1703,132506252411092),(1707,1139543212648366256),(1711,435806883542358030672054009992),(1712,7969939295830436675730),(1713,123709286916241),(1715,15771869323),(1716,12987016787981905813536),(1717,13577348635934797389872),(1718,111225640025577860217970735),(1719,8892141388778314014750),(1721,1121528814205984944),(1727,1139544862318485692),(1728,139104932790453),(1729,124806650757288),(1734,123709622444235),(1735,13872496542763753201720),(1737,123615100178952994481725446),(1738,13557522589),(1739,136903225057464),(1746,98967590625448),(1747,927840490828922958),(1748,8486430115490425069607),(1749,1008893188151312417),(1750,837768498281513075),(1751,38219483530618670629929661365341126678),(1752,75264524642109965081100456),(1754,9150620988537844391975),(1757,34154552728566677006180377),(1759,279803768724178316658479456278),(1761,1139539913509134509),(1763,11806425149670160719904),(1764,11806208974138932191257),(1766,23878056036510077672480790),(1767,2398328957001978265617),(1772,129207784259723),(1774,123617129618052973334986786),(1777,12987485162342346924063),(1779,49519706133885707933737775932218081319),(1781,15772278931),(1782,127008090218646),(1783,129206576603271),(1785,1085497267669303441),(1787,1085496716705767594),(1788,129758144340138),(1789,132506923409578),(1790,12322861933837510909966),(1791,9150670557827942711495),(1792,13577312602188029632529),(1794,9335137998015349260457),(1798,123709555376335),(1801,139104396075125),(1802,139102785282236),(1803,15100747921),(1808,1139543212648169648),(1809,132506251927697),(1812,14508844018487257410486286),(1820,6775072593529606585026371066912782),(1822,9298086840439994327101),(1827,123709554942097),(1828,6715299469142836846608),(1829,1121528812259319953),(1830,10551893420373096783894),(1831,1139547609419391129),(1836,1085466478256726161),(1839,129758144053387),(1840,9335137998015349203089),(1841,747778050492341194612722188326),(1842,792357796324418850233786949664),(1845,123314123386407213708361757),(1848,1121528813870317752),(1852,123705595404321),(1854,138554572750960),(1857,2914887322415409610766),(1859,9187577553474769535182),(1860,15101198369),(1862,2312442301262406305528384630046738),(1864,810742502202245148),(1866,1080962878159519856),(1867,65288783422209257534333078),(1869,105565599457344),(1870,98967926169768),(1871,6862891410292029530143),(1876,128656686399566),(1877,931005871798895159290219675704),(1880,136355146842232),(1881,128655343992862),(1882,7600896314764337471503),(1883,15704998013),(1884,16913350842),(1885,9298167906338033598497),(1886,128655344189494),(1887,138554169868318),(1888,10551974491763392094230),(1889,1135009372759752872),(1893,138554572169328),(1896,1058457524204880006),(1900,711654513232846881),(1903,12987016787981637378080),(1913,131957100331120),(1916,128658297012326),(1921,124806851911818),(1922,127007486197841),(1924,138555109621880),(1926,131955556827248),(1927,9150593983438795243670),(1929,7121289975503831335057),(1931,47153494035810483368894497),(1933,8670987639219748421766),(1937,76473450479738993235148974),(1939,102264246001680),(1941,102264782872600),(1945,9297870667660967288857),(1950,138555109081203),(1952,11142342363015744405542),(1954,134704671662278),(1955,123709085188241),(1956,126456320385126),(1959,131953878524016),(1961,136351925076083),(1963,128657894359136),(1965,15772303499),(1969,14497013907),(1971,61355900246275644908060686),(1972,9298023790046486437952),(1976,138551351525440),(1977,945854338441560198),(1980,116562125709466),(1984,1139544856949137563),(1985,9298086856938037305359),(1989,65289853522512868277403784),(1990,7747992842361058353166),(1992,596758434229898198144056254608),(1993,13758849163),(1997,1396198901371297842),(1998,7747988333813628657678),(2002,74962256293718157952106630),(2006,15100797081),(2008,534854175943384603354314457224),(2009,1058470171273437386),(2011,14496686215),(2013,8634085138376321482785),(2014,864778000343957537),(2015,279805883864684250897179738129),(2017,279803768724178321057532600345),(2018,1302574),(2020,16926990787607296603275286),(2021,8855364983771751915550),(2025,8486322008206566809616),(2026,8892168412026620747834),(2027,1044962120432033961),(2028,138551015473182),(2029,8855473083357954695207),(2030,6125797787819870336855373083172906),(2031,9335174030110903435433),(2032,127007485771923),(2034,594269252609454745176567570470),(2035,195611453197918226425913270297),(2038,255039526444008785631066185753),(2039,139104396075196),(2040,1121528814205796521),(2041,4178651795082777512440015679045646),(2043,8782716688776668839248514517295126),(2044,1499182),(2045,1950076232918056982),(2048,10551749296938616537105),(2049,127007553347789),(2052,1531950),(2053,123314123386405014953541657),(2057,1022608598670017849016742961166),(2058,11806740428032691372064),(2071,8377647825138995449960361045000223),(2073,9335174030110903435477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2557561 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ea014c4d71b29 0x281438e405985ce 0x321c55b8877154a 0x4e439582e71852) (w 0xbdc03940678d02 0x1c402c86b480e3 0x1afc377405980ce 0x3460568066819b)) (q (w 0x185454b8f450905 0x1a7c06886670d4a 0xb9c17080591852 0x19c038862f0d6a) (w 0x83448c40598d02 0x2f02033c91310f6 0x7fc00c4071876a 0x12e46804019918e))) (q (q (w 0x356109881c81a3 0x6d406a8c091259 0x36676c889e81ab 0x36e22281f50dc5) (w 0x111406d870d10f5 0x47638886c881b7 0x396407341218ca6 0x2e5462885ce8263)) (q (w 0xf842d88b050abe 0x1ab209bc631043e 0x566090821f0d62 0x242c2ee852308f1) (w 0x17242b48b2b1222 0x56e44a80330bc2 0xcc222835f11f9 0x2f64052872a82c3)))) (q (q (q (w 0x1d743d281611222 0x240c2d8803303b2 0x1664091813f02b6 0x13dc48085fb093e) (w 0x12045ca84d309ae 0x5dc38e815908fa 0x28d443c86b30b9e 0x2961f08ab3112a)) (q (w 0x2d0c544851b16d5 0x56e2e78177094e 0x1f5c5918d2f1221 0x39344e6875d1216) (w 0x136c227890111c2 0xcc091815b0bf6 0x166c1f6871d02b2 0x2acc44a8a3510f2))) (q (q (w 0x294582890307c2 0xa4446540a58d66 0x1214480844f11c2 0x225405285991612) (w 0x1c7426680331566 0x2961f085cf02ee 0x146c29186511215 0x19744818c8b16ce)) (q (w 0x24042fd86df09ae 0x2c242428495093e 0x5641f080330b32 0x1acc2cd871d099a) (w 0x242c59180b282c3 0x136c26b89011dbe 0x240c359859b0e3a 0x1f5c00781570016))))) (q (q (q (q (w 0x51c44a81d90eba 0x5840918033014a 0x2ce1f085cf02ee 0x24045958edf1215) (w 0x56c5448b950a5a 0x2dac28d80b30bf6 0x2c3ae89030fae 0x51c44a815703b2)) (q (w 0x2940b08123027e 0x3c1f686b30b36 0x173c0bb81590066 0x135c75e403387c2) (w 0x125c25c85810906 0x40c08485990f3e 0x1d401988b50d9e 0xce1f0871d0b9e))) (q (q (w 0x22f203ac8370159 0x1240b540a59e2e 0x2ea41c188ee8093 0x2ce19383231ce2) (w 0x22e20acc3b508c1 0x24ea0adc1970336 0xada0b0c6bb0826 0x146c346417f85aa)) (q (w 0x69e2d98c0e830b 0x189c4f5874707e1 0x6de22482de836b 0x211a0e0c9d3118d) (w 0x244a0f2c8a52002 0x7220b0c1610d76 0x643ea41c9844e 0x8601088988033)))) (q (q (q (w 0x19b20f7c3cb1581 0x7bc103c24b049e 0x41c56084db0062 0x113c48a41078b1a) (w 0x41c05683e083df 0x3ae41bc835a820f 0x16b44f042098006 0x29bc492420b8b16)) (q (w 0x14f403581cc841b 0x1114022406b844e 0x340a6806b041f 0x359c001406b888e) (w 0x1ac22384231162 0x6440e3406b8322 0x89609f8256842b 0x3ae2113cc450159))) (q (q (w 0x12bc0aa422986a2 0x1182116c4eb02a6 0x41c6f6422f91ae 0x11142b2410794ce) (w 0xa56227857c84eb 0x114444d42df8caa 0x1f3c182c2b105ef 0x187427885ce8647)) (q (w 0x1d1c05182fd04c6 0x11cc44d82b10fa2 0x21dc41f432788ea 0xc9c18583150d46) (w 0x114420183f717be 0x164413863b1252 0xc0568351129a 0xb7c05e857d0e0e)))))) (q (q (q (q (q (w 0x9d613a8655127a 0x2f7c55b8c8f0275 0x209c20183f70c76 0xc1a8894d00b2) (w 0x9d432a857d0e0e 0x9d62cd81068277 0x122416fcc8b020d 0x26fc2999002864f)) (q (w 0x6340e5435f820e 0xecc2cd80c686d7 0x112449485eb0116 0x1d4c3e685070a36) (w 0x7dc05a87610ec6 0x8fc711883f012a 0x11d4239870310be 0x24540be8e82816b))) (q (q (w 0x31e04a81f1089e 0x107434a81770819 0x1a44a6892910be 0x1a8c71082370466) (w 0x153c1948bfb1be6 0x2d443f80c7107e 0x1b4205ac13b128a 0x1c42ae86bf0d82)) (q (w 0x252c3128069129a 0x2d4435186a11c42 0x2a0a0f8c13b128a 0x217c0f888770aba) (w 0x1124494840f0d2a 0x5f419481f503a6 0x24fc43f844f122a 0x21fc063883f016a)))) (q (q (q (w 0x7c62248928818f 0x8ce22787091229 0x2cc03c80d10aa5 0x2cac19483010606) (w 0x3fba059c6751ae6 0x1c2068c1590812 0x3fbc31284091c26 0xf52038c6750d3e)) (q (w 0x252c0388301008a 0x19d422489290166 0x25142278233129a 0x31c05a85030276) (w 0x2cc10081f08167 0x1e32059c0b5127e 0x144205ac4a718f2 0x11405a40c7999a))) (q (q (w 0x4ec4a283e7020e 0x2d60f780b3127a 0x103c34a835f10bd 0x21fc227891502fa) (w 0x2cc49e8929016a 0xb2c4a640b38892 0x4ec4a284a70e12 0x2d638683e70166)) (q (w 0x5f62538c45042d 0x136c0838499018d 0x2b1c29b8280818f 0xed422f42178cea) (w 0x38144a584090616 0x2b5c6c18fdf0eae 0x19d44148b23042e 0x5f4382894d00b2))))) (q (q (q (q (w 0x24f415887d10f5a 0x11cc2228929018e 0x245405988e708ea 0x2ce09d8945016a) (w 0x311424140b585ee 0x251425385f906ee 0x18a205ac0b50276 0x41c33a8b230912)) (q (w 0x2d638680b4818f 0x226c05a84511229 0xf844d540b38166 0x355c119894c816b) (w 0x2a9455b87b68277 0x19d409c8a0f0652 0x2454384894d0276 0x85e312813b889e))) (q (q (w 0x1bcc119c0731295 0xb8c3f4859b1026 0xf8405a813b0c1a 0x11dc239844f042e) (w 0x7bc38680b31286 0x7be38689148277 0x2a5c066c6250199 0xbe433a830b0d3e)) (q (w 0x1c241f7894b129a 0x226a10bc91500e6 0x2fac41f819d0126 0x146c282893d0a82) (w 0x24f2140c47508e6 0x23c140805f060a 0x1e7a171c47508e6 0x37dc33688370a7e)))) (q (q (q (w 0xbfc49e82ad09b6 0x1f3c23a82e30a1a 0x85c1cb81230fde 0x1fa4409879b0726) (w 0x11dc30987f10e8e 0x4ec473826b08e6 0x17a09dc0b31286 0x1f3c17f808f0502)) (q (w 0x184c3f887ef0e8e 0x250c23b847304d6 0x113c473405f8166 0xc8c3f7405f80be) (w 0x113c473826b0c26 0x11d4239805f127a 0x17e059894308ee 0x1fbc3e784750609))) (q (q (w 0x11dc473826b0c26 0x85e059894308e6 0x1c14321852f0905 0x16fc4a687010dfe) (w 0xecc4a5885f00fa 0xea42228929076a 0x17c156893d1bee 0x17e227813b042e)) (q (w 0x7c4119c3b50465 0x20fa0f8c05f0276 0x143428d80970fa6 0xa0623a84730a0a) (w 0x2e7c26d8dff0a21 0x19d409c8281127a 0x1cc3848929129a 0x1fbc3e782330e1a))))))) (q (q (q (q (q (q (w 0x7c4473826b0c26 0x11cc09d805f122a 0x17e059894308ee 0xed4494413b852a) (w 0x1a8c35c83331296 0x19fc55b84830c8e 0x85c49e865f04ee 0x1641c988270752)) (q (w 0xc1a8894d067e 0x184c3f8879b0e0e 0x239c2b2826b0e16 0x17c4a285fb0276) (w 0x11dc23980b31286 0x2ce358872880bf 0x253400180ad07ee 0x2aea09dc6550e0e))) (q (q (w 0xbda0f8c47708e6 0xc5c17e839703aa 0x7561da805f128e 0x20fc49f8e1710bd) (w 0x85e0fe820103f2 0x80441f8535127d 0x24a444d813d03fa 0x8ce083893c83fb)) (q (w 0x18fc2c38fd70d71 0xfdc3ad875f0636 0x41a13bc42d0852 0x24f44a1882900ea) (w 0x1f344ec82b103e2 0x11943d4847508e6 0x17c4a38317042e 0x252c1da82f70503)))) (q (q (q (w 0x11cc158823285c7 0x7c44a1882d08ea 0xbde17b82338fd2 0xb8e38282e31299) (w 0x1c14645866b1299 0x148c49e42338466 0x1304349893f165a 0x120c31284bb0386)) (q (w 0x1c144a68829142a 0xea4204885f024a 0x85c14084631792 0x251c18b8705129a) (w 0x8cc3ff87a500be 0x1144494889b11ce 0x4ec4a2892905c6 0x172c36641c391ce))) (q (q (w 0x129c201840504a2 0x70c09d89450d92 0xec41688a54842f 0x7f423284630756) (w 0x1fc43d6874713d6 0x114410b894303e2 0xf9c00388bf1282 0x17c4a38929062e)) (q (w 0x27ba0fec8e70276 0x1eb43a3879b03aa 0x11cc1358ba10fe2 0xed402f894708ee) (w 0x1a3c4dc86ee842f 0x1d2439b862506e2 0x22fc4a0826304ca 0x3aa119c05f128e))))) (q (q (q (q (w 0x1d245d58299053a 0x146c0628625107e 0x23c53f86910d1e 0xe340ea82fd0f2e) (w 0x129c02f8947062e 0x250c1ea866f03da 0x3a320eac8e7042e 0x1d043ff83931402)) (q (w 0x8cc0ea87831382 0xf5415b866f0ef2 0x22fc4a082ad05a2 0xc5c1f38009000e) (w 0x250c1da805f128e 0x1e4738945042e 0x2eac42f829b1d2d 0x18942cd81510e92))) (q (q (w 0x11bc35f86ef0de2 0xe5c1c98123067e 0x26cc0f684a7071a 0x1afc39240098e82) (w 0x1c7c377866f129a 0x98c3a486250d1e 0x27044d987ff0012 0x75602f89470f06)) (q (w 0x5cc1ca815110bd 0x1b44237858d067e 0x1bbc37986bf0b36 0x7b425389b30e82) (w 0x314075883e82a3 0x54440086930a36 0xa9c31282a9054a 0x23c0cc87491866)))) (q (q (q (w 0x75417c82fb04c6 0x17c4a38317000e 0x85c4a184a7076a 0x7b44a288e71296) (w 0x18941548150800f 0x98c0cc8749054e 0x1c22f87a70012 0xed402f8947062e)) (q (w 0x252c10b8943094e 0x2ca003c94511ce 0x11bc4a683d507fa 0x1a3c35f87150cde) (w 0x252c02f89470dde 0x1e3417b4009894e 0x98c7a082ad1a46 0x29fc00486250e92))) (q (q (w 0x1e9c3d489c11366 0x129c00384650f4a 0x252c1da82171286 0x251c494831703fa) (w 0x239c09d894500be 0x2a1449f40078386 0x1a004c51b107e 0xab46914007888a)) (q (w 0x226c04b80088167 0xac4286899b0a0a 0x250c0f887ef0f9e 0x11d42398121094e) (w 0x17c4a388e7071a 0x1c340038565128a 0x7ba004c007122a 0x18c400e40c5800e)))))) (q (q (q (q (q (w 0x251200ec4a7020e 0x24f42b280c5016a 0x113c003c0070012 0x31605a857d0013) (w 0x31409dc00903dd 0x2ecc58280c8818b 0x1f3c4cd893f02a3 0x252c5d087ef07c2)) (q (w 0x2454386857d00e6 0x250c23b847508e6 0x31449e805f128e 0x113c09040098012) (w 0xa54003838d094e 0x1e00380090276 0x23fa004c0411609 0x3a0a020c00708a6))) (q (q (w 0x24f40c680a30742 0x115426987a31136 0x173c38e84bd02ee 0x239c1f08b051766) (w 0x12f202fc00711fe 0x17c7b187a30192 0x23fc1f082230082 0x6842be405f800e)) (q (w 0xac422a889a818b 0x1fbc3e780b9127a 0x11dc23a84731742 0x239c00388ff1286) (w 0x252c2d880c88277 0x4ee02f80410276 0x70e23f87fb1a9d 0x7b409185771279)))) (q (q (q (w 0x2c145fd879f016a 0x115444d83e11766 0x11d4239813b128e 0x104473800711fe) (w 0xf842ab85648083 0x17ec4a2800711fe 0x1b6a020c05f0082 0x1ba45d287a309c2)) (q (w 0xf842b78223094e 0x21fa02fc00711fe 0x1dfc44d89151d82 0x1e8c0918149089a) (w 0xf84020893f1602 0x4ee00388ff091e 0x166c42f82130ff1 0x11d423986b30a2a))) (q (q (w 0x1c47f84471252 0x7564a38041127e 0x17ec38383d11299 0x140c1f0813b128a) (w 0x24fc4cd87d10ece 0x11cc4a384750082 0x17fc2bc413b83aa 0x17c4a28707129a)) (q (w 0x378c300405f8276 0x12f422a87a31136 0x1f5c29184471252 0x2e844a18223105a) (w 0x1f2c579805f1296 0x11d4020893f1336 0x23fc23b894708e6 0x1b3209dc3e1000e))))) (q (q (q (q (w 0x1ba43d186bd09c2 0x250c111813b094e 0x2bcc02f894b1742 0x11d4239899b0f96) (w 0x24fc00388ff08ee 0x17e1f089470082 0x4ee02f80b51279 0x1e8c26e80c50a79)) (q (w 0x24f409d856d11ba 0x1c47f83e100be 0x3161f08a6880bf 0x232c051845311cd) (w 0x80423a847302ee 0x23fc22389291136 0x1b24020893f000e 0x31637080c5127a))) (q (q (w 0x146c1e1865d1795 0x2d9c4a5857b10be 0x322c59189bf0f46 0x135c49e848f0b36) (w 0x11cc26d817d0192 0x17c06283e108ea 0x111c494889b0402 0x10449f800711fe)) (q (w 0x4c441f413b8e3a 0x205c01784f709f6 0x24f4271821f0cf2 0x23742fd859b0b32) (w 0xfb411186b30296 0x10449f800711fe 0x1c7402f889b018a 0x4ec1f085cf02ee)))) (q (q (q (w 0x2e5427b8bf88083 0x1ba424784e30b32 0x1043d1856d028a 0x1c47f871d0276) (w 0x115406283e100be 0x2452020c00711fe 0x1c47f870d089a 0x385c7de40078082)) (q (w 0x74c22d87691062 0x21dc350404183da 0x3162028df880bf 0x762098c5810e59) (w 0x26c40ed413b97b6 0x1dd43bc8de682fb 0xb441df83c10e6e 0x3f744f78dc705fa))) (q (q (w 0x3ad448d88b7062e 0x7be58a846283ab 0x36b426682e10745 0x1a8428d8c051182) (w 0x7bc185872b1c0a 0x1e940ea89210cea 0x76c3b1875d0f0a 0x26d436e8f531d6a)) (q (w 0x1c2c0e980731d36 0x2e4223838d0e1a 0x2b43048453017a 0x311436c88de83ab) (w 0x1c0429f8645084a 0x2b473888050dfe 0x18820f8c7050dba 0x2f444ed8a9b0c72)))))))) (q (q (q (q (q (q (q (w 0x33b20fecb81093e 0x76c0eb87610d52 0x2c9c01481771e66 0x1b740568f3d0776) (w 0x84e0b78705115a 0x2e4459384fd0189 0x1f342458060818b 0x28243b787630f7e)) (q (w 0x25a429185a50b3e 0x13941098a5f018a 0x18244ba86dd0e16 0x166c083895d015a) (w 0x18940b78705115a 0x265c3774061800e 0x17b2062c9b30e82 0x3143b081dd03da))) (q (q (w 0x2cf479e87eb0776 0x28c03084830c7a 0x188405e816f0c4a 0x2444091844f027e) (w 0x2f442ae89db115a 0x2e0424f85491922 0x257436e8a2b0036 0x3184382859b020e)) (q (w 0x1b745a780ad0dba 0x84e593848280c3 0x36ec10bc4451275 0x51c09f88ad02de) (w 0x1c1448886dd1456 0x2f41358b4f1d96 0x1844bf86dd089e 0x84a119c7051222)))) (q (q (q (w 0x15742cd8597092a 0x15ac51580ad06da 0x84e382823306da 0x2f9c26d8fb31bdd) (w 0x21340218fb08467 0x76c4ca887103da 0xbfa140c88d073a 0xa043b187850166)) (q (w 0x14fc2cd80ad0902 0x1c14030897f04d6 0x8cc4ae80a318ee 0x14fc22780bd0e0a) (w 0x2c2c36e80ad00c2 0x67c0c981770b36 0x1c1436e819d115a 0x18940538c368167))) (q (q (w 0x3ccc579860f148a 0x1fcc0b787610d56 0x2cc091813f03be 0x22b4119895d0146) (w 0x64c0cf819d1456 0x2f4135821302ee 0x1b740568ecb089e 0x1844bf853f0b36)) (q (w 0x7c2053c7051222 0x2914059cf3d0752 0x9ac4ae8f3312aa 0x4fc05e8ac102de) (w 0x48c22780390062 0x1844bf859b015a 0x1b740ce88ad0326 0x2ad446540318e0a))))) (q (q (q (q (w 0xab433684cd0b96 0x76c3b1878505fe 0x7c60bb826b0146 0x84e0f68bfb16fd) (w 0x136c2ca855d0a21 0x84c0f8895d0936 0x22b4018844f017a 0x166c36e8193033a)) (q (w 0x2b4382891112fe 0x165a018c0610a7e 0x125435341f18b36 0x18429f8c4503e2) (w 0x29120f8c0ad0b36 0x85c109c1f90766 0x2fac0b788ad12ba 0x7c4091813f028e))) (q (q (w 0xc422780bd04d6 0x24444bf86dd1456 0x18405680a70e0a 0xc45a786dc8063) (w 0x14fc36e80ad01a6 0xc636e844d00c2 0x1b72030c44d0db9 0x268c6e440a7889e)) (q (w 0x3932069c1f9135a 0x28c3ae882d154e 0x11840ac80b283e3 0x26fc26681f10f4a) (w 0x136c4ae80d310e2 0x2b426b80611222 0x284c4b440b38e0a 0x22b405981ed0402)))) (q (q (q (w 0x1b7422284511276 0x2ce05380bd0e0a 0x1c14100804112d1 0x1b7438282170dba) (w 0x1e946e382168083 0x29744b48b0503e2 0xc436e80a30082 0x136c4ae84d7099a)) (q (w 0x3b2c05380bd0e0a 0x3f6405684090166 0x1b741fd86dd0e0a 0x1aa44d98ab88083) (w 0x26b40eb80b38ec2 0x3aec0b78f3d0146 0x2c144df8c8b017a 0x172c5158b81089e))) (q (q (w 0xc40bb8193033e 0x138426b80611222 0x22b405684db12ba 0x34e38286dd08a2) (w 0x28aa0ebc2a31701 0x21c44df81d704fe 0x24ec19f80a3034a 0x29c2228407017a)) (q (w 0x10422888ad01a6 0x135c27084db12ba 0x18448886dd015a 0x318405640418e0a) (w 0x178c73240a78dba 0x24ec29f83b3167a 0x1b7405684450cda 0x1d743d287051222)))))) (q (q (q (q (q (w 0x5dc0c986711e66 0x51c05e88ad0ba2 0x5bc4ae8123089e 0x33c0b88597197a) (w 0x3edc2ae8483092a 0x1840538a2b1702 0x10456680ad0e0a 0x2cc4c340a78dba)) (q (w 0x67444688ad073a 0x1b7438281770326 0x5bc79e85d10167 0xc405389bf1916) (w 0x10438280611222 0x148c32b8b56814f 0x22b40bb89691d76 0x21c42d985ea81a7))) (q (q (w 0x34c5c88f3d0166 0x27e45158def12ba 0x3b2c63080290ba2 0x24440188dfb00f2) (w 0x2b34056870500c2 0x10605386dd0082 0x20542f286a90f25 0x29e1dd812903f6)) (q (w 0x1b74059c4050ba1 0x26cc37840d38082 0x149c7c88eca82e3 0x24ec18a804d0a36) (w 0x2f40518c410cc6 0x257436e80410582 0x213405680d309b6 0x13636e84450e0a)))) (q (q (q (w 0x21c44bf89bf03f9 0x1d9c17f89ad04d6 0x6764ae80a30e8e 0x98c135862312fd) (w 0x4a45948870834b 0x143424281a513e2 0x15c4765819d0fa2 0xab403089110062)) (q (w 0x198c26b84cd058a 0x10416080bd0146 0x34c26d895d0dba 0x85a018c705015a) (w 0x1c1436e80310402 0x3ccc19c893a8063 0x6920cec1d303f2 0x6744f88577090a))) (q (q (w 0x25a470b816f029e 0x184488804d0062 0x28c33184cd055a 0x1b7402082c1017a) (w 0x2b406984db12ba 0x2d3c51540318e0a 0x10436e82c50062 0x1b747ec8705015a)) (q (w 0x8c37140318e0a 0x3d3c41d89ef0442 0x2f474d8a0f012e 0x7b42e08a031a26) (w 0x120c4da84570896 0x2c9c5f581eb08aa 0x1c2c38280ad081a 0x246c0398f530062))))) (q (q (q (q (w 0x1144386804510f6 0x14fa020c007011e 0x2b437686a517a2 0x27ba026c0730062) (w 0x1c1437180670046 0x246c0398f530e16 0x1c74d870d10f6 0x1841b78e4680c3)) (q (w 0x25c41d804d1e9e 0x2a842e080bd136a 0x2b441184570896 0x11403981d30062) (w 0x23c228804102b6 0x304c0d140418e1a 0x2bd429f404d8ba2 0x2f475a84db00de))) (q (q (w 0x186047870d015a 0x11c01e830301cd 0x22e45018501092a 0x15742b58a9b0b5e) (w 0x11403980310e1a 0xe7479540978e86 0x166c4df817713c6 0x20ec04b85930b9e)) (q (w 0x13426d89b5012a 0x3a6c09e85c10e4e 0x18422484530e86 0x225c7a9804510f6) (w 0xc438680ad00e6 0x120a04bc041011e 0x173c57f83fb1c2a 0x322445340d38b26)))) (q (q (q (w 0x1a6c05184c31146 0x18a4337865d0c36 0x322c2c3868509ea 0xc42cd836f137e) (w 0x2b426d8d3909ae 0x231405187d481cf 0x283c0738597092a 0x34c54d8a031a26)) (q (w 0x111422780bd169e 0x135c04b80410062 0x8ea069c0ad09b6 0x349c073c2e9088a) (w 0x16146d4414f811e 0x1a6c051860a82df 0x69611d82e8833b 0x19b20f8cb291376))) (q (q (w 0x25c05680d30166 0x172402381f08167 0x2ca45828c8b0aba 0x14fc24f8bd10b32) (w 0x3654222866b0166 0x10454e8d270062 0x25c069844f017a 0x2b3410380ad011e)) (q (w 0x106056809701a6 0x2312023cacd040d 0xafa04bc7d50cae 0x2ce34d819d0146) (w 0x11c26d8b4f012d 0x29a023c451015a 0x2dc45c40978b4e 0x11e02080470e1a))))))) (q (q (q (q (q (q (w 0x12fc57487010165 0x8ec2a880e30982 0x349c0478685029e 0x29e7de8d39011a) (w 0x3582059c55d1ac5 0xdbc2f58d630aba 0xde41ae40d3801e 0x29e59e80a6829f)) (q (w 0x2b0401b802b0aa2 0x113c05e808f0072 0x4fc0c98147015a 0x420cec041008e) (w 0x38c0ce8c05066a 0x349c06984450476 0xe4560844f017a 0x51c015813f011e))) (q (q (w 0xc402380410296 0x32bc0c9808d015a 0x64c07380ad0062 0x113c05e8d2701a6) (w 0x4fc04780391582 0x1040a581470056 0x2360568031008e 0x234069c8350159)) (q (w 0x29a046c4050062 0xdc01581a510ee 0x113c05e8d27027e 0x10401c8ac1028e) (w 0x2c9c2068483011e 0x111402380ad011a 0xae018842d085e 0xac053cd630bd5)))) (q (q (q (w 0x51c22780bd1a4e 0x23c05680391582 0x173c2c48047081a 0x101a015c041011a) (w 0xac3958c41029e 0x2b040a5800f0ba2 0x23c05680410072 0xae0238031011a)) (q (w 0x364c39e8349130d 0x39ac04b408d800e 0xdbc0534097800e 0x128c04680971232) (w 0x25404d84831076 0x26d443d840d164e 0x2f9439388971e56 0x3d4c45b891b008a))) (q (q (w 0x4fc560802b00e6 0x6c0a581470072 0x1c340568041008e 0x55a00dc08f0062) (w 0x4c1b785eb0166 0x98c0bc8fc88057 0x1cdc18486350e62 0xb5c20a830b063a)) (q (w 0x1b8c011815908ca 0x254050883b0056 0x170439389b503e6 0x114c57a8f4f1d36) (w 0x19a429f86750892 0x225c03082c3050a 0x23c018870b0e0a 0x2b400d84e100b6))))) (q (q (q (q (w 0x246c45b80731ea6 0x1c386804510f6 0x318400d80ad18be 0x14f200dc0ad0036) (w 0x1584087403989b6 0x11e2a08c988083 0x217441e81f71131 0x5147f0406186ce)) (q (w 0x25a4048884c811b 0x22b479981fb03ee 0x2ce1f08150812f 0x129c3a480cd08dd) (w 0xe5c19f82630006 0x3363a089b3072a 0x1664084849f1ee5 0x39e00183e10d92))) (q (q (w 0x43e241878d1845 0x127c0a7c3e10b31 0x43c290859282a3 0x185c10f410f8f1a) (w 0x43c69186bd0d92 0x229a087c4a702a2 0x17ec090419d88a2 0x7c662085ae834b)) (q (w 0x294a0fbc4530e4d 0x7620fec1350b72 0x4ea103c395148e 0x1dfc1e183db1a5a) (w 0x229c0fc80731316 0x59c091844d126a 0x50443584470292 0x5262268f4e8283)))) (q (q (q (w 0xd5477941418282 0x4e20b3c0ad0006 0x135c24186310cba 0x3c343cf8aff0b9a) (w 0x59c0a0844d1cfa 0x127c0cc41418292 0x66609482128293 0x5260a880370291)) (q (w 0x5460cf81a10fc9 0xa0fcc19f1e9d 0x5dc0ea42138f22 0xcf44d585fa842f) (w 0x42c0848103043e 0x42410981f90207 0x4266a6819f1e9e 0xfe003803f00f5))) (q (q (w 0x164a03dc143021d 0x1c39d410b826a 0x7e6003873c8287 0x11ea109c0070f69) (w 0x1c5274221800e 0x8ee00387ba8467 0x18d213fc0070e61 0x1c1a04281800e)) (q (w 0xa660038e6a852b 0x3e20c1c0070305 0x1c67b40f9800e 0xa8e003900a853b) (w 0x14a152c007205d 0x1c1e74053800e 0xaa6003832c854f 0x8a15fc0071015)))))) (q (q (q (q (q (w 0x1c1164023800e 0x8b60a886c8800f 0x1f5c0a981b30bc9 0xe743b0875d0ea6) (w 0x8041d981290d2a 0xc9433c8e948367 0x3a42fd80bd0642 0x3e7427d84d70d3a)) (q (w 0x205c12985cd1092 0x255c242849f131a 0x181c584859909de 0x21ac28a813f137e) (w 0x5dc0c988890366 0x24d40e982010d92 0x166c1f68963088a 0xf84226890b0d66))) (q (q (w 0x17ea074c22d033a 0x2cc4c58aaf019a 0x1d8409b85b11216 0x76435982930296) (w 0x7cc364817702a2 0x28d44448445126a 0x54609183e101d2 0x229c0a381950b9d)) (q (w 0x17ea0a8c3e102a2 0x166409b849f0166 0x3a40a8822d0f3e 0x74c24840e987c2) (w 0x1ae009806a826f 0xb2206cc13701b1 0x4de32d80f703fe 0x13740dc853f0e39)))) (q (q (q (w 0x6562d0812082a3 0x17ec3b981a10172 0x1dcc0368af502a2 0x37ac78d415189ba) (w 0x304c0a8824f02a2 0x6ce1ac8120833b 0x28ac2d9818d1d75 0x21c40368bb50b26)) (q (w 0x1b240368ae1012e 0x1da036c3ed07c2 0x1c74515822d8086 0x3aec0ff818d109a) (w 0x1e7c4df85b312d2 0x22b40f6806d0d92 0x1b6018809710e2 0x67204bc27f0e6d))) (q (q (w 0xa4e6f7819d89b6 0x8064898201112d 0x3e32160cd830db5 0xb0c72f42d78a46) (w 0x41c29688368587 0xb8e1a3890a85c3 0x3b7c1b484b1052d 0x1e943eb846308ca)) (q (w 0xba619a8b40852f 0xe0217bc6770905 0x225a17cc13f0086 0x83c76c43019d3e) (w 0x1c7432e8120841f 0x83c39584451d66 0x3da107c44703f6 0x83e0fd820f088a))))) (q (q (q (q (w 0x83c211843901ed 0x7ee22581fb1db2 0x112107c44500e5 0x7ec0f0430387ce) (w 0x11147ab41e18bc2 0xf1409041fb83c2 0xc0c16484390e3a 0x2462181c44707ce)) (q (w 0x7840fd8303088a 0x129c09041e18122 0x7b416985ee83f7 0x36622581e101b2) (w 0x13dc3fa80310e39 0x36ac2f785f1160a 0x7b422580d916ba 0x7860f68a2f01b3))) (q (q (w 0xb4e09f806b04a9 0x2a44df84f70ba1 0x5ac0df8173038a 0x13c1ec865905a6) (w 0x7b406c8331078e 0x10c421a88de8153 0x7440b28fb682d7 0x4820b2c08304ae)) (q (w 0x111c6c181bf808a 0x360c3828120838b 0x10e4218843502d6 0x7120b5c0a9088e) (w 0x5ac23883d30152 0x3072181c0d903da 0x59612b804302ca 0x20c0b281910399)))) (q (q (q (w 0x5ac23880d90606 0x4541b5416583da 0x7b406c816b02ca 0x4fc5ba4165888a) (w 0xc0e08c836a82d7 0xc0c12c807f0429 0x7141e9811902d6 0x2a40f680d9088a)) (q (w 0x3b0a0b5c1650656 0x5ac21184390862 0x2a605481650656 0x3a4469f81f50d2d) (w 0x3ec47c5859282cb 0x5a44de808682d7 0x14a42c98087937e 0x4d4384896901b6))) (q (q (w 0x3640f6832b08e2 0x5a60fa84451232 0xbcc25b86830905 0x57c0408a8f01da) (w 0x2e042c9858f04ae 0xb6c04383e10103 0x11141cd80d901b6 0x3b60f6832b08e2)) (q (w 0x3b40afc7091d75 0x7d4222891902d2 0x78405483c702ca 0x1c2443d40ed81b2) (w 0x5a607680a9088a 0x4d41cf82db0101 0x21c06d83e10b26 0xcac2388169111a))))))))) (q (q (q (q (q (q (q (q (w 0xf1c0b281ed088a 0x3b405481e101b2 0x1e7c09a81568103 0x3aec043870d07c2) (w 0xc0419584710e12 0xf1c0b281ed088a 0x20444f80a901b2 0x21e233808183c2)) (q (w 0x20421b842101ed 0x5a62dc876c81db 0x5d416d81171161 0x2fc75940fb81f6) (w 0x13c22380fb137e 0x7b469f84450886 0x21c07680810152 0x1c34180408781b2))) (q (q (w 0x2a40f08445113e 0x2a406d8087810e 0x346af40ed83c2 0x192c15587c10512) (w 0x19ec25381b6822f 0x26fc08b8f5702eb 0x13c07d81690b6e 0x112422381650886)) (q (w 0x7b406c80a901da 0x2040f0846908ce 0x6dc21b815e836f 0x2040f080a91232) (w 0x7d421b871682bf 0x45c0ba81a8836f 0x3ec0b485b7137e 0xcc402783d90892)))) (q (q (q (w 0x7d40db81650886 0x36422381ed02be 0x21c04081e10152 0x1282043c44501da) (w 0x14841bb858f0c2a 0x30a435088770b5a 0x2041778b170d3e 0x21c222833701da)) (q (w 0x26fc07d411781b2 0x110c02783d914ca 0xcdc222811702ca 0x7b404080ed010e) (w 0x78405480d9088e 0x21e2dc8e4e8103 0x1c5c16481f501ed 0x20406d828c81db))) (q (q (w 0x36e0f080a901da 0x3b406d862b0519 0x111404081e10152 0x11414682c88103) (w 0x7840408445101a 0x284410581068153 0x196c0ff80f681b7 0x97c22280a9069a)) (q (w 0x20440684310232 0x2a60f680d903c2 0x4fc28c80490021 0x4d403580188093) (w 0x784040880d01b2 0x6440c6801881db 0x27442e840fb901a 0x10d402480fb0392))))) (q (q (q (q (w 0x20440680d903da 0x120a08bc0a903c2 0x5b4025802f1522 0x4fc0248089137e) (w 0x45c0e581d101f6 0x20440680d903da 0x62024c0a903c2 0x4da00ac011002a)) (q (w 0x78404084450e26 0x21340ff88ac8033 0xb4c60b404b92d2 0x2262dc8ca107ba) (w 0x5cc2cb802f00ad 0xbc0358224805f 0xf746508089002a 0x45405481ed0b72))) (q (q (w 0x20440680d90092 0x4fc076401583c2 0x12140a7402f81b2 0x1ae4df879e80af) (w 0x1ca42598003151a 0xd6c01780150236 0x12408a8447088a 0x12c40684390152)) (q (w 0x3640f080810032 0x93c12686ae802b 0x5622580148033 0x9c4017c0450d91) (w 0xd40f3845105b2 0xd60a380150156 0x7ac00a818904e1 0x1260f68147006a)))) (q (q (q (w 0x6f406e80731525 0x8740b9816b0afe 0x7ac0078015181e 0x115c7d680490086) (w 0x51c01a845508a2 0x13fc071400f83da 0x1d0c38e404b81d6 0x114400789bf00ee)) (q (w 0xd47d680490086 0x43c073400f83da 0x7b43a58030806b 0x2ac05680150422) (w 0x3d1c2f84049801e 0x20f4101887c8103 0x8440b1818913be 0x1240f5800f002a))) (q (q (w 0x352044c1ed028e 0x224040c0810312 0x540f6804903d6 0x7aa024c00f028e) (w 0x540f680ab0102 0x1c72040c00f028e 0x2fec501855509ee 0x84402481470dfa)) (q (w 0x2040f68015001e 0x3c04082110be2 0x26fa007c01503da 0x3a2427a8893045a) (w 0x3c00a81ed0e3a 0x114024c3ed0d66 0x3c744879d0326 0x1c1c0364081802a)))))) (q (q (q (q (q (w 0x34014842f1f76 0x3c27a813f0f3a 0x2040e68045002a 0x1240f689bf010a) (w 0x3a2427a88930f3a 0x2a7a014c015001e 0x20c2418011092a 0x3edc0724049810a)) (q (w 0x5b40b9811b0092 0x4fc021802905f2 0x3a2427a879d1126 0xa6007801503da) (w 0x182024c2011231 0x13d4040cfbd0122 0x18451788928113 0x186007801503da))) (q (q (w 0x10c27a80911f79 0x10e007801500c2 0x28bc00780150101 0x19a47dd406183da) (w 0x34395806d0e0e 0xb9c74e84fd00ee 0xbe40b982a10022 0x3edc06784830096)) (q (w 0x10c09f816d0236 0x224c014879d09ea 0x3c03081ed002a 0x26742c385cc801b) (w 0x18427a800d0b5a 0x4600a800f0052 0x3c0308c4909e9 0x1d0c1f04043802a)))) (q (q (q (w 0x18427a800d137e 0x440218015001e 0x16b44ce879d1b2a 0xa403084f5001a) (w 0x1e72006c015001e 0x3532007c015194e 0x69c07a4011832e 0x62437587fd040a)) (q (w 0x3400a85cf0336 0x1c340ad40298022 0x284c01483e1001a 0x294556402983da) (w 0x7cc44b40438312 0x54044404b90f6 0x1b61eb876480c3 0xba03bc02900c1))) (q (q (w 0x18403b80d50312 0x1b84021402f802a 0x3400a80110d92 0x11438680668087) (w 0xa601480150086 0x3a6a017c365005d 0x10e022870d0096 0x3c7dd877f0381)) (q (w 0x4f401780490e1e 0x3400a80290086 0x1e740c986c8801f 0x71a014c00f002a) (w 0x101a017c119084e 0x126226804386ba 0x8ac0e0818f0576 0x7b412f80830856))))) (q (q (q (q (w 0x1e7427a800f001a 0x12e01480151126 0x7b4007802f0091 0xbc2178030805f) (w 0x1e740c780130052 0x4e007801509ea 0x3c00982c50159 0x62c65c40138052)) (q (w 0x340f680130382 0x543ce84f5001e 0x5c1a780408027 0x454172804f0906) (w 0x26fc0f4818b026a 0x4c03f80850382 0x13d43ce88930096 0x3c006801503da))) (q (q (w 0x5409e8e79001b 0x4c3b483748027 0x540f6800f001a 0x6fa006c00f08a2) (w 0x3e2288455049e 0x3c0558147055d 0x112007c0110432 0x61c364401188a2)) (q (w 0x247a007c00f0022 0x11140904011888a 0x4e2fd80ad088e 0x111c01a81350411) (w 0x4e2228013015a 0x81a00ac1230069 0x5e09483bb0eee 0x17a42f2801f000d)))) (q (q (q (w 0x1d043eb8155072e 0xeec3b0875d0ea6 0xf9c75c40078b4e 0x2f7c08f8f12803f) (w 0x79400f84390b9e 0x5c0bb8181000e 0x2f4006896d119a 0x221c10789850892)) (q (w 0x111c48488a50252 0x112c008801310d2 0x2b41468228800f 0x5e094823c8023) (w 0x2422003c011000d 0x4c4348447002e 0x13ac11086c68023 0x1bcc0898111096a))) (q (q (w 0x17a42f28d2f1572 0x2884409815302aa 0xe543cc8a3b0eaa 0xeec00180ad067e) (w 0x261400380110b4e 0x24240098869041e 0x1e4b6800d088e 0xbfa008c0211259)) (q (w 0x772009c2430482 0x10ec6bf40178ece 0xca402f401f8866 0x9840fc87e68043) (w 0xbe2ce823a8053 0x1065fe86c51b05 0x3412024ca210bc9 0x23c5ab404b8492))))))) (q (q (q (q (q (q (w 0x41c24c8008809f 0x36c2cd804e8013 0xa5c349404f820e 0x17642f340618a46) (w 0xa8c15440778a3a 0x1dc1de873f00ff 0x159c16684828103 0x15642d740838c5e)) (q (w 0x9636e8675004a 0x1e8402c8c051a79 0x21638686dd004a 0x30147ea8e051a79) (w 0x21436e808f80b2 0x14c7fc40858e1a 0x754022887b0362 0x14e48d88b71242))) (q (q (w 0x21ec02980232029 0x249448d8655008a 0x1c4c49089171232 0x1f84050801680a7) (w 0x5e46b4828104fe 0xa6200bc1b102f6 0x29623c8b6b0b46 0x2d5c26785a3005d)) (q (w 0x294140809b1182 0xc746718737002e 0x5642328419082a 0x11443d8023002f) (w 0x1c4c02988fb0b82 0x249445b891b0caa 0x248448b89190a46 0x182017c6dd010a)))) (q (q (q (w 0x1c3401740538ffe 0x13343e88d34805f 0x3ad418b86c3053a 0x148c45b891b03a6) (w 0x1e342ef872080c3 0x1642042c4a716c2 0x21425383e106ee 0x2afc364402f805e)) (q (w 0x43c0a4821f19ba 0x2e7c1494085894e 0x296022804c8137 0xbc0a884db03a6) (w 0x14a43c88ae48153 0x1b340378ba70496 0x136c0a880a9094e 0xbe0428e9b005e))) (q (q (w 0x2fac28d8177009d 0x353a027c4db145a 0x282c16340a98816 0x2a946228dfb0a62) (w 0x16a458285d100d2 0x2a622980a90fba 0x3d8c648870d1171 0x2a426b84e1160a)) (q (w 0x2ae10b85d08153 0x3b4412782491865 0x13845828f631922 0xbc05480ab09ae) (w 0x1a45fb8dfa8153 0x353c55287dd160a 0x338438181a280d3 0x2e042c984c7016e))))) (q (q (q (q (w 0x12042d4855d0b9e 0x74c017845900d2 0x276c59e40698152 0x173c586861109c2) (w 0xdbc2f5840d0ba2 0x19bc07e883a8157 0x74c55f85310056 0x172c57e402b82ee)) (q (w 0x2ac015804d0346 0x74c1b785ef17da 0x245c49088fb0dba 0x1c340548069005e) (w 0x3343d3402b810a 0x337c7c0406982b2 0x17bc70685d1009a 0xaa054c15109b6))) (q (q (w 0x21474d802f0012 0xbe056802b801a 0x544682808d0491 0x23627480859562) (w 0x28c38d8bb91f39 0xf842298c55017a 0x2147818b5e816f 0x2da042c15107c2)) (q (w 0x3560158917005e 0x3e3406cceb51ff1 0x148c48b81d307c2 0x245c48c80d51242) (w 0x93c2af40d5805e 0x36e38d864f097a 0x3aa4017802b016d 0x4240ab40b78056)))) (q (q (q (w 0x74c0518f8d0a46 0x934127821e81bb 0x38e1f0864f097a 0x88c07180dd1d51) (w 0xac22980bd07c2 0x281a06ec0b7005e 0x1a1415983171096 0x25844b18ff903a6)) (q (w 0xac06a80b701ba 0x82205bc00d005e 0xac0018035020a 0x77205bc02f016e) (w 0x3d0446840d5825e 0x21405b40dd8482 0x146c39940e5805e 0x5dc5c58b6b049e))) (q (q (w 0x1b2409181070b36 0x4841f08b5f01cf 0xbc07280b702a2 0x2de006802b1eae) (w 0x2de05b802b01bd 0x51408083e5074d 0x16cc0ab8b37087e 0x17ac0718ad70e56)) (q (w 0x2d0c11184bd172a 0xac1f082530d92 0x2de0e9802f016e 0x38408089ff074d) (w 0x157c0ab8f0306ae 0x1c6c36484bd01b6 0xac05b83e10446 0x21aa017c1d3005e)))))) (q (q (q (q (q (w 0x2f418b8ae71c2e 0xbc015808c816f 0x29a017c02f010a 0xbc11c40858b36) (w 0xbe0158eb90056 0x41c046cd8d0e39 0x14fc0fb86ec814f 0x10fa06dc0ad005e)) (q (w 0x2b0c43b8be5070a 0x19d471080831fde 0x2546fe40e18d4a 0x11407083291076) (w 0x246406887a5105a 0x2d840e98917124a 0x1bb416180db00b2 0x14fc33a8665099a))) (q (q (w 0x36e056870d005e 0xbc29f84db1431 0x2f206dc0ad01b6 0x245c29f845300c2) (w 0x170400b40619242 0x21ec011806111f6 0x1c4c48b8523008a 0x22dc48d8f530caa)) (q (w 0x5e01780db1242 0x5c0a884db0149 0x2b4371870d03a6 0xb7401340178dba) (w 0xf0422e8d6b0d26 0x612013c627077e 0x20dc05440618cde 0x2c1c53d843e814b)))) (q (q (q (w 0x3fda054cc051fde 0x1c9c026823f1882 0x206c05e8453050a 0x14fc26c8eab0c66) (w 0x1d0c05280450e1a 0x3d3c31381d3015a 0x1ca435f872b1e92 0x1d4406540db8dba)) (q (w 0x3f404a8809035a 0x20ec293831f1a52 0x1cac33780db1c2e 0x245c022887b0812) (w 0x2b436e8743014a 0x3d3c313870d03a6 0x1842f540cb9e92 0x1bcc35f859b0e4a))) (q (q (w 0x1ea44d98a7f1b1e 0x18631384610f4e 0x20ec15f88091a51 0x114c70b80bd016e) (w 0x1842e084d90786 0x2a47a786270196 0x22dc3a180a5122e 0x1147a486dd1236)) (q (w 0x74c7a980ad0e1a 0x5e74d8017005e 0x212a05bc14b070d 0x13e479140cb802e) (w 0x36e33a8a970e56 0x3864f787350f4d 0x257c4338e171089 0x1c6194807081cb))))) (q (q (q (q (w 0x3ae09d83e9040d 0x3b628f89c31819 0xf8408188dd1171 0x2df432840f582a2) (w 0x146c7c640fb8cea 0x3b412640fd81f6 0x932076c2510926 0x220a080c251097a)) (q (w 0x102426b865d0262 0x1e7c0ac85fb0b9a 0x40e1f080330242 0x17ec1f0814b0201) (w 0x16642428f9c8203 0x28c07e8101020b 0x4061f08453017a 0x2464088c09102ad))) (q (q (w 0x29fc700883b05ae 0x3640e981db0ec6 0x123c08089210c4e 0x247449281d307c2) (w 0x256a080c0b9122e 0x3ea089ceb101fa 0x45e1f0811584a6 0x4161f080b70209)) (q (w 0x4147ab8e2302ad 0x3aa46318315108e 0x1c3c0e98113022e 0x123c1f08453017a) (w 0x45475441138172 0x2e41f081130146 0x1732089c453017a 0x17c5528a0501b6)))) (q (q (q (w 0x19d409c85671c42 0x32c089810081b7 0x220a089c02f002e 0x1a6c05b87af1766) (w 0x30c05d868512b6 0x5040598453017a 0x40405c81d307c2 0x3d5c04289ca8177)) (q (w 0x1ab42ef81050d7e 0x2e47548ef90bf6 0x26cc53f8e01108e 0x3aa40ed87610ec6) (w 0x148c5df40858172 0x3d5a061c13305e2 0x1ab435f80c30222 0x220475885fb07c2))) (q (q (w 0x211c05c8ea902ce 0x3aa41c78085012a 0x44c05d8eb102ce 0x32c01781010e1e) (w 0x2160e980170172 0x16642428f670e39 0x25a204ac3e1016e 0x2e41fa80950166)) (q (w 0x3e0c7fc40b79d72 0x264c05c81d3016e 0x32c00b802f010a 0x2de1f080fc810b) (w 0x94a05dc7b701f5 0x6941f080fb0136 0x30e0428017005e 0x3b7c07ec59b0191)))))))) (q (q (q (q (q (w 0x1e7c15c886e8203 0x1d9c0ec81230252 0x262c4b381010fc2 0x2482082c0b307c2) (w 0x48c07589190202 0x2cc3d287d70206 0x120a081c033076a 0x173426b865d0272)) (q (w 0x1d740ec812315fe 0xcc09081050206 0x214065802f07c2 0x256a061c0c3002e) (w 0xae44304103816a 0x3ac09181290f3e 0xcc05a83b5122e 0x32c061810307c2))) (q (q (w 0x20aa061c017010a 0x2fc4df41038f5a 0x4a4438879f017f 0x24441da80eb0246) (w 0x69406189271326 0x5c01780cb010a 0x1b2407a80d8810b 0x25649281d3012a)) (q (w 0x1c4c04a80b30591 0x212c05c89171d6e 0x1c240178017010a 0x1acc37d4095810a) (w 0x1bc475580ef0b36 0x99c4d9877f0e72 0x58420b841b0e32 0x4ec7e482070ec2)))) (q (q (q (w 0x246c042871303b2 0x23ec48e8925116e 0x4842fd80cb0b82 0x30e0178095002e) (w 0x4a43cf80bf10b5 0x4842fd80c30246 0x25447d8017005e 0x2ea042c0850e12)) (q (w 0x28c05b409587c2 0x24ec0178453017a 0x214489892b0e12 0x8422c40b7802e) (w 0x19d409c80b7012a 0x244c0e987091276 0x860428017005e 0x16642fa84850799))) (q (q (w 0x76422981230242 0x34e43b387e9017a 0x40416b87e10fae 0x5c42581d307c2) (w 0x24e4017892b126a 0x2144968021010a 0x1b7a010c017016a 0xbe09183e115fe)) (q (w 0x37c01080170165 0x21da00bc00d010a 0x8633a83070272 0x283a042c073002d) (w 0x36c205bc6750a8e 0xba44778329195a 0x2ee31b82eb16a2 0x2ec43b85ab2065))))) (q (q (q (w 0x2fe36a84828177 0x30e3a380130539 0x352065c54b122d 0x16fc43040a18142) (w 0x142c243821281ab 0x1d8c26887cd0f8a 0x2b2a06cc1dd0b8a 0x37e18b8aab15b6)) (q (w 0xf8428985ff1d0d 0x2dc27480ba81d7 0x8d42f740b78c6e 0xd2418c803e8177) (w 0x1d3413282e30686 0x25544c38f271fde 0x146c23581770ec6 0x77405e8f2b046e))) (q (w 0x12ac2f785eb0156 0x2b400d844910f6 0x111c05d80450dba 0x245c49288b71236) (w 0x3f8e1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1917106),(3,128655813328993),(4,129208120254671),(5,123707273224246),(6,33),(7,10671595665),(8,5030619481231008661753662960197696),(9,166029410197518),(10,15503081495),(11,136352328269855),(12,76171477031510404481728626),(13,942095),(14,8671010159969080557682),(15,9335137998011993661554),(16,9335137998011188256882),(17,53337788649276247780024124473459605533),(18,41210956511946398023540690355672449139),(19,500916249596007452945182747851300016693282),(20,34458297014635613919461382),(21,9150643533478849101855),(22,1139523969047036075),(23,8671005666266667958295),(24,2064499),(25,12214747190),(26,15503376498),(28,129206509060210),(29,1058472916629209118),(31,337598494008026258386895828766678306783263),(32,9335137993613074735218),(33,465521978768795551508016021619),(34,12483534963),(35,132505043869831),(36,1932097572630626336),(37,8523413689378851078278),(38,909829389914701962),(39,71032915230450759841873951),(41,560805281397808215825753889614347641307168),(42,9335133469124001595504),(43,10067263559),(44,16980517037),(47,1085497266796888209),(48,5132006739315726509792049848844320),(51,8265006138415385100321),(52,4685536234389827135951622015025174),(53,112160454918258),(54,136905573703833),(55,1058470171139063982),(56,5132046387853657086424889095020576),(57,2039994),(58,119310904819827),(59,12987070831176561827872),(60,129206643695786),(61,1058472916696588402),(62,9335174030111171772494),(63,8276094665860160089348510792810521),(64,3925101312742167678799194081404364583195639833),(65,76473708761182569862742131),(66,12886425631),(67,139104932503705),(68,105563720712225),(69,2398324453952106733582),(70,123709622444146),(71,76473450479741741812555834),(72,15100780689),(74,5132063720829809803322129229414514),(75,247603725516224686323537100806),(77,139104396075215),(80,10551893424771143294983),(82,76473229073763668092993694),(83,127008694198386),(84,626472622171607642004948205724),(85,76473708734158776363597939),(86,1917043),(88,119309226369078),(89,15772426354),(90,15772278898),(91,9335174030110902853747),(92,1695927),(94,1425454),(95,1139547611365736648),(96,138549068783646),(97,1072086299564922611997035716622),(98,127243907144476693860114454),(99,9335137998015349514355),(100,15772352626),(101,8855364999164914704442),(102,127247965455200005283831830),(103,13490135175),(104,792358098593123057195991621664),(105,139101979623539),(106,9187455943089884610584),(108,84566322326388543257114325661221930566318699504058378),(109,626470506329931758939854454898),(110,11142914320168420458531),(111,626431815870022059521850212366),(112,164715609380843959240510490288905569746976),(113,128653397639282),(114,1035883995830878224),(115,4685798705788854133903366574833695),(116,131953945624688),(117,1139547610359119986),(118,2821381867769768285201828621824797949308256370),(120,864775251229229120),(121,116562125267079),(123,138550948642846),(124,34456525915544701768908806),(125,76473708761182573487079632),(126,15771517017),(127,1139547608614109365),(128,106394142609274497300815904),(129,15975173134247602159645),(131,15503917263),(132,16107331696),(133,118761349914771),(134,139102315454652),(135,129208119640178),(142,15167807602),(144,124257297678450),(146,139104932765884),(153,9150666050926625734753),(156,139104060350578),(161,1823976541990764550),(164,129208119517298),(168,1695883),(171,945858186933665938),(172,11806461178467179749408),(174,123709018022039),(176,1135012671697158205),(177,15100739608),(183,569514684466311547505743290383),(184,1896081971361808440),(190,19647110820264355939172366),(191,10994750418568285085706),(193,17530678889124769464139782),(202,128658028576950),(204,23878683261842329021177881),(206,15772278918),(213,7674777888649368551563),(215,139104932561010),(217,124257028956274),(218,20106906193156853304402915175497547814),(220,129207784562827),(221,136902687924377),(225,1139543212648308937),(231,55501962298995931146417939957531533322),(235,118760947261575),(241,10201333784),(247,11807055747626572316704),(248,76473708630562239562473587),(252,1841990940500246534),(253,1058472918508814450),(254,16711360659),(262,886440028391846142643997720614),(271,15168061554),(275,132506319429747),(279,8296297847301297351307029624668192),(281,1747451636638908488),(282,8301904116411758010391),(284,139103925911734),(285,1837523629186318408),(287,1013393482733314071),(290,247723820377620494),(293,94018043199622),(295,124804368777350),(298,92918531571846),(300,99515601338502),(301,15975389310328519385120),(304,194621209395299),(310,132506252370124),(311,10847144912192706764806),(313,139104932602037),(314,15503843417),(315,9335174024610526486642),(316,106115086336030),(317,1121524415823773900),(318,279794095989347741577211330592),(320,14351814606019314769930),(321,1035927981531660455),(323,1058470171139063967),(328,7600878300365559554063),(330,247605841542286926641138581510),(334,8782530966035846037480816169443342),(338,1022662088029581465168818470943),(339,8782530970267713599941270992846879),(344,12322780866295170981919),(346,279807093454649707523289243680),(347,10994736881380184383498),(348,129207180607641),(352,1058456975187476648),(357,9335137998015013798062),(363,63472774930821286742712334),(365,139102516559986),(367,136904701501644),(368,9150643533480996757656),(374,41210936217157393979016444960349552672),(376,9060630617),(379,1085497818096500936),(403,136905372786895),(407,76473745650164370754699433),(413,61057616682885269330567226),(421,11289920815357093109778),(425,8892199937224012447774),(430,819754100241612915),(439,139103993340121),(441,14094409915),(446,7416487435122425118868),(448,7969808679346279465096),(452,76473745627647470988599449),(453,11437274089914821189654),(466,138554170146880),(484,9335174016365330169934),(495,8855365002463449587776),(496,1728626),(502,9597673586),(504,130568453148416927244681254),(505,1751976678219415627),(511,34155991763778153507848224),(518,1745050),(530,1085496717980688557),(595,129208120270962),(596,59822521789457141373682874577469112358),(598,61146921975065661993044060364001869858),(601,1117027411990839411),(606,15705194635),(610,1121523865665241272),(612,842271545871089778),(623,911196410293036462894704099358),(630,134705409581170),(631,4612122915974116999197),(634,1008911880251703329),(649,139104933027954),(661,11806632341641634447392),(662,1117015867454496920),(668,1139547611097399503),(669,8855301933373747224606),(670,13557252210),(671,15436898419),(678,9335137963375833579550),(685,8855365002462174257199),(689,9187564045424196706418),(691,1139543212648112304),(692,139104932954226),(698,1116992773347090489),(701,9298276030116109803634),(730,1139535512979595432),(735,136903761952921),(736,9150449853955188408377),(737,9150449851754554531870),(738,279803768244540444497489870862),(739,7084369466306188484638),(746,9150296712868308394014),(751,139103389261938),(761,138553901662310),(763,2271889873847502041422045460684834),(765,15705358563),(767,139104932798578),(769,871577493332486215196691660830),(770,111063224967282),(771,9150666030035837517881),(776,9335169523211465982067),(780,75264524664630714949877934),(783,8855148803290908991518),(789,102265185525790),(791,1139547061341495411),(800,1040442028130115750),(813,138550948528144),(816,7969939282636095701022),(821,139103993176251),(828,15168086130),(835,9298240006262598221958),(844,9335174030106943537182),(846,8855364983772758269967),(850,9335169526511544508531),(854,16376414322),(859,9335169523759611019379),(865,581900130225930512271197724686),(868,1261682),(869,9335174026812368273522),(871,12550561906),(873,136903292166328),(878,16912957555),(881,123157785501792),(882,299615645461855750389538013198),(886,626472622171607639805522198643),(891,69518842685763405895426071),(910,1654898),(915,102266796138550),(923,14315123789751604543522),(924,2312442300355490579888528234397714),(927,15089887040847405711394),(928,3449143),(929,13758840947),(930,3514655),(939,1139543212111134835),(940,1292558934397468686),(942,3383583),(947,3547423),(949,14647165183078376472610),(952,1783493629810917434),(954,3186983),(955,1916979),(956,3186987),(960,827014072463315075702471385119),(962,3481903),(964,34155991687194967395319822),(965,3186995),(967,8265118726203019632697),(970,4685796223563058870448514441199730),(973,3547447),(975,14496743538),(982,3547457),(984,1072087206259336866963938205728),(985,1837536825339363386),(988,139103322185843),(990,3252579),(993,950359589014364275),(996,13577312604387052888081),(998,3481935),(1002,711649014735487006),(1004,1121522765348323442),(1005,13577312604387119996975),(1007,1035908187906162790),(1009,1139540460714762354),(1010,1080944184179867760),(1012,3383655),(1017,16624574865262352122691598),(1042,7969939295831846011032),(1044,139101979762803),(1046,3383631),(1061,933915),(1083,132505379938449),(1089,116562327077014),(1097,1008911880251637793),(1118,864771402066083904),(1120,24181431311140196295327758),(1127,9298194926832661831741),(1131,123617277192009961460531234),(1133,2039991),(1135,1135006073687965820),(1140,34155991687204313848209440),(1141,139104932954293),(1147,8523413689381267292328),(1194,299605367821352953635194265625),(1228,1080969473349263407),(1234,9150512907648506642489),(1236,9150621011627119288416),(1238,86441110935733452277014553),(1241,3449209),(1242,113262180851790),(1246,139102785249468),(1247,14564294809),(1248,3383599),(1254,279803768576604364068803043350),(1255,711654509541597217),(1266,116562259992721),(1269,11142297321521979711530),(1271,11806425149669892284448),(1272,14206428078128464511811598),(1275,127008089776263),(1283,14508844018487257410519054),(1284,10551974489564368805902),(1285,1085496716772851885),(1286,76473265818621481326051484),(1287,1139543212648366288),(1292,1139543212648317130),(1293,19647258394216945615552526),(1295,12952387614),(1296,3514721),(1298,24181431311148993462222862),(1302,127007553347786),(1303,15100805273),(1307,34154552733070276633559054),(1309,3383607),(1311,279794095952431733781381193750),(1312,19647073926779507122053142),(1314,195611453197918226425913270294),(1318,9150593972441799458873),(1325,19647258394225192422604814),(1335,13208413754460270542886),(1336,19647110820264355939139598),(1338,14508844000472858901004302),(1343,3481969),(1349,11806208971939372072977),(1354,7084382987553988771984),(1356,945868085222645910),(1357,14161641672),(1364,13872496542762679066649),(1365,19647258394225192691040270),(1367,1116976274834137143),(1371,132505379938511),(1373,13208332681418425950255),(1376,129206509420686),(1379,1139543212648317098),(1385,1121498023584948377),(1387,16980476085),(1388,16980082797),(1397,1116998270905163831),(1401,3449191),(1404,2398324453952576544793),(1408,1035943376841785478),(1410,15101272268),(1412,115462613680263),(1415,136904298930380),(1417,123709554942107),(1427,15772262554),(1428,112163474841735),(1429,1121528814205984976),(1430,129206576603334),(1432,136905573990569),(1434,131955556220987),(1438,127007620407462),(1442,16926990841650492131688462),(1443,11806479192865420607517),(1444,123709018054801),(1455,127007687565462),(1456,139103993348301),(1457,8855364996965891448886),(1463,12987052816778052313120),(1473,113813011087441),(1475,115462614106247),(1485,279798327561762288056119066655),(1497,15772303565),(1498,14094033031),(1502,14496743495),(1507,1504311682318065678),(1508,96718234826095207838384153),(1518,819754099772031030),(1519,139102516641946),(1522,837756402579759239),(1525,15772278938),(1529,1139547610761756872),(1533,16175079584),(1538,139104396075189),(1544,139104060186781),(1567,1116998272919207993),(1579,1121523315305160857),(1584,15772115083),(1591,14093443095),(1594,116561924006023),(1599,1261643),(1605,16711885004),(1620,11806479192865622065184),(1623,139103993028781),(1624,139104932552885),(1626,9335174030111171870889),(1630,118760544723082),(1635,1116991675178483832),(1637,127558852821199),(1648,6715326496793754263686),(1663,67707557569739948162424879),(1666,127008761307302),(1667,127007821758663),(1669,129207784562858),(1670,8855274904080005603375),(1671,129206173147179),(1672,11031603344631304355874),(1678,8486511180284925698087),(1682,711647911263723535),(1683,927828394320977935),(1690,12322934001327489499150),(1692,7600923336362504347663),(1695,810742502202261534),(1696,864790096045736000),(1699,1589895470011703334),(1712,7969939295830436675730),(1716,12987016787981905813536),(1718,111225640025577860217970735),(1719,8892141388778314014750),(1721,1121528814205984944),(1728,139104932790453),(1734,123709622444235),(1738,13557522589),(1739,136903225057464),(1746,98967590625448),(1747,927840490828922958),(1748,8486430115490425069607),(1751,38219483530618670629929661365341126678),(1752,75264524642109965081100456),(1754,9150620988537844391975),(1757,34154552728566677006180377),(1759,279803768724178316658479456278),(1761,1139539913509134509),(1763,11806425149670160719904),(1766,23878056036510077672480790),(1767,2398328957001978265617),(1772,129207784259723),(1774,123617129618052973334986786),(1783,129206576603271),(1789,132506923409578),(1794,9335137998015349260457),(1803,15100747921),(1809,132506251927697),(1812,14508844018487257410486286),(1820,6775072593529606585026371066912782),(1822,9298086840439994327101),(1828,6715299469142836846608),(1829,1121528812259319953),(1830,10551893420373096783894),(1831,1139547609419391129),(1840,9335137998015349203089),(1841,747778050492341194612722188326),(1866,1080962878159519856),(1869,105565599457344),(1876,128656686399566),(1881,128655343992862),(1882,7600896314764337471503),(1884,16913350842),(1887,138554169868318),(1896,1058457524204880006),(1903,12987016787981637378080),(1922,127007486197841),(1924,138555109621880),(1927,9150593983438795243670),(1939,102264246001680),(1952,11142342363015744405542),(1956,126456320385126),(1959,131953878524016),(1961,136351925076083),(1963,128657894359136),(1965,15772303499),(1972,9298023790046486437952),(1976,138551351525440),(1980,116562125709466),(1985,9298086856938037305359),(1990,7747992842361058353166),(1993,13758849163),(1997,1396198901371297842),(2002,74962256293718157952106630),(2008,534854175943384603354314457224),(2015,279805883864684250897179738129),(2017,279803768724178321057532600345),(2018,1302574),(2020,16926990787607296603275286),(2021,8855364983771751915550),(2025,8486322008206566809616),(2029,8855473083357954695207),(2031,9335174030110903435433),(2034,594269252609454745176567570470),(2035,195611453197918226425913270297),(2038,255039526444008785631066185753),(2039,139104396075196),(2040,1121528814205796521),(2041,4178651795082777512440015679045646),(2044,1499182),(2045,1950076232918056982),(2052,1531950),(2057,1022608598670017849016742961166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2557561 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c01f87431609 0x8e475c403f888e 0x111c09084a70177 0x1b8c01fc073007e) (w 0x121463f82b081df 0x165c2ae8d0681eb 0x4464df81058b26 0x4a4386885b0e86)) (q (w 0x23c79341138246 0x2b436e80cb0a4a 0x8cc1f9804c822b 0x14242ed85d7099a) (w 0x1f5c5b781150bce 0x3ad43b1875d0f9a 0x21ec22480bd1c9a 0x246c49280450e16))) (q (q (w 0x74c07781130e1a 0x3be00a804d936a 0x1c3c0fd80071ead 0x38c0ab4113888e) (w 0xd4253813f026a 0x74c22383e10242 0x249406683bb10b6 0x2f472687610226)) (q (w 0x3bc026803f0892 0xd40fd8ea8806b 0xd60398447009a 0xd401984470e4e) (w 0x93c0254035888e 0x1b743dc86e2807f 0x13c296404b820e 0x12c2f080ad00ea)))) (q (q (q (w 0x12e0398035020e 0x1e7ab870f000d 0x111c09084a7014e 0x39a026c0350096) (w 0x1d61f08b5f02a2 0x29c03a804d1231 0x12c01a84470242 0x77c1f78758806b)) (q (w 0x3401a404b8fe6 0xc4c1878294806b 0x3360808952809b 0xa2026c04d13d5) (w 0x1c344254029848e 0x26fc608887081c7 0xf8438e8bb30cba 0x2f9405a8b0081cf))) (q (q (w 0x4841f0879f01ce 0xd40e984470d92 0x1c34077c1230252 0x36a2089c0070e12) (w 0x13208acfdb0202 0x1a741f7895312a2 0xe64051809f0132 0x1c340e981150096)) (q (w 0x1d8c3c287610e82 0x2d40ec875d0fae 0xa2026c0bd0e1a 0x183c04f8099068a) (w 0x34744d4804b0732 0x134386895f12c6 0x7643b0874115e6 0x195422380e30226))))) (q (q (q (q (w 0xd422480bd000e 0x111c386803300e6 0x190c17b4029801a 0x2c040738be4809b) (w 0xcc09083e10252 0x74c22386c90f3e 0x1c343848123006a 0x12a04cc70d016a)) (q (w 0x74c2f98f8304d6 0x25419b80da8097 0xd422380330096 0x1c05e80730e1a) (w 0x112407180990052 0x1c38680b5000e 0xe5c1b180f8800f 0x12142dc820c8053))) (q (q (w 0xe62025c5990b26 0x174135809f0052 0x1762fd81948053 0x120c11880511f61) (w 0x26fc2b5855d1a1a 0x32c3a182d70f12 0x11400d806f122e 0x248431389190a7e)) (q (w 0x2f41358073124a 0x48c01a891d0892 0x111c47d812910b6 0x1243f74099800e) (w 0x2c24025859b0676 0x3bc1f0879f09b6 0x2f413589211232 0x48c01a891d0892)))) (q (q (q (w 0x111c47d812910b6 0x1b92024c0070132 0x245c0658eb500ae 0x74c09180990092) (w 0x248403989251232 0x23ec22480bd04d6 0xd4003891d088e 0x12e29f806e8093)) (q (w 0xe43f881771ff5 0xe603785f50c1e 0x1e6c0ec802903b9 0x12c01c40298ece) (w 0xe648e80bd04d6 0x15cc273806501b1 0x36fc4e689f10b8a 0xe448b80cb1d6a))) (q (q (w 0x246c0e986550092 0x249449086271232 0x112405e826b00e6 0x1c48e844711f6) (w 0x111c01a805d006a 0x12c05a4039801a 0x1bb2024c0350892 0x1cc29f86dd0892)) (q (w 0xab46fd806a8097 0x76c3b1878505fe 0x112405e826b1d6a 0x4a442d804b1096) (w 0xd448e81d30246 0x12401c844711f6 0x141a54057800e 0x1de43c58399056e)))))) (q (q (q (q (q (w 0xee43b087370e82 0x39344f882cf075e 0x9ac75a8dcd148a 0x15c0258449017a) (w 0x246c0e98049122e 0x23ec01a891d116e 0x1c0398925088e 0x17400686550072)) (q (w 0x28ba003c447006a 0x23ec003823f046a 0x1d0c0524039888e 0x17d403740498dba) (w 0x9ac01487f10c1e 0x74c0248449017a 0x189c22388fb000e 0xe448e8073124a))) (q (q (w 0x216a024c0351242 0x37344aa8d0d1c2e 0x245c22480bd04d6 0x1cc49280390092) (w 0xd4223891d11f6 0x2cc0034035800e 0xd601a870d0073 0x146c4da801b1f19)) (q (w 0x1a942f580a51536 0x74c36e87430386 0xe40398035000e 0x1e22380bb001a) (w 0x3acc01ac62b0169 0x1c7201cc44b000e 0x112c315404989a6 0x15ac085404b800e)))) (q (q (q (w 0x4046a3812080af 0x111c44e862700bb 0x1c453803b1146 0x1ac07588aa80d7) (w 0x1c01d88a304d6 0x1be510810080d7 0x1c44f806b01ed 0xd4c23487e280d7)) (q (w 0x112c003867501b6 0x1c22580f70892 0x1c2258a1f00d6 0x1c025844b1d66) (w 0x1c22382790072 0x2cc003862a8073 0xe422584470176 0xe61278fa4800f))) (q (q (w 0x1162025c2f50505 0xbd454a406b85ea 0x27e17a8db08133 0xb2a052c2f50dd9) (w 0xbd40d540cb85ea 0x36e17a861881b3 0x1e52071c2f511ed 0xbd400e40e785ea)) (q (w 0x9617a8024803b 0x1bfa038c0710179 0x1a05ec63d017e 0x5c01a4007801a) (w 0x3476f4035800e 0x189c37988191442 0x18ac01a889d01fa 0x228c455889f114e))))) (q (q (q (q (w 0xe3400380170b86 0x1c00b862a806b 0x7c6b7805e817f 0x226444f89cf1126) (w 0x1c404a401f8cea 0x26c33a8139003e 0x22ac44c8035017e 0xe340358007002e)) (q (w 0x1c00b80f7000e 0xd629f8286803f 0x7a038c48514dd 0x1c74d4035806a) (w 0x19c011852a8137 0x248448b804510f6 0xed4003891b1232 0x7c32a870d0136))) (q (q (w 0xd67a980350e26 0x14fc01a80a51f89 0x3f1400f4035803e 0x1704070891280cf) (w 0x24943138007071a 0xd405a409b84d6 0x189c135805c814b 0x24c449689351256)) (q (w 0x9f202ec38d000e 0x9ac04d89eb07de 0x27bc3d289c1062e 0x1eac51080cd0137) (w 0x19c052803513de 0x222408187f0817f 0x173c24281891576 0x4840a385990bea)))) (q (q (q (w 0x1f94490838d166a 0x3364bc83b50212 0x3340cd84e10a79 0x1741da801f017e) (w 0x2fe03380a5006a 0x2fc4af809b12c5 0x29401a805d076a 0x40202ec00d00ce)) (q (w 0x256c49287b10fc2 0x24e44c5831712fa 0x1744b3800d000e 0x17601a80a500ce) (w 0x2541f0887701f5 0x2d4033c6750272 0x3dc201ac05d006a 0x2aea02ec035000e))) (q (q (w 0x28ec3f4839718de 0x3c32d409b84d6 0x1e940ac8a8b02c2 0x4841f085f50136) (w 0x1b741da838d000e 0xd400f85f31f8a 0xd4784800d00ba 0x20cc30f8fbe801f)) (q (w 0x18420788730122 0x2ca00fc8a70c4e 0x1c00b800f0c56 0x17610d8bfa806b) (w 0x2ca030cfc50069 0xfc2048c0071d36 0x29631389ef0f5a 0xed413580b31e9e))))))) (q (q (q (q (q (q (w 0x3d2405940918122 0x18600780610122 0x1c030805d0151 0x2ca01ac035001e) (w 0x3400780350dba 0x3c7a980b2806b 0xcbc6a0400f806a 0x186003806a806b)) (q (w 0x1a8a007c073001d 0x13643b805f009a 0x1c0158fc5112d 0x17a202fc00f0e1a) (w 0x245c13a84db1e0a 0x246c32a89190046 0x1ae3d58a21124a 0x1ac055836f1625))) (q (q (w 0x1b74022870510f6 0x244c2e0892113de 0xac02f862b071a 0x343868007001e) (w 0x31c0478024808b 0x1b7402f8007001e 0x2832012c0450e1a 0x16433a805d180a)) (q (w 0xac44b8025008a 0x1c3436e8007001e 0xac7e2803a804b 0x116012800f000e) (w 0x524087807b01cd 0xac01d8045094e 0x941c6800f000e 0x1c042400f80e6)))) (q (q (q (w 0x16fc05e8700804b 0x11618b868e8057 0x360456b867b161d 0x1b5459e848280bb) (w 0x131459885eb0536 0x225a02fc63f161e 0x12b2035c007010a 0x19bc2b4407b8cde)) (q (w 0x10240d7408f856a 0x16e4083408f811e 0x229c047889c8123 0x2ea047c899113e) (w 0x3f7a007c38d001e 0x36c04f867f1916 0x3c7fc8894813f 0x1cc7e28007002e))) (q (q (w 0x2ee00787268157 0x2e405ec00f0066 0x18603080aa8173 0x1f5c08040bf9ff2) (w 0x1ae386806a819b 0x1c44c88db002d 0xbc41ff40db80c2 0x148c45581330c4e)) (q (w 0x228c45380b9113a 0x32a403787aa81c3 0xc5c070808f115a 0x2274453889f0076) (w 0x18406d8085112e 0x2e400380bf00d6 0x1840128eb280c3 0x9422a80ba804b))))) (q (q (q (q (w 0x1154007803280c3 0x96a012c061004a 0x137c06f880907d6 0x7c2ea8e171a4e) (w 0x229c0608627062e 0x228c44b8899113a 0x9400380171156 0x115403980ab0172)) (q (w 0xec759401f817a 0x1c00b80258c56 0x1cc00f80bd08aa 0x1863128044803f) (w 0x10200fc00d003d 0x3dc75980cb0042 0x225400f8ff90c56 0x3e0038017001e))) (q (q (w 0x7c31580951d65 0x225c05c8709115a 0x3aca010c007002e 0x3c010862b0166) (w 0x5c0128007002e 0x2a4759400f800e 0x5c007801f01ee 0x1c00b8025000e)) (q (w 0x1dc03f400780e6 0x1c22a80bc801f 0x1a00bc3e7000f 0x4024003401f888a) (w 0x9607480068043 0x1a020c429000d 0xb14003406b857a 0x1ce264800680df)))) (q (q (q (w 0x1a03bc1a1000d 0x64c003407f833e 0x23e2038006810b 0xada04ac42f000d) (w 0x113400340a9802e 0x2e622880068157 0x1a05dc403000d 0xfdc00340bd880a)) (q (w 0x3061fc8006817f 0x1a065c3fb000d 0x100400340db885a 0x386630800681bf) (w 0x1eca073c0170ee1 0x19ac00340e9802e 0x3de302800681df 0x1a07cccaf000d))) (q (q (w 0x1b3c00340fb9962 0x40e00b818281fb 0x1a085cf93000d 0xdcc00341139b2a) (w 0x45e2da8006822b 0x1ce208ccdc3000d 0x1094003411b802e 0x4861c48006823f)) (q (w 0x1a097c01702fd 0x9dc00341319052 0x15602a80068267 0xa2003c043000d) (w 0xb40894017802e 0x15ec00c4029812a 0x661f081b30cf2 0x62016c10d1105)))))) (q (q (q (q (q (w 0x174200cc3e1097a 0x1074231404383e2 0x23f400588791222 0x48c2d8879e812b) (w 0x25e0508096821b 0x242c49a81591315 0x2f7c25987288143 0x27ac0b741358182)) (q (w 0x4de18b8f4105f6 0x29ba09ac1350061 0x217457989bf177a 0x398c09181290f06) (w 0x23f469c826b13e2 0x8444c89311272 0x23c3e185ce8273 0x1e946e3813b8812))) (q (q (w 0x14fc68581371382 0x2aac4048026827b 0x240414882a71736 0x22cc4828907121e) (w 0x342c32a8713027a 0x6d209ec3170a7e 0x225445585c704d6 0x4e418b813d1146)) (q (w 0x8400f8d0b01a6 0x28209ec53f026a 0x1c4e084090f4a 0x3f6c084869d05fe) (w 0x8400f8d0b027a 0x1b92050c53f026a 0x165c49684850a46 0x21740918e17137e)))) (q (q (q (w 0x23f41358fe7148a 0x18c460413d8042 0x3b446a0406580ca 0x2ca44df80570cda) (w 0x1b94047848501b6 0x24b416b85230f86 0x3f9409e8c3f1c2e 0x34e4495826b0c4e)) (q (w 0x2264498893911fa 0x8400f8d0b01a6 0x1f2209fc53f026a 0x8c3be80e5025e) (w 0x40c53f896b0286 0x9ac134812d00c6 0x29c40be87a91b52 0x1c4c1da89ef146e))) (q (q (w 0x8418b808b0486 0x39609d8a5a8047 0x342c32a80231b6a 0x6c01083170a7e) (w 0x40e09f80a1026a 0x146c5b185eb1205 0xa7431388090d26 0x241c058890f0522)) (q (w 0x4d46858103120a 0xc5c05082430a7e 0x292050c021027e 0x225445585c704d6) (w 0x7c09f80a11146 0x75c76840a18042 0x21ac02a866d137e 0x24d44ab8199000e))))) (q (q (q (q (w 0x229c4858fdb0212 0x14fc0698d0b0142 0x2b409a801f0042 0x2b2050c031001a) (w 0x2b4c19740a597d6 0x27c4094885d0207 0x1ac6a080a51a72 0x2b459380a1055a)) (q (w 0x23f4498826b1132 0x3502096c021003e 0x1c24180db0376 0x4a442e81fd081a) (w 0x4d647e80ad164e 0xcfc04780db0069 0x1d841d487410732 0x24ac09a8e4d148a))) (q (q (w 0x23f4135812d1a16 0x14fc01088991262 0x2b459380a1003e 0x36e1d4832e806b) (w 0x4b64e087a513de 0x8418b8b2713d6 0x5e40bd8096826b 0x2aac50383ab0832)) (q (w 0x28c5cd88850e8a 0x4dc4a980290f0e 0x4d4464896b014a 0xab40358da50516) (w 0xd418b80ad0142 0x15ac01640298042 0x48c2048bdf000e 0x1e0108a7514b6)))) (q (q (q (w 0x1c05180d50791 0xc5c0568b271b76 0x37643ef40078042 0x10340fe8483019e) (w 0x219c0568b270a7e 0x36a413580a30116 0x14fc0148d0b000e 0xc5c05680a1003e)) (q (w 0x2e6a003c021006a 0x2f74052890101b6 0x2c9c05082ad00d6 0x1c0108035015a) (w 0xb608c8bdc8053 0x2f7c24187010c92 0x2e6c55583a90812 0x24040108317164e))) (q (q (w 0x73c28540979a16 0xa942cb87c7090a 0x5f43d2812300c6 0xea418b89ef14e2) (w 0x18e4598021065e 0xa9c3e88097005a 0xa468589010522 0x1c45989050162)) (q (w 0x2c9c38580a10a7e 0x8401a8317015a 0x27ac0968d3e800f 0x2c9c05082ad00d6) (w 0x228c01a8317015a 0xa60108007112a 0xb6010831701c9 0x25e16a8d11025d)))))))) (q (q (q (q (q (q (q (w 0x9ac014801b0059 0xd400388a3112a 0x40c43540078042 0x3a545f589570332) (w 0x242c45380a100d6 0x2c9c00f89351fb6 0x2cc2014c0070042 0x199c43587230b7e)) (q (w 0x23c4ab80550332 0x4241ae80291a16 0x229c050853f164e 0x24d40108fdb1216) (w 0xc4056801f000e 0x30435b4007801a 0xa629f8ac70cea 0x237c4ae8e4b1099))) (q (q (w 0xd600f88fc805b 0x15605680290061 0x159c28d830b1449 0xab46d28ff1099a) (w 0x19d403e8a1917e6 0xc408f8021158e 0xb2035c0ad044e 0x1ac051809300fa)) (q (w 0x1c14113802100aa 0xb629f80ad023e 0xb445686990051 0x1c056811f0e0a) (w 0x189409040078a7e 0x24c2014c04510ce 0x2024014402d803e 0x24c433780c30116)))) (q (q (q (w 0x25ac010827311d6 0x342c011402992f2 0x1e944e082fb055a 0x7c49883b513de) (w 0x25e4010802912fa 0x28c5f589528053 0x301401440458042 0xb2014c8a3008a)) (q (w 0xa47f78979062e 0xa6010897f0082 0xb60568c050061 0x393c2cb80711271) (w 0x11649a885d137e 0x136c2468b830d85 0xdec1be859680ab 0x1540218041011e))) (q (q (w 0x3fc4c5886f137e 0x11423283a9076a 0x2bcc3d2840d0906 0x1e0c4e081230252) (w 0x2c9c17e8a75003e 0x2b4010826b0062 0x182021c53f0036 0x214447581210cde)) (q (w 0x226451b8bc90b86 0x27043d287ff003e 0x229c010826b05fa 0xb402188ad0036) (w 0x2b438587050052 0x2cb2021c53f000e 0x24b2022c9e51ef2 0x2bac0328e1707be))))) (q (q (q (q (w 0x24ac09c813d0152 0x1dec07d893917d6 0x24bc189830f0ed6 0x2c9c1b089351176) (w 0x156010801f1332 0x255c0cc806d10d5 0x9ac36b8125008a 0x92a022c0410042)) (q (w 0x18668581b901e6 0x125401e80d70995 0x1441c0805b0fca 0x21ac09182810b6e) (w 0x1844ab8199148a 0x1934303840d0906 0x25bc0848737008a 0xc5c188830d11a2))) (q (q (w 0x974025836100aa 0x2664593802904d6 0x156a014c021003e 0x7c01480a317d6) (w 0x1c2c382802d0062 0x8429f8007015a 0x3fbc29d40298086 0xa44568041003e)) (q (w 0x2b400380210086 0x2b646b640298e0a 0x242c02080fb121e 0xb648280c31012) (w 0xf60108beb0521 0x8400f802d11f9 0xd2021c7051222 0x242c01e8043062e)))) (q (q (q (w 0x241c44a8911180a 0x1c05687050052 0x2b1a003c00d0042 0xd629f8029817a) (w 0xf629f80bd1a15 0xeac20c807b0ccd 0x371c18b82ad0046 0x24c4442813713de)) (q (w 0x29fc32a802112f2 0x1d743d287630f0a 0x163c24282b08047 0x10e0108c8b0792) (w 0x3f2443581231531 0x8449a86070332 0x4f45948aea808b 0x11418b8939117a))) (q (q (w 0x10c2ad82b1090a 0xab433684cd0b96 0x9ac17e82ff1332 0x1e143e680130046) (w 0x2d8400d81db0ec6 0x1fc04281770042 0xa400f803d00ee 0x8e29f80070062)) (q (w 0x4944288b6118e9 0x296c2e183b30812 0x226418b826b146e 0x1f54453801b0042) (w 0x7c03f80770052 0x1c29f80231146 0x18c5ee40238062 0x24040138119121e)))))) (q (q (q (q (q (w 0x1e940698d0b1b8e 0x1d743e88809055a 0xa74503802d02fa 0x1c4c32a853f03b6) (w 0x241c05889051166 0x6c010890b062e 0x225401a801f11fa 0x1c0bb80310046)) (q (w 0x90c06e88ba800f 0x1e00380ac8047 0x283c310851b178d 0x3141cb862504c6) (w 0x18bc35281050246 0x28ec3d38699113a 0x153406887a5105a 0x9e00f889900b2))) (q (q (w 0x301469f8d6f1c09 0x31c44e80271a4a 0x8402c86990b86 0x9e00380ad003e) (w 0xa62cd8b050c05 0x16342e78f5b0cc1 0x48c06286250c42 0x28843d38029020a)) (q (w 0x7c44c89ef0f56 0xbec15680d30042 0x28dc3d282631382 0xc5c2e188ab13de) (w 0x7c44c8027114e 0x22740108007015a 0x3e402f8d3e8053 0x1894809402d80ba)))) (q (q (q (w 0xc5c4f788e90f4a 0xecc0158850806b 0x227c7e580350752 0x227401480ef005a) (w 0x7c44c8027114e 0xa60108007015a 0x29fc17d8d0f0fb5 0xc5c3d287a91382)) (q (w 0x214404885c2805b 0x20cc0168bc91516 0x37bc560851b015e 0xa426d819d093a) (w 0x2b400f88990042 0x6c01388a7000e 0x18bc3528104804f 0x3fbc0208cc68053))) (q (q (w 0x3440f7830b1c0a 0x48c0ee875d0f4a 0xf633a80590052 0x10e270806f0cd1) (w 0x4413681150e55 0x18bc00f802901e2 0x1c01e86750086 0x369a01ec0ad004e)) (q (w 0x349c7f780411cc2 0x1c010803d0146 0xf60568059004e 0x365c24180c100f1) (w 0x1c9404c86d50eae 0x27c6b98b2b016e 0x8402c8675007a 0xf600380ad003e))))) (q (q (q (q (w 0x5c2020cb270221 0x1cbc2cd87610d7e 0x5dc06f89f703b6 0x42c59380d30fca) (w 0x21ac08481110cf6 0x12e0698110808b 0x2e6c29182ad03c6 0x48c0948045006a)) (q (w 0x12c42fb40358042 0xd0c4d980c50de2 0x2d143b083170d52 0xd40ee824514e2) (w 0x12a01ac0210c12 0x29c4156886f0246 0x262c18b8b9b0116 0x12b201ac021006a))) (q (q (w 0x286c02d82d1012e 0x15c09180391c52 0x3bc4df811113ee 0x23644b9829d1012) (w 0xec41d58aaf062e 0x182401a8607076a 0xd6010801f0caa 0x21840bb81230081)) (q (w 0x2694045817d1fe6 0x7c01080350ab6 0x1c0568027007a 0x11f42408610806b) (w 0x48c094885d0222 0x1a2c3c04041803e 0x291406282630c4a 0x1674273823a808b)))) (q (q (q (w 0x36fc4e685c516de 0x2bac6ee8e17125a 0x844cc830f008a 0x24e449a892f1176) (w 0x1d8c3e68761003e 0x1160ee875d0fae 0x414670815d1259 0x127c07a851b0a46)) (q (w 0x1bc43108e390b36 0x2d1406286a90c4a 0x1e143b089b3003e 0x98c0ee87630f9a) (w 0x38a415680d314ea 0x12e00380270042 0x2bac08880e101e1 0x38a415680d30096))) (q (q (w 0x840138041008a 0x24e401e89351256 0x1c056801f006a 0x19f402140358036) (w 0x315c4fb8e950fca 0x1882020c109010e 0x127c01b855d04f6 0x424020814d1ac2)) (q (w 0x78a01bcc8b020a 0xea4168802b00a6 0x27bc6e38bc91c52 0x1d743d28037062e) (w 0x41409181dd048a 0x18240988c8b0792 0xf401380ad003e 0xd400386e70042))))))) (q (q (q (q (q (q (w 0x17c07c8d408057 0xde00f892d00ba 0xb042418cbd0c81 0x163407d80e101f2) (w 0x171416b84cd0aba 0x322c0828123006e 0xac49589350262 0x9c00380ad003e)) (q (w 0xae00d8035007a 0x1c05680ef05bd 0x13c49640358056 0xd4013801f0022) (w 0xac00380ad0012 0x33fc01684648023 0x13c28d8963149a 0x126426d82e1165a))) (q (q (w 0x31c00480110036 0x1c056801f0042 0x2601a802b004e 0x1024380812504f5) (w 0x48c5388a1b0752 0xc5c05880ef020a 0x46010801f11fa 0x27c65a81170e55)) (q (w 0xa44008890b0cea 0x225405880ad0042 0x2c408380070012 0x2a2008c0070012) (w 0x1cdc01c877900b6 0xefc16889f700ae 0x286c714828f0aea 0x4140918dcd14e2)))) (q (q (q (w 0x8418b865501de 0x9bc00080a88037 0xb4439b87750ef2 0x286c714828f077e) (w 0x242a000cdcd14e2 0x241445980b10036 0x2404487801f11fa 0x20c0658fee8037)) (q (w 0x195401080010616 0x409180288003 0x2404148801b0c12 0x241445988950042) (w 0x1c056801f11fa 0x41c0048011121e 0xc400380090162 0x332c14f80e28003))) (q (q (w 0x44c43c40079a0a 0x34d46b485dd099a 0x2004c7e10fa2 0x20411740018156) (w 0x46007830d0622 0x200dc7a50fae 0xe2c4304001801a 0x2e400040279b52)) (q (w 0x2ac36580ea8003 0x436440298002 0x43c08e814c8057 0xf84580402d894e) (w 0xac000802d19c2 0x228c15289528057 0x3a43de82610136 0x841f0803301ce))))) (q (q (q (q (w 0x1e944e080230002 0x524176831713de 0x195400080250056 0x13d40148c3f0e26) (w 0x403340238042 0xb60a4802c8057 0xa401180010056 0x24ac7f689308047)) (q (w 0x36ea014c89911fa 0x2ca015c9ad1b52 0x2172011c0230002 0x28c01340298052) (w 0x1e945388a3b0522 0x8a013c9ef062e 0xecc48040238156 0x4016403190c2))) (q (q (w 0x34740048910805b 0x1eb40518a370dee 0xac480400993de 0x1e943ae800910c2) (w 0x227a004c02713de 0x2884004889d0202 0x8c01489ef0f56 0x9427a8021005a)) (q (w 0x21436440098002 0x24ac42e8fc31ed2 0x8444c892d11fa 0x3472015c001004a) (w 0x39346e6875d019a 0x1e3a01ac0010042 0x48c1f0879f05ae 0x28c18b8001006a)))) (q (q (q (w 0xc400080250042 0x21441d98894806b 0x240158035006f 0x2627a802d0046) (w 0x1f5c167873f001d 0x9ac3ae8daf13e2 0x28241db83ad0252 0x24ec69c89310052)) (q (w 0x24b447e892b10ba 0x13d444c88bb125e 0x25ac008897e8057 0x291468e826b10ce) (w 0x1f5c3d280a314e2 0x244201ace4d0eba 0x241448188590022 0x1e943eb8013006a))) (q (q (w 0x39343b1875d0f0a 0x213a008c0a314e2 0x1b242cd808509de 0x4a443188710f3e) (w 0x401981230002 0x20e2008c0210022 0x841858315009a 0x1fdc55484a88027)) (q (w 0x118446b87190fce 0xc443f8881b0f4a 0xe5c57c80171476 0x36a44a9895d0252) (w 0x230c4a788611202 0x1954000801112a2 0x6a008c6890042 0xd652083971476)))))) (q (q (q (q (q (w 0xcfc04d85f5043d 0x6c51d839307c2 0x22b4450888f0002 0x7e200dc02104d6) (w 0x288417e800f013a 0x11943d287ab1382 0xd4093812b0036 0x225445188ad04d6)) (q (w 0x2284428889d113e 0x3e0108011111e 0x1b4c1568dfb0905 0x219c13583e113e2) (w 0xea400080210766 0x28c2ba80010066 0x2f46fd40118042 0x48c1f086c91106))) (q (q (w 0x1f6401b80010022 0x2400785750062 0xb401584f50002 0x2a2004c0210046) (w 0xe643bd811b000a 0x27c416787410ed6 0x26b41358daf0ec2 0xa41db823f075a)) (q (w 0x24ac42e8d391262 0x226445d892f11fa 0x21e2002c0210002 0x2e488800b168e) (w 0x9ac7e98e23119d 0x11840058a451fb6 0x9c6e7875d0f4a 0x8fc019400b9c9a)))) (q (q (q (w 0x2e00080210016 0x153c2308b491c79 0x156c51d88410f4a 0x8fc57c83971b9e) (w 0x2c43089011b52 0x2400280210046 0x21ca005c655005a 0x1e942a78b471692)) (q (w 0xc5451d88a71066 0x845208397062e 0x228c135802f115a 0x40058851112a) (w 0x2400280210046 0x58a005c655005a 0x16ec2f5400f8766 0x242c72480130a9e))) (q (q (w 0x3c04a8317062a 0x84726875d0f4a 0x15d4000810d0aea 0x1400580310046) (w 0xdc0048655005a 0xb432a80050016 0x16055800d0012 0x1b22004c777147d)) (q (w 0x2e00080030176 0x22002c0b9000a 0x44318903002a 0x2d2004c021001a) (w 0x13b4394400f8002 0x3c00240118002 0x4e05f82da801f 0x560008133035d))))) (q (q (q (q (w 0x6e44c80751259 0x145c07e83ed007d 0x28842f4851b01b2 0x6c4f780090f56) (w 0x12640108007004a 0x2ac61f81070b36 0x29c004c001000a 0x40078005002a)) (q (w 0x17ec28986ac802b 0x8e000800f002a 0x189c2d3881b0de5 0x24c449c8129002e) (w 0x226442e88fd125a 0x40558c3f0042 0x28ec7cd8f0e802f 0x1e9419f803307c2))) (q (q (w 0x8400b89ef0006 0x5e00080ab187e 0xc1f0808d1049 0x17ec2ef8023002e) (w 0x140558025002a 0x1a00ac001001e 0x400280ab0036 0x1cc00140178042)) (q (w 0x373c03a8843008e 0x54401080ab000e 0x41f08b5f0246 0x102400880028037) (w 0x1c00d88ab00d2 0x2ac01983270042 0x41f08b5f0246 0x2adc00989bc8007)))) (q (q (q (w 0xc00b40078002 0x2ac1938c3f001e 0x28b46c68005002a 0x540028107000e) (w 0x42ff85388007 0x3b45da8072800f 0x1c0a883e1043e 0x17ec2ef811d156e)) (q (w 0x1400080150006 0xb7a001c089001e 0x1e00080050092 0x3dc34383e1170d) (w 0x544000800309b6 0x1246454011800a 0x2ac1f0811d1ac2 0xc1d240138002))) (q (q (w 0x4e2fd8012802b 0x4600380050022 0x37bc12c82550581 0x136c2b18a0b01ee) (w 0x44009800102a2 0x5a003c007000a 0x460028001014e 0x547e4817717d5)) (q (w 0x4a4008893104d6 0x8444c885d11fa 0x140558007187e 0x29c00d80088023) (w 0x1c61f8021003a 0x4400080050156 0x1401d8ebe800b 0x62002c0010006))))))))) (q (w 0x14001800f0bf6 0x3400080ab000e 0x322001c01f0172 0x41f082b90002) (w 0xb0006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h97 h107 h109 h110 h114
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2557561 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,Z787,Z1481,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z276,Z3949,Z276,Z276⟩,Z964,(R u98 Z1739 98),Z2794⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1157 95),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z632,Z4158,Z632,Z632⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,Z1528,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z318,Z3973,Z318,Z318⟩,(R u82 Z1007 82),(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4061,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1211,Z2016,(R Z3203 u64 64)⟩,⟨(R u109 Z664 109),(R u95 Z1372 95),Z2239,Z3602⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3906,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 (R u1 Z833 1) 18),Z1548,Z2683⟩,⟨⟨Z348,Z3991,Z348,Z348⟩,Z1064,(R u98 Z1837 98),Z2966⟩,⟨⟨(R u107 Z548 107),Z4087,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1236,Z2047,Z3333⟩,⟨Z705,Z1412,Z2266,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3928,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1629 u31 31) u64 64),Z2736⟩,⟨⟨Z399,Z4017,Z399,Z399⟩,(R u82 Z1107 82),(R u109 Z1898 109),(R Z3015 u114 114)⟩,⟨⟨Z605,Z4136,Z605,Z605⟩,Z1288,(R u107 Z2094 107),Z3463⟩,⟨(R u95 Z753 95),Z1441,Z2435,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,Z791,Z1500,Z2594⟩,⟨⟨Z293,Z3957,Z293,Z293⟩,Z969,(R Z1768 u43 43),Z2859⟩,⟨⟨(R u65 Z449 65),Z4045,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1178 u119 119),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u109 Z648 109),Z4162,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u82 Z1334 82),(R u107 Z2200 107),Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,Z816,Z1533,Z2655⟩,⟨⟨Z330,Z3978,Z330,Z330⟩,(R u82 Z1012 82),(R u34 Z1802 34),(R u61 Z2919 61)⟩,⟨⟨Z518,Z4065,Z518,Z518⟩,Z1218,Z2025,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z677,Z1394,(R u107 Z2250 107),Z3617⟩⟩,⟨⟨⟨Z175,Z3914,Z175,Z175⟩,(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1588 95) 127),Z2693⟩,⟨⟨Z374,Z4005,Z374,Z374⟩,Z1072,(R u98 Z1841 98),Z2992⟩,⟨⟨(R u107 Z557 107),Z4097,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1251,Z2054,Z3352⟩,⟨(R Z719 u110 110),Z1424,Z2275,Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,Z934,(R u95 Z1634 95),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z403,Z4022,Z403,Z403⟩,(R u82 Z1114 82),(R u34 Z1912 34),Z3087⟩,⟨⟨Z611,Z4140,Z611,Z611⟩,(R u18 Z1299 18),(R u109 (R u107 Z2102 107) 109),Z3488⟩,⟨(R u95 Z767 95),(R u61 Z1454 61),(R (R Z2460 u47 47) u64 64),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,Z1504,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z307,Z3962,Z307,Z307⟩,(R u18 Z981 18),Z1779,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z471,Z4049,Z471,Z471⟩,Z1187,(R (R Z2005 u111 111) u119 119),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨(R u109 Z653 109),Z4166,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1355,(R (R u107 Z2218 107) u111 111),Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,Z820,Z1538,Z2670⟩,⟨⟨Z335,Z3982,Z335,Z335⟩,Z1037,(R u34 Z1813 34),Z2948⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,Z1225,Z2039,Z3317⟩,⟨Z681,Z1399,(R u107 Z2255 107),Z3632⟩⟩,⟨⟨⟨Z185,Z3919,Z185,Z185⟩,(R u18 Z890 18),(R u127 (R u95 Z1595 95) 127),(R Z2697 u114 114)⟩,⟨⟨Z383,Z4009,Z383,Z383⟩,(R u18 Z1081 18),(R Z1877 u45 45),Z2998⟩,⟨⟨Z572,Z4106,Z572,Z572⟩,Z1268,Z2058,Z3399⟩,⟨(R Z723 u110 110),Z1430,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3688⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3939,(R u65 Z233 65),(R u65 Z233 65)⟩,Z949,(R Z1658 u128 128),Z2755⟩,⟨⟨(R u1 Z411 1),Z4029,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1121 82),(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z615,Z4147,Z615,Z615⟩,(R u18 Z1306 18),Z2117,Z3495⟩,⟨Z779,(R u61 Z1466 61),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3863,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z805,Z1514,Z2636⟩,⟨⟨Z314,Z3966,Z314,Z314⟩,(R u82 Z997 82),(R u107 Z1789 107),Z2901⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,Z1192,(R (R Z2010 u111 111) u119 119),(R u61 Z3184 61)⟩,⟨Z658,(R (R Z1367 u31 31) u59 59),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z824,Z1542,Z2679⟩,⟨⟨Z344,Z3986,Z344,Z344⟩,Z1053,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,Z1229,Z2043,Z3324⟩,⟨Z699,Z1403,(R u107 Z2259 107),Z3639⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3923,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z903 82),(R u95 Z1600 95),(R u61 Z2709 61)⟩,⟨⟨Z389,Z4013,Z389,Z389⟩,(R u18 Z1088 18),(R u109 Z1887 109),Z3007⟩,⟨⟨Z593,Z4111,Z593,Z593⟩,Z1280,Z2062,Z3445⟩,⟨(R (R Z747 u31 31) u47 47),Z1437,Z2343,Z3760⟩⟩,⟨⟨⟨Z247,Z3944,Z247,Z247⟩,Z960,(R u34 Z1723 34),Z2783⟩,⟨⟨(R u1 Z423 1),Z4033,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1937 98),Z3113⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R u82 Z1319 82),(R u34 Z2135 34),Z3517⟩,⟨Z783,(R u95 Z1475 95),Z2525,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,Z788,(R u95 Z1485 95),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z287,Z3952,Z287,Z287⟩,Z965,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1160 95),Z1958,(R Z3123 u128 128)⟩,⟨⟨(R Z643 u45 45),Z4159,(R Z643 u45 45),(R Z643 u45 45)⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3869,(R u1 Z101 1),(R u1 Z101 1)⟩,Z813,Z1529,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z320,Z3975,Z320,Z320⟩,(R u82 Z1008 82),Z1799,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,Z1212,Z2019,Z3221⟩,⟨Z665,(R u95 Z1379 95),Z2240,Z3613⟩⟩,⟨⟨⟨Z172,Z3909,Z172,Z172⟩,(R u18 (R u1 Z836 1) 18),Z1551,Z2690⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,Z1065,(R u98 Z1838 98),Z2968⟩,⟨⟨(R u107 Z551 107),Z4091,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1239,Z2051,Z3335⟩,⟨Z711,Z1413,Z2267,Z3661⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3931,(R u1 Z211 1),(R u1 Z211 1)⟩,Z917,(R (R Z1630 u31 31) u64 64),Z2745⟩,⟨⟨Z400,Z4018,Z400,Z400⟩,(R u82 Z1108 82),(R Z1901 u97 97),(R Z3016 u114 114)⟩,⟨⟨Z606,Z4137,Z606,Z606⟩,(R u18 Z1290 18),(R u109 Z2096 109),Z3464⟩,⟨(R u95 Z756 95),Z1442,(R (R Z2456 u47 47) u64 64),Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3847,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z792,Z1501,Z2604⟩,⟨⟨(R Z296 u66 66),Z3958,(R Z296 u66 66),(R Z296 u66 66)⟩,Z970,(R Z1770 u43 43),Z2878⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,Z1337,(R u107 Z2205 107),Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,Z1534,Z2656⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,Z1021,(R u34 Z1810 34),(R u61 Z2930 61)⟩,⟨⟨Z520,Z4067,Z520,Z520⟩,Z1222,Z2026,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z678,Z1395,(R u107 Z2252 107),Z3618⟩⟩,⟨⟨⟨Z176,Z3915,Z176,Z176⟩,(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1589 95) 127),(R Z2694 u114 114)⟩,⟨⟨Z377,Z4006,Z377,Z377⟩,Z1074,Z1850,Z2994⟩,⟨⟨(R u107 Z558 107),Z4099,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1260,Z2055,Z3357⟩,⟨(R Z720 u110 110),Z1426,(R u109 Z2320 109),Z3683⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,Z935,(R u95 Z1635 95),(R Z2751 u125 125)⟩,⟨⟨Z404,Z4025,Z404,Z404⟩,(R u82 Z1115 82),(R u34 Z1916 34),Z3091⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,(R u18 Z1302 18),(R u109 (R u107 Z2103 107) 109),Z3489⟩,⟨(R Z772 u111 111),(R u61 Z1456 61),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,Z796,Z1510,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z308,Z3963,Z308,Z308⟩,(R u18 Z982 18),(R u107 Z1780 107),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,Z1189,(R Z2006 u111 111),Z3177⟩,⟨⟨(R u109 Z654 109),Z4167,(R u109 Z654 109),(R u109 Z654 109)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,Z1539,Z2671⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,Z1038,(R u34 Z1814 34),Z2958⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,Z1226,Z2040,Z3318⟩,⟨Z690,Z1400,(R u107 Z2256 107),Z3633⟩⟩,⟨⟨⟨Z186,Z3920,Z186,Z186⟩,(R u18 (R Z900 u2 2) 18),(R u127 (R u95 Z1597 95) 127),(R Z2699 u114 114)⟩,⟨⟨Z384,Z4010,Z384,Z384⟩,(R u18 Z1082 18),(R u109 Z1880 109),Z3001⟩,⟨⟨Z588,Z4108,Z588,Z588⟩,Z1271,Z2059,Z3434⟩,⟨Z724,Z1432,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3745⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,Z950,(R u34 (R u1 Z1663 1) 34),Z2778⟩,⟨⟨(R u1 Z414 1),Z4030,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1126,(R u34 Z1923 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z616,Z4149,Z616,Z616⟩,(R u18 Z1308 18),(R u34 Z2128 34),Z3496⟩,⟨Z780,(R u61 Z1467 61),(R (R Z2486 u111 111) u128 128),Z3794⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z807,Z1515,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z315,Z3967,Z315,Z315⟩,(R u82 Z998 82),(R u107 Z1790 107),Z2904⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,Z1197,Z2011,(R u61 Z3185 61)⟩,⟨(R u109 Z659 109),(R u95 Z1368 95),Z2223,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z826,Z1545,Z2680⟩,⟨⟨Z345,Z3987,Z345,Z345⟩,Z1057,(R u98 Z1828 98),(R Z2963 u125 125)⟩,⟨⟨(R u107 Z545 107),Z4078,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1230,Z2044,Z3325⟩,⟨Z700,Z1404,Z2261,Z3641⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,(R u82 Z906 82),Z1606,(R u61 Z2720 61)⟩,⟨⟨Z391,Z4014,Z391,Z391⟩,(R u18 Z1089 18),(R u109 Z1892 109),Z3010⟩,⟨⟨Z594,Z4112,Z594,Z594⟩,Z1282,Z2063,Z3452⟩,⟨(R (R Z748 u31 31) u47 47),Z1438,Z2344,Z3761⟩⟩,⟨⟨⟨Z249,Z3945,Z249,Z249⟩,Z961,(R u34 (R Z1729 u2 2) 34),Z2787⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z620,Z4155,Z620,Z620⟩,(R u82 Z1322 82),(R u98 Z2145 98),Z3521⟩,⟨Z784,(R u95 Z1476 95),(R (R Z2537 u97 97) u114 114),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,Z789,(R u95 Z1487 95),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,Z966,Z1746,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1166 95),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,(R u82 Z1331 82),(R Z2166 u110 110),Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3871,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,Z1530,Z2647⟩,⟨⟨Z328,Z3976,Z328,Z328⟩,(R u82 Z1009 82),(R u34 Z1800 34),Z2912⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,Z1214,Z2020,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z671,(R u95 Z1384 95),Z2241,Z3614⟩⟩,⟨⟨⟨Z173,Z3912,Z173,Z173⟩,(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1583 95) 127),Z2691⟩,⟨⟨Z362,Z3994,Z362,Z362⟩,Z1069,(R u98 Z1839 98),Z2969⟩,⟨⟨(R u107 Z554 107),Z4093,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1247,Z2052,Z3337⟩,⟨Z714,Z1415,Z2268,Z3665⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3932,(R u1 Z213 1),(R u1 Z213 1)⟩,Z922,(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z401,Z4019,Z401,Z401⟩,(R u82 Z1109 82),Z1905,(R Z3017 u114 114)⟩,⟨⟨Z607,Z4138,Z607,Z607⟩,(R u18 Z1293 18),(R u109 Z2097 109),Z3465⟩,⟨(R u95 Z762 95),Z1446,(R (R Z2458 u47 47) u64 64),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,Z793,Z1502,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z298 u66 66),Z3960,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z971 18),(R u107 Z1777 107),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4047,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u109 Z651 109),Z4164,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1341,(R u107 Z2211 107),Z3559⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,Z1535,Z2664⟩,⟨⟨Z332,Z3980,Z332,Z332⟩,Z1023,(R u34 Z1811 34),Z2946⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,Z1223,Z2028,(R (R Z3228 u110 110) u125 125)⟩,⟨Z679,Z1397,(R u107 Z2253 107),Z3619⟩⟩,⟨⟨⟨Z177,Z3917,Z177,Z177⟩,(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1592 95) 127),(R Z2695 u114 114)⟩,⟨⟨Z378,Z4007,Z378,Z378⟩,Z1076,Z1852,Z2995⟩,⟨⟨Z559,Z4101,Z559,Z559⟩,Z1265,Z2056,Z3395⟩,⟨(R Z721 u110 110),Z1428,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3684⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3937,(R u65 Z231 65),(R u65 Z231 65)⟩,Z940,(R u95 Z1637 95),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z405,Z4026,Z405,Z405⟩,(R u82 Z1119 82),(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,(R u18 Z1303 18),(R u107 Z2106 107),Z3491⟩,⟨Z777,(R u61 Z1457 61),(R (R Z2483 u110 110) u111 111),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,Z797,Z1512,Z2623⟩,⟨⟨Z309,Z3964,Z309,Z309⟩,(R u18 Z983 18),(R u107 Z1781 107),Z2897⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1190,(R (R Z2008 u111 111) u119 119),(R u61 Z3182 61)⟩,⟨Z656,(R (R Z1364 u31 31) u59 59),(R (R u107 Z2220 107) u123 123),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,Z822,Z1540,Z2673⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,Z1046,(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u107 Z542 107),Z4075,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1227,Z2041,Z3319⟩,⟨Z694,Z1401,(R u107 Z2257 107),Z3635⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3921,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z901 82),(R u127 (R u95 Z1598 95) 127),Z2700⟩,⟨⟨Z385,Z4011,Z385,Z385⟩,(R u18 Z1083 18),Z1881,Z3003⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,Z1274,Z2060,Z3437⟩,⟨Z729,Z1433,Z2341,Z3756⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,Z952,(R u34 (R u1 Z1666 1) 34),Z2781⟩,⟨⟨(R u1 Z417 1),Z4031,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u34 Z1924 34),Z3111⟩,⟨⟨Z617,Z4151,Z617,Z617⟩,Z1311,(R u34 Z2132 34),Z3498⟩,⟨Z781,(R Z1468 u31 31),Z2488,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3865,(R u1 Z89 1),(R u1 Z89 1)⟩,Z808,Z1516,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z316,Z3969,Z316,Z316⟩,(R u82 Z999 82),Z1791,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z504,Z4059,Z504,Z504⟩,Z1200,Z2013,(R u61 Z3187 61)⟩,⟨(R u109 Z660 109),Z1369,Z2235,Z3582⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,Z827,Z1546,Z2681⟩,⟨⟨Z346,Z3988,Z346,Z346⟩,Z1058,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1231,Z2045,Z3327⟩,⟨Z702,Z1406,Z2262,Z3642⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3925,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z907 82),Z1617,Z2732⟩,⟨⟨Z395,Z4015,Z395,Z395⟩,(R u18 Z1094 18),(R u109 Z1893 109),(R Z3012 u114 114)⟩,⟨⟨Z598,Z4113,Z598,Z598⟩,Z1285,(R u109 (R u107 Z2091 107) 109),Z3460⟩,⟨(R (R Z749 u31 31) u47 47),Z1439,Z2345,Z3762⟩⟩,⟨⟨⟨Z261,Z3946,Z261,Z261⟩,Z962,(R u98 Z1735 98),Z2788⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z621,Z4156,Z621,Z621⟩,(R u82 Z1323 82),(R u98 Z2151 98),Z3524⟩,⟨Z785,Z1478,(R (R Z2538 u97 97) u114 114),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R u1 Z14 1),(R u1 Z14 1)⟩,Z790,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z289,Z3956,Z289,Z289⟩,Z967,Z1752,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1169 95),(R Z1980 u47 47),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z646,Z4161,Z646,Z646⟩,(R u82 Z1332 82),(R u107 Z2198 107),Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3872,(R u1 Z104 1),(R u1 Z104 1)⟩,Z815,Z1532,Z2652⟩,⟨⟨Z329,Z3977,Z329,Z329⟩,(R u82 Z1011 82),(R u34 Z1801 34),(R u61 Z2917 61)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,Z1215,Z2021,(R (R Z3225 u125 125) u128 128)⟩,⟨Z676,(R Z1391 u123 123),Z2242,Z3616⟩⟩,⟨⟨⟨Z174,Z3913,Z174,Z174⟩,(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1586 95) 127),Z2692⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,Z1070,(R u98 Z1840 98),Z2990⟩,⟨⟨(R u107 Z556 107),Z4095,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1248,Z2053,Z3339⟩,⟨Z718,Z1423,Z2269,Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3934,(R u65 Z225 65),(R u65 Z225 65)⟩,Z926,(R u95 Z1633 95),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z402,Z4020,Z402,Z402⟩,(R u82 Z1113 82),(R u34 Z1910 34),Z3071⟩,⟨⟨Z608,Z4139,Z608,Z608⟩,(R u18 Z1297 18),Z2100,Z3467⟩,⟨(R u95 Z764 95),Z1447,(R (R Z2459 u47 47) u64 64),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,Z1503,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3961,Z300,Z300⟩,(R u18 Z972 18),Z1778,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1186,Z1985,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,Z1349,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,Z1536,Z2665⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,Z1025,(R u34 Z1812 34),Z2947⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1224,Z2031,(R (R Z3229 u110 110) u128 128)⟩,⟨Z680,Z1398,(R u107 Z2254 107),Z3620⟩⟩,⟨⟨⟨Z184,Z3918,Z184,Z184⟩,(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1594 95) 127),(R Z2696 u114 114)⟩,⟨⟨Z382,Z4008,Z382,Z382⟩,(R u18 Z1077 18),Z1856,Z2997⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,Z1267,Z2057,Z3397⟩,⟨(R Z722 u110 110),Z1429,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3686⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3938,(R u65 Z232 65),(R u65 Z232 65)⟩,Z941,(R u95 Z1640 95),Z2753⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R u82 Z1120 82),(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z614,Z4145,Z614,Z614⟩,(R u18 Z1305 18),(R u109 Z2109 109),Z3493⟩,⟨Z778,(R u61 Z1465 61),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1513,Z2624⟩,⟨⟨Z310,Z3965,Z310,Z310⟩,(R u18 Z985 18),Z1782,Z2898⟩,⟨⟨Z489,Z4053,Z489,Z489⟩,Z1191,(R (R Z2009 u111 111) u119 119),(R u61 Z3183 61)⟩,⟨(R u109 Z657 109),(R (R Z1366 u31 31) u59 59),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,Z823,Z1541,Z2678⟩,⟨⟨Z342,Z3985,Z342,Z342⟩,Z1048,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,Z1228,Z2042,Z3321⟩,⟨Z695,Z1402,(R u107 Z2258 107),Z3637⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3922,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z902 82),(R u127 (R u95 Z1599 95) 127),(R u61 Z2708 61)⟩,⟨⟨Z388,Z4012,Z388,Z388⟩,(R u18 Z1087 18),(R u109 Z1886 109),Z3004⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,Z1277,Z2061,Z3439⟩,⟨(R Z745 u31 31),Z1436,Z2342,Z3758⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,Z953,(R u34 (R u1 Z1669 1) 34),Z2782⟩,⟨⟨(R u1 Z420 1),Z4032,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1135,(R u98 Z1932 98),Z3112⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u82 Z1316 82),(R u34 Z2134 34),Z3500⟩,⟨Z782,(R u95 Z1474 95),Z2513,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,Z810,Z1525,(R Z2644 u123 123)⟩,⟨⟨Z317,Z3972,Z317,Z317⟩,(R u82 Z1000 82),(R u107 Z1792 107),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4060,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1202,Z2014,Z3195⟩,⟨(R u109 Z663 109),Z1370,Z2236,Z3589⟩⟩,⟨⟨⟨Z146,Z3904,Z146,Z146⟩,Z828,Z1547,Z2682⟩,⟨⟨Z347,Z3989,Z347,Z347⟩,Z1059,(R u98 Z1836 98),Z2965⟩,⟨⟨(R u107 Z547 107),Z4085,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1235,Z2046,Z3328⟩,⟨Z703,Z1407,Z2265,Z3644⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3926,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z910 82),(R (R Z1628 u31 31) u64 64),Z2733⟩,⟨⟨Z398,Z4016,Z398,Z398⟩,(R u82 Z1103 82),Z1894,(R Z3013 u114 114)⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1287,(R u107 Z2093 107),Z3462⟩,⟨(R (R Z750 u31 31) u47 47),Z1440,(R Z2354 u45 45),Z3763⟩⟩,⟨⟨⟨Z275,Z3947,Z275,Z275⟩,Z963,(R u98 Z1736 98),Z2793⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z630,Z4157,Z630,Z630⟩,(R u82 Z1325 82),(R u98 Z2152 98),Z3525⟩,⟨Z786,Z1479,(R (R Z2539 u97 97) u114 114),Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
