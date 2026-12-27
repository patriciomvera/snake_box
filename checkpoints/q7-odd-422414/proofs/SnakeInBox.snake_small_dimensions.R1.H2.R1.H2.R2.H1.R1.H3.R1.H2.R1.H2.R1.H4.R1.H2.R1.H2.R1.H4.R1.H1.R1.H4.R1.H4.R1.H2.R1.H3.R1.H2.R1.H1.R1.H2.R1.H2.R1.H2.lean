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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667712540696) (lf 90119) (lf 90119)) (lf 7084274890716363292816) (lf 139100905906333) (lf 136904835915945)) (node (node (lf 112711552868493) (lf 16241680498) (lf 112711552868493) (lf 112711552868493)) (lf 90068884478223274941366282) (lf 15638012041) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 132506252353681) (lf 3482023)) (node (lf 6862900449933387776138) (lf 31339772715033) (lf 1843405) (lf 3440975))) (node (node (node (lf 4764852231) (lf 100066027552796) (lf 4764852231) (lf 4764852231)) (lf 1482915) (lf 1441187618913452080) (lf 130307900334283)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 7315234859) (lf 5436448781) (lf 136905641074869)) (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (lf 133603213631667) (lf 5973385237) (lf 3490079)) (node (lf 1288047087694594070) (lf 136901614280857) (lf 1843297) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 102265185058846) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 1745097) (lf 132507057873069)) (node (node (lf 97316511015053) (lf 113262180548666) (lf 97316511015053) (lf 97316511015053)) (lf 26941189316623) (lf 113813078204559) (lf 136905574121656)) (node (lf 84122774184073) (lf 12416622771) (lf 118761350283414) (lf 3457327)) (node (lf 18144022437905) (lf 12685107371) (lf 860261) (lf 3252619))) (node (node (node (lf 11476770955) (lf 12482723875) (lf 11476770955) (lf 11476770955)) (lf 7046897705) (lf 15503777927) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 133053792796736) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 62128917192721) (lf 68727329366077)) (node (lf 17044376608779) (lf 1396146124410372118) (lf 16711885001) (lf 3408193)) (node (lf 88521357631641) (lf 68723839311901) (lf 127008761233574) (lf 10939924496)))) (node (node (node (node (lf 548883) (lf 10201096216) (lf 548883) (lf 548883)) (lf 352291) (lf 1581239) (lf 136904835670185)) (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 129205167038635) (lf 12175328511995280900106) (lf 68727597867123)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 8855446076609906933904) (lf 3211529)) (node (lf 10478020867438799962124) (lf 66524816023605) (lf 1745053) (lf 3318163))) (node (node (node (lf 10134560903) (lf 113260167282716) (lf 10134560903) (lf 10134560903)) (lf 98967590600866) (lf 12953559225) (lf 129758144512202)) (node (node (lf 113810124955787) (lf 12214362166) (lf 113810124955787) (lf 113810124955787)) (lf 7315365933) (lf 13758980237) (lf 1135043461982617780)) (node (node (lf 12282175639) (lf 138553901154406) (lf 12282175639) (lf 12282175639)) (lf 8929043885775664726162) (lf 14295916693) (lf 3227941)) (node (lf 88521357615255) (lf 136901614182553) (lf 193520556703776) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298439) (lf 56630151012359) (lf 139104396091565)) (node (node (lf 114909770817679) (lf 128655343566906) (lf 114909770817679) (lf 114909770817679)) (lf 1360112928808026126) (lf 114363102445710) (lf 1121530463204868280)) (node (lf 101715094446217) (lf 12685090997) (lf 66526963769429) (lf 3277107)) (node (lf 53328528793617) (lf 12550758555) (lf 57731273252903) (lf 3539321))) (node (node (node (lf 13624270987) (lf 548899) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 5973352521) (lf 132506789224625)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 123709085573321) (lf 16980549821)) (node (lf 87421711769739) (lf 12416639143) (lf 123709622493337) (lf 3522881)) (node (lf 123705863954577) (lf 139101174472891) (lf 62129454243881) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 1532079) (lf 1117020816129196200)) (node (node (lf 43432789794827) (lf 11677491246) (lf 43432789794827) (lf 43432789794827)) (lf 129205167022219) (lf 15772278987) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 136354475212896) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 14295916691) (lf 3522841)) (node (lf 103914654638221) (lf 101717107974297) (lf 16980386005) (lf 3490145))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 56628540153895) (lf 12953460897) (lf 129207784521898)) (node (node (lf 6420178585566483398790) (lf 126456051843126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218155) (lf 1941709) (lf 1693419988130267224)) (node (node (lf 12282224791) (lf 138554169589866) (lf 12282224791) (lf 12282224791)) (lf 4094074931) (lf 1745045) (lf 3162407)) (node (lf 10671579279) (lf 4094124083) (lf 123709555343520) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 131951999451166) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322021408760414342) (lf 127007486189767) (lf 1135037413930401964)) (node (node (lf 114910844559497) (lf 138550948364346) (lf 114910844559497) (lf 114910844559497)) (lf 11745452199) (lf 62127843434573) (lf 942187)) (node (lf 6789122479188201341064) (lf 16443220149) (lf 53332287234073) (lf 3473719)) (node (lf 53328528777241) (lf 35738222026797) (lf 1612345298024710182) (lf 3309947))) (node (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 14564270279) (lf 132506722107568)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 123709085573265) (lf 3187075)) (node (lf 102814874558603) (lf 828762948696850582) (lf 136903761928345) (lf 3293509)) (node (lf 123705863938201) (lf 139100906021037) (lf 66528037642281) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 138548666662936) (lf 89070240874630) (lf 89070240874630)) (lf 434217) (lf 1433759) (lf 7315742795)) (node (node (lf 43433863667727) (lf 126455514972206) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 1053955576194228362) (lf 139104664576181)) (node (node (lf 87421443301523) (lf 16107044965) (lf 87421443301523) (lf 87421443301523)) (lf 133602945179827) (lf 1728659) (lf 3359007)) (node (lf 6936696433977169445004) (lf 136901614297257) (lf 16980385949) (lf 3228003))) (node (node (node (lf 13356032135) (lf 10603487262) (lf 13356032135) (lf 13356032135)) (lf 88858040197222780681601030) (lf 811075) (lf 68727060930605)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 1504246261309063182) (lf 136905641238745)) (node (node (lf 48930482233367) (lf 136355683172466) (lf 48930482233367) (lf 48930482233367)) (lf 3825639445) (lf 14161600663) (lf 3309867)) (node (lf 18144022470681) (lf 3959840795) (lf 128658297348258) (lf 3506545))) (node (node (node (lf 2885804043) (lf 11677319203) (lf 2885804043) (lf 2885804043)) (lf 3825541159) (lf 127007083520135) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 12885729344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622125) (lf 62127843434513) (lf 2072701)) (node (lf 7969822190145161576584) (lf 31339772698647) (lf 14564368537) (lf 3359035)) (node (lf 35736342700049) (lf 35738221977629) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 15704809578) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 15638077641) (lf 7852679219)) (node (node (lf 14161436819) (lf 123159127523406) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 132505178579089) (lf 3293443)) (node (lf 10671579275) (lf 66524279136309) (lf 1663131) (lf 3342663)) (node (lf 106113677861009) (lf 106115557073053) (lf 136905372803303) (lf 138548129792016))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 8265006124671624773784) (lf 9298023808194401697964) (lf 136905372803273)) (node (node (lf 112711552966797) (lf 16643981347) (lf 112711552966797) (lf 112711552966797)) (lf 90068884532266470469812234) (lf 8560262142083443769480) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 8855446076609906966728) (lf 3514795)) (node (lf 1286173) (lf 66524279136297) (lf 2072801) (lf 3457359))) (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 1417385) (lf 1441187618913452064) (lf 130307900334251)) (node (node (lf 113809185431687) (lf 138550143057966) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 14027432139) (lf 1135043461982863572)) (node (node (lf 10671562903) (lf 131956831289446) (lf 10671562903) (lf 10671562903)) (lf 133602945163411) (lf 14564368595) (lf 3522847)) (node (lf 1288047087694594062) (lf 106115288604825) (lf 53332287299617) (lf 3506535))) (node (node (node (lf 110510650499207) (lf 105563719991326) (lf 110510650499207) (lf 110510650499207)) (lf 100617059360903) (lf 1745101) (lf 139104127639757)) (node (node (lf 88520417992841) (lf 123157785346106) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899417126) (lf 114363102478534) (lf 136905573990584)) (node (lf 101715094462613) (lf 12685058227) (lf 14497136790) (lf 3506479)) (node (lf 35736342749209) (lf 103916399648939) (lf 893029) (lf 3375481))) (node (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 1035941177416278150) (lf 132507057856721)) (node (node (lf 3422724115) (lf 136352327729216) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 123709085573325) (lf 1711436585663037500)) (node (lf 32437673631771) (lf 12416639155) (lf 14564270233) (lf 3440961)) (node (lf 88521357631633) (lf 95509714816837451367415836) (lf 1908841) (lf 95667175669776)))) (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 1581231) (lf 1117024664621465800)) (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 129204227498123) (lf 13893214411) (lf 66528306159701)) (node (node (lf 17044108140563) (lf 128657893703776) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497287824) (lf 8855446076609772716176) (lf 3457297)) (node (lf 86322065875085) (lf 66524816023593) (lf 2072781) (lf 3375457))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 12953559217) (lf 129758144512170)) (node (node (lf 113811198697611) (lf 113261912113206) (lf 113811198697611) (lf 113811198697611)) (lf 11879686315) (lf 1712333) (lf 2039929)) (node (node (lf 10671546515) (lf 131957099724906) (lf 10671546515) (lf 10671546515)) (lf 8929061901273685835922) (lf 1777877) (lf 3260709)) (node (lf 10805829783) (lf 7084382990303170461848) (lf 1585320401054597152) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 10604027934) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 12027628456416746422278) (lf 132507057627309)) (node (node (lf 114910844559503) (lf 131953878499386) (lf 114910844559503) (lf 114910844559503)) (lf 11879702699) (lf 113813011087502) (lf 1024115)) (node (lf 119309428007061) (lf 12416622741) (lf 53332287332377) (lf 3309875)) (node (lf 53330676293663) (lf 846779546229620890) (lf 1612345848116297798) (lf 3187075))) (node (node (node (lf 11476885643) (lf 1335363) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 7047094345) (lf 132506990739664)) (node (node (lf 10134659219) (lf 827459) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 132505178595529) (lf 16980484285)) (node (lf 10671595675) (lf 12282388631) (lf 136903762026649) (lf 3547567)) (node (lf 123708011454623) (lf 103916399665309) (lf 66527500755017) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 1532063) (lf 1117024664621220008)) (node (node (lf 43433863536651) (lf 113261375242286) (lf 43433863536651) (lf 43433863536651)) (lf 6862972516324592599178) (lf 13893197963) (lf 136905641320661)) (node (node (lf 30238247673863) (lf 138553498501216) (lf 30238247673863) (lf 30238247673863)) (lf 32439284424723) (lf 16309199059) (lf 3244315)) (node (lf 103914386137229) (lf 136901614297269) (lf 15101239453) (lf 3514795))) (node (node (node (lf 13355835527) (lf 133051376877596) (lf 13355835527) (lf 13355835527)) (lf 30239724199943) (lf 869298094524989600) (lf 1941613)) (node (node (lf 7600842271574581174410) (lf 128655075131446) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12685025453) (lf 1679501) (lf 1693419988130267192)) (node (node (lf 12282159239) (lf 133057014022256) (lf 12282159239) (lf 12282159239)) (lf 3557187605) (lf 14564352199) (lf 3211559)) (node (lf 10671546511) (lf 4094124075) (lf 1859683) (lf 3441009))) (node (node (node (lf 1138699) (lf 133051511095326) (lf 1138699) (lf 1138699)) (lf 8486322024707295297670) (lf 113812943986823) (lf 1135039063399170220)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745452175) (lf 53331750412361) (lf 942139)) (node (lf 7969714099905612644488) (lf 16443154581) (lf 66526963769369) (lf 3506487)) (node (lf 35736342732817) (lf 35738222026781) (lf 128108608643271) (lf 3342715))) (node (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 15637881001) (lf 15638012103) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 16241279043) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 132505178595473) (lf 3195139)) (node (lf 10537361547) (lf 1515577) (lf 9150593986187708924056) (lf 3342661)) (node (lf 106113677893777) (lf 139100906021021) (lf 108807456308923179341512744) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 864793395251757214) (lf 7315742763)) (node (node (lf 87420906365067) (lf 128654538260526) (lf 87420906365067) (lf 87420906365067)) (lf 3288703019) (lf 1679437) (lf 134706483601589)) (node (node (lf 100615582834835) (lf 16241279077) (lf 100615582834835) (lf 100615582834835)) (lf 102816485367955) (lf 16309182611) (lf 3408159)) (node (lf 1302559) (lf 136901614297241) (lf 16980287645) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 696397) (lf 110016824868412175078228012)) (node (node (lf 44532435656719) (lf 138550679928886) (lf 44532435656719) (lf 44532435656719)) (lf 15906218125) (lf 1504246261309030414) (lf 136905641238713)) (node (node (lf 84626873552489231146975240) (lf 138554706460786) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7852204085) (lf 14497235142) (lf 3326251)) (node (lf 18144022470673) (lf 3959775259) (lf 133056343859362) (lf 3539313))) (node (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (lf 3825606697) (lf 15503843527) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688749) (lf 62128917192781) (lf 8389566573)) (node (lf 7969822190145161560200) (lf 1396146674501828646) (lf 15101272265) (lf 3244349)) (node (lf 53328528744465) (lf 68723839311925) (lf 1044962122311188646) (lf 83572547584016))) (node (node (node (lf 112710479093899) (lf 16107044899) (lf 112710479093899) (lf 112710479093899)) (lf 58827026571307) (lf 14027399305) (lf 7718330419)) (node (node (lf 7748434236364146507923) (lf 13825253454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 132506252353737) (lf 3326211)) (node (lf 12550660251) (lf 35737953558569) (lf 14161633435) (lf 3162443)) (node (lf 123705863905425) (lf 139101174472877) (lf 132506789404873) (lf 85772107743256))))) (node (node (node (node (node (lf 155659) (lf 102264782405656) (lf 155659) (lf 155659)) (lf 8265006124671624773776) (lf 9298010295745849426076) (lf 136905372803241)) (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361732267) (lf 1663051) (lf 133605831098546)) (node (node (lf 954862087250813074) (lf 136353267253326) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 3547567)) (node (lf 33537051025429) (lf 66524279136281) (lf 1843357) (lf 3490127))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 1482921) (lf 1441187618913386528) (lf 130307900137643)) (node (node (lf 113810124972175) (lf 102266795671606) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 1679563) (lf 1117027414004367540)) (node (node (lf 100615582834823) (lf 133056342933606) (lf 100615582834823) (lf 100615582834823)) (lf 133603213598867) (lf 1745107) (lf 3178789)) (node (lf 1288047087694561294) (lf 136902151184553) (lf 193520556769360) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 14228750536) (lf 139104127639725)) (node (node (lf 97316511015049) (lf 12483076154) (lf 97316511015049) (lf 97316511015049)) (lf 1360113478899417102) (lf 936862535504150670) (lf 1121530463204868280)) (node (lf 101715631349911) (lf 12148170901) (lf 14094483606) (lf 3522863)) (node (lf 53328528793625) (lf 12550824107) (lf 958565) (lf 3424633))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 1646665) (lf 132507057856689)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 132505178595533) (lf 16980549869)) (node (lf 10404224881745549475850) (lf 101717107957927) (lf 16711884953) (lf 3473729)) (node (lf 88521357598865) (lf 106115557187757) (lf 66528037642343) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 811043) (lf 1581215) (lf 1117024664621465768)) (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 129205167055019) (lf 129206509478091) (lf 66528306159669)) (node (node (lf 30238247673875) (lf 131956428636256) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 1745107) (lf 3522833)) (node (lf 103914386186389) (lf 66524816023577) (lf 1679517) (lf 3440993))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 12953526449) (lf 129758144315562)) (node (node (lf 113810124955783) (lf 123157516910646) (lf 113810124955783) (lf 113810124955783)) (lf 12684992683) (lf 15906513101) (lf 66528305946681)) (node (node (lf 12282159251) (lf 133056611369066) (lf 12282159251) (lf 12282159251)) (lf 1482805) (lf 16443449557) (lf 3309861)) (node (lf 10805829775) (lf 9150449853405433594024) (lf 1585320401054597152) (lf 3342701))) (node (node (node (lf 756688309946753158) (lf 126454441230366) (lf 756688309946753158) (lf 756688309946753158)) (lf 8486322024707362447522) (lf 12027736542807803314182) (lf 139104127393965)) (node (node (lf 97316510998665) (lf 133053390143546) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510351) (lf 1712209) (lf 1024107)) (node (lf 101715631349897) (lf 16443187381) (lf 66526426865689) (lf 3359031)) (node (lf 18143888220177) (lf 1548349) (lf 1612345848116297766) (lf 3219847))) (node (node (node (lf 13624369291) (lf 13825064995) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 7047159881) (lf 132506990739632)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 114912858284177) (lf 139104597409980)) (node (lf 102814874558611) (lf 100617327796375) (lf 136904298930377) (lf 3178821)) (node (lf 88521223381137) (lf 139100906021045) (lf 66527500754985) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 133051108442136) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 1499311) (lf 1925227)) (node (node (lf 25840603750407) (lf 123156980039726) (lf 25840603750407) (lf 25840603750407)) (lf 8633859947400709554314) (lf 129206509461643) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 15435874405) (lf 30238650327059) (lf 30238650327059)) (lf 63225878470707) (lf 133604958691475) (lf 3391773)) (node (lf 10537312397) (lf 106115288719513) (lf 16980385997) (lf 3539297))) (node (node (node (lf 11208417415) (lf 136349911810076) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 581699) (lf 68727060930667)) (node (node (lf 7600842271574581174406) (lf 131953610063926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879686285) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 6715326495144419672198) (lf 136355548954736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852171315) (lf 14564352151) (lf 3162411)) (node (lf 720663361889681550) (lf 4094124059) (lf 106994141370980030466244642) (lf 3457393))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (lf 1384489) (lf 15503794375) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 113262583201856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 792729753094504590) (lf 62128917192783) (lf 876603)) (node (lf 7969822190145161576596) (lf 9002857885867424759956) (lf 15101272277) (lf 3522871)) (node (lf 53328528777233) (lf 68723839311931) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 15436374118) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 13490512009) (lf 1990771)) (node (node (lf 12013756563) (lf 16643981379) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 132506252353741) (lf 3227907)) (node (lf 12550643867) (lf 35737953558581) (lf 1728715) (lf 3211591)) (node (lf 123705863938193) (lf 106115557138589) (lf 108807751456828358694338600) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (lf 1384611) (lf 1581121) (lf 7181459499)) (node (node (lf 113809185431691) (lf 131953073193006) (lf 113809185431691) (lf 113809185431691)) (lf 4094009387) (lf 5167996941) (lf 139104933028053)) (node (node (lf 10268893331) (lf 16643981413) (lf 10268893331) (lf 10268893331)) (lf 133603213615283) (lf 16309182611) (lf 3440927)) (node (lf 18144022421519) (lf 106115288703129) (lf 16980222109) (lf 3359079))) (node (node (node (lf 9740205152083120300038) (lf 95668115193886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88859811120682653817520134) (lf 11953940565911115726914) (lf 139104396091627)) (node (node (lf 82208726765350394861289480) (lf 105565599039546) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8707709976289488486540) (lf 1504245711217672206) (lf 136905641107641)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094074901) (lf 118761350283414) (lf 3359023)) (node (lf 35736342749213) (lf 11584825526706189451290) (lf 133056612294818) (lf 3309941))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 3288670217) (lf 13893165191) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 128655746220096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 53331750395921) (lf 8389566525)) (node (lf 1269787) (lf 1396146674501828630) (lf 16711950553) (lf 3350935)) (node (lf 53330676293657) (lf 35738221912093) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 15638143177) (lf 133605898215603)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 123709085524113) (lf 3350935)) (node (lf 12550627475) (lf 35737953558553) (lf 14094516378) (lf 3342667)) (node (lf 123708011454617) (lf 139101174472861) (lf 132506789404841) (lf 86871619387416))))) (node (node (node (node (node (lf 548875) (lf 105563317338136) (lf 548875) (lf 548875)) (lf 319523) (lf 1581243) (lf 132506789159081)) (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 43435877294091) (lf 2007157)) (node (node (lf 954862087519248530) (lf 138552290541646) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 3178761)) (node (lf 10478020867438799962132) (lf 35737953542169) (lf 2072789) (lf 3539279))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 1441187618644951072) (lf 129207851638955)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 15906480331) (lf 1135041812513849524)) (node (node (lf 10268893319) (lf 136354877866086) (lf 10268893319) (lf 10268893319)) (lf 6863008549520194945170) (lf 16443416787) (lf 3195173)) (node (lf 1288046537603203086) (lf 136902151184537) (lf 193520556769312) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 113260301500446) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 1630279) (lf 139104396091597)) (node (node (lf 97317584773263) (lf 126456320278586) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899384334) (lf 114363102478478) (lf 136904768684216)) (node (lf 101715094462601) (lf 16443154611) (lf 1777753) (lf 3162419)) (node (lf 35736342749201) (lf 12550824091) (lf 1892455) (lf 3449251))) (node (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 7047028807) (lf 132507057660081)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 114912858316945) (lf 139104664527037)) (node (lf 87421711769747) (lf 101717107957911) (lf 136904298930389) (lf 3506497)) (node (lf 123705863954585) (lf 106115557187741) (lf 62129454243913) (lf 102264245534736)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1532087) (lf 1080992019110232232)) (node (node (lf 25840603750411) (lf 105564793733166) (lf 25840603750411) (lf 25840603750411)) (lf 129204361715851) (lf 15772262603) (lf 112434676543674628493180980)) (node (node (lf 17044108140551) (lf 133055940280416) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 16309199059) (lf 3424537)) (node (lf 10537361549) (lf 94298575369917379513745432) (lf 2072733) (lf 3473761))) (node (node (node (lf 10134610055) (lf 128653330300956) (lf 10134610055) (lf 10134610055)) (lf 56628003282983) (lf 12953526433) (lf 1062978719843958954)) (node (node (lf 113811198697607) (lf 12214640694) (lf 113811198697607) (lf 113811198697607)) (lf 11611234445) (lf 14027432077) (lf 66527500640313)) (node (node (lf 10671546503) (lf 136355146301546) (lf 10671546503) (lf 10671546503)) (lf 3825639475) (lf 2007253) (lf 3326245)) (node (lf 10671579287) (lf 1531963) (lf 15101206689) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 128653464518686) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486285992611741450374) (lf 13893181639) (lf 1080994218401956012)) (node (node (lf 114910844559501) (lf 136351925076026) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 53331750412365) (lf 1024059)) (node (lf 119309428007049) (lf 12685058197) (lf 66526963769417) (lf 3424567)) (node (lf 35736342732825) (lf 35738222026805) (lf 1612345848116068390) (lf 3244411))) (node (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 14027399367) (lf 132506990543024)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 132506252353743) (lf 3162371)) (node (lf 10537361555) (lf 12282290327) (lf 123709622395033) (lf 3195205)) (node (lf 106113677893785) (lf 103916399599773) (lf 66528037642313) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 368681) (lf 1499295) (lf 7315742819)) (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 8633913990596238000266) (lf 15772246155) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 15704342629) (lf 30238650327047) (lf 30238650327047)) (lf 92487031319405306755432466) (lf 1990867) (lf 3522845)) (node (lf 12684861589) (lf 101717107875993) (lf 15101173917) (lf 3162467))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 614467) (lf 68727060930637)) (node (node (lf 7600842271574514024582) (lf 133053121708086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906250925) (lf 1504246261309063238) (lf 1693419987324829752)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 4094107701) (lf 14564253847) (lf 3244331)) (node (lf 1318945) (lf 3959840811) (lf 133606435250403) (lf 3482023))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 13490512007) (lf 62129722695761)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 53331750412305) (lf 1702428836518248506)) (node (lf 7969822186296669536392) (lf 1499191) (lf 16711885013) (lf 3211577)) (node (lf 53330676293661) (lf 68723570860061) (lf 127558852821190) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 15704342563) (lf 95117487743115) (lf 95117487743115)) (lf 8560118009301034123400) (lf 14564335817) (lf 7852679267)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 123709085556881) (lf 3285391)) (node (lf 10671579283) (lf 31339772813337) (lf 1728667) (lf 3293511)) (node (lf 123708011454621) (lf 139101174472885) (lf 108807751488355205353373736) (lf 133050571571216)))) (node (node (node (node (lf 2617368583) (lf 95667980976156) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 35738222010417) (lf 7181262891)) (node (node (lf 87420906365063) (lf 133052584837166) (lf 87420906365063) (lf 87420906365063)) (lf 3020251149) (lf 7315529805) (lf 139104933028021)) (node (node (lf 87421443301511) (lf 16912449637) (lf 87421443301511) (lf 87421443301511)) (lf 133602810945683) (lf 1744981) (lf 3473695)) (node (lf 10551681742394114621454) (lf 136902151184565) (lf 1135030265628426396) (lf 3424615))) (node (node (node (lf 9740205152083657170950) (lf 100066161770526) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005338443943) (lf 1679561) (lf 132507057873101)) (node (node (lf 82209907429036952849072140) (lf 12482797626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1433647) (lf 114912858300559) (lf 136905574121688)) (node (lf 84628054252200188107210760) (lf 7852236853) (lf 14497235094) (lf 3440943)) (node (lf 53328528793629) (lf 12685107379) (lf 827491) (lf 3342709))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 127007486173319) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 62128917192777) (lf 8389500989)) (node (lf 17044376608787) (lf 1396146674501730326) (lf 15101272217) (lf 3375425)) (node (lf 53330676293649) (lf 68723839311917) (lf 127558852591782) (lf 86871082516496))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 58827026554891) (lf 14564270217) (lf 134156727894226)) (node (node (lf 117108257235091) (lf 128656685744206) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 132505178546321) (lf 3449251)) (node (lf 12550627467) (lf 66524816023607) (lf 1843413) (lf 3359055)) (node (lf 123708011454609) (lf 139100905971869) (lf 136904835915977) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225249fc5170a75 0x18ea4a0c7ef05ca 0xbac44745c38b86 0xb8c3f4494385ca) (w 0x12da4a1c9430fc6 0x11dc222494589aa 0x132c23784c6928f 0x252e04482c49293)) (q (w 0x1c623cec7d90f39 0x25363af87198fb2 0x1f1c39f494f8342 0x24242f2891092a3) (w 0x25563ec875e92a7 0x24d448685531025 0x256603380b092af 0x109c3b4c7050ed1))) (q (q (w 0x109c381876692b7 0x1f1c3e2495d8e42 0x1acc4b0c76312bf 0x1f143e387b292c7) (w 0x259e23b857292cb 0x11124b4c5b70bad 0x1f6439e496b8ac6 0x1f143e3878c92db)) (q (w 0x16aa4b7c5ab0f8b 0x179435849718396 0x25d638c878a92e7 0x1f643e14977834a) (w 0x25ee3ec878a92f3 0x25cc2e5879d0f85 0x1f643ac497d8bca 0x214427087de8eb3)))) (q (q (q (w 0x1dc43c4872c92ff 0x260e21e89818436 0x1cf24c2c7010f41 0x25e43a6473d92aa) (w 0x25e6134861292ab 0x251a4c3c02f0991 0x262e26489898946 0x11124c6c7d90f61)) (q (w 0x1a124c7c4e709da 0x1c14391499181ea 0x1ca43e087aa8e47 0x8d4161463b8c76) (w 0x264e4b687b08f57 0x1c7a4cac2e3084d 0x20c24cbc7410f6e 0x49c2a1499987a6))) (q (q (w 0x262e4c584ca9337 0x26760e581c70fdd 0x109c2d586af0cc1 0x1abe3af878b0f62) (w 0x267e10983250031 0xd6a3a3c7cb0e8d 0xd3435449a186fe 0xb7c2f8865c9347)) (q (w 0x11bc23b8542934b 0x26a62728444934f 0x68a4d5c46f08c6 0x4440d249ad932e) (w 0xd0419349af838a 0xab415886ec9363 0x235c2c188e49367 0x26de31e866a936b))))) (q (q (q (q (w 0x26e64148491105d 0x1b1a4ddc5231311 0x1a4434149bd8aca 0x270631e8628937f) (w 0x270e212894d0349 0x16c24e2c56f0b61 0x102c41e49c789de 0x158c0a949c9881a)) (q (w 0x1e4c3c849cb8246 0x16a44e7c767139b 0x1e0a4e9c42513a3 0x13ec2d847838f6e) (w 0x1e163c9878493ab 0x1bfc3a749d78e86 0x27664ba85a88dff 0x218c0b781730031))) (q (q (w 0x222400c49db82ea 0x219e433801893bb 0x62438c8710031 0x13a4222486390c6) (w 0x16c42ca859113bf 0x278e22d84c293c3 0x11124efc58113bd 0x27842b785690b2a)) (q (w 0x16542c8844493c3 0x25ae2ac896a93cb 0x1d024f3c9cf0849 0x1d9416387418e02) (w 0x27ae3ec874c93d3 0x1ad24aac95506bd 0x27ac3af49ed92c2 0x1d4a4f8c35f13df)))) (q (q (q (w 0x1c841af89f38e06 0x27de37f871c93eb 0x27e633087050f75 0x27ce39089f306c1) (w 0x1d1242fc85f0031 0x162c22247058e0a 0x1f563eb87d493f7 0x1b0a381c7030e41)) (q (w 0xdfc48847218aca 0x1d224fec8ad11ae 0x1bde39583170dee 0x8a23b6c76d0879) (w 0x1bf439748899112 0xce44c046fd8436 0x1a443614339887a 0x26064b6878a8e5f))) (q (q (w 0x86a4ffc5190a7d 0x1a44340463b8c76 0x280e2db862a9403 0x1dfa502c9e90849) (w 0x281e3c587d98fb2 0x24da0cfc9f7033d 0x1322504c9290bf2 0x1a4435f4a0b889e)) (q (w 0x283e3c1871e941b 0x191c3374a118976 0x1d3e4a8874e9427 0xd3c2988197020d) (w 0x130c03480b0869f 0x1f1c3c049518992 0xf541e98836942b 0x231c1e9882c942f)))))) (q (q (q (q (q (w 0x20cc1e988cc9433 0x207c1f088a29437 0x287e2f285ce943b 0x62510c95d0349) (w 0x21bc00c4a2390b6 0xb1c4cb81a490df 0x26ae4d58670944b 0x289e2ac85110a7d)) (q (w 0x19c2127c20f049d 0x1842514c26304d2 0x28ae337866d08f2 0x231c42681631059) (w 0x11dc23e8670945b 0x28c638087b4945f 0x28ce15682b90c59 0x109a51ac4ad0ca5))) (q (q (w 0x264c32e4a3785c2 0x28ee2a3853c9473 0x28f6030806701a5 0x28fe11182270759) (w 0x14f2520c45d0075 0x14342224a4392d6 0x291e22e84ca948b 0x2926097812b0031)) (q (w 0x1bba525c74f0591 0x86c00587250f96 0x9ee13d827f149b 0x1ad213fc68b0d69) (w 0x3140a8468b8aa6 0xb1439e8424818b 0x1bc4377800a949f 0x16b62a985ac8ddf)))) (q (q (q (w 0x21c2378c0370991 0x14942cf4a5182ee 0xdf41bf881694a7 0x936107824c94ab) (w 0x222c52bc37f111d 0x296e223853c94b3 0x1ad252ec4eb0889 0xe143454a5f870a)) (q (w 0x29862a9896f0d17 0x16ea531c2350ba1 0x1c043a845bb842a 0x1ac036863094cb) (w 0x29a624884ca94cf 0x29ae03380690c61 0x18aa536c5e50d6d 0x26343bf4a6f8c7a))) (q (q (w 0x1c0638087648eff 0x2636131826d1481 0x562380c7010f69 0xdfc42147b592d6) (w 0x29c62c389fa9483 0x29ce0be85190af9 0x108c53ac9ef06b9 0x4440cf835c94ef)) (q (w 0x47429e419f870a 0x113c5384a7992d6 0x1e8653287a094f7 0x19aa532c4eb0991) (w 0x264c1624a7d8bf6 0x29fe16b86709327 0x1dea540c6870d69 0x15fc4ef477b8f96))))) (q (q (q (q (w 0x2a16248857c9507 0x2a1e44e82e10fe9 0x2a1a544c2bf05c6 0xe144714a879286) (w 0x2a3622785429517 0x145c2be4a8f8ab6 0x2a4e3e3879e9523 0x132a51cca39058d)) (q (w 0x1942634a9588b6 0x2a662c08444952f 0x1aca1ebc3d71049 0xe42a2495592aa) (w 0x14ac2224a9b806a 0x12ac4d3853f153b 0x2a8622784c2953f 0x118c551c4710a7d))) (q (q (w 0x26ee4dd8542954b 0x19ac337826f0c21 0x15542ad84448c23 0x2a9e22e85448aab) (w 0x15ec29f4aa990ce 0x2ab62b684449557 0x1afc363834d0d4d 0x2a662bf8a98955f)) (q (w 0xc220d6c1ad0b61 0xd7a184c30b0446 0xeaa185c5cf0f42 0x9cc30747a18682) (w 0x15f2558c6bf0d86 0x264c32f4ab3892e 0x1d164fc87449327 0x29323ffc7ff0031)))) (q (q (q (w 0x1aa2187c30f0626 0x6624fcc6e906a2 0x14fa55ac07907f2 0x87400c4ab78a4a) (w 0x2ae627d8444843b 0x1b0255dc5b30d01 0x8d44074abd8bc6 0x2b060248444957f)) (q (w 0x16aa4f3c9e70b4d 0x1e4c3dc4ac389c2 0x2b1628b853e8f27 0x19fa563c96b1335) (w 0x2b2e2898ac98a5e 0x2ace3688ab31135 0x1afa566c4910985 0x9cc3614acf8ac2))) (q (q (w 0x2a8c2a24ad18d7e 0x27be4f784269547 0x2b4e44580890fc9 0x24ca37bc6f70435) (w 0x169a56ac6d30a2e 0x5740d08ad792ea 0x12942be4ad99522 0x2b76190868495b7)) (q (w 0x177a56fc5d50b75 0x19fa570c47908de 0x157429f4ae38b6e 0xd744fb81a495cb) (w 0x2ba61f0842295cf 0x19b24f6c9ed0845 0x11d40284aeb85fa 0x17e43384aed805a))))))) (q (q (q (q (q (q (w 0x2bc656981a495df 0x15a62b785690889 0x1adc16b85e30ce1 0x2ab2579c38d084e) (w 0x13d455c45678ace 0x2ab64ba85aa89eb 0x58c0d04ab98346 0x154c4b786b695eb)) (q (w 0x6ec3fd496f8bca 0x116c2a24af78fb6 0x2a5e0368a9695f3 0x1e4257dc6430c51) (w 0x137c32d47918f26 0x145c44f44df8bce 0xc3434145e78d96 0x2bf650384b68f27))) (q (q (w 0x1a1c3c94aff8b56 0xd723c9c6b506ba 0x2ab40d04b0193ee 0x2c0e26a865a955b) (w 0x93a582c4d30b55 0x7144004b0784c6 0x2c2e06b87e29613 0x10f2586c7910cb5)) (q (w 0x1040a847738ee6 0x2c460948800961f 0x223a3a6c97b0e99 0x21c0d2497b9392) (w 0x27860fe89e09627 0x223258ac291133d 0x640bf8b178d9e 0x216c29f868301e2)))) (q (q (q (w 0x161c295852f1146 0x125400c4b198afa 0x14ec29f846301e2 0x216c33f86850a5a) (w 0x2ba258ccb190c42 0x1d5258dc7950ed2 0xdc29f47558ed6 0x13342614b1d8a76)) (q (w 0x131c01984c2963f 0x117401784ca9643 0x14ac58e4b23954e 0x1e442d24b199632) (w 0x13bc5904b258cb6 0x2c642db8ac8964f 0x2c74231853a9593 0x2ca61cc86c69633))) (q (q (w 0x2ac2595c4d50cbd 0x12c42224b2d8aba 0x1112564cac9165f 0x145c5644b318a1e) (w 0x2cce0fd88009593 0x1b1a59ac5e50b95 0x2cde30085d904ca 0x2ce630082410bb1)) (q (w 0x178259dc45f0bc1 0x1afa4bcc5d712f2 0x2c2441e4b3d8bf2 0x64524811d1613) (w 0x77c4bd4a4990b6 0xf2458b4b3f8392 0x123c53888a30c5a 0x2c5e2228ac915b6))))) (q (q (q (q (w 0x1a0a5a0c4131119 0x10f25a1c6950632 0xd1c35447718ee2 0x18b25a2c67f0d0a) (w 0x73c2114b478522 0x1f143584b49871a 0x1bb434385a51697 0x7140ee897a969b)) (q (w 0x2d462ae8b18969f 0x154c29f811d1001 0x281c2d44b538a8e 0x22c5abc4b916ab) (w 0x2d6e0bf857c96b3 0x2c5a5aec52f162d 0x89c1934b5f8a56 0x3d40c08293082e))) (q (q (w 0x18b42be83c500d6 0x2d7c58c84910b12 0x1a0c58b8ac910b6 0x2c6c2d3485b96ba) (w 0x226459a889c962f 0x29641c68b109637 0x28543cf4b11911e 0x227458d89450f3f)) (q (w 0x2d7622d853a942b 0x216c5afc5b71595 0x2d84247844496c3 0x2b2442d85b70c52) (w 0x2d862fc866a90b7 0x12ea5b1c08b0345 0xdf42134b65888e 0x22c50881a296cf)))) (q (q (q (w 0x16e610a85b89423 0x94a125c20f0495 0x8542de4253841e 0xca610983288b7b) (w 0xa5a149c2110525 0x84414a42978422 0x9461078250852b 0xc9a195c2130655)) (q (w 0x84c4d843278426 0x2a1e20e8a869363 0xa024fcc52f13f1 0x17042f942818412) (w 0x17162e2868e8be7 0x1222226c4350899 0x8241414489886e 0x17d62e085f48507))) (q (q (w 0xc5a2fbc5c10bed 0x81c11c43178416 0x8f6103823c8473 0x112a11dc2070475) (w 0x8342da444b886a 0x1a3e08e8a268b6b 0x2a13dc20904f5 0x1bec00546f98df2)) (q (w 0x1bce379800a8df7 0x86a005c6f50015 0x1c9c10d46f58e4a 0x1c9e394821a8e4b) (w 0x86a394c72b0435 0x1dbc21e421b8e5a 0x1cae3e786d6887b 0x1b5a396c7d10dad)))))) (q (q (q (q (q (w 0x1f5c38a46d78fa6 0x1c3e3e3870e8e2b 0x1c32385c7b70e15 0x1dac388470d8ed6) (w 0x1c5e3b587168e23 0x1cc23b5c7cb0f2d 0x1f2c39a47318f96 0x1bce3e686f28e6b)) (q (w 0x10f2392c7cd0e49 0x1f043cc443d8f9a 0x2e3e0800a8edf 0x1ca2393c7c10e4d) (w 0x1e243bb47298f5e 0x1be63c486f88eef 0x1cea3b8c7890ee1 0x1d7437d473b8eba))) (q (q (w 0x83e10780188df7 0x62110c2210031 0x84400c4215842a 0x84e10980188423) (w 0x6210fc21f0031 0x20ec00c475d90d6 0x1e5e43a80188f13 0x623ccc8810031)) (q (w 0x207400c47af90fa 0x1f0644280188f6f 0x623e3c8790031 0x4411440198fc2) (w 0x5600a82288023 0x16d200bc0170451 0x216a114c5bf0872 0x19c51145b59662)))) (q (q (q (w 0x92419345bf898e 0xd9e1b389b08f97 0x84a3e6c0f10a7d 0x108a3e7c0150022) (w 0x12c433747d187a6 0x1f5e1c684268fa7 0x260a3f0c6470c21 0x22322f5c5eb0bda)) (q (w 0x1be43a545ed880e 0x1a042938684903b 0x21ae50781a29077 0x15fc2224875897a) (w 0x19c415b865090f3 0xf7c37e487d8cd6 0x250c50e84249103 0x289e2878b5c910b))) (q (q (w 0x1e6a598ca310cbd 0x19c14a4b698df6 0x109c4b086b696d7 0x19ac16b85e312c3) (w 0x445114b6d8cde 0x177a5b7c015002e 0x21ac25c4b718456 0x2dce04584d910d7)) (q (w 0x226a55dc30d1575 0x4cc5114b758d9a 0x10c43384b77825a 0x2dee230854496f3) (w 0x2dba5bec447096d 0x108a5bfc39f074a 0x1dfc25b4b81929a 0x103c446477f8cb6))))) (q (q (q (q (w 0x2df65be853a9707 0x18c45c2c2b10ca5 0x150a5c4c629170f 0x18cc32d4b8b8212) (w 0x1c943d385f2971b 0x1e9e0348a228be7 0x14fc58e80ef1445 0x2e46207888a971f)) (q (w 0x1c644af875f15e5 0x49c5114af38e3a 0x18dc4c14a7994f2 0x12445c446378c72) (w 0x109c38086608c73 0x250c3eb88009307 0x6dc0fb81f1111e 0xcc2a247d783ea))) (q (q (w 0x2e4e2f1866a9713 0x11325cac1d713cd 0x48c29f40218042 0x166c2ce8444972f) (w 0x2e6609483708b3b 0x108a5cdc1dd1001 0x17ec2eb4b9d83ba 0x4a41254b9f88aa)) (q (w 0x2e8e22a85d69743 0x2e7a5d2c4550a85 0x11bc3354ba78b6e 0x11e43364ba988e6) (w 0xd4c0ab4bab8cde 0x12e401084b6975b 0x266e230899a8043 0x2d125d7c3010ce1)))) (q (q (q (w 0x2c442134bb18b6e 0x6d25d9c545111e 0x16dc3144bb58246 0x1adc19d85c4976f) (w 0x2eee287867e9773 0x1a5c5dd4bbd8a5a 0x2ee65dc86b0977f 0x25ee0df81d712f5)) (q (w 0x18a25e0c4a70931 0x525e1c63f091e 0x16c2444bc587ea 0x2c2202dc4bb096e) (w 0x2926524812f024e 0x150a584c13316f5 0x1bf43d44b7b888e 0x2a440b9859e978f))) (q (q (w 0x26dc2fd8a709793 0x2f36372866a9797 0x108c5e7c9cf0b4d 0x2a8c1b785de97a3) (w 0x14ea5e9c4550bf6 0x216c22a896908fa 0x10fc2208bc897ab 0x2f2628b885b092e)) (q (w 0x150c2ef82631741 0x11542fd8bab158e 0x2e8631e8a710b16 0x2ea453cca790a79) (w 0x123c24b857514e2 0x18f45d085bb0c52 0x2f5e22a8a709743 0x5cc5484bd98a76)))))))) (q (q (q (q (q (q (q (w 0x2f760948ac497b7 0x1b4c446817f1565 0x178c5b889a09567 0x296435a86b70cf2) (w 0x22725b8c88f1116 0x2f7e26684d51796 0x288c12484590bc1 0x17625f0c5b70646)) (q (w 0x92a5f1c5e108e6 0xc9c149800f0446 0x280c24b8be1078a 0x19fc1a386e5176e) (w 0x16dc5388be30d0a 0x18845c985ca878b 0x216c2208b450b66 0x2e4e45186cd1136))) (q (q (w 0x2e0e45186cf1705 0x1bb25f0c3d31729 0xbf45b7869907ee 0xb5c5f0888f05ee) (w 0x1b5444d863d1756 0x2f9e084854497cb 0x257c5b84be9888e 0x25c43ca878d0eaa)) (q (w 0x22342078413107a 0x25c6203888f0da6 0x150a5b8c4610a85 0x115c2224beb88ae) (w 0x2ea429d4bed958e 0x2f9431e854717df 0x1b5444d86cf1146 0x2ee25f2c6d3113e)))) (q (q (q (w 0x1eb43df85c30876 0xa9c12d833b0dfa 0x257c33089730d6e 0x2c943c7878d1462) (w 0x68221dc5e50b4a 0x58c0df85c393b2 0x20040848123107a 0x10ec2a385530a7e)) (q (w 0x207c5f2889d09aa 0xf14538858f1132 0x227c451889b0a2e 0x225c36986cf0daa) (w 0x25ec5b643c590b2 0xc0429e888f1622 0x135c4db87e308fa 0x18f45d48bab099a))) (q (q (w 0x2ece2038bb28f5b 0x2ee623b847d136d 0x2eca5f2c67906b9 0x16943ca876912f6) (w 0x2eac16b8ba90f5a 0x228c368889b0c7a 0x25c23d6c89f0d96 0x15d431485bb17be)) (q (w 0x22841e2888d0f5a 0x18f45d4858f103e 0x226c36588a314e2 0x20042a9889f0da2) (w 0x226c4508bb91742 0x1b2c4518a710da2 0x295c11c47ad913e 0x1bd45a6873107d2))))) (q (q (q (q (w 0xa9c319825b0892 0x196c35b8b1b0b9a 0x179433b868d0cc2 0x225c4b8889912e6) (w 0x135436588a310b2 0x19dc4b94239913a 0x111c22a8b1b1132 0x1e74518895f0472)) (q (w 0x16943c5878f0f1a 0xa9e44e84d50473 0x29e422b8b531445 0xa9c2a385531002) (w 0x8e444f42a79566 0xd7211cc89d09aa 0x1e541e58755061a 0x75c31685a90dd6))) (q (q (w 0x2c4444782911116 0x101c51181090252 0x223a224cac70a86 0x18ba346c1d7080e) (w 0x16ec14885e5171a 0x115c22a8a231132 0x16a43c78a310892 0x151c2a988010d1a)) (q (w 0x14642ba85770472 0x1eb444e84d5054e 0x29c42c5858f103e 0x1b2c36888a31136) (w 0x22841e2888d113e 0x11dc23e866a8473 0x2a443108ba90a76 0x11045a2859f02ea)))) (q (q (q (w 0x1b3444d885b087e 0xa9e28b85a11146 0x112631e8bb917dd 0x1a36445838506b9) (w 0x1a0a3d6c30d0642 0x1e543aa87ad179a 0x4244008b4f0b4e 0x15142b1847708fa)) (q (w 0x1b945d449718a76 0x112422a85b90cfe 0x151c4b8497b8a2e 0xa9c538897b0a76) (w 0x25ba153c5171142 0x158c5248801070a 0x2854223853b0a8a 0x16cc0ba8a91090a))) (q (q (w 0x110444c8b450b3e 0x216c5ea8bc9087e 0x2e0c366888b1136 0x145c2d088a11146) (w 0x2e424b8c89d09aa 0x1eb4341868714c2 0x20043ca81d10eaa 0x151c2b181090b4a)) (q (w 0x1eb626a853b0a8a 0x2c9430c86171429 0x135442c88970876 0x186644e88990bca) (w 0x28543bf86171135 0x5fc5488485092e 0x179430c8b531446 0x111c22b84551132)))))) (q (q (q (q (q (w 0x29c42c7881f0f5a 0x227426a89710db2 0x8e433a8517054e 0x8e645083c5111a) (w 0x288a153c9630845 0x3ea1e2c127023a 0x2214447461781fa 0x207c50e8b488c33)) (q (w 0x223c0e986188eff 0x2cca30cc7e3103e 0x186644786190efe 0x18623bfc2890ca5) (w 0x1dfc31446198fae 0x1b2c44f477f8c62 0x14ea3ebc8a30f5b 0x2a642ad846f0bce))) (q (q (w 0x2a642ad88a30b62 0x2e3a442c239112a 0x2a44446897182fe 0x1d7c3ce8b930d9e) (w 0x11545888ae91132 0x14ec29f881f088e 0x228c45085170b0a 0x1f5c54c855b111e)) (q (w 0x225444285af036e 0x115458d45af8472 0x2d1429d85b3088e 0x1e7422088a10a2e) (w 0x16bc44e86190ebe 0x1f5c54c855b110a 0x16be11c88951142 0x228c2d786cf0bd9)))) (q (q (q (w 0x17b6368889a8b5f 0x41a30cc5fb0b75 0x3ae0ac815b01d6 0x16ba3ebc55b1531) (w 0x8e611c88950b06 0x16be2c685890889 0x18a431884b11709 0x25ee0978b70910b)) (q (w 0x16e02d877b0ed9 0x135444e8603136d 0xc04337477b899a 0x175c01c824a942b) (w 0x1b4c5a04a578bb2 0x295a53cc89f107a 0x176459b86c706d2 0x2c462b288009567))) (q (q (w 0x1112599c63f0c51 0x155c2224b418c06 0x17fc2eb4b498ac2 0x2d4e2ff8ba2969b) (w 0x14ea5c1c13316e1 0x111451184550a32 0x11125c2c48f092e 0x2aba2b5c5710ad6)) (q (w 0x17e459e8b8d8a5e 0x14ac25589469723 0x11043018aae928f 0x12142ba8b7c9727) (w 0x2e861358b6e96fb 0x11842ff80350bbd 0x123c5c2844516e2 0x2e8e3218444970b))))) (q (q (q (q (w 0x108a5d9c3a70d8d 0xf542124bdf87aa 0x2fce2fc8ab297e3 0x2fd634f83930d81) (w 0x4d257dc48f15f5 0x103c1488035078a 0x18b42a185df0a32 0x1b945c2845517b2)) (q (w 0x161c53885ff0d7e 0xca25c2c2390336 0x34c3f14bd98a32 0x22725fbc0870116) (w 0x2fe62f186030cb6 0x21c04580851615 0xb5c0d282890522 0x18cc33081090c5e))) (q (q (w 0x11e45fc889d0a86 0x178c30184730902 0x2fdc4d74b0b8472 0x9c440082031116) (w 0x2141d4839904d6 0xa241488b6f16fe 0x1b1c34f86e50c5e 0x28c45be8b0b0d7e)) (q (w 0x1e2c3c787230fb2 0x207c0df85a90f2a 0x29c42c5858f0ef6 0x66c44a8b850b76) (w 0x226c369888d14f2 0x227c36588a30da2 0x158453843998472 0x1b2c45183990ef7)))) (q (q (q (w 0x228a1ccc89f0472 0xe6444f86cb0b06 0xd461a886a68733 0x1814336826b0d8d) (w 0x2e6c4474a798c7a 0x110422188789617 0x183c11286a6970b 0x2fde27a89b69737)) (q (w 0xffe1ff840116dd 0x216c5fcc4730a75 0x2ff659b8a5697f7 0x1a125fdc51717f5) (w 0x2fec35f4bff8a3a 0x19ca600ca710ac2 0x1e442d44c0385f2 0xfec0eb888e980b))) (q (q (w 0xd241ff8b6f103e 0xd8c1e3832687ff 0x682603c34101ea 0x12ac2224c098222) (w 0x145c5fc8a709817 0x158442d8b7497f3 0x228c1cc82390a2e 0x2c2a606c2390ef6)) (q (w 0x2c2e5b78b7f0742 0x227426a8b551289 0x1a1424286211752 0x267c2238a491522) (w 0x216c29d853f171e 0x225428b8bc9163a 0x2e3e03e80d296ff 0x19ac33886411741))))))) (q (q (q (q (q (q (w 0x1b345bf889a9743 0x303445186cf111a 0x2fe435f4b7f8732 0x2dfc1cc8c0d0d22) (w 0x19243764b7f8472 0x1b345fd889a9793 0x2dfc1cc8a990ada 0x2d4a5fcc8a30472)) (q (w 0x25c45484b538b6e 0x2ba43af87d916fa 0x16c420381b7111e 0x24fc2c2846f103e) (w 0xdcc54c856d0a2e 0x2df62db8ab292e3 0x15b45fc89710d8d 0x223411c83991532))) (q (q (w 0x25c65bf88a30d9e 0x8a402b815f16d1 0x172c0d281a1003e 0x14fc22381090b9e) (w 0x195c33a8517127e 0x1c643ce87d50dc6 0x2874574875f0ec2 0x7fc40f883d111e)) (q (w 0x1f8c0db858503d2 0x25c426684d90b62 0x1b3444d8b7d1132 0x1afc363868706e6) (w 0x15b442c889117f2 0x8e45bf83991532 0x2e8443e401f9146 0x180c35f86c70d2a)))) (q (q (q (w 0x2e1400f889d09ea 0xe6454c856d087e 0x4d200fc23916fe 0x160c00f4239801a) (w 0x116c2eb401f96fe 0x173e15882928733 0x195e22e89870a85 0x1d86220869d1561)) (q (w 0x288a43ec5270889 0x16a24b8c0a3013a 0x1f8c41e81c912ee 0x133404389710366) (w 0x224c24884c30996 0x92a4c3c109003e 0x14bc222436986d2 0x195c3d384c8943b))) (q (q (w 0x20f23d3c45b13c6 0x3cc2a14b69834a 0x1e9e5ae845b0f4e 0x21c08481b316d1) (w 0x2926524854296d3 0x18c45bec067098d 0x14644c34b7f892a 0x124453d84c2930f)) (q (w 0x269c4c3853a97f3 0x2fe44a38a71089e 0x7c44987ad1146 0xf1440047ad912a) (w 0xf162a385530a86 0x288a4c3c48d1665 0x227a599cb7f0cae 0x3ea2f6c7ad0bda))))) (q (q (q (q (w 0x1f142d340fb81fe 0x124c4b58a488f5b 0x2d3c40084c30916 0xb9c17486fc8f8b) (w 0x5f40bf8a229493 0x22342f38a911646 0x224c45184910d9e 0x216a5fcc5ed003e)) (q (w 0x14542224bfb889e 0x117c2288a2310b6 0x303e018824a981b 0x1e9e5a78b110f4d) (w 0x2c464518bf916e9 0x262a5fcc6911801 0x2d7457c855716d2 0x289c2224c0188b6))) (q (q (w 0x200427384ed0aca 0x2cfc5a787a70fc6 0x289c28b8c00944f 0x289e3ca8723112a) (w 0x16e4600c5170cfd 0x1a4400f8893144e 0x17b44508b1117f2 0x25c415d80d4944f)) (q (w 0xffc240851b0dda 0x2b44558867f1616 0x15942dc86c30d7e 0x138440087a70fc6) (w 0x16940db8b4f099a 0x7c4498a270b4e 0x2c445fc8691113a 0xffe44a85ed1142)))) (q (q (q (w 0x2b623d3c4a51539 0x2004249883d169e 0x224c0948b770262 0x1692513c109003e) (w 0x2cca56cc7c5099a 0x25e428d847908fa 0x116c2db8bd512d2 0x101c52c87929617)) (q (w 0x1d544af86d5111a 0x1e4e44587950f1a 0x289c3c98ad90b4d 0x226c28b8af90212) (w 0x1aac44a845b1616 0x7c44985ed07fe 0x6fc2c7881e8f27 0x10ea40fc0a5107a))) (q (q (w 0x18542488447163e 0x19fc2d985b91636 0x1e744af89730d0e 0x216444b878b0f1a) (w 0x10ee44c889d0cea 0x16942668a7b0f89 0x145c36c843b0b4e 0x2c443c9801f1126)) (q (w 0xffe2f6889507fe 0x14fa21dc495098d 0x19fa3c9c51b025a 0x216628787c58d26) (w 0x15f2446cbfb0a75 0x24fa44bc51d02fa 0x151c588889994f6 0x17b400f889307fe)))))) (q (q (q (q (q (w 0x278c253866a87ff 0x130a253c4e50bf2 0x2dd4246885b0a66 0x224c5a4856109ca) (w 0x12342614533803e 0x22762728a5c9137 0x228c1ff85330bd9 0x139432b85be8a67)) (q (w 0x143c56484450c5a 0x2a822dfc88d0a36 0x179c4464a2789d6 0x224c2f68b751146) (w 0x14ce29988a3003e 0x1afc36386951741 0x180c24a85be8bcf 0x146c32b85e71446))) (q (q (w 0x2234287889d111a 0x14ce29988a08b7f 0xf3421589e7111d 0x2d3c33786ed05ae) (w 0x2d2440084e50c8e 0x2a722f3c5470aca 0x256c3ca488d9772 0x228e1358670911f)) (q (w 0x7c44986910bcd 0x256e292885a8bcf 0x11144ad85b91595 0x1afc3018b3d09ca) (w 0xacc376495b8d22 0xd043238b6f0cde 0x16e45df8681088a 0x2cf456886c30b7e)))) (q (q (q (w 0x256c34886bf0c06 0x225445085330bce 0x7c44983ff0bda 0x288c01885e08a67) (w 0x111460685150992 0x216c2db898716fe 0x16fe1a183268a2b 0x1c8c5b485170a89)) (q (w 0x1a41e285a70f2a 0x7c44984c90986 0x16e45df84448bcf 0x1844564885b8c8e) (w 0x7c44985e708b6 0x1a3440045e78d56 0x2be44b5810906d6 0x1a0c2dc830d16ba))) (q (q (w 0x1a5c2878bbf0eaa 0x16a422285b50f2a 0x224c2f384cd09ca 0x145430845b5803e) (w 0x4742a245158c7a 0x179e26489710a36 0x179c22d885b0c21 0x20043f184f30a2a)) (q (w 0x1aac2da8b4f167e 0x2a8a28ac01f1126 0x1e543918b690a2e 0x130c03483c50b4e) (w 0x1454275844f0992 0x2eaa1e2c01f1126 0x207c26445b58c7a 0x2cfc3f1844f09d6))))) (q (q (q (q (w 0x14cc5888515078a 0x225400f889307fe 0x1e442d543c58bda 0x2cea28ac65b07ff) (w 0x3cc5ae45338492 0x2be22f3c45b0a86 0x25e22f6c0f701de 0x16aa346c5d708fa)) (q (w 0xea436347e39696 0x2d3242dc601103f 0x12b4222489588a2 0x256e221864e9143) (w 0x2b0c4b8c7910cc1 0x114c2644a2389c2 0x113c28d853a94b3 0x2a8608e815294bb))) (q (q (w 0x16c2561c3f50331 0x15d429d4ac98aaa 0x277c22784c315b3 0x21e400f8893170a) (w 0x16ea00fc3c50b02 0x1f5c1e2487988a2 0x113c29d401f803e 0x156c4f243c58a2e)) (q (w 0x2c4634f86c29617 0x1afa58dc6471691 0x10bc3634b33928e 0x2cee0888ae6885f) (w 0x1bb259fc6e50d7d 0x12c43354b4b8d32 0x16dc4bc4b4d888a 0xd4079820e92f3)))) (q (q (q (w 0x2da622e8542969f 0x2dbe36684911165 0x2dd637a87350505 0xce25bbc28f0c59) (w 0x96c15284a10a42 0x217a0c3c189030e 0x18b4459416782ce 0xa962af854284b7)) (q (w 0xce6248851d0af9 0x14642a284c10af9 0x13061c688b88943 0x262a290c5b70c61) (w 0x2a9c22e85430a46 0x17bc2f8863696ff 0x59e0b481668bdf 0x2f422f8c6cf1149))) (q (q (w 0xb1231bc553071a 0xf6c2114b858e7a 0xb7437a4ba18712 0x164c2224bd185b2) (w 0x13e45094bd58b2e 0xb6416e821a9427 0x5c00a885e97f3 0x303616785de97f7)) (q (w 0x278a5fdc01117f5 0x16dc5de4c11891a 0x305605584ca9827 0x2bb260bca070971) (w 0x306606a80d904da 0x306e1fc83f517f5 0x258617185e512c1 0x25ca60ec26904a1))))))))) (q (q (q (q (q (q (q (q (w 0x2c943c686db12be 0x217a2d2c5e50b4a 0x2e1a592c0a3013a 0x2ffa5c3cbb70b6e) (w 0x1a0260fc85f133e 0x217a610c31d0d2a 0x2fea611c0ef152e 0x1112612c39d0746)) (q (w 0x30a62c58c2788a2 0x1ef418b86cf0b89 0x18b219ac3350e96 0x1594406474b8962) (w 0x206a3dec37d13fa 0x28c2644c2b83aa 0x1bac1e54c2d88ba 0x2e365c686be985f))) (q (q (w 0x2abe5578b9b1561 0x269a5cdc3470651 0x2d3c2a14c318212 0x1d141634c338a76) (w 0x130c51389a88e8b 0x27c64f884269353 0x302a61ac0f10425 0xc9a605c57d0a4a)) (q (w 0x1a1433f8c37868e 0x264628d89909873 0x118a4ddc9bb0991 0x2a942a24c3b88e2) (w 0x1a1261ec519154b 0xd1c3424c3f8a2e 0x29321a3c5170cfe 0x145c61c4c41853a)))) (q (q (q (w 0x311656d8a9c9887 0x92a4f8c37d13e1 0x175e2eb85e104d2 0x311e1e981d30849) (w 0x1fba3dec7bd1159 0xb8c170890d09e6 0x29460bc8a509893 0x312e29f8aa31889)) (q (w 0x173e31885cf0c51 0x1782626c12b0ffd 0x11bc6054c4f88b6 0x314e26584c718a3) (w 0x175a62ac4550889 0x12443184c5788b6 0x8dc1178a4c98b3 0x8de17287e6845f))) (q (q (w 0x121462dc6330c59 0x317e39a86f498bb 0x131c22784ab0a15 0xb8c5b3450b8996) (w 0x2a544dd8af896cf 0x1cf416149bb88b6 0x318622d85de8e7b 0x318e23e84730a85)) (q (w 0x31963af89eb06b5 0x30ea1a8c6e906a1 0x30ee2a2853f0066 0x319e24784b10c5d) (w 0x31a601880330bc1 0x31a42a285170b79 0x11546224c6b8066 0x316a636c5450a7e))))) (q (q (q (q (w 0x8d44844c5b84f2 0x29962298a6498df 0x277a638c5f90bb1 0x180c3354c738b26) (w 0x18bc1e1832698eb 0x190c37684a50686 0x1a0433f80f91692 0xfc437643438d22)) (q (w 0x26c41a087cf0c8a 0x3e41a186c315a2 0xd0e34886810cfe 0x1f7a1e1c4d91421) (w 0x1fb2508c08d0132 0x31de50888470112 0x145263cc4d90cc1 0x31bc456451589aa))) (q (q (w 0x135460b85aa98df 0x210c0e487e8982f 0x58c4144c7b91ae 0x20c263ec8c1108e) (w 0x31fe465885102c6 0x18aa640c1111441 0x21642224c838c82 0x321626a84b890b3)) (q (w 0x1354643c2e311a9 0x210a32dc65b0cba 0x1e62644c8d50132 0x218a645c0150022) (w 0x323600b80150022 0x5c00880150f11 0x324629786a4991f 0x5c4334c938dda)))) (q (q (q (w 0x194264ac011002a 0x19463368671095a 0x17823d6c7ad0d69 0x16dc2ec4c978b6e) (w 0xfc43228c929933 0x32763ce85cc9937 0xa1464fc6450c55 0x135c27089009943)) (q (w 0x20604080dc9947 0x25ba652c4f50ce1 0x1a0a653c1db09c2 0x12e235ec53f0d7a) (w 0x18f43364ca98fb2 0x32b628d8aa49957 0x12662be8adb0931 0x32be1cf83a50021))) (q (q (w 0x212658c6910dd9 0x32ce06980db095e 0x193a65ac0691521 0x4d2327c6ed0962) (w 0x213a65bc53f163a 0x13f42224cb98c5a 0x198c2814cbb89ee 0x142265ec4ad08f2)) (q (w 0x19b2283c507087e 0x13542d4450984d6 0x33062f2865c997f 0x11c0a94cc385c6) (w 0x19b2663c1f9198b 0x187c65c4cc98bf2 0x1f6416284b9090a 0x16a43ca878b0e0a)))))) (q (q (q (q (q (w 0xbbc155883d18ee 0x206c0ea8bab05ae 0x212426686490b1e 0x1f7c275884709f6) (w 0x12ac2824cb989fe 0x32e665c8a709997 0x1bb2666c5871139 0x29c2667c69f07da)) (q (w 0x334e3388cd18c06 0x169a331c6631665 0x1ff442181dd111e 0x151c2b58373073e) (w 0x335634f86bf0d82 0x21244f2856d0d7d 0x334c16b866519aa 0x1a7c66784b10cc6))) (q (q (w 0x1b1c37285088cc7 0x19ca284c60515a2 0x251c302826b1636 0x334c5e686c099a7) (w 0x14263028509128e 0x323a5e6c6d110a5 0x214a284c6630a12 0x210434886638da6)) (q (w 0x1afa284cad10a12 0x18f43764cd38d3e 0x323c6688cd299ab 0x2c6c33545098a12) (w 0x14266688509128e 0x300258dc4ff0889 0x11c44b44cd38c42 0x4c2e74cd788fa)))) (q (q (q (w 0x8fe120823f064e 0x1a1434a8b15191e 0x1762120c5b70cfe 0x2c5464785fd047e) (w 0x2edc3188b870562 0x3c4636423f8b6e 0x3e466dc0f519b3 0x337e230878899bb)) (q (w 0x1e2266ec06f19ba 0x338e2308ce18a36 0x16dc0378cdd0d0a 0x147424b878899bb) (w 0x144c66d8cde99cb 0x1154222883b092e 0x336e2db8cdd18ce 0x2efc33f869b047d))) (q (q (w 0x16dc221883b0a1e 0x8fc5d18b44847f 0x2edc2db846119c6 0x18c4548806b19b6) (w 0x35a11fc5b719b6 0xb241618c7705ae 0x136433888509747 0x35c3ef8a110976)) (q (w 0x8fe22a823e99b7 0x18042ec80390481 0x16dc5db82b1191e 0x1114633848f047e) (w 0x16dc11f86950d26 0x19fa01ccce308aa 0xe62db803919c6 0x323c32289b31405))))) (q (q (q (q (w 0xd0c34083191672 0x18c2120c5b70d22 0xe4145862b19a6 0xd943634cd38b6e) (w 0x111423885ff17c6 0xa2c6338cd30d26 0xe418c8b39191e 0x2ff21b2c5b7047e)) (q (w 0x111423885ff0822 0x1a541938b1518ce 0x4c00685b70d26 0x30041b2823f0072) (w 0x275c5d143658b6e 0x20f4131826719b6 0xa3c0308c8f146a 0x8ac42382790562))) (q (q (w 0x20ec6338c5480c3 0x18258ac5b706ca 0x2edc535845b088e 0x323c30085d900de) (w 0x90401c8b150516 0x8fc1b286810d2a 0x28bc59b40618b6e 0x98c030863f088a)) (q (w 0x2edc64786010bb2 0x1a5458a806f0516 0xe41b286811076 0x111201cc5b7047e) (w 0x2e1a030c63f0bf6 0x1a640308613087e 0x1a0441d8695047f 0x2edc2eb8c8f0632)))) (q (q (q (w 0x34037828f0516 0x25a42db85e104d2 0x91c3c443658072 0x19fc340829301f2) (w 0xa4a58ac6951842 0x3e418e8789048e 0x8fa5d1c67f0d02 0x323c58a8ba30d36)) (q (w 0x178413482b10c4a 0xd9401c89690b6e 0x9142078292847f 0x1d1c5e882c297fb) (w 0xd7c1ad80e7062e 0x1acc3e487050eaa 0x20e4203884306fe 0x20f414983af1096))) (q (q (w 0x8ac4b485e30cea 0x2154343832d04f2 0x2c545d18bfd107e 0xe42f08365044e) (w 0x91c67040e78b6e 0x1a6c34c8b4501ce 0x17841138b151746 0x39e1b280390b6e)) (q (w 0x3e43e5c7cb0f11 0x1aa435c8c32962b 0xd9458a86811076 0x39c64786d90512) (w 0x25a42db85e104d2 0xc8c2eb46b98072 0x1f2e2f087cb001e 0xa241b2828517fe))))))) (q (q (q (q (q (q (w 0x178413480e7191e 0x2c5601c89690b6e 0x21225d1ccb90cdd 0x211c3fe884313c2) (w 0x31e41c2837f09c2 0x257c3d886b30cc2 0xb94161873f12da 0x92406b883f0fbe)) (q (w 0x11e4240878918d2 0x2e8c4288613162a 0x1ae442b869110aa 0x1f2c34086850d0e) (w 0xabc1428289107a 0x8fc0738c8f0556 0x8ac2f1827906ca 0x25a42db85e104d2))) (q (q (w 0x1efc2e240e78072 0x1acc16d86fd0a9a 0x1f0c32e89a50d6e 0xd6c3a889eb1462) (w 0xd40ab87fd070a 0x212c41c82bf0bae 0x55e41f85e10456 0x55c41e824719c9)) (q (w 0xc3418c8341068a 0xcb434c867f0d02 0x184c3468c8f0902 0x18f4322885510a2) (w 0x178c33a86d90482 0xe44b485e104d2 0x39c31586330c62 0x104419341578b6e)))) (q (q (q (w 0x28e211fc227048a 0x35c3ef8c7705ca 0x178c3e58a6b092a 0xe42f0822b12d2) (w 0x39c31586330c62 0x317a120c83d0b6e 0x16414183790706 0x1d5416182c706b6)) (q (w 0xb9432e87bb0e0a 0x175c63480d70fbe 0x9041d78321107e 0x1a04186823f107a) (w 0x110423c84810d52 0x212c41c88550c26 0x9a411585e30c2a 0x18cc01c89690bc2))) (q (q (w 0xadc14c822710a2 0x55c63386530576 0x1662db80e70c56 0x25a402c85ff10b1) (w 0x16dc0738c670072 0x323c34d8bba80b3 0x9a402c8c8300c2 0x18ac01c89690bc2)) (q (w 0x20ea02cc5b701ce 0x320c0308c8f063e 0xe44b485e104d2 0x1642db80e70c56) (w 0x1104349897882af 0x9062ff8444847f 0x323c322823f168a 0x9a407c831f0cfe))))) (q (q (q (q (w 0x18ac01c89690bc2 0x1642db80e718ce 0x1914354405982ae 0x1a64329423f991e) (w 0x11142ff823f044e 0x55c02c86811076 0x9a4073862b18ce 0x16dc01c89690bc2)) (q (w 0x16620a824e8073 0x131a073c36f0a85 0x1b3c42b41578922 0x11e4309423f9082) (w 0xabe2a987fc848b 0xaee29d84731631 0xc6633085ef0cbd 0xc7e21f856913a9))) (q (q (w 0xd9617e82f7191d 0x19fc078836b186d 0x20ec5de850f0a7e 0x171601c88528a9b) (w 0x1f1a2f7c1b91811 0xe7c6578015002e 0x11cc363469b874a 0x105c42046b98a76)) (q (w 0x77c42447bf881e 0x56a3e5c99d0fbe 0x1fc066883d92d6 0x308c06284c690b3) (w 0x251c4b58c2d094a 0x31621988590332 0x56c01480d11845 0x21640cc80c502aa)))) (q (q (q (w 0xbdc5fd40c58866 0x12a4263485985fa 0x26456980d51156 0x169a254c88b010e) (w 0x2b5c0d149798f16 0xbec57684c8933b 0x26456984a91156 0x102c4458431010e)) (q (w 0x1d2a254c40d107e 0x9e413e88b30f4e 0x68c38f8741058a 0x222c16b81630372) (w 0x2294206883f0816 0x12a421f8803080e 0x135445549e18aca 0x16bc4104a39916a))) (q (q (w 0x278621f89e115db 0x2d2258ac0630109 0x139c45549e193c2 0x139e445809915a6) (w 0x96a4f0c94713c1 0x1c14162827904fa 0x128c25686610f76 0x287444584e7099a)) (q (w 0xb5c23c8669116a 0x2294206883f0816 0x1b1c2f186c3080e 0x22da12dc42d13c2) (w 0x139e34a84a38da6 0x19a620388a517f6 0x2e8e2708c050cc1 0x2eee17a87e50392)))))) (q (q (q (q (q (w 0x20fc16b88b50cd2 0x9bc2f186c3081a 0x16c4456842d0d8e 0x19a621889e104b6) (w 0x180c350c6a10889 0x1b1c361866910b2 0x22ea334c42d13c2 0x139c42c4bfd8d9e)) (q (w 0x68c0b18aec89cf 0x42457a882095db 0x12a44558155018a 0x222c2158aed0132) (w 0xc1c1a98669087e 0x96c273826f044e 0x278436186c70862 0x20fc20388a5085a))) (q (q (w 0x22ca254c40b081a 0x135431a88ab1822 0x1c7c51886610cba 0x301604c81a68c6b) (w 0x66408488ab02ba 0x200c03f8155018a 0x12a40df81c51042 0xd4c18388bb0c6a)) (q (w 0x10ac16b82270d3e 0x19a421f860f0bc6 0x22b427388b504de 0x1b1c218825b0b62) (w 0x229421689e10d86 0x222c206883f080e 0x2eec5fd40c58816 0x22b427388b5018a)))) (q (q (q (w 0x178c137825b0b62 0xb5c4f086c30d8e 0x103441f842d0862 0x1f92062c407114a) (w 0x2fec17a825b9746 0x12a642c88b505ae 0x96a273c9cd0b51 0x22d416b84a905f6)) (q (w 0x280c251425b90b2 0x9e413e86331166 0x1d0c3dc82c50cbe 0x2b4c3f284e109ce) (w 0xbec5fd44a99116 0x1794458463585ea 0x22d416b825b0952 0x208212dc63510b2))) (q (q (w 0x160c5fe44a98b0a 0x101c452825b115a 0x103441f80c51172 0x12a4456425b8816) (w 0x20fc12d81c90376 0x96e31a87e5081a 0x22942ad89e517f9 0x12a621885b1080e)) (q (w 0x5540688029009d 0x32ec18340d182b6 0x16445fe415589ea 0x229420584a902aa) (w 0x96c1138225080e 0xc0418c88b482ab 0x1c8c5188aed15a6 0x7142d687950f1e))))) (q (q (q (q (w 0xb5c457885d1152 0xc6406888028633 0x1334220851f0a62 0x4040ad40d1928e) (w 0x12a604c88aa8633 0x30c457881a509da 0x7142d687950e46 0x167c23d83191006)) (q (w 0x10b445d80d1088a 0x101c452840b1116 0x96c19682251172 0x22b4218840d107e) (w 0x251c26680c502aa 0x163c41040c58956 0x20822d6c16301a3 0x7140df88030632))) (q (q (w 0x133423d8c310b86 0x251c06285ad14e2 0x96c20388a5085a 0x22b4218840d107e) (w 0xc043f240c582aa 0x16a465f84d7116a 0x22945388bfc8cd3 0x3cc59247b9880e)) (q (w 0x132429d854312a2 0x151c455844f0cae 0x103420585a70cd2 0x19a60628155115a) (w 0x21c04c8a0b1155 0x19a43ca87230346 0x20fc205888b0f72 0x2ff2062c0c5081a)))) (q (q (q (w 0x101c45280c50b5a 0xc62062c40d107e 0x20842d780470ac6 0x7140df87e51006) (w 0x55445680c50392 0x103441f825b085a 0x26460b40c58862 0xf4c0eb89d282ab)) (q (w 0x15ac1d0831884b7 0xd240d781988b5b 0x6be080831902a6 0x19a608c811f10bd) (w 0x3121a8c52f06a1 0xe5461240c58812 0x21663e58c7a8f73 0x1f3a090c1210cd1))) (q (q (w 0x19e419a4669802e 0x1ef620e87bc866b 0x1ae23e7c2271935 0x7840d746b98ac2) (w 0x786103822e835f 0x31aa117c5c10bd5 0x3405a45eb805e 0x77431b40b38166)) (q (w 0x244c0df8836816b 0x20ec35486808c6f 0x274e0178b889077 0x2786006800f0301) (w 0x314a505c2f31949 0x7444124ad38922 0x17645f1861295db 0x24a42f2893c95e3)))))))) (q (q (q (q (q (q (q (w 0x18a403782929713 0x2f1c2fa4ba38c56 0x1fbc26c88f88beb 0x21342f288549777) (w 0x18ac6338652978f 0x24942f2893897fb 0x5400b87c09813 0x19f42be4c118022)) (q (w 0x3bc09a4c258b7a 0x30de6488bc89863 0x4400a80170429 0x31e600b820e98d7) (w 0x240a293c5270d4d 0x1552353c7f709b2 0x14bc5574c7b8916 0x32462f286b2955f))) (q (q (w 0x1bea64dc5171639 0x2d6a652c16102be 0x11c454e4caf892e 0x1a9254ec53f0a8a) (w 0x1a963278c9312b6 0x256e2dc84610bbd 0x15f265cc2e50fbd 0x111c49f4cd3890a)) (q (w 0xc5618a835c99b7 0x3376035806f1521 0x1082626c12f1899 0x5c3ff4ce193d2) (w 0x1f1a671c011002a 0x339600b80150022 0x339e00b80110421 0x5c00a801110dd)))) (q (q (q (w 0x23f411a88aa99d3 0x1b04373866c99d7 0x1b1c4a3867099db 0x33c617e860519df) (w 0x1b02677ccd119dd 0x33ce67786ed0cca 0x339267ac5f914ad 0x322c1088a6f0da2)) (q (w 0x31ac00b80150022 0x33c467986910d3e 0x3232677ccef05ee 0x280464583e90da6) (w 0xfec00b8c6b0cd2 0x1b02678ccef07ee 0x181467646c18d22 0x33b66778cf105fa))) (q (q (w 0x339436a84071919 0xe941cf863d0c92 0x29bc34d4cef99da 0x8445008c8b0da2) (w 0xe7c1d28c6b0426 0xfa4376469b99da 0xe7c008869a9403 0xe9400a8ced074a)) (q (w 0xe7c00b8ced073e 0x2f2234dcced074a 0xbdc676866d0d76 0x1a6e677869b07f6) (w 0x232235dc08d1205 0xc2a676c6d30da2 0x44438430b846a 0x1fba677c015002e))))) (q (q (q (q (w 0x62678c1c1038a 0x5c6454019802a 0x33ce11a8a249917 0x231c42081110112) (w 0x12e267bc8050fce 0x249a4ebc2c513ae 0x312a67cc8b9046a 0x11f449f4cfb8a2e)) (q (w 0x11dc49f447d88e6 0x124c15d4cfd88de 0x1a0c2e980f10426 0x14bc5658c9b127e) (w 0x2a4423e84450f4e 0x33fe28b8adb19f6 0x340665f809912ed 0x19de35986770b99))) (q (q (w 0x26842e686871575 0x257c37f8a930d66 0x340e1448c9e9577 0x1092682c5170d05) (w 0x70c2114d0785c6 0x49c1084d0986fa 0x26447c4d0b823a 0x343e04c8a249a1b)) (q (w 0x344617080891441 0x250e544894311bd 0xc12544c26b0609 0x344e06c80d504da) (w 0x34561d083a919d1 0x345e1be8a7516cd 0x28524e2c1e71389 0x2240d14a158c7a)))) (q (q (q (w 0x2e761c68b9c9a33 0x18c2440c3db1101 0x153c5824d1b892e 0x1acc370865c960b) (w 0x347611a85cc8dc3 0x2c8268fc493169d 0x124c2634d218922 0x12445934d23813a)) (q (w 0x34960358180964f 0x349e31f848d0c59 0x18fc694c48f0c59 0x34b62c98cba9a57) (w 0x34be2cb85690b62 0x34c630884730cd5 0x1c64699c78b197d 0x34de65d85b09a6b))) (q (q (w 0x32aa69cc1170ddd 0x1540c44d3b8bfa 0x6265d58a7080ab 0x34f638c83b90341) (w 0x34fe1d486050d91 0x180c5178b3f1755 0x174423385f6967f 0x28bc59744678b9a)) (q (w 0x45469c45f78cde 0x119e1148466965f 0x159a69cc5670b61 0xd0a6a0c5b10b2e) (w 0x2b8453e4d438b6e 0x25404786f89a8b 0x352631e866e9a8f 0x1bd22fbc52b0bed)))))) (q (q (q (q (q (w 0x13bc3384d4b965e 0x353e4cb82c49a9b 0x18c4535806b18a5 0xaac15b862c9aa3) (w 0x19c43258b409aa7 0x13e458d464b8cde 0x1bb2325c64b1637 0x29f25a0c34d0692)) (q (w 0x13fc3384d5589fe 0xc8c5ff4d578bf6 0x35661bf882097ff 0x16aa40ec81d062d) (w 0x111c2ef4d5b92ee 0x2c38981649abb 0x1c4e4cb82c882cb 0x133406b4997834a))) (q (q (w 0x82c074881c9abf 0x1b34365892c81d3 0x35861f08828903b 0x11146b1c6090d8d) (w 0x359e240804e9acb 0x328c3f684d50fe9 0x35a6366890a9947 0x22ea6b5c74d06b9)) (q (w 0xbfc3384d6d8d9a 0x20fa6b7c4f30c0a 0x130440144a98952 0x2a2c40344c194aa) (w 0x8ac6ae4a8b94aa 0x35c604c81a49abb 0x1b0a673c01519cd 0x1e2a6b9c69f0742)))) (q (q (q (w 0xf7410d4c9d993a 0x2654212838b0712 0xbfc3344d7585c6 0xb8c4864d7785f2) (w 0x23fc36889029af3 0xb840468a4e9af7 0x2cc6598871e9afb 0x2f0603786251781)) (q (w 0x32fa595c2e31655 0x2c0a6bfcb2b0f22 0x32223c8ccbf0f22 0x25c465f4b0385c6) (w 0xf8449b497189aa 0x273c4ca4d819062 0x1d3c4d049cf997e 0x2534574474f8592))) (q (q (w 0x36162fc86c69b07 0x36026c3c04501a5 0x626c0c423132a 0x232a00cc011002e) (w 0x240a6c4c9370d9e 0x2cbc5e84d8b8da6 0x10d421b88749b1b 0x292e52583609b1f)) (q (w 0x5426c8c07501a9 0x32fc45a4d93808a 0x75c0ef87dc9b2b 0x24dc366892a9b2f) (w 0x366e29881529b33 0x24126accd591069 0x30426cec8ab06fe 0x56a608cbfb06fe))))) (q (q (q (q (w 0x5c3db4d9f8206 0x1eba6d0c0150022 0x368e00a8011002e 0x194633682b90ca1) (w 0x35926d2c26702b1 0x6fc4124d658ec2 0x36a636988bc9b4f 0x208a6d5c2ab19cd)) (q (w 0x1b544964dad837e 0x30da6d7cced119a 0x1b444984db187f6 0x230436a88fe9b67) (w 0x232c64888ce9b6b 0x15943974c91918e 0x233c36a892e9b6f 0x213c36a88409b73))) (q (q (w 0x6fc0e487dc9b77 0x32e665c88509b7b 0x2342464c6cf1191 0x215a6dfc6d50d9a) (w 0x1b544594dc18c6e 0x1b3442b4dc3914a 0x1f7a6e3c84f1b8b 0x2102615cdbd1856)) (q (w 0x232a6dec8c10132 0x6fc57a4237846e 0x323436788889b93 0x3736367893a9b97) (w 0x1b2c4664dcf8da6 0x264a6e8cdcf11a2 0x20aa4c9c2790c66 0x16ec5e14dd38376)))) (q (q (q (w 0x375e24b821c9bab 0x37660e581c5100d 0x376e0e581dd0ff9 0x37760e281bf0ff5) (w 0x37743fe81d11035 0x202c2a989049bbb 0x2f365e6884e9bbf 0x236a6f0c553119d)) (q (w 0x2243f34de38bca 0x20642a9893c9bcb 0x37866f088049bcf 0x16a46ef84d512ad) (w 0x1ff26f4c5a10b4e 0x1f6a6f5c1c903b6 0x37ae6f587df038a 0x4160cc85310209))) (q (q (w 0x37b60f982f50865 0x23226f7c3f51915 0x12442e748c99b7e 0x24ac36a88ca9be3) (w 0x36c61138db09be7 0x24ea6fac63d1745 0x24c26d9c81d1b66 0x37a26fbcdbf1192)) (q (w 0x15f40ae81a112ea 0x68404c8c7c92eb 0x2ef45a24c7d834a 0x268e29789a29bd3) (w 0x37b26fcc52f0d51 0x17542a24ded87f2 0x37ee34685428bab 0x37f657c845b0cfa))))))) (q (q (q (q (q (q (w 0x8526ffc4430ae5 0x278a700c12d0266 0xfe45e24e03899a 0x240c26b87f6978b) (w 0x233c367893c9c0b 0x37ee22d8dfa9c0f 0x9145ae8d1f13c5 0x2bc422d83990d1a)) (q (w 0x1a362488884848b 0x10ca68fc4d51ab5 0x32a20f9c3e703e6 0x356e3c58ca989ae) (w 0x18c2704c45b0a85 0x4463c4e0b8522 0x2b544654c79802a 0x151423885729c1b))) (q (q (w 0x116c4c545738a7e 0x7bc5e284329c1f 0x5bc0b982149c23 0x125c5ed4e138d1a) (w 0x38561728a2297b7 0xb1270bc49113c5 0x7bc21949ad935a 0x5e467d4e1987ce)) (q (w 0x36423d80509c37 0x1aec3fb4e1d81a6 0x232636c88c88d77 0x31324a1c2bf1285) (w 0x1a6c6d84c4d8246 0x17d62e085f49b63 0x34ba61bc227186d 0x71c6884d2f83da)))) (q (q (q (w 0xc3e105830e9a23 0x2c5a325c2f90c95 0x135c25c4b1783ae 0x38861588ce69c3f) (w 0xa52511c5e51445 0x111c5664e238556 0x389e36987e69c4b 0x1b4c4024e298fee)) (q (w 0x2012716c8151c57 0x1f72717c8110daa 0x2bdc3fe4e318382 0x215c0dc883695ef) (w 0x21440dc88309c67 0x38de2b485b09c6b 0x38c271cc3f50865 0x25ca718caf70372))) (q (q (w 0x212271dccc112ca 0x30ae61587ef1ba6 0x24da6e9ce351025 0x1b2c49e4e358d96) (w 0x38fe0dc882a9c7b 0x1f6a720c4471715 0x131a721c55309c2 0x16c2166c62d059a)) (q (w 0x2c62722c55b19fa 0x391e28b85810aaa 0x3926084815d19f5 0x313c6fd82690489) (w 0x6e441942458732 0x155455b4dfb902a 0x2d1227bc4f71976 0x1f7a55bc5171596))))) (q (q (q (q (w 0x38c457b881b039a 0x198e331884095ef 0x323664686d31915 0x38c649286d3118d) (w 0x392e46186d3121d 0x21544248a230fbd 0x393636988ca9447 0x1b4c4674e4f9266)) (q (w 0x242a729c9391ca3 0x84272ac8c30daa 0xbec2194e5781de 0x145c24b89749cb3) (w 0x396e24b8a9092eb 0x15ca5fec21117f9 0xc8c09686830a5a 0x27fa296c51b0f26))) (q (q (w 0xe344b04e5d825a 0x219c3d787ff1cbf 0xe343ff4e618f2e 0x376c4214e6390ce) (w 0x76c3f44e659bb2 0x36c0c880d683b7 0xb0c58182c88323 0x26546f186b69607)) (q (w 0x1e543c6876912be 0x7744024de38b56 0x8941274e67917a 0x93e4d18df906e2) (w 0xdac734c52f0d05 0x12c4735ca9d0b3e 0x3374548862d02e6 0x39846fb8517092e)))) (q (q (q (w 0x7c20b852d1cca 0x103c6e885a10812 0x1b3c6f34e61882a 0x39862078e611bc2) (w 0x2142736c6dd13cd 0x3742737c1cb082e 0x1b3c45e4e71881e 0x105c42b4e7391ca)) (q (w 0x38ec36f89e69ceb 0x1b7e3678e6d118e 0x2a947098a1713cd 0x2344094851719f6) (w 0x7c73982e30dbe 0x398473884091bee 0x1b3c73a46df881e 0x39cc36f81cb0f7e))) (q (q (w 0x362420a8409081e 0x151c5ee46df881e 0x1b7e7308e710dbe 0x14e453884ed0989) (w 0x384e04e84930afa 0x258470a838d0fb5 0xe346884e3b8bca 0x38ec40787f1109a)) (q (w 0x398638c81a49c77 0xb8c26a80990d5e 0x1abc0448e609cdb 0x154c1718e430fb6) (w 0x390e22789fa8d5f 0x347a39ec73d0849 0x1fa470988d51912 0x210c2f285531c2a)))))) (q (q (q (q (q (w 0x347e08488db100e 0x1ff47098e6d1015 0x42471d8961071a 0x39b47098dde9cc3) (w 0x4242a987fd0d5e 0x384c73688fc8d5f 0x1abc71d8e61109a 0x1b7c20481311a3e)) (q (w 0x1f72357c109003e 0x347e3f3858f17c2 0x1982357c1290d5d 0x27421d43ff87fe) (w 0x1b4c67d88e08877 0x398636988e09c77 0x36ba71dce3b1179 0x39b6249843b1522))) (q (q (w 0x163c414cbe11051 0x135468f8e6d1182 0xb8c70a83ff099a 0x362c4604d1f8bca) (w 0x29ac4b88c531b17 0x145c2dd8daf092e 0x179468f85470a7e 0x279a68fc01f05c6)) (q (w 0xb8c50cc58f1432 0x145c36989249cdb 0x231c73685470a7e 0x10243578e3b1a3e) (w 0x1abe207801f0dbe 0x23720edc1db100d 0x163c4124d1f8daa 0x38ee20b8843037e)))) (q (q (q (w 0x105c736c58f1035 0x38ec73ac1d70396 0x1abe36f84090d5e 0x154c403812913fd) (w 0xce44704e3b8a8e 0x39de36a86d311ba 0x1b4c2be851d11c1 0x322446a8c17090a)) (q (w 0x7c20b8e3b1cee 0x38ee2048867117a 0x66273bc0470b39 0xe5c00b807d0802) (w 0x3f473b81510722 0x210c08d81bf104a 0x6dc20b8e6510b2 0x168420488671c76))) (q (q (w 0xe46357840f0dbe 0xe5e07e81ed02a1 0x202c71683391c5d 0x83c1b843399cc6) (w 0x37c46d744018426 0x2a142dc4e3b8b76 0x38ec191851d0d0a 0x1b4c67d89029cc7)) (q (w 0x4a42008e631182 0xdcc1c684d50672 0x1794171896107fe 0x33ec6464339803e) (w 0x87410f82210252 0x151c2a98e5d0ffe 0x1e4a19cc4090672 0x1b4c4928a190a8e))))) (q (q (q (q (w 0x1b7c19c88c70f2e 0xe4417186af081e 0x1b7c1c88e75003e 0x135421d88d48673) (w 0x42c1c74391899a 0x1c940d18d470eae 0xb7c16d87230436 0xffc55687950676)) (q (w 0xe442d587e31bc6 0x23644698e150fd2 0xcee46d85e510ca 0x151c2a98bdd100d) (w 0x23840bc88430676 0xd5c36a86d311ba 0xcee45e815d003e 0x23521c7c5470a7d))) (q (q (w 0x133426a8447159a 0x16cc34387e312fa 0x237447086850d06 0x3dc1c786d50da6) (w 0xcec43380f501de 0xcee46d85e5117a 0x210c0df81731049 0x210a1c8c33b082e)) (q (w 0x5dc0b786af9b4e 0xcee19d839110ce 0xe466dd8157108d 0x131c3abc8291181) (w 0x17941ff84cd09aa 0x1940b9806d05c6 0x102400f840f0676 0xcec1718a190672)))) (q (q (q (w 0x102436f801f081e 0x22644ba48298672 0x4a43fe8e2d1c5e 0x18c46d748998212) (w 0x226429f85170b76 0x5e441485470aa6 0x103c19c806d00d6 0x4a43ff48298dbe)) (q (w 0x38944be4bdd81de 0x1a0c2d985b90d0e 0x3dc3ab8e3b0d0a 0x10023abc18101ea) (w 0x2f7420b875702de 0xdcc1c684cd09aa 0xb8c2f2896107fe 0x100600f82e31432))) (q (q (w 0x145c43186d30f31 0x154c5ee838f01ee 0xce419d88290802 0x100620486df081e) (w 0x1d5e20b81731035 0x105c3c4816f1035 0x10040eb81cb0eae 0x103c20483390676)) (q (w 0x24ac72d89328673 0x103c46586d50da6 0x33f4538433b8672 0x24cc36a892b02ae) (w 0x2672200c8cb0da6 0x383455247578132 0x2e743ab85471132 0x2640d187190ebe)))))))))) (q (q (q (q (w 0x20c41e984011202 0x1940bc817310a2 0x7c36f833b02ba 0xce4465840911be) (w 0x46c67d433b881e 0x20c41e980b51026 0x237c36989330b1e 0x10063d788cb0812)) (q (w 0x2fe43918d470345 0xe242d38be10f2a 0x20c434383d313da 0x5dc0b7868310a2) (w 0x3dc1c786d31266 0x10040ae80f501de 0x1b7c19d87af01be 0x21ec20488df003e))) (q (q (w 0x103c465891911e2 0xce446f8e6f0672 0xa3c68d43398812 0x100628786828677) (w 0x238236fc1ed0331 0x36ba3abc8dd0da2 0x2302414c5b917fe 0x105419c48998da6)) (q (w 0x75c0e5881a8673 0x72c42346af8d5e 0x72c3c4496191aa 0x396c7294a1990ce) (w 0x394a5cec40f1b72 0x1f04096840f19f6 0x25d25cec339173a 0x2a740ab81090252)))) (q (q (w 0x145c538843f19fa 0x25d6032817910aa 0x14b45eec58b12d5 0x24f44ba87c10f26) (w 0x233c6dc8e530d9e 0xce42d08b9d081e 0x72c20b88548a5b 0x102419c88e30a5a)) (q (w 0x1be0378b7c8673 0x30da296c7e10889 0xab66fa8a6f055a 0x8841098a6f1075) (w 0xdc23e0c2150422 0x32ac515826904e6 0xdc458387e18c7a 0x12eb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14647012050793696149510),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,810742502202146832),(15,1425454),(16,100957333674368742474727496),(28,1094503917570736158),(42,85835946946058649289744395),(44,1035928530884812934),(45,55497419007051623021921723318199173186),(48,8892398125847945208020),(55,114363102224523),(64,62871706577759590912499848),(89,927837191354318991),(90,544988885588344857),(98,12953460790),(104,139100435169308),(115,118760544854183),(116,282270278373146871828672757766),(117,534854176828936409132123234440),(125,64383048328715367900954771),(130,465519862336850895076083253388),(144,716156463526002742),(170,279803768576604378913216659487),(171,129206576603278),(178,163425615864559321056148537350),(179,6715331001493094449206),(195,25942769221037435847080815516898551768567796441114),(196,139104396083376),(200,62871116281940435107168392),(207,299598114081900267279946555406),(214,1013428677374107791),(215,65288672696703320975310984),(237,7084234350619175419937),(240,2089335797133173826439968242941962),(249,7121285486749087408273),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(276,194621209395299),(279,2454431560583041301546289728946210),(283,8855274904080005603375),(284,6715326495144419672203),(285,10847144907794660253702),(286,10847144912192706764806),(287,138550948642846),(288,1121524415823773900),(290,1117024664487215311),(293,819750800968704134),(294,1035927981531660455),(295,5111781312434899273377600656031878),(296,1035927981128999046),(297,1035927981531652230),(301,3579028674007930372125),(317,2170465435547780508135207559380998),(319,13872496542212319518776),(320,10994736874783114616842),(321,10994736881380184383498),(329,837765199746654346),(330,1053937981860438154),(331,1053944578930204810),(338,123708346933398),(339,36574286156377732552261664),(342,626472622208528154501192302766),(343,5829855740962542395422),(349,1049465171511754958),(358,71335294263840300300902575),(388,1080969475564880016),(389,31435871654542306642878486),(391,2028404386284037923462673126735878),(394,11437499272096421175318),(395,11289920815357093109778),(396,65288783476248604570755208),(399,1085491218744606873),(403,837769598330101906),(404,1089971177462849682),(405,1089973376620322962),(410,1819518576525467666),(412,9150666050926625734753),(413,129207784300683),(417,9335174031210683580598),(419,16309305525),(423,12684796050),(424,16443654333),(434,8892199937224012447774),(435,837771247530205330),(436,833261599850815622),(455,14094090329),(456,7674683291064813076510),(459,55616380669045303061651592),(460,127558852821199),(481,34155069304946488477171729),(482,133605159985353),(491,7084252354570109820987),(511,34155991763778153507848224),(512,134156727787698),(535,1121523865061171361),(541,1058460275534078091),(542,14499591248083033849922),(548,1139543212648186057),(549,1468216364308684806),(550,1468229558448218118),(563,59822521789457141373682874577469112358),(574,16309362889),(580,1486246156249423882),(588,1053957775351300234),(592,932329795328565391),(593,133053121257526),(595,1121528813870244045),(596,7600878300365559554063),(608,1116992773347090489),(623,13577312604388663763017),(627,235851754373152),(634,132506252378321),(635,123709085106321),(643,1080987069898670224),(644,9335174030106943537182),(645,8855446075510126411918),(650,34156139369260888915304480),(656,1094503917571096746),(659,1135041812513841332),(662,76473708761179823500034248),(665,1040455772629557383),(678,133605831123130),(682,15101272268),(691,136904298930380),(692,123709622419609),(693,136903761952921),(697,9150593983438795243670),(718,16980181149),(722,37783396483986388673036368),(726,75263159357832243644145800),(727,1638557),(730,1139543212648112304),(732,15705358563),(733,16242229475),(734,16242262243),(735,851282596369686674),(737,3579028655864109285398),(738,1058472916629209118),(743,8670987639222433071242),(746,1040456322586566806),(747,8523413684433464967302),(755,127008090218643),(757,128658363768967),(758,127007485812883),(759,10551785325185745502233),(760,102266796220470),(761,2271889873848535090615370251567138),(762,297137347494716228791800496162),(763,132505715474608),(776,9150670557827942711496),(779,63475173277808086433841299),(780,1090003616613032137),(794,7121262966551994310710),(795,9298167905236373741599),(796,9298240006267967496396),(797,2515288693821595256373964144181282),(805,1121528812594897041),(807,9335151511563211866284),(808,9298244509318241558704),(811,118761216139399),(813,911186135677808726171221499951),(817,133053390503966),(820,98968060395688),(827,931039112868091513011654033446),(837,13872496542762679066649),(838,1135039063265132751),(839,14295441555),(845,139104932995265),(848,1121531011081502901),(850,626472622208523650349258932396),(851,8929151952371149840465),(855,864778000343506977),(860,136903292166328),(861,8929151952371149299727),(862,9187573038877945249942),(864,1139547611231748280),(875,1837536825339363386),(879,56825306493165181198278796),(880,7627097172625338603273428251639856),(887,14351864145614343323654),(888,936862532081139847),(889,14499438098204019736582),(890,14315123789751604543522),(891,2312442300355490579888528234397714),(892,14942159955973048975366),(893,15089733908562725388294),(894,15089887040847405711394),(895,3449143),(896,3023169),(897,3514655),(898,3547439),(901,3481873),(902,3547409),(903,3449113),(904,3547417),(905,1292558934397468686),(906,3416349),(907,3547421),(908,3383583),(912,136905573728409),(913,3547423),(914,14499591230488700059682),(915,14647165183078376472610),(916,14794739135668052885538),(917,1783493629810917434),(918,1819522426829881402),(919,1139547611231617208),(920,3186983),(922,3186987),(925,3350827),(926,19647258394225192691089440),(928,3481903),(930,34155991687194967395319822),(931,3186995),(933,129206375235754),(934,2892087),(935,299601136580997818180438376462),(938,3547447),(939,133056612008000),(940,3383611),(942,80273610948675),(944,9335174029561080512725),(948,3547457),(949,3187043),(950,14315123807345938333762),(951,3252579),(952,14942313105852063088706),(953,15052993570294320398402),(955,3318087),(957,16980582617),(959,76171182131347189529133243),(961,3481935),(962,3514703),(964,711649014735487006),(968,4169450606599229530144),(969,133605159788691),(971,1035908187906162790),(972,1089951383434608754),(974,3383655),(975,2941263),(976,7084382990303103352984),(979,14564286664),(981,11142297321521979711530),(982,4464634536726706454560),(983,1080944184179867760),(986,7527100332376132337800),(987,702641815480746012),(988,869296444452053046),(990,8265118726203019632697),(991,12281397278),(992,74962367019223544285446278),(994,1121529913046376658),(995,1053922586415644778),(997,1008893187613794337),(998,118761350127763),(999,9335169527061300076717),(1000,11806208973589243494429),(1001,132505111470256),(1002,3416445),(1003,1843417),(1004,3383631),(1008,5132063720829809803299587362259094),(1009,36574286156395326617550880),(1023,684627416971264024),(1038,16242262141),(1039,1121523865060974745),(1044,1053968769125638291),(1053,9298276039463032750258),(1054,7527100332376132321416),(1068,1008911880251637793),(1069,1121523315305160857),(1071,819735405792378934),(1073,837749804301860922),(1075,864771402066083904),(1077,24181431311140196295327758),(1079,927821796849270862),(1080,1008886590141939808),(1082,23879015370781403396653070),(1084,1089995918286594247),(1086,134704336044232),(1088,123617277192009961460531234),(1090,1135039063265132746),(1092,1135006073687965820),(1094,1139543212648243404),(1095,1589806406348177440),(1098,1121523315976560841),(1099,133604220297363),(1100,113262180851790),(1101,1058460275534569670),(1102,132505379938511),(1104,130306356682952),(1105,1085495067505270953),(1124,15704998013),(1183,16309223622),(1184,8264925050529462878257),(1185,1080969473349263407),(1186,12322934001327489499206),(1187,1777873),(1188,113813011112078),(1189,11142049619144025038865),(1190,2629919),(1191,1445673074652561430),(1192,62871780463815627174445190),(1193,9150621011627119288416),(1194,36574286156372784414244886),(1195,9150666047626010296409),(1196,6420237140058287759494),(1197,1053969871388590215),(1198,1292568830941724704),(1199,3449209),(1200,7600923336364719194145),(1201,1445722008624889912),(1202,3088753),(1203,9150593986187708997784),(1204,1094503917638443206),(1205,14564294809),(1206,3383599),(1207,299615645461932312132019552281),(1208,4169432588351221137440),(1209,13872496542763753201752),(1210,344406966280501673235535675557210951434374),(1211,1589788262728384526),(1212,226505905602592),(1213,127008089825415),(1214,36574286196931022469922886),(1215,8855148803293056737310),(1216,2892079),(1217,34155991687204313848217632),(1218,3481959),(1219,1085496717980852429),(1220,119311240405195),(1221,977397681265098894),(1222,7637749276568598986887),(1223,116562259992721),(1224,133605830647955),(1225,71635164107590728847581198),(1226,11806425149669892284448),(1227,14206428078128464511811598),(1228,8855139778499468304443),(1229,127008089776263),(1230,3579064684661128249358),(1231,1094477525801844870),(1232,11437526296992653131814),(1233,138555110105273),(1234,13577348635934796931113),(1235,14027399318),(1236,1085484072322023622),(1237,72846340956976084891861126),(1238,14508844018487257410519054),(1239,10551974489564368805902),(1240,837771247731761298),(1241,139104596893867),(1242,105561438552128),(1243,1139543212648366288),(1244,914316493377355804),(1245,127007485771918),(1246,136904768422041),(1247,1139547611231568050),(1248,1139543212648317130),(1249,19647258394216945615552526),(1250,1013424278857834649),(1251,1085491219751624864),(1252,12952387614),(1253,7416311780993062305928),(1254,3514721),(1255,34155733428283682287116320),(1256,176478126473248),(1257,14094033031),(1258,1085491219751575712),(1259,24181431311148993462222862),(1260,157786428801056),(1261,86322065752122),(1262,1134987379708313724),(1263,123709286916303),(1264,837756402579759239),(1265,127007553347786),(1266,16980385992),(1267,3579064702805016444960),(1268,1445681871819423758),(1269,3383607),(1270,36574286084320138514333728),(1271,1400655221998616608),(1272,19647073926779507122053142),(1273,1292563332980850710),(1274,1292563883072208918),(1275,2547999),(1276,16645005501),(1277,16980279496),(1278,9150593972441799458873),(1279,14496743571),(1280,1139544861982597307),(1281,1094504467595583658),(1282,19647258394225192422604814),(1283,2892111),(1284,9298280537558256320614),(1285,8892375602350840471697),(1286,1139547611231748312),(1287,2744607),(1288,711647911263723535),(1289,1139543210634641553),(1290,9335137998013805895825),(1291,1134992872366907451),(1292,58034269170230913495998497),(1293,8929061886975671803965),(1294,16443343048),(1295,13208413754460270542886),(1296,19647110820264355939139598),(1297,41210611520316187947307356373102362654),(1298,14508844000472858901004302),(1299,132505044336841),(1300,132505111175335),(1301,9150670557827942449320),(1302,8486340030308973068315),(1303,132505715417264),(1304,3481969),(1305,129206173802669),(1306,1135039063399211180),(1307,11806208971939372072977),(1308,8855364996965891448886),(1309,115462009700441),(1310,6494024117452704669832),(1311,1116998273120780461),(1312,7084261359569871495198),(1313,945868085222645910),(1314,14161641672),(1315,113813010628743),(1316,123616834470152191827386402),(1317,16624574905800796888285198),(1318,2028404384168011861222355525255174),(1319,19647258394225192691040270),(1320,1008893738108371040),(1321,1135030265561317532),(1322,1116976274834137143),(1323,8560329705972183711912),(1324,936862535436583047),(1325,118761349890119),(1326,1094493470600011923),(1327,13872496542762075086873),(1328,36574286124860781162135577),(1329,13208332681418425950255),(1330,1085481323139809415),(1331,129207784136843),(1332,129206509420686),(1333,129207784038539),(1334,13872496541113814548536),(1335,1139543212648317098),(1336,2072776),(1337,13557522579),(1338,1445686270402904086),(1339,19647258430258388293386262),(1340,9335174030111171870889),(1341,16980238535),(1342,1085497268072218825),(1343,132506722107441),(1344,1693488158186602552),(1345,15101206735),(1346,129206710821018),(1347,1080959577744744497),(1348,8855301948225745174700),(1349,1116998270905163831),(1350,118761148981398),(1351,123708951306390),(1352,16309108890),(1353,3449191),(1354,127007486197902),(1355,114363102093451),(1356,1843400),(1357,14094229639),(1358,14094532758),(1359,14094573718),(1360,7969714099905478418568),(1361,14094508182),(1362,1035943376841785478),(1363,115462613680263),(1364,63476243346588149052686400),(1365,118760880169110),(1366,29319698112917294823981078),(1367,623997044472097268399620161736),(1368,9187577558973267247304),(1369,9187523510829668040878),(1370,58337054090517623562469515),(1371,138555110088930),(1372,29319698112917294823981070),(1373,8539496118570289373311757392994342),(1374,136905573728361),(1375,8486186851289478258712),(1376,954875282531164297),(1377,58337349238422802915295372),(1378,16309223574),(1379,112163474841735),(1380,123709018439840),(1381,16309305557),(1382,129206576603334),(1383,136905574121673),(1384,136905573990569),(1385,129206509060238),(1386,131955556220987),(1387,157786428866592),(1388,14497177798),(1389,14094540954),(1390,1094498968359362743),(1391,133056142303399),(1392,127007620407462),(1393,1099011915513651410),(1394,136904298872982),(1395,16926990841650492131688462),(1396,11806479192865420607517),(1397,1085497268139204777),(1398,7084252339176946802713),(1399,1121528813870252208),(1400,9150666051479267508390),(1401,710650428004830577800832614425),(1402,10551803340134145040406),(1403,711654513233231905),(1404,127007687565462),(1405,139103993348301),(1406,1589814654229102662),(1407,29319698112943136233275424),(1408,1292563883072307222),(1409,747778050492341194612722188326),(1410,12987052816778052313120),(1412,127007687368839),(1413,16980386009),(1414,1589832798117363792),(1415,55616491349509745386070151),(1416,1139547609419415733),(1417,1288108110657085462),(1418,918845935957803149),(1419,4612122915974116999197),(1420,1035946675645563080),(1421,132505379938449),(1422,14497235079),(1423,113813011087441),(1424,114363102478471),(1425,115462614106247),(1426,7637771781922016583734),(1427,1085496717913743495),(1428,1121523865061089449),(1429,111225344855148633803726895),(1430,9187577558973267321032),(1431,117570471175457090184601610),(1432,1292595222710714416),(1433,136905574121681),(1434,13208413754460270772294),(1435,1121523315976634537),(1436,1121523315976364201),(1437,16926990841650492131713038),(1438,1121530463808970968),(1439,1139547611097276592),(1440,139104060121269),(1441,1121529911972389045),(1442,9298276039463033012434),(1443,1062978718233223307),(1444,16711885004),(1445,1139544312226742453),(1446,1085495067773894856),(1447,116009685147786),(1448,9187514500330804592840),(1449,1121529913650503881),(1450,184174707867680),(1451,3579028681705518268430),(1452,29319402960531605655117841),(1453,115462278439051),(1454,127008090243279),(1455,133606435250389),(1456,1121528814205984976),(1457,10551893412126692425745),(1458,1504311682318065678),(1459,96718234826095207838384153),(1460,118761148563591),(1461,1053937981860438159),(1462,596758433233301074223644999712),(1463,932356735510749238),(1464,127008089751687),(1465,34155069322960886986653713),(1466,2150183023526277184971203076702218),(1467,1062978718233125003),(1468,1085495067505336481),(1469,14496743495),(1471,113809520967815),(1472,1292568831210225696),(1473,127008090022023),(1474,1445681871819456526),(1475,76171292834334579537576138),(1476,9298276032309361516649),(1477,14497136663),(1478,1135044011537268952),(1479,53199119357155448965939336),(1480,9298280542513911357656),(1481,9298280542513911234761),(1482,3579064702805016444957),(1483,118761349963929),(1484,828762948696850585),(1485,1103514961828012178),(1487,132506655146185),(1488,11806479223652350337056),(1489,8707921672960638042284),(1490,127008090169494),(1491,1094507216374653129),(1492,132506990485703),(1493,132506990485680),(1494,74054676273597726984421512),(1495,1085495067505336465),(1496,76171477315286115515269330),(1497,1121523865061171353),(1498,720663361889706126),(1499,1094504467595583690),(1500,1139543212648243401),(1501,8265069165717538734161),(1502,133605831155925),(1503,139104530219221),(1504,130305953980587),(1505,132506923581645),(1506,869298643206905995),(1507,9150620975343235571742),(1508,1139544862318100653),(1509,1139543212648358096),(1510,133056611729438),(1511,176478126538784),(1512,117269494144196338226946082),(1513,1085494517883805879),(1514,15101132957),(1515,16980435143),(1516,1089987120515678387),(1517,133606434644107),(1518,16980320409),(1519,11806479192865622130720),(1520,3579064702804949336093),(1521,127008761258150),(1522,11437508310082001494038),(1523,14094483479),(1524,14093443095),(1525,118760745910407),(1526,116561924006023),(1527,1085497267065602249),(1528,11806479192865622065184),(1529,9187564043226314375342),(1530,1139547610493149365),(1531,9335137998015416770772),(1532,122105197422654854925770786),(1533,819754099772031030),(1534,623994324019996159026714984582),(1535,133605830877331),(1536,16376553698),(1537,8892393620597372199057),(1538,10551893420373029634070),(1539,12416606363),(1540,9150675058121249792105),(1541,114912522731674),(1542,1044962120431968431),(1543,819750800968704143),(1544,74960116241692341310070841),(1545,1094503917571219669),(1546,932356186829086859),(1547,34155733468823776722681870),(1548,62871485144761566481203340),(1549,7121294492848293650486),(1550,1049465169229701254),(1551,73450582312183234219262006),(1552,1121529913046163637),(1553,62871780391747587306209334),(1554,1053967120931905690),(1555,1040448076048335047),(1556,1139537713546518727),(1557,1008893188419747873),(1558,114363102011527),(1559,9335119957225003892890),(1560,6715326496793754263686),(1561,118760544723082),(1562,98416425255046),(1563,9335169527061702738093),(1564,8966135548799832473746),(1565,1035943376841785487),(1566,1035941174060408966),(1567,16309305522),(1568,16616688737389691836617105506075492358),(1569,1094498966748709010),(1570,119311106113690),(1571,11806208973588706598929),(1572,67707557569739948162424879),(1573,14094123158),(1574,87421308977176),(1575,127008761307302),(1576,114912522723482),(1577,113813010727054),(1578,127007821758663),(1579,8523413689381267292294),(1580,129207784562858),(1581,129206173147179),(1582,129204025663563),(1583,11031603344631304355874),(1584,127558852665510),(1585,15638012054),(1586,1445686270402904102),(1587,129207784546474),(1588,127008760782983),(1589,124806650757288),(1590,127007687131286),(1591,8486511180284925698087),(1592,1121528813870399654),(1593,123709085573277),(1594,1121528814205796553),(1595,927828394320977935),(1596,98967590600871),(1597,123709622444235),(1598,5801279234161443803717103689916438),(1599,8855274911783164182555),(1600,160949132097932079029763121166),(1601,1085496717980573866),(1602,12322934001327489499150),(1603,7600923311624432263215),(1604,7600923336362504347663),(1605,1089970077414260850),(1606,1089973376486047912),(1607,810742502202261534),(1608,931005871798895159290219675704),(1609,9335169527061367193780),(1610,864790096045736000),(1611,1094503917571063974),(1612,1094503917638443174),(1613,16309223559),(1614,1589827849979445286),(1615,1139539913509019818),(1616,1139539913509036205),(1617,1080977169931051089),(1618,123615100178952994481725446),(1619,36574175471427282584936465),(1620,15237447497483620065294),(1621,1139543212648366256),(1622,8966153560996902494342),(1623,129206710657163),(1624,1139547611231781052),(1625,435806883542358030672054009992),(1626,133600998711435),(1627,7969939295830436675730),(1628,8855148803289835233310),(1629,123709286916241),(1630,1067481219825541326),(1631,1585329197751590944),(1632,13577348635934797389872),(1633,111225640025577860217970735),(1634,65289410570967669760229521),(1635,65289410719586457463455889),(1636,1121528814205984944),(1637,1008921229322158224),(1638,139104395862223),(1639,1139547610761617589),(1640,139104932995305),(1641,14094123083),(1642,1139544862318485692),(1643,1094503917571219657),(1644,1040446974657249427),(1645,16309223495),(1646,16308854923),(1647,8523292065250877194270),(1648,19647258430254539801411598),(1649,810742502202212376),(1650,1053941280395296874),(1651,98967590625448),(1652,927840490828922958),(1653,8486430115490425069607),(1654,15704998003),(1655,1008905284121591904),(1656,1008885483583037465),(1657,255032272593907155633241767950),(1658,75264524642109965081100456),(1659,38219077798237607464932362195090923552),(1660,9150620988537844391975),(1661,16308715670),(1662,16309166281),(1663,16309362842),(1664,34155733428273785071722518),(1665,1139539913509134509),(1666,16376553650),(1667,11806425149670160719904),(1668,11806208974138932191257),(1669,94018513068170),(1670,8265069139324829949967),(1671,23878056036510077672480790),(1672,2398328957001978265617),(1673,4868293345967603203088656224075916),(1674,9187406391946964574286),(1675,279794095952431733781381193750),(1676,10551749296938616569873),(1677,129207784259723),(1678,13208337187768711438383),(1679,128655745876027),(1680,129206576603271),(1681,114363102011531),(1682,6862958997828122402962),(1683,1085496716705767594),(1684,129758144340138),(1685,132506923409578),(1686,123709085163665),(1687,123705595469969),(1688,9150670557827942711495),(1689,1855545175393820704),(1690,1292595221972508704),(1691,1013428677642551441),(1692,1121520016233693344),(1693,9335137998015349260457),(1694,15237276345301798739990),(1695,9187577559522083152025),(1696,1121520016233332893),(1697,9335174031210683621558),(1698,1085497268072161446),(1699,122406174417886809864421391),(1700,1139543212648169648),(1701,16616688722534411402086030355577626634),(1702,1085495068646301872),(1703,1292559484488859662),(1704,1058470171139195019),(1705,129206173704365),(1706,1085497268072161425),(1707,1085494517279621265),(1708,9150404801458388541468),(1709,13023838208638473871374),(1710,127558851551271),(1711,6493907013966452818001),(1712,7600761188634916823101),(1713,1121515067961442473),(1714,626472924366146531820909822121),(1715,1049431081818857606),(1716,128657893859424),(1717,1589801458478759958),(1718,138550679789622),(1719,1121528812259319953),(1720,10551893420373096783894),(1721,1139547609419391129),(1722,67132504457827065467285634022837059613),(1723,1085466478256726161),(1724,8855446014478036377647),(1725,133056612122702),(1726,23878683284360327426474001),(1727,34156139337725794375295008),(1728,792357796324418850233786949664),(1729,10588994084000590200861),(1730,1121528813870317752),(1731,53198971783200660266270860),(1732,138554572750960),(1733,133054732910670),(1734,136123914217833424300824916365043906568202),(1735,2914887322415409610766),(1736,62870046285209169762017416),(1737,55616823422429918951276689),(1738,106394327382951211756339232),(1739,702640713217089569),(1740,138554573144176),(1741,7969952794534355320968),(1742,9150512902143969075257),(1743,65289853400915678606860424),(1744,810742502202245148),(1745,1080962878159519856),(1746,65288783422209257534333078),(1748,105565599457344),(1749,98967926169768),(1750,6862891410292029530143),(1751,16242262202),(1752,1139543762806513837),(1753,16913416426),(1754,128656686399566),(1755,1139547611231355033),(1756,136355146842232),(1757,128655343992862),(1758,7600896314764337471503),(1759,16912957547),(1760,9298167906338033598497),(1761,128655344189494),(1762,138549069176862),(1763,138554169868318),(1764,10551974491763392094230),(1765,1135009372759752872),(1766,138554706378811),(1767,16913416251),(1768,16913416378),(1769,8855148809893817745441),(1770,1090003616747274445),(1771,1058457524204880006),(1772,864774697848676383),(1773,711652310518341665),(1774,711654513232846881),(1775,9150512885652569923662),(1776,9150422813660022513722),(1778,6862837345655286128655),(1779,9298275989428407902297),(1780,9298276039463033053394),(1781,711652313672720417),(1782,869295894763380881),(1783,73147133381172415805235314),(1784,8670987641971212140682),(1785,131957100331120),(1786,76473450479738993033724076),(1787,16913350842),(1788,138555110105268),(1789,8928926776787827171359),(1790,74962367014717749728796822),(1791,9150593986187239162008),(1792,124806851911818),(1793,127007486197841),(1794,8929151952371149709393),(1795,138555109621880),(1796,127008090218646),(1797,1058470170803527819),(1798,131955556827248),(1799,1040450825162973326),(1800,58337459990950886725853323),(1801,9334984831092428775563),(1803,129208120115407),(1804,7121285486749087408281),(1805,133601334313099),(1806,435805674616520401644369838214),(1807,12322861933837510909966),(1808,130304208887976),(1809,1053939631262097546),(1811,102264246001680),(1812,133053390389264),(1813,102264782872600),(1814,133053390454808),(1815,128655343943704),(1816,133056343523430),(1817,9297870667660967288857),(1818,138554572169328),(1819,1013424279059169433),(1820,7121271974300937879709),(1822,138555109081203),(1823,8264843959342521901081),(1824,14496096279),(1825,139102449688775),(1826,133605763915936),(1827,1094501168389406920),(1828,16307675159),(1829,133055940870240),(1830,131953878524016),(1831,133057014612080),(1832,136351925076083),(1833,136355683713144),(1834,128657894359136),(1835,770200758566076550),(1836,7121289990348245041297),(1837,133606434619531),(1838,14497013907),(1839,299615645461891771488432029721),(1840,133053792387131),(1842,864778000075071521),(1843,7084387477404552478753),(1844,133604958683314),(1845,76171292762263239792189596),(1846,139098824359964),(1848,16913416375),(1849,138551351525440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa583c6eb0311 0xe3c2be8129092e 0x2df62a38e5d0aa6 0x2e7640886d11029) (w 0x369e49286d11241 0xce420782ad1b5d 0x378e20a8e710b76 0x2b5a70ac40f1bed)) (q (w 0x36ec7178c7d0aa6 0x33ec20b81090252 0x1a142c782130926 0x20a400f85b90afa) (w 0x2b042414829881e 0x145c4144ac18c0e 0x20a620a8de31c2a 0x28ac18184ff0cd5))) (q (q (w 0x111411282270bc6 0x1a1c29786a90d62 0x257c34286830c42 0x169c3e0878d0646) (w 0x2b6c2be8b7d092e 0x378c19c88290812 0x1ac66f18517082a 0x1ac45bec44914e1)) (q (w 0x378c28b83391052 0x20a62078dae8d63 0x31f631e85790c51 0xce42dd8e711052) (w 0x6846dd4de38d62 0x38562d387950e46 0x4a470a85531c5d 0x2adc2c58a9d0212)))) (q (q (q (w 0x57428b841715ba 0x2ade3588de30b72 0x26456ec6cf120d 0x39aa70ac23f1b7a) (w 0x18b431e863f0a2e 0x1f04036806b02e6 0x2adc19c86b10b42 0x15e46a9406d9bc6)) (q (w 0x25d43f0826b18d6 0x2644341824f0d32 0x1b407a80ef01ee 0x378c55b86b10672) (w 0x7743ed406d882a 0x13cc21d424f83be 0x1f860eb87b68d63 0x103c4bace611179))) (q (q (w 0x72c3314ab78812 0x1b420b840f156e 0x125c2dc8b44956f 0x162428b857d0b1e) (w 0x46c30b45898d5e 0x162450c851d0646 0x105c3578e65156e 0x286208dc40900da)) (q (w 0x1abc08d817302de 0x1b60368409082e 0x365c41281d50fd1 0x7562798d228237) (w 0x2b322c4c12d19f5 0x16ea30bc4911816 0x124453485cf08be 0x397c3fe4ab7801a))))) (q (q (q (q (w 0x1a5c2004d2390a2 0x378e03484c88803 0x173a596c6931659 0xa341814e25882a) (w 0x30f60968c3c9c77 0x39864ca82e313d1 0x179c6198215189d 0x39c2ef45e788b6)) (q (w 0x14344ef4e6388f2 0x39be084835c9cd7 0x195c4f184950bcd 0xb3c015824a9ce3) (w 0x19c42ef84831452 0xf142224e758bf6 0x2abc5584e778aaa 0x39e60e987da955f))) (q (q (w 0x39ee0e781d90fb9 0x2ff273cce790ff5 0x8745784bfd843e 0x8545fe4e7d841e) (w 0x36c15a808497fb 0x315449f42b581aa 0x2b443d086809cff 0xaac71d47a18d86)) (q (w 0x19bc315866b04de 0x3a06237853a9c77 0x2a62741c1790f31 0xd2c0834e8599fa) (w 0x18a2743c15302b2 0x39ec73c4e89895a 0x20140e788229cf3 0x3a2e54588a69cf7)))) (q (q (q (w 0x322446d8cf3114d 0xbc2a14e8d9086 0x6f43ee4e8f8066 0x33c442447dd838e) (w 0x23e2678cdeb101a 0x72c46e496192c2 0x77c3f64deb9216 0x213a748c8f911aa)) (q (w 0x6e44214e939bd6 0x1fea74ac825100e 0x4444a74e978386 0x356c2d44e999a12) (w 0x1fba6adc4d7011a 0x93e127880d03b2 0x3a6e26b89d916c5 0x18423e9c4ab0fa5))) (q (q (w 0x1f4a74ec4ab0962 0x16c274fc4a51aa6 0x3c41b34ea189fa 0x1afc2e9867e86cf) (w 0x7140888d009d47 0x3a5e0de8e969d4b 0x39d2753c419003d 0x16c2073c5df01ce)) (q (w 0x2b1a754c4fd03f6 0x12ac3354eab88ae 0x20ac0de88489d5b 0x682357c6af11ae) (w 0xbcc6ab4eaf93ea 0x2a8607e8aa09d63 0x2142759c9cf1d4d 0x2faa75ac84709aa)))))) (q (q (q (q (q (w 0x76c46b4eb78266 0x1c0432d41db849e 0x7fc750424f932a 0xc9c4d883188cb7) (w 0x26664cc88de8e03 0x206a750c4c1084d 0x3a5474b87fd039e 0x35866b089069d2b)) (q (w 0x3a5e3f882350fc9 0x32da5acc4d716b1 0x149473447cd8f9a 0x118412385e09cd3) (w 0x2d660e48b58848f 0x2c6270cc3a31c31 0x2aea75cc5250a56 0x104c42b4abb86fe))) (q (q (w 0x22d275ec0991d77 0x2ac275fc923046a 0x260465f4ec18a5e 0x3b0e2f187909303) (w 0x35c2762c1430331 0x7a42d849f593ea 0x10444454ec789fa 0x136404687449d93)) (q (w 0x3b2e46f87e91286 0x1f7a766c11113e9 0x20fa767c81b03a6 0x3272768c8ad0396) (w 0x8d47664c9d8b66 0x213c49088111da7 0x3b56302866a9243 0x3b5e46a8a21108d)))) (q (q (q (w 0x3b3a76cc94d1a0d 0x105400f4ecf8fba 0x3b7639181a09db7 0x26c276fc26b1915) (w 0x8d4525436386c6 0x19046a9866e9363 0x3b8604581a48c83 0x149a771c48b13c5)) (q (w 0x149e59e8d85069a 0x1dca772c411003d 0xeaa773c54b0aa2 0x10344704ee9869a) (w 0xb1c6ae84ba9dd7 0x22da6aec96d0fb2 0x25340d14eed882e 0x311e0b18c471ddf))) (q (q (w 0x16c2778c09d0991 0x4cc5b44ef38bee 0x3bde20788b69deb 0x1b1c361860310f9) (w 0x3be604c84ba90fb 0x183a77dca0f1909 0x27442134efd98c6 0x3c060b181a29dff)) (q (w 0x69276fc2ab1dbd 0x3c0e0448d4f9a9e 0x3102782c129116d 0x39402e802304b2) (w 0x6940d182c7058a 0x310619b87230e0a 0x1bea783c51915f1 0xb14072802300ba))))) (q (q (q (q (w 0x25b46b881a3058e 0x2cf2784c0990e32 0xadc5774f0b8d3a 0x9842fa4f0d96c2) (w 0x109c620842484c3 0x3840d045f58ed2 0x3742070c10b027a 0x20cc2098c418b1e)) (q (w 0x3c3e0e5885303ae 0x3baa788c16b0369 0xbec6454eeb9e1e 0x50c08080d31bda) (w 0xe746454f138282 0xbd417d815b1e2b 0x3c4c06a80d3128e 0x63e0c788329e2f))) (q (q (w 0x3c5a78ac3a31e29 0x1e640178029031e 0x205447080ef02e6 0x1e620c7c8330fee) (w 0x20cc03a8127023a 0x322c17d8d869e2f 0x3c4c0cc83f907ea 0x56a6c3c8331e2e)) (q (w 0xff46e64f13928e 0x3c540f98433119a 0x322c0808ac283e7 0x3060f980c105f6) (w 0x1f41fc8ec51bd9 0x20cc0c78d870182 0x7240df88150fee 0x6dc7758853038a)))) (q (q (q (w 0x1112060cf0f11c2 0x374255818f934e 0x7ce0cc85310292 0xbd403e83f91bda) (w 0x10cc1fe8dd09587 0x40464582fb1c32 0x37ba6c3cac31e2a 0x361c0a88199008a)) (q (w 0x322a6c3cac31e2a 0x3c5408081931cb2 0x33471c8c8a9bdf 0x361c6f78151008a) (w 0x1fdc4198ac31e2a 0x103442981c9037e 0x30478788e1036e 0x1947478798819b))) (q (q (w 0x52407e814b01a6 0x54c4a380dc8293 0x52c0a7853e8297 0x1f46f681490aee) (w 0x364c645414985ea 0x63678a83f5031a 0x544561c0470b5d 0x10cc17d8c8b0202)) (q (w 0x20cc0a48f15031a 0x6dc0e481bf0fee 0x3340608f0f11c2 0x33620688528183) (w 0x30678788e10182 0x30440a81c50199 0x2f52060cf0f11c2 0x243c2cb85550cb6))))))) (q (q (q (q (q (q (w 0x70406641498182 0x52640a81490fee 0x3360a48dfb0199 0x37420a4c56f0cb5) (w 0x6ec3fb418d880e 0x16644f288330292 0x3342068853031a 0x1fda066c0c1121e)) (q (w 0x20cc2b781d31d52 0x304487859913ca 0x20ca0a4c0cd11c2 0x243c0e9818d8b0a) (w 0x1fdc06688e10182 0x364e2098dd09b0f 0x34bc41981bd10a6 0x23840a480c1121e))) (q (q (w 0x6320a4cd87019a 0x23840a48815039e 0x306060890f019a 0x2382066c41310a5) (w 0x5dc3cc4149880e 0x314c0bb8e82831b 0x104c6d78ab70922 0xdfc7764ab7814a)) (q (w 0x16ac3ca8769132a 0x30455b890309aa 0x273a55bc89f1272 0x30420b88b706fe) (w 0x5e45bf818c9b0f 0x361c48180a5036a 0x154c40a812303ca 0x63644f8939156e)))) (q (q (q (w 0x13542d58a070975 0x361e1f08d06956f 0x197c25c827918b9 0x1fdc35382e51e06) (w 0x20cc6c388e10cb6 0x161451887830ebe 0x35c4487871f0e32 0x240c04c80c11a02)) (q (w 0x1a9e49d8b8b10a6 0x58c012800b0e55 0x68c77c80e502c2 0x1e543c587230fb2) (w 0x32fc26a8d01004b 0x160c2c7890f1066 0x240c04c86a70db2 0x30443f88f3159a))) (q (q (w 0x92353c61510a6 0x9604c8cbf09aa 0x23cc0b18ca50dad 0x185442986d910fe) (w 0x133422786a698bb 0x1e2c2d385a90a8e 0x2a32353c0c10e32 0x3174087881512d6)) (q (w 0x252404386a70346 0x42401289030922 0x1b64060887f11e6 0x18542c58a7110a6) (w 0x1a9c5898948804b 0x9468089030922 0x9653888530182 0x278a087c5530b4d))))) (q (q (q (q (w 0x11c456646a7928e 0xb944a54b1388ee 0x5f407984989297 0x37be53888e498bb) (w 0x37ee097812b10cd 0x215270cc4ff14e1 0xe846734e398a12 0x18144514e598752)) (q (w 0x3a2e2608e8a9d07 0x54a762cec713c9 0xaec35f4107820e 0x16f420c8bf29dd7) (w 0x13d45b04eed8c7a 0x3c3e1d489bc9e07 0x29e42de4f158c0a 0x2cde3028a0d166e))) (q (q (w 0x28da781cf0b1e05 0x3a44177889313a2 0x332426687ed11f2 0x1924786864b1e06) (w 0x2cdc78588d519d2 0x36141b98b3d0d3e 0x191c44a84448c97 0x22747868b6118d6)) (q (w 0x3c2c59b869f0c96 0x1b44645464b967a 0x1924741869f19ca 0x26dc33586c70d7e) (w 0x1fb66668cd1141a 0x230244accd10d7d 0x1a4448186d3081e 0xc9a668c7ed112a)))) (q (q (q (w 0x345407c8bc907e2 0x1e8433f86811ae6 0x1fb4668872f0d22 0xb0c27387428f43) (w 0x3a44146889319d6 0x133458d88c111f2 0x31d43698bf705ae 0x9e422086030b6a)) (q (w 0xd0c5378a711206 0x1a4444a44e78c7a 0x1fb466884e70b76 0x1e846bd44e78c96) (w 0x192c3f684e70b72 0x18cc12788928c97 0x1bb44b088f90822 0x33a41f884130b06))) (q (q (w 0x30841b985e304e6 0x36d43978a0d0d22 0x240446a85b91af6 0x15d431747a18c96) (w 0x9cc67486451366 0x1a4433f83430726 0x211a1a1c72f141a 0x1bfc1af81110826)) (q (w 0x33ac17182c30e7e 0x230413c828d1126 0x18ac40588ab0da6 0x1b1c48183731a2a) (w 0x235467486091652 0x29c4667864b1202 0xd0c48186d31182 0xa2431543938f42)))))) (q (q (q (q (q (w 0x240c36988c10726 0x27c21c9c7a10686 0x33a2317c1110386 0x202c6b98d151ac6) (w 0x111467582e30c5e 0x10443b088ab1126 0x24042098847081e 0x240c36988c115f6)) (q (w 0x235432586450686 0x16ea1c9c7a10726 0x28343488ab108fa 0xe4e32583930b76) (w 0x29c21a1c5b70685 0x35ec50687618bfe 0x1a7c3b086be8f43 0xf2c66c8b9a9127))) (q (q (w 0x1bb42bc8575081e 0x19141f882890c5a 0xd0c48186d31182 0x27ea1a1c3930f42) (w 0x1a7413285df08aa 0x33a43008ad10d8e 0xd0e1c988930686 0x6f40478b2f0341)) (q (w 0x18060e18e988727 0x23523d0c2e31305 0xbac32f48939b3a 0x964039863a912b) (w 0x2fc32f833707ba 0x361c4ca8425058e 0x1da4382870d0f62 0x1ce0e987870fb2)))) (q (q (q (w 0x2f52386c4f30cdd 0x17f43384961863e 0x1fc27c80dc9367 0x109c32c85aa89f3) (w 0x257c3af878b0d6e 0x41a32cc71d0e32 0xc12083c44108ee 0x1b1a182c225044e)) (q (w 0x2e124fdc6bf1dd2 0x2ac617189950132 0x18ba594c03104a5 0x137c2254b8585c6) (w 0x112e30e861b0ba2 0x16a226fc161165d 0x1d0c4e6861d89c2 0x334617282c71843))) (q (q (w 0x131c264848b184d 0x15bc7544c27931e 0x1bda66cc9e50adf 0x13542d54ce98662) (w 0x89c34f864e9a2b 0x3a0e5a08c929ac7 0x1b2212fc25f0be5 0x7c44b045f38ad6)) (q (w 0x324c4a38b3683e3 0x17f44db82250c7a 0x17ca4b0c5bd0b76 0x1a7c66784b10cca) (w 0x11ec10281069d23 0x69408b8ca4820f 0x69441f4ca58346 0x3aa659a88da9d33))))) (q (q (q (q (w 0x29b645c8a6d1161 0x74151833d1499 0x109c070813d04ba 0x2a6212ec1a5027e) (w 0x11c43d3433d89f6 0x12f2526c4c70992 0x5340264e419c82 0x132413280c3004e)) (q (w 0x16c436384830bbe 0x1362b685ff08a2 0x30e1f683f11b45 0x1eba0a6c25d0845) (w 0x22f212ec12d0266 0x1112774c8cf06fe 0xdfc4ca468f8d1e 0x3c5e45b88e11272))) (q (q (w 0x235a78cca851bed 0x19245154dd99bb2 0xb8c1614a2b8446 0x139e44684e69e37) (w 0xa5a78ec1571b5d 0xb5403782b10c4a 0x19c4337845b183a 0xa5e61684c70992)) (q (w 0x233436785831275 0x18743fb4c1d8826 0x273460e890f031a 0x3044998f170ece) (w 0x238420b8419003e 0x20520c6c6ab081a 0x149450d80b5172e 0x103447084130b36)))) (q (q (q (w 0x174c75684448b37 0x286c05a4c1d9752 0x150c091858f102a 0x166c60e840d11c2) (w 0x1aac20c82ad0b76 0x36bc0c6863d0826 0x166e2098dd10826 0x104c60ec5831ba1)) (q (w 0x166e2cd890f1e3f 0x3742790c4131b5d 0x3044a38b6d0c7a 0x105c45b837f0826) (w 0x151c0c6840d11c2 0x26da0c6cf210b36 0x17e4790888d0956 0x166e0c689391b26))) (q (q (w 0x10644468e9f1be9 0x166c2dd8daf0826 0x29c22cdcd930826 0x37d41558b6d8b6a) (w 0x104c2dd8daf14de 0x32a2790cd930832 0x1fdc35d875f090a 0x3b7c58d84270c5a)) (q (w 0xdcc1a685bd05ae 0x2cf4776866d0cd6 0x3c2c2fc8d8517e6 0x166c32584b51e42) (w 0x30478f890f1b26 0x10344708419003e 0x243a1a6c18d1272 0x30744e6859b997e)))))))) (q (q (q (q (q (q (q (w 0x25c259ecd070ece 0x243c23289cf04c2 0xf441e785990b3a 0x63443f8b3d1436) (w 0x24cc367893b05c6 0x104c46680c1069a 0x10344708419003e 0x133412d418d8b8e)) (q (w 0x243c2288833159a 0x233460e8a710b1e 0xb8c0c689031953 0xd3449986cf1276) (w 0x106400f8413119a 0x104c6d7840d11c2 0x10941d987aa831b 0x3c726c9c7690e0a))) (q (q (w 0x281448184cd010e 0x1e5450d8cbf0b52 0x30746c9858f121e 0x24cc367893b05c6) (w 0x104c46680c1069a 0x249411a840d11c2 0x22dc20c801f031a 0x163c49d418d882e)) (q (w 0xd364668a1b07aa 0xa5a1eac5ad1915 0x13cc20a82f3014e 0x174c4db8dcc852f) (w 0x23346f88acd0b76 0x16b60ea829709e6 0x30326e6c1091375 0x18f45d485b50bf6)))) (q (q (q (w 0xdfc43e8938981b 0xb4c4ac4eed86e6 0x16b46668f1d1642 0x18f40c684910c5a) (w 0x293a2d6cdd11b5e 0x109278ec9ad076a 0xecc1dd8eef9dde 0x20ca78fc0991e3a)) (q (w 0x22c6238f218b1e 0x3c7c44f82f30fee 0x23340c688530182 0x352416b85ad1206) (w 0x29c2791cdaf1ba2 0x102c34d82ad0c32 0x37444db8f2311c2 0x56c40a46199b5e))) (q (q (w 0x243c343835314c2 0x37d449c8c6b08f6 0x29c44a385830dda 0x36c434d82fd099a) (w 0x102c06086190c7a 0x22dc6d788cd1b9e 0x10b421584310812 0x163c012883286a7)) (q (w 0x24cc2c1890f004b 0x102c44f818d06a6 0xd4e6d788cd1b9e 0x2242708b310345) (w 0x227c0128932885b 0x23346e78daf0816 0x160c4874025831a 0x23346e780250863))))) (q (q (q (q (w 0x23346e7835316da 0x303453840259b5e 0x30416b8f1f113e 0x63433188cd1b9e) (w 0x240c01288e11b5e 0x23346e78b6d0b5a 0x2db46d743539b5e 0x37d22d6c8cd1b9e)) (q (w 0x29bc2d682ab0596 0x23346e783530b76 0x299c60543539b5e 0x12446f8843b09da) (w 0x227c1848f1f1206 0x63433180c1119a 0xd4c01288e11b5e 0x352c0d0430985ae))) (q (q (w 0xf3c1bd843b8122 0x109c25c83b507a2 0x1da439187d9084a 0x16b632f87bb0f62) (w 0x16b4218c4d50861 0x121424886331206 0x1054318862b116e 0x21fc16b83090596)) (q (w 0x198c060891b11e6 0x24cc01288e1031a 0x23346e78daf06a6 0x240c2188dce8613) (w 0xd7c2b08b8a8863 0x12dc2e48a71088e 0x27ac3ec89251812 0x109c2f1875f0bb2)))) (q (q (q (w 0x32322e4c0c11306 0x29c458886c70c12 0xdfc40a89390ad6 0xb442e4837306fa) (w 0x16b4319862b050a 0x24cc48d88f310fe 0x373c6d78afb06a6 0x3c7c44f8415116e)) (q (w 0x634331802511c2 0x2cba2d6c8cd0182 0x10ec0d145c98122 0xed41e883cf06f6) (w 0x1da43918425084e 0x18a4319865f0f76 0x22dc21885ad090a 0x21fc78f889f082a))) (q (q (w 0x198c060891b11e6 0x24cc01288e1031a 0x240c4668daf06a6 0x35c02382028877) (w 0x163c538808501b2 0x63416985ad8b06 0xcec1848afb004a 0x23346e78daf1942)) (q (w 0x11c347820e8c33 0x21c16a80d70056 0x58c300881510d6 0x3044198a1b162a) (w 0x328419d89030612 0x10c430c8631090a 0x373c57d8415116e 0x1fdc466818d0cc6)))))) (q (q (q (q (q (w 0xb8c44f8daf05d6 0x23841a989330876 0x23346e7858f004a 0x29c42ba8e808057) (w 0xac4668dcf128e 0x16a46048b0c8613 0x243c65e8ae10d7e 0x160c4a38a710dca)) (q (w 0x18c431482d10c66 0x6341ab841b0612 0xd4c49980250182 0x13344668dcf1b5e) (w 0xb8c78f402b8056 0x22dc20a889f05a3 0x30446689030056 0x94470818d0cc6))) (q (q (w 0x3542015c3531266 0x252453843098922 0xc242e782d30863 0x373c01584910c62) (w 0x32a2015cdaf119a 0x2a5405387f705d6 0x9447088cd1b9e 0xac2dd83531266)) (q (w 0x3b6221dcdaf0922 0xb8c78e81a30766 0x227c1718ca88767 0x36bc4668dcf0876) (w 0xd4c499802511c2 0xa02015c02b0b76 0xc3c37c83bd0e72 0x6840488097022a)))) (q (q (q (w 0xa0638c87590346 0xd36012834d11c1 0x1e2a1dec1631e41 0x13542d481630502) (w 0x160c2c7890f1066 0x246c479887f069a 0x105445b8dcf0daa 0xb4444f82e905ce)) (q (w 0xd4c499802b1206 0x634331802511c2 0x166a140c8cd0182 0x2a8c538443b99b2) (w 0x2d8c21d87f68b37 0x1d9c40a8719139a 0x30421286010ebe 0x1c8c08481a08877))) (q (q (w 0xd341de843a8c33 0x227c20a88b70502 0x24cc015890305a2 0x198c01288e106a6) (w 0x23340c680c11b9e 0x9620380248057 0x3312140cacd1205 0x164c281434d83da)) (q (w 0x352413789b686a7 0x10ee28c821c877b 0x2522347c6091e1d 0x10fc75547598922) (w 0x298613c89d69307 0xb8c65f85f50f29 0xdf46404b0d8132 0x2cc61be8ef6962b))))) (q (q (q (q (w 0x27be1bf89ef1341 0x281259dc1c31675 0x2cea5b1c9c306b2 0x13442444b3b86fa) (w 0x30360b681989813 0xc2a4b7c4d512dd 0x26425e4c818bca 0x1df402f84889953)) (q (w 0x3c2465484d11562 0x30266048ca889a3 0x333c34f86430be5 0xdf41af45f38742) (w 0x28da662c111197b 0x27a6170808913d2 0x1d7c3ec84d11df1 0x19da268c2e3084e))) (q (q (w 0x37233bc7a50f92 0x294c2be4d4b83f2 0x35464a385f694a7 0x21246ecc1c31bb1) (w 0x205276cce65101a 0x210a77bc8190d96 0x2392787c85105c6 0x240278ec93705c6)) (q (w 0x283c6544c87990e 0x2644264a0f9ae2 0x328c5dd890c9e43 0x3403b8e1c9777) (w 0x20dc78088569947 0x1b3c4944f2391a2 0x6844284f25918e 0x3c9e3b48723132a)))) (q (q (q (w 0x982794c4d90975 0x21c4bb446b88d6 0x3cae07a821092ef 0x24344a08a251091) (w 0x146c09685449283 0x6844214f2d88b6 0x2652793c7231e4e 0x10446d7496392c6)) (q (w 0x3cc62c18db29e5f 0x1132799cac70f31 0xb2408b8779046a 0x187c6b88ca50976) (w 0x356c38287230fb2 0x16a43fb87950f16 0x23cc43f84cd1636 0x187e04c80c1116e))) (q (q (w 0x8d44fa810918c5 0x1d5c2fd837f1b4e 0x36bc30f84070ce2 0x22dc797801f125a) (w 0x243c49c80c11052 0x29c423285871e62 0x1de66d9858f1066 0x1fdc18d80a30425)) (q (w 0x124c5b589e90796 0x26a426482350af2 0x11cc1bf8da71916 0x19c43ab85fb0c0e) (w 0x1de46bd84eb080e 0x22dc797801f1b5e 0x29c449c80c11052 0x36cc5838c370b0e))))))) (q (q (q (q (q (q (w 0x19c23bccdaf019a 0x243c419864b0c3e 0x163c6a884650c06 0x1a6c53885870b06) (w 0x36bc3bc8413179a 0x3cbc00f8db3125a 0x2c543ab461f9052 0x36bc2078025116e)) (q (w 0x7c04c87798182 0x2dae797861f05ae 0x1de630f82d70ef1 0x8d46d3845114e1) (w 0x1d5c20788b70c5e 0x1fdc27983010992 0x35ec3bc80870112 0x7c6d98daf16d6))) (q (q (w 0x1de6797861f05ae 0x13cc2648a7b1b65 0x2640448d7b0fee 0x29ee797801f010e) (w 0x36cc34d85650c95 0x2dae2ec8da68c97 0x109a6adc58b1b65 0x25b43af853f1dda)) (q (w 0x8d468782c70212 0x356c2b58bf31b4e 0x16f434d87570c96 0xb5c060801f1b66) (w 0x1de440a8f2f0c3e 0x14fa325c8b714f6 0x369c5cf8bf3948a 0x25b4163896b046a)))) (q (q (q (w 0x109c510875f0212 0x30400f85bd06fe 0x2054797861f05ae 0x24e445b8a7b0ef2) (w 0x162c6d781490c96 0x3346d7840f1b66 0x5fc3cc461f9b5e 0x289417181488c97)) (q (w 0x44475588148ef3 0x101c78b4a7b887e 0x36bc2de85dd0bfe 0xd5c060861f1266) (w 0x8d43af8da708b2 0x6943bc87190456 0x187c53d80c11266 0x263c26447799b5e))) (q (q (w 0x2246bd87f708a6 0x11043bc80870132 0x324c5d686ec8ef3 0x1de47724a7b9d06) (w 0x329c3fb47799b5e 0x91c01d8da70142 0x187c49985bd0486 0x9242ee40a18266)) (q (w 0x28400f8e5f1b4e 0x10244878757071a 0x2d242aa847f1272 0x3adc6318b9d0a8e) (w 0x22dc22b81331d56 0x187c49985bd0ef2 0x36bc066843f0182 0x192a050cdb314e2))))) (q (q (q (q (w 0x31944ca40cd82fa 0x3e461a8c4a8487 0x2843cc80cd048f 0x137c1f142499b5e) (w 0x9e44d68a4f1a9e 0x1c9c1e58d470eb6 0xa641f8821b0dea 0xf8e1ba837b075e)) (q (w 0x2d8c39e809504f5 0xf8c14a83cb079a 0x20746d9837b06ea 0x24b448d88f310fe) (w 0xafc6d780cd0182 0x22dc30f893305c6 0x2843cc80df1052 0x1dd4225890e84f7))) (q (q (w 0x28c43798cd90f56 0x2543fb896d0f3a 0x1d7c3b28099011e 0x9ec4ca8e6113d2) (w 0x36cc11a8b85102a 0x30449688f310fe 0x22dc30f893305c6 0x2843cc80df1052)) (q (w 0x35ec6e6835e87c7 0x1d7c043809913d6 0x24cc13d89951cc2 0x20a445b80c10c3e) (w 0x8ac5f18a7084f7 0x9241f18da704f6 0x36cc2de8413179a 0x11c455942499b5e)))) (q (q (q (w 0xf2a13dc5d70bfe 0x207a1f1c3f1050e 0x15c46b980150c12 0x104c5e68b85102a) (w 0x9ec6d382351266 0x36bc30f824914e2 0x16f405082bf1b66 0xf8a13dc829116e)) (q (w 0x4c13d82270652 0x2840668db30492 0x1eaa124c8291b5e 0x9ee1718cc30c36) (w 0x16f42eb8bd71b65 0x9ec6d382bf0142 0x1d7c4b687651462 0x24e420e80c11e2e))) (q (q (w 0x24cc41488b70492 0x36bc0a4892d0c3e 0x29c2050cdaf1dca 0x2642fa41498882) (w 0x160c05a890a8493 0x36bc1f48757079a 0x9ee05086d11b66 0x21c6d38c2711fd)) (q (w 0x69411a8d710fe6 0x2f3466281111a22 0x24bc568869d0826 0xfc4672854704f6) (w 0x3cbc00f89eb07da 0xdf4211875f0e32 0x73c1e688291166 0xfcc41783e90eae)))))) (q (q (q (q (q (w 0x2843688db31b5e 0xf8e2c1890a84f7 0x108c3b389cd0b4e 0xf3441488b306fa) (w 0x20bc1f48757039e 0x1b446d98daf07e6 0x2daa13dc27b0142 0x1adc11582350bc6)) (q (w 0x1d8c4f5895f1342 0x27b421186790ebe 0x20bc1e685bd037a 0x20a4459837f07e6) (w 0xfa43ab80a10da2 0x2f32225cdaf1b66 0x7c22584718826 0x36bc49784111b5e))) (q (q (w 0x26f2225c0a10da2 0x3c5422544df8c0a 0x36cc1f683f119ca 0x1b4413d88111b5e) (w 0xb8c4f3444b8142 0x3cbc00f844b1256 0xfa43ab83cd03ae 0x36cc6d783f3105e)) (q (w 0x36cc1f180a10da2 0x16a21f1c0a10da2 0x2734652877309ba 0x108c3af87670e32) (w 0x112e1bf854f0a92 0x74c4858cd90fe5 0x112a26ec82f03ae 0x21dc48b84710112)))) (q (q (q (w 0x3cbc00f882f11de 0x20a44598f311216 0x9ec40883e309ba 0xf3405086d107e6) (w 0x36bc6d983e90eae 0x2146af85a88897 0x1db447f849b131a 0x1f1c04380990212)) (q (w 0x5fc0d181a10726 0x21dc48b815d02fa 0x20a4459882f11de 0x1d5c26e8f2f003e) (w 0x339402283f307d2 0x36bc6d983ed07e2 0x284368827b1022 0x133c65287728727))) (q (q (w 0x390c6bd80991df2 0x23bc43b8917088e 0x7c41488b3105e 0x9ec40884dd1e5e) (w 0x36bc1f983e90eae 0x11c66d980a10da2 0x35c447f8e130875 0x14ec2a18109024e)) (q (w 0x2f341c9814908e2 0x273422587f30826 0x1d7c3b387190fb2 0xdfc2a785490846) (w 0x7c41488b3079a 0x13747978f311216 0x9ec40883e30a8e 0x1d5c1f683f119ca))))) (q (q (q (q (w 0x1b446d783f307d2 0x1c821c9cdb30142 0xe4c49783a906a2 0x36cc1f683f119ca) (w 0x1b4413d88111b5e 0x14345f6427b8142 0xe4e490801e86a3 0x2c3447f80a31291)) (q (w 0x21dc48b8411003e 0x5f40bf87c711de 0x2f340ba882f037a 0x15e45388daf02f6) (w 0x1b446d985831216 0x28c53243e38142 0x151c22b848287d3 0x7c12487950b4e))) (q (q (w 0x245c16b866505e6 0x28436888ef10ee 0x28ec2d3443b8086 0xbc0d187190f16) (w 0x10ec2d680870066 0x2f2458d83e91af6 0x107413d83e31256 0x5f40bf87c702ba)) (q (w 0x2f340ba882f037a 0x29c42c58daf02f6 0x160c48585770b0e 0x36cc37280a10da2) (w 0x1044216801e87c7 0x114c4d4892b05d6 0xf8c3f98e9b11fe 0x5fc3e3815d0c66)))) (q (q (q (w 0x5d441781bd02fa 0x29c46d7817b179a 0x160c48585790b0e 0xf8e05086d11b66) (w 0x44440884571485 0x1aca1f4c8b30212 0x24ac301892f06fe 0x13242f18d7b09aa)) (q (w 0x28ec014802f0906 0xf8c37686871166 0x257c2e184cd04f6 0x1e2c2d385470e3a) (w 0x15dc1f481a10e32 0x5fc3e3858b14e2 0x6f40ae882902fa 0x5ec5e68175105e))) (q (q (w 0x36cc2c1890b1b5e 0x29c422b80a10da2 0x36cc0be817f0f8e 0xf8e05086d11b5e) (w 0x24821f4cbeb14e1 0x3a2c208801f0826 0x2e7c1f48b4912d6 0x36bc2de84d51256)) (q (w 0x162c20e88291166 0x160c48581d714e2 0x1b446d9858f105e 0xfa2216cd7b0142) (w 0x35c4088881112d6 0x1e543918f2f003e 0x162c459842d0b52 0x20bc2c1890b03ae))))))))) (q (q (q (q (q (q (q (q (w 0x35ec05086d10b1e 0x36bc4148413179a 0x10441c943e99b66 0x22cc6d785bd173e) (w 0xe4e05086d11052 0xe4c4958d011dc9 0x4240938b9d06fa 0x35ec2098bcd07d2)) (q (w 0x29c441488b31b5e 0x20bc2c1890b03ae 0x2843688db30b1e 0x262c2ba8b1c8727) (w 0x29c422b85871292 0xdcc3da881087d3 0x8d417089e9162a 0x7c3f982051b4e))) (q (q (w 0x2bc01780a30bd6 0x2f341f48087004e 0x20a44598daf0826 0x242c0eb858b083a) (w 0x36cc2c7882f0b06 0x9e1c980a10da2 0x113c4a4898b15b1 0x8166d98a710b0e)) (q (w 0xf2c5e68279132d 0x9ec6d780f10256 0x28945e643938212 0x27405489a9150e) (w 0x8d41c987c70926 0x104400f8c571b4e 0x22cc6d785bd0212 0x75c1f185871052)))) (q (q (q (w 0x163c41785831216 0x113c1028087004e 0x2843688db314e2 0x1fcc668892a8727) (w 0x161c249809d1352 0x20bc2c1890b03ae 0x8140438db30b1e 0x1b4441488b3046a)) (q (w 0x12843e343e98142 0x7c62b8da707d2 0x9c1f188290b7a 0x36cc538844f040a) (w 0x10441c980a10da2 0xac45d542059b5e 0xf2c4958e23052a 0x12645e680f9161a))) (q (q (w 0x21dc48b80130826 0x242c0eb8a7111de 0x36cc2c7882f0b06 0x814208801f1af6) (w 0x284368827b07c6 0xdfc49742959b5e 0xb5c37284270d7e 0x1d7c338866b12d6)) (q (w 0x25b44d38c631022 0x265c16481090222 0x24ac5cf8da7046a 0x9e45e68b0d0132) (w 0x245c2de83cb0826 0x162c45988ef10ee 0x160c48581d714e2 0x35ec6d9858f105e))))) (q (q (q (q (w 0xf8c1028411003e 0x1b446d7827b1052 0x27bc49743938142 0x242c0eb82d71d22) (w 0xd042c7882f0b06 0x8d41138b9b0c9e 0x29c42de8be31b4e 0xca4112824b1b66)) (q (w 0x22cc59d8811052a 0x2f3404c8393061a 0x104400f8d7b0826 0x9ec4148027040a) (w 0xf8e05086d11b5e 0xdfc4f78d8d15cd 0x8d41f18b3f125e 0x2f8c5e68da70132))) (q (q (w 0x21dc48b85bd0826 0x75c53888b311de 0x163c41785831216 0x1f1c029801f1af6) (w 0x2e6c327832d061a 0x89412582271b66 0x104414a83930652 0x9ec4148027040a)) (q (w 0x9e6d780a10da2 0x36bc013840711b9 0x22f2013c0a10da2 0x17542dc40a19a3e) (w 0x592102cc3f0a2e 0x740c28861117e 0x9ee2c18572803b 0x4f402983b50039)))) (q (q (q (w 0x38040d081a5027e 0x1c44070827b0212 0x1ad44f687c90e46 0x1a0c34386911b72) (w 0x70c61f85170802 0x36ec6fb80270142 0xdcc2078e2f082e 0x24fc5eb85b8803b)) (q (w 0x37dc013813f987e 0xa562a3827b881e 0x1cba00ec409003a 0x103c6fb80270ef6) (w 0x26546f9401d803a 0x1f243b48415003e 0x1a0c2a386870d6a 0x70c1c6851704f6))) (q (q (w 0x746dc84090142 0x38bc20b8dbb004e 0x2f4c538401d881e 0x30fc28b85b904f7) (w 0x103c6fb801d004e 0x9c1cd8db6803b 0xe4e00e840f1bee 0x28121f1cef112a1)) (q (w 0xfa600f87dd150e 0x230a216c58f0d5d 0x2846f581cb0daa 0x1f9c36a87f28877) (w 0x2646da8c270897 0x114e2dc80870112 0x2e64013836f0409 0x35145384205803a)))))) (q (q (q (q (q (w 0x11c63438d0486df 0x395421d87ad004e 0x36e41b983950b06 0xa5420b8dbb0726) (w 0x103c6fb8205003a 0x8162c18df6803b 0xa5641186d5105d 0x2840df840d1b75)) (q (w 0x163c14a439383ae 0x39546fb8393072b 0xe8c2194393840a 0x160c72a443b85f6) (w 0x104c20386ae8943 0x13761c985830b1e 0x209442181bb0fd1 0x101c1c945ad9d9e))) (q (q (w 0x1f1c36689dc8bab 0x187e36688dc8bd7 0x1b3447281cb1225 0x1a4433f464b9bd6) (w 0x136274804c8ccb 0x320a397c1371bb1 0x7e421d473d8512 0x1d5e0078c3c8877)) (q (w 0x2c523adc01318b9 0x71c4f4476d8386 0x1ed61118ca28ef3 0x3ae23f9c4411659) (w 0x10fc74e481d8882 0x20a60de8c46903f 0x139a12fc5c104bd 0x341f144e78d36)))) (q (q (q (w 0x17062208ac087c7 0xd4a127c41d049d 0x72c58643538882 0x13c405284c690ef) (w 0x1b6355806c814b 0xd4a2e0c4ff0b81 0xe8474843538886 0x187e30f88e49243)) (q (w 0x2a6474a856f0fba 0x104c6e3864b0b0a 0xe4e26e85d50726 0x3bba26ec55f1935) (w 0x326a2eac08905c2 0x11842dc464b8a8e 0x42428b8c3f0a8a 0x24ae1c980270342))) (q (q (w 0x24bc496c5651935 0x1c643af842306fe 0xf8430088111256 0x2374498882f1166) (w 0x5741c9801d004e 0x5fc0be85eb02ea 0x24b42f5482f9bee 0x9c6fb817f02fa)) (q (w 0x151c071813c91bb 0x1ca43a48c9b062e 0x109c15183d904ae 0x3424662811106ba) (w 0x19d446e881906fa 0x23941d78393004e 0x247c4438175106e 0x1d7c38e86ff0e1e))))) (q (q (q (q (w 0x1b3445d892b0e32 0x5f42f5801d105e 0x1ca60ae8df702fe 0x326c34185471501) (w 0x1ca449e837f0a2e 0x22ec495871d12be 0x7441786cd11ca 0x5f42f5815d004e)) (q (w 0x22ca394cdf702fe 0x101c6fb47499ada 0x2a2c3d6890a905f 0x25ac5a48555125e) (w 0x2b6c2978e7f0a8e 0x1d241c9882f0e52 0x1a0c3438c3f0b72 0x2376013801d0a2e))) (q (q (w 0x24f454587ad1225 0x151c4b58b490aaa 0x1ca456d852f1cfe 0x30fc2dc87490726) (w 0x7428b86830d0e 0x101c46e86cd004e 0x104c6e347299bee 0x244a394cdf70e52)) (q (w 0x1b5446248dd9ad2 0x1b5445f4917922e 0x29324a8c8ef1263 0x21dc2fa8905010e) (w 0x169c00f879505c6 0x29f448889350822 0xe4c23b86e50b06 0x26fc48e888311ea)))) (q (q (q (w 0x9c34285b90e52 0x3bec0d2498d8a8e 0x27a6520883e93cf 0x212251dc2d904bd) (w 0x11c435a4a419a2a 0x30fa532c0270f86 0x151253ec0270b72 0x42453e851717ae)) (q (w 0xe4c53287190342 0x3b92532c0270e52 0x5f410a4a7d8132 0x6840848cfb02fe) (w 0x11c44f6492b9256 0x11c6013839307a6 0x1ca2540c4610429 0x151c09fc027027e))) (q (q (w 0x2f7409f4a6594ca 0x1aac00e87291d16 0x5fc66f4ab3883a 0x2b0628b8cfb0a8a) (w 0x1ff43ef8a1312d5 0x8ec09e82e11e4e 0x1c9400180e30e66 0xd7c1ae82570dee)) (q (w 0x1d543888547083a 0xe425883905ae 0x42467d817d1581 0x19d4209883f0006) (w 0x5dc54040038b8e 0x145c70d8cfb0a8a 0x4f407186f68477 0xd7c1ae8e2f04ae))))))) (q (q (q (q (q (q (w 0x218411d81090246 0xc6e189171b76 0x1da43888755084e 0x27b43e483d907ba) (w 0x151c34384710d6a 0x30fc09f86830b72 0x1ca41c986750a2e 0x2acc5328027003a)) (q (w 0x1ca420983948007 0x8ee1ca872881c7 0x8ec2c7892b1035 0x1a1c35a87c90e46) (w 0x30fc09f86830a8e 0x9c39483930a2e 0xe00180e31566 0x1eb2071c98f1859))) (q (q (w 0x162c4da896b1d16 0x1ca436c8393080e 0x4fc2a380030d56 0x7428b86830d0e) (w 0x2f74717423b804e 0x68c38e895f14be 0x151c2068dbb08a6 0x1eb212bc40b003e)) (q (w 0x95c0504395870a 0x1a0c343823b1b86 0xc28b8c3f027e 0x7439484010726) (w 0x26345384003804e 0x1a0c09f841310aa 0x26fc6dc840711c6 0x8ee01387290a2e)))) (q (q (q (w 0x383c61940038006 0x313c634845b001a 0x2284263425798ae 0x28a42ef44539292) (w 0x235c0c2842288e3 0x1da43888407027a 0x1f2472a882b101a 0x8ec1c986b50f5a)) (q (w 0x33ec08485470b1e 0x2b6c4b587290b06 0x1a1c09f800302ba 0x4f601385170d06) (w 0x101c6e183851c5d 0x26fc4b5813d1d16 0x145c09f823b15b6 0x74394800302ba))) (q (q (w 0x1b3c4614003804e 0x1a4605401d9226 0x399c461413d80ca 0x4cc096821e827f) (w 0x8ee3498ea2830b 0xe4e6ee8e3f1019 0x1c96424810f10a9 0x1ca6402838d119d)) (q (w 0x1cce6428a07197d 0x228628d83250d09 0x229248bc9e910a9 0xdfc49a492b9dd2) (w 0x237a4c6c8b511be 0x236c471880712de 0x24324dfc8d711aa 0x27b642488f91562))))) (q (q (q (q (w 0x281e4268d2310a9 0x2a821cbc11d072d 0x25ac5504a6583da 0x2a861758efe9503) (w 0x2ace337826f0cd5 0x397a560cd0d1091 0x240440589051bbe 0x2644804b0d91fa)) (q (w 0xe144b74b1590a2 0x208c1f088d092df 0xc943414a17942e 0x38843184b2d8a3a) (w 0x1e7c50f4b3f8c52 0x5dc4334b638976 0x128c4524b6b82f2 0x2e662c58dd08947))) (q (q (w 0x1b4c7334b9d9692 0x362c72787910182 0x392c23c8473159a 0x178c5388cd50c66) (w 0xd245a0839f0b06 0x9c6b98b110d7e 0x2d066e8869f173a 0x32325d6ca711ba1)) (q (w 0x16ec6e88027193e 0x3a9409786629793 0x614716821f0946 0xaec77e8d0b0a32) (w 0x328400f8d8b1c9e 0x9c14585bb1ba2 0x18245668c8d1792 0x2eb42ff847908e6)))) (q (q (q (w 0x2e740138c1d1c96 0x75c4e741859682 0x2cf25d6c823117a 0x286e06088e11436) (w 0x310450d86d31759 0x286e6e885831c96 0x38b4752840d0cc5 0x286c2048bb30946)) (q (w 0x393c5ce86c706e6 0x37442c18e4b030a 0x3234142801f1b16 0xda259ec0271682) (w 0x114436385df0062 0x12444a48df10b76 0x2e741458285167a 0x2d046468a71030a))) (q (q (w 0x3742018cdd1004e 0x30cc2ef428597ae 0x125c0c28b9d050a 0x323432280310c5a) (w 0xa166e880271682 0x198c3a887831951 0x14fc084812b06be 0x111c22b821f0a32)) (q (w 0x125c2428a71173a 0xc431684911b16 0x328400f82350c8a 0x32346e880270b76) (w 0xa1471884a31682 0xc43168b9d15b2 0x37445a08c8d0c8a 0x87a142c373004e)))))) (q (q (q (q (q (w 0x2e741428e5d1d6e 0xc4316849714e2 0x37445a08c8d0c8a 0x6145ce86c7004e) (w 0xb540438c848063 0x32fc00f878b0fb2 0x12142488d8b1436 0x160c72580270c5a)) (q (w 0x138455042859ba2 0x120c2278d8a8517 0x77477f84cd09aa 0x38b46e885831c96) (w 0x13861018cb286d3 0x7c20c82d3051e 0x3104013836905c6 0x38b40ee828b1c52))) (q (q (w 0x37444ba85831c96 0x160c72581dd050a 0xa164ba8e2d1ba2 0x310406086d31cf5) (w 0x1afc37282848517 0xdcc0c28e4f173a 0x9ac1d283a904ca 0x88c0a4844504e2)) (q (w 0x1b1c5cc8dd10062 0x1b1a018cb9d030a 0x1da4213818586e6 0x392c6cb85a90f2a) (w 0x2fdc2668b1b05ae 0x11043018c751756 0x1a6c31e897514e2 0x37445ce8c410062)))) (q (q (q (w 0x15845064031804e 0x22ea138c6030062 0x33f433542858be2 0xc41358dcb056e) (w 0x1b3c47242b78c06 0xda620c823e85a7 0x17c6046808b003e 0x1ae429d82b71355)) (q (w 0x145c5a48b1d16a6 0x180c220843f0062 0x2b3a138c2711bee 0xc430182710d2a) (w 0x14ac4a38b4c84e3 0x167c2588eac856f 0x1afc54c85af0d26 0x372a34dc031056e))) (q (q (w 0x1a4c34a84451d3e 0x1a6c3028df70062 0xb2c66e82928d2b 0x1f4c74f869b9a56) (w 0x14fa35fc0311bee 0x1114289868306ce 0xc434a86c30d7e 0x354c34d469584e2)) (q (w 0x14ac6a887a7088a 0x9c40188df70d2a 0x1a541388a708d2b 0xc423e8a0c84e3) (w 0x1fba34aca710ac2 0x46c41588d703a6 0x206436788048237 0x247c36788c48d37))))) (q (q (q (q (w 0x1f4e23e80308d7f 0x1a6c09f81dd05a5 0x237c26a88d492eb 0x111c2b0893e9357) (w 0x2302550c0311437 0x1f4c3634acf95ba 0x159c36347d38ac2 0x2b7658983c495b3)) (q (w 0x194c20b8d250c59 0x3d41128223064e 0x14bc36286830c1e 0x16dc2228a530a26) (w 0x183e24888850b5e 0x145c5488e570a7d 0x12ac3168b2100de 0x1be248860f0962))) (q (q (w 0x5dc11f8ddd1339 0x2a440ae8a9717fa 0x293459080870aca 0x16bc0378547128e) (w 0x37dc13880310922 0x1be34a801d0fa6 0x96a307c52b1d81 0x3c8a12dc8e51e3a)) (q (w 0x103470a8dc11a6a 0x746c484d504b6 0x96e3678837159e 0x1a6c28b85650a7d) (w 0x285c2e186010212 0x8fc35788e502c6 0x105420c840b050a 0x1354018825b003e)))) (q (q (q (w 0x20dc567801d1b12 0x9c43e985af0d9e 0x25c212dc69500de 0x22f22f4c5e905be) (w 0x7c6c386c5881a 0x1da441188d10832 0x25c66c48cbf0f2a 0x68a362cae90d89)) (q (w 0x7c6de8d011c92 0x1e5439180310816 0x8fc567801d197e 0x1be404b81a4933b) (w 0x2cf60b0815f165e 0x2cf42e185c90345 0xa141ba821b0dea 0xba4173801f082a))) (q (q (w 0x285c21288770846 0x135435f899d117a 0x1da441188bf10c2 0x7465f87950e46) (w 0x25c4173c23f159e 0x1726567801d1b12 0x22f44b8c40d047d 0x208c2e481d7037e)) (q (w 0x74037825b0b5e 0x1be3e9869504e2 0x14bc34183671539 0x16bc018859f0a26) (w 0x96e34a8a9900de 0x2ff407780f50d79 0x18b428b8cdd1522 0x15416445c99642)))))))) (q (q (q (q (q (q (w 0xedc1dc83b1061e 0xa641af835b0226 0x1a6c44482350bd2 0xe9c1d28285003e) (w 0x2394204840b073e 0x1c1438b87550fa2 0x1afc65f87950ed2 0x1561b986cf11ee)) (q (w 0x239414cc3a70d35 0x2b3c02a81d703a2 0x12ac5db8f250b92 0x1bc12d848f0962) (w 0x16bc54c8837003a 0x9c46c48df70062 0x25c202ac6950d9e 0x96e1d3869b038a))) (q (q (w 0x6d404f809b17f9 0xe960b5814301fa 0xacc6708087171d 0x8d41d28199079a) (w 0x1f420c801f05c6 0x2224142816b008e 0xe6c1d0823f0ff2 0x25d40e581df0752)) (q (w 0x37dc0db825b11ca 0x96e00e83731b12 0xa14085839b0d35 0x24404b8b2f0df2) (w 0x1bd41b481a30b86 0xf3c1e882e90436 0x108c213801f076a 0x221c47b86bf139e)))) (q (q (q (w 0x1da426a83730d9e 0x42e65f87950e46 0x7c34d8ea512e1 0x102420583a7050a) (w 0x362412d810b11ca 0xa12085c01d0d9e 0x2ffc186875506b6 0x251410786850f0e)) (q (w 0x125c2ba84590456 0x2a844b48c99090a 0x3c942ff85b7170e 0xc400e859f0216) (w 0x10fc1388d891bee 0x1543e983730882 0x1fe2085c695159e 0x86e0db81bb1a6e))) (q (q (w 0x96e2ba8aa300a9 0x6dc0d58af5047d 0x2a8425b84cd0b62 0x1d443a987830e06) (w 0xdcc12d810906ba 0x1542b68acf0fa6 0x1b3c0858585106e 0x239212dc695090a)) (q (w 0x7c3af840b0846 0xec43678a0f1a7a 0x4442b7869a86d3 0x86c5b983690ff2) (w 0xee42b684410d9e 0x23940e98d7c86d3 0x106420687f9003e 0x2a841b4823f1d8e))))) (q (q (q (q (w 0x121412d83b70762 0x1f4c1b982711b12 0x20dc02a856d159e 0x1b3c34a810b0b0a) (w 0x39140d48a9084b7 0x10fc0188517153a 0x6a612d80550216 0x239434d8a170c01)) (q (w 0xf0c3fc865b0ade 0x6a411f81630436 0x2b3c22082711b12 0x336c3678585106e) (w 0x1a5402a810b0ada 0x17c479441a98062 0x1d7c76387d90ff2 0x73c1688d81047e))) (q (q (w 0x1054472869b003e 0x6a414284090736 0x16142b6883719b6 0x36240188acf0216) (w 0xdcc36782710d2a 0x15456e80550fa6 0x15634a8df70062 0x3c64056851d17f9)) (q (w 0x12ea085cdf70152 0x32fc3c587d91436 0x21c0858acf09aa 0x22f20d4cd890062) (w 0x230210dc40d1d66 0x5ac0d4821b0eb2 0x9c46c48df70b5e 0xdcc34a801d00aa)))) (q (q (q (w 0x1da436241a980de 0x23445678cbf0f2a 0x42c0bb8bfc8437 0xc410d80a9015a) (w 0x183a054cd891bee 0x2524442898f0b6e 0xc424881570a16 0x42e34a8df704e2)) (q (w 0x6a441180a90436 0x7402a82711b12 0x2a603783730d2a 0x7440d4c2991179) (w 0x26c5c7421b83ae 0x47c08c82b310c6 0xe9403e81530332 0xe843f38dcb008e))) (q (q (w 0x25d40ef85710752 0x16bc0b5840d117a 0x2a40db821b1046 0x7402a8df704e2) (w 0x6a2054c06f0d2a 0x279a08cc1cb038a 0x2c7456789db19a6 0x15840188517078a)) (q (w 0xc428b8a9d0212 0x8fc08c82711b12 0x163400e806f0152 0x86e34a80550b5e) (w 0x25c06f81650b85 0x218c08484d50122 0x2f6c54e8b1d159e 0xc42b08517078a)))))) (q (w 0x21841388d891bee 0x2a411f8119117e 0x16340c1801d00de 0x86c34a80550b5e) (w 0x2cb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(5,14647012050793696149510),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,810742502202146832),(14,138553499009120),(15,1425454),(16,100957333674368742474727496),(18,16241926258),(19,1982698),(21,16241868914),(24,16712089786),(28,1094503917570736158),(38,1121523315909451977),(42,16711630907),(44,1035928530884812934),(45,55497419007051623021921723318199173186),(48,8892398125847945208020),(54,1035928528602734689),(55,136904231567544),(57,3735528645998027023593271840337698645522653198),(64,62871706577759590912499848),(80,128655746875456),(82,1013423729169129617),(84,136904231567519),(89,927837191354318991),(90,544988885588344857),(96,16241279009),(97,9335133469124001595504),(98,12953460790),(102,1089973924563828850),(104,139100435169308),(112,708186330525489717430808944659),(113,116562125267079),(115,72846340961481884146671814),(116,282270278373146871828672757766),(117,534854176828936409132123234440),(125,64383048328715367900954771),(130,465519862336850895076083253388),(131,304927730919790497906926357888542570594448),(133,1121519466410623118),(135,1585333595797717017),(140,623997042295124683896507342879),(141,1008911880117420065),(144,716156463526002742),(158,114912388046987),(159,8265006138415116664865),(164,2072789),(165,435803256506617749804300730504),(166,239478555724302879372056982676053456799775627191435274),(170,279803768576604378913216659487),(171,129206576603278),(178,136904231567517),(179,6715331001493094449206),(194,136904768684089),(195,25942769221037435847080815516898551768567796441114),(196,139104396083376),(198,16241647730),(199,116562259968150),(200,62871116281940435107168392),(207,299598114081900267279946555406),(212,76171513952041585175117848),(214,1013428677374107791),(215,65288672696703320975310984),(234,132505043869835),(237,1008911879848984609),(240,2089335797133173826439968242941962),(248,132506251927705),(249,31240610582525455226477615699677290636),(258,15705317562),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(270,92918531571846),(271,95117554827398),(272,99515601338502),(276,194621209395299),(279,2454431560583041301546289728946210),(283,8855274904080005603375),(284,6715326495144419672203),(285,75264598429080764441837767),(286,10847144912192706764806),(287,138550948642846),(288,1121524415823773900),(289,279794095989347741577211330592),(290,1117024664487215311),(291,806229005560791174),(292,71946493708433412669367604883407241247),(293,819750800968704134),(294,1035927981531660455),(295,4178456185445957092522482012119072),(296,1035927981128999046),(297,1035927981531652230),(299,8523413692131724148910),(302,1080964526017429616),(303,277330306866150144393750085666),(304,297137347494716231541116469282),(312,16712081594),(317,1139543212379750583),(319,13872496542212319518776),(320,8929282591950352826446),(321,10994736881380184383498),(322,138550948839478),(325,1089973374606123041),(329,837765199746654346),(330,128655343976476),(331,1085481322133446801),(338,123708346933398),(339,36574286156377732552261664),(342,626472622208528154501192302766),(343,5829855740962542395422),(346,515044717463179285298995609736),(347,132506722181320),(349,1049465171511754958),(358,71335294263840300300902575),(360,34155069282443334821085215),(361,138551350526011),(371,41875732741875563404866451752274575392),(386,1080969475833340078),(388,129207784562827),(389,31435871654542306642878486),(391,2028404386284037923462673126735878),(394,11437499272096421175318),(395,11289920815357093109778),(396,65288783476248604570755208),(399,1085491218744606873),(403,837769598330101906),(404,1089971177462849682),(405,1089973376620322962),(410,1819518576525467666),(412,9150666050926625734753),(413,129207784300683),(414,16175079633),(417,9335174016365330169934),(419,16309305525),(422,65289410557456870878118033),(423,12684796050),(424,116012168192135),(425,1080981022584717469),(433,102266997989522),(434,8892199937224012447774),(435,102266997989527),(439,1139543212715466918),(455,14094090329),(456,7674683291064813076510),(457,8264852999535111446559),(458,36574286124865179208646681),(459,6789108968389117878408),(460,127558852821199),(473,279794096099992167325771186190),(478,1139543212648169641),(482,133605159985353),(490,41377130217061116285878842228112162930),(491,7084252354570109820987),(497,7674777888649368551563),(500,4868209155163492134113735046586382),(511,34155991763778153507848224),(512,139104530112690),(534,1139533863913242657),(535,1121523865061171361),(536,139102114103438),(541,869298093518168209),(542,14499591248083033849922),(548,1139543212648186057),(549,128655343878160),(550,1468229558448218118),(553,1067469673812541582),(563,59822521789457141373682874577469112358),(565,297137347494756763937762803746),(568,8892375605649107108009),(574,16309362889),(580,1486246156249423882),(588,1053957775351300234),(592,139103925911648),(593,133053390700598),(595,1121528813870244045),(596,7600878300365559554063),(608,1116992773347090489),(616,153825243721692025864417567331410237456415),(622,133605763522695),(623,1121528810715816089),(624,304924905803189690618667448613309835722888),(627,9335174030111171772494),(634,132506252378321),(635,123709085106321),(636,72845344589573134576918664),(643,1080987069898670224),(644,9335174030106943537182),(645,8855446075510126411918),(650,34156139369260888915304480),(656,1094503917571096746),(659,76171514204273961841918163),(662,76473708761179823500034248),(665,1040455772629557383),(678,133605831123130),(682,15101272268),(691,136904298930380),(692,123709622419609),(693,136903761952921),(695,123708548259985),(697,9150593983438795243670),(708,133602944958611),(717,16980263062),(718,16980181149),(722,37783396483986388673036368),(726,864778000343892001),(727,1638557),(730,1139543212648112304),(732,15705358563),(733,16242229475),(734,16242262243),(735,851282596369686674),(736,72845750544066088493457553),(737,3579028655864109285398),(738,1058472916629209118),(740,41875732788927562612198839682300723385),(743,8670987639222433071242),(746,19647258389713345988214801),(747,8523413684433464967302),(755,1040450275071049862),(757,1135035758756839558),(758,127007485812883),(759,10551785325185745502233),(760,1135009365980487695),(761,76473745627647470988599449),(762,71946493676246668789299004826024402958),(763,132505715474608),(768,2398346975798534291481),(776,9150670557827942711496),(779,1058459725308936346),(780,1950141653927059482),(782,1585329197751205905),(783,138554170146880),(791,2398324453952576544793),(794,7121262966551994310710),(795,9298167905236373741599),(796,9298240006267967496396),(797,2515288693821595256373964144181282),(800,1085496716772851885),(805,16308559961),(807,9335151511563211866284),(808,9298244509318241558704),(811,118761216139399),(812,710614156725252678529719926816),(813,1013428676904624273),(817,133053390503966),(818,1139547611231699154),(820,98968060395688),(827,130568453148416927244681254),(837,13872496542762679066649),(838,1135039063265132751),(839,136902687924377),(842,16980582586),(845,138550948593688),(848,1121531011081502901),(850,626472622208523650349258932396),(851,127008157327562),(855,1008911880251736097),(856,1085496716705276043),(860,136903292166328),(861,8929151952371149299727),(863,16912957541),(864,1139547611231748280),(875,1837536825339363386),(879,56825306493165181198278796),(880,7627097172625338603273428251639856),(887,14351864145614343323654),(888,936862532081139847),(889,14499438098204019736582),(890,14315123789751604543522),(891,2312442300355490579888528234397714),(892,14942159955973048975366),(893,15089733908562725388294),(894,15089887040847405711394),(895,3449143),(896,4381461043096104420541146531512456),(897,3514655),(898,3547439),(901,3481873),(902,1085497266461343889),(903,3449113),(904,3547417),(905,1292558934397468686),(906,3416349),(908,3383583),(912,136905573728409),(913,3547423),(914,106394622720041107409059865),(915,14647165183078376472610),(916,9150422813657874776121),(917,1783493629810917434),(918,1819522426829881402),(919,1008911871862104089),(920,3186983),(921,4169401053257889218574),(922,3186987),(925,3350827),(926,1085496717980688557),(928,3481903),(930,34155991687194967395319822),(931,3186995),(932,138554170064950),(933,129206375235754),(934,2892087),(935,299601136580997818180438376462),(938,3547447),(939,126457663119507),(940,129206509445262),(941,1053955575052951699),(942,80273610948675),(944,139104932929767),(948,3547457),(949,3187043),(950,2398324453952106733582),(951,3252579),(952,14942313105852063088706),(953,15052993570294320398402),(955,3318087),(956,2398328957002448101393),(957,16980582617),(959,76171182131347189529133243),(961,3481935),(962,3514703),(964,711649014735487006),(968,4169450606599229530144),(969,133605159788691),(971,1035908187906162790),(972,1089951383434608754),(974,3383655),(975,2941263),(976,34155991687204313848209440),(979,14564286664),(981,11142297321521979711530),(982,4464634536726706454560),(983,1080944184179867760),(986,53199119357152700186869899),(987,702641815480746012),(988,869296444452053046),(990,8265118726203019632697),(991,12281397278),(992,74962367019223544285446278),(994,1121529913046376658),(995,1053922586415644778),(997,1008893187613794337),(998,7969939295831846011032),(999,9335169527061300076717),(1000,11806208973589243494429),(1001,136902688063672),(1002,3416445),(1003,1843417),(1004,3383631),(1006,702640711069343775),(1008,47153494035810483368894497),(1009,36574286156395326617550880),(1014,1139547611097399503),(1017,9187573055373639950549),(1023,684627416971264024),(1038,15436783822),(1039,136355616964813),(1044,19647221500728248306376718),(1047,16913350849),(1053,9298276039463032750258),(1054,7527100332376132321416),(1068,1008911880251637793),(1069,1121523315305160857),(1071,819735405792378934),(1073,837749804301860922),(1075,864771402066083904),(1077,24181431311140196295327758),(1079,927821796849270862),(1080,1008886590141939808),(1082,23879015370781403396653070),(1083,2292159902539861842452735504695327),(1084,1089995918286594247),(1086,9187564034978970435768),(1088,123617277192009961460531234),(1090,1135039063265132746),(1092,1135006073687965820),(1094,1139543212648243404),(1095,1589806406348177440),(1097,9150512907648506642489),(1098,13577312604387119996945),(1099,133604220297363),(1100,113262180851790),(1101,1058460275534569670),(1102,132505379938511),(1104,133605830910099),(1105,1085495067505270953),(1124,15704998013),(1134,138554170409056),(1163,9150449851754554531870),(1168,76473745654644329338511513),(1173,9150449853955188408377),(1174,136905506365575),(1176,12483125315),(1183,16309223622),(1184,326708294157513406181957256344753058005006),(1185,1080969473349263407),(1186,12322934001327489499206),(1187,1777873),(1188,113813011112078),(1189,11142342353119804121105),(1190,2629919),(1191,1445673074652561430),(1192,15704997955),(1193,9150621011627119288416),(1194,36574286156372784414244886),(1195,9150666047626010296409),(1196,6420237140058287759494),(1197,1053969871388590215),(1198,1292568830941724704),(1199,3449209),(1200,9335142504913243177129),(1201,299616552525263421529146122272),(1202,3088753),(1203,9150593986187708997784),(1205,14564294809),(1206,3383599),(1207,299615645461932311582196629529),(1208,138551418634270),(1209,13872496542763753201752),(1211,1589849285690908694),(1212,226505905602592),(1213,127008089825415),(1214,36574286196931022469922886),(1215,8855148803293056737310),(1216,1364652816010436640),(1217,13490135175),(1218,3481959),(1219,1085496717980852429),(1220,119311240405195),(1221,977397681265098894),(1222,9150666030035837517881),(1223,116562259992721),(1224,133605830647955),(1225,71635164107590728847581198),(1226,11806425149669892284448),(1227,14206428078128464511811598),(1228,8855301932278463569979),(1229,127008089776263),(1231,1094477525801844870),(1232,11437526296992653131814),(1233,138555110105273),(1234,13577348635934796931113),(1235,14027399318),(1236,1085484072322023622),(1237,8855365002463449587776),(1238,14508844018487257410519054),(1239,10551974489564368805902),(1240,31131869222130632009891854),(1241,1085494517749383337),(1242,105561438552128),(1243,1139543212648366288),(1244,914316493377355804),(1245,127007485771918),(1246,136904768422041),(1247,41210936217157393979016444960349552672),(1248,1139543212648317130),(1249,19647258394216945615552526),(1250,1013424278857834649),(1251,1085491219751624864),(1252,12952387614),(1253,7416311780993062305928),(1254,3514721),(1255,34155733428283682287116320),(1256,176478126473248),(1257,14094033031),(1258,1085491219751575712),(1259,24181431311148993462222862),(1260,157786428801056),(1262,1134987379708313724),(1263,123709286916303),(1264,837756402579759239),(1265,127007553347786),(1266,16980385992),(1267,279803768244540444497489870862),(1268,7084369466306188484638),(1269,3383607),(1270,39881383643377746458808254021031510048),(1271,36572404367797585294180384),(1272,19647073926779507122053142),(1273,1292563332980850710),(1274,195611453197918226425913270294),(1275,2547999),(1276,16645005501),(1277,75264192533143952200892568),(1278,9150593972441799458873),(1279,14496743571),(1280,1139544861982597307),(1281,1094504467595583658),(1282,19647258394225192422604814),(1283,41210936217137444710276021427191939102),(1284,9298280537558256320614),(1285,8892375602350840471697),(1286,1139547611231748312),(1287,23879015370789649801011222),(1288,711647911263723535),(1289,1139543210634641553),(1290,9335137998013805895825),(1291,1135009371148263485),(1292,58034269170230913495998497),(1294,16443343048),(1295,13208413754460270542886),(1296,19647110820264355939139598),(1297,41210611520316187947307356373102362654),(1298,14508844000472858901004302),(1299,132505044336841),(1300,132505111175335),(1301,9335169526511208628397),(1302,8486340030308973068315),(1303,132505715417264),(1304,3481969),(1305,129206173802669),(1306,1135039063399211180),(1307,11806208971939372072977),(1308,8855364996965891448886),(1309,2271889873847502041422045460684834),(1310,6494024117452704669832),(1311,1116998273120780461),(1312,871577493332486215196691660830),(1313,945868085222645910),(1314,14161641672),(1315,113813010628743),(1316,123616834470152191827386402),(1317,16624574905800796888285198),(1318,119310971953294),(1319,19647258394225192691040270),(1320,1008893738108371040),(1321,9298167931629888307354),(1322,1116976274834137143),(1323,8560329705972183711912),(1324,936862535436583047),(1325,118761349890119),(1326,1094493470600011923),(1327,13872496542762075086873),(1328,51684530623402246461054990),(1329,13208332681418425950255),(1330,7969700589106529181832),(1331,129207784136843),(1332,129206509420686),(1333,129207784038539),(1334,931005871429744064899861381174),(1335,1139543212648317098),(1336,2072776),(1337,13557522579),(1338,1445686270402904086),(1339,19647258430258388293386262),(1340,9335174030111171870889),(1341,5132063721132078088643744392986760),(1342,102809639051279),(1343,132506722107441),(1344,7526992244335807979656),(1345,15101206735),(1346,129206710821018),(1347,1080959577744744497),(1348,8855301948225745174700),(1349,1116998270905163831),(1350,118761148981398),(1351,123708951306390),(1352,16309108890),(1353,3449191),(1354,127007486197902),(1355,114363102093451),(1356,1843400),(1357,14094229639),(1358,14094532758),(1359,14094573718),(1360,136902688063559),(1361,14094508182),(1362,1035943376841785478),(1363,115462613680263),(1364,63476243346588149052686400),(1365,118760880169110),(1366,29319698112917294823981078),(1367,76171514204273412018995400),(1368,279798327561762288056119066655),(1369,132506990543017),(1370,58337054090517623562469515),(1371,34155733468823776454246414),(1372,29319698112917294823981070),(1373,1042418959786412277015595376678),(1374,136905573728361),(1375,8486186851289478258712),(1376,8265069173412978876431),(1377,86321931624585),(1378,16309223574),(1379,112163474841735),(1380,123709018439840),(1381,16309305557),(1382,129206576603334),(1383,138552291049550),(1384,136905573990569),(1385,129206509060238),(1386,131955556220987),(1387,157786428866592),(1388,1121523865665241272),(1389,14094540954),(1390,133606435053769),(1391,133056142303399),(1392,127007620407462),(1393,1099011915513651410),(1394,136904298872982),(1395,16926990841650492131688462),(1396,11806479192865420607517),(1397,1085497268139204777),(1398,7084252339176946802713),(1399,1121528813870252208),(1400,9150666051479267508390),(1401,710650428004830577800832614425),(1402,10551803340134145040406),(1403,711654513233231905),(1404,127007687565462),(1405,139103993348301),(1406,1589814654229102662),(1407,29319698112943136233275424),(1408,1292563883072307222),(1409,747778050492341194612722188326),(1410,12987052816778052313120),(1411,139104395698352),(1412,127007687368839),(1413,16980386009),(1414,41210936217151951820151936521968410656),(1415,55616491349509745386070151),(1416,1139547609419415733),(1417,129207180583113),(1418,8855364983772758269967),(1419,4612122915974116999197),(1420,1035946675645563080),(1421,132505379938449),(1422,14497235079),(1423,113813011087441),(1425,115462614106247),(1426,7637771781922016583734),(1427,1085496717913743495),(1428,1035927981531652239),(1429,111225344855148633803726895),(1430,134156727574675),(1431,117570471175457090184601610),(1432,8929066367482266591257),(1433,136905574121681),(1434,13208413754460270772294),(1435,9335174030110903435433),(1436,1121523315976364201),(1437,2398324455051618361358),(1439,1058470170803470504),(1441,1121529911972389045),(1442,9298276039463033012434),(1443,1062978718233223307),(1444,16711885004),(1445,1139544312226742453),(1447,116009685147786),(1448,9187514500330804592840),(1450,184174707867680),(1451,3579028681705518268430),(1452,436892599530545169),(1453,115462278439051),(1454,127008090243279),(1455,133606435250389),(1456,1121528814205984976),(1457,299615645461855750389538013198),(1458,1504311682318065678),(1459,96718234826095207838384153),(1460,118761148563591),(1461,864778550032515136),(1462,139104396075184),(1463,932356735510749238),(1464,127008089751687),(1466,2150183023526277184971203076702218),(1467,1062978718233125003),(1468,1085495067505336481),(1469,14496743495),(1470,139104396075218),(1471,113809520967815),(1472,1292568831210225696),(1473,127008090022023),(1474,34154552728566677006180377),(1476,9298276032309361516649),(1477,14497136663),(1478,1135044011537268952),(1480,9298280542513911357656),(1481,9298280542513911234761),(1482,3579064702805016444957),(1483,118761349963929),(1484,16242024634),(1485,1103514961828012178),(1487,132506655146185),(1488,11806479223652350337056),(1489,8707921672960638042284),(1490,127008090169494),(1491,1094507216374653129),(1492,132506990485703),(1493,132506990485680),(1495,1085495067505336465),(1496,76171477315286115515269330),(1497,1121523865061171353),(1498,720663361889706126),(1500,1139543212648243401),(1501,1080987069696835665),(1502,133605831155925),(1503,139104530219221),(1504,130305953980587),(1505,132506923581645),(1506,869298643206905995),(1507,9150620975343235571742),(1509,1139543212648358096),(1511,176478126538784),(1512,117269494144196338226946082),(1513,1085494517883805879),(1514,15101132957),(1515,16980435143),(1516,1089987120515678387),(1517,133606434644107),(1518,16980320409),(1519,11806479192865622130720),(1520,3579064702804949336093),(1521,127008761258150),(1522,11437508310082001494038),(1523,14094483479),(1524,14093443095),(1526,116561924006023),(1527,1085497267065602249),(1528,11806479192865622065184),(1529,118760947646614),(1530,1139547610493149365),(1532,122105197422654854925770786),(1533,819754099772031030),(1534,9298240006262598221958),(1535,133605830877331),(1536,16376553698),(1537,8892393620597372199057),(1538,10551893420373029634070),(1539,12416606363),(1540,55501962298995931146417939957531533322),(1541,114912522731674),(1542,56826413324833400558870668),(1543,819750800968704143),(1544,74960116241692341310070841),(1545,1094503917571219669),(1546,932356186829086859),(1547,34155733468823776722681870),(1548,62871485144761566481203340),(1549,7121294492848293650486),(1550,16242188474),(1551,73450582312183234219262006),(1552,1364652816010051601),(1553,62871780391747587306209334),(1554,1053967120931905690),(1556,1139537713546518727),(1557,1008893188419747873),(1558,114363102011527),(1559,9335119957225003892890),(1560,6715326496793754263686),(1561,118760544723082),(1562,98416425255046),(1563,9335169527061702738093),(1564,8966135548799832473746),(1565,1035943376841785487),(1567,16309305522),(1568,16241868957),(1569,1094498966748709010),(1570,119311106113690),(1572,67707557569739948162424879),(1573,14094123158),(1574,87421308977176),(1575,127008761307302),(1576,114912522723482),(1577,113813010727054),(1578,127007821758663),(1579,8523413689381267292294),(1580,129207784562858),(1581,129206173147179),(1583,11031603344631304355874),(1584,127558852665510),(1585,15638012054),(1587,129207784546474),(1588,127008760782983),(1589,124806650757288),(1590,127007687131286),(1591,8486511180284925698087),(1592,1121528813870399654),(1593,123709085573277),(1595,927828394320977935),(1596,98967590600871),(1597,123709622444235),(1598,1139543212648317083),(1599,8855274911783164182555),(1600,299615645461810701747874029590),(1602,12322934001327489499150),(1603,8855365002462174257199),(1604,7600923336362504347663),(1605,1089970077414260850),(1607,810742502202261534),(1608,931005871798895159290219675704),(1609,9335169527061367193780),(1610,864790096045736000),(1611,1094503917571063974),(1612,1094503917638443174),(1613,16309223559),(1614,1589895470011703334),(1620,12322780866295170981919),(1621,1139543212648366256),(1622,8966153560996902494342),(1623,129206710657163),(1624,1139547611231781052),(1625,435806883542358030672054009992),(1626,133600998711435),(1627,7969939295830436675730),(1628,8855148803289835233310),(1629,123709286916241),(1630,11437274089914821189654),(1631,1585329197751590944),(1632,13577348635934797389872),(1634,11437274089914821238809),(1635,65289410719586457463455889),(1636,1121528814205984944),(1637,1008921229322158224),(1638,139104395862223),(1639,1139547610761617589),(1642,1139544862318485692),(1643,1094503917571219657),(1644,139103321661585),(1646,16308854923),(1649,810742502202212376),(1651,98967590625448),(1652,2312442301262406305528384630046738),(1653,8486430115490425069607),(1654,15704998003),(1655,1008905284121591904),(1656,1008893188151312417),(1657,255032272593907155633241767950),(1658,75264524642109965081100456),(1659,38219077798237607464932362195090923552),(1660,9150620988537844391975),(1661,16308715670),(1662,16309166281),(1663,16309362842),(1664,34155733428273785071722518),(1665,1139539913509134509),(1667,11806425149670160719904),(1668,11806208974138932191257),(1669,94018513068170),(1671,23878056036510077672480790),(1672,2398328957001978265617),(1673,4868293345967603203088656224075916),(1674,12987016787981637378080),(1675,279794095952431733781381193750),(1676,10551749296938616569873),(1677,129207784259723),(1678,13208337187768711438383),(1680,129206576603271),(1683,1085496716705767594),(1684,129758144340138),(1685,132506923409578),(1686,123709085163665),(1687,123705595469969),(1688,9150670557827942711495),(1689,1855545175393820704),(1691,1013428677642551441),(1692,1121520016233693344),(1693,9335137998015349260457),(1695,9187577559522083152025),(1696,1121520016233332893),(1697,9335174031210683621558),(1698,1085497268072161446),(1699,122406174417886809864421391),(1700,1139543212648169648),(1701,62871263855890825760309384),(1702,1085495068646301872),(1703,14508844018487257410486286),(1704,16175014064),(1705,129206173704365),(1706,1085497268072161425),(1707,1085494517279621265),(1708,9150404801458388541468),(1710,1022608598670017849016742961166),(1712,9298086840439994327101),(1713,9335174029561348718773),(1714,626472924366146531820909822121),(1715,1049431081818857606),(1717,1589801458478759958),(1719,1121528812259319953),(1720,10551893420373096783894),(1721,1139547609419391129),(1722,67132504457827065467285634022837059613),(1723,1085466478256726161),(1724,8855446014478036377647),(1726,23878683284360327426474001),(1727,34156139337725794375295008),(1728,792357796324418850233786949664),(1729,10588994084000590200861),(1730,1121528813870317752),(1731,96718677764131256539545629),(1732,138554572750960),(1735,2914887322415409610766),(1736,62870046285209169762017416),(1737,1072087206259336866963938205728),(1738,106394327382951211756339232),(1739,702640713217089569),(1740,138554573144176),(1741,7969952794534355320968),(1742,9150512902143969075257),(1743,65289853400915678606860424),(1744,810742502202245148),(1745,1080962878159519856),(1746,65288783422209257534333078),(1748,105565599457344),(1749,98967926169768),(1750,6862891410292029530143),(1752,1139543762806513837),(1754,128656686399566),(1756,136355146842232),(1757,128655343992862),(1758,7600896314764337471503),(1759,16912957547),(1760,9298167906338033598497),(1761,128655344189494),(1762,138549069176862),(1763,138554169868318),(1764,10551974491763392094230),(1765,1135009372759752872),(1766,127007485706263),(1767,16913416251),(1768,16913416378),(1769,8855148809893817745441),(1770,1090003616747274445),(1771,1058457524204880006),(1773,711652310518341665),(1774,711654513232846881),(1776,9150422813660022513722),(1777,936862535571259531),(1778,6862837345655286128655),(1779,9298275989428407902297),(1780,9298276039463033053394),(1782,869295894763380881),(1783,109964048695360),(1784,8670987641971212140682),(1785,131957100331120),(1786,76473450479738993033724076),(1787,16913350842),(1788,138555110105268),(1789,864778549764112448),(1790,74962367014717749728796822),(1791,9150593986187239162008),(1792,124806851911818),(1793,127007486197841),(1794,8929151952371149709393),(1795,138555109621880),(1796,127008090218646),(1797,1058470170803527819),(1798,131955556827248),(1799,1040450825162973326),(1800,58337459990950886725853323),(1802,9298086856938037305359),(1803,129208120115407),(1804,139104395862161),(1805,133601334313099),(1806,435805674616520401644369838214),(1807,12322861933837510909966),(1810,8670987639222433144970),(1811,102264246001680),(1813,102264782872600),(1814,133053390454808),(1815,128655343943704),(1817,9297870667660967288857),(1818,138554572169328),(1819,1013424279059169433),(1820,9335137963375833579550),(1821,596758434229898198144056254608),(1822,138555109081203),(1824,12323397862193168048142),(1825,139102449688775),(1826,133605763915936),(1827,1094501168389406920),(1828,16307675159),(1829,133055940870240),(1830,131953878524016),(1832,136351925076083),(1833,136355683713144),(1834,128657894359136),(1836,1121498023584948377),(1837,133606434619531),(1838,14497013907),(1840,34154552733070276633559054),(1841,8523368654485780480183),(1842,864778000075071521),(1844,16309199026),(1845,123709219807439),(1846,139098824359964),(1847,1396198901371297842),(1848,1058472920522293455),(1849,138551351525440),(1850,72846304000435343800713398),(1851,1094498418737930444),(1852,702645114417717281),(1854,74962256293718157952106630),(1855,1094501717541290188),(1856,118761350373577),(1858,16309297361),(1859,534854175943384603354314457224),(1860,1058470171273437386),(1861,1116998272919207993),(1862,38219483530618670629929661365341126678),(1863,14496686215),(1865,8634085138376321482785),(1866,864778000343957537),(1867,8486322008206566809616),(1868,86444911428887246354432014),(1872,96723215973969593341706272),(1874,34155733428278184124866585),(1875,1302574),(1876,886434588447054839993682411584),(1879,16926990787607296603275286),(1880,1085494517279613073),(1881,48058970730734766980005920),(1882,8855364983771751915550),(1885,138551015473182),(1886,9298001254454955204623),(1887,8855473083357954695207),(1889,8596691704486682026016),(1890,1139534415279677585),(1891,1013428676904345745),(1892,102816551452718),(1893,594269252609454745176567570470),(1894,195611453197918226425913270297),(1896,8264961087019841667105),(1897,255039526444008785631066185753),(1898,1121528814205796521),(1899,4178651795082777512440015679045646),(1900,1008911880251703329),(1901,1499182),(1902,1950076232918056982),(1903,8929057396574412693618),(1904,10551893412126692392977),(1905,127007553347789),(1906,1531950),(1907,123314123386405014953541657),(1909,9187577553474769535182),(1913,1085491219214500000),(1914,118761148833927),(1915,138554706690072),(1920,10551803340134145040398),(1921,76473745654671270729228504),(1922,1089955232597557302),(1923,127007485771923),(1924,8377647825138995449960361045000223),(1925,9335174030110903435477),(1926,1121528813870252205),(1927,8855301933373747224606),(1928,720663362091008142),(1929,7711567773113227837576),(1930,136905372278937),(1933,11142342363015744405542),(1934,9298239982621621100591),(1935,23878683279857277890461727),(1936,8486213898727913283599),(1938,138553901662310),(1940,12322933991431280402446),(1941,806238351946498182),(1942,1094501716937072787),(1945,73147539250063987224690802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a446084cd02ad 0x3bc54e421b997e 0x218c258851704b7 0x28c04e85c91522) (w 0x23043f384cd0922 0x32fc30e85a90436 0x36246fb80310f16 0x2a411f811904e2)) (q (w 0x15434a801d00de 0x68c72481a48437 0x8fc08c82998062 0x15400e806f0152) (w 0x86e10d87190d2a 0x86c043810b05cd 0x2a411f811902ca 0x9c46c4801d00de))) (q (q (w 0x7a037c69500aa 0x2a6205865b1bca 0xccc383803d0275 0x57c07486ef0432) (w 0x1a6c08885ef06ba 0x1f9c20a856f050a 0x22c0488097003e 0x1c3c3ac8acf1c2a)) (q (w 0x1d7c3b1871913d6 0x21c05488bd15d2 0x21846fb80310cea 0x8fc23288d1117e) (w 0xf414c823e807b 0x161441187d306e6 0x1bc54c85810ace 0x3ca2054c69500aa)))) (q (q (q (w 0x134085cacf1542 0x7c3f3823719ee 0x102c32d83a7050a 0x1d7c57488bd0812) (w 0x2a438f87190f06 0x23441388d89007a 0x161441185810ace 0x1bc54c87d306e6)) (q (w 0x1d6201ec0550d2a 0xc2026c9df035a 0x1cc08540319c8a 0x36fc01881eb117a) (w 0xb9441188610d7e 0x2b3c26c8419003e 0x2b3c2f88ec70fce 0xf476387e7009a))) (q (q (w 0x16141388d891bee 0x2a642c085670afe 0xc602a869500de 0x1f9c0e981cd0351) (w 0x1f4c01881b71a6e 0x15fc54c85671046 0x15403785850b02 0x135446540318d2a)) (q (w 0x13616b8be0807b 0x1563f386cf0ff1 0x1be41186cf106d 0x1ce02081e502a5) (w 0x289a054c469030d 0x42e227889d1bc6 0x198c0188039178d 0x28c1c841199b76))))) (q (q (q (q (w 0x288c3f184d51d6a 0x210c171806d0c96 0x213401888550812 0x7c6dd86630072) (w 0xe642488510232 0x350208cccbb1591 0x3f4606413b9a5a 0x32ec280835282cb)) (q (w 0x2b220c3c5971592 0x6a60c3859709e2 0x146c79685b90d09 0xadc5c841ad8646) (w 0x1b4c42041e58bf2 0x16542c8811883d7 0x5641a581528233 0x86e3488ad08433))) (q (q (w 0x1f92138c30d0005 0x225214cc8a7038e 0xb8c32f42e789b2 0x16a405485a68667) (w 0x1d7c3c584250846 0xf4c38d87190e2a 0xd4e0078cac8697 0xa1b4c6751725)) (q (w 0x1b0a18ec027063a 0x144c2958683180e 0x13ac44e8c0b0d26 0x16dc4c843918922) (w 0x2a6c5e9824a8737 0x177c51482cf0a2e 0x111422a85fb145e 0x201a167c9470b16)))) (q (q (q (w 0xe963fd880d03ae 0x22321d4c1cf1055 0x2c4c22243c38b16 0x104445e43cf8a56) (w 0xc560888755062a 0x154c18a87950b4d 0x1cbc74588a711c6 0x43a18ac8070b42)) (q (w 0xcd2087c5a10e5e 0xd74345827f1a8e 0x1d544af89af01c2 0x1e543c687230e22) (w 0x44418a801f021e 0x168443288d30e5e 0x229c47188070aa6 0x49c43340e19d16))) (q (q (w 0x37ec67d410f823a 0x145c4e98b6b196a 0xc5628b89d284ff 0x33ea19ac56f1531) (w 0x30fc43380f10736 0xf4618a85b714d6 0x30ec3678b131bdd 0x5f407788bd158a)) (q (w 0x145c18a806510ce 0x39943d643d187a2 0x238c74589b50aa6 0x22f401886870d9e) (w 0x10442c488070d06 0x2dc433810f186a 0x33ec5488a8500d2 0xc5413f851707a2)))))) (q (q (q (q (q (w 0x18a44c9863084ff 0x116613a8d6687a3 0x305214cc299107d 0x335c2224469892a) (w 0x33f466544eb9826 0x27c08f81b48a27 0x2b4c2d789e08a37 0x2242fa45678882)) (q (w 0x148c0a9456d85c2 0x24a41f0882c8ae3 0x17a6047814c8b93 0xc22f8c02f0de1) (w 0xc545bf460f881e 0x20c25882bc8cc7 0x15c629485708107 0xc1b58663004d))) (q (q (w 0x161c44e8ab28d2b 0x49609286628d7b 0x148c331c133154d 0x277a291c60f12ce) (w 0x49429146bf8a56 0x2782092cef50d7e 0x2dfc4d38617015a 0x494620813308ba)) (q (w 0x103c34a8d210d2a 0x2c4c2f3806c824b 0x394c60e8a711c96 0xc409280271ba2) (w 0x35e44d64523881e 0x263c51580390672 0x2564043827f1aa6 0x1d64357801f0526)))) (q (q (q (w 0x10245388583082a 0x9e42078031024a 0x12442978bff0b6e 0x2a140b7817702ba) (w 0x147434186870006 0xa4a01cc5230646 0xe46fc8227082a 0x103c018851d0d06)) (q (w 0x49410885230646 0x1b5462c87c68073 0xdc2291c21510c6 0x37e44d1822500b2) (w 0x1a0c2db862d0dca 0xc428e8bff0922 0xe429183230006 0x111202cc125081e))) (q (q (w 0x263c05843239546 0x114c20a8417159a 0x16ec2c38a7108a2 0x3744248862d0c62) (w 0x49401c8059004e 0x2c4c7044039881e 0x374418485bb14e2 0x16601c840f004e)) (q (w 0x1b422889a91bf9 0x161c53885831caa 0x4940018df71b72 0x164249840f0062) (w 0x19467d43718072 0x131c2bb8a9e8a47 0x124c1b8852315a6 0x2dda01cc0590072))))) (q (q (q (q (w 0x3bc5424059892a 0x854712437181e6 0xdc4248840f024a 0x2b7453841258072) (w 0x2a0c2e1801c892b 0x3a540ae8a97099a 0x4a45488bdb047e 0x103c20484950262)) (q (w 0x49424880390212 0x185c23b8e62892b 0x2a5422d89e300ca 0xc2424a85bb0922) (w 0xdac01c4125824a 0x2c7201cc1250006 0x9cc57841259bd2 0x9d430942738bb2))) (q (q (w 0x1b74211436b8902 0x169c3d687950ed2 0x148e2288a98892b 0x179e2df89f90d05) (w 0x184e0b4809b0369 0x1a562eb85391871 0x1afe63c8c6b18e1 0x315c607803516fd)) (q (w 0xb3414946c5989e 0x123431f86410cde 0x1b1a149c4e51a4e 0x2c62166c6051146) (w 0x123622085570a1e 0x184a378ce811631 0x8ec29d470783c6 0x6a211dcb49088a)))) (q (q (q (w 0xe1476641a983ea 0x1c5e19e8ac88e1f 0xaa2edc6210bb5 0x2a14013472f8822) (w 0x1f4e610894a8f8f 0x4442f783851601 0x221e0dd8d188fc7 0x2a6244ac32d1915)) (q (w 0xc246f8431f863e 0x25a616b8d509147 0x16f4534809d0f31 0x116c704811d024e) (w 0x169a122c547048a 0x2f3c4ca4975939a 0x23841c681dd113e 0x24ea4c9c553004a))) (q (q (w 0xf344cec6dd19aa 0x9c3d680b50d0e 0xe342a989931266 0x94470881503ba) (w 0x9c343899c9327 0x4446b8499d879a 0x4442f489ae9347 0x183c45b841310a6)) (q (w 0x227c48d88f310fe 0x94470803103ba 0xc401288e11662 0x1e543b487230e22) (w 0x9447081dd0b4e 0x331416084268bd3 0x22dc429837d135e 0x1c8c3aa840f031a))))))) (q (q (q (q (q (q (w 0x23840ee889f0ed2 0xa02160c031004a 0x8d418589f5088e 0x178c2fc8111124a) (w 0x22dc4fd885306fa 0x227c20782cd031a 0xa0640a802511c2 0x1cb42dd86d90d19)) (q (w 0x136c48187711ce2 0x13341408933197e 0x154416087950b52 0xebc2f485470a96) (w 0x23cc01380310c2a 0x238440a81dd1236 0xa064c98939004a 0xaa0c6c18d10a5))) (q (q (w 0xb0645b802b881e 0xb362488a271531 0x26a2185c281121e 0x136e22084510bb6) (w 0x23842edc37d0581 0x9e44a5818c8bd3 0x124419986330c5a 0x1d7c3b2896d1462)) (q (w 0xc2c49985e9146e 0x20543fb81d9113e 0x373a185c02511c2 0x1cec49982830c7a) (w 0x1224319877d0666 0x17c24e829f0c5a 0x12e405f8279090a 0x1f64518870b058a)))) (q (q (q (w 0x28dc3af876512da 0x9447082e10c2a 0x240c35d85db113e 0x1fdc0ec889f0616) (w 0x2fe01288e1102a 0x9447085db1029 0x8d429189248617 0x2b3445b8087058e)) (q (w 0xa04487803902ae 0x25b405f84cd05c2 0x7641858a370ebe 0x227c01288e1102a) (w 0x1db40c640bf8fee 0x227c01288e105c2 0x2fc35d82c10fee 0x63205fc815113e))) (q (q (w 0x1c6401588b71346 0x9447084270ebe 0x3532160c89f102a 0x2b3454c80c708e6) (w 0xa04487850102ae 0xb3448140c7817e 0xa0448780c10582 0x31c2fb89c68583)) (q (w 0xa0448780bf0a02 0x243a063c2c105ae 0x22da166c2811de6 0x1d7c38c802b1346) (w 0x7d4429883315d2 0x31c48182cd03d2 0xb0416b8d491276 0x243c060889f0a02))))) (q (q (q (q (w 0x9447088150502 0x1f5c5c540c7817e 0x21fc6b884d1088e 0x1d7c38c861511e6) (w 0x227c0638933132a 0x2384140890f0182 0x214a160c18d004a 0x22dc05280870eda)) (q (w 0x13c401c849102ae 0x24cc17182c11206 0xa04487889f018e 0x2fc01288e1102a) (w 0x9447088150bb6 0xfc05e40a5804e 0x1c241418217053e 0xfe00586f30e6e))) (q (q (w 0x8c07281610e16 0x293c2ea8a050eca 0x24ec1f084251386 0x20a454c858308ca) (w 0x214c3fb808905c2 0x7c40f381fb1066 0x227c479887f063e 0x29409b802511c2)) (q (w 0x2f606080270c2a 0x8c0728161007d 0x252c4e185d507d2 0x1c2c0c682e30112) (w 0xf843af876512da 0x15bc41987f71b0e 0x21fc54c858508ca 0x1854052813711e6)))) (q (q (q (w 0x2f449980c1004e 0x24ec44f802511c2 0x21da011c5831b9e 0x243c48d88f310fe) (w 0x227c01288e10046 0x1e6428c87c6807f 0x37346e440bd819a 0xdfc12280870cb2)) (q (w 0x58c49c85bb0766 0x227c46680311146 0x8c060890f014a 0x9c32a802511c2) (w 0xfc4818039116e 0x2b4c22e80cc817f 0xfc481802714d2 0x27405e40c7817e))) (q (q (w 0x240c05f80c70146 0x21e43bf403f807e 0x10fc276858f159a 0x310401384910b5e) (w 0x27443b8902813b 0x23cc43f803f1066 0x1954011890f1236 0xfe44f802511c2)) (q (w 0x16ba04ec19502b5 0x322a05ec0fd069a 0x1114019807d0b82 0x10427c80db01ba) (w 0x385c01340bf83da 0x18f405e8a52818f 0x261c31480cd079e 0xdc406385bb0b9e)))))) (q (q (q (q (q (w 0x1ac42488d210f32 0x24cc01380a50046 0x3b7c05f40bd807e 0x7b44b581590432) (w 0x8c2be8a530a4a 0x169a05fc0a50082 0x1e2c37184230d5a 0x1c641f087d50ebe)) (q (w 0x5d40d188330e36 0x29cc3cc80bf02ba 0x382c31886290c66 0x238401180c1121e) (w 0x2f44818099004a 0x9c2dd8bc3113e 0x374449d803f1266 0x31e79980a4817f))) (q (q (w 0x31c22b8a451631 0x31e3cc80a512d6 0x1524267822f0b95 0x1dac2d385a90452) (w 0x1e2c5d082d917a2 0x1e1c3ec87690492 0x246c479887f097a 0x238401180c1121e)) (q (w 0x2640138615004a 0x14640634137913e 0x12f43cf8136818f 0x25ac063853d088e) (w 0x24ec05f8485092e 0x2f44818099014a 0x16ec5e18925113e 0x2fe01f8933004e)))) (q (q (q (w 0x184424083ed14f5 0x26dc1568a6f1b56 0x35241de888d0c7a 0x2f0c35580a5017e) (w 0xfc49980270b76 0xb5c13c8d4e817f 0x382a063cd4914de 0x4743cc8137892e)) (q (w 0x4240638dd1024e 0x30405285bb017e 0x26401f8933004e 0x2fe44f80bd1206) (w 0xcc416c825f0d65 0x2b9c2118427133a 0xfc499887f06fe 0x257c05f85c70132))) (q (q (w 0x1e2c582875f0e3a 0x243c44f8d710e32 0x8c06080bd1206 0x424782802511c2) (w 0xdfc24a40bd814a 0x11141488d2a818f 0x146428684550f32 0x151c29f854316e2)) (q (w 0x243c49d8dd1018e 0x238401380230182 0x2f401588b7004a 0x2f2c05f803f1266) (w 0xfc4998027017e 0xac2868b1a8057 0x2d5a05ec03f1266 0x68a05fc57d090a))))) (q (q (q (q (w 0x31e05f815d13b2 0x13cc4818099017a 0x243c44f802b099a 0xfc49980230182) (w 0xbe44908c8a8057 0x109205ecd49077a 0x169c1f08ae90152 0x1c6438a875f0f16)) (q (w 0x5d40d188330e36 0x246c479887f02ba 0x238401180c1121e 0x133405e893b004a) (w 0x9c01589390062 0x2a6052803f1266 0x1dc469f889517f1 0xf8428f852f140a))) (q (q (w 0x23cc43f88330b3e 0x8c060889f1236 0x15ac49d802511c2 0x11c1ea41e7814a) (w 0x79c0f685af1e2a 0x24942dd82350e7a 0x2a456d856b1722 0x133426784d3017a)) (q (w 0x243c44f8099018e 0xc420788b70182 0x24e40528023004e 0x2a601f89330056) (w 0x13cc69080cd0f8d 0xfc49980a91206 0xac49c8031004e 0x149c6ea84448153)))) (q (q (q (w 0x24e42b2850d1726 0x24cc01580a5004e 0x2f2054c0a9007e 0x24e401880a91c32) (w 0xfc49980270056 0x1e542d4402b814a 0x246c479887f0ada 0x238401180c1121e)) (q (w 0x227c01587f7004a 0x294a052c4cd007f 0x2b7c31e84db0b5e 0x18b454b85bb0ba6) (w 0x25640588d2b0c62 0x55c2488d21159a 0x1874499803f1c0a 0x23cc43f856d0f2a))) (q (q (w 0x304487889f1236 0x66c011802511c2 0x294013802b0fee 0x18ea011c72f031a) (w 0x13a45644025893e 0xfe26a89d08057 0x124422e80af0995 0x2a6271889a814b)) (q (w 0x2042057c1fd1c6d 0x30640c80bd8d9a 0x225a066c4071d15 0x2ea465b8b450c42) (w 0x24fc54c85170afe 0x1f5c20986cb0046 0x306060840f1032 0x63652e810b0ffd)))))))) (q (q (q (q (q (q (q (w 0x1a6a085c4410215 0x6ac3fe40c18182 0x2e421782008357 0x2e60cd85850fae) (w 0x20044038d831ae1 0x2e43ed8a0b03fe 0x2b1408481b71016 0x6ac2c287fb0fae)) (q (w 0x275456c8373158a 0x207421f86031726 0x30440c87d71532 0x11040c68b928173) (w 0x2e427786571532 0x39a05cc7d70182 0x2a62060ca990bf6 0x2e406080e788aa))) (q (q (w 0x2d7c05e40c18fae 0x2e406084f51dee 0x202a05cc5831032 0x1b546be881115a6) (w 0x3b143fd87db07a6 0x1f5c36788190b32 0x2f62098805100e 0x9f44088e5b1c59)) (q (w 0x201420c8801017a 0x3a1414540bd8826 0x1f5c05e81b70b62 0x2f60bc8413100e) (w 0x1a40328a911c59 0x38b205ec413017a 0x104c05e8c4d158a 0x1b3c40c40bd8fae)))) (q (q (q (w 0x6362c1869a8183 0x1c643af8d071dc9 0x16140848e950342 0x2e440987d7158a) (w 0x63405e87fd100e 0x283c77240b99dee 0x424242880b0357 0x2a645488447089e)) (q (w 0x1ff474a893f158a 0x1f5c0ae818d017a 0x2e605c8ef70b0a 0x2e41f085850ff5) (w 0x2e62c188071032 0x6360c680bd880e 0x8a0f3c6cb1031 0x163c06041ed992e))) (q (q (w 0x376c1d28413027e 0x1a6a060c80d083a 0x8a0fdc4070b1e 0x7ec1c941ff987e) (w 0x304403840d0ffa 0x8060c6880c83f7 0x85e3f2808b1155 0x2f2117c40d109d)) (q (w 0xb9467940bd8222 0x91604489371252 0x8a12fc1110319 0x33f401142818d0a) (w 0xa7e1fb8d628517 0x2a62160c40d107d 0x101c5d142cd88fa 0x18ac2428a6085cb))))) (q (q (q (q (w 0x2d246b242f98c52 0xc7e5a48b108617 0x267c01343318c86 0xe96009800f0006) (w 0x16b21a9c3530045 0xef63578e95066a 0xf5648386cd11fd 0x1f6a060c0c1100d)) (q (w 0x1ff21f4c7df0386 0xfa61f481d9038e 0x82410582071495 0xfb675488de8417) (w 0x10be4658b35118d 0x333a240ca030045 0xa7e1cf829f0662 0x8a157c2af10a9))) (q (q (w 0x1a6401143318a2e 0x12263408022873f 0x8a24ac67f0045 0x16dc011449d8d06) (w 0x12e633a86a2893f 0x16f2268c99f0045 0x19f401144d38cea 0xca633a832889b7)) (q (w 0x8a274c6910045 0x143c01144f18d2e 0x143e28e802289f3 0x8a195c6750655) (w 0x1a4c01143218642 0xc9619280228a2f 0x16ea28eca910045 0x2b2c011451f8cea)))) (q (q (q (w 0x14965a280228a47 0x8a2b7cb430045 0x2efc01145b79762 0x16f65d380228b77) (w 0x8a2e7c6751721 0x1e4c01145d5927e 0x17a644b80228bb7 0x8a2fbcbbd0045)) (q (w 0xf14011463b94ba 0x195e6218022878b 0x8a1a3c3470045 0x307c01146599802) (w 0x19fe33a8b8c8cfb 0x8a340c6750f9d 0x326c01146839076 0x1a3633a8c368d0b))) (q (q (w 0x8a348ccb10045 0x19d4649454d8a9a 0x1a5e33a86a48d27 0x8a34cc6c10045) (w 0x33fc01146a399ba 0x1ab667d80228d4b 0x8a23ec47d0045 0x148401146b19a86)) (q (w 0x1aee6fe80228a43 0x3742360cae30045 0x391c01146e38cea 0x1c2672280228de7) (w 0x8a385c6751b61 0x19d472547159c36 0x1cb63f980228e37 0x8a397cbff0045)))))) (q (q (q (q (q (w 0x39dc01144018802 0xab633a82ac8e77 0x8a3b5c7c10045 0x264401145898b12) (w 0x1e4e73f80228ee3 0x2aba3cccabb0045 0x19d4293479f8cea 0x199633280228a4f)) (q (w 0x2e6a3e0ca0d0045 0x19d460e47cf8cea 0x1f6e64c80228fab 0x9a3f9c67512c1) (w 0x24b401140278cea 0x1f163e280228fef 0x128a3ffc6751731 0x86c01144a38cea))) (q (q (w 0x200633a8c408437 0x8a325c64b0045 0xe44011481597b6 0x6b60d680228723) (w 0x8a414c8a10045 0xb3c0114833965a 0x79633a81e4859f 0x8a1cdc39b0045)) (q (w 0x9fc01144eb89d6 0x179e2f3802284ff 0x8a11dc23b0045 0x137401146958d2a) (w 0x20ee562802289bb 0x2f62289c5130045 0x49401148538cea 0x19d633a87c6824b)))) (q (q (q (w 0x8a246c48d0045 0x39a40114315862a 0x21e674280228f8f 0x8a43fcb4b0045) (w 0x26644654023859a 0x22566f38912859b 0x197a44bc3310931 0x226e428884912fe)) (q (w 0x97a44fc9f3034d 0x11ac32e41fd83fa 0x135457f446b8cbe 0x22de20688a69143) (w 0x101c45348cd907e 0x23ce36588ba91c3 0x3b9247fcb490b16 0x101c4538e8b139e))) (q (q (w 0x158c58988b51156 0x9c538858b111a 0x20fa481cb0b115a 0x22b448181bf0826) (w 0x208447f88f31616 0x23fe3218d2891e7 0xb02481c43f1bfd 0x23cc251490f837e)) (q (w 0x246e66c87e491e7 0x22ea062c0c50865 0x23ce47986cb0b1e 0x29c2490c1cb11c1) (w 0x249614284a30516 0x14740bf817d10bd 0x2382496c9470d0a 0x2c6c3f2856d8ada))))) (q (q (q (q (w 0x24ce454885d115e 0x22a442e88af0ad9 0x22ac43b88e08adb 0x22d42b687e5131e) (w 0x6fc2d487951266 0x22bc2c3858f1042 0x20fc26688a910ba 0x574356456d924a)) (q (w 0x68c499c10911c3 0x1b2c41f80991ae2 0x1e54391856d1176 0x24b249cc4cd0b52) (w 0x249449c88ab16de 0x24842b688bb0d96 0xa2a2b6c925107e 0x2a642c188bb0d96))) (q (q (w 0x3422b6c56d115a 0x160c41f88ad037e 0x14f40768e8681a3 0x1644237847b1396) (w 0x48c4a3859913ca 0x14f609189a681db 0x167441081d7116d 0x34407688ad0a7a)) (q (w 0x74445640d1836e 0x3b62ce89e51042 0x7460e281dd1199 0x1f9441f8b0b1d8d) (w 0x166441081cd0372 0x200c07681d1115a 0x14f648d88ac81db 0x14f22c8c1d703a6)))) (q (q (q (w 0x229c16081bf0376 0x233229ec0ed0b22 0x166445681c903be 0x217a2c8c53d1042) (w 0x158c53286131306 0x482309c0470246 0x23360da80d500ea 0x352a309c6130b39)) (q (w 0x1ee431a807d01a2 0x229c1fe80c5073a 0x1f9402386131da2 0x20842ce85990b22) (w 0x3460db80ed0a7a 0x3b6410890f1159 0x200c0dd83350fc9 0x20fc41080ed0372))) (q (q (w 0xcd440140ed881a 0x22b40e987e5039e 0x208407688a703ae 0x2762b4809c81db) (w 0x229a0dcc1b71079 0x62c31a88cd1da2 0x1fc04e81b90202 0x3b40db80d501b6)) (q (w 0x229c28d8ed08373 0x62c07e843310be 0x3b403a81b70326 0x12bc0db883d0327) (w 0x367c65d40cf819e 0x6dc25780cf0ad2 0x6dc78940cf81da 0x5ac0db8bb4895f))))))) (q (q (q (q (q (q (w 0x40431a88a71da2 0x33c0698d2f095e 0x33e07681b70372 0x6e604d809f10bd) (w 0x3b4445381970865 0x33c06580fd0372 0x32e0db80ed1a5e 0x194077802f10bd)) (q (w 0x6dc0658f12895f 0x3b41cb885e8197 0x33c0db8151005e 0x194479851c8a37) (w 0x6dc0ad851b00d2 0x61c768451b819e 0x1d406e8635114e 0x32c0db802f10be))) (q (q (w 0x3f459281b90202 0x61e06780ed0a36 0x18d4453855f1da1 0x1fc04e81928a7b) (w 0x32c07681b701ba 0x61c0ac853d0a36 0x146c08080fd0372 0x27607681b7019e)) (q (w 0x34c06a8b1b1511 0x33e2c6896a8197 0x3d424e418781da 0xd245fd40f781ee) (w 0x47442f419384d6 0x6540a98075024e 0x6560c381b701da 0x100a1a4c59301d9)))) (q (q (q (w 0x6bc36f851b8566 0x26c0b480d30826 0x10741a48ed10242 0x61c07680d1036e) (w 0x6be04e8143032a 0x306c06984af0331 0x6dc1ce83a30c6a 0x3721a4c14301da)) (q (w 0x32ec36f8a3f0326 0x217c76880ef0276 0x50c07681b70242 0x6541a488a7035e) (w 0x1b2c28e4121813a 0xbc090806900ca 0x32a068c0d11176 0x59c20c86df0566))) (q (q (w 0x35465d8ed1023e 0x229c0d780d101a6 0x3b40db81430692 0x3b42068c195013a) (w 0x65406a8cbb1e22 0x6dc06881530206 0x37208fc0ed030e 0x4ec65d83ad04d6)) (q (w 0x107408f81b91da2 0x40c10c8195013a 0x6dc068815301fa 0x34a08fc0ed030e) (w 0x47c45386351d1e 0x6dc06881950432 0x20c0c74121830e 0x34c090885f00ce))))) (q (q (q (q (w 0x1ee431a8c1b01ba 0x3f408f88a70746 0x3440a982190206 0x6dc04e8187032a) (w 0x16bc076408381da 0x272a041c083008e 0x22b45ea89c508f6 0x6dc453829903be)) (q (w 0x27604187e501da 0x20c07685850a0d 0x22b40e482c081a3 0x3b406881f1023f) (w 0x34604e80830fca 0x344639811f0fc9 0x34604e808301da 0x34408f8597015d))) (q (q (w 0x20c3f280ed013a 0x16c44d38bd4813b 0x77c456855f0246 0x3b40db840d114e) (w 0xa92057c0830fca 0x2f54062846f0286 0x6dc2af85b1032e 0x7244568299013a)) (q (w 0x20c3f280af107e 0x6a4076408381da 0x20fc0ec88b6813b 0x20c40187e50382) (w 0x744456409d813a 0x20e0418803013a 0x2764538e8b0299 0xda42ff851f0efd)))) (q (q (q (w 0x3a2c5ef40af8cfe 0xaa062c083114e 0xae0fb8bd50b2e 0x192423e828b0cd5) (w 0x13fc60140d194e2 0x9c39e803081db 0xc208fc0d10a3e 0x3c01a81070826)) (q (w 0x251c17789fb0496 0x47c5b08cc91a8a 0x3b4111822706ae 0x160c3248a710c06) (w 0x3b6068870b0b1e 0x2c1a083c6870d65 0x344076868d0566 0x89c1f8869281a3))) (q (q (w 0x208c0eb88c281db 0xdfc153411f917a 0xe741d180148243 0x61e093887082cf) (w 0x63e0068c550bad 0x6dc57b81190725 0x14ea08cc58f0336 0x64e06a8c1908fe)) (q (w 0x235a0cac1dd0751 0x656060819515da 0x7343f485551d8d 0x3a54412880713ca) (w 0x6be2c781950b2a 0x6bc73c85551d89 0x163c74a81950b2a 0x2b220dcc40d035f)))))) (q (q (q (q (q (w 0x6e454c8af709fa 0x6e62c781b70b2a 0x10340e8cddd1091 0x6bc08c858f0372) (w 0x46c2068c2a8233 0x336408c41af8b06 0x6fc38d41af835e 0x1b4c41141b9880e)) (q (w 0x7ac0dcc4070372 0x7660d786af080e 0x10b20fbc7331369 0x1a1c32c42998b06) (w 0x22c459a89730b66 0xa9e2ea8793088e 0x280437680f10bcd 0x14543438633093a))) (q (q (w 0x22ac74585e512e6 0xf3c4b588b114da 0x112445a82a709d6 0x161c2c58331153a) (w 0x257c3c5879d14e2 0x22e404185a70f1a 0x1dc407886ac854f 0xbbe32b82b383fe)) (q (w 0x22e445680cd0f59 0x151c4b58b490aaa 0xbbc32c86870106 0x3361988adb0b72) (w 0x22d43f28d7701ad 0x16a21a4c4d509ae 0xd26041834915fa 0xd2445685830e91)))) (q (q (q (w 0x11d4455806900c6 0x17541e2885f088e 0x121414580cd0d0a 0x148c28e8adb088a) (w 0x7fc19283470662 0x32bc066c5b905de 0x2d24342879310be 0x7fc192833115b6)) (q (w 0x18d4101434985de 0xb410b80d501ae 0x4240438545154e 0x20fc04181a10346) (w 0x169c3c5817b0e32 0x12cc34287f70a8e 0x5fc2cf867d0956 0x14941a4815d02ea))) (q (q (w 0xbbc1a383310106 0x2a72016c5230b42 0x35e2c587950c32 0x1f5c456802d0b4e) (w 0x19f441f86850a8e 0xcc4041817f02f6 0xa9c066402d85de 0x2a6c01b85470bba)) (q (w 0x22b435686a50d0a 0x148c1a485250b06 0x63c06642178662 0x85c42f8411195e) (w 0x7fc192833115b6 0xb2066c52305de 0x3b22016c0cd02ba 0x111c55b80cd8952))))) (q (q (q (q (w 0x170c5f388ab0106 0x574142817b107e 0xcc453887a70a3a 0x22ac3eb88ad09aa) (w 0x256a0c7c0830a8e 0x85e0bf82151536 0x10644538d751115 0x8409a84070eee)) (q (w 0x147444b8485001a 0x16e43ad85c7042e 0x22bc0c1859f054e 0x1354295802d10ba) (w 0x1e2c3ec87950ed2 0x22ac3eb88ad1a2a 0x11f423280830a8e 0x2a742b088b90ac6))) (q (q (w 0x86198818f087e 0x22cc27585a51161 0x20842c788bb0d9a 0x1f5c45684d50042) (w 0x22e421f85471156 0x370a010c18f0ac2 0x1f5c4568285054e 0x840c785610a8e)) (q (w 0x1344534021916a 0x5ac20688211aa2 0x1363eb88ad0a8e 0x42454e858b0509) (w 0x574026883f0342 0x169c3ca87230662 0x151c04187d7115a 0x31445d404d914a)))) (q (q (q (w 0x20843f2858f175e 0x3160418af516b2 0x354445382d71d41 0x25ac062883f081a) (w 0x2b6c08484851692 0x13435286ad0a3a 0x1da44a38331114a 0x22b42d387950e46)) (q (w 0x22ac2a380830fae 0x2ebc04e404d8042 0x2d640d280570fca 0x25ac08488030342) (w 0x129435286ad1692 0x217445784850af2 0x1c8c3b489471152 0x22b42d387950e22))) (q (q (w 0x22ac2a380830fae 0x840268413107e 0x57406681a28043 0x104c41f80210a3a) (w 0x169c3ca8723009a 0x151c04187d7115a 0x4240958e988043 0x15e424986ad042a)) (q (w 0x169c3ca8723005a 0x151c04187d7115a 0x13618a80870042 0x68c10a8177107d) (w 0x13428e815d152e 0xb45268087062a 0x169c3ca8723128e 0x151c04187d7115a))))))))) (q (q (q (q (q (q (q (q (w 0x170c41f40218042 0x217c6118179099a 0x22b4542837102ba 0xf145ae8a990b72) (w 0x1a1401683310106 0x136010883b0212 0x160c4db8d951159 0x1c643c586cf1176)) (q (w 0x229441f882115ea 0x217c6578179102a 0x424342808301de 0x1bc415d88ab1076) (w 0x84026802d093e 0x1bec773409d8662 0x169c26780970122 0x1e0c3c584b7097a))) (q (q (w 0xa12062c71f0e32 0x229457a88210b1e 0x3146b8888b0822 0x20c454885d115e) (w 0x17544558109088e 0x200c06f8485009a 0x854095883f023a 0x27428e8497005a)) (q (w 0x31601086851076 0x283c44584110509 0x20fc06288ad0b06 0x121424b82150256) (w 0xb4041809d0a3a 0x4242ea84470d0a 0x13445580211076 0x11545388748809b)))) (q (q (q (w 0x842ea802d0b72 0xf3c0134021809a 0x1363f08866805b 0x27646a81f711bd) (w 0x218a062c37f0845 0x2392066c17702f2 0xa0a0c1ca1707ae 0x157c5cb418f8542)) (q (w 0x1eac382867683ef 0x102c17242178bca 0xb9650c8870854f 0x60e0c18a171179) (w 0x224170837d1441 0x206445d87f911ca 0x38607088428693 0x28c40d28cb91135))) (q (q (w 0x16a43ca878f0e46 0x28d42c78c2b1282 0x18cc115824b0446 0x147c00f862d15c2) (w 0xc242348067027a 0x133453480870922 0x8543184067959a 0x263c033813d8422)) (q (w 0x1244566802f1352 0x424198850d14d2 0x19e29c803901e6 0xcc21d4c411117d) (w 0xa033c067004e 0x13221d6c02f186a 0x14e41d683d79cd6 0x14e456643ad80ce))))) (q (q (q (q (w 0x12fc318442d875a 0xbc1088215085a 0xeb453483ad01e6 0x39ac1f140f38a72) (w 0xeb603380f30a72 0x3cc1d680ab07ad 0x1752033c53900ce 0x124401385350a72)) (q (w 0x14e40d984ca81e7 0x262a033c06701e6 0x15f2079c5370ab2 0x14ea0d9c49302e6) (w 0x19c0d943ad80ce 0x1aa4380849c8367 0x66429881410202 0x3406781348283))) (q (q (w 0x12c2d740cf8812 0xf5e204800d026a 0xcac2c784b906a9 0x102c183432b8baa) (w 0x2f140cc807900ea 0x7bc0a383d71c22 0xc1e204800d026a 0xc1c0ad8ab502cd)) (q (w 0x1024006813503de 0x125c4174307819e 0x37b405980710b1e 0x10cc17680790556) (w 0x2ecc0a0407183de 0x1474203858f00c6 0x18e0f784090662 0x9bc03184071001)))) (q (q (q (w 0x50c2198101002a 0x33c0d9807103de 0x3409a83070286 0x5cc18381970812) (w 0x12c022850480c7 0x12c0cb815a8097 0x1944338863f12d6 0x10cc1fe81f115d6)) (q (w 0x12e0f783a305fa 0x111458c852902b5 0x181c13a881f12d6 0xe8c26f804b0bfa) (w 0x5cc0cc404b83de 0xc644b5807b00e3 0x1ee080800d08b2 0x3402782b70631))) (q (q (w 0x56c23a832a809f 0x26f402784410ac6 0xbdc00a810100f6 0x102470884070602) (w 0x1c200acbc503de 0x540a1816700f2 0x6cc031804b178a 0x1024006813503de)) (q (w 0x12e5a48cb6802b 0x108a027cbc3004d 0x19c70440639102 0x101c498407996ba) (w 0x2ce208895080f7 0x104c42240cf8c2a 0x1e140a1cca90283 0x283c1ac842682cf)))))) (q (q (q (q (q (w 0x26446982c70532 0x32a43c387050ed2 0x65e21b8435108a 0xb843388b1b0fd5) (w 0x104c2c3819705ae 0x34433485fd11a6 0x1b34001831d11ee 0x239c067801f12a2)) (q (w 0x11c203dc07b0c2a 0x17f42c3889d1852 0xc7447b80d10cd2 0x18544a886cd0006) (w 0x151c03c407b80f6 0x65e5a48078819f 0x27e424e41b3894e 0x25ac2728ee283df))) (q (q (w 0x58c6c741f180f2 0x22c0dd8411117e 0x1fac7588a9884eb 0xaae2c2882704ea) (w 0x143434386890d81 0x178c03088f70242 0x19c43378d4911ea 0x18603d88ef15de)) (q (w 0x14fc090c1090b85 0x133458d85590a1a 0xf4c300880900c2 0xbcc0df840b11a6) (w 0x209c20888bf02c6 0x9d43f582ab11d2 0x102c4694061904e 0x104436788be84eb)))) (q (q (q (w 0xade16b8b6c8557 0x1202176c37f084e 0x18f45b682cb1002 0x23bc20882ab11ee) (w 0x13aa030c06100f6 0x26a2165c49f130e 0x200416542f78a56 0x1ec47783af00f2)) (q (w 0xb2e1d4806111ce 0xf4c30081f11011 0x209c20888bf02c6 0x18447388d30596) (w 0x3446fa40618816 0x23bc24f86cf11ee 0x1b4c1d7806100f6 0x2f0c50e865883e3))) (q (q (w 0xbda165c49f0b7a 0xbde248807908b6 0xc0a183cb9f14e1 0x89453881891aaa) (w 0xb5c1bf84208313 0x1fcc69d88f5079a 0xc1c0c48c6b166e 0x34431e858b111a)) (q (w 0x1da416586cb11ee 0xbdc4738ca90f0e 0x10dc21a840711a6 0x7c445f80611122) (w 0x504030c07b11de 0x15345e184448313 0x1ec477849f0b7a 0x22fa03dc6d30312))))) (q (q (q (q (w 0x184422807b0826 0x124451385ae80c3 0x32ac15588f680f7 0x13d444e85128313) (w 0x6242c389b705e6 0x104445f86cf11ee 0x2a7a0f8c5e30313 0x1f2c0ae81218242)) (q (w 0xa5c2778a8511d2 0x2bfa14bc4cd108a 0x1bcc2a388e90396 0xa2c14b88e70de2) (w 0x211421b84350662 0xa5e266840b11a6 0x2a5c149825b0301 0x1ee198807b150a))) (q (q (w 0x1adc12dc03111e9 0xaec3ce85470f86 0xcc403d81890b96 0x106420881f1052e) (w 0x1844768439086a 0x22fa0c4c3a90da6 0x178c08341f18da6 0x23dc15b82c2820f)) (q (w 0xa4e45f86cf076e 0x1fac0bd80891089 0x12dc47384f315a6 0x21c21b8435099a) (w 0x55c0a188e6852f 0x10dc21a8087052e 0xf3c28f883a8557 0x9e42488d270c62)))) (q (q (q (w 0xaac25e82c911ce 0x4243d18785086e 0x1d541ad829306be 0x10e42e887a50e0a) (w 0x6244488235086a 0x55a0c4c06111da 0x1e141648087052e 0x17443d287a30e0a)) (q (w 0x23b421c8435046a 0x1044448429380c2 0x59c3d142938526 0x104444882350ba2) (w 0x10dc21a829311ce 0x59e03088ed0872 0x1e8c3c284370285 0x10e444882350ba2))) (q (q (w 0x50e03088ed086a 0x1b2c30185170889 0x15ac47b86c70d86 0xdf447a880909ce) (w 0xdcc20388d306fe 0x59c13c88e71a4e 0x59e20881890286 0x9d4149c37f04b5)) (q (w 0x1faa13ac1670312 0x12f4266808d142a 0xa5e21b8435096e 0x33342488d311351) (w 0x18f42c3829711ce 0xc436788d311ee 0x17443d187850526 0x22fc13a8891046a))))))) (q (q (q (q (q (q (w 0x10e421a818902ce 0x2cc0b3c06111da 0x23d41bf88d28313 0x181c338869905fa) (w 0x161c323889d088a 0xdcc0a188e70d7a 0xc34068835b0cd2 0x1b34001831d11ee)) (q (w 0x1b442e887a50eaa 0x6244488931046a 0x184476816711de 0x23a2030c439086a) (w 0x21141de81cb0b32 0x23c446989950826 0x59e2c188e88287 0x10d44a286bb11cd))) (q (q (w 0x4240b388f1086e 0x1844f587d906ba 0x1d7c0a14189861a 0x234c355837f0312) (w 0x15ac1d5414380c2 0x88c2ff86990f82 0x13a43278a710b16 0xc741ab814311ea)) (q (w 0x1840018027077e 0x19742748abc8287 0xd6c30d88f506e6 0x1d543d887ab1342) (w 0x17443d2879d0e0a 0x10d40a188ed046a 0x23c446982e30872 0x1b3447b802700c2)))) (q (q (q (w 0x50e30a8003061a 0x88e21c843514c5 0xb1c1af819d0281 0xdfc03088f105c6) (w 0x23a466c8808833b 0x71c0e581c30fd6 0x1fac09d88e884eb 0x21141de81c70396)) (q (w 0x239a09dc1b711a6 0xb403c41c780f2 0x88c47388ed0b16 0x10d43c189851952) (w 0x9d42138765086e 0xa4e03088f105c6 0xa5e47a837f0282 0x10dc21a8ca9038d))) (q (q (w 0x1e7411188ed0fb2 0x23da0a0c141038f 0x23da14bc6cb052e 0x71c3658b490b16) (w 0x2b3426a88e6838f 0x160c23c866111d2 0x26f422285e308e6 0x52436588f70b16)) (q (w 0xa4c5b383731012 0xb8c36588f704ea 0x1ec43af806111e2 0x234c4228891038e) (w 0x23bc46982970826 0x14820e3c8910286 0xf1c1e482810af6 0x4243564275893e))))) (q (q (q (q (w 0x2b4c4738a0f0527 0x9d621b843504ea 0x31a42eb845b016d 0xd5c09d827514d6) (w 0x50c477849f108a 0x9d620981c71122 0xdd41bd829d16e9 0x1eac09d8427084a)) (q (w 0x88c3d287690e0a 0x23ac209827511da 0xb8c1d7800710d2 0x50c03088f111a6) (w 0x6744ca413b9122 0x1e943b487050eaa 0x10e421a8235166a 0x9d61bf806111e2))) (q (q (w 0xcfc32e89650d65 0x8b43ed86f50bc6 0x23c443488eb0456 0x99c06d422d80c2) (w 0x1fac3ed8a5704c6 0x197426680bb0bc6 0x1d440438a310cbe 0xb8c1ab819d058e)) (q (w 0x6dc24f806111e2 0x9d447684810c66 0x2694674419d9122 0x25b437f87b106b6) (w 0x1cd4116819d0e7e 0xa7424082830c66 0x1c43488eb04f2 0x23c417183af0012)))) (q (q (q (w 0x9d4476837f00c2 0x3692003c89111de 0x1f6c52b880904ca 0x1ad42f185470272) (w 0xc3424486870d66 0xd5c1af835b0212 0x1bfc4af81b7093e 0x168c4f288e88013)) (q (w 0x1b8433086b711ee 0x8ac3ed8be30bc6 0x25b44af87b10012 0x127c03088f10e7e) (w 0xd7409c8808833b 0x122429c830d02b2 0x1adc34385470d82 0x127c4af86ff0d66))) (q (q (w 0x36c3f54139836e 0x1ecc33084cd0176 0x178c1b5826f0272 0x7b43ed8af104e6) (w 0xb0c162822b010e 0x23c41718007033a 0x23b424f837f00c2 0x23bc44888f504ea)) (q (w 0xdac09c4007836e 0x7b43ed82730bc6 0x10843b180090456 0x18447882e3000e) (w 0x9d4476849f06fe 0x1e477889111ea 0x1b6c244818911ed 0x23c4359865d0d0e)))))) (q (q (q (q (q (w 0x2624f88f500c2 0x9e463384eb0281 0x178c3ed822b1e36 0x25b44af8a310012) (w 0x109c3af87630eca 0x9d4476849f000e 0xb8c09d88f506fe 0x23bc03088f111a6)) (q (w 0x101c0e388910286 0x2613c8c66800f 0x1b3c4a2816711ed 0x23b411187a30f0a) (w 0x10dc21a82ef093e 0x184478889106ae 0x1c49888ef117e 0x2ee00388bf0da6))) (q (q (w 0x95a06dc00703e1 0x4e624f80790bee 0x4ee5388b130789 0x36c47786cf11ee) (w 0x22fc05d88e71262 0x1b3c47b4007800e 0x2ee45f83c514e2 0x1a06dc0070822)) (q (w 0x50e4a881418822 0x1274343897d04b5 0x23b421c843501ea 0x5042a3806111e2) (w 0x143c542850f01b6 0x2943ae41898286 0xf3c0c484b100b2 0x16600380db0286)))) (q (q (q (w 0x164052c14103e1 0x1e144a2816680b3 0x23d447b8b350f46 0x10d445f80310d9e) (w 0x23c44768439086e 0x50402c88e700c2 0x13540eb8b5480b3 0x163c4748827128a)) (q (w 0x18621b84350b06 0xd5c24f841105dd 0x16405280b3000e 0x2a42aa4007800e) (w 0x1c20a88a880b3 0x1f5c07385d4814b 0x2ce0bf89508153 0x239c65484171089))) (q (q (w 0x2cd43d187850072 0x23b421c8437086a 0x36e44880071152 0x239c42283bd141d) (w 0x1cec08481310b0a 0xcc4396858115ca 0x10d432a80db11ea 0x1c4548409086e)) (q (w 0x36e05480a51122 0x6dc0848a0f11cd 0x155438b883b0176 0x103c20b88450b02) (w 0x10dc21a80db11e2 0x29444880071152 0x1d7424b8b3e814b 0x2c2424f872f1672))))) (q (q (q (q (w 0x1c45483310ade 0x22fc6e488268177 0x4c42078815108a 0x23a4552875d0212) (w 0x22a43ab8331014a 0x77445040db800e 0x1a143fb85471012 0x10244698437086a)) (q (w 0x29447480071152 0x199447b40e791e2 0x36c47785b90d9a 0x1e1c39184b50662) (w 0x10dc05288e9128a 0x36e073843511e2 0x23bc366806111ed 0x234c06d80bb00c3))) (q (q (w 0x23c400388a90812 0x102403088d28177 0x18600388a911e2 0x1d7435184970a41) (w 0x2c24030849f0e5e 0x2ec47a8b3511da 0x10d44a287811526 0x1c4548439086e)) (q (w 0xcc447880a511d2 0x2ee266812080c3 0x176c38c854712f1 0x2a5c043875d0346) (w 0x21140e580bb02ae 0x2a14591815d082e 0x22a420488d30922 0xcc405288e9000e)))) (q (q (q (w 0x147206dc06111ce 0x198c3ae84930166 0x18447380db035a 0x18600388a90662) (w 0x105c54b80bb1089 0x16bc28e8d9702ba 0x234c08581d50926 0x23a400388a90812)) (q (w 0x2ce1988061014a 0x26406dc4151121 0x10dc21a815d10ea 0x102446988450396) (w 0x29447480071152 0x42450780da81cf 0x21140e580e70d5a 0x10244698437086a))) (q (q (w 0x29447480071152 0x1c52059c0b311ce 0x1c45480b30262 0x209c4b48be08167) (w 0x5f40b78547117e 0x102446985db0b12 0x29447480071152 0x16340c0406180c2)) (q (w 0x4cc356840f153a 0xcc400388a90eba 0x22a420b80610166 0x103c45f4061800e) (w 0x1a9c03c40a58da6 0x1c05288a88167 0xcd474a400780c2 0x66c20e85850fba)))))))) (q (q (q (q (q (w 0x29658d866e80c3 0x68a06dcb810341 0x8ac1b740e792ba 0x1a844444121858e) (w 0x147c302873d1786 0x36141b486c30d8e 0x50636586e3004e 0x2d3c52285fb0bbd)) (q (w 0x50e58e846116e2 0x47422a8a991129 0x5f428c8c6d0a76 0x160444a41678a8e) (w 0x113402d416f8d96 0x10f438f87750f06 0x13542a8854b135e 0x5bc50485811226))) (q (q (w 0x171c48f86d10936 0x215c2a38079120e 0x16e00381e70d96 0x257c37f8be50d65) (w 0x6262c28e3282df 0xe140b7871d034a 0x11142ff8e3d112a 0x79c2f1809900b6)) (q (w 0x104409385df003e 0x2d3c42b88bb0212 0x25ec5c18b710a1a 0x277400d8b1d08c2) (w 0x151c03c89070dc6 0x214c1e5401b8d96 0x103c32982271466 0x9c31684b10dc6)))) (q (q (q (w 0x13ec42c89f480b7 0x104c73a85c110ae 0x10441bf801f0496 0x2394371800d1176) (w 0x17ec2ef822b0d96 0x103c2938e3d033b 0x150c084805b080e 0x1434258844508aa)) (q (w 0x5fc24b8caf0c5a 0x9c371801b0522 0x1b2c2a38079120e 0x7c75289128037) (w 0x79c42b84111532 0x47409584551c6a 0x31b429d88bb0b9e 0x5f428c8e5d02ce))) (q (q (w 0x1b8c03c89070036 0x118a00dc5470d96 0x59e01b85390cea 0x244c42b8ea503cd) (w 0x27742c0812f024e 0x1b2c2868519088a 0x185c483853b035b 0x38d42a386cb02ce)) (q (w 0x9c00d8411003e 0x101c47241678dc6 0x215c0f38b85038f 0x1b8c4ee812f024e) (w 0x75e71a86cb1176 0x12144898189141d 0x79c42b8ea5088e 0x474095853b0afa))))) (q (q (q (q (w 0x18e448381d70a32 0x151c0848167087e 0x104400f82351c6a 0x24a437180270a3e) (w 0x59e36588bb0036 0xb220ebc4130dc5 0x9e44898dc11302 0x111463385810b5e)) (q (w 0x215c04c854308ae 0x143471a854703ae 0x104400f8235071e 0x24a437180270a3e) (w 0x7c636588bb0036 0x27740f88b69120d 0x151c0b3838f0a32 0x3a2469041678d96))) (q (q (w 0x3a1a0f8c6390922 0x20640db87f90082 0x20dc2f781a3110e 0x1d0400482c88447) (w 0x9c22182230e3e 0x24a411a851f0a8e 0x2643bf86cb0036 0x7c36581f1120e)) (q (w 0x9c00d851f0822 0x5742a38aab0dc6 0x5ec42b817d02ea 0x2e22004c6cb0dc6) (w 0x17344fa85e3030a 0x1c7433d8e331526 0x49c0d3889f03ce 0x241c04c80090212)))) (q (q (q (w 0x5ec4ee885703e2 0x59c0ae817502fa 0x38d4208801f046a 0x147c2a386e3004e) (w 0x1b2c45d801b1252 0x38f41b981408013 0x38cc38789f50283 0x29a40f38235120e)) (q (w 0xdc0178127003e 0x151c01381090822 0x215c0ba801b1252 0x59e36586e302f6) (w 0x12142bd8a5b10e9 0x1d0416482790c62 0x8d404c81a30e3e 0x1c5c31b418582ba))) (q (w 0x14344d441f1836e 0x241c22e84910a82 0x104400f81f1030a 0x5d40bd885702ce) (w 0x22ec49485470dc6 0x147c0138bc30d96 0x1678036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(3,67),(4,9298239977125003026521),(5,14647012050793696149510),(8,98967590600839),(10,7121154867514808877195),(11,98967590600851),(12,810742502202146832),(13,138553968189529),(14,138553499009120),(15,1425454),(16,12214747190),(17,15638208626),(18,2515288693821595278891962281033762),(19,1917043),(21,123708951240861),(22,119310904819827),(24,2039994),(28,1695927),(30,8855274878243026100282),(31,1445717609303105568),(37,75263380822356014283292818),(38,58034195383254618657792033),(39,132506319429747),(42,138550948528144),(44,1058469622054510790),(45,76171182023247602050613363),(48,123699420471327),(49,8296297847301297351307029624668192),(51,14161666199),(54,1035928528602734689),(55,138550948626460),(56,6936696433976766726283),(57,65287861012938631364616327),(60,15503917263),(61,72846451538358585695387762),(64,62871706577759590912499848),(65,12214255649),(78,594273485620800896698564214798),(80,128655746875456),(82,1085497266796888209),(84,15503990898),(87,5111783785292146880856301776625779),(89,15503843530),(90,544988885588344857),(92,123707944271896),(93,7748573816608593797146),(94,8301877089866191462423),(95,63474287563835883835883534),(96,1008911879848075288),(97,9335133469124001595504),(98,11806461178467179749408),(99,63472184558449734371762190),(101,35228436569034580907816840072040382600),(102,837756952268292154),(103,15503843417),(104,139104395567159),(107,13024540842195536830490),(109,19647258430245742634549270),(112,614076294640216613692354863168),(113,116562125267079),(115,19647110820264355939172366),(116,282270278373146871828672757766),(117,534854176828936409132123234440),(118,9335169523759543853171),(121,977394928861765774),(123,134150821666930),(125,64383048328715367900954771),(130,465519862336850895076083253388),(131,1693488165703065656),(133,132505044328587),(135,864775251229229120),(140,16979787809),(141,1008911880117420065),(143,8265006138415385100321),(144,747792257178853931371249131534),(146,9298276030116109803634),(155,129207784398987),(156,8671010159969080557682),(157,139103993192562),(158,1058456972905496710),(159,8265006138415116664865),(160,9298244499415120109625),(161,8892371093802873602183),(164,2072789),(165,435803256506617749804300730504),(166,239478555724302879372056982676053456799775627191435274),(170,279803768576604378913216659487),(171,129206576603278),(178,56826413324833400894414988),(179,76171218786105519403589721),(183,127243907144476693860114454),(193,1135012671697158205),(195,8264830478787793731680),(196,9298172409935512739865),(198,15100739608),(199,10994750418568285085706),(200,62871116281940435107168392),(201,519997688058791453318951583884),(202,1008911880117485601),(203,136904701501644),(206,188590803699424823138215485666965761888071611333599254),(207,299598114081900267279946555406),(212,15100780689),(213,56520196985852417506795542),(214,41874961950872878254591277908539924527),(215,139103321686049),(217,136905372786895),(220,8265010625519586385951),(227,138551015473216),(232,8264852999535111446558),(234,132505043869835),(235,16912736371),(236,1139497577613254689),(237,1008911879848984609),(240,2089335797133173826439968242941962),(242,9298280541963484201075),(243,138548666589208),(245,102265185525790),(246,1058472919313989746),(247,1117008168993833074),(248,76171218885185260222685215),(249,31240610582525455226477615699677290636),(251,123709152288921),(253,123155503128600),(254,8301904116411758010391),(255,15168061554),(256,10201333784),(258,15705317562),(261,247723820377620494),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(267,20106906193156853304402915175497547814),(268,7969808679346279465096),(269,1139547609419292786),(270,92918531571846),(271,95117554827398),(272,99515601338502),(276,194621209395299),(279,128655813328926),(283,8855274904080005603375),(284,6715326495144419672203),(285,9187518995683692052594),(286,10847144912192706764806),(287,138550948642846),(288,1121524415823773900),(289,279794095989347741577211330592),(290,41875550215019623198408184581956222993),(291,806229005560791174),(292,71946493708433412669367604883407241247),(293,819750800968704134),(294,1035927981531660455),(295,4178456185445957092522482012119072),(296,1035927981128999046),(297,1035927981531652230),(302,1080964526017429616),(303,1013393482733314071),(304,297137347494716231541116469282),(312,1916979),(317,1139543212379750583),(319,1058451475145834560),(320,124258908258418),(321,10994736881380184383498),(322,138550948839478),(325,14027399282),(329,10335698967),(330,128655343976476),(332,139101107109921),(335,9335174029558597247157),(338,123708346933398),(339,1062978719843885228),(342,626472622171607639805522198643),(343,9150296712870456139806),(345,15167807602),(346,515044717463179285298995609736),(347,139104396075057),(349,1049465171511754958),(352,106115086336030),(358,8855301948774091194429),(359,9335137995815386775666),(360,34155069282443334821085215),(361,138551350526011),(370,67706930159792552986853409),(371,13577312604387052888081),(374,792358098593123057195991621664),(375,124257297678450),(380,584378731272890501937238499342),(386,1080969475833340078),(388,129207784562827),(389,76473745650164370754699433),(391,2028404386284037923462673126735878),(394,9597673586),(395,11289920815357093109778),(399,1139547608614109365),(400,102816619585650),(401,116562327077014),(402,102816350888050),(403,837769598330101906),(404,819754100241612915),(408,1728626),(409,13577312604387119996975),(410,15100747921),(412,9150666050926625734753),(413,129207784300683),(414,16175079633),(417,9335174016365330169934),(419,15168086130),(420,41874576540524869911435861665813618710),(421,47688082829924539403196348378600677402),(422,65289410557456870878118033),(423,12684796050),(424,116012168192135),(425,1035941174060408946),(433,102266997989522),(434,8892199937224012447774),(435,102266997989527),(436,9298280541962477576307),(440,129206509035667),(456,9187564045424196706418),(457,8264852999535111446559),(458,36574286124865179208646681),(459,6789108968389117878408),(460,127558852821199),(461,1058472916428152946),(463,139104664068210),(466,15705006227),(470,118761148956823),(473,279794096099992167325771186190),(478,105563720744993),(481,139104396075225),(482,118761148981362),(487,129207180583116),(488,581900130225930512271197724686),(490,138554170261582),(500,711652313672458273),(502,886437612163876186140134916160),(511,34155991763778153507848224),(512,139102516559986),(535,886437612163849164542370693178),(536,139102114103438),(541,869298093518168209),(548,1139543212648186057),(549,128655343878160),(553,1067469673812541582),(563,59822521789457141373682874577469112358),(565,61146921975065661993044060364001869858),(580,134155586650226),(582,1121522765348323442),(586,134155586912370),(588,1053957775351300234),(590,134154512908402),(591,129208120270962),(592,139103925911648),(593,102266796138550),(596,7600878300365559554063),(608,1116992773347090489),(616,842271545871089778),(617,15705333875),(621,124808731189362),(622,123705326887026),(624,304924905803189690618667448613309835722888),(627,9335174030111171772494),(628,139104933027954),(629,1058472920589369458),(632,139104664330354),(635,123709085106321),(636,14295916658),(644,9335174030106943537182),(645,8855446075510126411918),(647,14161174642),(649,1008921229321699442),(653,9298023808194401697969),(654,13557252210),(655,15436898419),(657,15168348274),(659,76171514199764863649734771),(662,76473708761179823500034248),(665,1040455772629557383),(678,124259109650546),(682,15101272268),(691,71032251147682252334416007),(693,136903761952921),(694,941352388282204207),(696,7859263322892843270280),(697,9150593983438795243670),(708,100615649910898),(717,16980263062),(718,16980181149),(726,864778000343892001),(727,1638557),(730,1139543212648112304),(731,76171477279255118197964914),(732,15705358563),(733,139103389261938),(735,851282596369686674),(737,3579028655864109285398),(738,1058472916629209118),(740,9298194926832661831741),(746,14497136754),(756,111063224967282),(757,1135035758756839558),(758,127007485812883),(759,10551785325185745502233),(760,114363102060679),(761,76473745627647470988599449),(762,71946493676246668789299004826024402958),(768,2398346975798534291481),(775,2039991),(776,9150670557827942711496),(779,1058459725308936346),(782,1585329197751205905),(783,138554170146880),(791,2398324453952576544793),(797,972891332455587954),(800,1085496716772851885),(805,9060630617),(812,16376414322),(813,1013428676904624273),(826,115462613713011),(827,130568453148416927244681254),(832,9335169523209788039283),(833,9298276030114096889970),(834,14496620658),(837,13872496542762679066649),(839,136902687924377),(840,1139547610761625714),(841,9335169523759611019379),(842,4685796223563058870448514441199730),(843,626472622134709627167352127603),(845,138550948593688),(849,11476754546),(850,15637626994),(854,10335993970),(855,1008911880251736097),(856,9335174026812368273522),(860,136903292166328),(863,9187564043223227007144),(866,8523413689381267292328),(875,1837536825339363386),(881,16912957555),(887,14351864145614343323654),(889,1035951623179403378),(890,14315123789751604543522),(891,2312442300355490579888528234397714),(892,14942159955973048975366),(893,15089733908562725388294),(894,15089887040847405711394),(895,3449143),(897,3514655),(898,3547439),(899,716158662482206859),(900,123708548317298),(902,1085497266461343889),(903,299605367821352953635194265625),(904,3547417),(905,1292558934397468686),(906,87421241876594),(908,3383583),(909,123157785501792),(912,136905573728409),(913,3547423),(914,106394622720041107409059865),(915,14647165183078376472610),(916,9150422813657874776121),(917,1783493629810917434),(920,3186983),(922,3186987),(926,1085496717980688557),(928,3481903),(930,34155991687194967395319822),(931,3186995),(933,129206375235754),(934,2892087),(935,299601136580997818180438376462),(938,3547447),(939,126457663119507),(940,129206509445262),(941,1053955575052951699),(944,139104932929767),(948,3547457),(949,74962293205176722878677106),(950,2398324453952106733582),(951,3252579),(953,15052993570294320398402),(956,2398328957002448101393),(957,16980582617),(961,3481935),(964,711649014735487006),(968,4169450606599229530144),(969,1040450275407134834),(971,1035908187906162790),(972,1042382087290659613793833115686),(974,3383655),(975,76171514195260714266460275),(976,34155991687204313848209440),(979,14564286664),(981,11142297321521979711530),(982,4464634536726706454560),(983,1080944184179867760),(986,53199119357152700186869899),(987,702641815480746012),(990,8265118726203019632697),(991,12281397278),(992,1139547610493419634),(994,1121520566325100658),(995,14295646322),(998,7969939295831846011032),(999,1103481976277581939),(1000,11806208973589243494429),(1001,34155733284155848216797201),(1002,15101018227),(1003,1843417),(1004,3383631),(1005,1058473471284396146),(1009,36572035410387666330664985),(1014,1139547611097399503),(1019,136899466420338),(1023,13758840947),(1024,12483534963),(1034,129203153494130),(1038,15436783822),(1044,124257364500594),(1049,134152969150578),(1053,14496743538),(1065,950359589014364275),(1068,1008911880251637793),(1069,1121523315305160857),(1073,837749804301860922),(1075,864771402066083904),(1077,24181431311140196295327758),(1079,927821796849270862),(1083,2292159902539861842452735504695327),(1084,15101206642),(1086,9187564034978970435768),(1087,1139540460714762354),(1088,123617277192009961460531234),(1090,1135039063265132746),(1092,1135006073687965820),(1094,1139543212648243404),(1095,1589806406348177440),(1097,9150512907648506642489),(1099,1053955572838252658),(1100,113262180851790),(1102,132505379938511),(1103,16624574865262352122691598),(1105,1058470171139063982),(1124,15704998013),(1134,138554170409056),(1136,10067263515),(1145,119309226369078),(1151,139103993176234),(1153,1117015867454496920),(1163,9150449851754554531870),(1173,9150449853955188408377),(1177,7650631703),(1185,1080969473349263407),(1187,1777873),(1188,113813011112078),(1190,2629919),(1191,1445673074652561430),(1193,9150621011627119288416),(1194,36574286156372784414244886),(1195,9150666047626010296409),(1199,3449209),(1201,299616552525263421529146122272),(1203,9150593986187708997784),(1205,14564294809),(1206,3383599),(1207,299615645461932311582196629529),(1208,138551418634270),(1210,235851754438688),(1211,1589849285690908694),(1214,36574286196931022469922886),(1217,13490135175),(1220,119311240405195),(1221,977397681265098894),(1222,9150666030035837517881),(1223,116562259992721),(1226,11806425149669892284448),(1227,14206428078128464511811598),(1229,127008089776263),(1233,86441110935733452277014553),(1235,14027399318),(1236,1085484072322023622),(1237,8855365002463449587776),(1238,14508844018487257410519054),(1239,10551974489564368805902),(1240,31131869222130632009891854),(1241,1085494517749383337),(1242,105561438552128),(1243,1139543212648366288),(1244,914316493377355804),(1245,127007485771918),(1247,41210936217157393979016444960349552672),(1248,1139543212648317130),(1249,19647258394216945615552526),(1252,12952387614),(1254,3514721),(1255,34155733428283682287116320),(1257,14094033031),(1259,24181431311148993462222862),(1262,1134987379708313724),(1264,837756402579759239),(1265,127007553347786),(1267,279803768244540444497489870862),(1268,7084369466306188484638),(1269,3383607),(1270,39881383643377746458808254021031510048),(1271,36572404367797585294180384),(1272,19647073926779507122053142),(1273,1292563332980850710),(1274,195611453197918226425913270294),(1275,2547999),(1278,9150593972441799458873),(1279,14496743571),(1282,19647258394225192422604814),(1283,41210936217137444710276021427191939102),(1285,8892375602350840471697),(1287,23879015370789649801011222),(1288,711647911263723535),(1289,1139543210634641553),(1295,13208413754460270542886),(1296,19647110820264355939139598),(1298,14508844000472858901004302),(1302,8486340030308973068315),(1304,3481969),(1306,1135039063399211180),(1307,11806208971939372072977),(1308,8855364996965891448886),(1309,2271889873847502041422045460684834),(1310,6494024117452704669832),(1311,1116998273120780461),(1312,871577493332486215196691660830),(1313,945868085222645910),(1315,113813010628743),(1316,123616834470152191827386402),(1319,19647258394225192691040270),(1320,1008893738108371040),(1322,1116976274834137143),(1324,936862535436583047),(1327,13872496542762075086873),(1329,13208332681418425950255),(1331,129207784136843),(1332,129206509420686),(1335,1139543212648317098),(1336,2072776),(1337,13557522579),(1338,1445686270402904086),(1339,19647258430258388293386262),(1340,9335174030111171870889),(1342,102809639051279),(1343,132506722107441),(1344,7526992244335807979656),(1345,15101206735),(1346,129206710821018),(1347,1080959577744744497),(1348,8855301948225745174700),(1349,1116998270905163831),(1350,118761148981398),(1351,123708951306390),(1353,3449191),(1354,127007486197902),(1356,1843400),(1358,14094532758),(1361,14094508182),(1362,1035943376841785478),(1363,115462613680263),(1364,63476243346588149052686400),(1366,29319698112917294823981078),(1368,279798327561762288056119066655),(1372,29319698112917294823981070),(1375,8486186851289478258712),(1376,8265069173412978876431),(1377,86321931624585),(1379,112163474841735),(1382,129206576603334),(1383,138552291049550),(1384,136905573990569),(1385,129206509060238),(1386,131955556220987),(1387,157786428866592),(1389,14094540954),(1392,127007620407462),(1395,16926990841650492131688462),(1396,11806479192865420607517),(1399,1121528813870252208),(1401,710650428004830577800832614425),(1403,711654513233231905),(1404,127007687565462),(1405,139103993348301),(1409,747778050492341194612722188326),(1413,16980386009),(1414,41210936217151951820151936521968410656),(1415,55616491349509745386070151),(1418,8855364983772758269967),(1419,4612122915974116999197),(1420,1035946675645563080),(1421,132505379938449),(1422,14497235079),(1423,113813011087441),(1425,115462614106247),(1427,1085496717913743495),(1428,1035927981531652239),(1429,111225344855148633803726895),(1431,117570471175457090184601610),(1433,136905574121681),(1437,2398324455051618361358),(1439,1058470170803470504),(1443,1062978718233223307),(1444,16711885004),(1448,9187514500330804592840),(1452,436892599530545169),(1453,115462278439051),(1457,299615645461855750389538013198),(1458,1504311682318065678),(1459,96718234826095207838384153),(1461,864778550032515136),(1462,139104396075184),(1464,127008089751687),(1468,1085495067505336481),(1469,14496743495),(1470,139104396075218),(1471,113809520967815),(1474,34154552728566677006180377),(1476,9298276032309361516649),(1477,14497136663),(1482,3579064702805016444957),(1483,118761349963929),(1490,127008090169494),(1492,132506990485703),(1493,132506990485680),(1500,1139543212648243401),(1501,1080987069696835665),(1504,130305953980587),(1505,132506923581645),(1511,176478126538784),(1514,15101132957),(1515,16980435143),(1518,16980320409),(1524,14093443095),(1526,116561924006023),(1527,1085497267065602249),(1528,11806479192865622065184),(1529,118760947646614),(1530,1139547610493149365),(1533,819754099772031030),(1534,9298240006262598221958),(1538,10551893420373029634070),(1540,55501962298995931146417939957531533322),(1541,114912522731674),(1544,74960116241692341310070841),(1547,34155733468823776722681870),(1554,1053967120931905690),(1557,1008893188419747873),(1558,114363102011527),(1559,9335119957225003892890),(1560,6715326496793754263686),(1561,118760544723082),(1562,98416425255046),(1570,119311106113690),(1572,67707557569739948162424879),(1573,14094123158),(1575,127008761307302),(1576,114912522723482),(1577,113813010727054),(1578,127007821758663),(1580,129207784562858),(1581,129206173147179),(1583,11031603344631304355874),(1584,127558852665510),(1585,15638012054),(1587,129207784546474),(1589,124806650757288),(1591,8486511180284925698087),(1592,1121528813870399654),(1595,927828394320977935),(1597,123709622444235),(1598,1139543212648317083),(1599,8855274911783164182555),(1600,299615645461810701747874029590),(1602,12322934001327489499150),(1603,8855365002462174257199),(1604,7600923336362504347663),(1607,810742502202261534),(1608,931005871798895159290219675704),(1610,864790096045736000),(1614,1589895470011703334),(1620,12322780866295170981919),(1623,129206710657163),(1625,435806883542358030672054009992),(1627,7969939295830436675730),(1629,123709286916241),(1630,11437274089914821189654),(1631,1585329197751590944),(1632,13577348635934797389872),(1635,65289410719586457463455889),(1636,1121528814205984944),(1638,139104395862223),(1639,1139547610761617589),(1644,139103321661585),(1649,810742502202212376),(1651,98967590625448),(1653,8486430115490425069607),(1654,15704998003),(1655,1008905284121591904),(1656,1008893188151312417),(1658,75264524642109965081100456),(1660,9150620988537844391975),(1664,34155733428273785071722518),(1665,1139539913509134509),(1667,11806425149670160719904),(1668,11806208974138932191257),(1669,94018513068170),(1671,23878056036510077672480790),(1672,2398328957001978265617),(1673,4868293345967603203088656224075916),(1674,12987016787981637378080),(1675,279794095952431733781381193750),(1677,129207784259723),(1678,13208337187768711438383),(1680,129206576603271),(1685,132506923409578),(1689,1855545175393820704),(1692,1121520016233693344),(1702,1085495068646301872),(1703,14508844018487257410486286),(1706,1085497268072161425),(1707,1085494517279621265),(1708,9150404801458388541468),(1710,1022608598670017849016742961166),(1712,9298086840439994327101),(1717,1589801458478759958),(1719,1121528812259319953),(1720,10551893420373096783894),(1721,1139547609419391129),(1727,34156139337725794375295008),(1728,792357796324418850233786949664),(1731,96718677764131256539545629),(1732,138554572750960),(1736,62870046285209169762017416),(1737,1072087206259336866963938205728),(1740,138554573144176),(1741,7969952794534355320968),(1742,9150512902143969075257),(1744,810742502202245148),(1745,1080962878159519856),(1748,105565599457344),(1749,98967926169768),(1750,6862891410292029530143),(1754,128656686399566),(1756,136355146842232),(1757,128655343992862),(1758,7600896314764337471503),(1760,9298167906338033598497),(1762,138549069176862),(1763,138554169868318),(1765,1135009372759752872),(1769,8855148809893817745441),(1771,1058457524204880006),(1774,711654513232846881),(1776,9150422813660022513722),(1785,131957100331120),(1787,16913350842),(1792,124806851911818),(1793,127007486197841),(1795,138555109621880),(1797,1058470170803527819),(1798,131955556827248),(1799,1040450825162973326),(1802,9298086856938037305359),(1806,435805674616520401644369838214),(1807,12322861933837510909966),(1811,102264246001680),(1813,102264782872600),(1815,128655343943704),(1817,9297870667660967288857),(1818,138554572169328),(1820,9335137963375833579550),(1821,596758434229898198144056254608),(1822,138555109081203),(1824,12323397862193168048142),(1825,139102449688775),(1830,131953878524016),(1832,136351925076083),(1834,128657894359136),(1836,1121498023584948377),(1840,34154552733070276633559054),(1846,139098824359964),(1847,1396198901371297842),(1849,138551351525440),(1850,72846304000435343800713398),(1852,702645114417717281),(1854,74962256293718157952106630),(1856,118761350373577),(1859,534854175943384603354314457224),(1861,1116998272919207993),(1862,38219483530618670629929661365341126678),(1863,14496686215),(1865,8634085138376321482785),(1866,864778000343957537),(1867,8486322008206566809616),(1874,34155733428278184124866585),(1875,1302574),(1879,16926990787607296603275286),(1881,48058970730734766980005920),(1882,8855364983771751915550),(1885,138551015473182),(1886,9298001254454955204623),(1887,8855473083357954695207),(1889,8596691704486682026016),(1890,1139534415279677585),(1893,594269252609454745176567570470),(1894,195611453197918226425913270297),(1897,255039526444008785631066185753),(1898,1121528814205796521),(1899,4178651795082777512440015679045646),(1900,1008911880251703329),(1901,1499182),(1902,1950076232918056982),(1904,10551893412126692392977),(1905,127007553347789),(1906,1531950),(1907,123314123386405014953541657),(1909,9187577553474769535182),(1913,1085491219214500000),(1920,10551803340134145040398),(1921,76473745654671270729228504),(1923,127007485771923),(1924,8377647825138995449960361045000223),(1925,9335174030110903435477),(1926,1121528813870252205),(1927,8855301933373747224606),(1928,720663362091008142),(1933,11142342363015744405542),(1934,9298239982621621100591),(1935,23878683279857277890461727),(1936,8486213898727913283599),(1938,138553901662310),(1941,806238351946498182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fca0c2c5470a85 0x147c5e1818508ae 0x61601385470036 0x88e0e1837d13e9) (w 0x215c483822d838e 0x49c0978ad303ce 0x8d40c28109005e 0x27740b38411003e)) (q (w 0x1b2c45d89290dc6 0xbe00d80270012 0x4ac0f3822d10ad 0x19d44838109023a) (w 0x1b2c371817d0a32 0x1b2c4948235153a 0x6c28f80271786 0x240178ee50a32))) (q (q (w 0x4dc36588bb0dc6 0x6c28f86e3004e 0x1b8a004c6e3081e 0x1044371401b881e) (w 0x268c4a68d08805f 0x39046b841378386 0x59e04c87190fb2 0x1d7c21180c50281)) (q (w 0x20644b5848502ce 0x22ec2488907026e 0x1b2c013848f0036 0x6162c289128283) (w 0x215c0a081f10396 0x1b8c203841311ca 0x7c013848f0d96 0x1844894141805e)))) (q (q (q (w 0x1b2c0e386cb0396 0x341c0e340618dc6 0x244c2aa81670ebe 0x1b8c04c8061182e) (w 0x241c24784850012 0xbc00f86cb0922 0x9c1e681411c6a 0x18637186cb1d76)) (q (w 0x1c7433c895f14bd 0x2644d1819f0283 0x7c6e081e71c7a 0x10442aa896b1692) (w 0x5f42bd89dd163a 0x22ec004815d02ea 0x241c24b848f0036 0x104c42b80270922))) (q (q (w 0x2c720b3c6cb0dc6 0x1464625419f86a2 0x67c12389dc83e3 0x26459d881912d6) (w 0xf2c00f88e5061a 0x215c0b3802f080e 0x124448380610826 0x1b8c013848f092e)) (q (w 0xbe365801b1176 0x38f422a8b8b0339 0x42c1b4851f120e 0x1434222863100b6) (w 0x9c0bf8caf080e 0x1b8c017801b0d96 0x38f427f8af280c3 0x2bc02d81a50692))))) (q (q (q (q (w 0x9c20388e50386 0x42e0f386e30d96 0xdf45708e751b01 0x101c31888e50a3e) (w 0x1b2c45d86e3004e 0x301471987190ebe 0x264085815d02ea 0x1044097801f10ae)) (q (w 0x30cc0f389070212 0x115c4c187590a86 0x2c74747850d088a 0x6c004806113ba) (w 0xbc53980270d96 0x5043f140618dc6 0x5ec41b88570bde 0x1b8c365815d02ea))) (q (q (w 0x215c57989a28217 0x104c00f81dd00b6 0x101c208894711ca 0x79c71e810b0afa) (w 0x25ac5a489071226 0x24030802d0aaa 0xbc365801b1176 0x1d2c013405b8dc6)) (q (w 0x35aa017c05b005e 0x16e3d685a70cf2 0x1861c28111038a 0x2644d1814115cd) (w 0x3a3c71984cb120e 0x18448985550b0a 0xa3400f8009070a 0x260c0f3811108ae)))) (q (q (q (w 0x8442be850d088a 0x9c371829114e6 0x215c00d88bb005e 0x2ba085c6cb03ae) (w 0x11140858e3d0ac2 0x9c371857d0a1a 0x2be01786e30792 0x38d40d68b710f3d)) (q (w 0xa3400f801b1176 0x3a3c5238907087e 0x1b2c5398211163a 0xbc01386e30522) (w 0x149c28f410b815e 0x84458e810b1786 0x9c371829114e6 0x147a085c0af005e))) (q (q (w 0x10fc0138bc303ca 0x21c4c589068283 0x25b44e682c51a2a 0x7745b3875f0ece) (w 0x118420388e51e3a 0x6c45d80090a3e 0x844146801f04f2 0x9c371829114e6)) (q (w 0x1b2c2ae89130886 0x38d4085856503ce 0x221401780af0282 0x42e05780270282) (w 0x1b8a0a0c7d310ad 0x257c35a4167880e 0xb243a7873f0cf2 0x22ec0048ebd06fe)))))) (q (q (q (q (q (w 0xa3400f82790036 0x38f401386e3005e 0x1b2c0b388e50216 0xb8405287f882f7) (w 0x3af416282d71e3a 0x188c35b87c90e0a 0x11842ef85e10bc6 0x5ec11582351252)) (q (w 0xa3400f82790012 0x1b8c1488a730422 0x2bc221802f004e 0x22ec0b388e506fe) (w 0x42c71e86cb0036 0x38d40a089128217 0x138c05687f910b2 0x348426580e31352))) (q (q (w 0x59c085890708ba 0x29cc10880af0886 0x7c14882790d96 0x9c371802f051a) (w 0x136471d8e34815b 0x239417082f9099a 0x7c04c8bc10c4e 0x241c371802f051a)) (q (w 0x1fe401380ad0922 0x2be37184070d96 0x2064494896b0285 0x1c8c16489a3046a) (w 0x42e48380990e0a 0x8ac11a85e11251 0x44456388188283 0x12f42238141132e)))) (q (q (q (w 0x55471a810b0f0e 0x9e400d88bb0012 0x189c24784850522 0xbc146801f0132) (w 0x2b424889070dc6 0x71a004c6cb004e 0x1b2c37180090396 0x42e0cd81888013)) (q (w 0x265c50784470281 0x79c05e810b0283 0x2bc0048913066a 0x121413c801b1176) (w 0xa3400f80990c4e 0x124448386e3005e 0x263658027015a 0x244a057c0990281))) (q (q (w 0x44405781c50216 0x20646858a9c815f 0x244ee8519015e 0xa4413c801b1176) (w 0x1214371828d003e 0x241c0178627091e 0x1b2c01380ad0922 0x2636586e31d76)) (q (w 0x26540f4803f0e35 0x26dc0468e4d0fce 0x269c631801f1b52 0x106420681b71256) (w 0x6d420b84451132 0x9c0a4858b15a6 0x104c36980310012 0x2dc428f401b810e))))) (q (q (q (q (w 0x2401382ad0786 0x47c4e7402f8062 0x2b66d486d30e36 0x39340568b0b1d89) (w 0x226404687e7005e 0x10345bf892b003e 0x66c00487bf0832 0x6c06688010062)) (q (w 0x6e36980870826 0x147a017c5751539 0x36f424888a3152a 0x21c3698027003e) (w 0x38ac6f08060811b 0x1c6c28c88631306 0x1b4c3ea8a71153a 0x128c0188e510012))) (q (q (w 0x210404684150ffe 0xba056c01b0da6 0x80a057c027091e 0x21c63b82b5080e) (w 0x42e7908cea817b 0x5065868099140d 0x259c0a1c2030569 0x10c05e4155958e)) (q (w 0x11142c189a71306 0x291c63b858f0292 0x2bc208801f0036 0x2b4004858b010e) (w 0x2b40578a73027a 0x29cc09e40ad804e 0x1e2453e886e815f 0x50404c82ae827b)))) (q (q (q (w 0x251c7404141961a 0x101c22482031a26 0x14640438d03010a 0x163c2c18411023a) (w 0xad20b3cc7714e2 0x80c29d898908fe 0x59c28f840708aa 0x163c538801f18ee)) (q (w 0x4740a484110b06 0x123c248813d0a32 0x21c0048027015e 0x18209ec413015a) (w 0x38ac38d80618aa6 0x59e2c184a31082 0x218c096812b023a 0x2436980311ca2))) (q (q (w 0x50209ec0ad027a 0x11e423b8a890d8e 0x2f4101850301a6 0x21463b80871582) (w 0x5065708e951912 0x5520bdc8ff004d 0x15dc0258cb7080e 0x240bd85830b0e)) (q (w 0x49c0148133001e 0x4bc208801f18ee 0x2b409e803714d2 0xf240ba8087004e) (w 0x50c58d814082ab 0x31dc09380350052 0x29a40978411003e 0x111404380ad006e))))))) (q (q (q (q (q (q (w 0x4f4013858b0292 0x241f883f3080e 0x2f420381408313 0x4bc322863d017b) (w 0x29a409380350052 0x104400f8087006e 0x162c0a48445015a 0x163c2c1813d004e)) (q (w 0xa241e541418012 0x1bb458d87cf017a 0x3c20381890286 0x49c01a80290266) (w 0x4bc208801f18ee 0x21c056803714d2 0x5542c58149088a 0x163c2c1813d004e))) (q (q (w 0x230a014c1410012 0x59c72840378b06 0x4bc09380290062 0x1b4c056813d0266) (w 0x57c75740298012 0xb5459786ef0456 0xf6416b82e90dea 0xfc06284270546)) (q (w 0x6f404b85830e36 0x36a449584a31132 0x102c20a8a951c9a 0xcec316851f0c7a) (w 0x24420808d051e 0xa424b8053010e 0x21840188e51004e 0x1b4c4008823118a)))) (q (q (q (w 0x378402d408d800e 0x46425183850e36 0x105c0848e2b0faa 0x3944046801b0246) (w 0x6e00486d30062 0x2c546bf8893049d 0x147c22a85df0bc6 0x89418f8e0b0496)) (q (w 0xca41a08c891582 0x103c1e581d9003e 0x18f437584130822 0x2b4c2c18a710c66) (w 0x163c0bd862d080e 0x125c00d829102fe 0x21c014800d0026 0x367200dc009004e))) (q (q (w 0x169c2a38343081e 0x17d43ca841d0012 0x21b447d801b05c6 0x101c46a4029800e) (w 0x101c44940298052 0x16e2c584e7081e 0x211c02d80291201 0x2632014c009004e)) (q (w 0xdcc05f86b909aa 0x219c1108c1080b7 0x2ba046c4971bae 0x1b9c1e540ad9c16) (w 0x84c5a486c30c56 0x2b424b808d0422 0x2b62c583731a06 0x92c4c68ec30bbd))))) (q (q (q (q (w 0xf2c1948225063e 0xa4431686330dd6 0x147c10a8455092e 0x16c28c8373015a) (w 0x9c2c58149088a 0x340a02dc01b0012 0x18242ff80110a3e 0x3a2c5a486c7063e)) (q (w 0x852008c3731306 0x2b4076808d168e 0x2234224851910fa 0x101c008805b0c7a) (w 0x104400f8029081e 0x5242c58ad3088a 0xa61b98009004e 0x101c207808d015d))) (q (q (w 0x1a04745896b033e 0x162c203840f004e 0x15ec057405b8012 0x52422280110d72) (w 0x5f41b9802700b6 0x162c203840f02fe 0x1382008c0290012 0x344a014c9830086)) (q (w 0x2fc68584cd0406 0x8440578519005e 0x6c2c780850052 0x1684144828d0522) (w 0x9c2c58149088a 0x9c56989010012 0x151422783528053 0x101c46f40438a1e)))) (q (q (q (w 0x124428e405b8446 0x23628880fa810b 0x15ca056c4f31859 0x210a057c53f0a56) (w 0xfa440387e90382 0x77c447861c817b 0x3b60968f06817f 0x70448981a90ff1)) (q (w 0x3ee42b8e33038a 0x161441b412d881a 0x4b609688e5039e 0x244c0ee840d11c9) (w 0x1222096c0fb025a 0xc24f87db020e 0xd741af830d0456 0x37da083c6ff12be))) (q (q (w 0x1184109817f14e2 0x1ab4551854501ea 0x13aa09ec0030662 0x50624f883b15f6) (w 0x50e22284eb1749 0x15120a0c1410279 0x14fa0aac4610662 0x50e275814309f2)) (q (w 0x1a8c3568f2b03fd 0x127c0aa814318ce 0x59e20988508287 0x128a0c4c5b905dd) (w 0x15944ff419d882a 0x27dc0d041ad823a 0x31fc06d41c186ba 0x24d440a838d059a)))))) (q (q (q (q (q (w 0x237c42881c30062 0x4c412e8109081e 0x4c609488130812 0x4c6098840f1c99) (w 0x9c00183211be5 0x3624706859a8387 0x4c60e18131081e 0xf2a0e1cc2f0c59)) (q (w 0x1fd416b83cd0052 0x4404e8a21026e 0x2dc203881316b2 0x4ac08e885103b2) (w 0x7c48689010212 0x163c33a8485005e 0x29cc2c584110b06 0x22d465787af02fa))) (q (q (w 0x6c3658e350262 0x5fc24b81c28023 0x4428c87af0522 0xcc465740119c6a) (w 0x1ebc0be80848053 0x16a017c0110052 0x1044409801f1d7e 0x424095811d10a2)) (q (w 0x1ebc017890106a6 0xcc4140849f0052 0x4609888b50022 0x88a014c46103d9) (w 0xd4014402f8222 0x5fc3d7402982aa 0xb34300405b82fa 0x5f4726409d91be)))) (q (q (q (w 0x70e1cd800282ab 0x3bc6c4804314e1 0x1fd2021c15502fa 0x6fc0dd890d066a) (w 0x3be41888511ba6 0x393407a81c30085 0x3d62c4804382fa 0x24341c281c50f59)) (q (w 0x151c2b087d7126a 0x24344ab87ac82ab 0x31fc04e41bb926a 0x7c0dd85850816) (w 0x24d41c28851141e 0x1614486409d9026 0x214407781c50377 0x70c018809c8387))) (q (q (w 0x18ec29d8901088e 0x1a1c297844502aa 0x3c44288813093a 0x1ab4084812b023a) (w 0x10c2be848515b6 0x27607a88b50a1e 0xef4078c1cb0375 0x64207ac8df10a2)) (q (w 0x24342cf80c7099a 0xb5c5438335008e 0x4dc40980f5140a 0x101c1e686e911be) (w 0x3afc1e58b15088a 0x240405b852f10a2 0x104c24f8627003e 0x2b6c2088a851066))))) (q (q (q (q (w 0x1344140840f116a 0x143c2be809d001e 0x2741d280130086 0x30d40218c4a813b) (w 0x2de07c800f0026 0x3be42880f101dd 0x19d2078c11d1539 0x3d604e80430a32)) (q (w 0x2dc28c80110931 0x3d40218013001e 0x50a008c09d1c9a 0x47429f40438256) (w 0x2e003800a813b 0x1bea05bc0070df1 0x1c3b940f5800e 0x4de00386ee81f3))) (q (q (w 0x2cba0aac00703c1 0x1c1874191800e 0x3a600380e88377 0x3b9a0e1c0070be9) (w 0x1c78441c7800e 0x536003814c83af 0x9220eec00710ed 0x1c1a541df800e)) (q (w 0x78602d86ac800f 0x5344d780570341 0x1e543b487230e22 0x22d440985a714aa) (w 0x42409981270096 0x21ec48c86ad15b6 0x1a142a380110662 0x17ba025c1cb0336)))) (q (q (q (w 0x24da0a6c1cb15ae 0x25ac4c68b170b16 0x20c40a688130fee 0x237c025815d02ea) (w 0x1a142a3890d080e 0x12e0b3840f116a 0x25ac29d84470355 0x104c42880ef026a)) (q (w 0x1214249840f1202 0x1ebc2be8adb0212 0x237c025805b03c2 0x12e0088331080e) (w 0xf1422381ab1201 0x12143eb8a990a76 0x161441881bd0afa 0x101c46f83310096))) (q (q (w 0x16c3eb868481df 0x16e084804b01de 0x1ebc2c18caf1b31 0xcc402d8851025e) (w 0x20ea02dc04b0022 0x12c02d80ef8fae 0x16e0cd83928097 0x74200ac0130029)) (q (w 0x2a3c54c405b80b6 0x2ac2498430829b 0x147c1848cec82cf 0x2ac2498a950822) (w 0x194c33382d48357 0xc9c112822704a2 0x16e42cf862d0f8e 0x6ac1778a990956)))))))) (q (q (q (q (q (q (q (w 0x34035817302ce 0x104426389490026 0xe40558493152a 0x2ae055849318a6) (w 0x210c42b8d871035 0x6ae2c78c2a82cf 0x15411f81c90039 0x147c184802683a3)) (q (w 0x124c05984930a3a 0x31bc044889e83c3 0x30ac11f80bb0fde 0x4241138a3503aa) (w 0x1f1c54e830d064e 0x84198857f0b0e 0x55c28f8453095a 0x124c00983090c5a))) (q (q (w 0x574055801f0072 0x5fc032817300d6 0xbba035c1e102f2 0x5fc01c80ab99da) (w 0x2a5403585b903c2 0x19624981e100ca 0x3702035c82905dd 0x20ec551855f0b5e)) (q (w 0x2407d88190662 0x75654185b081f7 0x21020f0c1370de9 0x2cfa0e5c8bd0396) (w 0x135406341e598d6 0xf3a0f4c09903cf 0x9820f6c0791206 0x109c68a833708da)))) (q (q (q (w 0x80e3af878b084a 0x233c6f083951009 0x8b617f89b28447 0x61a123c63f0889) (w 0x36b44204187823a 0x92e2c78ddc8493 0x7141258407047d 0x101c01841c5881a)) (q (w 0x16840e281fa8497 0x1fe40e68836838b 0xebc2c7801c83f7 0x93c20388c2849f) (w 0xbba0e2c1a9038a 0x196c54c424f893e 0x156c32d42518fae 0x714128805a84af))) (q (q (w 0x161457b405b881a 0x16e206805b19e2 0x7162af88790b61 0x16140e281af0011) (w 0x8720d7c1b700b6 0x5420e2c127002a 0xe8c1cb81c5069e 0x6dc02d843b008a)) (q (w 0xfd41fc888882a3 0x94640082ee838b 0xbba12dc40918d6 0xfe40e28c6b0d96) (w 0x54420483fd07ea 0xe740a8825a838b 0x16c0db81c50866 0x9864c185ae84bb))))) (q (q (q (q (w 0x5cc0f94263843e 0x97403e8263002a 0x6dc0e2843300b6 0x16bc2b18cc6802b) (w 0x16c00a811d01fa 0x49c5874015880e 0x716561839682e7 0x714110807500e1)) (q (w 0x96c1ce810102e6 0x5440db805b080e 0x372a038c01505ea 0x1c41f383fd07ea) (w 0x560a8801505ea 0x368464781bf19dd 0x5466cd8e8680e3 0x25ac0a789470101))) (q (q (w 0x6e4287853f0103 0x6dc17a8433023a 0x1934222414f80b6 0x28f406e82bd08de) (w 0x14ec10f814700ee 0xcc403bcb1d0a7e 0x16c0dc84010102 0xbd4219840706c6)) (q (w 0x1b3c6e040dd836e 0x230c0a780dd028f 0x10ec03881bf080e 0x37602d81af002a) (w 0x5420386cf1045 0x100403b414f81ba 0xcc429f811d06ce 0x53c41b80810372)))) (q (q (q (w 0x6dc20382f50866 0x6bc02d843b00e2 0x175203bc0dd002a 0x320442640dd97ae) (w 0x20ec06e84470212 0x370404086d30baa 0x102404183730d9e 0xbd421983a710aa)) (q (w 0x101c124840b003e 0x16c21d8071036e 0x6bc03b8849002a 0x2144068823e8103) (w 0x1c403b84070102 0x16c20480830876 0x10a403bc015035e 0xfec1f2823e8103))) (q (q (w 0x159410d408380ee 0x100407f85be829f 0x2f74075c0eb02b6 0x101c20280450812) (w 0x1dc00a81b7191e 0x20602d80810106 0x101c42486d30491 0x2060408015035e)) (q (w 0x20e0d780150372 0x2ca4129800d1965 0xa9a07fc60b04ee 0x39540b9c643093e) (w 0x53c2b1896b01fe 0x1c4202804501d6 0x54041840b0812 0x10ac21481b700b6)))))) (q (q (q (q (q (w 0x51a0e2c077035e 0x5446181c507f6 0x1ba0a3c077035e 0xa520e2c1bf07f6) (w 0x158c4b580ff02e6 0xe8c20580eb029e 0x1c420282fb008a 0x6dc0a381bf038a)) (q (w 0x6bc00a805b0812 0x101c041808100ee 0x14ec2e98b188103 0x2c6c2ac84f90a9a) (w 0x1c343368bab0cde 0xc0404180770572 0x3fe02d8081080e 0xe8c509896b01d5))) (q (q (w 0x3fc0388405008a 0x20c0408301080e 0x16c20481b700ee 0x35ca038c1af002a) (w 0x6fc11f40778aca 0x56a040c06f003a 0xcc4023849d068a 0x25ac041c39f14e2)) (q (w 0xfdc0dc887f0962 0x20402d8071073a 0x3ae0db81af002a 0x7ac53885630105) (w 0x540db808101d6 0x16c038839d035e 0x3cc03c4015880e 0x1b640e8405b9376)))) (q (q (q (w 0x1c60d78015080e 0x244c3fc81c910ad 0x20e4b5883a8103 0x5403881ab0101) (w 0x84c3414015835e 0x103400a4071842a 0x46c40086ac802b 0xcc0d88413054a)) (q (w 0xce0978015013e 0x6d400a816b0235 0x2060db812f0066 0x28fa075c9831531) (w 0x15c40c580cb0062 0x2e5c039815902a2 0x1040da800f002a 0x104c20c80eb0102))) (q (q (w 0x6dc0978033082e 0x12ac25980d480e7 0x204020807312d6 0xce0db803301d6) (w 0x22039c1430279 0x16c2040c0330232 0x3ae27b80cb8fae 0x6d4075816b0329)) (q (w 0x4bc00a81b7013e 0x3bc0ed40eb8066 0x4bc019808101d6 0x9843574033802a) (w 0x32c01980151db2 0x72c4614081836e 0x3a540d480bc81d7 0x16b2077ced9017b))))) (q (q (q (q (w 0xcc00a885917aa 0x3a52079c08108f6 0x3cc0208ed90352 0x2f2020c033002a) (w 0x54205ec033002a 0x2f4093855f0b0a 0x3e020800f036e 0x40c4c1858d0889)) (q (w 0x1040db812702a6 0xcc00786af1db2 0x3e0408947002a 0x3b6408e829901f5) (w 0x5dc0f84033802a 0x1b2c0fd40418256 0x16c42bf88791976 0x160c3eb818d036e))) (q (q (w 0x20662581230b0a 0x1edc0e781f70171 0x2040bc816b16d6 0x206020800f002a) (w 0xcc400786d30199 0xcd400c40b98102 0x8740e981cf19c6 0x3c3db8221043e)) (q (w 0x31442d840198082 0x157c0da80690a86 0x32ec06540bd8246 0x6405e8e790197) (w 0x32c3f44019836e 0x219c05e818d039a 0x3c00a8019104a 0x2e42c281b70082)))) (q (q (q (w 0x294200cc0810a1a 0x142026c16b009a 0x14606a80d904da 0x20641181bd1081) (w 0xd4a05cc01501dd 0xe8439040bd823a 0x2e600c80b88197 0x4fc367858f0259)) (q (w 0x5405c80c1032a 0x1ab438a804c8173 0x48c00780150082 0x1b4c08f404d8172) (w 0x6400a804d1002 0x1362c283bc8033 0x36a205cc019002a 0x20640086d30102))) (q (q (w 0xcc749881505c9 0x2e407586cf0daa 0x5400c8081077a 0x1a46c84019801e) (w 0x16bc17280470516 0xcc428e8adb01e2 0x3b6400781b702ea 0x6400a88590d5e)) (q (w 0x4041f581988067 0x20619483ca80d3 0x5c414380b9881e 0x1f41f7816505ca) (w 0x6400781b7044e 0x5442c86af1db2 0x1a405c407d8066 0x2205cc1b70032))))))) (q (q (q (q (q (q (w 0x4c01980b907e6 0x5476c86af02e2 0xa4401340b98032 0xce01980190172) (w 0x1141cb826b0295 0x47407e8069002e 0x6dc01982e502da 0x1abc76c8019001e)) (q (w 0xce03e801510b2 0x111400b831b0119 0x47407e834d008a 0xb944b58a8102da) (w 0x1f4019807500fe 0x6dc76c86af10b2 0x13400c800f002a 0x3e00c8413002a))) (q (q (w 0x94200ac22100e1 0x104c20b8017842a 0x27c0978f108033 0x6602081e30032) (w 0x2002019c19300a1 0x16ba020c3310826 0x78c020803309fe 0x48c03a809b001a)) (q (w 0x146a019c0190e0e 0x4c0b481050b1e 0x1d40f187070246 0x100c024859c8083) (w 0x1043da8e1d01a6 0x5a403a800d020a 0x48c0f180130136 0xc1470e40138e0e)))) (q (q (q (w 0x48c0198013044a 0x3404d870700ea 0x104c20684190032 0x101c177400d83c6) (w 0x4e2dc80270812 0x37200cc127154d 0x9c6fb8a710ac6 0x1ca009c4070026)) (q (w 0x44411740338212 0x4c40884091166 0xd744ba87528083 0x154c1c28003061a) (w 0x92c4978041008b 0x102445980131022 0x1d843e04013801e 0x12607088d68083))) (q (q (w 0x1f12026c58f1055 0x81c164405189f2 0x1c8c0d240698412 0x8a407a879a80eb) (w 0x1fe2a480f880fb 0x1e45dc87a70165 0x26e0438ab8811b 0x16603c845b00b1)) (q (w 0x1e402d85470135 0x1354101866080b7 0x27e1688eda8137 0x169a05cc4cf0b51) (w 0xe1c37e80c1838e 0x135c2d440cd8172 0x34e44c871b1c4e 0x34c06acd5514e1))))) (q (q (q (q (w 0x2db416b81df0f2a 0x2314430863d003e 0x1b4c3718899033a 0x273406940d986ae) (w 0x229437182ed0ece 0x36636980d9119e 0x1b8c070c63d01a9 0x77476d40d981b2)) (q (w 0x230c46288611196 0x25c03a40eb9182 0x32fc0c881370f2a 0x1fa03ac16102be) (w 0x21ac55c84870a9e 0x1d42e181910122 0xf641748a490dea 0x1d6062842707ba))) (q (q (w 0x24ac4008823007e 0x218446280eb114a 0x230446184d5119e 0x26a03fc0d91196) (w 0x1b4c03f40918f62 0x12143c38c8480ff 0x36f417183d10386 0x135443088c50336)) (q (w 0x13ac2dd87928137 0x16da06cc49f15f6 0x36424f83310a9a 0x299c352407f80fe) (w 0x7fc1b68c350fb6 0x36624f81430052 0x36a403f84910165 0x127c17780d900ff)))) (q (q (q (w 0x57402d407f80fe 0x278c2b18617099a 0x16e248807908b6 0x36403fc7d500fd) (w 0x31408387628167 0x127c05982ee81b3 0x13b4261407f80fe 0x3c03f40b388a2)) (q (w 0x83a075c02700ff 0x14cc0328c4f01da 0x3c6198827a81db 0x2be2079c07f1b71) (w 0x19419880ed1c02 0x3ac0788df681db 0x36f476d40f180fe 0x23040cd8331018e))) (q (q (w 0x230c07888cb09aa 0x3c0207cc0eb1182 0x24644188c7f000e 0x26406384d510f6) (w 0x8540ff40078336 0x1c6da40fb8426 0x105400f83310b1e 0x3ac03f8df700fe)) (q (w 0x26b2003c0f101f2 0x9f41718d4f1266 0x243476d819b1582 0x3e407880071216) (w 0x1e00780eb00fe 0x115414582cf1ce9 0x37dc078ca710b0e 0x3e6075800700fe)))))) (q (q (q (q (q (w 0x37207ec1170349 0x42408340dd8a8e 0x37468a80730f1a 0x2304465892b114a) (w 0x3e400380f301d6 0x7041da80d881bb 0xc039830d0212 0x3ac06e802106fe)) (q (w 0x37dc03f800701e6 0x3c03f8e5500fe 0x81c78d887a800f 0x3ac076800681b3) (w 0x85426685f081bb 0x151c0ae85ed155a 0xd7a076c10900f2 0x318411585a70e9a))) (q (q (w 0x2be408480ed0d4a 0x84198854706fe 0x1c03282ef00f2 0x395407580f301ba) (w 0x282003c00f00fe 0x3ac054800700fe 0x147c0ce82ac800f 0x387a06ec027000e)) (q (w 0x2db417987e70116 0x230c176875f0fb2 0xab406e88c1119e 0x147c31e8629090a) (w 0x22e01386d3000e 0x1c28f84911381 0x7a045c0270116 0x230428f84150136)))) (q (q (q (w 0x24ac03a409b9196 0x208c01f809b114a 0x394446084d51002 0x22c4658861118a) (w 0xbac05f4075800e 0x161c22980a70fce 0x124431480391256 0x147c46580751146)) (q (w 0x1c6c36980070116 0x9203ac6e3004e 0x107c66086610552 0x962f283890716) (w 0x1d66d487d500e9 0x20d2045c2ed0311 0x22c010409b8b1e 0x1362c1804c8117))) (q (q (w 0x279a053c13300d9 0x2304465800b012e 0x185404284490e56 0x57c05382ef0b72) (w 0x1214461882302c2 0x160c2c78a710212 0x57419886ad0a3a 0x1c46788d110c2)) (q (w 0x29c356400b80ea 0x13406ec15d017f 0x612026c1630136 0x13449e883701ba) (w 0x2c03a800702c6 0x26e1498a76809b 0x26a06ecd591042 0x163c49e828506fe))))) (q (q (q (q (w 0xee41da804d01ba 0x1d40ae800b02c6 0x13601f80c48017 0x26e4ca87990ec5) (w 0x24244078cd90fe1 0x26dc239861081bb 0xbcc5b640eb8c7a 0x36c1d881c081db)) (q (w 0x13c452c852c81e7 0x18f4224861081f3 0x125407c821281ff 0xcc42cd40f98502) (w 0x166c05380368203 0x36e201bc331119e 0xcc45be410396fa 0x1b432585a6820b))) (q (q (w 0x1e2c08181050942 0x40e19881a30e32 0x160c07f80bb1581 0xcc408180991b6a) (w 0x105400f819b0072 0x40e00380750016 0x2c3419c898314e1 0x7c16883b31582)) (q (w 0x66c0988583082a 0x1c08180370072 0x16ba01bc0750016 0x29c081c9e11546) (w 0xcc40cd806d017e 0x8c53f8f1e814f 0x244c20a801f067a 0xe456788d1014e)))) (q (q (q (w 0x41c04f8936820f 0xdc468893d159e 0xde03a80070072 0x27e6dc80750209) (w 0x1c38c875f0115 0x144c07f410780ea 0x3b41988583022f 0x62425a8075000e)) (q (w 0x41c0d18099003e 0x2c03a8007013e 0x3ac566409f806e 0x22c6dc8905199a) (w 0x402045c00700ea 0x1c640d080eb8212 0x1d404f808b0ebe 0x2442045c0370016))) (q (q (w 0x166a04fc93503ce 0x4660d081078212 0x24d448880d7197d 0x232a06bc5830662) (w 0x42407988c3197e 0xdfc2c1878b0202 0x1c6408c41018042 0x2c19880d70202)) (q (w 0x22e0458075006e 0x3ca06bc13b1209 0x4ec1bf88c1020e 0x22c06b83310042) (w 0x22e03a80370016 0x1e5406bc7690fa1 0x244c2c685a700de 0x20ec2a3855f12d6))))))))) (q (q (q (q (q (q (q (q (w 0x3cc08481111032 0x234449e88bb06fe 0x2c01b81890116 0x218a005c075000e) (w 0x14743ab8133092e 0xe4464815d0d5a 0x1be05388ce806f 0x4a40c1872901b5)) (q (w 0x160454e85850212 0x1b64198806f003a 0x1c03a800b006e 0x5a01bc00b0d9e) (w 0x2d200bc127017a 0x5c34d82230dba 0x233c36c88c30b3e 0x282c3f34017914a))) (q (q (w 0x1e7400f8ee1085e 0x111c3af8a0f0e32 0x1f5c0c185d5018a 0x230440e80170b0a) (w 0x4242428497010a 0x147456d85b30b72 0xcc417786ad0d4a 0x1d400586d9000e)) (q (w 0x57401b88a5119e 0x151c342876a802f 0x1bdc35a8c9101be 0x1b74118895f102a) (w 0x1c740c183db07be 0x68406d8eaf0382 0x2184462800b0db2 0x24ac45288c7119e)))) (q (q (q (w 0x1d417785b9002e 0x208a00bc007006e 0x25ac4618b170b1a 0x20ec40285470abe) (w 0x1d400b81090222 0xdc49588a50016 0x45a005c00b0d9e 0x2a3422240178662)) (q (w 0x414472403792d6 0x1d400588bd0d9e 0x43c4b7869a80df 0x1ab440a858f114e) (w 0x5740b18825017e 0x22e46a88db117a 0x15142d9844707d9 0x68420a810905de))) (q (q (w 0x3224391879d003e 0x32fc0f387950f16 0x1d4045819b0662 0x238c00388d511be) (w 0x2c46b806f0016 0x14bc07b8866800f 0x9fc56980650ace 0x22744c7850a80df)) (q (w 0x66c248815700de 0x2c03a800704fe 0xcc455186f2800f 0xb4a03ac10900df) (w 0x2c00388bd0b06 0x1e007800b0142 0x1a7458d400b8062 0x33d2045c9b71666))))) (q (q (q (q (w 0x8b435f82f317ea 0x2862fc8f0d15de 0x28458d85571e15 0x29e34e84448143) (w 0x2d638280690385 0x3f201ec03d1181 0x15ac4054097812e 0x11042b08792817f)) (q (w 0x121465440db887e 0x13a43bd8eea81bf 0x134c05040f38662 0x812045c5f90116) (w 0x1f5420482ef093e 0x315207ec71b0143 0x40629f85430a1a 0x20143ff810592d6))) (q (q (w 0x45e08481110da6 0xf426b80e11c4d 0x1e2c2d480270dc6 0x102c00f8d710e32) (w 0x226407e81170da6 0x93c0098e5481fb 0x29c208bc4090daa 0x37dc22583011aae)) (q (w 0x31c24f88cb09ae 0x102419882ef03ce 0x7c04c81171186 0x28607e80a10816) (w 0x3f4050824f1b69 0x102425180a18812 0x28620480a10042 0x1e43718b0b0e35)))) (q (q (q (w 0xb402d8902818f 0x1e406385a1004e 0x4a063c0310142 0x2a4009ce550daa) (w 0x31c20482ef093e 0x169c4bb8e0e81fb 0x42403c85470a56 0x230a08bc33115f2)) (q (w 0x284054811701fa 0x163c0ec40a1818e 0x69c1db8712818f 0x3c05040fd913e) (w 0xb7c16d81ba8143 0x46e65f88fc8233 0x1eaa08ec78b010a 0x83403e41198232))) (q (q (w 0x1c6408e892280fb 0x26e208ec1a51362 0x47404c8e150b1e 0x18540cd851d010a) (w 0x24cc1dc816302ba 0x2b0208ec6d30776 0x24244d8808715a6 0xee41dd8933023a)) (q (w 0x476369819b02ba 0x381c07b868712f9 0x4ec0c08f251b12 0x16bc4f08aa500ca) (w 0x15145518547088e 0xbbc198883b0b66 0x2840cd84090526 0x1b4c07bc1090062)))))) (q (q (q (q (q (w 0x32fc67541298026 0x23ec08c412b9d7e 0x23c58a83b711fa 0x3f41b08099012a) (w 0x1c7437f819b0256 0x1c643c5871f0e82 0x2e2468e41198342 0x46409d8f251b12)) (q (w 0xc436982ef0b66 0x68438e8a930d9e 0xc4c03e4119803e 0xd842e68095011e) (w 0x2434637895301fa 0x2a4c08c86d31212 0x4a40d0871d0dfe 0x4c30a8409023a))) (q (q (w 0xc4050840b003e 0x3c20486d30042 0x31dc180866c80fb 0x147456986a50c42) (w 0x23e043840905de 0x66c19880bb00f5 0x2ee301824680f7 0x26c4516858f1e49)) (q (w 0x66c2048021011e 0x23e0ae801f0142 0x23a08cc15d0109 0x1b4c1dc83bb1266) (w 0xcc40818aa4811f 0x424050819b0d5a 0x40e369807b0da6 0x3c9470a823501f9)))) (q (q (q (w 0xc045b6411d8336 0x1024010811d002e 0x7c01886d30142 0x23c081807d0026) (w 0x1ec03e80130816 0x4c369840b011e 0x3ac07e407d80fa 0x102c00f8c6f1582)) (q (w 0x4ec2c7882b02c6 0x66c20488ad003a 0x4e00986d30142 0x4e009800f00f9) (w 0xd841af832f01d1 0x7602b8235012a 0x3a1a02bc5b90155 0x8dc22281f9008e))) (q (q (w 0x1d144b585190a1a 0x230401e87ff03ce 0x147c400801b1146 0x233c46585e51186) (w 0x102c00f82350062 0x201408480a1118e 0x4c20488a50222 0x147c451403d81ee)) (q (w 0x1e940ae8edc80fb 0x228c2d985cd010a 0x25ac1d68036811f 0x69201bc445089e) (w 0x1c8c3aa81a1003a 0x8d403e808e803b 0x2302047c8c7003e 0x230c01e808f1a02))))) (q (q (q (q (w 0xc446788cb0bca 0x1024452840b003e 0x15c0508013118e 0xf600784090142) (w 0x4c461811900f5 0x284205807d007a 0x1b8c20582ac80f7 0x20a03ec0310a3e)) (q (w 0x1d0416482791a56 0x8d46de81a30e3e 0x1f4470840b003e 0x66c0848111100a) (w 0x102445280a1118e 0x20e009807b007a 0xd841418005062d 0x1bd437f87350e8e))) (q (q (w 0xa6c1bc83830e3a 0x343c4fa8d71132e 0x102c00f82351b7a 0x1ec460808300fa) (w 0x231c43088c50336 0x233c20488a50142 0x185401e80130062 0x10240508057001e)) (q (w 0x7f42af81d48027 0x21e201ec01304be 0x7f42af85b10faa 0x1024452801304be) (w 0x17342d988a280af 0x7c11a801d0f4a 0x229400987d50816 0xc446785e50812)))) (q (q (q (w 0x2844658057118e 0x8dc19a880480f7 0x7c11a8d0f0e1e 0x15c03d88c10816) (w 0x231c4528031119e 0x15e00980a10812 0x1d4204803d0041 0x53201ec0130142)) (q (w 0x214015818106e2 0x1b4c032819b0026 0x91402a402b80ae 0x160c2058257003e) (w 0xf436780a10de6 0xac00980570da6 0x15c36984090042 0x2c41788d4c8057))) (q (q (w 0x2a641e7865b08e6 0x2c9c0ab8acd0b02 0x4a01ec4ef00ca 0x66c01e40578faa) (w 0x1c2201ec02b0026 0x1bcc19e802316f2 0x15c01580130142 0x4a011c00f007a)) (q (w 0x4ea009c023040a 0x4c6dd802383d6 0xae0098971081a 0x2b3201ec4ab1dc5) (w 0x3334538863d1752 0x4c20681ea80af 0x1f628c809c80f7 0x20e65f8c9d05dd))))))) (q (q (q (q (q (q (w 0x213420488470bca 0x21600988510b8a 0x8d404280f310a9 0x8fc00985c5109a) (w 0x21fa042c0131092 0x18f45b683650856 0x103411f840d0026 0x10344e480850026)) (q (w 0x1ec2068dbb0026 0x1024160802b0026 0x8fa015c5830026 0x4e015840d0026) (w 0x932015c2151cf9 0xafc058407b857e 0x23e15f841a810b 0x228a04ac2bf0559))) (q (q (w 0xafc362409d857e 0x2ae15f86948143 0x7a058c2bf0271 0x29c361401f81da) (w 0x3c00940a78bfe 0x4c00380228027 0x1341e98e6c8047 0x21440118847001e)) (q (w 0x210c42a88491082 0x7aa011c013000e 0x5a026c013000e 0x8c0268057003e) (w 0x8fc0098357011e 0x3a9a00fc013000e 0x287a011c51f013a 0x8c00f404d888e)))) (q (q (q (w 0x2760098da88047 0x2304400811f1d65 0xdfc00988c31196 0x8c00f86d3013a) (w 0x25475340239ca2 0x8e00f851f0046 0x22f204acea7003d 0x4c1ab892b0136)) (q (w 0x26e11a88cf0bca 0x20a074c0230275 0x237c46a85e5046a 0xd5c00988db11ae) (w 0x1eac1db82428107 0x25b417182350136 0x46c04dc9950ebe 0x8c4ca8767139a))) (q (q (w 0x1e92075c09501d2 0x5ac531883101ae 0x2a8c2d98c45088e 0xbbc342812f0a8a) (w 0x1ebc465835715aa 0x35e491837f0022 0x35c0bc84970a39 0x20c1bf801f01d6)) (q (w 0x35e04a80e90046 0x35c484809b1219 0x3a4011808306fe 0x32fa041c00f012a) (w 0x233c6c9809b8f2a 0x24d41718927120a 0x2444007801311c6 0x20e07480950106))))) (q (q (q (q (w 0x5c1988b1b01fd 0x8c09d80178b0e 0x4c73940238106 0x298a04ac0230107) (w 0x27ac3ce835f17d2 0x3402a40d7846a 0x1d7c0628a370306 0xbbc19885b301ae)) (q (w 0x1b8c1bf83570026 0x8c00f8f251d4e 0x8c703800f012a 0x7e2c1823e801b) (w 0x8e0098007001a 0x17944ca87690ced 0x2562c1800c80ab 0xd7c084814d00dd))) (q (q (w 0x60c062875f13d6 0xdfc75382350b0a 0x2543718f250106 0x3c011800d0026) (w 0x3bcc28087f08047 0x381a037c2d705c2 0x36011800d0b06 0x23a011c30b1929)) (q (w 0xc400640838026 0x29405d8670801b 0x3a9c420408f9636 0x34369801300fe) (w 0x124470185aa812b 0x230c01f88c1019e 0x26543ea8767139a 0xd5c45e892b1196)))) (q (q (q (w 0x1b4c009800d012a 0x3840694095801e 0xbb40468767139a 0x1b4c37188cf001a) (w 0x3c3ea809d012a 0x1fc75385c4812b 0x27604a800d0026 0xa40a180430155)) (q (w 0x1fc2e2809d093e 0x2541ab800d0026 0x4c005400d8062 0x1fe05386c68087) (w 0xb8c32e40958ad6 0x4c0058840813b 0x29e319846a814b 0x341a055c00d19d9))) (q (q (w 0x18cc6bf40bb807e 0x2ee05d83cd0d22 0x2ac00683570311 0x33e2b280788157) (w 0x212442880bb108d 0x1c6dd40bb9086 0x38ba069c00d0026 0x5040848123008a)) (q (w 0x2ac0068ced01a6 0x346dc800d1caa 0xc40068205001e 0x31c2006c00d1bee) (w 0x20fa022c215041e 0x4c003800d1db6 0x128a055c0311d4e 0x3401080d3801a)))))) (q (q (q (q (q (w 0x2aa01cc03901c3 0x2cc04240838106 0x1942488a710eb2 0x2ce76d80828157) (w 0x1a052c6d30149 0x20c00988430c1e 0x179432583fe81d3 0x211c26a88550672)) (q (w 0x3ae42688510072 0x2ec42b803f17e1 0x21242e282e301d6 0x2c420884710a2) (w 0x2cc052808301d2 0x36ea005c0390026 0x34a005c00b0086 0x8201cc00b082e))) (q (q (w 0xe40058417001a 0x4c003801e8017 0x38420b80310016 0x7ac2e28dba8017) (w 0xe62f1809c803f 0x8fa005c00f0015 0x10e00980070b1e 0x2124036864b1729)) (q (w 0x36ec5b6858305ae 0x215400581eb047e 0x206c1e9800d107e 0x1c42088430086) (w 0x4c003801f0026 0x2e406040078062 0x1f044a38f0c8017 0x382006c5f90a12)))) (q (q (q (w 0xebc003c007082e 0x7e20380068027 0x1a018cee5000d 0xa2400340438096) (w 0x1b614880068097 0x1a041c4d1000d 0x5f400340a582fe 0x2e60ba80068167)) (q (w 0xa0a060c3cb000d 0x103c00340d38026 0x3a6209800681c3 0x1a075c3c7000d) (w 0xf0400340ed8792 0x3f6192800681ef 0x1caa07fc3f1000d 0x4c36b41038026))) (q (q (w 0x46e2f480068233 0x1a08ecb5b000d 0x32bc003411f999e 0x4a63ad80068247) (w 0x1bda095cd03000d 0x1cf4003412d8026 0x4c62f98006825f 0x1a099c3a5000d)) (q (w 0x4c0c74137853e 0x4f653980068273 0x1a061c0c3000d 0x4c00e40078102) (w 0xd1c09280708027 0x1aa200ec33100d6 0x1ae1a386590a46 0x208445d83e10849))))) (q (q (q (q (w 0x2d42038c8a70b0a 0x20ea040c3310d72 0x1f32092c1090aba 0x20443c8d39028a) (w 0x160419886ad03fe 0x25c0f040818aba 0x237c0628934812f 0x143c0f740c5916a)) (q (w 0x5064c18210827f 0x1244f68d7f1619 0x8440a080e31d16 0x1b413c8031027a) (w 0x18cc3128583018e 0x162c2c38693088a 0x204a063c01f01ee 0x160c0a0890d00c2))) (q (q (w 0x4449a8587088a 0x162c0638851116a 0xac434b406180da 0x18603080f70d26) (w 0x2b4c0168e8f0109 0x31dc1e8402d8062 0x18942c1802d1776 0x1844a1851f0d26)) (q (w 0x3dc2c5806d0062 0x26343bc402d803e 0x214475f87f511be 0x18400f8031005a) (w 0x1eac085402d804e 0x1861718f1b058a 0x287a016c02d0011 0x201c549896b16f6)))) (q (q (q (w 0x2c0c08481110e7e 0x229c6448235132e 0xc442188db11c6 0x214c2c1809e810b) (w 0x224c1bf80c10132 0x1d7c6838995079a 0x147c62c806112da 0x293c3dd8024813f)) (q (w 0x22ac25481df1562 0x217445788b11172 0x316430a86d9013e 0x85a04fc2e30a3e) (w 0x20fc42a89e9046a 0x214171809f109a 0xc400f8c5902f6 0x31204fc51f005a))) (q (q (w 0x1c4b683cd0ebe 0x3afc0088b150592 0xc400f8c59013e 0x2d8a04fc51f005a) (w 0x150c46b844709aa 0x201c0848cd912d6 0x229c11a8ecd13ea 0x17443540c58062)) (q (w 0x375c64a405f80be 0x2b1c4b5807d0c62 0x2d8c060844701fe 0x235c0f384d510a6) (w 0x3b2c0628e8b19b2 0x322446a82350bca 0x210c46d88e3114e 0xc400f8c5902f6)))))))) (q (q (q (q (q (w 0xb9a063c51f005a 0xfc39c80dd0272 0x45402e8a31016e 0x1d9467582350466) (w 0x26547308a2101ce 0xb8c3b6820906fe 0x214c625403f8062 0x281408483cd0182)) (q (w 0xfc67c89051a1e 0xb8c28f8c590c2a 0x27c016801b0062 0x160c45640b7818e) (w 0x1eec06ec6611472 0x22e425481c30bca 0x316405b88af1162 0x27c104851f005a))) (q (q (w 0x27e01880c705c6 0x21544f4823500a9 0x31c04f884d107e 0x375a02ac031003e) (w 0x30c318896b033e 0x240401780071026 0x22d475f801111be 0x5ec62c805510a2)) (q (w 0xb400f80310a3e 0xb6004800f004e 0x29c4088868f100d 0xc45698087132e) (w 0x39641854055804e 0x265c0888807013f 0x12c64a80551912 0x9c2c5802d04f2)))) (q (q (q (w 0x229c46d82351086 0x325202ac031003e 0x1c22280ff0d1e 0x44440381ad0292) (w 0x8a05bc8a70b16 0xd8418680c101fe 0x27d438e83730dfe 0x316446a80b71ae2)) (q (w 0x236c453823500aa 0x7c28f80311086 0x8e013858b005a 0x265402ac3730615) (w 0x1eac05bc96d0ebe 0x31e01882e30b16 0x1db4538868f101d 0x3fe0138ad3010e))) (q (q (w 0xf740af8161012d 0x1c0c52789ad06ea 0x1d0c04c8ab1105a 0x3fc03088fd0b1e) (w 0x9540638873122a 0xb413c804b19ce 0xc401182e3004e 0x1c28c859a812f)) (q (w 0x28945028109079a 0x2fc1a140078062 0x162c5c280070132 0x1e5a003c03105c6) (w 0x6b422289831a36 0x9c2c5851f0292 0x8d404c876d101e 0x25c62c800719d6))))) (q (q (q (q (w 0x9c016801f0a3e 0x1e018802305c6 0x124431486e515a1 0x1545584097804e) (w 0x12c5fd80971156 0x162c016851f04f2 0x23cc0188023004e 0x4ac5fd4055800e)) (q (w 0x11143638609012f 0x162c55883730b0e 0x2fe62c88ab0062 0x1df42238c090975) (w 0x42402e81d70a86 0x265451080e70ebe 0xc4185837305c6 0x2fc04b805d90ba))) (q (q (w 0x22ac25481df0f0e 0x22bc479805518b2 0xb428f800710ba 0xb8c013858b0da2) (w 0x323a003c0310046 0x9e402587ab016e 0xb8c013858b005a 0x1c41f884d0046)) (q (w 0x1b9436140558062 0xdf43fe856b0c56 0xc42c58e6106e6 0x317c09c4097907e) (w 0x6c04b40b78542 0x213441f823500aa 0x147c0138023000e 0x302a003c02d0062)))) (q (q (w 0x12446908067134e 0x27c40940238cea 0x368c0118901005e 0xb4036804b0422) (w 0x237c75f88b510a2 0xc4008858b003e 0x15ac5684023800e 0xbc31588130dce)) (q (w 0x316406089010186 0x162c00883290046 0x22d4428802d0a3e 0x1c46f80311d7e) (w 0x3c0048027003e 0xf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1917106),(3,72544035498905755708506227),(4,2064499),(5,123323420558933361697226777),(6,76473745654668517050302494),(7,33),(8,16107331696),(9,1072090532207275337998464704534),(10,9298275986130812846194),(11,626472622171607642007095853170),(12,115462613704839),(13,942095),(14,9298276030114230780018),(15,193),(16,12214747190),(18,500916249596007452945182747851300016693282),(19,1917043),(20,129208119517298),(21,9150666051473898553478),(23,23878683261842329021177881),(24,46),(25,15503081495),(27,116562125750425),(28,13577853039093062574127),(30,15503843533),(31,23112559506415646149965812284519979422902137380878),(32,1139547610426310770),(33,16107061360),(34,9187564043220945027206),(36,614085966415816501892018495552),(38,13208765039629923311654),(39,132506319429747),(40,136904366006386),(43,139104396075215),(44,129208120254671),(45,71032915230450759841873951),(46,1125681864022247802445178875663641609756791728059960608518254153162766),(47,24181431171528607846744075),(48,50183022305175722226365433067197554730),(49,8296297847301297351307029624668192),(50,1695883),(52,166029410197518),(53,138555109949554),(54,15771984011),(55,596756620471936598868056481839),(56,792357795771178721930381754400),(57,15503376498),(58,1035951623178698775),(59,139104932503705),(60,15503917263),(61,1035927981128998959),(62,14496768147),(63,9335174024612338565304),(64,5050889512039947981390626237399154),(65,98415552807026),(66,337598327469131288010440805486488222777376),(69,9335174030110902853747),(70,1139543212648358095),(71,9187564045424397779089),(72,560805281397808215825753889614347641307168),(74,9335174024611533095065),(77,1945617167941230624),(78,13577312604388730609711),(80,8523413689381267243055),(82,1269899),(83,61149295034321960945753504327458455586),(84,15503990898),(85,76473229100785262769782831),(86,132505043869831),(87,1117015866984300694),(88,8671010159969080066095),(89,1269907),(90,1072086299564922611997035716622),(91,269902968788015713165857013770),(92,1286299),(93,344407132413691494812243957335319178903582),(94,1035941174261735538),(96,103366039781530),(98,189335712380291098141409755230407542458748747030716430),(101,136905573703833),(102,479134189942218013732409561801003679088665),(103,136904701501593),(104,139104395567159),(105,1342130966025822218),(106,1139543212715466897),(107,124829338971646061747560495),(108,11142914320168420458531),(109,136904701452402),(110,7464553204346843173585067815911472),(111,12323339315397743992863),(112,183),(113,116562125267079),(115,19647110820264355939172366),(116,159),(117,1466523),(118,1400987),(119,105563720712225),(120,1139543212379521138),(121,1139547610359119986),(122,1841990940500246534),(123,1548459),(124,2821381867769768285201828621824797949308256370),(125,80273610948722),(126,12013690994),(128,127008090194070),(129,217711624732778),(130,127007284469910),(131,16980262935),(135,864775251229229120),(139,8523328069855351144479),(140,224308694499434),(141,13557194866),(142,14094516363),(143,139104932954293),(144,747792257178853931371249131534),(145,15772303499),(146,136904298086423),(148,128656686112915),(149,139103993348269),(150,282280554021248159845097685010),(151,132506923581613),(152,9335174026812435374233),(153,1917075),(155,1139547611030102197),(157,139103993192562),(158,1654931),(159,1116996623383289970),(161,129208119640178),(164,2072789),(170,255045873156951779398740230154),(179,6490995052982603582574829605486622),(183,127243907144476693860114454),(189,139101979623539),(195,1008890439305085024),(198,15100739608),(200,14351814606019314769930),(203,136904701501644),(214,16711360659),(217,136905372786895),(225,8782530966035846037480816169443342),(235,1022662088029581465168818470943),(238,279804675603010478264067309599),(242,1058456975187476648),(243,63472774930821286742712334),(244,63472774930821287749353503),(246,9150643533480996757656),(255,15168061554),(256,10201333784),(261,247723820377620494),(264,94018043199622),(268,7969808679346279465096),(270,92918531571846),(272,99515601338502),(276,194621209395299),(284,6715326495144419672203),(285,9187518995683692052594),(286,10847144912192706764806),(288,1121524415823773900),(289,279794095989347741577211330592),(303,1013393482733314071),(312,1916979),(319,1058451475145834560),(329,10335698967),(345,15167807602),(347,139104396075057),(349,1049465171511754958),(374,792358098593123057195991621664),(388,129207784562827),(394,9597673586),(399,1139547608614109365),(401,116562327077014),(408,1728626),(409,13577312604387119996975),(417,9335174016365330169934),(456,9187564045424196706418),(460,127558852821199),(481,139104396075225),(488,581900130225930512271197724686),(490,138554170261582),(563,59822521789457141373682874577469112358),(565,61146921975065661993044060364001869858),(582,1121522765348323442),(591,129208120270962),(596,7600878300365559554063),(608,1116992773347090489),(621,124808731189362),(622,123705326887026),(627,9335174030111171772494),(628,139104933027954),(644,9335174030106943537182),(654,13557252210),(655,15436898419),(682,15101272268),(693,136903761952921),(694,941352388282204207),(697,9150593983438795243670),(717,16980263062),(727,1638557),(730,1139543212648112304),(732,15705358563),(733,139103389261938),(738,1058472916629209118),(740,9298194926832661831741),(746,14497136754),(757,1135035758756839558),(760,114363102060679),(783,138554170146880),(791,2398324453952576544793),(800,1085496716772851885),(812,16376414322),(834,14496620658),(837,13872496542762679066649),(841,9335169523759611019379),(850,15637626994),(854,10335993970),(856,9335174026812368273522),(860,136903292166328),(890,14315123789751604543522),(894,15089887040847405711394),(895,3449143),(908,3383583),(913,3547423),(914,106394622720041107409059865),(915,14647165183078376472610),(920,3186983),(922,3186987),(928,3481903),(940,129206509445262),(948,3547457),(949,74962293205176722878677106),(950,2398324453952106733582),(951,3252579),(957,16980582617),(961,3481935),(964,711649014735487006),(968,4169450606599229530144),(976,34155991687204313848209440),(983,1080944184179867760),(990,8265118726203019632697),(1004,3383631),(1014,1139547611097399503),(1019,136899466420338),(1053,14496743538),(1069,1121523315305160857),(1075,864771402066083904),(1079,927821796849270862),(1088,123617277192009961460531234),(1092,1135006073687965820),(1094,1139543212648243404),(1097,9150512907648506642489),(1099,1053955572838252658),(1102,132505379938511),(1134,138554170409056),(1145,119309226369078),(1163,9150449851754554531870),(1185,1080969473349263407),(1187,1777873),(1191,1445673074652561430),(1193,9150621011627119288416),(1194,36574286156372784414244886),(1199,3449209),(1201,299616552525263421529146122272),(1205,14564294809),(1206,3383599),(1222,9150666030035837517881),(1223,116562259992721),(1226,11806425149669892284448),(1227,14206428078128464511811598),(1229,127008089776263),(1233,86441110935733452277014553),(1237,8855365002463449587776),(1238,14508844018487257410519054),(1239,10551974489564368805902),(1242,105561438552128),(1243,1139543212648366288),(1247,41210936217157393979016444960349552672),(1248,1139543212648317130),(1249,19647258394216945615552526),(1254,3514721),(1257,14094033031),(1259,24181431311148993462222862),(1265,127007553347786),(1269,3383607),(1271,36572404367797585294180384),(1272,19647073926779507122053142),(1273,1292563332980850710),(1274,195611453197918226425913270294),(1278,9150593972441799458873),(1282,19647258394225192422604814),(1287,23879015370789649801011222),(1288,711647911263723535),(1296,19647110820264355939139598),(1298,14508844000472858901004302),(1304,3481969),(1307,11806208971939372072977),(1309,2271889873847502041422045460684834),(1312,871577493332486215196691660830),(1313,945868085222645910),(1319,19647258394225192691040270),(1322,1116976274834137143),(1329,13208332681418425950255),(1332,129206509420686),(1335,1139543212648317098),(1336,2072776),(1338,1445686270402904086),(1340,9335174030111171870889),(1349,1116998270905163831),(1353,3449191),(1362,1035943376841785478),(1363,115462613680263),(1364,63476243346588149052686400),(1368,279798327561762288056119066655),(1375,8486186851289478258712),(1376,8265069173412978876431),(1379,112163474841735),(1382,129206576603334),(1385,129206509060238),(1389,14094540954),(1395,16926990841650492131688462),(1396,11806479192865420607517),(1404,127007687565462),(1405,139103993348301),(1419,4612122915974116999197),(1421,132505379938449),(1423,113813011087441),(1425,115462614106247),(1429,111225344855148633803726895),(1444,16711885004),(1452,436892599530545169),(1458,1504311682318065678),(1459,96718234826095207838384153),(1462,139104396075184),(1474,34154552728566677006180377),(1511,176478126538784),(1515,16980435143),(1526,116561924006023),(1527,1085497267065602249),(1533,819754099772031030),(1534,9298240006262598221958),(1541,114912522731674),(1554,1053967120931905690),(1560,6715326496793754263686),(1562,98416425255046),(1572,67707557569739948162424879),(1575,127008761307302),(1580,129207784562858),(1581,129206173147179),(1591,8486511180284925698087),(1595,927828394320977935),(1597,123709622444235),(1598,1139543212648317083),(1603,8855365002462174257199),(1604,7600923336362504347663),(1610,864790096045736000),(1620,12322780866295170981919),(1627,7969939295830436675730),(1630,11437274089914821189654),(1631,1585329197751590944),(1636,1121528814205984944),(1644,139103321661585),(1651,98967590625448),(1653,8486430115490425069607),(1660,9150620988537844391975),(1664,34155733428273785071722518),(1667,11806425149670160719904),(1671,23878056036510077672480790),(1672,2398328957001978265617),(1675,279794095952431733781381193750),(1680,129206576603271),(1685,132506923409578),(1689,1855545175393820704),(1703,14508844018487257410486286),(1710,1022608598670017849016742961166),(1712,9298086840439994327101),(1719,1121528812259319953),(1720,10551893420373096783894),(1721,1139547609419391129),(1728,792357796324418850233786949664),(1731,96718677764131256539545629),(1742,9150512902143969075257),(1745,1080962878159519856),(1749,98967926169768),(1762,138549069176862),(1763,138554169868318),(1820,9335137963375833579550),(1825,139102449688775),(1840,34154552733070276633559054),(1847,1396198901371297842),(1861,1116998272919207993),(1862,38219483530618670629929661365341126678),(1867,8486322008206566809616),(1874,34155733428278184124866585),(1879,16926990787607296603275286),(1882,8855364983771751915550),(1887,8855473083357954695207),(1897,255039526444008785631066185753),(1898,1121528814205796521),(1899,4178651795082777512440015679045646),(1900,1008911880251703329),(1921,76473745654671270729228504),(1927,8855301933373747224606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29bc31e80f70d25 0x35bc3fc40238a3e 0x229a016c889120e 0x8c004404b803e) (w 0xb5c4eb4055804e 0x3b5424285b5099a 0x2704538827919ce 0xc4537863d09ce)) (q (w 0x9c0278009025e 0x224273802c80cf 0xc402a80670132 0x9c09786cb009e) (w 0x1424011402d8a3e 0x4bc365802d10ae 0x1e28f8007004e 0x203c011c5e30261))) (q (q (w 0x178c32e402d813a 0x47c34f86330d92 0x217436c80251172 0x236a027c373115e) (w 0x15d45f74055803e 0x18f444689c114e2 0x1eec01640678b16 0x236c31980b50eda)) (q (w 0x24540188137023e 0x316401f402d9246 0x1d7c4b682c504f2 0x7c46d837f132a) (w 0x248c018802d124e 0x26456988fc805b 0xb2044c031010e 0xb6426808900ce)))) (q (q (q (w 0x2db449182e300a9 0xc4494802d05ae 0x9c0338008805b 0x150c02688e280ab) (w 0x237c403896b1ae6 0x113c58f83d0809b 0x7744fe40678922 0x24d40338d9d0b06)) (q (w 0xdfc18f891d1106 0x1114026842706e6 0x444549875f0292 0x7c39f896d0212) (w 0x242c582c7144a 0x6c0138031046a 0x18cc01c404d8a3e 0x245c3fe811f0262))) (q (q (w 0x7c4218e6116ce 0xb1c4b6875f0f62 0x6c4288031046a 0xb402a804d10ae) (w 0x1c01386d10d96 0x2db400440398a3e 0x390c566404d804e 0x8c4034055931e)) (q (w 0x15446a8ea50f22 0x47c0a48633136a 0x161c02a40238062 0x33644d588d680cf) (w 0x3140698a8b00be 0x238c03388d5010a 0xb6c39387370046 0x237c43288d905be))))) (q (q (q (q (w 0x7c4a1858b065a 0x32c40940238062 0x52402a8901005e 0x15601882350d3e) (w 0x316418480e30421 0xec064848280bf 0x86402987af08ae 0x4240c88563008e)) (q (w 0x240401789f51026 0x26340a4844500be 0x4437a80550c1a 0xb7416c887b1232) (w 0x1ec196802305c6 0x162c0168235044a 0x8e018801f1286 0x21c04c8ad3190d))) (q (q (w 0x134004801f0046 0x1c01386d10d96 0xe416b80310a3e 0x7c5b68f0e8047) (w 0xe416b802310ae 0x8e36580270062 0x15b42ba82bb136d 0xb601889c100ae)) (q (w 0x3940b083dd02a9 0x26b45278d4f1042 0x22bc62c82790b1e 0x160c59588ac8073) (w 0x37201dc11f0c66 0x22ac01d88b90bca 0x13c730403b916a 0x1eec01d8039140a)))) (q (q (q (w 0x22d4457832d016a 0x21c56984a88073 0xe4453403b8062 0x1b440138031003e) (w 0x11e36588bb11e6 0xec02382e30095 0x23cc45d802d116a 0x1b2c01188b1107e)) (q (w 0xc4003851f004e 0x147c63e4007801e 0x147c0768c588047 0xf74053862a805b) (w 0xb8c13c803f06ea 0x20b403089951a0e 0x1854018892311b6 0x1d7c38f87411462))) (q (q (w 0x111c654403b8e32 0xc45a483430a76 0x204c0848a42807f 0x237c4c6802f1d5e) (w 0x2b1c545402f8062 0xb8c4718867018a 0x321c6548447005e 0x18c4242857b007e)) (q (w 0xb1c164894304f2 0x1e0c034803b046a 0x6c0d1871f0e82 0x2e40ae803115f6) (w 0x7c01680a50166 0x147c003800918fa 0x1ff457d8bec805b 0x8d4730837d0292)))))) (q (q (q (q (q (w 0x214400d80311086 0x2cc0528c7d0f12 0x147c016884d003e 0x2fea016c009000e) (w 0x9409588b900ba 0x5ec62c8d071156 0x1e1c3dd82790ebe 0x26b401c80e70e32)) (q (w 0x185428f81a30386 0x23cc457885d0db2 0xc445a82e31162 0x8c00f88a70036) (w 0x574004802d107e 0x3644324007800e 0x1c01340238412 0x177c2668b64800f))) (q (q (w 0xd7c2f1822b136e 0xf0c080810902de 0x27ac3b188470b16 0x38e4176875f0fb2) (w 0x9600f884301a2 0x211c01280d51421 0x18f42848917011a 0x9c00f803101a2)) (q (w 0x15545204025800e 0x2f5c2ef402d8a8e 0x404084816f0bc6 0x1d9c4e68763005a) (w 0xc400f8843132a 0x25b4162827902f6 0x2654730875f0456 0x2144171891710aa)))) (q (q (q (w 0x1c00f8843004a 0x3572017c8470062 0x26543d0875f0bc6 0x2543fe403985c6) (w 0x3ad401c837306fa 0xbc2c585831092 0x210c0128851108e 0xbe0188007003e)) (q (w 0x28c41628c5b0665 0xb8c3af876512da 0x1ff406789168077 0x1f7c01d8b67146e) (w 0x348453484cd0146 0xbc24880ab08be 0x9c00f88430062 0x6c0128851000e))) (q (q (w 0x162c1e18100804b 0x1d0415b8120805f 0xbc08481a50e3e 0x18b201fc63d0062) (w 0x1a023c49700da 0xfe0138025007e 0xc401f80d518ed 0xfe013863d000e)) (q (w 0x204c025c58b0209 0x13e0bd8104809b 0x2ac426a82790402 0x424088804d0072) (w 0x11b451d40398062 0xc444af816f0d6a 0x2b9c38e82e30cf2 0xe40d2820b1442))))) (q (q (q (q (w 0x13a01cc0310b8e 0x288413c88170212 0x24d41718ab10eda 0x11aa01cc0310072) (w 0x270c029829d016e 0x1f4084802b1a9e 0x162c4b581051336 0x220c48e81c30f76)) (q (w 0xdec1ba8a5505c6 0x171c01c898d06fe 0xe6018801f0c2a 0x3b5c40581090095) (w 0xe464388930eda 0x9401f801f0062 0x201a01cc007004e 0x7c08481110096))) (q (q (w 0x1362c188d68097 0x1c643c58cbf1369 0x9436c804b034a 0xe401f88df11aa) (w 0xe600d8007003e 0x1ebc023c645008d 0x1dc42d899b1b46 0x9042ef404b8022)) (q (w 0x32dc23080350a1a 0x404008804b026a 0x24410040119692 0x353c1b9829d012a) (w 0xb8c4ca8d0716ce 0x82c38c875f0022 0xd0c0808109034a 0x7c2e3858b1692)))) (q (q (q (w 0xc401f8025004e 0x4601c80070d56 0x216c08780471929 0x13201ac01f00ee) (w 0xd44038ea5003e 0xc42c58b490202 0x4446a88df003e 0x940038027003e)) (q (w 0x4600d8039007e 0x1c01ac58b032d 0x16c46b40398022 0xe4012801f0092) (w 0x44003802700b2 0x312401d8426807f 0x16c266890d13fa 0x116c24881ed159a))) (q (q (w 0x23402c803f0036 0x1c013801f0062 0x4601c8011004a 0x424510837300fd) (w 0xb8c479858b0202 0x6e018801f114e 0x22b4316848516b1 0x29e408f8dab0fca)) (q (w 0x18f4664808b1e06 0x22ac254801b116a 0x20fc47980270062 0x23cc03c80070022) (w 0x34a00dc0070022 0x1bd4015873500a6 0xe2414e899b00fa 0x270c6a782590982))))))) (q (q (q (q (q (q (w 0x4040848d0f1442 0xc417186150b16 0x8f400080d2804b 0xa7437a87310e6a) (w 0x270c6a782590712 0x22d2000cd0f1442 0x22bc42e88f3004a 0x22ac45c801f114e)) (q (w 0xc415b8000804b 0x42401740018c2a 0x12a401285c70002 0x217441f80311156) (w 0x9c00f88a7115e 0x4400d88b9000e 0x1c00888f300f2 0x9a405040018012))) (q (q (w 0x2003cc4f0732 0x334031400181c2 0x2600582d905ba 0x302008c75f0f16) (w 0x3c000401b8c4e 0x204c6c387fa8003 0x966c0837d1032 0x9e6758cbd1015)) (q (w 0x2015c4910279 0x1ac4079400181d2 0x6a017c00101c2 0x4d461a82b3027e) (w 0xcc428e86ad0246 0xacc09a401b8002 0x6a01cc49f0286 0x75c016401b805e)))) (q (q (q (w 0x1a1408c8109004e 0xcc4356802115b6 0x27ac01882e30002 0x1d9c4b689cd0046) (w 0xa44df89950ebe 0x1b6430a80310036 0x10c76c802f1d16 0xcc4552401b8002)) (q (w 0x6c00080391862 0x21340eb88fc8037 0x4643b7822901ae 0xc419880210206) (w 0x1d7c4b680230002 0xa44df82e3132a 0x185400080430036 0x3b640178e8b0db2))) (q (q (w 0x400b401b8062 0x8e0148038802f 0xbc00d8001002e 0x235476988da802f) (w 0x2e1200dc843114e 0x5a016c9a319d6 0x6c40340178b06 0x12a404c80268037)) (q (w 0xb8c3af8a2113d6 0x38400b4027932a 0x202c1be88aa802f 0x8e0008022805f) (w 0x264730809b18dd 0x22aa01cc9950ed2 0x1c6401c880b005a 0x2122016c9950ebe))))) (q (q (q (q (w 0x27340168847197e 0x8c00d89950ece 0x40218ed90062 0x23547528806805b) (w 0xc442188d7114e 0x31ba01cc0010086 0x35c468787191a66 0x79c3de403b8062)) (q (w 0xec08483311076 0xc404c82e30002 0xee01780010086 0xfe3fe837d107d) (w 0x8c01680390076 0x1bf4005402d9db2 0x3a344cb878b0536 0xddc08882350e32))) (q (q (w 0x236c00d89af0702 0x229c46a88071912 0x210c43288d911ae 0x2449440399db2) (w 0x31bc11a880f122a 0x1d7c04c8a2113ea 0xee6b887190f16 0x22b440180091175)) (q (w 0x1e2c034803b115e 0x1c7c38c87410ebe 0x2604c8a211ae2 0x151c05c8b170ff5) (w 0x203440c883b0d5a 0x8408480010222 0x2601880090002 0xb5c170808f0fc9)))) (q (q (q (w 0x1a2c233403b8062 0x220436e879b0f52 0x1e943e4875f0846 0x18bc00989eb05ba) (w 0x23f4483811106be 0x23e440588ab19d6 0x400488fb10da 0x2632a80310c2a)) (q (w 0x27c41af89eb0021 0x35c2d981fe808f 0x27ac1ad8331061a 0x212c41c80010022) (w 0x46018823510ae 0xb1c005809301e9 0x1d7c3b3896d139a 0x4340898011084e))) (q (q (w 0x213442b8235008e 0x1ff44238849107e 0xc400488391096 0x9e469584448013) (w 0x8d419889970d72 0x4018837d101e 0x1304000802106e6 0x34aa005c0310132)) (q (w 0xcc4356832301da 0x400581090023 0x1304017848d007e 0x3b64000802d0012) (w 0xc400b80230072 0x4b400280d28013 0x1bfc39383610e6e 0x3a3438e89970536)))))) (q (q (q (q (q (w 0x97c1bb89a3046a 0x322446d801b0702 0x236445388d5100e 0xc4000884310ca) (w 0x16145748820800b 0x7d4037400b9176 0x3afc11a8e970b92 0x1d7c211800b13ea)) (q (w 0x9c6888a210e32 0x82005c0991ae2 0x4018800b04be 0x108c2c28d608017) (w 0x97c1af89eb0ebe 0x5c00588ab19d6 0x8c00480050062 0x161440d400b8c2a))) (q (q (w 0xd7c4f5875f15d2 0x8d403a801b90ae 0x4005883f109a 0x240028031002e) (w 0x632005c6150046 0x15fc01d402786fa 0x9c03882e3116a 0xc46b887190ebe)) (q (w 0x130400081250982 0x14005802f002e 0xfc00486150046 0x8c30a80050016) (w 0x16070800f0012 0x8e2004c2711a2d 0x3ac35688970252 0x38400280010006)))) (q (q (q (w 0xcc004400581d2 0x3c000880d115a 0x405440098062 0x5e000813a8017) (w 0x32dc09a89470be1 0x3f407084db015e 0x5c00240238002 0x210c08b88d6802f)) (q (w 0x26545e78008804f 0x151c0188043004e 0x140708e8b00f2 0xd405480098002) (w 0xb60008017000a 0x16e4017c4e90cb1 0x400b802d006b 0x154c3e486b68073))) (q (q (w 0x238c08880130bca 0x201c45388d711b6 0x38474580311086 0x39bc2b940138002) (w 0xc34010833113d6 0x4c4ca80030ebe 0x40708e8b0062 0x16e42dd80390b06)) (q (w 0x400b8043005a 0x401380048027 0x2b40418002804f 0xc468881170fde) (w 0xcc457c810900ca 0x8c001402d8002 0x3840d98031000e 0x31ec0028013002e))))) (q (q (q (q (w 0x1403c894713c6 0x8e3bd87ec800f 0x7fc07c89d30105 0x227401180650662) (w 0x1c2dc85bb0566 0x5c00280010026 0xf40cb400781de 0xcc45914013800a)) (q (w 0x940ae894e802f 0x348401885af1816 0x4248811b17fa 0x1db455f402380ca) (w 0x13b40438943144a 0x348401880230eb2 0x4248811b17fa 0x2ff2011c00500ca))) (q (q (w 0x96248811b002e 0x140328001000e 0x122c4a384c48073 0x20c5a4845d062a) (w 0xcc415981ff196e 0xee032800101c2 0xea01ec0070c3d 0x1401c803b8b72)) (q (w 0x8740f240398026 0x190408d8d210442 0x403284910722 0x4c00280390076) (w 0x405480268027 0x57413f8ad2804f 0x236c11a803d1d5e 0x201c4538111004e)))) (q (q (q (w 0x4c74580311086 0x9e000800501c2 0x2c4054802d0011 0x3840098e8b0062) (w 0x260138001000a 0x1c00485c51b8d 0x5c3b540098002 0x12440158023002f)) (q (w 0x407080650042 0x240138007000a 0x97c05740238026 0x42407080210662) (w 0x8e00080130046 0x1c01185b900d5 0x8e00080130012 0xd7c3a989cd0e49))) (q (q (w 0x2a9c3c4401b8036 0x371c03283310056 0x213411a801b0212 0x2401187fd107e) (w 0xc40098e8b004e 0x1c000800501c2 0x2422002c0e9001e 0xc442688fd03d2)) (q (w 0x1600f8004800f 0x2600080650049 0x36c1988adb0475 0x48c04140138002) (w 0x127c19881ff0052 0x3404437401b8002 0x8e08481870f12 0xcc40d6812301f5)))))))) (q (q (q (q (q (w 0x9600080050fee 0xc441d86850045 0x41988123000a 0x68c2d38ac08047) (w 0x1da439189cd02ce 0x111c53187a50f46 0x542d981270a8a 0x2b6c538815d003a)) (q (w 0x151c4b585630b1a 0x2f409180070046 0x1400083310086 0x8400d8031004a) (w 0x4ec00440078002 0x42003c0070002 0x1dac34281270ab2 0x419880bd0246))) (q (q (w 0x1c012801b000a 0x46c03280168013 0x1c00480010922 0x160c003c0e1004a) (w 0x1f409180148013 0x426e855f0662 0x940038009000a 0x261bf8cf8800f)) (q (w 0x15aa003c00f000d 0x1400080410b16 0x4c05280448023 0x400287f7035a) (w 0x16e4000802e8027 0x5e0f48030802b 0x33c198804307aa 0x6e00880050002)))) (q (q (q (w 0x237200eca75084d 0x4600980110036 0x20c08e84a50b3d 0x143fb833103fe) (w 0x542dc800100a2 0x283c1ea40138022 0x2b6c2238485006e 0x159419885d50a3a)) (q (w 0x16e40288031000a 0x4c05c82930002 0x1c0088001002a 0xc406780ba8023) (w 0x37140088001000a 0x4e0038011109e 0x4009800d1b8d 0xd2006c0070022))) (q (q (w 0x1c6e38001000e 0x2352006c011001a 0xcc4087801700ca 0x237c002800100e6) (w 0x194449401191ae 0x49c00b801d0106 0x1cc19882e30212 0x1400080310086)) (q (w 0x72009c003061a 0x24344fe82e30066 0xc4001830d0026 0x1c00680110002) (w 0x4400080208023 0x4e171801c8023 0x4400ac00101e1 0x111c06f8c248023))))) (q (q (q (q (w 0xd8411585df0bb2 0x1c7438f86ff0f06 0x294352830d1ae2 0x49c08b85eb07aa) (w 0x1401880730212 0x237409980030002 0x401080070022 0x6e4f98d708023)) (q (w 0x41988031020e 0x43c5544023861a 0x8d401188d500ca 0xcc4002803111b6) (w 0x33ac12140238002 0x5e01880171126 0x26400d800915cd 0x6e37286728013))) (q (q (w 0x31dc16b85e31636 0x2414573801d12aa 0xc4004889319d6 0xc3432c86870b76) (w 0x1c2dc800103fe 0x260008331020e 0x254c48889fd12c5 0xcc40048043002e)) (q (w 0x8c18686590d0e 0x16e400082b303fe 0x440038031001a 0x19400c80828013) (w 0x419881ff0012 0x1c00885b9000a 0x403580010042 0x3400880070b72)))) (q (q (q (w 0x214408480128013 0x4018801500e6 0x6a008c30d107e 0x1a1c08489550bc6) (w 0x419886590b36 0x21443ef85bb1636 0x27bc12182d705c2 0x442dc884d046a)) (q (w 0x40188003061a 0x245c4218007107e 0x1c6e3400390aa 0x38400680090006) (w 0x262c18003801e 0x202005c00b0005 0x1fdc01b85eb014a 0x14409980050b02))) (q (w 0x2c00180010b72 0x16e403580070012 0x1c00080090016 0xf80e901c2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3922,(R u1 Z8 1),(R u1 Z8 1)⟩,Z824,Z1546,Z2682⟩,⟨⟨Z289,Z4012,Z289,Z289⟩,Z1046,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1228,Z2057,Z3335⟩,⟨Z665,Z1402,(R u110 (R u109 Z2357 109) 110),Z3683⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3944,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z903 82),(R (R Z1628 u31 31) u64 64),Z2732⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z3007⟩,⟨⟨Z544,Z4153,Z544,Z544⟩,Z1274,(R u34 Z2132 34),Z3465⟩,⟨(R (R Z747 u31 31) u47 47),Z1436,Z2435,Z3789⟩⟩,⟨⟨⟨Z172,Z3965,Z172,Z172⟩,Z952,(R u98 Z1736 98),Z2783⟩,⟨⟨Z382,Z4053,Z382,Z382⟩,Z1135,Z1997,(R (R Z3119 u123 123) u128 128)⟩,⟨Z593,(R u82 Z1316 82),(R (R u107 Z2220 107) u123 123),Z3540⟩,⟨Z782,(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3985,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z985 18),(R u107 Z1792 107),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,Z2031,Z3195⟩,⟨Z620,(R (R Z1367 u31 31) u59 59),(R u107 Z2257 107),Z3615⟩,⟨Z804,Z1516,(R (R Z2646 u119 119) u123 123),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 (R u1 Z836 1) 18),(R u127 (R u95 Z1586 95) 127),Z2693⟩,⟨⟨Z308,Z4016,Z308,Z308⟩,Z1058,(R Z1877 u45 45),Z2966⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1232,Z2062,Z3352⟩,⟨(R Z695 u46 46),Z1407,(R u110 (R u109 Z2362 109) 110),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u95 Z1633 95),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z341,Z4036,Z341,Z341⟩,(R u18 Z1094 18),(R u98 Z1938 98),(R Z3017 u114 114)⟩,⟨⟨(R u107 Z548 107),Z4157,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1285,(R u98 Z2152 98),Z3491⟩,⟨Z751,Z1440,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,Z963,Z1765,Z2794⟩,⟨⟨Z388,Z4060,Z388,Z388⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨Z605,(R u82 Z1325 82),Z2235,Z3559⟩,⟨Z786,(R u95 Z1487 95),Z2604,Z3864⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3989,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),(R u34 Z1810 34),Z2904⟩,⟨⟨(R u1 Z423 1),Z4085,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,Z2042,(R u110 Z3222 110)⟩,⟨Z646,(R u95 Z1372 95),Z2262,Z3619⟩,⟨Z812,Z1530,Z2654,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1594 95) 127),(R Z2697 u114 114)⟩,⟨⟨Z315,Z4020,Z315,Z315⟩,Z1069,(R u109 Z1892 109),Z2992⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,Z1239,(R u107 Z2094 107),Z3439⟩,⟨Z711,Z1423,(R u110 Z2367 110),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,Z926,(R u95 Z1640 95),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z347,Z4044,Z347,Z347⟩,(R u82 Z1109 82),(R u110 (R u98 Z1948 98) 110),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u107 Z557 107),Z4161,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u18 Z1293 18),(R u110 (R u98 Z2161 98) 110),Z3498⟩,⟨(R u95 Z764 95),(R u61 Z1454 61),(R (R Z2486 u111 111) u128 128),Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3977,(R Z191 u66 66),(R Z191 u66 66)⟩,Z967,Z1778,(R Z2804 u114 114)⟩,⟨⟨Z398,Z4064,Z398,Z398⟩,(R u95 Z1166 95),Z2014,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z612,(R u82 Z1332 82),Z2241,Z3577⟩,⟨Z790,Z1502,(R (R Z2620 u55 55) u59 59),Z3871⟩⟩,⟨⟨⟨Z244,Z4000,Z244,Z244⟩,(R u82 Z1010 82),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2046,Z3318⟩,⟨Z652,(R Z1391 u123 123),Z2269,Z3639⟩,⟨Z816,Z1535,Z2665,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3939,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z891 18),(R u127 (R u95 Z1599 95) 127),(R u61 Z2708 61)⟩,⟨⟨Z320,Z4028,Z320,Z320⟩,Z1076,(R Z1901 u97 97),Z2998⟩,⟨⟨Z539,Z4145,Z539,Z539⟩,Z1265,(R u109 (R u107 Z2103 107) 109),Z3460⟩,⟨Z718,Z1429,(R u110 Z2371 110),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3961,(R u65 Z130 65),(R u65 Z130 65)⟩,Z938,(R u34 (R u1 Z1669 1) 34),Z2768⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),Z3111⟩,⟨⟨Z572,Z4165,Z572,Z572⟩,(R u18 Z1302 18),(R u107 Z2211 107),Z3524⟩,⟨Z778,(R u61 Z1466 61),(R (R Z2537 u97 97) u114 114),Z3831⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3981,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z972 18),Z1782,Z2878⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,Z1184,Z2021,Z3177⟩,⟨Z616,Z1349,(R u107 Z2253 107),Z3589⟩,⟨Z794,Z1512,(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨Z281,Z4008,Z281,Z281⟩,Z1023,(R u98 Z1837 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z452 65),Z4105,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2053,Z3325⟩,⟨(R u109 Z659 109),Z1398,(R u110 (R u109 Z2311 109) 110),Z3651⟩,⟨Z820,Z1540,Z2678,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R u1 Z9 1),(R u1 Z9 1)⟩,Z826,Z1548,Z2690⟩,⟨⟨Z293,Z4013,Z293,Z293⟩,Z1048,Z1850,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,Z4111,Z498,Z498⟩,Z1229,Z2058,Z3337⟩,⟨Z671,Z1403,(R u110 (R u109 Z2358 109) 110),Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z906 82),(R (R Z1629 u31 31) u64 64),Z2733⟩,⟨⟨Z333,Z4033,Z333,Z333⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R Z3012 u114 114)⟩,⟨⟨(R u107 Z545 107),Z4154,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1277,(R u98 Z2145 98),Z3467⟩,⟨(R (R Z748 u31 31) u47 47),Z1437,Z2453,Z3791⟩⟩,⟨⟨⟨Z174,Z3966,Z174,Z174⟩,Z960,(R u98 Z1739 98),Z2787⟩,⟨⟨Z384,Z4056,Z384,Z384⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨Z594,(R u82 Z1319 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3542⟩,⟨Z783,Z1478,(R u34 (R u18 Z2560 18) 34),Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R Z1795 u97 97),Z2897⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1191,Z2039,(R (R Z3203 u46 46) u64 64)⟩,⟨Z621,(R u95 Z1368 95),(R u107 Z2258 107),Z3616⟩,⟨Z805,Z1525,Z2647,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1588 95) 127),(R Z2694 u114 114)⟩,⟨⟨Z309,Z4017,Z309,Z309⟩,Z1059,(R u109 Z1880 109),Z2968⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,Z1233,Z2063,Z3395⟩,⟨Z702,Z1412,(R u110 (R u109 Z2363 109) 110),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,(R u95 Z1634 95),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z342,Z4038,Z342,Z342⟩,(R u82 Z1103 82),(R u110 (R u98 Z1942 98) 110),Z3071⟩,⟨⟨(R u107 Z551 107),Z4158,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1287,(R u110 (R u98 Z2154 98) 110),Z3493⟩,⟨(R u95 Z756 95),Z1441,(R (R Z2460 u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,Z964,(R Z1768 u43 43),Z2795⟩,⟨⟨Z389,Z4061,Z389,Z389⟩,(R u95 Z1157 95),(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z607,(R u82 Z1328 82),Z2236,Z3560⟩,⟨Z787,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3991,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2043,(R u110 Z3223 110)⟩,⟨(R u109 Z648 109),(R u95 Z1379 95),Z2265,Z3620⟩,⟨Z813,Z1532,Z2655,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3936,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1595 95) 127),(R Z2699 u114 114)⟩,⟨⟨Z316,Z4022,Z316,Z316⟩,Z1070,(R u109 Z1893 109),Z2994⟩,⟨⟨Z520,Z4140,Z520,Z520⟩,Z1247,(R u109 Z2096 109),Z3445⟩,⟨Z714,Z1424,(R u110 Z2368 110),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,(R Z1658 u128 128),Z2753⟩,⟨⟨Z350,Z4045,Z350,Z350⟩,(R u82 Z1113 82),(R u110 (R u98 Z1949 98) 110),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u107 Z558 107),Z4162,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u18 Z1296 18),(R u107 Z2198 107),Z3500⟩,⟨(R u95 Z767 95),(R u61 Z1456 61),Z2488,Z3828⟩⟩,⟨⟨⟨Z194,Z3978,Z194,Z194⟩,Z969,Z1779,(R Z2805 u114 114)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,(R u95 Z1169 95),Z2016,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z613,(R u82 Z1334 82),Z2242,Z3578⟩,⟨Z791,Z1503,Z2623,Z3872⟩⟩,⟨⟨⟨Z262,Z4005,Z262,Z262⟩,(R u82 Z1011 82),(R u98 Z1828 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4097,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2047,Z3319⟩,⟨(R u109 Z653 109),Z1394,Z2275,Z3641⟩,⟨Z817,Z1536,Z2670,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),(R u95 Z1600 95),(R u61 Z2709 61)⟩,⟨⟨Z328,Z4029,Z328,Z328⟩,(R u18 Z1077 18),Z1905,Z3001⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,Z1267,(R u107 Z2106 107),Z3462⟩,⟨Z724,Z1430,(R u110 Z2374 110),Z3774⟩⟩,⟨⟨⟨Z139,Z3962,Z139,Z139⟩,Z940,(R u34 Z1723 34),Z2778⟩,⟨⟨Z362,Z4049,Z362,Z362⟩,(R u82 Z1121 82),(R (R Z1983 u47 47) u55 55),Z3112⟩,⟨⟨Z586,Z4166,Z586,Z586⟩,(R u18 Z1303 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3525⟩,⟨Z779,(R u61 Z1467 61),(R (R Z2538 u97 97) u114 114),Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z981 18),(R u107 Z1789 107),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,Z1186,Z2025,(R u61 Z3182 61)⟩,⟨Z617,(R (R Z1363 u31 31) u59 59),(R u107 Z2254 107),Z3601⟩,⟨Z795,Z1513,(R Z2643 u119 119),Z3895⟩⟩,⟨⟨⟨Z282,Z4009,Z282,Z282⟩,Z1027,(R u98 Z1838 98),(R u61 Z2930 61)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,Z1225,Z2054,Z3327⟩,⟨(R u109 Z660 109),Z1399,(R u109 Z2320 109),Z3661⟩,⟨Z821,Z1541,Z2679,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3924,(R u1 Z12 1),(R u1 Z12 1)⟩,Z827,Z1551,Z2691⟩,⟨⟨(R Z298 u66 66),Z4014,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1053,Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z509 u66 66),Z4112,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1230,Z2059,Z3339⟩,⟨Z677,Z1404,(R u110 (R u109 Z2359 109) 110),Z3686⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z907 82),(R (R Z1630 u31 31) u64 64),Z2736⟩,⟨⟨Z335,Z4034,Z335,Z335⟩,(R u18 Z1088 18),(R u110 (R u98 Z1936 98) 110),(R Z3015 u114 114)⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,Z1280,(R u110 (R u98 Z2148 98) 110),Z3488⟩,⟨(R (R Z749 u31 31) u47 47),Z1438,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3792⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,Z961,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788⟩,⟨⟨Z385,Z4057,Z385,Z385⟩,(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),(R Z3121 u123 123)⟩,⟨Z597,(R u82 Z1322 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3543⟩,⟨Z784,(R u95 Z1484 95),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),Z1799,Z2898⟩,⟨⟨(R u1 Z417 1),Z4078,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,Z2040,(R u110 Z3220 110)⟩,⟨(R Z643 u45 45),Z1369,(R u107 Z2259 107),Z3617⟩,⟨Z808,Z1528,Z2652,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1589 95) 127),(R Z2695 u114 114)⟩,⟨⟨Z310,Z4018,Z310,Z310⟩,Z1064,Z1881,Z2969⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,Z1235,(R u109 (R u107 Z2091 107) 109),Z3399⟩,⟨Z703,Z1413,(R u110 (R u109 Z2364 109) 110),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R u95 Z1637 95),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z344,Z4041,Z344,Z344⟩,(R u82 Z1107 82),(R u98 Z1943 98),Z3087⟩,⟨⟨(R u107 Z554 107),Z4159,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1288,(R u98 Z2157 98),Z3495⟩,⟨(R u95 Z758 95),Z1442,(R (R Z2461 u46 46) u64 64),Z3817⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3975,(R Z188 u66 66),(R Z188 u66 66)⟩,Z965,(R Z1770 u43 43),Z2799⟩,⟨⟨Z391,Z4062,Z391,Z391⟩,Z1158,Z2011,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z608,(R u82 Z1329 82),Z2239,Z3572⟩,⟨Z788,Z1500,(R (R Z2616 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3993,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1210,Z2044,(R (R Z3225 u125 125) u128 128)⟩,⟨Z650,Z1381,Z2266,Z3632⟩,⟨Z814,Z1533,Z2656,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3937,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1597 95) 127),Z2700⟩,⟨⟨Z317,Z4025,Z317,Z317⟩,Z1072,Z1894,Z2995⟩,⟨⟨Z524,Z4141,Z524,Z524⟩,Z1248,Z2100,Z3452⟩,⟨(R u110 Z715 110),Z1426,(R u110 Z2369 110),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,Z935,(R u34 (R u1 Z1663 1) 34),Z2755⟩,⟨⟨Z351,Z4046,Z351,Z351⟩,(R u82 Z1114 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z559,Z4163,Z559,Z559⟩,(R u18 Z1297 18),(R u107 Z2200 107),Z3517⟩,⟨(R Z772 u111 111),(R u61 Z1457 61),Z2513,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3979,(R u1 Z195 1),(R u1 Z195 1)⟩,Z970,(R u107 Z1780 107),Z2859⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,(R Z1178 u119 119),Z2019,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z614,Z1337,(R u107 Z2250 107),Z3579⟩,⟨Z792,Z1504,Z2636,Z3874⟩⟩,⟨⟨⟨Z275,Z4006,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1829 98),Z2912⟩,⟨⟨(R u65 Z449 65),Z4099,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2051,Z3321⟩,⟨(R u109 Z654 109),Z1395,(R u110 (R u109 Z2307 109) 110),Z3644⟩,⟨Z818,Z1538,Z2671,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3942,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z901 82),Z1606,(R u61 Z2718 61)⟩,⟨⟨Z330,Z4030,Z330,Z330⟩,(R u18 Z1081 18),(R u34 Z1912 34),Z3003⟩,⟨⟨(R u107 Z542 107),Z4149,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1268,(R u109 Z2109 109),Z3463⟩,⟨Z729,Z1432,(R u110 Z2375 110),Z3784⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3963,(R Z164 u2 2),(R Z164 u2 2)⟩,Z941,(R u34 (R Z1729 u2 2) 34),Z2781⟩,⟨⟨Z374,Z4050,Z374,Z374⟩,Z1126,(R (R Z1984 u47 47) u55 55),Z3113⟩,⟨⟨Z588,Z4167,Z588,Z588⟩,(R u18 Z1305 18),(R (R u107 Z2218 107) u111 111),Z3536⟩,⟨Z780,(R Z1468 u31 31),(R (R Z2539 u97 97) u114 114),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z982 18),(R u107 Z1790 107),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,Z1187,Z2026,(R u61 Z3184 61)⟩,⟨Z618,(R (R Z1364 u31 31) u59 59),(R u107 Z2255 107),Z3613⟩,⟨Z796,Z1514,(R Z2644 u123 123),Z3896⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,Z1038,(R u98 Z1839 98),Z2958⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,Z1226,Z2055,Z3328⟩,⟨(R u109 Z663 109),Z1400,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3670⟩,⟨Z822,Z1542,Z2680,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3925,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1583 95) 127),Z2692⟩,⟨⟨Z300,Z4015,Z300,Z300⟩,Z1057,Z1856,Z2965⟩,⟨⟨(R Z510 u66 66),Z4113,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1231,Z2061,Z3351⟩,⟨(R Z694 u46 46),Z1406,(R u110 (R u109 Z2361 109) 110),Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),(R (R Z1631 u31 31) u64 64),Z2745⟩,⟨⟨Z336,Z4035,Z336,Z336⟩,(R u18 Z1089 18),(R u98 Z1937 98),(R Z3016 u114 114)⟩,⟨⟨(R u107 Z547 107),Z4156,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1282,(R u98 Z2151 98),Z3489⟩,⟨(R (R Z750 u31 31) u47 47),Z1439,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,Z962,Z1746,Z2793⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨Z599,(R u82 Z1323 82),Z2223,Z3553⟩,⟨Z785,(R u95 Z1485 95),Z2594,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),(R u34 Z1802 34),Z2901⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,Z2041,Z3221⟩,⟨Z645,Z1370,Z2261,Z3618⟩,⟨Z810,Z1529,Z2653,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1592 95) 127),(R Z2696 u114 114)⟩,⟨⟨Z314,Z4019,Z314,Z314⟩,Z1065,(R u109 Z1886 109),Z2990⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,Z1236,(R u107 Z2093 107),Z3434⟩,⟨(R u110 Z706 110),Z1415,(R u110 (R u109 Z2365 109) 110),Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,(R u95 Z1638 95),(R Z2751 u125 125)⟩,⟨⟨Z345,Z4042,Z345,Z345⟩,(R u82 Z1108 82),(R u98 Z1944 98),Z3091⟩,⟨⟨(R u107 Z556 107),Z4160,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u18 Z1290 18),(R u110 (R u98 Z2160 98) 110),Z3496⟩,⟨(R u95 Z762 95),Z1447,(R u110 Z2476 110),Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3976,(R Z190 u66 66),(R Z190 u66 66)⟩,Z966,(R u107 Z1777 107),(R Z2802 u114 114)⟩,⟨⟨Z395,Z4063,Z395,Z395⟩,(R u95 Z1160 95),Z2013,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z611,(R u82 Z1331 82),Z2240,Z3575⟩,⟨Z789,Z1501,(R (R Z2619 u55 55) u59 59),Z3869⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,Z2045,Z3317⟩,⟨(R u109 Z651 109),(R u95 Z1384 95),Z2267,Z3633⟩,⟨Z815,Z1534,Z2664,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z890 18),(R u127 (R u95 Z1598 95) 127),(R u61 Z2705 61)⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,Z1074,(R u109 Z1898 109),Z2997⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,Z1260,(R u109 (R u107 Z2102 107) 109),Z3458⟩,⟨(R u110 Z716 110),Z1428,(R u110 Z2370 110),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R u34 (R u1 Z1666 1) 34),Z2767⟩,⟨⟨Z352,Z4047,Z352,Z352⟩,(R u82 Z1115 82),(R (R Z1979 u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,(R u18 Z1299 18),(R u107 Z2205 107),Z3521⟩,⟨Z777,(R u61 Z1465 61),Z2525,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u107 Z1781 107),Z2871⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,Z1182,Z2020,(R u61 (R Z3149 u45 45) 61)⟩,⟨Z615,Z1341,(R u107 Z2252 107),Z3582⟩,⟨Z793,Z1510,(R (R Z2641 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z276,Z4007,Z276,Z276⟩,Z1021,(R u98 Z1836 98),(R u61 Z2917 61)⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2052,Z3324⟩,⟨(R u109 Z657 109),Z1397,(R u110 (R u109 Z2309 109) 110),Z3649⟩,⟨Z819,Z1539,Z2673,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z902 82),Z1617,(R u61 Z2720 61)⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,(R u18 Z1082 18),(R u34 Z1917 34),Z3004⟩,⟨⟨Z543,Z4151,Z543,Z543⟩,Z1271,Z2117,Z3464⟩,⟨(R Z745 u31 31),Z1433,(R u110 Z2381 110),Z3787⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3964,(R Z165 u2 2),(R Z165 u2 2)⟩,Z950,(R u98 Z1735 98),Z2782⟩,⟨⟨Z377,Z4051,Z377,Z377⟩,Z1129,Z1988,(R (R Z3118 u123 123) u128 128)⟩,⟨Z590,(R u18 Z1306 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3539⟩,⟨Z781,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),Z1791,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1189,Z2028,(R u61 Z3186 61)⟩,⟨Z619,(R (R Z1366 u31 31) u59 59),(R u107 Z2256 107),Z3614⟩,⟨Z797,Z1515,(R (R Z2645 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,Z1039,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z489,Z4109,Z489,Z489⟩,Z1227,Z2056,Z3333⟩,⟨(R u109 Z664 109),Z1401,(R u110 (R u109 Z2356 109) 110),Z3680⟩,⟨Z823,Z1545,Z2681,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
