import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 286727) (lf 4094107701) (lf 53332287348821) (lf 8657838145)) (node (lf 10268893319) (lf 35738222026781) (lf 4722803383716721328160) (lf 102264782405656)) (node (lf 18144022437905) (lf 47834058006599) (lf 132507057627309) (lf 1335402)) (node (lf 12416589993) (lf 113813011087502) (lf 8121147479) (lf 133054732320846))) (node (node (lf 110511187435657) (lf 12416508055) (lf 136903762026649) (lf 3350935)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 1892455) (lf 86871887822876)) (node (lf 88521357631633) (lf 8486466154191170060422) (lf 4722875450107926216752) (lf 126456320278586)) (node (lf 12684992683) (lf 114912858284177) (lf 136905641238745) (lf 126458467762266))) (node (node (lf 13892722831) (lf 12416622745) (lf 53332555817045) (lf 3342697)) (node (lf 119857371906203) (lf 4722659250934043246624) (lf 66527500755017) (lf 10940039198)) (node (lf 1400995) (lf 1663051) (lf 531488535422451794) (lf 131954281152576)) (node (lf 35737416605713) (lf 981902380739748034) (lf 2072701) (lf 868453))) (node (node (lf 7674638256168252833928) (lf 33539064487979) (lf 1135028616360984732) (lf 13087408144)) (node (lf 1302559) (lf 1630403) (lf 9150634525732254580904) (lf 12885426211)) (node (lf 1368103) (lf 14027432077) (lf 68727597867093) (lf 1597546)) (node (lf 132504104607917) (lf 16443416725) (lf 974959) (lf 16912449642)))) (node (node (node (lf 13020446854) (lf 12416622771) (lf 66526426882073) (lf 3326211)) (node (lf 118208171532423) (lf 68723570860061) (lf 63229100089443) (lf 113259898847256)) (node (lf 53328528793617) (lf 98530627489893313900199942) (lf 1135037413527748780) (lf 16643981347)) (node (lf 1400875) (lf 44535523123217) (lf 13798705064518622167126) (lf 14362083414))) (node (node (lf 95118293082253) (lf 12349489302) (lf 1794139) (lf 3260741)) (node (lf 32437673631771) (lf 9298023808194401697964) (lf 4353927053985891008550) (lf 13087506460)) (node (lf 106113677910161) (lf 7047159881) (lf 132507057856689) (lf 136351925076026)) (node (lf 15906349229) (lf 941365585509941392) (lf 136905574121688) (lf 136354072559706))) (node (node (lf 13892837519) (lf 16711688377) (lf 68725718605909) (lf 3309941)) (node (lf 3394471143134332141588) (lf 106115557105825) (lf 108807456308923179341512744) (lf 113260301500446)) (node (lf 434217) (lf 120410416455883) (lf 16443662515) (lf 13825065027)) (node (lf 62126769446929) (lf 7852433491) (lf 576529479565541436) (lf 16643981413))) (node (node (lf 29138736029715) (lf 279256166205571098) (lf 6510338079) (lf 9664462864)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 495455339820105770) (lf 1597603)) (node (lf 15503532199) (lf 1695823) (lf 112434676557187076642734132) (lf 16241942642)) (node (lf 132503030800529) (lf 4353854988144777773078) (lf 909375) (lf 136355683172466)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 53332287234073) (lf 3227941)) (node (lf 1253401) (lf 106115557187757) (lf 827491) (lf 10201374744)) (node (lf 35736342732817) (lf 127008023060679) (lf 7449960551) (lf 105565599039546)) (node (lf 102266125508770) (lf 62128917192781) (lf 66528440295513) (lf 14362165334))) (node (node (lf 1171471) (lf 1515577) (lf 423388948615217178) (lf 3211591)) (node (lf 50029859659795) (lf 4228341791) (lf 1044962122311188646) (lf 10469769244)) (node (lf 725166411895472272) (lf 13490512009) (lf 132506990739632) (lf 113262583201856)) (node (lf 11879637135) (lf 63228026216531) (lf 136904768684216) (lf 15435874400))) (node (node (lf 114908697059465) (lf 106115288703129) (lf 68725987057741) (lf 3187075)) (node (lf 121508719730843) (lf 106115490054304) (lf 132506789404841) (lf 15369224222)) (node (lf 1482915) (lf 6241787981) (lf 16309182643) (lf 14630469699)) (node (lf 16174686381) (lf 14832804051) (lf 16980549821) (lf 15435907174))) (node (node (lf 116560313385109) (lf 102816351084699) (lf 6376054863) (lf 131951059927056)) (node (lf 87971601793166) (lf 1679561) (lf 68727060930667) (lf 14630469667)) (node (lf 1892519) (lf 4058707078566841499662) (lf 139104933028053) (lf 16913031292)) (node (lf 63225878437907) (lf 119311441748119) (lf 8658067569) (lf 63225878437907)))) (node (node (node (lf 13355901063) (lf 16443220149) (lf 119311441764505) (lf 3162407)) (node (lf 119309428072601) (lf 103916399599773) (lf 1876195) (lf 131951596797976)) (node (lf 53328528744465) (lf 127007486173319) (lf 62129856716849) (lf 119859250413626)) (node (lf 3288702989) (lf 62128917192721) (lf 4722911483303528562776) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 66524816023593) (lf 14698569883) (lf 3318163)) (node (lf 120407194837147) (lf 35737953509409) (lf 1908841) (lf 131951865233436)) (node (lf 319523) (lf 15638143177) (lf 1990771) (lf 12885729344)) (node (lf 11812552846) (lf 133605092925651) (lf 1990875) (lf 16643981408))) (node (node (lf 7674566190327676371080) (lf 136902151184553) (lf 139103053652125) (lf 86871082516496)) (node (lf 8117288054694580748428) (lf 581699) (lf 136905372803241) (lf 133051511095326)) (node (lf 1482925) (lf 14832738507) (lf 68727597867123) (lf 1876163)) (node (lf 12953460881) (lf 16443449557) (lf 1056887) (lf 138553901154406))) (node (node (lf 47830836387863) (lf 846779546229620890) (lf 53332287299617) (lf 85772107743256)) (node (lf 18144022470681) (lf 1876173) (lf 110016824868412175078228012) (lf 1876131)) (node (lf 7046897705) (lf 114912858267791) (lf 9150688575524852891828) (lf 15369617486)) (node (lf 16308986035) (lf 118761685926038) (lf 8658034785) (lf 16308986035))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825639445) (lf 53332287348809) (lf 3162371)) (node (lf 118207768879239) (lf 68723839311931) (lf 4722803383716452892704) (lf 105563317338136)) (node (lf 35736342749209) (lf 56630151028807) (lf 139104127393965) (lf 16107462768)) (node (lf 15637815465) (lf 1712209) (lf 7986896999) (lf 136353267253326))) (node (node (lf 900803498022609030) (lf 12013854871) (lf 136903761928345) (lf 3178821)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 4353927054535982596166) (lf 10940022812)) (node (lf 106113677910173) (lf 1646665) (lf 4722875450107926020144) (lf 12483117114)) (node (lf 15906218155) (lf 132505178595473) (lf 136905641238713) (lf 14630600794))) (node (node (lf 10671480967) (lf 16711622837) (lf 53332555817037) (lf 3178861)) (node (lf 119859250954395) (lf 4722659249834531618848) (lf 66527500754985) (lf 102265185058846)) (node (lf 1466531) (lf 58829979639883) (lf 531488535422451762) (lf 133053792796736)) (node (lf 62126769446957) (lf 1089990970819895490) (lf 68727329366109) (lf 1876074))) (node (node (lf 5570453523) (lf 34638576115755) (lf 6510338139) (lf 113259361976336)) (node (lf 17044242358287) (lf 1663171) (lf 9150666052578913616040) (lf 12886237248)) (node (lf 1324080283297005574) (lf 15906611405) (lf 68727597867061) (lf 16107044931)) (node (lf 132503030833297) (lf 1761367) (lf 974943) (lf 133057014022256)))) (node (node (node (lf 4765048839) (lf 12685058227) (lf 66526963769429) (lf 3350935)) (node (lf 14429708439) (lf 68723839311925) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 53330676293663) (lf 98531217821732469624815622) (lf 7584211051) (lf 16644333688)) (node (lf 58827831877675) (lf 62128917192783) (lf 2039929) (lf 14362124374))) (node (node (lf 112710479126669) (lf 101167016493206) (lf 51133398278219) (lf 3293509)) (node (lf 50029859676187) (lf 9298010295745849426076) (lf 128108608413863) (lf 113260167282716)) (node (lf 106113677893785) (lf 14027399367) (lf 132507057660081) (lf 138550948364346)) (node (lf 8707709976289488486540) (lf 1080978823225868432) (lf 136905574121656) (lf 138553095848026))) (node (node (lf 927828394321764486) (lf 12416524441) (lf 68725718605901) (lf 3342709)) (node (lf 3394471143134332141580) (lf 106115288670369) (lf 108807751456828358694338600) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 119860459299010) (lf 134706483716307) (lf 13826023502)) (node (lf 11216124826914660876304) (lf 5973385237) (lf 576529479028670524) (lf 16644874360))) (node (node (lf 99516339658901) (lf 103916399648939) (lf 6376087639) (lf 15369109520)) (node (lf 88521357582479) (lf 1646787) (lf 495455339819909162) (lf 13825761358)) (node (lf 11342766215) (lf 61028331806795) (lf 139104933028083) (lf 16643981379)) (node (lf 132504104607889) (lf 4353854988144777674774) (lf 778303) (lf 138554706460786)))) (node (node (node (lf 11208351879) (lf 12416622741) (lf 66526963769369) (lf 3260709)) (node (lf 88520954929301) (lf 106115557187741) (lf 860261) (lf 15369175064)) (node (lf 53328528777233) (lf 118210990497927) (lf 7449960527) (lf 13087752250)) (node (lf 1417261) (lf 62127843418129) (lf 66528306077753) (lf 131955757547606))) (node (node (lf 43432789811215) (lf 35737953542169) (lf 423388398255423514) (lf 3244363)) (node (lf 32437673615371) (lf 1581121) (lf 1044962122311188646) (lf 15369207836)) (node (lf 864779649745617040) (lf 14564335817) (lf 132506990543024) (lf 117660629778496)) (node (lf 11476983951) (lf 63228026183699) (lf 2072819) (lf 868448))) (node (node (lf 114909770817679) (lf 136902151184565) (lf 68725987057693) (lf 3219847)) (node (lf 103914386137229) (lf 106115489988768) (lf 136904835915977) (lf 126454441230366)) (node (lf 1417385) (lf 5436448781) (lf 133605898215603) (lf 14631329882)) (node (lf 12953460905) (lf 16443416787) (lf 16980484317) (lf 131956831289446))) (node (node (lf 116560313417877) (lf 12550824107) (lf 6376054815) (lf 133050571571216)) (node (lf 87971601760398) (lf 1745097) (lf 62129722712141) (lf 14631067738)) (node (lf 15503515783) (lf 4058707078566841466894) (lf 139104933028021) (lf 117661569302606)) (node (lf 11289920812058490978322) (lf 119311441649815) (lf 8658067553) (lf 11289920812058490978322)))) (node (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 136903762043081) (lf 3211569)) (node (lf 6789122479188201341064) (lf 106115557138589) (lf 1908965) (lf 133051108442136)) (node (lf 53330676293657) (lf 127008023044231) (lf 62129722695761) (lf 12483035194)) (node (lf 7315267629) (lf 132505178595533) (lf 4722911483303528562744) (lf 14630518874))) (node (node (lf 9731956871) (lf 66524816023577) (lf 14698504347) (lf 3162467)) (node (lf 120409073885339) (lf 4722659250934311747632) (lf 66528037642343) (lf 133051376877596)) (node (lf 417827) (lf 14564270217) (lf 64329148424243) (lf 15369502784)) (node (lf 11812520078) (lf 133605361361107) (lf 1990843) (lf 16912449632))) (node (node (lf 7674638247921714299016) (lf 136901614182553) (lf 1135028616763703500) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 614467) (lf 9150666052579048063176) (lf 136350046027806)) (node (lf 1876141) (lf 15906480331) (lf 66528306159701) (lf 15435874371)) (node (lf 16174817457) (lf 14564368533) (lf 1056879) (lf 16107044970))) (node (node (lf 87421443301511) (lf 1548349) (lf 4722803383716721393744) (lf 86871619387416)) (node (lf 18144022470673) (lf 1876181) (lf 110016824881924623227781164) (lf 15435874339)) (node (lf 11879653543) (lf 114363102478534) (lf 9298262528114529304756) (lf 126457662455886)) (node (lf 1089973376486105250) (lf 118761685827734) (lf 8658034753) (lf 1089973376486105250))))) (node (node (node (node (lf 1335431) (lf 7852204085) (lf 66526963769431) (lf 3187075)) (node (lf 14429659287) (lf 68723570860085) (lf 4722803382616941264928) (lf 10201096216)) (node (lf 53328528793625) (lf 56630687948871) (lf 1135039063399366860) (lf 16241279011)) (node (lf 15637881001) (lf 53331750412365) (lf 7986896983) (lf 138552290541646))) (node (node (lf 900812294115631238) (lf 101167016493206) (lf 977398781112287384) (lf 3195205)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 4353927054535982596134) (lf 102265050841116)) (node (lf 88521357598865) (lf 5973352521) (lf 4722875450107657584688) (lf 131953878499386)) (node (lf 12685025453) (lf 132505178579089) (lf 136905641107641) (lf 131956025983066))) (node (node (lf 113810124955783) (lf 12953526441) (lf 68725987057755) (lf 3244397)) (node (lf 119859250970779) (lf 106115557171377) (lf 66528037642313) (lf 105563719991326)) (node (lf 1859747) (lf 58829979607051) (lf 531487984525656114) (lf 136352327729216)) (node (lf 35737416572945) (lf 1089990970954113218) (lf 576529479565672540) (lf 16108003440))) (node (node (lf 3025491222364862709779) (lf 279256166205636650) (lf 6510338135) (lf 117657408552976)) (node (lf 34636696870935) (lf 1728707) (lf 59930564976683) (lf 1597475)) (node (lf 1384615) (lf 14832738445) (lf 112434528969722038816768052) (lf 16107724912)) (node (lf 106114751733905) (lf 65426915254355) (lf 974911) (lf 136355548954736)))) (node (node (node (lf 9597689991) (lf 12148170901) (lf 53332287332377) (lf 3178789)) (node (lf 14429642887) (lf 68723839311901) (lf 1035953273856082082) (lf 119856968712216)) (node (lf 35736342732825) (lf 118211393167559) (lf 7584211047) (lf 16912449571)) (node (lf 58827831861259) (lf 53331750412305) (lf 66528440393833) (lf 15369683030))) (node (node (lf 112711552966797) (lf 12349390998) (lf 423388948615282762) (lf 3342661)) (node (lf 50031738724379) (lf 4362592315) (lf 127558852821190) (lf 117658213859356)) (node (lf 106113677893777) (lf 14564270279) (lf 132506789224625) (lf 12885450816)) (node (lf 11879669927) (lf 1728595) (lf 136905573990584) (lf 827488))) (node (node (lf 88520417992845) (lf 16711622825) (lf 68725718605853) (lf 3252619)) (node (lf 121506840682651) (lf 869298094524989600) (lf 136905372803303) (lf 119857371365406)) (node (lf 1384611) (lf 1679437) (lf 134706483585203) (lf 14362001475)) (node (lf 12953460909) (lf 7852499029) (lf 16980549869) (lf 16912449637))) (node (node (lf 117108525703317) (lf 12685107379) (lf 6376087631) (lf 126453501706256)) (node (lf 720663361889681550) (lf 1679555) (lf 495454789460115498) (lf 14362001443)) (node (lf 15503532199) (lf 4058707078566841499718) (lf 136905641320661) (lf 16644595832)) (node (lf 1466419) (lf 4353854987594686316566) (lf 576525630872207422) (lf 138555109113976)))) (node (node (node (lf 13355835527) (lf 16443187381) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 88520954929289) (lf 139101174472891) (lf 893029) (lf 126454038577176)) (node (lf 53330676293661) (lf 127008023109831) (lf 7449927759) (lf 113262180548666)) (node (lf 7315234859) (lf 62128917192777) (lf 66528305946681) (lf 133055269191766))) (node (node (lf 43432789794827) (lf 66524816023605) (lf 14698569931) (lf 3162451)) (node (lf 50031738740763) (lf 35738356260921) (lf 127558852591782) (lf 126454307012636)) (node (lf 864779649611399312) (lf 15638077641) (lf 132506722107568) (lf 119859653066816)) (node (lf 96768433111182) (lf 102158438002440724053245970) (lf 2072795) (lf 16107044960))) (node (node (lf 97316510998665) (lf 136901614280857) (lf 121510733389981) (lf 83572547584016)) (node (lf 121508719730837) (lf 106115221553312) (lf 136904835915945) (lf 10604068894)) (node (lf 1482921) (lf 7315628109) (lf 1099011914909499570) (lf 786499)) (node (lf 11879653521) (lf 14295916693) (lf 16980484285) (lf 133056342933606))) (node (node (lf 1237015) (lf 12550824091) (lf 6375989279) (lf 136349106503696)) (node (lf 87421510402190) (lf 1876169) (lf 68727060930637) (lf 786467)) (node (lf 15503515783) (lf 4058707078016750108686) (lf 136905641074869) (lf 119860592590926)) (node (lf 12550840499) (lf 118211661586583) (lf 8658067521) (lf 12550840499)))) (node (node (node (lf 84122371432583) (lf 12416606375) (lf 119311441666201) (lf 3162419)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 1941733) (lf 136349643374616)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 62129722695729) (lf 12483076154)) (node (lf 7315365933) (lf 114912858316945) (lf 4722911483303528431672) (lf 14630559834))) (node (node (lf 10671497359) (lf 11511056563710483300376) (lf 990912328639266970) (lf 3211625)) (node (lf 120409073901723) (lf 4722659250934311747616) (lf 62129454243913) (lf 136349911810076)) (node (lf 811043) (lf 15638012041) (lf 65428660183123) (lf 126456722931776)) (node (lf 11409866894) (lf 133605361377491) (lf 1794235) (lf 15435874405))) (node (node (lf 7674638256168252850316) (lf 9150449853405299277976) (lf 1135028616763703452) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 680003) (lf 9150666052579048063144) (lf 138549069316126)) (node (lf 1876149) (lf 14832771277) (lf 68727329415253) (lf 15436636262)) (node (lf 16174686353) (lf 16443482325) (lf 1056863) (lf 16241279082))) (node (node (lf 10671562903) (lf 35738222026805) (lf 3579091739248066953248) (lf 10200834072)) (node (lf 35736342749213) (lf 1026937276964864194) (lf 139104396091597) (lf 15436374118)) (node (lf 12416524455) (lf 114363102478478) (lf 8121147507) (lf 13825294414)) (node (lf 1482805) (lf 118211594469526) (lf 8657969249) (lf 1482805))))) (node (node (node (node (lf 1597575) (lf 7852236853) (lf 53332287348761) (lf 3293443)) (node (lf 10671546503) (lf 68723570860077) (lf 1859683) (lf 13087473688)) (node (lf 35736342749201) (lf 56630151012359) (lf 1135039063399366828) (lf 16241680498)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 7986798679) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 12349489318) (lf 1117012018828214424) (lf 3227973)) (node (lf 1269787) (lf 139100905906333) (lf 4353927054535982366758) (lf 105563585773596)) (node (lf 106113677910169) (lf 7047094345) (lf 132507057856721) (lf 133053390143546)) (node (lf 15906250925) (lf 132505178546321) (lf 136904835801273) (lf 133055537627226))) (node (node (lf 13892706439) (lf 12953526425) (lf 53332555816989) (lf 3285391)) (node (lf 1286173) (lf 106115557171361) (lf 66528037642281) (lf 13087522846)) (node (lf 368681) (lf 99739700883462732043010058) (lf 16443662563) (lf 138551351017536)) (node (lf 62126769446953) (lf 6241820755) (lf 576529479565672508) (lf 16242221170))) (node (node (lf 1220629) (lf 279256166205636634) (lf 6510338127) (lf 119856431841296)) (node (lf 88521357615255) (lf 1859779) (lf 495455339820105802) (lf 1335363)) (node (lf 11342766215) (lf 15906480269) (lf 112434676543674628493180980) (lf 16241279043)) (node (lf 132504104607913) (lf 4353854988144777773126) (lf 909407) (lf 138554572243056)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 66526963769417) (lf 3195173)) (node (lf 963857191877664902) (lf 106115557187765) (lf 1089996469384528034) (lf 10201333784)) (node (lf 53328528777241) (lf 127007486189767) (lf 7584211023) (lf 16912769148)) (node (lf 12550774955) (lf 62127843434513) (lf 66528440393785) (lf 126458199326806))) (node (node (lf 112160656195725) (lf 11946737814) (lf 423388948615282714) (lf 3162439)) (node (lf 32437673615379) (lf 4362592287) (lf 127558852821158) (lf 119857237147676)) (node (lf 106113677861009) (lf 15638012103) (lf 132506990739664) (lf 13087801408)) (node (lf 11879669903) (lf 50033618231379) (lf 1121530463204868280) (lf 1876064))) (node (node (lf 114908697059469) (lf 16711622809) (lf 68725987057749) (lf 3342711)) (node (lf 103914386186389) (lf 106115490054320) (lf 132506789404873) (lf 10603986974)) (node (lf 1417379) (lf 6241755211) (lf 16309313715) (lf 14362894422)) (node (lf 11879686289) (lf 14564368595) (lf 16980549853) (lf 16913309820))) (node (node (lf 116558702772373) (lf 12685107371) (lf 6376087583) (lf 9664544784)) (node (lf 87971601793174) (lf 1745091) (lf 1941613) (lf 14362632278)) (node (lf 1368199) (lf 3468348217263261270030) (lf 136905641320629) (lf 16912449603)) (node (lf 63225878454323) (lf 119311441748167) (lf 8658067577) (lf 63225878454323)))) (node (node (node (lf 11208417415) (lf 12685058197) (lf 136903762043093) (lf 3326245)) (node (lf 119307817394327) (lf 103916399665309) (lf 958565) (lf 10201415704)) (node (lf 35736342700049) (lf 118211393151111) (lf 1974385) (lf 117660227125306)) (node (lf 4094042157) (lf 53331750363153) (lf 66527500640313) (lf 136353804124246))) (node (node (lf 43432789794823) (lf 35737953443865) (lf 120410684874907) (lf 3211609)) (node (lf 102815008792731) (lf 35738221944865) (lf 127008761233574) (lf 10469851164)) (node (lf 1335331) (lf 14027399305) (lf 1085497268139327664) (lf 12885688384)) (node (lf 11812552870) (lf 120410953392339) (lf 2072763) (lf 16241279072))) (node (node (lf 6493974569610265067656) (lf 106115288604825) (lf 139103053717661) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 1597507) (lf 136905372803273) (lf 131951999451166)) (node (lf 1876137) (lf 14027432139) (lf 2007157) (lf 1597536)) (node (lf 16174686377) (lf 14832836821) (lf 1139544861982818492) (lf 136354877866086))) (node (node (lf 17044108140563) (lf 12550758555) (lf 53332555800609) (lf 138548129792016)) (node (lf 1318945) (lf 1745101) (lf 68727060930605) (lf 1335392)) (node (lf 3825606697) (lf 114912858300559) (lf 139104664330421) (lf 13825212494)) (node (lf 16308936883) (lf 118761685926086) (lf 8658034801) (lf 16308936883)))) (node (node (node (lf 92919001391241) (lf 12416606359) (lf 136903762043033) (lf 3277113)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 2007269) (lf 138548666662936)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 4722875450107926216784) (lf 15369453626)) (node (lf 11879686315) (lf 132505178595529) (lf 4722911483302723125304) (lf 15369715802))) (node (node (lf 113810124972175) (lf 12953526453) (lf 1810525) (lf 3309929)) (node (lf 102265185861787) (lf 4722659250934311682080) (lf 62129454243881) (lf 138548935098396)) (node (lf 1368227) (lf 8560262142083443769480) (lf 65428660183091) (lf 12885770304)) (node (lf 1450033) (lf 8929206034056162730178) (lf 138554707230906) (lf 15436914790))) (node (node (lf 7674638256168252850312) (lf 1531963) (lf 1135028616763637916) (lf 105562780467216)) (node (lf 8117414157133615890572) (lf 811075) (lf 8855486620552901755048) (lf 12483584058)) (node (lf 1026919682631073954) (lf 15906513101) (lf 68727329415221) (lf 868419)) (node (lf 106114751766673) (lf 14832803989) (lf 1056831) (lf 16643981418))) (node (node (lf 118208171548823) (lf 35738222026797) (lf 4722803383716721393696) (lf 10939990040)) (node (lf 53328528793629) (lf 1630279) (lf 139104396091565) (lf 868387)) (node (lf 15637749927) (lf 114363102445710) (lf 8121147495) (lf 131955220676686)) (node (lf 3825639475) (lf 1777753) (lf 8657969217) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe2c287846706d9 0x1434287877a8fdf 0xb6416f84a28fe3 0x4e409e84a48fe7) (w 0x1fde19982fc8feb 0x1fe61c0832b06f9 0x1ee23fdc57f0945 0x1a523fec7b10976)) (q (w 0x200625d87ff8826 0x1f943da84130d31 0x1f5c3ff87b09007 0x201605a871a8fff) (w 0x166220ec41d05f9 0x120a403c4bb0afe 0x202e085880988d2 0x20363e983990cd9))) (q (q (w 0x203e36b83990cb1 0x89c408c1610949 0x205611882289027 0xdfa40bc17f09c5) (w 0xd5c3fb48198022 0xbf240ec37f1037 0x19121d0c39d0742 0xba427c86270c9a)) (q (w 0xe6408c848289f3 0x208604183fa903f 0x208e2bf85810f1d 0x209628585110fa5) (w 0x209e23184650f0d 0x208c3eb85870f2d 0x1e24235879a9047 0x20741c04827904e)))) (q (q (q (w 0x118c23486cc903b 0x1e6c23786ce9053 0x41c33448299052 0x101424141078216) (w 0x120c2cb85249057 0x194430e482d8582 0x7ce0a581f30c1a 0x138230ec08b01e9)) (q (w 0xaea417c32f0956 0xa142e348318506 0x14c2142c5ef0ac6 0xfea419c53506be) (w 0x129a41ac32b0666 0x15fc28888378976 0x20ee25d859e9073 0xaf241ec57f0bde))) (q (q (w 0x1334298483f8506 0x210e0b884ae9083 0x22422c07d01dd 0x22423c74f0dde) (w 0xafa424c70f0ee2 0xa8c36e484b855a 0x79c16a484d8d8a 0x1b3c30086c4909f)) (q (w 0x214e234848090a3 0x215638886010e35 0x1cd242bc5f50f75 0x2242cc79b0c02) (w 0x2236fc7130dbe 0x2ec379c7530de6 0x1b8c004485b8dbe 0x1d5c00446e38e5e))))) (q (q (q (q (w 0x182c316485d8dee 0xdea42fc61705d2 0x106420e4861862a 0x218e0b881b6883b) (w 0x1e22432c8530e6d 0x1dda433c46708e2 0x1be400448698092 0x99a435c2fd0df3)) (q (w 0x16043f6486d83da 0xac4362486f8f32 0x1f404d4871855a 0x7341694873848e) (w 0x5c411748758542 0x21e620f85ac90ef 0x1ee243dc17f02bd 0x57a43ec7890b02))) (q (q (w 0x1f3c387887f839a 0x220e02481b89103 0x57a440c1d31101 0xba2377c78d0dde) (w 0x1c3c0af48858c46 0xa84169470f8f9e 0x1c5c2c08728910f 0x1b2c2c086da9113)) (q (w 0x1b5c28786c89117 0x52c3058616911b 0xba4101862d0c17 0x185e2b585ac8407) (w 0x11ce23984650d9d 0x21ea43fc1d310fd 0x16b42d8849f0ade 0x49c439487b827e)))) (q (q (q (w 0x1c6c232871690e7 0x4fc0a1822e911f 0x224e05e86f29123 0x225617082e507f9) (w 0x1d0a44bc04901e9 0xb3a44cc7450afa 0x13343f3489b83b6 0xec4217489d8fb2)) (q (w 0x22862b585a8913f 0x228e3c984cd0f1d 0x22962f985ef0f71 0x229e2fb85fd0f71) (w 0x22a639b85f90e89 0x22a430085fb0f71 0x57c43f88869153 0x221e37b87af0f76))) (q (q (w 0xa84455c1e105a5 0x4fc0a18226915b 0xf7c06a8072915f 0xb8419040d5842e) (w 0x21fc105822687bf 0x1b5243fc8af02e2 0x12d2457c6d70a16 0x5c40de48b182e2)) (q (w 0x1b4c28a86c89167 0x1f541d887a0916b 0x1aec1408726916f 0x22ee36380089173) (w 0x16ec39a83b10e85 0xb9c25b48bd8b7a 0x20dc36b48bf85c2 0xabc16048c18da6)))))) (q (q (q (q (q (w 0x1b5c28688c09187 0x224400448c18da6 0x1e3a462c8951123 0x22463c7730a2a) (w 0x1b2a375c74b0dd6 0x11ce239878908d2 0x232636c84890da9 0x1edc465c4890f65)) (q (w 0x1ca466c8c908d2 0x11a43d748cf841a 0x11a436048d18da2 0x15fc46046f78dee) (w 0x2ac3cd48c18db6 0xcd427048d38d62 0x1f6a46ac5330a62 0x7ea46bc5110a1a))) (q (q (w 0x6ea46cc20f0a92 0x1e5246dc16503a6 0x1ad246ec5870b06 0x237e39086d30152) (w 0x229c3da85f90fc9 0x126c24f85aa914f 0xccc19c853491c3 0xeae1ab83aa91c7)) (q (w 0x23961bf83810666 0x1ac43dd844d0f35 0x23a62ac859c91cf 0x1672475c28d0579) (w 0x13c427448ed8812 0x23c627885c491df 0xdfa479c185067d 0x127428448f58706)))) (q (q (q (w 0x23e614485ca91ef 0x23ee3bb846d0f35 0x12a247ec5590db5 0x9ec2e448ff82c2) (w 0xcee19d80249203 0x172247ec8fd0db9 0xa481c4530512 0x1722301c6050c06)) (q (w 0x13c42e546058ab2 0x241e00c837e920b 0xb02484c19f0321 0x1224276490b837e) (w 0x79c15582ce921b 0x24460a98155121f 0x23ec23184670ee9 0x244e1cf82fc91f7))) (q (q (w 0x1dca48ac4530b89 0x1b2248bc77708ca 0x1b3a48cc46708d2 0x246648c877708ea) (w 0x149248dc2810579 0x247e25d891d8732 0x1b1a433c867122d 0x1bdc004885d08d2)) (q (w 0x245e1ec85788def 0x1b52490c1db0dad 0x6e2491c7b308d2 0x6e2492c1a1034a) (w 0x119c375492782f6 0xeb42a2492990ba 0x24b612282ce9257 0x1212497c4cf0a5d))))) (q (q (q (q (w 0x194431a44858732 0x15643c246238c46 0x24c60df81ba8c6b 0x148a499c4b90b3d) (w 0x16f4388493589e2 0x24e625d859a926f 0x24ee00b801b07f9 0xdea49ec3d705f9)) (q (w 0x114371493f861a 0x60c27040458e62 0xff24a0c52f0a66 0x243439e4943862e) (w 0x16c410a857a921b 0x15642cd49458b52 0x25260d081b4928f 0x137a4a5c4bb0a41))) (q (q (w 0x25362d485ad030a 0x147a4a7c1bf0a49 0x1241c0495189e2 0x1a1c33f800892a7) (w 0xb5410882d28cff 0x5360a6800892ab 0x14924abc1f9045d 0x217c0a549598976)) (q (w 0x256e22685ca90bf 0x1d1a246c4990919 0xc724aec5f30c02 0xbdc22f495f865a) (w 0xe64241445d88ba 0x208620e882088bf 0x25862d481850b59 0x258e158828304cd)))) (q (q (q (w 0x17b24b2c57d0bd9 0x25a623189678be6 0x25ae19a832b0969 0xaf2475c5f511d5) (w 0xd8c284496d8bf6 0x143c1c583708a13 0x25c6266853492df 0x10c24b9c12b05a1)) (q (w 0x12e429a4975816a 0x8ec160859f037e 0x14bc0d3850892ef 0xd0c27649798a6a) (w 0x14c428082fc92f7 0xe34241497d91c6 0x12ec209859e92ff 0x249e49381bc9303))) (q (q (w 0x3ca4c1c57f0bd9 0xe5428f4985824a 0xe2c28f4987897a 0x262e1c683709313) (w 0x111c23f498d8066 0x5b426884ae931f 0x264e1c384829323 0x11fa4cac41308fd)) (q (w 0x114c23f4997888a 0x18b631682e89333 0x16a23fdc4bb0ff5 0x111423d499b8a4e) (w 0x267e25d84a2933b 0xfe24d0c30506d9 0xdea4d1c3f70032 0x2d44b149a58706))))))) (q (q (q (q (q (q (w 0xdf400a837a92c7 0x26a612785ac934f 0xfda4d5c18505a9 0xc824d6c9a3063e) (w 0x8b2190c37b134e 0x11fa4d7c01b0032 0x2d421749b187fe 0x26262fe89889367)) (q (w 0x10b24dac30507cd 0x18e432449b788c6 0x26e617485670c56 0x16c24ddc38b08f5) (w 0x26f626a84af02fa 0x13544dfc16d095d 0x189e31382e89383 0x12b4257801b0639))) (q (q (w 0x271618c84b69387 0x205e2568817096d 0x16a24e3c0b504d1 0x11144db49c9899a) (w 0x272e124822c936f 0x137a4e6c4450901 0x27462d889cf82fe 0xfdc1fe8085084d)) (q (w 0x18ae31582e893a7 0x16624eac46f0bd9 0x275e25d857f0bee 0xba24ecc03306e5) (w 0xc1425146238c46 0x2776056843093b7 0x11fa4efc4f50a3d 0x10fc24049e18216)))) (q (q (q (w 0x279618a83f693c7 0x14ba4f3c2ff0fdd 0x9242d649e9899a 0x12360a2848c93d7) (w 0xf020fdc14303f5 0x127c2bc43c185ca 0x15ee24f857a8af3 0xc72247c145091d)) (q (w 0xb941e1431d85c2 0x6460a081908787 0xf121dfc2e5077d 0x126c41743c585ca) (w 0xc7e170831e905f 0x206a1a5c2e30695 0x126c26e481b85c6 0x136e24d84da89bb))) (q (q (w 0x138a26fc49b09bd 0x127428244e38936 0x141e24e85068a0b 0x2362270c49b09c1) (w 0x127c48b48d98286 0x24260a08908922f 0x13224afc2e112bd 0x125c2b344c98926)) (q (w 0x202e300880a8acf 0xd1a185c2d90615 0x124c265434785b6 0x15a624b85688997) (w 0x58a2b2c4970ac9 0x125427d41398272 0xed616e83b482c7 0x122a184c2d90611))))) (q (q (q (q (w 0x17f440f413d827a 0x13ee15688308917 0x7ca40fc5fd08bd 0x17ec403413b8276) (w 0x201e162887e83e7 0xfaa360c6c11175 0x180423f483188ca 0x22ee233848290ff)) (q (w 0x265a4f6c47512fd 0x118c21749ef88c6 0x276623a89d893e3 0x2602460c8c10da5) (w 0x17ec41649818bf2 0x12162fe8484905b 0xa303c6070005 0x18340a540038c12))) (q (q (w 0x1836307814a8c13 0x52a307c6110295 0x18540a546118c26 0x184e31282e88297) (w 0x1622174c62905d1 0x194431d45898c9e 0x1896328862e8c2b 0x183230cc6510c31)) (q (w 0x194c309460d8ca6 0x183e326860e8c27 0x1842313c64d0c4d 0x191c17446118c8e) (w 0x181e31c860685d3 0xa314c6390c55 0x4fc00440038c42 0x5460a88008827f)))) (q (q (q (w 0x220a2c1450011 0x5040044137826e 0x50e0a180088283 0x220a7c14f0011) (w 0x1bf400446218dce 0x18be38380088c57 0x2231cc7030011 0x1c2c004463b8d46)) (q (w 0x193638080088c8f 0x57a004c65b0011 0x1ba40af4005800a 0x124416f813c82bf) (w 0x193e3ac86f8827b 0x123a246c2e70919 0x5fc417448f8932 0x51617381448ca3))) (q (q (w 0x188209bc6e5026d 0x1d640af462185ae 0x18ae3ae862a82bf 0x18e2317c7690c5d) (w 0x1aa431d46398eca 0x191e3b686468c77 0x22326c7610c99 0x17d427d40098cc2)) (q (w 0x194e233896e89f7 0x27b232dc46f12e9 0x17cc4f746a38212 0x1b9e235889e8dcb) (w 0x2602374c5f313a9 0xbfc1bd46f98afe 0xfb407183748dfb 0xd0c4d040e38866)))))) (q (q (q (q (q (w 0x138429a47018a22 0x1c0e47b81a702a6 0x140a147079282 0x1d6628885ec8e17) (w 0x14ca417c3430859 0xc9442f489f86c6 0x1304261885e92df 0x130e141884a8983)) (q (w 0xdea4c0c3430865 0x69c47b49a18696 0xaf24eac52f0a6a 0xa244ad49ed8476) (w 0x27be2b689c892b7 0x14ca4f9c29f05a5 0x8ec2ce49f59216 0x27e6266897893ef))) (q (q (w 0xff240ac1ed1029 0x12242a049fb8636 0x6fc13d82d293fb 0x276e28889da93ff) (w 0x4fa500c34b0641 0x15f44744a038026 0x281e28785ec940b 0x1322504c23b1075)) (q (w 0xec44da44c98c7a 0x282e01c80f2936b 0x139a506c55913ad 0x8c41604a0f8912) (w 0x284e27885c69423 0x3ca4d5c1831355 0xd0c1b64a15810e 0x13d442f4a178a26)))) (q (q (q (w 0x253c16a44f589ee 0x16642cf82310b26 0x78414882d28b27 0x286612485b0929f) (w 0x37a50dc24712e5 0x541fe407180e2 0x139c0ca8162943b 0x288608a887e943f)) (q (w 0x283a1dac6230769 0x1fc1fc46238686 0x115c22c82fc9447 0x11662ac85c488af) (w 0x12b2512c3c307ed 0x12b2513c311099e 0xcd42984a298622 0x1fc1fd4a2b8a66))) (q (q (w 0x167c1028566945b 0x3dc24142058b32 0x28c604689fa945f 0x28ce1aa834f09cd) (w 0xaf2320c60b0c81 0x15644784a358216 0x28e600f8186946f 0x12ba51dc8cf0141)) (q (w 0x120a51ec4b7065e 0x8c415e4a3f8716 0x290e18d83fa9483 0x14da436c0a710d9) (w 0x16542e44a4589de 0x8e40e382ba948f 0x17242b1856109ea 0x35405242bb8b96))))) (q (q (q (q (w 0x133c4ea40d585a2 0x7e411344cf85e2 0x292e1a183709493 0xb52526c4530901) (w 0xe2c2404a4f83d6 0x294e18983fa94a3 0x7ea52ac249059d 0x295e117822d0412)) (q (w 0x206a52cc08702ea 0x135c17e481b879e 0x106c20b82fc94b7 0x202e1ff880a94bb) (w 0x28a252fc4d30959 0x2345214a2989a6 0x12b419689c29487 0x108c21082fc94c3))) (q (q (w 0x27241ee894494c7 0xd743fb4a65899a 0x12ac11647f787ae 0x93c04285b107f6) (w 0x15cc12185aa94cf 0xf1e1e3862c94d3 0x29ae17983351289 0x16b24f3c9e707ed)) (q (w 0x9342d84a6d8486 0x137c0aa857a94df 0x26d62c189b494e3 0x14da539c56f14d9) (w 0x1114478453783c6 0x29de14882ce94eb 0x137a37ec3410df9 0xc542564a798306)))) (q (q (q (w 0x29f61d883e694f7 0x128a53fc48f096d 0x183430d4a818912 0x20641fd41cb8396) (w 0x15c44a6460d862e 0xf4c17e461b85e6 0xe6408984809033 0xbcc1868a249507)) (q (w 0x2a1e1d683fc950b 0x182a318c6130c61 0x128a544c1c3038e 0x4b41684a8b85fe) (w 0x2a3e12482d0951b 0x159631486490ac9 0xdea49ec3591279 0xd6c2974a91865e))) (q (q (w 0xe6c26688611527 0x244e1cd8912952b 0x14d249fc39f127d 0xd2c4304a978302) (w 0x2a6e18689a09533 0xb4a381c35b0e05 0x2a4c4ea4a9d8352 0x1c0e38189409527)) (q (w 0x23d24a0c1ed0a89 0x5d44e248f585fe 0x2a7e0ba84b4938b 0x205a550c3cf0785) (w 0x297a40bc4ad0672 0x1924102430f861e 0xec41f442058c52 0x28b620e8a2c8c93)))))))) (q (q (q (q (q (q (q (w 0x192252fc8230bd9 0x29f2551c58500f2 0xcb44d04a7d8b0a 0x15cc2d64aa585e2) (w 0x2aa62238430954f 0x10b2555c0ad0dcd 0xd8c2974aad8762 0x111c23e4aaf85fa)) (q (w 0x2ac626684ac88fb 0x15ea559c3991499 0x2ade2d58ab587b2 0x172255cc2190b55) (w 0x1f40794abb88a6 0x17942ef88e8957b 0x158c2b084f4957f 0x2b0625c852489eb))) (q (q (w 0xfea561c017027d 0xf2c1014ac5862e 0x3240bb819906a6 0x111c24040cb8196) (w 0x80e28589348333 0xd4e20384650905 0xa2e11a828b0579 0x28821e5c0410371)) (q (w 0x8cc15e4935888e 0x8ec4614a2184fa 0x2b2601d81ba958f 0x6e2565c5db0d45) (w 0xf3c1e04acd83ba 0x18e031813a959f 0x4ee0dd89090379 0x642484c191036d)))) (q (q (q (w 0x7740dd4ad18b6e 0x2b56024837e95a7 0xb0a56bc3570695 0x95c16a4ad9837e) (w 0xb4256ec1e515b7 0x27ca56fc29b04a2 0xa6c16849f383be 0x2b8e02081ba95c3)) (q (w 0x2b96079801507f5 0x1922573c1a50a65 0xd0c21846498b0a 0x2bae02386f695d3) (w 0x44c3504aed8702 0x11cc04686f695df 0x2bce2da882895e3 0x2bc62398af107f9))) (q (q (w 0x2bc448c83170ded 0x29c44a64af188e6 0x23f42a04945928a 0x177428f494d8bc6) (w 0x2bac40e45e78bce 0x23444a283ef14e3 0xedc25086c71232 0xef436c88cd129a)) (q (w 0x2bc41d684731052 0x106c535837a95d7 0x23444a68aeb061a 0x233436c83ad1232) (w 0x20a421a8473077a 0x269c37b48cd95e2 0x233449f82fd0736 0x1b1c48c88d1086a))))) (q (q (q (q (w 0x11cc4148af1076e 0xfea466c8290b6a 0x23f42cc493f9586 0x24fc1ff8a5d0db6) (w 0x123c25684b70972 0x23442f185dd0db2 0x233436983150d8e 0x20a41a48af308e6)) (q (w 0x178e41485b91232 0xc541c080130ded 0x1b4c2f1891908e6 0xc543638a7f119a) (w 0x233436985b91232 0x1c6a2f1c4731052 0x440a148cd8b7a 0x54c0e888d4929b))) (q (q (w 0x24644688a7094d7 0xedc2f184690eae 0x2bc423983ef1052 0xe0400886f687df) (w 0x2bb448c4a7187f6 0x1ff427885e694ff 0x23442da89450f76 0x20a457883bd076e)) (q (w 0x178c23487b508e6 0xe6c53f83151246 0xbf41f789190706 0x20a42398af1076e) (w 0x178c234875711a2 0x178c30686f68bc7 0x178e1f784731232 0x24642f1830d14e1)))) (q (q (q (w 0x2bc2186c3ef08e6 0xc36414830d086a 0xc3402180491251 0x2f449d813a87df) (w 0xc3443388fb1252 0x10d647d843907de 0x219c239c08b0619 0xfbc186843501ea)) (q (w 0x178e55083fa886b 0x11cc42e83171286 0x10d42de85bb104e 0x5c09d44738e36) (w 0x97c1f7885d0bcf 0x97c09d460d88e6 0x6c21d89528def 0x3d442e843b8dee))) (q (q (w 0x10d41f7830d0c1a 0x2b5c1bf460d88e6 0x12a2414c9530def 0xc5c09f48678912) (w 0x209c21a87571052 0x4ec1f7830d0c1a 0xfbe1f7847304be 0x254c1bf881b07f5)) (q (w 0xc7a239c3171286 0x724261460d865a 0x209e02188c49037 0x4ea468c08b01ea) (w 0x5c411648fb82de 0x248e04388469233 0xfbc23289298116 0xc3421a804901ea)))))) (q (q (q (q (q (w 0x50409f81bc94e3 0xb84171895294ff 0x29fc21d888e95af 0x12453880bd15ae) (w 0x254a21dc30d086a 0x10ec18b8943086e 0x29c405e8a7f0bce 0xc3421a8ad70092)) (q (w 0x1240448472862f 0x1e7c23287870de6 0x10d41f78463062e 0x14b42d4430d861a) (w 0xfbe17f84a6862f 0x13b221ac08b01e5 0xc5425b44378682 0x11ce17f84a88877))) (q (q (w 0x1f2a2f3c7fd128d 0x18c4184488f91c2 0x29ec3df430985b2 0x1292318c4990936) (w 0xcbc1fd49438912 0x5430649538672 0x12da306c3fd07f2 0x3d2538c013002a)) (q (w 0x21c0a149239246 0x12ba53dc22d044e 0x12242744aeb899a 0xd661ac834a95db) (w 0xf7a578c32f07bd 0x9dc0de432d865a 0x2bd6244854295e7 0x149257bc30506e5)))) (q (q (q (w 0x17f451f4af9871e 0x1b14084865e947f 0x143c4c44afb8e6e 0x1b5c05486b89313) (w 0x17c428f4afd8e4a 0xccc19a85ae95ff 0x2aa62f58aa88b5f 0x2c0633981d90e85)) (q (w 0x2c0e3e380050c5d 0x2c160e981cd0009 0x2c1e0e981cd0e15 0x6dc584c1a10321) (w 0x140a081b69617 0x2c36002813f02be 0x2c3e38f80050dbd 0x2c4603d804301e5))) (q (q (w 0x6da586c15f1619 0x27c2501c1b91406 0xd0c55449f18762 0x1b4400286c09553) (w 0x29c449c86d29627 0x80a58ac5e50bbe 0x2c540de4b17871e 0x1b642ac86c102de)) (q (w 0x16dc2dd86dd091e 0x67c0e886d70d8e 0x2c4c36d86c30462 0x2c4c0c786c71406) (w 0x177c2cd4b158d86 0x21c458a4b198bca 0x91c125824f0482 0x2c6e00286e2962b))))) (q (q (q (q (w 0x24e258ec73b031e 0x2c6a49cc5e50bbe 0x7445014b1b8e76 0x21c42db8710963f) (w 0x2c861238b15055e 0x2c8e0b78081045d 0x2c5a592c2750dc6 0x11c3714b178bbe)) (q (w 0x197c58b8731164f 0x6dc0de81bf039e 0x2c745928279043a 0x1d1c120824b1636) (w 0x21c4388873f1642 0x2c9658a82af048e 0x2ca60db821d04f1 0x1cbc5928b1f0e81))) (q (q (w 0x2c6c4388711163a 0x9041258b15055e 0x24e43a04b1f848e 0x5c42ac873d11aa) (w 0x1cec2dd81b70e86 0x2c7c0d281a90e8a 0x2c7458d8b210e8e 0x92c58a82af0e22)) (q (w 0x8c44388241049e 0x10c3714b15848e 0x14d41af88f6963f 0x12ec4a34b218a62) (w 0x2c96244897a928f 0x6dc0dd80430281 0xe342404b2b83a2 0x1a9c559865e965b)))) (q (q (q (w 0x3cc07b811f024a 0x177c5958b1f0e82 0x2ace03e872f0bd6 0x288c04cc09901e5) (w 0x2c6c5598736965f 0x91c58a82410496 0x2cc658f80f29567 0x1b8a599c5bb0e21)) (q (w 0x10143994b3582de 0x2ce61238b34966f 0xe345254ab39566 0xc7259dc5eb0bd2) (w 0x5f40db4b3d947a 0x4945054b3f8302 0x2d0e58f813a9683 0x2d0a415c38d1055))) (q (q (w 0x1d1c58a85b71672 0x24e2559c2471566 0x13fc53549398ab2 0x2d0e02180f49673) (w 0x3dc423882b10b9 0x191c00480ef118a 0x10c01e80490dd6 0x2c542f585df01ea)) (q (w 0x111c596482b849e 0x2c5403e882a968b 0xe341cc877e9057 0x111422386be968f) (w 0x2d2e0b781bc9693 0x18ec36f8aa91125 0x2aa6053864d0dd6 0x1c94390891f0cb9))))))) (q (q (q (q (q (q (w 0xab42f485df0e52 0x29fc56b8aa8923f 0x5c442e891f016e 0x6f40df81d1039e) (w 0x2acc1568b4b0372 0x2aa658a824f1056 0xffc50285b70ee1 0x16ec039809d0ed2)) (q (w 0xbac17780b7004a 0x3a40a786470dbe 0x177c5548043007a 0x20ac55982ad0462) (w 0x1f4125824f0482 0x28c43064073962a 0x281603e8b2e8c1b 0x209c03e8b4b1189))) (q (q (w 0x111c4f84aa980fa 0x1ebc3cf87c7165f 0x5bc00289570d66 0x1bbc4488b4d80fa) (w 0x2c3c05e80b71552 0x2acc156807302be 0x92c120882b014e 0x2d32039cb1500fa)) (q (w 0x50458780bd016e 0x29c156815f0dde 0x5bc02181ba9123 0x9041258891033e) (w 0x1cc58a8ab31056 0x2aa655982ad0dbe 0x2aa25a6c1b3045d 0x2acc58a8891031e)))) (q (q (q (w 0x20ac039824b0482 0x4c04c893e9123 0x9c40a0822f0036 0x30a04cc07d112a) (w 0x7ec08f8a05077a 0x9045918b110086 0x1cc4488099118a 0x1ce58a882b00fa)) (q (w 0x10ba04cc08b1189 0x104c33c482b8bd6 0x104c34648918d7a 0x104c4c74a058f52) (w 0x1a0435287190e52 0x13824c7c5eb0bbe 0xe3c1b94aa992a6 0x17ac2ef897e9567))) (q (q (w 0xbdc1d4853292ff 0x2d3e1bc83fc962b 0x9740b78209045d 0x1be43924b5180e6) (w 0x1ca4390871b16a7 0xa7c5874b558d02 0x2c3c1568b1a96af 0x2d6e021813a96b3)) (q (w 0x1a925aec09902de 0x122a5afc71b088e 0xf40044b618826 0x9c40de4b638086) (w 0x3d4462816f045e 0x2d965ae8b630116 0x5045b3c0891685 0x177c5a2875696d3))))) (q (q (q (q (w 0x1d2c35480f70bd6 0x2d945b4875315ae 0x8ba354cb5d0b7a 0x9dc3544b4582de) (w 0x22540a046a996ba 0x2dc5b3861d01d6 0x3ca354cb5d0d52 0x1aa6354808b104e)) (q (w 0x22c46280431695 0xe446246a98d52 0x9cc11748278116 0x2d9e2dd83c296cb) (w 0xf3e1fe83fb079e 0x1eaa5b4c4531329 0x2d265a486af08a6 0x11fa31ac6350f01))) (q (q (w 0x15643394b6b9692 0x177c2ce4b6d8cee 0x104c55f4b6f8bca 0x17a42ef8524957f) (w 0x2dce0e9815e96e3 0x27325bac26f167d 0x5c0794b778732 0x239e5a488e696f3)) (q (w 0x171a5a4c25905a9 0x1b525bdc4f10bbe 0x177c5b44b7d89e2 0x5cc0dd4b698bd6) (w 0x2b225c0ca7116ff 0x63c0a08b1302ce 0xec09f4b838d8e 0x1b1c5c181b9036e)))) (q (q (q (w 0x2e1601d86c09707 0x7540b3803b0369 0x16ec24784ae82cf 0x4400b81ba970f) (w 0x75c0e88b129713 0x14440b886d29717 0x16b419c89ce971b 0xbcc4e84b8f8b56)) (q (w 0x27465c7857b07b2 0x5dc100835112dd 0x171c2e2851f032e 0x17220cbc5f10a42) (w 0xbdc1d4451f888a 0x2e460d6822692df 0x2e4e0a98191167d 0x2e560f181e91625))) (q (q (w 0x29ba14ac295059d 0x1d6436a4a6f89b2 0x2e662b88960972f 0x226a536c57314d9) (w 0x16aa5cdc871053a 0x2e762b985d70422 0x2e6a5cfc6010eb1 0xbf25cdc6c3047e)) (q (w 0x172c36e4ba1874e 0x2e8e277827b0baa 0x6ec11380470285 0x16b45318130974b) (w 0x155c299839b0746 0x2e8c48285c90dae 0x31c36883430d92 0x177c363844d0512)))))) (q (q (q (q (q (w 0x21c412482d5059e 0x113405685eb0862 0x2e9e2c184a29747 0x138a4a8c5f112a1) (w 0x2ea62d381850672 0x50a5d5c4450d99 0x2eb60dd82270076 0xffc20285b10db5)) (q (w 0x2ec62f88a12975f 0x1b3c28fc5f30a3d 0x155c13d85b90d9a 0x29da5d9c5d10dba) (w 0x17e43f64bb58492 0x1cda452c8a50f76 0x11f242bc95d10ae 0x175a23ec4070bba))) (q (q (w 0x89a2eec457054e 0x16dc5ac8bb78492 0x2ee60af8143027e 0x1a025ddc073013d) (w 0x24fa5dec7290812 0x10243234bbf8036 0x4fc53d4bc18cfe 0x6945828b1302be)) (q (w 0x16b416882d50432 0x223a5e1c24911c2 0x1a3a5e2c7af080a 0x1ee25e3c4050812) (w 0x2f265e3869d080e 0x2f2e36d8b5d0f2d 0x2f363c484130d15 0x2d7436784130cf5)))) (q (q (q (w 0x2f0c5e48bcb179a 0x2f0e158825f07fe 0x74c5e5c24505a9 0x1cda5e1cbc3179f) (w 0x2f4e3998bd1880e 0x1a0c5e9808b1661 0x2cc61568bc310e2 0x1536107854d03f5)) (q (w 0xcd426f852d0371 0xab45e986829787 0x2f4e12f887116ba 0x2f565e48bcd0f2d) (w 0xd0c3f04bd78492 0x2f6e107822697b3 0x2f761fc854d0451 0x1e5a5efc8c5108d))) (q (q (w 0x5bc11686a90492 0x1b025f0c0e717be 0x9244f58bdd011a 0x101c5f086db0d96) (w 0x1a2a5eec3ff0826 0x8b435482491792 0x19ec073867f02de 0x9245e4878897c3)) (q (w 0x21740b7822d0d52 0x2f845ee86cf01ce 0x2f4c59882b104be 0x1b6c20986ce97bb) (w 0x23225f0c2b10cf6 0x10f25f1c4a50b72 0x2f8c3694437886e 0x17a42f2816102e2))))) (q (q (q (q (w 0x23641134be38562 0x92412f8be311b3 0x2f8e50c84b913d6 0xcbe1fb832f1359) (w 0x2f4c1ff8be317c1 0x15ec26b8b1497c3 0x2c564f58a1913a2 0x1e2435689030f31)) (q (w 0x101c34b4be38bbe 0x240c34f4be58f66 0x10da481c4070cf2 0x150c2a08263075a) (w 0x10fc24485e90bca 0x1eec3db82890b92 0x98e2ef89030d62 0x10de34d84070f6d))) (q (q (w 0x1ec2481c5df1205 0x2f8c5f2890304c6 0x27ac2ab85b50b72 0x48c0b883ff17aa) (w 0x2f8412f8bdd16ba 0x27ac46c8bd31662 0x2f8412f8b5d17aa 0x2f5412483ff17a6)) (q (w 0x2f4c12f8be116ba 0x23663548bd684c7 0x17442a481a91629 0x5c410782cf161a) (w 0x8a402481b102ca 0x27ac47080f5045a 0xb244a482aa9207 0x7340af8b069293)))) (q (q (q (w 0x15ac4a482cf03a6 0x2526111820f03f6 0x21ec0e68925059d 0x226c4928b0c90f7) (w 0x2c5647089d103b6 0x226c4e782eb027d 0x28640b28b150432 0x89c0b8887b010e)) (q (w 0x97c09188e11292 0x27ac094890301d6 0x23645ee88d117aa 0x21ee1ff8bd31662) (w 0x174416781cd1771 0x89c0b2887b0ae6 0x240c04380eb1292 0x2384094812304be))) (q (q (w 0x23644688bd513d6 0xffc5e98b3117ba 0x73415082ce90f7 0x76448e865891a3) (w 0x226c16786d7037e 0x155c222890111b3 0x5945d649018972 0x213415081311626)) (q (w 0x213636e86c70592 0xb3c0e981cd1625 0x240436e8573109a 0x27ac50c82490d9e) (w 0xffc36784130db6 0x89a426c6cd0cf6 0x594589490183f6 0x5c446a491d9202))))))))) (q (q (q (q (q (q (q (q (w 0x54c0d081a9036e 0x98c43d884c9293 0x17a42ef8b3117a6 0x92131c2b1055a) (w 0x3cc01e813f05d6 0x1cca426c0730146 0x16c43a28405145a 0x94178833d0662)) (q (w 0xffc116816502de 0x21ee03e872f0e76 0x288c2d68b370e89 0x28446783d507c2) (w 0xffc092811f10f6 0x5bc426807d0452 0x1cdc03e822d02ca 0x2c1a426c07307fe))) (q (q (w 0x8340af86ef178a 0x1f45ae8bbb0452 0xb540e681d307fe 0x97c4268073024e) (w 0x1b6a106c263055a 0x1b2c19e84051432 0x2940408085004a 0x76458982171776)) (q (w 0xb4416a81d3039a 0x21361ff86cf00e6 0x1b6c20283fb0d95 0x1b3c19e83311432) (w 0x1b14426809507fe 0x98c158820d055a 0x5940b780248663 0x1cc04a8331045a)))) (q (q (q (w 0xab4362884d025e 0xcc6158820d04c6 0x1b6c20283f90d95 0x233c1ea83e113d6) (w 0x2861ff82290142 0x2c4c4688abb0db9 0x23642ab827b0432 0xb3c2b582aa867b)) (q (w 0x5540a981d3123a 0x1b6c25c89eb067a 0x2143658405175e 0x4ac35083310142) (w 0x177c1ff86cf109a 0x1b1413180730bd2 0x97c10682ad0562 0xa7c14d8b128143))) (q (q (w 0x9641298b12841b 0x2404136822684c7 0xcf60458bde8663 0xf565788bc306fd) (w 0xf86178834b0ff1 0x2ca23fcc4d91641 0x91411f8b0d031e 0xc14433484d859e)) (q (w 0x233e2f5898090f7 0x16ec3b483b10ec2 0x4fc4238ad70e96 0x23660538893118a) (w 0x41c32c811d0d9d 0xa240548266820f 0x7b42ab821a923b 0x32413385c900ce))))) (q (q (q (q (w 0xbdc21240678512 0xa26173848e8193 0x2b3a247c2e51585 0x12742844a2387e2) (w 0x273e24d89ce8a13 0x2b7a516c10715f5 0x4bc56e4ac38256 0x2b7e5e38bcc95bb)) (q (w 0x130a49ec2e31279 0x17c410144c38bea 0x2bc62f786048407 0x192257dc5f11209) (w 0x1ec5a04b1588d6 0x2cc60ad8b389653 0x261a59bc08d1689 0x11b438049878a1a))) (q (q (w 0x26d623689b48e03 0xa2a552c3331549 0xab4510428b8bde 0x248e30e89229443) (w 0x2be2528c5fd14a1 0x1c4104af98a1e 0xed616e83b49043 0x159217dc2fb0c35)) (q (w 0x17fc40d4565892e 0x206e4708b8e8c37 0x177207cc0f908f9 0x44306447d82b6) (w 0x18360a987f88bbb 0x25f23fcc5ef12c9 0x17f4503497d82b6 0x27b62fc89ec940f)))) (q (q (q (w 0x10b259cc46b0865 0x118c2404b4188d6 0x2e3e2f98aba96bb 0x2a8a27ac49509e9) (w 0x124c260446f88de 0x254628589508983 0x120a551c51110cd 0x11d40714bad8bf2)) (q (w 0x164e2fb859281c7 0x25da4fac5fb13e9 0x57c38545fb8bf6 0x25de2fe89868e17) (w 0x2a124c3c46b14f9 0x16f41e74a7d8836 0x29462338a50879f 0x24d251bc5f7146d))) (q (q (w 0x119c51f493588c6 0x29ae0ad8a6a947f 0x281a542c51312f5 0x17cc5264a0788ce) (w 0x27b608d89ec975f 0x2a8a414c0491051 0x11ac5564aa38b06 0xf5649383d488d7)) (q (w 0x1afe3dd80ff0d7d 0x295a493c0111439 0x14343fd4a1d82de 0x2ab658481b48ff7) (w 0x27c2584c2191619 0x2c325dcc447015a 0x14d4299849b0352 0xb4c4aa82451777)))))) (q (q (q (q (q (w 0x26625e2c38305aa 0x4e25e3c5eb0bbe 0x59448441398016 0x8fc14e82ce979b) (w 0x2f345ebcb0d17a7 0x19da5f0c4ff17bb 0x1aaa5f1c785071a 0x2f1c5f3c657071a)) (q (w 0x6425f4c0a117c6 0x2fb60dc8beb8346 0x97c5f64bef8092 0x2fce5f581b697e3) (w 0x2fc45fac04310b9 0x126c5f08bef17d2 0x4a409185350a66 0x2f1407b838304be))) (q (q (w 0x2fc60508bc697d3 0x8c4124859f0db5 0x2fcc0b2820d059e 0x97c05085e50bbe) (w 0x1b745f886a10972 0x8fc1674bf78562 0x1b441068b0d17f3 0x2f1407b8bf697f7)) (q (w 0x2fa41c185330a6a 0x91411f8b0c978b 0x2ff617888f697ef 0x2fa41588bc50d9d) (w 0x2fcc0b28b0c978b 0x14cc5e284ff1736 0xac412f8be90da2 0xf45f64bc58706)))) (q (q (q (w 0x197c1c6873697d3 0x14cc5f7873117d2 0xab412f88710706 0x261c39a4bc5978a) (w 0x2fb622289f097d3 0x2ffe58f8b350375 0x8a2600c2ad10e2 0x2c341678c038416)) (q (w 0x295446a4c0597ee 0x6e40ad81a3124a 0x301e0dd817111b6 0x1ab43c48baf0f31) (w 0x301c12f81909813 0x120a603cc010372 0x302e2f585df0142 0x303624d849d0a61))) (q (q (w 0x255416780eb1805 0x300e6008c07047e 0xea446280c91205 0xb5409380e901d6) (w 0x28ac0b884e10492 0x6840d481b70a62 0xf402180491776 0x30346018b0d180e)) (q (w 0x153c14440c99802 0xc740b8822f096e 0x1f62607ca2b14d6 0x1ec2608c785060a) (w 0x5c4605886915ee 0x303c5f08c0917e6 0x48c07586a90492 0x32416982cf01ee))))) (q (q (q (q (w 0x17ac2f48c03161a 0x30340188bc504be 0x301c02180491802 0x2bde075822c8193) (w 0x324122816505aa 0x12da064cc01180e 0xac43604be186f2 0x14c2603c0c91807)) (q (w 0x5bc0db81a31266 0x2842f285df180e 0x1b445fb82310db6 0x301e60080c90562) (w 0x6a40d0886314d5 0x5c40b288d49813 0x304e008822c981f 0x303c60ac1bb0d82))) (q (q (w 0x3246038bf30da2 0x138260bc25f0562 0x2ebc3674bfd97fa 0x1b445868b9b0dba) (w 0x2fec35080f70bd6 0xb3c6048c1702ca 0xac40648bc504be 0x2e6e6008c0705aa)) (q (w 0x17ac2ef84830d9d 0x3241588bc50142 0x2e6c12482d501ee 0x5c44e740c99802) (w 0x82c2d585af044e 0x177c55d45af8432 0x1b545d186cc9577 0x15ac35086dd0b72)))) (q (q (q (w 0x5c40b2881b041a 0x21c412482cf182a 0x2172106c0c90562 0x24940218849171e) (w 0x83412f80c70556 0x8642b5855704f6 0x2494021863a818f 0x92416a81230556)) (q (w 0xaa458f89249737 0x15ac10c80c71736 0x31e10682ad04be 0x2e6e0b88b1f0375) (w 0xe2c2f585df1339 0x26742dc8734933b 0x206a4cec2ad0142 0x6ec49282a90486))) (q (q (w 0x1cdc4ce87310092 0x1d045cd85b30e8e 0x83406482ad04be 0x5c440d499d818e) (w 0x2e6c57b81ba9737 0x267412482d515ef 0x31e10680c9018e 0x8340638a5517fd)) (q (w 0xc1455940c7855a 0x267607b897e841b 0x2842f280751061 0x2e8e1f083de9567) (w 0x249458448299052 0xac460a8b9b11b6 0x9244478a550192 0x2bda5e2c58b1802))))))) (q (q (q (q (q (q (w 0x295446d89251612 0x92416a858b111e 0x2c2660080c9178a 0x2f162e8816d1035) (w 0x240c10c85d11569 0x4a407480eb15ee 0x240e12482d514aa 0x8644e882a11625)) (q (w 0x30545cd817102ca 0x29544478b091206 0xac40638c010492 0x8b2063c58b0192) (w 0x43c35349039736 0x12bc51e84e295ef 0x22c449986da947b 0x8c40a080150086))) (q (q (w 0xac42f285df045a 0x6dc45f80c70142 0x440a04b098376 0x22fc0dd81b71612) (w 0x2fee4a682269613 0xb340c381a10e15 0x1f407584db0046 0x1b0432782eb007a)) (q (w 0x89c00881f70286 0x8e0db81bb045a 0x1b5c36d883b0da5 0x17942ef8043030f) (w 0x31c06480a10562 0x18e441d862a89b7 0x17942ef84db0c8e 0x8c406380c90142)))) (q (q (q (w 0x31c06482b10046 0x8e6008b090376 0xac42f285df030d 0x8c406380c90142) (w 0x17942ef883a830f 0x1ec226dc2310142 0x1dec1c782d3145e 0x17ac2ef84db0cda)) (q (w 0x19d226dcc010142 0x1e0c3eb8797041a 0x31c2f585e909b6 0x1ed2106c6a90062) (w 0x19c43bf82d3133a 0x61c01e8049041a 0x300406480a10342 0x61e0db81bb1612))) (q (q (w 0x1efc3e586f90f5d 0x61c5fb86930f8a 0x31c064823100e6 0xb320c3cb091802) (w 0x4410586c101d6 0x61c11682271202 0x3004158825f0046 0x25fc33a40238376)) (q (w 0x10c31c41878f06 0x1f6425d87ec841b 0x193e16a8c0089b7 0x18ac32386f90cfd) (w 0x8c4039885d0c72 0x324063816f02e2 0x2b52327c0230c9e 0xe3c3bb83ef87de))))) (q (q (q (q (w 0x17943fe87b10cd2 0x5c40b080c70bd2 0x193c60081290046 0x12ec1f7499d8706) (w 0xe2c1cc86750cc6 0x17a42f2899d101a 0x5c40b080c70192 0x193c60081290046)) (q (w 0x5bc06486390706 0x120c3da43ef8046 0x3dc2ef80a10192 0x26761f785eb0c9e) (w 0x8c0b78ad7027d 0x17a42f28836945f 0x2e3e2ac8b8e9613 0x1ec43bb83051611))) (q (q (w 0x2842f585df0906 0x26741f780f702c2 0x8c51781710c9e 0xfbc0c387b887df) (w 0x4a407b80c70142 0x61e517864f1802 0x5bc0c3833d108d 0xa7458941878046)) (q (w 0x2fc21f7c8d1059e 0x122c33d499d81ee 0x4b40958659145f 0x2842f5899d0d42) (w 0xfbc36e86cf0562 0x193c06486d702ca 0x300415881870046 0x1b4c25d859f0462)))) (q (q (q (w 0x5c40c386d70db6 0xac42f285df0046 0x8e06380c90142 0x80a063c6410995) (w 0x16cc48040c9837e 0xfbe0918ae0830f 0x190601181bf16e1 0x29ec327c16f027d)) (q (w 0x1cc4584cad7133b 0x2d425b8c2ad10e2 0xab43718871010e 0x7540e78b1b0486) (w 0x29fa5a8c2ad0046 0x2d445b84bf1810e 0x198a5a8c2ad0cbe 0x8c0ec86591612))) (q (q (w 0x2fc40794b718562 0x12456b8b710596 0x2d440ec86590cc6 0x8c15883990716) (w 0x3cc165899c96a3 0x21a43bb8ad717e2 0xab4334838f0e6e 0x1cda434cb510046)) (q (w 0x8c156886903b2 0xe3c3bb486996a2 0xec459c4b718cd2 0x300602386c097ff) (w 0x89a483c047120d 0x21a43674c078286 0x300a434c2b116a2 0x83c1144b51920e)))))) (q (q (q (q (q (w 0x206c4604c038b56 0x8b41148161041e 0x2c4c11f89190a2e 0xac401181d3039a) (w 0xdfc17f88c190e2 0x2d461588c0116a2 0xbfc18288b10da5 0x1b4c18288c0982b)) (q (w 0x734589823f1232 0x21c4158802303a6 0x2acc5608c149183 0x6fc2f485df1182) (w 0x2306158802310d2 0x2842f58085145d 0xac401181d90cb2 0x16ac36d4a2f90e2))) (q (q (w 0x83c29284b90976 0x177c48c82290da6 0x8fc43481bf0bd2 0x8c0e981cd1626) (w 0xa22559c8710562 0x28bc5594c1583ee 0x1b3c15888c10d96 0x23061588b510d92)) (q (w 0x5c451e8c15044d 0xac40e68b13047e 0x21c401181d30a2e 0x2acc4ac86d29567) (w 0x21a40df85e90bbe 0x2ace15886db0046 0x7dc2b78b9b044d 0x1b3c517842496a3)))) (q (q (q (w 0x15d450c8333012e 0x5c40d68b9b1786 0xb4411482270362 0x145c55988c10b5e) (w 0x74c0e68b13047e 0x16be43882b10046 0x16bc1078ac10b55 0x6fc2f485df1566)) (q (w 0x734589823f10d2 0x21c4158802303a6 0x1f5425d87e88b5f 0x57c5828a7e9183) (w 0x1902517c1cd03a6 0x2c14315464190d2 0x5bc04382249567 0x1cf411f8ab29583))) (q (q (w 0x143234bc38f7e 0x92460cc7cb182f 0x306e0c081cd047e 0x2c7c12f88fb0dc5) (w 0x307e2d78c1d855a 0x307a59ecb3d096d 0x2672610c0231836 0x16bc3718c23800e)) (q (w 0x191a612cc21055a 0x1932613c99d000e 0x6fc2da88490406 0x30844ce800710d2) (w 0x2252614c0230b5e 0x30ae00388471252 0xec4415844710b9 0x18bc31d80ad1856))))) (q (q (q (q (w 0x57c3798b5107de 0x145c613899d000e 0x74c0e68c210b5e 0x20ae6148023184a) (w 0x8bc25784990e15 0x12e425d8bc302e2 0x73441582ad0c82 0x57c4ce802303a6)) (q (w 0x8c0e981cd0b5e 0x21740898c0a9843 0x8b40b780090c76 0x21a4610823f07de) (w 0x302e01181d90b5e 0x177c48c89590e79 0x8c0df82ad0bd2 0x30864158c0b10d2))) (q (q (w 0x12ec11781710e79 0x60412e86410412 0xab46058c2100e6 0xab6415858b0046) (w 0x22da605c2891479 0x1f42610c5b50b66 0x136a612c4bb0406 0x12ec2c58c251842)) (q (w 0x17942ef852507d2 0x6fc05085eb0bd2 0x5c403a882b10d2 0x1e3a050c2ad0046) (w 0x177c0b880a112b2 0x20ac43481bf0bd2 0x8c2d782ad0116 0x1e542ac87988143)))) (q (q (q (w 0xab4043862a90d3 0x20ac32084bb0b5e 0x19040a28a3c8c83 0x21c60f81d30142) (w 0x16bc415858b055a 0x2752050c0230a2e 0x1d1a156c52f06ce 0x76c1064367888a)) (q (w 0x2840ed86388b5f 0x8fc6118c1d0046 0x76c3e285af145e 0x16be0508023183a) (w 0x2842d7892110e1 0x2dba011c2b10046 0xf4c1fc40a18826 0x16be1a184ea8563))) (q (q (w 0x6ec320c0110095 0x2fdc1248c089057 0x76c60682d505a6 0x6dc0c786de90e3) (w 0x30340118bf70442 0x1c6a490c1db1712 0x3dc2f585df149a 0x1cac1c180230d4a)) (q (w 0xa44468829f1776 0x76c011815902a6 0x256643889211136 0x1b7a526c405178d) (w 0x76c5c48bc78046 0x6dc13582269813 0x30241478b0d02ca 0x3034490889b12b2)))))))) (q (q (q (q (q (q (q (w 0xe8c098492183b6 0x16e020805a92b3 0x2eee0ed828f1775 0x194417885bd1341) (w 0x76c5dd8a5509c2 0x30125ddc17102ca 0x2eec0254c05976a 0x21225ddc16f0a4e)) (q (w 0x21745f6c62f17da 0x16ec4ac885b17be 0x2fdc05384ff0096 0x8c44d884d00e6) (w 0x2eec29a816f10e2 0x24840b28c05181e 0x76c0db81b9181a 0xa441478b0c9777))) (q (q (w 0x1edc373879a9813 0x239c5ea847f0f12 0x1c1c2dd85bd12a6 0x14c27f85010a6a) (w 0x1cc5fb80a7025a 0x302444d884d1776 0x5940b88c05181e 0x17ac2ef81b70372)) (q (w 0x21c407b81db181a 0x59411246e79242 0x2fdc44d826b1812 0x76c60686e7031e) (w 0x5bc36f46e79242 0x213637380230e0f 0x6ec01180470dbd 0x2134116495383b6)))) (q (q (q (w 0x153c5384bbb9242 0x14c0258a1d180b 0x68c117853311aa 0x254c5dd8bf7048a) (w 0x1b9c4908871181a 0x76c42681bb036e 0x1b9e490884d1396 0x27c2426c1e11769)) (q (w 0x79c49648718156 0x24b604282289243 0x80a499c9330a69 0x12645fb4953871e) (w 0x1f1c2ac87ce9777 0x156458147cb8f96 0x1f2c00286471092 0x141401781aa97ef))) (q (q (w 0x250e25d8942805f 0x307624c80050289 0x1c2a60fc1711479 0x57c09f4c2183ea) (w 0x29de0e68a769847 0x1f8a612c4890a89 0x1ea2613c7e70ab2 0x3022614c6bd089a)) (q (w 0x6b41674c2d82ca 0x2bd62f28af4985f 0x30c612c81d3059d 0x30ce2f585e507d9) (w 0xcd626f83351521 0x2a0a548c44515f5 0x2bea2f5c5eb0bbe 0x2df436b4a83851a))))) (q (q (q (q (w 0x5ac610822896fb 0x30040de416b802e 0x2c5c36e4c35831e 0x1b2432c85b70daa) (w 0xfcc0474c35986a 0x8c2dd86c2986f 0x30ee53886c09873 0x7b400a8a870a89)) (q (w 0x2e240b78b370376 0x23f2543c5e50d82 0x17942ef859d0b6e 0x1b6c11880230d86) (w 0x5945898243187b 0x30fe01186c3031e 0x30fc1ff847307f5 0x5c411086d31192))) (q (q (w 0x14e42f485e502c2 0x1b4c4648a8688e7 0x11cc14481bb1876 0x2e245b244738a72) (w 0x232601186c30d82 0x90c36d84091879 0x63c46481651626 0x1cc33d80230d86)) (q (w 0x2be2239c4730d96 0x5bc36048c98972 0x5645c581b7150f 0x2be601186c3031e) (w 0x6dc0df81cf1869 0x63c57c86d7150e 0x1b02543c0230d86 0x10243658af9966e)))) (q (q (q (w 0x16ec36c88fd0b3a 0x308458982430db6 0x177c36885c1150e 0x8c401186c30bca) (w 0x1b6247ec0730cf6 0x1b72239cc3908e6 0x8c36188fd0b6e 0x5f423981b691fb)) (q (w 0x304a0bec8fd0302 0x7d42bd44738026 0x11cc5a548fd83f2 0x2dea543c17d0d82) (w 0x60c51e4b7b8ab2 0x5bc13982269717 0x8c361817d0d82 0x2ff4590417d950e))) (q (q (w 0x2ff60b88226950f 0x8a4116816d1841 0x2ade55b8a189827 0x2ad42d84c3589b2) (w 0x22c48c4c398b56 0x2cf4024813a9877 0x30f61448a5902e2 0x30fe121824d1839)) (q (w 0x19fa15dc5ef0575 0x1932349c693000a 0x502620c7c3000a 0x143754c43800a) (w 0x8c13447798ef2 0x160c24489da84d3 0x311e09f8226988b 0x223c624c70b000a)))))) (q (q (q (q (q (w 0xa84625c15f0b16 0x1c82626c89b053a 0x17442d54c4f936a 0x3136626889b09b2) (w 0x14c2628c56b0b55 0x12243d045d58baa 0x1ddc1a1879a98a7 0x315e4da879a98ab)) (q (w 0x313262cc3430cb5 0x30345864c4d8492 0x31762fc896498b7 0x305a62fc1db0a61) (w 0x17e44ca4c17847e 0xc343db869b132b 0x144ca885c98c3 0x305c123823f0d26))) (q (q (w 0x111c3794995861a 0x14631c63b10ba 0x1442e4c65847e 0x44c087865498cf) (w 0x21742098bac98d3 0x8fc18680050d26 0x265460b8c650256 0x2efa4cac24501ee)) (q (w 0x12744ca4bbf800e 0x76c29a82d30706 0x16d46268c5f09fe 0xb1616285d4932b) (w 0x40608081050cd1 0x1e9c3cd8c5d0f51 0x1ebc6334c17861a 0xb16162899498bb)))) (q (q (q (w 0x26563df80050c55 0xb1616285d5059d 0x17b22eac29d05a1 0x76c1624c5f861a) (w 0x11d623a8374858b 0x22a2133c02304cd 0x5f2632c8570ae6 0x2a41334c67855e)) (q (w 0xcdc028802498d7 0x127c24d85a880a3 0x31b60ec82d2866f 0xdca637c1df05a5) (w 0x278a638c3050a2a 0x113c31449e38c02 0x31d608e84c298e7 0x192a4efc39113bd))) (q (q (w 0x102c10385671512 0x81e15e859f0b36 0x159e0e781d50ddd 0x31de228844f0c59) (w 0x31ca4c9c40f1325 0x14e44804c7388a2 0x120c193859898f3 0x5c45c54327881e)) (q (w 0x103423f4b8b9086 0x31f601e80f098f7 0x12ec4cf81390949 0x13e209cc6090c32) (w 0x291c23f435586aa 0x264c3058c7709f3 0xaf2304c28b057a 0x163c15e44f989f2))))) (q (q (q (q (w 0x2d34491458f8b92 0x186601189c68b93 0x130a059c0b30c05 0x8c2f64923837e) (w 0x271e26685aa933f 0x17d45a6c0230579 0x68c5904c7f8506 0x142c4774c819082)) (q (w 0x75c0e886ee9907 0x321e0118c5e990b 0xd0c2734c898bea 0x8c51a87889917) (w 0x10c2646c2830bea 0x1bba272c5cb09ca 0x95c3774c8f853e 0x2b0c16982d5053e))) (q (q (w 0x5840db4c918256 0x74c0e686ee9927 0x323a648cc911586 0x94c2d64c8f8536) (w 0x17c45bb4c958ade 0x325e2f88c5e96ef 0x273248ec0231239 0x1e1a234c5f308d2)) (q (w 0x82444d49cd8b72 0x3c19d4c998416 0x84410b809f0136 0x1e2430082be813f) (w 0xf242b4433b8046 0x19941ff881e8793 0x326e288878e8ad3 0x211a64ec4ff0ddd)))) (q (q (q (w 0x242a64fc11f1622 0xf6c06f4ca18046 0x32962858c869947 0x2b6a64ecb931939) (w 0x248c3cc4adb824e 0x32a60118a40994f 0x32ae08582830bea 0x2c842d883d912f9)) (q (w 0x1d3c3c988a3138e 0xd8c17e497d8f1e 0x9921b1c53311c6 0x2bc05942658046) (w 0x2ce27e82fc815f 0x1512471c5711225 0xd8a1e4c5430792 0x323438b436387ae))) (q (q (w 0x1ab408a88ea991b 0x8c4f6868b193e 0x1e5c38b82830f12 0x211a475cc8d0d96) (w 0x1e62076c0ed0072 0x180451a48eb91d6 0x13e422289cc946b 0x1e5c365810b061a)) (q (w 0x1c5c01186010506 0x21124e6c7990f12 0x1ab405c8845823e 0x323622284530f0e) (w 0x3cc332803917bd 0x323427c80f7023a 0x1e24300830d0046 0x273403e87170506))))))) (q (q (q (q (q (q (w 0x23ac11d868b0f32 0xc9c63b44f98f2e 0x130c2e3819b0c16 0x15f4141860115e2) (w 0x1bb43c5874d0216 0x1e5c38b8789061a 0x323457843278f2a 0x1e5443483270d96)) (q (w 0x8e411a868b09f2 0x1e243cb88eb0476 0x8d638b87990506 0x111405a84e504d1) (w 0xc342dc87910f0e 0x1c5c3cc82830c02 0x93437743278f12 0x18dc20a44f98486))) (q (q (w 0xc9c36544158c26 0x14d42808a5a864f 0xe945d046378a66 0x32a2434c637074b) (w 0x211a475c2830c02 0x8c44ce49cd9652 0x8c3a782bd14b7 0xc9c38b82830c02)) (q (w 0x3b2578c7990f12 0x93c03e822910da 0x46c08e868b0cca 0x8c1938af101ee) (w 0x1c5c3cc82830f12 0x329c38b40ed846a 0x25f446e8b9e864f 0x1e4419382bd0462)))) (q (q (q (w 0x1e24300830d0046 0x8d438b87990506 0xcea193c51701da 0xcee38b87990506) (w 0x8c436c8dd0bd9 0x23ae475871692fb 0x24641138b890285 0x25f43c74af182e2)) (q (w 0xc343a788eb15e2 0x3b438b87890c02 0x6fc3cc87910a16 0x1ccc19387930676) (w 0x206c10789d081db 0xcee127899c864f 0x42c08d86cb0d16 0x1ccc3a7823501da))) (q (q (w 0xde40dd40ed8f12 0x8d627f81d10a66 0x1bbc1208bd50b3d 0x210c25b84b9046a) (w 0x14443b9878f02e2 0x1e441448b930a26 0x1e2430082310b66 0x50a11ac5e10f2e)) (q (w 0xa2425b88eb8632 0x7440eb86ef03ee 0x1e3c0b88af1044e 0x1e4428985110ee6) (w 0x259211ac74f046a 0x1c5c2d987950046 0x1e5c3c48601061a 0x3b43998793046a))))) (q (q (q (q (w 0x11f448d86ac846b 0x32742988a2b0b46 0x8c412184f9190a 0x180438b80230e9e) (w 0x14442d9886c8ee7 0x8c6428a691146 0x1c5c3c887930c02 0x14442d9897c90db)) (q (w 0x1e444368af10f1e 0x1dcc30087170e9e 0x1e2418682350f26 0x1c5a11ac0ed0e66) (w 0xb023b9c6011942 0x1e52103c601040e 0x16cc144486d8afa 0x2e4c0b88a3d1147))) (q (q (w 0x70c13e813892fb 0xb0415e8489038e 0x1e3c41184bb040e 0x180401186ed0f16) (w 0x25f428587170f2e 0x1e2439982310f22 0x8d428b80ed0b82 0xc340118a5e8273)) (q (w 0x142c38b87890c02 0x2bc44518b8a840f 0x1e4410385170e9e 0x8d407687330272) (w 0x314419c8a788273 0x2c30342078c2e 0x14741a284a50946 0x7c413084e909da)))) (q (q (q (w 0x2a240a5864b0792 0xb0415e8a21038e 0x1e5446e87870912 0x1d343c785b30b6a) (w 0x180401186ed0f16 0x142c38b858b0b82 0x93c34582310f22 0x278a130c4f90326)) (q (w 0x175c02086650732 0x210c53885a3167a 0x2fcc0d085b30512 0x5c43b981bb036e) (w 0x98611884f904c2 0x15cc26f83390b59 0xe441e3434594d2 0xffc305848308fe))) (q (q (w 0x150c2a085b103de 0x12e425e84bf0326 0x206c25286ef0aae 0x1d34480816102ca) (w 0x1e5428b86ed0f16 0x7be38b878f11ba 0x12240f781550689 0xc343c785b30f2a)) (q (w 0x7be28585170f12 0x2d4430b85670ad1 0x640a143c78a2e 0xf1c1e4c289096e) (w 0x5c448c8af1044e 0x4e43c8826103de 0x1804186874f046a 0x3b607687330f12)))))) (q (q (q (q (q (w 0x16c209cc185137d 0x7be12784d30846 0x1b2c34589cd0cc9 0x3b4085811b023a) (w 0x89a076c7330f12 0x18a11ac20b0422 0x12e4408406383fe 0x9860b2890083ff)) (q (w 0x82c0aa809f0449 0x323c63786ee813f 0x896076823f048a 0xb4416a81e5191d) (w 0x1f42112c0ed044a 0x1e021e3c82511ae 0x1fa2211c7dd0a26 0x1ea227cc5810b0a))) (q (q (w 0x1ea228ec7ed088a 0x1f5a2a1c7ed0dca 0x2a8c3ef45678eb2 0xb741f64569860a) (w 0x11c5bf460785b2 0x11fc1f2842e8c2f 0x192e52887da87cb 0x1bb60d481a51081)) (q (w 0xc0618084031061 0x1e923acc0470379 0x142c3bf47738a16 0xe2c338478b8a26) (w 0x1f92408cb470cc6 0x120423f8399080a 0x17ae22985ea904b 0x1dd2418c5f10f69)))) (q (q (q (w 0x11fc2418445071a 0x63c0e781b892fb 0x1a7c372868c937f 0x7540b281ba93c7) (w 0x29e60af8c4294bf 0x261a5a3c4ff0a65 0xf942f64b5185fe 0x2dfe408848087cb)) (q (w 0x1f5a5c5c43f1361 0x2c6a2b4c7e90ad2 0x11145ae4b93857a 0x2e7e1a1847496bb) (w 0x2e863f384450f49 0x310e33b84450ccd 0x190a5d5cbab0db9 0x180439946438c06))) (q (q (w 0x2d41f24c858f12 0x32360b6890087cb 0x323e24b84930b31 0x12b264ec4cd0b61) (w 0x12ba64fc2e705c2 0x140044ca18512 0x32a60d18840994f 0x292656c5710b59)) (q (w 0x5fc4804025804a 0x311e0a18c46814b 0x24b2657c57d0f01 0x11d2658c24103ee) (w 0x2c52659c2d905b6 0x47432b4cb587fe 0x21b43cb4cb7822a 0xa5c58944f989f2))))) (q (q (q (q (w 0x13c43bf42978532 0x111c52842998efa 0x32e6002863a90db 0x23743c785850fa9) (w 0x1b6c2bf86d291bb 0x32f600286389977 0x1e74378875110bd 0x1f8422287a2997f)) (q (w 0x330e2b789c69983 0x16aa662c5851849 0x2c5439a4cc78ade 0x332e07f86a69993) (w 0x27a2666c4470d4d 0x67c53c4ccf89fa 0x15a62b4878299a3 0x334e07f81090cad))) (q (q (w 0x3356150829d1831 0x120c5f1899917cd 0x17f42f987e697cf 0x1afe35f86dc99af) (w 0x28ee0428a3b1259 0x2bbe6698aef0cb1 0x1ac2669c5830fa1 0xa4463740fb81f6)) (q (w 0x1a6408d874099b3 0x42c082868299b7 0x42c08d867a99bb 0x338624587a499bf) (w 0x338e08280ff0cf1 0x338c33d810f0d41 0xb3c0f5813099c7 0x1f1465e4ce585a2)))) (q (q (q (w 0x1a242098782997b 0x33a6209872899cf 0xe3433a84130ca9 0x33ae23f848119ce) (w 0x33b634581190cc9 0x195a653c66b194d 0x19e663486790232 0x31a634f84130fd9)) (q (w 0x1af2674cce90d01 0x11145f14cef88a6 0x1ae25f1c48308fe 0x2e82678c7e708a6) (w 0x31a25d0cc43103e 0x32f2679cceb088a 0x1fb267ac1df03d6 0x33cc5f14cef99de))) (q (q (w 0x33ce3fc87a697c7 0x2d2267bc9590a65 0x2ada5a4c1e5025a 0x5540bd81831492) (w 0x29443d24cf9848a 0x339c1c5880299f7 0x19ea67ec47f0902 0x195267fc1090232)) (q (w 0x33fe67f8659020a 0x1e82427c245109d 0x1f62680c7870b0e 0x1a52681c7990b0e) (w 0x16043c34d05880e 0x1fe45814d078f52 0x1e4c2c087e49a13 0x343611a89009a17)))))))))) (q (q (q (q (q (w 0xa663c282990b95 0x1c2a033c0a900cd 0xa6c58140a9911e 0x293e0968a4e9a1f) (w 0x146e2e2851b0b31 0x812151c2a31519 0x275c1ca8351079a 0xf360088956840b)) (q (w 0x892546c3d907f1 0x11145284225825a 0x1eac502897c9a23 0x25f66758be31886) (w 0x2f8e3d184690fc1 0x27ca689c35d08b5 0x2f544cb4d15825a 0x1c842bf87289a2f))) (q (q (w 0x346e04681449a33 0x34263878d091831 0x34762be857f0fa9 0x19ca68fc5830fd1) (w 0x1f8a690c781071a 0x17b2691c7e70ff2 0x349623f8cef1a3a 0x1f5a646c1551919)) (q (w 0x12b268fcd1d1a3e 0x348c3f24d278936 0x19c45b689d69a53 0x17b2406c675101a) (w 0x5b41984d2b9a3e 0x9140f382cf02aa 0x9140aa8c349a5b 0x1f8c2be87e4986b)))) (q (q (q (w 0x32be65787829a5f 0x1f8c698c5830fa5 0x1dec2c187809a67 0x34de18a83fa9a6b) (w 0x34e60af8005027d 0x2d4e3948b530e41 0xac648b82b10af1 0x11fa2bcc57f140d)) (q (w 0x12ec2bf8bad040a 0x2b0c14f8cbc840b 0x1409f8bb69a77 0x641f9895e9a7b) (w 0x34fe677847e92bf 0x35063f2881f0ce9 0x214496855107f1 0x23844e889009a87))) (q (q (w 0xba427b89769a8b 0x158c11e861f0c22 0x277c4eb859f0ac2 0x252a11ec57f0976) (w 0x19dc337867109e2 0x13de2ac8a1285d3 0x12ba2b1cafb0dad 0x32e2308c16d0306)) (q (w 0xe64678461f8d66 0x1ace23f8483101a 0x10143c98c970f31 0x325e2c58d1f0d66) (w 0x32e6149812b0599 0xb42678c5850d95 0x2d5e09183ef16ae 0x25fa487c153121d))))) (q (q (q (q (w 0xb8c6234d47880e 0x31a422988909a93 0x224633c8be719d6 0x1ae25f3c99f161d) (w 0x1e9232bc6570732 0x2f943c84ceb95f6 0x1f4c2c3879297cb 0x1ad42c386ac9a97)) (q (w 0x1a0420387169a9b 0x120c4cc86569a9f 0x19dc22f87e68caf 0x197440f872488bf) (w 0x354e32b845e9aa3 0x282a6aac9830fb1 0x209c21a4a0b810e 0x209e5a98680886b))) (q (q (w 0x1fe25a9c3bd124d 0x1b7c4248d578046 0x24ca6acc62f0c8e 0x11fc2418cef0706) (w 0x1c9c55f87289ab7 0x2afe01186810e56 0x53a455c29f1155 0x2826aec221117e)) (q (w 0x357e3498c1917ee 0x3002028c00d00a1 0x79467a4c018092 0x89611280ec99eb) (w 0x31c2559c7bf1565 0x11b450b447188e2 0x300e1218c02942f 0x277a476c58111d9)))) (q (w 0x119c4c949df8be2 0x264e0458af888cf 0x252a48ac5f31229 0x118c5bb494b8bee) (w 0x2dde6268c3495f3 0x31a46acc0d11a9 0x84404f40c78926 0x13f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(2,1026919682631073927),(4,9664774160),(17,516155),(18,4381495706021261492624337325392006),(23,5111761493001231498213115187921040),(34,864778549226750016),(40,114910240563337),(45,7674777876552794341512),(49,34458075581661781965504552),(51,255922915839881866282870239558241706303517),(56,544757697290793403921059741836),(57,12416393279),(76,14429708422),(79,6973684499365963677840),(80,4464634536725028732953),(82,8929273572655531196585),(84,6789212565475876470904),(87,117570471193471488694116358),(89,76473450488747293545136322),(99,297137347494716228791800496162),(100,797205861105492048),(101,9135411188751258165245873797788206449078548275226),(106,66801121396443998319747208),(113,2393596707545812392726497765933087),(118,117660630597718),(124,319417849944453044246726025241),(125,702614320642777105),(128,79167052046361),(131,86871082803233),(155,1097763),(156,127008761127081),(157,12483608718),(158,194620672491619),(159,13020487814),(160,13020520582),(161,13020586118),(162,1859718),(165,14905419600110310195234),(166,13020504198),(167,13020536966),(168,13020602502),(175,107214464712872),(177,13429788193594314162220),(179,93469830946951),(181,8412557571908487667847),(190,10603716638),(195,1139512972655624358),(200,12483657899),(203,1393954484703992034737852033073080888092729378),(204,38689205319406831364472861),(229,277328793864097631546246447120),(247,136904701452441),(249,4464634545523806371905),(253,133053390684339),(255,8596934904364990783586),(257,563012083009585200),(258,1427416492866838577283415079489927483971092512),(259,76473745663680668939780273),(262,131952066814064),(274,963872585375948886),(282,12685058214),(286,95792390635008611746370397582143250362000405845786648),(304,1089973376754548905),(305,9187347845151808798750),(306,32989308665898),(307,32989308665882),(308,32989308600346),(322,563016481123033141),(324,1982691),(325,4612230989720588820512),(330,1139516821147680944),(331,6973711525362110013470),(332,76171182000688916748419132),(337,1139516820946133137),(342,1135039612819472525),(344,9150688575523980214422),(349,170161290326065379612711287315088955375650),(354,139104396050625),(372,5111761474865130346972213802303504),(381,9335174029561080512725),(384,4353868498393367126038),(388,247614002861602096447494873094),(389,12027736550504451858438),(390,95),(391,1121523315976560841),(395,9187577559522083479729),(398,963883583378350214),(399,1035941177416278150),(400,69521130771167260737863874),(403,5111783787408652626005323712716967),(406,1035947225669755014),(407,70428415467721786926940354),(408,1089975026021990566),(410,8855486620551492485288),(411,16711983320),(413,136902218080409),(414,118208171393110),(418,76473745650164369412497576),(419,12175256455500821782538),(421,14631403723),(425,4722803379867624931353),(426,2515288693821595332952751874785324),(428,14832845003),(433,72846193342493847952310448),(435,9298023757610624966720),(464,8412670175645416308881),(466,8892357580805304238225),(469,1080978823158759568),(474,282280555275775397087943393298),(479,1089990970954121427),(480,119861130461395),(481,133055538430163),(482,133055538446547),(483,16108011631),(484,8929264569853987307671),(485,113811266027665),(486,1094477524929470599),(487,118210789073046),(490,70428415458710186940809350),(495,1035945575462789254),(496,119860660609166),(498,174242850716089027976749459371851147116575),(503,869295895300268189),(522,2434136767347830231678982132613144),(526,8412692696941886718105),(529,133054732320879),(538,118208238706833),(539,1089954680358510679),(541,1040455773166624934),(555,9335079443521531822237),(556,4722929499351238410332),(558,138553297944732),(559,5111761474865130360475865255182368),(563,4722911471756173189152),(564,4612122917624390877215),(565,517964540790104138),(567,4243161012903637934105),(568,463918595744325646),(569,12349202567),(570,4058639521273291726862),(574,76473561164692741804105885),(578,4169401060405654323217),(581,4169401061505165893649),(582,1884387),(583,14161338519),(608,2454431560583041301546289728946210),(609,562985691509030944),(612,14462751814677760114728),(613,13282196222757367775272),(615,1135039612752363721),(621,9298276032309361516649),(622,1117024664621465768),(623,1080992019110232232),(624,1117020816129196200),(625,1117024664621220008),(626,2596457946619469236292358288793626),(634,2535600817311215543840439949131810),(635,38690238458685345393107004),(636,136355683942519),(637,562985691509096496),(642,138554573168844),(643,138554573168812),(644,138554371711148),(653,2596457950851595156757586291392593),(654,9298276025712023183453),(655,563013731606028348),(667,8892393620597372199057),(673,76171477202632893918806048),(678,134704335896755),(689,72541378911013826168586270),(690,297140974714950986839901093940),(691,614087777443083437230808350782),(692,74962330076179856301416486),(700,4464621029226963394622),(701,1135041812513849524),(708,15053083661530871677014),(711,2596457950851631942132952361041952),(713,3914901230891703697420953219432528),(727,4058770143805837008938),(740,6567811093198391132246),(746,1139516820946329760),(750,968389382431170695),(753,8929206034605851328662),(755,41210733140491665397779388095615729720),(757,4612194978515822813201),(765,4888575734110755161662079082168345),(769,14351864145614343323654),(770,4722929499351238279228),(771,531476438915244054),(772,784731264081845574886296960551078483752411512101595791392),(773,15089887040847405711394),(774,1135044011469701289),(775,14647165183078376472610),(776,127008761061545),(777,14499591248083033849922),(778,3187043),(779,127007485984903),(780,409860555399315487),(781,4612194960923368357905),(782,118208171557006),(783,810742502202245148),(784,1097795),(785,34760676084064395415216207),(786,3187015),(787,14647165200672710262850),(788,14942313105852063088706),(789,15436136550),(790,15052993570294320398402),(791,16241442930),(792,125908511481958),(794,9298248997517256466510),(795,616566985757421333402327842989),(796,16107225200),(797,10470080540),(800,927828394791534735),(801,13466420430076284846086),(803,16644096120),(804,4243174525351855054870),(805,8854914590273574658080),(806,1097834),(807,1589415),(808,136355079839911),(809,508960089509019662),(811,4868164585694710376005914814251040),(813,414381198463688735),(828,702645114417979425),(831,10201645080),(841,810742502202212376),(849,4722803380417313628177),(852,14429708351),(857,2810231495336859307087409217684881082296238112),(863,1134993977985957921),(864,10604298270),(879,12483346490),(881,12885999680),(882,563003285842886688),(883,132504104452159),(884,37783285790007848595865631),(885,13825523790),(886,1121528813870096557),(887,963869287847886934),(889,14630830170),(891,981898531844964494),(892,4464621029226963206169),(894,114363101438023),(896,3948067152569081397327),(897,623996742093014362358575358152),(899,12483616826),(901,1026919683100868776),(903,1135006073687965820),(940,113810863341703),(953,1080983764786307162),(956,927840490828922958),(965,131955220668523),(997,1135043461781430389),(1015,508960089509019718),(1016,126457662546031),(1017,531485236149411907),(1018,531485236149411875),(1019,1026942225639678146),(1020,4612231017211601076286),(1021,544997684231815238),(1022,1117019159009239136),(1023,1117019161626460249),(1024,69518842983037269615321177),(1025,1117024659184681049),(1026,837722313356206107),(1027,1040456871201710257),(1028,4722803380417380745247),(1029,977334450822586399),(1030,41875712504042078660186837703763566608),(1031,8855148803293056737310),(1032,1080977169931051089),(1033,55617155274648418786271330),(1034,10066796595),(1035,74962256293719262833090758),(1036,9039931532844889342146),(1037,9187577558973266985127),(1038,68916778559838786648817806),(1039,4169401061505165950993),(1040,8412683683694915035271),(1041,136354878636151),(1042,5030631831613676567078251488608273),(1043,614090803521065521106926387256),(1044,69521278372141445292343430),(1045,7600851283172822016144),(1046,20106865620908193778685512627303874592),(1047,3948026620722459328591),(1048,131950053400672),(1049,132506722082992),(1050,118211527385238),(1051,36574359983911165934223398),(1052,4464621031426389229606),(1053,38690090871220856651710520),(1054,4612231016111619637304),(1055,38690238206454625577926688),(1056,1121528814205984944),(1057,15571149026),(1058,87421711761561),(1059,14362394710),(1060,16912531580),(1061,4722659249834732945440),(1062,1121528811319943341),(1063,132504104542368),(1064,105563720523806),(1065,4722803382616404000799),(1066,105565599572026),(1067,16913006721),(1068,119859653386330),(1069,707150362641645626),(1070,1097824),(1071,2028448957264014187371642338213922),(1072,1040449725382910154),(1073,15503589546),(1074,58033162122360220509536287),(1075,35667554925223303646330918),(1076,616566985757421325704538464401),(1077,954875284611940486),(1078,4169401059855294529565),(1079,1135043459901522039),(1080,34760196396652087761690653),(1081,869282149525782664),(1082,139101174341792),(1083,15503605910),(1084,1121530462063755417),(1085,292188609947429303471884066854),(1086,136353804116064),(1087,3579091739248066830368),(1088,1135013221050491004),(1089,113811266027679),(1090,14315123807345938333762),(1091,7121253952754528780384),(1092,1117010367815278650),(1093,1117010365936230430),(1094,1080977170870689822),(1095,15369437304),(1096,5111781300645142274381773955407966),(1097,842260551895662682),(1098,14430003350),(1099,113810125045910),(1100,1117025761380720704),(1101,132504104698040),(1102,9298280537558256320614),(1103,1085489020191482032),(1104,1139547611231748312),(1105,2072803),(1106,16913465473),(1107,16644964481),(1108,16644571265),(1109,1085473624679514269),(1110,1139543209829310624),(1111,131951999442974),(1112,15571148998),(1113,15503540366),(1114,1035941174596984862),(1115,8929260079443331440723),(1116,8929061886975671803965),(1117,4722803380417381130272),(1118,864793938631483456),(1119,15503745190),(1120,9150675058121249792105),(1121,4722659247634971361311),(1122,14429634694),(1123,1035945575864721494),(1124,8596759261228663439377),(1125,63228831621216),(1126,14697627706),(1127,3948013104425213616154),(1128,139101174431917),(1129,981870487116439579),(1130,9150670557827942449320),(1131,16107036775),(1132,56523443995662095878242367),(1133,12953395342),(1134,133056343752823),(1135,8486340030308973068315),(1136,16711983288),(1137,626472924550663518751311913154),(1138,8855414550312466382990),(1139,138553096110173),(1140,38690238458686994794610744),(1141,1040445326732312755),(1142,4722911482202070384665),(1143,4612194985665601749034),(1144,4722929496602325114972),(1145,65289669010057027776749704),(1146,113808983597127),(1147,138554371571884),(1148,4722929492202868924445),(1149,12483412103),(1150,1135041810500378803),(1151,6161744005855072501830),(1152,1089973376754548902),(1153,1121530463741477014),(1154,4722929494952654897212),(1155,114363102060679),(1156,102266393952422),(1157,6530723898583773806624),(1158,569510450753863020395029332010),(1159,623994624701744423106663227548),(1160,76171218835662161023672476),(1161,8892357580805304344770),(1162,563013732344274973),(1163,1117027414004408500),(1164,15503655062),(1165,38688024583653332080656413),(1166,562982392370028573),(1167,5030631862444568712879144415256624),(1168,132504104698025),(1169,797205857883873312),(1170,12684992654),(1171,118211594018951),(1172,10671546454),(1173,950324400279535666),(1174,118209849475225),(1175,1085497268072218825),(1176,11141234737),(1177,596749969572003694444901236792),(1178,436899197540114461),(1179,120409408667706),(1180,37783396492999085888364600),(1181,118211594215559),(1182,1026942225639629000),(1183,972895730301157543),(1184,806209212203679826),(1185,299617157062000762277652652070),(1186,5111783787408652626005325860470984),(1187,316950433453563861359129321528),(1188,9150670553427144474797),(1189,4464621033075992485936),(1190,106664641618063),(1191,1085473625619144864),(1192,563012083009781840),(1193,4612194984014454849553),(1194,106115020226720),(1195,133603213492374),(1196,72845492303137862524829848),(1197,4722929492202801815581),(1198,138551351058529),(1199,119310837670039),(1200,136905573990569),(1201,4612095881731566354463),(1202,4722911481653858385982),(1203,4612217503663067480126),(1204,4612217503663067455550),(1205,127007620407462),(1206,4464404833902378024992),(1207,959381633421082768),(1208,1121528813870252208),(1209,869298094524833945),(1210,3468402267055859392543),(1211,508966138433773641),(1212,9298244508218461757648),(1213,4058765635258407313450),(1214,41875712444610678027329801704964866080),(1215,3579064710501799034897),(1216,3948026620172099510298),(1217,4722911478904609554494),(1218,716156463458951310),(1219,517963990832963654),(1220,508966138500882511),(1221,33249039131134402605752334),(1222,33249039131134402605867025),(1223,5030577379783549371770502243631136),(1224,132506655146153),(1225,118209446600734),(1226,1035926881885814886),(1227,38690238350587407987572768),(1228,38690238350587407785787421),(1229,9187577559523492823249),(1230,13020627103),(1231,576525630872207419),(1232,981899081869263046),(1233,118761685926023),(1234,113813011087441),(1235,114363102478471),(1236,136905573990553),(1237,128106058031264),(1238,69521204589670402503540930),(1239,13356171399),(1240,8006463442074871758880),(1241,3468402267056396263455),(1242,4243215057748501389391),(1243,563003285842837578),(1244,2515308503280075497729613917339700),(1245,38689795628729639025442895),(1246,1121523315976634537),(1247,102815948218510),(1248,136904701657257),(1249,70126220951341723301773506),(1250,127008761307271),(1251,1121530463808970936),(1252,1121530463808970968),(1253,136902151028886),(1254,963857741700538454),(1255,1080992019110232231),(1256,5111783787408652626005323712725159),(1257,9150553451042149302470),(1258,1135039612819472588),(1259,544999334170386520),(1260,4058644027621698166801),(1261,35667259750294327170621519),(1262,3468402267055859392541),(1263,4612194985665400414285),(1264,38689205319407381657427999),(1265,76170370100738250951098392),(1266,1040450275608510671),(1267,65289927304959721206308938),(1268,1121528814205984976),(1269,136905573990593),(1270,4464548950739855573017),(1271,9187573055923462799573),(1272,4243188036700694306842),(1273,869289846577012881),(1274,596758433233301061579059953696),(1275,38690090871222504912330777),(1276,76171514199764864455123152),(1277,1040449725516660871),(1278,4353954082181329248338),(1279,106113609998385),(1280,569518312424587249826945106114),(1281,13020561578),(1282,9150566928848098377817),(1283,531486884946894910),(1284,316949224417041257690812653593),(1285,87971601719431),(1286,4612231017211802476632),(1287,4243246592293017018442),(1288,6825871803763126566944),(1289,4722929496602325114940),(1290,87971601694855),(1291,481935193277063238),(1292,136904768684225),(1293,106115489833113),(1294,133053390438535),(1295,7383104138712932523469848743329835),(1296,4722659249284574347289),(1297,119861331779735),(1298,8929206035155875692742),(1299,1085494518957662409),(1300,1121523315976626377),(1301,132506990485680),(1302,105563720646689),(1303,1026926829993599118),(1304,127008023134343),(1305,495454789460271181),(1306,3578961118364319547423),(1307,4612231017211802509404),(1308,70124486732194071539032209),(1309,65289927314005957083865224),(1310,9150666051479267508390),(1311,508960090113040416),(1312,6825871803763126665248),(1313,127008090284167),(1314,1085495067505197165),(1315,38690238458672699398389817),(1316,133603213639846),(1317,33249408066022474269712398),(1318,37783396411919996259926045),(1319,1085473625417687185),(1320,508960090381475872),(1321,972895730502123655),(1322,136902151209136),(1323,133053390569622),(1324,1089998115900219527),(1325,13020422201),(1326,9187505488733838868674),(1327,11342585998),(1328,70126220951343373106135234),(1329,9187505488733100589209),(1330,623997044361412295409798979800),(1331,1121523315305537689),(1332,139104932921525),(1333,1117025214578606253),(1334,139104932790453),(1335,136905372663977),(1336,127008760782983),(1337,136905506881717),(1338,38690238436166247341891675),(1339,106115422945453),(1340,1026919682631098536),(1341,106664977285279),(1342,9187568539678377894089),(1343,13020283014),(1344,35667554925223303713710150),(1345,4612194984015327404061),(1346,481939042305957930),(1347,623996742093045888653330841768),(1348,123616834470152191827386402),(1349,7342335626572550955106),(1350,1103500120501665942),(1351,136902151209120),(1352,4612194984015663161404),(1353,1135039612819472587),(1354,9187564043225576104141),(1355,1085495067505270953),(1356,8523377664984039940300),(1357,8043748804420351656137),(1358,1067459226371465376),(1359,127558852591751),(1360,133055538471123),(1361,517972787932479526),(1362,119861331747017),(1363,1139547609419415733),(1364,9150634525731381903510),(1365,4243165518152532975645),(1366,851282595966926990),(1367,596757225045801650684908077250),(1368,1121528813870399686),(1369,1035934029248340070),(1370,1135041812513890484),(1371,76171514204269011489194164),(1372,1121523863249158325),(1373,4612208489314705178653),(1374,87971601784974),(1375,623996742129709650333498073144),(1376,101167016435847),(1377,106115020071065),(1378,972895730904776839),(1379,38690090632494337507975193),(1380,96768164503687),(1381,4095614081911188873233),(1382,132502560841870),(1383,119861331804371),(1384,16979951787),(1385,132502292406414),(1386,114363102445727),(1387,13893132447),(1388,6530723898583639588896),(1389,869291496448450713),(1390,106114214731921),(1391,117657945710681),(1392,869295895300276381),(1393,113811265994897),(1394,7969961801734012715143),(1395,1085497266528559277),(1396,3948026620722459303962),(1397,1121528813870399654),(1398,4243246592293017018410),(1399,711654512695975969),(1400,127006613635248),(1401,102815478538382),(1402,4280162597888548397106),(1403,7084252339176946802713),(1404,4612194978517701885969),(1405,563012083009683516),(1406,8855274911783164182555),(1407,4612194985665668907088),(1408,1089968424253653008),(1409,1089970077414260850),(1410,1026926829993599111),(1411,8412589102054218555569),(1412,13893042335),(1413,103916332515494),(1414,1026919682899542184),(1415,837768498281513018),(1416,87971601784967),(1417,810742502202261534),(1418,517963990832963606),(1419,37783101309046415134425105),(1420,544999333566079032),(1421,864790096045736000),(1422,7084391996402309595200),(1423,105563787747392),(1424,1135039612819210412),(1425,11946631303),(1426,34760676079558595959185450),(1427,113812339548224),(1428,87421443252359),(1429,1085474174435377311),(1430,38689205319407381053177873),(1431,4243188036150669582362),(1432,1139547061341700269),(1433,133603548201018),(1434,12886270016),(1435,14429864071),(1436,409875400350056474),(1437,32342344752912631104413710),(1438,8523413693231168536710),(1439,12416532649),(1440,414381199336292426),(1441,87421510402183),(1442,11946606727),(1443,1139543210835968173),(1444,1121502421430018193),(1445,11409670279),(1446,4722659249834733010976),(1447,7933045822529712865423),(1448,896279553872953431),(1449,1094495120403849351),(1450,74962256289192568494178360),(1451,58337533813955978717274170),(1452,7084387492802749333567),(1453,102265722757255),(1454,4722929486155488034848),(1455,837755298839748666),(1456,4464621025928226742289),(1457,10671480848),(1458,102815814172822),(1459,119860996235451),(1460,37783396411906800039993369),(1461,623987672012961320921486524448),(1462,9298248963432396005392),(1463,544999332492337208),(1464,927820695659610193),(1465,878308042290372780),(1466,103916399698089),(1467,1121529364297031849),(1468,752189109372567687),(1469,37783396492999086156800060),(1470,1080950780377014302),(1471,594273483849931492667354218528),(1472,127008761053319),(1473,6899893028267926626334),(1474,86871150551070),(1475,1044962120163614886),(1476,11812397191),(1477,8154438232074015719456),(1478,752188006639427614),(1479,4612231017210728382493),(1480,101167016583339),(1481,3894668354305272384229498044219424),(1482,8892141388778314014750),(1483,47757292772742109233397790),(1484,1139547609419653289),(1485,1121530463741477031),(1486,9335174027362191507637),(1487,33249408052505077646352398),(1488,5111761497230848197558024419344416),(1489,69521278372141447976697990),(1490,932351787843059878),(1491,4243246590093725286470),(1492,131957033476281),(1493,9298140884736309698590),(1494,4464548966684519170080),(1495,4612122919273658318877),(1496,563013732679901244),(1497,1103515512053415966),(1498,1121502422638133421),(1499,136902151127206),(1500,4243188036150669828125),(1501,1022423230701764780),(1502,9150422813659485626426),(1503,118761685573767),(1504,1116976279464910935),(1505,1035929630999887936),(1506,76473745650141829424029863),(1507,12483346495),(1508,136349643120727),(1509,106114684625056),(1510,102266393952425),(1511,12953395360),(1512,864740062561566745),(1513,139101174407344),(1514,136353804386393),(1515,9335079428126758240424),(1516,1134975281925840971),(1517,134702523916454),(1518,9335079428127429361836),(1519,10067427414),(1520,8523413690482456576143),(1521,76170369893572667555184671),(1522,117657945587801),(1523,460568102622480757045483913310),(1524,65893541236683935987580992),(1525,15906324651),(1526,76171255463388995918684186),(1527,1067466923623973023),(1528,106663299440782),(1529,130304611582118),(1530,10671480928),(1531,76171477310752275358351477),(1532,106115490029744),(1533,873799493920940175),(1534,15503655090),(1535,517963990765748250),(1536,13892706334),(1537,136904768397462),(1538,1094501715057696903),(1539,106664977285254),(1540,8412584596256037666984),(1541,9150675063626660118694),(1542,16175112368),(1543,9150670557827808231591),(1544,9298194954321929101383),(1545,8523422685585539956886),(1546,15235195059),(1547,9150675051523911401534),(1548,1116991675178483832),(1549,106115288670328),(1550,124806650757288),(1551,1117024664487215272),(1552,1026923531391565992),(1553,810742502202335366),(1554,4353949574183386759218),(1555,9298249016208954138736),(1556,9150566931049000927325),(1557,13087531094),(1558,8412584596256037666983),(1559,869298094524948647),(1560,136902151209129),(1561,391858252256108566),(1563,8006783231187412508806),(1564,9298280542513306992820),(1565,127008022921375),(1566,1089998117779488927),(1567,136904432885932),(1568,98967590600810),(1569,9298140877039728304144),(1570,4243233079294843084879),(1571,13020627078),(1572,8412589097106416173224),(1573,1121497474366013608),(1574,139104932995265),(1575,569508637365048019613859307578),(1576,1139547611231748280),(1577,8486484121854260568154),(1578,981897975645864011),(1579,65890700384057787301945423),(1580,3948017612972643278879),(1581,1085466478055358632),(1582,98967590600800),(1583,70376663924798),(1584,8928908745346887942176),(1585,119857237508189),(1586,134703060787329),(1587,10603733055),(1588,9298275989428407902297),(1589,270248416590946333),(1590,106115489857681),(1591,869298093786661009),(1593,122408351372412926619615298),(1594,4612122903329330561041),(1595,123315045737123898500644930),(1596,837770697841623155),(1597,38689205319407381455831065),(1598,87971601793169),(1599,562985691509096480),(1600,76171514199765414411894955),(1601,563012083009732650),(1602,117660630130774),(1603,70376663924795),(1604,563014831989858363),(1605,4058770143806306869327),(1606,1089998115900424361),(1607,576527280676577368),(1608,963876433666711638),(1609,11812552743),(1610,1121529912375124149),(1611,188590895143649567186205402670243697253077011459981344),(1612,132504104640691),(1613,1035945569489346646),(1614,1121528813870317752),(1615,15571148995),(1616,133056478109862),(1617,66498926925102680015872140),(1618,576525631073640507),(1619,810742502202146832),(1620,9187564043222958579883),(1621,6825858310556631916575),(1622,1139547609419653304),(1623,1117025762320244814),(1624,133605092663449),(1625,495439394216599566),(1626,977344347165614102),(1627,702640713217089569),(1628,7121285486749087408281),(1629,1117019162029252638),(1630,1080962878159519856),(1631,539769061058762446553242501160),(1632,1135026959979126877),(1633,9187573055923462537397),(1634,4243233078744013488178),(1635,1121529913448792245),(1636,65893541236683935987531798),(1637,7084252339176946802719),(1638,7084252339178893434944),(1639,9335174030110903369933),(1640,1026919682966642856),(1641,126451824091242),(1642,9335169500120178032760),(1643,138554572284001),(1644,869297544030847121),(1645,8855301930079440609313),(1646,864774697848676383),(1647,711652310518341665),(1648,594277108893243267390155989009),(1649,711654513232846881),(1650,72844901921771755282858136),(1651,9150512885652569923662),(1652,9150422813660022513722),(1653,72543592520302671315025980),(1654,7895891089862395871265),(1655,9298275991627162722397),(1656,963857189662777374),(1657,599228870083524064802945843262),(1658,869293696008462448),(1659,596758433196655324194147631256),(1660,9298280515572252156073),(1661,72543592394193635277135904),(1662,5030631855189759344536765025976352),(1663,711652313672720417),(1664,1035947775424913498),(1665,1135033564296872055),(1666,8486186877131357364311),(1667,1117012568717582426),(1668,5111781311526360184714160065200190),(1669,1117024663345487984),(1670,1089975026156241062),(1671,73147133381172415805235314),(1672,4612194978517702271008),(1673,1135028616763703505),(1674,106114483200145),(1675,5030567465986332482738639472386080),(1676,1117019163908300858),(1677,15235473559),(1678,133056342990967),(1679,136355684073591),(1680,8929151952371149709393),(1681,623994928666900496129758838846),(1682,2810231495336656299767783151488848270121746464),(1683,127008962789574),(1684,623996742129952822724016193598),(1685,74962330076136974676901950),(1686,1090003616478535849),(1687,1117025764601946224),(1688,1080990362393010288),(1689,1090003066655006832),(1690,1089997567486255182),(1691,1040450275608486038),(1692,1026919682631073959),(1693,72542670471362901456396400),(1694,616563055494043405058103935144),(1695,5111781285532536367389752655806496),(1696,614090800347928272616706211872),(1697,1094493471136743577),(1698,623997044361407791257596919988),(1699,29319661214942590274838545),(1700,13624606854),(1701,1080990368768385136),(1702,1035945572509343772),(1703,7896044216647773003834),(1704,594267439220693806283361828896),(1705,5111761478492498133144509994434592),(1706,623991297757384495477979594814),(1707,4612231017211601076283),(1708,76171477310755571342622814),(1709,2810231495169407550176071772320884415370035232),(1710,1040433230359224454),(1711,41875712504023942633178422344065474616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35721aac49506a9 0x161c4ed4493810e 0x18de0ad8636892b 0x2092434c15b10d1) (w 0x118c324446588ca 0x20962bf859e8c93 0x6624edc249156d 0x23844e8419988c6)) (q (w 0x163e2ec858e88c7 0xba2193c8e1064d 0x17e423342e991ae 0x235e286894a88cf) (w 0x28d2236c46d15d1 0x30341b1494b855e 0x21a60f1886886c7 0x163a0ccc0ff0331))) (q (q (w 0xbcc4b7458f8bca 0x187c278891492df 0x310465e870f17ee 0x27460438140922b) (w 0x178a406c3991019 0x29e22f1c927002a 0x27c43174a358346 0x29c4498c63108e)) (q (w 0x263e011898e93e3 0x2ade32e81190d01 0xeae1bf83ab0701 0x1752574c1e51795) (w 0x91405245d5847e 0x2312052caa902aa 0x2f2e04580f308e6 0x1dda61ac4f10f65)))) (q (q (q (w 0x355c38d4c5798ae 0x31c64cf871a98c7 0x1c926abc4f111ad 0x2ef438b4d5d933e) (w 0x1c6422686a49ac3 0x359627c8be69ac7 0x359e2cf87f909b5 0x30626b4c2451ac9)) (q (w 0x30626b5c29b053e 0x2c0a6b6c291051e 0x30626b7c291051e 0xa6c1664d718536) (w 0x1edc3fc87ba9ae7 0x35de11f8d089aeb 0x33e40af80a91a79 0x924470858b051e))) (q (q (w 0x60c4ed4cf9834a 0xe3c23849db82aa 0x1cac6b18afa9a7b 0x181c3a64d798b72) (w 0x35e613d8d788c0f 0x2ef65de883b0e41 0x208c56f87fd0b3d 0x1409f8b3c95bf)) (q (w 0x2b43d0415f82be 0x5941984d7b8d6a 0x74c16781551afb 0x315c3d84d7f848a) (w 0x1c6a62bc7890f6e 0x156428d498f931e 0x1eec3da87b30406 0x13e40df86b318c2))))) (q (q (q (q (w 0x48c473812901ee 0x317228dc12717aa 0xbb40a14d819abe 0x3a4021802f04f2) (w 0x35da017c18f0372 0x357e1188c5d1abe 0x348a4c7c023131d 0xbc4c786b315be)) (q (w 0x2fe416782311abe 0xf1c6bf80f70a36 0x49c5ea81230252 0x146c6a987b88a37) (w 0x48c093812917aa 0x73448a451b81ee 0x73461081f50f5e 0x1ed451b87b28d67))) (q (q (w 0x9e256fc7bb0f6e 0x3063598b910182 0x1ee43cb84650ce9 0x1c5c438872688cb) (w 0x30438d86a50e32 0x306473802302fa 0x11940608c9715bd 0xb2c1e380f711ce)) (q (w 0x2bd43df40c183b2 0x7b461087cb0f8e 0x1ecc6ab87b08d67 0x1a323e5c7bb0f6a) (w 0x117c3728c4319c2 0x2f540df87cb08fe 0x21c46a087b890e3 0x764060812b17aa)))) (q (q (q (w 0x11fc62b40c181ee 0x3dc0c781b90082 0x359c691487191ce 0x13e4438898f18c2) (w 0x2f5411883c701ee 0x1e4324487191ce 0x1e5c36d869d0f52 0x357c43887e90f72)) (q (w 0x91c5ea83c70262 0x2db42428c2690e3 0x284349448596de 0x2e8424240a197ee) (w 0x1ed450687b0890b 0x33ca56fc7bb0f6e 0x2b7c242845f0dca 0x150c3dc445f878e))) (q (q (w 0x2f54438812d08be 0x2fe41678231048e 0x35fc07b851b0182 0x8c2de8d508183) (w 0x308435987c288bf 0x1f2c22f85ec8a37 0xf1c07b84f917aa 0x354a22fc1d9037e)) (q (w 0x150e4b982cf03b2 0x13c425d839915fd 0x1e4c3c8878f0cca 0xf1c2a184050f32) (w 0x150e46682cf03b2 0x150c0118c970f95 0xf1c07b845f12e6 0xb3c0ec81bf0182)))))) (q (q (q (q (q (w 0x207c0958bc888bf 0x1f9433a846519de 0x76422f87b90f2e 0x209a22fc0f7059e) (w 0x348a2a1c0230b7a 0x3dc2a18483101a 0x150e5ea8231078e 0x91c11885bd157d)) (q (w 0x3dc2a1812d1a4a 0x150e1238bd5078e 0x15643fc87fd1631 0x150c3dd87b70f6a) (w 0x20322a1c231078e 0x11fc2418cef025a 0x2f542a187b90fca 0x3dc060845f048e))) (q (q (w 0x3066bf8289183e 0x1c9432e881f0e35 0x101438d445f8046 0x8c22f85438e2e) (w 0x1f4c28a877e8d67 0x359c46047fd8fe2 0x355c390480d8b3e 0x21c6391872b0e4a)) (q (w 0x325a460c99f0e51 0x187c5fb870f1576 0x9ec147829118ba 0x17ac35248cd878e) (w 0x1cac392871b0cba 0x318c3db45eb8046 0x23342f58c970f76 0x2aec2f645eb878e)))) (q (q (q (w 0x317430f8bf70e1e 0x13e4149828f0522 0x293435248cd84f6 0x8c38b872b0e36) (w 0xf1c27c85ed12e7 0xa7c5f34a4d81ee 0x13e44668a4d0536 0x33bc2e548cd878e)) (q (w 0x13c46b587ed0f72 0x23343f687e50fbe 0x8d419848cd84f6 0x35fc466833182e2) (w 0x32f2060c0c1058e 0x31045fb870f1426 0x233613d828f0522 0x284e0b888bf15e1))) (q (q (w 0x6e410e80e904f1 0x303458681a3036e 0x226c0ed823f11aa 0x14c49940e99242) (w 0x8fc6068b0d137e 0x4c467281db0462 0x30449084f901d2 0x34fc3dc493397aa)) (q (w 0x24ce07b8bd51266 0x1b1a526c2471135 0x211c3b4868708de 0x87413c8a0310b6) (w 0x68c0db893302de 0x8fc46a8c0d161a 0x97c074889b03b6 0x3045268bd51242))))) (q (q (q (q (w 0x8c55f871a9267 0x2b7e6ad8d74957f 0x1f843ec8c111545 0x2b7c21188c711d2) (w 0x15a43cb48c789f2 0x48c0248abf118e 0x15a60b08bd501ee 0x14d41c184831ae9)) (q (w 0x1b523cbc59f0972 0x14443ea48c7971a 0x14443ec47d58fba 0x326c3c84aa38fc2) (w 0x1f544748aa295bf 0x159c3ef47978f2e 0x6e42b486e70f2e 0x303458681a3036e))) (q (q (w 0x76c118823f11aa 0x3dc27c89331136 0x3045268bd51242 0x12dc1bc8b3c8acf) (w 0x68c1448a710a66 0x6dc0dd8c0d161a 0x226c0b881db047e 0x159e06089210ace)) (q (w 0x3046068d7d1811 0x159c14782c9058e 0x1e5e54388d48ad3 0x23a63d885150eed) (w 0x24ce46a81a90f2d 0xb1c2b489110592 0x2c322b4c0c10ace 0x15a414d829f1afa)))) (q (q (q (w 0xb1c19882c9181a 0x24ca060c0c10ace 0xa2453843319222 0x15a60508c5c8acf) (w 0x8fc60d83c71a12 0x7340e982d10462 0x3422466c1d3119a 0x317460c83c70142)) (q (w 0xb541488231048a 0x286466895505a6 0xa3c466c91518b9 0xb541688a7703a6) (w 0x28f2050c0a1048e 0x22fc1448b871356 0x20f465e493382e2 0x7345e18bd51102))) (q (q (w 0x8c411f81811836 0xa4c16882d31436 0x30415989330142 0x35942868cbc8143) (w 0x74c159823f1786 0x19e43e54933839a 0x43c23245eb8bd6 0x1ee467786bd0d3a)) (q (w 0x6fc49982d10bd6 0xb422f5c1d903a6 0x126460e8807047e 0x19e60e681d3183e) (w 0x1b3a3e5c6b30bd9 0x3ee577866901f6 0x1f2c3dc8cef08c9 0x1f407d84f9078e))))))) (q (q (q (q (q (q (w 0x91c16882ab013e 0x7640e686790bd6 0x1f7c6778904813f 0x34a440687b90fda) (w 0x2afc13d84f9078e 0x91c0d0886317aa 0xb4c16a82ab0462 0x2aca04fc09f12aa)) (q (w 0x32f460c8bf713ae 0x2f5449982d10536 0x19e40e681d3013e 0x2acc20289d681f7) (w 0x34ec62e8c1917ee 0x3ec50d8c911586 0x27c0e981cd0cf2 0x14343df8b0c81f7))) (q (q (w 0x2eec6b48cbd183e 0xb4c16a829f048a 0x28404f80fb12aa 0x355c620409f8182) (w 0x32f40df80a19566 0x69414780fb83a6 0x17ae4068d2888cb 0x213c0ed895518b5)) (q (w 0x7844a482d28f97 0x30404f87cb02b6 0x220432b8c5c813f 0x3060e681d903a6) (w 0x117c32bc3c70bd9 0x27c2dd81d901ee 0x23a406cbd51046 0x7dc113822902de)))) (q (q (q (w 0x302482c023161e 0x74c62e86ef080a 0xeac5b840c1839a 0xe0c1cc82ff067e) (w 0xcfe25d8525094e 0x1c9435c80670dad 0xcfc17443ab8fce 0x1f6447887d085d3)) (q (w 0xf1c2ab83ab05d2 0x24c2dc821b11ce 0x5840d88095012e 0x3040fb82270452) (w 0xb2c0df80f70d66 0x74c26e882303b2 0x4ac093809f0b76 0x8c0334093901a))) (q (q (w 0x306467786bd0db6 0x24c3dc87ed0e52 0x3dc40681270256 0x16ec0e681d30596) (w 0x153c1134067813e 0x74c0338c1f02e2 0x19e164809f0596 0x1ca438b8bbd0e49)) (q (w 0x91c2f688230046 0x19c2dd82cf0462 0x24e04f83c71046 0x2c3c38a81651749) (w 0x1c6c14d829f1312 0x1cac278871312e6 0x12ec01187230e4a 0x8c39487250e42))))) (q (q (q (q (w 0x27c2dd806701ee 0x208c2f68093058e 0x10143cc4093878e 0x33bc57d40958f76) (w 0x1ee43f687e50fbe 0x1c9447787228183 0xba601185e90e56 0x2f8c02083990cdd)) (q (w 0x143c285877d0f66 0x1ed44cb87a4867f 0x22bc5ea833f0fce 0x345c43e433f81ee) (w 0xcfc2f6886f1a0e 0x153c117849305d2 0x91c1228c1f090e 0x6dc57881890322))) (q (q (w 0x5c42dc81bb117e 0x16ec07b80670126 0x35e41684067813e 0x2d5c48240938e46) (w 0xb5404981d3039a 0x1cac394883d0462 0x8c3908d610e4a 0x24e04f85bb00ce)) (q (w 0x6dc12281a1161d 0x5c4578895505a6 0x8c38980930cf2 0x24e033809f0b76) (w 0x17b2102c2050fb1 0x282049c8230126 0x6fc0e981cd0536 0x35c2050c2d505a2)))) (q (q (q (w 0xb5416881d3039a 0x5c458582d285d3 0xbcc012433f8cf2 0x15542dc83c1159e) (w 0x8640fb82171646 0xb540ec81d305a2 0x2841554025848e 0x944408cbd1832)) (q (w 0xb5416881d3039a 0xf1c2468093048e 0x27c2dd8067067e 0x76c198889a804b) (w 0x1c6c59d871480cf 0x1c6409480490cba 0xc401186e70e46 0x6e454e88230bda))) (q (q (w 0x91458688d50346 0x76c6068067047e 0x1e5c0bf89088127 0x1b9c2f640a19642) (w 0x208c04988ab0246 0x1c82049c1db0142 0x1ada0bfc7230a22 0x1e8a10bc6b50a22)) (q (w 0x85a198c7a10a22 0x85e1988aa312b6 0x1bd43d8844b0981 0xeb4241842f0eaa) (w 0x158429a85550706 0x167c2ce84b90aae 0x265c3dc433f850a 0x231c5ea80b5067e)))))) (q (q (q (q (q (w 0x5fc19882170246 0x226c07b8231043a 0x24c0d48aa305a6 0x64c53584ef17e6) (w 0x16ec0ed85b90142 0x27c0128823091a 0x2e24602822e8127 0x76c10bc1710376)) (q (w 0x6dc45f833f8282 0x9404981db02e2 0xa7c0504093813e 0x16ec0ed889b00ce) (w 0xeac0ed8a128757 0x27c0128093048e 0x1eec27b87b2804b 0x1eea049c7b70f6a))) (q (q (w 0x2c184409f8bce 0x1ee2005c7fb094a 0x347c3db87b5013e 0x2332184c231013f) (w 0x8a411681f502ca 0xbc48a44a794ee 0x91416582c7013e 0x4a42538231047e)) (q (w 0xc22017c08b0246 0x10d402480b71122 0xbc5e580f301de 0x274a017c0250116) (w 0xf8404fc2e105de 0x89c0d88c47091e 0x74c28d8b370452 0x9bc1e581308597)))) (q (q (q (w 0x16f416582cf0526 0x111451b42cb94ee 0x1934424862f0c72 0x6b413c885d10b6) (w 0x97c28d8b37044e 0x1e0c58b86748613 0xc243f687e50fbe 0x74c0ec82c90262)) (q (w 0xb261658a77037e 0x18ec4248b690cfd 0x59e28d826b02ce 0x1c3c3498b690c3d) (w 0x24c0b3822702ca 0x304149828f04f6 0xb3c13d82930262 0x29dc01780250592))) (q (q (w 0x11946b6409381ee 0xb5414781d31102 0x20f2049c09305a2 0x32f43498c5d0826) (w 0x7345e18c1b1102 0x91411f82310566 0x6dc1108bde8183 0x5bc0254167808e)) (q (w 0x6e41f18167036e 0x16f451242c9831e 0xbc417b831f084e 0x13401d81ab0a0a) (w 0x63c0dc82c90082 0x8fc11882d31b02 0x15a2026c0c1048a 0x8fc118804d0522))))) (q (q (q (q (w 0x30a467e404d848a 0x16f40dc812d0082 0x414169818f0592 0x1fb434e8d6d1832) (w 0x914060804d0f72 0x940be8093047e 0x73407d402f805e 0xf1c01785ec809b)) (q (w 0x1efa017c5bb1a3e 0x2c0c65e8c211286 0x29dc0b28c191882 0x8b40b081f5078e) (w 0x24b40fc8d1f010a 0xbe012802f048e 0x21c2026c04d1101 0x347c32b40938046))) (q (q (w 0xbc0df80930183 0x18cc21483468127 0x63425f860f0b7e 0x148427383930316) (w 0x80c4a981fd1906 0x306433a848909e2 0x1f943eb87290fbe 0x1fa438487c90fda)) (q (w 0x74c0ec81cd0126 0x24e01783c7037e 0x1c9c3928b7b0e45 0x82c0fd40fb8046) (w 0x9ec07d85ec8357 0x204a07dcd1f078e 0x1f6426d84890356 0xf1c3f587e70fc2)))) (q (q (q (w 0x12f442f41ab9a3e 0x34340b084a5097e 0x157c2ae8a330316 0x12242e385cb09d2) (w 0x1f5c39487df09e2 0x1c243b587c90fca 0x9ec0d580fb0fd2 0xbc68f83c7059e)) (q (w 0x24e439040938126 0x8c39587270e4a 0x8c401783c70bda 0x347c4608d1f0126) (w 0x50a049c02f078e 0x3ee113822d011a 0x358a0d5c71302ca 0xa7c164c5cb0b72))) (q (q (w 0xb3c13d81ab161e 0x1c8c2788093009a 0x9401780230e56 0x13c40df88d68357) (w 0x9ec14d82c88597 0x24c0d582cb059e 0x8c395872309e2 0x6ae1e385ed005e)) (q (w 0xf1c0d5899f0e41 0x31cc3d841ab805e 0x171c2e282870296 0x1bec2c684c7098a) (w 0xa142bf87bd0eb6 0xa162dc87a08297 0x1ec2164c8f9089a 0x4b434a866d16c2)))))))) (q (q (q (q (q (q (q (w 0x52c290412b8256 0x6fc278857f0e42 0x1e820a5c57f0fa2 0x2bec2dc87b1088a) (w 0x1f440a582cf04f6 0xf1c0d5857f0fb2 0x35720a5c093005e 0x52c0d5c7d30afe)) (q (w 0x1320a5c02f078e 0x2d52026c14b047e 0xbc0a582470462 0x1ad2165c3c7133e) (w 0x4ae2bf82c90256 0x1c82164c2c90d69 0x4ae278857f0256 0xb4c4ca829f0591))) (q (q (w 0x1c843e884f10256 0x134165857f0fb2 0x91411f8093005e 0xbc1e381ab0296) (w 0x23e42dc8c28809b 0x16e43d4412b8d7a 0x3dc3dc8af90297 0x306468a86750fda)) (q (w 0x1ca20d5c23f048a 0x1f943ef84f10256 0x3243f6412b8fda 0x3263f286750732) (w 0x9ec57d84450295 0x4b43dc80c9059e 0x32617487e50fda 0xb4a0a5c1ab0fc9)))) (q (q (q (w 0x306414f814b1836 0x4ac064823f048a 0xbc049804d0fbe 0x1360aa8260805f) (w 0x24e14f81cd059d 0x307a064c2451919 0x74c578412b8512 0x22fc095814b848a)) (q (w 0x8ba095c02f02e2 0x307c095854f1a36 0x940b888bf0296 0x2a6c270402f805e) (w 0x14d43cb85bd0a02 0x2b82095c95919ee 0x91c16a41ab847e 0x554122890e84c3))) (q (q (w 0x3024074894e853f 0x267411f8245161a 0x3a60ed8c0d1856 0xb2668f8b970da5) (w 0x8a2165c331182d 0x2141238a4d04da 0x4ac02088da85d3 0x4ae1f180e903b6)) (q (w 0x1444184c5130ef5 0x145437443478bda 0x1df43e887b30fc2 0xba4098812b068e) (w 0x16f468f82c90596 0x941f180e90dce 0x594113412b805e 0xb261638c0904da))))) (q (q (q (q (w 0x6e40b781670095 0x4ac51a812d036e 0x248444d8bf911aa 0x3a40ed8c0d0592) (w 0x3a601283e3005e 0xbc074894f0f95 0x20d45f783a881d3 0x4a405285351066)) (q (w 0x14d2095c1db0116 0x6e409880a500a6 0x2fcc0d182470442 0x235409580a100ce) (w 0x9407481db053e 0xedc5a74067805e 0x14d441a82fd0752 0x6e41108895014a))) (q (q (w 0x24c0d1850117e6 0x30342df80a114d6 0x91402640a583b6 0x19c09680a48257) (w 0x19e017802501d2 0x23540338a9d0f95 0xbc0ed80e90256 0xee4546855480cf)) (q (w 0x2aa429a883505fa 0x2fcc110821d112a 0x2841228a6b0a02 0x19c2dd83ab091a) (w 0xbc0ed8c0d004a 0x12c0458a5680cf 0xcfc144843b14e2 0x68429982d300a6)))) (q (q (q (w 0x8fc5868a35031e 0x22fc0dd814b15e2 0x30340338171036e 0x96012802f03b6) (w 0x1acc394402f8b6e 0x14343d840678046 0x3dc03340a58f6a 0x4b42da898e80cf)) (q (w 0x1aca033c0f700ce 0x1ca407b8067025e 0x17b401780250046 0x1ca2033c823078e) (w 0x4ac5f340e98a86 0x1754411802f078e 0x19e012806710ea 0x19a0a5c1d305a9))) (q (q (w 0x117a033c0250b66 0x8c437c416783b2 0x1c8438d8b0f11a2 0x234214fc6810e52) (w 0x2f4c587829f048e 0x4ac012802302ce 0x156c0054167805e 0x310425d89d70912)) (q (w 0x17b2005c9951606 0x357468f80f702ce 0x16cc1e3802f1a3e 0x16cc0054167804a) (w 0x164c1c583950722 0x15fc25d89d7092e 0x221c4ca8c19197a 0x59c2ea8875179e)))))) (q (q (q (q (q (w 0x19c1e383e30b82 0x7b4495400b804a 0x214123892d07f2 0x1c8439186810912) (w 0xf1c209899f0e4e 0x19c68f800b07fe 0x347c1e38c71005e 0xbc68f88c1005e)) (q (w 0x2e01285b3078e 0x2f72033c0ad08d9 0x2c0ed8b31181a 0x31ba005c025005e) (w 0x4ac60f402f8542 0x2c2d985b70512 0x540a740ad804a 0x2c3445f84b70376))) (q (q (w 0x126c0ed817117a6 0x16cc1628d2d0512 0x2e012800b015a 0x29e2012c1e50599) (w 0xb9404f40ad831e 0x7d4583409f85d6 0x59e0b8822715e2 0x1a6a123c4bb1049)) (q (w 0x1ffc6348803128e 0xa7e68f85eb0826 0xb263ff850d1005 0xb2e371823b0cfd) (w 0xb3666e8cdf0d89 0xba63a38a0d0e85 0x1d0219fc1190cbd 0x1a6a174c73d05d2)))) (q (q (q (w 0x1a6434f8695141a 0xe4617483478476 0x2f5400582cb0909 0x4845b542cb8b7a) (w 0x27c21c9cbd501e2 0xf42de8393016e 0xabc17442cb8596 0x2f5400582cb02fa)) (q (w 0x2c7c08e8b628597 0xeae08d867e8727 0x8ec4f143b78dc6 0x16f45ea82e9053e) (w 0x2c1db82cb078e 0xb2c2f48d588597 0x2f541a3829e8597 0x2f5416582e9078e))) (q (q (w 0x46c34042cb8016 0x16ec16542e98e22 0xd1e2dc87188597 0x1c84340823b0df1) (w 0x2c01187110e4a 0xf2e3b78204876f 0x17b21f0c28313d9 0x208c1e382cb076e)) (q (w 0x1c941f086988597 0x2832232c7410fce 0x1d043a387430826 0x5f415786830e7a) (w 0x1216165800b0d52 0x65a1c8c391053d 0x1fd4348869709e2 0x1ffc63488030fe6))))) (q (q (q (q (w 0x165c2ca84130816 0x347c1e3829f0722 0x16ec0058485032f 0xabc354817c853f) (w 0x65c00580230e22 0xf8434a41978016 0x34642bf87d90e7a 0x1cd4504868c8723)) (q (w 0x11141e543e18f42 0x119464785b907c2 0x3ca1e5c53908fe 0xb3404583e18726) (w 0x2c1c883cb01ee 0xa7c1658197076e 0x130c1458a88832f 0x277c15d862d08ee))) (q (q (w 0x19f434286830506 0x200c16488010d22 0x102c2078ce918d2 0xa7c1db81970826) (w 0x15640f941978016 0x1b8c317862b1092 0xf820f9c00b0c72 0x211a14fc0f700fa)) (q (w 0xbfc5d342bb8d52 0x2141fd84bb0912 0x1ccc39e87430e7e 0x17a415d817d055e) (w 0x7cc1ff84050c72 0x30606081970016 0x3020f9c08517bd 0xf44c242bb8b76)))) (q (q (q (w 0x19740e4891e8593 0x117a165c07d0592 0x5f403e82c9053e 0xe460118711055e) (w 0x235c292839509e9 0x12ec3f987f513ae 0x1b7401f8abc872b 0xe2c1ca87850cee)) (q (w 0x12ec41d85250472 0x5dc46b403f8afe 0x8f42bf883b09e2 0x1b8439e87470e7e) (w 0xd1a0bbc72d0e72 0x1114142423d8dca 0xa0c2f6857f0b1e 0xae401f423d847a))) (q (q (w 0x42c08e80f71076 0xa1603e82c8807f 0xfa1a3c66d0da6 0x47408583470afe) (w 0x1dbc3e68204807f 0xf1c0bb803f047a 0x3041c885390122 0xfe00581970576)) (q (w 0x5de37285b90f49 0x42c33882850dad 0x1d043f38177023a 0x3040cb800b007e) (w 0x1c8c0b08838807f 0x1cc3928721045a 0x2141fd82ff0046 0x1cd42bf896882ef))))))) (q (q (q (q (q (q (w 0x2842102c73d0e8e 0x584316822d1512 0x128c41b89df0922 0xa2c25d87f30fea) (w 0x1f441418a90847b 0x1b521a3c7210f42 0x11e4085829f12a2 0x102c1a384bb047a)) (q (w 0xffc1fd82ff081e 0x8f620280ed010a 0x13c42c7847915fd 0xa0c3d087d1088a) (w 0x8f468c857f0b22 0xe2c50b423d8016 0x81411e8d54868f 0x2141fc83bd078e))) (q (q (w 0xffc20280ed02ee 0x65c15d80c1007e 0xf1c4b442058016 0x1f9c3e987a50afe) (w 0xfe41de8177040a 0xffc20280ed010a 0x65c15d80c1007e 0x3062db803f8016)) (q (w 0x29fa0bbcb2f0d4d 0xf409a419795ae 0x1aa42028846840b 0x1a0411d8826847b) (w 0xb2422f42bb8046 0xabc0be82bb00fa 0x2c01180c10e22 0x8c1658ce88577)))) (q (q (q (w 0xba2165c2af02fa 0xb2c15d8391853e 0x30438882af02fa 0x1c92060c0230016) (w 0xfc01180c10b6e 0xaee04288468183 0x18ea165c07d0d81 0x24d435a4395816e)) (q (w 0xcfe19f8682876f 0xfc2f685b31a39 0x10141fc80ec807f 0x332c36243bd87fe) (w 0x102e15d867e8797 0xfa0f9c1f30cfd 0x1464160403f8182 0xf1c01f40c18906))) (q (q (w 0x544048825c807f 0x27c0f98c47029a 0x333439a409187c6 0x30606085ec83e7) (w 0xf2c08a810b0d41 0x1cc408586c8822b 0x1cf408586d28797 0x1cd44c08730881f)) (q (w 0x42c360445f8e7e 0xa7c1d544658dc6 0x16f43d4429f8dc6 0xfe01f86468757) (w 0x11de36985110da9 0x11e639e85110e7d 0x8f423f84451091 0x2c37182af02fa))))) (q (q (q (q (w 0x265c551423d8b6e 0x2b7c2f644858bda 0x124668f8485080a 0x125e31585110c99) (w 0x24411e85b70921 0x8f637985bb0016 0x1212248caa30bd9 0x2dba242c023080a)) (q (w 0x2f1c69542b5856a 0x1caa253c497047a 0xd044d244bd932e 0x12f62d984bc897f) (w 0x12f4411848501d9 0x2c25385b3047a 0x2c04880ed080a 0x66c2604485847a))) (q (q (w 0x130c14585990b8e 0xd4422785590506 0x15fc011848308fe 0x8c4c187a08337) (w 0x6da198c3310e32 0xcc21a8c1d702ca 0x1cfa11ec23d090a 0x2fc2198c73d13fa)) (q (w 0x1c14304448581d6 0x129e2ac86350ece 0x16642e384b91489 0x13062de823c897b) (w 0xeb425c8a930879 0x10fc1c185410b32 0x1cfc23f84830912 0x13163a385590e7a)))) (q (q (q (w 0x2141de83ad0661 0x101420980ed0d06 0x1d0c3a38559098a 0x156415a86048663) (w 0x21144fb8680856b 0x156415a84530d4a 0xabc393872b02fa 0x129a15ac3310046)) (q (w 0x64c5f9865106f6 0x2842998535097a 0x130c15e81bf0472 0xe0c3fc87270506) (w 0x28668f8c8f0906 0x31dc275818b0c15 0x1c9c3b387050fba 0x8e42e185590646))) (q (q (w 0x126c2cf85990e06 0x2841a08a930972 0x120c1c1828b191e 0x311a050cd1f08fe) (w 0x8c46a4843d05ca 0xa0c23f896d087e 0xad419880a102fe 0xfc11e8d1f0982)) (q (w 0x130415a84910016 0x2c01f823d1a3e 0x101404880ec8143 0x16d4260800b0142) (w 0xc243e840a1847a 0x8f42dc80a082ff 0x64e489837a8143 0x29c3798bed108d)))))) (q (q (q (q (q (w 0x246050800b0122 0x2124371828d171d 0x2ee05d863b0c5e 0x188431581370335) (w 0x1b7c31788490dc6 0x32ac11541378176 0x1b7c42486e30d82 0xcf42058143027e)) (q (w 0x101420980ed013e 0x2c04880bb026e 0x267a048c5b70142 0x24468f86df092e) (w 0x144428a877c8123 0x175a050c17f013f 0x16e411e40bb854a 0x46c32a40918122))) (q (q (w 0x42c58d4137823a 0x197a0bfca2d172a 0x66e65b86a70226 0x1192010c02107bd) (w 0x246048800b053e 0x99a115c5110fbd 0x4ea11cc2bd102a 0x16e42de8a570022)) (q (w 0xa2e023813a847b 0x604056429f82de 0x12da056c1bb037a 0x1240cb42b58512) (w 0xb84171837a832f 0xb9417083f68613 0x8bc03e825c8663 0x53409f8143188e)))) (q (q (q (w 0x93c51d414d82a2 0x126c24e852e84bb 0xdee2848532867b 0x10ea1decd27102d) (w 0x102e18a893f028a 0x1a62248c1391919 0x16a2253c671022e 0x133453044bd8b9e)) (q (w 0x13164cd85d68983 0xf761e883dd0aa9 0x2b92263c34b0701 0xa0c57d44db8112) (w 0x17dc2f787e689bb 0x50c0a283dc89c3 0x1e2c28787da89d7 0x13de67587a289eb))) (q (q (w 0xfea280cbf30a65 0x8ba282c0150022 0xfe41fd85510ca2 0x1bac62c86f28a33) (w 0x146e04686c10c9a 0x2f7c2a88bbf045d 0x146e1f1851b07f2 0x14862f785f10fc9)) (q (w 0x14622a1c30d1365 0xc34417455b8116 0xfec282831e8abb 0x135c2afc08b0c3a) (w 0xcf44bc855b13f2 0x3362d9845d019a 0x3342b0c96f1a25 0x3362d9845d0242))))) (q (q (q (q (w 0x25e22b4c30d0859 0x156e2d9833d0ab6 0x22c1178bbf027d 0x156c4fc832f0aa2) (w 0x156e2d9833d12f2 0xdee45581eb06f5 0x156c1ae84eb08b5 0x3362d980cd09b6)) (q (w 0x1462275c4db1091 0x14660428d43049e 0x1ecc62a865b0d9d 0x33421f851a8ab7) (w 0x1a3c08086ce819b 0xf2c3bb410199fe 0x1ecc085873e8797 0x163608587348a37))) (q (q (w 0x1c2c1ae83dd10d5 0xdec0028c1d1456 0x25542848b21030a 0x3454527812d181a) (w 0xa621bdc5b303d6 0x215c14cc7310506 0x163e30d866887bb 0xc345bf87370f6a)) (q (w 0x18e4528885c8b23 0xf742c8812109b6 0x474331459190ae 0x1eca2c9c7770e62) (w 0x165639b87b509ba 0x19322cbc11d0cdd 0x136c31c86e309ba 0x117421f859101ee)))) (q (q (q (w 0x1e6a2c8c5b3019a 0xc34240455b8ab6 0x171e011883e8b87 0xe2c2f3cc590dad) (w 0x192c67d85eb8b86 0x156c2d9885707ba 0xa0c08585628bdb 0x158c32d86c48ac7)) (q (w 0x163436645638686 0x146e28d86d48b1b 0xf2c2c685638ac6 0x10fc2c8855b0bda) (w 0x13ac36e4591819a 0xe2c2e180f70216 0x1eec3c287e70e8e 0x16cc21f88570b22))) (q (q (w 0xe2c31c4591819a 0xc342f984808bdb 0x17cc2f684808c0b 0x48c26d86eb10ba) (w 0x2ba43bc4609861a 0x204468a812d0356 0x1ddc364877508d2 0x17ae21f85ea8357)) (q (w 0x17ac3d2838b0c09 0x11a22f5c5f3087e 0x1b543d187db0716 0x18240d5855b0bd6) (w 0x6ae2d9845d087e 0x3522f5c4db0dd5 0x1de406ac01f04ae 0x1a243318ac31a2a))))))))) (q (q (q (q (q (q (q (q (w 0x17ac36481050212 0x2bea2f5c0f70eee 0x1816278852313fe 0x17cc2f686390c9a) (w 0x13d407b84db10ba 0x182632d86d68bdb 0x1824307c38b0c09 0x18262f980f70686)) (q (w 0x3dc304860f0f49 0x35462046098be6 0x1a5c3378ac31a2a 0x182436a81050212) (w 0x17ac27a85ed0ab6 0x117421f81ab01ee 0x16cc27540d58b66 0x6ac32d86dc8357))) (q (q (w 0xd0c1c585c301ee 0x1e143d587e719ae 0x164406a87bb0fc2 0x3362d9843f019a) (w 0x35609084db0dbd 0x6ae1c6811d0b85 0xed206ac5bb01a9 0x11b421680b118f6)) (q (w 0xd0c38e853907c6 0x42c2e18387070a 0x6ac32e80d50d86 0x1c6438a872308ba) (w 0x10fc395871b0be6 0x16ec06686810b66 0x3342dd8711061a 0x170c1c189790a32)))) (q (q (q (w 0x197406a86c30216 0x117421f87110356 0x1c6c2f987150e3e 0x16ec2d980cd0e56) (w 0x2c3c0f385328163 0x2adc4558ac30a12 0x15841c685c301ee 0x10fc058837b0cba)) (q (w 0x1c6c2f9871508ba 0x16ec2d980cd0e56 0x2bec15b87108163 0x170c07b86050406) (w 0x144c05887250716 0x1c54391872b0be6 0x16cc21f80cd0e36 0x248c1b140b18b76))) (q (q (w 0x116c3dd873706ba 0x3362d980b107ae 0x10fc06ac5950f75 0x3172066c0cd0b66) (w 0x79e2138cb103a2 0x79c15bc5a71795 0xd744bc83630306 0x16cc22d87af05e2)) (q (w 0x2c406680f707ae 0x1a3408686ae819b 0x10fc06680d483cf 0x25d436740cd8b66) (w 0x10fc3cd87b318aa 0x3342ad40d5861a 0xc344ee40cd887e 0x2b0c2d3842686f7))))) (q (q (q (q (w 0x22442e43b587de 0x48c23680a701de 0x11743cd87770f66 0x35406685b3087e) (w 0x1eac62c86dc819b 0xc344ae8b8a81ab 0x3dc03f83e0885b 0x1cfc08d869687c3)) (q (w 0xf8415b842689b7 0x25e4178842d01ee 0xf5c22d835d05f2 0x10b618689b0856f) (w 0x16cc06682b70161 0x257414c8784856f 0x13ae186847e8533 0x13de39a828309ed))) (q (q (w 0xc341f089bb19b5 0xadc14c83ff085a 0x3344ae80b1087e 0x32c40bf42998b66) (w 0x13ac51682cd03c6 0x16cc1ff818312ba 0xbe421f897906c6 0x2c41eb845b06ba)) (q (w 0x5fe14c85b3019a 0x13aa15bc3dd0f09 0x1f821eec4f70ac6 0x5fc15b83dd01aa) (w 0x16cc21f895d0532 0x35606680b107fe 0x116c1ae81db06c5 0x11fa0bfc5b307ae)))) (q (q (q (w 0x204214cc30d19ae 0x109c10186eb1652 0xfba101c77f0efa 0x2d243bc42b784a6) (w 0x4643318d15056e 0xb4a1eec41f0d12 0x1fc0df80ef01a2 0xa641ee84270406)) (q (w 0xf5c1ff843f0f0a 0x2b6c65e40d18246 0x80e68a8ac319ea 0x109c15b8b491979) (w 0xe2c4088d150406 0x2e186800a8407 0x335c068820308f5 0x11741ff843f02fe))) (q (q (w 0x16cc066845b05e2 0xc3406a80b107ae 0x3540bf80b081a3 0xffc21f829882ff) (w 0x7c0f280608407 0x1a2468a8ac30ef2 0x3dc08481050cc6 0xd7422e86c90406)) (q (w 0x80e1eb845b06ca 0x17214cc5e70f49 0x2e2a02ec1d9025a 0x26ec14c42b7861a) (w 0x107c00543dd861a 0xf7436a81050d2e 0x80c1ff843f056e 0x354068817f19ae)))))) (q (q (q (q (q (w 0x33605885b3019a 0x10fc38d839108fd 0x1c442fa80b107fe 0x16ec2d980cd0e56) (w 0x278438d40d1861a 0x17d405883ff087e 0x1b0c2d9872b0e22 0xc342dd80d1019a)) (q (w 0x2c3c1da845c81a3 0xd8c19c818303c2 0x1fdc1eb85b312f2 0x181206ac5bb0e3e) (w 0x48c1c585f10a26 0x354392845d0e36 0x1c8c2d9872b087e 0x262c38d40d58b76))) (q (q (w 0xd8c0f5865d0066 0x1c641a1871f0fee 0x35436187230a26 0x16ec058871501a2) (w 0x19720bfc30d019a 0x194c018803300ba 0x117422d871b06ca 0x354361817f0e4a)) (q (w 0x1c8c3fb834301a2 0x33438f87190e2a 0x16ec2d980b107ae 0xbbc176845a80bb) (w 0x1eca02ec5b300ba 0xc3459640b18b2e 0x3462b789c8819b 0x4dc34781170cd1)))) (q (q (q (w 0x1cc4289873e81ab 0x1e8c2898774826f 0x11fc523894a82ff 0x16343cd4183861a) (w 0x7ae1ae889e83c3 0x80e39885150e79 0x1cf215bc30d12cd 0x1df21b1c7450afe)) (q (w 0x24b21b2c78b09ea 0x13843f64391849e 0x2b74561870e876b 0x30d43da43dd9a2a) (w 0x1dd41c587a487c3 0x52e12b814a87df 0x10ba14cc2990fb5 0xc4c4104427861a))) (q (q (w 0x10be061855e885b 0x1ac222dc4db0f65 0x3f4367406780ce 0x3f608a87370d62) (w 0x4563bb85130f65 0x2d3222eca411231 0xe2c36b447b8502 0x234529447f8d92)) (q (w 0x1e6c033877689b7 0x18043a040678f66 0xcfc39b44e18bfa 0x17e43c1433f81aa) (w 0x17e460c44f78eee 0x14841da450998ba 0x13c42f885c4876b 0x1486186898c8a33))))) (q (q (q (q (w 0x2b222adc30d12f9 0x33432f455f82e6 0x2344ab45618e62 0x17cc3c2417582ea) (w 0xe2c3ed45638eee 0xc6c0b984b68b23 0xdcc1a185908b2b 0x1eea2c8c30d06ea)) (q (w 0x95c65c43e187c2 0x335c41887ba8b2f 0x17ae08480cc8bcf 0x1b6a2f6c3830331) (w 0x3d22f8c7b90216 0x81a102c0ef040a 0x288c11442078302 0x1e0c28987de8beb))) (q (q (w 0x1e1428987e08c0b 0xc341b584808c13 0x5021b5c30d0862 0xc341f34431966e) (w 0x1206186848287cf 0xfaa241c30d0915 0xc341f643eb861a 0xfa618683e887db)) (q (w 0x20b2219c30d0865 0xc341b8448b861a 0xdce186837286e3 0xdb21b7c30d06dd) (w 0xc341ba436d861a 0x183e186887e86eb 0x1fe230ec30d103d 0xc344b2461f861a)))) (q (q (q (w 0x18d61868bae8c67 0x1392325c30d1759 0xc341f244e5861a 0x19461868a4a87cb) (w 0x181a329c30d1331 0xc340484607861a 0x117e186845e8123 0x30201fc30d007d)) (q (w 0x445a540c1861a 0x1f8c62687ea861b 0x2a232bc5fd0be6 0x17d42aa466383ee) (w 0x2ac417084c08aab 0x19c618283748beb 0xfb21acc3590641 0x157233cc3050762))) (q (q (w 0xa3c44d455d889a 0xec41a18b408cfb 0x1a4600885e28d03 0x1a7620684110c59) (w 0x332350c5c70e4d 0x6fc57840cd888a 0x1a9615f82bd0462 0x1ace1218bdb0b59)) (q (w 0x73c2af82891679 0x9340ea8af08d7b 0x5c43b486bd1606 0xc6618c82b48dc3) (w 0x18ba374c2890271 0x22c1fc46f9811a 0x1c1635989008e07 0x206238bc08d1589))))))) (q (q (q (q (q (q (w 0x1c762d885ad09ae 0x1cb61c284430b85 0x83c39cc8d11605 0x8b448c8229064e) (w 0x59c38247678492 0x18720b3c8dd02e2 0x2c044038a8f01ee 0x1edc3b487c715e2)) (q (w 0x2c02382c7430492 0x1d0c10c8a550906 0x237420f869b0f6e 0x2ad2241c3ff0e0a) (w 0x137c2d584830e72 0xffc38288dd0836 0x120e3a182490a2e 0x92411681650ecd))) (q (q (w 0x1d0c28b89eb0df2 0x9243b487c702ce 0x3ec46e41678e86 0xffc241870502ca) (w 0x1d0c3b4824902ce 0x1764005874281f7 0x316207dc0fb02cf 0xe0c2e14483888a)) (q (w 0x35bc3278d0c8e0b 0x59c1248b7714aa 0x1d0c07d87e303b6 0x1da432740fb8ed2) (w 0x1ce6327822c82cf 0x18ba0b3c1670459 0xf241134767810e 0x1da437c88dd02e2)))) (q (q (q (w 0xe2c1b9416782ce 0x90c02086e08793 0x7ea370c8dd02ce 0x1f8a3c5c1670486) (w 0x6fc0e481b71952 0x1b6437088c30ce6 0x1be446e84930276 0x2c0c11885d9045e)) (q (w 0x1a6c08d824d0486 0x3ec3db8167049e 0x16dc3b4878b0c9e 0x176448581b88927) (w 0x1a6c08d82310bca 0x3ec3db8167049e 0xe03b80028dc3 0x63c3178013036d))) (q (q (w 0xb042e381bf0e4e 0x2c0c11885e50bb2 0x1a6c08d824d0486 0x3ec3db8167049e) (w 0x1de37084930fd6 0x1fac03b818f0d41 0x2c0c11885d90926 0x1a6c08d824d0486)) (q (w 0x3ec3db8167049e 0xb34563869a80ef 0x246461d80850db2 0x3ec15987b70bb2) (w 0x6dc0df87e909f2 0x59e03b8d1f02e2 0x21436c82cd1185 0xacc3db85d90116))))) (q (q (q (q (w 0x474160449381f6 0x82458181cf0ce6 0x8c4249822f0302 0x17640db81bf02ce) (w 0x13e407d87b70bca 0x3ee03b8d1f02e2 0x347c0b886e90459 0x63c52b416780ee)) (q (w 0x82407d81671606 0x347c0b8822d045e 0x1dc27c86f900ee 0x90c5ed89c680ef) (w 0x59e27f8ae681f7 0x5b4268824b1471 0x171e2b889c88927 0x1a864f481a712e1))) (q (q (w 0x1b8605b812101dd 0x18ba063c179018d 0x1b6434d86731652 0x1ba6085811b023a) (w 0x317a37cc0390c5d 0x944581478b80ee 0x1e06503878084a3 0x18ba128c25704a1)) (q (w 0x1b64082869b0102 0xe743c047678ece 0xccc1d282fd0fc6 0x1c9c05180610046) (w 0x2c0c0f28597003e 0x1da43e3806d00d6 0x1864f9825100ee 0x26c06b801f1a1d)))) (q (q (q (w 0x1864f9825100c2 0x34c012c0251605 0x2c0a069c25100d6 0x26c00f80551ae6) (w 0x27cc128806101a6 0x42407f86730d76 0x1d0c07b80ef0db2 0x2c0a02ac7670dd2)) (q (w 0x94404d801f1586 0x33c0358024803f 0x1aec68a8251003e 0x3dc08480ff0ce6) (w 0x1543b386e90e86 0x3cc021862e803f 0x1d9c07b801f0db2 0x19cc37c80f2803f))) (q (q (w 0x1a6c08281190db2 0x7e07b8767003e 0x1eda012ca190015 0x904581401f803e) (w 0x186011878a80ab 0x1fa204dc12701dd 0x5da069c5f90cae 0x267206bc0a7016e)) (q (w 0x39422f40ff80e6 0x3962f283ed06d2 0x117a08cc3051865 0x1d421480f5014e) (w 0xc41ba41778d8a 0x3941b485e902ee 0x46418283430852 0x46620384ea81cb)))))) (q (q (q (q (q (w 0x16f439a41778d06 0x16ec3a1846f04a3 0x1cc34180230e22 0x90c056439d8d8a) (w 0x1cec1ce84090e8a 0x1cc34180230e22 0x117e186808e873b 0x11be03c840907d5)) (q (w 0xfb22cbc6f70701 0x8c49b465780ea 0xe3c1b946738e6a 0x1ba604686e2871f) (w 0x1cfc072c3b101c9 0x39425b873c8def 0x1d0c00c873f0512 0x2cd43748733180e))) (q (q (w 0x8c388872f0b76 0x39459a822c81cb 0x396011871104a2 0xe0425b83411219) (w 0x1d6402380190312 0x39439885e902de 0x16ec144873f0e86 0x165a072c0230e22)) (q (w 0x39437142518366 0x8ba072c72f0e72 0x1d9e39786f98c9e 0x1cd237bc6f70e61) (w 0xe7402386f7047a 0x50c072821d0e7a 0x1c440fc87430e5e 0x159c056423d8046)))) (q (q (q (w 0x8743978143047a 0x3943b381f903ea 0x8f639d80230e22 0x1d9c0fa821d0159) (w 0x1cec011871101ca 0xe742de85e2873b 0x7e40a1823d0e66 0x8c388872f0ece)) (q (w 0x8f418686e2847b 0x1d0c2ac88ec873b 0x90c3a385bb0e8a 0x8c42ef8b1d0b6e) (w 0x10c439980730d06 0x1c4439780e5043e 0xfa22b3c23d0046 0x8c38885e5117a))) (q (q (w 0x1a0c204823d00ea 0x9343a280e500e6 0x87c21887330ace 0xe7439780e5047a) (w 0x8f60c4897a81cb 0x1a0a1cec0231665 0xfa6072807d17a2 0x1d41f485bd1991)) (q (w 0xe743a180230e22 0xfa60b884b6873b 0x3d22b3caf301e9 0xda41ce80e5008a) (w 0x1b8c0b88318808b 0x35c38843198a72 0x178e33980e50046 0x211432f8d470d05))))) (q (q (q (q (w 0x1cc401187110dc2 0xe7439b80ef01ee 0x3dc0bb476781ca 0x3942ef839d01de) (w 0x1cdc33986a7088e 0x5dc092856082ef 0x3dc3b386a7088e 0x39418c85e301de)) (q (w 0x177c39b8673073a 0x19cc02286f682ef 0x1c4406b81770e7a 0x1cdc33980e50046) (w 0x1142dd8742808b 0x1cca022c0230e22 0x11607280450d52 0x1d0a06bc43f0ad1))) (q (q (w 0xd0c21940e59502 0x58e321816282ef 0xc6658d860118b9 0x1364632839d83a2) (w 0xc622b0c5b10b5a 0x15a627f85a918ca 0x39639e80e50e7d 0x6042f1c2430631)) (q (w 0x15860e888a90ac2 0x14d429984d70165 0x22a419b89130ac2 0x1cda059c33110ae) (w 0x138627087b50bfe 0xde40dc40b38166 0xfec11081b68ac3 0x59c0d281a10ac2)))) (q (q (q (w 0x16b44b082110632 0x2cc27088a90ae2 0x13fc2f143fb90ae 0x16b44b083d10bae) (w 0x215c27088a90ae2 0x176c2ec80e48ac3 0x1ecc54087b681cb 0xbfc07286010f62)) (q (w 0x16cc1fd856107ee 0x15c42e385a90972 0x176405984e11152 0x2172059c8570bb6) (w 0xd241e140e5811a 0x1224545819307fa 0x1ec42ed85d90f6e 0x14bc25c8a5d152a))) (q (q (w 0x138407287af1226 0x1ecc42b85b3082e 0x249c0a140e58c02 0xbfc0b0881d044e) (w 0x12241e184a3094a 0x17642da85b30e86 0x14bc2d384b90bb6 0x244c42b8a950e7a)) (q (w 0x1cec52e84e1082e 0x39605980e50e7e 0x5740ab815b0631 0x297427e80e48327) (w 0x2cc0c984e110ae 0x1d5c300872e8167 0xd262db885681cb 0x2ce45480e50165)))))))) (q (q (q (q (q (q (w 0x67e0cf8ad110ad 0x18043db8aab0d61 0x1a9c555874287f7 0x16cc42a83fb0ac3) (w 0x115c21f88570692 0x21640598c85073e 0x215c0cf8c0d01ca 0x180439e464389c2)) (q (w 0x6842eb46738f62 0x190c56886f789fe 0x303407289130ae2 0x67c454885709c2) (w 0x13f426b8a008c87 0x25c429985350612 0x67c32184e10ecf 0x67e45480b310ae))) (q (q (w 0x190e12d825514f1 0x1e063d986010e7d 0x1edc2448c930949 0x1a0a3cbc5db0bb2) (w 0x1e5c30086a701f2 0x1a9a07cc851049e 0x1f2e39b87431772 0xc6423e888301f1)) (q (w 0x13642d985ad0422 0xe0c0cf85310972 0x19cc42c80b3190a 0xbf42b883170b8e) (w 0xe7c42b80e50736 0x266c3c088a90326 0xe7c1cd82fd0ae2 0x215c45480e50326)))) (q (q (q (w 0x10fc22b83fa81f3 0xd242d985d710aa 0xe6c17e85711336 0x64c1cf885701ca) (w 0x215421f84570ac2 0x266c1a485b30bae 0x21640598c8501f2 0xe7c1cd82fd0ae2)) (q (w 0x215c45480e50326 0x67e26c8a9681f3 0x215c0b382110631 0x168c1ac85d682cf) (w 0xc2426b84cd0a52 0x31942d443178ece 0xc5c2b4852e86b3 0x67c42b80b302ce))) (q (q (w 0x16c218bc8a901f2 0x15cc1ce43fb8a52 0xfec29784d90b5a 0x215c07c8767062e) (w 0x10ca07cc8a90166 0x3e427043178156 0x67e0cf85b081f3 0xfee3db86010e85)) (q (w 0x3e642b85b501f1 0x2a942b0c5b510ad 0x6c4650456981f2 0xdf43b384cd0b66) (w 0x22a407285610642 0xc8642b80b30ad2 0xdf626688a30959 0xfea3f9c5b310ad))))) (q (q (q (q (w 0xdf417f87f3130e 0x21640598c8507fe 0xdf607c88570ac2 0x1e5e3e586010f2d) (w 0x69442a85310972 0x1bdc2eb847d0692 0x3942b4885709fe 0x158442c80b3190a)) (q (w 0x19cc3c080f907b2 0x21540c887968def 0xc642eb8349054a 0x12e426c85270a5a) (w 0x1e0464288570b56 0x9342f143498ce6 0x158442c86f70692 0x39448983d90fee))) (q (q (w 0x3e40c9832106fa 0x215c2d988a90166 0x29c44b432189c2 0x2b541968b390032) (w 0x111c2a18850865b 0xa941d886a7065a 0x16cc2eb885507f6 0xc6427e8c650b6e)) (q (w 0x1d9c0e881d70696 0x2cc399834110ae 0xc8449e85610e6a 0x138439d856901f2) (w 0xe6c1a543498e6e 0x1584270834907b3 0x13821a4c8a90642 0xf66190856107b2)))) (q (q (q (w 0xcb4358831710a1 0xc641d885d7054a 0x7440eb83fb0b42 0xd2c1ad85b30a5e) (w 0x216449e83d90ece 0x22a42708193190a 0x2cc42b83490c02 0xd042b0856901f2)) (q (w 0xdf427040b38642 0x1dda059c0b31152 0x3e605987310c02 0x12242ed85d90945) (w 0xecc0f88544854b 0x62c0b143178bb2 0xc5c4bd8163831a 0xc1c3fa85c10bb6))) (q (q (w 0x176c2ec82a505b2 0x3e4270851710ae 0x14bc25c84e70912 0x321452e834d09fa) (w 0x215c2ed8489136a 0x3940c984e107fe 0x63607c83431152 0x634152c5b307f5)) (q (w 0x1a9a0c6c85710b2 0x16d40c643218c02 0x63633988570f02 0x215c0c685b710a9) (w 0x29744518a60831b 0x63426689e909fa 0x138445480b310ae 0x322a0c6c0e50326)))))) (q (q (q (q (q (w 0x19ca196c4890bb6 0x3e41ff89b50982 0x16d442c8417190a 0xe942d983fb0166) (w 0x64c270818d01ca 0xa221a4c8571152 0xe721a4c3490fe6 0x133442089c1173a)) (q (w 0xd2e27088a910ae 0x7440eb8b9d0631 0x138445488570a5a 0x6e40188370869b) (w 0xd0c11e837d8bb6 0x1e042da848910b2 0xa241a58673069a 0xea42d9835f07f6))) (q (q (w 0xe0c3fb83330692 0x64c07280f9031a 0x63605988570bb6 0xdf211ec5db1649) (w 0x8f61a1823d0312 0x9a21a4c4cd193d 0xdc20cac19d032a 0x17342d4434b8066)) (q (w 0x176c182836c86fb 0xf66198874e86db 0x13064e4832f0b51 0x215c2db870301d9) (w 0x149e1d883ad031a 0x149c152c2a510ad 0x149c2da88588a4f 0x63425e452790ae)))) (q (q (q (w 0x14c225ec8571152 0x15a6297834d869a 0x321225ec4e1097a 0xc6438082a7085e) (w 0x175c0b382110706 0xf0c17b85710e3a 0x63405985b70f02 0x158442c80e50326)) (q (w 0x133433984d909ae 0x22a42d984e1097a 0x16cc1e1416790ae 0x158442b816707a2) (w 0x1fcc50783fa82cf 0x13842ed84cd0ce6 0xf463c083431152 0x634450832d07f5))) (q (q (w 0xefa196c8571152 0x171c25682fd0622 0x2284144832d0ce6 0x13bc27e878107a2) (w 0x13840c6885702ce 0x216407281931152 0x17344e441678ac2 0x16c40c0839c8623)) (q (w 0x21044e48573099a 0x63442b88a90622 0x1254642431189c2 0x2cc29784b9065e) (w 0x1e0424480e5031a 0x59c15283110ce6 0x1c04642432d89c2 0x3940c680b3065e))))) (q (q (q (w 0xe0c270834d0ce6 0xc443c08859065a 0xd0c06b856102ce 0x158442c85270f02) (w 0x13bc311878081af 0xa94188867301ae 0x35e2ed856110b2 0x13340b3cc9f1385)) (q (w 0x19a4300865e854b 0x1e041a1836c8623 0xe0c1d285c70ce6 0x16cc62283fa865b) (w 0x14d433984b90f02 0x22a4270885712e2 0xcc18881dd065a 0x64c072885110b2))) (q (q (w 0x35c270818d10ae 0x8f41fd432d9152 0x130433987810772 0xe0c1d285710b8e) (w 0x64c0c680b310ae 0x13840ee88a901ca 0x14cc27783d08167 0x77405984e10a6a)) (q (w 0x216464280330622 0xcb406b84e110a2 0x1e02059c8570b6a 0x8f61ba88590686) (w 0x158405985db060a 0x623 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1012654900665982928595003195398),(2,1026919682631073927),(4,9664774160),(5,16644579456),(15,16241279009),(16,69521130730605173451858054),(17,516155),(18,127557845917824),(23,1139516820207960209),(31,9150666050923337351265),(34,12885426239),(38,133053390717097),(40,114910240563337),(42,8929057392175762055282),(45,7674777876552794341512),(46,1094496220117393614),(48,1089941486219149371),(49,34458075581661781965504552),(51,8043708243428952997947),(56,544757697290793403921059741836),(57,12416393279),(59,16241320050),(72,9150620962150102802529),(73,106115221528733),(74,1135024762164027481),(76,14429708422),(77,869282149592932502),(79,13825335399),(80,15436726383),(82,131956831281248),(84,6789212565475876470904),(86,8412557572458780344462),(87,117570471193471488694116358),(88,79171951271969),(89,105561773957135),(93,9335151509363249029277),(96,2596440617272418632826203694104608),(99,297137347494716231541116469282),(100,1089998116370202793),(101,9135411188751258165245873797788206449078548275226),(102,38690238350585757914365969),(104,9187573055923462799541),(105,1089977221353717857),(106,83572547919905),(107,105563787632719),(113,2393596707545812392726497765933087),(114,13087801473),(116,1117010367815032890),(118,117660630597718),(124,12885958734),(125,1121528813870031014),(126,105563720744993),(127,106663299457087),(128,86871620321313),(131,86871082803233),(138,13825335392),(140,4722803382616873762841),(149,133053860495529),(155,113262583472192),(156,127008761127081),(157,12483608718),(158,194620672491619),(159,13020487814),(160,13020520582),(161,13020586118),(162,1859718),(165,106114214789273),(166,1116999373101981830),(167,13020536966),(168,13020602502),(175,571997215260455925765106925736),(177,168798665395774055638519414805783537401862),(179,8560329705974331457736),(181,8412557571908487667847),(186,1094501717473976455),(187,481935193411280922),(190,10603716638),(191,119860592762970),(193,2596457950850820285393709006323743),(195,1139512972655624358),(198,14564196481),(200,12483657899),(201,15369502849),(202,59927343505434),(203,13892837510),(204,4722803382066648178717),(205,864776900026572833),(207,9187564043775399035049),(213,4722803382616337162257),(229,277328793864097631546246447120),(240,981890282486972449),(243,8043483061248158343201),(245,132505983885488),(247,136904701452441),(249,8043645193034236928064),(253,133053390684339),(255,8596934904364990783586),(257,1035941176878686272),(258,7084265882417462706326),(259,76473745663680668939722921),(262,131952066814064),(267,133606166364295),(274,963872585375948886),(277,136347495817319),(282,12685058214),(284,371420699810197736351775064090),(286,65893541299746424861802510),(291,4722911480553876947000),(296,981898531509199015),(302,75263602232840987239194760),(304,106114684551321),(305,9187347845151808798750),(306,32989308665898),(307,32989308665882),(308,32989308600346),(322,10671562897),(324,1982691),(325,113811937083527),(330,1139516821147680944),(331,6973711525362110013470),(332,72543592668924207797231675),(335,13893058695),(337,1139516820946133137),(338,75264524642109967228846280),(342,1135039612819472525),(344,9150688575523980214422),(346,133056410730662),(347,563014831990120510),(349,84122774061142),(354,139104396050625),(356,87421443293329),(357,84122774061086),(358,864778000075071521),(372,7084387477404552478753),(381,9335174029561080512725),(384,4353868498393367126038),(388,13960339651),(389,12027736550504451858438),(390,11409744007),(391,1121523315976560841),(392,864762053868052559),(395,4759777938856389074963),(396,864790096045736065),(398,963883583378350214),(399,1035941177416278150),(400,864776899019939868),(403,623997044361407791257462661287),(408,14497276099),(410,8855486620551492485288),(411,16711983320),(413,136902218080409),(414,16175112400),(415,105563317993505),(418,76473745650164369412497576),(419,4169446099150908809286),(420,136905372786883),(421,4058644027621966602257),(424,16174629033),(425,4722803379867624931353),(426,307042076882487431396084695084),(428,9187523502581048844417),(433,1117019164310954048),(434,16107815023),(435,9298023757610624966720),(437,316946201327634387832225923098),(439,360331405865566222),(440,495439944778072078),(441,495439944778039310),(445,414381198463688733),(446,1139547610829095128),(455,4169459600052776476686),(456,136903627522201),(457,864778549226905633),(458,842260551895662620),(464,8412670175645416308881),(466,8892357580805304238225),(469,136351992184922),(474,138555110064257),(475,69518990471412669339074625),(478,9150666051479267909830),(480,119861130461395),(481,133055538430163),(482,133055538446547),(483,16108011631),(484,4169459609948985540622),(485,927847086958428193),(486,1094477524929470599),(487,118210789073046),(490,70428415458710186940809350),(492,14497112150),(494,9298028294199628144764),(495,1035945575462789254),(496,138554572120160),(498,21269879237803231923121725635115089951),(499,531473140380483654),(500,15503999174),(501,531473140380385302),(502,531472590289027094),(503,8855419053355559501905),(509,133053792919666),(517,8523368657784717983878),(519,8486367051903113371681),(522,2434136767347830231678982132613144),(526,8412692696941886718105),(529,133054732320879),(531,50583642456090),(534,8412683683695116361863),(536,118210520563883),(537,50033282596890),(538,118208238706833),(539,1089954680358510679),(541,1040455773166624934),(555,9335079443521531822237),(556,4722929499351238410332),(557,105563317682209),(558,69821000682463438297333792),(559,963863789350092951),(561,623997044361407791257462669479),(562,864777998867111969),(563,544988886527975456),(564,4612122917624390877215),(565,517964540790104138),(566,481935743771074586),(567,4464643538427194892313),(568,463918595744325646),(569,12349202567),(570,4058639521273291726862),(571,126454441304094),(572,126456723005504),(573,4722659249284775673885),(574,76473561164692741804105885),(575,8855364983771751915550),(576,576514084523606048),(577,37782879903088132489699359),(578,106663433724055),(581,2454451369739769685316055043801120),(582,1884387),(583,14161338519),(584,1089998118584795305),(585,8892371071810292359313),(587,15436136559),(595,8855121781696299016225),(607,113812741693515),(609,562985691509030944),(610,626472924513770026206316077244),(611,981898531912073358),(612,14462751814677760114728),(613,13282196222757367775272),(615,1135039612752363721),(621,118761685852295),(622,4612194984015327404091),(623,1080992019110232232),(624,16107700353),(625,1117024664621220008),(626,316950432936937920507253448730),(629,576514084792107040),(634,131955220668495),(635,136353267327054),(636,136355683942519),(637,562985691509096496),(640,1085481871889268902),(642,118761685377159),(643,138554573168812),(644,1116991675178483841),(652,563013732679901276),(653,105563720335393),(654,9298276025712023183453),(655,563013731606028348),(656,4058720588815631900689),(667,8892393620597372199057),(673,414381199000559647),(678,134704335896755),(682,73753441132045579616452786),(685,5111781304273764407633032434688032),(686,4612167953620799184925),(687,127005405356167),(688,14698414209),(689,138552290582606),(690,297140974714950986839901093940),(691,842264400454926478),(692,8892393620598177661057),(700,4464621029226963394622),(701,1135041812513849524),(708,15053083661530871677014),(710,8043645194133748531233),(711,43525941701104616490885152),(712,72539607897473163519901710),(713,927847086018904097),(714,127008761372807),(715,119860660584590),(727,4058770143805837008938),(737,576514084792041504),(739,9335174030110903435477),(740,6567811093198391132246),(746,139101174407328),(750,968389382431170695),(755,16913399937),(757,4722803382616336883729),(758,7711315536895317106717),(760,1116979577060073505),(762,75264524642109967430238414),(765,4888575734110755161662079082168345),(769,14351864145614343323654),(770,136353267253359),(771,117655663566870),(772,138552290541679),(773,15089887040847405711394),(774,1135044011469701289),(775,436899747295928352),(776,127008761061545),(777,14499591248083033849922),(778,3187043),(779,127007485984903),(780,409860555399315487),(781,4612194960923368357905),(782,508960090112655377),(783,563016481593212990),(784,1097795),(786,3187015),(787,14647165200672710262850),(788,14942313105852063088706),(789,15436136550),(790,15052993570294320398402),(791,16241442930),(792,125908511481958),(793,576527280475324478),(794,563003285104230429),(795,75264524556531677361733805),(796,16107225200),(797,10470080540),(800,927828394791534735),(801,9187505471138766872729),(803,16644096120),(804,4243188036150737166358),(805,544988887132012576),(806,1097834),(807,1589415),(808,4058765631409378418702),(809,4722929486155286315037),(811,680108420758126662),(813,414381198463688735),(817,8965946380572113043576),(824,4058747614811778531342),(825,126456723152998),(828,35667554893689309088047126),(830,1085473625619234997),(831,10201645080),(832,4243233072696968011855),(840,1089990971020664967),(841,810742502202212376),(846,123314123386405014953541657),(848,1121528813870252205),(849,4722803380417313628177),(850,69822623995941924737876000),(852,14429708351),(857,136903694655654),(862,73148535446330700448710801),(863,1134993977985957921),(864,10604298270),(879,12483346490),(880,842260552030011537),(881,12885999680),(882,563003285842886688),(883,132504104452159),(884,118210386124864),(885,13825523790),(886,1121528813870096557),(887,963869287847886934),(889,14630830170),(892,13020577942),(894,114363101438023),(896,3948067152569081397327),(898,941322697374924832),(899,12483616826),(901,1026919683100868776),(903,1135006073687965820),(907,118761685901447),(918,4722803382066581446688),(924,13020627094),(940,113810863341703),(953,1080983764786307162),(956,927840490828922958),(960,12885958762),(965,1089941486219149374),(1002,133056342933615),(1015,508960089509019718),(1016,126457662546031),(1017,16309026945),(1018,531485236149411875),(1019,1026942225639678146),(1022,131956832059503),(1026,837722313356206107),(1028,4722803380417380745247),(1029,977334450822586399),(1031,8855148803293056737310),(1032,1080977169931051089),(1037,9187577558973266985127),(1041,136354878636151),(1044,69521278372141445292343430),(1045,7600851283172822016144),(1049,132506722082992),(1056,1121528814205984944),(1057,15571149026),(1058,87421711761561),(1059,14362394710),(1060,16912531580),(1061,4722659249834732945440),(1062,1121528811319943341),(1063,132504104542368),(1064,105563720523806),(1065,4722803382616404000799),(1066,105565599572026),(1067,16913006721),(1068,119859653386330),(1070,1097824),(1072,1040449725382910154),(1073,15503589546),(1074,58033162122360220509536287),(1075,35667554925223303646330918),(1076,9187564032778806075537),(1077,954875284611940486),(1078,4169401059855294529565),(1079,1135043459901522039),(1081,869282149525782664),(1083,15503605910),(1084,1121530462063755417),(1085,292188609947429303471884066854),(1086,136353804116064),(1089,113811266027679),(1090,14315123807345938333762),(1092,1117010367815278650),(1093,1117010365936230430),(1094,1080977170870689822),(1095,15369437304),(1097,842260551895662682),(1098,14430003350),(1099,113810125045910),(1100,1117025761380720704),(1101,132504104698040),(1102,9298280537558256320614),(1104,1139547611231748312),(1106,16913465473),(1107,16644964481),(1108,16644571265),(1110,1139543209829310624),(1112,15571148998),(1113,15503540366),(1114,1035941174596984862),(1115,8929260079443331440723),(1116,8929061886975671803965),(1117,4722803380417381130272),(1119,15503745190),(1121,4722659247634971361311),(1122,14429634694),(1124,8596759261228663439377),(1125,63228831621216),(1127,3948013104425213616154),(1128,139101174431917),(1129,981870487116439579),(1130,9150670557827942449320),(1132,56523443995662095878242367),(1133,12953395342),(1134,133056343752823),(1135,8486340030308973068315),(1136,16711983288),(1137,626472924550663518751311913154),(1138,8855414550312466382990),(1139,138553096110173),(1140,126457662529632),(1141,1040445326732312755),(1144,4722929496602325114972),(1145,65289669010057027776749704),(1146,113808983597127),(1147,138554371571884),(1149,12483412103),(1150,1135041810500378803),(1151,6161744005855072501830),(1152,1089973376754548902),(1153,1121530463741477014),(1155,114363102060679),(1156,102266393952422),(1160,76171218835662161023672476),(1161,8892357580805304344770),(1163,1117027414004408500),(1164,15503655062),(1165,38688024583653332080656413),(1166,562982392370028573),(1170,12684992654),(1171,118211594018951),(1172,10671546454),(1175,1085497268072218825),(1176,11141234737),(1181,118211594215559),(1183,972895730301157543),(1184,806209212203679826),(1186,5111783787408652626005325860470984),(1190,106664641618063),(1192,563012083009781840),(1194,106115020226720),(1195,133603213492374),(1196,72845492303137862524829848),(1197,4722929492202801815581),(1199,119310837670039),(1200,136905573990569),(1201,4612095881731566354463),(1205,127007620407462),(1207,117112015798416),(1208,1121528813870252208),(1211,508966138433773641),(1215,3579064710501799034897),(1220,508966138500882511),(1224,132506655146153),(1225,118209446600734),(1226,1035926881885814886),(1229,9187577559523492823249),(1230,13020627103),(1232,981899081869263046),(1233,118761685926023),(1235,114363102478471),(1236,136905573990553),(1238,69521204589670402503540930),(1239,13356171399),(1242,4243215057748501389391),(1243,563003285842837578),(1244,2515308503280075497729613917339700),(1246,1121523315976634537),(1247,102815948218510),(1249,70126220951341723301773506),(1250,127008761307271),(1251,1121530463808970936),(1252,1121530463808970968),(1253,136902151028886),(1254,963857741700538454),(1255,1080992019110232231),(1256,106664104812695),(1257,9150553451042149302470),(1258,1135039612819472588),(1260,4058644027621698166801),(1261,9298280542510689689769),(1266,1040450275608510671),(1267,65289927304959721206308938),(1268,1121528814205984976),(1269,136905573990593),(1271,9187573055923462799573),(1274,596758433233301061579059953696),(1276,76171514199764864455123152),(1277,1040449725516660871),(1281,13020561578),(1282,9150566928848098377817),(1285,87971601719431),(1289,15503655088),(1290,87971601694855),(1291,481935193277063238),(1293,106115489833113),(1294,133053390438535),(1295,7383104138712932523469848743329835),(1296,4722659249284574347289),(1298,8929206035155875692742),(1299,1085494518957662409),(1300,1121523315976626377),(1301,132506990485680),(1302,105563720646689),(1303,1026926829993599118),(1304,127008023134343),(1305,495454789460271181),(1310,9150666051479267508390),(1311,508960090113040416),(1313,127008090284167),(1316,133603213639846),(1319,1085473625417687185),(1320,508960090381475872),(1322,136902151209136),(1323,133053390569622),(1324,1089998115900219527),(1325,13020422201),(1326,9187505488733838868674),(1327,11342585998),(1329,9187505488733100589209),(1330,623997044361412295409798979800),(1331,1121523315305537689),(1332,139104932921525),(1334,139104932790453),(1335,136905372663977),(1336,127008760782983),(1337,136905506881717),(1338,38690238436166247341891675),(1339,106115422945453),(1340,1026919682631098536),(1341,106664977285279),(1342,9187568539678377894089),(1343,13020283014),(1345,4612194984015327404061),(1346,481939042305957930),(1348,123616834470152191827386402),(1351,136902151209120),(1352,4612194984015663161404),(1356,8523377664984039940300),(1359,127558852591751),(1360,133055538471123),(1363,1139547609419415733),(1366,851282595966926990),(1367,596757225045801650684908077250),(1372,1121523863249158325),(1373,4612208489314705178653),(1374,87971601784974),(1376,101167016435847),(1381,4095614081911188873233),(1382,132502560841870),(1383,119861331804371),(1384,16979951787),(1385,132502292406414),(1387,13893132447),(1388,6530723898583639588896),(1393,113811265994897),(1396,106114214789265),(1397,1121528813870399654),(1398,4243246592293017018410),(1401,102815478538382),(1403,7084252339176946802713),(1404,4612194978517701885969),(1405,563012083009683516),(1406,8855274911783164182555),(1409,1089970077414260850),(1410,1026926829993599111),(1411,8412589102054218555569),(1412,13893042335),(1414,1026919682899542184),(1415,837768498281513018),(1416,87971601784967),(1417,810742502202261534),(1418,517963990832963606),(1421,864790096045736000),(1422,7084391996402309595200),(1423,105563787747392),(1424,1135039612819210412),(1427,113812339548224),(1428,87421443252359),(1429,1085474174435377311),(1432,1139547061341700269),(1435,14429864071),(1437,32342344752912631104413710),(1438,8523413693231168536710),(1439,12416532649),(1440,414381199336292426),(1441,87421510402183),(1442,11946606727),(1443,1139543210835968173),(1448,896279553872953431),(1449,1094495120403849351),(1452,7084387492802749333567),(1453,102265722757255),(1454,4722929486155488034848),(1455,837755298839748666),(1458,102815814172822),(1459,119860996235451),(1464,927820695659610193),(1465,878308042290372780),(1466,103916399698089),(1467,1121529364297031849),(1468,752189109372567687),(1470,1080950780377014302),(1472,127008761053319),(1473,6899893028267926626334),(1474,86871150551070),(1475,1044962120163614886),(1476,11812397191),(1481,3894668354305272384229498044219424),(1484,1139547609419653289),(1485,1121530463741477031),(1486,9335174027362191507637),(1487,33249408052505077646352398),(1489,69521278372141447976697990),(1490,932351787843059878),(1492,131957033476281),(1493,9298140884736309698590),(1496,563013732679901244),(1497,1103515512053415966),(1498,1121502422638133421),(1499,136902151127206),(1504,1116976279464910935),(1506,76473745650141829424029863),(1510,102266393952425),(1513,139101174407344),(1515,9335079428126758240424),(1516,1134975281925840971),(1520,8523413690482456576143),(1522,117657945587801),(1524,65893541236683935987580992),(1525,15906324651),(1528,106663299440782),(1529,130304611582118),(1530,10671480928),(1532,106115490029744),(1533,873799493920940175),(1534,15503655090),(1535,517963990765748250),(1536,13892706334),(1537,136904768397462),(1541,9150675063626660118694),(1542,16175112368),(1543,9150670557827808231591),(1544,9298194954321929101383),(1545,8523422685585539956886),(1546,15235195059),(1550,124806650757288),(1551,1117024664487215272),(1552,1026923531391565992),(1553,810742502202335366),(1554,4353949574183386759218),(1557,13087531094),(1558,8412584596256037666983),(1559,869298094524948647),(1560,136902151209129),(1563,8006783231187412508806),(1564,9298280542513306992820),(1566,1089998117779488927),(1567,136904432885932),(1568,98967590600810),(1571,13020627078),(1572,8412589097106416173224),(1573,1121497474366013608),(1574,139104932995265),(1575,569508637365048019613859307578),(1576,1139547611231748280),(1577,8486484121854260568154),(1578,981897975645864011),(1580,3948017612972643278879),(1582,98967590600800),(1583,70376663924798),(1587,10603733055),(1589,270248416590946333),(1590,106115489857681),(1594,4612122903329330561041),(1595,123315045737123898500644930),(1596,837770697841623155),(1598,87971601793169),(1599,562985691509096480),(1600,76171514199765414411894955),(1602,117660630130774),(1603,70376663924795),(1604,563014831989858363),(1610,1121529912375124149),(1612,132504104640691),(1614,1121528813870317752),(1615,15571148995),(1617,66498926925102680015872140),(1618,576525631073640507),(1619,810742502202146832),(1622,1139547609419653304),(1623,1117025762320244814),(1625,495439394216599566),(1626,977344347165614102),(1629,1117019162029252638),(1630,1080962878159519856),(1631,539769061058762446553242501160),(1632,1135026959979126877),(1633,9187573055923462537397),(1634,4243233078744013488178),(1635,1121529913448792245),(1639,9335174030110903369933),(1640,1026919682966642856),(1641,126451824091242),(1642,9335169500120178032760),(1644,869297544030847121),(1646,864774697848676383),(1647,711652310518341665),(1649,711654513232846881),(1651,9150512885652569923662),(1652,9150422813660022513722),(1654,7895891089862395871265),(1656,963857189662777374),(1659,596758433196655324194147631256),(1660,9298280515572386455729),(1664,1035947775424913498),(1665,1135033564296872055),(1666,8486186877131357364311),(1667,1117012568717582426),(1669,1117024663345487984),(1670,1089975026156241062),(1672,4612194978517702271008),(1676,1117019163908300858),(1677,15235473559),(1679,136355684073591),(1680,8929151952371149709393),(1687,1117025764601946224),(1688,1080990362393010288),(1689,1090003066655006832),(1690,1089997567486255182),(1691,1040450275608486038),(1692,1026919682631073959),(1694,4169428079254035374094),(1698,623997044361407791257596919988),(1700,13624606854),(1701,1080990368768385136),(1702,1035945572509343772),(1703,7896044216647773003834),(1713,8043618171438351753274),(1725,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136445082891379 0x32141888672865b 0x63427088a9065a 0xbfc11e431190ae) (w 0xc444b08571144a 0x22842b080b30bb6 0x22a40c684e109b2 0x15c4434423d90ae)) (q (w 0xd62188c4ff08fa 0x13fc2b4432f831a 0x138442b832f0632 0x58a11ec23d1152) (w 0x139c2768a330fea 0x11d42448307062e 0x2d41fd8cb308da 0x1e0442a83430fe6))) (q (q (w 0x17042ed85d90b6e 0x2144059851710ae 0x12e42b0885901ae 0x22a427084cd0ce6) (w 0x2ac19088d28167 0x2cc11e40ab90b2 0x22a40c685a88167 0x2ac236878082c7)) (q (w 0x215c0b184d708ae 0x3940c988a909c2 0x158442c80d710a2 0x2cc2e780b3087e) (w 0x2d421940ab90ae 0x2ae05580f88167 0x1de427f81d11081 0x35e4e48573065a)))) (q (q (q (w 0x1427e830f10d5 0x244c35089e9183a 0xcb424f857301ae 0x27242e384cd193e) (w 0x3961be852e81af 0x122425186fd09cd 0x125c2d98b030b06 0x13fc0028c41132a)) (q (w 0x136425c833d09de 0x136462440f981ca 0x47462e4163867a 0xb042db8b58831b) (w 0x240b18231031a 0x2ac0028b1b03ba 0x6fc07284d9067a 0x14cc0e880f90a66))) (q (q (w 0xc2406b8a6d01f2 0xf642c38c5e81cb 0x1d7463387610a22 0x11207cc0ab0e5e) (w 0x2194362416398ce 0xe0c05582bd0156 0x58c07283a3145a 0x28b4382418d84f6)) (q (w 0x244a0c9c0ab0746 0x8c40c987af195a 0x35c07280f9031a 0x1c6c48d86b0831b) (w 0x170c0c9c0ab0e6e 0x15c42db85ad0462 0xe0c055815b1226 0x3e40b183a3145a))))) (q (q (q (q (w 0x8f42e18c5c847b 0xe8c51683830156 0x115c2b884c4847b 0x8f419b839f1226) (w 0x35c07280f9031a 0x55c5cc8912831b 0x2ac62f423d81f2 0x39411e818c8613)) (q (w 0x238a0c6ca6d01ae 0x2ac5c9423d893e 0x64c15e81f2862f 0x16dc18b82a70156) (w 0xe8c5168a6f0b6a 0x844118827b02c6 0x3e411e84c50b5a 0x39406b818d087e))) (q (q (w 0x63628887b281f3 0x88423e813501e5 0xe8c02481bb161a 0x266c5378337073e) (w 0x93c12185a90a5a 0x3541a941938b5a 0x1cbc3ab83d90d0e 0x2ac2d6824f0326)) (q (w 0x8f20c9c3a30706 0x39407c819315ae 0x16dc23d871481cb 0x11f434486ab021a) (w 0x16b426b8231049e 0x1de427f874b0b52 0x321a07cca6f14da 0x34d42db87150142)))) (q (q (q (w 0x1cc405580f90ad6 0x12b206bc0d701ca 0x16b2072c9c30656 0x58c62f40f9996a) (w 0x12c46d41938156 0xec00e805e83e7 0x98613080ec847b 0x95c345810f0f11)) (q (w 0x273436542578d5a 0x1e2408d810b0d16 0x1a2c0ec8260862f 0x3dc11286ad021e) (w 0x7644aa410f8f12 0xa4c12b422581ee 0x1bbc0f282d305aa 0x3dc0878cd9044a))) (q (q (w 0x43c18b8732821f 0x21cc0678a1a821f 0x1ec04d80f3001a 0x1ccc35686cb108e) (w 0x4740898ced0212 0x43c33280f70f12 0xd0c2898520801b 0x26e268853480f7)) (q (w 0x1d5c3a9886d0c75 0x2ae2067c7650e96 0x94c663410f8422 0x8962ab8bb08227) (w 0x12c20b9c1730eb1 0x95e0dd853506f2 0x18b2130c5130b5d 0x194a18bc4010806)))))) (q (q (q (q (q (w 0x2ac24043198be6 0xcb6223837a8643 0xdc2197c51518bd 0x2e7a19ec3430a26) (w 0x5bc31c434d85fe 0x32f21acc22d06a7 0xdb610882450522 0x6940d0820d0369)) (q (w 0x2dd41088353197a 0x1d9439c836d02c6 0x1f4c61287da841b 0x7b431c80431166) (w 0x16f43d283b10bca 0x255c3f186a90f26 0x8461a9822f06a6 0x8bc1388b430c71))) (q (q (w 0x8461a981630422 0x7d45838a550015 0x177c1068211045e 0x8361a987c50eca) (w 0x272c00585b70769 0xd9462f421186a6 0x8343e280ad008e 0x844055863903ea)) (q (w 0xd4c4ab8d2f06b2 0xdb653888b2815b 0xd941b68d3318bd 0x2ac10689570512) (w 0x32f40c787590422 0x7d41ac80ad049a 0x32f2056c3530c72 0x8ba106c2410496)))) (q (q (q (w 0x64a056c353015a 0x21c31c4211848a 0x8421bac0ad06b3 0x8461ba85bb1a5e) (w 0x10c417f846f0f25 0x17841e38b3f096a 0x6141ba86d70422 0x87c1108765197a)) (q (w 0x1f941068699015a 0x16ec60583c6841b 0x8340aa80ad0442 0x1d9400881508423) (w 0x342c0c94375815a 0xdd40de843113a2 0x1d94106823f0422 0x836056821f0442))) (q (q (w 0x834121824d1979 0x2b41868638841b 0x836106818f0423 0x1d9410681b317f5) (w 0xf1c0c94375815a 0x7d46108b070c22 0x63c3e281bb044e 0xa24697876513a2)) (q (w 0xdd4056820d0b76 0x18e20c9c3530422 0x23ac1134211811a 0xd941e38171096e) (w 0x8343b2828918be 0x161405581630b76 0x1f8c05682110f26 0x9ac0da42118b76))))) (q (q (q (q (w 0x7d46108b071862 0x18e400b8011044e 0x2b43e2876514ee 0x842056c193041a) (w 0x8343b280ad133a 0x2ac16086c4815b 0x160462f419382c6 0x84666e8736841b)) (q (w 0x9ae0a984ff11a9 0x9245478cf905a9 0xdd61218b0886a7 0x137a1bdc58300ed) (w 0x16ac0aa837d8672 0x1014275439d9a8a 0x196c25f8852876b 0xf4604082ba877f))) (q (q (w 0x1ec21fdc5b90aa9 0xb3a200cc5f06f6 0x29dc385426d84da 0x10be10f88e103ea) (w 0x87c2db89db04d9 0x317a136c1f9085e 0x1c2a217c62b06f6 0xd440db843383a2)) (q (w 0x125c217435183ea 0x22fc315442f8942 0x9b40b180ab085e 0x9b60a1822303f2) (w 0x16f447e80f90de5 0xbbc10f80750b6e 0x24a40fc862f0286 0x9cc0de40f984da)))) (q (q (q (w 0x842217c22304db 0xb3434786cf0206 0x84646587b08207 0x3e410f8473085d) (w 0x87e69a8c5e81f3 0x1ed2166cbab0d9d 0xd4a217c81116e2 0xfcc1ef43538b6e)) (q (w 0x93426c8c3887bf 0x8b4609832687e7 0x7e4385824d07e6 0x317a1f9c0f903ea) (w 0x81c480446f8142 0x19c38d420782f6 0x31342b1406791ce 0x11141f2447589ee))) (q (q (w 0x12561218cc288f7 0x7dc2b7855514e5 0x16842aa449f8486 0x2cf4538813a8947) (w 0x11ec3d844ad82e2 0x161c2ec85e50bc2 0x1b7a25ac5870da6 0x12f6011813b002e)) (q (w 0x2fc225fc16f15e5 0x5f4260c04915ae 0x2b5c47d8a7e898b 0x9c456044e18092) (w 0x4d40b7875900e6 0x3cc27080b714fe 0x12456b84c5112e 0x924584413582fa))))))) (q (q (q (q (q (q (w 0x177c09a84c58016 0x2b5c37c413582fa 0x193c0de819104e2 0x73c56b8049112e) (w 0x193c0dd44c18982 0x2b5c02481350982 0x12fc53f413582fa 0x4d401187150e96)) (q (w 0x1baa25fc17d01ea 0x5f409a84bf0086 0x12fc04386ea897f 0x239209ac17d026a) (w 0xf520bec097186e 0x5f4012894514fa 0x5c0b881b103b2 0x2e6c2ba83d58016))) (q (q (w 0x16f416882cf0016 0x177c0ae828f0b76 0x58c2db82210dce 0x2c0b8846285a3) (w 0x177c16885b70b76 0x4d407081630dce 0xb4600b82210dd6 0x8841688c2f04de)) (q (w 0x88609a80e102c6 0x58c2ef8bb70015 0x2a137c13501c2 0x3840b185df01f2) (w 0x88413742d1826a 0x187438d422185a2 0x197454783ff01ee 0x2c1c0ec82350d66)))) (q (q (q (w 0x1c7c389826f174a 0x8c38a86e70e4a 0x177c00582490442 0x9be09a80e102c6) (w 0x86452a81b10979 0x2c37382491736 0x23c2168c5df02c6 0x35142dc87231ac6)) (q (w 0x2c3c46880930e56 0x5945cd855705a2 0x2c124826f02e2 0x88401186e70e4a) (w 0x4d407085df02c6 0x8a410784628443 0x9244818919045a 0x9be2db85bb0016))) (q (q (w 0x8a453b81651841 0x1b9c13742d1845a 0x4d407081630442 0x23446a2426f8bbe) (w 0x83c0b28549161e 0x240c48c822d0452 0x884137800b0492 0x4d407081630dce)) (q (w 0xc9a09ac0230bbe 0x83c05488d10a92 0x8a4481891902ca 0x2c124858b045a) (w 0x3ac48e86c88443 0x6d60f68223036a 0x6d45db82251735 0x1aac13d81a10efa))))) (q (q (q (q (w 0x24c16a82cf0f0a 0x2c12481cd11a2 0x6d63bf87150442 0xdec112c13518bd) (w 0x1fc43bd87790ade 0x9240b881651736 0x9be0da877f0016 0xce4193c2b509bd)) (q (w 0x1acc107895f0b56 0x162c0e98b070cc6 0x2edc3a5824911c2 0x16e43ba44bd8016) (w 0x1b243bb881108d2 0x1e14155812d0246 0x8d468685b301ee 0x9bc25e82d5059e))) (q (q (w 0x8840058249036a 0x9be5e68b0c836b 0x1f6215dc2bb0261 0x11a62c38d01096a) (w 0x3dc62f82bb07c6 0x249444180410dbe 0x127c13780930342 0x16cc2dc83c7091a)) (q (w 0xb545c48a1311c2 0xaee0058249059e 0x2e6c2e882191a89 0x284c16782bb1a1a) (w 0xcd215dc00b0492 0x13140be80251a92 0x6c46a28219151e 0x92400b81711736)))) (q (q (q (w 0x960e981d90016 0x6f447280190281 0xe7445f894d02fb 0x2edc48086b3041e) (w 0x7640058249004a 0x64024808e804b 0x22fc25b843b02fa 0x29a404b833909be)) (q (w 0x34344808a8f0d66 0xcd6144800b0492 0x2e6c0d88573145d 0x9244708025066a) (w 0x960e981d90016 0x2e6c0d8856f145d 0x7340128663176e 0x8840da82bb03a6))) (q (q (w 0x924470858b026a 0xb8c1c040258016 0xd5c1bf41b585c2 0x69461141d38702) (w 0x2a2110cae905aa 0xb54574820b034a 0x2a6124858b151e 0x9242ea8221151d)) (q (w 0x86c1ed806e8417 0x1be2b9829d154e 0x8860f281df1845 0x308a14ec5d11035) (w 0x88416782a1178a 0xa8c105812f00de 0x2edc11480170bce 0x2f4a00bc0250492)))))) (q (q (q (q (q (w 0x1be01285e703b2 0x4be15081df14a9 0x924470806f0e15 0x229c00b85e7025e) (w 0x2bf4133406f804a 0x4a409681ed0e4a 0xb3c13d80170152 0x229c124806f03ca)) (q (w 0x31ac367412f804a 0x4bc2fe871b0d62 0x1bc0f282cf04f6 0x7b4054812d0252) (w 0x944538249002e 0x5b414e82ce802f 0x5540c3824502f6 0x1be01285e7048a))) (q (q (w 0x2a612285b30099 0x1be012806f114d 0x117a097c8a70049 0x5f421d8049035e) (w 0x2e6c19c809709be 0x29a45e98aa71206 0xa2412485d50ae6 0x257c193416d8b66)) (q (w 0x240c5cd85b30672 0x1de42b98a69154e 0x24020bec24911a2 0x9240b888bf02da) (w 0x308c480416d8b66 0x16cc0b68345000a 0x1bc00b88d102fa 0x5e097824911c2)))) (q (q (q (w 0x44c5db8339139d 0x179a037c1f7192a 0x2a00bc025002e 0x17542844025914a) (w 0x44e626884f115a 0x99c2a1853b0a3d 0x14ca097c445016a 0x24c0d486ab0bda)) (q (w 0x1dd42df849f161a 0x29546268777181a 0x2c1248a13091a 0x5b600b81db08ea) (w 0x4d40b685b9043d 0x924509877b013e 0x5c0ed84750016 0x5bc3a5813e813f))) (q (q (w 0x1d2c04f86c914f6 0x5c23a800b0492 0x11d40058c4d0c1a 0x6ea04fc01703b6) (w 0x2d1c0b8828917c2 0x2c3445285b304d6 0x8fc12482450016 0x2f5a0b6c1db181a)) (q (w 0x1041bf417d91a2 0xf7c4ac8131030f 0x135c1ba89eb012e 0x86414d816f0452) (w 0x226c11a8c99021e 0x76c0b68a1305aa 0x17cc0cc4097804a 0x1b1c21e86f30c76))))) (q (q (q (q (w 0xb943b88757017e 0x2fe2108a6308c2 0x1c4c3ab83bf0ea5 0x239c5d9856d1226) (w 0xbbc50141998b7e 0x1d5a0d7c5b90af6 0x176c4898771056e 0x16fc0cc856d0bb2)) (q (w 0xde405f89eb035e 0x33dc1c1839b06ee 0x6a444180470a66 0x2c3404981a1124a) (w 0x30340be8025012e 0x5b416a80f71136 0x54c137409783b6 0x76c606809702aa))) (q (q (w 0x5e09a8017013e 0x29d43ba40978b6e 0x10041ea877d0f0a 0x6b42de827901ce) (w 0xa3c5fc806f0aea 0x5c42ab8c23078e 0x89c0b28b9b02de 0x2b453b82d107e6)) (q (w 0x179c12488e106a6 0x5c09a8097004a 0x27e07c822c812f 0x5a05fc249176e) (w 0x19f461140e78b76 0x21340b580e716ee 0x5c12488e1017e 0x16dc0124097812e)))) (q (q (q (w 0xf3200bc097002e 0x27c11340978026 0x39e26c8534813f 0x3e6021808701e9) (w 0x5ae17e8a5d09b5 0x2aa0b6c36909e9 0x20416540d381a6 0x35e62680d68333)) (q (w 0xe3a0d7c1e90925 0x44c05541df8a1e 0x796198893e8227 0x4d2105cb3b0269) (w 0x17e4048421f92fe 0x886178842c8123 0x58a11fc3311359 0x107c12e424591b2))) (q (q (w 0x5b60b6859084bb 0x392133c58518bd 0x161c19740e5993e 0x9e6467813484d7) (w 0xf9214ec0491051 0x17fc35242a18046 0xade0fb83fa8547 0x30215dc3371289)) (q (w 0x176c1b540c18c02 0xb462d384a28597 0x8e20c1c6010305 0x8c22e42398046) (w 0xacc05582be85c7 0x242157c2af0567 0xbd411040918b16 0x91e2fb82468443)))))))) (q (q (q (q (q (q (q (w 0xd12177c5ef08b1 0x15bc15b43278486 0xcbe2a583f6856f 0x165402984850095) (w 0x12b42eb81bb0562 0x2d1c59884ff02e2 0x5f413782c70563 0xa2409581db17a6)) (q (w 0x17e408987af0eae 0x942d985b7114e 0x5f600b83690016 0x14cc0dd80530751) (w 0x76c60781eb1456 0x126c089801706d2 0x174c00588a7058a 0x1ee40be81eb804a))) (q (q (w 0x2f4c1588b0c82fb 0x4ac0ed81eb19aa 0x126c0be85f90eda 0x229c16281130512) (w 0x2c01285b30b6e 0x81a005c01706d2 0x960aa800b0492 0x92426a8c510191)) (q (w 0x92462540c98016 0x7dc15a41138016 0x324012417d92be 0x23440548112804b) (w 0xc9a054c00b0492 0xda40aa8aa702fa 0x9241168bb7002e 0xa3c08940c98016)))) (q (q (q (w 0x5f60058bb514aa 0x9419388d10225 0x44a0f5c00b0492 0x32646881710192) (w 0x9245e982950151 0x92406440a98016 0x2a40f580250016 0x11cc09d40258b6e)) (q (w 0x2ff405f88bf0286 0x2a6005824902e2 0x83c359837d0b55 0x941248d450256) (w 0x2c05f8bb70152 0x4ae5568a548193 0x162c4478473160a 0x32403780bf0492))) (q (q (w 0x4aa0f5c00b0152 0x2dca05fc00b017e 0x4b431d412b839a 0x3dc07586350096) (w 0xe2c09582d5017e 0x311c42e88490c72 0x8b4064806f03d6 0x2c124801706d2)) (q (w 0x311a025c0a9004a 0x118c04985b9019e 0x5f410c80f704de 0x223c0d88a5505aa) (w 0x5c1b480250b16 0x12c40d816f02ca 0x2fe00580a90492 0x44c0e6892514a9))))) (q (q (q (q (w 0x12c0b2800b00de 0xaea037c0bf0152 0x24175861d07fe 0x76409f885d0c72) (w 0x15d454782cf01ee 0x9403784630432 0x2c05482491036 0xd2a012c04b02de)) (q (w 0x226a025c36918aa 0x162c44781db185a 0x2c124809f004a 0xdec10884a480df) (w 0x12e44f582b70f6e 0x8d4087821902c2 0x5c1b488e91136 0x76c509848d0f62))) (q (q (w 0x2a60058249004a 0x6dc2398757027d 0x2a408989250342 0x92444d8c4d0c1a) (w 0x2a601281db0016 0x2fe2f984530bd5 0x1e6436586650d5a 0x19b405f86b48193)) (q (w 0x32205fc7d90da6 0x4c412e80bf08e2 0xe0c029805112de 0x24940d480310a66) (w 0x5c1b481530126 0x284c16a889b189a 0x2a4005824903b6 0xc6431d4051804a)))) (q (q (q (w 0xb5407b8c4d1092 0x11cc054802503b6 0x27ac1ff800b0492 0x226c62682ab0432) (w 0x94005824900de 0x7cc089409380a2 0x11cc0498a4f0536 0x9444d801706d2)) (q (w 0x24e028800b0492 0x14404981910371 0x146012806f03b6 0xbdc4b788f70a65) (w 0x135c4f5808b084a 0x326408782190452 0xda40dc892514f2 0x226c2c5888f002e))) (q (q (w 0x48c48881270252 0x1bc0ed82d500a2 0x940058249189a 0xea4176813e8127) (w 0x44c0d485331456 0x3ac114822d1932 0x48c488809308e6 0x226c16a80510252)) (q (w 0x5c1b4806f03b6 0x2c0128c4d0492 0x1b4c2c386ca8017 0x1b3c0258668802f) (w 0x1c82012c7b30eee 0xc82028c58708d2 0xba438d406f8016 0x2a6046814e8127)))))) (q (q (q (q (q (w 0x5da05fc4830fb1 0x33a451f40c9816a 0x3ae5ec87aa819f 0x44e07b80dd01f9) (w 0x58a091c5f10e89 0x72432c41278016 0x12043bb41298dae 0x4b622287848257)) (q (w 0x1dd2098c3ff0dc9 0xd9c39a412d825a 0x5f60eb843282ef 0x6a63c185150fad) (w 0xc220f5c1211415 0x7b443b41f3808a 0x1d04286873c840f 0xf5c3fb8aae8423))) (q (q (w 0x3b600580ec8433 0x1ac439b81110cd1 0xe2c39241118336 0x39e0eb80e68337) (w 0x13ac240838718ed 0x19ec11d86da846b 0x32e19280ca8493 0x9760e781d51625)) (q (w 0xa4c671426f9706 0x2a12149c6cf0206 0x31b408142958312 0x2c4a149c29301ee) (w 0x52c169828f0522 0x554137414b83b2 0xa4c0a580fc83b3 0x1fdc06d414b81ee)))) (q (q (q (w 0x2e240dc809d04ee 0x1b0401d801d047a 0x36e03586c70da2 0x95410d85570a31) (w 0x2df40fa82ef0db6 0x1ac06d81dd0dae 0x16f436c82cd04de 0xa4c36e86d50b76)) (q (w 0x7640a5829701ee 0x86453240db8b6e 0x142c391414b899a 0x1aa40b141d98e4a) (w 0x28c109809c8433 0x1aac28986b68427 0x170c06584ea8437 0xa04011884b057a))) (q (q (w 0x1ee408e86748197 0x21041af897084df 0xa3e00586c484ef 0x2ac16084fb0125) (w 0xa462f985c48127 0x1c82149c10d0d61 0x317a14bc7230912 0x4de02280ab026e)) (q (w 0x7ce101858703e5 0x5de2dc85b302ed 0x2c05583690449 0xa6e202864a844b) (w 0x8ba155c40507cd 0x5bc2cb801904da 0x3082136c5bd008e 0x126c116822f030a))))) (q (q (q (q (w 0xade2dd82888563 0xa2e0b7826d0515 0x6da028c05101d9 0xaee0b7818f03a2) (w 0x61625781851479 0x18ea007c00f0121 0x254436b42c5810e 0x72439f42c78dba)) (q (w 0xcbc51342cd8cde 0x22844ea82fd0656 0x9dc52e89ef1392 0xb3e2668349181a) (w 0xb4e69c8c1d15d5 0x8fa0cfc4d9033d 0xb5617984170772 0x1cd2174c5b30f75))) (q (q (w 0x2d9452b42eb9a22 0xa2415a8b3d0032 0xbce68287b0856b 0x5400c856714b1) (w 0xc260b883e9167a 0xc6609380870289 0xa2418c854f10ed 0x21dc1048cd08633)) (q (w 0x5400c81390376 0x86459e89af06da 0x5c41f488430936 0xc6609a83690632) (w 0x4d41b482190611 0x2d6c0a242198512 0x3c402186de8643 0xc960218a1481e3)))) (q (q (q (w 0x197407b80cd0e35 0x4d42ef81eb01e6 0x8c36f80870086 0x11140d540cd824e) (w 0x18ba0d5c1350bbe 0x1d404389290cf2 0xcae09381350bca 0x177c0d581190ca9)) (q (w 0x82c33241ab888a 0x3dc5fa81ab0f22 0x1b8407a80ef0062 0x211435485bb0656) (w 0x3340228127016e 0x111408d811881df 0x1e3c02285df0f62 0x3bc42286950632))) (q (q (w 0x49c06680b70d52 0x22dc2ae40cd8632 0x10a43c786b50fa2 0x1aa40668319026a) (w 0x195a077c5bb024e 0x46609a83050bca 0x17940db81ff0a61 0x139c2778ad90bd2)) (q (w 0x1e5424485e90bbe 0x17220d5c1270d52 0x6aa0ffc27313a2 0xd0c14680ef0b76) (w 0x2a0c056874f03fe 0x1aa43c88045089a 0x43452d8135024e 0x49c354874f008a))))))) (q (q (q (q (q (q (w 0x1aa43a780ff0d16 0x49c35486ad024e 0xe142b2410d819a 0xc040488abb03fa) (w 0xebc3db8b030b86 0xd0c5a0846b05ba 0xc6409a85e50bbe 0x19220d5c045051a)) (q (w 0x6ac3d987dd17ca 0x3dc0928075010e 0x31f407a89bf14be 0x16ec09386a9007a) (w 0x10a406685c111ce 0x4641024125821a 0x1d843ee80ff0762 0x33407785bb024e))) (q (q (w 0x348438040ff821a 0xd0c5a083b10f6e 0x16ec1b4812501fe 0x10a406685c111ce) (w 0x3be09a80ef021a 0x3bc35b86810d75 0x4d421488e7021a 0x3be2dd80cd0b82)) (q (w 0x3fe1ca82c51689 0x436117816f0489 0x18bc1a1846b1251 0x113408680870c9a) (w 0x16ec077827501fe 0x3be0668127026a 0x8c3898485024d 0x466236813481ff)))) (q (q (q (w 0x49c08c80a701e9 0x26433880ec824b 0x3fc09280310086 0x358c39081270bd2) (w 0x33407784290046 0x1c8c18c81350686 0x1c8a07fc02301de 0x358c07880a70232)) (q (w 0x49c07f80cd0852 0x336005802301de 0x3be21d831504a1 0x3c63dc851d08d9) (w 0x1e0c1d680c90f51 0x17745a986db0e52 0x191c0218097008e 0x6fc0dc87df0fd2))) (q (q (w 0x2ac13482bf0312 0x2c0b1800b0e8a 0x1e9c06687ea812f 0x8c39385bd0b6e) (w 0x317a07fc78b0193 0x3fa08cc7b701a6 0x34c3db412581a6 0x1f540b9862e8357)) (q (w 0x3fe06980ff0846 0x13440b481d704ad 0x2bac0d68b2082d3 0x1e541da87e9099a) (w 0x16f43d380ef088a 0x142c3f185b70fd6 0xa2406984230faa 0x7c07f818f0fba))))) (q (q (q (q (w 0x1dc06980c918be 0x8ec63f40ef8f6e 0x5a40e88b0281ff 0x1f74211850b0fc6) (w 0x2c3a141698512 0x1e520b9c2690506 0x35c3f484050816 0x185c3db848107fe)) (q (w 0x1f7421187d50a26 0x268206bc7690706 0x108c3ea84fd0956 0x14cc29a85010b6a) (w 0x15dc2eb40d781ae 0x108c1cf891308ae 0x2c0c3b487c70a56 0x2ff20d6c1d703a2))) (q (q (w 0x175c3ea8215041e 0x115c49787d48373 0x2c0c3b487c70372 0x1f520fec1d703a2) (w 0x7f429482891086 0x76c3a188b9035a 0x97c134827b01ae 0x6ac03081730fd6)) (q (w 0x1f74285811880c3 0x1843f180c900ee 0x326127822880c3 0x1a6c48c824b00a9) (w 0x327202ac07500f2 0x10dc20287e904aa 0x82443b407987fe 0xe001869c81af)))) (q (q (q (w 0x24208cc4cd1901 0x22ca0b9c16f02e2 0x49421187d50092 0x18600f80610312) (w 0x29c44b808b1879 0x108c077872700c2 0x18ba030c1250faa 0x49421187d50c2e)) (q (w 0x6b618a83e88357 0x23d424041fd8f2a 0x34c00f807707d6 0x142c3f180790846) (w 0x5a40ac80550fba 0x1f5403086d90356 0x14a425841ff824a 0x13ac17f843f0372))) (q (q (w 0x9ec14187eb07d6 0x1540ff81b1055e 0x34c00f807700f2 0xa240df80610db2) (w 0x1d0c3ea816902b2 0x1f7428587e303b6 0x3bc39381ab024a 0xa2421187d503fa)) (q (w 0xc7200fc7b7024a 0x157c458817115c6 0x2c5c086e280ab 0x1de0a7819080c3) (w 0x2c144872f14e2 0x1e613981710276 0x1a0c2de840917d1 0x90c12087330e8a)))))) (q (q (q (q (q (w 0x2c3978b1d0862 0x34c397807681a7 0x21dc5fe80190272 0xa241f482ff00f2) (w 0x1b8a03cc00b003e 0x2c03c828906da 0x34e0058b2680f3 0x182077c00b163d)) (q (w 0x21dc104817d0a9e 0x3bc069873b0c82 0x5f2030c00b00f2 0x3be5fe8a1303ee) (w 0x2c03c873b00c2 0x1e410b86e280c3 0x2ac46441258016 0x77a09cc65f0e82))) (q (q (w 0x6fc09c88b105fe 0x34c39880610e82 0x186092800b0cbe 0x184069c5bb0275) (w 0x34a030c07902e2 0x5c403080790062 0x61468d887680c3 0x7dc5fe824302e2)) (q (w 0x73c0ea8b1b00f2 0x34e030800b03ba 0x1d14069820d0e65 0x142c0fb8bfd0486) (w 0x73c0ea87411636 0x1cfc02280ab03ba 0x34e03080790016 0x184069855f0dc5)))) (q (q (q (w 0x194439a40618016 0x49600586e881a7 0x7a09cc6ed0551 0x7b45fe41598b72) (w 0x1104221888482d3 0x3dc505867e82fb 0x6ae06a868f19be 0x1e0a0d8c5b3003d)) (q (w 0x16fa0dcc6750066 0x16ec00f41db8a72 0x2ae00580aa83bf 0x191a0fec54d07f1) (w 0x2cdc32341ff808e 0x81668f882303f2 0x13e432382890b29 0x317a102c2050b76))) (q (q (w 0x82c1d542098156 0x19d43ef80310f72 0x822105c127007a 0x7fc302820b040a) (w 0x1b14094819283ff 0x64e0558c868253 0x34635080d105a5 0x1caa0d5c1ab0d05)) (q (w 0x7dc12e4205819a 0x1492105cbfd1426 0x4ba106c0ab0a1e 0x2ac652412f8506) (w 0x7ee29c81fa841f 0x7a0fbc1f7003d 0x14e414442178ade 0x92e2a9801e848b))))) (q (q (q (q (w 0x7a128c54f003d 0x2ac16042578a8e 0x97e05582c284bb 0x13aa13ac5390785) (w 0x2ac2ce427b8156 0xafe055859e8513 0x166a160c0ab0b31 0xeec00f42c38156)) (q (w 0xc0629c83c4858b 0x148a18cc551003d 0x2ac2e5431d8156 0xcbe05585c28657) (w 0x7a0fcc1f9003d 0x2ac15e43358ada 0xcde0558524857b 0x214a1a2c0ab1095))) (q (q (w 0x14e444c43538156 0xd9e05588c286af 0x22ea1b5c539122d 0x2ac351436d8156) (w 0xdde4ab801e86eb 0x28921bdc0ab1011 0x27bc00f437d8a72 0xe06055895a86ff)) (q (w 0x7a1c7c0ab0c65 0x14e453e439594e6 0xe7e0558a20873b 0x7a1d5c53914ad) (w 0x2ac27243af9492 0xa8605582a0876b 0x23721dcc53909f1 0x14e468f43bb8a72)))) (q (q (q (w 0xf0e29c8d34877f 0x156a1e2c539195d 0x14e402643cd8156 0xfe055803e809b) (w 0x1a4211cc0ab0471 0x14e424843d58a72 0xb8e05582e287b7 0x7a1efc0ab0bd5)) (q (w 0x5d400f405d80ba 0xf96055872c82eb 0x1af2133c0ab04cd 0x2ac13543eb8a72) (w 0x14e4055840084d7 0xfde055847a87e7 0x30e21fdc495003d 0x14e455044018a72))) (q (q (w 0x102e055846e8813 0x7a210c49f003d 0x2ac11a42d185a2 0x32e05580ca846b) (w 0x52a211c0ab16b9 0x14e410c414b8a72 0xba6174801e8433 0x28720bbc177003d)) (q (w 0x14e418444258a72 0xb3e167801e8613 0xad216ac2d5003d 0x14e403c42b58a72) (w 0x3be077801e80f3 0x7a055c0ab0255 0x82c00f40d181a2 0x21420f81fc803f))))))))) (q (q (q (q (q (q (q (q (w 0x4ae12788790722 0x2242b3801b079d 0x1ff410441fd8086 0x1e8c06687e08417) (w 0x10a62db8848879f 0x9a20fec1fd0131 0x144c39143b5876a 0x5c415a442d8e2a)) (q (w 0x1dec576877c856b 0x314c27444338142 0x9860c484ef04c2 0x1f640058c890e79) (w 0x16d42748489052e 0x62427782610b7a 0x13a429f826484c3 0x16d439087d90506))) (q (q (w 0x160c005873d0b7a 0x9942d787a084cb 0x10cc05082610b06 0x8fa130c4ef0312) (w 0x116c37283ff04ea 0x2c3d183910f66 0xbbc22287b2847f 0x1f84277823f0fbe)) (q (w 0x9cc2de85b70f46 0x23dc17b82f104c2 0x16b211fc1a30b6e 0xa443ef85570c86) (w 0x2f943d98cc1080a 0x8fc3c889b507fe 0x16dc2de87e10f46 0x62421981a3093a)))) (q (q (q (w 0x8fe13087d109de 0x334c11f81930e45 0xad211fc0a104c2 0x14a425742618862) (w 0xbb4130426597e6 0x6442db827311ee 0x1c620c8c1a3047e 0x2faa102c023040a)) (q (w 0x10820c8c19103be 0x50211fc3fb091a 0xbb41cd835b134e 0x2b440c881a311ee) (w 0x2b4428341918346 0x1e8a0c8c1a30322 0x31406e41a38ee6 0x9862db890881bb))) (q (q (w 0x68c0d885830411 0x16d42db87190046 0xa460aa832684e7 0x16d42db81930e31) (w 0x3b418d86f285db 0x16dc0d182ed0b0a 0x1e840d88245096e 0x1e840b885b504e6)) (q (w 0x3b2139c5b504e6 0x2d4425b42ed84ce 0x16dc07683ff048a 0x31e2177c1b104e6) (w 0xc9e0d885b70ae6 0x31e21adc3c70411 0x16ac19c84df02aa 0x6c42db82ef064e))))) (q (q (q (q (w 0xf1c2db82ec82ab 0x9140aa8ba9095e 0x313c09a42ed8362 0x2ea425782ed0046) (w 0x9142db80ed02aa 0x5561ff82730362 0xeaa093c6a9024d 0x5540d885b70116)) (q (w 0xbbe281847c85db 0x49c0d8858306b5 0xbbc1db432782aa 0xbf4148824d132a) (w 0xc9c3df875d0f62 0x105c20d83ff04e6 0x1cf2193c1550b4a 0x160c0c943398016))) (q (q (w 0xf1c193833906b7 0xbbc58743398362 0x9ec12c825316be 0x1c4c38d871105fa) (w 0x106c1ff83390e3e 0x55419385a5082e 0x3172177c5b704e6 0x94c1318693020a)) (q (w 0x40c080802f04b2 0x107c17682ef01ee 0xa4463c402f82aa 0xbe01781b10b6e) (w 0x8b2080ca3f0e35 0x12dc21d8ba912be 0x9140aa802f095e 0x694154402f8362)))) (q (q (q (w 0x5fc223821a82ab 0x94e1d385368437 0x94a12cc26f0e89 0x94e27f831109ae) (w 0x98e00384650ead 0x1cda137c11b0525 0x9be0d5826f15ee 0x2172149c38306f5)) (q (w 0x59a176c0430726 0x22ca0b3c2f50936 0x1b8a138c87704e2 0x476004885d023a) (w 0x1d4a0b3c49902cd 0x85416942ef962a 0x75c0e88c9d1392 0x90c61f815e842b))) (q (q (w 0x8220afc167049a 0xd0c37541678a16 0x29c4498bff0c9a 0xc9e0a088b28623) (w 0x9b60248ad704da 0x9b613682450611 0x1e7c06685b70f9d 0x1c7c2de80230e3e)) (q (w 0xe4610483398046 0x1f0a1c9c8430f7d 0x160c104839b8a22 0x126c24c8843132a) (w 0x5740ad81570672 0xa7c04843b783be 0x77463a866a8837 0x1ebc58d8c0d037e)))))) (q (q (q (q (q (w 0x5740ad81570e1e 0x1e321dbc3b70e3e 0x8242c285830c62 0x14bc60681dd0752) (w 0x127424d82f905ea 0xbd61db81b10672 0x574421839b1329 0x126c0ad81570932)) (q (w 0x23421242f585ea 0x1f14285839085f3 0xe4a19cc2f50f86 0x126419c83918b06) (w 0x1e7a1c9c1b10936 0x1ebc57d844502b2 0x1c3c14182f50f8a 0x5740ab8b1b0726))) (q (q (w 0xe420abc71f02b6 0x1f0a0adc49b0932 0x55e19c815b02ae 0xce40ab815b03bd) (w 0x56e17f834682af 0x21720abc00b02ad 0x16f4180415d88ca 0xa2c04742f583be)) (q (w 0x1b720ccc1990673 0x1c5c360434798fe 0xd9a0ccc19907e2 0x6dc1188367837e) (w 0x6343d84391988e 0x1c5c1728a7e831b 0xe44371439387e2 0xb94516848f0282)))) (q (q (q (w 0xfc438b81990016 0xe4402083928723 0x82219cc3390723 0x161c1b48135092e) (w 0xce404083d10c56 0xf0417b84c68673 0x25ac16282fc8727 0xb9448381d3048a)) (q (w 0xe4c0ab8011096e 0xce425b81450022 0xfb2008c48f0722 0xbd407681590b0a) (w 0xfd417f83ad00ea 0x77c07641d38022 0x150c0d8851c858b 0x26a43d4888910fa))) (q (q (w 0x16040ef83d3075a 0xeb417f8acf07da 0x74c18083c1058a 0x64047819900ea) (w 0x1fb2008c01107ea 0xe64367408f812a 0x1b5432c86d7058e 0x1eac059872a812b)) (q (w 0xb940248a7e8333 0x89a008c011010e 0x9d402e41d38462 0xafc2ac808e80bb) (w 0x115402e42c58586 0x55c17e405d85ee 0xb960ab841c858f 0x1217ac15713f1))))) (q (q (q (q (w 0x55c52e400582ae 0xc060ab87f685fb 0x115a19cc15714c5 0x55c586439182ae) (w 0xe6e0ab8c208727 0xe921d4c15714f1 0x55c66843a582ae 0xe860ab83a0876f)) (q (w 0xd421e0c1571a71 0x55c0b5435182ae 0x52e0ab814a82d7 0x3ba169c15705a5) (w 0x55c06840ef82ae 0x55e0ab821481a3 0x34da06dc0db020d 0x26da008c9e50022))) (q (q (w 0xaaa083c2dd05b6 0x1fba10ac2dd05b2 0x1d22155c2db05b2 0xb641f343d18fde) (w 0xe0c1a943d385ba 0x41e083875487e3 0x1d420c1c4450305 0x6c43b78159020e)) (q (w 0x1076289875e820f 0xf4a112c5850449 0x1d8a1e9c1070b0a 0xb7c2a244218fde) (w 0x7b4218c10705ba 0x1dac342807d0192 0x16141e98405080e 0x87420040c9820e)))) (q (q (q (w 0x1d8c26685b7170e 0x41c16b81f50556 0x133460181fa83eb 0x7d421081070116) (w 0x1d3416d82d90e92 0x1dac2c1875b0192 0x1d540f684310afa 0xa2c31041f5820e)) (q (w 0x22c43b41f583ea 0x1d6c2c184a883f7 0x41c16f82d903f6 0x7d4045822f02c2) (w 0x22e3aa80c90e9a 0x1d240248bf110ed 0x32604582d7083a 0x22c0fac5110ebd))) (q (q (w 0x7ec064875a83f7 0x1a1412789188193 0x85403a84070ed6 0xb643a6860707ce) (w 0x3220fdc5e105ba 0xb7c04585e11282 0x1d6a045c10705ba 0x1d6c2c1820903ea)) (q (w 0x2c0458163020e 0xc541e887628193 0x16143b5874d15d6 0x1d5416d82d90afa) (w 0x41c12283e902e2 0x22c0b182090192 0x10ec0fd408b8016 0x91404585130e92))))))) (q (q (q (q (q (q (w 0x3240b88755020e 0x7ac371408b8ebe 0x41e12083a88193 0x3d20fac0ad0e49) (w 0x48421a40f58072 0x110c22089b883f7 0x6c43f342158116 0x7d601181f4843b)) (q (w 0x9e2120cd4f0e35 0xc9436f42798762 0xaae005802302c6 0x58c01e870715a5) (w 0x197201ec00b0046 0x3dc38d803d043e 0x179447f403d8046 0x87e09a83050bd2))) (q (q (w 0x4d401e810103e9 0xf601182ab01ee 0x1c8414b821f0755 0x406011812701da) (w 0x58c080807d0481 0x2c0118127007a 0x6c40ac82048047 0xf2011c023007b)) (q (w 0x2c01181630432 0x2c10c81628047 0x8a01ec02303be 0x16dc01141018b7a) (w 0x33141d8875283eb 0x7b40fc864d0b7a 0x8a4003874f0eba 0x8c093803d0e72)))) (q (q (q (w 0x304443387d883db 0x17a42f280cd0f32 0x1e1a102c13506d2 0xf3c10287a110f6) (w 0x17942db85bd03be 0xf401181350bd2 0xbba01ec161024e 0x50c4948bc10b7a)) (q (w 0x7b403e808700ea 0xebc04f800b02c6 0xf601e82270046 0x21c44980cd0851) (w 0x49e00581630046 0x58c01183690621 0xf3a0b0c1350016 0x29c13c80230b6e))) (q (q (w 0x8c0058163017a 0x58c0218930814f 0x1eaa0f6c16f0016 0x7b412f828d03ea) (w 0x2c01e8231008a 0x58405386af03ce 0x2f401e8073008a 0x2c0b18023016e)) (q (w 0xf40fc810c807b 0xf6011800b024e 0x122409a82950379 0x9c41bb87910f1e) (w 0x24a43c3804302de 0x8c05e803d108e 0xf600581630d52 0xf400580f902c5))))) (q (q (q (q (w 0x212406686f2807b 0x8c01e81010b6e 0x18da01ec26b0047 0x8c104404583a2) (w 0x29e179878e80e7 0x1ed205bc29b0db5 0x2f63a086d70216 0x82a066c02304cd)) (q (w 0xf1c03940f98046 0x4361b280728203 0x2a12090c12118f9 0x972093c343143e) (w 0x8c15941358046 0x58e01182bc82c3 0x187a0f3c0230915 0x8c4fa41ed8046))) (q (q (w 0x7e6045862683eb 0x2212102c08b0c51 0x22c31642098116 0x86604586128417) (w 0xe3a10fc08b0c05 0x8c2fd42278046 0x2be04580ae8453 0x15e2120c08b06a9)) (q (w 0x8c060425d8046 0x97e01182a28183 0x1052133c08b0d39 0x22c18b426b8116) (w 0x9e601183f284e3 0x102a146c02307ed 0x22c11a42958046 0x32e04580ca846b)))) (q (q (q (w 0x5f2049c0230125 0x22c001417d8116 0x8e01181668007 0x322045c4230fcd) (w 0x2c0a640c98016 0x59e28984e6829b 0x12a14bc3b90589 0x352c039404b8a26)) (q (w 0xaae2c380728547 0x3b200bc01700e5 0xeec03942b3819a 0xb1628586b6857b) (w 0x1d1a16bc58300e5 0x1a7c35f810b07ba 0x1eec0848677020a 0x92c51841058dba))) (q (q (w 0x249c09d4109891a 0x92e59b816f0632 0x2a7a16cc3ad0165 0xb6e3ec889d0636) (w 0x2a7a16ec1df0495 0x1e642c387d9113a 0xdb216ec51705ba 0xffc3dd80d50706)) (q (w 0x78c0d383f90a5e 0x93441983190e1e 0x26bc601822f049e 0x1e14046800b0e8e) (w 0xb6c25082d502d6 0x6c3b8828b0a2e 0x169c18c83f881ab 0x6c06a89af045e)))))) (q (q (q (q (q (w 0xb7414a40d5811a 0x145c16d84a101aa 0x5c407d40d58516 0x1e6406a884881f7) (w 0x1f642bf87ed0b0e 0x5ae2bf807281ab 0x3ca0d3c23102c5 0x81431f40f381ee)) (q (w 0xc740bc84f30996 0x1045694179866e 0x77428041e382e2 0x208c039420582e2) (w 0xb760df813485b7 0x1ca16fc58100e5 0x8c409a42ef8a2a 0xc46287807285e7))) (q (q (w 0xcaa18bc03b15a5 0x65a0cac287032a 0x42c361428796f2 0x186436043198e22) (w 0xb841f4432b9856 0xdb60a2814106ab 0x231419582830249 0x1bcc0c9858701da)) (q (w 0x1b7c0d881591092 0x5041b6862b0312 0x4961b6849703be 0x4920a0c36d092d) (w 0x5041b6862b05ae 0x31a0a0cb37024b 0x4d451f82010652 0x35c48c40c782c2)))) (q (q (q (w 0x6fc1798c7881af 0xf14039418982e2 0xca61e180728403 0x262204dc1e90135) (w 0x71c0e184cb0482 0xc740ce80c683d3 0x40f48161066e 0x1114312863d0616)) (q (w 0xf9419782090432 0x10442068373067a 0x90418e40018716 0x132c19b419d942e) (w 0x18f4185819d028e 0x110c0be82190c4a 0xe2c208840d088a 0x1920a3c001006e))) (q (q (w 0xfbc1b9406580d2 0x734516406982da 0x74109416d839e 0x12ec106419d8106) (w 0x7a607b8b10839b 0x15a109cd1900e5 0xcfa02bc05f06c2 0x7a400580f30072)) (q (w 0xec02c40398112 0x3f400382e50056 0x28b4081801d01ee 0x23ca01dc0390016) (w 0xa416380050626 0x162044c0070056 0x28c03680890a0a 0x7401d819d013a))))) (q (q (q (q (w 0x40c07e8a2d0106 0xee01c800b01ee 0x1c6a02cc40f0f61 0x2c51640898632) (w 0x40a0f4c03901e7 0xe400581e9003a 0x6f40c083b6803b 0x77c06e41bd8376)) (q (w 0x268c089843904ea 0x60400281a506c2 0xb1c02b819d0146 0x27403685050442) (w 0x3f4081801d0106 0x2c516803b000e 0xb1c02e803901ee 0x1b41d082211346))) (q (q (w 0x7407b8083013a 0xe451680fd0206 0x17601d80070016 0x15c02c81bf0399) (w 0xe0c07b80150636 0xb9420f8123003a 0xe9405e83a10796 0x28b4081805d0832)) (q (w 0x2c01c803b000e 0x40c04183fc802b 0x1cda036c00b0072 0x974123820d0572) (w 0xffc1c1809d8976 0xe841e5841f0246 0x17420c83a5017a 0xec0038a2d0206)))) (q (q (q (w 0x1022051c00b0072 0x1632089c1b10b6a 0x121c0b38c550686 0x54c00984e30966) (w 0x13c40aa82a900ae 0x31406c851b00d6 0xccc07e801d01ee 0xe841e58361083e)) (q (w 0x28b420c83a5017a 0x44c0518059020a 0x54036803b0602 0x40c003805d05ca) (w 0xef2009c00b0072 0x15f42ac8541090e 0x28c02c801302b2 0x1b41d68113020a))) (q (q (w 0xe9420f8123002a 0x28b4081805d0832 0xe4005803b000e 0x2740ba80588027) (w 0x107c09183ff0706 0xe841e583a5017a 0x17420c8007145a 0x2c00981030076)) (q (w 0x10244fd40158072 0x16f404e801500b2 0xffc04183830026 0xe841e5841f0246) (w 0x17420c83a5017a 0xec0038a2d0206 0xff2009c00b0072 0x27402c831b16ce)))))))) (q (q (q (q (q (q (q (w 0xffc04183830b7a 0xe9405e841f0246 0x28b420c83a10796 0x40c02e803b000e) (w 0x41200ac00b0072 0x5641b585d703da 0x37c035801501ba 0xf2c05e850f0026)) (q (w 0xe941d0836106be 0x107c20c82e50246 0x3f4516805d0602 0x1c01c803b0206) (w 0x574009c00b01ee 0xb2408840158016 0x7ec005826f00fe 0x2c009811c803b))) (q (q (w 0xbbc02c4013803a 0x4e0098014803b 0x116c0588b290c99 0x56005873f0a36) (w 0x1ca01ccd0100e5 0xa0c12f403b8772 0x1ed202ec7a500af 0xf5c651406d80ae)) (q (w 0xa443486ed06fe 0xb4c2878cbc8053 0x8c416e407f8ef2 0x276402879a8107) (w 0x1ca051c3db183d 0x8ac3eb40b1831a 0x3160d18072817b 0x1ca002c0051679)))) (q (q (q (w 0xa0412f40d983b2 0x1ae2082c6b10f6a 0x6f448c4111858a 0x1f9c28587e08227) (w 0x54e1278a12823b 0x16205bc47f016d 0xe3414d41558556 0x5d6445807282cf)) (q (w 0x44e0b880d70225 0x6e20c0c1a701dd 0xfa20cec03115a6 0x67412287df069a) (w 0x15f43d4836902e2 0x1dc0db419d80e6 0x19740ee855f00ef 0x1c4c0b8872300f6))) (q (q (w 0x1f7a03dc09d016a 0x92c03b40f181e2 0x3b41188135037e 0x3bc45f80f10b02) (w 0x6c403d817100c2 0x48a03dc073033a 0x1ec009800d05be 0xa0c0c0407b81c2)) (q (w 0x1cd40d887ab0e32 0x3840ce807b03c2 0x3c6113872880f7 0x48e171808d0c8d) (w 0x24220c0c0130075 0x214103419d86ce 0x3b421586970a8a 0xcc0b3836f0826))))) (q (q (q (q (w 0x4f42f0838d1596 0x110423382090c2a 0x2d416584430f82 0x37209ec5130942) (w 0x14c0db82610342 0x8140ee8ad3009e 0x4f4337404f82e2 0xbfc21f821b009e)) (q (w 0x45430284b70596 0x5c41b480e1048a 0x13e2898723016a 0x5a2029c0850755) (w 0x37663f89630462 0x13c08a8cc10595 0x144c1b48723016a 0xfac083404f80f6))) (q (q (w 0x5c40d78a13036e 0x4c516810303ba 0x13e1b480e1009e 0x6c421680dd0c11) (w 0x13c03d836900c2 0x157c09281b6809f 0x13a083c1dd02e2 0x1ec28980e10a36)) (q (w 0x13e1b4807b02fe 0x10ec01d407b8402 0xee122807b02e2 0x35a029c05319cd) (w 0x14cc3448189010a 0x14c05583830452 0x1ee0b887770f06 0x2cf415a830d0849)))) (q (q (q (w 0x9140b8826500f6 0x13c398803b0bc2 0x2ae0b8813a80f7 0x14cc03a80d70311) (w 0x994055837907da 0x5c41f4807905fe 0x6b407683b1048a 0x1ec01d85e1048a)) (q (w 0xffc372871a8077 0x3a437240758022 0xec0d840798e36 0x1cc406e878480f7) (w 0x35e03d804f0e2a 0x1ec06b80750e55 0x1d403c872a80eb 0x5141f4407580f6))) (q (q (w 0xb644e94079853e 0x218417882f70682 0x1e2074c3151532 0x49606b8079862a) (w 0x85410c81490991 0xa6c2208443072e 0x1eec14482bf04f6 0x21bc3e687ed011e)) (q (w 0x18411880dd0cee 0x145c25081e301de 0x35c03a812501da 0xd5201dc03b00f6) (w 0x11141f8407585ce 0x1dd414586f280f7 0xf2a01dc04f0076 0x12e414b408f81c2)))))) (q (q (q (q (q (w 0x3840f18a2c81af 0xee027803b011e 0xec027c2450145 0x101400880ec824b) (w 0x3b2060c0c107fe 0x37410e413d8536 0x49401d87250f4a 0x21dc1288184828b)) (q (w 0x33a0a4c1711232 0x1c6c4448149010a 0x31c19b40cf8e2a 0x9c42c440c78716) (w 0x9fc13e80c71512 0xd4c1bd844304be 0x31e1c585e10942 0x1c243b687830f72))) (q (q (w 0x5c403b41498f92 0xffc0df83d91486 0x17841c58a3f03ce 0xba203bc58101da) (w 0x1dc3ab825f0506 0x1e1203bc0cf0292 0x1d2c12f82830362 0x28fa03bc0cf00ee)) (q (w 0x4240a140cf940a 0x21448c8877030a 0x341c3a98171019e 0x43403b87750f36) (w 0x1de01d8125028a 0x441ff829301d1 0x463928d0b0f6a 0x5e2067c0791111)))) (q (q (q (w 0xe6430e81350806 0xa8422084a10392 0x19d4020813a81d3 0x5c403c80ed01d2) (w 0x17843dc87df0f92 0xec03b8011019e 0x160403c80ec8023 0x1fb2008c0770022)) (q (w 0x1e468340cf8362 0x472008c0770022 0x36406e80730362 0x1de00881250076) (w 0xec03b80110189 0x11e02386388023 0x21f2008c01100c1 0xd94039810b0026))) (q (q (w 0x2aa03bc0110076 0x384062ca2d0082 0x1cfa03bc0770022 0x1d143a085810046) (w 0x44009800d00ee 0x5c41d540118076 0xe14228832e8077 0x182c133823480ef)) (q (w 0x3b203bc0770466 0x14e3c1840500a6 0x48a074c3f50755 0x15f41dc87ed0506) (w 0x4403980f10b6a 0x1a5c04280ec81e3 0x8c411d84051232 0x178428982c30582))))) (q (q (q (q (w 0x156412288430972 0x48c02982c08247 0x16d425c86090ab2 0x1784122884302e2) (w 0x4407881150c0a 0xf2c289818080a7 0x14e07080530a36 0x14e0298357026d)) (q (w 0x3c612289c50c8d 0x4564e2813f0875 0x1d44e28231188d 0x16d406b4123848a) (w 0x91403a81151086 0x4402980f10246 0xc42008c01102b2 0xb3415740538b02))) (q (q (w 0xefc05e807280eb 0x3c617c809081af 0x28206bc01101ad 0x35c03981158836) (w 0xefc0588011077e 0x4410940b18022 0x1ea40b587a081af 0x5cc1164123816a)) (q (w 0x8b40fb81bc824b 0x236046816f166e 0x6c2067c0b1019d 0x5cc0de41378162) (w 0x7dc1174125824a 0x64a092c173024a 0x33c09b87d90afe 0x562067c0d70022)))) (q (q (q (w 0x5ac3d841378162 0x25a0a2c2830306 0x1e8204bc28301c2 0x48c04b857f028a) (w 0x33c00880d700e6 0x4dc00882db0162 0x2f408a818c812f 0x64a04bc0970022)) (q (w 0xd8c058c71108f2 0x3b204bc011012e 0x840c340bd807a 0xe8c020805f047a) (w 0x8605288e903ba 0x25c008801305b5 0x40c5168021014b 0x4c07b801101c2))) (q (q (w 0x1cda010c0970216 0x774569805f001e 0x80c51683a30082 0x843a280a50422) (w 0x384008809701ee 0x1e141ba8676801f 0x171c16340118f76 0xf02010c34905fa)) (q (w 0xd740bd8b9d03a2 0x8413b8ccf09fa 0x3c57584cd1452 0x17d40ab89708043) (w 0x76a02fc4cd01ca 0x3c122805f0042 0x26c53482d28043 0x171a02fc4cd0d42))))))) (q (q (q (w 0x17c1d280e5082e 0x19a02fc349099a 0x342033c8e70c1e 0x8c40494097833e) (w 0x19a049c2170b56 0x4cc049813900e2 0x25c40df82ad05ea 0x13340d889d505ee)) (q (w 0x16aa033c09707fe 0xa92049c21704aa 0xb4c12d89c704ae 0x44033841f0126) (w 0x1a84267809707fe 0x3c0d884cd01c2 0x8c416e82ce8023 0x95c0724067993a))) (q (q (w 0x4426689c900ce 0x94405800f0042 0x8407080110706 0x85c17985aa8023) (w 0x25c404d81bf05a6 0x3c01084cd0d42 0x20c02a40258022 0xcd41bf84170b56)) (q (w 0x4401283a5074e 0x3c26683490042 0x29b40b881bc8023 0x9612288428043) (w 0x11f202ac08b0f49 0x62463c8bf30b46 0x1c6c2698171020a 0x33c4d518ba)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,89804983679604162538499791698768595262126312260837390),(1,16617317561419300461217300369379508230),(2,571996610354788217590283305126),(4,9664774160),(5,193),(6,14362001441),(7,136352328269855),(8,40047679149443158099618527077168578591),(9,1761313),(10,868385),(11,1035945572643487774),(14,8486367051904186966049),(15,8523224511256399331358),(16,9335174024612338409614),(17,7919771755),(18,15571148915),(20,5050916748230825687511508096000114),(23,1139547611030298790),(28,1035947775424839770),(29,127006076485747),(30,6912925775),(31,1117024664419352673),(34,9187564032779745771693),(35,131955288039536),(37,65890405204618613860065297),(38,102266930798707),(39,1117024664486887539),(40,623991301078203788449511563296),(41,66528037494863),(42,76171182054723316519403552),(43,69822623982457514336149536),(44,1035933478015516705),(45,7674777876552794341512),(46,4868350299068165816131668838670368),(47,76473745654668521614459025),(48,1892416),(49,34458075581661781965504552),(50,24784934882165987991535635),(51,2821383228733143329085942824018514389215223840),(52,594277112914705536900563255310),(54,594281041480964980120066940960),(55,53332220182560),(56,544757697290793403921059741836),(57,966766),(58,475412500584533730168567758879),(59,170157800778005888907665418252958143086617),(60,127008023109818),(61,7711302026096435003423),(63,75264155594613210767229039),(68,864793393640194081),(70,118207030550642),(71,927847081589350431),(72,126452830773345),(74,9298239963931266056222),(76,14429708422),(78,981886979790856219),(79,136901748523174),(80,15436726383),(81,9150666051479267655795),(83,1035945572240769113),(84,118210520522903),(85,15503671438),(86,16107659376),(87,14351832620417824284678),(88,1035933479894696000),(89,409872651033993247),(91,614090802635495674542060470302),(93,9335151509363249029277),(94,117660227264591),(95,5111736704880821469142725029224479),(96,38385657297627670700020552225643757600),(98,8523328112742278348833),(99,1416171058757303438556793137168056864002104552836187815967),(100,87421711687744),(101,2028481148540480599765180678905882),(102,7718420567),(105,539799889626532927418401292302),(106,9298244507111969972338),(108,131953878548538),(109,842259996099223582),(110,69820078178626566405488671),(113,2393596707545812392726497765933087),(115,136905372598441),(116,7933050320630372941939),(117,1135026961186938955),(118,14362820694),(119,132506654802034),(120,8486470650088980897889),(121,10604380193),(122,716157013214765191),(124,131956832059510),(125,136905372786869),(126,105563720744993),(127,4612230989720387321881),(128,16108011638),(129,105563720712225),(131,16175128721),(132,1022435324926681202),(134,16107815030),(135,136904768463029),(136,131951865225244),(137,15503376526),(140,9298280541963484004523),(142,138554572243055),(144,87421711761553),(146,675618017552253025),(147,7383104138712932523469849750003788),(148,72542633438249964670287902),(149,136903627587737),(150,9298140911124588765262),(151,37783175050993310903001119),(152,977349845126438944),(154,35737886392352),(157,12483608718),(158,7896044199605342699552),(159,13020487814),(160,14429864107),(161,13020586118),(163,6026710436276775317630077617488561822109723161206476117368857),(165,623997044324473765766668763251),(166,136352462266502),(167,13020536966),(168,13020602502),(169,136904701247641),(170,8486367051903650160673),(172,1794162),(173,7342313106924676800591),(174,105563720564769),(175,9187518997882849403052),(176,35738154827808),(177,35738154893344),(182,97318390186017),(185,11208171617),(186,1117010365936156702),(187,864753807128240192),(190,14315123814493904920648),(194,9150666051479267647654),(196,69822329082285502216282144),(200,1941675),(201,7919747131),(202,563000534915981338),(203,13892837510),(204,76170370253875481286361119),(205,8855274878243026100282),(206,56221397039674888739356703),(212,1117019165250486383),(213,105563317084184),(215,1085494515131949201),(216,2072690),(218,13893132430),(222,101716906524814),(229,277328793864097631546246447120),(233,11946737721),(239,1532018),(240,981890282486972449),(241,132506654990481),(242,118761685827751),(245,87421711687815),(247,136904701452441),(249,8486430120989661257792),(250,72846488431799445993488416),(252,1787984033285242952),(253,118208171581585),(254,14429937823),(255,136351992373368),(257,1035941176878686272),(260,1747451636638908488),(261,1837523629186318408),(263,64878770217019),(271,1751918947952836614),(274,113807171895383),(284,5534315989077953085466),(287,1121528812997615730),(290,1859699),(292,9150296712868308394014),(293,118209983340658),(297,76473745654648177092173969),(300,1116998270368808993),(305,107215269904417),(306,8892398123648451821734),(308,32989308600346),(309,297135835857889432578000748568),(310,1040449174217416819),(311,105563586494497),(313,16980508762),(316,126451555614816),(322,10671562897),(323,932336942825332878),(325,1695879),(326,309518258860462696725544697887),(327,10603724830),(328,1139547611030405301),(330,15436726390),(332,72543592668924207797231675),(333,544988887064903712),(334,8486484176286797521030),(335,13893058695),(337,1080990368768327790),(341,7382818903),(344,1049441529058607254),(345,117660227362926),(347,1859771),(349,132503701921927),(350,126458199433326),(355,116561924391106),(360,75264229471682391893753970),(361,9187564043223227007144),(362,9187514494833447780466),(363,7718420583),(366,97311141593120),(373,539799890179962280573300899872),(374,105563787747361),(380,118209983340659),(381,9335174029561080512725),(382,1121515618656944322),(388,8523413693231168479347),(391,1121523315976560841),(395,132502292406407),(399,1035941177416278150),(400,124807053361311),(402,10738720903),(403,127006613291142),(404,1035941171711295566),(406,436899196600541213),(407,53332488618016),(408,14497276099),(412,1121515617918664857),(413,136902218080409),(415,105563317993505),(418,292766965087731744),(419,76168156099615345355259934),(420,136905372786883),(421,4058644027621966602257),(424,1085470326547366054),(428,131952066879600),(429,63229301415995),(434,16107815023),(440,495439944778072078),(445,436897547735531551),(446,8043753311868605218931),(448,563009333156601885),(456,1139532215182966941),(457,98967859069096),(458,136903694655602),(461,102816351092904),(462,9187460451637516640371),(463,292766414929133593),(464,954878033860771985),(466,1085484072456175761),(468,98967590625448),(474,37782879880570133077778458),(477,126458199466099),(479,136354877857907),(481,1035941171979771982),(483,16108011631),(484,4169459609948985540622),(485,927847086958428193),(486,623996741244356006791141400608),(490,981902925864427635),(492,14497112150),(495,436899746691670033),(496,138554572120160),(500,15503999174),(503,8855419053355559501905),(509,1121528813870030962),(512,9298280537012527595635),(516,119861331779699),(529,563003285842821152),(530,102264648818803),(531,50583642456090),(535,131955220938833),(541,1040455773166624934),(566,481935743771074586),(571,126454441304094),(574,76473561164692741804105885),(582,1884387),(587,15436136559),(595,8855121781696299016225),(609,562985691509030944),(622,4612194984015327404091),(640,1085481871889268902),(711,43525941701104616490885152),(713,927847086018904097),(714,127008761372807),(715,119860660584590),(773,15089887040847405711394),(776,127008761061545),(781,4612194960923368357905),(789,15436136550),(794,563003285104230429),(796,16107225200),(806,1097834),(813,414381198463688735),(848,1121528813870252205),(879,12483346490),(881,12885999680),(882,563003285842886688),(885,13825523790),(889,14630830170),(956,927840490828922958),(1022,131956832059503),(1031,8855148803293056737310),(1041,136354878636151),(1045,7600851283172822016144),(1057,15571149026),(1060,16912531580),(1070,1097824),(1073,15503589546),(1076,9187564032778806075537),(1083,15503605910),(1093,1117010365936230430),(1094,1080977170870689822),(1098,14430003350),(1112,15571148998),(1113,15503540366),(1114,1035941174596984862),(1119,15503745190),(1135,8486340030308973068315),(1139,138553096110173),(1140,126457662529632),(1181,118211594215559),(1192,563012083009781840),(1201,4612095881731566354463),(1211,508966138433773641),(1224,132506655146153),(1225,118209446600734),(1226,1035926881885814886),(1250,127008761307271),(1260,4058644027621698166801),(1267,65289927304959721206308938),(1285,87971601719431),(1289,15503655088),(1302,105563720646689),(1311,508960090113040416),(1320,508960090381475872),(1327,11342585998),(1331,1121523315305537689),(1334,139104932790453),(1335,136905372663977),(1343,13020283014),(1348,123616834470152191827386402),(1352,4612194984015663161404),(1374,87971601784974),(1382,132502560841870),(1397,1121528813870399654),(1404,4612194978517701885969),(1415,837768498281513018),(1416,87971601784967),(1424,1135039612819210412),(1429,1085474174435377311),(1435,14429864071),(1438,8523413693231168536710),(1474,86871150551070),(1489,69521278372141447976697990),(1493,9298140884736309698590),(1520,8523413690482456576143),(1529,130304611582118),(1534,15503655090),(1536,13892706334),(1546,15235195059),(1550,124806650757288),(1551,1117024664487215272),(1567,136904432885932),(1571,13020627078),(1578,981897975645864011),(1580,3948017612972643278879),(1596,837770697841623155),(1599,562985691509096480),(1614,1121528813870317752),(1619,810742502202146832),(1629,1117019162029252638),(1631,539769061058762446553242501160),(1641,126451824091242),(1656,963857189662777374),(1664,1035947775424913498),(1665,1135033564296872055),(1672,4612194978517702271008),(1688,1080990362393010288),(1694,4169428079254035374094),(1702,1035945572509343772),(1725,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x672041c171005d 0x3a411883f90152 0x5c41228c79096e 0xacc0418a6d0662) (w 0xecc0f880648107 0x82c001821f1512 0xcbc0a3844302fa 0x42068035006e)) (q (w 0x20c00740018822 0x4bc39240038022 0x1e1201ac38b0fce 0x1d2c38a806580ae) (w 0xfbc01a80838efe 0x1d5c03687ba806b 0x2544391406d8e36 0x108c395408b8972))) (q (q (w 0x1a7a04bc7190127 0xdec1ff800114ce 0x162c06e87cd0e1a 0x26e05a83e30942) (w 0x26c3a980570f55 0x20c159809700aa 0x3c001806d006a 0x66c38a40038022)) (q (w 0x15606e87e6806b 0x1541c5874b00c9 0x1ca041c3ef006a 0x1f343868771018e) (w 0x24c02a80dd0f0a 0x1eaa02ac00f0b16 0x15438c875300ba 0xc0d8806d0106)))) (q (q (q (w 0xb5c39040038022 0x7e432281268023 0x196c05984410a7a 0x160c66987bd0686) (w 0xe141c380730a2e 0x6442b980ba80ab 0x77452f8acd0726 0x19b401886b504a6)) (q (w 0xd2c1b8843f088e 0x334c3ae83430cb6 0xca402a81930b06 0x15600785c10022) (w 0x4bc008835b0fb1 0x2c3a02ac0550022 0x21a40988a6f072a 0x1c541c6865d0e26))) (q (q (w 0x39c434839280bb 0xb5402e872a80db 0xcbc07081b100a2 0x1cc0d8872b088a) (w 0x64c0d880d480a3 0x329c330804480bb 0x88c168408381ce 0x14d428083d9112a)) (q (w 0x3b404181dd00da 0x65403b406d847e 0x1bfc3e08697046e 0x2d463f846d0256) (w 0x1de2041c0ed088a 0x20c3a580e7008a 0x3b416a807b047e 0x154028805d051a))))) (q (q (q (q (w 0x1e82022c00f0006 0x114001805185ae 0xe0c1c6806c80ab 0x1b61d2806c80bb) (w 0x32fa03dc7530cce 0xc0c206834f073e 0x2764037837107be 0xcc26181c1038a)) (q (w 0x4ac346805d00f6 0xf8c00787ab0e32 0x6c43ba87a105aa 0x3c0018055091a) (w 0xc0228039008a 0xc7c17d837c808b 0xffc000826b0646 0x196c2208443147e))) (q (q (w 0x1ef437d838b0686 0x162c2c18d3119a6 0x334c05f80b507c6 0x3c00880730b06) (w 0x11400182f90652 0xc0288003057a 0x46688872a8003 0x6c41468d0300e5)) (q (w 0x6c4008405181da 0x279a008c7150e4a 0x28fc1ff8199075a 0xa6202ac0eb0fce) (w 0x1542228a5101c2 0x137202ac0110362 0x1df43bf8785025a 0x14400880550362)))) (q (q (q (w 0x402280030022 0x2bc4bb82088023 0xdc183806880a3 0x21403b868c806f) (w 0x1e7437881630472 0x70c01b80510506 0x11442278161038e 0x1eac141832f09e2)) (q (w 0x1dd43d287190362 0x1e84378879d07de 0x400880390f46 0x12a000c003008a) (w 0x182c0e5820b0712 0x112c224818b068a 0x31641348233046e 0x1e6c3d686f518fe))) (q (q (w 0x1c6c095868f0506 0x1eec28b87b3013a 0x3c05e87770362 0x18a008c7770f62) (w 0x62c1a28963038e 0xa0c63f82690166 0x1e6c3d681b10f76 0x9e400887b518aa)) (q (w 0x438d809d0f66 0x133401240018006 0x564008c00f0007 0x1cac0458842806f) (w 0xd439282450b6a 0x40ac8001006e 0xf24018813a806b 0xbe41f482ff0c72)))))) (q (q (q (q (q (w 0x12da01bc24502e2 0x4401b403981d2 0x16d403240378566 0x4401b874b0efe) (w 0x40ac80350002 0x1ad446f80ca806b 0xde07087bd0df6 0xd417c82d70c55)) (q (w 0x13201ac035057a 0xd40ac4045849a 0xaac07640358002 0x16d402b87ba8097) (w 0x1c6c00080110f6a 0xd413c80350eae 0x17a000c00102b2 0x143c3da4011848a))) (q (q (w 0xa1c09d404d8eee 0x22d403940518092 0x15e4e2863880ab 0x1f4202fc47700e5) (w 0x18e3d08d7b08da 0x12006c0130019 0xbb453f4005983a 0x1a6588863880cb)) (q (w 0xe7417e82fb058d 0x1de05386e480df 0x1ee08f8b110c55 0x2c38880010d85) (w 0x22e30d866c8107 0x129a049c0b90241 0x83a034c0f700d2 0x1ec43dc87b30afe)))) (q (q (q (w 0xa7c01f871b0f6a 0x7a027c04f007f 0xa6c060880f0462 0x1b3c03c80ed1116) (w 0x13c36b86db0d8a 0x7e005800f007e 0x7c027c0490155 0x73c02d401f807e)) (q (w 0xb403881330742 0x4ac01382f70722 0xa2c005839d00de 0xa9c2da8291008a) (w 0x1ad42238036804f 0x1ec43698995004e 0x160c390873d0eba 0xa4413981010776))) (q (q (w 0x9e00f80450016 0xb63ae828b14fd 0x1f6401680410115 0x34c42c187210e7a) (w 0x65c00580270202 0x6d453f40278516 0x2201bc28b005b 0x1bcc424885d15f2)) (q (w 0x56401fc041008e 0x9c14581b1006e 0x2fcc23e8110804f 0x19c0c484470726) (w 0x18405a84270326 0x31e42d188bf008a 0x364094802502e2 0x31e411880210082))))) (q (q (q (q (w 0x3b41d88a6d0b0a 0xc3c21d8273005e 0x5c400f800b048a 0xa0c03a401f804e) (w 0x15c039811d0a16 0x2ac020809501b2 0x10ec25c80ed0b0a 0x18400f8245095e)) (q (w 0x13c013800b02e2 0x2ac013401f804e 0x6c40ac828b007e 0x894006401f803e) (w 0x9607b80508043 0x840ac8ba30b2d 0xf1c0128a2d0082 0x7c14580130016))) (q (q (w 0x9600580c48043 0x5c401282ed0275 0x7e005801f0042 0x160c14f849700e5) (w 0x17a010c29f0c56 0x96005800f1976 0xa0c05a84450769 0x217437188490de6)) (q (w 0x2c3268c010dbe 0xa2c0ac802d0362 0x9940fa40218042 0x1b6c0b88061003e) (w 0xfa41bc800b001e 0x4ec62382310042 0x5c4122829f117e 0x5c409d80490042)))) (q (q (q (w 0x91457540278042 0x840b8801f004e 0x1841a386c2804f 0x3c0d880ef0462) (w 0x8400f80270016 0x12416e81ba805b 0x8c40b88061005a 0x7c010802701de)) (q (w 0x6f41bc86a0805b 0x3ec5758c3f1162 0x9c077802d099a 0x7e00f802102e2) (w 0x3dc145805102b9 0x30a00fc00b003e 0x8604380f503d6 0xd9403082d70e79))) (q (q (w 0x1cc2013c00b003e 0xb6005801f01a6 0x2dc05180f101d9 0x264a017c01f0db6) (w 0x43201bc3f90286 0x56c139403f803e 0xfc2c186d307d2 0x1b3c36a86d70d92)) (q (w 0x7c1b280270002 0x1b5a01fc2450016 0xe401b40238046 0x169c678817105f2) (w 0x160c36988431426 0xa0c0b081bf0046 0x914017803f0dba 0x1b3c36a86c70106))))))) (q (q (q (q (q (q (w 0x7c1b280270002 0x56417540238016 0x1cc439b81b10e8e 0xd9400580010e82) (w 0x6c2013c023003e 0x564366402f8046 0xbc36e82831522 0x2c36286c30046)) (q (w 0x9c36b86cf0daa 0x9e17c80988047 0x7c1b282b30046 0xde1258098805f) (w 0x3b201cc02f0046 0x18439e803903e6 0x23201fc01f0016 0x7c07c40418086))) (q (q (w 0x3534049866c808f 0x1dec1c586350c36 0x11c2c38d030e42 0x6c4076803f003e) (w 0xfe011802f0072 0x340c6808d110ef5 0x7c01f80470b0e 0xbc01c81b101da)) (q (w 0x21dc0218142807f 0xc8459e40498226 0x5c445f8049010e 0x8c00f8039007e) (w 0x21c02181248073 0x7ec19686b8807f 0xd0c3f38423085e 0x1dfc0ac87a50362)))) (q (q (q (w 0xbc01187250546 0xe43ed801f06ca 0x10c1ac80488087 0xe601c80230eca) (w 0x7c026804b0f61 0x7ec2c740438072 0x1eec1f083810d62 0x5643da879b0362)) (q (w 0x2c39b871b0086 0xbe01780390046 0x1d5c024808710b9 0x8e01780390046) (w 0xb2017c0870849 0x1cc432f873f0066 0xb600f800b0d8a 0x2234011801302e9))) (q (q (w 0xce00f800b001e 0x8c0098823008d 0x282c17683268073 0xcc01c800b01ee) (w 0x14c12c40338046 0x3400f800b0b26 0x18e2019c0330046 0x1b5c03480f71416)) (q (w 0x2c00780330e82 0x55400640338046 0x8c005801f0ffa 0x2040b7822c8073) (w 0x11e07980228087 0x5b40ea8c150009 0x54c5fe8043167a 0xe4009801f02e2))))) (q (q (q (q (w 0x2c081824f008e 0x311a002c0330046 0x46c42e4039849e 0xe40d5826f0192) (w 0xcfa01cc0f71416 0xe600580390676 0x160118033000a 0x14011800b04c5)) (q (w 0x34f41f4875c8067 0x45c3438abd0062 0xb9c00680f70012 0x263a582e1000e) (w 0xa14343811b0ead 0x1d9400f80330012 0x14011800b0e5e 0x260b98316800b))) (q (q (w 0x5cc0ee8b850375 0x14005800f0db6 0x8e005800f0d9e 0x1652018c01f00a9) (w 0x21dc01d81430212 0x1b3c1c6813d010a 0x196400f86c90db6 0x94005800f0046)) (q (w 0x20ac01d81b08067 0x4d463f81bf0dba 0x2c36286c3003e 0x1b14019824902e2) (w 0x2c00780250046 0x1b3c00480908047 0x9608380048013 0x1b6c00280091459)))) (q (q (q (w 0x26011800b001e 0x2c00480251459 0x2c00040098046 0x2c2000c0a1003e) (w 0x1b401640238016 0x5dc246805d07be 0x160c07682d502b2 0x80c39e80230b0e)) (q (w 0x7c00587310e6e 0x7c00080050012 0xcba011c0310003 0x5642468bab00ba) (w 0x8c2c181b105aa 0xf8c369801f0d92 0x1b3c0008009000a 0x22d400b40238002))) (q (q (w 0x60008023003e 0x400480030009 0x75c07d82d28007 0x218a00bc00503a2) (w 0x140d880170232 0x600080090006 0x23c00685850039 0xe0058001003e)) (q (w 0x3400188b50199 0x37a001c01f0002 0xce4087806b0056 0x7bc64e84010296) (w 0x2c08180fd049e 0x44266800101ee 0x240028003003e 0xa40d782d28007)))))) (q (q (q (q (q (w 0x161c0c9401187f6 0x22400880590a2a 0xc07e83cb0206 0x407b800d01e6) (w 0x1400f800b0012 0x1eec07f868e8003 0xf3438d87370f72 0xa52001c01f0016)) (q (w 0x461df8009803e 0x7c12280270611 0x192008c0110002 0x3dc00083250016) (w 0xe4c0e982dc802f 0x53c09f814302a2 0xbc022800b0dc6 0x4600080110072))) (q (q (w 0x76375803d0c55 0x562011c0110361 0xfc04840258022 0x4403981a911d2) (w 0x532013c01f0002 0x532010c0010042 0x208c00080110082 0x1f40014027804e)) (q (w 0x9c00081b10092 0x5c01280210022 0x4401b80008007 0x5c4595815e802f) (w 0x2cac03f402181de 0x3bc0b88073049a 0x9411f801f0012 0x1400180110002)))) (q (q (q (w 0x4400f80208013 0x8600280010006 0x340c3d8807b00ed 0x3b42c380211a02) (w 0x9401c80170362 0x2400180110002 0x1dec03187208003 0x7c00b80ed0b0e)) (q (w 0x401188e70012 0x5c0104001804a 0xd436340018002 0x2c397801f04c6) (w 0x72001c0010eae 0x1c04c80ed003e 0xd243ae40078002 0x1b1c001800f0a2a))) (q (q (w 0x43a580050016 0xb9c1f48007003e 0x16dc000c00105c2 0x162de80008007) (w 0x2003c1df0001 0xe6c0004009831e 0x4615b8000801f 0x200bc0ad0001)) (q (w 0xd44000401d813e 0x861588000803f 0x2011c2bb0001 0x7f4000402583fe) (w 0xa61368000804f 0x72000c0db0001 0x24ea015c24d02ca 0x6ec00d81e50812))))) (q (q (q (q (w 0x4147401b87aa 0x6c0eb800e8003 0x125a00dc023166e 0x90c00e40238516) (w 0xac00481b30752 0x8e01180728057 0x8c2c1828b0c55 0x1e8468887d88047)) (q (w 0xc03985830786 0x8c0508005002e 0x160c00d862a802f 0x1400b82950776) (w 0xd0c07140178046 0x41dd83050762 0x5402c81e10796 0x60508013001a))) (q (q (w 0x284000801704f1 0x1c00580050046 0x9c145829c8003 0x1c01383bb052a) (w 0x165a000c001000a 0x2f82006c1bb0956 0x2c84299800d0366 0x1844509400d8012)) (q (w 0x440b88c1f030a 0xb7400640138002 0x78c0028191145a 0x2ff40a08b3d0462) (w 0xfa400780210032 0x241228991095e 0xc0b880610016 0x7d2001c0010026)))) (q (q (w 0x44257852d0a52 0x7745fe8a2d0462 0x22cc0db801f004a 0x5c4030800b0006) (w 0xe00380010026 0x18400581030269 0x6dc0df824f0462 0x7412181bd0056)) (w 0xe00081710006 0x400180270051 0xe 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h69 h73 h87 h91 h95 h112 h117 h125 h128 h143
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u18 Z1299 18),Z2224,(R u63 Z3274 63)⟩,⟨(R u91 Z546 91),Z1503,(R Z2459 u176 176),Z3924⟩,⟨Z782,Z1751,Z2795,(R Z4008 u117 117)⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3024 63),Z4111⟩⟩,⟨⟨Z185,(R u91 Z1375 91),Z2265,Z3613⟩,⟨Z615,Z1541,Z2594,Z3940⟩,⟨Z805,Z1796,(R Z2881 u184 184),Z4059⟩,⟨(R u82 Z1107 82),Z2044,Z3111,Z4127⟩⟩,⟨⟨(R u87 Z336 87),(R u91 Z1423 91),Z2330,Z3800⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1631 u160 160),Z2655,Z3962⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R (R Z2933 u61 61) u185 185),Z4075⟩,⟨Z1196,(R Z2112 u73 73),Z3177,(R Z4143 u117 117)⟩⟩,⟨⟨Z405,Z1452,(R Z2381 u112 112),Z3905⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),Z2697,Z3987⟩,⟨Z917,(R u98 Z1944 98),Z2977,(R Z4094 u117 117)⟩,⟨Z1223,(R u98 Z2163 98),(R u63 Z3241 63),(R Z4161 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u82 Z1316 82),Z2233,Z3327⟩,⟨Z556,Z1510,Z2499,Z3928⟩,⟨Z786,Z1768,(R Z2804 u117 117),Z4013⟩,⟨Z1023,Z2018,(R Z3042 u27 27),(R Z4115 u112 112)⟩⟩,⟨⟨Z287,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2276,Z3637⟩,⟨Z621,Z1548,(R Z2620 u179 179),Z3948⟩,⟨Z811,(R u34 Z1813 34),Z2898,Z4063⟩,⟨(R u82 Z1120 82),(R Z2059 u112 112),(R (R Z3118 u123 123) u128 128),Z4131⟩⟩,⟨⟨(R u87 Z346 87),(R u91 Z1427 91),Z2335,Z3848⟩,⟨(R Z694 u142 142),Z1646,Z2670,Z3969⟩,⟨(R u18 Z891 18),Z1880,(R u125 Z2945 125),Z4079⟩,⟨Z1202,(R u34 Z2125 34),(R (R Z3200 u61 61) u190 190),Z4149⟩⟩,⟨⟨Z462,(R (R Z1471 u61 61) u157 157),(R u63 Z2392 63),(R Z3909 u112 112)⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u61 61) u181 181),Z3992⟩,⟨(R u87 Z950 87),Z1958,Z2991,Z4098⟩,⟨Z1227,(R Z2193 u171 171),(R u63 Z3245 63),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2241,Z3491⟩,⟨Z565,Z1528,(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨Z791,Z1780,(R u63 Z2817 63),Z4050⟩,⟨(R (R Z1074 u69 69) u117 117),Z2025,Z3079,(R Z4119 u117 117)⟩⟩,⟨⟨Z300,Z1394,(R (R Z2300 u61 61) u173 173),Z3644⟩,⟨Z631,(R u63 Z1569 63),(R Z2643 u119 119),(R Z3952 u112 112)⟩,⟨(R Z825 u112 112),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z4067⟩,⟨(R u87 Z1161 87),Z2076,(R (R Z3122 u123 123) u128 128),(R Z4135 u112 112)⟩⟩,⟨⟨Z386,Z1432,Z2343,Z3866⟩,⟨Z707,(R (R Z1655 u95 95) u128 128),Z2680,Z3974⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),(R u125 Z2957 125),Z4083⟩,⟨(R u87 Z1212 87),(R u98 Z2148 98),(R u125 Z3210 125),(R Z4153 u117 117)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1490,(R u63 Z2399 63),Z3914⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1735 98),Z2755,Z3997⟩,⟨(R u91 (R u87 Z961 87) 91),(R Z1982 u167 167),Z3003,Z4102⟩,⟨Z1254,Z2200,(R u63 Z3266 63),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1332 82),Z2253,Z3498⟩,⟨Z610,Z1534,(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨Z795,Z1791,Z2869,Z4055⟩,⟨(R u18 Z1088 18),Z2031,(R Z3092 u188 188),Z4123⟩⟩,⟨⟨Z331,Z1412,(R u125 Z2321 125),Z3756⟩,⟨Z648,Z1623,Z2647,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2912,Z4071⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2093,(R u127 (R u125 Z3162 125) 127),(R Z4139 u112 112)⟩⟩,⟨⟨Z401,Z1438,Z2375,Z3897⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2691,Z3978⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2966,Z4090⟩,⟨(R u87 Z1216 87),(R u98 Z2157 98),(R u63 Z3233 63),Z4157⟩⟩,⟨⟨Z519,(R Z1494 u95 95),Z2453,Z3918⟩,⟨Z778,(R u98 Z1740 98),Z2778,Z4004⟩,⟨(R u18 Z985 18),Z1991,Z3015,Z4107⟩,⟨(R u91 Z1274 91),(R (R Z2219 u111 111) u123 123),(R u63 Z3270 63),(R u91 Z1274 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1302 18),Z2228,Z3317⟩,⟨Z547,Z1504,(R Z2460 u176 176),Z3925⟩,⟨Z783,Z1752,Z2799,Z4010⟩,⟨(R u82 Z1009 82),Z2011,(R u63 Z3029 63),Z4112⟩⟩,⟨⟨(R Z189 u66 66),(R u91 Z1381 91),Z2269,Z3632⟩,⟨Z616,Z1542,(R Z2615 u179 179),Z3942⟩,⟨Z806,Z1799,(R Z2883 u184 184),(R Z4060 u117 117)⟩,⟨(R u82 Z1109 82),Z2047,Z3112,(R Z4128 u117 117)⟩⟩,⟨⟨(R u87 Z343 87),(R u91 Z1424 91),Z2331,Z3810⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1632 u160 160),Z2656,Z3965⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R (R Z2934 u61 61) u185 185),Z4076⟩,⟨Z1197,(R Z2115 u73 73),Z3194,(R Z4144 u117 117)⟩⟩,⟨⟨(R u1 Z426 1),Z1458,(R u63 Z2385 63),Z3906⟩,⟨Z735,(R u98 (R u65 Z1692 65) 98),Z2699,Z3988⟩,⟨(R (R Z938 u23 23) u27 27),(R u98 Z1948 98),Z2978,Z4095⟩,⟨Z1224,Z2170,(R u63 Z3242 63),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1319 82),Z2235,Z3328⟩,⟨(R u91 Z557 91),Z1513,Z2511,Z3929⟩,⟨Z787,Z1770,(R u63 Z2808 63),Z4014⟩,⟨Z1032,Z2019,Z3071,Z4116⟩⟩,⟨⟨Z288,(R (R u91 Z1391 91) u123 123),Z2281,Z3639⟩,⟨Z622,Z1551,Z2630,Z3949⟩,⟨Z815,(R u98 Z1826 98),Z2901,Z4064⟩,⟨Z1126,(R Z2063 u112 112),(R (R Z3119 u123 123) u128 128),Z4132⟩⟩,⟨⟨(R Z348 u69 69),(R u91 Z1428 91),Z2337,Z3849⟩,⟨(R Z695 u142 142),Z1649,Z2671,Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1903 u69 69) u117 117),Z2946,Z4080⟩,⟨(R Z1205 u23 23),(R u34 Z2132 34),(R (R Z3201 u61 61) u190 190),Z4150⟩⟩,⟨⟨Z497,Z1478,(R u63 Z2394 63),Z3911⟩,⟨Z755,(R u98 Z1730 98),(R (R Z2724 u61 61) u181 181),Z3994⟩,⟨(R u91 Z951 91),Z1961,Z2992,Z4099⟩,⟨Z1228,(R Z2195 u171 171),(R u63 Z3246 63),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1328 82),Z2242,Z3493⟩,⟨Z592,Z1529,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z792,Z1781,(R u63 Z2820 63),Z4052⟩,⟨Z1076,Z2027,Z3086,Z4120⟩⟩,⟨⟨Z309,Z1406,(R (R Z2302 u61 61) u173 173),Z3665⟩,⟨Z632,Z1606,(R Z2644 u123 123),Z3954⟩,⟨(R Z828 u112 112),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z4068⟩,⟨(R u87 Z1167 87),Z2083,(R u127 (R u125 Z3151 125) 127),(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨Z388,Z1433,Z2345,Z3868⟩,⟨Z714,(R (R Z1656 u95 95) u128 128),Z2681,Z3975⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z2958,Z4084⟩,⟨(R u87 Z1213 87),(R u98 Z2151 98),(R u125 Z3211 125),Z4154⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u125 Z1491 125),(R u63 Z2401 63),Z3915⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1736 98),Z2756,Z3998⟩,⟨(R u87 Z962 87),(R Z1983 u167 167),Z3004,Z4103⟩,⟨(R Z1259 u27 27),Z2205,(R u63 Z3267 63),(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1337,Z2257,Z3546⟩,⟨Z612,Z1538,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨Z796,Z1792,Z2871,(R Z4056 u112 112)⟩,⟨(R u18 Z1089 18),Z2040,(R Z3093 u188 188),(R Z4124 u112 112)⟩⟩,⟨⟨(R u87 Z332 87),Z1413,(R u125 Z2322 125),Z3765⟩,⟨Z654,(R Z1628 u160 160),Z2652,Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2922,Z4072⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2096,(R u127 (R u125 Z3163 125) 127),(R Z4140 u112 112)⟩⟩,⟨⟨Z402,Z1440,(R Z2376 u112 112),Z3899⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2694,Z3979⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z2968,Z4091⟩,⟨(R u87 Z1217 87),(R u98 Z2158 98),(R u63 Z3234 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z543,Z1500,(R Z2456 u176 176),Z3919⟩,⟨Z779,(R u98 Z1742 98),Z2779,Z4005⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3016,Z4108⟩,⟨(R Z1286 u73 73),(R (R Z2221 u111 111) u123 123),(R u63 Z3271 63),(R Z1286 u73 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1303 18),Z2229,Z3318⟩,⟨(R u91 Z548 91),Z1507,(R Z2461 u176 176),Z3926⟩,⟨Z784,Z1763,(R Z2800 u117 117),Z4011⟩,⟨(R u82 Z1011 82),Z2013,(R u63 Z3030 63),Z4113⟩⟩,⟨⟨(R Z190 u66 66),(R (R u91 Z1388 91) u95 95),(R Z2271 u112 112),Z3633⟩,⟨Z617,Z1545,(R Z2616 u179 179),Z3945⟩,⟨Z808,(R u34 Z1810 34),(R Z2884 u184 184),Z4061⟩,⟨(R u82 Z1113 82),Z2053,Z3113,Z4129⟩⟩,⟨⟨Z344,(R u91 Z1425 91),Z2332,Z3813⟩,⟨(R (R Z670 u69 69) u73 73),Z1643,Z2664,Z3966⟩,⟨(R u82 (R u65 Z866 65) 82),Z1872,(R (R Z2938 u61 61) u185 185),Z4077⟩,⟨Z1199,(R Z2116 u73 73),(R (R Z3198 u61 61) u190 190),Z4146⟩⟩,⟨⟨(R Z429 u137 137),(R (R Z1469 u61 61) u157 157),(R u63 Z2388 63),Z3907⟩,⟨Z736,(R u98 (R u65 Z1694 65) 98),Z2710,Z3990⟩,⟨(R u91 (R u87 Z948 87) 91),(R u98 Z1949 98),Z2989,Z4096⟩,⟨Z1225,Z2173,(R u63 Z3243 63),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1322 82),Z2236,Z3488⟩,⟨(R u91 Z558 91),Z1516,(R Z2537 u117 117),Z3930⟩,⟨Z789,Z1777,(R u63 Z2811 63),Z4015⟩,⟨Z1043,Z2020,Z3073,Z4117⟩⟩,⟨⟨Z293,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2297 u61 61) u173 173),Z3641⟩,⟨Z628,(R u63 Z1557 63),(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨Z817,(R u98 Z1827 98),Z2904,Z4065⟩,⟨(R u87 Z1156 87),Z2064,(R (R Z3120 u123 123) u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨Z381,(R u91 Z1429 91),Z2339,Z3854⟩,⟨Z701,(R Z1653 u95 95),Z2678,Z3971⟩,⟨(R u82 Z901 82),Z1905,Z2948,Z4081⟩,⟨(R u87 Z1210 87),(R u34 Z2134 34),(R u125 Z3208 125),Z4151⟩⟩,⟨⟨Z498,(R u125 Z1480 125),(R u63 Z2396 63),Z3912⟩,⟨(R Z771 u95 95),(R u98 Z1731 98),(R (R Z2726 u61 61) u181 181),Z3995⟩,⟨(R u91 Z952 91),(R Z1979 u167 167),Z2994,Z4100⟩,⟨Z1235,(R Z2196 u171 171),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1329 82),Z2247,Z3495⟩,⟨Z596,Z1530,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z793,Z1789,(R u63 Z2823 63),Z4053⟩,⟨(R u18 Z1083 18),Z2028,Z3087,Z4121⟩⟩,⟨⟨Z315,Z1407,(R u125 Z2319 125),Z3697⟩,⟨Z634,Z1607,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨(R Z829 u112 112),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4069⟩,⟨(R (R u87 Z1176 87) u95 95),Z2088,(R u127 (R u125 Z3153 125) 127),(R Z4137 u112 112)⟩⟩,⟨⟨Z391,Z1436,Z2364,Z3895⟩,⟨Z716,(R (R Z1657 u95 95) u128 128),Z2682,(R Z3976 u117 117)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R Z2962 u123 123),(R Z4085 u112 112)⟩,⟨(R u87 Z1214 87),(R u98 Z2152 98),(R u125 Z3212 125),Z4155⟩⟩,⟨⟨Z512,(R u125 Z1492 125),(R u63 Z2402 63),Z3916⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1737 98),Z2767,(R Z3999 u112 112)⟩,⟨(R u91 Z963 91),(R Z1984 u167 167),Z3007,Z4104⟩,⟨(R u91 Z1262 91),Z2211,(R u63 Z3268 63),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨Z172,(R u91 Z1369 91),Z2258,Z3553⟩,⟨Z613,Z1539,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z797,Z1794,Z2872,Z4057⟩,⟨(R u18 Z1094 18),Z2041,(R Z3094 u188 188),Z4125⟩⟩,⟨⟨(R u87 Z334 87),(R Z1415 u27 27),(R Z2324 u111 111),Z3794⟩,⟨Z660,(R Z1629 u160 160),Z2653,Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2926,Z4073⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2102,(R u127 (R u125 Z3166 125) 127),Z4141⟩⟩,⟨⟨Z403,Z1446,(R Z2378 u112 112),Z3902⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2695,Z3980⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z2971,Z4092⟩,⟨(R u87 Z1218 87),(R u98 Z2160 98),(R u63 Z3235 63),(R Z4159 u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z1501,(R Z2457 u176 176),Z3920⟩,⟨Z780,(R u98 (R Z1745 u66 66) 98),Z2793,Z4006⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3019 63),(R Z4109 u117 117)⟩,⟨Z1288,(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u18 Z1306 18),Z2230,Z3325⟩,⟨(R u91 Z555 91),Z1509,Z2488,Z3927⟩,⟨Z785,Z1765,(R Z2801 u117 117),Z4012⟩,⟨Z1021,Z2016,(R u63 Z3035 63),Z4114⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2275 u112 112),Z3635⟩,⟨Z618,Z1546,(R Z2619 u179 179),Z3946⟩,⟨Z809,(R u34 Z1811 34),Z2897,Z4062⟩,⟨(R u82 Z1115 82),Z2056,Z3117,Z4130⟩⟩,⟨⟨(R u87 Z345 87),(R u91 Z1426 91),Z2333,Z3823⟩,⟨Z671,Z1644,Z2665,Z3968⟩,⟨(R u18 Z890 18),Z1874,(R u125 Z2943 125),Z4078⟩,⟨Z1200,(R u34 Z2122 34),(R (R Z3199 u61 61) u190 190),Z4148⟩⟩,⟨⟨Z459,(R (R Z1470 u61 61) u157 157),(R u63 Z2390 63),Z3908⟩,⟨Z751,(R u98 (R u65 Z1695 65) 98),(R (R Z2721 u61 61) u181 181),Z3991⟩,⟨(R u87 Z949 87),(R u98 Z1950 98),Z2990,Z4097⟩,⟨Z1226,(R Z2191 u171 171),(R u63 Z3244 63),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),Z2240,Z3489⟩,⟨(R Z560 u73 73),Z1527,(R Z2539 u117 117),(R Z3931 u112 112)⟩,⟨Z790,Z1778,(R u63 Z2814 63),Z4016⟩,⟨(R u87 Z1051 87),Z2021,Z3075,Z4118⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2299 u61 61) u173 173),Z3642⟩,⟨Z630,(R u63 Z1563 63),(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z820,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4066⟩,⟨(R u87 Z1158 87),Z2065,(R Z3121 u123 123),(R Z4134 u112 112)⟩⟩,⟨⟨Z383,(R u91 Z1430 91),Z2341,Z3857⟩,⟨Z703,(R (R Z1654 u95 95) u128 128),Z2679,(R Z3972 u112 112)⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R u125 Z2956 125),Z4082⟩,⟨(R u87 Z1211 87),(R u98 Z2145 98),(R u125 Z3209 125),Z4152⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u125 Z1482 125),(R u63 Z2398 63),(R Z3913 u117 117)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1732 98),Z2753,Z3996⟩,⟨(R u91 (R u87 Z960 87) 91),(R Z1980 u167 167),Z2995,Z4101⟩,⟨Z1242,Z2198,(R u63 Z3265 63),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1331 82),Z2252,Z3496⟩,⟨Z598,Z1532,(R u34 (R u18 Z2561 18) 34),(R Z3935 u117 117)⟩,⟨Z794,Z1790,Z2859,Z4054⟩,⟨(R u18 Z1087 18),Z2029,Z3091,Z4122⟩⟩,⟨⟨Z318,Z1411,Z2320,Z3726⟩,⟨Z647,Z1620,(R (R Z2646 u119 119) u123 123),(R Z3956 u117 117)⟩,⟨Z830,(R u98 Z1838 98),(R Z2911 u128 128),(R Z4070 u112 112)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2091,(R u127 (R u125 Z3154 125) 127),(R Z4138 u112 112)⟩⟩,⟨⟨Z400,Z1437,Z2374,Z3896⟩,⟨Z718,Z1659,Z2690,Z3977⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),Z2965,(R Z4086 u112 112)⟩,⟨(R u87 Z1215 87),(R u98 Z2154 98),(R Z3229 u128 128),Z4156⟩⟩,⟨⟨Z513,(R u125 Z1493 125),Z2448,Z3917⟩,⟨Z777,(R u98 Z1739 98),Z2768,(R Z4000 u112 112)⟩,⟨(R u18 Z981 18),Z1988,Z3010,(R Z4105 u112 112)⟩,⟨(R u91 Z1265 91),(R (R Z2217 u111 111) u123 123),(R u63 Z3269 63),(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨Z184,(R u91 Z1370 91),Z2259,Z3585⟩,⟨Z614,Z1540,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z804,Z1795,(R Z2880 u184 184),Z4058⟩,⟨(R u82 Z1103 82),Z2043,(R Z3096 u188 188),Z4126⟩⟩,⟨⟨Z335,(R u91 Z1421 91),Z2329,Z3799⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1630 u160 160),Z2654,Z3960⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2927,(R Z4074 u117 117)⟩,⟨Z1182,Z2111,(R u125 (R Z3175 u117 117) 125),Z4142⟩⟩,⟨⟨Z404,Z1447,(R Z2379 u112 112),Z3903⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2696,Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z2972,(R Z4093 u117 117)⟩,⟨Z1222,(R u98 Z2161 98),(R u63 Z3236 63),(R Z4160 u117 117)⟩⟩,⟨⟨Z545,Z1502,(R Z2458 u176 176),Z3921⟩,⟨Z781,Z1746,Z2794,(R Z4007 u117 117)⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3023 63),Z4110⟩,⟨(R u18 Z1290 18),Z2223,(R u63 Z3273 63),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
