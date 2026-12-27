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
private def s2457753 : Store4 := (node (node (node (node (node (lf 286727) (lf 1482805) (lf 53332287348809) (lf 3326211)) (node (lf 1253527) (lf 35738222026797) (lf 63229100089443) (lf 117657945423896)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 7584211047) (lf 12885729344)) (node (lf 58827831877675) (lf 114363102445710) (lf 2039929) (lf 16913309820))) (node (node (lf 43432789811215) (lf 12416606375) (lf 136903761928345) (lf 3195205)) (node (lf 119309428007061) (lf 139101174472885) (lf 4353927053985891008550) (lf 119857237147676)) (node (lf 35736342700049) (lf 15638012103) (lf 132506789224625) (lf 16643981379)) (node (lf 15906250925) (lf 132505178595529) (lf 136905574121656) (lf 15906250925))) (node (node (lf 97317584773257) (lf 12953526453) (lf 53332555816989) (lf 3244397)) (node (lf 10671595675) (lf 4722659250934311747632) (lf 108807751456828358694338600) (lf 126454441230366)) (node (lf 864779649611399312) (lf 14631420107) (lf 16443662515) (lf 126458199326806)) (node (lf 62126769446957) (lf 14698602707) (lf 576529479028670524) (lf 62126769446957))) (node (node (lf 1728691) (lf 1531963) (lf 6510338127) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 680003) (lf 495454789460115498) (lf 113262180548666)) (node (lf 15503532199) (lf 15906480269) (lf 136905641320629) (lf 1876064)) (node (lf 132503030833297) (lf 16443416725) (lf 909375) (lf 132503030833297)))) (node (node (node (lf 92919001391241) (lf 3825639445) (lf 66526963769429) (lf 3195173)) (node (lf 14429659287) (lf 68723570860077) (lf 827491) (lf 15369175064)) (node (lf 53328528793629) (lf 127008023060679) (lf 7449927759) (lf 131954281152576)) (node (lf 1417261) (lf 53331750412361) (lf 66528306077753) (lf 136354877866086))) (node (node (lf 113810124972175) (lf 101167016493206) (lf 51133398278219) (lf 3342661)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 1044962122311188646) (lf 10469851164)) (node (lf 88521357631641) (lf 14027399305) (lf 132506990543024) (lf 13825212494)) (node (lf 8707709976289488486540) (lf 132505178546321) (lf 2072819) (lf 8707709976289488486540))) (node (node (lf 7674638247921714299016) (lf 12953526425) (lf 68725987057749) (lf 3252619)) (node (lf 14698127515) (lf 4722659249834531618848) (lf 136904835915977) (lf 136350046027806)) (node (lf 434217) (lf 6241787981) (lf 2007157) (lf 136353804124246)) (node (lf 11216124826914660876304) (lf 1744981) (lf 16980484317) (lf 11216124826914660876304))) (node (node (lf 12147957909) (lf 279256166205636650) (lf 6376087583) (lf 9664544784)) (node (lf 8117414157133615890572) (lf 1745097) (lf 68727060930637) (lf 15369453626)) (node (lf 7046897705) (lf 4058707078566841499718) (lf 136905641074869) (lf 16241279072)) (node (lf 132504104607889) (lf 4353854988144777773126) (lf 8658067569) (lf 132504104607889)))) (node (node (node (lf 95118293082253) (lf 12685058227) (lf 66526963769369) (lf 3326245)) (node (lf 14429708439) (lf 106115557187765) (lf 1876195) (lf 133051108442136)) (node (lf 35736342749201) (lf 126458200129735) (lf 62129722695729) (lf 13825065027)) (node (lf 7315267629) (lf 62127843434513) (lf 4722911483303528562744) (lf 16643981418))) (node (node (lf 1187857) (lf 11946737814) (lf 423388398255423514) (lf 3162451)) (node (lf 7969822190145161560200) (lf 9298010295745849426076) (lf 66528037642343) (lf 138548935098396)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 64329148424243) (lf 131955220676686)) (node (lf 11476983951) (lf 50033618231379) (lf 1990843) (lf 11476983951))) (node (node (lf 1269909) (lf 16711622809) (lf 121510733389981) (lf 83572547584016)) (node (lf 981886983952629915) (lf 106115288670369) (lf 9150666052579048063144) (lf 14630469667)) (node (lf 1876137) (lf 14832738507) (lf 68727329415221) (lf 15369715802)) (node (lf 12953460905) (lf 7852499029) (lf 1056887) (lf 12953460905))) (node (node (lf 99516339658901) (lf 103916399648923) (lf 53332555800609) (lf 138548129792016)) (node (lf 88521357615255) (lf 1876181) (lf 139104396091597) (lf 133053390143546)) (node (lf 15637749927) (lf 4058707078566841466894) (lf 9298276040562678857908) (lf 15436914790)) (node (lf 1378164161628233762) (lf 119311441649815) (lf 8658034785) (lf 1378164161628233762)))) (node (node (node (lf 94568470151309) (lf 16443187381) (lf 136903762043081) (lf 3326259)) (node (lf 101715094462613) (lf 103916399665309) (lf 1892455) (lf 102265050841116)) (node (lf 53328528777241) (lf 7047094345) (lf 4722875450107657584688) (lf 15435874371)) (node (lf 11611234445) (lf 53331750363153) (lf 136905641238713) (lf 138554572243056))) (node (node (lf 88520417992841) (lf 35737953443865) (lf 1810525) (lf 3211625)) (node (lf 50031738724379) (lf 4228341791) (lf 66527500754985) (lf 117658348077086)) (node (lf 106113677893777) (lf 99739700883462732043010058) (lf 531488535422451762) (lf 119861129461846)) (node (lf 11812520078) (lf 133605092925651) (lf 68727329366109) (lf 11812520078))) (node (node (lf 1466519) (lf 106115288604825) (lf 1135028616763703452) (lf 105562780467216)) (node (lf 103914654638235) (lf 106115489988768) (lf 59930564976683) (lf 16241279011)) (node (lf 125356406571176) (lf 15906513101) (lf 112434676543674628493180980) (lf 133055537627226)) (node (lf 16174817457) (lf 14832836821) (lf 974959) (lf 16174817457))) (node (node (lf 47830836387863) (lf 12550758555) (lf 4722803383716721328160) (lf 102264782405656)) (node (lf 87971601793174) (lf 56630151028807) (lf 1135039063399366860) (lf 113262583201856)) (node (lf 15637881001) (lf 114912858267791) (lf 7986896999) (lf 16242221170)) (node (lf 12550840499) (lf 118761685827734) (lf 8657838145) (lf 12550840499))))) (node (node (node (node (lf 1161964990027087878) (lf 3825639475) (lf 66526963769431) (lf 3350935)) (node (lf 14429659287) (lf 35738222026781) (lf 106993846205060452603936802) (lf 119856968712216)) (node (lf 18144022470681) (lf 98531217821732469624815622) (lf 7584211023) (lf 15369502784)) (node (lf 58827831861259) (lf 113813011087502) (lf 66528440393833) (lf 15435907174))) (node (node (lf 43432789794827) (lf 12416606359) (lf 977398781112287384) (lf 3227973)) (node (lf 119309428072601) (lf 106115557073053) (lf 128108608413863) (lf 10469769244)) (node (lf 53328528744465) (lf 13490512009) (lf 132506990739664) (lf 16912449603)) (node (lf 12684992653) (lf 114912858284177) (lf 136905573990584) (lf 12684992653))) (node (node (lf 114909770817673) (lf 12416622745) (lf 68725718605909) (lf 3285391)) (node (lf 102815008792731) (lf 4722659250934311747616) (lf 136905372803303) (lf 10604068894)) (node (lf 319523) (lf 1679437) (lf 134706483716307) (lf 14362165334)) (node (lf 35737416572945) (lf 16309215443) (lf 16980549869) (lf 35737416572945))) (node (node (lf 945853788618670228) (lf 33539064487979) (lf 6510338079) (lf 9664462864)) (node (lf 8117414157133615939732) (lf 811075) (lf 1941613) (lf 117660227125306)) (node (lf 15503532199) (lf 8707854109071898132620) (lf 134706483601589) (lf 15435874400)) (node (lf 106114751733905) (lf 1761367) (lf 778303) (lf 106114751733905)))) (node (node (node (lf 110511187435657) (lf 7852204085) (lf 53332287332377) (lf 3227941)) (node (lf 1302679) (lf 68723570860061) (lf 860261) (lf 126454038577176)) (node (lf 18144022437905) (lf 127008023109831) (lf 1974385) (lf 133053792796736)) (node (lf 7315234859) (lf 44535523123217) (lf 66528305946681) (lf 138553901154406))) (node (node (lf 13892722831) (lf 12349489318) (lf 423388948615282762) (lf 3162439)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 127558852591782) (lf 131951865233436)) (node (lf 88521357631633) (lf 15638143177) (lf 132506722107568) (lf 15369617486)) (node (lf 11879669927) (lf 941365585509941392) (lf 2072795) (lf 11879669927))) (node (node (lf 7674638256168252850316) (lf 16711688377) (lf 68725987057741) (lf 3342711)) (node (lf 12550660251) (lf 106115557171377) (lf 136904835915945) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 68727597867123) (lf 138552827412566)) (node (lf 12953460909) (lf 6241820755) (lf 16980484285) (lf 12953460909))) (node (node (lf 14295441557) (lf 279256166205636634) (lf 6376054863) (lf 131951059927056)) (node (lf 1302559) (lf 1876169) (lf 68727060930605) (lf 126456320278586)) (node (lf 11879653543) (lf 3468348217263261270030) (lf 139104664330421) (lf 16643981408)) (node (lf 1466419) (lf 4353854988144777773078) (lf 8658067553) (lf 1466419)))) (node (node (node (lf 112710479126669) (lf 16443154611) (lf 103972048106303450790821912) (lf 3162407)) (node (lf 1253401) (lf 106115557187757) (lf 1908965) (lf 136349643374616)) (node (lf 53328528793617) (lf 1646665) (lf 4722875450107926216784) (lf 14362001475)) (node (lf 7315365933) (lf 62128917192781) (lf 4722911483303528431672) (lf 16912449642))) (node (node (lf 88520417992845) (lf 1515577) (lf 14832853195) (lf 3211609)) (node (lf 1269787) (lf 9298023808193998979228) (lf 62129454243913) (lf 102265185058846)) (node (lf 106113677910161) (lf 1663051) (lf 65428660183123) (lf 133054732320846)) (node (lf 96768433111182) (lf 63228026216531) (lf 1794235) (lf 96768433111182))) (node (node (lf 1466517) (lf 106115288703129) (lf 139103053717661) (lf 85771570872336)) (node (lf 1286173) (lf 869298094524989600) (lf 8855486620552901755048) (lf 786467)) (node (lf 1482925) (lf 15906480331) (lf 68727597867093) (lf 126458467762266)) (node (lf 11879653521) (lf 14564368595) (lf 1056879) (lf 11879653521))) (node (node (lf 117108525703317) (lf 12685107379) (lf 4722803383716721393744) (lf 85772107743256)) (node (lf 88521357615247) (lf 125358554317000) (lf 139104396091565) (lf 136351925076026)) (node (lf 12416589993) (lf 4058707078016750108686) (lf 8121147507) (lf 868453)) (node (lf 12550840499) (lf 118211661586583) (lf 8658034753) (lf 12550840499)))) (node (node (node (lf 112160656195725) (lf 12685058197) (lf 119311441666201) (lf 3277113)) (node (lf 88520954929289) (lf 103916399599773) (lf 4353927054535982596166) (lf 105563585773596)) (node (lf 35736342732817) (lf 7047159881) (lf 132507057856721) (lf 868419)) (node (lf 15906218155) (lf 62128917192721) (lf 136905641107641) (lf 136355683172466))) (node (node (lf 114908697059465) (lf 66524816023593) (lf 53332555817045) (lf 3309929)) (node (lf 32437673615371) (lf 1581121) (lf 66528037642313) (lf 119857371365406)) (node (lf 106113677861009) (lf 120410416455883) (lf 531487984525656114) (lf 14362083414)) (node (lf 11409866894) (lf 14430150867) (lf 576529479565672540) (lf 11409866894))) (node (node (lf 1728663) (lf 136902151184553) (lf 1135028616763637916) (lf 9664225296)) (node (lf 103914386186389) (lf 106115221553312) (lf 495455339820105802) (lf 16643981347)) (node (lf 1368103) (lf 14027432077) (lf 112434676557187076642734132) (lf 136354072559706)) (node (lf 16174686353) (lf 16443449557) (lf 974943) (lf 16174686353))) (node (node (lf 47830836371463) (lf 846779546229620890) (lf 4722803383716452892704) (lf 105563317338136)) (node (lf 87971601793166) (lf 56630687899719) (lf 1135039063399366828) (lf 117660629778496)) (node (lf 15637749897) (lf 113813078204559) (lf 7986896983) (lf 16643981413)) (node (lf 1532083) (lf 118211594469526) (lf 3162371) (lf 1532083))))) (node (node (node (node (lf 4764917767) (lf 7852171315) (lf 53332287348761) (lf 3162391)) (node (lf 10671562903) (lf 68723839311931) (lf 15436906723) (lf 10201333784)) (node (lf 18144022470673) (lf 118211393167559) (lf 7449960551) (lf 126456722931776)) (node (lf 12550774955) (lf 1712209) (lf 66528440393785) (lf 131956831289446))) (node (node (lf 43432789794823) (lf 12416508055) (lf 1117012018828214424) (lf 3260741)) (node (lf 119309428007049) (lf 139101174472877) (lf 127558852821190) (lf 15369207836)) (node (lf 53330676293657) (lf 14564335817) (lf 132506990739632) (lf 117661569302606)) (node (lf 15906349229) (lf 132505178595473) (lf 1121530463204868280) (lf 15906349229))) (node (node (lf 114910844690577) (lf 16711622837) (lf 68725718605901) (lf 3309941)) (node (lf 120407194837147) (lf 4722659250934311682080) (lf 132506789404873) (lf 131951999451166)) (node (lf 417827) (lf 6241755211) (lf 16309313715) (lf 131955757547606)) (node (lf 62126769446953) (lf 16309248211) (lf 16980549853) (lf 62126769446953))) (node (node (lf 1220629) (lf 34638576115755) (lf 6376087639) (lf 15369109520)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 68727060930667) (lf 119859250413626)) (node (lf 1892519) (lf 1695823) (lf 139104933028053) (lf 868448)) (node (lf 132504104607913) (lf 65426915254355) (lf 576525630872207422) (lf 132504104607913)))) (node (node (node (lf 109962438246537) (lf 7852236853) (lf 66526963769417) (lf 3260709)) (node (lf 14429708439) (lf 68723839311925) (lf 893029) (lf 10201415704)) (node (lf 35736342749209) (lf 117661570236615) (lf 62129856716849) (lf 136352327729216)) (node (lf 4094042157) (lf 62128917192783) (lf 66527500640313) (lf 16107044970))) (node (node (lf 13892837519) (lf 12349489302) (lf 423388948615282714) (lf 3211591)) (node (lf 7969822186296669536392) (lf 9298023808194401697964) (lf 127008761233574) (lf 133051376877596)) (node (lf 106113677910173) (lf 14564270217) (lf 1085497268139327664) (lf 126457662455886)) (node (lf 11879669903) (lf 1080978823225868432) (lf 2072763) (lf 11879669903))) (node (node (lf 7674638256168252850312) (lf 12416524441) (lf 68725987057693) (lf 3187075)) (node (lf 14698143899) (lf 106115557171361) (lf 136905372803273) (lf 12885426211)) (node (lf 1417385) (lf 7315628109) (lf 66528306159701) (lf 14630518874)) (node (lf 11879686289) (lf 7852433491) (lf 139104664395965) (lf 11879686289))) (node (node (lf 12147990677) (lf 279256166205571098) (lf 6376054815) (lf 133050571571216)) (node (lf 17044242358287) (lf 1745101) (lf 110016824868412175078228012) (lf 12483117114)) (node (lf 12416524455) (lf 4058644027621966921742) (lf 9150688575524852891828) (lf 16912449632)) (node (lf 63225878454323) (lf 4353854988144777674774) (lf 8658067521) (lf 63225878454323)))) (node (node (node (lf 112711552868493) (lf 12685090997) (lf 136903762043093) (lf 3211569)) (node (lf 88520954929301) (lf 106115557187741) (lf 1941733) (lf 138548666662936)) (node (lf 53330676293663) (lf 5436416071) (lf 4722875450107926216752) (lf 14630469699)) (node (lf 11879686315) (lf 62127843418129) (lf 4722911483302723125304) (lf 133057014022256))) (node (node (lf 97316511015053) (lf 35737953542169) (lf 14698504347) (lf 3318163)) (node (lf 32437673631771) (lf 4362592315) (lf 62129454243881) (lf 105563719991326)) (node (lf 88521223381137) (lf 58829979639883) (lf 65428660183091) (lf 136353267253326)) (node (lf 11812552870) (lf 12470512451469814947906) (lf 138554707230906) (lf 11812552870))) (node (node (lf 1728661) (lf 136902151184565) (lf 139103053652125) (lf 86871082516496)) (node (lf 3394471143134332141588) (lf 106115490054320) (lf 9150634525732254580904) (lf 15435874339)) (node (lf 1876141) (lf 13758980237) (lf 68727597867061) (lf 14630600794)) (node (lf 16174686377) (lf 14832804051) (lf 1056863) (lf 16174686377))) (node (node (lf 954862087519273109) (lf 12685107371) (lf 3579091739248066953248) (lf 86871619387416)) (node (lf 88521357582479) (lf 1630279) (lf 132507057627309) (lf 138550948364346)) (node (lf 15637815465) (lf 114912858300615) (lf 8121147495) (lf 1876074)) (node (lf 1482931) (lf 118761685926086) (lf 8657969249) (lf 1482931)))) (node (node (node (lf 112161729937549) (lf 16443220149) (lf 136903762043033) (lf 3350935)) (node (lf 101715631349911) (lf 139100906021037) (lf 4353927054535982596134) (lf 113260167282716)) (node (lf 53328528777233) (lf 14027399367) (lf 132507057856689) (lf 16107044931)) (node (lf 12685025453) (lf 132505178595533) (lf 136904835801273) (lf 138554706460786))) (node (node (lf 114909770817679) (lf 66524816023577) (lf 53332555817037) (lf 3342697)) (node (lf 50029859659787) (lf 35738356260921) (lf 66528037642281) (lf 10603986974)) (node (lf 725166411895472272) (lf 13826097355) (lf 16443662563) (lf 14362124374)) (node (lf 1450033) (lf 16309199059) (lf 576529479565672508) (lf 1450033))) (node (node (lf 1466523) (lf 136901614182553) (lf 6510338139) (lf 113259361976336)) (node (lf 103914386137229) (lf 581699) (lf 495455339820105770) (lf 16912449571)) (node (lf 1324080283297005574) (lf 15906611405) (lf 139104933028083) (lf 138553095848026)) (node (lf 106114751766673) (lf 14564368533) (lf 974911) (lf 106114751766673))) (node (node (lf 1252017190694215686) (lf 1548349) (lf 4722803382616941264928) (lf 10201096216)) (node (lf 87971601760398) (lf 56630687948871) (lf 1135037413527748780) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 7986798679) (lf 16644874360)) (node (lf 16308986035) (lf 1777753) (lf 3187075) (lf 16308986035))))) (node (node (node (node (lf 4765048839) (lf 4094107701) (lf 66526426882073) (lf 3178789)) (node (lf 118208171548823) (lf 68723570860085) (lf 16242213091) (lf 10201374744)) (node (lf 35736342749213) (lf 127007486189767) (lf 7449960527) (lf 12885770304)) (node (lf 12483657899) (lf 53331750412365) (lf 66528440295513) (lf 133056342933606))) (node (node (lf 10671497359) (lf 12013854871) (lf 1794139) (lf 3293509)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 127558852821158) (lf 126454307012636)) (node (lf 53330676293649) (lf 15638077641) (lf 1085497268139327664) (lf 119860592590926)) (node (lf 15906218125) (lf 132505178579089) (lf 136904768684216) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 12953526441) (lf 68725718605853) (lf 3342709)) (node (lf 12550643867) (lf 4722659250934043246624) (lf 132506789404841) (lf 133051511095326)) (node (lf 811043) (lf 7315497035) (lf 1099011914909499570) (lf 133055269191766)) (node (lf 62126769446929) (lf 1089990970954121427) (lf 16980549821) (lf 62126769446929))) (node (node (lf 10537345173) (lf 32439015923739) (lf 6376087631) (lf 126453501706256)) (node (lf 8117414155484147122316) (lf 1679561) (lf 62129722712141) (lf 12483035194)) (node (lf 3825606697) (lf 61028331806795) (lf 139104933028021) (lf 16107044960)) (node (lf 132503030800529) (lf 48934106587159) (lf 8658067577) (lf 132503030800529)))) (node (node (node (lf 109962438312073) (lf 12416622771) (lf 53332287234073) (lf 3309861)) (node (lf 1761431) (lf 68723839311901) (lf 958565) (lf 131951596797976)) (node (lf 53328528793625) (lf 126457663258823) (lf 62129722695761) (lf 138551351017536)) (node (lf 3288702989) (lf 53331750412305) (lf 4722911483303528562776) (lf 16241279082))) (node (node (lf 113260302041231) (lf 12349390998) (lf 423388948615217178) (lf 3244363)) (node (lf 7969822190145161576584) (lf 9298023808194401697948) (lf 1908841) (lf 136349911810076)) (node (lf 88521357598865) (lf 15638012041) (lf 1990771) (lf 13825294414)) (node (lf 11879637135) (lf 1728595) (lf 1990875) (lf 11879637135))) (node (node (lf 7674638256168252833928) (lf 16711622825) (lf 121510733455517) (lf 3219847)) (node (lf 14698373275) (lf 106115557105825) (lf 136905372803241) (lf 14362001443)) (node (lf 1482921) (lf 14027432139) (lf 68727329415253) (lf 14630559834)) (node (lf 16174686381) (lf 5973385237) (lf 1139544861982818492) (lf 16174686381))) (node (node (lf 14295474325) (lf 103916399648939) (lf 6375989279) (lf 136349106503696)) (node (lf 34636696870935) (lf 1876173) (lf 110016824881924623227781164) (lf 131953878499386)) (node (lf 11342766217) (lf 4058707078566841499662) (lf 9298262528114529304756) (lf 15435874405)) (node (lf 1378133375302656034) (lf 4353854987594686316566) (lf 8658034801) (lf 1378133375302656034)))) (node (node (node (lf 112711552966797) (lf 12416622741) (lf 119311441764505) (lf 3162419)) (node (lf 84122774184073) (lf 139101174472891) (lf 2007269) (lf 86871887822876)) (node (lf 35736342732825) (lf 5973352521) (lf 4722875450107926020144) (lf 786499)) (node (lf 12684992683) (lf 62128917192777) (lf 136905641238745) (lf 136355548954736))) (node (node (lf 114908697059469) (lf 66524816023605) (lf 990912328639266970) (lf 3162467)) (node (lf 50029859676187) (lf 4362592287) (lf 66527500755017) (lf 113260301500446)) (node (lf 106113677893785) (lf 58829979607051) (lf 531488535422451794) (lf 138552290541646)) (node (lf 11812552846) (lf 120410953392339) (lf 2072701) (lf 11812552846))) (node (node (lf 1269911) (lf 136901614280857) (lf 1135028616763703500) (lf 102264245534736)) (node (lf 3394471143134332141580) (lf 106115490054304) (lf 9150666052578913616040) (lf 868387)) (node (lf 1876149) (lf 14832771277) (lf 112434528969722038816768052) (lf 131956025983066)) (node (lf 12953460881) (lf 16443416787) (lf 1056831) (lf 12953460881))) (node (node (lf 1237015) (lf 12550824107) (lf 4722803383716721393696) (lf 10200834072)) (node (lf 720663361889681550) (lf 47834058006599) (lf 139104127393965) (lf 12885450816)) (node (lf 12416524425) (lf 114912858300559) (lf 8121147479) (lf 16108003440)) (node (lf 16308936883) (lf 118761685926038) (lf 8657969217) (lf 16308936883)))) (node (node (node (lf 1171471) (lf 9002857885867424759956) (lf 136903762026649) (lf 3178821)) (node (lf 119307817394327) (lf 106115557138589) (lf 4353927054535982366758) (lf 117658213859356)) (node (lf 53330676293661) (lf 14564270279) (lf 132507057660081) (lf 16241279043)) (node (lf 11879686285) (lf 114912858316945) (lf 136905574121688) (lf 138555109113976))) (node (node (lf 97316510998665) (lf 11511056563710483300376) (lf 68725987057755) (lf 3178861)) (node (lf 50031738740763) (lf 35737953509409) (lf 108807456308923179341512744) (lf 15369224222)) (node (lf 864779649745617040) (lf 14631403723) (lf 16443662547) (lf 15369683030)) (node (lf 35737416605713) (lf 133605361377491) (lf 576529479565541436) (lf 35737416605713))) (node (node (lf 1728667) (lf 9150449853405299277976) (lf 6510338135) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 614467) (lf 495455339819909162) (lf 105565599039546)) (node (lf 1384615) (lf 14832738445) (lf 136905641320661) (lf 827488)) (node (lf 132504104607917) (lf 16443482325) (lf 909407) (lf 132504104607917))) (node (node (lf 10671562903) (lf 35738222026805) (lf 1859683) (lf 113259898847256)) (node (lf 87421510402190) (lf 56630151012359) (lf 7584211051) (lf 12885688384)) (node (lf 1400875) (lf 114363102478478) (lf 13798705064518622167126) (lf 16912449637)) (node (lf 1990835) (lf 53332287348821) (lf 3293443) (lf 1990835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe34281846106d1 0x1404281872c8f43 0xb74171849a8f47 0x50c0a3849c8f4b) (w 0x1ea619282f28f4f 0x1eae1c1831d06fd 0x1daa3d6c5750935 0x1a2a3d7c7630962)) (q (w 0x1ece25887b18822 0x1e5c3b384110d1d 0xac1cf837e8f6b 0x1e243d887628f6f) (w 0x1ee605f86e68f63 0xbca3ddc3250849 0x15d42c747bd8836 0x118c23d47bf8962))) (q (q (w 0x199a3e1c1150f83 0x17923e2c7850736 0x56c24e47c78a02 0x8b23e5c22b0f93) (w 0x5c426b47cd8466 0x1f461a787a88f9f 0xe8c17947d38702 0xbd41f447d5873e)) (q (w 0x188c32486408faf 0x11ea276c2e509da 0x110435547d9870a 0xa0c35547db8eae) (w 0x1f7e17a83808fbb 0x8c23f0c4030b25 0x11ea3f1c4a102b6 0x1d023f2c39b0246)))) (q (q (q (w 0x1e123f3c5750aee 0x1ce23f4c4ff0a0a 0x1d223f5c45d08be 0x1f9e3f387890afa) (w 0x1fac39d84650e99 0xad401686b28fd7 0x1f4c1c147ed856e 0x117423186ba8fa7)) (q (w 0x1d3423486bc8fdf 0x44433147ef8fde 0x100c23d4111822a 0x11ec2c685188fe3) (w 0xc2c3a947f3858e 0x193430b47f58e72 0x185e0a581f10c0e 0x13523fbc09101fd))) (q (q (w 0xb023fcc3210946 0x8642b847fb850a 0x155414385bc8ae3 0xd6429247fd8bce) (w 0xc941fc47ff8a56 0x12c424f4801863a 0x201625885949007 0xbca403c5750bce)) (q (w 0x202618e830f073a 0x1492405c2850585 0x594253480d8986 0x1c2438284c3101f) (w 0x21407c48118e1a 0x205601680fa9027 0xb6a40bc2b50589 0x17e435a481983ca))))) (q (q (q (q (w 0x118c23c481b8d7a 0x1b7c2fc86e6903b 0x20862f6876c903f 0x208e3a685f90df9) (w 0x209606380c90dc9 0x184417286030c51 0x20a6185837c904f 0x6d23dec4170f79)) (q (w 0x207437f482b82ca 0x20be0168726905b 0x20c6230846b0e75 0x1bea419c02d0e51) (w 0x1c9241ac6ff08be 0x20de419845f005a 0x1e7a41cc1eb04d5 0x1ad241dc74b0aee))) (q (q (w 0xb6241ec2b50572 0x8c241fc2a50396 0x15dc3b5484182ca 0x72c0ac48438e76) (w 0x6da423c781108b 0x7444234849805a 0x212e39f8158908f 0x562426c61f05c9)) (q (w 0xa9416c484f8f02 0x1b8c2bb86f290a3 0x1ae42bb86c890a7 0x1b1428186b690ab) (w 0x52c301861090af 0xb9410486290c07 0x184606588128413 0x2166236845f0d79)))) (q (q (q (w 0xfda422c1d11089 0xb407f485b8782 0x1c342b9870a90bb 0x1bec2bd870a90bf) (w 0x218e0ec82d490c3 0x10b2432c0cd01f1 0x15742cf48678766 0x1d14261874090d3)) (q (w 0x17ac2f3876a90d7 0x17bc2fa876a90db 0x1b1c1d986ba90df 0x1bfc2f8870c90e3) (w 0x17e42f9876a90e7 0x2114428487390e6 0x21463b0876d02b2 0xa9443ac1df05b1))) (q (q (w 0x2114108822a90ef 0x13fc361487982ca 0x594255487b8d8a 0x21fe0b281ba90fb) (w 0x220636085090d6d 0x220e3c383b30ea5 0x221635b85070d85 0x221e14282830d61)) (q (w 0x222635682830de1 0x21c62d985b110e1 0x16c437e83b30e15 0x200c362488b8b66) (w 0xadc163488d8d82 0x1b14280888c911f 0x14243a0488d8d82 0x118c35c48918e4a)))))) (q (q (q (q (q (w 0x1b0242cc8590e76 0x1b0a449c76308c6 0x1d9244ac6c70902 0x118c3b488978902) (w 0x118c3b04899912a 0x15d4446489b8d7e 0x2dc3a6488d8d92 0x2024295489d8d46)) (q (w 0x22860e787fe913f 0x228e22a82ab01cd 0x105c452c3bb07ed 0x149419384d4914f) (w 0x14043c648a98a52 0x7440dc48ab8a0a 0x15e43a348ad82be 0x2d435348af8afa))) (q (q (w 0x1e5a458c6eb0d82 0x21be43787670be2 0x22ce24984970b41 0x20445ac1fb0459) (w 0xc94195852a916f 0x22ee1a783ac9173 0x22f61c08383064a 0x1a8c3b684470e99)) (q (w 0xe842628330917f 0xba417683ac9183 0x23162a585929187 0xb0a463c7af0a25) (w 0x101c2c948c9851e 0x233627284dc9197 0xe02467c4e50b75 0x125427e48d1870a)))) (q (q (q (w 0x235614585c091a7 0x235e39484670e99 0x1b2246cc4af0b21 0x56c25048db8a96) (w 0x237e13e85be91bb 0x1b2a196c32d0019 0xa2c2df48db91b6 0x17ec00148e1889a)) (q (w 0xc7418845fb8bfa 0x238e2a585be8bfb 0xdfa472c4e50b81 0x61a2fec3830bfa) (w 0x6f416248e7832a 0x23ae0de82c691d3 0x23b60f282b105a9 0x1db2477c14d029e))) (q (q (w 0x1c9a478c73708c2 0x235e46b845d08c2 0x2382479c3a105e5 0x11342dd48f58baa) (w 0x1ca422f872491ef 0x231e1c888c691f3 0xdb63b3839106d9 0x23ee23084630d6d)) (q (w 0x23ec394846f0d79 0x23f614182c291f7 0x12c447fc39b0a31 0x19d423186849203) (w 0x23e641888f89207 0x1b12482c3db0ad9 0x118c361490783b2 0x6740db49098eca))))) (q (q (q (q (w 0x5ac0db490b832e 0x243e1d7853a921b 0x148a488c24705a9 0xe6c23e4913898a) (w 0x1b9422e86e6922b 0x1d4a48bc0cd0196 0x18c248cc76308ba 0x1cda30fc61f0c9a)) (q (w 0x3343ad46318a96 0x247625785949237 0x18c10b83dd00e9 0x247e272851680eb) (w 0x1bfa490c5b30dbd 0x33442e492388c2 0x24449186f9124b 0xc2c1c14835906a))) (q (q (w 0x1bf422e86fe9247 0x118c37f4835906a 0x164241ac8350d6a 0xf6417949278962) (w 0xd5c40083f71253 0x24b6016837e9257 0x1352497c0cd01fd 0x24c6291852902ea)) (q (w 0x1c3c499c54b0a6d 0x24de0f58230926b 0x15ba49cc14d04bd 0x24ee2cf85a70432) (w 0x8ba49ec54b0b21 0x12c428a493f8146 0x168c0bc84d29283 0x6f428c49438b3e)))) (q (q (q (w 0x251e2ea85c0928b 0xe0a4a4c4e50a25 0x85416c494b805a 0x12c428c494d85b6) (w 0x209e413814a929f 0x13944a8c4470b81 0x1216248848492a7 0x255639784610ec9)) (q (w 0x255e2f585f90e1d 0x116a4acc31f0619 0x11ea22cc45905da 0x5e42d1445b8736) (w 0x904422495b8b3e 0x257e0fa822c92bb 0x9aa4b0c84512ba 0x17924b1c2b9050a))) (q (q (w 0x17ac2f249658ae6 0x23262f688c892cf 0x13f24b4c5f30585 0x99c29d44fd86ba) (w 0xe341b7426789c2 0x139426d496b8a06 0xc8c007496d89fe 0x14aa0bbc17712df)) (q (w 0x4dc16b49718986 0x25d605f842e92e7 0x16540de84af0a55 0x13f24bbc23d058e) (w 0x25e629585230342 0xbca4bdc33509c1 0x25f645c852509ea 0x16524bfc38f08f5))))))) (q (q (q (q (q (q (w 0xfea4c0c4b10822 0x10fc21749838616 0x243648681ba930b 0x3f24c3c5750bc9) (w 0xe5c2894989825e 0xe34289498b8966 0x263e03b83ec931b 0x844c8c38f06dd)) (q (w 0x2656258898c9327 0x129a4cbc44108ed 0x11ea4ccc163098e 0x104423b499b8712) (w 0x267e21f8476933b 0xfb24d0c4af0935 0x113423b49a385fa 0x18a631482e4934b))) (q (q (w 0xb0a3d6c4b10f59 0xe1423c49a7824a 0x26ae28d859e9353 0x26524d6c43f08e5) (w 0x12c424d49958a12 0x26c617e8368935f 0x168a4b1c0bf12c5 0x47c23b49b384a2)) (q (w 0x26de11982da936b 0xfd24dcc17905b5 0xc441be49bb861e 0x26fe1fe8476937b) (w 0x10b24e0c07907d9 0x17d44c649c3817e 0x271617e83e8931b 0x19124e3c45d0855)))) (q (q (q (w 0xb942ac86270c6a 0x272e1c684729393 0x169a4e6c05b0459 0x273e26584a702da) (w 0x132c4e8c163094d 0x188e31182e493a7 0x12b24eac30d0949 0x167a3e7c4a50f9e)) (q (w 0x10fc4e349d78986 0x2766059842c938f 0x11e24edc24b045d 0x5c426949dd887e) (w 0x10924f0c5a713bf 0x278e1fa83fb0112 0x1792313c62705c9 0x17bc2c749e588d2))) (q (q (w 0x148a4f3c4b10aea 0x841b849a19342 0x187e30f82e493d3 0x144a4f5c2fd0935) (w 0x45423b49ed89d2 0x27c621c847893df 0x1e824f9c30b07e9 0x130c29149f585ea)) (q (w 0x27e617a837093ef 0x15b24fdc24b0b45 0x125c2b7456d892e 0x1fe624987f88adf) (w 0x13422b8c4970ae1 0x124c26944d18926 0x135e24984d689a7 0x13ea27cc49509f1))))) (q (q (q (q (w 0x124c26a44fb892a 0x241624b890489ab 0x156225fc48b097d 0x17e43e14559891e) (w 0xc0e16e83028f87 0x130219cc2df0671 0x123c2ad44c18916 0x155e24785568ab7)) (q (w 0x7ba0f8c14503e1 0x50c0ae41ef828a 0x57624684ee8287 0xc021dac2e10769) (w 0x51c241430185ba 0x13be41b88588907 0x228a41bc083114d 0xc1c46048a3802e))) (q (q (w 0x230622e8984914f 0x1fea3f2c5f50fc9 0x17d422d47fb856a 0x185e0a28616930b) (w 0xfb2165c2cb10f1 0x17e423b487988be 0x27fe237897e93fb 0x2652500c45d133d)) (q (w 0x140428949958bea 0x281622e842c9407 0x1b024f4c46f13d1 0x17c44c0488d911a) (w 0x1fce2f987f29303 0xa48ac5f51229 0x180400145ff8bfe 0x1806303814a8007)))) (q (q (q (w 0x52a303c6090295 0x18340a546098c16 0x52e307814a8c17 0xb92306c62105c9) (w 0x192c2bf42e58c4a 0x183e32686368aff 0x1812310c64d0c55 0x193430946058c9a)) (q (w 0x181e32786068c27 0x1822306c64f0c19 0x192431146098c92 0x182e321860a8c47) (w 0x17fa172c64305c9 0x18d431345ff8c6a 0x186630e86188c4b 0x120a001c61d0005))) (q (q (w 0x121a241c48905c6 0x5c43fc44878922 0x13be41884ee8913 0x25aa30ec5ed0ff5) (w 0x11a44ba462788c2 0x18d608989fe8c57 0x219a31bc5eb1401 0x17ac4f2464388ca)) (q (w 0x192e2ba89808c93 0x10c41f780ed06e5 0x141419a89b081db 0x53426a852a8c9b) (w 0x24c4327c8d30342 0x1fee28285e48ff3 0x14a2418c3350855 0xc5c413486786ba)))))) (q (q (q (q (q (w 0x12dc25c882692d7 0x260614288168973 0x26f24d8c3350861 0x13c449849e58676) (w 0x281e28385e493ff 0x234a504c33f06f9 0x282e291852b0342 0x2542506c23d0585)) (q (w 0x157c4eb49518516 0x284615182d8941f 0x284e223828f0b81 0x164a50ac8eb0a51) (w 0x22c1164a17847a 0x286e1258a1983fe 0x1f3250ec4c312f1 0x23a429547cd83d6))) (q (q (w 0x101c1f548e98986 0x28862408536943f 0x288e0de827d05b1 0x27aa512c0b90859) (w 0xcfc4de49eb8a0a 0x28a628185e4944f 0x14da515c23d1009 0x18e425f4a2d8a92)) (q (w 0x27161d989c4897f 0x136a517c54b13cd 0x13942de4a318902 0x26e60ba89b89467) (w 0x28d6283833506d1 0x13a627584e9104d 0x8cc2c4894505b5 0xb622c4c58f0b2a)))) (q (q (q (w 0x23224a2c1df0526 0x92c2d34a378466 0x2dc223842c9473 0x28f612489729477) (w 0x28fe074805101c9 0x572520c2f507f5 0x27f2521c4db0316 0x187c1da4a45823e)) (q (w 0x187e19a8a30876b 0xbca523c08707ed 0x10c2229c45308aa 0x152c2dd426784ce) (w 0xfe402d83f488ab 0xc2426284a49493 0x293618484a49497 0x293e29483270a49))) (q (q (w 0x14aa528c08707f1 0x82c2ac4a5383d2 0xfe2105c58f0b2a 0x40423d4a558112) (w 0x296617a83f894af 0x296e1a6834509b5 0xb0a31ec6030c79 0x152c4674a5d822a)) (q (w 0x5f6004817c94bf 0x129a530c0530159 0x11ea531c4ad0642 0x8cc1614a65871a) (w 0x29a602e822c94cf 0x16fa535c4e30a59 0x7141604a6d8b16 0x15542a984e90476))))) (q (q (q (q (w 0x2922160c5c10b7e 0x13145054a6f863a 0xcd41b74a7185ce 0x29d6226847894e7) (w 0x113e228844f05e5 0x23a253bc1e905b5 0xe3423c48e99352 0x29e612582d49353)) (q (w 0x29ee184841907f1 0x3fc1fc801f13f1 0x1f461e987d094fb 0xbca53fc4cd05e5) (w 0x1f0a540c419082a 0x132425247c387fa 0x29362648a4c9507 0x2a16252831f13a9))) (q (q (w 0x107e210841f05e5 0x130c4eb83df1275 0xf641ab87a8950f 0xba4266893a8f53) (w 0xfe4251822e9513 0x2a2e12880890b4e 0x2a362b382450b41 0xfd21e5c3cb0c51)) (q (w 0x7ec11849f593ea 0x2a4612285a2951f 0x169a549c21d0add 0x53c2b74a95849e) (w 0x15e44e24a9789a6 0x2a661c28528938b 0x14b254dc5611521 0xa4c16a4a9d83c2)))) (q (q (q (w 0x2a8618584a4953f 0x26f2551c3b307d1 0x12b2552c37d063e 0x120424d4aa7890e) (w 0x72430386149553 0xba42b289428393 0x18561eb82f28c0f 0x2aae1cd811d08f1)) (q (w 0x260a556c3051491 0x1ac0314aaf811e 0x18b6306862c9563 0x2ace0e081c50c05) (w 0x126a55ac3bd05e5 0x19142ab4ab785ea 0xd444944ab98c4a 0x2aee04783f69253))) (q (q (w 0xd4c2914abd8786 0xe742618829157f 0x23ce1ce88f29583 0xbcc1d084cd1415) (w 0x2b160b9852a9587 0x2822563c33f1051 0xd4c3274ac9860a 0x2b2e0d282d88c9f)) (q (w 0x24c2566cabf1415 0x214116464f8c9e 0x28241908a0a959f 0x2b461d082e70b5e) (w 0x282a569c1eb0a75 0xbd419d849b095e 0x10da56ac38106fe 0xbd44684ad786f6)))))))) (q (q (q (q (q (q (q (w 0xfe402d89f291a3 0x15c4c14ad98616 0xcac3e74adb80be 0xc1c5414add894a) (w 0x1894322820a9507 0x19161d983ea8417 0x3da528c7bd14a1 0x1f9c2f240f78182)) (q (w 0x2b8604580f895bf 0x2a8a571c29f01bd 0xc7c5044ae58af6 0x18643144ae785ce) (w 0x159c2d141ef83de 0x2bae220842e95d3 0x10aa576c0b90c85 0xd742914aef8766))) (q (q (w 0x110423a4af185e6 0x2bce1ed856e88eb 0x8742d04af58b42 0x2be622685be95ef) (w 0x16fa57dc08501f9 0x175c4624afd8bae 0x154c2744aff8bba 0x12bc28c44e98aaa)) (q (w 0x2c0e21f89fc9603 0x63c1a583cf0411 0x35e06b80d502ce 0x26120c7c44108f1) (w 0x13fc48f42098822 0x101422f847a8697 0x8dc14682c2879f 0x247e2208a44851b)))) (q (q (q (w 0x2c1613f82350585 0x2812583c23d111d 0x221c57c4b098882 0x2c2e2e98634910f) (w 0x3fa586c1db036d 0x121a587c0cd00fe 0x239c0dd4b118b5e 0x61c0da4b138372)) (q (w 0x2c5e2d68186962b 0xe0258cc1db0371 0xd3c19f4b1b805a 0xb260de82c8963b) (w 0xb5a58fc25905b5 0x2842590c29f04a6 0xa7c16b4a1183ba 0x2c9601581b89647))) (q (q (w 0x14a2593c1610369 0x15ec3224b29833a 0x38c0d1801c8c8b 0xcd42174b2b81c2) (w 0x23ec56d8858965b 0x2cc608e8696965f 0x1b243e78a2f1125 0xdd41fa83fd1502)) (q (w 0xbcc1db86c511f6 0x16ac36588591136 0x1fbc2d784870d8e 0x2cbc3df88928f9f) (w 0x2a0421b86c911b6 0x226c2ea83fd0f52 0x10da3dfc7ef10b2 0x1b244a183df00ae))))) (q (q (q (q (w 0x27cc4498a030962 0x13943e787bf07ee 0x16bc36589090d8e 0xbcc36283b70b56) (w 0xe141cf83a3074a 0x23ec42c889b0baa 0x16bc36343a38fde 0x1f3e46686ca8f7f)) (q (w 0xe8c47d802b06fd 0x176c2ef8ad493e7 0x224c2d788991407 0xe8c1c085ab0616) (w 0xac3f7885911f6 0x23c42c43a391f6 0x2cce2d587ee95ab 0x224c2d7889912d9))) (q (q (w 0x1fbc19988590616 0x1b1459986cb11f6 0x2cd64f989090746 0x2a043648a2f0f7d) (w 0x226c1e083f507fa 0x23ec3f7833b10b2 0x1b2c1d186c513e6 0x2b723dfcb351666)) (q (w 0x226c56c8a811622 0x2b763f788fb10b2 0x2cd456e87bf1125 0x23ec4f9833b0746) (w 0x2b541fd43a38fde 0xe1423e47bf90b2 0xd8c0cf801888fb 0x138c4a340198a52)))) (q (q (q (w 0x2394362847d0032 0x1a5c145811d089a 0x23d200cc5d50caa 0x1a5c00c8a8111b6) (w 0x16bc06486b30d8e 0x1fbc44d84370b66 0x242436583a30d7a 0x1b1200cc85907fa)) (q (w 0x1acc14588e51342 0xd742d788990b66 0xf6422782f30d2e 0xfc400c84391256) (w 0x226c2ed85df0baa 0xbd448486cb0fde 0x23ec42c87bf060a 0x6456a83f68033))) (q (q (w 0x280c47d401990b2 0x25b436243a38fde 0xdec2d788990746 0x1efc00c833306ea) (w 0x242436587ef11f6 0x24ec54b89428033 0x1fbc1e080188747 0x663f785ab10b2)) (q (w 0x11f625881c70a31 0x2a0436488db0b1d 0x12942578a4907fa 0x176c2ea86c7090e) (w 0x64360830b1136 0x1fbc19d8b3310b2 0x23d63f785af11f6 0x29243d483c1086d)))))) (q (q (q (q (q (w 0xc2c41487ef1136 0x23d459788fb10b2 0x260a00cc0190d82 0x23d647d885915aa) (w 0x1b9a484c5af0fdd 0x177c3f149478b66 0xdd432747e38bb6 0x147c0cd81b692db)) (q (w 0x73c45449a191a6 0x20d2501c14d13e7 0x8b44b0823312d2 0x26845018187036e) (w 0x40c14587f906f2 0x10dc02e80c90d46 0x152c4f3876712da 0xff454083d90ed6))) (q (q (w 0xc1444d85e307ee 0x224c48482ed0ed2 0x1efc41b890311ea 0x16ac3b6885911f6) (w 0x118c3f785b30dce 0x20e2481cad50032 0x226417a87e30bc6 0xa2c47a88931212)) (q (w 0x16ac3b685b30dce 0x6423187ef0f7e 0x113c06484368fc7 0xc1448182f30676) (w 0x23ec44d88590f7e 0x1ebc24d48398fde 0x1d9c3f183f10746 0x226417a85db0bbe)))) (q (q (q (w 0x2d447a88931212 0x16cc37388390d46 0x1efc18289030b56 0x226c3f7885911f6) (w 0x10da00cc01908c6 0x56c4bc823100ba 0x2b5424d84a1095e 0x16ac44c8019073a)) (q (w 0x242448182f30676 0x177c3df82f5060a 0x23ec42c889b0bb6 0x6647a88930fde) (w 0x6442c83c10fdd 0x10e42ea88e48033 0x16cc373828b12aa 0x113c35185ab11e2))) (q (q (w 0xfec18f80cd086e 0x13bc1e0808d07ee 0x1d8400c802d11ae 0x128c49f84248f7f) (w 0x1d9c2918a1d0fc7 0xf64179835d0f7e 0x16ac07c84371256 0xc7c1878761019a)) (q (w 0xf0404683fb07ee 0x64277802d11ae 0x1fbe1a783aa8f7f 0x3e455f89f70fc5) (w 0xbb401387ef061e 0xfec18f833d06a6 0xf04066808d07ee 0x6401688d709de))))) (q (q (q (q (w 0x1efc199836d0f7e 0x2341e083fb05ea 0xb4277866311ae 0x177c00f8833004e) (w 0x234497436d8032 0xdb400c88f911ae 0x1efe048801889df 0x1fac3df891701fd)) (q (w 0x1b9c1b680190b66 0x24bc04580188f7f 0xe023f1c36d0032 0x21664a58839963a) (w 0x1094449c24b0281 0x1ede05182ed0f6e 0x149444cc19b02b1 0x23c624084a09137))) (q (q (w 0xbcc1ed85470ed2 0x176c2ef83750f6e 0xc1417a815b0ec2 0x1fac277830b1232) (w 0x73402445df8fc6 0x92c122814102b2 0xcfc1768355084a 0x28c4b785df06fe)) (q (w 0x17c0af822d07ee 0xc1424280c100ba 0x13bc3b088590616 0x3f407f87e30fd6) (w 0x13be3b2836d0032 0x9442efc2d10281 0x9842778b1291eb 0xfe21b6c36d0f7e)))) (q (q (q (w 0xdb2277c3810fa2 0x643f187eb0122 0x1efe046886486db 0x1f4647c88d70032) (w 0xfdc3f1c31f061d 0x21961e087eb87f6 0x23e646b80cd0031 0x10da47dc1c71301)) (q (w 0x109417683d9067a 0x59411784a70b3a 0xfec1fb831f061e 0x1c9400c80910782) (w 0x121c1b6845f08c2 0x8ba481c8d70b5e 0x28c187890982ca 0xf041fd83f7063e))) (q (q (w 0x1f4404888f91206 0x117c00c872511ae 0x3fa3e8c36d08c2 0x23e601688d78116) (w 0x6406680190fa2 0x109402488929207 0xbb41aa80a302ee 0xdd419f88e7045a)) (q (w 0x91448d4355860a 0x7343ab81591456 0x20d40a0868303b6 0x6dc11689610146) (w 0xfdc1fe8355121a 0x17402f891907f6 0x176c2ea8adb0182 0xb407f80cb01fa))))))) (q (q (q (q (q (q (w 0x240c3a8845f0e72 0x643e8836d08ba 0x258405181409127 0x1160db822d008a) (w 0x50451583a50ead 0x3f42ed85d5106a 0x224c4a587f5125a 0x17c1fb83fd0182)) (q (w 0x643e8802d01fe 0x1174341845f0e72 0xeb22edc90306da 0x176c09982411136) (w 0x1edc540891b09aa 0x8b40af81ab0146 0xfdc02283050462 0x3fc060805d00be))) (q (q (w 0x224c496894b0616 0x1d4422f873901fa 0xb41b6845d1206 0x177a022c0190fa2) (w 0x14842cf43ad8146 0x1ce404880448bb7 0xdb422f845d1206 0xbd424f40198032)) (q (w 0xdb619984e0808b 0x12b22efc08d01f1 0xbd425047b78616 0x1fd60668ae08fa3) (w 0x1df241ac7af1279 0x18b418048939166 0x12bc24e430185ba 0x124c55087708c5b)))) (q (q (q (w 0x13bc4c1489b8922 0x1272277c30b1246 0xc841fc48e78902 0x173454949038656) (w 0x245e1fe8a588b9b 0x2b2248cc06107ed 0x8aa48dc2e71002 0x24ae117892380b2)) (q (w 0xe8450583210701 0x24fe26184a6925f 0x24da4a5c48109b9 0xd4419f493782b6) (w 0x2586190831092ab 0x14e24b6c31f0621 0xbf41b849a18902 0x29962fa8a6494b3))) (q (q (w 0x1bfc35a81130cb1 0x2a5e281898c9527 0xdca550c5e90a25 0xc9c2d24abf85fa) (w 0x178c57545a5864a 0x19b40eb870a95ab 0x6d40cb818695bb 0x2c46066881295d7)) (q (w 0x2b5258ec3b31409 0xe441a54ad5866a 0x7ec0ca827a965f 0x2cce35f86b302b2) (w 0x254a59ac6bf02b1 0x31c34b8953851e 0x16cc36586c30d76 0x73c59986c50b5a))))) (q (q (q (q (w 0x2cd435985d7033a 0x16c444a849c9667 0x12c42f085dd166f 0x594360815b0d92) (w 0x2ce659a8185036a 0x1a5c46d828f0b79 0x9ec2d880c70d8e 0x1b1445484e3034a)) (q (w 0x8842d686cb1672 0x175c59981b502ca 0x1acc59a81850d7e 0x17742eb85909667) (w 0x20f459986b49673 0x92412682510486 0x1c0c0c281589667 0x17742eb89269677))) (q (q (w 0x2cf63818158924f 0x20f459fc5ad0dbd 0x2d061248b33056e 0x9ea597c5d7165d) (w 0x27ca5a1c1b50442 0x297c2dd870909c6 0x1a6c0b2854b088e 0x8c4383870b0dfa)) (q (w 0x9ec2d885b3018e 0x1c0c2eb808103f6 0x1b7c59d82510e1a 0x90c1268b3d107a) (w 0xadc1248b410e1e 0x249c38449f39666 0x5942a587051152 0x1c0c2d881b50e16)))) (q (q (q (w 0x27cc0ce81a50e1a 0x2cec59e8b410e1e 0x93459982b70dbe 0x8cc41e824304a2) (w 0x65c0da49f38492 0x3e2599cb3d033a 0xabc0948b418182 0x14ac1ac88d2855f)) (q (w 0x9345994b458a4a 0xaba599c2150492 0x249c2a5870b0b62 0x69404288a90e12) (w 0x2ccc0b68b3d033a 0x1c0c4f982330e1a 0x85412487050b6e 0x12c44c642af84a2))) (q (q (w 0x3fa4c6c5e109ca 0xcd437e4b338196 0x24f6258893c968f 0x26825a4c48112f5) (w 0x7ac0ff870b0a96 0x94438687050bba 0x27cc04282310492 0x2d361c784789697)) (q (w 0x2d3e52380a301f9 0x28925a8c05f01f1 0x2d44094869b088e 0x16bc1d786df0dfa) (w 0x21411085470b62 0x1c2c2a489f30bc6 0x1b7a512c2490a96 0x12145124b538b62)))))) (q (q (q (q (q (w 0xbf42504a259696 0x14da5aac5e10bba 0x1f8c5234b578bba 0x2d5c1d787e387f6) (w 0x1c142408b550df6 0x2b525aac36502b6 0x1a6c37f8ad58172 0x340544b578252)) (q (w 0x1442b882e907b6 0x3f45a880270a8e 0x16c436f8b5701f2 0x16040b68b550e16) (w 0x2d2c11089f3010a 0x16dc1248485144a 0x291c3f086fa96ab 0x17742eb80a30dfe))) (q (q (w 0x2d664f982490466 0x3fa5adc02d01f9 0xebc223802d13b2 0x2d6c0948b590d36) (w 0x2142f18b550df2 0x27661248a2513e6 0x1b7c34d88e10dfd 0x334588827b0252)) (q (w 0x276437e8b0f0362 0x27cc2eb8a250442 0xabe5a582af0492 0x92415782510e19) (w 0x17841c78a72855f 0x59415749d98bc6 0x289601686f8855f 0x289407f80cb1625)))) (q (q (q (w 0x2c3e0ff8486944b 0x2892588c4ad0462 0x196437f844d169a 0x4a4097809d0d36) (w 0x9242f185d70202 0xc3204ec2af13e6 0x1745704a2594c6 0xabc04e8b4b8462)) (q (w 0x1c1c4f9808513e6 0x5b40da409d8492 0xbd425642af82e6 0x1c145128b1096ab) (w 0x2d7619a837296b3 0x291a5afc5e30bc2 0x110458e86fb00be 0x28c059869b0dfe))) (q (q (w 0x27cc07e80ff0252 0xbf45af4b618492 0x2d443f186fb16bf 0x7c01686f916ae) (w 0x1c1c0b2870516c2 0x1f8e12489f3010a 0x3e40168b570df1 0x1f8c118805d1626)) (q (w 0x16ac36f870b0dfa 0x27cc04285ad0b52 0x924383809d0e1e 0x1bec32686fc813b) (w 0xe3c3f886e28fc7 0x195c3738a470dc2 0x40409780a3005a 0x178c2eb80f901fe))))) (q (q (q (q (w 0xad412886f313e6 0x8c40fd8061013a 0x113421f86a08fe3 0x1e4a523c54b15fa) (w 0x2bf63ae873713b2 0x1e3c3ca898d0e65 0x2cba4c6ca470f0e 0x1cd43cb8a47838e)) (q (w 0x263657e898d0f22 0x199c493c54b124d 0x19c4336866f0cd6 0x20cc523876695fb) (w 0x2bf44c6876d0eca 0xacc0aa81a51406 0x6c4016827b04fa 0x3fc094812f003e))) (q (q (w 0x16b42d985b101f2 0x178c2eb8a748567 0x291e2798a02931b 0x1bd4523847d0ddd) (w 0x17842eb838f131a 0xad437586f30dd2 0x1fb407f447d8202 0x263607f89f28fdb)) (q (w 0x4a434c847d0dcd 0x2634013865701f2 0x1ba40ac87ed0dc2 0x1fc411081650566) (w 0xad44f982490466 0x9341288243013a 0x1cc2159c9f3010a 0x1ac223ec38f0736)))) (q (q (q (w 0x1b9a358c43f0882 0x240432b47ed8196 0x1fc637986ef0dd6 0xad42f085d70196) (w 0x17842eb87f09203 0x24043f647f1856a 0x6f40e781cd02ca 0x27415a81b70376)) (q (w 0x24064f982510566 0xbf42f185e106e1 0x1fac55f86e2931b 0x178c2f081650dd6) (w 0xb4370801f010a 0x8c404e82b513e6 0x1b8437286ed066a 0x32c02e80cd00be))) (q (q (w 0xacc4808085005a 0x24064f9809d056a 0x56255fc085169d 0x2cbe0658afd8dd2) (w 0x2cba5a7c4411639 0xacc04e82b51202 0x24064f9824d0486 0x26d25abc2b5165d)) (q (w 0x175c3f684030882 0x94437186f30bc6 0x33437280c10d32 0x27415a82b313e6) (w 0x2d860d88230936b 0x27cc5ab81851369 0x24041268243013a 0x6c455f409d8566))))))))) (q (q (q (q (q (q (q (q (w 0x27402e805f0462 0x27cc15980851202 0x24402e8b60813b 0xd54461892c8567) (w 0x5b412588a9084a 0x59418781ab01fa 0x55418f80910462 0x24407e81410336)) (q (w 0x97c1cf8a8086ab 0x6641aa81330092 0x5dc0b6815302aa 0x59418781ab01fa) (w 0x61c18f80910462 0xfec1fb80cd0182 0x27402e82b300be 0x76c1d641778122))) (q (q (w 0x1bcc51586ef0567 0x19e43758b2f048a 0x2742ee85d7056a 0x3f41fe816d0182) (w 0xfdc02e823102ca 0xfda1aac09100be 0x201438442b38566 0x2cf4122870d0566)) (q (w 0x17742eb83550e0a 0xff40b680c10466 0x8c40b2805f07ee 0x24407e82d100ba) (w 0xacc0e681408567 0x30404e81b705a2 0x5de04880fd02ee 0xb4159c1650fd5)))) (q (q (q (w 0x17c02e823102ee 0x265434e41778122 0xd5635786a70d56 0x1c9c3ab89950ea5) (w 0xeb61aa8b090eb6 0x1a0a461c5e30859 0x265a480c75b0822 0x1a6437286f30822)) (q (w 0x24b62f185d70cf2 0xdc24cac90309a9 0x175c4bf49b58722 0xff453e497f8bc6) (w 0x195c373838f12fe 0x4042f185e10dc2 0x1fdc016802701f2 0x29f24f9c09102ee))) (q (q (w 0x2442f185e1071e 0x1dac401876694fb 0x1d8c37f824b0a56 0xbd42f085dd14fa) (w 0x184118815b07f2 0x1cc253ec09107ee 0x92c29587350c96 0x1be433f872d1066)) (q (w 0x1fdc04e823314fa 0x2afe05c8b0894fb 0x198c330812d0ca6 0x29bc4818a7d0cb2) (w 0x8c40b281af061e 0xfe41d783c100c2 0xb401380f907ee 0x29be15a80910fee))))) (q (q (q (q (w 0xebc1e08abf0cc1 0x2c2621b85b494fb 0x2cbe2e7833d867a 0x66c17683db07b2) (w 0x8c40da842503fe 0x29f41fd82b3063e 0xb44166865302b2 0x4b41258241048e)) (q (w 0x27432c86630cca 0x1fdc016802701f2 0x27cc53782b50122 0x66c5974a7d82ee) (w 0x5640da82ed07b2 0xb441668905084a 0x1be4395824b048e 0x1841fd831f12fe))) (q (q (w 0x594118820f03fe 0x2cbe1fe8101013a 0x1d5c3a9864b0d05 0xeb41aa80b90eb6) (w 0x6c0ac81a909c6 0x4b412082cd0a56 0x1c221aac09d0466 0x1c14386864b1172)) (q (w 0xb9c17583550cf6 0x8cc21289950f76 0xebc15a80f9013a 0x8c40b683bb0782) (w 0xd5604887eb00c2 0x2cf44be8a650e11 0x9142ce87030df2 0x6c40d783550496)))) (q (q (q (w 0xeec030823102da 0x4042f18b2f0fd6 0xb4013809101f2 0xd561fe82b50fee) (w 0x6a43b384e3118d 0xb9c0d8801b0a56 0x18421287bb0462 0x175c3f589950776)) (q (w 0x92c394809d0bc2 0x91c3b0824102b2 0xbb41d58528875b 0x129c21284d70f77) (w 0x66c1fd8487063e 0x8c40da81ff00c2 0xb340ac83ad02ca 0x92c120824705a2))) (q (q (w 0xd543b086ff025a 0x3e404e8a6f14fa 0x5dc3fb802d004e 0x5de4f982b50122) (w 0x5340b98187164d 0x594118820f04be 0xeb61bc83fa86ab 0x1bba463c97f0dc1)) (q (w 0x1bac37389f38c96 0x1a62537c6790de6 0x25fa53ec6e70882 0x1f92597c3f707fa) (w 0x3042ef4b578822 0x2d961e187ea96c7 0x5dc5b3c0cb0bbd 0x50414d815896d3)))))) (q (q (q (q (q (w 0x6c413d82cd042a 0x2dae0fd823102da 0x265a03ac07507ed 0x2daa5b6c5e30bae) (w 0x23407f80270cca 0x5dc04e8b690196 0x27413b807496df 0x3fa03ac177011a)) (q (w 0x1840468b6196c2 0x1d60bb827900ea 0x1fdc07a81b1151d 0x2d9c0bb80750186) (w 0x265c34e4b7182ee 0xb42f185d71066 0xff4096810101fe 0x9ec046806107ee))) (q (q (w 0x2dc40658b69059a 0x2d743b2499782ee 0x178c2f08997165e 0x2dbc08080ff003e) (w 0x9ec03083fb05ea 0x2da4166808d0196 0x1d324cbc17716e2 0x1844cb882f165e)) (q (w 0x2dbc166827b0b66 0x3fc5b4810116e2 0x20be04681770196 0x3fc01682b3151d) (w 0x265e04681770196 0x167c1fe897f0ec1 0x97c5b584930e56 0x16b410a856f055e)))) (q (q (q (w 0x1841dd83c304f6 0x3fc016882f132e 0x2da408080cb011a 0x2745b7803116e2) (w 0x11344ce403182ee 0x1a84226875c905f 0x18c439946b18d62 0x265e35884768c63)) (q (w 0x2cbe338854b0cd9 0x2d762ee85d70b25 0x230a57fc41115fd 0x175c28c48c3888e) (w 0xe6c4ee4b698bc2 0x1f8e2f187e296d7 0x2d72358c6b1117d 0x1b24363841111b6))) (q (q (w 0x2dbe12d82da917f 0x2dc627285d70b79 0x20be2f185d7105d 0x16c45b9c487094d) (w 0x7540e78b3496eb 0x14140b286c096ef 0x168c19589de96f3 0xba44f04b7b8b42)) (q (w 0x27865bd856f07b6 0x59c103834912d5 0x16f42dd8513031a 0x16fa0c6c5e90a2a) (w 0x21543f04513887e 0xeaa3f0c5810d72 0x6ac115496b85da 0xa7447286ca96fb))))) (q (q (q (q (w 0x61c157429d84fa 0x79c59a4b7f829a 0x2c0544b8183c2 0x2e1614b82d49707) (w 0x269a1a7c34f05e5 0x133c54a49a78bf2 0x2e1e3fd86c2952b 0x2a425c4c56512b5)) (q (w 0xa844314a918ace 0x8542d04b8b907a 0x1fea5c6c5670b9e 0x9045c54b8f8bf2) (w 0xea41794b8b8d66 0x172c2e086ca9723 0x4f25c9c4e304fa 0xe741d285a3083e))) (q (q (w 0x16fc36285490a52 0xcd435b8b9311ca 0x111c14580d30d7e 0x92c16d82d50bae) (w 0x2e42f1842f107a 0x15e424d4b93888e 0x2e5e1878a48972b 0x2c0a4a4c5e91291)) (q (w 0xcac26b4b038032 0x1aea5ccc59d02f2 0x169c3644b9b887e 0x28ca5cec3fd0806) (w 0x17ac2894b9f8bd2 0x2e861258a9e8a27 0x21b43b685f10f3d 0x255c41086fe90db)))) (q (q (q (w 0x10142ea84749043 0x114c15585ce88eb 0x2e8e125822a8bab 0x19e25d2c09d0155) (w 0x1cd25d3c6f3080e 0x6bc16d4ba994b2 0x2440bb80fd045e 0x8740ce81589757)) (q (w 0x22cc2d182d705b6 0x101c3424bad8496 0x10143b54baf8806 0x1d225d8cbaf0d26) (w 0x1a025d9c6c91756 0x19d25dac73b0822 0x2ed45d586bd0822 0xff45d68bb11766))) (q (q (w 0xb6a5d5c2b904c2 0x2eac5d6c1d1048e 0x2ede20286fe9757 0x22c5a54bb98df6) (w 0x2445a883f69697 0x2eac41e867b1772 0x127a5a8c2b507fa 0x1f8c3834bab85fa)) (q (w 0x134c29081b68fc7 0xad437f4bbb864e 0xad45dc867a977b 0xfdc030822c9773) (w 0x2ee40488177177f 0x5de13083fd107a 0x2ee65d88bb50e91 0x1741168bc18496))))))) (q (q (q (q (q (q (w 0x17c1fe80f107ee 0x104412586c89787 0x34406c86bd05aa 0x28e206ccbc30cea) (w 0x10441cd86c91602 0xff433a86c50d7a 0x3c60788a689787 0x6f42f085d71786)) (q (w 0x2d4406c82d103b2 0x2f0e0bb82610572 0x2f0c0eb80f10ca9 0xae413080d905a2) (w 0x1e4a06cc17716a2 0x101439240f1866a 0x84c1154bc38cfe 0x92c0478bbe978b))) (q (q (w 0x101406686c90d72 0x19d25e3c3fd0822 0x33435e4bc9819a 0xfda5e3cbc9178e) (w 0x2f1c06c4bc980be 0x14da06cc1770572 0x1af25e3c8db112a 0xae433a86c90822)) (q (w 0x12742d788949797 0xdb61b68436979b 0x56c0b28bcd0d81 0x24ac15c85e10bba) (w 0x2f3651c84af0496 0x2f3e1fa83211375 0x5dc1fe8bcd1795 0x2f36048885a9797)))) (q (q (q (w 0x27842b784cd0f75 0x1d2a3ddc9fb1472 0x175c39d869f11c2 0x1d94202868c97a3) (w 0x19cc470869497a7 0xebc1b648e1880a 0x177429c853704ca 0x16fc21c84810bc2)) (q (w 0x1a8c3b687690516 0x1da2132c5d711c2 0x23821b6c691080a 0x9943b148e18bae) (w 0x16bc5e88bd311c2 0x2ee44fd85490b56 0x2f34096816507fa 0x2d445e583fd01b2))) (q (q (w 0x22c117426582ee 0x2ee41258bcb04ca 0x5dc1fe8bcb179a 0x23860188bc084cb) (w 0x1eea5dfc091177d 0x5642e38541034a 0x57c0b2821305aa 0x8bc116802d035e)) (q (w 0x1eee4fd88b301fe 0x2efc5dc81330116 0x5dc5a880d911c2 0xa9416a40d987fa) (w 0x23fc32a48e18396 0xb5436281bd03ae 0x10fc46f88ff90c6 0x24aa46fc4af0a92))))) (q (q (q (q (w 0x2f0659a8b5182be 0x2cd25e5c6cb054a 0x2f2c16a81d10396 0x1af446f86cb0ace) (w 0x1b244fd8a390496 0x19d41fe86bd0822 0x59445448df8d76 0x5340cb81a5036a)) (q (w 0x99406c88de9797 0xae42f085d702ee 0x5de0298ba481b3 0x1c342018a510df5) (w 0xb9c19783230b4e 0xff4117815f001a 0x4bc53080850e06 0x5dc042822d07fa))) (q (q (w 0xff437f8085045a 0x14c1164177813a 0x4c41fe8085174a 0x36415a8177013a) (w 0x100c51c86c882ef 0x22400686b9065e 0x2cd410d8ba50162 0xb6c0e881cb03ae)) (q (w 0xff435e809d05ae 0x100c1fc86b88163 0xcbc1918a390d92 0x2c404d83fd0d7a) (w 0xae40bb82b50d6a 0x57c006426581b2 0x27404d8265045e 0xad435a80b10276)))) (q (q (q (w 0x99615c817701b2 0xc8e1fe8a610459 0x2cd44708af90d95 0x23fc2a4827d043a) (w 0x53c0a68bc091bf 0x1b2425789fb11be 0x22435c8403173a 0x4dc34b82650646)) (q (w 0x175c1fe86bd0162 0x1ad406c809d0bc2 0x2c60bb82b50572 0x366151829f1669) (w 0x5de12d82551669 0x167411680770c89 0x5c40dc426587fa 0x2eec1c0432382ea))) (q (q (w 0xb9c49748df92c2 0xb9c19f87aa91ff 0x24be2678b448f57 0x29462fb81c70a2d) (w 0x9040ac81851685 0x22d25a1c2d5048e 0xbf443c4b9d8116 0x2f062f189b0974b)) (q (w 0x44432a81270d79 0xa2c05a826a8223 0x7ac2a4821e979b 0x35413585bf00ca) (w 0xbb421140658516 0x17361ef85cc81ab 0x277a27ec49509f9 0x44454949df8926)))))) (q (q (q (q (q (w 0x2c8609b8b209527 0x26025d7cbaf1769 0x17a41a549818bda 0x2ed62f388e28697) (w 0x19125e8c5e911c9 0x5545234bd588ca 0x262e280898a948f 0x28ea326c4670c99)) (q (w 0x119c4e24a3b88d2 0x2a261758a88938b 0xa32573c32515cd 0xad4582428d8bce) (w 0x26a62fa89a8960b 0x181a1dac2e10769 0x123c55c460785e2 0x23ee2fb88fa9573))) (q (q (w 0x11d25bdc8b316f5 0x5542ea44758206 0x24be0a6892e8bab 0x25f25ebc5e712c9) (w 0xb9c4f2497d82aa 0x28a62fa8a2893cb 0x28325ecc5ed0b7d 0x11942154a0d8be2)) (q (w 0x2f7622e847897b7 0x12e2274c48d09d1 0x11b44e044b98916 0x254e2fb895288db) (w 0x23c24a4c4ff1291 0x17c423d48f18a0a 0x3b623780ec9383 0x28522c4c5ef0b11)))) (q (q (q (w 0x17cc4bb4a158be6 0x25de2fa898a8be7 0x2ab24c5c46515c9 0x11844d44ae58832) (w 0x297e2f78a5e9353 0x299248fc45d123d 0x5545014a6588c2 0x2f7e283897a9407)) (q (w 0x29d2514c4611451 0x4945064be18bd6 0x2a8e2328aa2941b 0x23c242cc02d10b1) (w 0x119457748f18af2 0x237e48688de88cb 0x2f62474c5f911d1 0x14043d64aef851e))) (q (q (w 0x2f6610e81588f5b 0x2f8e22080b91639 0x14a424981a502b1 0x25341238be58a56) (w 0x2f9e1c282db05b2 0x2fa62f185d71349 0x2c520a1c0070285 0xa8416a4beb82be)) (q (w 0x2fbe0ac8bed8482 0x2fce2798bf197d6 0x2fd639b838f0ce1 0x2fa4329838f0d39) (w 0x61a5fac0b117ea 0x2fe60db8bf78336 0xc450c4bfb805a 0x120417e87690e76))))) (q (q (q (q (w 0x17842ee849d093e 0x2ff60ad81650ec6 0x2ff45ffcbf70369 0x2fec5fa87290eca) (w 0x14a4257849317e6 0x984099812d0a56 0x2fd65f38101070a 0x1b225fec0b117d1)) (q (w 0xb54119824b0b2a 0x175c5ff815f01b2 0x12bc13080b10bba 0xae43658bfd0d2e) (w 0x300e12082d49803 0x301635f80d902b2 0x14ac5f381011801 0x2f9e5fa83850a52))) (q (q (w 0x91c603c24102b1 0x302e17388d29813 0x2fd415c8be70d79 0x2ffc0af815897cf) (w 0x14a45f384f31716 0xae41308bf50d7e 0x9c5fc4be7870a 0x19641c786fe97eb)) (q (w 0x14a45fd86f917ea 0xad4130883d070a 0x22c4af4be797ce 0x2fe64c586fc97eb) (w 0x18b2606c9c50df1 0x149438285e10bba 0x6e40ad87070902 0x17c07f4c0f8e0a)))) (q (q (q (w 0x14942cc8c118a8e 0x28640ff809d04be 0x303c3854c138116 0x12140a9819b1826) (w 0x6dc0b2815f030e 0x20f413082b50372 0x178452c8704981f 0x1be400f8be70bc6)) (q (w 0xad441e8c0f005a 0x7fc2438a629827 0x5945888231061a 0xf8c607802d1826) (w 0x1faa607c83d0116 0x1740b280ff005a 0xc4116892b00c2 0xad40458c0f0df6))) (q (q (w 0x17741f64c0f907a 0x2b543a94c138bc6 0x2b563c187630d4e 0xb5460ac2110459) (w 0x22a260bcc0902b2 0x5540cd890b14f2 0x6e40b288ad036e 0x1cec5f0874a9833)) (q (w 0x9840c34c1b8d3e 0x8b403087ea983b 0x3072610c031183f 0x307660781b71832) (w 0x178c2eb80b108f5 0x124c24a85249847 0xb5407a8c14984b 0x303c60e8241129a)))))))) (q (q (q (q (q (q (q (w 0x308406a87ba982b 0x4c407980f50756 0x59426a824b05b6 0x6940da8525149e) (w 0x9c0168be5032e 0x309460a8159183a 0x59458840d5981e 0x2c465278a03061a)) (q (w 0x309e39b82fd0f15 0x308c4198a590ec5 0x2fcc60d8bff02ca 0x3d4018824b1622) (w 0xb6416a8101025a 0x178460a815901aa 0x7c5f382610bc6 0x30740168c0f184a))) (q (q (w 0x2c4607a822e81ab 0x354123815f05b6 0x263206acc0f183a 0x302460c801f17ce) (w 0x303c06a82b90d7e 0xb6401e8528931b 0x6d40cb819b005e 0x26343608bf382ca)) (q (w 0x1afc6048c190d6e 0x263660780d50572 0x121c60ac3790959 0x8c40cd81ff0a52) (w 0x151a60dc165036a 0x152446d86c7077a 0x175c47986bd0fc2 0x1af23f0c6c90d7e)))) (q (q (q (w 0x1f842958c019802 0x2ffc16c82210202 0x22a452381a5090a 0x8cc35c898d1836) (w 0x1afc6048c19048e 0x303c13080d50572 0xfec1e98a488fc3 0x2654295837911e6)) (q (w 0x294a1e9c6bf1836 0x303c15c803d1802 0xeaa4c6c10101aa 0x26344ca852b1002) (w 0x291c0d284f505b2 0x30643f083d31152 0x35412386bf1812 0xf4c5f982b9181e))) (q (q (w 0x302460c82470fc2 0x303c06a82b90d7e 0x1f8648e852487a7 0xf4c11281b50336) (w 0x17742eb82331812 0x1b2435f8c0f0162 0x280a1e9c0d50572 0x26360d281971056)) (q (w 0x294e0b2815f1151 0xf4c5ff86bf1256 0x2fce13082b901aa 0x1af2600cc0b09a9) (w 0x5645c586cb17c2 0x1a5c08085e30d7e 0x26345f9815f180a 0x3545f3826105aa))))) (q (q (q (q (w 0x303c1e982db0572 0x175c23d86bc87a7 0xae45f380b10bc6 0x92c16d810101aa) (w 0x277a06acc0f07a6 0x16842d2822b02ca 0x2be21e9c21d0422 0x2e4c35d45a58bae)) (q (w 0x1a5c36585af0d86 0x57c5bd80d90aba 0x92c16a892b02ca 0x36606a82b9107a) (w 0x1c1457cca590df5 0x5941c88b8b8062 0x6d437c86591432 0x65c00f802d004e))) (q (q (w 0x286c38482ad1216 0x178c2f0855d043a 0x36406a82b504c2 0x91412781589437) (w 0x5940da892b032e 0x175c4d64b938e06 0x1bf24d6c38d0bc6 0x2c44d68be78b5e)) (q (w 0x30457049ad856a 0xab41228b7a97e7 0x1be401681b91216 0x16a438786ff135a) (w 0xad413087091726 0x26b650d80d901aa 0x6e25c9c16516f5 0xb6c588cb931622)))) (q (q (q (w 0x35450d89ad0496 0x30407f49ad81b2 0x40415a8bfd0d36 0x3f415a870f0dfe) (w 0x29e450c82250aba 0x26d250dc0d9135a 0x1be432c89b585fa 0x301600f802d004e)) (q (w 0x17840b287051436 0xc437d87090bc6 0x3644d68a791432 0x8c250dc2b501aa) (w 0x3012605c08b03fe 0xad4602c5e30bc2 0x303c2428c10981f 0x1bec11082251436))) (q (q (w 0x3543848a190062 0x36460581650e0a 0x36615a89ad14f2 0x8c411681651715) (w 0x22c00f85e30bc2 0x1be401386590722 0x26b615a883d005a 0x20f250dc8cd0e1d)) (q (w 0x2d645c5c2b5180a 0xc411086fb090e 0x22c07c802d1622 0x1c2406c89ad00ba) (w 0x2d6641e82b501aa 0x278415985ab0fc5 0x1c0c0b282210e0a 0x9c32c83910116)))))) (q (q (q (q (q (w 0x1840fa802d0df2 0x20f415a8709135a 0x129c5c587048fc7 0xc42cc86fb090e) (w 0x35438480d91256 0x26b65ac883d056a 0x26b25acc10112fd 0x1f8e06c80d50fc6)) (q (w 0x2c42ee807710f1 0xecc5e08706935b 0x3fc05980cd0dfa 0xbf44c782b5107a) (w 0x1c2c05885e30bba 0x6e40b2870501b2 0x30824c7c2b50fc6 0x263c37d8b8b8122))) (q (q (w 0x59441e82b506ca 0xc424c7c7e30372 0x303e42c8c058f56 0x174060822d00ea) (w 0x59441e80ff019a 0xad44c786f90116 0x1f8c0dc81b7107a 0x22b44858bd880eb)) (q (w 0x29e406a892b1726 0x160403a824b1126 0x8742e38af28fc7 0x3cc07a8b110f76) (w 0x92c16d8a790266 0x27841528b348f77 0x2e4c0b2815f043a 0x224c3f187bb1256)))) (q (q (q (w 0x36403a824b14f2 0x1d62c080d50572 0x1bea06ccb93045d 0x1eee03b80911346) (w 0x1c123f1c03114d1 0x8b40b28233100a 0x2c42ee85d70462 0x354384805d0e1a)) (q (w 0x1a6a4c7c2b500ea 0x22c4c74b118232 0x22c41e498f907a 0x263c608c0ff17b3) (w 0x27e443e4c1d907a 0x274107825f02f2 0x178c2f0822f0462 0x9c32c8391003e))) (q (q (w 0x2f6442e86f9183a 0xad4384883d131e 0x2be24fcc07501aa 0x178c2f087051842) (w 0xad442e86f90722 0x5944fc4af9907a 0x7c013865915f2 0x1c244c78bd9183a)) (q (w 0x263e06a82b5107a 0x135e2538a6309ad 0x8bc1188247161e 0x27e64c7807501aa) (w 0x2be625782f510f9 0x121c36185a90f9d 0x91c36284d708fe 0x27e402c822b0116))))) (q (q (q (q (w 0xae42f081b502fe 0x1f3e4c7807501aa 0x1b1436488050d81 0x2c415c85dd0bae) (w 0x27e6119807501aa 0x2012587c2fd0e75 0x2c45ecc5dd0bae 0x1d8a611c233183b)) (q (w 0x1cb41c882d914ae 0x178c2eb8c230cce 0x19ba52bc98f0162 0x1cd43c48749136a) (w 0x1d42f185e114ae 0x1d9a4dac031003e 0x19ac39882d916b2 0x27e4013802d136a))) (q (q (w 0x263c06a80b1032e 0x26d60da81b90f9e 0x1dc43be864b0ec1 0x26d460486890eee) (w 0x1d406a8233013a 0x1f3e49587cf131e 0x25fa4dac97f0cdd 0x268a4fcc1010162)) (q (w 0x2e924d1c5e30bba 0x30743644a578bba 0x1b0406a86c500ea 0x26dc15c87cf02ca) (w 0x2fd40ac49b7931e 0x1e2c258879e96b3 0x22c5348ae0983b 0x30a616d898e9847)))) (q (q (q (w 0x17843988a590e89 0x2ea45d94a598bc6 0x178c2f08a5917b2 0x2d6c05882b904c2) (w 0x1d44c782330062 0x89407e801f01aa 0x29663e789b71852 0x2d6c52c8ad50e59)) (q (w 0x59407c80c1019a 0x26dc3e78c29044a 0x1cd41c6876a94b3 0x68c16c4ad58f2e) (w 0xe3c33580270096 0x1ddc39881590ece 0x2c45ec8ba9870a 0x2d6c56a82410466))) (q (q (w 0x1f3c16d822502be 0x1d44c789b714b2 0xe343b14ad581aa 0x2d6c56a8ba90e5a) (w 0x296416d8241044a 0x57c4c780d5136e 0x2c6a4dbc7cf02ca 0xe443948045808a)) (q (w 0x17743d787630cc6 0x5940ad80750bc2 0x26dc4c781330f9e 0x12c40224a59870a) (w 0xe341cd866f0cba 0x17842ee8a590f8a 0x5940ad807501aa 0x26dc4c781330f9e))))))) (q (q (q (q (q (q (w 0x3346024045870a 0x1f8e045885d0fc6 0x19ac23e802d1636 0x3541c280450ece) (w 0x263c09987cf02ca 0x11ec3b34045936e 0x4042eb80b101aa 0x296602285e3136e)) (q (w 0x1f3c0b2802d0fc5 0x22c07f80cd10b2 0x2eac39d47e3805a 0x17743d787630e52) (w 0x175c5c5847b0bc2 0x56c03a80b10bc6 0x26dc08087cf02ca 0x1163f18a59008a))) (q (q (w 0x238416a82a11669 0x21660808bfc8fc7 0x195452cc7e50ce9 0x216434b8139026e) (w 0x1af415c80b10bc6 0x1b140af87e30d96 0x1143e789b701aa 0x1654119898f0572)) (q (w 0x1b1436486c10962 0x175c3e78165008a 0x35405882b90bba 0x18f4260404580ea) (w 0x3560de834a80eb 0x8a231ec12d1645 0x6f45b447cf83ea 0x2fd441e47e3808a)))) (q (q (q (w 0x1140e981cd167a 0x2f643824859856a 0x2c4130808b06aa 0x1c3404e8233107a) (w 0x73459e8245056a 0x216415a804503a6 0x2d621aac2b50cb2 0x195433281d10396)) (q (w 0x216615c804503ae 0x2164168808b01f9 0x75c32a865d005a 0xae41cd838d06aa) (w 0xb445ac4355808a 0x20cc3b0808b01fa 0xe4437f81cb03a2 0xd5402282b50cc6))) (q (q (w 0x21640eb86fe90b3 0x21661aa8045056a 0x263e33183910e51 0x1af24dbc2410451) (w 0xd5615c835510b2 0xbd404783ed0d71 0xae42f185dd0702 0x8aa42cc0770162)) (q (w 0x21640d78ad583ea 0x7440e58b350482 0x216641e82b9008a 0x56c1098b7b1119) (w 0x2424285822f045a 0x7440e58b350482 0x223641e82b9008a 0x2c8e42c838105ea))))) (q (q (q (q (w 0x216459181af0f9d 0x7440e58b350482 0x1f3e41e82b9008a 0xbd417e887d0d81) (w 0x1b0417e888c90b3 0x72c59a82411212 0x20f415c804503a2 0x26b45808858911b)) (q (w 0x6f42f085d7111a 0x216615c804506aa 0x2c42f1808914b1 0xae402281d70caa) (w 0x1684364488d907a 0x84c28c84af0962 0x175c484822d0d82 0x9041aa81bd0bc2))) (q (q (w 0x1140e881cb166a 0x121a4d6c83d0572 0x22344d64a5983ee 0x1af415c88590d72) (w 0x1f3e15c87cf0d6e 0x59426b8a590455 0xae40e58b350482 0x20f402281d10a16)) (q (w 0x21644a786c090b3 0xd540de85e10bae 0x216615c86c9008a 0x27c35e888d0845) (w 0x2eec2b48a39064a 0x6bc0b281ab1726 0xf4c16b822d0456 0x90428588590f9e)))) (q (q (q (w 0x1140e881cb166a 0x16821e9c83d0572 0x21641e982131602 0xd540de85e10bae) (w 0x7440e58b350482 0xf4e41e82b9008a 0x1f3e3c384b10f35 0x1c123f1c3550fc5)) (q (w 0x56242cc77112ba 0x904125888d8efa 0x1be24aec1730396 0x289425649ad9782) (w 0x2c44bf8bbc944b 0xb437c81cd0cb2 0x91459e82611626 0x40415a804502e6))) (q (q (w 0x193252cc3d31696 0x30447a4b0186aa 0x29640d780ff01fa 0x91459e81cd0116) (w 0xad40b9895d0e1a 0x29a247ac3d3008a 0x22c42e8a598116 0xad41e986f914d3)) (q (w 0xf4c0488c1e9647 0x1bec580870696b7 0x1264591836516b6 0x24aa580c2b50dfa) (w 0x2c043828b2382ca 0x33446b4b01856a 0x114580892b035e 0x2d62580c8f507a6)))))) (q (q (q (q (w 0x22cc5ac4b5b8efa 0xf4c0e888f516b6 0x23d60228b010396 0x562580c4850a8d) (w 0x5942538b598922 0x1f8c25784b110b2 0x7440e588f5056a 0x296407f4b5b808a)) (q (w 0xf4c5ad822f035e 0x9045fa4b5b808a 0x1c125adc3d316b6 0x17842eb8909129e) (w 0xd5402281bd056a 0x1c121aac8f516b6 0x83c258823102ca 0x2740b9825f0fc6))) (q (q (w 0x11415a8b5b06aa 0x135a1aac8f50b02 0x152c3a547e3890e 0xd524a7c74711eb) (w 0x24aa1aac3d30116 0x72c0e88777180e 0x8c21e9c16503b2 0x2d6e495820f0116)) (q (w 0x1c240ea81cf167a 0xf4c15a804506aa 0xf4e1aa804502ca 0x2da629183611415) (w 0x303c5d4c0310459 0x1be404581f5019a 0x7540e78b3d07a6 0xad402283550e12)))) (w 0x8645804bab9822 0x2a8a580c1f51432 0x5d9c0b10bba 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760032774),(12,95),(24,118209916428351),(34,11811676219),(50,255922915839881866282870239558241706287130),(58,2434149150677748454006948261855266),(78,12416393279),(88,5973205051),(106,797205861105492048),(107,9135411188751258165245873797788206449078548275226),(108,1121530463741477014),(118,2393596707545812392726497765933087),(120,1134975281925840971),(123,720663362091008142),(136,86871082803233),(161,161632974340135),(165,14905419600110310195234),(174,13429788193594314162220),(187,9187347845151808798750),(190,70124486732194071539032209),(198,1393954484703992034737852033073080888092729378),(199,38689205319406831364472861),(228,277328793864097631546246447120),(247,247613398103517356857292652595),(248,168232929886259),(260,36574175444404033942659089),(261,1427416492866919709398011996156749585058431042),(306,616564567499800561001035423831),(307,19608445687311080091873486726591234107),(326,4612230989720588820512),(334,3833838456956729888331728681664542),(343,12416532649),(345,968389382431367318),(352,1427417853996285946437898680736810225338122274),(356,6530723898583639588896),(357,1040456871201710257),(370,14794739153262386675778),(384,247614002861602096447494873094),(385,12027736550504451858438),(401,15637749902),(406,119308287082633),(412,12175256455500821782538),(414,623994927929431605231568240794),(421,563012083009585200),(423,1026937277300433096),(426,7583817787),(438,1089954680358510679),(465,5111783787408652626005325860470984),(470,7933045822529712865423),(474,34458075595187426402336840),(485,123314123368387317909225538),(487,4722803379867624931353),(489,127004263833659),(527,1121521666105114777),(551,1026942225773822109),(553,1139536064882999453),(554,4722929499351238410332),(556,138553297944732),(557,38689795628729638756548625),(562,517964540790104138),(566,4353827965996116467737),(570,319417849944453044246726025241),(574,1080977166776803345),(577,194620672491619),(578,1884387),(579,1982691),(580,136355079839911),(604,2454431560583041301546289728946210),(607,14462751814677760114728),(608,13282196222757367775272),(616,1117024664621465768),(617,1080992019110232232),(618,1117020816129196200),(619,9150666051479267508390),(628,2535600817311215543840439949131810),(630,2515288693821595292415957181939756),(631,8523422700980246069390),(636,138554573168844),(637,138554573168812),(638,138554371711148),(649,563013731606028348),(683,13724918087124272185396),(684,13724936101522781667380),(685,13724936103172250435636),(694,1117027414004367540),(695,1135041812513849524),(696,1135043461982617785),(703,15053083661530871677014),(708,3914901230891703697420953219432528),(722,4612208489314705178653),(742,134706416558269),(746,9335151509361906786461),(749,9187577559522083479729),(751,118208238706842),(761,4888575734110755161662079082168345),(765,1751936541212622854),(766,1035945575932575886),(767,1823994135250550790),(768,14315123789751604543522),(769,15089887040847405711394),(770,3186967),(771,9335174029561080512725),(772,14647165183078376472610),(773,14794739135668052885538),(774,14499591248083033849922),(775,3187043),(776,102815075917977),(777,3186983),(778,1103507267192979656),(779,4206308037359240052776),(780,3350835),(782,562985691509096496),(783,34760676084064395415216207),(784,3187015),(785,14647165200672710262850),(786,14942313105852063088706),(787,508960089509019662),(788,15052993570294320398402),(789,414381198463688735),(790,8596714223584733315110),(792,9298248997517256466510),(794,4722803380417313628177),(795,563003285842886688),(798,869295895300268189),(801,517964540790104090),(802,4243174525351855054870),(804,37783285790007848595865631),(805,4464621029226963206169),(806,3948067152569081397327),(807,623996742093014362358575358152),(856,138553096110173),(976,508960089509019718),(977,126457662546031),(978,531485236149411907),(979,531485236149411875),(980,125359158403281),(981,119860660609166),(982,544997684231815238),(983,1117019159009239136),(984,1117019161626460249),(985,69518842983037269615321177),(986,1117024659184681049),(987,1040455773166624934),(988,837722313356206107),(989,3894616354474917058301381539651648),(990,1026940026482163865),(991,120410952958111),(992,4722803380417380745247),(993,977334450822586399),(994,8855473062466563088465),(995,4722897969754994884670),(996,6161744005855139651682),(997,55617155274648418786271330),(998,10066796595),(999,9150675058121249792105),(1000,7342335626572483805222),(1001,8412692695292820635790),(1002,1026937277300465809),(1003,7342335617775384059986),(1004,7711315536895518900256),(1005,8855419025868775497821),(1006,8855139778499468304443),(1007,114363101986887),(1008,596758432052740996849124180024),(1009,9150675063626660118694),(1010,4169401061505165893649),(1011,136354878636151),(1012,131956831281259),(1013,1035946125889749142),(1014,87421577068602),(1015,941365585442832528),(1016,5030631862444568712879144415256624),(1017,20106865620908193778685512627303874592),(1018,14698152095),(1019,118208171557006),(1020,623996742093014362358575366344),(1021,4722897966456460001342),(1022,563016481123033141),(1023,132506722082992),(1024,118211527385238),(1025,36574359983911165934223398),(1026,38690090871220856651710520),(1027,4612231016111619637304),(1028,8892366596800853450951),(1029,38690238206454625577926688),(1030,1121528814205984944),(1031,15571149026),(1032,8338793078423387160640),(1033,87971601793177),(1034,113810192195738),(1035,4722659249834732945440),(1036,1085473625417785504),(1037,105563720523806),(1038,4722803382616404000799),(1039,105565599572026),(1040,16913006721),(1041,119859653386330),(1042,86322065391674),(1043,2028448957264014187371642338213922),(1044,1040449725382910154),(1045,15503589546),(1046,58033162122360220509536287),(1047,37783396411906800039993369),(1048,3948026620722459328591),(1049,87420771762254),(1050,41210733140491665397779388095615729720),(1051,14430150809),(1052,981898531844964494),(1053,1135043459901522039),(1054,105563719983163),(1055,139101174341792),(1056,15503605910),(1057,136353804116064),(1058,125357279051953),(1059,1135013221050491004),(1060,113811266027679),(1061,963869287847886934),(1062,14315123807345938333762),(1063,1135006073687965820),(1064,7121253952754528780384),(1065,1117010367815278650),(1066,1117010365936230430),(1067,1080977170870689822),(1068,1035929630999887936),(1069,120411020517526),(1070,113810125045910),(1071,1117025761380720704),(1072,1089988770453708864),(1073,132504104698040),(1074,1035948325248549014),(1075,1085489020191482032),(1076,1139547611231748312),(1077,9187528005075795230806),(1078,16913465473),(1079,16644964481),(1080,842259997576028190),(1081,16644571265),(1082,1085473625686253728),(1083,1139543209829310624),(1084,4353868498943659786262),(1085,131951999442974),(1086,15571148998),(1087,15503540366),(1088,1035941174596984862),(1089,8929260079443331440723),(1090,113260301770782),(1091,5111553496102716421637924280819741),(1092,8929061886975671803965),(1093,864793938631483456),(1094,1116991675178483832),(1095,4722659247634971361311),(1096,1035945575864721494),(1097,15369437304),(1098,1089957978155278366),(1099,63228831621216),(1100,1067478468093370536),(1101,125908511481958),(1102,981870487116439579),(1103,72846340956984881857487024),(1104,132506722082989),(1105,9334975834338937225364),(1106,118761685950614),(1107,8892371093803075444872),(1108,74962293209726508034556072),(1109,16107036775),(1110,12953395342),(1111,133055269232743),(1112,8486340030308973068315),(1113,16711983288),(1114,12550865046),(1115,12550865049),(1116,132505715417264),(1117,1080978823158759568),(1118,8855414550312466382990),(1119,5111781311525548190147216807280665),(1120,563003285842771994),(1121,4612095891077683453978),(1122,38690238458686994794610744),(1123,510087514815253455220433485841),(1124,4611978786491785805853),(1125,38690090871222504845148185),(1126,4612194985665601749034),(1127,4722929496602325114972),(1128,113808983597127),(1129,138554371571884),(1130,4722929492202868924445),(1131,10671571086),(1132,8596759265629327753272),(1133,9298275992726473170974),(1134,6161744005855072501830),(1135,8597218683924583366798),(1136,139101174431917),(1137,4722929499351238279228),(1138,4722929494952654897212),(1139,35667554925223303713710118),(1140,41377110001477604666076760561070604320),(1141,6530723898583773806624),(1142,5111763965556690314089785361506460),(1143,76171218835662161023672476),(1144,517972787932479526),(1145,1085492868750647503),(1146,9298122849998177460310),(1147,4722929496601989488669),(1148,13892837530),(1149,4612194960923368357905),(1150,38688024583653332080656413),(1151,1135039611141693582),(1152,9150566928848098377817),(1153,128107534688406),(1154,1117027414004408500),(1155,869292045465681950),(1156,15503655062),(1157,12684992654),(1158,11409891470),(1159,950324400279535666),(1160,106115489988777),(1161,1085497268072218825),(1162,4169401060405654323217),(1163,118207567044679),(1164,118761685672086),(1165,981902930159935638),(1166,8596759265629327523896),(1167,436899197540114461),(1168,120409408667706),(1169,12349390999),(1170,120410416078998),(1171,37783396492999085888364600),(1172,1026942225639629000),(1173,1507494),(1174,5030577379783549371770502243631136),(1175,1135044011469701289),(1176,74962293209726508034818248),(1177,4612231018861204095058),(1178,623979812703816714571781652544),(1179,10066747431),(1180,9150449853405299318936),(1181,76171514204269013838266580),(1182,316950433453563861359129321528),(1183,1121528813870399654),(1184,38690090848701209583083568),(1185,75264635363109006095352008),(1186,1085473625619144864),(1187,14697627706),(1188,563012083009781840),(1189,4243246592293017018410),(1190,106115020226720),(1191,9298249001915302977622),(1192,4722929492202801815581),(1193,4612194984015260295197),(1194,14832845003),(1195,138551351058529),(1196,119311374598343),(1197,136905573990569),(1198,106115288670328),(1199,12349513878),(1200,128108541427911),(1201,4612095881731566354463),(1202,4722911481653858385982),(1203,4612217503663067480126),(1204,4464404833902378024992),(1205,959381633421082768),(1206,126458401571015),(1207,109412682498185),(1208,1121528813870252208),(1209,869298094524833945),(1210,3468402267055859392543),(1211,508966138433773641),(1212,9298244508218461757648),(1213,4058765635258407313450),(1214,8892375597952793968813),(1215,3579064710501799034897),(1216,562985691509030944),(1217,1040449725517127830),(1218,4169401061505165950993),(1219,4722911478904609554494),(1220,716156463458951310),(1221,517963990832963654),(1222,1117025211424047277),(1223,927820695659610193),(1224,33249039131134402605752334),(1225,33249039131134402605867025),(1226,9150634525731381903510),(1227,623987672012961320921486524448),(1228,132506655146153),(1229,38689205319405182030258208),(1230,38690090776634818377809945),(1231,38690238350587407987572768),(1232,4353954082181329248306),(1233,3800425643785434161174),(1234,38690238350587407785787421),(1235,3578961118364319547417),(1236,508960090381475872),(1237,9187577559523492823249),(1238,510089328572931279883032059930),(1239,36574359983911165934452806),(1240,3948026620172099510298),(1241,136905573990553),(1242,614061785242710218238216101920),(1243,869294245831557270),(1244,128106058031264),(1245,8486475169637500305608),(1246,8486466158589753508040),(1247,8006463442074871758880),(1248,4464548966684519170080),(1249,3468402267056396263455),(1250,4243215057748501389391),(1251,563003285842837578),(1252,2515308503280075497729613917339700),(1253,38689795628729639025442895),(1254,14161477810),(1255,1121523315976634537),(1256,127558852821161),(1257,136904701657257),(1258,8560329705974331457736),(1259,1121530463808970968),(1260,32342344752912631104413710),(1261,136902151028886),(1262,38690238350587407987507232),(1263,1080992019110232231),(1264,5111783787408652626005323712725159),(1265,9150553451042149302470),(1266,8486488679886492393677),(1267,544999334170386520),(1268,4058644027621698166801),(1269,35667259750294327170621519),(1270,38690238422653798990872653),(1271,38689205319407381657427999),(1272,8154037394664548073504),(1273,594267438372170602137740836889),(1274,65289927304959721206308938),(1275,1121528814205984976),(1276,5940288484333268197393),(1277,136905573990593),(1278,3579091739248066830368),(1279,626472622171585122908373622984),(1280,4722929486155488100384),(1281,1117025214578606253),(1282,436899747497394202),(1283,4722897966455855898686),(1284,981899081869263046),(1285,1135039612819472588),(1286,4464548950739855573017),(1287,9187573055923462799573),(1288,869289846577012881),(1289,4722929492202801864733),(1290,596758433233301061579059953696),(1291,38690090871222504912330777),(1292,16308961439),(1293,623979812408632776197363204138),(1294,76171514199764864455123152),(1295,36574359898330127220809750),(1296,4353954082181329248338),(1297,106113609998385),(1298,1040455773099507878),(1299,69521278372141998269890760),(1300,531486884946894910),(1301,316949224417041257690812653593),(1302,1103446787610132562),(1303,4612231017211802476632),(1304,4243246592293017018442),(1305,4722929496602325114940),(1306,3948026620171965292614),(1307,6825858292964244324381),(1308,136904768684225),(1309,562999986703556637),(1310,106115489833113),(1311,990895282853224588),(1312,118211594076231),(1313,7383104138712932523469848743329835),(1314,3579091739248066830365),(1315,1139547061341700269),(1316,14497276102),(1317,1085494518957662409),(1318,1121523315976626377),(1319,132506990485680),(1320,4169459615996366561297),(1321,9150670557827808231591),(1322,118761685827737),(1323,31133418919791602168225814),(1324,12349333659),(1325,495454789460271181),(1326,38689205188786497910145055),(1327,4612231017211802509404),(1328,7969822200590522040456),(1329,127008761258150),(1330,508960090113040416),(1331,6825871803763126665248),(1332,13893042335),(1333,1085495067505197165),(1334,38690238458672699398389817),(1335,74962256289192568494178360),(1336,1135039612752363721),(1337,33249408066022474269712398),(1338,38690238350587407248916509),(1339,1085473625417711761),(1340,136902151209136),(1341,1121523315238314134),(1342,837755298839748666),(1343,9187564044325960188108),(1344,1121521666105204940),(1345,1121523315976560841),(1346,8560329705974532849870),(1347,623997044361412295409798979800),(1348,9298280542513911234761),(1349,1121523315305537689),(1350,139104932921525),(1351,12550717590),(1352,139104932790453),(1353,105563720646689),(1354,136905372663977),(1355,508966138500882511),(1356,132506990280785),(1357,136905506881717),(1358,8892393620597372199057),(1359,869297544769175725),(1360,4612194985665668907088),(1361,4353949565386287145030),(1362,8486479672687237652682),(1363,133056410730662),(1364,35667554925223303713710150),(1365,38689795628729639024959505),(1366,118761685901513),(1367,127008023134415),(1368,7859258829188887683222),(1369,123616834470152191827386402),(1370,1094500067938238664),(1371,7342335626572550955106),(1372,297140974714950986839901093940),(1373,14497276114),(1374,16309223639),(1375,436899197137412125),(1376,9187564043225576104141),(1377,76171514199763214113824972),(1378,1085495067505270953),(1379,8523377664984039940300),(1380,8043748804420351656137),(1381,1067459226371465376),(1382,1135039612819472587),(1383,101167016435865),(1384,1135040712935071945),(1385,806209212203679826),(1386,12349513894),(1387,66499000698578623949652111),(1388,127008090284239),(1389,127008023109787),(1390,1089968424253653008),(1391,74961887282221611609735230),(1392,10738720922),(1393,58337349238422802915295372),(1394,136903627759817),(1395,119861331747017),(1396,1139547609419415733),(1397,103916332515494),(1398,4243165518152532975645),(1399,563013731270271005),(1400,72846340947973834312122568),(1401,1135041812513890484),(1402,76171514204269013099806900),(1403,1121523863249158325),(1404,15503007815),(1405,87971601784974),(1406,837768498281513018),(1407,37783396492990287110930457),(1408,1094501167382569119),(1409,4612122917624928018464),(1410,4722659249284574347289),(1411,38690090632494337507975193),(1412,76171255850760693729411226),(1413,4095614081911188873233),(1414,132502560841870),(1415,963826951549214791),(1416,7084252339176946802713),(1417,12483608718),(1418,102266393952422),(1419,16979951787),(1420,132502292406414),(1421,114363102445727),(1422,4243188036700694306842),(1423,869291496448458905),(1424,106115020071065),(1425,1892536),(1426,113811265994897),(1427,127005405561001),(1428,1085497266528559277),(1429,66498447071048940483936400),(1430,3948026620722459303962),(1431,9298248963432396005392),(1432,5829873742162616893457),(1433,102815008735374),(1434,810742502202261534),(1435,463037331616534055200655458334),(1436,544999333566079032),(1437,7084391996402309595200),(1438,864790096045736000),(1439,139101106339898),(1440,87971601817750),(1441,8412584595706281853082),(1442,1135039612819210412),(1443,8043645166094993940544),(1444,34760676079558595959185450),(1445,11141382303),(1446,38689205319407381053177873),(1447,4243188036150669582362),(1448,1507497),(1449,133603548201018),(1450,127008760971335),(1451,4464621025928226742289),(1452,124806650757288),(1453,12148064415),(1454,544999332492337208),(1455,32342566113845914739662862),(1456,801734752587694230),(1457,118208238706845),(1458,1094501167718318230),(1459,118210050654367),(1460,1135039612819472525),(1461,316950433158321369041252646929),(1462,3579078226248483471389),(1463,1121502421899878560),(1464,4612208498113751015484),(1465,133056478109862),(1466,127558852501670),(1467,1085466478122352670),(1468,752188006639427614),(1469,9187577558973266985127),(1470,101167016583339),(1471,12483764393),(1472,8892141388778314014750),(1473,65289410570967669760229521),(1474,1139516821147680944),(1475,47757292772742109233397790),(1476,1139547609419653289),(1477,1035946125620928575),(1478,9335174027362191507637),(1479,35667259745787428739751998),(1480,8892357580805304320145),(1481,1121530463741477031),(1482,4243246590093725286470),(1483,1035946675981107400),(1484,131957033476281),(1485,8043492053604476100638),(1486,12550865055),(1487,563013732679901244),(1488,1121502422638133421),(1489,136902151127206),(1490,35667112144808293027143702),(1491,9150422813659485626426),(1492,968371787091066943),(1493,7084265874715780309051),(1494,12953395360),(1495,117657945710681),(1496,136349643120727),(1497,4243161012352741531707),(1498,563016481593065532),(1499,864740062561566745),(1500,136353804386393),(1503,118761685713055),(1504,3948013104425213616154),(1505,7896134288640320413774),(1506,134702523916454),(1507,5111781311525548284751399438925854),(1508,118761685475478),(1509,9150670553427144474797),(1510,4611965274043233591325),(1511,8597218685024632193230),(1512,563012083009683516),(1513,83569997979735),(1514,517963990832963606),(1515,4612231017211601076286),(1517,414381199336292426),(1518,4722803382617142591520),(1519,481939042305957930),(1520,4612122919273658318877),(1521,4243188036150669828125),(1522,8892267496166426804392),(1523,133603548414016),(1524,4612122915973982584861),(1525,102266393952425),(1526,139101174407344),(1527,9335079428126758240424),(1528,9335079428127429361836),(1529,10738720925),(1531,15906324651),(1532,65893541236683935987580992),(1533,1067466923623973023),(1535,130304611582118),(1536,76171477288263418171981992),(1537,106115490029744),(1538,8486484176286797848718),(1540,125357279092908),(1541,16308813983),(1542,510089328868133233207326466112),(1543,8486484176286797521038),(1544,7084265881317145043003),(1545,396364600662548502),(1546,8523413690482456576143),(1547,8412584589108205387926),(1548,1085473624880947342),(1549,72846303959885353088893071),(1550,9298276032309361516649),(1551,1035946125621133462),(1552,8486470661086647599167),(1553,12349341855),(1554,16175112368),(1555,9298194954321929101383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ecc385805f1601 0x33437d86fd05fa 0x2cf41e987051842 0xd5438481d5039e) (w 0xd9460882b5008a 0x17745d587bb1756 0xf4c38280b10bc6 0x6bc5ad47bb856a)) (q (w 0x7540e78b3d0f76 0xad402283550e12 0x1eee21f870e856b 0x1ddc422824114d1) (w 0xad4022835503b2 0x3ec4fc87669603 0x2c0439881d70cd6 0xd5402282b503b2))) (q (q (w 0x5640fa89b693f3 0x72c4fc81af0116 0xad40ec877703a2 0x2a8a4dbc355008a) (w 0x1d143ab879505fa 0x17745c580cd1432 0x1cc41e987850162 0x26dc42282411602)) (q (w 0x1141aa81d90eee 0x241c41e40b1856a 0xae402283550162 0x16c445f86bc808b) (w 0x27412586750b5a 0x2c602286b30466 0x2d7215ac1711689 0xf5c1fb42b98822)))) (q (q (q (w 0xf4e19a84de86ab 0x6d241ec02f0371 0x2e1415ac275056a 0x76454f8291166a) (w 0x11435980b110c6 0xa4415a8158917f 0x30945a18293052e 0x57c57e429783b2)) (q (w 0xb3414f82a30456 0x2ffc3f042b5808a 0x218c3798233044a 0x17742eb82b514f2) (w 0x1b8c202805903b2 0x1140408679011e 0x1baa15ac057052e 0x6e4370816514ae))) (q (q (w 0x1f86022803d074a 0x2f945f482a10de9 0x1140af822510c6 0x1f842948bff03b2) (w 0x101415a8699027a 0x1b8c08081d90dce 0x15c04782970cf2 0xa5e022808100ee)) (q (w 0xb64604824b1319 0xad60ec8c2505b6 0x178c2eb8a750dcd 0x241e2018be88fc3) (w 0x4f214bc2970569 0xac024498d874a 0x26de015813c8093 0x27e60ec829117c9))))) (q (q (q (q (w 0x122417385b31411 0x7644fc8a7909aa 0x305a4fcc16502be 0x27e40174a579742) (w 0x31c4c649f98a36 0x218c5a1809d005e 0x294c4fc852b056a 0x309414b815f14ae)) (q (w 0x27e60ec81b5036e 0x29d6149829102b1 0x1cec3b486430e99 0x240c3588bb908ee) (w 0x14ac3fc85b10b66 0x4e401e84f309ea 0x27e404e8c090166 0x294c53a88631686))) (q (q (w 0x6dc0af816514ae 0x30942f185d7036a 0xa5c15a810103b2 0x29d40af82288ff3) (w 0x614604886304de 0xa5c0ec8c250ff2 0x7646128c1684df 0x1f823fcc15f052e)) (q (w 0x1bd434c8385008a 0x54c47082a317ca 0x76402288630ff2 0x57c13782b50202) (w 0x2e9c03c8c128fc3 0x1fe6022867905fa 0x1bac3fc89950dc5 0xf409e47f9808a)))) (q (q (q (w 0x11437087f90a56 0x195a3fcc09d136e 0x231e2088045118e 0x1bc42a38ad11569) (w 0x164c37a85490a96 0x4e43738411118e 0x1bcc27a84850ff2 0x19e460c8a471406)) (q (w 0x274604824b0442 0x57c0b287e10466 0x309402285dd0bae 0x22fc15a810103b2) (w 0x280a137c26f052e 0x30946048c1b0336 0x6e40da822f03b2 0x9bc11747e183b2))) (q (q (w 0xf401747f9852e 0x1fe4604819b0a52 0xa5c15a8c250fc2 0x76413781b9036a) (w 0x9be14b826f13b6 0x244214bc0b71639 0x22411641e583ca 0x1f8648e852a856b)) (q (w 0x190a3fcc4071345 0xd2a321c0b7088e 0x124460448bf8722 0x1de42a58780918f) (w 0x24760ac89118efa 0x135a4dbc4b111cd 0x7cc0ac49db82ca 0x295e0e58a9e93f3)))))) (q (q (q (q (q (w 0x1e521ebc3d70add 0x1d6a54fc7990a96 0xb52551c6af088e 0x17744d04ab58356) (w 0x178c2ee83ee95a3 0xf7e1ef83a29603 0x2aaa58ec43f17a1 0x2f42555c5e30bae)) (q (w 0x7cc13d4b43851e 0x31c13d4b5b8532 0x8aa5d5c295170b 0x1afc59a89f9048a) (w 0x2eee02b827a9767 0x6d40ce81fb151e 0x7ec1154bbd830a 0x1142d886b297b3))) (q (q (w 0x1ae44388a1e97cb 0x1774547808f00ee 0x1acc04e86750bc6 0x236a50fc6c9008a) (w 0x17742eb85930b5a 0x1b2411980450d66 0x57c59a824517eb 0x2ff602286b3030a)) (q (w 0x2ff41fe87d107f1 0x59411286c1112a 0x14bc2f085dd02b6 0x2eca5feca1f0fa3) (w 0x1f445fe8bb3849e 0x1f4602286b3030a 0x287c0228bb30d65 0x287e02286b3030a)))) (q (q (q (w 0x914364840717e9 0x61450f815f166a 0x27433a80450d66 0xa723e8c7d10d72) (w 0x175c2d986bb088e 0x114359829b0d2e 0x14942578b36853b 0x1b04361829d0d8a)) (q (w 0x6940da815b02ca 0x85459a8185033a 0x11435985e10bba 0x9ec063801a853b) (w 0x6a4110803706b6 0x2ddc0da8529036e 0x114359818502a6 0x254c06386968037))) (q (q (w 0xa7435a822104f6 0x1aec36180b1030a 0x2ef402286b30b66 0x1acc14e801b0d8a) (w 0x284c34b401b808a 0x6d4110827b018e 0x175c00d84e30342 0xa7405881850d6a)) (q (w 0x11435985b30d76 0x2c62038bd48037 0x175c0b288d9094d 0x237214ec2330bba) (w 0x23c1fc823105ea 0x164c1fe84070d72 0x236c14e86c1112a 0x1b242d886c7090e))))) (q (q (q (q (w 0x6c4fc8b35048a 0x17742eb86bf0b6e 0x8cc02286b30bc2 0x1b1a00dc09d0cea) (w 0x1b2a14ecbe50fa2 0x114359801b0b5a 0x5b414e81b48037 0x169a00dc01b02e6)) (q (w 0x2fa214ec327064a 0x9942d043278232 0x16cc35d85e30b46 0x28b400d80450d66) (w 0x1b1c0b286c1112a 0x23c35c85b110e2 0x17740fd822b045a 0x99600d80450d66))) (q (q (w 0x1dc04780b10d71 0x8b436386bb0cea 0x6c2d885b3116e 0x11435981fb0d92) (w 0x15c116401b84ca 0x2dc2058c1fb04f6 0x30045a242658a96 0x1f46047822c8bc7)) (q (w 0x28e2438c1650455 0x169a46cc4cf15ea 0x242246ec5a115e6 0xb45894a138122) (w 0x121c0b28a25143f 0x9141278b58945b 0x2bbe2a58aee95eb 0x562160c5e70581)))) (q (q (q (w 0x1dd40ac46898d12 0x2dc63958158966f 0x27aa136c04504d9 0x5625bbc5790902) (w 0x2ef62c08bb39126 0x2f9643182a1054a 0x16825f4c9c50dd5 0x2f9443184cf0b8e)) (q (w 0x1b944e286e297cb 0x172c2924bf58dd6 0x3006240875297fb 0x301e39483350e99) (w 0x1b82608c9c50e99 0x1bac37286e3138a 0xcd43154c178de2 0x2f961258be49833))) (q (q (w 0x259260dcc2502b1 0x7642924c218be2 0x1a442f8899c9853 0x19424cec0190ed2) (w 0x3a2615c11d0232 0x1254604401d803a 0x1acc03c86e29813 0x13cc6044c2d8cf2)) (q (w 0x43c3314c099852 0x30843ad4c298216 0x308600c87590e9a 0x562617c76102b1) (w 0x2ff416a4c318ee2 0xa8416b4bfd9812 0x30ce00c85e49813 0xdca5fec1d917f9))))))) (q (q (q (q (q (q (w 0x114135446f88de 0x15c61ed857084d7 0x30d6410856710e5 0x38c06f801308ad) (w 0x30e615b801a986f 0x7c42ab86190c8d 0xec00641f1840a 0x124c2cf403b8652)) (q (w 0x75c16c4205892e 0x18660ee82d88aaf 0x30ee17e850906e1 0x27c249cc1531271) (w 0x112431249f18bf2 0x30fe0938980987b 0x191a4f6c39313d9 0x102410685591566))) (q (q (w 0x83616185950b22 0x156622584490c51 0x30f24cdc40d1335 0xc642c74c3d8896) (w 0x204a18cc40d08f6 0x9c07d4c418182 0x26bc0a1849c81f7 0x50e30086130962)) (q (w 0x11da1a6c34d09d9 0x180c2ac84ed94da 0x180614682c31336 0xb0a276c4ed0585) (w 0x2b3a2c2c5bf0b0a 0x2ec2fd4613813a 0x26be0de89808177 0x1682567c0450bc9)))) (q (q (q (w 0x1141614c438986 0x311e14285ed188b 0x3126406819b1689 0x212a625c4ff1199) (w 0x30ca626c1d5039e 0x31462f68c4f808a 0x1cea629c33509b5 0xa142f6804514ba)) (q (w 0x3de03f80f698ab 0x13662e084d9085d 0x212a62bc2a31095 0xb6416d82a304b2) (w 0x6d262cc1371642 0x72c4254c5b82b6 0x316662c8b2103a2 0x315a62ec5e9189d))) (q (q (w 0x9542d14c57853e 0x17a45b54c5f8ac2 0x31862f48c3296d7 0x27725e6c0451799) (w 0x1ce2231c5eb08c6 0x83c43149dd8b5e 0xca42954c638422 0xcb40534329865e)) (q (w 0x86e10a821b0156 0x1d02196c3cd0ab5 0x13cc42543cd8a0a 0x31960948c408ab7) (w 0x3a2475c04511d5 0x13fc6274c6787ba 0x156e5bf855a98d3 0x1d2a58fc131163d))))) (q (q (q (q (w 0x1145334c6b935e 0x169c1ed897c98db 0x1d144358c43168a 0xd74179486b8e82) (w 0x9a21aec5291172 0x45435c4269808a 0x25f627882f29173 0x14ea637c56511e5)) (q (w 0xd72196c539065a 0x3154371435d87b2 0x1a7c08f88c898ab 0x114506868118ca) (w 0x1d2437182850e76 0x31563a58c550d72 0x2ed252ec5f914b9 0x10fc4ee4c71887e))) (q (q (w 0x1ae408a801909da 0x1142fc82850e92 0x13b63a5873b0dc6 0x3144eec1291025) (w 0x10fc22687390d3e 0x8cc50c84ec98e7 0xa1463844ed98aa 0x180c18c855898eb)) (q (w 0x2ed44c085bd0322 0x4542b982850bf2 0x64367873d0e26 0x1d1c3a486e30e76) (w 0x1ae46398bb48323 0x13b43a3894f0322 0x8f411d82370d02 0xa1439d874918aa)))) (q (q (q (w 0x9b20c8c6e30e96 0x1ce421f80bf09b2 0x17e400c85af0e86 0x1cec371874b050a) (w 0x914127884a846f 0x183431984128633 0x8de11b86b88827 0x14a429584f514fd)) (q (w 0x18ce1d38b9089db 0x17e4636494f89da 0x8cc50c4a7f850a 0xa142fc80450586) (w 0x1d2c39d82370dc6 0x1a041288a189723 0x1cec11b8b91024a 0x31ac37142378322))) (q (q (w 0x21ac4578b8e9723 0x1d0c5c882c30466 0x1cec2fc8019008a 0x644371874b050a) (w 0x17920c8c50b046e 0x12a435c045115e 0x29fc3714b8f8022 0x2c8c435874094ff)) (q (w 0x1cec2fc801914fe 0x1d0c27f82370dc6 0x1bec0c887450e96 0x3de01380f68323) (w 0x8de5bd821313c1 0x1a7c34080f70cbd 0x47c09281270d72 0x64407bc101022a)))))) (q (q (q (q (q (w 0x6e20c8c73b0df6 0x13cc0e7852906f2 0x90c5dc859494ff 0x12b42578a7f1096) (w 0x1c943a08165101e 0x121c5bf85070a0a 0x17e411985a90e86 0x1c962ec87490e76)) (q (w 0x1d0c2828b230e81 0x1144b247258e4a 0x6437185a90e8e 0x1c943a4873b0bf2) (w 0x1c960c886fb0e8a 0x16642ea88fd0d3d 0x31342ad8525149e 0x11411982450632))) (q (q (w 0x21aa2adc5f90dc6 0x2c8c3a085050b52 0x156c2fc86e30e86 0x1cec00c87250e8a) (w 0x1b8a2adc1910df6 0xb1a392c5f911d6 0x1d1a106c5f9041a 0x16a4243486b8ae6)) (q (w 0x2dfc0b284d711d7 0x70413f814294ff 0xb1c1618481038a 0x1d043f384b1041a) (w 0x17e402286cf0e7a 0x29fc27f86e30e92 0x1cec37d82330e86 0x156c28581910b6e)))) (q (q (q (w 0x640228ade8287 0x13fc371873b0bf2 0x1bec0a187431646 0x1c2ff41438ab6) (w 0x144419b849d0936 0xcb413184dd09c2 0x714559814b0c8e 0x120416382c3160a)) (q (w 0x16ac3a388af0e72 0x1cf438987410b52 0x16dc2fc80450d9e 0x1d0c27f86e30b02) (w 0x62412886810466 0xe6c4f8420d8632 0x28942e7802b0cbe 0x16a4243880f0b32))) (q (q (w 0x6e40da8bff032e 0xc6410681650e4a 0xcac2d1420d8466 0x98e546856709a6) (w 0x11ec23b83930795 0x169c0f683fd0c06 0x12d40c485390a6e 0x212c2a484af0966)) (q (w 0x56c0af8b7b093a 0x1b3c39e87131256 0x1d0445787470a16 0x53c13141ed8dc6) (w 0x16a43a3848103da 0x142c39d80190e82 0x1d0c1068b2309fe 0x17e400c855b0286))))) (q (q (q (q (w 0x50e0c886fb0e76 0x169a0c8c17913a1 0x7b612884c90842 0x1bec39d80f70285) (w 0x50e02287c681ef 0x83610882150455 0x1f22101c2030c2d 0x53c10d4319895e)) (q (w 0x315c30c884a8437 0xcb607b8241048e 0xb5c16d81e318ad 0x1e0a196c0f7065a) (w 0x1cca1e5c7e91156 0x1e6a210c78f0a0e 0x1d6a288c5770af6 0x1d6a2adc79f087e))) (q (q (w 0x1e222ffc79f0c6e 0x1dc5ea46178ff6 0xbf447887908c8f 0xb7417083ee8d9f) (w 0x13fc2728a508e4b 0xf94216473d8736 0x67440643e588ee 0x100443c47c9834a)) (q (w 0x13fc3ab42f785ee 0x141c27f87308ff7 0x27c6197800c90f3 0x11f432e838d0cd5) (w 0xe6c201879688fb 0x2aaa528c47908ee 0x17a43b34a7f889a 0x133c0f3852a9557)))) (q (q (q (w 0x7340db4adf874a 0x18dc3414b91830a 0x57c0dc4c4d8d2a 0x13cc2944c5583a6) (w 0xf961f285e498af 0x26fa635c77902b1 0x1b3c3c44c6d8872 0xb0c59e46cf8f36)) (q (w 0x2f7621f8bdc98e7 0x1d5a63bc33508dd 0x198263cc799087e 0x1b2a63dc671087e) (w 0x2dc3ab4b9b9736 0x17ec31f4c7d8d56 0x1cec2fc86fa8c7f 0xf9605f83e498ff))) (q (q (w 0x163a640c1631255 0x169a641c48f0916 0x7845c74c858986 0x39600880e4971f) (w 0x2032643c009008d 0xe945c74c898336 0x322e00980e0971f 0x392646c5650b45)) (q (w 0x5c449540e58556 0x90c0fb82b4991f 0xb7416f846e9923 0x47c09386529927) (w 0x14444358748992b 0xa6c14c8b348a23 0x1cbc272873090d7 0x326622089a8992f)))))))) (q (q (q (q (q (q (q (w 0x22bc3a0857b0f0d 0x1b4438a8826915f 0x10fc3aa4c9b8e9e 0x68c0704c9d8f26) (w 0x16a445741a3855a 0x15846214c9f901a 0x328e2b085a09943 0x1a6a652cbd50df9)) (q (w 0x110434d4ca78212 0x32ae27889f69953 0x2f605e83370861 0x1cd219bc19502b1) (w 0x27143c146cf8d9e 0x2f943c84cad8e5e 0x194a657c7930f1a 0x2232658c1090226))) (q (q (w 0x1e62150c2a50542 0xad2659c5f50bd6 0x1952530c08914c2 0x1e0a598ccb11662) (w 0x326435d4cb18af2 0x41608286a29933 0x186265ac39d0a51 0x4943844cb78526)) (q (w 0x43c33d4cb98d1e 0x49433a4cbb822a 0xaa459e4cbd822a 0x33063f28756997f) (w 0x330e08781090ce5 0x330c33a81190d2d 0xb540f4813c9987 0x1ddc0ac4cc585ae)))) (q (q (q (w 0x19fc2088734998f 0x332e20886f29993 0x333634081230cbd 0x194a667c66502b1) (w 0x30ae61586730246 0x334634a84110f3d 0x1aba665cccb0cf1 0x11343554cd3889a)) (q (w 0x261463c4cd58f32 0x10143a54c7998f6 0x7a46634cd78d2a 0x334c3cf4cd983ba) (w 0x336e5eb875899a7 0x2dba66ec98d0a51 0x1ed25b7c1e30272 0x11dc23c8cc9071a))) (q (q (w 0x44c091867499bf 0x1954087865099c3 0x91c40c4ce199c2 0x1ce42be87529033) (w 0x1d2c2be878a99c7 0x339e202868a99cb 0x33a63ad85770e71 0x1e5a675cbd718d5)) (q (w 0x1702676c7450aee 0x19264bc737192e 0x15e43854065816a 0x7741694cef8e0a) (w 0xa7c63541dd8272 0x29de09c8a7699e3 0x143e2dd850f0b1d 0xe5c1a483d10415))))) (q (q (q (q (w 0xf6c1fb420b93ce 0xcb609c832c8693 0x7721e8c43f1351 0x118c3c941dd8546) (w 0x4e45084cf38eaa 0x33de5dc899e99eb 0x33e637585750de5 0x33ae4278ceb1119)) (q (w 0x33ee2b985750f0d 0x19b267ec5790f35 0xcf267fc733071e 0x10da19ec4870f6e) (w 0x265429585b506ea 0x5640ef833d0fd6 0x10941ec82f105da 0x1841fd83f7063e))) (q (q (w 0x1e52178c23100ba 0x179219ec79917ae 0xdd623b8cd319f6 0x33f667d8cfd0f11) (w 0x279a680c33d0f2d 0x19bc3e2866b165e 0x340e67e85e48f8b 0x2362682c2471901)) (q (w 0x1e5a46cc247029e 0x34263ca8d078ae6 0x1e54685c5790f09 0x1cb42bc87329a1b) (w 0x344618583f89a1f 0xfdc1fd831f0849 0x1bcc4f986ea863f 0x24141aa856c93e7)))) (q (q (q (w 0x15b62638b4486ab 0x15d44e0820b08ed 0xa8c663420b8962 0xfc44ac4d139642) (w 0x3456669847692b3 0x345e3cb89850cdd 0x24aa4afc08112bd 0x25da68cc8b313c2)) (q (w 0x186c30582e509d6 0x16542a98555047e 0x15d425889ed13ce 0x19ac2728940847f) (w 0x2682172c6710cd2 0x13ae3ca878d153e 0x1b122aac54b1465 0x1a940ac460b97a2))) (q (q (w 0x1f141cd8cd48c37 0x1d2a352c47708f6 0x1a94201874518c2 0xb4a4d0c58119fa) (w 0x1ae2630c295026e 0x5344764cd58af6 0x346e5678afc91db 0x347634784050e89)) (q (w 0x194e329839b0d55 0x1d0a68fcbd10ead 0x15f434f4bd397a6 0x10143714d218d4e) (w 0x26943294d238cf2 0x116c3cc465388f6 0x2614377445b8ce2 0x194c22d4d258cae)))))) (q (q (q (q (q (w 0x27ce4f986789a4f 0x2f5a694c5750f21 0xe143f04d2b808a 0x34b623b847b19a6) (w 0x1bd43788aff0de5 0x21d257fc0450cf2 0x247415c48758546 0x2ea2697c689111a)) (q (w 0x78c66c4ba98122 0xcb619680f699b3 0x30ea698c7711089 0x119c51a446b88d6) (w 0x2f623480bc946b 0x27b2234c5771195 0x11844cd48cb8bd2 0x23de2f588f688c3))) (q (q (w 0x2daa4a0c5ef1281 0x2f9446c499b88ba 0x22a661288a891b3 0xd3203ac48b00e9) (w 0x309444f434d891a 0x12362be89ea8917 0x13b244fc5f10b25 0x5544a744ed82aa)) (q (w 0x117e22f8a50929f 0x1652322c45d0c89 0x11740c749eb8aea 0x117645989e0831f) (w 0x8da2c2c5d10b09 0x22ac17242379166 0x13ae2ba84ea85cb 0x2502230c5f108c1)))) (q (q (q (w 0x119c59648ab8a02 0x250603089cc88cf 0xd724f0c2b714b9 0x7844a7435d984a) (w 0x63e084818e929f 0x25aa2c2c5dd0b09 0x139447b496b85d2 0x331c427891d0c36)) (q (w 0x13ac3c248f7966e 0xe6c3e244eb8f2e 0x24b6022892c8f8b 0x22ee1c088bb0705) (w 0x323a4f6c2411811 0x1d92528c995048e 0x30443944a5d89ca 0x2dae69586e6965b))) (q (q (w 0x22aa604cacf0dcd 0x2b3c3774c1189ca 0x323e5d386e29877 0x34ae37284470d31) (w 0x2eaa699c5111a35 0x2f5c60e4bab83f6 0x91c6994d358b2a 0xa7c151888c9a6f)) (q (w 0xa4c148888c9a73 0xa4c1488c6a9a77 0x34fe14f888c9a7b 0x1db26a0c29f05a5) (w 0x33aa6a1c76917ae 0x1c943894d458482 0x2e9c40286ea8e4b 0x2ebc3d785949a8f))))) (q (q (q (q (w 0x2e43a94baf8fce 0x91c5a84d498d4e 0x1da459687629a97 0x24b43734d4d8e76) (w 0xd2c2a5850e925b 0x26743b687670eca 0x40428881bd0d4a 0x2ee409686b10266)) (q (w 0x34bc617450f8262 0x3cc0fd827a9a9f 0x35126a8c185036e 0x34be1198c2f1a5e) (w 0xcf2496c0451259 0x354449686a5175e 0x300c16a82331a5e 0xf2c6a581010a1e))) (q (q (w 0x4c45dc812d0266 0x143c693876a8a1f 0x4b409881331772 0x72c47b450f8202) (w 0x72c4fc81f30ec2 0x1d9c52f87648d4b 0x2c252fc76d0ed2 0x19ba352c6a516fa)) (q (w 0x117e3b5874908be 0x1b9437182970de1 0x6c35286e70d32 0x297a14bc6b1008a) (w 0x1ac422f82971342 0x75c16883cb0202 0x1de45688770852f 0x1a960f589f91222)))) (q (q (q (w 0x1d9c3b28c110ec5 0x330434149118eda 0x11dc22d863718f6 0x297e5dc81bd1222) (w 0x2ee452f8d170ed5 0x4040eb8297026e 0xac23b8d4c852f 0x1ac40808185036e)) (q (w 0x267469a833c94bf 0x4042888a5f125a 0x1ac45dc82330796 0x1d6c03c8644933b) (w 0x1dac3a486c90d26 0x4f4697899d0f36 0x26761248bb90796 0x2d745978915153d))) (q (q (w 0x247415c8688922b 0x245663c89148573 0x1da43b38a2f0ec5 0x18dc66d4a5f8eda) (w 0xf2c52f891508b6 0x116c2ff876a88b7 0x9245dc899d0272 0xa5c60182d50466)) (q (w 0xa5e6a581010a1e 0x116e02285b31a49 0x143e4fc86a50ee9 0x2ee4488845b0bc9) (w 0x6f41e581010a22 0x75c693445b83ae 0x2a822ffc97305aa 0x197c27284b10736))))))) (q (q (q (q (q (q (w 0x1d2c3a287430e82 0x75c1e585ff0806 0x24422ffc94705aa 0x25cc2ff80451342) (w 0xa5c1e5810108b6 0x116e16a81d7037a 0x334c4c281371761 0x1d243cb866f08be)) (q (w 0xb540eb845b0ed6 0x16cc4f9445b8202 0x1f1419e45ff808a 0xf2c08085ff08f6) (w 0x2bfa19ecbb90466 0xdd412482330b66 0xf2c080833d0272 0x2ce219ec2491772))) (q (q (w 0x1d9c2a58bd70f5e 0xf2c19e876d0ed2 0x4e43e2433d8466 0x1e5c23b847b19a6) (w 0x9245dc833d0ed6 0x276c080829708b6 0x1b9a14bcd4b090e 0x1143778657130a)) (q (w 0x1b8c20186e6867b 0x116e022833d06eb 0x1e8c3c285090e61 0x165469a87ce8bff) (w 0x1bbc60886ea8d4b 0x1bca3d7c6ed0dea 0x1f1c3c447c5959e 0x213c2d289a08f8f)))) (q (q (q (w 0xa4c617861b123a 0x1f3e1e5827d0522 0x1b9c32b8a7f0d31 0x245602286f50dde) (w 0x26843b68b6b0ed1 0x1f3e1e587cf122a 0x247442785a50bc9 0xa441498c2f0c36)) (q (w 0x245613e8511052a 0x1bd437389070d31 0x1794483c0450dc6 0x251e08083cb0a22) (w 0x251c14f82a31a35 0x24561e58511122a 0x1e7c3b58cd30b81 0x1e5c3c884e51a72))) (q (q (w 0x2c8c13e89150f3e 0xa5e14b82cd1a96 0x24744278a33198d 0x9f41488293166e) (w 0x884079827a922b 0x5640cd81b5036e 0x76412088a9184a 0x1f824a3c1e510c6)) (q (w 0x30940ac8b91007a 0x33140ec82330482 0x7942888947027a 0x1daa3f0cbb9052e) (w 0x4045dc87e11a2a 0x25ce12488628fc3 0x5640cd8bab0fc1 0x76412088a9184a))))) (q (q (q (q (w 0xa5c4b981e510c6 0x11457f86e68fc3 0x26866968d42933b 0x1e4c3c58c2711e1) (w 0x26842108891118a 0x1b3c3a448918a22 0x4b4016899d1122 0x1b3e0ad8bb90202)) (q (w 0x14ac1c2847b1a85 0x1b0a448c595095e 0x14143c349a196f2 0x14143c547878f1e) (w 0xf343a14a338f26 0x1e1c4628a32879b 0x1e42448c891118b 0x1b3c13788910c2e))) (q (q (w 0x5640cd81b5036e 0x8cc12088a9184a 0x14443f0886303b2 0x25cc5dc81e50202) (w 0xde45124617852e 0x66c2438529095a 0x6d40dc8c2502b2 0x218c0b281d90482)) (q (w 0x185e14b81e50c2e 0x3094367cb5114e9 0x185c16782cd052e 0x178e2f188a88fc3) (w 0x22463b185090e51 0x297e45481a50bc5 0xb343f088ef059e 0x5623f0c2970c2e)))) (q (q (q (w 0xa7c1518a7f96a2 0x2c8c1678c250fc2 0xa5e14b8617059a 0x297a194c3290019) (w 0xae4617461791de 0x25741e58ceb0fc3 0x74416b82330482 0x24560e889150396)) (q (w 0x22341e582b919d5 0xa4c1198247185e 0x24544a682d905b6 0x245647b8c2e8573) (w 0xb5c52b81d10522 0xae615c824905b6 0x121c5ba89b909ad 0x201c66349b982ca))) (q (q (w 0x72c42c8bb9108e 0x8cc120817312ba 0xa5416b82d9147a 0xa5c15d89b90572) (w 0x34cc2808cc68573 0x74415d824110b2 0x30ac48849b98396 0x46422f47cf8f9e)) (q (w 0x1dac66986af0d26 0x6f44dc82d70f9e 0xb5a3e7c1d703a2 0x12445ac82cb0482) (w 0xb2e0e581d113b6 0x1af2488c45b0bc9 0x4165988663020a 0x24443b58cd308bd)))))) (q (q (q (q (q (w 0x21408285110796 0x92416b82b10436 0x75c0e582cb0f9e 0x1e4466988e4820b) (w 0x3404352876b0f3e 0x267413e85110796 0x9240cb882b1772 0xb6416d82b10466)) (q (w 0x34c2082c105129a 0x331c446891d13ce 0x2ee44dc82d7053e 0xb2c0e581d1020a) (w 0x34c420189e68437 0x344c617888d123a 0x86c51e8c591642 0x4140e881cb0596))) (q (q (w 0x276c2808c308437 0x91c4638d37198e 0x253416c82db0546 0xa5c15c81050436) (w 0x34c46088b36820b 0x74466381bd0437 0x117e0ce82910573 0x306a352c6a51a01)) (q (w 0x1f3e40c81d9129a 0x5540ef8bcb05b1 0x41614b81050f9e 0x7444238653185d) (w 0x179214bc1cb03ae 0x40419e86538796 0x1f9c08285b103ae 0x158c1a748c79772)))) (q (q (q (w 0x151c3d585fd0702 0x16c37082f5090a 0x6bc3fc8c130b5e 0x2e9c0fb822b045a) (w 0x2bf43758679185a 0xd3e02286e90dc6 0x30bc4258403052d 0x263a14bc1cb03a2)) (q (w 0xe6c17a83311176 0x12c428c849f070a 0x1aac03286c48663 0xb922b1c7990dde) (w 0x233c3c142e58662 0x15242b182e50f16 0x16bc10f86b10796 0x6bc04d809f012a))) (q (q (w 0x7dc115822d02b6 0x6f4080845b052e 0x13443f381d705a2 0x4c408285b103a2) (w 0x19204ac8c7026e 0x334c35786c9008a 0x1dac3cf86f3111a 0x231c0988137012a)) (q (w 0x72c0e882d10202 0x8aa032c1050b62 0x1944ed81650a8a 0xb3c08282d103a2) (w 0x1b8c6a386ee80cb 0x17943f380450de6 0x16c416a82330492 0x4141e587e700ca))))) (q (q (q (q (w 0xa8c5a88afc812b 0x1bcc0228907053e 0x4142d88101008a 0x1f9c2f28095059a) (w 0x100c3a540958796 0x334c5e8421f8eda 0x1dac3cf87970f22 0x1bbc46686ec852f)) (q (w 0xb3e02285e10dea 0x33cc015839b0cd1 0x140c27f872f0eca 0x1d9c4cf875685cb) (w 0x21ec5dc82e50f32 0x33dc42142e58202 0xb942f2883b19d2 0x1514118808b059e))) (q (q (w 0x92412389db08fe 0x6e40da8b2302fe 0x19404a81650b5e 0x19608285b10202) (w 0x7440e58c23069d 0x1bcc403823305b6 0x1bac64786ef0dea 0x4142d88065008a)) (q (w 0x91c0cb8afc812b 0x2c8c4a682d9036a 0x11404a82cb02ca 0x25603281050b62) (w 0x1792105c20b0f15 0x86a04ac7e7012a 0x6f40e881cb053e 0x34fa10dc2db05ae)))) (q (q (q (w 0xb6c16b81d10396 0x59457582d8859f 0x9244af42cb8596 0x223410d82b085cb) (w 0x72c1728847198e 0x92416d82d703a2 0x19416583cb012a 0x218a032c1050b62)) (q (w 0x1b8204ac1d90c2e 0xb432b86e713b2 0x9bc37686e50266 0x1f9c2f2801f008a) (w 0x22a40cd81b71596 0x254120824702b2 0x2c5210dc1d9184a 0xb2e5a285e302e2))) (q (q (w 0x21d4096826f0bc9 0x76416587e70436 0x1bb428286ea8437 0x1a9c28286a885cb) (w 0x1d4c28287548663 0x28cc4a88330869f 0x111425c44d1869e 0x10b438b86d30ec6)) (q (w 0x151c1c283af08f6 0x12bc2a485530a56 0x154e3fe85950b26 0x2fc2a9899f0ed5) (w 0x134409689a11772 0x8cc11082e5069e 0x28cc16c88630202 0x138c5ff821b034a))))))))) (q (q (q (q (q (q (q (q (w 0x16bc16581891406 0x1f9c24285b103b2 0x210a10dc10500ca 0x1e7a268c855103a) (w 0x1dac3ad86c908c6 0x39c21c84d10b2a 0x8c45dc806f00ae 0xbc0ff8cdd11e6)) (q (w 0xb64080803d1816 0xe1411981970332 0x14a45918187095e 0x2ffc0da81b90a4a) (w 0x16c40ec8165184a 0x414032821b0b5e 0x25415182ca8437 0x13462d881d910c6))) (q (q (w 0x19410d82491646 0x15543b24065820a 0x4163b487670eda 0xc0210dc8350ed9) (w 0x1e3d6849d000e 0x1da43b3821b0ed5 0x7ec5d4421b99fa 0x7cc0af89148603)) (q (w 0x154e52b822d045e 0xb3410d8d5111ed 0x8cc120824705a2 0x2d9c048812d0aa6) (w 0x143c3e8421b80ca 0x186a168ca5703a2 0x57c4278689105e 0x9f408281fb0456)))) (q (q (q (w 0xa5414b82950522 0x19416882d504fa 0x34ea082c10114ae 0xa440e8884708be) (w 0x41608282d705b6 0x1a246178411100d 0x21644ae8847198e 0x90411982bb0396)) (q (w 0x2eac09e4297848e 0x2922168c18505b2 0xb9c176830f084a 0xac01981a909f2) (w 0x353c0c281b705a2 0x91c120823305b2 0xa4c3f04033852e 0x91c12082330066))) (q (q (w 0xac5518cde8067 0xb442d981b70272 0x223408782d9030a 0x1dac3cf86931a76) (w 0x90412382970066 0x86c032801b020a 0x4160e582b88067 0x33f41e580330bc9)) (q (w 0x26dc3b840338b62 0x2cdc6358cc713f2 0xf2c52b815f111a 0x224117815b03e6) (w 0x92415a81fd19fa 0x211a019c0650066 0x1143d74105820a 0x86e67e86528353))))) (q (q (q (q (w 0x6a601981bd0352 0x16d431784270671 0x6040c184b50c12 0x312c28a84db072a) (w 0x13941a588bf0402 0x1e44446866f0902 0x1e7c3cb87890de6 0x6a43cd86db0ef6)) (q (w 0x6f40e881d70396 0x1bb20d4c0330796 0x11437886ef04ca 0x184520849e852f) (w 0xae6495815b044e 0xf2c13e82970bc9 0xae43e5429799fa 0x1e4c3c58c1d0902))) (q (q (w 0x33f41e5879d0f32 0x12d425988268573 0x604495815b093a 0x13742a8854f14b6) (w 0x139424085bd0b82 0x1e5c3c486f30f22 0x1e6c36d87210ef6 0xb5413e82b9052e)) (q (w 0x1940198cfd0796 0x249c37541a98352 0x11437a86f10dde 0x8cc01983cb0bca) (w 0x33f43e28cfd0352 0x34aa0d4c0330796 0xa8c14bc5c10b5e 0xb5413e8b5115fa)))) (q (q (q (w 0x1bb427281a9020a 0xae601980450dea 0xb4627281bd1155 0xb5413e829f052d) (w 0x13940d482b905a2 0xcc02286f50dda 0x1baa14bc3cb0bca 0xcc1e58297159e)) (q (w 0x52c61e8762852f 0x12ec2de85bb0512 0x1c6436a8583097a 0x52e3fe85750ede) (w 0x111c15cc5af0ea5 0x2d5c3b142d191aa 0x4dc09c868b0cce 0x1bac0a58514826f))) (q (q (w 0x1e0c0de84e50aea 0x10fc3a9414b8aea 0x9f45e885af0ec6 0x1e2c3c1814b05aa) (w 0xcc1e582970aea 0x15d461d414b8352 0xf2c0a582978f0a 0x904082414b8066)) (q (w 0x8cc53741058296 0x2b3c019814b0492 0x4dc35342d78796 0x1a9a09bc57505a2) (w 0x4dc37542d185a2 0xb4209bc4e50aea 0x4dc16c8c310546 0x1e2c375878309ca)))))) (q (q (q (q (q (w 0xcc08282d70aea 0x52c12382410352 0x41601983cb052e 0x1abc46a85af1545) (w 0x52e2d7875a826f 0x1e7c080876b1336 0x91c4468cf50cde 0x4dc37942978482)) (q (w 0x1e7c3cb879109ca 0xe6c06a879e826f 0x52a06ac7970cde 0xb5413e8bd1087e) (w 0x1e7c09c876b01aa 0x1e5a06ac2cf0f2e 0x257416c414b852e 0x91c44682a30296))) (q (q (w 0x1e4409b80d50482 0xce01981a9020a 0x195a06ac0451a05 0x41633c86e70412) (w 0x4de15181cb05a9 0x52e682848713b5 0x23c11841a98066 0x276c0d485450413)) (q (w 0xcc03281651a0a 0x13d456484d48067 0x337429585e30b66 0x92416d41a9931a) (w 0x53c12388ec852f 0x29d44a38944859f 0x2e74120824702b2 0x1b02168c1d9184a)))) (q (q (q (w 0x308216bccfd170e 0x9cc116430f869e 0xce6044824912e6 0x7640d4802b1159) (w 0x141c39641a985a2 0x117e2f28505072b 0x1d943c985090c91 0x6a422f872f0f06)) (q (w 0xb5c1878339027a 0xb4413785b319fa 0x1b3a0d4c03300ca 0x22645d542d1859a) (w 0x79460188a90352 0xcc0ec8c2505a2 0x6a44a287ce8353 0x2fec1d541a98066))) (q (q (w 0x294429587ff1002 0x7960ec80910266 0x4f4528803d0a55 0x66c1248225036e) (w 0x794165809517fe 0x6a40ec82cf1152 0xeb204ac03300ca 0x200417983ab076e)) (q (w 0x6dc1128a510a56 0x4dc0cd84f517fe 0x30942da82cb1406 0x6a404a813903b2) (w 0x1f3a04ac03300ca 0x352c45480951596 0x151a04ac03303b2 0x200417983b90692))))) (q (q (q (q (w 0x89411089950a56 0x91c50184f517fe 0x16c426884850596 0x7646128065012a) (w 0x24417840958066 0x6a624387b7005e 0xbc0f2c3c3155d 0xb6401e81a91816)) (q (w 0x22640c281970a52 0x2c8c120824902b2 0x5940da81b91a0a 0xcc0ec8c25012a) (w 0x1962d6803380ca 0x256022845b0de5 0x6a63b385010ec5 0x24b204ac1010129))) (q (q (w 0x40404a81390b56 0x25409d845a812b 0xcc02286f30202 0x1f9c1e585e500ca) (w 0x1d142018766812b 0x1f9c3e3413b8f2e 0xb461ba86f2859f 0x1941e58d4b1a35)) (q (w 0x25441f89ed0fce 0x74416d40958066 0xbc60eb833c85af 0x2bf447082330c95) (w 0x19e437986eb0dce 0xc3c12488e0861f 0x1141788bed15fa 0xbc60328d4b0066)))) (q (q (q (w 0x279c240854d000d 0x30c46358b370962 0x40417885e4800f 0x19467e8c3b19fa) (w 0xbc601985a90796 0xe5c1c985a9000d 0x279c2478589071a 0x223466385750962)) (q (w 0x20fc5d688511862 0xf8c2db82f113da 0x1e01980950796 0xad41fb81eb121d) (w 0x19e424080890492 0x2b3c37886eb0dda 0x1c1fe83cb0822 0x3024032809519fa))) (q (q (w 0x1e0328cfd0796 0xbd429d89370941 0x2561fb83f9075e 0x19467e80070f89) (w 0x1e01985a90796 0x2fc2178c0b908cd 0x1c0ec8a47184a 0x1862003c03300ca)) (q (w 0x16a40a54065854a 0xc7a0a5c033000e 0x23c118806112d6 0x92401e8379061a) (w 0x6e4495887718ae 0x5945f68159095a 0x121c24984c503b2 0x52c2d48bfd1a0a))))))) (q (q (q (q (q (q (w 0x1f42003c033000e 0xc4611414b83f6 0xa960f182d28493 0xb4e37981050ddd) (w 0x27aa187c1ff0fa1 0x24f4348431f8962 0x10443d88cd10f6a 0x1ed219cccfd0d4a)) (q (w 0x216a1a4c7b10a02 0x32f435a4375811e 0x28bc38543939976 0x48c32c43ad8e1e) (w 0x116e0658ae0876f 0xeb638283ad0e11 0x1a543458a2f0d21 0xeb422fc23d0d1e))) (q (q (w 0x127e0458a8e891f 0x2a7a259c2b70759 0x9c44f8b2f130a 0x22c065823301fe) (w 0x1c259801b173a 0xe4a25acbb90fce 0x313222dc10108b6 0x2ee41d68339047a)) (q (w 0x116c25a83cb0b66 0x4ac5f9445b800e 0x6c4d28699096b 0x11425986f505a6) (w 0xb4e22d8bb9000e 0x117e5dc845f0671 0x117a259c2850a25 0x2ee416983ad0796)))) (q (q (q (w 0x49433c42d3800e 0x140434544bb8dbe 0x1141d6812508be 0x116c1698cb90976) (w 0xb4e2d88bb9000e 0x192a1d6c5af0dc9 0x1bbc3758679047a 0x116e00380450dbe)) (q (w 0x283222fc7230415 0x4ac57044bd850a 0xac602838089a3 0xb4c22d85e489f3) (w 0x1a3a169c7e70796 0x1c243cc86ef097a 0x1c2c2088a2e8a1f 0x19ec38287090e1e))) (q (q (w 0x1c180801b056e 0x123c19c451585a6 0x1a34272818c891f 0x1ed43d287a70d0e) (w 0x104420487b119a2 0xce4247858d0b16 0x14540c6ccfd0796 0x92219cc5b1000e)) (q (w 0x269400d86990256 0x332c25d82b7020a 0x11436f86f50dde 0x416003818d000e) (w 0x1e2c38284bd0d15 0x1a0a0c6ccf90aea 0x123e3a986fd1456 0x16bc247843f08bd))))) (q (q (q (q (w 0x14bc23b850f1906 0xb402f87ea88bf 0x24407e80f9091f 0x63422f81010726) (w 0xb4c082845b000e 0xa3455941058672 0xb0431484711302 0x19f433d82851196)) (q (w 0xd243d986870cee 0x10346658cd10f6a 0x116c08284110812 0x2e72082c0070672) (w 0x27445b418d813a 0x1842169c1050583 0xb4c10d4339825e 0x9c4c442d38b62))) (q (q (w 0x195c0e387f08693 0x6c204c0850692 0x11436f86ef056e 0x1c08282d30436) (w 0x103603082308437 0x1b7c15b8a190035 0x13a222dc045013a 0x279c4558519072e)) (q (w 0xe5e25887a50f4e 0x19c4365802915f5 0x8ec1c683970e6e 0x15d425888050a32) (w 0x13940b388aa872f 0x1c1c11f8575100a 0x1c0436687050e1e 0x18dc1d641678dee)))) (q (q (q (w 0x161421f82b8847f 0x8fc14285e50aea 0x201415f8396847f 0xae608a81270202) (w 0x1b0415fc0850691 0x15d415c43978cce 0xae60938115072e 0x8fc391877f0415)) (q (w 0x24c1e581670572 0xb4c10d845b0a5e 0x1d5a049c007020a 0x1b120b3c6370b5e) (w 0x49c08a866b057e 0x24c384879902ce 0x24e10d8105000e 0x3da082c38d1469))) (q (q (w 0x24c1fe8403157a 0x24e00382d30436 0x9c0a041678b5a 0xc040c68bb88417) (w 0x19ec04e82b48437 0x8fe20184110df6 0x11433c823d13e5 0x2141a4833c8573)) (q (w 0x1b7c15b801b0572 0xae6003804502ce 0x6c02284091995 0x30434c42d3856e) (w 0x40425d811f1026 0xadc00d82d30572 0x11400381670dbe 0x59c2d686ee82cf)))))) (q (q (q (q (q (w 0x3fa0b3c093008a 0x247c35342b98052 0xcf622980e485a7 0x38a1cbc3b70cf5) (w 0x2c22980e5197e 0x29a072c7030012 0x33ea1d6c067026a 0x24e04985e50b52)) (q (w 0xff420183f701ed 0x102665386b4876f 0x24a22dc08f151d 0x1434163409382ce) (w 0xf2c049416788f6 0x117e65486fc8127 0x1a5a0b3c1670bc9 0x1026204811f022a))) (q (q (w 0x11c637c81150d6d 0xcf6381833d1679 0x12f638281150d81 0x1c1c37e89b10df1) (w 0x22c24780fc89d3 0x31c204448f81ee 0x1ef455682f28a1b 0x16cc3ad450f906e)) (q (w 0x15362d88cfc8a2b 0x2ee439a80271369 0x22c04e885d01fe 0xadc3648301173a) (w 0x15462a685e48a9f 0x1404003870d0a9e 0x153e04987970f12 0x1bcc02282cf0f2d)))) (q (q (q (w 0x97a2a9c0930a9e 0x18c0af82170142 0xf0c1878abd0462 0x340c050c08f03fe) (w 0x153c37980450aa6 0x1e5c3c48501000e 0xadc2a8454f8126 0x11416745518d92)) (q (w 0x32c2a842cf8de6 0x1e2428080070e1a 0x15462a780930f2e 0x154e2a385a90ae1) (w 0x50c3e88cfd090a 0x1e243cb82cf07ee 0x153c02f805700ba 0x50e04985510de6))) (q (q (w 0x4543578bf30d91 0x1c340a18101023e 0x1b0a049c0070126 0x2d3a0a1c6c10a0a) (w 0x1c2c37d869b016e 0x51c29d42cf856e 0xbec3148003028a 0xecc5ea898b00f6)) (q (w 0x1ee24089348007 0x51e38285050e0d 0x1d7435086b115dd 0x8fe11f847685f7) (w 0x3fc013818d0281 0xb3c00d808b01f2 0x10fc11f418d800e 0x1cda11fc70f03f6))))) (q (q (q (q (w 0x134447c8c7b12fe 0x6c0c68477087e 0x86c003823f056e 0x1c11f82b70036) (w 0x6ac2f1418d8b5a 0x2cf42d6821504f6 0x57c04e8939056e 0x2a3c0fd814b0036)) (q (w 0x1c0c6808f0602 0x267c519418d8126 0xf342f2423f8bca 0xf3667e823f0806) (w 0x17922a7c18d0b5a 0x23c43834551918a 0x122a2aac7050e16 0x122e2aa82c7037a))) (q (q (w 0xfdc1fc83bb05ea 0x2a3c0ad855107fa 0x16b40a58233011e 0x23c547815f132a) (w 0x1c67e818d0a9e 0x19820c6c5b10126 0x1c9c07f802712fe 0x6c10d88f90116)) (q (w 0x16b43ae421b856e 0x14e425b81ee8a9f 0x152c14684490b1e 0x11dc52d854f0aea) (w 0x12043a7871504c2 0x20404a41ef8ea6 0xff420189010e72 0x1d541a7848103de)))) (q (q (q (w 0x1d4c10d85750eb2 0x16c40c680070dfa 0x271400186b6831b 0x7be4ff82f28007) (w 0x28cc2f2421b9236 0x114201823e896f 0xc05e86b6847f 0xe1d989c5195a)) (q (w 0x144c15ec2bd16b9 0x1b7c37886f50a96 0x28ca29cc5e5008a 0x23e460b454f98ea) (w 0x11436f82b70036 0x1f42f986f88aa3 0x24c22aac0eb11f2 0xdf417382ef06a6))) (q (q (w 0x155400145639412 0x262c0028c83138a 0x2f403e400397aa 0x1b5438285fb0be6) (w 0x18142b18cad0006 0xbd40028315109a 0xe141d98bd51316 0x154468140039906)) (q (w 0x1c0c680f70806 0x10f4001847a800b 0xe05f8a050876 0x1c6c39788f90d86) (w 0x100c04985050a12 0x1c07b83b305ca 0xc360407d831a 0x1e0c283872d11f2)))))))) (q (q (q (q (q (q (q (w 0x1e1c1d9807d0e32 0x24c2a8800505ca 0x1c07b840319fa 0x267c37a4003831a) (w 0x1f631b86f4800b 0x2f667e80070a71 0x1c03e854f028d 0x2c0c3ce407d817a)) (q (w 0x1f6003807d0e16 0xadc00d88f91715 0x20dc20d81ee817b 0xe1404a85f30cf2) (w 0x1bb424080bd08f6 0x1ba437586f105ca 0x1c0478cfd0dbe 0x1f406a80958126))) (q (q (w 0x7ba05ec18d0006 0x56206ac2ed073a 0xde4031890d03ea 0xcc41fd806f0be6) (w 0xbcc220868d0776 0x246c06a84770a1e 0x141428487750e5e 0x51c0228a47011e)) (q (w 0x2dfc5a841ef800e 0xf7403181f51862 0x35417983bb07ee 0x1e0c283872d1236) (w 0x25405e81ef0ee2 0x63403e8a47030e 0xc0478cfd0126 0x1bc447886ec80fb)))) (q (q (q (w 0x122a04ac2f50dd6 0x12241198095008a 0x103417a87d102b6 0xedc1fc83bb00c2) (w 0xc047807d07fa 0xe049818d000e 0x3da002c5a90009 0x63400287e7047e)) (q (w 0x100c00380030b52 0x1c00180a101ee 0x261c3a94003831a 0x161a786e5008a) (w 0x1f60ea815f0369 0xe0c680030009 0x163828a210e0d 0x18c438f86d90c01))) (q (q (w 0x12bc53540958a96 0xa050c58f0b7a 0x2b3421b40bd8b66 0x14dc2c783af095e) (w 0x11ec2408439070a 0x152c382870708ee 0xebc00240d58e1e 0x3dc33d8089076e)) (q (w 0x152c06a84030822 0x238a002c70b0e1e 0x19e206ac54b057a 0x113434c89dd142e) (w 0x1bd400d854b01aa 0x1402282b70de2 0x12241be809481ab 0x14ac050818917fe))))) (q (q (q (q (w 0x6f411d82cb0a52 0x1bc414289810586 0x320c23d838517ae 0x604301409599fa) (w 0x1b643c7855909be 0x152c18986f10e3e 0x163c327823b0b72 0x2b3425784930b2a)) (q (w 0xa3464180950666 0x33f423b847b070a 0x69c0d280e6812b 0x257c59b80a19406) (w 0x626282868d00ce 0x19c4af80a102b1 0x2d440c487710d16 0x1134119823d0662))) (q (q (w 0xa1423b89690872 0x354002809505ca 0x24c0018cfd017a 0x2f406a84b7000e) (w 0x1c049800319fa 0x100c1ba80f6800b 0xc003800507fa 0x1600185ab017a)) (q (w 0x1204ac3950f05 0xdf2001c0030b5e 0x31c4cb400591e6 0x6c16786fc8143) (w 0x2f606580c71872 0x1bf43ac882505f5 0x2f613080bd079a 0xfda050c0a10005)))) (q (q (q (w 0xc00380bd00ae 0xc02f80a107fa 0x30e436f40a18b6a 0x35606680bd808a) (w 0x51c198854b110d 0x17943c38a3305ca 0x35606780d50192 0x2820c4c0bd1a05)) (q (w 0x33f4001800701aa 0x1cba06ac5ad0143 0x2540c6c5050a12 0x69e15485ce812b) (w 0x1bc43728b4f0d31 0x33f407b85e5008a 0x8ee586814083df 0x291c01680a3030e))) (q (q (w 0x1f443f5848f07ee 0x17c02b805d07c6 0x2f8c198423f8182 0x7bc1a7878705ca) (w 0x24c060823f01ee 0x35400180a10166 0x303438541ef800e 0x7bc0c4423f8e0a)) (q (w 0x158a0c4c0d5000e 0x2541d987d90fae 0x3dc0c4834f0f0e 0x35402f83b719fa) (w 0x24c0018057000e 0x143c09f801c851b 0x13c42e485cb03b6 0x1f6450a852b092a)))))) (q (q (q (q (q (w 0x1f4411882330912 0x1fac0c48147148e 0x34405e828d07f6 0x14402f83b703de) (w 0x24c003805d00ae 0x16ac06a80a10006 0x1462d8801d8142 0x8b42a48233113d)) (q (w 0x17402b805f0a8e 0x1c3f380f70806 0x144242801d0006 0x2862a987d080a3) (w 0x14402e805f157a 0xe242801d0006 0x7609381250ca1 0x1bf2028c8b90df5))) (q (q (w 0x142068c115047e 0x4042018bb91026 0x1b1c4e286b680a3 0x34606886bb0d82) (w 0x12ca06ac10115c1 0x1ad436586b311b6 0x2cf20c4c6bb0d8e 0x7be5498b81022a)) (q (w 0x1c2c37e8c710e1d 0x62461b811504fa 0x8fe2048a930202 0x90c126841b0679) (w 0x22407283ad0152 0xe9410d40e580ce 0xa3608087f48437 0xaf65eb85ab0e1d)))) (q (q (q (w 0x1c1a165c4811265 0x1ee2ba870b00f6 0x1ec08a8bc70d8d 0x7ec2d68063075e) (w 0x19c04084bd0aea 0x163a03dc4090726 0xebc1a383b70972 0x10b42dd82870512)) (q (w 0x10fc2a58bb51182 0x1bdc11f870f0792 0x1b7c05f870b0d9a 0x1c2ba86b50dfa) (w 0x3441d284f8847f 0x40407280f700a2 0x35420483931526 0xe4c0338081047e))) (q (q (w 0x35425e807b0812 0x39600380930006 0x262c01583a50fbd 0x2a4c07b805101a2) (w 0xcd41d7826680a3 0x1b0c44a86b70fd6 0x62402888370436 0x1aec1c980811526)) (q (w 0x45435986c70d7e 0x12f42ba807b01ca 0x1c049800301aa 0x35407281150286) (w 0x135429340518006 0x38422b82e706ae 0x30dc1568011034a 0x8b41de815f0486))))) (q (q (q (q (w 0x16c40ff80630462 0x20403380510b52 0xe4c549840903b6 0xc080800701aa) (w 0x47432c40518126 0x9c068cc950d36 0x40402b80c101fa 0x396005831081ab)) (q (w 0x2e3a0c4c147130d 0x2cd44c388810056 0x57c1218189022a 0x17402b8231045a) (w 0x102425e850d017a 0x14406a83931526 0x24c0018101000e 0xa342d8807a80a3))) (q (q (w 0x1ee0018051000e 0x1c2c0a380070579 0x2f44c340d5800e 0x14414684bd00f6) (w 0x4540a180070006 0xa3403d80bd01aa 0x1ee003800300a2 0x1ec1e281ff00c5)) (q (w 0x10241c9808100ce 0x1c0018051051a 0x14414684090192 0x1e42001c0070006) (w 0x1f3413540518a0a 0x2e5205ec2c300f7 0x94453040d58962 0x124c24a85228313)))) (q (q (q (w 0x8fe04788648437 0x250a133c1911901 0x17142cf428787be 0xaf62618a84851b) (w 0x2f42167c9ab0b9d 0x119c37642fb850a 0x17bc2f38798862b 0x21e4281878c867b)) (q (w 0xdf668f8754868f 0x1e5a1cacbff0a51 0x1c1e2c5e70bd2 0x644e143c98032) (w 0x1cd42ba872c879b 0xf7e00c883087bb 0xfda215c0190855 0x18ac35e4489811a))) (q (q (w 0x1af2245c765180e 0x123e67086851852 0x1c1a238c4710e51 0x1bf2258c765022a) (w 0xa1464b44b3822a 0x12e641084b78df2 0x197226fc8fb0cc5 0x13e639486f9024e)) (q (w 0x1bfc3b382fb0ec9 0x122e245874c8a1b 0x202a287c01908f1 0x30643624527808a) (w 0xa1408a860a8a6f 0x14e431586b48a73 0x12cc35d4539866a 0x12c625886c28967))))))) (q (q (q (w 0x288c5e845398a72 0x143a2a7c4e50a2e 0xd722a8c38f024e 0x1db437f8357135e) (w 0x16a455e83d908ae 0x1436286876c8aa7 0x154e2a985a90872 0x109464881cf185d)) (q (w 0x158e2ce8c228aab 0x25e41ae81750aaa 0x115c3b082e706ae 0x154c08083d90b52) (w 0x16a421c850d157a 0x19ec08186b48a1b 0x25d435e41038d36 0x10e43a68765180e))) (q (q (w 0x43433945538032 0x10e4286848a8aab 0x2c842ce84248917 0x2cc2ef450d8c7a) (w 0x1ca43b2812d08ce 0x16a421c84590e9a 0x1b2a245c5530916 0x31b22a9c75d1832)) (q (w 0x2d022b8c01912ae 0x16260808583810e 0x162e38381250d19 0x4042c485630849) (w 0x25e417384590ae2 0xf6422b835705de 0xac7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150620958851097960542),(2,8892357580805170086086),(3,136352394903646),(12,95),(13,10603716638),(14,684626314707607585),(24,118209916428351),(25,1135043458492268638),(29,114910240563337),(34,516155),(36,7674777876552794341512),(40,136347495817319),(50,1139516820207960209),(58,297137347494716228791800496162),(61,675572933414297626),(62,16174629033),(73,9150666050922934444126),(74,15436726383),(78,12416393279),(80,74962366951659658901340338),(88,103366643876010),(93,117570471193471488694116358),(94,371420699810197736351775064090),(104,864776900026572833),(106,36574249303446723677143110),(107,9135411188751258165245873797788206449078548275226),(108,1121530463741477014),(114,8486466153638326837385),(118,2393596707545812392726497765933087),(120,1134975281925840971),(123,117660630597718),(125,87971601793169),(129,7084261378817700397089),(130,4169446099150908809286),(136,86871082803233),(155,106115221528733),(157,1117024663345430617),(161,126454441304094),(163,126456723005504),(165,14429937848),(174,13429788193594314162220),(179,21270041536695653661576773987719381024),(187,9187347845151808798750),(190,70124486732194071539032209),(196,1121515068900712584),(198,13825335399),(199,4722803382066648178717),(200,127008761127081),(209,41875144472763757057525538908229812372),(211,9335151509363249029277),(212,131956831281248),(228,277328793864097631546246447120),(238,869295894763380881),(242,133606166683855),(246,136904701452441),(247,4888536137863330962968760355135521),(248,540496284365783091),(257,4206308040108019122216),(258,16711983320),(260,14429864102),(261,7084274891266119106703),(262,12685058214),(269,16175112400),(271,1135024762164027481),(283,623997044361407791257462661287),(285,72844864947206170053116046),(287,126458535796942),(292,118208238706751),(305,76473745650164369412497576),(306,37783396492999086156800060),(307,15503999145),(308,32989308665898),(309,32989308665882),(310,32989308600346),(311,132504104452159),(323,5111783787408652626005326196048072),(326,1139547610493460696),(331,106114684551321),(334,136903225057464),(336,9335169500120178032760),(338,7121289990348245041297),(343,12416532649),(345,968389382431367318),(346,118209849475225),(348,932332544376094865),(350,75264524642109967430238414),(351,10671562897),(352,12550611007),(356,6530723898583639588896),(357,37783396506510984550867026),(359,626472924513770026206316077244),(360,1117010367815032890),(361,69518990471412669339074625),(363,106115221495968),(370,126456320352314),(376,3948017612972643278877),(379,4353868498393367126038),(381,4612194984015327404091),(384,118210050646079),(385,12027736550504451858438),(391,16309215416),(394,6862603176618752426010),(396,8596934904364990783586),(399,4722911480553876947000),(401,15637749902),(403,4612122915973982560281),(404,1085464278495002761),(406,963872585375948886),(408,126454307086364),(411,1026919682966642856),(412,102815008759953),(414,138554572284025),(419,131955220668495),(420,87421443293329),(421,563012083009585200),(422,307042076882487431396084695084),(423,126458467835994),(426,9150688575523980214422),(430,1085489020795486384),(438,1089954680358510679),(442,14698610903),(446,8855419008825003032636),(457,864778000075071521),(458,1085481871889268902),(459,7084234350619175419937),(465,5111783787408652626005325860470984),(470,6789108968389319205000),(474,34458075595187426402336840),(475,63475689917244338323857497),(482,136355549028477),(484,136355549552765),(485,16108011631),(486,414381199000559647),(487,4722803379867624931353),(488,4612194978517702271008),(489,4058770143805837008938),(491,1135041812513841332),(494,1117019165250478158),(495,481935743771099215),(498,174242850716089027976749459371851147116575),(516,864778000343506977),(518,14161330326),(521,2434136767347830231678982132613144),(527,1121521666105114777),(528,133054732320879),(533,50583642456138),(551,1026942225773822109),(553,1139536064882999453),(554,4722929499351238410332),(556,138553297944732),(557,14429937830),(558,623997044361407791257462669479),(559,8043645193034236928064),(560,544988886527975456),(561,4612122917624390877215),(562,517964540790104138),(563,481935743771074586),(564,4722911482202070384665),(565,463918595744325646),(566,4353827965996116467737),(567,4058639521273291726862),(568,927847086958428193),(570,319417849944453044246726025241),(574,1080977169931051089),(577,194620672491619),(578,1884387),(579,1982691),(580,118761685926047),(581,73450397984372232077180987),(582,3948071662766516789327),(583,86871620321313),(591,12550717599),(600,105563720335393),(601,8043645194133748531233),(602,10671595665),(603,5111761493605841765773843823706171),(604,623994322949931854522082771003),(605,7084387477404552478753),(606,8486367051903113371681),(607,14462751814677760114728),(608,13282196222757367775272),(616,87421711761553),(617,1080992019110232232),(618,1117020816129196200),(619,9150666051479267508390),(620,2596457946619469236292358288793626),(623,43525941701104616490885152),(628,65894058092298469361844250),(629,76171477310785264599040050),(630,9187564032779745624237),(631,8523422700980246069390),(636,927847086018904097),(637,138554573168812),(638,138554371711148),(646,576945650355021615029063770269),(647,576514084792041504),(648,136355683942519),(649,563013731606028348),(650,136351992184922),(659,4722929468561154310176),(667,594258975559409918058691158075),(668,39880734487418212232961465208942321697),(678,136354878414967),(679,3914901233007582136163586410250320),(680,4722803382616337162257),(681,623987672086730288315239096379),(682,5756068733877083168796),(683,106115489857681),(684,123315045737123898500644930),(685,9298276025712023183453),(689,5111763974020351791650937494560865),(694,9298244507665215881385),(695,1135041812513849524),(703,15053083661530871677014),(705,968361891486474393),(706,37783396511001936975593504),(708,968361341596409889),(709,864774698453180449),(722,4612208489314705178653),(742,134706416558269),(746,9335151509361906786461),(749,9187577559522083479729),(765,1751936541212622854),(766,1035945575932575886),(767,131956832059503),(769,15089887040847405711394),(771,9335174029561080512725),(774,14499591248083033849922),(775,3187043),(777,97867206434879),(778,1103507267192979656),(782,562985691509096496),(783,34760676084064395415216207),(784,3187015),(785,14647165200672710262850),(786,14942313105852063088706),(787,508960089509019662),(788,15052993570294320398402),(789,414381198463688735),(790,8596714223584733315110),(793,1085492868750647441),(794,4722803380417313628177),(795,563003285842886688),(798,869295895300268189),(799,1643850150155730950),(801,4612203982418153299997),(802,4243188036150737166358),(803,680106771759169623),(806,3948067152569081397327),(836,810742502202212376),(856,138553096110173),(914,963835197752107030),(926,4612194984015662948369),(963,133056342933615),(976,508960089509019718),(977,126457662546031),(979,531485236149411875),(980,125359158403281),(987,1040455773166624934),(988,837722313356206107),(989,9298023757610624966720),(990,1026940026482163865),(991,120410952958111),(992,4722803380417380745247),(993,977334450822586399),(996,1121528813870096557),(1000,14429913266),(1001,8412692695292820635790),(1002,1026937277300465809),(1005,8855419025868775497821),(1006,8855139778499468304443),(1009,9150675063626660118694),(1010,4169401061505165893649),(1011,136354878636151),(1012,131956831281259),(1013,1035946125889749142),(1014,87421577068602),(1015,941365585442832528),(1017,20106865620908193778685512627303874592),(1018,14698152095),(1019,118208171557006),(1021,1080983764786307162),(1023,132506722082992),(1024,118211527385238),(1025,36574359983911165934223398),(1028,8892366596800853450951),(1030,1121528814205984944),(1031,15571149026),(1032,8338793078423387160640),(1034,113810192195738),(1035,4722659249834732945440),(1036,132504104542368),(1037,105563720523806),(1038,4722803382616404000799),(1039,105565599572026),(1040,16913006721),(1041,119859653386330),(1044,1040449725382910154),(1045,15503589546),(1046,58033162122360220509536287),(1049,87420771762254),(1051,14430150809),(1052,981898531844964494),(1053,1135043459901522039),(1054,927838291402932368),(1056,15503605910),(1057,136353804116064),(1058,125357279051953),(1060,113811266027679),(1061,963869287847886934),(1062,14315123807345938333762),(1063,1135006073687965820),(1065,1117010367815278650),(1066,1117010365936230430),(1067,1080977170870689822),(1070,113810125045910),(1071,1117025761380720704),(1072,1089988770453708864),(1073,132504104698040),(1075,1085489020191482032),(1076,1139547611231748312),(1077,6973711525362110013470),(1078,16913465473),(1079,16644964481),(1080,15503655090),(1081,16644571265),(1083,1139543209829310624),(1084,131955220668523),(1086,15571148998),(1087,15503540366),(1088,1035941174596984862),(1089,8929260079443331440723),(1090,113260301770782),(1092,8929061886975671803965),(1093,864793938631483456),(1094,1116991675178483832),(1095,4722659247634971361311),(1096,126457662529632),(1097,15369437304),(1099,63228831621216),(1100,1067478468093370536),(1101,125908511481958),(1102,981870487116439579),(1104,132506722082989),(1105,9334975834338937225364),(1106,118761685950614),(1107,8892371093803075444872),(1108,9150670557827942449320),(1110,12953395342),(1111,133056343752823),(1112,8486340030308973068315),(1113,16711983288),(1114,12550865046),(1115,12550865049),(1118,8855414550312466382990),(1121,4612095891077683453978),(1124,4611978786491785805853),(1126,4612194985665601749034),(1127,4722929496602325114972),(1128,113808983597127),(1129,138554371571884),(1131,10671571086),(1132,1121529364297031849),(1134,9298280542513306992820),(1135,8597218683924583366798),(1136,139101174431917),(1139,35667554925223303713710118),(1140,41377110001477604666076760561070604320),(1141,2072803),(1143,76171218835662161023672476),(1144,517972787932479526),(1145,1085492868750647503),(1146,9298122849998177460310),(1148,13892837530),(1149,4612194960923368357905),(1150,38688024583653332080656413),(1151,1135039611141693582),(1152,9150566928848098377817),(1153,128107534688406),(1154,1117027414004408500),(1156,15503655062),(1157,12684992654),(1158,11409891470),(1161,1085497268072218825),(1163,118207567044679),(1164,118761685672086),(1168,120409408667706),(1169,12349390999),(1170,120410416078998),(1172,1026942225639629000),(1173,1507494),(1175,1135044011469701289),(1180,1116998273120706712),(1181,76171514204269013838266580),(1183,1121528813870399654),(1184,1728696),(1188,563012083009781840),(1189,4243246592293017018410),(1190,106115020226720),(1191,1121528812594897041),(1192,4722929492202801815581),(1193,4612194984015260295197),(1194,14832845003),(1195,138551351058529),(1196,119310837670039),(1197,136905573990569),(1199,12349513881),(1200,128108541427911),(1201,4612095881731566354463),(1202,4722911481653858385982),(1203,4612217503663067480126),(1205,117112015798416),(1206,126458401571015),(1207,109412682498185),(1208,1121528813870252208),(1211,508966138433773641),(1212,9298244508218461757648),(1213,4058765635258407313450),(1214,9335137999114659856584),(1215,3579064710501799034897),(1216,562985691509030944),(1217,1040449725517127830),(1218,4169401061505165950993),(1221,517963990832963654),(1222,72845492303137862524829848),(1223,927820695659610193),(1224,33249039131134402605752334),(1225,33249039131134402605867025),(1226,9150634525731381903510),(1228,132506655146153),(1233,3800425643785434161174),(1234,38690238350587407785787421),(1235,3578961118364319547417),(1236,508960090381475872),(1237,9187577559523492823249),(1238,510089328572931279883032059930),(1241,136905573990553),(1245,8486475169637500305608),(1246,8486466158589753508040),(1247,8006463442074871758880),(1248,4464548966684519170080),(1250,4243215057748501389391),(1251,563003285842837578),(1252,2515308503280075497729613917339700),(1253,38689795628729639025442895),(1254,14161477810),(1255,1121523315976634537),(1256,127558852821161),(1257,136904701657257),(1258,8560329705974331457736),(1259,1121530463808970968),(1260,32342344752912631104413710),(1261,1117024664487215272),(1262,87421711761561),(1263,1080992019110232231),(1264,436884902009831455),(1265,9150553451042149302470),(1266,8486488679886492393677),(1268,4058644027621698166801),(1270,139101174407328),(1271,38689205319407381657427999),(1272,128104380104841),(1274,65289927304959721206308938),(1275,1121528814205984976),(1276,1026923531391565992),(1277,136905573990593),(1278,3579091739248066830368),(1280,4722929486155488100384),(1283,4722897966455855898686),(1284,981899081869263046),(1285,1135039612819472588),(1286,4464548950739855573017),(1287,9187573055923462799573),(1288,869289846577012881),(1289,127008022921375),(1290,596758433233301061579059953696),(1292,16308961439),(1293,623979812408632776197363204138),(1294,76171514199764864455123152),(1295,113811937083551),(1298,1040455773099507878),(1299,69521278372141998269890760),(1300,531486884946894910),(1302,1089998117779488927),(1304,4243246592293017018442),(1305,138553901154415),(1306,481935193277063238),(1307,6825858292964244324381),(1308,136904768684225),(1309,562999986703556637),(1311,990895282853224588),(1312,118211594076231),(1313,7383104138712932523469848743329835),(1314,3579091739248066830365),(1315,1139547061341700269),(1316,14497276102),(1317,1085494518957662409),(1318,1121523315976626377),(1319,132506990485680),(1321,9150670557827808231591),(1322,118761685827737),(1323,106115422945453),(1324,12349333659),(1325,495454789460271181),(1326,68727060930656),(1329,127008761258150),(1330,508960090113040416),(1331,6825871803763126665248),(1332,13893042335),(1334,38690238458672699398389817),(1336,1135039612752363721),(1337,33249408066022474269712398),(1338,1026926830597660840),(1339,1085473625417687185),(1340,136902151209136),(1341,1121523315238314134),(1342,837755298839748666),(1343,125356675072172),(1344,1121521666105204940),(1345,1121523315976560841),(1346,8560329705974532849870),(1347,623997044361412295409798979800),(1348,9298280542513911234761),(1349,1121523315305537689),(1350,139104932921525),(1351,12550717590),(1352,139104932790453),(1353,105563720646689),(1354,136905372663977),(1355,508966138500882511),(1356,132506990280785),(1357,136905506881717),(1358,8892393620597372199057),(1362,8486479672687237652682),(1363,133056410730662),(1364,35667554925223303713710150),(1365,131950053400672),(1368,7859258829188887683222),(1369,123616834470152191827386402),(1370,869298094524948647),(1371,7342335626572550955106),(1372,297140974714950986839901093940),(1373,14497276114),(1374,16309223639),(1375,436899197137412125),(1376,9187564043225576104141),(1377,76171514199763214113824972),(1378,1085495067505270953),(1379,8523377664984039940300),(1385,806209212203679826),(1386,12349513894),(1387,66499000698578623949652111),(1388,127008090284239),(1389,127008023109787),(1390,1089968424253653008),(1391,1121528812259319953),(1392,10738720922),(1393,58337349238422802915295372),(1394,136903627759817),(1395,119861331747017),(1396,1139547609419415733),(1398,4243165518152532975645),(1400,72846340947973834312122568),(1401,1135041812513890484),(1402,136904432885932),(1403,1121523863249158325),(1404,15503007815),(1406,837768498281513018),(1408,391858252256108566),(1409,4612122917624928018464),(1410,4722659249284574347289),(1411,38690090632494337507975193),(1412,76171255850760693729411226),(1413,4095614081911188873233),(1414,132502560841870),(1415,963826951549214791),(1416,7084252339176946802713),(1417,12483608718),(1418,102266393952422),(1419,16979951787),(1420,132502292406414),(1421,114363102445727),(1422,4612194984015663161404),(1423,869291496448450713),(1424,106115020071065),(1425,1892536),(1426,113811265994897),(1427,127005405561001),(1428,1085497266528559277),(1429,66498447071048940483936400),(1430,65894057745526246796361815),(1433,102815008735374),(1434,810742502202261534),(1435,98967590600810),(1437,7084391996402309595200),(1438,864790096045736000),(1439,139101106339898),(1440,87971601817750),(1441,4612194984015327404061),(1442,1135039612819210412),(1443,8043645166094993940544),(1444,34760676079558595959185450),(1445,11141382303),(1446,38689205319407381053177873),(1448,1507497),(1449,133603548201018),(1450,127008760971335),(1453,842272647530389658),(1455,32342566113845914739662862),(1456,801734752587694230),(1457,118208238706845),(1458,1094501167718318230),(1459,118210050654367),(1460,1135039612819472525),(1462,3579078226248483471389),(1463,1121502421430018193),(1464,927840490828922958),(1465,133056478109862),(1466,127558852501670),(1467,4243233079294843084879),(1469,9187577558973266985127),(1473,65289410570967669760229521),(1474,846779546229620893),(1476,1139547609419653289),(1477,1035946125620928575),(1478,9335174027362191507637),(1480,102815948218510),(1481,1121530463741477031),(1483,1035946675981107400),(1484,131957033476281),(1485,9298140884736309698590),(1486,12550865055),(1487,563013732679901244),(1488,1121502422638133421),(1489,136902151127206),(1490,35667112144808293027143702),(1492,118209446666303),(1497,828761299026772088),(1499,864740062561566745),(1500,136353804386393),(1501,846779546229620887),(1502,1121497474366013608),(1503,118761685713055),(1504,3948013104425213616154),(1505,7896134288640320413774),(1506,134702523916454),(1508,118761685475478),(1510,562982392370028573),(1511,8597218685024632193230),(1512,563012083009683516),(1513,117657945587801),(1516,12550865062),(1517,414381199336292426),(1518,4722929486155488034848),(1519,481939042305957930),(1520,4612122919273658318877),(1521,4243188036150669828125),(1522,139104932995265),(1523,133603548414016),(1524,569508637365048019613859307578),(1525,102266393952425),(1526,139101174407344),(1527,9335079428126758240424),(1529,10738720925),(1530,569518312424488120049822457914),(1531,15906324651),(1532,65893541236683935987580992),(1534,139104396050625),(1535,130304611582118),(1536,8486484121854260568154),(1537,106115490029744),(1538,8486484176286797848718),(1539,981897975645864011),(1541,16308813983),(1543,8486484176286797521038),(1546,8523413690482456576143),(1548,3948017612972643278879),(1551,1035946125621133462),(1553,12349341855),(1554,16175112368),(1559,98967590600800),(1560,1035926881885814886),(1561,70376663924798),(1562,134703060787329),(1564,10603733055),(1567,4612122903329330561041),(1568,87971601817753),(1569,1121530463808970936),(1570,4722659249834733010976),(1571,562985691509096480),(1572,76171514199765414411894955),(1575,70376663924795),(1576,563014831989858363),(1577,4058770143806306869327),(1578,11342585998),(1579,1139543210835968173),(1581,11812552743),(1582,563014832191553595),(1583,1121529912375124149),(1584,7121285486749087408281),(1585,132504104640691),(1586,10671595673),(1587,66498926925102680015872140),(1588,576525631073640507),(1589,1089970077414260850),(1590,8154438232074015719456),(1591,76473745672688417816322255),(1593,3894668354305272384229498044219424),(1595,33249408052505077646352398),(1597,9298140877039728304144),(1598,8855419025868774957083),(1599,117660630130774),(1602,1121528813870317752),(1603,53198971783200660266270860),(1604,9187564043222958579883),(1605,66498483964537087903039633),(1606,1139547609419653304),(1608,133605092663449),(1609,495439394216599566),(1612,539789613867701630963489685533),(1613,539769061058762446553242501160),(1614,1135026959979126877),(1615,76473745654671269587976311),(1616,9187573055923462537397),(1617,1121529913448792245),(1618,65893541236683935987531798),(1621,9335174030110903369933),(1623,869262905857409130),(1624,126451824091242),(1625,138554572284001),(1626,1085497266461581488),(1627,869297544030847121),(1628,8855301930079440609313),(1629,864774697848676383),(1630,711652310518341665),(1633,711654513232846881),(1635,1080962878159519856),(1636,9150512885652569923662),(1637,9150422813660022513722),(1638,7895891089862395871265),(1639,810742502202146832),(1642,963857189662777374),(1643,9298122867041077305433),(1644,869293696008462448),(1646,596758433196655324194147631256),(1649,1035947775424913498),(1650,1135033564296872055),(1651,8486186877131357364311),(1652,1117012568717582426),(1654,1117024663345487984),(1655,1089997566546731072),(1656,73147133381172415805235314),(1658,106114483200145),(1660,1117019163908300858),(1662,136355684073591),(1663,8929151952371149709393),(1664,623996742129952822724016193598),(1667,1117024656970113136),(1668,1117025764601946224),(1669,1080990362393010288),(1670,1090003066655006832),(1671,1089997567486255182),(1672,1040450275608486038),(1676,76171514204273412018733236),(1678,8855401009271242760281),(1680,1035945572509343772),(1681,7896044216647773003834),(1684,136347428667495),(1685,8043618171438351753274),(1694,8929093430319905046642),(1696,7121271974300937879709),(1700,8486484144393913065499),(1701,1581225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af22b8c019137d 0x158e2d4848b0ac6 0x12de4ab84b70e6d 0xdf22c6c01908ed) (w 0x32e21bec6fd050a 0x15c400c85891396 0x10e42b184b707fa 0x122c4ab8abd08b2)) (q (w 0x32440f744b78b52 0x1634549839303c2 0x16a41fe817512ae 0xbbc21c897906ba) (w 0x2af41ec845706ae 0x78625b85a90916 0x16320f7c4b90e6d 0x1e4a1bec37d0a72))) (q (q (w 0x7840f7837d0aa6 0x16a421c8957096e 0x7862458abd07fa 0x115c1ab81d906b9) (w 0x11da0f7c5a907b2 0x10921bec0191966 0x18f225bc12d0b06 0x2dbc5b844b984aa)) (q (w 0x48c32e8cf50972 0xdf425b841d0cfe 0x48e1ec83fd0872 0x2c8466c8b1f198d) (w 0x2dbc66344b799ea 0x33d425b84250972 0x1a212c38d08fa 0x109423940078032)))) (q (q (q (w 0x10e40f78cb30246 0x115c173845907fa 0x2af41ec85a90916 0x2af2091c01903c2) (w 0xdf20f7c1e103de 0x13a1bec3fd0872 0x2c845b8800903c6 0x43c32e867f19ea)) (q (w 0x1adc1be81010226 0x115c1af835708b2 0x14dc3ab437d87b2 0x75c09c804a884b) (w 0x4e600c8c6c8097 0x11ce00c89cb0849 0x43c346841d000d 0x10e409c84730d86))) (q (q (w 0x7bc659837d07fa 0x16a424581e10246 0x160c25d4123957a 0x116437384770202) (w 0x17b455e83fd0872 0x16a409186f50dbe 0x1b9a09cc0190b62 0x2af41fe843913de)) (q (w 0x16a437a86df0bda 0x16c409c81230d66 0x143422c41398032 0xcac0ba81df15fa) (w 0xf642d4897906ba 0x77e2d886e90f52 0xe342f485070a9d 0x1bbc22c86e7025a))))) (q (q (q (q (w 0x16a437a843903be 0x1b9a0efc5b10dda 0x7a432b80211322 0xcd437487a906ba) (w 0x1acc37685070dca 0x2af4370813903be 0x78600c81230b62 0x7c010804b0cad)) (q (w 0x115c373835f0c4e 0x1acc0f086ef08b2 0x1ea419a813903be 0x1ba437286e10dda) (w 0x16a455e83d90246 0x645a6404b8b62 0x4e62b089d68247 0x7434281210cc5))) (q (q (w 0x1be42838706803b 0x1d5428387268243 0x11dc53689e083bf 0x12cc3a641e18032) (w 0x7be1ab886683d3 0xd7637c85090e09 0x1c121afc01912cd 0x1cba1bec70d0aea)) (q (w 0xad222bc879068e 0xcf43cf42b584a2 0x11660838554867b 0x1d5a239ca5d0ecd) (w 0xb5a23bc727071a 0x10943c642d784b2 0x10b600c842c884b 0x1d92245cd290f05)))) (q (q (q (w 0xbc435144b38b16 0x1a8c08386bc896f 0x1d92204c4090dfe 0x242225cc7290a0e) (w 0x20c054450d94ce 0xa0c622453780ce 0x1d3425b87288a73 0x17e438444b78eca)) (q (w 0xe5c37f454f8bea 0x17c439a4397803a 0x17c444645538e52 0x1f743844555985e) (w 0x19d408b86968ac7 0xcf2081c10308b2 0x5342b6433d878a 0x116600c8992878b))) (q (q (w 0x15b639485eb0e6d 0xdc419a838d0f19 0x1db22b8c01906e6 0x964630447388e6) (w 0x32cc555876c8b07 0x162e04c80de8b13 0x63a091c1130245 0x454364418f870a)) (q (w 0x82c07f45b98ed6 0x141c3c8420b81f2 0x141c3c945bd8e6a 0xd9c23c45cb8e6e) (w 0xd9e00c842f0032 0x11ea1f4c01907d1 0x643f2442f8032 0xfb600c83ec88f3)))))) (q (q (q (q (q (w 0xfaa1f7c01907dd 0x6421843eb8032 0x11ee00c87f28863 0xdc21b7c01906dd) (w 0x641b543718032 0xda600c836886d7 0x27f21b9c01906e5 0x644c245df8032)) (q (w 0x179600c89648bc7 0x23a22f6c01917c1 0x644e045f38032 0x181600c8a448c03) (w 0xf9226cc01909b1 0x6450343e58032 0x182e00c8d008c13 0x2692308c01914e5))) (q (q (w 0x6439246178032 0xce00c80328c33 0x13a2001c0190005 0x6404944e98032) (w 0x6600c81668127 0x1e720b3c5051865 0x17d42f5879517ca 0x189e0b98c6a8c37)) (q (w 0x151a317c1f71765 0xbf41b94631939a 0x19264aa89bc8c7b 0x192e353828b0dd5) (w 0xf7a327c0b70859 0xcd45ed43df888e 0x16b43ce46538766 0x1d642d5879c8cbb)))) (q (q (q (w 0x18a2335c441089a 0x2c8a33bc40b081e 0x222440b46798466 0x1a1e2e885ad0de2) (w 0xb0a32ec65d1111 0x121c51246a18cf2 0x7c235fc1650d4b 0x121c0c841f18762)) (q (w 0xb0c464865c8d9b 0x197635685dd0ba2 0x2292367c1f50fa1 0xcbc2d346d9811e) (w 0x1bde4ef85a68dc7 0x169c2d184cd0c29 0xe1c21e850e8c2b 0x1c7e4708c6a8e03))) (q (q (w 0x242411682370426 0x22ba392c24b045e 0x92c59147399646 0x2b723d5c70b0f4b) (w 0x1c2c10e8a7908f2 0x22bc20e86910ed2 0x2bca23cc3fd0f56 0x134c2d084790e3e)) (q (w 0x142c3d588af0832 0x1c9223cc70b0496 0x23c125822f02be 0x1ce4385850b13f6) (w 0x11e238fc70b0496 0x1c2c125871f16a2 0x1744003870a88f3 0x1f4223cc4790e3f))))) (q (q (q (q (w 0xe14287472598c6 0x1ab4294866b0e73 0x1c946358137034a 0x2c8c16d88af0202) (w 0x1c7c12588d914f2 0x1c2c23c879503b2 0x13b223cc7690ba2 0xfec20a866b86f2)) (q (w 0x31ac4a087eb07ee 0x2c8c45781b702be 0x1b3c59188af011e 0x22ba38fcb23115e) (w 0x1e72392cb230d9e 0x39c2e786ad179a 0x1b1c1fb87a90b2e 0x17402981eb0fee))) (q (q (w 0x1bc404787d11282 0x6640cb85290a4a 0x1c946358899030a 0x1de40af871f0362) (w 0x8ba38fcb23115e 0x2c8c457871f011e 0x2c8c04788ae8e3f 0x1eae1098b7a8e4b)) (q (w 0x8b40fa871f1a31 0x1a1a3d6c7251646 0x19b454081c71146 0x1e543bc802b07ee) (w 0x1da423c81150e3e 0x31ac4a0805300ba 0x2c8c457822d03ea 0x1eb4392822f02be)))) (q (q (q (w 0x2c8c4578725183e 0x1eb660f88ae8d0f 0x178c1c280490cd9 0x25bc3b485d1085e) (w 0xfdc1fd83fd083a 0x1a1c0db81990f5a 0x4544a081f518d6 0x1c7c3ca84790ed2)) (q (w 0x1c94116822f02be 0x307a343cb23115e 0x1c9434386c714d2 0x1fda343cb23115e) (w 0x24240d788af14b2 0x1c7e343808b045e 0x31aa3d6c1651245 0x8bc0af81cf0d9e))) (q (q (w 0x1c9448488af0d0e 0x24243d5822e8f5f 0x1eae3d78725045a 0x107405686e308a5) (w 0x2604073813f0f3a 0x14c378888901be 0x67c162814b00ba 0x1eac63581cd033a)) (q (w 0x2424116815f115e 0x1b1c08a8725045e 0x1de434381bd0e3e 0xaec3b485dd0ba2) (w 0xe341b8419f88f2 0x1de454083f68d0f 0x67c1118221081a 0x22bc01586be8dc7))))))) (q (q (q (q (q (q (w 0x1afc2f1866c8d7f 0x1b8c3a3836d1626 0x1da41288691024a 0x1b8e0cf822108f2) (w 0x327c38fc59d07ed 0x1c960e784f30a4a 0x1b8c4518889134d 0x17402987250f2a)) (q (w 0x17741118221081a 0x31ac11984790ed2 0x944348824f048a 0x32243ca46e3833e) (w 0x19b40de81c7036a 0x2c4c36386bf111e 0x8c404788af0116 0x91463582330ba2))) (q (q (w 0x9443488125049e 0x1afe23c8769033e 0x16741fc86d91011 0x73c27985290a4a) (w 0x1eae48184d28e4b 0xbcc4518abf0d59 0x93c1228c6b0ef2 0x1ebe0cf86f10ed2)) (q (w 0x1ebc18281050e65 0xbd41d7805f00aa 0x1da41fc860707ee 0x16ac3ac878f0f2a) (w 0x1de41228c6b0e4a 0x93c0b28225115e 0x175432e4055833e 0x8cc02a84190b36)))) (q (q (q (w 0x494127824518d6 0x1da40cf82510d22 0x4160b288af08f2 0x41427b8a8100a9) (w 0x9146358165115e 0x1afc3bc819f049e 0x2e1202ac5ad0dc6 0x9f40c2810583f6)) (q (w 0x149c16186ad0de2 0x8cc2ee85d11192 0x494127824518d6 0x1da40cf82510d22) (w 0x15602a879d08f2 0x1b1c1c98b070d21 0x17444848a130112 0x144423c82bb0ed2))) (q (q (w 0x5940da81bd0f36 0x223a0cfc05519fa 0x24404486c70726 0x11e415d87690ba2) (w 0x19b409382c68cbb 0x5cc1078c6b039a 0x67c119865d0462 0x17742e881b5037a)) (q (w 0x59428884790ed2 0x189a0cfc05519fa 0x114c3ce4627832a 0x1b34117465d81ce) (w 0x1afe02a8cfd02ca 0x14c02e8a630cb9 0x1bc444484870a4e 0x1afc63581850332))))) (q (q (q (q (w 0x17443bc82c304fa 0x8cc0cf84790bba 0x5941178231041e 0x19b2293c05519fa) (w 0x45409386c7004e 0x83c31381b90a4e 0x11e43b4822f0462 0x67c02a8cfd02ca)) (q (w 0x15602a8511011e 0x67e1228bc51885 0x2ca223cc3c11305 0x9340be452789e6) (w 0x275a0bec163098e 0x6844b846278aca 0x4ac07c41a193ee 0x34443a3465d8186))) (q (q (w 0x1d60b480748d7f 0x169c19089df045d 0xc8620e825107f2 0x1b1c3488c650d59) (w 0x1b3608a8125023e 0x31aa371c0551865 0x1c402381dd03c6 0x31aa023c0970132)) (q (w 0x28a4399409784a6 0x25e12c80968133 0x75c008825385b6 0x78c64347258d5a) (w 0x37c151829f18d6 0x11e3568725008e 0x78c635807115c5 0x77201ac253006a)))) (q (q (q (w 0xd400882a30b16 0x19b43568057008e 0x43c08981090d22 0x1c2c080808b0d8e) (w 0xe7c04c40358d9a 0xc9431982f30f2a 0x1bc4057804f008a 0x31ac0f185830012)) (q (w 0x1543bc807300e2 0x33c2023ca11012e 0x11c05380df0012 0x31aa023ca11012e) (w 0x1c406e8073854a 0x35046354099812e 0x2640538009007e 0x1ab45088097008e))) (q (q (w 0x1b1c08981090cda 0x1b34385810101f2 0x2c84635403f806a 0x11e04b80a70012) (w 0x11c06d807100e5 0x1ea40274047812e 0x33d402340738152 0x44c084866d0d5a)) (q (w 0xd4366870b0202 0xd243364047807e 0x1b1c06086ad023a 0xfe01a803f008e) (w 0x4643638b410d59 0xd401f8691021e 0x28e400340358202 0xd601a8768807f)))))) (q (q (q (q (q (w 0x1b8a023c24318d5 0x4c407c4097808a 0x17c430d879a8133 0xd9407784e8814f) (w 0x2c02054c5dd07de 0x2cc27440af85fa 0x1ad403b842701fe 0x36c00f837281b7)) (q (w 0x109c05483650bc2 0x2a605782fd066a 0x1bf2057c4050b19 0x19ac3d540db8b66) (w 0x67449d8a49005e 0xeec13d85ad1216 0x1c0c1fb83c300be 0x2cec59e81fb02ca))) (q (q (w 0x11436f814b048a 0x2dc4d640dd82be 0x1c1c34d802b075e 0xa6c48583f70dfa) (w 0x7ec35a827b0b66 0x52c1228b3b167a 0x3740af80450dbe 0x35438440dd9792)) (q (w 0x6ac3838b450902 0xbd402f827b0b5a 0x1c2c52483f7132a 0x24e412f82150b62) (w 0x17841fe80dd0e1a 0x7ec0b2870502be 0x11436f814b013a 0xebc165870681ab)))) (q (q (q (w 0x1c342d880630e16 0x7ec2ee8245042e 0x1a6a06ec0450dbe 0x9ec37f829b064e) (w 0x1c3c06e8b3d1676 0x594382815f0b5a 0x52c04e867b03f6 0x3be06a80450dbe)) (q (w 0x1a6c0818b6d0dfd 0x33c063809d0dfa 0x1b7c06a80ef0296 0x101c1f640d5808a) (w 0x20e41c140ef80f2 0x1b7c0af8bd883bb 0x1dc1f74217808a 0x1bf4022892084a7))) (q (q (w 0xa961c883708547 0x2a2165c045167d 0x52c37d87070766 0x11436f81650e0a) (w 0x52c36f40a98e16 0x2a44914327808a 0xe0e02286df0b62 0x2a41174391845a)) (q (w 0x1b7c1c1839103fa 0x11436f80db008a 0x2cec0d58ad48153 0x36e10b80450dbe) (w 0x16cc0fec1b103b9 0x1be45a2822b12c2 0x11436f81850152 0x233438440a99646))))) (q (q (q (q (w 0x2c8c38284810152 0x1c2c2f0817f01b6 0x1b7c2d6870f0e0e 0x87422e40a9808a) (w 0x1c24132870d16f6 0x36e13e870f0e16 0x2d6c34d80b71185 0x99635a80450dbe)) (q (w 0x14a422383851059 0x6740d2869b0206 0x36c1328b3d0536 0x222c11586fd02ca) (w 0x1c3c05480b10b66 0x16402b80810b5a 0x85c35a85d70e0e 0x1bec02286df0b62))) (q (q (w 0x11436f88b5064e 0x9e406e870e8153 0x11436f8b3b0b5a 0x594382815f0152) (w 0x1bf4321869a81b7 0x16c42d981050e16 0x1b7c2c0825f042a 0x2a404e86b5008a)) (q (w 0x1bf44458a3a81bb 0x40e02286df0b66 0x1a6a082c29b0209 0x91459e81050206) (w 0xb2c38780dd0e1a 0x57c06a86fb01b6 0x1ad402286df0462 0x11436f81fb0152)))) (q (q (q (w 0x8540ce8b3c81ab 0xabc0da805704f6 0x88c11280450dbe 0x11a206dc0a901aa) (w 0x16c4386870b0a96 0x2cec2d682450e1e 0x27433d82330bae 0x88c11282090df6)) (q (w 0x35402286df0152 0x177444583ea81bb 0x35403b80450dbe 0x2a404e867b080e) (w 0x1bec06e824f0e1a 0x35411182250412 0x25ea054c0db0152 0x1145a940d582fe))) (q (q (w 0x2145db867a81b7 0x16cc65240dd8152 0x11436f807701ba 0x8b206dc0db0e16) (w 0x59425640dd849e 0x16b4500870e8207 0x8b404e867b080a 0x1b7c07c810103f6)) (q (w 0xa8c06d80a9008a 0x1b7c06585d70dfe 0x1bea06dc0a9008a 0x1b7c05480db0602) (w 0x10e421540a9808a 0x85e554870a81b7 0x572132c3350861 0x17e4617415d8c7e)))))))) (q (q (q (q (q (q (q (w 0xb2e0e782a3967a 0x169c2d184cf186a 0x167c61a82a2864f 0x85c383438389e6) (w 0x91415142178e0a 0x21cc19381730723 0x13344be4327839e 0x23cc193852b0a52)) (q (w 0xc9e4108873040a 0x153c3b385f70dfd 0x6da193c32707d7 0x8940da442b86f2) (w 0x6740cb842b07f2 0x256c10a82a30a4e 0xfac43985650b46 0xe42215c821064e))) (q (q (w 0x256c1ea85cf09e6 0xfac43985650b46 0x174410b44699042 0x2aa43b442178ba6) (w 0x85c2fc87630eca 0x10ac23483f505ea 0x189c2cf84af0b52 0xc9c1f588730aca)) (q (w 0x85e41085d30ba2 0x120455b894107f5 0x1d8c2e985d10ed2 0x16742578a811582) (w 0x23c3b088f30a46 0x20842d4841507d6 0xa8a193c5f90eca 0x133c2ce81cf0d9e)))) (q (q (q (w 0x105447985290a46 0x85c193870307d6 0x5440aa82a2864f 0x13c4193442b82ae) (w 0x10ac1f588211502 0x16b44104217842e 0x85e10b8872864f 0x6560ca8b171041)) (q (w 0x17e43b48aed0d45 0x1a6c576870a88d3 0x16a440f846909d3 0x114c21c8821064e) (w 0x208c10b8c7f0742 0xfac4108195184a 0x1d8c2fc87048a9f 0x13cc0cb85ce8b07))) (q (q (w 0x15942a78b170b17 0x20841f58c2511e6 0x289a2a7c19510e6 0x14a429584f1099a) (w 0x153c1f5861b92e2 0x21cc10b8821032a 0x97412b8158832b 0x1d942fc87068a9f)) (q (w 0x120462d849c8c7f 0x190e2e985d10ed2 0x17e434d84750cf5 0x11d640d82510c86) (w 0x1bfc3858be30d35 0x175442484748cd7 0x16a42d182150546 0x65429284af099e))))) (q (q (q (q (w 0x208c10b8c7f070a 0x15942ed86270b06 0xe84410839d05e6 0x26ac31f88730856) (w 0xe841ce82f30aca 0x65641088730856 0x207c21c845308d1 0x26ac19385a90b9e)) (q (w 0x20841ce82f30aca 0x114c274842b0742 0x16a42e7881f0872 0x31fc0ca89ab064e) (w 0xbcc2b28823042e 0x21cc21583a1073a 0x133c56241959042 0x149c10a82a288d3))) (q (q (w 0x19242e744759042 0x1334261851d0b32 0x30d42cf44e98c36 0x13a41c185228a4f) (w 0x11a4410821708ea 0x169a1c1c873032a 0x159c16544e98a3a 0x13a429184cf0b46)) (q (w 0x20840ca861b0706 0x10c20cac873042e 0x6541f54383816e 0x11a623485a6832b) (w 0x13a63b485f90e15 0x65641085ab0329 0x2b9c2edc5ab1041 0x6bc5b94649832a)))) (q (q (q (w 0xdfc30d84c30b52 0x192443985db137a 0x1292336c821042e 0x2082366c4c311d6) (w 0x262c27447258b52 0xff436682f50e4a 0x176c411821718fe 0x190a366c1951042)) (q (w 0x12bc321c66b0bf2 0xc9c0ce881f0a4a 0x13cc2c585cf0baa 0x85c63f86491042) (w 0x6541ed85db1046 0x190a2c5c5830c7e 0xc9c154881f030e 0x146c29082a30b9e))) (q (q (w 0x20842d084af099e 0xc9e2c1863f18fe 0x162c193824f0721 0xf6c3d485db1046) (w 0x10ac33686cd11e6 0x16a44398217032a 0x2c6a193c3eb1042 0xf3440d439192da)) (q (w 0xecc34d83910882 0x173c40f84e90552 0x13c461a85ad0b52 0x73c0ea833f0546) (w 0x85c37d88210c36 0xc9c49485db0dfa 0xfac3818649032a 0xe7419f43db8dfe)))))) (q (q (q (q (q (w 0x176c1f583db0a37 0xfaa1edc873064e 0x146e19385db0a36 0xe4435183831035) (w 0xa8c1d985cf0552 0x73c0ea84e90b2e 0xcfc1a985a90a46 0x208c494851b0c36)) (q (w 0x21cc1f5842b18fe 0x85c41083db0bf2 0xccc2ed8649032a 0x1b341f54195864e) (w 0x2a920cac19510e6 0x1ca210bca81067e 0xaa60ca86f90bf2 0x12042e985d10935))) (q (q (w 0x60c0c0815c864f 0x16dc2e9897b02bb 0xc9c16e82ff0f4e 0x142c41085d30ba2) (w 0x136c24082a907d6 0xd0c2788523095e 0x12044e28c7f1502 0xfac1fe88210ba6)) (q (w 0xaa419a88730856 0xc9e2d484e88307 0x60e41088230306 0x60a19fc5f90d35) (w 0x160c410863f0b56 0x60c2d6881e8307 0x23ac54241839042 0x130c4fb84f11502)))) (q (q (q (w 0x21cc0ca88210306 0x314a0c1c42b07d6 0x160a1a1c4810ba6 0xaa41fe89c5057a) (w 0x16ac411841518fe 0x18cc2d484e9032a 0x21cc21583eb0306 0x1c9424343839042)) (q (w 0x2e3416543838706 0x2084261880d13a6 0xa8a1c8c3eb10e6 0x14840e781d5171a) (w 0xf6e1f588731042 0x6dc24dc01f06dd 0xcd406a851b8ba6 0x18fc2d584811046))) (q (q (w 0x121c1c8858307b6 0xeac2d4835909d2 0xe143d483250706 0x174c21582a90306) (w 0x2d2206ac1951042 0x5fc28d41838ba6 0x9b20c1c3350306 0x203a0c5c1930316)) (q (w 0xc963c289090b3a 0x167a1c1c02106dd 0xbf41b443918b86 0x2f3c2cf43698ba6) (w 0x122407b451b93ae 0xebc06a88210b5a 0xc9c41044898766 0x208a244c489064f))))) (q (q (q (q (w 0x122641084890b56 0x208443980d50519 0xf6e1ed8524851b 0xfac146858b8a46) (w 0x165e5cb83c6851b 0xe1432683bb18fd 0x159430a85cf08ea 0x65431f859705da)) (q (w 0x176c411842b01aa 0x130c2c184cf099a 0x21cc2d483eb051a 0x16a42cb44759042) (w 0x1334261847507aa 0x3540ca8821051a 0xa362ed887307d6 0x160c3928a3109d1))) (q (q (w 0x21cc1f585d30986 0x13a21eac63f066a 0x21cc06a88690686 0xc241e343439042) (w 0x160c31384a505e6 0xf5443484870686 0xa3427184f10c7e 0x21cc1f580d51042)) (q (w 0xa362ed88230856 0xb2a184c5c313ad 0x159c26185a702e6 0x21cc184880d13ae) (w 0xb2e1f580d51042 0x12bc5e7848d18fd 0x120406a81950a46 0xc9c16585830c7e)))) (q (q (q (w 0x31fa184c3eb051a 0x3540ca8bcf0c9a 0xe141f583db0b06 0xb2c31f88230612) (w 0xcd406d85db051a 0x176c41184890c7e 0x138c30f863e81b7 0xc9c165858301b6)) (q (w 0x36e2e985db1046 0x1962146c4c313a9 0xda2165c6630bf2 0x189c2c1863f066a) (w 0x13a2184c3850c66 0x12bc31f85a916ee 0x20844b8852b0b06 0x76c184887307d6))) (q (q (w 0x206c41180210596 0xfac06a88210856 0x13a2184c87301b6 0x160c31f83b90306) (w 0x18cc2b286270a36 0x3540ca8821070a 0xfac0ed88730856 0x14a427183d48307)) (q (w 0x76c0c183eb0a56 0x208c63f80210596 0xc2406d83eb1036 0x18fa0c1c8210b56) (w 0x6561b98823066a 0x176c0c185d305fa 0x21a424389ce8597 0xb2c2c14309899e))))))) (q (q (q (q (q (q (w 0xfac439830918fe 0x652165c82101aa 0x174c1658a4905ea 0x65606a85db0306) (w 0x13cc2ea8565129d 0xc9e06a85268597 0xc9c15184f30b15 0x65443983eb1042)) (q (w 0x296c3d3815c832b 0x120417f84db09c2 0x13a4649846708de 0x207c19a8725017e) (w 0x174c2e885ad0c7e 0x60c28588210b6e 0x176c41180db1036 0xfac2618583095e))) (q (q (w 0xcfc44e415d90e6 0x6520c1c823016e 0x3542cf415d82ba 0x119c31f40d590e6) (w 0x35426684530306 0x10ac43983eb1042 0x176c41180db1036 0x5742e2815d0872)) (q (w 0x2fc21840d59042 0x35606a82a881b7 0x2dc427981cf1019 0x5764eb85670612) (w 0x57447981a102b1 0x189c18484970ace 0xe44291415d93ae 0x86c27981588307)))) (q (q (q (w 0x5620cac183099e 0x73c0c184cf0436 0x60e54881950a52 0x1ad20cacc390151) (w 0x35416180d5105a 0x60c1d28a93070a 0x1ce210dc27d032a 0xa8e06a83a51526)) (q (w 0xa8c3b08c8d11e5 0x86e0c1821b0466 0x1bfc37388fd0d45 0x8cc28782a381aa) (w 0x23cc2b285ad0b46 0x2a4c1c280d502aa 0x30ba154c195074a 0xe1406a82a90a1e))) (q (q (w 0xb3a154c3a51526 0xe8447984530aca 0x60c10d82a9040a 0x5445c488f28437) (w 0xc2606a8c328553 0x2a440c182a90435 0xaa624b8c6e8437 0x117a193c0d518e5)) (q (w 0xaac06a82a30586 0x2a542d585ad064e 0x9f40ca83a51526 0xb3c2d182150466) (w 0x60c10d84390552 0xb3e28287648437 0x8942ea814101f9 0xe9401681b902b2))))) (q (q (q (q (w 0x26ac54a82050742 0x944122859f0a42 0x60c10d82a90b46 0x16b429c86e08307) (w 0x175433f869d022e 0x168c266823304a2 0x2a445b884f30b3e 0x25462742a9952a)) (q (w 0x157468785ad0dc2 0x60c37c80d50552 0xc74252415d82ba 0x65461942a993aa) (w 0xbc456432781aa 0xa5e14b80f6867f 0x96434081190e75 0xce435c42598d3e))) (q (q (w 0x1cec09281150d02 0x1a040eb82968673 0x404196869f0232 0x75c4a642978e76) (w 0xa5412c432d8202 0x212c0f182d905b6 0x40414b8cb7065a 0x3dc19c86fa83c7)) (q (w 0x310435c41e383c6 0x197c08e869f0226 0x4040f1873b199a 0xcd428384588227) (w 0x78e263852a823b 0x1b1212cc06701c1 0x1a5c35b86bd1932 0xcb610a8af6852f)))) (q (q (q (w 0x30ca19cc2551945 0x15245cf434389fe 0x14ac1bc84a886d3 0x141c1e943918372) (w 0xa6c14c8158878f 0xffc200862887ab 0xfae2f5861687b7 0x30ca1ffc0d5085d)) (q (w 0x141c1b7442b8a12 0xbd463b4431866a 0xa2c26c826c88b3 0xa2e2d8878d0dde) (w 0x3ac61c810711f9 0x11d61e58c3288bf 0x27e466382150459 0x8b2244c15f0eee))) (q (q (w 0x1b140ca8107146e 0x16b43cc82710196 0xa6c35582930e12 0x343423a41078912) (w 0x1cc45af875684e3 0x21743a2801f0b66 0x9c40ca830101fe 0x35408385b10f1a)) (q (w 0x5943c284890526 0x2e7452b8194820f 0x41c0c2827b0442 0x6c407f819484e3) (w 0x331c116827b0482 0x57c3bb827113f2 0x9143054271820e 0x1ddc4fc8cc7045a)))))) (q (q (q (q (q (w 0x88411b84ea8913 0x12240c2827b03d6 0x57c2d883cb04e2 0x9c608381650b5a) (w 0x11d406a824b0679 0x59468680b10913 0x16b408381850b62 0x3434244822c820f)) (q (w 0x1ddc08389f90b62 0x41e2d6815f02ca 0xf22244cab50161 0x8dc11643c98496) (w 0x6542d883c9000e 0x9c406581070bae 0x41e0b285ad0f32 0x6d4157819d198d))) (q (q (w 0x9346634271842a 0x41c54742af8486 0xf261238326820f 0xf22246c08b020d) (w 0xf2624685b11a12 0x82417a80ef0e89 0xf242ec83cb0956 0x331c0bc848d0d8a)) (q (w 0x1a3c0838223044a 0xf2a157c797055e 0x41c11285b10fc6 0xc9a1e4c2af029e) (w 0xf24104808b19da 0x88c11282af0482 0x93c66342af820e 0x2eea157c2af048a)))) (q (q (q (w 0x41c111822504e2 0x2c4111c2af030a 0x88c5ce832684e3 0x9cc11581650796) (w 0xcf40198d0904e2 0x9d411185ad0b62 0x9c61118bd88067 0x5941e58489064d)) (q (w 0x3424045803304e2 0xce08382230b62 0x88c61987ad0795 0x15ec06a8195020e) (w 0x1e54083808f0e8a 0x87466342718b62 0x8ac0af8b930912 0xcc52b810700b2))) (q (q (w 0x22c13840338446 0x30ca019c1070066 0xcc37780450b12 0x21ba083c5ab1a1a) (w 0x331c24e84af151a 0x57c0ad822511c2 0x23841098cc68447 0x21bc1258b93045a)) (q (w 0x1e542408d0d0446 0x41c2da815f0f0a 0x88e019878d0796 0x2e4c4708567198d) (w 0x16d411180070496 0x57c1e58033020e 0x35416386b4820f 0x15dc6194223832a))))) (q (q (q (q (w 0xabe65d86fe84e3 0xc9e0a684f31151 0x29a219ec1d5164d 0x15e402a43c9848a) (w 0x125e201858c891b 0x4d45c144a58e8e 0x2b401c80aa8957 0x136606380de8073)) (q (w 0x1386619848d0ec5 0x6d4274c1cf02b1 0xaba03ec1f300fa 0xe4c34286bd021a) (w 0x7ce44b8762821b 0x30cc157c57b00a9 0x13ae68e87668727 0x1af228dcd0f1865))) (q (q (w 0x263c3b345279736 0xfc4188455d88fa 0x160e04a8c328acb 0x1b9a2c5c16b1255) (w 0x15b225bc6b1096e 0x1b7a2a9c55317ca 0x1bfc21f85b107ca 0xabc2ec819501aa)) (q (w 0x10fc1f2456d8d6a 0xabe2d882ae8b3f 0x170e2be8b230dd5 0x1b9c21f8d230b19) (w 0x1bcc06a85c304a2 0xabe1f182af0aee 0x18c22e1c2451941 0x9142e2c1f70ac2)))) (q (q (q (w 0x182e0b28a248bb7 0x2f3451d81f10b7d 0x1744690864b088e 0x15f42bd83e304c2) (w 0x167c3b141f18aee 0x15f42e885dd0bb2 0x3f22dfc57d0d82 0x1856016881500ae)) (q (w 0x29a230dc08b0035 0x3040a0461f813a 0xb407e885d0c3e 0x29a230dc01b0c36) (w 0x175c30d80070496 0x2ea4691461b8036 0x1a64372805d16da 0x11459980cd0fda))) (q (q (w 0xb442e80fd0202 0x22c07e812b0692 0x186e00d802d0c36 0x6c02280cb0dc1) (w 0x187e00d80ff0c36 0x254c398862d0a49 0x2dc439b8727034a 0x16cc240869d0152)) (q (w 0xf5453a82150b5a 0x6c42d8827b0e66 0x17740ad815f035e 0x1b84397872b0bc2) (w 0x1cb4118861b008a 0x32c0fd8b9d1082 0x11430d86e10c3e 0x6e00d808b0036))))))))) (q (q (q (q (q (q (q (q (w 0xa44003816508b9 0x16b402b85b104f6 0x3ac0ca826f0bae 0x186e11282270036) (w 0x89430d8ab504ea 0x186e00d80eb032a 0x6542eb8ba3000d 0x7ec30d801b01d6)) (q (w 0x187e125892a8c37 0x6542eb862d800e 0xfa318c01b01d6 0xe0404788df12da) (w 0x29e40d781ab02ca 0x9bc1258b93043a 0x18fe2eb8195000e 0xe8c45e83f112d9))) (q (q (w 0x6bc0eb863f053a 0x15842b4821d14f2 0x59402286e90ace 0x175c003824b1726) (w 0x233a14ec19504de 0x34642d786ed1a56 0x2bf447081370dea 0x57c5c98549053a)) (q (w 0x1c125863102ca 0x114370826f0dde 0x3ac2eb81950c36 0x84c22e429d8036) (w 0x364484822f045a 0x16b42d880070496 0x3ac0ca829d04de 0x34621d1c5d70036)))) (q (q (q (w 0x57c2a08afd11c2 0x2424117822d0426 0xe8c003824b01b2 0x3ac0ca826f053a) (w 0x6e02285d70036 0x2ecc4708541046d 0x364484815f0426 0x92c2c0822f045a)) (q (w 0x2f3435b426f800e 0x7ac11381b301ea 0x2e8c1b48b928367 0x9f40cb872f0366) (w 0xb6c16a87370d3a 0x92c0e588e1026e 0x1cc4370826f000e 0xa7600d8c328367))) (q (q (w 0x1cb45b88561091a 0x5940af8b930f46 0x6cc39880070496 0xda655384d28367) (w 0x1c12581b31255 0xe8e5f581588367 0x1e2a1f8c0810279 0x134e2be8ce30b7e)) (q (w 0x1aac3cc84470515 0x16bc362875718fa 0x212401583f08517 0xe8c09b81971216) (w 0x2c8c45984850bb6 0x1c12582d505b6 0x171c10e8d1887e3 0xb541f8892b1726))))) (q (q (q (q (w 0xfc6003824b1646 0x237c01f896d0fa5 0x1f44003824b1166 0x6ac0d78d190ad2) (w 0x92c11381651726 0x1c125892b000e 0x2e4c2b38844807f 0x92c459803f0c5a)) (q (w 0x1584422403f800e 0xfc3178ba31726 0x6cc1f881d10396 0x92c459858104de) (w 0x171c5bd403f800e 0x91c0b5816305aa 0xfc2c482471256 0xfa0b1c03f10de))) (q (q (w 0x25641b441b390de 0x3645c985a90656 0x3662b38a8d15d2 0x23843d2826302b1) (w 0x6cc12588b302c6 0x2e8c19589de82c7 0x6ce0fb8c5f0672 0xfe01f81630b11)) (q (w 0x15520b1c86d000d 0x2f9440c887713da 0x92c0ec82da83a3 0xf342988512844f) (w 0x9ae21f80bf04d6 0x69434e818f0a51 0x16d42ed8159026e 0x2f943948c250e4e)))) (q (q (q (w 0x92c591848514f2 0xfc0ec8553000e 0x63c2d7851a831f 0x2c8c396818d0036) (w 0xfc2a980070496 0xff45df8bc2831b 0x4b434e87370c2e 0x1ca40c686b70262)) (q (w 0x89c080824b17ca 0x24bc01f8553000e 0x7642a9800717ca 0x30540dc418d807e) (w 0xc9c62b8165090e 0x1c0ac886d0b52 0x3094120824b048e 0x23845f7418f83b2))) (q (q (w 0x9060158380844f 0x27c2b2898d027a 0x8b426683c913f6 0x318c196821d053e) (w 0x63c59182db10c6 0x23ca123c16303b2 0x2b2137c5b50abe 0x173421b83e100ae)) (q (w 0x9bc2d783d70ade 0xe741bb841f13f6 0xac2948cdd0652 0x65c48581a51092) (w 0x58c1238159026e 0xb6c4318c25044e 0xe8a0c7c1d9031e 0x30940c7814f029a)))))) (q (q (q (q (q (w 0xfe01f818d03b2 0x6ac058418d8b5a 0x57c0ac82911806 0x22cc52b81fb0456) (w 0x6340b1818f8496 0x133c295403f807e 0x60e5408182831b 0xd1a123c4951131)) (q (w 0x29c06a426f86ca 0x5765f2815c814f 0x5f2193c24312bd 0x140c152417d83ce) (w 0x7460e880d4854b 0x6a194c9d90035 0x1404401432b92fe 0xe2f880028673))) (q (q (w 0x15c20c4c41d0311 0x15ec619434784de 0xdde2be842a86d3 0x303a1e4cbc10035) (w 0x1141f243cd805a 0xf862fb86a087af 0xd9a00cc5f90031 0x81414343678ba6)) (q (w 0x7862fc81e0840b 0x143205ec0450179 0x3541624287808a 0xade15b83e58576) (w 0xa19cc5750671 0x17bc18f40038b02 0xfc62f38454863f 0xc82131c24504c5)))) (q (q (q (w 0x2f4c5d243218112 0xfd222ac72f0f06 0x22c01743f58a86 0x173c0dc8355007a) (w 0x291c27981650c16 0xe8c166835598ae 0x352c0ec8bed044e 0x17c40e88761090e)) (q (w 0x58c2d485ad10de 0x89e01f8365000e 0x14a40dc803d0755 0x76452981ef149e) (w 0x124c0e8803f06ca 0x1724003886f17fa 0x1dac11382cd82c6 0x2fb41aa8158844f))) (q (q (w 0x352c0ec82cd0542 0x121c24982270be2 0x16a44378bfd03a2 0xfc1b2800702c6) (w 0x17a42fa876c800f 0x1c125858a82c7 0x16044498a7e83a3 0x2ef2113c0070496)) (q (w 0x2a9a150c0070496 0x362166c95903ee 0xfc1b28227029e 0x23840b180070496) (w 0x17d43b680070496 0x238411340d98bd2 0xbc20b1c0070496 0x16ac65787570fb6))))) (q (q (q (q (w 0x1c2c0803f0ece 0x36437785b701a6 0x34e2c480d90066 0x1c12585671725) (w 0x5ac0e582a081b3 0x36606c82a705aa 0x92c2fa85890d46 0x1622113c0d3000e)) (q (w 0x92c11386ab01b2 0x98a069c0d3000e 0xd940a78ae9059a 0x92c1178ba3007e) (w 0x16240b180d9800e 0xa4415040d381a6 0x89e0038ba114f2 0x74413188e10541))) (q (q (w 0xa82153c0070496 0x366470816501b2 0x3620b1cbed02c5 0xa9c0e880070496) (w 0x1e9400340d982c6 0x74630f800682c7 0x1cec3a681f118b9 0x23c4d4876d0dce)) (q (w 0x8b407a828b052e 0x4dc2a085af0d62 0x87408083a308ba 0x6bc53c82db044e) (w 0x36406985811126 0x57c01f83650bfe 0x58c12581d116f6 0x242c53c41f1800e)))) (q (q (q (w 0x1c0d982a10396 0x7c40b181d102be 0x72e22a87428367 0x7c637a80450c11) (w 0x7440b181b3020d 0x72c1a581f0820f 0x10aa0e5c36508fa 0x72c3738763008a)) (q (w 0x1f4419388af020e 0x1dc0de81d70912 0x8dc10e822d05aa 0x36406981b308ba) (w 0x58c1258b7b007e 0x335a069c1d1000e 0xe0a06cc42f06be 0x1232083c365180e))) (q (q (w 0x63c00341638b5e 0x12340f9849c831f 0x56c25785c50ed2 0x2244431820d065a) (w 0x12143b1803f06ca 0x1c12580d31646 0x25040ff8b088367 0x3d4079822d0397)) (q (w 0x293c1d581ef0fde 0xb6c0d28529007a 0x24bc0d982a11216 0x1c125886317ca) (w 0x63c0ec803f06ca 0x62458741d181a6 0x74435e813d13d2 0xe1401e803b0cc6))))))) (q (q (q (q (q (q (w 0x4dc48581a50a52 0x1d8c49781b30542 0x2f9401f83651122 0x76416d8b2310c6) (w 0x6ce003824b01a6 0x7462f5844d0245 0x1d2c35c865f0d3e 0x199c0e886a683e3)) (q (w 0x7c20e8c78b0d82 0x4f40c481d108d6 0x14a41c2803d0076 0x4dc48581a5003e) (w 0x218c5f2803f029a 0x92c0ec8b2305b6 0xee06981b3000e 0x1f443a583eb0d3d))) (q (q (w 0x76416d810117ca 0x1c12581b301a6 0x108c17688d2826f 0xf4294813707c6) (w 0x27ec1fe809f027a 0xcb410e822d099a 0x218c5f282b118c6 0x92c0c781d905b6)) (q (w 0x4de01d80d3000e 0x29dc14f833f0541 0x218c01f8365026e 0xec003824b01a6) (w 0x4dc0c381b6826f 0x34c0c781d90076 0x25ac46985288077 0x27ec048842305da)))) (q (q (q (w 0xcb410e822d099a 0xd94485815918c6 0x218c2c08893007e 0x4b447781310266) (w 0x63c0ec82db0076 0x34c003824b17ca 0xeac0f781ca8263 0x6942948a4f0fde)) (q (w 0x3cc1168c630542 0x4b4477813101ea 0x218c16d803b0266 0xfc1b2818f03b2) (w 0x1c0698be50496 0x1b042be86b8800f 0x1af408386628077 0x1baa01fc7650e52))) (q (q (w 0xffa069c57d09a6 0x12ec37340f3800e 0x4b60d180e281eb 0x4c64e88175164d) (w 0x2992099c0bf04c9 0x4cc3c941379996 0x1cdc365875d0dea 0x3c6078875c8267)) (q (w 0x30cc1ee8c770915 0x6262dc870c827b 0x19520c7c0070329 0xeb20d1c6c5038e) (w 0x1ef429b41a58106 0x72e21787288367 0x18da0e8c43f0e6d 0x20c03141f187fa))))) (q (q (q (q (w 0x7460e8872683e7 0x13a2106c7bb0df9 0x14243c4421d83aa 0x2a418442278e6a) (w 0x92e0f58840846f 0x9961ec87a915e1 0x181207bc00701ed 0x46c331428b87fa)) (q (w 0x34606886a30dfe 0x63208dc38d0ddd 0xcbc056418d83aa 0x10bc1c48558852f) (w 0x8f4364429f8b1a 0xc5c06b42a18cea 0x93404083ac81af 0x40416b84090012))) (q (q (w 0x43414a8cc2854f 0x155c08642958d7a 0x2cd214ac2950202 0xb5c16c82910526) (w 0xa9c14a41d783ae 0xa540eb84088523 0x19c26c41d78202 0x21ac59a80110527)) (q (w 0x75c0808295064e 0x166c2a341d78522 0x28455e81ff061e 0x7fc1e181e5090a) (w 0x99454340a1957a 0x13fc37642658986 0x33f461942918dde 0xa9e0188194852b)))) (q (q (q (w 0xac634e85070d51 0xb0c28780d70b19 0x35e1418045102e 0x49e3b581270cdd) (w 0xb3667e8b650fcd 0x25c216ac52f1511 0x1ad216bc80d06b2 0x105c1fb42d9800e)) (q (w 0x187407a42db8772 0x16ea07ac0d5058e 0x47c33d42f18bd6 0x1a8a184c6730d0a) (w 0x12043754317822e 0x484619432f8dda 0x33bc19fc0a901aa 0x2a3c2d888f902ca))) (q (q (w 0x15f411b434b8122 0x5ec4f8423786ba 0x16bc2d4820c82f7 0x3541b2829c841b) (w 0x100c300429d800e 0xd6620183e886ab 0x3da1d1c5b1090d 0x5e426b40d381a6)) (q (w 0x25243624179894e 0x71c38343ad8d96 0xfd452543dd8cd2 0x21a450582f3063a) (w 0xb5c5408a0f13ae 0x11a218ec4c3184a 0xee44dd43f5899e 0x19c21ffc2e9082a)))))) (q (q (q (q (q (w 0x311c1638799038e 0x1db220bc5dd0ba2 0xf4437e44238b52 0x115667387628857) (w 0x63c0b28c0b090d 0x28941538a1288bb 0x63c22e846982ca 0x11a222ec01b06ca)) (q (w 0x11a6243801b06ca 0x63a235c0c1031d 0x1542235c46b11ae 0x11f600d85d7087e) (w 0x11ac01386570dce 0x11ae0548045031e 0x562244c08b031d 0x37412281b1020a))) (q (q (w 0x7ec5ce8a8f1772 0x1cec3b48761165a 0x11f4057865081bb 0x197a23ec43f0bae) (w 0x37423e87430652 0x3fc07c801f0202 0x109c2d884890cba 0x2774180801b06ca)) (q (w 0x11ac054818f0186 0x10fc09280ae81bb 0x1d0405485d70ec6 0x3744ee868b08ba) (w 0x63c23580c30602 0x220c1ef40af88ba 0x109c3a086a70f06 0xc04057845d0036)))) (q (q (q (w 0x94a061c5b1031e 0x37600d82fd0bba 0x17740da83190a49 0x136c27182c90bc2) (w 0x1d1c24085e10bae 0x2d82129c18f0602 0x94a164c2770116 0xcd414780c30b62)) (q (w 0x111c5a180330592 0x63c18087430152 0x8cc5ce42538036 0x63c054811704a6) (w 0x63c18082c10d02 0x2bc0c783010d3e 0x8041c38ab884a7 0x143c17b80030b4a))) (q (q (w 0xb841d8876918d6 0x175c19a8bdb08ca 0xa3c22e801b0bba 0x2f4c32242018152) (w 0x1dc10087650f1e 0x2e4462a8101025e 0xc0401380fb01fe 0x16dc35885b1031e)) (q (w 0x8061298427015e 0xb041d980dd0415 0x30c2d8818f0f1e 0x193206ec253015e) (w 0x2f6c1d9876919fe 0xd9410080dd066a 0x2bc2db86b10b62 0x6c0618253084e))))) (q (q (q (q (w 0x1aa432986ac8187 0x109c35882530186 0x16c405785b70036 0x6a061c18f0196) (w 0x2cc07f40dd88ce 0x3da06ec18f01ba 0x37400f8b8b0c7a 0xd940c785e10912)) (q (w 0x109c0228d2b0dd6 0x6c19a80af0186 0x11406186ed08ba 0xc2c0fe40af800e) (w 0x5943c440c38f6e 0xed206ec505036a 0x36c17c84450886 0xd9419a813d08ce))) (q (q (w 0x4f605f850507c6 0x7f63b5855b08cd 0x1bcc3cf813d0eb5 0x6542d885a90b5e) (w 0x1c06a877b0d92 0x1cd400f87910f12 0x2d9209ec79b0142 0x1e6c050813d0122)) (q (w 0xb140bf81bd036e 0x1c38680d504da 0x1e7209ec007032a 0x16cc2d68759015e) (w 0x1b8c0dbc0450de2 0x1da40538c328403 0xa3e20183ea84a7 0x1da2160c0a70401)))) (q (q (q (w 0x20c25242c5814e 0x17cc3cd8a0d0d22 0x1e743ac870b087e 0x16b42d9827d1a7a) (w 0x16419e805704f6 0x8043c384ff0f2a 0x8063c780a7036e 0x131c0b081d50721)) (q (w 0x24fc0d58b4482c3 0x1d1c24b879b0986 0x16cc3ac80c3087e 0x13fc3ca85ad0f3a) (w 0x121c05384210f0e 0xd410081850f1e 0x15405381b71866 0x5843ca42018ed2))) (q (q (w 0x1e3c2108c6b09fe 0x31aa164c185090e 0x13fc3ca8161039e 0x586243878f0842) (w 0x9b414280070e15 0x100c56c874685ef 0x10bc1fe815d0f36 0x10843c385070ed2)) (q (w 0x282218cc3850f1e 0x10843c384f10946 0x14a429583950b56 0x15ac2e743198632) (w 0x10841d088f308a6 0x73c63587790a3e 0x84c438433d83aa 0x84e2e787870432)))))))) (q (q (q (q (q (q (w 0x84c22989130f0d 0x7540e78c6b0ef2 0x121c40787868723 0x222419e83910a3a) (w 0x9f418c81d90e16 0xbdc3ce826104da 0x94a04bc2c5012e 0x6dc02a878f09fe)) (q (w 0x8b20dbc0970f2a 0x934023425384a2 0xb161648786808f 0x1e434880471211) (w 0x95c642404780ee 0xff41b684030f36 0xbde10788408593 0x312218cc0851211))) (q (q (w 0x594547433d8986 0xec60b280028723 0x10843c3802d10fd 0xd40db817f0582) (w 0x1084065885c836f 0x28b21dac2c10402 0x6dc059885d0122 0x1e1c21083b50de2)) (q (w 0x26c45341b78582 0x39c06f844f013e 0x61c03381970332 0x2d405f86ad0eb2) (w 0x1de410086f1012e 0x1e1c0db86c7006a 0x1e3c27f87950842 0x14b204dc17f0582)))) (q (q (q (w 0x1d6422784c50742 0x66c0cc80bf01ce 0x1bc40c38097032e 0x27e0bf80350ef2) (w 0x30c3cd843f0949 0x16cc3ce833d0eb2 0xd4033809f0b5a 0x1e540db86c7014e)) (q (w 0x1e1c243878f09fe 0x1d6204fc2c10842 0x6660db86c70c9e 0x66423c828f0e8d) (w 0xcf41d7844d0f36 0x1a42d680630f3a 0x1e5401a82c503f2 0x1e1c04d878f09fe))) (q (q (w 0x27c35682c10842 0x1bc405a809680c7 0xd404f86ad00c6 0x13fc3ca81b70d8e) (w 0x18e0bf82c10f1e 0xdb423682f50205 0x121c0db86c700aa 0x1a616087870d22)) (q (w 0x26e3a3830b0205 0x1e1c243806300d2 0x1e1a031c2c10842 0x18c034c2c11056) (w 0x27e3c382c080c7 0x1d643ce82c90c6d 0x1bc406785ad058a 0x1d1c034817f012e))))) (q (q (q (q (w 0x18c059803515b6 0x1e3c27f8795013e 0x18e16084210582 0x10841fe82c90d7d) (w 0x1e54031878702c2 0x1a6160878f09fe 0x25e27781af0f6d 0x1540d78b5507d9)) (q (w 0x25c3a3804700d2 0x1de424384210402 0x1b1c031816102a6 0x27e1608787036e) (w 0x6661f688d1085d 0x25c3a38047013e 0x1543bc820100d2 0x6dc36380a7006a))) (q (q (w 0x5840a98421090e 0x1a616080630f0e 0x29c01a80550331 0x13fc3ca82c90842) (w 0x5840a980470f1e 0x1e1c0db86c700c6 0x147425440978582 0x163417a84390426)) (q (w 0x9f4142879d07da 0x11c04b81af056e 0x29c01a80550592 0x121c0de81b70d8e) (w 0x1c2c3c3816102a6 0x1e3c27f879503b2 0x1a437880630582 0x121c21087870136)))) (q (q (q (w 0xc3201ac7690582 0x11e43e8165164a 0x15600380cb0695 0x5e408183790a51) (w 0xdc2031cb2302ca 0x18c09086f91532 0x40c17a816502f2 0x1c5918487003e)) (q (w 0xdcc1ba8b4680c7 0x1c1c0b286f9144a 0x1a6003810305ea 0x18c2c083431021) (w 0x1c1c24c80a901aa 0x1a2031c007090e 0x217c430859d0f6e 0x2c8c5ff80630bb2))) (q (q (w 0x203c0b2801f035a 0x1bea031c007090e 0x25e3db80698726 0x9dc0b280631625) (w 0x16cc2038bf880c7 0x90c37d870d0cf6 0x1c59d8209048a 0x61c04089388137)) (q (w 0x64404d809f800e 0xbd4031884110e2 0x59401a84870206 0x13fc10480688137) (w 0x2a406a85811022 0x18c38381650932 0x18e04d8007090e 0x1bec33d80ef0d69)))))) (q (q (q (q (w 0x217c04780810116 0x121c08182f50e1a 0x23c034409b800e 0x13fc00380a901aa) (w 0x126404d85811022 0x1a600384870e0e 0x13fc15280970df1 0x8740e687090cb2)) (q (w 0x2424420820f167a 0x6d4098801f00d2 0x40c17a806310fe 0x1c0c05480d5090e) (w 0x18e003870702ca 0x16a4387856d17cd 0x1c1c06a84ff1866 0x19ec08580a10df6))) (q (q (w 0x18c0ff88410102 0x1c054802d0d6a 0x6841bc887c80d3 0x170c261824f02b2) (w 0x165457c83ec812f 0x25c3868577080e 0x8cc33d80690e12 0x21c437d80770102)) (q (w 0x3540ff80a11082 0x1a603180070e06 0x5940318c0b005d 0x1a6003865900d2) (w 0x59403485b11625 0x23c420406980c6 0x74c59e806303ee 0x25e0348007039a)))) (q (q (w 0x1c3404b82710df5 0x13fc0fb8871048a 0x7340e98709167a 0x1c1c05480d503b6) (w 0x25e0348063000e 0x1c2204dc5b1013d 0x91c40685a91436 0x2c8c383809b048a)) (w 0x11fc420812102fe 0x18c0ff8209144a 0x5940dc802b036a 0x26e0038069012e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15436030049),(2,8892357580805170086086),(3,193),(12,292188005004818560955529494560),(13,639039),(14,83572547919905),(24,118209916428351),(25,16107659376),(26,1982578),(28,65288783350142316842197135),(29,1035945572643561502),(31,65894057939203571701252176),(34,516155),(35,8560329699376321921169),(36,7674777876552794341512),(37,1094496220117393614),(40,136347495817319),(42,118210050646080),(49,16242237504),(50,1139516820207960209),(52,15503327296),(57,37887480728195765903539943364824760456),(58,297137347494716231541116469282),(61,675572933414297626),(62,8892357567059395428518),(73,1117024664419303521),(74,15436726383),(75,15503597632),(76,869282149592932502),(77,15503523904),(78,12416393279),(79,1116994974585806999),(80,16309215439),(84,12885426239),(87,8389353535),(88,103366643876010),(93,117570471193471488694116358),(94,45339440894798428784295962),(97,8523413695430796107947),(104,105563586428961),(105,623991301078203788449511563296),(106,1572993),(107,174241189181089337212774003788819126788122),(108,41875022679252493376850969499678523424),(109,409872651033993247),(110,9150377787560897142891),(114,8486466153638326837385),(118,2393596707545812392726497765933087),(120,1135026961186938955),(121,53332220182560),(122,475425195744571289917301653552),(123,14362820694),(125,87971601793169),(129,15503999174),(130,102815948423325),(131,539775106536500823482161160209),(134,105563720712225),(136,86871082803233),(137,14362001441),(141,8855274878243026100282),(142,3948040130970779901969),(144,113262583472192),(145,4722803382616336883729),(147,1116971880478679073),(150,5111711971772808855189187672096916),(153,76170370343981563794915410),(155,614074480144479855103802032160),(156,9187573055923462799541),(157,1117024663345430617),(158,41210733355903205834535843832631918618),(161,126454441304094),(163,126456723005504),(165,14429937848),(174,1139547611097399374),(177,14697816167),(179,576525630670954558),(187,9187347845151808798750),(188,9150666051479267647654),(189,15637545097),(190,1085494515131949201),(193,626472924403031012219519860928),(196,1116998271308333089),(197,59927343505434),(198,136905372598441),(199,1294399),(202,12886196287),(207,1121528813870031014),(208,1121528813870252205),(209,8855148803290908991518),(210,7932928700348474990728),(211,9335151509363249029277),(212,131956831281248),(217,68916704736807853516595336),(228,277328793864097631546246447120),(229,7600635067504519659552),(232,9298140911124588765262),(235,842260001467932702),(238,119860660584590),(239,119860592762970),(240,309521583406471128460841713695),(241,1085494517749383337),(242,133606166683855),(244,981890282486972449),(246,136904701452441),(247,132505983885488),(248,977349845126438944),(249,7933045805483725889684),(254,623996741243968672480618995738),(257,4206308040108019122216),(258,623997044361407791259945992392),(260,14429864102),(261,7084265882417462706326),(262,1094480269077618752),(267,616563661211444419718603727052),(269,76473745654660274002067614),(271,1135024762164027481),(273,7084261323835139424286),(275,1117019165250486383),(283,8486430120989661257792),(285,72844864947206170053116046),(287,126458535796942),(288,114363102445713),(291,130304208887976),(292,118208238706751),(293,15503376435),(297,136901144289430),(300,8117288054694580789388),(305,9335174029561080225960),(306,623997044361412295409798979784),(307,15503999145),(308,32989308665898),(309,37783175050993310567456799),(310,32989308600346),(311,16107036751),(312,576527280139591742),(323,69821000682463438163107872),(325,977334451627892765),(326,75264524642109967228846280),(328,131953878491194),(329,6936818032816577257612),(330,9150675058122189291582),(331,70427898891316682393043092),(334,13892501614),(335,8275540068722560238990303989088288),(336,9150296712868308394014),(337,58035302232911942928236576),(339,118210386403391),(340,8560329705974331482318),(343,58033051563499017048899616),(344,113260167553052),(345,968389382431367318),(346,136903627522201),(347,292766964349403167),(348,932332544376094865),(350,75264524642109967430238414),(351,10671562897),(357,76473745654651475627057297),(358,1117019165250732151),(359,7449927776),(360,1117010367815032890),(361,69518990471412669339074625),(362,9298280541962477576307),(363,1121528813870227632),(364,10603724830),(365,1094492921246458006),(370,126456320352314),(376,563013732344275036),(379,127006009630870),(381,4612194984015327404091),(384,118210050646079),(385,12027736550504451858438),(388,864776900562919448),(391,16309215416),(394,6862603176618752426010),(395,702614322790277145),(396,127005942341785),(398,9187573055923462791344),(399,544997684231733304),(400,1121528264047386777),(401,15637749902),(402,75264487726098869574828134),(403,1482905),(404,3948040130969706045454),(405,436897546594680849),(406,136904768463029),(407,1035930176594927674),(408,126454307086364),(411,1026919682966642856),(412,544997684231585830),(414,9298280541963484004523),(415,113262583529536),(417,576525631073640510),(419,8854874054577520951310),(420,87421443293329),(422,307042076882487431396084695084),(423,126458467835994),(426,544988887064903712),(428,4464643543925894299718),(430,1035941176878686272),(431,563014831990120510),(435,33551270577037458050121754),(436,576523981604708414),(437,360331405865566222),(439,495439944778072078),(440,495439944778039310),(442,14698610903),(443,576517382991372350),(446,1117019164310954048),(449,4058644027621966602257),(456,15503679638),(458,1085481871889268902),(459,105563317993505),(465,1859771),(470,76171181784504590567866398),(472,11208171617),(475,63475689917244338323857497),(482,1135039612752101545),(483,486447589735653418),(484,481935193411149850),(485,16108011631),(486,1035947775425634463),(487,4722803379867624931353),(488,4612194978517702271008),(489,4058770143805837008938),(490,1026924631440031901),(491,2596420805395902334365444822269983),(493,123314123386405015691821122),(494,864770300876505137),(496,8522904704549994856480),(498,292768064666468384),(500,531473140380483654),(501,563003285641101341),(502,531473140380385302),(503,531472590289027094),(504,563016481593196636),(506,1121528812863619241),(511,9187573049875075080398),(516,105563720744993),(518,14161330326),(521,2434136767347830231678982132613144),(523,623994320662206793621736718368),(527,1121521666105114777),(529,16308469856),(530,72543592668924207797231675),(533,539799890179962280573300899872),(534,50583642456090),(536,481935193277063182),(551,1026942225773822109),(553,1139536064882999453),(554,1035911484024758359),(555,16107815023),(556,60148118291459210752548878),(557,14429937830),(559,4722659249284775665693),(560,544988886527975456),(561,4612122917624390877215),(563,481935743771074586),(564,1089998116302872639),(567,4058639521273291726862),(568,927847086958428193),(569,138554572120160),(570,1080990362997014590),(571,8855419053355559501905),(572,1040451924875927702),(573,2454451369739769685316055043801120),(577,194620672491619),(578,1884387),(579,1982691),(583,86871620321313),(589,644075225222864970),(591,12550717599),(597,65289410557456870878118033),(600,105563720335393),(601,105563317682209),(602,10671595665),(603,9298140911130561970272),(604,13825335392),(606,8486367051903113371681),(607,14462751814677760114728),(608,13282196222757367775272),(616,87421711761553),(618,1117020816129196200),(623,43525941701104616490885152),(624,8929260029965845135422),(629,1080981568514555993),(630,9187564032779745624237),(631,8523422700980246069390),(636,927847086018904097),(637,138554573168812),(638,138554371711148),(647,576514084792041504),(648,136355683942519),(650,136351992184922),(659,1135026963468754974),(668,4722659249284775673885),(678,136354878414967),(679,1121521663957368985),(686,131955220938833),(689,8855301932278463569979),(695,1135041812513849524),(703,15053083661530871677014),(705,1035941172583776318),(706,37783396511001936975593504),(710,576514084792107040),(715,599232500292505204447992463560),(719,21270183506135238876872490277729992735),(734,136353267253359),(737,1121529914053157045),(741,138552290541679),(746,9335151509361906786461),(749,136905506963637),(751,436899747295928352),(753,508960090112655377),(754,576527280475324478),(758,563003285104230429),(765,1751936541212622854),(766,1035945575932575886),(767,131956832059503),(769,15089887040847405711394),(771,9335174029561080512725),(773,127008761364686),(774,14499591248083033849922),(775,3187043),(776,4058765631409378418702),(777,97867206434879),(778,13892845727),(780,117655663566870),(784,3187015),(785,14647165200672710262850),(786,14942313105852063088706),(787,9335174030110903435477),(788,15052993570294320398402),(789,414381198463688735),(793,1085492868750647441),(794,4722803380417313628177),(795,563003285842886688),(802,4243188036150737166358),(803,680106771759169623),(827,123314123386405014953541657),(828,1892409),(835,4169459609948985540622),(836,810742502202212376),(850,1089998117779652774),(856,138553096110173),(871,14429913269),(876,14497276117),(891,75264487744112721684529319),(896,4722803382066581446688),(911,9187528005632128393366),(926,4612194984015662948369),(976,508960089509019718),(980,125359158403281),(987,1040455773166624934),(988,837722313356206107),(990,1026940026482163865),(991,120410952958111),(992,4722803380417380745247),(993,977334450822586399),(996,1121528813870096557),(1002,1026937277300465809),(1005,8855419025868775497821),(1011,136354878636151),(1012,131956831281259),(1013,1035946125889749142),(1014,87421577068602),(1018,14698152095),(1019,118208171557006),(1021,1080983764786307162),(1023,132506722082992),(1024,118211527385238),(1028,8892366596800853450951),(1031,15571149026),(1035,4722659249834732945440),(1038,4722803382616404000799),(1044,1040449725382910154),(1045,15503589546),(1049,87420771762254),(1051,14430150809),(1053,1135043459901522039),(1054,927838291402932368),(1056,15503605910),(1057,136353804116064),(1062,14315123807345938333762),(1063,1135006073687965820),(1065,1117010367815278650),(1066,1117010365936230430),(1067,1080977170870689822),(1070,113810125045910),(1071,1117025761380720704),(1080,15503655090),(1086,15571148998),(1087,15503540366),(1088,1035941174596984862),(1090,113260301770782),(1094,1116991675178483832),(1096,126457662529632),(1101,125908511481958),(1104,132506722082989),(1105,9334975834338937225364),(1111,133056343752823),(1112,8486340030308973068315),(1115,12550865049),(1129,138554371571884),(1131,10671571086),(1134,9298280542513306992820),(1139,35667554925223303713710118),(1144,517972787932479526),(1145,1085492868750647503),(1146,9298122849998177460310),(1148,13892837530),(1149,4612194960923368357905),(1151,1135039611141693582),(1152,9150566928848098377817),(1154,1117027414004408500),(1156,15503655062),(1158,11409891470),(1163,118207567044679),(1164,118761685672086),(1170,120410416078998),(1173,1507494),(1180,1116998273120706712),(1183,1121528813870399654),(1184,1728696),(1188,563012083009781840),(1189,4243246592293017018410),(1191,1121528812594897041),(1192,4722929492202801815581),(1196,119310837670039),(1201,4612095881731566354463),(1208,1121528813870252208),(1211,508966138433773641),(1216,562985691509030944),(1228,132506655146153),(1233,3800425643785434161174),(1236,508960090381475872),(1237,9187577559523492823249),(1241,136905573990553),(1245,8486475169637500305608),(1250,4243215057748501389391),(1251,563003285842837578),(1252,2515308503280075497729613917339700),(1259,1121530463808970968),(1261,1117024664487215272),(1262,87421711761561),(1265,9150553451042149302470),(1266,8486488679886492393677),(1268,4058644027621698166801),(1274,65289927304959721206308938),(1276,1026923531391565992),(1287,9187573055923462799573),(1289,127008022921375),(1290,596758433233301061579059953696),(1292,16308961439),(1294,76171514199764864455123152),(1295,113811937083551),(1298,1040455773099507878),(1305,138553901154415),(1306,481935193277063238),(1311,990895282853224588),(1312,118211594076231),(1313,7383104138712932523469848743329835),(1315,1139547061341700269),(1318,1121523315976626377),(1322,118761685827737),(1324,12349333659),(1330,508960090113040416),(1332,13893042335),(1336,1135039612752363721),(1341,1121523315238314134),(1342,837755298839748666),(1344,1121521666105204940),(1345,1121523315976560841),(1349,1121523315305537689),(1350,139104932921525),(1351,12550717590),(1352,139104932790453),(1353,105563720646689),(1354,136905372663977),(1355,508966138500882511),(1357,136905506881717),(1358,8892393620597372199057),(1368,7859258829188887683222),(1369,123616834470152191827386402),(1373,14497276114),(1374,16309223639),(1375,436899197137412125),(1377,76171514199763214113824972),(1379,8523377664984039940300),(1385,806209212203679826),(1387,66499000698578623949652111),(1388,127008090284239),(1389,127008023109787),(1391,1121528812259319953),(1392,10738720922),(1394,136903627759817),(1402,136904432885932),(1406,837768498281513018),(1409,4612122917624928018464),(1410,4722659249284574347289),(1413,4095614081911188873233),(1414,132502560841870),(1416,7084252339176946802713),(1417,12483608718),(1418,102266393952422),(1419,16979951787),(1420,132502292406414),(1422,4612194984015663161404),(1425,1892536),(1429,66498447071048940483936400),(1433,102815008735374),(1435,98967590600810),(1438,864790096045736000),(1442,1135039612819210412),(1445,11141382303),(1448,1507497),(1450,127008760971335),(1453,842272647530389658),(1457,118208238706845),(1458,1094501167718318230),(1459,118210050654367),(1460,1135039612819472525),(1464,927840490828922958),(1466,127558852501670),(1478,9335174027362191507637),(1480,102815948218510),(1483,1035946675981107400),(1484,131957033476281),(1485,9298140884736309698590),(1486,12550865055),(1510,562982392370028573),(1512,563012083009683516),(1513,117657945587801),(1518,4722929486155488034848),(1519,481939042305957930),(1522,139104932995265),(1524,569508637365048019613859307578),(1529,10738720925),(1530,569518312424488120049822457914),(1531,15906324651),(1535,130304611582118),(1536,8486484121854260568154),(1538,8486484176286797848718),(1541,16308813983),(1546,8523413690482456576143),(1548,3948017612972643278879),(1551,1035946125621133462),(1553,12349341855),(1554,16175112368),(1559,98967590600800),(1560,1035926881885814886),(1561,70376663924798),(1567,4612122903329330561041),(1568,87971601817753),(1569,1121530463808970936),(1571,562985691509096480),(1575,70376663924795),(1576,563014831989858363),(1578,11342585998),(1586,10671595673),(1587,66498926925102680015872140),(1588,576525631073640507),(1597,9298140877039728304144),(1602,1121528813870317752),(1605,66498483964537087903039633),(1613,539769061058762446553242501160),(1614,1135026959979126877),(1621,9335174030110903369933),(1624,126451824091242),(1626,1085497266461581488),(1628,8855301930079440609313),(1630,711652310518341665),(1635,1080962878159519856),(1636,9150512885652569923662),(1639,810742502202146832),(1642,963857189662777374),(1649,1035947775424913498),(1650,1135033564296872055),(1652,1117012568717582426),(1654,1117024663345487984),(1660,1117019163908300858),(1662,136355684073591),(1667,1117024656970113136),(1669,1080990362393010288),(1671,1089997567486255182),(1672,1040450275608486038),(1678,8855401009271242760281),(1680,1035945572509343772),(1681,7896044216647773003834),(1700,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c12782710e19 0x4840ff82090df6 0x25c59181b90056 0x3540b2806300d2) (w 0x1bf2034c0070152 0x1f2415640978c22 0x152c2f3858e8137 0x2a62d78034814f)) (q (w 0x2132077c1eb10e1 0x2fca085c43b087a 0xaec1848cbd0202 0x16a401a41218d0a) (w 0x19bc01087348263 0x58629785b482a7 0x3520c8c5b10069 0xd0c3cb40d5800e))) (q (q (w 0x6c0288c328333 0x15340dbc0d506ca 0x11043b541d38932 0x1d240c883b3085a) (w 0x1d6c0e9878915b6 0x2cc06380cf0d5e 0x6c5ba847483a7 0x6d40ba81d506ca)) (q (w 0x6643c8417581aa 0x6bc0b885ad168a 0x6c0a6890d02ea 0x21c20a6c0d506ca) (w 0x2c40db878904e6 0x67406e829c8163 0x7ec13d8215111a 0x1e440e9814d0162)))) (q (q (q (w 0x33f40b2845a8163 0x2c605885b10a22 0x3763f3808f0599 0x5940a6c45b0a21) (w 0x37605880dd0b62 0x3fa0b8c0d51865 0xca428a4175804e 0x19bc3c8801f0ed6)) (q (w 0xa520ccc18f004e 0x7ec04585b11082 0x35401685bd0332 0x6c42d8814c833b) (w 0x66461980dd81ba 0xd20a6c0d50b7a 0x59c3c441b796ca 0x934121815882cf))) (q (q (w 0x1e434981fb0452 0x59a03cc0770efa 0x1e4403c87490f6e 0x6140ce86c90332) (w 0x3740a680b10362 0x1e606a85b1090e 0x1d6c1d98b5507dd 0xd42d987b70e92)) (q (w 0x1e4406e85050f12 0x2c40d885b1090e 0x374619814d00f2 0x88a03cc0d50332) (w 0x313a058c6b50346 0x4e40ac40dd81aa 0x48433d41398342 0x53605786f48243))))) (q (q (q (q (w 0x31a20b3c28504d5 0xefc01a419981aa 0x68e2b08034833b 0x15ba0e9c5470069) (w 0x14bc24341d98a5e 0x8062a2803483ef 0xb1a107c53d0069 0x3542c6421381aa)) (q (w 0x87606a8592842b 0x163a111c0d50b29 0x3542c8422981aa 0x9ae1dc8034849b) (w 0xd2138c3bd0069 0x14fc01a42738786 0xa5606a8516851f 0x1702152c0d50b75))) (q (q (w 0x35428742ad81aa 0xb062af80348577 0xb0a0ffc1ff0069 0x35428c42c381aa) (w 0xb1e06a8816858b 0x217a164c0d51039 0x14bc48242cd8a5e 0xc3606a86348613)) (q (w 0xd2194c0d50f81 0x286401a4343941e 0xdb606a89508697 0xd21b9c0d50bc9) (w 0x2a6c01a4393957a 0xed606a8b048743 0x14421dcc0d507ad 0x14bc45743bd8a5e)))) (q (q (q (w 0xf0e2978cfc877f 0x24a1ebc52f1a1d 0x35405e409381aa 0xc3e1878034817b) (w 0x48a143c0d5050d 0x12c01a412381aa 0x81629782048097 0xda21efc0d50e01)) (q (w 0x14bc2cb436981aa 0x108629786a4880f 0x14e2217c0d508bd 0x3541e7445b81aa) (w 0xdde06a8376879f 0x117629780d509c1 0xd222fc0d50b3d 0x14bc46e44658b86))) (q (q (w 0x36606a80d888d7 0xd2236c0d50b05 0x79401a44758bb6 0xa7e06a829e83cb) (w 0x35a050c0a10069 0x3545ee40d781aa 0x996297826488fb 0xd2234c52f08d1)) (q (w 0x83401a44238846 0xb6e16d8034841b 0xd218ec31d0069 0x302c01a43ff87fe) (w 0x18e297806288ff 0xd206ac0d50395 0x158c37740358272 0x91c29486f68273)))))) (q (q (q (q (q (w 0x72e0b2822103ea 0x5940e58b0d0ded 0x3402080430072 0x14c05580ad02de) (w 0x2462006c0590442 0xe615a8089083a 0x169c0068053052d 0x23c43b2400d84a2)) (q (w 0x56c15980f705fa 0xd2c11789410ec6 0x20cc0168909173a 0x2ccc37340418116) (w 0xa8a021c08b008a 0x32c52c80c10466 0x22c07e80ff0202 0x1cea021c043000e))) (q (q (w 0x1d8c2be8579036e 0x614082820a82df 0x22c00386e70fda 0x228c45084168397) (w 0xfdc105859d1502 0x184029857b0e76 0x594420847f00ba 0x8cc016808b02de)) (q (w 0x72c00386ff003a 0x1d84127824502b2 0x10c013804104a2 0x7425c80dc803b) (w 0x93c12281590396 0x10c016804104a2 0xb4277401d8ec2 0x10e2ff81708083)))) (q (q (q (w 0x6c413d827d0585 0xc040fd8a8f0466 0x3fc080814b00aa 0x156065808d16ce) (w 0x3fe37085070dd9 0x1cba0a5c1650841 0x5be04a872d1296 0x138c1e38c0109b9)) (q (w 0x314438241cb82fe 0x1204197878b000e 0x72c2d985ab09ba 0x9a20e5c17f09c6) (w 0x1e2c14284dd0a6a 0x1c142d985ab0dd6 0x1d4a0fac579000e 0x72c2bc81f507a6))) (q (q (w 0x138c0bf816f012a 0xff420389ba8397 0xad43b284b30c6e 0x1d920fac0070eaa) (w 0x7d43c883f1087e 0x16b43aa879309c6 0xb9c0e582770b66 0x66c2d688d305da)) (q (w 0x15242a785a283eb 0x327420182f10f22 0x27141fe8bd30eca 0x1e4c3aa81f50e86) (w 0x66c24a85ad0b66 0x1e0c271817f02de 0x374376416f8396 0x2540e58cb102de))))) (q (q (q (q (w 0x594104814a82df 0x1b603680e682ff 0x39e49f81ab0679 0x6ae5ff851d094d) (w 0x5bc0c3827702fd 0x534372416f8336 0x6445fb414d808a 0x121423a416f82de)) (q (w 0x824188417f88ca 0x1254176800505ce 0xdfc0c382770362 0x5bc469839d06a6) (w 0x1dc42041cb8336 0xa920fac3b307de 0x1a7c3a588f5088e 0x7d60c883bd03ea))) (q (q (w 0x1d742a586b10549 0x1e4123806d03ea 0x72c06180e7078a 0x64413a827703ee) (w 0xbd40d682790b66 0xd84002837f030e 0x234c176839d06a6 0x66c271849509fa)) (q (w 0x160cd8b1702de 0x66c0028b1709f5 0x1b63fd8754800b 0x5c2061c5ad1629) (w 0x11403681310af2 0x39e2d585ad0dca 0x1b920a7c14f04c5 0x5be2d585ad01ba)))) (q (q (q (w 0x2e64104808f1231 0x129c0b7857b01ee 0x4c40fb85ad00da 0x5942d580e70ea6) (w 0x5be2d580e70ea6 0x16ac07381650ea5 0x66e1b480f681cf 0x39e0b780e71255)) (q (w 0x66a0b7c3cb02e1 0x2e6425383cb0b5a 0x66e09881f71256 0x6b60228be90035) (w 0x24ac5cc84a70336 0x4c40fb85ad01ee 0x63a0cdc3fd01ce 0xa43fb40318062))) (q (q (w 0x1745a587eb0282 0x8c420684f70baa 0x93c04882f31862 0x15e43b88007029e) (w 0x105420e84190262 0xf2c0b8859b0336 0x1752014c19b0062 0x15e40b7418f89ee)) (q (w 0xc60cd80310262 0x93c618818f05a5 0x1dc43b182f3029e 0x10641fe80e70062) (w 0xc60cd859b082a 0x3720b7c0070e09 0xc40b781cb8af2 0x2bf20b7c1310796))))))) (q (q (q (q (q (q (w 0x96c12a8a7d031e 0x1b9c36f82f3042a 0x10641fe816f0dd2 0x66c018859b082a) (w 0x30ba018c5ad01ce 0x9540bb8689021e 0x434247806504b6 0x107401480310202)) (q (w 0x8ba014c92b0336 0x12b43db8b9912b2 0x7dc0cd8029094e 0x4641f540298262) (w 0x77c22082b08063 0x43e1d48a9c80cb 0x43a08cc1270e19 0x43e27982cb099a))) (q (q (w 0x5c2093c4f11969 0x49418b416f8a0a 0x49458886fe824b 0xe1419441218242) (w 0x5de2cd8308824b 0x66e3778abf0d55 0x5620fac55d01e5 0x73c64289d70432)) (q (w 0x13fc0b8421983aa 0x9560458390848f 0x1d4405785ad0f01 0x1ba42d980450dd2) (w 0x96e0b880af808a 0x1dd2131c80f0ee1 0x15e40b882698a0a 0x124c248880f1862)))) (q (q (q (w 0x55c0aa8151015e 0x30fc33242758322 0x2cf461281bd03b6 0x5540a8884f0ec2) (w 0x9d613a86e902ae 0x15ec2bc889b0e7d 0x30940ed83ab02e2 0x124c17782eb0a46)) (q (w 0x9d409880af092a 0x203c1348c30815f 0x5540a8849102ae 0x96a057c0af0926) (w 0x2bc3ba877709fe 0x98e2bc826284b7 0x4c4249849104b6 0x10fc054875084d3))) (q (q (w 0x2bc3bb876117a2 0x2cf4134884f050a 0x1ba40aa815702a2 0x124c2488262815f) (w 0x544057877482a3 0x5440c840af84b6 0x2be003825b015e 0x1d8a0a8cc470d95)) (q (w 0x4543844155859e 0x87e10f879e82af 0x1b141d6839b0d79 0x1bd212dc6c30caa) (w 0x74a131c75d01b6 0x152c10f4269890a 0xbca13ac24d0446 0x2bc4044277815e))))) (q (q (q (q (w 0x9f605787bc84f3 0x56214bc0af1439 0x2bc5614159815e 0xa960578a808547) (w 0x113a158c0af0f51 0x2bc20f42b3815e 0xb2e0578452856b 0x23ca167c0af09dd)) (q (w 0x2bc4fc42d3815e 0xbbe057863285d7 0x85a039c0af00e5 0x2bc1ea4217815e) (w 0xbce057833685e3 0x1f2180c0af0fa9 0x2bc0c1407d815e 0x99605782648307))) (q (q (w 0x10201ac0af0069 0x2bc0d94041815e 0x2be05782188367 0xdaa088c1d70221) (w 0xb7c4e341d7871e 0xb741ac421985c2 0x1e84388430985c2 0xb8416e83e8862f)) (q (w 0xcde1c282c8865f 0x78210cc2190e2d 0x86438a41e1887e 0x86609887230152) (w 0x196c01681d70e21 0x1fdc07c801f0256 0xb7c16e80910182 0x19f420283e881f3)))) (q (q (q (w 0xb8416e8bf30252 0x1c5c07c87130af6 0x15ec14e40f98432 0x8642bd832e8253) (w 0xb84171853a83af 0x94c0f5829d8432 0x1014390867d010a 0x8642bd81d70806)) (q (w 0xe402e820a83af 0x1c4c04880f9000e 0xa742b9872103ae 0x3e610c871703d6) (w 0x12820f5c0911081 0xb740f587190af2 0x8c40ad821905c6 0x75c38980f90122))) (q (q (w 0x22c42040f98e2e 0x7ae282871a83af 0x75c38c423181f2 0x94448441d78462) (w 0x1dc20287210cfa 0x1c4c30c83e90612 0x8c62ec82e105ba 0x3e42ec8ad303ad)) (q (w 0x3e610c82e105c6 0x15e40b881eb0e31 0x3e40ca82190e32 0xac441441d7800e) (w 0xc5c38e41eb95b2 0x1c84389893f0616 0xb7c16e85730af6 0x7dc08181650e2e)))))) (q (q (q (q (q (w 0x6540b881d70432 0x8c207cc00701f2 0x3e428387110f6e 0x59438b821903ee) (w 0x6da07cc71b03ae 0x75e13983fb060a 0x272210cc3bb1561 0x8c607c843d0876)) (q (w 0x116a14ec08f08f1 0x4c43cc4117822e 0x9244d180f68563 0xb7600d8007032a) (w 0x92416e8d230dcd 0x2740038045032a 0x1b941f383c885bb 0x1bb409880cd17ea))) (q (q (w 0x3dc24c8ae10166 0x1c0ca80450492 0x4c2124c2dd0036 0xb76003819508d2) (w 0xb7437582491845 0x9260038045032a 0xb7600387f50329 0x92616e82490299)) (q (w 0x1c0ca80cd02e9 0x5d4195865682eb 0x177437383ed00ee 0x11437582fd0202) (w 0x103421b41758036 0x1140ba86e485bb 0x307a0bac249035a 0x6c1b28091054e)))) (q (q (q (w 0xb4200dc007032a 0x3411741ad808a 0x348c3098251010a 0x5d41fe81ad0dce) (w 0x1c0ca801b01ee 0x2a40a6400d808a 0x36006801b8262 0x340ca84690035)) (q (w 0x6545ce800d800e 0x32c006401b800e 0x652022c007032a 0x2160068007093e) (w 0x6c413d82f10415 0x27400381951666 0x214112822102da 0x36022800d0036))) (q (q (w 0x73c276401b86ee 0x2160068170808b 0xb0a04ec4550e81 0x4543b3414d8466) (w 0x1e120b6c7090d8a 0x8cc217416382c6 0x15c0038709045a 0x33c37786c500ba)) (q (w 0x15e06480cd0d56 0x1aac36281090ecd 0x23c0fb8324819b 0x15ec683874506ea) (w 0x33e0b184990152 0xda2084c13b0429 0x34021413b801a 0x1cc413780848087))))) (q (q (q (q (w 0xacc56b4163819e 0x40c4ed84c91626 0x7dc133880f02ca 0x5be0b7878482eb) (w 0x40c0b2837b1625 0x343f48170832b 0x18406788410f1a 0xf2c04241ad80b6)) (q (w 0x1640a6822a845b 0x2141e5828702ca 0x15c47c80cf019a 0x109c0738799050a) (w 0x3437780070e12 0x5d40b7878c80b3 0x15c0d680cf00b2 0x15e2d9800d0152))) (q (q (w 0x58a02cc8410bfd 0x15741e7405780ae 0x1aac1458708819b 0x24a067c0570fb6) (w 0x1d9c0678d110642 0x1d9c3ed8108819f 0xecc0cd410980ae 0x42412981ff03f6)) (q (w 0x2643ab80cf0e8a 0x2774570810100fe 0xaea04cc0570ece 0x1d9c3ed80990aba) (w 0x2b844ee8101025e 0xedc10a409980ae 0x1c2435587db023e 0x94c3b38797000e)))) (q (q (q (w 0x17c06580c100ba 0x1fe03f80570132 0x11fa04cc4570109 0x4261e580cf82ca) (w 0x332097c0071971 0x3363a2868f09a2 0x15c3ab864710b9 0x3343a28d1d0182)) (q (w 0x1fc08480c1025e 0xae402c40cd8ece 0x66c03b80cb03f6 0x1fc3b384eb0c8a) (w 0x1d5c08487450766 0x2b8203bc0cd00ae 0x66c06580070282 0x1d5c3a283b30ece))) (q (q (w 0x33403b807f00ae 0xb3c1e540778212 0x32e03b808d005a 0x4041fe81f50ecd) (w 0x1fdc57083f7004e 0x32c02c805d00c2 0x21202cc077011a 0x28402c80411a16)) (q (w 0x1de0808b628083 0x4e405c807b022d 0x1c38482610d56 0x3402c817080f7) (w 0x1d9c2758b02811b 0x15c3ab8bf30202 0x2e6003870900fe 0x8cc05c81170d55)))))))) (q (q (q (q (q (q (q (w 0x15ec098834b0f32 0x1a3c0038709011a 0x22c020874500fe 0x22c06781b68083) (w 0x5dc0c78798811b 0xfdc6238cc7054a 0x10341198245049e 0x342c53d81651426)) (q (w 0x1c24045808d1a0e 0x2e60208101000e 0x157405c83cf0e89 0x1a3c080812b0ece) (w 0x5c45f9804100fe 0x1ea020c00d00b2 0x10403f868f0116 0x1bba020c0570eae))) (q (q (w 0x1e6202cc04100aa 0x1c65c86370b5a 0x10437780570eae 0x1fc02c84eb0ece) (w 0x1660378b2a8083 0x1be19a8a4317bd 0xf9203dc00d0425 0x34161407f801a)) (q (w 0x32e006847a8173 0x188a066c00d1429 0x3e4312410981f2 0x4be07c884c822f) (w 0x183209cc0f90c51 0x3e42fd414d81f2 0x5be006837282c7 0xd3205dc0f90175)))) (q (q (q (w 0x3400c417181f2 0x5d600683e08033 0x104a0bbc0f90ced 0x3e41ed418f81f2) (w 0x6b6006835e8337 0x117a0fac00d08b9 0x3406c41fb801a 0x84e006846c81b3)) (q (w 0x35a115c0f9053d 0x3407a40d781f2 0x3e607c810a81eb 0x1e62006c00d048d) (w 0x2f940c1410b88fa 0x8be2bc88e68307 0x9d2123c007076d 0x141c0834249877a))) (q (q (w 0x94e2be8084820f 0x3da01dc03b0109 0xefc04242618276 0x9d627f86a884df) (w 0x6b635e81ad0d95 0xce213dc5790109 0x36a145c31f122e 0x674099429f875e)) (q (w 0x3c42374133875e 0x67e0b2819e833b 0x1d2c1fc826b04f1 0x8bc0e980850afa) (w 0x1494257859d0b32 0x28cc3c587930a52 0x884112815b090a 0x93c42781cf036a))))) (q (q (q (q (w 0x26ac27641d3848a 0xa941fb828f04d6 0x6d40e9822509ea 0x15d43cf857d0e96) (w 0xe4a0e9c1cf0f16 0x74c00285250b3a 0x1d2c127884f039e 0x1e2c2ba879f0afa)) (q (w 0x15f43a5817f061e 0x74e3c585750f3e 0x2e2110c5750109 0x45c31d42258466) (w 0xa540b484e70982 0xac58c4117858a 0x76c1ca416982ca 0x1f9c042422f82ca))) (q (q (w 0x22c05081b684d7 0xa9e0de807a851f 0x21215cc5770109 0x8cc03d42c38a12) (w 0xb7e2818084859f 0x62e144818b0559 0x1aca0abc1570d89 0x1c3a144c6df022a)) (q (w 0x1d2170c6cb022a 0x1ec53282070636 0xbdc484407580fe 0x6f4167892a840f) (w 0xf5c04242e382ca 0x78e0f381e285e3 0x7042608171152d 0x64c03a41e7838a)))) (q (q (q (w 0x79c03f82c5052a 0x188431c83030002 0xaec097814d087e 0x102c1b8843107be) (w 0xdc2000c38d081e 0x3720c9c34708ee 0x33e404241e78a02 0xbde63d8662852b)) (q (w 0x1b9a181c4bd0ec5 0x1c54942898512 0x6ec0b982f2860b 0xb843b641bb8372) (w 0x6ca170c0070b56 0x1144159800b8016 0x38c108812c85e7 0x19c1e081f305e6))) (q (q (w 0x2a4c204810d0202 0xb8406485b7000e 0x4043df80070812 0x21c1a480d081c7) (w 0xdfa043c0070242 0x1dc043412d8602 0xd5c1ad825880ef 0xe1451a84b0810f)) (q (w 0xbd423880e303d2 0x21a0f9c00700ee 0x102408083fb00be 0x224003810d04fa) (w 0x1c03b810d03e6 0x1dc08681f314aa 0x14040424087800e 0x15e404482da83e7)))))) (q (q (q (q (q (w 0x8440f981568423 0x1c0868ad90606 0x7ce160826882af 0x8440ab81e70ecd) (w 0xc0413e8ad90606 0x2a4c144839f074a 0x21c03b8007021a 0x14ac19184d4810f)) (q (w 0x14040b681db0056 0x79e13983f682af 0x21c18281570109 0x1dc18181890aea) (w 0xb9c0054157800e 0x40420481570017 0x43403b8305000e 0xc0a0abc077000e))) (q (q (w 0x15d416142118586 0x11c400381890606 0x55e003807702ae 0x43420e808303cd) (w 0x95c0ac41e7800e 0x19c41b80ab129e 0x81456f841d0106 0x2a4c2048ae50596)) (q (w 0x1c080810d083a 0x2c5cb40ab83ce 0x107454984090156 0x2e0038101021a) (w 0x20dc3f584ab080d 0x2a4c204808300ce 0x2ae003810d083a 0xfdc13b805f1915)))) (q (q (q (w 0x79e0418067106e 0x2a4c20480ab15ca 0x404005810d083a 0x38c03b8157000e) (w 0x20c0eb81e68157 0x2a4c204800b0156 0x1dc080810d083a 0x2102005c157000e)) (q (w 0x20c00583f700c2 0x140c0ed816c80c3 0x4040528085009e 0x6242b9890908e2) (w 0x7ac0258061083a 0x1c13b801306a2 0x20c043807701c6 0x12aa025c00b106e))) (q (q (w 0x174420404f8836 0x9dc025801301c2 0x20dc0418101009e 0x1c54980670016) (w 0x1dc003840900ee 0x2e0038077021a 0x12e038829901bd 0x404008829b0525)) (q (w 0x2a4c204810d0016 0x5cc039404f800e 0x3840ac8009034a 0x31c04180670096) (w 0x1024086800b0202 0x12e02780071526 0x9dc0ac81f90431 0x20c03384ab0012))))) (q (q (q (q (w 0x4c13e81b3018e 0x1024549804f0096 0x2c0038101021a 0x240808b668013) (w 0x310435440098016 0x1c1c25884b3023e 0x212005c0070202 0x338c042404b855e)) (q (w 0x1861de8084809f 0x1d5c033c28502e9 0x1de033876680e7 0x1f241a183d918cd) (w 0xa9a041c011129e 0x1ee43a640878466 0x2ae13389da814b 0x1e22063c1550109))) (q (q (w 0x1b4042405180a2 0x386148808480db 0x1a8c3b3828302e9 0x47e13a86aa81c7) (w 0x1e4a0abc1bb1211 0xc620b6c79909fe 0x71c331417384a2 0x7fc42041a580f6)) (q (w 0x2c8a0ebc09f0367 0x94c18141e784a2 0x7e61c7835483d7 0x55a102c8550109) (w 0x2c8a0abc165040e 0x2c640a94219844a 0x11640814153803e 0x5940a981f70f22)))) (q (q (q (w 0x2142b9875b06ca 0x5940ff820882a7 0xc52112c0bf10a6 0x94e37386f5087e) (w 0x29020fec1fd0f21 0x4cc0ce81b5013e 0x3ac03d8c47037a 0x3062099c23306ca)) (q (w 0x8458c866905ee 0x15dc07b8133003e 0x5940348b2303fa 0x54c098822504a6) (w 0xae40c44133810a 0x3ac09980090226 0x1b9414282188267 0x1bf409881898eba))) (q (q (w 0x3ac0a9813303d2 0x54e0b786f28267 0x1820cec08f050d 0x22412541fd8012) (w 0x3dc214868d0a76 0x840fc836b0822 0x120c2ec838f1616 0x10ec230812f0c1e)) (q (w 0x2fc1b3843d0ee6 0x28fa0fcc5070932 0xf40da80c3032e 0x8bc0ed8b19006e) (w 0x1034123403782ca 0xdc0fc8668807b 0xd9c17a843900ca 0x7dc25c85bd095a))))))) (q (q (q (q (q (q (w 0x1bb405f816506ca 0x22401e40378a0e 0x258c11980ee807b 0x32741b34065988e) (w 0x1bb405f80370972 0xde099850706ca 0xd9401b80090295 0x3fc03285ca806f)) (q (w 0x4cc1b280690262 0x75c0da4037806e 0x30e0ed81651646 0x141c07584b1006d) (w 0xd9409981df0266 0x1cd401e8cc8806f 0x3be1718528807b 0x1ca401e80d5070a))) (q (q (w 0x5940d58a2502ca 0x35601b86f903ee 0x3ba07fc1651625 0x18c0d580ff06f2) (w 0x3540fb81650206 0xff431b86e681ab 0xb4431b40ef95b2 0x35409841338dce)) (q (w 0x1be4032873683af 0x77e0eb80370dc2 0x75c0ef80ef0de9 0x3bc09986f481df) (w 0xa7c4f140ef83ae 0x20a417382ed0666 0x77a099c30b158e 0x12fa0fcc0d503ca)))) (q (q (q (w 0xe64118814d0292 0x8541aa843b087a 0x87c3b6821d0446 0x19c441d877f0f3e) (w 0x2c8c034823300ca 0x3dc285849902d2 0x75c0ef80ef03f2 0x10fc19b40d581aa)) (q (w 0x1bf40eb818881df 0x3ac23840d581aa 0x53625782488293 0x52407581691525) (w 0x2aa01bc03701aa 0x62601b80d583ee 0x75e1fe8ad905a1 0xff42018ad901ed))) (q (q (w 0xd5407b40198032 0x1d5c03282b083bf 0x7e60c480370dde 0x2424420820102f1) (w 0x22409b417982ca 0x1b84373885302f2 0xe3403a82c4826f 0x2acc0cd857e80eb)) (q (w 0x5d4140827f00ea 0x12641648329087a 0x55a03ac38d0bb2 0x5e619a836f003e) (w 0x1b6c39a80750ed5 0x27c0bc419b8ef6 0x5945918171036a 0x161c0de81c1152e))))) (q (q (q (q (w 0x118423180cb0876 0x17641c689a914ca 0x5d41428422813f 0x27e09b819b013e) (w 0x5d414281310e6d 0x299204fc137013e 0x2240d940cb9202 0x1c9c3a68ce90196)) (q (w 0x6240fc8099013e 0x4940994099806e 0x33b43b38ad907fa 0x794429409f8dde) (w 0x1ec20081168197 0x12640e3839b0bc6 0x2c4a08bc3b90876 0x3dc08b866f0056))) (q (q (w 0x1e443bd816503ca 0x27c06585d90ed6 0x27e01b81890132 0x27c2bb81e501ed) (w 0x1e7a04fc0990312 0x79467440cb8262 0x26604c8189013e 0x194042813102d9)) (q (w 0x2640c4803701c2 0x27c04c806c813f 0x210a036c069006e 0x115c04281150012) (w 0x3fa04cc06d006e 0x3ac04fca930056 0x1c1a04cc09900da 0x1c343848577001a)))) (q (q (q (w 0x1b400481130132 0xbc0ab4037806e 0xe1c22582ba805f 0x180c0bb822a80db) (w 0x3da036c06d046a 0xf639a8403007a 0x67204cc3f30819 0x15cc1de879f050a)) (q (w 0xdc04281530b56 0x2d422680d6822f 0x1a3404480f6824b 0x8cc11e84031212) (w 0x1764283824d0452 0x152c0fb880f095e 0x4cc01e82288267 0x16ac25785cb0a96))) (q (q (w 0x17640fb880f02ca 0xdc08b84b90b7a 0x11c428381fc807b 0xf6075803d0962) (w 0xf601e82cd067d 0xf401b829d00c1 0x12bc05386f480c3 0x1bcc0eb880f0b56)) (q (w 0xb72053c1f70bb2 0x324159843700b6 0xc1c3cf81250d5e 0x40c0b285ab032a) (w 0x29c3bd86db0ed6 0x16ac0a6405b83ee 0x19e40fb829d101e 0xdc01e806100b6)))))) (q (q (q (q (q (w 0x3ac04f803c80b7 0xdc054806300b6 0xf62bb82de806f 0x21202dc3dd056d) (w 0xa2a030c3c300a2 0x10344a0815b0466 0xdc03040638fd6 0xf0c06380370006)) (q (w 0xb940424061806e 0x45e01b8294814f 0x2fc3ad82210ea5 0x32e03080ca824b) (w 0x372099c0610261 0x32c099878b0aea 0x2a2065c117006e 0x8843b1413380c2))) (q (q (w 0x4f209bc28503c2 0x1d4a09ec28501d6 0x49409e8575026e 0x32c01b8117010a) (w 0x4cc01b826b00c2 0x144001815480c3 0x186030803700a3 0x32e36f814701b9)) (q (w 0x18601b806106fa 0x90200dc01b01ed 0xe94015804d01ca 0x1360d4889103b6) (w 0x18401b800904d5 0x3ac0868a93009a 0x4540048101006e 0xc37f404d80c2)))) (q (q (q (w 0xde01b804d0e1a 0x1db439b830d0ce1 0xa943138276809b 0x2e340e7815880c3) (w 0x32ac278835702d6 0x130c526806105ae 0x25c2030c037127e 0x130c15482bd015e)) (q (w 0x2bc0308160815f 0x562030c03703ee 0x130c0d081e3151a 0xaa420a8626815f) (w 0x2be26180af05de 0x39635885df096d 0x3d201ac3f50069 0x3d60d185a10466))) (q (q (w 0x3d404d8a3f01c9 0x6f45b48297027e 0xff4261813112e2 0x95c2d0409b806a) (w 0x83c14640e58346 0x3940ac825d1886 0xff4026809b083a 0x3ac0d08a71006a)) (q (w 0xd601b81310986 0x321411982a70639 0x13410782a8809b 0x18401a84c313ae) (w 0xe1401f87c3006e 0xd603080eb006a 0x5640d182cf0b41 0x6844b881e3037a))))) (q (q (q (q (w 0xd401b80610986 0x16840438046807f 0xea41608343082a 0x18401a803f05de) (w 0x6ea01ac0370986 0x203a01fca9102ca 0x42c3ab404783ee 0x2ffc2cc85d4809b)) (q (w 0x59407182e31256 0x132c61786e70992 0x21e0b2802880c3 0x26e25680991575) (w 0x984043816503ee 0xaec0b180f8810f 0x103c0008023004a 0xd404380368003))) (q (q (w 0x1e640b386ee8047 0x19c39b4087871a 0x39639886e101c7 0x1db2043c477010e) (w 0x1bb203bc6e700ee 0x1bd207ac4af1292 0x42e37280f988fa 0xff40008a8b0d29)) (q (w 0x1943bf86dd0652 0x4561f184990b02 0x13408a80670eb9 0x21c07282610216) (w 0xd401b802300ee 0x13608d86e08047 0x38a043c0650f31 0x11dc0268087071a)))) (q (q (q (w 0x1b7403a808481cb 0x21c03287370efe 0x19601b858101f2 0x19437280730eb9) (w 0x8c098807701ca 0x9ec3754023806a 0x424320806e806b 0x18ac06d843b0a66)) (q (w 0x15e4658876f066a 0xe1c1c480850a16 0x142b381a680cb 0x43c62a8b0d02b2) (w 0x1104333801f0d4e 0x18ac1c1836f0872 0x3742bc8cb1066a 0x16dc01a82f100ca))) (q (q (w 0x9143674065806e 0xd40e5878a80df 0x196032803502ce 0x7c454a83a115f9) (w 0x1b841c78657129e 0x6344a7815880e7 0xffc03986f480eb 0xaec075813101a6)) (q (w 0x21409886f5087e 0x37409881d280e7 0x6340228cce80ef 0x1b203ac17f00ea) (w 0x1dcc34682390316 0x311c23380390dae 0x21e07b843f017e 0x21c0c6804516e1))))))))) (q (q (q (q (q (q (q (w 0x3dc1ff80ef02fe 0x194039807703f6 0x1d4a032c0370046 0x194011807384f6) (w 0xe141c7807480ef 0x1d61778074810f 0x23c0db40db8cc2 0xd141da8c9a811f)) (q (w 0xdbc09182f90816 0x6fc0e189e901e6 0x21c06d80211302 0x1d7437280390d06) (w 0x1c9c3a983ff006e 0xdc01180770262 0x8c032804f00ca 0x63c1898b9680cb))) (q (q (w 0x10f453283fd0002 0xe3419a862b0876 0x342c658876f0daa 0x2141f185810af2) (w 0x8c1788037006a 0x1cc011826f00ca 0xf4437a40018046 0x7ec6728084806b)) (q (w 0xd2039c0f70262 0xd637086ef0262 0xff413183af13e9 0x1de078879914ca) (w 0x10fc4d480eb0849 0x1de01a813100ee 0x1cc439b81d105f5 0xd403b81310e5e)))) (q (q (q (w 0x194011803500e6 0x25dc09740358002 0xbfc0c940738176 0x1b43414025804a) (w 0x1b4405c80bd0112 0x9403982850e9e 0x112403f81c50382 0xa1415d84e50896)) (q (w 0x1d5c37281310eba 0x1b443a784770e4e 0xd402787550ea6 0x601180650002) (w 0x72409c838b020d 0x110c0c082c70c06 0x9b411a8239088a 0x1d7c3698c471832))) (q (q (w 0xe434282850e9a 0x142c3b280a50dce 0x6c39481310eda 0x6e3948763006e) (w 0xb1c4b181c50405 0xa14623826d0302 0x1d343af81310eda 0x1d940fa801b0ece)) (q (w 0x8c00086e7014a 0x6e26180468003 0x960548023806e 0x16ac37a80f5101d) (w 0x9402686ef03ee 0x9600080a90002 0x15c343801f1625 0x7dc0b2810305ea))))) (q (q (q (q (w 0xd604c84ac803f 0x7e011801f0001 0x7c39885ab01c5 0x2a401280010046) (w 0x22c406b401f8002 0x3ac3b786d50d4e 0x9422686a6804b 0x13e20c82d4809b)) (q (w 0x9bc000801f047d 0x93c5a8401f803e 0x400f80a880cb 0x16ac033876c803f) (w 0x1b9c00080230ece 0x2a400f81f5003e 0x7dc05740018002 0x8e22682c8803f))) (q (q (w 0x19e39485030ecd 0x212005c00b0ec9 0x119c3c1406d9102 0x44a039c7531a92) (w 0x310406840778012 0xa94303827680ff 0x27431b40a595ca 0x2e647d8666815f)) (q (w 0x40403fc07f072d 0x31426840bb804e 0x3160b68084817b 0xa8a068c0a90a4d) (w 0xdfa06dc2d313ca 0x30442e40e38676 0x1b2400186bc81cb 0x662075c007006e)))) (q (q (q (w 0x1d8c3b587650aea 0x3be04986e70ece 0x19e400c40f181aa 0x1ad435e81e510aa) (w 0x3bc07886c50d92 0x3fa00cc007006e 0x3bc00c80f1805a 0xc040e680488033)) (q (w 0xb2c00b8a3f027e 0x29401c800f05da 0xaac032800715ca 0x1a9c2208024802f) (w 0x1d8c3608c31002e 0xefc2bc86eb0e0a 0x1c0a780e7045a 0x2e200bc01900ca))) (q (q (w 0x1054152833b025a 0x10fc156402586ea 0xa1427280250ea6 0x1c38286eb0f16) (w 0x9401580b8804b 0x1bac382878b0ec6 0x32c468583bf0af2 0x640038017045a)) (q (w 0xc0400a8048802f 0xbb40078141039a 0xe457280fd01ca 0x5640038091014a) (w 0xf34032802d029e 0x22c492400f8b56 0x3c024c161004b 0x284007c019002e)))))) (q (q (q (q (q (w 0x5c069822c802f 0x5e00781310152 0x22e01280a10799 0x47a007c00f002e) (w 0x11040ac8bff0baa 0x10b406e806105c6 0x16640328069017e 0x2c402381651256)) (q (w 0x8cc01f802b01c2 0xecc548857b1256 0x1edc073802901ee 0x6400381f71506) (w 0x16a00bc00f02ca 0x2140b684ff050a 0x96c070816100ae 0x3dc2bd80ff0056))) (q (q (w 0x7dc25387b7095e 0x1c0b28069002e 0x5e00780f1001e 0xa4437a804b0dc9) (w 0x3fc0074019800e 0x105c62380c48053 0xac0ff88710466 0x3dc03480190052)) (q (w 0x5c09880a903ca 0x4a403b400f801e 0x660808614802f 0x2a4014cc0503b9) (w 0x64549802b002e 0x3c00480070796 0x11e003809e807f 0x59402380bb1625)))) (q (q (q (w 0x3e003800f007e 0x13c15286d904ed 0x5ec03580ac807f 0xc9c040846b03b2) (w 0x12e12882b51366 0x562027c5ab0051 0xe7402bc04500de 0x3c0278183082a)) (q (w 0x2140798154809f 0x60c10b83bf070a 0x1c10d83fd0b56 0x24aa02dc0eb001e) (w 0xe7429181af0b3a 0x13c02d84f1024e 0x3c003821b00ca 0x8c198405b81d6))) (q (q (w 0x8e06380d91466 0x16401181430359 0xe141d2804b027e 0xc4421984350702) (w 0xa8c01f83bf0bfa 0x16c0b088ff000e 0x38a011c00f01d6 0x16c0b08023073a)) (q (w 0xacc02c4023801e 0x35a02cc2e90192 0x2f3428281450ee6 0xcc402680b5089a) (w 0x214519814702aa 0x1014018404d800e 0x1af433a86cb0d2e 0xefc02c80a7009a))))) (q (q (q (q (w 0x12c01f813f01ee 0x36a018c0070546 0xc4176839d00ae 0x58403280230056) (w 0x8e00780eb00b6 0x61c12180c10475 0x287c0af815914d2 0x1c04887f701fa)) (q (w 0xb4014802d001e 0x8c012800f148e 0x572018c0230092 0x1940128161009e) (w 0xd94011802d0062 0x9c40f94023801e 0x1140c68158804b 0x5fc0ff802505a6))) (q (q (w 0x3c01180eb004b 0x332011c0230116 0x594034800f0356 0xde400380370d92) (w 0x2c8c11980230206 0x8c0b281f71626 0x8c0b28b13005a 0xc40fb893e8063)) (q (w 0xc60118165001e 0x8cc03481510d65 0x1c01b81311646 0x6e2018c0230062) (w 0x1a4018802d054e 0x8c591823302ca 0x6ec1bc81a0805b 0x67c49f8af510fa)))) (q (q (q (w 0x594591802d0986 0x3aa011c00f0046 0x11a016c0230032 0x8c080802d0c2a) (w 0x12c42828016805b 0x8c00380190606 0x5e007802d0036 0xb430a80470049)) (q (w 0x3c0118101002e 0x1a413d8704801f 0x5e003800f08ae 0x1c00780970df1) (w 0x1b2405580028033 0x3600686c48047 0x167466a81650135 0x15e4360880f1646))) (q (q (w 0x1b0c0fb8023001a 0x115c00b80010d7a 0x10aa006c007001e 0x1bfc098870f0152) (w 0x1c00087090df2 0x5e006800f08ae 0x1aea011c00d0261 0x1b2c1428b1d0152)) (q (w 0x1ad4359800d0046 0x1b1435e86c3000e 0x354049400d802e 0x17c24d87f6802f) (w 0x2443f58753066a 0x2141eb85791962 0x17c3fb80270aba 0x3c22b87eb047e))))))) (q (q (q (q (q (q (w 0x1c7a011c00d0122 0x594509880f006a 0x5c00680910046 0x3c22b826103ee) (w 0x3c0318762802f 0x8cc01381a48047 0x1dac0118a1302ae 0x1c37f8091003a)) (q (w 0x5c3b3806704c2 0x23a00bc00d001e 0x7600b800f00d2 0x1c1400e823701ed) (w 0x76007800700d2 0xa3a011c00f0085 0x5c067800d002e 0x2f43334025801a))) (q (q (w 0xe342f688fb1a42 0x15f467286eb0e5a 0x3dc00e800f0046 0x3400b80250262) (w 0x338c1e8872c803b 0x74011857d19ca 0x9409880f7001e 0x5c00680cf002e)) (q (w 0x74020800c803b 0x1a8c25a84de803b 0x4c43b6847306da 0x1b9c05487670e9a) (w 0x7400680070dfe 0x8400c400d802e 0x1ad437c86590e0e 0x81200bc00f000e)))) (q (q (q (w 0xdc42b800d0012 0x48200cc00f000e 0x40415f80fb0182 0x660068019000e) (w 0x1c27c803d0231 0x640068077001e 0x6402086c48033 0x1da00cc007006e)) (q (w 0x1c00785ff03d6 0x1c08681e7001a 0x308a00ec019001a 0x12d4090402184a2) (w 0x1c03f81010042 0x6400e80218202 0x14c06f400d801a 0x65c104801100ba))) (q (q (w 0x6d40a5824302b2 0x3c1d881db1646 0x1c01b817d0d92 0xdc07586bd001a) (w 0x3442c24011800e 0x1b243658085050a 0xdc44286b50d66 0x44098800f000e)) (q (w 0x66007806c8023 0x2c8c0b289391629 0x3ac006800703b6 0x72008c011003b) (w 0xba008c011026a 0xe3c0ef800f0112 0x1adc36486bd003b 0xdc0088655001e))))) (q (q (q (q (w 0x20f2011c0eb000e 0x1ad4007807b037a 0x8c1508165000e 0xdc07580110d6a) (w 0x5bc0614011800e 0x7432a4023801a 0x3c35b86c90046 0x2214003803701d6)) (q (w 0x1af40038037001e 0x116a00ec007006e 0x1ad4359801d0542 0x1c01b80110d2e) (w 0x3c0a580c28023 0x1c0758a93001a 0x2008c0110012 0x604a800f000e))) (q (q (w 0x5a00ec0070195 0x834043812300ea 0x15e407b83ff0152 0xd74382801d0afa) (w 0x3c00386f90dfe 0x3c000800d0022 0xaea00bc0190003 0xffc0548b9b010e)) (q (w 0x1adc00b85790262 0x4400686c1001e 0x5e00086bd0002 0x5c00788810075) (w 0x6c00640018002 0x660008011002f 0x73c0ea819f02b1 0xcf4415401b801a)))) (q (q (q (w 0x6400681310036 0x842000c0010022 0x3c0a480770af6 0x4ea00cc0070002) (w 0x403b80191102 0x4c0744019801e 0x99415a832d00e2 0x9440f68c8508d6)) (q (w 0x404003810d0812 0x3c00f84c30002 0x4e008800d0032 0x1194041817d02b1) (w 0x14242be80dc8033 0x43414480190606 0xc14009840908e2 0x44000810100ee))) (q (q (w 0x6006800f000e 0xf0c008c00f0425 0x2d2c051825e8027 0x284c04c83f7040e) (w 0x2664256860b0122 0x3c003816503ee 0x4e00680130002 0x1ffa00ccbf30001)) (q (w 0x20041d583f90b3a 0x235c0d7804504f2 0x25041dd840d02b2 0x2443f5806f0182) (w 0x340328017001e 0x400c812b0026 0x254009801704de 0x36009800f002e)))))) (q (q (q (q (q (w 0x5cc01c83bf0021 0x82a00cc0130002 0x1c04887eb00be 0x254130401b801e) (w 0x4006800f0036 0x3600980170032 0x3405440138262 0x89c0018890802f)) (q (w 0x1f9a001c00f010a 0x340008003051e 0xc06780008007 0x340674003801a) (w 0x34007808c8033 0x33c008401b8002 0x2008c00d0002 0x319405740198032))) (q (q (w 0x646718ce50ec6 0x6c09880f70afa 0x3400080170042 0x2001c0110006) (w 0x1baa00cc00d051e 0x3dc2be872d00e6 0x1ac4008800f0032 0x33c00b80030026)) (q (w 0x16b4000c00d0002 0x362d980008007 0x2007c1910001 0x22dc0004011830a) (w 0x5e17580008027 0x200ccb5b0001 0x2e44000401b8746 0x7e0828000803b)))) (q (q (q (w 0x2010c0330001 0x1e4000402380fa 0x9e02a8000804b 0x2016c2550001) (w 0x212000c2d90222 0xbe00783c300a2 0x72018c02b0051 0x1cf4333401d8056)) (q (w 0x1c140378c31003a 0xefc2bc8cb10f16 0x8b40018065000e 0xc4549401d8042) (w 0x112015c0070012 0x2cdc018c2ed073a 0xc032806f007e 0xa600680288067))) (q (q (w 0x6c40ac82451255 0x2cda01ac0650022 0xcc401a801f0032 0xa421680b3016e) (w 0x21401987430766 0x1943618755193a 0x34017801d0006 0xfc0188c308033)) (q (w 0x214282801f80de 0xa600e800300ca 0x18dc04e82510025 0x2141a78a330a0a) (w 0xac00180190052 0x7a009c00d005e 0x7400983bf0af2 0x4e017800300ca))))) (q (q (q (q (w 0x4c3b1815504f5 0x1d4c1e8878a8027 0xc042857907ae 0x4c04a800d0042) (w 0x540f783628033 0xfc0ac83a709ea 0x199c0ed834100de 0x32c43608753023a)) (q (w 0x84c1df857907ae 0x19400680190006 0x3b200ac013005e 0xefc17e83b3066a) (w 0xc0c0f484710002 0x25400480770016 0x400a81f48003 0x1c0068013012a))) (q (q (w 0x9c1e64001801e 0x3c01383bf0426 0x772000c001001a 0x3052004c1b90946) (w 0x2d1429480090362 0x6c05540098022 0xa9c004400b8002 0x5a400680051526)) (q (w 0x21c41048a250466 0x440fb8999002e 0xc0b28069000e 0x332001c0010016) (w 0x6c25385210a3a 0x76c4388a930466 0x21fc0da8023004a 0x59403480070006)))) (q (w 0xe00780010016 0x1a4003810d00f5 0x6d40de82510466 0x24ac12281bb006a) (w 0xb400081650006 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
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
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u142 := (R Z3451 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1288,Z2228,Z3327⟩,⟨(R u91 (R u73 Z541 73) 91),Z1502,Z2499,Z3929⟩,⟨Z777,Z1768,(R u63 Z2811 63),Z4071⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),Z3071,Z4152⟩⟩,⟨⟨Z309,(R u91 Z1369 91),Z2269,Z3633⟩,⟨Z607,Z1539,(R Z2620 u179 179),Z3951⟩,⟨Z794,(R u98 Z1828 98),Z2904,Z4099⟩,⟨(R u82 Z1115 82),Z2043,(R (R Z3119 u123 123) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z396,(R u91 Z1421 91),Z2333,Z3813⟩,⟨(R u73 Z645 73),(R Z1628 u160 160),Z2671,Z3975⟩,⟨(R Z829 u112 112),(R (R (R Z1904 u69 69) u97 97) u117 117),(R u125 Z2945 125),Z4118⟩,⟨Z1197,(R u73 Z2103 73),(R (R Z3201 u61 61) u190 190),Z1197⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1447,(R u63 Z2390 63),Z3908⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u61 61) u181 181),Z4053⟩,⟨(R u87 Z950 87),(R u98 Z1950 98),Z2995,(R Z4134 u112 112)⟩,⟨Z1224,(R u98 Z2163 98),(R u63 Z3245 63),Z1224⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1302 18),Z2235,Z3489⟩,⟨(R u91 Z548 91),Z1509,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z781,Z1780,(R u63 Z2823 63),Z4075⟩,⟨Z1076,Z2016,Z3086,Z4156⟩⟩,⟨⟨Z335,(R (R u91 Z1388 91) u95 95),Z2281,Z3641⟩,⟨Z613,Z1545,(R Z2643 u119 119),(R Z3956 u117 117)⟩,⟨Z804,(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),(R Z4105 u112 112)⟩,⟨Z1126,Z2056,(R u127 (R u125 Z3151 125) 127),Z1126⟩⟩,⟨⟨Z402,(R u91 Z1426 91),Z2341,Z3854⟩,⟨(R u73 Z651 73),(R Z1632 u160 160),Z2681,Z3979⟩,⟨(R u18 Z891 18),(R u34 Z1916 34),Z2965,Z4122⟩,⟨(R Z1205 u23 23),Z2117,(R u125 Z3211 125),(R Z1205 u23 23)⟩⟩,⟨⟨(R u73 Z488 73),(R (R Z1469 u61 61) u157 157),(R u63 Z2398 63),(R Z3913 u117 117)⟩,⟨Z723,(R u98 Z1736 98),Z2767,Z4058⟩,⟨(R u18 Z985 18),(R Z1979 u167 167),Z3007,(R Z4138 u112 112)⟩,⟨Z1228,(R Z2191 u171 171),(R u63 Z3266 63),Z1228⟩⟩⟩,⟨⟨⟨Z287,(R u82 Z1319 82),Z2242,Z3496⟩,⟨(R u91 Z557 91),Z1527,(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z785,(R (R Z1796 u67 67) u97 97),Z2872,Z4079⟩,⟨(R u18 Z1089 18),Z2021,(R Z3093 u188 188),(R Z4160 u117 117)⟩⟩,⟨⟨Z353,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2302 u61 61) u173 173),Z3697⟩,⟨Z617,Z1551,Z2652,Z3960⟩,⟨Z809,Z1850,Z2922,Z4110⟩,⟨(R u87 Z1167 87),Z2065,(R u127 (R u125 Z3163 125) 127),(R u87 Z1167 87)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u91 Z1430 91),Z2364,Z3895⟩,⟨(R Z668 u69 69),Z1649,Z2695,Z3997⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z2972,Z4126⟩,⟨(R u87 Z1213 87),(R u34 Z2134 34),(R u63 Z3233 63),(R u87 Z1213 87)⟩⟩,⟨⟨Z497,Z1479,Z2448,Z3917⟩,⟨Z751,(R u98 Z1742 98),Z2793,Z4062⟩,⟨(R u82 Z1000 82),(R Z1983 u167 167),Z3017,Z4142⟩,⟨(R (R Z1259 u9 9) u27 27),Z2205,(R u63 Z3270 63),(R (R Z1259 u9 9) u27 27)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u82 Z1329 82),Z2257,Z3561⟩,⟨Z594,Z1532,Z2594,Z3945⟩,⟨Z790,(R u34 Z1811 34),(R Z2884 u184 184),Z4091⟩,⟨(R u82 Z1108 82),Z2029,Z3112,Z4164⟩⟩,⟨⟨Z384,Z1411,Z2329,Z3794⟩,⟨Z628,(R u63 Z1569 63),Z2656,Z3970⟩,⟨Z817,Z1874,(R (R Z2934 u61 61) u185 185),Z4114⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2093,Z3194,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1437,(R Z2378 u112 112),Z3903⟩,⟨Z700,(R (R Z1656 u95 95) u128 128),Z2710,Z4011⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1943 98),Z2990,Z4130⟩,⟨(R u87 Z1217 87),(R u98 Z2154 98),(R u63 Z3241 63),(R u87 Z1217 87)⟩⟩,⟨⟨Z519,(R u125 Z1493 125),(R Z2459 u176 176),Z3924⟩,⟨(R (R Z773 u95 95) u111 111),Z1752,(R Z2800 u117 117),Z4067⟩,⟨(R u82 Z1011 82),Z1991,(R u63 Z3029 63),Z4148⟩,⟨(R u73 Z1267 73),(R (R Z2221 u111 111) u123 123),(R u63 Z3274 63),(R u73 Z1267 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1290 18),Z2229,Z3328⟩,⟨(R u73 Z542 73),Z1503,Z2511,Z3930⟩,⟨Z778,Z1770,(R u63 Z2814 63),Z4072⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),Z3073,(R Z4153 u117 117)⟩⟩,⟨⟨Z315,(R u91 Z1370 91),(R Z2271 u112 112),Z3635⟩,⟨Z610,Z1540,Z2630,(R Z3952 u112 112)⟩,⟨Z795,(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4101⟩,⟨(R u82 Z1119 82),Z2044,(R (R Z3120 u123 123) u128 128),(R u82 Z1119 82)⟩⟩,⟨⟨Z397,(R u91 Z1423 91),Z2335,Z3823⟩,⟨Z647,(R Z1629 u160 160),Z2678,(R Z3976 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2946,(R Z4119 u117 117)⟩,⟨Z1199,(R u73 Z2106 73),(R u125 Z3208 125),Z1199⟩⟩,⟨⟨(R u73 Z455 73),Z1452,(R u63 Z2392 63),(R Z3909 u112 112)⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2753,Z4054⟩,⟨(R u91 Z952 91),Z1955,Z3001,(R Z4135 u112 112)⟩,⟨Z1225,Z2170,(R u63 Z3246 63),Z1225⟩⟩⟩,⟨⟨⟨Z185,(R u18 Z1303 18),Z2236,Z3491⟩,⟨(R u91 (R u73 Z550 73) 91),Z1510,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z782,Z1789,Z2859,Z4076⟩,⟨(R u18 Z1083 18),Z2018,Z3087,Z4157⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2297 u61 61) u173 173),Z3642⟩,⟨Z614,Z1546,(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨Z805,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4107⟩,⟨(R u87 Z1156 87),(R Z2059 u112 112),(R u127 (R u125 Z3153 125) 127),(R u87 Z1156 87)⟩⟩,⟨⟨Z403,(R u91 Z1427 91),Z2343,Z3857⟩,⟨(R u73 Z656 73),Z1643,Z2682,Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z2966,Z4123⟩,⟨(R u87 Z1210 87),(R u34 Z2122 34),(R u125 Z3212 125),(R u87 Z1210 87)⟩⟩,⟨⟨(R u73 Z489 73),(R (R Z1470 u61 61) u157 157),(R u63 Z2399 63),Z3914⟩,⟨Z724,(R u98 Z1737 98),Z2768,Z4059⟩,⟨(R u82 Z997 82),(R Z1980 u167 167),Z3010,(R Z4139 u112 112)⟩,⟨Z1235,(R Z2193 u171 171),(R u63 Z3267 63),Z1235⟩⟩⟩,⟨⟨⟨Z288,(R u82 Z1323 82),Z2247,Z3498⟩,⟨Z565,Z1528,(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨Z786,Z1799,(R Z2880 u184 184),Z4081⟩,⟨(R u18 Z1094 18),Z2025,(R Z3094 u188 188),(R Z4161 u117 117)⟩⟩,⟨⟨Z381,Z1394,(R u125 Z2310 125),Z3726⟩,⟨Z618,Z1552,Z2653,Z3965⟩,⟨Z811,Z1852,Z2926,Z4111⟩,⟨(R (R u87 Z1176 87) u95 95),Z2076,(R u127 (R u125 Z3166 125) 127),(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1432,Z2374,Z3896⟩,⟨Z671,(R Z1653 u95 95),Z2696,(R Z3999 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z2977,Z4127⟩,⟨(R u87 Z1214 87),(R u98 Z2145 98),(R u63 Z3234 63),(R u87 Z1214 87)⟩⟩,⟨⟨Z498,(R u125 Z1480 125),(R Z2456 u176 176),Z3918⟩,⟨Z752,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2794,Z4063⟩,⟨(R u82 Z1007 82),(R Z1984 u167 167),(R u63 Z3019 63),(R Z4143 u117 117)⟩,⟨(R u91 Z1262 91),Z2211,(R u63 Z3271 63),(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u82 Z1331 82),Z2258,Z3585⟩,⟨Z596,Z1534,(R Z2615 u179 179),Z3946⟩,⟨Z791,(R u34 Z1813 34),Z2897,(R Z4093 u117 117)⟩,⟨(R u82 Z1109 82),Z2031,Z3113,Z4165⟩⟩,⟨⟨Z386,Z1412,Z2330,Z3799⟩,⟨Z632,Z1606,Z2664,Z3971⟩,⟨Z820,Z1880,(R (R Z2938 u61 61) u185 185),(R Z4115 u112 112)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u73 Z2094 73),(R (R Z3198 u61 61) u190 190),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1438,(R Z2379 u112 112),Z3904⟩,⟨Z703,(R (R Z1657 u95 95) u128 128),(R (R Z2721 u61 61) u181 181),Z4013⟩,⟨Z917,(R u98 Z1944 98),Z2991,Z4131⟩,⟨(R u87 Z1218 87),(R u98 Z2157 98),(R u63 Z3242 63),(R u87 Z1218 87)⟩⟩,⟨⟨Z530,(R Z1494 u95 95),(R Z2460 u176 176),Z3925⟩,⟨(R (R Z774 u95 95) u111 111),Z1754,(R Z2801 u117 117),Z4068⟩,⟨(R u82 Z1012 82),Z1997,(R u63 Z3030 63),Z4149⟩,⟨(R u91 (R u73 Z1273 73) 91),(R (R Z2222 u111 111) u123 123),Z3317,(R u91 (R u73 Z1273 73) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),Z2230,Z3422⟩,⟨(R u91 Z544 91),Z1504,(R (R (R Z2537 u81 81) u97 97) u117 117),(R Z3931 u112 112)⟩,⟨Z779,Z1777,(R u63 Z2817 63),Z4073⟩,⟨(R u87 Z1051 87),Z2011,Z3075,Z4154⟩⟩,⟨⟨Z318,(R u91 Z1375 91),(R Z2275 u112 112),Z3637⟩,⟨Z611,Z1541,(R (R Z2641 u119 119) u123 123),Z3954⟩,⟨Z796,(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z4103⟩,⟨(R u82 Z1120 82),Z2047,(R Z3121 u123 123),(R u82 Z1120 82)⟩⟩,⟨⟨Z399,(R u91 Z1424 91),Z2337,Z3848⟩,⟨Z648,(R Z1630 u160 160),Z2679,Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u125 Z2956 125),Z4120⟩,⟨Z1200,(R u73 Z2109 73),(R u125 Z3209 125),Z1200⟩⟩,⟨⟨Z459,Z1458,(R u63 Z2394 63),Z3911⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2755,Z4055⟩,⟨(R u91 (R u87 Z961 87) 91),Z1958,Z3003,(R (R Z4136 u112 112) u117 117)⟩,⟨Z1226,Z2173,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z1226⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1306 18),Z2240,Z3493⟩,⟨(R u73 Z551 73),Z1513,(R u34 (R u18 Z2560 18) 34),(R Z3935 u117 117)⟩,⟨Z783,(R (R Z1794 u67 67) u97 97),Z2869,Z4077⟩,⟨(R u18 Z1087 18),Z2019,Z3091,(R Z4158 u117 117)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2299 u61 61) u173 173),Z3644⟩,⟨Z615,Z1548,(R (R Z2646 u119 119) u123 123),Z3958⟩,⟨Z806,(R u98 Z1840 98),(R Z2911 u128 128),Z4108⟩,⟨(R u87 Z1158 87),(R Z2063 u112 112),(R u127 (R u125 Z3154 125) 127),(R u87 Z1158 87)⟩⟩,⟨⟨Z404,(R u91 Z1428 91),Z2345,Z3866⟩,⟨(R u73 Z657 73),Z1644,Z2690,Z3987⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2968,(R Z4124 u112 112)⟩,⟨(R u87 Z1211 87),(R u34 Z2125 34),Z3222,(R u87 Z1211 87)⟩⟩,⟨⟨(R u73 Z491 73),(R (R Z1471 u61 61) u157 157),(R u63 Z2401 63),Z3915⟩,⟨Z735,(R u98 Z1739 98),Z2778,(R Z4060 u117 117)⟩,⟨(R u82 Z998 82),(R Z1981 u167 167),Z3015,(R Z4140 u112 112)⟩,⟨Z1242,(R Z2195 u171 171),(R u63 Z3268 63),Z1242⟩⟩⟩,⟨⟨⟨Z289,(R u82 Z1325 82),Z2252,Z3546⟩,⟨Z592,Z1529,(R u98 (R u82 Z2586 82) 98),Z3939⟩,⟨Z787,(R u34 Z1800 34),(R Z2881 u184 184),Z4083⟩,⟨(R u82 Z1103 82),Z2027,(R Z3096 u188 188),Z4162⟩⟩,⟨⟨Z382,Z1406,(R u125 Z2322 125),Z3756⟩,⟨Z621,(R u63 Z1557 63),Z2654,Z3966⟩,⟨Z814,Z1866,Z2927,Z4112⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2088 u9 9),(R u125 (R Z3175 u117 117) 125),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1433,Z2375,Z3897⟩,⟨(R Z694 u142 142),(R (R Z1654 u95 95) u128 128),Z2697,Z4005⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z2978,(R Z4128 u117 117)⟩,⟨(R u87 Z1215 87),(R u98 Z2148 98),(R u63 Z3235 63),(R u87 Z1215 87)⟩⟩,⟨⟨(R Z511 u66 66),(R u125 Z1482 125),(R Z2457 u176 176),Z3919⟩,⟨Z755,Z1746,Z2795,Z4064⟩,⟨(R u82 Z1009 82),Z1985,(R u63 Z3023 63),(R Z4144 u117 117)⟩,⟨(R u91 (R u73 Z1264 73) 91),(R (R Z2217 u111 111) u123 123),(R u63 Z3272 63),(R u91 (R u73 Z1264 73) 91)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1332 82),Z2259,Z3613⟩,⟨Z597,Z1535,(R Z2616 u179 179),Z3949⟩,⟨Z792,(R u98 Z1826 98),Z2898,Z4095⟩,⟨(R u82 Z1113 82),Z2040,Z3117,Z4166⟩⟩,⟨⟨Z388,Z1413,Z2331,Z3800⟩,⟨Z633,Z1607,Z2665,(R Z3972 u112 112)⟩,⟨(R Z825 u112 112),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u125 Z2943 125),Z4116⟩,⟨Z1182,(R u73 Z2100 73),(R (R Z3199 u61 61) u190 190),Z1182⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1440,(R u63 Z2385 63),Z3906⟩,⟨Z714,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u61 61) u181 181),Z4015⟩,⟨(R (R Z938 u23 23) u27 27),(R u98 Z1948 98),Z2992,Z4132⟩,⟨Z1222,(R u98 Z2158 98),(R u63 Z3243 63),Z1222⟩⟩,⟨⟨(R (R Z533 u9 9) u27 27),Z1500,(R Z2461 u176 176),Z3926⟩,⟨(R (R Z775 u95 95) u111 111),Z1763,(R Z2804 u117 117),Z4069⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u63 Z3035 63),Z4150⟩,⟨(R u91 Z1274 91),Z2223,Z3318,(R u91 Z1274 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u18 Z1299 18),Z2233,Z3488⟩,⟨Z545,Z1507,(R (R (R Z2539 u81 81) u97 97) u117 117),Z3932⟩,⟨Z780,Z1778,(R u63 Z2820 63),(R Z4074 u117 117)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u117 117),Z2013,Z3079,Z4155⟩⟩,⟨⟨(R u87 Z334 87),(R u91 Z1381 91),Z2276,Z3639⟩,⟨Z612,Z1542,(R (R Z2642 u119 119) u123 123),Z3955⟩,⟨Z797,(R u98 Z1837 98),(R Z2908 u119 119),Z4104⟩,⟨(R u82 Z1121 82),Z2053,(R (R Z3122 u123 123) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨Z400,(R u91 Z1425 91),Z2339,Z3849⟩,⟨(R u73 Z650 73),(R Z1631 u160 160),Z2680,Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R Z2962 u123 123),Z4121⟩,⟨Z1202,(R Z2111 u97 97),(R u125 Z3210 125),Z1202⟩⟩,⟨⟨(R u73 Z486 73),Z1464,(R u63 Z2396 63),Z3912⟩,⟨Z722,(R u98 Z1735 98),Z2756,(R Z4056 u112 112)⟩,⟨(R u18 Z981 18),Z1961,Z3004,(R Z4137 u112 112)⟩,⟨Z1227,Z2174,(R u63 Z3265 63),Z1227⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1316 82),Z2241,Z3495⟩,⟨(R u91 (R u73 Z554 73) 91),Z1516,(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z784,(R (R Z1795 u67 67) u97 97),Z2871,Z4078⟩,⟨(R u18 Z1088 18),Z2020,(R Z3092 u188 188),(R Z4159 u117 117)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2300 u61 61) u173 173),Z3665⟩,⟨Z616,Z1549,Z2647,Z3959⟩,⟨Z808,(R u98 Z1841 98),Z2912,(R Z4109 u117 117)⟩,⟨(R u87 Z1161 87),Z2064,(R u127 (R u125 Z3162 125) 127),(R u87 Z1161 87)⟩⟩,⟨⟨Z405,(R u91 Z1429 91),Z2362,Z3868⟩,⟨(R u73 Z663 73),Z1646,Z2691,Z3995⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2971,Z4125⟩,⟨(R u87 Z1212 87),(R u34 Z2132 34),(R Z3229 u128 128),(R u87 Z1212 87)⟩⟩,⟨⟨(R u73 Z492 73),Z1478,(R u63 Z2402 63),Z3916⟩,⟨Z736,(R u98 Z1740 98),Z2779,Z4061⟩,⟨(R u82 Z999 82),(R Z1982 u167 167),Z3016,Z4141⟩,⟨(R (R Z1256 u9 9) u27 27),(R Z2196 u171 171),(R u63 Z3269 63),(R (R Z1256 u9 9) u27 27)⟩⟩⟩,⟨⟨⟨Z293,(R u82 Z1328 82),Z2253,Z3553⟩,⟨Z593,Z1530,(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z789,(R u34 Z1810 34),(R Z2883 u184 184),(R Z4085 u112 112)⟩,⟨(R u82 Z1107 82),Z2028,Z3111,Z4163⟩⟩,⟨⟨Z383,Z1407,(R Z2324 u111 111),Z3765⟩,⟨Z622,(R u63 Z1563 63),Z2655,Z3969⟩,⟨Z815,Z1872,(R (R Z2933 u61 61) u185 185),Z4113⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2091,Z3177,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1436,(R Z2376 u112 112),Z3902⟩,⟨(R Z695 u142 142),(R (R Z1655 u95 95) u128 128),Z2699,(R Z4007 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z2989,Z4129⟩,⟨(R u87 Z1216 87),(R u98 Z2151 98),(R u63 Z3236 63),(R u87 Z1216 87)⟩⟩,⟨⟨Z512,(R u125 Z1491 125),(R Z2458 u176 176),Z3920⟩,⟨(R Z772 u111 111),Z1751,Z2799,Z4065⟩,⟨(R u82 Z1010 82),Z1988,(R u63 Z3024 63),Z4146⟩,⟨(R u91 Z1265 91),(R (R Z2219 u111 111) u123 123),(R u63 Z3273 63),(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨Z300,Z1337,Z2265,Z3632⟩,⟨Z598,Z1538,(R Z2619 u179 179),Z3950⟩,⟨Z793,(R u98 Z1827 98),Z2901,Z4097⟩,⟨(R u82 Z1114 82),Z2041,(R (R Z3118 u123 123) u128 128),Z4167⟩⟩,⟨⟨Z391,(R Z1415 u27 27),Z2332,Z3810⟩,⟨Z634,Z1623,Z2670,Z3974⟩,⟨(R Z828 u112 112),(R (R (R Z1903 u69 69) u97 97) u117 117),(R u125 Z2944 125),Z4117⟩,⟨Z1196,Z2102,(R (R Z3200 u61 61) u190 190),Z1196⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1446,(R u63 Z2388 63),Z3907⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u61 61) u181 181),Z4050⟩,⟨(R u91 (R u87 Z948 87) 91),(R u98 Z1949 98),Z2994,(R Z4133 u112 112)⟩,⟨Z1223,(R u98 Z2160 98),(R u63 Z3244 63),Z1223⟩⟩,⟨⟨(R u73 Z539 73),Z1501,Z2488,Z3928⟩,⟨(R (R Z776 u95 95) u111 111),Z1765,(R u63 Z2808 63),(R Z4070 u112 112)⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),(R Z3042 u27 27),Z4151⟩,⟨(R u91 (R u73 Z1277 73) 91),Z2224,Z3325,(R u91 (R u73 Z1277 73) 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
