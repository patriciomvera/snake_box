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
private def s2457762 : Store4 := (node (node (node (node (node (lf 286727) (lf 132503030800529) (lf 65426915254355) (lf 1056863)) (node (lf 116558702772373) (lf 279256166205636650) (lf 1135028616360984732) (lf 86871082516496)) (node (lf 17044242358287) (lf 1679561) (lf 9150666052578913616040) (lf 14630469667)) (node (lf 1892519) (lf 4058707078566841499662) (lf 68727329415221) (lf 14630559834))) (node (node (lf 1663131) (lf 7852204085) (lf 53332287348821) (lf 8657969249)) (node (lf 88520954929301) (lf 68723570860061) (lf 4722803383716721328160) (lf 86871619387416)) (node (lf 18144022437905) (lf 127008023109831) (lf 132507057627309) (lf 131953878499386)) (node (lf 12550774955) (lf 62128917192783) (lf 8121147495) (lf 15435874405))) (node (node (lf 1187983) (lf 101167016493206) (lf 136903762026649) (lf 3162419)) (node (lf 7969822190145161560200) (lf 139101174472877) (lf 1892455) (lf 138548666662936)) (node (lf 88521357631633) (lf 15638143177) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 15906218125) (lf 1080978823225868432) (lf 4722911483303528431672) (lf 16107044970))) (node (node (lf 114910844559497) (lf 12953526425) (lf 53332555817037) (lf 3318163)) (node (lf 981886983952629915) (lf 4722659250934043246624) (lf 66527500755017) (lf 105563719991326)) (node (lf 417827) (lf 5436448781) (lf 65428660183091) (lf 13825294414)) (node (lf 62126769446929) (lf 6241820755) (lf 1794235) (lf 62126769446929)))) (node (node (node (lf 92919001391241) (lf 63225878454323) (lf 4353854988144777773078) (lf 974911)) (node (lf 17044108140563) (lf 103916399648923) (lf 6510338079) (lf 113259361976336)) (node (lf 88521357582479) (lf 1876173) (lf 495455339819909162) (lf 16241279011)) (node (lf 12416524455) (lf 114912858300559) (lf 112434676543674628493180980) (lf 131956025983066))) (node (node (lf 13758505101) (lf 16443154611) (lf 66526426882073) (lf 3187075)) (node (lf 101715631349911) (lf 106115557187765) (lf 63229100089443) (lf 10201096216)) (node (lf 53328528793617) (lf 1646665) (lf 1080994217999302828) (lf 12885450816)) (node (lf 7315234859) (lf 62127843418129) (lf 7986798679) (lf 16108003440))) (node (node (lf 13892722831) (lf 11946737814) (lf 1794139) (lf 3195205)) (node (lf 50031738724379) (lf 9298023808194401697964) (lf 4353927054535982366758) (lf 113260167282716)) (node (lf 106113677910161) (lf 1663051) (lf 132507057856721) (lf 786499)) (node (lf 11879637135) (lf 63228026216531) (lf 136905641107641) (lf 133057014022256))) (node (node (lf 7674638247921714299016) (lf 16711622809) (lf 68725718605901) (lf 3342697)) (node (lf 103914654638235) (lf 106115557105825) (lf 108807456308923179341512744) (lf 119857371365406)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 16443662563) (lf 138552290541646)) (node (lf 16174686381) (lf 14564368595) (lf 576529479565672540) (lf 16174686381)))) (node (node (node (lf 1171597) (lf 16308936883) (lf 119311441748119) (lf 576525630872207422)) (node (lf 47830836371463) (lf 846779546229620890) (lf 6376054863) (lf 15369109520)) (node (lf 87971601793166) (lf 47834058006599) (lf 62129722712141) (lf 113262180548666)) (node (lf 15637815465) (lf 936862535504150670) (lf 136905641320629) (lf 827488))) (node (node (lf 112710479126669) (lf 12685058197) (lf 53332287234073) (lf 3178789)) (node (lf 101715094446217) (lf 103916399665309) (lf 827491) (lf 10201333784)) (node (lf 35736342732817) (lf 7047159881) (lf 7584211023) (lf 12885688384)) (node (lf 7315365933) (lf 132505178595533) (lf 66528440393785) (lf 16644874360))) (node (node (lf 13892837519) (lf 35737953443865) (lf 423388948615217178) (lf 3342661)) (node (lf 10671595675) (lf 4228341791) (lf 127558852821158) (lf 15369207836)) (node (lf 106113677861009) (lf 120410416455883) (lf 132506990739664) (lf 16241279043)) (node (lf 11812552846) (lf 133605092925651) (lf 136905573990584) (lf 138554706460786))) (node (node (lf 5570453523) (lf 106115288604825) (lf 68725987057693) (lf 3309941)) (node (lf 121508719730837) (lf 106115490054304) (lf 132506789404841) (lf 126454441230366)) (node (lf 1482925) (lf 15906611405) (lf 134706483585203) (lf 15369683030)) (node (lf 12953460881) (lf 14832836821) (lf 16980549869) (lf 12953460881)))) (node (node (node (lf 1269903) (lf 3825639475) (lf 118761685926038) (lf 8658067521)) (node (lf 14429708439) (lf 35738222026781) (lf 53332287299617) (lf 133050571571216)) (node (lf 18144022470681) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 12483076154)) (node (lf 8560118009301034123400) (lf 1712209) (lf 136905641074869) (lf 16107044960))) (node (node (lf 1171471) (lf 12416606375) (lf 119311441764505) (lf 3309861)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 1876195) (lf 10201415704)) (node (lf 53328528744465) (lf 13490512009) (lf 1974385) (lf 12885770304)) (node (lf 12685025453) (lf 132505178595473) (lf 66528305946681) (lf 131956831289446))) (node (node (lf 114908697059465) (lf 12953526453) (lf 14698569931) (lf 3342667)) (node (lf 14698127515) (lf 35737953509409) (lf 1908841) (lf 133051376877596)) (node (lf 864779649745617040) (lf 119860593524939) (lf 1085497268139327664) (lf 119860592590926)) (node (lf 35737416605713) (lf 133055269994707) (lf 2072795) (lf 35737416605713))) (node (node (lf 99516339658901) (lf 9150449853405299277976) (lf 139103053652125) (lf 3187075)) (node (lf 8117414157133615939724) (lf 614467) (lf 136905372803241) (lf 136350046027806)) (node (lf 1368103) (lf 1695823) (lf 2007157) (lf 133055269191766)) (node (lf 132504104607917) (lf 14832803989) (lf 16980484285) (lf 132504104607917))))) (node (node (node (node (lf 1161964990027153414) (lf 132504104607889) (lf 65426915254343) (lf 1056831)) (node (lf 116560313385109) (lf 279256166205636634) (lf 6510338139) (lf 102264245534736)) (node (lf 34636696870935) (lf 1745097) (lf 59930564976683) (lf 786467)) (node (lf 3825606697) (lf 4058707078566841466894) (lf 68727597867093) (lf 15369715802))) (node (node (lf 1663147) (lf 12416622771) (lf 53332287348809) (lf 8657969217)) (node (lf 84122774184073) (lf 68723839311925) (lf 4722803383716452892704) (lf 10200834072)) (node (lf 35736342749209) (lf 117661570236615) (lf 139104127393965) (lf 133053390143546)) (node (lf 1417387) (lf 53331750412305) (lf 8121147479) (lf 15436914790))) (node (node (lf 13892722831) (lf 12349489318) (lf 136903761928345) (lf 3277113)) (node (lf 1269787) (lf 139101174472861) (lf 65427854876743) (lf 86871887822876)) (node (lf 106113677910173) (lf 14564270217) (lf 4722875450107926216752) (lf 13825065027)) (node (lf 8707709976289488486540) (lf 1728595) (lf 4722911483302723125304) (lf 16241279082))) (node (node (lf 114910844690577) (lf 16711688377) (lf 68725987057755) (lf 3162467)) (node (lf 1286173) (lf 4722659249834531618848) (lf 66527500754985) (lf 10603749406)) (node (lf 811043) (lf 7315628109) (lf 531488535422451794) (lf 131955220676686)) (node (lf 11216124826914660876304) (lf 7852433491) (lf 138554707230906) (lf 11216124826914660876304)))) (node (node (node (lf 110511187435657) (lf 63225878437907) (lf 4353854988144777674774) (lf 909407)) (node (lf 47830433718291) (lf 12685107379) (lf 6376087639) (lf 117657408552976)) (node (lf 720663361889681550) (lf 1876181) (lf 495454789460115498) (lf 16643981347)) (node (lf 11342766217) (lf 114912858267791) (lf 112434676557187076642734132) (lf 133055537627226))) (node (node (lf 11611119757) (lf 12685090997) (lf 66526963769429) (lf 3293443)) (node (lf 119307817394327) (lf 106115557187757) (lf 106993846205060452603936802) (lf 113259898847256)) (node (lf 53330676293663) (lf 5436416071) (lf 1135037413527748780) (lf 113262583201856)) (node (lf 4094042157) (lf 62128917192777) (lf 13798705064518622167126) (lf 16241279077))) (node (node (lf 1302671) (lf 1515577) (lf 51133398278219) (lf 3227973)) (node (lf 32437673615379) (lf 9298010295745849426076) (lf 4353927053985891008550) (lf 117658213859356)) (node (lf 88521223381137) (lf 58829979639883) (lf 132507057856689) (lf 15435874371)) (node (lf 11476983951) (lf 63228026183699) (lf 136904835801273) (lf 136355548954736))) (node (node (lf 7674638256168252850316) (lf 106115288703129) (lf 68725718605853) (lf 3178861)) (node (lf 103914386186389) (lf 106115288670369) (lf 108807751456828358694338600) (lf 10603986974)) (node (lf 1417385) (lf 14832771277) (lf 16443662547) (lf 119861129461846)) (node (lf 12953460905) (lf 14832804051) (lf 576529479565672508) (lf 12953460905)))) (node (node (node (lf 1269901) (lf 16308986035) (lf 119311441649815) (lf 8658067577)) (node (lf 10671562903) (lf 1548349) (lf 6376054815) (lf 126453501706256)) (node (lf 87971601760398) (lf 56630151028807) (lf 68726792478765) (lf 117660227125306)) (node (lf 12416524425) (lf 114363102478478) (lf 134706483601589) (lf 1876064))) (node (node (lf 112711552868493) (lf 16443220149) (lf 66526963769369) (lf 3195173)) (node (lf 119309428072601) (lf 139100906021045) (lf 860261) (lf 10201374744)) (node (lf 53328528777233) (lf 14027399367) (lf 7449960551) (lf 12885729344)) (node (lf 11879686315) (lf 114912858316945) (lf 66528440295513) (lf 16912449637))) (node (node (lf 1187857) (lf 66524816023593) (lf 423388398255423514) (lf 3162439)) (node (lf 102815008792731) (lf 1581121) (lf 1044962122311188646) (lf 126454307012636)) (node (lf 725166411895472272) (lf 13893214411) (lf 132506990739632) (lf 16643981379)) (node (lf 11812520078) (lf 133605361377491) (lf 1121530463204868280) (lf 138555109113976))) (node (node (lf 3025491222364862709779) (lf 136902151184553) (lf 121510733455517) (lf 3342709)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 136904835915977) (lf 10604068894)) (node (lf 1876141) (lf 14832738445) (lf 16309313715) (lf 126458199326806)) (node (lf 16174817457) (lf 16443449557) (lf 16980549853) (lf 16174817457)))) (node (node (node (lf 1400975) (lf 7852171315) (lf 118761685827734) (lf 8658034801)) (node (lf 117658348617879) (lf 68723839311931) (lf 4722803383716721393744) (lf 136349106503696)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 15369453626)) (node (lf 1400875) (lf 53331750412365) (lf 139104664330421) (lf 16241279072))) (node (node (lf 43432789811215) (lf 12416606359) (lf 136903762043081) (lf 3326245)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 1908965) (lf 131951596797976)) (node (lf 53330676293657) (lf 14564335817) (lf 62129856716849) (lf 131954281152576)) (node (lf 11879686285) (lf 132505178579089) (lf 66527500640313) (lf 133056342933606))) (node (node (lf 114909770817679) (lf 12416622745) (lf 990912328639266970) (lf 3162451)) (node (lf 12550660251) (lf 4722659250934311747632) (lf 66528037642343) (lf 136349911810076)) (node (lf 864779649611399312) (lf 1679437) (lf 1990771) (lf 13825212494)) (node (lf 62126769446957) (lf 133055538430163) (lf 2072763) (lf 62126769446957))) (node (node (lf 117108525703317) (lf 1531963) (lf 1135028616763703500) (lf 3219847)) (node (lf 8117414155484147122316) (lf 680003) (lf 9150666052579048063144) (lf 138549069316126)) (node (lf 1384615) (lf 61028331806795) (lf 68727597867123) (lf 136353804124246)) (node (lf 132503030833297) (lf 16443416725) (lf 1139544861982818492) (lf 132503030833297))))) (node (node (node (node (lf 4764917767) (lf 8855301943827363070096) (lf 4353854988144777773126) (lf 974959)) (node (lf 116560313417877) (lf 279256166205571098) (lf 6510338135) (lf 105562780467216)) (node (lf 88521357615255) (lf 1876169) (lf 495455339820105802) (lf 15435874339)) (node (lf 7046897705) (lf 4058707078016750108686) (lf 68727597867061) (lf 126458467762266))) (node (node (lf 909820593553129612) (lf 12685058227) (lf 66526963769431) (lf 8657838145)) (node (lf 101715094462613) (lf 68723839311917) (lf 4722803382616941264928) (lf 102264782405656)) (node (lf 53328528793625) (lf 126457663258823) (lf 1135039063399366860) (lf 136351925076026)) (node (lf 1532075) (lf 62127843434513) (lf 7986896999) (lf 868453))) (node (node (lf 10671497359) (lf 12349489302) (lf 977398781112287384) (lf 3350935)) (node (lf 32437673631771) (lf 139100905971869) (lf 4353927054535982596166) (lf 102265050841116)) (node (lf 88521357598865) (lf 15638012041) (lf 4722875450107926020144) (lf 14362001475)) (node (lf 11879669927) (lf 50033618231379) (lf 136905641238745) (lf 16643981418))) (node (node (lf 6493974569610265067656) (lf 12416524441) (lf 53332555816989) (lf 3211625)) (node (lf 3394471143134332141588) (lf 106115557171377) (lf 66528037642313) (lf 113260301500446)) (node (lf 368681) (lf 14027432139) (lf 531488535422451762) (lf 133054732320846)) (node (lf 12953460909) (lf 5973385237) (lf 2072701) (lf 12953460909)))) (node (node (node (lf 109962438246537) (lf 11289920812058490978322) (lf 4353854987594686316566) (lf 909375)) (node (lf 47830836387863) (lf 12685107371) (lf 6376087631) (lf 119856431841296)) (node (lf 720663361889681550) (lf 125358554317000) (lf 1941613) (lf 16912449571)) (node (lf 15637749927) (lf 113813078204559) (lf 139104933028083) (lf 136354072559706))) (node (node (lf 13758603405) (lf 12416622741) (lf 53332287332377) (lf 3326211)) (node (lf 101715094462601) (lf 106115557187741) (lf 15436906723) (lf 117657945423896)) (node (lf 35736342732825) (lf 5973352521) (lf 7584211051) (lf 117660629778496)) (node (lf 3288702989) (lf 53331750363153) (lf 2039929) (lf 16242221170))) (node (node (lf 13892837519) (lf 35737953542169) (lf 423388948615282762) (lf 3260741)) (node (lf 50029859659795) (lf 4362592315) (lf 128108608413863) (lf 119857237147676)) (node (lf 106113677893785) (lf 12175256455500821782594) (lf 132507057660081) (lf 868419)) (node (lf 96768433111182) (lf 102158438002440724053245970) (lf 136905574121688) (lf 138554572243056))) (node (node (lf 7674638256168252850312) (lf 136902151184565) (lf 68725987057749) (lf 3244397)) (node (lf 103914654638221) (lf 869298094524989600) (lf 136905372803303) (lf 10604027934)) (node (lf 1482921) (lf 15906513101) (lf 16443662515) (lf 14362083414)) (node (lf 11879653521) (lf 16443416787) (lf 576529479565541436) (lf 11879653521)))) (node (node (node (lf 1400973) (lf 133053390684339) (lf 118211661586583) (lf 8658067569)) (node (lf 118208171548823) (lf 35738222026805) (lf 6375989279) (lf 9664544784)) (node (lf 87421510402190) (lf 56630687948871) (lf 68727060930637) (lf 119859250413626)) (node (lf 15637881001) (lf 114363102445710) (lf 139104933028053) (lf 15435874400))) (node (node (lf 112711552966797) (lf 16443154581) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 119309428007049) (lf 103916399599773) (lf 893029) (lf 15369175064)) (node (lf 53330676293661) (lf 14564270279) (lf 7449960527) (lf 15369502784)) (node (lf 12684992683) (lf 132505178595529) (lf 66528440164409) (lf 16913309820))) (node (node (lf 2951695242168969052168) (lf 66524816023577) (lf 14832853203) (lf 3211591)) (node (lf 120407194837147) (lf 35738356260921) (lf 127558852591782) (lf 10469851164)) (node (lf 864779649745649816) (lf 14698520779) (lf 132506990543024) (lf 16912449603)) (node (lf 11409866894) (lf 1089990970954121427) (lf 136904768684216) (lf 11409866894))) (node (node (lf 1220629) (lf 136902151184537) (lf 121510733389981) (lf 3252619)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 136904835915945) (lf 131951999451166)) (node (lf 1876149) (lf 15906480269) (lf 16309182643) (lf 14362165334)) (node (lf 16174686353) (lf 14564368533) (lf 16980549821) (lf 16174686353)))) (node (node (node (lf 1663119) (lf 4094107701) (lf 118211594469526) (lf 8658034785)) (node (lf 1253401) (lf 68723570860085) (lf 3579091739248066953248) (lf 138548129792016)) (node (lf 35736342749213) (lf 118211393167559) (lf 139104396091597) (lf 126456320278586)) (node (lf 58827831877675) (lf 53331750412361) (lf 9298262528114529304756) (lf 16643981408))) (node (node (lf 43432789794823) (lf 12416508055) (lf 119311441666201) (lf 3244331)) (node (lf 7969822186296669536392) (lf 139101174472885) (lf 1941733) (lf 133051108442136)) (node (lf 53330676293649) (lf 15638077641) (lf 62129722695761) (lf 133053792796736)) (node (lf 15906250925) (lf 132505178546321) (lf 4722911483303528562776) (lf 136354877866086))) (node (node (lf 97316510998665) (lf 16711622837) (lf 1810525) (lf 3211609)) (node (lf 14698143899) (lf 4722659250934311747616) (lf 62129454243913) (lf 138548935098396)) (node (lf 319523) (lf 6241755211) (lf 64329148424243) (lf 15369617486)) (node (lf 35737416572945) (lf 133055538446547) (lf 1990875) (lf 35737416572945))) (node (node (lf 117110136316053) (lf 33539064487979) (lf 1135028616763703452) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 811075) (lf 8855486620552901755048) (lf 12885426211)) (node (lf 15503532199) (lf 4058707078566841499718) (lf 66528306159701) (lf 138552827412566)) (node (lf 106114751733905) (lf 9003002018649834406036) (lf 1056887) (lf 106114751733905))))) (node (node (node (node (lf 4765048839) (lf 1466419) (lf 3468384250458863616022) (lf 974943)) (node (lf 1237015) (lf 103916399648939) (lf 6510338127) (lf 9664225296)) (node (lf 88521357615247) (lf 1745101) (lf 495455339820105770) (lf 868387)) (node (lf 11879653543) (lf 114912858300615) (lf 112434528969722038816768052) (lf 14630600794))) (node (node (lf 10537279629) (lf 12148170901) (lf 53332287348761) (lf 3162371)) (node (lf 88520954929289) (lf 68723839311901) (lf 1859683) (lf 105563317338136)) (node (lf 35736342749201) (lf 126458200129735) (lf 1135039063399366828) (lf 138550948364346)) (node (lf 1417261) (lf 62128917192781) (lf 7986896983) (lf 1876074))) (node (node (lf 113810124972175) (lf 12349390998) (lf 1117012018828214424) (lf 3178821)) (node (lf 50029859676187) (lf 139100905906333) (lf 4353927054535982596134) (lf 105563585773596)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 4722875450107657584688) (lf 14630469699)) (node (lf 11879669903) (lf 63228026200147) (lf 136905641238713) (lf 16912449642))) (node (node (lf 7674566190327676371080) (lf 16711622825) (lf 68725718605909) (lf 3309929)) (node (lf 3394471143134332141580) (lf 106115557171361) (lf 66528037642281) (lf 117658348077086)) (node (lf 434217) (lf 14832738507) (lf 531487984525656114) (lf 136353267253326)) (node (lf 11879686289) (lf 7852499029) (lf 68727329366109) (lf 11879686289)))) (node (node (node (lf 109962438312073) (lf 12550840499) (lf 119311441748167) (lf 778303)) (node (lf 47830836371475) (lf 12550824107) (lf 6376087583) (lf 9664462864)) (node (lf 87971601793174) (lf 1630279) (lf 68727060930667) (lf 105565599039546)) (node (lf 12416589993) (lf 114363102478534) (lf 136905641320661) (lf 138553095848026))) (node (node (lf 95118293082253) (lf 16443187381) (lf 66526963769417) (lf 3350935)) (node (lf 119307280507017) (lf 139101174472891) (lf 16242213091) (lf 119856968712216)) (node (lf 53328528777241) (lf 7047094345) (lf 7584211047) (lf 119859653066816)) (node (lf 7315267629) (lf 62128917192721) (lf 66528440393833) (lf 16643981413))) (node (node (lf 1695887) (lf 66524816023605) (lf 423388948615282714) (lf 3293509)) (node (lf 50031738740763) (lf 4362592287) (lf 127558852821190) (lf 10469769244)) (node (lf 106113677893777) (lf 12175328513094859710530) (lf 132506789224625) (lf 16107044931)) (node (lf 11812552870) (lf 120410953392339) (lf 136905574121656) (lf 136355683172466))) (node (node (lf 7674638256168252833928) (lf 136901614280857) (lf 68725987057741) (lf 3285391)) (node (lf 103914386137229) (lf 106115490054320) (lf 132506789404873) (lf 15369224222)) (node (lf 1876137) (lf 14027432077) (lf 134706483716307) (lf 14362124374)) (node (lf 16174686377) (lf 14295916693) (lf 576529479028670524) (lf 16174686377)))) (node (node (node (lf 1663117) (lf 1482805) (lf 118761685926086) (lf 8658067553)) (node (lf 14429659287) (lf 35738222026797) (lf 53332555800609) (lf 131951059927056)) (node (lf 1318945) (lf 56630151012359) (lf 68727060930605) (lf 12483035194)) (node (lf 15637749897) (lf 113813011087502) (lf 139104933028021) (lf 868448))) (node (node (lf 918828892453732493) (lf 9002857885867424759956) (lf 136903762043093) (lf 3260709)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 958565) (lf 126454038577176)) (node (lf 35736342700049) (lf 15638012103) (lf 7449927759) (lf 126456722931776)) (node (lf 15906218155) (lf 114912858284177) (lf 66528306077753) (lf 15435907174))) (node (node (lf 97316511015053) (lf 11511056563710483300376) (lf 14832853147) (lf 3244363)) (node (lf 12550643867) (lf 35738221944865) (lf 127008761233574) (lf 131951865233436)) (node (lf 864779649745649808) (lf 14698537163) (lf 132506722107568) (lf 117661569302606)) (node (lf 1450033) (lf 119861130461395) (lf 2072819) (lf 1450033))) (node (node (lf 29138736029715) (lf 136901614182553) (lf 139103053717661) (lf 3342711)) (node (lf 8117414157133615939732) (lf 581699) (lf 136905372803273) (lf 133051511095326)) (node (lf 125356406571176) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 131955757547606)) (node (lf 106114751766673) (lf 16443482325) (lf 16980484317) (lf 106114751766673)))) (node (node (node (lf 1400987) (lf 3825639445) (lf 1777753) (lf 8658034753)) (node (lf 48932092846089) (lf 68723570860077) (lf 4722803383716721393696) (lf 85772107743256)) (node (lf 53328528793629) (lf 127008023060679) (lf 139104396091565) (lf 12483117114)) (node (lf 1342104577746755618) (lf 44535523123217) (lf 8121147507) (lf 16912449632))) (node (node (lf 10671497359) (lf 12013854871) (lf 136903762043033) (lf 3211569)) (node (lf 7969822190145161576584) (lf 106115557073053) (lf 2007269) (lf 136349643374616)) (node (lf 88521357631641) (lf 14027399305) (lf 62129722695729) (lf 136352327729216)) (node (lf 15906349229) (lf 941365585509941392) (lf 4722911483303528562744) (lf 138553901154406))) (node (node (lf 114910844559501) (lf 12953526441) (lf 53332555817045) (lf 3277145)) (node (lf 14698373275) (lf 4722659250934311682080) (lf 62129454243881) (lf 102265185058846)) (node (lf 352291) (lf 6241787981) (lf 65428660183123) (lf 126457662455886)) (node (lf 62126769446953) (lf 1744981) (lf 1990843) (lf 62126769446953))) (node (node (lf 117110136348821) (lf 34638576115755) (lf 1135028616763637916) (lf 85771570872336)) (node (lf 1302559) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 14362001443)) (node (lf 15503532199) (lf 3468348217263261270030) (lf 68727329415253) (lf 14630518874)) (node (lf 132504104607913) (lf 1761367) (lf 1056879) (lf 132504104607913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe84298848706f9 0x14bc298875e8fab 0xbdc17e84c48faf 0x5740b184c68fb3) (w 0x1f6e19d830c82bb 0x1f761cb83330725 0xb823efc5a10989 0x136c3ce47e18256)) (q (w 0x10cc35b47e38f2a 0x1aea3f3c4db0fcb 0x1fa63e587990866 0x1fae02483b30725) (w 0x1f963de87e50f29 0x111a3f6c0cf0e2d 0x10f418647ef8676 0x1fc624484a2887b))) (q (q (w 0xebc34947f38256 0xebc34047f58f72 0x14bc30847f78dea 0x1fee0bc84c68ff3) (w 0x92c12247fd8486 0x20060c685008fff 0xe54401c3650fb5 0xecc1db830c900b)) (q (w 0x20261a9830c900f 0x146432586750cd9 0xe64251451985fe 0x1e2423286d69017) (w 0x132c0bc8248901b 0xebc09c84a2901f 0x16842d187729023 0x14b429987b89027)))) (q (q (q (w 0x120c242876a902b 0x1ef42d4877a902f 0x122c3bf48139026 0xe5a40bc8170eda) (w 0x12243744805900a 0x123c37548198906 0x1a3a40cc8190efe 0x128a40dc12b024e)) (q (w 0x16ec2a3481d884a 0x1e1240fc2e10946 0x1902410c76b0642 0x5a410686310cf2) (w 0x18c604c8114841b 0x190619b84cd09fd 0xb6a411c353071d 0xa742f548258536))) (q (q (w 0x154a14ec6130b0a 0x106a413c55706da 0x1322414c3330676 0x1684299882b89b6) (w 0x20be26d85c2905b 0xc32418c5a10c26 0x20ce19983250762 0x134241ac4ed0aa5)) (q (w 0x1cdc27688378302 0xb7a41cc73f0e76 0x24c087483b859e 0x20fe0288110907b) (w 0xbd2420c2cd05bd 0x1894370484383fe 0x122425048458dd6 0x1c3c3128716908f))))) (q (q (q (q (w 0x212e30c879e9093 0x21363bf86250e5d 0x18ec17f862f0ca1 0x2146190838e909f) (w 0x73a21ec4390879 0x211c39848538302 0x215e026875a90ab 0x216624384910ed9)) (q (w 0x216e39884850e59 0x1f4a42ec2070505 0x1b8242fc77d0b46 0x742430c2cd05a2) (w 0x79417948638346 0x60412448658582 0x21a621f85d090cf 0x173a435c18d02ed))) (q (q (w 0x374397486d8322 0x1e72437c3c3089e 0x5da438c76d0b46 0x21d63da887383ca) (w 0x21d243bc05103a1 0x1dc40bb487583d6 0x21ee32382fe90f3 0xbca43ec7b502ed)) (q (w 0x168c392487f8582 0x168c37c48818e26 0x14c437248838dce 0x18bc31d48858dea) (w 0x87c328862f82d2 0x13c0ea421f85fe 0x752443c1a50c77 0x12c08848898032)))) (q (q (q (w 0x22362c685d09117 0x124e24984850dd5 0x21aa447c1eb10e5 0x17442ea84bf0b22) (w 0x2246025811490d7 0x134395489381b6 0x225e0288114912b 0x226639f859f0e79)) (q (w 0x74a44dc1f305dd 0x1214250489d8302 0x1efc27687cc913f 0x228e1e4844e9143) (w 0x1dca452c58d0b99 0x1e72453c77709da 0x1e72454c6170c26 0x1cfa455c61b0c42))) (q (q (w 0x1e72456c7310c3a 0x22b645686250c3e 0x1e7c0bb888f10fd 0x7e4179487f8f26) (w 0xfe40788084915f 0x89412140f18462 0x1352458c181111e 0x6040ea48b38302)) (q (w 0xc9c45bc023116b 0x22e602783950726 0x22ee37885370dc9 0x22f63dd83c90f09) (w 0x22fe14d82990db9 0x230638e82990da5 0x230e36c82990e45 0x1b7a462c1a503a9)))))) (q (q (q (q (q (w 0xf2439e4887910e 0x231e2f085df0e5e 0x2326378882b0de9 0x2322465c2cf05c1) (w 0x232637886f50a5e 0x23363ab85370ee5 0x124c3b684890dcd 0x1e5424486f08927)) (q (w 0x1bdc25486f2919f 0x234e254879691a3 0x235646884890f36 0x1e4a042c2270109) (w 0x232246bc6ef0912 0x1dfa464c6f90b42 0x74246cc6cf018e 0x237602788db834a))) (q (q (w 0x15542a9833d09fd 0x14cc29787c091bf 0x8a42b6821491c3 0x5ec0f581d291c7) (w 0x16a42d2877891cb 0x1bc406286d291cf 0x18743e548e98e3a 0x173a455c8ab0f32)) (q (w 0x155a475c4bb097e 0xf02476c33b0682 0xe5c19d88ef86ca 0x11ac3bf48f1872a) (w 0xf02479c6cf0f3e 0x170247ac303060e 0xa9c16e48f78af6 0x5400d806491f3)))) (q (q (q (w 0x23f6287850691f7 0x23fe04a813f021d 0x17a2480c2a70bd9 0x81c2b249038a1e) (w 0x241e1cc8394920b 0x17ba484c4bd0a55 0x12343bf490b8542 0x13642df490d8eb6)) (q (w 0x24462bd86f8921f 0x17b2489c1790995 0xd0c00649158526 0x244648886fa922f) (w 0x11c448cc2a10bd9 0x18a431380029237 0x18a619983268c4f 0x17ba48ec57b0bd9))) (q (q (w 0x18a41c9491f8a1e 0x75c16f4629872e 0x248e0eb82e09243 0x24960ff82cb05dd) (w 0x1d62493c16b02da 0x24364868483090e 0x246a494c3b50619 0x11c42f4492b8c02)) (q (w 0x24be48c86ce925b 0x24c63ad84850ead 0x24ce24384890dc9 0x24cc3ad84950dd5) (w 0x24d614c82dc9267 0x136c49bc3af0a8d 0x216642c89309273 0x1bca498c1f30de9))))) (q (q (q (q (w 0x74249dc7970912 0x74249ec1b50372 0xf0c2b3493f830e 0x250e1f683d89283) (w 0x14a24a2c25f05dd 0x13bc2a849478a9a 0x12961d784a49293 0x196a4a5c29305bd)) (q (w 0x1da2323c6470cf2 0x13642e1465b8af6 0x253e18e841a929b 0x1c3a4a8c50f0a89) (w 0x121c39849538bc2 0x255e06e889692ab 0x216c04c89550e56 0x2556190839690b7))) (q (q (w 0x216c39784830e61 0x1b84244873090b7 0xa84363485b90b6 0x256e26d85be92b3) (w 0x10644aec3f10619 0xe4a4afc36b1052 0xc741c7496180a2 0x259600f81d092c7)) (q (w 0x13fa4b3c1710409 0x25a62a885550322 0x25ae3a0857b0ac5 0x9e24b6c2070491) (w 0x8bc2ce496f82d6 0x16fa4b8c5cd0baa 0x6d40e649738af6 0x25de26d854292eb)))) (q (q (q (w 0x17342e8819509f9 0x182c300854692f3 0x25f60c885d492f7 0x15024bfc1d70a8d) (w 0x1441cb49818a1e 0xbd411582f29307 0x173425f8970930b 0x262601f8110930f)) (q (w 0x5a24c5c4db0a8d 0x18044c5484f909e 0x324365498d8c16 0x11ac2f7498f8ed6) (w 0x12b24c9c50f1323 0x18943a044ad8972 0xcd419149958c2e 0x11f4183847e932f))) (q (q (w 0x11fe1d784a288fb 0x26662e681950ba1 0xa0a4cdc1f103a1 0x18424cec2d10536) (w 0x185c308499f8b3e 0x23e24d1c4831343 0xdc429548f98c32 0x105420983fc8a57)) (q (w 0x14c41d0838087fb 0x14b42878504934b 0x64c19c800e934f 0x26a627685568327) (w 0x11424d5c14d05e1 0x13642ab49ad819e 0x95417085c303ae 0xd2c0638450935f))))))) (q (q (q (q (q (q (w 0x15440de852a9363 0xd2c28549b38aae 0x154c290830c936b 0xe8c25149b791da) (w 0x136c21985c29373 0x26f6190841c9377 0xe4a49fc93f03a9 0x19624dfc0210032)) (q (w 0xc1a7862d0c8a 0x19662d08610869f 0x15024e0c1450225 0x15024e1c4dd0756) (w 0x51408549c58742 0x21c20549c7807e 0x272e1d183809393 0x119424f49cd8076))) (q (q (w 0x27461ce84a2939f 0x127a4e9c433093d 0x136426249d588c6 0x276618a840a93af) (w 0xbfa4edc471093d 0x136c3ef46518ca2 0x277609d82dc8fbf 0x17324efc3990941)) (q (w 0x118c24d49e18a92 0x279618a837c93c7 0x17424cec0cf1339 0x92c17a49e784d2) (w 0x27ae0ca82f493d3 0xe3a4f6c325082d 0x107c24f49ef864e 0x27ce067844e93e3)))) (q (q (q (w 0x10124e2c6211389 0x120c22649f5862a 0x193c330867093ef 0x91a4fcc2ff0b12) (w 0xe8424d49fb831e 0x13440c485d493fb 0x5fc26849ff89ea 0xbfa501c4f51403)) (q (w 0xc8c267464b8c96 0x133c40084d6940b 0x281e27685cc9003 0x12824fbc46313ed) (w 0x63427e4a0988c6 0x1752506c5d51417 0x193c17f4a0f93ae 0x284624786108c9f))) (q (q (w 0x136c2d0861b0b79 0x285630c86109427 0xbfa50bc03b0705 0x275c2e646478c8e) (w 0x286e18a84c49433 0x150250ec0c908a1 0x4ac24f4a1f8a2a 0x288e19084169443)) (q (w 0x1542512c30f0fa9 0x98c2e84a2789da 0x62e0c5800e9453 0x19022cec4bf0b39) (w 0x12f429446418976 0x13ee25d84fa8a53 0x140227ec4bb09f9 0x12f429245018976))))) (q (q (q (q (w 0x149e25e85268a4b 0x13a227fc4bb09fd 0x12dc2c444e98966 0x28ae31287f28b13) (w 0xd3218dc2f70635 0x12cc275434d85f2 0x162e25b858a89d7 0x146a2c3c4b70b0d)) (q (w 0xbec1e6451b896a 0x57e0af819e879b 0x12aa0cfc2f70631 0x12f44a3416382c6) (w 0x12ae31088108633 0x11fa408c2cd1049 0x58410648258c42 0x83617288b082c3))) (q (q (w 0x102a172c2f9069d 0x189424f434f890a 0x251e24a89b89163 0x1502516c48313a9) (w 0x120c2274a2f8c42 0x285e24a8a169463 0x1bc2437c85b10dd 0x18744dd48c99192)) (q (w 0x207e30f881e9377 0xa252c6210949 0x18b4001462b8c56 0x18b631981688007) (w 0x5a2319c63502d1 0x18e40b446358c6e 0x18de32482fe82d3 0x16aa17fc64d05fd)))) (q (q (q (w 0x19e433145ab8cee 0x192633c86528c73 0x18da316c67b0c59 0x19d431946378cf6) (w 0x192e33a864a8c67 0xbfa31ac66f0c69 0x198431542ff8cde 0x1936330864e8c57)) (q (w 0x58a001c6450005 0x12ba0b1c4b105fa 0x63432044af8972 0xc661b683188c83) (w 0x2692322c6191021 0x123c4d6464f890e 0x194e0948946891f 0x21ba330c6171459))) (q (q (w 0x122c45146638186 0x19d630b8a108cdf 0xe1233bc5a11375 0x406229840d0202) (w 0x19e6299834b13c9 0x6f40b584ff0aad 0x14cc308467b9212 0x21be1a5844c9023)) (q (w 0xbac451c3710aa9 0x2696196884e928f 0x138e27084e3109d 0x114a4ddc29b1081) (w 0x14744b449e58696 0x28b629a86109423 0x28ce1ca801d071d 0x15442ab81bd1211)))))) (q (q (q (q (q (w 0x28de12a82dc946b 0x2642152c2a50c5d 0x163c50349918542 0x28ee15f82f29473) (w 0x155251ec46b1361 0x9542e04a3f9246 0x290e27689b29483 0x155a3ffc2070ffd)) (q (w 0x158a490c4ed1242 0xa4c1794a458952 0x14342aa4a4783ae 0x14cc50d4a498bde) (w 0x7419383949437 0x2402526c9ef1497 0x1842480c57b08d6 0x9544174a4f8a62))) (q (q (w 0x13a633284e894a3 0x284a4fac3c913e9 0x12a42824a538af6 0x295e12582e094ab) (w 0x17aa52cc00d0179 0x6444f54a5b8a1e 0x14d41a5837c93d7 0x2466235891894bb)) (q (w 0x145628b8515109d 0x92c2db897f05e9 0xbca2dbc5bd0b86 0x23e24bfc1f90556) (w 0xf0c20c4a5f8496 0x298e13185d494c3 0x3f2532c2611355 0x6a428d4a678106)))) (q (q (q (w 0x4d44584a698a0a 0xf3632383cc94d7 0x1062323c34b14a9 0x11e41864a6d812a) (w 0x15ec2f4447988ee 0x29c61ed841694df 0x29ce18f84ef099d 0x154a53ac31f099d)) (q (w 0x106a53bc555067a 0x80c2ab4a79812a 0x170c110858894f7 0x25c20d42218b7a) (w 0xd7c1ae837c8b13 0xd8c1ae850494fb 0x19a6317866894ff 0x240a540c12b05b9))) (q (q (w 0x240cc4a838af6 0x2a1604280bc8333 0x2a1e26b833709a1 0x2172544c3a10945) (w 0x14342ac4a8b8186 0x2a3e2dc85ec951b 0x145412981df05b5 0x17bc2f685850b06)) (q (w 0xbc407880c085b7 0xc0c18f8a7081e3 0xc042778a349523 0x2a5610982429527) (w 0x128254bc34b0701 0x11cc1864a9988e2 0x80c17a4a9b88ea 0x24864ef8920953b))))) (q (q (q (q (w 0x128254fc33712e1 0x98c1774aa18742 0x91c11182149547 0x10ec20d4aa58492) (w 0xfa44014aa7863e 0x2aae27b830c9553 0x2ab621d84370619 0x29d2557c41f1455)) (q (w 0xcd45024a7589e6 0x11041864ab1899e 0x9d417a4ab38886 0x2ad61fb897084eb) (w 0x1f6a55bc4ed140e 0x25c23edc3f106d6 0x91a55cc30309ee 0x175455dc41b099a))) (q (q (w 0x173a55ec269012e 0x194255fc59704ba 0xcf44b843e187c2 0x289420b4ac18606) (w 0x2b0e12e85d0944b 0x1752562c2330b39 0x2b2627a8ac784ce 0x1672565c009017d)) (q (w 0x27d2566c4fd02da 0xe642aa49f58b4a 0x2b462c88ac2959f 0x28be1d0850f145d) (w 0x24822acc1fb0ab1 0x118c48149218536 0x2b5615582ee95a7 0x133a56bc19109f9)))) (q (q (q (w 0xf242024ad98642 0x2b7625484c495b7 0x18fa56fc5990ba1 0x25e20f1c1e30c5a) (w 0xc32316c3030b2a 0x86c2c5463f87da 0x18ba10dc5630ace 0x4cc2504ae183ba)) (q (w 0xc745384ae3875e 0x18dc32a4ae58606 0x76c0ef862e8cab 0x2ba61a4839295cf) (w 0xbc2575c30f0989 0x98c1784aed829e 0x1934338858695df 0xd9e1b3895c8b0f))) (q (q (w 0xe3a4aeca61089d 0xda42a84a61866e 0xec4276885115e3 0x24a61d8892895e7) (w 0xc341da84f71469 0x258e1da896295eb 0xe5257bc18f0aad 0xc844288af9803a)) (q (w 0x2bf618e8a3295f7 0xbca1b4c3690cf5 0x2bc451a467b837e 0xda61b4896895e3) (w 0x28d24b4c0930489 0xed41808a33066e 0x2c06187840a95ff 0x28d2581c2070acd)))))))) (q (q (q (q (q (q (q (w 0xc3c1a884c509b2 0x241a582c3950726 0xfa41ed4907861e 0x2c2611e85d0960f) (w 0x2c2e26783411001 0x882586c36d0619 0x1fc2110c64d0ce2 0xf242044b0f8732)) (q (w 0x29e621e8a789623 0x3ca589c8130c21 0x169c56d4b158576 0x2c6619a8a32962f) (w 0x114258dc5970ba1 0x3243374b1d88ca 0x2c7e1e4844c8cdf 0x2c8618683710aa1))) (q (q (w 0x19c224ec4650939 0xfcc2ce46718c56 0x173a592c5cf1647 0x11c42f64b278466) (w 0x2cae04981129653 0x2cb6304860311ed 0x14562c285830a29 0x151a597c603093d)) (q (w 0x18c0ad4b3189b2 0x2cd623188b09667 0x6b41b083e5043d 0x39e07380e50306) (w 0x20920d6c4650941 0x14b44a8421f8866 0x93c15182dc86c3 0x25462328a6a87cb)))) (q (q (q (w 0x29ae14a824d05b9 0x232a59bc11d05bd 0x7645704b3984aa 0x11945184ae18ca2) (w 0x2cf62ff86529677 0x74259fc1f503a1 0x13c1cb4b4183d2 0x2d161f483d69687)) (q (w 0x74a0b0c07102c1 0x1441ca4b4783ea 0xb8e0eb82e29693 0x2d2e15d826b05e1) (w 0xbc251dc1f71475 0x1240e94b4d8576 0x2d460dc8554969f 0x1142588c5a71621))) (q (q (w 0x4cc3614b538696 0x26cc46a89d696ab 0x181c30585dd08b6 0x17641878851119e) (w 0x20642498933071e 0x182c5824b5791ae 0x129c2854b058c0e 0x1f6c00c845a96b3)) (q (w 0x2d6e1ab838f072e 0x105c40c893311ae 0x24444954b5d8926 0x2ad655a85cc9257) (w 0x104c26284d91256 0xc3c37d86070c16 0x24cc18e8a9b0d86 0x1bac46b88190926))))) (q (q (q (q (w 0x1bd2495c8d50dee 0x24ac4af891f16ae 0x17742f086df0542 0x117449d86fb0c02) (w 0x2d7418e8a9b0d86 0x235c40c84931266 0x75222bc81908ae 0x181c30584cb02f2)) (q (w 0x6446a830f1257 0x115c22d85dd003e 0x24ca22bcb5d1032 0x1bd24afc819160a) (w 0x177446a895f134e 0x115c1a48387071a 0x1bec40c893316ba 0x2b344bc438d9276))) (q (q (w 0x24442b1445792e2 0x18042a0495f8c0e 0x13c40249718c16 0x235c22b840f134f) (w 0x257c1e784c11266 0x20641e986f711aa 0x2b361c683c30926 0xc7421d8ac1071d)) (q (w 0x24cc46b895f159a 0xf4c46a86f70786 0xe3440c84590926 0x2b06027839292bf) (w 0x258c1868acd8762 0x24cc46b845912be 0x124c40c838d079e 0x7540bc88c8871b)))) (q (q (q (w 0x20642ec838c92bf 0x24cc1ab8818871b 0x1bc424983211686 0x288a1c6c933071a) (w 0x235c40c832116b6 0x2062582c9330926 0x178438b4b578bba 0x181c305880e96b7)) (q (w 0x5ac0f488de901f 0x1174239892e96bf 0x181c3058a0e925f 0x233c5ab88d5061e) (w 0x124c21b8b5d160a 0xa843008a5a941f 0x2d8e0f4817696c3 0x17ac2868553031e))) (q (q (w 0x1b3c1508b610f32 0x15e42cc845b01b2 0x2d5c30085cd156a 0x176450784370f3e) (w 0x1224249893306ae 0x24ec46b8819071a 0xc3c303860b13ae 0x2c144678b5711aa)) (q (w 0x180449749d796ba 0x15ec1c684891032 0x6400f892a925f 0x275c3ce892f08b6) (w 0x17643cf85e10e2e 0x233c40c88d506ae 0x24cc5ae830f160a 0xe342448b570f36)))))) (q (q (q (q (q (w 0x203c307885c9257 0x233c5ab88d5061e 0x178438b82a1160a 0x20645ae85d90f3e) (w 0x116a407c38d0912 0xd4442eca9b01b2 0x2d7418e892b061a 0x206449988d70926)) (q (w 0x115c3f184c4925f 0x182c3cc880f0826 0x2d5c46a830f0c0e 0x1b3c0628b05119e) (w 0x17642f08717125e 0x24cc5ae831d1256 0x122446b88190926 0xc341a88acd071a))) (q (q (w 0x235c5ae831d1256 0x181e40c89330926 0xf3c49988d7134d 0x181c249840f1032) (w 0x203e3f185468c17 0x25c2467cb431265 0x115c3cf87e30a1e 0xf4c1e788d70bb2)) (q (w 0x1e6424988190c0e 0xc8449d838d0912 0x24cc1cc83b1119e 0x181c1e7830d0c16) (w 0x2b0446b88190926 0xc745a1438d9266 0xe362498933071a 0x20641c684590c0d)))) (q (q (q (w 0x11661b283be871b 0x2432249c04b0719 0xe32303c38d01ba 0x45442c860b8132) (w 0x181e249838d0c0e 0x182c40cc0db0229 0x124c1c685e1102e 0x2274193460b8e2e)) (q (w 0x153c41b48598666 0xc9c42c806311ea 0xccc249841507b2 0x24c0ad489d895e) (w 0x18c47a81f3119f 0x235404c885891ab 0x116c1b58a9b0902 0xccc2ee85d9113a))) (q (q (w 0x3744c189610222 0x124c3c9838d06ae 0x37408a44818c0e 0x1206249838d0902) (w 0x56a42cc4a90995 0x2356134889d85d6 0x235412288e30b9d 0x1e6427e897b0fc6)) (q (w 0x96c05e48d583ae 0x5dc21c807d80fa 0x20cc0f981e902b6 0xc84031800d11aa) (w 0x20a44c181d1127e 0x26fc010801f0732 0x9ec303879301a2 0x45424088170c16))))) (q (q (q (q (w 0x124e249838d0226 0x106a305c01f03a9 0x124a46ac3951552 0xe3424088170132) (w 0x106419a83248903 0x7844dd4493883a 0x235e04c8890902f 0x116a486c181048d)) (q (w 0x23d41e083d906d6 0x12bc03184d10a9e 0xc9c0c085dd03a6 0xd5c4c189610666) (w 0x14408a81110132 0xe3406e838d0c0e 0x14401081149257 0x2272497c38d0c0e))) (q (q (w 0x173c223489d8166 0x56c0f988f509fa 0x1e22499c063113a 0x10fc1d8878d131a) (w 0x9144718933087a 0xc7441080db113a 0xc8449f80d10732 0x1e0c242876b1306)) (q (w 0x75c24084831256 0x45400f81d100c6 0x144089892f12c2 0x56a44ec38d0c0e) (w 0x23d405e893383e6 0x15d410a83db044e 0x75406880db0472 0x25840e88063001a)))) (q (q (q (w 0x24bc4c1831d0226 0x14408a801f127e 0x227420c838d0c0e 0x1214241892b0ed6) (w 0xb8442d489d8902 0x2274122824b05d6 0x45c00f81d103ae 0x183c3008113022a)) (q (w 0x181e1c6860700a2 0x181a42dc54f0b99 0x120c495876b0132 0xe361c68481090a) (w 0x1322240c13b0d5d 0x2640894607861e 0x24ae1a4850a913b 0x25ca497c32109ad))) (q (q (w 0x23ac3d8493b8fc6 0xbdc32a819e92e3 0x195626c84c6833f 0x1e8a4bdc36b0781) (w 0x263625c84bb15b2 0xc844aa88d51379 0x269e1a9839291ab 0x106a4dec4a9098d)) (q (w 0x10624ebc341066e 0x20a457e4a0f888e 0x1dd41b0877c9553 0xe645744acd8bb2) (w 0x2c1627684d095d3 0xc9a5abc3f30889 0x12a42834b5d876a 0x25b60bc896c96c3))))))) (q (q (q (q (q (q (w 0x5da5b2c337064d 0xcd41934b678386 0x2dae068811096d3 0x1d625b6c4a90ac9) (w 0x2dbe3ad87690cc2 0x2a225b8c3a50a8d 0x4a43424a898c42 0x27125b9c7310dc2)) (q (w 0x31436b49c58a62 0x15025bac7210dea 0xcf42e94b778c2a 0x183c58e4b798676) (w 0x1a640f8873c963b 0x2df63d6817696f7 0x5da5bfc1eb03ca 0x640e84b818e36))) (q (q (w 0x28c61e48a309707 0x5da5c2c34b1639 0xe941b04b878dde 0x8e444386e51713) (w 0x7a414886810dea 0x180c5c381b303ce 0x176c37d86f303ae 0xa9c4c948878dbe)) (q (w 0x2e2e06b86c29327 0x1bec37986e91326 0x1bd430185db0bc2 0x1b7c0dc81e9110e) (w 0x23442634887970e 0x18343048b8d8bbe 0x5e437c84db171f 0x6840e781810de2)))) (q (q (q (w 0x2e0c1484b91970e 0x2e4437a88df037e 0x221c0e781810472 0x1b7c5c381a10dde) (w 0x182430185be910f 0x218444386e09723 0x984132826904b6 0x1824301895a910f)) (q (w 0x2e4e39a817692b7 0x1c3a5cac1e91705 0xb3c4308b978bb6 0x17a25ccc261110e) (w 0x180c06b86c708d6 0x1cf42bd85e10e5e 0x2e6e39c850f0bbe 0x1caa5c4c6031711))) (q (q (w 0x79c3428b89009e 0x8e40e781d503ae 0x9a439f8b9b0522 0x96c1328b93034a) (w 0x1c3c39c8b990e82 0x221c167826110c2 0x73c11c82909737 0x1cec0f48b95173b)) (q (w 0x218438781a51736 0x99444382cf1726 0x1cea5cdc26104b6 0x15ec39b88df12b6) (w 0x177c0e7873d0302 0x6e40df873f0e6a 0x2e4c5cc87411736 0x221c167870f034a))))) (q (q (q (q (w 0x218412d826904ca 0x2422443c2610496 0x2e662a9855706da 0x25ca5cdcb890e75) (w 0x12a44da497389b6 0x2e861d184a0973f 0x1c3a5d1c04b0225 0xc542654ba58bbe)) (q (w 0x2e125d3c60d0c12 0x4fc36387310192 0x10943964b859746 0x18341d18a969753) (w 0x277c4df4bab8c1e 0x180c3958895022a 0x11c45d084710c1e 0x2a436386850e62))) (q (q (w 0x180c08b813f028a 0x2a644382610c1e 0x221a5d6ca870645 0x221c0548b2b0096) (w 0x63c0c481ce8153 0x2ec618784d6975f 0x183c306834b0709 0x1cb43318a6c9767)) (q (w 0x1b1c39884651462 0x45409f80b30186 0x2ce13088870226 0x1caa331c3151765) (w 0x1ce40598051170a 0x1cbc13088870126 0x175c2ec870f0e7a 0x98405487410bb6)))) (q (q (q (w 0x2ce2bd895a8153 0x221a4adc51f16bd 0x2e1644380931122 0x2ece0c781890399) (w 0x2ed61d183af0ec5 0x2ede23184650db9 0x1a0a5dcc0db0e2d 0x1c94390871d1272)) (q (w 0x24e6166860d0c06 0x79c0c08bb901b6 0x7440ea81d703d2 0x9a45c280a9059a) (w 0x18341c14bbb910e 0x2eea5dec3150c1e 0x28c25ddc8870096 0x36c5c04bbf88ca))) (q (q (w 0x2e1405482cd1776 0x7c443826504b6 0x23d44b040a9970a 0x1cbc59d8730910f) (w 0x37406880c30d8e 0x2640c084930786 0x2ee459d86c4970b 0x124c1e180d10186)) (q (w 0xb3438a80990302 0x2e0a59dc0dd170a 0x2a459d89bf1666 0x6408980d1003e) (w 0x10cc34f4b3b8132 0x10cc3574b858db6 0xbac4b24bbb8f1a 0x26400c81131676)))))) (q (q (q (q (q (w 0x6044b084929677 0x10cc4e74bc18132 0x1a9436287150e4a 0x7525e1c60f0c06) (w 0x2cee00c801f1676 0xe0a5e2c9d709fd 0x180c4dc4bc7874a 0xefc2aa49b98c1e)) (q (w 0x2cec46b4bc9860e 0x2f2e1c5841c9677 0x1c825e6c9b90e21 0x1c7438b8bcf8cee) (w 0x2e025e8c6a50e4a 0xb345c94bd3857e 0x11943624bd59702 0x11942274bd78e2e))) (q (q (w 0x10cc2554bd98192 0x2f76025889c97b7 0x12c40cc0991031 0x273a5f0cb3b17bf) (w 0x4425f1c60f0c06 0x177c1ed4be581b6 0x2f9e20e841b07d2 0xc0418383db141d)) (q (w 0x2fa623889d2941f 0x2edc36684710f1d 0x196e32d8764976f 0x1a625f5cbb7093d) (w 0x17025f6c69d0af6 0x2cb25f7c6090c06 0x183c5974b2d8866 0x18343018546965f)))) (q (q (q (w 0x2fce1468bae97e3 0x23ca5fac3af1411 0x24445f748f3976e 0x2ede37c86f70866) (w 0x17aa5fbc27305e9 0x2fa25fcc50f0c06 0x7425f4c60f0c06 0x13425fdc1a50082)) (q (w 0x2ffe2ef8bfd895e 0x30060f781e9170d 0x300e29981810de1 0x173c2e883411415) (w 0xfcc1818a0c980b 0x2692506cc050b3a 0x6ac0c1821d06be 0x150c2f585e90a82))) (q (q (w 0x118c2f641ab8c2a 0x269618383be8a83 0x1bea603c1c50485 0x302614982b7123e) (w 0x6245d7801b03a5 0x8045c34c0b831e 0xabc1774c0d83f6 0x277631289dc855f)) (q (w 0x1bca563c4f9158d 0x16544cc4c0f9022 0x2b0e2cb8ac29823 0x304e43082bd1135) (w 0x165c2fd822b0b9d 0x305e3128810982b 0x304e36f82591825 0x1bea60cc3bd0619))))) (q (q (q (q (w 0x143414985f90bde 0x307602781d29837 0xee42e88ab302a5 0x1bd42bc85550762) (w 0x1b9460d891f0bda 0xa8407186ef0696 0xbd4177860308d6 0x183c228886104c6)) (q (w 0x131260dc46b0192 0x18544c04c1f8b4a 0x2cd61c68b349303 0x172c0ca83410a01) (w 0x308e23186e89843 0x107c21285d50df1 0x309e30a8a5a984b 0x2b522a0c6170a81))) (q (q (w 0x18743e94c2984c6 0x1cc2454c8a90f3e 0x1272425c9951096 0x17ea24ec4270c02) (w 0x90a300c479058e 0x2a405d4c2b84c6 0x1c9421486a4985b 0x30c619e8500985f)) (q (w 0x44c12381c905e9 0x5da619c0991676 0xbd41198c358372 0x98c47585d105e2) (w 0x1e4c2128970986f 0x109421486b09873 0x1afc213879c9877 0x30cc3bd4c3d9876)))) (q (q (q (w 0x10cc3564c3f8df2 0x10cc3504c418eda 0x30fc6208c330dd6 0x9ec20f8c37187a) (w 0x97c17a4c3f85a2 0x30fc622c1eb1887 0x311e2138730987f 0x1a9c5ee8c498e5a)) (q (w 0x30fe1668c3f10c2 0x15c611485710429 0xcf427e854f03a1 0x313616687309897) (w 0x1cf2627c9830e55 0x18242eb8739137a 0x1a9a628c2cd0c1a 0x1cc2624c2cd1892))) (q (q (w 0x15c42e8873f0866 0x26459d8419048a 0x107c43086a71892 0x2e0a59dc2cd04f6) (w 0x31043bd4c49803e 0x31561318c53987a 0x1be262bc10712c9 0x1bac177843304c6)) (q (w 0x315c35080e101d2 0x1be45988a6281d3 0x1bd43758433075e 0x316620f8c578d42) (w 0x183c36d8bd90f39 0x23d44b0832497b3 0x106c2ba83db0606 0x30f45ec8c410832))))))))) (q (q (q (q (q (q (q (q (w 0x60447180211452 0x50c0828247048a 0x1834301841f18b2 0x3a417581f303ae) (w 0x2cec13d82d1187e 0x28a46294c5980a6 0x414122841911c6 0xf0c62b8c5b883e)) (q (w 0x1834301841f18b2 0x3a417581f303ae 0x2cec13d82d1187e 0x10cc514869a98af) (w 0x316c34782450ae2 0x7c433e8681020a 0x107c07482eb18ae 0x2cec61f82d104f6))) (q (q (w 0x315e1a587c681d3 0x316635584270ead 0x91262dc2290485 0x98c51484190ae2) (w 0x10cc213878d0ed6 0x1ba435781050efe 0xb4413d841f01d2 0x54a074cb3b187e)) (q (w 0x36400f80191336 0x2cec61f80e901ba 0x1be421986ea81d3 0x234262ec2d10d42) (w 0x116a62fc4c70bba 0x317c378492b9256 0x183430481790302 0x238c1214c5f85a2)))) (q (q (q (w 0x98c13d8c5f11c7 0x317e53184d91452 0x318620b833713d9 0x2cec20f8c5f18b9) (w 0x167427b8bc898bb 0x2f265148a63141a 0x1db4365891b0ef9 0x109c35c4c5f8c06)) (q (w 0x246c3604c638f2e 0x24aa48dc4270d3e 0x15942b1827f0786 0x1174254860d0c12) (w 0x1e7c3cd82a10bda 0x9fe301891b0d9e 0x24ae35e84270f35 0x1e5248dc6031235))) (q (q (w 0x317c631891b04fe 0x28a42bc85d90bba 0x50c0c0841f18a6 0x30fc62e80e911ae) (w 0x314c51488e31676 0x317413d80e911ae 0x314c131841f1676 0x3a459d8c5d11ae)) (q (w 0x238e5f08c5484ff 0x17d42b681bf1791 0x60411482ef02ee 0x91402881c902f6) (w 0x28a44758115048e 0x25d64ba82ca9237 0x223c1774bc985d2 0x8a410a858d1792))))) (q (q (q (q (w 0x24f41774bc9847e 0x5da435c86b03ca 0x23ac506889b127a 0x109c58f86ae98ab) (w 0x24643cf4c5d8c1e 0x24ac62e877f0d9e 0x2c7248cc8f30c06 0x1dac3b686cb131e)) (q (w 0xdc01283491232 0xbbc50581c50602 0x31540b882331136 0x21ac531817b0af2) (w 0x23ac5e482430302 0x246c084827b0286 0x235c6298a290292 0x9fc61f88e301d2))) (q (q (w 0xbba435c41f1676 0x165c47585f510e6 0x2f24121817b10d6 0x50c13d891b0212) (w 0x314c51488eb0292 0x30fc07488e311ae 0xbba074c41f1676 0x1a02435c1e50582)) (q (w 0x1bd40eb81f1126e 0x2454439c89b05de 0x238e26c857908c6 0x239448ac01b039d) (w 0xba41608b8702f6 0x7945c349198df6 0x165c48c82ef03d6 0x98c37588e30df6)))) (q (q (q (w 0x10cc37c8a2914c6 0x1ba4350841f0dd6 0x246610a824291c7 0x24de48c817b170d) (w 0x6fc0e7818111bd 0x238a4c7c16b036a 0x30fc59d827f01d2 0x3a6168860d0c06)) (q (w 0x1cfc2128a790e59 0xc041a283390baa 0x107c123817b001a 0x1cfa13fc0930e6a) (w 0xfec53685d11752 0x9fc05e808507de 0x91420f8145027e 0x1cc40498ba30126))) (q (q (w 0x30e4447427f8152 0x30b4122822710f2 0x7ac20f80931866 0x2a40a382f503ca) (w 0x3a4166827b04fe 0x109453186f884ff 0x25c00686e7068a 0x2e1c1188c2d0182)) (q (w 0xbd40f581e503e2 0x107c37580a905e2 0x109420d86e691c7 0xd1419c8a630df2) (w 0x238c053841f0dd6 0xb4413f82cd0dc2 0x5ec0064a6d81d2 0x2a40538a6d048e)))))) (q (q (q (q (q (w 0xb3437088e302a2 0x29b6168827f01d2 0x1be421284190dcd 0x2141f783fb1452) (w 0x21620f8245017a 0x2e1c4358b290df5 0x21cc2bc82930466 0xbbc2c682ca90e7)) (q (w 0x5b40b581eb126e 0x1be426c8a2910e6 0x25c3738425184a 0x5343618a6d010a) (w 0x180c20f86eb11c6 0x1b8407480a90c1a 0x9ec13f82cd05a2 0xafc15d8b86810b))) (q (q (w 0x9fe48a81d281d3 0x21ce139826d170d 0x238e48c828b0485 0x24560c8818d03a5) (w 0x24de5b28c4b0729 0x18c1e0843d1265 0x29b627c8b989267 0x29e631181e10a89)) (q (w 0x2cee20b83370ba9 0x9640bb81a11739 0x236a5b2c2ef04be 0xc541a74b9d8096) (w 0x107c2ea8c529753 0x30b618a8858984b 0x1baa619c60f13c9 0x206e40d8681027a)))) (q (q (q (w 0xa0a61cc5990619 0x8da61fc2a1018a 0x17b403a82070af2 0x1d615080e50506) (w 0x39614c813505bd 0xc62150c3070889 0x10445a24319837a 0x14ae25e852a98ab)) (q (w 0x2dca505c4bb1415 0x5345a54b739036 0x30ee61d8c409697 0xd82620c6191375) (w 0x184c48e43618c2a 0x317e30a891e98bb 0x256a632c48b1621 0x12344d8495b82e6))) (q (q (w 0x270e29789c29363 0x28f233cc48d0cf1 0x12344fa4a3d891a 0x2ae61828ab893eb) (w 0xf9258cc33b1631 0xb3453543e58c26 0x2a863108aa094d7 0x2cea5b8c53116e1)) (q (w 0xbec1e64b3b8876 0x18b6185862c879b 0x205a2c3c4b70b0d 0x23ac60248178c46) (w 0x46608c849c980b 0x29b224ec1730c01 0x184c4cf460182d6 0x26de0b989b694db))))) (q (q (q (q (w 0x293a480c6131201 0x18642f64a4f8c42 0x28de30e8a3698cf 0x1132634c48b08a5) (w 0x120c2504c6b8916 0x145625a851498db 0x264a271c4b309c5 0x14b44c049938c46)) (q (w 0x31be29988589303 0x128a638c4910809 0x12540804c738c3a 0x16de30d85b68203) (w 0x26ba51fc61f147d 0xb3449049af8c3e 0x270e31089c29243 0x2b9258bc48b162d))) (q (q (w 0x17845f34c758876 0x2a862438aa097cf 0x28ba541c61b1505 0x120c4a84a2f8a6a) (w 0x2a262438a8892a3 0x26d25afc17316bd 0x121c5274c778a6a 0x31e630b8a98949f)) (q (w 0x28da4ddc6251375 0x122c56d4a378276 0x31be2d28c6e95b7 0x2b32245c48b163d) (w 0x24fc49b4acd8c42 0x24863128920926f 0x1842294c1b70a51 0x14bc3ef4b1f859e)))) (q (q (q (w 0x31ee2358c5c8fbf 0x213a63ec23302ed 0x24540bb4c7f8362 0x24f42fc82bd0aa6) (w 0x11940648a309903 0x12ec0df81769907 0x97c642c5570aaa 0xe6417a82f3130a)) (q (w 0x183c30189da990f 0x322e02588e49913 0x323612c82bd05dd 0x147c6458c8f82ee) (w 0x1da41d1869c9917 0x19fc1d186c89923 0x258401181d09927 0x11145144c9580a2))) (q (q (w 0xc1c00f84ff0c62 0x325e0db89090602 0x5dc12c82ef0466 0x74448a8181036e) (w 0x322c02584bb03a6 0x51c2ab85550976 0x3222645cc870732 0x170c37c4c99810a)) (q (w 0x3a4177824b04c6 0x1824301827f02f6 0x326436184d9010a 0xbba64dc2d10df6) (w 0x3a40bb8c9d84b2 0x45c64d4c9f8dde 0x322c1cc8557190e 0x97c12c8176990f))))))) (q (q (q (q (q (q (w 0x328e18089089943 0x322c1688c870dd5 0x32960bd8176990f 0x147c6098ca784fe) (w 0x322c3778555190e 0x321e1cc82d104f6 0x60439b817918a1 0x9fc2ab84d9059a)) (q (w 0x62a628cc870732 0x1a40358301028a 0x7440db80151212 0x1cc2645c27f008a) (w 0x1cac64586850746 0x21841cc8555192a 0x314664382cd18a2 0x126e30786030935))) (q (q (w 0x1cc2643c11510c1 0x27246434c8b869e 0x2143078609062a 0x18c439681810e6e) (w 0x12c0e881d3003e 0x260a643c2cd10c2 0x1caa5aec96116ba 0x8c3188b5d190e)) (q (w 0x74c0e88181003e 0x321e16688610096 0x32a630786090815 0x32a4655c4a30ed9) (w 0x32aa656c60f0c06 0x183c3018cad062a 0xefa656cc51010a 0x155453b85d10542)))) (q (q (q (w 0x8cc5cc8c9711be 0x32b43d181771902 0xbd417781170292 0x2394043823d0126) (w 0x68c0e98181190e 0x89412242a183a2 0x3206650817705de 0xa8631882a10229)) (q (w 0x6dc49e8aa311bd 0x60447281d102e6 0x32643644c9783a6 0x45c0a187690eb6) (w 0x5dc17a82ef057a 0x1d744728c971942 0x44a150cc870542 0xa82656c2f5047a))) (q (q (w 0x21425142a192ca 0x2d72657c60f0c06 0x74464080990046 0x74c0c08c9711ca) (w 0x50c64b82cb02ea 0x154a656c1d3195a 0x32b2658c4bb097a 0x32840bb82ef057a)) (q (w 0xa844728c971962 0xa860258c8704f6 0x1efa656c573095d 0x91a659c769062a) (w 0x31445de4cb58212 0x1bbc6508c970072 0x2ef664382a105a2 0x1bc465bc18104fd))))) (q (q (q (q (w 0xb443728bbd1973 0xe2c26b4bbd8542 0x326e64d86ea9977 0x325c373804f1779) (w 0xa8416886ef1942 0x326c53d4bbd990e 0xa8464382d100b6 0xc9420d4a7b822e)) (q (w 0x155c41483be9937 0x14841798a7b178a 0x13c46f895b037e 0x1bbc6508c97177a) (w 0xb4464382a104be 0x25342a94a7b996e 0x29ec11e81cf036e 0x1824301824b1942))) (q (q (w 0x1be43778c87010a 0x2d7a53dc2a105a2 0x2ef60df81b510a6 0x32f60c0817b11bd) (w 0x1baa651cca309fd 0x5dc60986fb18f2 0x1b0c08b860f0dde 0x2ef413f817b193e)) (q (w 0xa84628827b05de 0x321c53d82f505a2 0x180c25186ea94f7 0xb4462880850c1e) (w 0x98c17a81170542 0x282a150cc8714f6 0x173c5bc82430302 0x2ca253dc233044a)))) (q (q (q (w 0x306c3744b298c06 0x1b0c37d85dd0de6 0x5ec60280e90b1a 0x98c177827f0302) (w 0x3a615082d110c2 0xb2c5bcc04b1279 0x304e13182f50286 0x8cc6098b790591)) (q (w 0x2de6074827b0b1a 0xe84307860313c5 0x278c2ee872e93c7 0x30124f1c2cd010a) (w 0x74c49e82c904ba 0x1cc44f1872b00a2 0x1cec65b85d70e82 0x3a415082cd04f6))) (q (q (w 0x60460249e396f2 0x304c65a81d29827 0x278c13182f51837 0x278e07482a116f2) (w 0x16445bcc1a31725 0x74c0e8817b1826 0xc545e34c518096 0x144022872b0d0a)) (q (w 0x12c0e94bc78072 0x183c3068bc6990f 0x1cb45c98863059a 0x31445f0825d04ce) (w 0x60439b82a10e76 0x278c55180e9190e 0x8445bc40e9859a 0x2de6025886093c7)))))) (q (q (q (q (q (w 0x2143048087069d 0x3146166872d178f 0x1cbc1e48c330e71 0x218408a80c301ba) (w 0x182418a89c9059a 0x3a439e80850c1e 0x2de40e981810e6e 0x7c3184c87859a)) (q (w 0x21841668c870e5a 0x452643cb7903a2 0x18a264fc861003e 0x327c04c8cb58046) (w 0x21841668c870e56 0x2de40e9818103a2 0x239449e8c7c96f3 0x2a8c150827f1826))) (q (q (w 0x16b45bc826312e2 0x17d40bf8c0498fb 0x8cc2fa8b22990f 0x41c0848c1b1236) (w 0x98c17a8aa30292 0x28341608b869237 0x304c0c0817b0466 0x25c463e891b04fe)) (q (w 0x3a45bc82631546 0x3a62d682a105a2 0x1cb248dcc13048d 0x2766043809913b2) (w 0x2de6430804b12c9 0x1b1a60dc34918d1 0xc546274c7d825e 0x8c39b8ca9061e)))) (q (q (q (w 0x12c0e981d10302 0x21404380990e5a 0x2de408a82cd10c2 0x2de6430804b10c2) (w 0x14062688a870a01 0x20ba627c3150ed9 0x327e04286090c06 0x32fe3b389b90d35)) (q (w 0x330608b80851371 0x1be25d4c6091751 0xa8437a80e9193e 0xb4413f81810de2) (w 0x1f4a4f4cb7913d2 0x2daa64fc7bf09b6 0xbd45bc4cc38096 0x331e00c8112998b))) (q (q (w 0x9fc662823d1745 0x181c5a449e993d2 0x1a3c1d2875b0c0f 0x183430487e30f2a) (w 0x9fc0c0817901d2 0xe644f48b790292 0x1a2426d86069747 0x1fd41d083af0d36)) (q (w 0xa8430686091746 0x9fc0c0817901d2 0xe644f48b790292 0x1a5c64a8bb48c0f) (w 0xa841cc86070f32 0x181e4f48b790292 0x126e04284650935 0x21415084a30f31))))) (q (q (q (q (w 0x183c4f481170c06 0x18c41934ba38c0e 0x8c00f83970fba 0x60402881d1192b) (w 0x18244154cc584fe 0x3743184cc98c1a 0x106c1f4804b07b6 0x332e0c080990926)) (q (w 0x1e543ad83151991 0x21430786030946 0x2e8c303811702f2 0x9fc662818113d2) (w 0x2e8c65f879c9747 0x52408b80e9010a 0x2e8e66289e916f2 0x32ac0258c490c61))) (q (q (w 0x181c042860f0c06 0x181e5d189e9022e 0x21ac17782bd170d 0x326608b8c989747) (w 0x1a04655c4ab0d41 0x3264361814f029a 0x1bac16880850c1e 0x1bd40bd8ba30df6)) (q (w 0x181c13f89e90542 0x170c1258b7905a2 0x1bd437c86f109b6 0x180c13f81810c0e) (w 0xa8404282d10c12 0x19a427540e981d2 0xfee1fd80828543 0x2462303c1d706c1)))) (q (q (q (w 0x50c5a646698bae 0x3a40eb8bf093d3 0x2e8e010811096f3 0x1b1c1ab89cf0e5d) (w 0x180c5d181170282 0x1cac02280850c1e 0x7525f8c2cd10c2 0x2fc44b04c99847a)) (q (w 0xb3443086850e56 0x19fc4e7868c97e3 0x2e8c08b814306ae 0x144042860f0c06) (w 0x3a40f886810d12 0x1a04344896105a2 0xebc1d08bf103e2 0x2fc61cc80e905a2))) (q (q (w 0x32a43b64c4d989a 0x225c3188087197f 0x1d6c5a489bf061e 0x31340f8868f074a) (w 0xe6407480850096 0xe943ad4c4d97e2 0x31343754cc58d1e 0x257a5f8c2d117e2)) (q (w 0x104c27e8a630046 0x14e4168831d0642 0xc3c074886103d6 0x257c20586e692bf) (w 0x18241ca8393061e 0x21c04282d10c1e 0x8a4122495f809e 0x30144644c4d8b9e)))))))) (q (q (q (q (q (q (q (w 0x91c12281790452 0x2e1c12c890d0a72 0xb4407481eb03ca 0xe5418788c990c2) (w 0x1bc24afc04f12be 0x332618783151166 0x243437883151191 0x7ac0f28b8704b2)) (q (w 0x232643082d101d2 0x23245e38b311991 0x2fc40eb860d0c06 0x32aa464c2d101d2) (w 0x1a04042860f012e 0x218416880e903e2 0x136c2e786f8978f 0x1bc4114854709b2))) (q (q (w 0x1834301890d048a 0x2e1c12c8bf103ae 0xb4407481eb03ca 0x8442574cab90c2) (w 0x1b9c5e38caa9993 0x1b9437582d11192 0x90a464c2d112be 0x604280895f9992)) (q (w 0xb440f28b8704b2 0x218407481eb0a72 0x32ac4c586f09957 0x2fc40eb860d0c06) (w 0x32ae16886f901d2 0x8442c88c130485 0x1bac5e38444999b 0x1664531833b0156)))) (q (q (q (w 0x6040e28c131896 0xbc412282430392 0x14e465588c914f6 0x7ac0f28b8704b2) (w 0x232643082d101d2 0x23241148b310b9d 0x75c30686031956 0x7945c3825917e2)) (q (w 0x218416880e903d6 0x1834301880e9193 0x203e5f880e903ae 0x1f3a53dcbf1195d) (w 0x2de25e3c7bb09b6 0x20943ca4b7997e2 0x1cdc12c888e9957 0x1ec40bb4caf8f46))) (q (q (w 0x79412c8263199f 0x326408a4cd1831e 0x30cc3954cd39192 0x1cbc31487390792) (w 0x334c06180dd0042 0x6cc5f0872d116a 0x175c39e88c90096 0x3a40c7825d1726)) (q (w 0xd8439c4cd3859a 0x2fc40eb8cd30e82 0x135a669c2cd01d2 0x2fc433c4bad975a) (w 0x3344669873e99ab 0x2a12669c0e9059a 0x56c47a800d087e 0x44c4df80d100c6))))) (q (q (q (q (w 0x26412286311552 0x335e0288c95127e 0x21430788250e61 0x3a40318685022e) (w 0xcd42ea4cd9859a 0x2e8c66c8a331496 0x325466b8629126e 0x14e4074872b00a2)) (q (w 0x304a19ac2cd1192 0x91412384930ae2 0x14e413d8ba38132 0x335439c4c959192) (w 0xcd41bc8c950e5a 0xcd6166872f0982 0xde41a58b591759 0xb3439c81810c1a))) (q (q (w 0x31443984b598336 0x2d643958397061e 0x26402588b50046 0x1cbc19a8737121a) (w 0x81219ac8c9059a 0x18c25781a31406 0x18a44b085dd116a 0x3741ab86310222)) (q (w 0x1cc25acc72b00a2 0x32b45d687371752 0x90c31880870e5a 0x71c0e2801f048e) (w 0xcd45ac8379010a 0xb3407485391192 0x3744e48114838f 0x21430786090096)))) (q (q (q (w 0x1cdc4e4c3151192 0x14e45ac81c7116a 0x12c06e86310e5a 0xb3446480e9066a) (w 0x71e66982cd0e7e 0x9422d8373006d 0x183c6558692866b 0x20943444b59810a)) (q (w 0x2ea6042860f0eb6 0xcd2566cacd0ed9 0x27244a18ba906ae 0x22d40ea8b591826) (w 0x5dc666811703e2 0x334c0f581e512e2 0x4440a18acd0a72 0x12c06e8631038e))) (q (q (w 0x3a40eb8bf11192 0x11144438bac866b 0x28a42e7834109fa 0x71401182431792) (w 0x7c413d84af066a 0x50c08a80930c62 0x7944b88177199a 0x3740888cd303d6)) (q (w 0x3a40e388c90096 0x128c3ce43358a72 0x3740888117066a 0x21430786030096) (w 0x173a19ac8c917e2 0x2640498a6316ae 0x1dfc632876c910f 0x2cc444349438f36)))))) (q (q (q (q (q (w 0x2fc40eb860d0c06 0x71c66980e91192 0x250c08b8a7a910f 0x2640438335010a) (w 0x23ac0bb8539199a 0x334c07481eb03ca 0x2c9a4e4c8c9038e 0x272461b82f10682)) (q (w 0x334c4758177110e 0x3a40e381eb03ca 0x1afc255879c910f 0x183c04988870d36) (w 0x71c0f888c9010a 0x23d43f7488781d2 0x1dec1a48bc10832 0xf0c1e480c9163a))) (q (q (w 0x50c0a38bd90db6 0x1e340f882470a72 0x1f3c464879d066a 0x7943d881770422) (w 0x91407481c703d6 0x8941788cd3110e 0x7ac0f287b102ee 0x221c12280e9038e)) (q (w 0x8a40bb433599a6 0x91419a88eb1826 0x7940f58887048e 0x14e40748cd3038e) (w 0x71c2d6880e838f 0x89417881170946 0x180c12c890d048a 0xcd65f880850c1e)))) (q (q (q (w 0x180c486898b0f45 0x71c5f881d70c1a 0x7ac0f2833502ee 0xbac089433581d2) (w 0x3a4464804b066a 0x24344c58736866b 0x75c166860d0c06 0x71c19a8bf101d2)) (q (w 0x9240c087368fdf 0x9e45bc822309b6 0xcd43f780a9031e 0x71c2d680e9059a) (w 0x1fbe187834e866b 0x1cdc459880f8e62 0x18245bc84d909b6 0x1cb40e38087010a))) (q (q (w 0xb3446483350132 0x17642eb88bc910f 0x136c1b087b69393 0x29ec4e48c9e94f7) (w 0x151c20484db0b5a 0x183c30686090c06 0x71c5f881d7010a 0xcd40748181010e)) (q (w 0x27244c587729393 0x75c30686030302 0xcd404c81c717e2 0x1df219ac0e91192) (w 0x2d62464c7790af6 0x8940f882f1022e 0x7ac0f287a302ee 0x3a46578243110e))))) (q (q (q (q (w 0x2de426d8335059a 0x9644af498b838e 0x262c28084b902ee 0x221c0f281eb066a) (w 0x3a429c81c70b5a 0xcd647a8444838f 0x14045d68a2912c2 0x8a410884af150e)) (q (w 0x243412186310126 0x75412c8023003e 0x1ea40c0804b02ee 0x7c40f981e503d6) (w 0x2eb42a78960910f 0x1824580495f89a2 0x18c439680850c1e 0x2534459498b859a))) (q (q (w 0x21430486031316 0x21c12e873f0496 0x7a45c982230492 0x12c0ea801f03de) (w 0xb34443873b0302 0x84412180e9038e 0x7c318895f095e 0x2e4c02581d50046)) (q (w 0x221c39d81e903de 0x71c07482cd0302 0x15441ba8a34910f 0xc540428ca89317) (w 0x221c39b86310e5a 0x21c08a49c9859a 0x182464549c99392 0xb3439682cd010a)))) (q (q (q (w 0x164e2c9857694f7 0x2d241cc84a30e61 0x44408b8a7b061e 0x45404389c90e56) (w 0x21430786030c62 0x844c149c9859a 0x24cc05e4a7b9392 0x44c11380d102b6)) (q (w 0x345f08099048a 0xe1c19983b116ba 0x2e4c0fa8735110e 0x71c39d81ef03d2) (w 0x29ec4e482cd01d2 0x29ee5f082449267 0xb343958933137d 0x182456d49339392))) (q (q (w 0xf0c6344acd810a 0x1ce4256834b0aee 0x91453d822f0e5a 0x7a45c988870422) (w 0x3a40e3873b03de 0xc0c1924adb859a 0x2c061ee83db1996 0x1cb2566c3151599)) (q (w 0x2c045668b1d8926 0x7543978adb0e7a 0x221c39b801f01ba 0xde44e480c3059a) (w 0x182449989d91266 0x221c39b80850c1e 0x1d02166c04b059a 0x304c507493388c6))))))) (q (q (q (q (q (q (w 0x8a410883c1028e 0x18a404c8a7b0226 0x844df87dd03aa 0x7c444380dd003e) (w 0x1ea4028888f04b2 0xb3407481c703e6 0xd5c5f187889393 0x50c31487990dae)) (q (w 0x27243188111022e 0x221c0e3808500a2 0x21607482cd03e6 0x1a5c0888cc10f31) (w 0x7cc042876303e2 0x221e0e380e9059a 0x221a24dc3a30935 0x126c3cc48878096))) (q (q (w 0x2143b181f10d2e 0x34436b80dd0f12 0x3a416681f3110e 0x24c44304085838e) (w 0xb4407481c7010a 0x177c5db86ea810b 0x2a413186a10bb6 0x3a604286df0496)) (q (w 0x1a020e3c18d1731 0x237402086e51756 0xb3601c80850dbe 0x1ba2168c43317dd) (w 0xd2c284449b9756 0xa340e381ce90c3 0x2b541548b87055e 0x1b7c074889b03e6)))) (q (q (q (w 0x98c5de41c7810a 0x32c417a82f31942 0x8f413f488783e6 0x2a6438b493183e6) (w 0x45c4e4c60f0c06 0x1c9c1cc80850d8a 0xaac43582bf190a 0x7cc042817102d6)) (q (w 0x276644389311136 0x28a254cc345001d 0xeec27f830d086e 0x2e6454c8069067a) (w 0x54c02081d1002a 0x6040bd8cb10136 0x3222566c1f304fe 0x17443928adb884a))) (q (q (w 0x2b3404b80ab0e26 0xaf436287270e2e 0x5ec5c082330576 0x7cc08b808504fe) (w 0x276444389311136 0x73c1438242959b 0x2b34154817702f6 0x32c4498889b13b2)) (q (w 0xee40a9493183e6 0x2b36024806893b3 0x2d92580c04902a5 0x7cc0e88cb10032) (w 0xaac15481769663 0x73c0bd8b3116af 0x902598c1f31962 0x226c1438b5702f6))))) (q (q (q (q (w 0x32c459881a11942 0x3202120c93103e6 0x5ec49881f31962 0xe6404289c89663) (w 0xafc64287270d8a 0x226c598817110d6 0x221c08b81f3010a 0x32a24e4c17b0482)) (q (w 0x1a9418a8c2f011a 0x2f143894b31810a 0x2cc6042871d1662 0x2cc42ab805b02a5) (w 0x2a458080850e22 0x2145e686829603 0x53c38b804f0866 0x1a9464b87251602))) (q (q (w 0x27240548ca104c6 0x32c4042817b0302 0x71c443811703e6 0x7cc13f82411262) (w 0x9060fc8c28838f 0x221e1f985df0b39 0x2512498c0c71461 0x25c122494583fe)) (q (w 0x25364a685569393 0xd82518c57917dd 0x12e46504b01874a 0x1eb42bd87b49663) (w 0x2d760bb8b598f62 0x5da5b2c4db1379 0x6042804b798972 0x2ede10781769753)))) (q (q (q (w 0x167256ac1e515a9 0x12a42b34bbd87da 0x1f342bd87c89783 0x1b6c235878c9793) (w 0x2f660bd8b56979b 0x2db25f8c1c505dd 0x7ac1774c378c12 0x18242064c5184e6)) (q (w 0xfdc22b4c818c1e 0x13f419e8a60990b 0x32262318c5e94c3 0x2b8e307860315c5) (w 0xaac15481fd170d 0x317a645c2f105ea 0x322c3404c95854e 0x4d437081170266))) (q (q (w 0x69416681d09917 0xa42166c0850dbe 0x1ba264bc2b1041e 0xb362f086f3059a) (w 0x57a654c41f14c5 0x2b9c328415f8c7a 0x2edc12e82428c7b 0x2dc2655c6ef170e)) (q (w 0x79c34081d70c06 0x18ee0d0863a9983 0x176c3798b890df5 0x332e31d86e50d02) (w 0x1b92669c4130135 0x21436f863b1982 0x1b7c26c81a1039e 0x244231dc6f5010a)))))) (q (q (q (q (q (w 0x69436f4cc18bb6 0x13645b84cd5810a 0x1ba42358c0899af 0xad436186030bc2) (w 0x2e32604c0850dbe 0x302437a855309b2 0x5e40c086f10de6 0x6840dc81bf039e)) (q (w 0x1834304822b170e 0x70a5c6c0850dbe 0x5c460081d10022 0x70e04286df0342) (w 0x8e414889931715 0x3a40d08b8d0dc2 0x1b7c2f086e90de6 0x79c66540e9810a))) (q (q (w 0x1bd407481cf03ae 0x1b7c5c681a10386 0x6414840e9810a 0x73c0e882390387) (w 0x68407481bd1327 0x3a604286df171a 0x180c0c0890f09a1 0xa42487c24b0c12)) (q (w 0x1b7c11e81a51112 0xc3c4894889810a 0x1b9c444841b0492 0x23442e0841f0852) (w 0x12bc488890f0de2 0x97437c85df0dee 0x2e340748bb7170e 0x182430186ef0bca)))) (q (q (q (w 0x92c04286df0c1a 0x1bea074c0a90d42 0x21436f80e90bb6 0x62466a81ce81d3) (w 0x1752074c0e9031e 0x1b7a0c4c33d0676 0x167219ec0850bb6 0x221a444c213041e)) (q (w 0x221e04286df067a 0x35c3618c8b17c5 0x8cc2f082910dd2 0x173c1f98889110e) (w 0x3a419e86eb083e 0x73a443c0850dbe 0x6440e7490f9802 0x2e1a488c34109fa))) (q (q (w 0x243c31d891109ea 0x3a4121820f110e 0x126a31dc0850dbe 0xe437286810bc2) (w 0x74446e8bfb0de6 0x126e04286df1802 0x1bac04282cd0dbd 0x244606b8c96859b)) (q (w 0x206c48889db0d85 0x1bac24d82cd03ea 0x21436f860f0c06 0x1b8420f833d0df6) (w 0x17140748c13038e 0xdda2e2c63b110e 0x152c23e80210026 0x1784148830d0a9e))))) (q (q (w 0x8cc2cc82cd1222 0x1bbc375849b041e 0x13dc19e80850dbe 0x3a42e285d50ba2) (w 0x1a040eb8b88859b 0x13c020827f0dca 0xc0c27e88b50302 0x21436f85df0b3a)) (w 0xb3437a833d0df6 0x17142ea86f302e2 0x3a42e285d101d2 0x937)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760098310),(58,255922915839881866282870239558241706287130),(62,7969952806079227412616),(66,516155),(84,12416393279),(89,37783396492999085888364600),(114,38689205188786497842970653),(115,9135411188751258165245873797788206449078548275226),(116,101715429285918),(120,66801121396443998319747208),(128,2393596707545812392726497765933087),(140,319417849944453044246726025241),(174,531485236149411875),(175,217707194974251),(176,34458075581659033186435112),(177,194620672491619),(180,14905419600110310195234),(196,136903225057464),(197,109962371203209),(201,109413823348873),(204,70124486732194071539032209),(207,247614002861602096447494873094),(213,1393954484703992034737852033073080888092729378),(214,38689205319406831364472861),(225,846779546229620879),(227,132504104452159),(241,277328793864097631546246447120),(262,1040456871201710257),(269,921064870356481043704182374482),(271,36574175444404033942659089),(272,1427416492866919709398011996156749585058431042),(288,1121528811319943341),(314,1121502421899804825),(319,1441958),(334,563016481123033141),(336,2434149150677748454006948261855266),(338,1012672734756945604285477224482),(343,1139516821147680944),(358,9187564009686645071902),(360,4464634536725028732953),(365,1427417853996285946437898680736810225338122274),(369,6530723898583639588896),(370,32039412254177977467813894),(383,14794739153262386675778),(396,15906513073),(397,12027736550504451858438),(410,72543556027690973073178768),(414,139098824630302),(422,1486237360290627659),(423,4353868498943659786262),(432,563012083009585200),(435,1026942225639629000),(436,623996742093014362358575358152),(454,95),(486,282280555275775397087943393298),(496,123314123368387317909225538),(498,4612230989720588820512),(509,134702255243413),(510,73752592532275843088703636),(542,1026940026482163865),(555,5111783787408652626005325860470984),(556,941365585442832528),(572,1139536064882999453),(574,138553297944732),(575,38689795628729638756548625),(576,8043465016613079097377),(581,517964540790104138),(583,414381198463688735),(585,1035946125889749142),(589,75262015610164475863752734),(590,9335151509361906786461),(594,4169401060405654323217),(597,4169401061505165893649),(598,1884387),(599,1982691),(625,2454431560583041301546289728946210),(628,14462751814677760114728),(629,13282196222757367775272),(637,1117024664621465768),(638,1080992019110232232),(639,1117020816129196200),(640,9150666051479267508390),(650,2535600817311215543840439949131810),(652,2515288693821595292415957181939756),(653,13429788193594314162220),(658,138554573168844),(659,138554573168812),(660,131957301805227),(661,138554371711148),(672,563013731606028348),(684,8892393620597372199057),(696,134704335896755),(707,297140974714950986839901093940),(708,118761685827737),(709,13724936103172250435636),(713,8966135550450710519986),(725,15053083661530871677014),(731,3914901230891703697420953219432528),(738,9187455923295588179998),(768,1135044011469701289),(771,797205861105492048),(773,11141341326),(787,1751936541212688390),(788,1035945575932575886),(789,1823994135250616326),(790,9335174029561080512725),(791,15089887040847405711394),(792,118208171557006),(793,14647165183078376472610),(794,14794739135668052885538),(795,14499591248083033849922),(796,3187043),(798,18777373889419200718953653516160606242),(799,1103507267192979656),(800,136355079839911),(802,562985691509096496),(803,34760676084064395415216207),(804,3187015),(805,14647165200672710262850),(806,14942313105852063088706),(807,508960089509019662),(808,15052993570294320398402),(809,4722803380417313628177),(810,8596714223584733315110),(812,4722911478904609554494),(813,9298248997517256466510),(816,563003285842886688),(817,32342566113845914739662862),(820,1139512972655624358),(823,4243165518152532975645),(824,1679878947174760454),(826,37783285790007848595865631),(827,4464621029226963206169),(828,3948067152569081397327),(829,1067459226371465376),(1002,508960089509019718),(1003,126457662546031),(1004,531485236149411907),(1005,125359158403281),(1006,113813011112078),(1007,544997684231815238),(1008,38689205188786497641644063),(1009,1117019159009239136),(1010,1117019161626460249),(1011,69518842983037269615321177),(1012,1117024659184681049),(1013,113813212446865),(1014,837722313356206107),(1015,7342335619424651501590),(1016,4722803380417380745247),(1017,4722803380417381015583),(1018,8855473062466563088465),(1019,8855148803293056737310),(1020,4722897969754994884670),(1021,6161744005855139651682),(1022,55617155274648418786271330),(1023,10066796595),(1024,74962256293719262832951494),(1025,1026940026280878283),(1026,8412692695292820635790),(1027,1026937277300465809),(1028,1026937277166215368),(1029,7711315536895518900256),(1030,8855419025868775497821),(1031,60151143607025246289788950),(1032,4722897966456460001342),(1033,136354878636151),(1034,131956831281259),(1035,4612194960923368357905),(1036,118210050646158),(1037,86871082803233),(1038,38690090776634818042658848),(1039,20106865620908193778685512627303874592),(1040,8043712770668483002454),(1041,114363102503110),(1042,4169401061505165950993),(1043,132506722082992),(1044,118211527385238),(1045,36574359983911165934223398),(1046,4464621031426389229606),(1047,38690090871220856651710520),(1048,4612231016111619637304),(1049,8892366596800853450951),(1050,1121528814205984944),(1051,15571149026),(1052,8338793078423387160640),(1053,4722659249833994616863),(1054,87971601793177),(1055,113810192195738),(1056,4722659249834732945440),(1057,1085473625417785504),(1058,105563720523806),(1059,4722803382616404000799),(1060,105565599572026),(1061,16913006721),(1062,119859653386330),(1063,2028448957264014187371642338213922),(1064,1040449725382910154),(1065,15503589546),(1066,58033162122360220509536287),(1067,87420771762254),(1068,35667554925223303646330918),(1069,9187577559522083479729),(1070,8412701701392228221085),(1071,1135043459901522039),(1072,4058770143805837008938),(1073,11812577422),(1074,139101174341792),(1075,15503605910),(1076,1121530462063755417),(1077,139101174431917),(1078,1121530459983323305),(1079,3948026620722459328591),(1080,136353804116064),(1081,9187347845151808798750),(1082,1135013221050491004),(1083,113811266027679),(1084,963869287847886934),(1085,14315123807345938333762),(1086,1135006073687965820),(1087,7121253952754528780384),(1088,1117010367815278650),(1089,1117010365936230430),(1090,1080977170870689822),(1092,1135041810500378803),(1093,10738720922),(1094,1139547611231617208),(1095,125357279051953),(1096,10671571094),(1097,12550660246),(1098,864778549226750016),(1099,113810125045910),(1100,1117025761380720704),(1101,132504104698040),(1102,118208238706830),(1103,4722803382616874156064),(1104,9298280537558256320614),(1105,1085489020191482032),(1106,1139547611231748312),(1107,9187528005075795230806),(1108,16913465473),(1109,16644964481),(1110,16644571265),(1111,1085473625686253728),(1112,3579091739248066830368),(1113,15571148998),(1114,15503540366),(1115,15503810702),(1116,117661704511688),(1117,1035941174596984862),(1118,8929260079443331440723),(1119,1134992872366907451),(1120,8486340029205837258813),(1121,8929061886975671803965),(1122,12550717582),(1123,864793938631483456),(1124,9298249001915302977622),(1125,4722659247634971361311),(1126,1035945575864721494),(1127,7084274891266119098512),(1128,1089957978155278366),(1129,63228831621216),(1130,8523422700980246069390),(1131,14429708442),(1132,981870487116439579),(1133,12550799502),(1134,13893066928),(1135,74962293209726508034556072),(1136,16107036775),(1137,1089975026021990566),(1138,12953395342),(1139,133055269232743),(1140,8486340030308973068315),(1141,16711983288),(1142,132505715417264),(1143,1080978823158759568),(1144,8855414550312466382990),(1145,138553096110173),(1146,131955691233424),(1147,38690238458686994794610744),(1148,4611978786491785805853),(1149,792727553399988360),(1150,4612194985665601749034),(1151,968361341596418201),(1152,4612231017210325770269),(1153,4722929496602325114972),(1154,806209212270927970),(1155,113808983597127),(1156,138554371571884),(1157,4722929492202868924445),(1158,15503655062),(1159,8892141384930560294942),(1160,102816485294237),(1162,15637749902),(1163,119308287082633),(1164,1089973376754548902),(1165,1121530463741477014),(1166,4722929499351238279228),(1167,4722929494952654897212),(1168,41377110001486067257503549450413891616),(1169,6530723898583773806624),(1170,5111763965556690314089785361506460),(1171,76171218835662161023672476),(1172,1085492868750647503),(1173,1089954680358510679),(1174,4722929496601989488669),(1175,1040455773166624934),(1176,34760196396652087761690653),(1177,9298023757610624966720),(1178,38688024583653332080656413),(1179,8597218683924583366798),(1180,5030631862444568712879144415256624),(1181,41210733140491665397779388095615729720),(1182,12684992654),(1183,11409891470),(1184,950324400279535666),(1185,8929206034048377094166),(1186,132504104698025),(1187,72845935029523422786298017),(1188,1085497268072218825),(1189,6973445756352802979872),(1190,596749969572003694444901236792),(1191,972895730905194646),(1192,436899197540114461),(1193,120409408667706),(1194,1040449725315760270),(1195,120410416078998),(1196,7084252354570109820987),(1197,1139547061341700269),(1198,65289927034733297868169242),(1199,596756922740528240035745808543),(1200,114363102478495),(1201,1085485721589465289),(1202,11812429966),(1203,8855301946026721869968),(1204,101167016435865),(1205,623979812703816714571781652544),(1206,10066747431),(1207,9150449853405299318936),(1208,15369437304),(1209,316950433453563861359129321528),(1210,623978908407807989898707959950),(1211,38690090848701209583083568),(1212,75264635363109006095352008),(1213,1080985420631179408),(1214,1121515066820534441),(1215,1085473625619144864),(1216,563012083009781840),(1217,113813011087519),(1218,106115020226720),(1219,9298280542513307254996),(1220,87971601793169),(1221,1135039612819472525),(1222,125908511481958),(1223,9150670553427144474797),(1224,4722929492202801815581),(1225,846779546699432106),(1226,138551351058529),(1227,119311374598343),(1228,136905573990569),(1229,106114281775246),(1230,4612095881731566354463),(1231,4722911481653858385982),(1232,4612217503663067480126),(1233,4612217503663067455550),(1234,959381633421082768),(1235,114363102503054),(1236,1121528813870252208),(1237,869298094524833945),(1238,3468402267055859392543),(1239,4888575734110755161662079082168345),(1240,3948017612972643049501),(1241,9298244508218461757648),(1242,4058765635258407313450),(1243,8892375597952793968813),(1244,3579064710501799034897),(1245,4612122903329330561056),(1246,35667554925223303713710118),(1247,13960339611),(1248,716156463458951310),(1249,508966138433773641),(1250,508966138500882511),(1251,716157013416132753),(1252,118209849475225),(1253,33249039131134402605752334),(1254,33249039131134402605867025),(1255,38689205319406831901343773),(1256,38689205319405182030258208),(1257,38690090776634818377809945),(1258,38690238350587407987572768),(1259,128107534688406),(1260,72845492303137862524829848),(1261,38690238350587407785787421),(1262,3578961118364319547417),(1263,7711315536895518933024),(1264,9187577559523492823249),(1265,8965982409369064898624),(1266,3948026620172099510298),(1267,136905573990553),(1268,869295895300268189),(1269,128106058031264),(1270,8486475169637500305608),(1271,8486466158589753508040),(1272,8006463442074871758880),(1273,3468402267056396263455),(1274,4243215057748501389391),(1275,563003285842837578),(1276,2515308503280075497729613917339700),(1277,97318121816214),(1278,38689795628729639025442895),(1279,1121523315976634537),(1280,127558852821161),(1281,136904701657257),(1282,8560329705974331457736),(1283,1121530463808970968),(1284,38690238350587407987507232),(1285,1080992019110232231),(1286,5111783787408652626005323712725159),(1287,74962330022141614280081558),(1288,626472622171585122908373622984),(1289,544999334170386520),(1290,4612217503662865915966),(1291,4058644027621698166801),(1292,616567892008640794358029500486),(1293,35667259750294327170621519),(1294,3468402267055859392541),(1295,38690238422653798990872653),(1296,38689205319407381657427999),(1297,1040450275608510671),(1298,65289927304959721206308938),(1299,1121528814205984976),(1300,136905573990593),(1301,436897547735801887),(1302,4722897966455855898686),(1303,4612194984016132972623),(1304,1103448435065348152),(1305,13960339654),(1306,1135039612819472588),(1307,4464548950739855573017),(1308,9187573055923462799573),(1309,869289846577012881),(1310,4612167953620597465117),(1311,596758433233301061579059953696),(1312,38690090871222504912330777),(1313,76171514199764864455123152),(1314,4353954082181329248338),(1315,106113609998385),(1316,72845455270019982500266044),(1317,8486466158589753516232),(1318,1035945575999725768),(1319,531486884946894910),(1320,316949224417041257690812653593),(1321,4612231017211802476632),(1322,4243246592293017018442),(1323,6825871803763126566944),(1324,534850550051423518200377278608),(1325,4722929496602325114940),(1326,3948026620171965292614),(1327,6825858292964244324381),(1328,8855486620551492485288),(1329,136904768684225),(1330,106115489833113),(1331,544757697290793403921059741836),(1332,7383104138712932523469848743329835),(1333,4722659249284574347289),(1334,4612231017211601076286),(1335,4722929499351238410332),(1336,8929206035155875692742),(1337,1085494518957662409),(1338,1121523315976626377),(1339,132506990485680),(1340,4169459615996366561297),(1341,968371787091066943),(1342,4058707085713667104838),(1343,495454789460271181),(1344,38689205188786497910145055),(1345,4612231017211802509404),(1346,534854176828931903333271257224),(1347,127008761258150),(1348,508960090113040416),(1349,806229549611712571),(1350,1085495067505197165),(1351,38690238458672699398389817),(1352,8929264583050610270409),(1353,1135039612752363721),(1354,133603213639846),(1355,33249408066022474269712398),(1356,128104380170377),(1357,1026942225773822109),(1358,1085473625417711761),(1359,623997044361353740367232049351),(1360,508960090381475872),(1361,136902151209136),(1362,133053390569622),(1363,1121523315238314134),(1364,118211393167510),(1365,9187564044325960188108),(1366,1121521666105204940),(1367,977334450822586399),(1368,8560329705974532849870),(1369,1121521666105114777),(1370,76171514204269013838307544),(1371,623997044361412295409798979800),(1372,9298280542513911234761),(1373,8597223188624259350678),(1374,1121523315305537689),(1375,139104932921525),(1376,13960339658),(1377,139104932790453),(1378,1135041812513849533),(1379,136905372663977),(1380,136904701575337),(1381,65288783422205408773849233),(1382,7674777876552794341512),(1383,132506990280785),(1384,136905506881717),(1385,38690238436166247341891675),(1386,106115422945453),(1387,1080992019110232241),(1388,1044962122311327951),(1389,37783396411919996259926045),(1390,35667554925223303713710150),(1391,1121515068766748853),(1392,16617053857906804223007045228454756369),(1393,4169401060403976577041),(1394,8929206035155875651785),(1395,123616834470152191827386402),(1396,113808983597131),(1397,7342335626572550955106),(1398,869298094524833937),(1399,136902151209120),(1400,1135039612819472587),(1401,9187564043225576104141),(1402,76171514199763214113824972),(1403,1085495067505270953),(1404,114363102486726),(1405,127008023118031),(1406,118211460325577),(1407,138554640031945),(1408,4612194984014454849553),(1409,806209212203679826),(1410,1121528813870399654),(1411,133055538471123),(1412,1121530462130725015),(1413,74962256293719262833090758),(1414,1067478470241165512),(1415,7711315536895115788319),(1416,4243174525351855054870),(1417,74961887282221611609735230),(1418,58337349238422802915295372),(1419,517963990832963654),(1420,14564319433),(1421,1139547609419415733),(1422,69520983188199221978906688),(1423,4722897968105123225631),(1424,72846340947973834312122568),(1425,1135041812513890484),(1426,76171514204269013099806900),(1427,1121523863249158325),(1428,4612208489314705178653),(1429,87971601784974),(1430,37783396492990287110930457),(1431,436899747295911968),(1432,124807523279020),(1433,7711603811256632574104),(1434,4612122917624928018464),(1435,38688024583653881299591197),(1436,38690090632494337507975193),(1437,1121514518809747640),(1438,4095614081911188873233),(1439,132502560841870),(1440,132502762373262),(1441,13893189830),(1442,119861331804371),(1443,132502292406414),(1444,114363102445727),(1445,106115020071065),(1446,869295895300276381),(1447,113811265994897),(1448,1085497266528559277),(1449,3948026620722459303962),(1450,5829873742162616893457),(1451,1026926830597660840),(1452,1135043461781430389),(1453,14697627706),(1454,76171477310752275358351477),(1455,1117025214578606253),(1456,4243246592293017018410),(1457,1085492866602901672),(1458,299617157062000762277652652070),(1459,584376614251204040031496110220),(1460,126458401571015),(1461,87971601817742),(1462,4353954082181329248306),(1463,9298140911123984662560),(1464,4722875446807444717585),(1465,105563720646689),(1466,8855274911783164182555),(1467,4612194985665668907088),(1468,124806650757288),(1469,1089968424253653008),(1470,1089970077414260850),(1471,1089977224776786034),(1472,837768498281513018),(1473,11812552859),(1474,9150287705671201398812),(1475,810742502202261534),(1479,56523111706542196459356190),(1480,544999333566079032),(1481,864790096045736000),(1482,132502762373275),(1483,139101106339898),(1484,1135039612819210412),(1485,4868253711634366309781396288569361),(1486,12550799519),(1487,34760676079558595959185450),(1488,38689205319407381053177873),(1489,616566683599766915738706051231),(1490,133603548201018),(1491,3800470679781707866150),(1492,1117024664487215272),(1493,32342344752912631104413710),(1494,1040455773099507878),(1495,12416532649),(1496,127008760971335),(1497,101716235460750),(1498,1080977166776803345),(1499,1026923531391565992),(1500,87421577068602),(1501,9150566928848098377817),(1502,1135041812513841332),(1503,4243188036150669582362),(1504,4353949574183386759218),(1505,5030577379783549371770502243631136),(1506,9150634525731381903510),(1507,9150675058121249792105),(1508,9298249016208954138736),(1509,7933045822529712865423),(1510,9150566931049000927325),(1511,594267438372170602137740836889),(1512,74962256289192568494178360),(1513,58337644503434217903071290),(1514,7084387492802749333567),(1515,837755298839748666),(1516,1026926830597660839),(1517,4464621025928226742289),(1518,14429716639),(1519,14429937823),(1520,118209916428351),(1522,102815075917966),(1523,118210789073046),(1524,37783396411906800039993369),(1525,623987672012961320921486524448),(1526,9298248963432396005392),(1527,544999332492337208),(1528,869298094524948647),(1529,103916399698089),(1530,316950433158321369041252646929),(1531,1121502421899878560),(1532,4612208498113751015484),(1533,12550799505),(1534,133056478109862),(1535,127558852501670),(1536,1085466478122352670),(1537,752188006639427614),(1538,9187577558973266985127),(1539,101167016583339),(1541,1515689),(1542,8892141388778314014750),(1543,47757292772742109233397790),(1544,1139547609419653289),(1545,1121530463741477031),(1546,9335174027362191507637),(1547,35667259745787428739751998),(1548,8892357580805304320145),(1549,914280757974417434),(1550,13892976806),(1551,4243246590093725286470),(1552,131957033476281),(1553,8043492053604476100638),(1554,1044952773643403353),(1555,563013732679901244),(1556,1121502422638133421),(1557,136902151127206),(1558,292188609947429303471884066854),(1559,9150422813659485626426),(1560,1117024664621293736),(1561,3948013104425213616154),(1562,1026924630970343592),(1563,4280162597888548397106),(1564,9187582055974079889589),(1565,117657945710681),(1566,136349643120727),(1567,4611965274043233591325),(1568,562985691509030944),(1569,106114684625056),(1570,12953395360),(1571,864740062561566745),(1572,1441947),(1573,8597218681173321253006),(1574,1121523862913589398),(1575,963826951549214791),(1576,136902151209129),(1577,136353804386393),(1578,119861331779735),(1579,1134975281925840971),(1580,7896134288640320413774),(1581,134702523916454),(1582,563016481593065532),(1583,563012083009683516),(1584,8597218685024632193230),(1585,83569997979735),(1586,517963990832963606),(1587,563013731270271036),(1588,409875400350056474),(1589,414381199336292426),(1590,4722803382617142591520),(1591,517972787932479526),(1592,4353827965996922167366),(1593,4464548966684519170080),(1594,9187568539678377894089),(1595,481939042305957930),(1596,4612122919273658318877),(1597,4612231017210325729309),(1598,7084252339176946802713),(1599,18112759891526742782501747786997104674),(1600,391858252256108566),(1601,4243188036150669828125),(1602,41875732793879927379801613684080050376),(1603,76473745650141829424029863),(1604,4612194984015663161404),(1606,139101174407344),(1607,9335079428126758240424),(1608,9298086833846011830353),(1609,7600761199081552486428),(1610,4612194984015327404061),(1611,842272647530389658),(1612,101716235313294),(1613,8486475169637231820950),(1614,106115490029744),(1615,9298276032309361516649),(1616,125357279092908),(1617,76171477288263418171981992),(1618,125356406571175),(1619,125356406603948),(1620,136904768495705),(1621,75262532128005739523588126),(1622,1859763),(1623,1035929630999887936),(1624,16175112368),(1625,9298194954321929101383),(1626,1035945575932321934),(1627,1892528),(1628,96767627280414),(1629,8523413690482456576143),(1630,9150670557827808231591),(1631,7895638857495125418006),(1632,9150427320559527157790),(1633,10738720925),(1634,927820695659610193),(1635,87971601801366),(1636,15235195059),(1638,1121529913985663157),(1639,1116991675178483832),(1640,106115288670328),(1641,977390531150807191),(1642,94018847891486),(1643,8596759261228663439377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b922cec0e90ba1 0x2cec1c786e7174e 0x17540108189066e 0xa4422b88d107b6) (w 0x8cc2cc85910bc2 0x5e40c086f10b3a 0x126c5c38cab176e 0x21436f86ef059a)) (q (w 0xb362e2833d01d2 0x3a42e2897d039d 0x1a82166c2cd02f6 0x30dc379433d812e) (w 0x16762bd8bf88937 0x3a41218179171d 0x142a2e2c0850dbe 0x112c289864b02be))) (q (q (w 0x180c62e85eb14fe 0xf1c2bd80850c1a 0x1ba437986ed0dc6 0x1bdc2ed86fb0bc2) (w 0x21436f85df11a2 0x23442e284e10ac6 0x1bdc2bd81810de2 0x177c14582430df6)) (q (w 0x1b7c30482930bb6 0xb3437c80e9010a 0xa9c63d86e882bf 0x1be448886c30bc2) (w 0x1b7c2ef86f7059a 0xf1e0e386e1010a 0x8fc1878be70dcd 0x1b9414884cb062a)))) (q (q (q (w 0x243c46e8b8302f2 0x1b7c30686091802 0x1bea0afc15f010a 0x21436f85db078e) (w 0xb3437c84db0dea 0xf1c468815e878f 0xb3437c84db0dea 0x57e04286df0bbe)) (q (w 0x1b7c2ef849b0ded 0x57c2e28207010a 0xf1e0c8850082bf 0x14e40c08837039e) (w 0x12bc0af86f1059a 0x126e04286df0bbe 0x604487820f0485 0x3a607480850dbe))) (q (q (w 0x1bc4074849b0de9 0x177c37b8cc102be 0x335404286df059a 0x57e6518b9881d3) (w 0xe4a166c1810485 0x2eda24dc01b0046 0x1386122824702fe 0x13e4289cb2514c5)) (q (w 0x173c59185d48b8b 0x18542bd85ea8c1f 0x264486463b8a1e 0x74c011895e8dc7) (w 0x6045d68051116a 0x99c5bc46ed895e 0x184c16d488784ba 0x1ad635a817685b7))))) (q (q (q (q (w 0x5da487c7a702ed 0x214142475d8eba 0x244e06286cc850b 0x257e2d284a91435) (w 0x16b44bec97102ed 0x226c15e82c1164b 0x2e2e4fa871c9713 0x226c27c85f50b9d)) (q (w 0x16342e74b899712 0x2e3e2fc8552971b 0x1dfa5d3c4a90f09 0xc325f1c75b0696) (w 0x27d43bf4be78776 0x244e067891297f3 0x2e22604c34b091d 0x32c40bb4b8984c6))) (q (q (w 0x328e30e899e9917 0x274a655c1f30aa5 0xe343cd86bd0c3a 0x4cc097867c93a7) (w 0x328625e8ca09983 0x332e06480cf0d85 0x3286655851f1941 0x32ae09081250d1d)) (q (w 0x1e2c3bf8ca30f19 0x1e4c0bb4ca3871a 0x33663d1817699ab 0x2e3e6508b8f05dd) (w 0x1842650c2bd05e1 0x7cc5c74cdb871a 0x125624a8384971f 0x22b2141c0850505)))) (q (q (q (w 0x3a266ec84b0b2e 0x3141414cdf859e 0xcfc02c800c99c3 0x12fc25d85cc80b3) (w 0x6c0088b66867f 0x338e0f882f296cf 0xbca672c045167d 0x14dc1c14ce783ee)) (q (w 0x5c44b74ce9862a 0x7040de806a92df 0x33b622e80f899d7 0x189407c80e50d95) (w 0x33c6236864c99df 0xa92679c13d1881 0xe9c50f42a38546 0x79c0f68878854b))) (q (q (w 0x11bc2368650943f 0x274621789d099eb 0x2462678c46f19e1 0xcbc2de4cf78ab6) (w 0xf1a197c42f0946 0x14021e3c8370302 0x127a67cc4d1122a 0xd8c28c4cfb885a)) (q (w 0x33f602781d08a33 0x33d467fca8f093d 0xf9416e89d10c5e 0x340e06889889a03) (w 0xb7267fccff05b9 0xe4a2d8c5ed0b62 0x341e0218d0586ae 0x31024b4c0a912d1)))))) (q (q (q (q (q (w 0x2143084d0983ae 0x343627685ce9a17 0xb72687c1d70c89 0xa6c30c8d11810a) (w 0x20d40db8b989a27 0x23f629688fc9a2b 0x345e0f781e910f1 0x186468cc08519b5)) (q (w 0x347609388169a37 0x1db268fc34b0a09 0xa6c30c80851502 0x17bc28184509a43) (w 0x348e15f88788a07 0xbd415f827110f1 0x34960a68b4b05e6 0x21e2693c179039d))) (q (q (w 0x34945a581eb03ca 0x348e15d8d229a4b 0x34a62c8826d0ba1 0x336a5fac61517e9) (w 0x21461f4d2b8c2a 0x185c2448a08987f 0x28262ee876a8913 0x34b611282231135)) (q (w 0x8c405d8917016d 0x189416f49178456 0xb82697c0850eda 0x18940724d318c46) (w 0xf8e1f1858a81cb 0x162e345841f1049 0x330a699c5330ee5 0x2144914d35827e)))) (q (q (q (w 0x34e61fa80fc9a6f 0xe4a69dc52d1a31 0x1df24bdc7dd12f6 0xfcc4db4d3d9a12) (w 0x229c6868b990baa 0xc324dbc7730eee 0x23b62aa88ed06e2 0x189a140c0850501)) (q (w 0xe641b040cb8196 0x350628e830c9a7f 0x159a6a1c5951251 0x23b21f1c56507c6) (w 0x348438948ed87e2 0x1b2c09a88f89a43 0x21451b86ad1a6a 0x1dec389829b0eda))) (q (q (w 0x34863be8d210dce 0x2822540c6251501 0x4ac1c68cff08c6 0x189414d877b0dce) (w 0x1df43b68713010a 0x351609f883c9413 0x11c43b586cb01aa 0x331c41e4d4788c6)) (q (w 0x351c67f81171a93 0x1db4312838d010a 0x282404987130536 0x348412a86ad0efa) (w 0xcbc67a4a098ef6 0x31042f581af0c5e 0x167c14d862518ba 0x1bfc3b787450256))))) (q (q (q (q (w 0x1dec389876d071a 0x351c62e41af8ef2 0x1de446481af0dce 0x94c12786ad1412) (w 0x1db43bd8d2104aa 0x6be389877d0536 0x118c06785030509 0xe342ee87750ed6)) (q (w 0x1c4c3be829b0c4a 0x99c43c424f8eda 0x197421a432f84ba 0x93c37345038c6e) (w 0x155c2908aaa849f 0xeec60c465d8aaa 0x277a504c65d1193 0x26ec0eb8a490c4a))) (q (q (w 0xe342ee876b08c6 0x1df414d876d0c4a 0x3444e349df8e26 0x1ab434580931493) (w 0x4d409d813d0d96 0x277e127876d13be 0x5ec0e881a310f1 0x75c666827f0096)) (q (w 0x21416e8c410496 0x277c389829b0c4a 0x1df43b681af049e 0x91454589c693bf) (w 0x1ab434582690126 0x93c4ef813b027a 0x1df414d876d010a 0x1c4a127c1af0e26)))) (q (q (q (w 0x239c60b49c79a7a 0x271c16e824b136e 0x18941c680850eea 0x1c4c3be829b0eda) (w 0x6be29c824f035e 0x1c4c3be829b1a5d 0x271e4738610936f 0xbc03549df810a)) (q (w 0x32dc4ef87729517 0x1c4c3b68625071a 0x75c3ba852d049e 0x1cb40d78777136e) (w 0x114068810a835f 0x8a4506424f8126 0x93c34549b7980a 0x4f437386cb0d5a))) (q (q (w 0x45c09581350276 0x1db439681af049f 0x15541c581d2835f 0x170a555c51f03d2) (w 0x2aac43c825b18a6 0x60441b84d709b2 0x14d429987570ee6 0x175c3ba84af1816)) (q (w 0x1dec3b686250496 0x153c45c4aab8c0a 0x12bc5438837182f 0x7a40f788790422) (w 0x1dcc0c08cb70486 0x1dd429a85330eae 0x2144cf4aab9556 0xe3438985d70ef2))))))) (q (q (q (q (q (q (w 0x2aac3bd876d0c4a 0x2aae0d7872d0eee 0x229c29985d7138d 0x18940428d17157e) (w 0x229e38987750eee 0x1dcc29985d713bd 0x1c4c3ba88a7196e 0x1db41c68aab0c4a)) (q (w 0x1c4a453c1af0e5a 0x1de24e3c6251a6e 0x175c25749df8b3e 0xe340428b129557) (w 0x14b4389876d0c4a 0x32dc55583c69627 0x1cb43ba8b130a72 0x2b5a1e3c8a7035e))) (q (q (w 0x2b5e4468b8d0682 0x131c26280070c55 0x82c13e85070a7e 0x2b9c0b4867307c6) (w 0xb8416e8a6b03be 0x175c3bc88e70952 0x1bfc3b787450ee6 0x16b42f28625010a)) (q (w 0x92c3ba852d0e26 0xcbc0d382690d5a 0x6044e3827e84fb 0x174213ec24b04fa) (w 0x2afc2cb84fd0682 0x127c1d383e0865f 0x82420f862f0946 0x69c2b285630baa)))) (q (q (q (w 0x15e426c84dd09be 0x5ec60284c710f2 0x1dbc3a2891902f2 0x239c3bc85390dfe) (w 0xcba104c7130ee6 0x1de4254820902da 0x1db41c687730bae 0x162a104c52d0a72)) (q (w 0x14e4666888d143e 0x18c3ed8cee87c3 0x22d400f80151172 0xc8c10285d10092) (w 0x135c0b88597044a 0x12bc48c8a03150e 0x32dc12181d707c2 0x1dd413e82090302))) (q (q (w 0x1dc44538539078e 0x18941c68713010a 0x6be0d7872d0eda 0x3522104c1951401) (w 0x110c2ea427d8126 0x6ba1e3c26909e6 0x6be396876d049e 0x1fe2127c45d1541)) (q (w 0x8ac12143e1810a 0x8640b043e3844a 0x86626c87fa82c3 0x2462221c5331a15) (w 0x5b448b44f382f6 0x348c67388788a7f 0x15960d7825904be 0xbc417a81fd1a45))))) (q (q (q (q (w 0x1eda2b2c1af0aca 0x1d922c5c81511c2 0x227a315c7c30a6a 0x127c21287670746) (w 0x168c2d387ce8ce7 0x1f4c231878c8dff 0x1f4c330878c8edf 0x204640887bc8ff7)) (q (w 0x1f1240ac30f09a9 0x229e18a889f98de 0x245e17b82fb0819 0xebc296850f14f1) (w 0x280666f8610938f 0x100624f8401089d 0x3ea50fc04f127d 0x2a843e04a79802a))) (q (q (w 0x6fc0dc88349627 0xc44211834e9833 0x333629687888623 0x19cc24f84250d35) (w 0x14d429687628ce7 0x1b6c649881c99df 0x1a241d08696903b 0x10943e54bb5976a)) (q (w 0x324e250849f075e 0x1352571c47115c5 0x18543cc44d589ea 0x118c1d1875899ff) (w 0x742690c49f0946 0x34be0d08d2383ce 0x1aba69bc5350d71 0x74a69ec6c10cc2)))) (q (q (q (w 0x17426a3c1ed02f6 0x15526a4c59704de 0xc3c58b4d4b8a3e 0x100620086109a9b) (w 0x27c26a7cbb50941 0x119440e49f188ba 0x229c3de46738ce6 0xb745c9481d8f9e)) (q (w 0x31b62318c6c914f 0x1e226a8c34b0929 0x1a326a9c7cd08c6 0x1bea6aac69d08c6) (w 0x189c3354c239846 0x355e23289b08cd7 0x35663b686250e59 0x2462200c0cf0801))) (q (q (w 0x12cc2de4d5b82fe 0x13b42ea4d5d896e 0x2a2e0fd8a8a9abf 0x1ba6b0c00900c9) (w 0xee45454d638732 0x359662087cc9517 0x174261ccc390ba1 0x2acc0604d678b2a)) (q (w 0x30600680c09ad3 0x3d26b5c02106ed 0x24626b6c47300f6 0x167c3b24d6f831a) (w 0x2b2e1328aca9ae3 0x35ce12d82111391 0x35d617b82f90929 0x17426bbc02700cd)))))) (q (q (q (q (q (w 0x35ac07c4d799112 0x35ee2bc8c669ad7 0x35f609a813d0cfd 0x277e37f89df0ef5) (w 0x35fe13785910ba1 0x2e1a6c0c4630f7d 0x1d8a6c1c2b50562 0x2a826c2c7610a1e)) (q (w 0x169c3dd4d8788ca 0x1bc2473c8e70ee6 0x213a6c4c6f90b42 0x362e3c087010e8e) (w 0x36363e384630f0d 0x2f026c7c5911a19 0xadc5c94bc18b4e 0x364e2c885ce9b23))) (q (q (w 0x1b1a6cacc650e5d 0x11943634d97823e 0x366e28e8a269b33 0x1d9a6cec1b302ed) (w 0x2e243e2481d903a 0xd3a6cfc7c70f82 0x4a433f434f884a 0x1741bb4da1823e)) (q (w 0x185c3e64da380c2 0x2a144e44da58c42 0x2d543404a85812e 0x16943db4b559b42) (w 0x369e08d86ce9b43 0x1cea6d4c2ab19cd 0x1a9a6d5c6bb0276 0x1a826d6c12b024a)))) (q (q (q (w 0x1e226d7c12b0276 0x47c34f4db18956 0x4bc3614db3824a 0x5da6d9cdb30d42) (w 0x10cc3b34db58f52 0x1e0c0bb4db78d56 0x36ee21987249b73 0xe8c34d84330cf9)) (q (w 0x36f624f84a11b6e 0x36fe35681390d15 0x19fa6e0c69102ed 0x3306660869f0272) (w 0x370e36084330fa5 0x1b6a6ddcdbb0d49 0x118c6484dc588e2 0x1b5a648c4a3093e))) (q (q (w 0x354a6e3c7cd08e2 0x370a6a9cd55104a 0x1df26e4cdbd08c6 0x1f4a6e5c6c1084e) (w 0x37246484dc59b8a 0x3736536878a9b93 0x144a0e0c1c100d1 0x5b40c38191152a)) (q (w 0x2a843c44dcf84be 0x4a409c86a09ba3 0x1a04092867c9ba7 0x97c4214dd39ba6) (w 0x1dac2d487849087 0x1df42d487be9bab 0x1e342d1876a9baf 0x376e5368b7c9bb3))))) (q (q (q (q (w 0x37763bb85a30f95 0x17ba6efc3e31231 0x1d26f0c7691b0a 0xfe40414075818a) (w 0xbb2062c0f301f2 0x2df21fcc14f03ee 0x53c54e4de38576 0x17a429e85bc953b)) (q (w 0x2bb61618aec8a7b 0xeac1af83e70441 0xfcc20c42219426 0xf9e1d7836086bf) (w 0x2a822b2c14f0ac9 0x2eec6904de588c6 0x36f46e48d550f1e 0xfe615f83f89a43))) (q (q (w 0x28ea6dec36b08f5 0x16843924dc9829e 0x376c6674de78e3a 0x16843dd4ddb90fa) (w 0x16943e74de98b3e 0x1d941d186989bd7 0x1f3453687c89bdb 0x37146f486109bdf)) (q (w 0xd5c4284df1893e 0x2c2c4008c311522 0x1304190898d15b2 0x21460b68d5a9003) (w 0x2c2e6f48deb0f79 0x284a618cdef0f95 0x1a6c3fa869717da 0x356e58586108feb)))) (q (q (q (w 0x171612f816d0b89 0x37ae3e4859f0f95 0x1ee26b8cd710ecd 0x37d63e48df38b4a) (w 0x37de3af85a50ec9 0x24ba6fcc3210835 0x36843e14dfb895e 0x2b3e56787f09bfb)) (q (w 0x2f3e3928bcf0e39 0x293a6ffcbd70e29 0x88424f4e018b42 0x88626d85a118e6) (w 0x380e5a582bf1b69 0x38165a582bf02ed 0x1a6a4cbc413132d 0x1062703c7cb104a))) (q (q (w 0x382604b89c90aea 0x382e4758a0d1231 0x18d417f85171385 0x160c2c282570c86) (w 0x136c1528a130b86 0x143c4bb42578b42 0x145e34e86950d2e 0x1f243e08bc916d9)) (q (w 0x18d62bd8a5a8b0b 0x1342321cc5f0de9 0x5da5b6c17f0322 0xebc6e346d18da2) (w 0x371e24f84a30fea 0x10943bb8d2b0ef9 0x34ae2d68b0b1b8e 0x3836156814d05d9)))))))) (q (q (q (q (q (q (q (w 0xbc2707c5a70dcd 0x2f4e0a189e917a6 0x26e2492c16b1249 0x342c5c04e11884e) (w 0x19fc1d786d69c27 0x385e62f87889c2b 0x20fa631cc630ee9 0x16a43bb4e1981a2)) (q (w 0x16a43654e1b8f72 0x109c3894e1d8da6 0x276c70a4e1f8d4a 0x11fc3e64e158946) (w 0x2094390447f8d3a 0x385423f4e218d06 0x389632c87be9c47 0x149c292836d19d5))) (q (q (w 0x227601f889c99d7 0x23525e7cbcf0d49 0x16843e24e27809a 0x38ae0428a6c9c53) (w 0x128c6e283991299 0x2cb4392494d893e 0x21435287270e46 0x22be15f88ae965b)) (q (w 0x1ad46678b5d05a1 0x65e0cb8a989c5b 0x29ea54cc5d715fd 0x15940d74a7b8132) (w 0x2bfe3d1888e8acb 0x2972248c49119d1 0x5046814a5d891a 0x313612e8c4c99d3)))) (q (q (q (w 0x2742152c6150549 0x185c4964487890e 0x25de30d8976925b 0x17124e8c48317e9) (w 0x32c446f45c59712 0xa8625982a091bf 0x286a259c4b50a31 0x5cc32e44b58b52)) (q (w 0x19760b98a088a33 0x2c42242c4851925 0x16842e14a098906 0x144e13185129437) (w 0x28320d6c4830359 0x17f42d8448391d6 0x26de47589b68b63 0x161228bc8e10a2d))) (q (q (w 0x187424345858b42 0x23862978976890f 0x392246c48d16a5 0xb3c54040e5810a) (w 0x23b665888ec92ef 0x6b232ec1fb0cb9 0x18242d841ad823e 0x269618189a48b63)) (q (w 0x2d74368850f1259 0x24b64878db510fa 0x16163e585850f71 0x20623fac3af0fe9) (w 0x6dc0bb4107820e 0x2a060428bc2941b 0x2c4634181390d49 0x23be1ca88ef072d))))) (q (q (q (q (w 0x32825a9c1fd1885 0x97c6b74bc384b2 0x9125facbc502da 0x143c3cb4c43842a) (w 0x2fe65fc875a9927 0x1c5a650ce2b0e2d 0x143c4704d039a16 0x38ae68587209adf)) (q (w 0x1b12717cc2f0e25 0x384a718c71508d6 0x29b464f4e3393be 0x4843574e358b86) (w 0x3172090c6e90d1a 0x1e743cd879f11e6 0x38e612f8e329c6f 0x38ee15d82bf199d))) (q (q (w 0x38f615582a9199d 0x38fe15582a916f9 0xbb2720c2bb199d 0x29b43cf4e438576) (w 0x9646ed4e458f36 0xaa46e781769c8f 0x373e0dc826311d6 0x144e0b681910a25)) (q (w 0x17743938e3118bd 0x245e48b87449c93 0x1c72724c2931c91 0x170a617cc2f105e) (w 0x30ee4098c3b0fc6 0x5b4725c17b11c5 0x393612f81eb05de 0x1db43cd8bf90f29)))) (q (q (q (w 0x2a06540871697f3 0x1e5c1b0857b0a79 0x371c4e9879f0f32 0x52408b89df03ae) (w 0x51c629814311e6 0x393e7168cd48a7b 0x39460d0804b03a1 0x92c66a8e2d1c8d)) (q (w 0x2a060428a809c5b 0x2a046e38c3b1bdd 0xbbc1258e2d1ca2 0x393408b853d193a) (w 0x314c0a181490b16 0x388c3ce453d828e 0x51c0a48c530a7a 0x24b229ec1170286))) (q (q (w 0x2edc107879303ca 0x2ed44234c3b83ca 0x1e6454187969b8f 0x371c541c79f0f36) (w 0xa4401080190c52 0x23cc0f88c3b180e 0x121434d4c3b81d2 0x1c8a242c79d0ef6)) (q (w 0x1b1438a87131262 0x2140748c3b0e2e 0x24c60f888f3090a 0x12144988d2b1505) (w 0xbac2c5811711e6 0x30dc3d1493183e2 0x81c5db8b590f5a 0x1e5c6b787949507)))))) (q (q (q (q (q (w 0x1aba5acc79f0f32 0x11fc3308d551b62 0x314c0eb8b59093e 0x30ec703879c9877) (w 0x7c4498814d18a6 0x127c5fc4931822e 0x45c0d081d10092 0x38d46f74bf991e6)) (q (w 0x277c5fc8a8113a6 0x314c125858b022e 0x23450449d391e6 0x1dec37c86bf0f1a) (w 0x38b44e987cf0f3a 0x984629858b02a6 0x2fb42528bc893a7 0xb4435a44a597de))) (q (q (w 0x354c25242d196ba 0x1e645298794894b 0x37325e4c79f0f36 0x2f24252847f0cc2) (w 0x1fec3ce447f8b16 0x314c4e9814f08fe 0x3274177824b04c2 0x393408b853d1262)) (q (w 0x2142f08e2088ff 0x2edc54187a6894b 0x2d6425286108a7b 0x162c08b89df18a6) (w 0x388a252c1f103ae 0x1fee4d582ef03e2 0x143c26d83af16ed 0x1ddc3ba87730d16)))) (q (q (q (w 0x162c3fd84250efa 0x1fee5ad82ef03e2 0x1fec0428d2b16b1 0x162c08b84a51356) (w 0xbbc0f881d708fe 0x20940a68c3c894b 0x1f2c34d84851b8a 0x7c4252879d0ef6)) (q (w 0x2f3a252c11705de 0x37ba3fdc0850bc2 0x45c3fd84a30fea 0x1fee629824b0b16) (w 0x98412585e11659 0x45c3fd814f1be2 0x1fee1308c530b16 0x15ec53687e31721))) (q (q (w 0x1fec3cf879b0f32 0x1fd23f1c24b0b16 0x127c2518dc5029e 0x314c3f1879d0f96) (w 0x45c23f84a504c2 0x11fe72684af1752 0x1c8434188250e2d 0x109438b44a5810a)) (q (w 0x21425287e38e26 0x1ee429b87628feb 0xf843de47fb8fae 0x31921f0c7250f96) (w 0x38d45e34931884a 0x35bc38e49d38b86 0x2a0e38f87270e42 0x1ef25adcd0b0e49))))) (q (q (q (q (w 0x2ca469547f98ff2 0x33543688b5d10fa 0x162c14982a90556 0x1a0c57186c49723) (w 0x21439387210e2e 0x1e7c650879a95c7 0x162c5c88ae31a56 0x21f4594861095c7)) (q (w 0xaac66a86d116ba 0xa4c4ef82ad0552 0x1c5c56d86c49723 0x2b6e04287130e4e) (w 0x45c2c589df0c22 0xaec15f8e12978f 0x162c4ef8b91178e 0x1e746e285ee9723))) (q (q (w 0x1f142878e3b0fa6 0xa4c5c887d30f96 0x6041f188e29723 0xb9c7268b9111c7) (w 0x296c6da447f88fe 0xaac4878b5d10fa 0x226a52dc2930552 0x6dc4c94b9184c2)) (q (w 0x96446f8cb102ee 0x11fc4a2889b03e6 0x21459687169327 0x25364a68e44965b) (w 0x1f1c3df8cb318dd 0x253431588cd11ee 0x20743bd48cd93be 0x50c0288b2d119a)))) (q (q (q (w 0x20760bc8c53022e 0x155c1cc84a31c89 0x1bca466c5c309b2 0x14cc3dd494d9806) (w 0x14cc3df4bc78f86 0x34cc3ba4bc98f8e 0x2f1c47b8bc897db 0x20443e248cd919a)) (q (w 0x20740e388cd1023 0x5dc0db81cf03a2 0x92c12c88df1962 0x277c4c9889b03e6) (w 0x2e446298945022e 0xe2c5d6481d88fe 0x6dc257855509ae 0x73c0e98cb102ee))) (q (q (w 0x226c0c081f304b2 0x207623f8945103a 0x11fc6588e4b16ad 0x207415482e905ce) (w 0x57e0af88de919b 0x23de3ca85370eb5 0x264e46f81bf02bd 0xb9c466892705d2)) (q (w 0x5da466c47f103a 0x233415d82bf1c96 0xb9c47182e91962 0x264a23fc47f103a) (w 0xb4466a481d924e 0x33442c58ddb119b 0x7ac178824b04b2 0x238e0f58a5b03ca))))))) (q (q (q (q (q (q (w 0x333c2c582d11bb5 0xaac125825f19aa 0x238c4c282f305ea 0x238e4968cd485a3) (w 0xbc456a81eb0552 0xb46168826105ea 0x12bc5ff89eb0a01 0x20c46da49938302)) (q (w 0x7946578c5310ea 0x92c12c818f19a2 0xab417882f314ca 0x11fc169899305a2) (w 0x38cc2978db485a3 0x7ac1698259195e 0x33045ac499383ca 0x4bc24249eb95c6))) (q (q (w 0x1e746e286db0d7e 0x75c4c982f113d6 0xbc24f5c1f103d6 0x12e45bc820d04b2) (w 0x296e0f281eb1752 0x1baa571c7f50c21 0x2d565aa868f1b4e 0x2b8c3ce8dc50909)) (q (w 0x24c5aa89df0b16 0x98417882cb0a7e 0x7c40f28a5b13d6 0x1f146e2891e890b) (w 0x30c44e9879d0fa6 0x2cb414989df0b16 0x9840da885318a6 0xbcc17a82cb0496)))) (q (q (q (w 0x2bfa242c485130a 0x36d46678b5d1426 0x314c4c982f10576 0x296c0f281eb090a) (w 0x2bfc2128a128a7f 0x380c66a8ccf16ba 0x14fc5328d251696 0x12140f581e514b6)) (q (w 0x2ea42978cd88a7f 0x97c5988e391b6a 0x261417982f5057e 0x11fc16884850a7e) (w 0x2bfc6b7890e85a3 0x7ac6da81d7090b 0x247e0dc82a90a7f 0x322a4c9c9d31861))) (q (q (w 0x210e42181f3130a 0x5cc0fc898f05e5 0xb4623f82d11086 0x7ac43a8e1519a9) (w 0x184223fc1e503e2 0x45c252898f8b16 0x204c16885df03e2 0x26c12249d398a6)) (q (w 0x27ae0428b810422 0x335443c842508fd 0x331223fc1e503d6 0xebc187834711de) (w 0x136c2a384c90732 0x1b5c03a86f491df 0x145a532c7cd0e42 0x240c3db451791de))))) (q (q (q (q (w 0x15e453285170f7e 0x177411b88f30b16 0x72405380ab0142 0x844121824502f2) (w 0x75c08b87f508fe 0x13ec40981f105d6 0x51c16885df03d6 0x1d2050c9d3029a)) (q (w 0x1b6c37c8075810a 0x1f4c3928ccf1b8a 0x51c0a680a10f3a 0x7ac175811713a6) (w 0x28616885df03ca 0x29e0c085730485 0xbac0f580a11752 0x1c82050c2e905a2))) (q (q (w 0x2143928713185e 0x92c13086111026 0x204c05085df05de 0x307223fc2d10b16) (w 0x27145c0871102f6 0x2b6c38b82bb057e 0x1c7c39087270a1e 0x1c8438e84db010a)) (q (w 0x28408b80850e4a 0x184423f82d10bbe 0x1df223fc58b1026 0x317a27dc79f084a) (w 0x1f4c3e587c51b8a 0x32dc23f45178f3a 0x392417840a18142 0x2f4c4f5447f8e3e)))) (q (q (q (w 0xbd423f81eb03ca 0x1c9c39288310496 0x21438e8e2f0e42 0x11fe16885df0142) (w 0x11fc477ca5b196d 0x8843df447f8142 0x204c23f86108443 0x79415d848488ff)) (q (w 0xbd417881d703d6 0x7ac0f28e40890b 0x3024e9c2f505e2 0x17741eb8b450606) (w 0x8cc10882310aee 0xbd40f881eb05e2 0x121416540c184c2 0x30443a8db5199e))) (q (q (w 0xbd417881eb03ca 0x162c256847f04c2 0xb442ef80a111de 0x7cc40e889a8143) (w 0x1c5c5d587108183 0x1c540a480510d06 0xe404281c70e3e 0x74433d88130c22)) (q (w 0x97c0bb88df036e 0x7cc65880c104b2 0x57c0c6827e88ff 0x71c30844859732) (w 0x204c23f88af0286 0x1c7223fc1f3090a 0x1b5240ec71f0a66 0x1e1a4f5c6d30a66)))))) (q (q (q (q (q (w 0x27aa52dc7850a66 0x299652d8bc91322 0x1c0c3ca846909c5 0xf0c251844f0e92) (w 0x160c2ab85770732 0x170c2e084d90af2 0x27543ce444f853a 0x253462980cf089e)) (q (w 0x207452d8a650286 0x226c08b824b0472 0x11fc0df8bc905e6 0x69c5af850d04fe) (w 0x177c0f985dd090a 0xb440508813095a 0x11fe0f98cb6889f 0x1212227c0a1089e))) (q (q (w 0x7cc44d80c1057e 0x98423f85838bbe 0x28616880a1089e 0x1e643cf86350f2d) (w 0x24ec3cf42d18f36 0x131c003819e889f 0x113c3ce40078fbe 0x67e585879b0f32)) (q (w 0x91c107817b11c5 0x24b2227cad5048a 0x97c175819f1ca2 0x50c227824b04b2) (w 0x67e0508bdd0132 0x714227c0d70521 0xba40a9853d0486 0x18d656a81eb03e2)))) (q (q (q (w 0x5ec3efc0410399 0x1b4229ec53d050e 0x5ec43e86b517d2 0xa4c168853d0486) (w 0x54c28b82ad0552 0x18d41778293055a 0x67e08b8ad5033e 0x38f2168cd3f0725)) (q (w 0xaa40f58875123e 0x67e0cf82f105ea 0x1ad466a84331061 0x32bc66888751b6a) (w 0x96412582d303ca 0x14945b3451784be 0x73c2f0823d141e 0x7440b9825f04b2))) (q (q (w 0x92c72785258342 0x14f628b825f04b2 0x92c29e82ab1199 0x333a29ec25f04b2) (w 0x145c29e8e3d0a4a 0x2840cf825904be 0x145e0f2853e833f 0x2c2c2c5819f0c21)) (q (w 0x2d943d1419f8bbe 0x243c5be8db5176e 0x162c56a817b199e 0x25c1238179041e) (w 0x9844e482131616 0x21d20cfc0a1033e 0x21454145178a2e 0x14f6585898e8a4b))))) (q (q (q (q (w 0x14960cf81d70a4a 0x178c32b84490699 0xea40ce84df0c66 0x85c47e85430a0a) (w 0x12a428783611602 0x1c943e28ccf0d36 0x1ebc3e987cb0f7a 0x79429287cf0e16)) (q (w 0x162c0eb81eb03e2 0x167438f434d833e 0xea604287230e42 0x1842292c2250429) (w 0x2c2c2c582930752 0x12a429287fc8753 0x1f343e387bf193e 0x1496585858b0fa2))) (q (q (w 0x137626f84dd109d 0x6746ef8179098e 0x141c2c0857f14fe 0x143c25485eb0bde) (w 0x1f2c3de87250f8a 0x1f3c38587530f5e 0xbbc14985250752 0xd340cf8b0b0b16)) (q (w 0x1c84059871c869b 0x184404287270e46 0xd34125819f0b16 0x162c5858b5b1616) (w 0x5ec13f40b3833e 0x17bc2ee8e30869b 0xd345c082bf0753 0x2cc28b82ef0526)))) (q (q (q (w 0x214393871f0a1e 0x75c47044df833e 0xaec1d445258a1e 0x137c29282ef0526) (w 0x1c9c38f850f0166 0x162c308819f010a 0xea4685871c8753 0x1e521d4c19f0b16)) (q (w 0x17a414f816919e2 0x16bc27384e50bd6 0x16843d0874b0e0a 0x17743c24169853a) (w 0x137e485846b053b 0x1adc3498bdb0f29 0x150a0a6c14d029e 0x143c2d0871d02d2))) (q (q (w 0x5a62d087b703ae 0x17743ca84630f09 0x5a4177829318be 0xea42d087bf0f6e) (w 0x5a6059819f0b16 0xea63dc85a11c55 0x5a60cf858b02d2 0x13960b482590a2d)) (q (w 0x5a4130824b17a1 0x2e1436744e7833e 0x162c68584e68a2f 0x137c0a686d289cf) (w 0x137c369414d8b42 0x16840a6871c89bf 0xafc26f414d8a1e 0x143c0a682f319b2))))))))) (q (q (q (q (q (q (q (q (w 0x16843df871d0f6e 0x2cc0cf84e509ce 0xea40b4825f04b2 0x2f320a6c19f0b16) (w 0x5a636d890b0bba 0x27441d4c5dd0f19 0x1a6c3e981170f3a 0x96412f8ccf1b92)) (q (w 0x143c0b4872489bf 0x5a63e987cb0f8a 0x1a6c1d786070fa5 0x118c1d444e58f96) (w 0x1394177829318be 0x1f2c3e9814f0f3a 0x137c3e543a993a6 0x137c66882f289bf))) (q (q (w 0x96412f8ccf057e 0x5343e281690752 0x1a0a059c19f0166 0x5363528717043e) (w 0xbba0b4c16d09e5 0x20020cfc2bf03ca 0x63656c892f031a 0x2ea210fc25f10a1)) (q (w 0x7ac28043a9895e 0x6041218cb70ae6 0x13960f58cb689bf 0x9fa1d4c0b30752) (w 0xea426f88ef05d6 0x13fa059c0b30302 0xbae4ec855715fa 0xbd21d4c2591699)))) (q (q (q (w 0x97c49244df84c2 0x7cc5ce44e782da 0x149660786f089e7 0x296c651453f9616) (w 0x2e4414582448a87 0x23922bfc09704c2 0x13cc0f982eb0092 0x160629a875e85d7)) (q (w 0x19d22d7c6110a66 0x1edc3cb87c70a6e 0x54c17585af0ec2 0x2c2c29f85430afe) (w 0x28427981c70bc2 0x5ec12142eb8166 0xb9e1738b570516 0x28340e78239089d))) (q (q (w 0x226c64e88df05d6 0x7cc65882e7128a 0x25fc42142e78166 0x2592173c0b305ce) (w 0x20a41df889700a2 0x5245fa8557104e 0x155a175c1f30132 0x7440a98bf500b6)) (q (w 0x9fc0db8261047a 0x237c17584850182 0x28417381f309ce 0xf3c5e540c18166) (w 0x155c414830d077e 0x9fc0e8823d17ea 0x2d7c0cf81b70a42 0x7cc65885e3090a))))) (q (q (q (q (w 0x113e12f816885d7 0xb9c060814f05d5 0x210a060c0b30142 0x113c46f80c10cf6) (w 0x30605981f305ce 0xc341e8835f0aed 0x8e45e285571052 0x2d7c290827f047a)) (q (w 0x160c256848504be 0x7cc65880a10182 0x2cc0f98cb70166 0x1c92059c5db0143) (w 0x1e52060c0850fea 0x302173c7990a5e 0x176454040c1822e 0x30608b80c1029e))) (q (q (w 0x45c06081510fe9 0x2cc05080850e4a 0x306409858b0c22 0x1c92175c8130ff1) (w 0x113c709435f8fc6 0x2f0c40980b30b16 0x30605080c110ca 0x302273c1eb05e9)) (q (w 0x1292060c0a10bae 0x92c33b44f383e2 0x1c7438b8b8110d6 0x21aa29fc6a50e4a) (w 0x32345c0853f04c2 0x113c050808509e6 0x15f400344f38166 0x243c26d8a130952)))) (q (q (q (w 0x1842003ccd916fa 0x38ac585811709e6 0x13ce2c580b31616 0x14fe3ca85a10f39) (w 0x13ce05085d709e5 0xeac1d385d7000d 0x284c25b85b70742 0x333c6da85a109b6)) (q (w 0x2194622887f19b2 0xffc2f284f31786 0x1e05080c10b16 0x272420c82071281) (w 0x1a94254809704c2 0x342c391871d0e3e 0x1c20f858b0866 0x340c05980c11616))) (q (q (w 0x1e0598b0b0b16 0xc3c2b3896d0995 0x30620c841b0786 0x2cc585800716b5) (w 0x1e05085d70b16 0x5da25bc0c90919 0x32c464685d7089e 0x2cc00381f312b6)) (q (w 0xb0467340078142 0x12bc2278ba88167 0x28400385d70bb6 0xbb2003c00708fe) (w 0x6840bb42ed83fa 0x32dc107888e88ff 0x1c82279c1810486 0x286a2a1c725029a)))))) (q (q (q (q (q (w 0x25cc35e457d89b6 0x10cc3f28dc30fd2 0x1fa22bfcb0b1326 0x1b822c1c7e50a5e) (w 0x5522d7cdad1b5e 0x5560368069004e 0x16de3a08a530e79 0x1cea319c1390d09)) (q (w 0x1af231ac7370b6e 0x1aec36086b714a6 0x19d631a865784aa 0x8fc33dc2b50521) (w 0x2e7449f81d5040a 0x56c06d804b034a 0x12c06d81150222 0x5045f546d1800e))) (q (q (w 0x178406d8c530222 0x18d2368c6d1008a 0x1b4407487e3859e 0x2f92368cc53000e) (w 0x1fd62d781170096 0x18d42bf82551a79 0x1b442c585e118a6 0x1b12368c0070fea)) (q (w 0x150c07489db19d2 0x1c04287e30e4e 0x15fa2a1c6d118a6 0x162c32bcc530cae) (w 0x1c62985430c6a 0x1c3c09d86a48a87 0x195c29786b68fc7 0x1f8c04286350276)))) (q (q (q (w 0x1c36885431b56 0x1c522a1c5df18a6 0x95433b46358bba 0x1c3c390871d0d4a) (w 0x88232bc007010a 0xa6c51b46778eaa 0x150c32b86108da3 0x1aea2a1c8130b16)) (q (w 0x1cec3e687210da2 0x1cf42198a528feb 0x1a9c39b873b0e82 0x1c5ef80e9059e) (w 0x19d42bf47f98a86 0x1ae428781aa8ceb 0x1fa43ec815d0d66 0x10cc21587e51b86))) (q (q (w 0x15fc33a85bb0b72 0x1fe40d5cb0b0b16 0x35c5f5457f800e 0x15fe2ef857e8b73) (w 0x1b142ddc14117b9 0xb3c0a689db01d2 0x1c9c3908dbb0fc6 0x6ac00380850e1e)) (q (w 0x1b4435b414d800e 0x379c2d087bf0e6e 0x1cbc52886ae8357 0x118c33b46758f0a) (w 0x1fd46ae85dd0cea 0x16ba33ac55b093e 0x6ac33a811717ba 0x150c0a68657000e))))) (q (q (q (q (w 0xf94573414d8afe 0xb6c32884971882 0x1aa4353829b054a 0x160c3f386b30d46) (w 0x10bc6dd8dc30fd2 0x195c0a684330856 0x224a0a6c0070afe 0x16dc39b41ab8126)) (q (w 0xb6e0d580e9059e 0x1cec16781ab01d1 0x1c0a682db092f 0x9f608b827c85b7) (w 0x136c254830f183d 0x1cf439c80970836 0x3a4167872d0e6e 0x109424b860d0356))) (q (q (w 0x53400382db083e 0x270216dc5df0a7a 0x78449c4497808a 0x150e04984970d06) (w 0x1c3c39082cf01d2 0x53416d853d010a 0x9f4252453d800e 0xb3c0748093092e)) (q (w 0x14522bfc0850e1e 0x284c47085470756 0xeae26d87d902ba 0x1a7437d80471655) (w 0x94c1d083ab0ed2 0x168426d882f0a8e 0x143c0c188e0808f 0x1ce412b85a1105e)))) (q (q (q (w 0x1ccc37e87370e82 0x198431a41838e52 0x16c4231829c84af 0x95c14d86110b42) (w 0x20bc16c804684af 0x11e095813d022e 0x1bc414ec093092d 0x168402343ab8d26)) (q (w 0x11e09e812b0756 0x95c3aa87b30441 0x2742c58183008e 0xb6c29e857f0ab6) (w 0x1aa023c007029a 0x52c020809d804e 0x19842ee87888307 0x1a5c14e86f48443))) (q (q (w 0x1f34110813d0256 0x53400380470e76 0x5e441640478a7a 0x1c8438e82470e3e) (w 0x106c18780850152 0x16844d14221812e 0x95e39b87410e5e 0x19441238ae714ad)) (q (w 0x20ac15284b102f2 0x136c3ec815d098a 0xa6c64442a587ca 0xeae38e87850f6e) (w 0x4ac13e89810de5 0xeac26d82a50932 0x106c187842f0856 0x10940d78097083e))))))) (q (q (q (q (q (q (w 0x16c424c8b76854b 0x1e143db84630a1e 0x379c2d085b30536 0x2972152c007054a) (w 0xa9471243ab8742 0x10641e9858b04ae 0x10940d78221012e 0xb6c29e8047083e)) (q (w 0x268a12bc007029a 0x1ee43c485a10b16 0xf4c11082570f9a 0x10940d780970832) (w 0xb6c29e8047083e 0x176c023c007029a 0x8865df86c6829b 0x314a12bc04502b5))) (q (q (w 0x2722152cbdf0356 0x10cc39686a70152 0x9545e742db884a 0x1292215c0850d4a) (w 0x3a42158093092e 0x2140a6870f059e 0x150c6dd442b800e 0x10be16780e9010a)) (q (w 0x10bc215827d0fc5 0x53438782cf01d2 0x1c820a6c085000e 0x11c042814d0bb6) (w 0x9f614989dc829b 0x1a9a215c9510da5 0x20f44c4842f8c66 0x175c6f44499822e)))) (q (q (q (w 0x6ba023c0470c22 0x129620f84250832 0x1b1c049812f0d4d 0x6408b80d10226) (w 0x14566cb86e08963 0x14f606880930d3d 0x11a2a1c14b01e5 0x306c3144047829a)) (q (w 0x128c29d82e0829b 0x11e2c580468a77 0x18422bfcd990e5d 0x4ac361453b8a76) (w 0x1b9228ac515026a 0x1bc22c1c72b0256 0x1caa2d9c7370256 0x16de39c872f13ca))) (q (q (w 0x314c50485df0f9d 0x224c3bd80870126 0x1cfc16786f917be 0x1ef429780070c22) (w 0x1e32319c0470f96 0x11c31986358bc2 0x195e2ef8b0a8c67 0x11c1f086338c66)) (q (w 0x123c574884687c3 0x19d63c687250df2 0x151c14b829509b9 0x175c3e944dd85be) (w 0x13c318867508c6 0xf8458588130c66 0x137233bc0470f1a 0x18f226ec0850a5e))))) (q (q (q (q (w 0xc9231ec43114d6 0x52c20d806b0666 0x9c31e86bf012e 0x13740eb81e10d36) (w 0x1ef43d787530e16 0x18f620f87670742 0xe84003873f0946 0x119436d845f08c2)) (q (w 0x204c33b87671542 0x1f2c319872507c2 0x1372351c0470f1a 0x1a8c020869b03c2) (w 0xe84550846108be 0x1c2c3c686770ece 0x1ef43e587af0ea6 0x18cc39280070e7e))) (q (q (w 0xf8458585dd008e 0x19de550876687c3 0xbae392808505d5 0x1b6c0e881d701c9) (w 0x64003873f01a2 0x19da351c725003e 0x18cc00c86a30cea 0x19de02387cb07c2)) (q (w 0x1fc2351c39909b9 0xe8437c87250c7a 0x1a8c4df463d8ece 0x1c943d787530e16) (w 0x3440e881d70c7a 0x117c23284610db6 0x643de878d0cee 0xf8431982eb003e)))) (q (q (q (w 0x11c3e580070e7e 0x342c2ee8b0a85d7 0x1c943e587bd0a5e 0xbae023863305d6) (w 0x1b6c34d8ce90df1 0xbac09a813d0256 0x11e00380470e7e 0x224c4458ce5119d)) (q (w 0x3242175c007034a 0x28245be43e18bb6 0x7a4043891110f2 0x2e7408a8023143e) (w 0x3514629804d0c52 0xf8402385df05d6 0xbac6a28c5319d2 0x7a46dc43e1808e))) (q (q (w 0x12c5ce893f1222 0x11c17583e1034a 0xbac074852485d7 0xfa464d42eb9026) (w 0x3021f0c3db0606 0x127c20f8433067a 0x1bdc37988d10a66 0x308a060c6f11b12)) (q (w 0xbac46b80c10bb6 0x31c5df40c18bbe 0xb3c39e872d0d8e 0xf24254896a85d7) (w 0x1cf439687390bb6 0x204c58f45258e6e 0x118c2ed8bc88c67 0x18cc5f68425093e)))))) (q (q (q (q (q (w 0x177c40980070a4a 0x296c30845258182 0x204c292872f059e 0xda292c0c1000e) (w 0x2cfc0f480378762 0x13c46e8393004a 0x6941a4834b0e56 0x1ce423280c708a2)) (q (w 0x18ce30882cf0d8e 0x18f639b85330e71 0x14cc2ed89010f8d 0xfbc0ab80b88cef) (w 0x2b941ed8b3f001a 0x1d7c20c804f143e 0x1edc3f28535012e 0x273c20f863d0cee))) (q (q (w 0x6943198bc713d6 0x30407f8047000e 0xb6a05ccb0b0a4a 0x1d042bd89d5120a) (w 0x1cf439c85db0952 0x2cfa0abc2cf0e6e 0x287c5b145258082 0x55c308463391ba)) (q (w 0x55e58580c1000e 0x14dc3d386330ec1 0x3362319c1a50a66 0x1d7c46e8a1f03d2) (w 0x55c31987b70a6a 0x2e402381a51222 0x168458f40b98bbe 0x1c39780c114b6)))) (q (q (q (w 0x337a05cc0b90f0a 0x27545e440c1854a 0x31bc39c41578c22 0x1022152c7370e7a) (w 0xd7c08a83c9010e 0x3a446b804b035e 0x2143878723059e 0x124a319cb0b000e)) (q (w 0xb9463443e187c2 0x1bcc048808f019e 0x23e29985370e0e 0x33c3af804f0299) (w 0x23c3db86f10a6a 0x118449880871122 0x20745e3849f0792 0x23e0d784250c22))) (q (q (w 0x2e458586330c21 0x1fc41cc89ae8123 0xb9637986b9029b 0x14cc378814d0d6d) (w 0x53631e809705ca 0xb1403f847701f5 0x2cd40bb89eb1792 0xd4c0f4830d12a2)) (q (w 0x126c1c981d1002e 0x1e9c172c80b009e 0xb9223bcaa90a66 0x2aa40bd84770f46) (w 0x235c0a683e1154a 0x11c5858633011e 0x244003863d0172 0x2f412d8176829b))))) (q (q (q (q (w 0x14940e8800d03d2 0xee412d8a58817b 0x2f40d1849b02ee 0x2a941ed83ef02f6) (w 0xb960278aa9094a 0x1e9c35c8761012e 0x10cc20f85330a6e 0x25c172875e88ef)) (q (w 0x1e8c3db87e50a6a 0x2440a6841f08ee 0x18cc5858007011e 0x18c2047c0470172) (w 0xc32048c6e1112a 0xa6c2d8414d9422 0x2cba249c46305cb 0xb3c07488d706be))) (q (q (w 0x1c9c23186110e1e 0x18ce2eb8007103a 0x55a33bcbc90c21 0x55a351c085084a) (w 0x14cc35c4157810a 0x33c4ae46b38fca 0x1bf629986f10d7f 0x25c37e86bf0de5)) (q (w 0x235c2318d0b0d66 0x342a35fc433083e 0x6bc0ab86bf1792 0x175c00386330d46) (w 0x1cdc24987be82af 0x175c0ab8de70b42 0x23e04780b9000e 0x2fba0abc1ef0699)))) (q (q (q (w 0xec40a642d585aa 0x19643c2414d860e 0x18ce52d8715010a 0x19660f7817b039d) (w 0x23e05c808f0c65 0x138c6c5832b0991 0x2e62d087010e8e 0x2e40ec81830d19)) (q (w 0x75c1cc827f02f2 0xb7451b82530d5e 0x23cc237846d07ca 0x21424f84a31882) (w 0x175c52d878f0536 0x1e1439781af084a 0x291439c40b98e2a 0x1c2468041838e6e))) (q (q (w 0xcae2bd865b0ea2 0x16f42f584d91519 0x138e2f0808e8993 0xf0c26c8af108b5) (w 0x11741cc85630b7a 0x1ce424f84a30952 0x158e3a0857b0e6e 0x25c25283c30305)) (q (w 0x109421981af0d4e 0x1cf43a0857b0ac6 0x15ec16a891c8307 0x351452086a485ab) (w 0x15ec16a84710d8a 0xb3c391872701d2 0xcaa16ac183010a 0x69c13f8641071e)))))))) (q (q (q (q (q (q (q (w 0x94c24285570992 0xa6c62082dd03ae 0x128c1cc8a6d0e46 0x18ba195cb0b1aba) (w 0x1f0c67a8509033a 0xca439187510e12 0xda412985e70af6 0x136425d85c30b7a)) (q (w 0x3574195834915e2 0x127c251839907ca 0xf3c49442539616 0xcae02786290726) (w 0x14cc29b87a70ec2 0x14d4195875e86d3 0x116c1b487a30f6e 0x14dc1ab87608657))) (q (q (w 0xd5c3af43698a66 0xcac1b487b70a6a 0x60c129849f08ba 0x23c58584e305aa) (w 0xb5433b8007008e 0x11c0478b0b09c6 0x235c5004253800e 0x60c1298425035e)) (q (w 0x11c0478b0b09c6 0x34240e842d5800e 0xcaa1b4c01d0046 0x25c252836908aa) (w 0xb5440e8bc90d66 0x94c2128433035e 0x23c02380070306 0xa120c1c4e31616)))) (q (q (q (w 0x17640c142538532 0xb943df4183811e 0xb566f385a10e6e 0x60a195c5810f6d) (w 0xe3a047c08f0bba 0xbac39741839252 0x23a175ccdf01d2 0xbac50a43698b72)) (q (w 0x109427d872d17da 0x145c48086a685d7 0x25c3578dc30d7a 0x36c06b82eb0832) (w 0x107c585808f000e 0xb6a175c3690866 0x18f430840c18182 0x2f2448089ea85b7))) (q (q (w 0xb6c3088a5b178e 0x55c5ca8bb70182 0xf6c185801f01ae 0x23c003836905d6) (w 0x3062f180471616 0xb6e0428cdf0e1d 0xda600382eb9ab6 0x15ec14d847118cd)) (q (w 0x2f2440e863d13d6 0x37406c8369178e 0x23c06080df000e 0x19ca1c7c5db0183) (w 0x6bc319852512c2 0x7c0108047000e 0xf821f2c08f071e 0xe641f28099137e))))) (q (q (q (q (w 0x23c068808f0946 0x1d821b4c38f06d2 0xcac1f2c5330a6e 0xcac40589be8657) (w 0x56a1b4c08f06d2 0x44c18583ef017a 0xf6c0bd87dd0a4a 0x8400c801f01a2)) (q (w 0x2642528aa507c2 0xc2e21281af083e 0xbaa242c2c50bf5 0x11c04783690616) (w 0x2f2175c007071e 0x11dc3d18cd900f2 0x1f7404b895b02ae 0x7c175832b0d66))) (q (q (w 0xc2c07080210032 0x107c2128433035e 0x23c023800706d2 0x18a205ec38f0182) (w 0x2f2175c0210032 0x177c05ec0c10bb2 0x14941758c908183 0x6bc21285d7003e)) (q (w 0x23c02380070172 0x29ea05cc0c1017a 0xb6e16d8bd50422 0x184452d86611791) (w 0xb546c087848617 0x35cc6e142d58b42 0x26ec31e436990fa 0xc2c1b48611103a)))) (q (q (q (w 0x7445ca81d705b6 0x23c00c801f02ae 0x2f42eb82d50172 0x177400380c1008e) (w 0x4ec33e408f817a 0x24c4c480b9827a 0x45c08781170932 0x30340958b92817b)) (q (w 0x4ec29e40c196e6 0x642588113026a 0x35c28a42d5822e 0xc2e16a80bc85b7) (w 0x1cbc39c8b9f0e55 0x26d437243698e7a 0x4ac37486f311a2 0x175c5cc436986d2))) (q (q (w 0xee427f832b06d2 0x66c0d1806b0016 0x1494013804111f6 0x14542d7811702ae) (w 0x1c5b981f50b66 0x11c0478007017a 0x1b1c099868486d3 0x2c193438f9afa)) (q (w 0x2dcc0fa8c4888ef 0x23c003836905aa 0x4ac39a42d5808e 0x2c5f343698dde) (w 0x10447d8d6d00d6 0x11c0fa8525004e 0x14545b985af022e 0x23c16a830b06d2)))))) (q (q (q (q (q (w 0xc2c28a80d9000e 0x23e003808f05aa 0x1f3c2eb86610fa5 0x21c0498c531412) (w 0x2f446b88910ef6 0x2f6047878d000e 0x178439284430f89 0x23c46b88130f7a)) (q (w 0xee468340bd817a 0x337c585881085ab 0x23c003873f017a 0xda629987c48617) (w 0x1be4095804f0ce9 0x1d9c60487c48887 0x1be43c684630886 0x1cfc39285d70fa6))) (q (q (w 0x177c2ee808f000e 0xa0a05ec0bd0616 0x11fa185c2dd0ffe 0x110e0e981d5031e) (w 0x9fa23fc4af09ad 0x218c0bb449983ae 0x8442c944a5911e 0x132604180fa8963)) (q (w 0x1542271c2691509 0x1c52284c4bb097a 0x7c22d4517902e 0x158e10488508a7b) (w 0x125a2c0cc8512f1 0x35ec2e64497812a 0x16e62f985cc8b27 0x17ea2f3c4ed1561)))) (q (q (q (w 0xa6c62f45eb93c2 0x186c30987cc8c23 0x33bc29887c08c67 0x19ce0dd82048cb7) (w 0x1e3a33ace170f0d 0x1bec3e387691812 0x15d432082488cef 0x1f2a2bac4190836)) (q (w 0x1c320c6130c2a 0x47433f46a3871a 0x205c370467f824e 0x1afe1c689f28d67) (w 0x1bbe3b385a10ebd 0xdc42aa81d71375 0x31841f5847b06d6 0x28dc3b385931242))) (q (q (w 0x1d6c39586ab0536 0xe3404285d708ba 0x1f1436886b886e3 0x164e04287970e72) (w 0x21ba37ec0990ae9 0x26464d4729871a 0x1bf452184f70e67 0x1bf62eb85091366)) (q (w 0x11323ecc9a51b79 0x33a44d247e5871a 0x11f437e836b08f6 0x9a42ba46fd8bae) (w 0x26cc2bac0971c12 0x1bf40ac85d70a12 0x2f8c24786ea8fcf 0x251c2e847e98f2e))))) (q (q (q (q (w 0x31841f5856b08f6 0x175c28489b31486 0x1fd445480068feb 0xe342eb87d90fce) (w 0x1be436886a08fcf 0x1fd604286eb0dc2 0x30243c682e50e5d 0x164c29a87f519b6)) (q (w 0x2dcc2eb884b010a 0x26ec37042e58aea 0x1ff635f86eb0ff3 0x1ff437488cb0e5d) (w 0x14642e881d70496 0x5dc1e183eb0ad6 0x290c27c8ad118c2 0x2dcc2ba837105ca))) (q (q (w 0x26cc37e845d1096 0xb962eb87d90a12 0x374c3588cab0dd5 0x14ac0f985548ffb) (w 0x11f43f382e5115e 0x2732172c5d70fb2 0x1e3c34e85350696 0x1e7c37d87c70ed2)) (q (w 0xe3437e85d705ca 0x160e2c1875a85cb 0x1f9e3cb812b0e71 0x19723ffc12b0e5d) (w 0x31845c3880187d6 0x1fd452184f915a2 0x175c28489b30aea 0x1cbc36886ae9017)))) (q (q (q (w 0x3024368c77f0f1a 0x20462ba80850b26 0x2b44630880102ed 0xdc44088a4309f2) (w 0x14244d9857508ba 0x1bf4172880b0bae 0x1cc409186b09003 0x15d440588010b5e)) (q (w 0x1bf42eb85091366 0x214368480185ca 0x30242c183708da3 0x281c2c987f50da2) (w 0xfdc20c89ed012e 0xdac1de847b07d6 0x1bf42eb845d1002 0x6540bb437185ca))) (q (q (w 0x53c65889851732 0x175c1018dc9153a 0x164c1b886768b27 0x11f422e86fd05ca) (w 0xa6c6f042e58bae 0x1a3a1b8c84b0e56 0x1cc43cc8677902e 0x212c674838d1a9e)) (q (w 0x1cac09e86888da3 0x18443cb46fd8eb6 0x330a3fac7310f32 0x4f434a4801822e) (w 0x117440086d09017 0x1b462eb82e508fa 0x12823f4c7e90efd 0x302437a4811871a))))))) (q (q (q (q (w 0x20a640883a1104f 0x212c1b88b131ba2 0x190a415c7e90bae 0x1b82321c29b0256) (w 0x190e1a58643091e 0x1bca3ffc7ff0dd1 0x190e32187e78fce 0x1fa441585830ffe)) (q (w 0x1b46172845d0da2 0x4ac34e8ce90df5 0x1d041d08811027a 0x1b443cf87690f9a) (w 0x175c23e845d1096 0x185c25046d185ca 0x50c661482b871a 0xea45a9875c905b))) (q (q (w 0x12245da8dc9029e 0xea63ad86e50eb2 0x20aa414c45d1051 0x117441487890742) (w 0xe8424448298c2e 0x20a437987870f82 0x117441683a90fd2 0x3c21d4c5d708fa)) (q (w 0x1d74078c00904e2 0x1aac3448b4b1b92 0x330c37281250252 0x317a414c1170eb6) (w 0x20ae2878545148e 0x20aa417c48f0de9 0xd2c41788318742 0x1e22417c617022e)))) (q (q (q (w 0x185c08b882f1062 0x3724078890e905f 0x4a435c86951696 0x1fa441786f3024a) (w 0x45c414865b1002 0x175c23e845d0752 0x330c24786fa81e3 0xd2c1d08811022e)) (q (w 0x1da43c787cd1b4a 0x1b44078879f0f8e 0x175c23e845d05ca 0xe8c09e881081e3) (w 0x33467d83cc85cb 0x156c1ff848d089a 0xe741cd834b0e32 0x33a436f812b1022))) (q (q (w 0x1c7c23e82e50d06 0x1c5c30b87150e22 0x1a942eb845d0e4e 0x1c3c1c685df01e2) (w 0x26cc2ba80f10bbe 0x1b7c09588110732 0x1c3c172868319d2 0x1c4438d847d08ba)) (w 0x3c439387170c2e 0x66c5df0bae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008533760098310),(3,136352394903646),(27,72845492303143909704466573),(35,9150666050922934444126),(44,114910240563337),(58,31240590312485579380233181888745037853),(62,7969952806079227412616),(66,516155),(71,9150620958851097960542),(72,7932964727491192684574),(78,7674638256169058181262),(80,1135043458492268638),(83,133606166782136),(84,12416393279),(89,1139516820207960209),(92,684626314707607585),(94,9150620973145218883678),(96,4888536137863330962968760355135521),(98,56826155070416369027842188),(101,117570471193471488694116358),(102,601711705027769379068824895680),(114,436884901942657053),(115,9135411188751258165245873797788206449078548275226),(116,10603716638),(120,73450397984372782437875771),(128,2393596707545812392726497765933087),(131,968376735027683483),(140,319417849944453044246726025241),(144,8043492068451037167649),(166,626472622171585122908306514120),(170,515041091276025262817923940488),(171,1974441),(174,531485236149411875),(175,76171477306276163790143656),(176,34458075581661781965504552),(177,194620672491619),(180,133053390717097),(193,8892357580805170086086),(196,136903225057464),(197,109962371203209),(198,74962330121229603585056975),(201,109413823348873),(203,15637610633),(204,70124486732194071539032209),(207,106115221528733),(213,12550660249),(214,4722803382066648178717),(215,117660630597718),(224,71636529450430093679771784),(225,846779546229620879),(227,132504104452159),(241,277328793864097631546246447120),(260,127008761127081),(262,1040456871201710257),(268,8596934904364990783586),(269,921064870356481043704182374482),(271,1089998116370202793),(272,475416127435739032249747111962),(288,1121528811319943341),(295,995357646566055968),(297,292766414190911514),(299,7084274891266119106703),(314,1121502421899804825),(318,6973306144764354560025),(319,1441958),(320,32989308665898),(321,32989308665882),(322,32989308600346),(334,10671562897),(336,297137347494716228791800496162),(337,123617277192009961460531234),(338,8929260065147532607526),(343,1139516821147680944),(358,15503655090),(360,62569364289242712597422128),(362,132505849684113),(365,7084391984306607366177),(369,6530723898583639588896),(371,131956831281248),(373,126458200187035),(374,7121289990348245041297),(383,14794739153262386675778),(389,371420699810197736351775064090),(392,4353868498393367126038),(396,15906513073),(397,12027736550504451858438),(405,15436726383),(407,76473745650164369412497576),(410,72543556027690973073178768),(414,968360791436935192),(415,16711983320),(422,1441961),(423,4464643543925894201366),(431,1117010367815032890),(432,563012083009585200),(435,1026942225639629000),(436,136347495817319),(440,623994322949931854522082771003),(454,95),(455,864776900026572833),(469,4169446099150908809286),(483,136904701452441),(486,282280555275775397087943393298),(496,8929260079450915717270),(497,12685058214),(498,13825335399),(499,4612194984015662809105),(508,869295894763380881),(509,134702255243413),(510,73752592532275843088703636),(512,174242850716089027976749459371851147116575),(533,69518990471412669339074625),(535,7084234350619175419937),(542,1026940026482163865),(545,8412557572458780344462),(551,133053860495529),(555,5111783787408652626005325860470984),(556,941365585442832528),(571,8486466153638326837385),(572,1139536064882999453),(574,138553297944732),(575,133056410730662),(576,8043465016613079097377),(577,623997044361407791257462669479),(578,9335151509363249029277),(579,544988886527975456),(580,4612122917624390877215),(581,517964540790104138),(582,481935743771074586),(583,414381198463688735),(584,463918595744325646),(585,309521584218150399996185763872),(586,4058639521273291726862),(587,118208171548817),(588,1359921),(589,13960339627),(590,9335151509361906786461),(594,1026926829993525390),(597,4169401061505165893649),(598,1884387),(599,1982691),(600,1094498968560877749),(601,307042076882487431396084695084),(602,3948071662766516789327),(603,3948017612972643278877),(612,544757697290793402271590973580),(618,1121523314097201318),(622,11693273230963892551131433910186116757466097401888),(623,106114684551321),(624,8523422685585539956886),(625,75263602232840987239194760),(626,15503728809),(627,106115221495968),(628,14462751814677760114728),(629,13282196222757367775272),(633,1040456871201693880),(637,1135024762164027481),(638,1080992019110232232),(639,1117020816129196200),(640,9150666051479267508390),(641,2434136767347830231678982132613144),(644,16175112400),(649,9298280542510689689769),(650,864778000343506977),(651,539798076791232854780308357137),(652,9187564032779745624237),(653,13429788193594314162220),(658,16174629009),(659,138554573168812),(660,131957301805227),(661,138554371711148),(669,21270041536695653661576773987719381024),(670,990912328639266987),(671,136354877857888),(672,563013731606028348),(673,56825306493165181198278796),(684,8892393620597372199057),(689,1089998118584795305),(690,963872585375948886),(696,134704335896755),(702,4722911480553876947000),(703,8043645193034236928064),(704,5111783787408652626005326196048072),(705,927847086958428193),(706,76171477310785264599040050),(707,297140974714950986839901093940),(708,118761685827737),(709,16108011631),(713,1094507213555474577),(718,37783396492999086156800060),(725,15053083661530871677014),(727,864778000075071521),(728,37783396511001936975593504),(729,8486367051903113371681),(731,65894058092298469361844250),(732,1139547610493460696),(733,118208171581585),(738,1121529364297031849),(755,75264524642109967430238414),(757,626472924513770026206316077244),(768,1135044011469701289),(771,797205861105492048),(773,11141341326),(775,9298280542513306992820),(776,4612194984015327404091),(787,1751936541212688390),(788,1035945575932575886),(789,133054732320879),(790,9335174029561080512725),(791,15089887040847405711394),(792,118208171557006),(793,138554572284025),(794,136351992184922),(795,14499591248083033849922),(796,3187043),(797,4612231017211802509372),(798,126456723005504),(799,1103507267192979656),(800,136355549028477),(801,39880734487418212232961465208942321697),(802,562985691509096496),(803,34760676084064395415216207),(804,3187015),(805,14647165200672710262850),(806,14942313105852063088706),(807,508960089509019662),(808,15052993570294320398402),(809,4722803380417313628177),(810,8596714223584733315110),(811,136354878414967),(812,16174629033),(813,131955220668495),(814,1121528812594897041),(816,563003285842886688),(817,32342566113845914739662862),(820,1139512972655624358),(821,1643850150155796486),(823,4243165518152532975645),(824,1679878947174760454),(825,8855301943827094438029),(826,8855419008825003032636),(827,43525941701104616490885152),(828,3948067152569081397327),(829,6899884019420209848474),(831,702640711069343775),(849,136355549552765),(857,475416732267655761036686114833),(858,810742502202212376),(863,414381199000559647),(881,127008022921375),(886,1090003616478707871),(887,1117019165250478158),(894,927847086018904097),(895,136355683164247),(916,481935743771099215),(921,8486475169637231820959),(942,927840490828922958),(951,9298276025712023183453),(1002,508960089509019718),(1003,126457662546031),(1004,9298154428528057761936),(1005,125359158403281),(1006,113813011112078),(1007,96768433111185),(1008,38689205188786497641644063),(1009,7084387477404552478753),(1010,50583642456138),(1011,105563720335393),(1012,8043708244528464625723),(1013,113813212446865),(1014,837722313356206107),(1015,7342335619424651501590),(1016,4722803380417380745247),(1017,4722803380417381015583),(1018,8855301915234959851579),(1019,8855148803293056737310),(1020,475416732267583703443721945118),(1021,131956832059503),(1022,86871620321313),(1023,8043645194133748531233),(1025,1026940026280878283),(1026,8412692695292820635790),(1027,1026937277300465809),(1028,1026937277166215368),(1029,648576626967715873),(1030,8855419025868775497821),(1031,60151143607025246289788950),(1032,576514084792041504),(1033,136354878636151),(1034,127558852329543),(1035,4612194960923368357905),(1036,118210050646158),(1037,86871082803233),(1038,126456320352314),(1039,20106865620908193778685512627303874592),(1040,8043712770668483002454),(1041,114363102503110),(1042,4169401061505165950993),(1043,594258975559409918058691158075),(1045,3914901233007582136163586410250320),(1046,12953313437),(1049,8892366596800853450951),(1050,1121528814205984944),(1051,15571149026),(1052,8338793078423387160640),(1053,4722659249833994616863),(1055,113810192195738),(1056,4722659249834732945440),(1058,105563720523806),(1059,4722803382616404000799),(1060,105565599572026),(1061,16913006721),(1062,119859653386330),(1064,1089998115900424361),(1065,15503589546),(1066,58033162122360220509536287),(1067,87420771762254),(1068,35667554925223303646330918),(1069,9187577559522083479729),(1070,8412701701392228221085),(1071,1135043459901522039),(1072,4058770143805837008938),(1075,15503605910),(1076,1121530462063755417),(1077,139101174431917),(1078,1121530459983323305),(1080,136353804116064),(1081,9187347845151808798750),(1083,113811266027679),(1084,963869287847886934),(1085,14315123807345938333762),(1086,1135006073687965820),(1088,1117010367815278650),(1089,1117010365936230430),(1090,1080977170870689822),(1091,136904432885932),(1092,1135041810500378803),(1093,10738720922),(1094,1139547611231617208),(1095,125357279051953),(1096,10671571094),(1097,12550660246),(1098,864778549226750016),(1099,113810125045910),(1100,1117025761380720704),(1101,132504104698040),(1102,118208238706833),(1103,9150125555744053444646),(1104,9298280537558256320614),(1105,1085489020191482032),(1106,1139547611231748312),(1107,3894668354305272384229498044219424),(1108,16913465473),(1109,16644964481),(1110,16644571265),(1111,1085473624679514269),(1112,3579091739248066830368),(1113,15571148998),(1114,15503540366),(1115,15503810702),(1116,117661704511688),(1117,1035941174596984862),(1118,8929260079443331440723),(1119,1134992872366907451),(1120,8486340029205837258813),(1121,8929061886975671803965),(1122,12550717582),(1123,864793938631483456),(1124,1085492868750647441),(1125,4722659247634971361311),(1129,63228831621216),(1130,8523422700980246069390),(1131,14429708442),(1132,981870487116439579),(1133,12550799502),(1134,13893066928),(1135,9150670557827942449320),(1138,12953395342),(1139,133056343752823),(1140,8486340030308973068315),(1141,16711983288),(1142,1085489020795486384),(1144,8855414550312466382990),(1145,138553096110173),(1146,131955691233424),(1147,126457662529632),(1148,4611978786491785805853),(1151,968361341596418201),(1153,4722929496602325114972),(1155,113808983597127),(1156,138554371571884),(1158,15503655062),(1160,102816485294237),(1161,981870484633411611),(1162,15637749902),(1163,963835197752107030),(1164,1089973376754548902),(1165,1121530463741477014),(1169,6530723898583773806624),(1171,76171218835662161023672476),(1172,1085492868750647503),(1173,1089954680358510679),(1175,1040455773166624934),(1177,9298023757610624966720),(1178,38688024583653332080656413),(1179,8597218683924583366798),(1182,12684992654),(1183,11409891470),(1185,8929206034048377094166),(1188,1085497268072218825),(1189,6973445756352802979872),(1190,91819825029150),(1191,972895730905194646),(1193,120409408667706),(1194,1040449725315760270),(1195,120410416078998),(1196,7084252354570109820987),(1197,1139547061341700269),(1199,4243233079294843084879),(1200,114363102478495),(1201,1085485721589465289),(1203,8855301946026721869968),(1204,97867206434879),(1207,1116998273120706712),(1208,15369437304),(1210,623978908407807989898707959950),(1211,436884902009831455),(1212,75264635363109006095352008),(1213,8855432564711244300430),(1214,828761299026772088),(1216,563012083009781840),(1217,113813011087519),(1218,106115020226720),(1219,9298280542513307254996),(1220,87971601793169),(1221,1135039612819472525),(1222,125908511481958),(1224,4722929492202801815581),(1226,138551351058529),(1227,119310837670039),(1228,136905573990569),(1229,106114281775246),(1230,4612095881731566354463),(1231,4722911481653858385982),(1232,4612217503663067480126),(1234,117112015798416),(1235,114363102503054),(1236,1121528813870252208),(1237,869298094524833945),(1238,3468402267055859392543),(1239,4888575734110755161662079082168345),(1240,3948017612972643049501),(1241,9298244508218461757648),(1242,4058765635258407313450),(1243,623997044361407791257462661287),(1244,3579064710501799034897),(1246,35667554925223303713710118),(1247,13960339611),(1249,508966138433773641),(1250,508966138500882511),(1251,4612194984015662948369),(1252,118209849475225),(1253,33249039131134402605752334),(1254,33249039131134402605867025),(1256,4612194978517701885969),(1259,128107534688406),(1260,72845492303137862524829848),(1261,38690238350587407785787421),(1263,136355683942519),(1264,9187577559523492823249),(1265,8965982409369064898624),(1267,136905573990553),(1268,869295895300268189),(1269,126454307086364),(1270,8486475169637500305608),(1271,8486466158589753508040),(1272,8154438232074015719456),(1274,4243215057748501389391),(1275,563003285842837578),(1276,2515308503280075497729613917339700),(1277,97318121816214),(1278,38689795628729639025442895),(1279,1121523315976634537),(1281,136904701657257),(1282,8560329705974331457736),(1283,1121530463808970968),(1284,4243188036150737166358),(1285,1080992019110232231),(1286,1067478468093370536),(1290,4612217503662865915966),(1291,4058644027621698166801),(1292,616567892008640794358029500486),(1294,3468402267055859392541),(1295,13892927657),(1296,38689205319407381657427999),(1297,1040450275608510671),(1298,65289927304959721206308938),(1299,1121528814205984976),(1300,136905573990593),(1301,436897547735801887),(1302,4722897966455855898686),(1303,4612194984016132972623),(1304,1103448435065348152),(1305,13960339654),(1306,1135039612819472588),(1308,9187573055923462799573),(1309,869289846577012881),(1310,4612167953620597465117),(1311,596758433233301061579059953696),(1313,76171514199764864455123152),(1316,716158662683574417),(1317,8486466158589753516232),(1318,1035945575999725768),(1319,531486884946894910),(1322,4243246592293017018442),(1325,126458467835994),(1326,481935193277063238),(1327,6825858292964244324381),(1328,8855486620551492485288),(1329,136904768684225),(1331,544757697290793403921059741836),(1332,7383104138712932523469848743329835),(1333,4722659249284574347289),(1335,4722929499351238410332),(1336,8929206035155875692742),(1337,1085494518957662409),(1338,1121523315976626377),(1339,132506990485680),(1340,8117414163180929892500),(1342,4058707085713667104838),(1343,495454789460271181),(1347,127008761258150),(1348,508960090113040416),(1349,72845418363038630533013646),(1351,38690238458672699398389817),(1352,8929264583050610270409),(1353,1135039612752363721),(1354,133603213639846),(1355,33249408066022474269712398),(1356,133606837706953),(1357,1026942225773822109),(1359,623997044361353740367232049351),(1360,508960090381475872),(1361,136902151209136),(1362,133053390569622),(1363,1121523315238314134),(1364,118211393167510),(1365,2072803),(1366,1121521666105204940),(1367,977334450822586399),(1368,8560329705974532849870),(1369,1121521666105114777),(1370,76171514204269013838307544),(1371,623997044361412295409798979800),(1372,9298280542513911234761),(1373,8597223188624259350678),(1374,1121523315305537689),(1375,139104932921525),(1376,13960339658),(1377,139104932790453),(1378,1135041812513849533),(1379,136905372663977),(1380,136904701575337),(1381,7969754636150751019153),(1382,7674777876552794341512),(1383,596758432052740983652970922015),(1384,136905506881717),(1385,38690238436166247341891675),(1386,106115422945453),(1387,76473745663680668939780273),(1390,35667554925223303713710150),(1391,1121515068766748853),(1392,16617053857906804223007045228454756369),(1395,123616834470152191827386402),(1397,7342335626572550955106),(1398,1139516820946133137),(1399,136902151209120),(1401,9187564043225576104141),(1402,76171514199763214113824972),(1403,1085495067505270953),(1404,114363102486726),(1405,127008023118031),(1409,806209212203679826),(1410,1121528813870399654),(1411,133055538471123),(1412,1121530462130725015),(1413,136355684073591),(1414,1067478470241165512),(1415,7711315536895115788319),(1416,6862873421734660751393),(1418,58337349238422802915295372),(1419,517963990832963654),(1420,14564319433),(1421,1139547609419415733),(1422,69520983188199221978906688),(1424,72846340947973834312122568),(1425,1135041812513890484),(1426,1121497474366013608),(1427,1121523863249158325),(1428,4612208489314705178653),(1429,87971601784974),(1433,7711603811256632574104),(1435,38688024583653881299591197),(1436,38690090632494337507975193),(1437,1121514518809747640),(1438,4095614081911188873233),(1439,132502560841870),(1440,132502762373262),(1441,13893189830),(1442,119861331804371),(1443,132502292406414),(1444,114363102445727),(1445,106115020071065),(1447,113811265994897),(1448,1085497266528559277),(1449,106114214789265),(1456,4243246592293017018410),(1457,1085492866602901672),(1459,71335035919336430667890831),(1460,126458401571015),(1461,87971601817742),(1462,127008761061545),(1463,9298140911123984662560),(1464,4722875446807444717585),(1465,105563720646689),(1466,8855274911783164182555),(1467,4612194985665668907088),(1468,124806650757288),(1469,1089968424253653008),(1470,1089970077414260850),(1471,1089977224776786034),(1472,837768498281513018),(1473,11812552859),(1475,810742502202261534),(1476,139104932995265),(1477,569508637365048019613859307578),(1478,1139547611231748280),(1479,139104396050625),(1481,864790096045736000),(1483,139101106339898),(1485,4868253711634366309781396288569361),(1486,12550799519),(1487,34760676079558595959185450),(1488,38689205319407381053177873),(1489,616566683599766915738706051231),(1490,133603548201018),(1491,8486484121854260568154),(1492,1117024664487215272),(1493,32342344752912631104413710),(1494,1040455773099507878),(1495,12416532649),(1496,127008760971335),(1497,101716235460750),(1498,1080977169931051089),(1499,1026923531391565992),(1500,87421577068602),(1501,9150566928848098377817),(1502,1135041812513841332),(1504,4243233078744013488178),(1505,139101174407328),(1507,133056342933615),(1508,138553901154415),(1515,837755298839748666),(1516,1026926830597660839),(1518,14429716639),(1519,14429937823),(1520,118209916428351),(1521,981897975645864011),(1528,869298094524948647),(1529,103916399698089),(1531,1121502421899878560),(1533,12550799505),(1534,133056478109862),(1535,127558852501670),(1536,1085466478122352670),(1538,9187577558973266985127),(1539,101167016583339),(1540,3948017612972643278879),(1541,1515689),(1544,1139547609419653289),(1545,1121530463741477031),(1546,9335174027362191507637),(1547,8892380099902818549937),(1548,1121528813870096557),(1550,13892976806),(1552,131957033476281),(1553,9298140884736309698590),(1554,1044952773643403353),(1555,563013732679901244),(1556,1121502422638133421),(1557,136902151127206),(1558,292188609947429303471884066854),(1560,623996742129952822724016193598),(1561,3948013104425213616154),(1562,1026924630970343592),(1563,4280162597888548397106),(1564,75264044959197960802336949),(1566,136349643120727),(1567,562982392370028573),(1568,562985691509030944),(1569,1089973376754548886),(1571,864740062561566745),(1572,1441947),(1573,8597218681173321253006),(1574,136904768397462),(1575,963826951549214791),(1576,136902151209129),(1577,136353804386393),(1578,119861331779735),(1579,1134975281925840971),(1580,7896134288640320413774),(1581,134702523916454),(1582,563016481593065532),(1583,563012083009683516),(1584,8597218685024632193230),(1585,117657945587801),(1586,517963990832963606),(1589,414381199336292426),(1590,4722929486155488034848),(1591,517972787932479526),(1592,4353827965996922167366),(1593,4464548966684519170080),(1594,9187568539678377894089),(1595,481939042305957930),(1596,4612122919273658318877),(1597,4612231017210325729309),(1598,7084252339176946802713),(1599,18112759891526742782501747786997104674),(1600,391858252256108566),(1601,4243188036150669828125),(1603,76473745650141829424029863),(1604,4612194984015663161404),(1606,139101174407344),(1607,9335079428126758240424),(1609,68727060930656),(1610,4612194984015327404061),(1611,842272647530389658),(1612,101716235313294),(1614,106115490029744),(1618,125356406571175),(1619,125356406603948),(1620,136904768495705),(1622,1859763),(1624,16175112368),(1625,9298194954321929101383),(1626,1035945575932321934),(1627,1892528),(1628,96767627280414),(1629,8523413690482456576143),(1630,9150670557827808231591),(1631,7895638857495125418006),(1633,10738720925),(1634,927820695659610193),(1635,87971601801366),(1636,15235195059),(1637,711654509138894875),(1638,1080983764786307162),(1641,977390531150807191),(1642,98967590600800),(1643,8596759261228663439377),(1644,1035926881885814886),(1645,70376663924798),(1646,134703060787329),(1647,10603733055),(1648,270248416590946333),(1649,106115489857681),(1650,132502560956561),(1652,10671595665),(1653,9298240007363049431182),(1654,6936696433977169379421),(1655,131955220668523),(1657,4612122903329330561041),(1658,123315045737123898500644930),(1659,837770697841623155),(1660,9150666051479267491982),(1662,13892976810),(1663,131950053400672),(1666,120410483581070),(1668,797205857883873312),(1670,1121530463808970936),(1671,797205857883873336),(1672,4722659249834733010976),(1673,562985691509096480),(1674,76171514199765414411894955),(1675,1085485170021507158),(1676,70376663924795),(1677,563014831989858363),(1678,4612194960923368349713),(1679,4058770143806306869327),(1680,41875712444610678027329801704964866080),(1681,95119165497486),(1683,11812552743),(1684,1121529912375124149),(1686,132504104640691),(1687,102815948218510),(1688,4169256928722756698144),(1690,10671595673),(1691,83570333442072),(1692,66498926925102680015872140),(1693,576525631073640507),(1696,9335137999114659856584),(1697,76473745672688417816322255),(1698,87421711761561),(1699,11342585998),(1700,1139547609419391129),(1701,1139543210835968173),(1702,896279553872953431),(1704,33249408052505077646352398),(1707,3948040130970779901981),(1708,117660630130774),(1711,1121528813870317752),(1712,53198971783200660266270860),(1713,6493974569610130817105),(1714,76171181577315914944479264),(1715,1139547609419653304),(1716,616563055862937743138854437000),(1717,584374197137547170308611612812),(1718,66196547657538609962229900),(1720,1117025762320244814),(1721,133605092663449),(1722,495439394216599566),(1723,7674566196924947480712),(1724,76171514087164425658630323),(1727,1121529912375025817),(1729,6973711525362110013470),(1730,1080977168656080974),(1731,4169401059855294529565),(1733,539769061058762446553242501160),(1734,1135026959979126877),(1735,9187573055923462537397),(1736,76471642491632745759178816),(1737,1121529913448792245),(1738,65893541236683935987531798),(1741,9335174030110903369933),(1742,1026919682966642856),(1743,869262905857409130),(1744,126451824091242),(1745,71334740848004539675189385),(1746,138554572284001),(1748,869297544030847121),(1749,8855301930079440609313),(1750,864774697848676383),(1751,711652310518341665),(1753,711654513232846881),(1754,1080962878159519856),(1755,9150512885652569923662),(1756,981883686357368922),(1757,9150422813660022513722),(1759,7895891089862395871265),(1760,810742502202146832),(1764,106114483200145),(1765,9298122867041077305433),(1767,9298280515572386455729),(1770,1035947775424913498),(1771,1135033564296872055),(1772,1117012568717582426),(1774,1117024663345487984),(1775,1089975026156241062),(1777,73147133381172415805235314),(1778,4612194978517702271008),(1779,1117019163908300858),(1781,1117025764601946224),(1782,8929151952371149709393),(1785,1080990362393010288),(1786,1090003066655006832),(1787,1089997567486255182),(1788,1040450275608486038),(1789,1089998117846769830),(1790,133056342974570),(1791,981886983817895994),(1792,4464621029226963394622),(1794,8412584596254762442905),(1797,623997044361407791257596919988),(1798,7121285486749087408281),(1799,963857189662777374),(1800,29319661214942590274838545),(1804,113810192195741),(1805,1080990368768385136),(1806,1035945572509343772),(1807,7896044216647773003834),(1811,8523422700980246143126),(1812,136347428667495),(1815,9150548933144977547322),(1816,8043618171438351753274),(1819,76171477310773165004947516),(1823,8929093430319905046642),(1825,7121271974300937879709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac5c081ff0aa9 0x45c58888af1696 0x1a0c3ec83a31022 0x11f422e80cd0b26) (w 0x1c9c38b86170e22 0x3362ef85d701e2 0xd8462f82d70e1d 0xe8440881171056)) (q (w 0x185c29a80cd0e42 0x1c5c388871f0e4e 0x177c2eb845d01e2 0xdac68488ec819b) (w 0xfc423d879f0e62 0x1232078c5d7019a 0x1fd43cf41ff8186 0x3c607885d708ba))) (q (q (w 0x3c416bc11717b9 0x2f8c4d686ea81e3 0xe3422e877f0f2e 0x117407887e885cb) (w 0xd861c68a1c81e3 0x27a45a585cb088d 0x175c416847c8753 0x3c617280f1088f)) (q (w 0xb963c78c090df5 0x11361c6899513e1 0x1ae2240c4810e5d 0x11322bac7390276) (w 0x175c07880cd05ae 0x164e1c6849e889b 0x19d6397829b0ce9 0x16bc0fd8d730181)))) (q (q (q (w 0x6444ca859316e6 0x26cc47685d7083e 0x11ec1b5830908ba 0x175c07880cd07e2) (w 0xdc43b440c1889a 0x19d4321859283f7 0xdc417287c686e3 0x265422680c103f6)) (q (w 0x33420f85d708ba 0x7cc47640c181e2 0x175c1f8847b06d6 0xe346d2849e83f7) (w 0x1e1c6800685cb 0x3321b8c4470181 0xb920fdc0c103f6 0x1ba172c41f08ba))) (q (q (w 0x2d2c3ae800903fa 0x49434486ab1b92 0x1b9417281170252 0x11ec1b9836b08fa) (w 0x209c3c442e587e2 0x7c40a7806a888f 0x190e1c689f0889b 0x19d61c689fd088d)) (q (w 0x49435c843f000d 0x117432186750de6 0x7ec6d282e5083e 0x175c07880c106e2) (w 0x292434140c1819a 0x1c3c3f1813d012a 0x117423e8717093e 0x1c3c30c80cd083e))))) (q (q (q (q (w 0x177c2eb80c10e4e 0x288438b40f1871a 0x1864066841f08ba 0x1b7c2eb87270e1e) (w 0xe342ef80f10182 0x2e041d4847c81e3 0x23b41a0819103f2 0x1f6c1f885d71366)) (q (w 0x20aa0fcc5df0e36 0x50c1d086150a6a 0x7e4390847d0e2e 0x1c7c2eb872708ba) (w 0x272c38b41f98bbe 0x23b410186830076 0x1c541a5871b0fb6 0x7e436f871f0a6a))) (q (q (w 0x177c066871101e2 0x1a0a0fdc38d0182 0x193c01c803b089a 0x11f423d871706e6) (w 0x7e436f81fb0e42 0x1c7c3ed834b01e2 0x30438d87150e22 0x177c2eb80cd07e2)) (q (w 0x33640587968183 0x281a078c38d1741 0x4dc34741f98b22 0x1ce205cc0b90d62) (w 0x1d620fdc72b0a6a 0x25da101c7870a6a 0xb961c6849f151e 0x228a1b8c7ff0efd)))) (q (q (q (w 0x14dc39b437386d6 0xe344d043a98e56 0x1cfc2d08736889b 0x33bc32d876088fb) (w 0x186613489c8893f 0x1f4a321c33f12f1 0x324c3cc46338c66 0x1d641d087888ceb)) (q (w 0x139e13884e68d13 0x1b6a223c4470f81 0x1b4646082990b42 0x1e5a38cce290f6d) (w 0x12dc36745758aea 0x1b3c08e86ea8fb3 0x1e5a3f4c5150e62 0x1b423fac75b0a6a))) (q (q (w 0xa6468846d184f6 0x1dfc3ec875a8fff 0x189439d47d98f2e 0x10bc39848018c42) (w 0x18743b3442f8172 0x1904319480b8eb6 0x190651e86e08c67 0x1d8c413c6150bd1)) (q (w 0x143c41348299b0a 0x20ae1c689cc904f 0x1a12417c38d1a41 0x23fa418c72b01e2) (w 0x185c3b4483d81a6 0xe843e048438eb6 0x13560be84d4909f 0xe141c1834b109d)))))) (q (q (q (q (q (w 0x19d43cf484f871a 0x21961388e0c90c7 0x21be6d28cff0f3d 0x3ca1fbc3f70c85) (w 0x4a40784875814a 0x1b1c4d8873881e3 0x228e0f088ca90ff 0x1a02457c3990359)) (q (w 0x1e62460c6c30262 0x1be2466c6d7026a 0x452467c79d0256 0x2b5a12bc10f04ae) (w 0x315412248d1831e 0x19fe33f88c091c3 0x23063b385350f89 0x238e3b485350f8d))) (q (q (w 0x11441c6837b0941 0xe34202437b871a 0x12861c684a2880b 0x1142251c38d0955) (w 0xe342054451871a 0x10361c6840c8817 0x114a204c38d0811 0xe342034453871a)) (q (w 0x12ae1c6881e880f 0xe0a1c0c38d0701 0xe341bf4383871a 0xdf61c6837c86ff) (w 0x28521c2c38d0709 0xe34458481f871a 0x20961c688249163 0x29f2476c38d133d)))) (q (q (q (w 0xe3463c48ef871a 0x23f61c68c7291f7 0x28b2200c38d0801 0xe3461848ff871a) (w 0x24161c68a969203 0x276a485c38d1395 0xe3448b490f871a 0x2861c680a0922f)) (q (w 0x16da047c38d011d 0xe3402345b7871a 0x14ee1c6853a808f 0x1f4205ec38d0179) (w 0x188430b87c91712 0x11461a48450871b 0xe1248ec26d15bd 0x8444be491f8696))) (q (q (w 0x238647085769243 0x24961a5846b06c1 0x226a394c46b0e51 0xd2c635492d8552) (w 0xe6442349318792 0x247648e84a49273 0x24ee30285fd0a8d 0x11c43c585d90fa1)) (q (w 0x9c07a494188ca 0x251e07d86d8928b 0x254621684310ca1 0x24ee2ea84d91275) (w 0xb7c4aec1d7196d 0x97462d85d092cb 0x25b62578bac92d7 0x8224b9cc410fa1))))) (q (q (q (q (w 0x25bc5db8977895e 0x25be0c0890d0492 0x30e24bcc0430729 0x7045be497f955a) (w 0x174412e82690326 0x64e20c841b07da 0x25c0cb891d02a9 0x2ab418681930132)) (q (w 0x13e427b85550f5a 0x8a430c41558aae 0x9744b585d10316 0x62c21f81968317) (w 0xdd4290806916fa 0x13e427b855502aa 0xd142ea41558aae 0x2df4034825d0316))) (q (q (w 0x351c0e881a3002a 0x26420c418b8082 0xebc4ae893a8327 0x1e6c1348d5f0f92) (w 0x24620cbc8e70d32 0x2d4c70241c192d6 0x47c39e86d91356 0x1e6c3d681170256)) (q (w 0x83413a434584d2 0x1c8a13ac15115de 0x2df45db8d4912e6 0x90c0eb81e703da) (w 0x1cf41348181196e 0x65c1a287ad04ea 0xffc47386f7083e 0x15120cbc6ff1256)))) (q (q (q (w 0x9d61d3881106c6 0x18fa1a2ca0b0ba9 0xd8e2ea85d109ee 0x1f442cb81a716f9) (w 0x94415185d10c5e 0xb8416f824b049a 0x18242fe87090f56 0xe6c2308810834f)) (q (w 0x197c0d384348547 0x1d443d582ff0ca2 0x23720d3c5ad083e 0x16646308b7d03d2) (w 0x16543e88c410e46 0x69c1ad8363061a 0x357c2ea85d109ee 0x17f43d682e10496))) (q (q (w 0x4ac3bc841f0c12 0x69e0cb86f70f36 0x16c10389c902a5 0x6fc36c8555187e) (w 0x1c8c5be893d033e 0x1f4471f823305ea 0x98c514889b03e6 0x107c0d3873d1712)) (q (w 0x69e0cb87790dee 0x91c13087e10e79 0x10cc2da86bd012e 0x69c58587cf0302) (w 0x1de437b879b0bfa 0x15120cbc609032e 0x934128827518fe 0x69e09588cb1076))))))) (q (q (q (q (q (q (w 0x62a130c86b16f9 0xe641d7869916f6 0x1e6c2fe86050a8e 0x62e39e8a6309b2) (w 0x239c0c084f30381 0x98c3d6818b0383 0x45c412418b8e7a 0x32dc5bd820d15de)) (q (w 0x83639e879b0f5a 0x8cc55184a316f5 0x10fc35e879b0e7a 0x9d620f820d11ce) (w 0x173c13a82611645 0x834473843b09fa 0x1cf41318539083e 0xabc0b48b7c84c3))) (q (q (w 0x2374630427590d6 0x2dfc13a8e0b177a 0x9d65318a2904c6 0x9d613a8b7f196d) (w 0x8cc55181d70315 0x1cf4514853904ea 0x1cf413187ad0382 0xa1c3ef81528317)) (q (w 0x90c05582ad0132 0x5a462888e7048e 0x8340bd81eb17ee 0x98c0c5841f04c2) (w 0x1c39e418b8e7a 0x62e0c581c18bfa 0x552106c4631811 0x2ab404c81530776)))) (q (q (q (w 0x34b451482451392 0x6d45be82330576 0x239c17a87ad0396 0x171471f8ddf196e) (w 0x62c3e481f31546 0x55639e81c104c6 0x272404c852502a5 0xbd415d8d2d048a)) (q (w 0xe64408426183e6 0x1b642aa894104eb 0x9845be819f037e 0xbd4473811702aa) (w 0x98c2e28aa3196e 0x62c3e481f30382 0x5563cd85fd0e7a 0x62e5ce80991885))) (q (q (w 0x23740e0c5e107c1 0x32dc4738245042a 0x1b641fd80f484c3 0x107c22e89410ba2) (w 0x37b40ac84a11022 0x2e0c292804f0022 0x1bdc0958261012e 0xb4c3cd85fd0316)) (q (w 0x74465b88e702aa 0xd7457081968317 0x12844088313085a 0x25c35e890b0706) (w 0x17f438487510f56 0x1eec0aa879b0c0a 0x107c329419791ce 0x65c12282290ba2))))) (q (q (q (q (w 0x1a645b98ded0eca 0x12c292804f0dee 0x554169879b0bfa 0x74401c817b196e) (w 0x164a0c5c18b042e 0xdcc07d86d91282 0x89c2e8841f155a 0x17f43d682250452)) (q (w 0x9863cd81550256 0x116c2f1851d159d 0x1eb4556841106e6 0x1e6c0aa812b0bfa) (w 0xdcc4a08946850f 0x1f44186829b0bda 0x8cc2cb82350b32 0x17542e884f70af2))) (q (q (w 0x239c2fe87ad050e 0x1e6c0aa8723196e 0x1b644a08074850f 0x1f44186837301f6) (w 0x8cc2cb82350b32 0x107c2ea85d109ee 0x4ac1308245050e 0x8c39186310dee)) (q (w 0x1eb40d28015003e 0x239c0aa879b0bfa 0x1d60c581cb196e 0x62c03a81a316f9) (w 0x128203ac27f02f6 0x7844518055013e 0x10402786991bda 0x5543cd85fd0072)))) (q (q (q (w 0x23bc2618a7e80ab 0x2b9c26e409f8c0a 0x17f4408809f12a2 0x175204fc3a1085a) (w 0x107c04f876514c2 0x1e6c38487510f56 0x8c3e487bb02aa 0x2c3c24d409f842e)) (q (w 0x68c5be809f0bfa 0x7440d287230f86 0x1f2402a827f02f6 0x1e6c0aa82d30b5e) (w 0x26437b80970d7a 0x62e65b807511ce 0x62c3b283a11455 0x1c8c3e18b7d013e))) (q (q (w 0x5ec0e881a50346 0xb4c2d7805504fe 0x25c35e879b02aa 0x32dc47380990dee) (w 0x301204fc0750f92 0x8d610a818b8452 0x27c122824700ea 0x239a130c8db196e)) (q (w 0x98402782350382 0x91c65b824500ea 0x39436c4075813e 0x2064318872301a2) (w 0x91c48681c911ce 0x27e0eb81550f36 0x13b410280630221 0x20dc5018bad12c2)))))) (q (q (q (q (q (w 0x12bc0d9801f0046 0x239c0c0804b03aa 0x554169809f0132 0x18c6b4409f80ea) (w 0x81445c87eb00c2 0x89c543809b1a1a 0x85425789550452 0x6cc0d2802310a2)) (q (w 0x1eb40c088b50486 0x55404f807505a6 0x104c2e84061809e 0x8c10a83970452) (w 0x13c12181d5034a 0x6ec02f82048383 0xd1202fc0250726 0xd5c1a98c75155a))) (q (q (w 0x55416987ad00be 0x7140bd88e7009e 0x31d44bf405f80ea 0x6ee3d6835706a6) (w 0x312c11ac4130ba9 0x2df40dd8393072e 0x7140bd804f03d2 0x1d403088e70382)) (q (w 0xe5c53082348377 0x5ec0dd805f0042 0x13c03088e70382 0x239c0c0896c80bf) (w 0x357c20988b280c3 0x104c4b541bb89da 0x69410a84af09ae 0x6ec3e48055116a)))) (q (q (q (w 0x1bdc09581810486 0x25c35e879b02aa 0x15604f805f00c2 0x69a0ddc3a10fe5) (w 0xe840dd842d0862 0x17f438487510f56 0x1bdc03a81d70c0a 0x1af43b2879b02aa)) (q (w 0x27c02f8061012e 0xec10b819680c3 0x7bc34c8ded16fa 0x1843e481f503d2) (w 0x1d402f876500aa 0x55404f86f70256 0x11e407e40558f36 0x310446187d1005a))) (q (q (w 0x18242fe87ad05be 0x2ab40ac872302aa 0x89c27b85d1087e 0x2edc6268229044a) (w 0x1eb40fa81e916fa 0x1bdc09581d705a6 0x9143cd8155013e 0x239c03a824702f6)) (q (w 0x91a02fc055121a 0x154122890d0316 0x176c4db406180be 0x91c0308245042a) (w 0x15602a890d00be 0x106202fc3a10705 0x275c27e40618b96 0x6b406286d880eb))))) (q (q (q (q (w 0x1040088ded02b2 0x554169879b0bfa 0x1bdc02a826904ba 0x17f449181d0813f) (w 0x1af409d824b0c12 0x5543cd805504d2 0x64025809e8317 0x17643c5818b009e)) (q (w 0x99c12e8b7d0346 0x92c304827d00aa 0x1e6c02a82690d7a 0x182447c409f82aa) (w 0x62e0aa879b0276 0x65e1d78b410f91 0x1e6c0cb8d230d31 0x99c12e8b7d0346))) (q (q (w 0x6e407d419780aa 0x8f41e781cd0106 0xac0d1841b082e 0xc0c54f41a781b2) (w 0x941ab81a7064a 0x1174231878b01b2 0x1eb42508811083e 0x5543cd813b0bfa)) (q (w 0x239c0c586d90056 0x27c3e881a3116a 0x2df412582690d7a 0x65c02a826704ba) (w 0x1b6414980c48057 0x18242fe88f905ba 0x5543cd86bd0276 0x64008804b02b2)))) (q (q (q (w 0x92c169802b0082 0x55402a826904ba 0xa015c09f0fa2 0x63c0b440038112) (w 0x16bc59c86bc80ab 0x243437180970dee 0x554169879b0bfa 0x73c0eb87cf13be)) (q (w 0x2260158b0b0302 0x25c37b85af1195 0xb4c3cd85fd0132 0x4f4170409f82aa) (w 0x88c5be81e70d32 0x92c04f8249031e 0x17f40e781d70112 0x277c0aa879b0c12))) (q (q (w 0x2260158b0b0302 0x2c2c0c08977048d 0x684552409f8056 0x88c044809f16fa) (w 0x2c2c0c082470492 0x75c59c40898056 0x9fc37b86bd0b5e 0x6040448099012e)) (q (w 0xac58589df0f9e 0x554169879b0bfa 0x97462d8d0c8057 0x27e04986bc8113) (w 0x662062c51f16a1 0x5560bf84f104ca 0x26a20c5c595140d 0x43a0cbca27037a)))))))) (q (q (q (q (q (q (q (w 0x1de20ccc0d30282 0x61415041a79bf2 0x6ee0158cda835b 0x1bdc36c8ce90d31) (w 0x7060958135027a 0x33a434c8139013d 0x44400f899a813f 0x1b640998699007e)) (q (w 0x70439e8117013e 0x19405682f4813f 0x98634c873d16f6 0x1941fc81fd16f9) (w 0x19605180a500f2 0x1af4013801904c1 0x9ac5be40a58d32 0x9ae527876484c3))) (q (q (w 0x1b62130c27104c1 0x98417a40a5814a 0x1b640f8802f04fb 0x2df40fe8d60850f) (w 0x19407982bf0576 0x2c52032c6d9050e 0x15c0fe8b7d00f2 0x21d41fc405784fa)) (q (w 0x19402b802f057e 0x1af434c86d9014a 0x1bdc0928129023e 0x70439e8117013e) (w 0x1f241d9826a80af 0x21419d88c9061a 0x2439180bf00de 0x1e45be81fd10ca)))) (q (q (q (w 0x98401587ad00f6 0x246f140659476 0x98403280b701e6 0xbb45be40659476) (w 0x98403c80ef013f 0x1747218b7c814b 0x19405280b70012 0x1a6436c8a3b04c2)) (q (w 0x43c37b8129023e 0x15c0e0873d022e 0x245a58b7c80bb 0x27a032c261016e) (w 0x98403280eb00f2 0x47c34c86d91b92 0x70439e81170252 0x1bda032c05d00ae))) (q (q (w 0x45c02e8065198e 0xfc089405d80ae 0x49409c86f70d32 0x45c02b805d0d7a) (w 0x176531800680af 0x35da032c04b1681 0x15c3cd409f8086 0x29612d8b7c80af)) (q (w 0x6ea05bc343001d 0xe343e740eb810a 0x34c11040ef8c3a 0x40c2db41c18186) (w 0x40e304840d06f2 0x16da110c3151901 0x21c22481150186 0xe41c242618dc2))))) (q (q (q (q (w 0x40c1bc860d04c2 0x88418a834b0892 0x88621385928207 0x178439742618d4e) (w 0x9f60208d2e84d7 0x254a143c0870819 0xafe39782a1810a 0x9aa176c3a50705)) (q (w 0x1a141d283810696 0x73c0ea81ed0072 0x287c395817b0c1a 0x1c3c0d286590e76) (w 0x3642135c739010a 0x1c3c32087410566 0x28f436342b3810a 0x21438786e101ae))) (q (q (w 0x244415986c685ff 0x8fc148893d1726 0x21438781a503aa 0x75c0f48b9a8567) (w 0xa4411f81cf0687 0x1b1c4888b93056a 0xacc0208685147a 0x17843a0872f05fe)) (q (w 0x69413586e10bb6 0x2e4a159c0850e1e 0x1c3c48880d70cf6 0x2145cb42ff810a) (w 0xace1598738868b 0x2f041e183c91639 0xf8439787390e5a 0x1cdc12282070bc2)))) (q (q (q (w 0xde439e82b3121a 0x1c3c2ef80850e1e 0xf2408142b3810a 0x8cc24143758e5a) (w 0x167439f838d980a 0xa4c3a0873d0e76 0xb440108290874f 0x214387873b074e)) (q (w 0x23c39f43a78e82 0x312c20987310baa 0x8417589bf072e 0x13c45a826b0c06) (w 0x1cac042870f034a 0xdc01243f98566 0x7a41fc84510726 0x31c23583a70a4a))) (q (q (w 0x1ce42ef85e10e5e 0xd1417f87410d8e 0x75c0ea88b5047e 0x1c3c0d288dd009e) (w 0x1cac13586e1010a 0x15ec61b40378566 0x1ce43a089b70e7e 0x81c5db8b410bb6)) (q (w 0x1cd42ef873d048a 0xdc486873704d6 0x694395804f03aa 0xde15980850e1e) (w 0x231c39781030e71 0x40e042870f0bc2 0x178439783e106e9 0x1c3c39a896f0e6e)))))) (q (q (q (q (q (w 0x2a4027872b010a 0x2a639c873d006e 0x1cdc1f081030e59 0x1ce41a1827f0302) (w 0x2e4c2ed87410bc2 0x177c054825d04ce 0x13c020872b0d0a 0x2a6042870f006e)) (q (w 0x8451e82d10e55 0x2d0449e873b0522 0x1b1c0e881d70dc2 0x8e41a2874105fe) (w 0xdc0548bb303aa 0x40e042870f034a 0x97439f808f0e61 0x1cd4397810302ee))) (q (q (w 0x2a45d988b50c06 0x21438781a5006e 0x1ce4042870f0bc2 0x1b1c51e872a8153) (w 0x1d0437082ff009e 0xdc054823b068a 0x2ebc0ea85e10e5e 0x2a411e80850e1e)) (q (w 0x1c3c0d28739006e 0x66c4da4037810a 0x40e0428ba48153 0xdc0498c470d4d) (w 0x9ac2f08d9484d7 0x1cf4042870f010e 0x60426b41038206 0xdc44a811484d7)))) (q (q (q (w 0x1c3c06d83790206 0x1c3a159c037010a 0xafc01b80850382 0x1a1470886a68383) (w 0x21438781991a8a 0x1cc408781170e56 0x9820ccc0370206 0x180c081810f022e)) (q (w 0xafc3638465006e 0x51441842618e62 0x664363846504c2 0xacc0e0810f022e) (w 0x1cc415f8103006e 0x177c39e41038c06 0x40e042870f0206 0x1cb20ccc0630781))) (q (q (w 0x70601b81030132 0xa8439784631061 0x454048803f06f2 0x3fc3018741020e) (w 0x40c3968bdd022e 0x1cc4042870f006e 0x1f9201bc3450382 0x2b7439e409188ba)) (q (w 0x41e1a584528207 0x33520e0c66b0a35 0x7a4130cb930c4a 0x174427c8cdd0543) (w 0x337413042b38baa 0x1ce215fc51f0b9a 0x982081c7370206 0xacc0c782d184ba))))) (q (q (q (q (w 0x3502159c1e9115a 0xacc2ab855509ee 0x212c456833f1252 0x1e6431187308567) (w 0xace15982ff9002 0x73a1a1c38b03a1 0x6d41a1841b047a 0x8ac13080c50372)) (q (w 0x22b42ca85d11332 0xd0e42582b305fe 0xfac2fd851f05a1 0x22b42ca85d11332) (w 0x40a1a2c84b05fe 0x1e6a081c5ff0bfa 0x18943ca879715ba 0xd1420b830f0206))) (q (q (w 0x173426c85d70686 0xbfc45685950316 0x212c2ff85fd0566 0x201400e81828207) (w 0xf6a159c7930826 0x2bac0c1841d06a2 0x17fc2fe879b0952 0x13645568af30f2a)) (q (w 0xacc3c989290aa2 0x212c2eb843705fe 0x208a159c6250f2e 0x1cf425484c5061e) (w 0x13642ff85fd0bae 0x212c57987370aa2 0x2ab417f84371252 0x40c15987390e6a)))) (q (q (q (w 0x5bc0b982608567 0x1474159434382ea 0xd0c17f884b155a 0x176c42541038206) (w 0x40e08188ac8567 0x153c49485950b99 0x126c17f884b0686 0x19bc3674345915a)) (q (w 0x1cf21a8c6250f36 0x32d21bac6c70cde 0x189439b43a7809e 0x6d42fd43f98f2a) (w 0x62c1d343fb8a3e 0x212c17f8cb11252 0x126c1a288ad0206 0x9dc1378176868b))) (q (q (w 0x1e5c3128738883b 0x12a469384c6886b 0x11462ff85fd0f36 0x189436381190d4d) (w 0x128e422826908a2 0x1cc439e8c830d8d 0x127443b84a28987 0x175c2e8822b04c2)) (q (w 0xd142a984d909f2 0x21340818d590732 0x165442d818b07f2 0xed442583b1061a) (w 0x278421a88ad0686 0xed41d8830d0b2a 0xd1642588ad0686 0x212422e847906a1))))))) (q (q (q (q (q (q (w 0x278415985d70bf6 0x212c1d8830d0b2a 0x11e41ba8343076a 0x175c2fd884908ba) (w 0x35641a289e10566 0xc342ca884d0206 0x22b41a183b50762 0x13e457b43459096)) (q (w 0x155c27b8a4c86a3 0x8ac13043759352 0x2932062c84b018a 0x1732251c4f709da) (w 0xafc2a844dd99ba 0xd4442581030946 0x175215fc8ad068a 0x165c15044a38a96))) (q (q (w 0x128c2a884f90ba2 0x212c1a28375057e 0xafe17f88ad0206 0x1cf21a2c3510ba9) (w 0x921a8c79b0c4a 0xd5c4df849b009e 0x212c2ec82be8947 0x13ce2ec884a857f)) (q (w 0x2ff228dcb19057d 0xdd427685d70392 0x146c45689ef0726 0x133a1bac84b0206) (w 0x212a2cec4ed1556 0x2c5c1a845b58bae 0x107c2ce830f0b6a 0x13cc42681031ab2)))) (q (q (q (w 0x11422cec2bf1096 0x1364228c4c30c4a 0xacc0dc88490aa6 0x147c1fd85fb093a) (w 0x40c6ac851b1096 0xafc1f984f3109a 0x19c21fdc3f9086a 0xe9c2284005800a)) (q (w 0x17ec15982c51092 0x13e42a4854f04c2 0x356442585cf09b2 0xb42159c3f9086a) (w 0x21341fd82b304ce 0x24a41f987db09e6 0xafc1a183750b3a 0x212c2eb88ad0206))) (q (q (w 0x40c52542b385fe 0x1b1a168c51b0566 0x21140ac811901ea 0x5da08cc6a70e62) (w 0x24fc6258065157e 0x8c00b82eb0232 0x200c1c483f50882 0x212c17f82d10732)) (q (w 0x13cc39781030e5a 0x146c15f82b306ce 0x1208cc8ad0e6a 0x319458b821b0116) (w 0x175c1a884a90792 0x200c1ef84410d62 0x107c42585e50bfa 0x40c6ac88ad0c3e))))) (q (q (q (q (w 0x1d241fc84f3109a 0x1e5c15f82b30e06 0x292c08c86250686 0x16159851b0206) (w 0x14456859d05fd 0x141dc82fe800b 0xc3c58b8d588117 0x22c28e8a33155a)) (q (w 0x213415f841f0686 0x212c2eb83510bb2 0x1552081c2ff115a 0x22c002810303ea) (w 0x18943ad400585fe 0x1312045c0050e56 0x40e25485ff0bfa 0x17f41e5820b0acd))) (q (q (w 0x7060ce81c08233 0x17942ff8119136a 0x40c17b831702ba 0x14e442585ff0bfa) (w 0x1414254808b05fe 0xd6c28e855109b2 0x12a44fa8d59155a 0xbfc20f884b0bfe)) (q (w 0x22c1a588ad0686 0x86e2eb83508207 0x40e425884d0206 0x40a159c6250d8d) (w 0xfe442584350bb2 0x40c2ed88488207 0x2aac55841039096 0x13b4513851d155a)))) (q (q (q (w 0x22b4002884b0206 0x347a081c34305fe 0xfe215fc4a90bfe 0x22c20f89f50bce) (w 0x176442684371ab2 0x23242eb8351000a 0x22b41a182ff0206 0x16d425742d19096)) (q (w 0x305415042d185a2 0x212c27688351406 0x9821adc2ff115a 0x153c0f481ef182a) (w 0xd9e17f88ad1096 0x17fc0e880390701 0x21341a580a906eb 0xd9c21a85d90952))) (q (q (w 0xd44257835b07f2 0xb441df85d706da 0x40c1cc87db0676 0x212c2ff83430116) (w 0x17fc5cf40a9800a 0x40c0cd83748207 0x6a414241038696 0xec1c041a98362)) (q (w 0xcee2f885cc85a3 0xd6e2ff831506f9 0xdd65038c610b99 0x212c2ed8193035d) (w 0x64e1e483c30152 0x64c10dc21b1095 0x64c2ec884c8327 0x2a42dc41939096)))))) (q (q (q (q (q (w 0x154a1bec84b115a 0xe262a8836786ce 0x35621bec2ff06fa 0x3141cc86790e66) (w 0xc1c2ca83630bf6 0x2a4002843507b6 0x13dc279884d0686 0xdf427683f909f2)) (q (w 0x212c45685d705fe 0xfac2eb83da818b 0x316279884b018a 0xfe42da8a5506a1) (w 0x22b417f85ff09da 0xd421bec4350696 0x22b405488a5057e 0xc7c1ea42bf9096))) (q (q (w 0xfe40c584cf061a 0xdf445284af057e 0x314286851d086a 0x22b417f80a91096) (w 0x316279884d0686 0xa8215fc5f1140d 0x165c27685d5031e 0x22b415f8835140e)) (q (w 0xa8617f80a91096 0x136463084b51ab1 0x12a405480050aa2 0x86c15083f9086a) (w 0x356215fc2ff018a 0x2a40028c610cf2 0xe6417f836707f2 0xa8421a884d057e)))) (q (q (q (w 0xd2c04884f3018a 0x13cc4268193086a 0x143432384348123 0x86c15083f90122) (w 0x2462ff84f3109a 0x1a12062c4ed1409 0xd6a0c9c68f0c4a 0x62c1fc84350696)) (q (w 0xd4210dc3991192 0x136421a85d712be 0x212c4d4855707f2 0x7d410d88ad05fe) (w 0x2114426803b0326 0xbfc054884b0686 0xd4210dc8ad0122 0xfe421a83d10206))) (q (q (w 0x23242ca818b06ea 0x2a4002884b0732 0xbfc0fa88ad0686 0x1554286837c800b) (w 0x7d400282ff0aae 0x21346ac803b0326 0x86c04882ff108a 0x10d2002c84b0bb2)) (q (w 0x40e1c2884d0696 0x13cc00285ff062a 0x229425789fe8327 0x64c1fc421b89f2) (w 0xbfc456821b1ab2 0x40a0c9c84b0152 0x26642ca8a71061e 0x13cc00285ff0326))))) (q (q (q (q (w 0x2a417f84f9114a 0x1972081c84b115a 0x64e28f849d0b2a 0xe22150c0a909b9) (w 0x212c15082610a3e 0x40e08188ad05fe 0x142c53f815d0381 0x12a418b81190a0a)) (q (w 0xd446ba848d092a 0x21241a585b5019e 0x17fc2fe85db086a 0x1429c884b0bca) (w 0x13cc4268091108a 0xbfc27683f909b2 0xacc46c4005915a 0x40a08cc84d018e))) (q (q (w 0x2a42e64005800a 0x123421a40a9915a 0x2a427b84790232 0xd0c45682ff1096) (w 0x13cc4268091108a 0x142f9800508ba 0x33c22940059096 0x16002808a8123)) (q (w 0x1d7428f81e91069 0x22e50385970436 0x22c494819702ed 0x62c10d84bf0b2e) (w 0xcec2a8408b940e 0x142428f81768153 0x5da081c0a909f2 0x7a405484f90a12)))) (q (q (q (w 0x2a656181030aaa 0x40e391848b0e29 0xda08cc04d1a09 0x2154370415d99be) (w 0xe6400282dd000a 0x57405483b916e6 0x2dcc13a41c18526 0x24a210dc0050772)) (q (w 0x92c10d87931ace 0x1b3a0e0c0a90382 0x143988717126a 0x174412588110437) (w 0x5cc49485950bb6 0xee45b98399000a 0x204466a426182ba 0x2dcc1cc800504c2))) (q (q (w 0x16542f542618772 0xcfc1da892908f2 0x70605481c104c2 0x9860b78c111251) (w 0x702150c00519b5 0x70656180a904c2 0x229a130c4bf1a85 0xb742bf42b3800a)) (q (w 0xacc16380050436 0x2dcc56385d90bb6 0x92c149815d0772 0x9842f585d10456) (w 0x70605481c108ba 0x44a10dc5330f2d 0x5dc11e849d02b6 0xed41dc805103a6))))))))) (q (q (q (q (q (q (q (q (w 0x153c4f08ac7067e 0x1744134825d0b9a 0x2a605481c104c2 0x4b42ed87ff0e21) (w 0x9a424e86ab0d92 0x17342e884f70496 0x2b1c561875d0a3e 0x1c441958d1884c3)) (q (w 0x9842c68df70bb6 0x22c054872b000a 0x98612a86aa8117 0xace5028333099d) (w 0xafe002815d19b5 0x6ba17fc8e719b5 0x4bc3b6433b89be 0x9c636582710d5a))) (q (q (w 0xd0e39681350ed9 0x1db40958ce90dcd 0x1ab40f8833a86a3 0x45c2b286cb025e) (w 0x7c44c2433b8eda 0xab4138435b822e 0x21e40fe82f305ea 0x45c19d8da906b6)) (q (w 0x1b2a19dc34304e3 0x9c4396833b06a2 0x1b9c08b8b6a84e3 0x1a2c09986cb0252) (w 0x351219dc2710eda 0x4a4373833b0032 0x36fc34581330d96 0x20aa094c2710eda)))) (q (q (q (w 0x155a099c34b0a6a 0xeec037427189e2 0x8ac593433b8062 0xd461d788108687) (w 0x309a1adc26d1b25 0xe2c26943678af2 0x357a1bac1d30aae 0x21821becd0d1646)) (q (w 0xac40bb43858a6a 0x108c3284389856a 0x1425043d58842 0xd86232836087bf) (w 0xe021fcc53719b5 0x35421fdc34b0a6a 0xd2c1684421861e 0x1f043b18bb5093e))) (q (q (w 0x162c66d44358d2e 0x36d411582448883 0x11460bd87a9176e 0x57408e8a5f0489) (w 0x1f3414480db0dea 0x1b5c155873b0bb6 0x110208ec451056a 0x198c3c442899bea)) (q (w 0x1ddc01c85e10ec6 0x5745ef8115112e 0x4742ef87c10512 0x1ee422882ab000a) (w 0x2b540ae411d8302 0x68414882391126 0x4540ae4289823a 0x91414882590396))))) (q (q (q (q (w 0x1ea41448bb71b6a 0x2402144c11d02f6 0x2edc6da824504ba 0x26dc2c244518f52) (w 0x68414882070472 0x177c2c5828908a2 0x4740c085db02f6 0x141318632823b)) (q (w 0x207a220c4410513 0x7440f2873b0b16 0x6040d085df1bea 0x4742ed87cd0032) (w 0x37d4220824488a3 0x1ea42288bb70bbe 0x11062ed817b0302 0x912228c2630d45))) (q (q (w 0x177c2288007136e 0x36c220860302ba 0x6042ed87cd023a 0x36d2220c247023b) (w 0x8ac0e78baf0372 0x1256131800688a3 0x1a5c39d812705c1 0x73c02081d7111e)) (q (w 0x1bd412587a903aa 0x1104124820f1126 0xa2208ec11d034a 0x476220811d0bb6) (w 0x180c449849502b9 0x9fa08ec441023a 0x47411e8db5031e 0x7540208204824f)))) (q (q (q (w 0x9640b681a504fe 0x49e08e823d024e 0x1ea422184510385 0x5c408e823b047a) (w 0xafa093c1270342 0x36c15f41c3911e 0x22d411f858b0522 0x23fa144c11d03aa)) (q (w 0x13c025876302ba 0xafa144c7c10512 0x31ec36b4441973a 0x11040dc8db50562) (w 0x90c0c0817b0b16 0x1e2414482930516 0x18cc05087c91bd6 0x176c2ef85e10f9a))) (q (q (w 0x2860d287cb024e 0x8fc14885db0719 0x177c0508127023a 0x69402588b501b6) (w 0xe360d2804b03aa 0x1106564899709a9 0x37d42c581c3039d 0x247a0e1c1a50f52)) (q (w 0xc3c3c48763093e 0x135c2f08039009e 0x1f0425781c3116a 0x83c54a838d034a) (w 0x1f020e1c1270486 0x177c3b18df511fe 0x140e18181009e 0x110e46d838d02ba)))))) (q (q (q (q (q (w 0x36d44888b370dad 0xa4c22181d70372 0x70c0bd86f5034a 0xe340ae873b000a) (w 0x177c6fa82888887 0x6040d280050886 0xc3c5a142898386 0x28f426587630887)) (q (w 0x162c01087890952 0x37d42f086d70f82 0x164448882910f92 0x304c3e68db50552) (w 0x1ee414485db15aa 0x5e411f818102f6 0x6941c686f50386 0x28608e81270142))) (q (q (w 0x47612c8c050d45 0x49e3e3846b0da9 0x1cc20e1c5a319b5 0x26443842899b5a) (w 0x5ac28f88de871b 0x2bbc6e782f488a3 0x7c625449584c6 0x24da25ac051137e)) (q (w 0x14425a8631074e 0x169401544b582da 0x5b41a084fc897f 0x336a261ce0b0b9e) (w 0x96c6dc44c58c56 0x177447044cf84ca 0x336c25f879489ab 0xa2e14582ee89bb)))) (q (q (q (w 0x23ac1078ad502ed 0x144c14544df8476 0x84c26f823b0bb6 0x137e25f8cda8517) (w 0xbfa279c23f04fd 0x22245de830313da 0x83c13f81910ba6 0xa2c0ae80050476)) (q (w 0x69432c87fb0096 0x1426109823f009e 0x1424591886d09e5 0x110411d820f0426) (w 0x2ed46624441809e 0x2ffc24f84d90a8e 0x32dc1be81d70142 0xdf60208005009e))) (q (q (w 0x13f418183411af1 0x13ce10782130c1e 0x7a459245098476 0x11041be8509039e) (w 0x8fc11d820f0426 0x73a145c28b034a 0xdf6107865916c6 0x1ac437581230511)) (q (w 0x234c3ca41238b5e 0xf641f485d08513 0x109c33e4441977a 0x142e2d3802a8a13) (w 0x336a17fc00505fd 0x6941be450b8a16 0x2ab4559809a8a27 0x8ec47585128a37))))) (q (q (q (q (w 0x1344624565847e 0x69402581d48b0b 0x16566fb8cda8b1b 0x13ca2cec3ed07b5) (w 0xa2c45a81cd0322 0x8ec10782130c1e 0x8ee0d28565047e 0x1e143788d570da5)) (q (w 0x1742145c4bf1bfa 0x1e52279cb070b3a 0x1e62145c4bf0516 0x12522b2cbb5198a) (w 0x104c19344958bb6 0x16d62ed823a8b5f 0x16de13384f90c1d 0x2dbc145c28b19b5))) (q (q (w 0x91c27089b68b73 0x84c0bb82670b6e 0x336a109c5b5041e 0x234448c44e18656) (w 0x1f6438b45b7830e 0x2e2442145eb91e6 0x118c20045ed9016 0x17ce70f85928be3)) (q (w 0x2b4230fc25d1b1d 0x974108859111c2 0x18fe0c08bac8c67 0x182430285f10f29) (w 0x16a437885a90bfa 0x190670f84a08bfb 0x8fc148893d0409 0x36c0d28585127e)))) (q (q (q (w 0x191e028889311ba 0x176c30780bd19a9 0x24dc11e815b1222 0x7a449f88b50bbe) (w 0x6942c28647107e 0x26430180db173a 0x191e07480510126 0x173c5b483f31009)) (q (w 0x8f405e85d507e7 0x8c0ea88b5126e 0x14404c86030042 0x18243f789828cb3) (w 0x1c5c0d78e1f0cb2 0x26404986470e36 0x191e0748085010e 0x3444df8dff04e9))) (q (q (w 0x180c042871701ba 0x1440898117112e 0x9d607486471126 0x191e626890d0969) (w 0x14425a83f300b9 0xfce003826311d6 0x25ac04487dd0669 0x22d40c080230936)) (q (w 0x191c04c809307e6 0x1c13188eb094a 0x144301827511ca 0x22d4175427581d2) (w 0x18c0e94647803e 0x196645a81810936 0x175462980bd197d 0x8f45a4830f16d2))))))) (q (q (q (q (q (q (w 0x21dc0ea893700c6 0x20fc32c86290046 0x21c04c80930c8e 0x26fa32cc0510c06) (w 0x44c32fcc4900c6 0x14413a8659112e 0x224c074427581d2 0x196604282750e22)) (q (w 0x12c04288c50e21 0x1d9a331c27501d2 0x319420f84290ba2 0x24f43ac875d0466) (w 0x8fc11e82910bc2 0x177c3b2866302f6 0x1aac02580db034a 0x1d5c32c80870126))) (q (q (w 0x3a413a871117be 0x11ac41440e9810a 0x15e43ac80d70d92 0xaa408e85e10522) (w 0x6040bd8ad50eba 0x5742ed81c70ed2 0x23c208ec0e901fe 0x24da13ac0ab19a6)) (q (w 0x9d402e845718ea 0x1c0c081c903e2 0x1c60985990cb3 0x177c2f082f105de) (w 0x71c30181750552 0x198e0ae85db047a 0x177c00381810905 0x71c30186630bb6)))) (q (q (q (w 0x47407480ff02ba 0xa3408ec23f047a 0x57411e811d17e2 0x1a08ec0e901fe) (w 0x3fc0ae86031856 0x16d4003428d81d2 0x3a407f815d0c06 0x198c08e828c8cc7)) (q (w 0x45c4128716823b 0x25ac3418aef083e 0x307444781f107c6 0x1c440e387210e36) (w 0x180c003811d010a 0xa3607480ff02ba 0x21438d83570cb1 0x2bbc2cc85910b2e))) (q (q (w 0x304c1198aa3038a 0x57400381c704c6 0x2a8c0e483930c06 0x71c1318c130466) (w 0x198e301815d000e 0x115c478841316d1 0x7240f886630312 0x16442cc82331546)) (q (w 0x604042871b0b2e 0x180c00382631826 0x240a0c4c15d038e 0x382c2ee871f1c62) (w 0x2e04435819f0e4e 0x5ec60985790312 0x1c131828d0302 0x21438881c70e42))))) (q (q (q (q (w 0x3fc301815d023a 0x8a4241411d81d2 0x246c4868247048a 0x176c2ef800704c6) (w 0x2b540bd8bb68313 0x622146c247048a 0x3fc0ae811d038e 0x382a0c4c60301d2)) (q (w 0x5ec2b68b8110d6 0x243412382450452 0x62400382631236 0x3fc0ae81c7023a) (w 0x3a6042860301d2 0x25f4435856d136d 0x246c486817b0452 0x98c2d68247048a))) (q (q (w 0x30fc372411d800e 0x81c11f81cd0212 0x30ac1b38c128313 0xa4c0da87610312) (w 0xbd417787690d92 0x98c0f2886b033e 0x1d8c388811d000e 0x71e0748cda8313)) (q (w 0x1d7c3ae8591097e 0x6040bd8c130fae 0x6243b1800704c6 0xd9e23f84fc839b) (w 0x8a44cb85cf0682 0x7ac447892112d6 0x30ac13188eb0b5a 0x17743ac4483800e)))) (q (q (q (w 0x1b943ad8bb50912 0x1da4165814f0286 0xf8c6ef85d7022e 0x73424182f505de) (w 0x47400382630312 0x37542fe87be8313 0x13c49e41cd8b52 0x12b43198ca70907)) (q (w 0xbbc65b88eb0bba 0x382a244c00704c6 0x377c60985f50466 0x98c65b82ef0912) (w 0x2641f94489800e 0x19641ab8a6087e7 0x2bbc1f9827500ba 0x72470582330b32))) (q (q (w 0x23ac0c08c13038a 0x7ac0f8800704c6 0xc8419a849a80bb 0x9d605581d511e2) (w 0x173c2618341009e 0x2464577896b0452 0x98c02e8c2b1bbe 0x26a02ec1f1000e)) (q (w 0x13f4497827500a2 0x2afc13ac0ab0682 0x377c48c8aef12d6 0xcd6257800704c6) (w 0xcd46098597111d 0x1c13188eb00ba 0x223a02ec1eb03e2 0x24846158c130b22)))))) (q (q (q (q (q (w 0x12240f581e500ba 0x23ac2d6811d0312 0xe5202ec00704c6 0xbd208ec39706ca) (w 0x25f20c4cb53186a 0xbd45a982250372 0x89613185ad15de 0x23ac5e1818915dd)) (q (w 0xfd4040418984c6 0x165c15e8b1b046e 0x7f40fb81768103 0xaf62fa8c04846f) (w 0xbbc1608c8702ed 0x6240a88081046e 0x23ac615886f15da 0x3232040c05d04c6))) (q (q (w 0x54602e886f03e2 0x62616081f71545 0x98c475815102ed 0x174455886f0312) (w 0x1c845ba828282a3 0x8940a4814f040e 0x7f417782930102 0x174455826302a2)) (q (w 0x1b3c67086ea8313 0xa4c0c486210e2e 0x5240a881fd05de 0x2041038225029e) (w 0x20602e88ab04c6 0x61c0bf82bd05dd 0x97c0b6866904be 0x5a20a8c05d10de)))) (q (q (q (w 0x22aa0bfc25f0bae 0x1720a8c05d02a2 0x304c13a41899156 0x165c55f8b1b1236) (w 0x175c25782631786 0xd044cb836683ef 0x2c6c48d8c130bae 0x1d740fec597157e)) (q (w 0x2462112c26310d6 0x175c131818103ee 0x7dc197817683ef 0x544040886b044a) (w 0x2060c4826311d6 0xd6c61583411415 0x21ba0a8c2111a52 0xbc202ec05d0102))) (q (q (w 0x1a040c25907c6 0x7cc17a41899152 0x15742a041f784c6 0x118c06782830d7e) (w 0x1b244578554844b 0x18cc0bb819f037e 0x1d6c65887590bc6 0x32dc2568aa31712)) (q (w 0x7cc2f6800704c6 0x17742ca423780ba 0x1d7c1f280e9046e 0x1740f985ed196e) (w 0x37446b8c58846f 0x9d63b485e3121e 0x18cc0bb81b500c9 0x50c36482750bba))))) (q (q (q (q (w 0x12b411b86e5028e 0x2a8c5c4875b1962 0x7dc08b81f3196e 0x180402e85ed000e) (w 0x7cc2f680071712 0x32ec0e941f780ba 0x11446a58181095e 0x1c0bb88a90bae)) (q (w 0x32c412c826304be 0x21ac647423783e6 0x27644bc815284b3 0x12d451480ab0b5e) (w 0x8cc15d824509ee 0xbd444d8d2d0686 0x6240f98237196e 0x97c241817684bf))) (q (q (w 0x8dc44d8cb104b2 0x5ac653423783e6 0x7cc658823702da 0x176c02ec05d03ee) (w 0x1da4569875883ef 0x41426e86590ec2 0x16640e285e10522 0x162c1548c9d02a2)) (q (w 0x304c0c0857902ee 0xa34109824302f6 0x23ac24a80a115aa 0x7dc0c4886f04c6) (w 0x282a082c05d01d2 0x16d41234151899a 0x7de1318c2b038b 0x5da109c5df00b9)))) (q (q (q (w 0x90410985c5125a 0x41402e826311d6 0x1742ed8188820b 0x714121405d820a) (w 0x71627c8556820b 0x2832054caad0151 0x46c3424213897a 0x46e33f86c70dc2)) (q (w 0x1211bc3790cb5 0x2e2404540ef81de 0x55610081548483 0xd42032c1a300c9) (w 0x14c417642438c42 0x97e5d580e884b3 0x23a13ac9b901d1 0xcfc55a408f8c3a))) (q (q (w 0xb0621f84e2857b 0x336a11bc237109d 0x16a41fc42ed8b4e 0xcd600c864685e3) (w 0x10021a8cc3301d1 0x188c4b2435b810a 0xd9e10884d486cb 0x14ea1f2c33f08ad)) (q (w 0x17fc1bd43f38c4a 0xcfe19f858086f7 0xc2a172c62505c9 0x1416f430b810a) (w 0xb3e16783f585a6 0x15f2047c5ad011d 0x184c53743f98c36 0xcbe12e832e8803)))))))) (q (q (q (q (q (q (w 0xd321b3c59106cd 0x2c341c941eb83d6 0x15bc20b434d8fba 0x5dc65b895a88a3) (w 0x12ec22781f3191a 0x175c2ed88ab171e 0x33b2003c0070312 0x62622987e50186)) (q (w 0x113e30a86210f3d 0x5b400382630b6d 0x176c652866888af 0x1c13185ad12e2) (w 0x13d45c6821e8907 0x2c9210fc00704c6 0x11fa244c00704c6 0x7f225ac9970422))) (q (q (w 0x1741bc848302da 0x115a0fec00704c6 0x7f4227421f843e 0x1e7c003826310d6) (w 0x5420fec6150c42 0x5fc2444151866e 0x5fe003826310d6 0x367c3c4880d096d)) (q (w 0x16b402e87990bb2 0x1c842f280e3000e 0x21bc0fe80a103fa 0x98c2cb8c1281c7) (w 0x79424441fd800e 0x7f416182ef030e 0x188443786cf03fb 0xb0e071800704c6)))) (q (q (q (w 0xb0c36b81fd10dd 0x38e071800704c6 0xcba0fec99708fd 0xde40b68b1b096a) (w 0x98c1238c2b00ba 0x21bc0bf82c3800e 0x38e00380e303ee 0x12220fbc08505e1)) (q (w 0x1c6148aa30552 0xcbc4358488866f 0x113e0038263043e 0x21ac0c082c30911) (w 0x3234157817e8587 0xb0a0bfc00704c6 0x113c10f800704c6 0x2e8a0bfc5db02fe))) (q (q (w 0x1c131805d06f2 0x1746c3876c843f 0x16a46c38794855f 0xabe70d805d055e) (w 0x3754157882d1c39 0x7dc3b642af843e 0x1c5a0fbc7170f2a 0x19e438e42c39a32)) (q (w 0x21438a87130e3e 0xabc1618bb519b6 0xde43fd80e3043e 0x11346e542af80ba) (w 0x23ec6eb42c38942 0x190404282c31c3a 0x38c5da888b028e 0x1741bc87fb02fe))))) (q (q (q (q (w 0x7dc157821f01ba 0x20b410f805d01c6 0x1fec07184de83ef 0xb4210fc05d06f2) (w 0x1774157c37917c6 0x1bac042821f0f2e 0x1a3c38b8795198a 0x1741bc87fb0f32)) (q (w 0x181c17742c383ee 0x23ec36982ef8576 0x1774705821f0f7e 0xde45da800704c6) (w 0x174042817f0586 0x87e2ee821e889b 0x1136042844d0f6e 0xd2c26c8a2f0f1d))) (q (q (w 0x90c20f8d8d0baa 0x98c226864f1512 0xec0bf82c3000e 0x10d43c4424380ba) (w 0x90c02e82c306f2 0x21412187b9043e 0x128426c8ca8843f 0x2ed434a80071302)) (q (w 0x38c161805d06f2 0x87c0bf869d0d2e 0x38c6118810843f 0x177425f424382fe) (w 0x87c1218cdb0de2 0x7dc3fd80e3010a 0x1741bc82c3176a 0x1c844e8871483ef)))) (q (q (q (w 0x1b1210fc17f0e4e 0x382c408847105de 0x38c00382630bba 0x1c7c390817f0e4e) (w 0x2ed40fb8683043e 0x38e02e83790586 0x1e7c662867516ed 0x2ac2ea84d91542)) (q (w 0x24442f0815311e6 0xa3456a817b0912 0x16b44b881a50142 0x1741bc87fb02fe) (w 0x98c0718105092a 0xba419b41f7800e 0x69411d817b0522 0x98c082817f1126))) (q (q (w 0x7dc06d8007092a 0x7c419b40e381c6 0x1c131810502f6 0x8cc25241f781c6) (w 0x25c4602817b043f 0x7c455180410b5a 0x8ee071800704c6 0x53c11d83e312e9)) (q (w 0x7c40208aa305ea 0x38c0bf800704c6 0x61c10f40e383ee 0x16b44b88c050392) (w 0x53c040888e829f 0x38c08b8aef05ea 0x1c13185ad12e2 0x24840fe896a8103)))))) (q (q (q (q (w 0x32dc27281e5111e 0x1741bc8c2b048e 0x1c13185ad12e2 0x20604081810102) (w 0x16b44b88bd91135 0x1c13181050102 0x12fc14484c681c7 0x28a41b3814f8f36)) (q (w 0xd0c119817909b2 0xde447b889b07c6 0x32dc256879500ba 0x1c131808103e6) (w 0x5fc032848882ff 0x7cc0038b890c02 0xb0462741f78102 0x7dc3758153142e))) (q (q (w 0x16c02c89a50d1e 0x24f40df85550732 0x18040bf8489033e 0x1741bc88f70f2a) (w 0xbd465b889b1712 0x1c131808103e6 0x185c23880f082ff 0x1b9c34586cb03ef)) (q (w 0x7dc36941fd8efa 0x7de3df86f10d26 0xb040fb849103f9 0x16c02c89a502a6) (w 0x6fc01c85550732 0xde40b5819f127a 0xbd444d8b8900ba 0x1c13181f3196e)))) (w 0x2cc08102fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123615100178952994213257222),(2,1572993),(3,2031809),(21,16241320050),(27,12885426239),(35,1117024664419303521),(42,133053390659753),(43,16241279009),(44,12953428126),(46,1581134),(47,4169459609948985540622),(48,9187528005632128393366),(50,16174653599),(58,8855486620552029077654),(62,7969952806079227412616),(64,1966273),(66,516155),(68,1121528813870031014),(69,9335174030109896605774),(71,15436030049),(72,409872651033993247),(78,7674638256169058181262),(79,7674777867757506666632),(80,16107659376),(82,8929057392175762055282),(83,133606166782136),(84,626472924403031012219519860928),(89,1139516820207960209),(91,119308287148169),(92,83572547919905),(94,1117019161760890977),(96,1094496220117393614),(98,75264524642109967228846280),(101,117570471193471488694116358),(102,79171951271969),(113,1581243),(114,436884901942657053),(115,9135411188751258165245873797788206449078548275226),(116,639039),(117,1089941486219149371),(119,133049564938337),(120,4722803382616336883729),(128,2393596707545812392726497765933087),(129,73148055704821316499095610),(130,136901748523174),(131,481935193411280922),(140,120410483581087),(141,864778000343892001),(142,113813212414094),(144,8043492068451037167649),(145,105563720712225),(147,1134992875118633051),(148,14362001441),(153,3948040130970779901969),(166,626472622171585122908306514120),(167,73148498084412111991865382),(168,131957033328807),(170,1085494515131949201),(171,1974441),(174,12886196287),(175,76171477306276163790143656),(176,34458075581661781965504552),(177,194620672491619),(180,133053390717097),(193,8892357580805170086086),(196,56825417187133271686398026),(197,9335174030110903435477),(198,74962330121229603585056975),(201,76473745654651475627057297),(203,1121528813870252205),(204,8855378519866314465441),(211,73148535455338447915335766),(212,59927343505434),(213,12550660249),(214,297137347494716231541116469282),(215,117660630597718),(221,1089941486219149374),(224,76473745654660274002067614),(225,576527280139591742),(226,1121528812326486185),(227,70376663924814),(230,5111736738432645308856166536142880),(241,277328793864097631546246447120),(245,1581225),(252,9187573055923462799541),(253,113262583472192),(255,698116772289273935),(257,119860592762970),(260,127008761127081),(262,37782879903088132489699359),(265,130304208887976),(268,8596934904364990783586),(269,7449927776),(272,4722803382616873762841),(274,37783175050993310567456799),(282,9187523502031762817175),(283,8854874054577520951310),(288,1139547611097399374),(295,995357646566055968),(297,292766414190911514),(299,7084265882417462706326),(300,508950193299922958),(303,3948040130969706045454),(304,7600743172037384085561),(309,15503999174),(312,1085494517749383337),(314,436897546594680849),(318,12550774929),(319,1441958),(320,32989308665898),(321,32989308665882),(322,32989308600346),(323,680108420758126662),(325,4908912642394062560278188644753470),(334,10671562897),(336,105561036013630),(337,4722803382066581446688),(338,8929260065147532607526),(343,539775106536500823482161160209),(345,8560329705974331482318),(350,9298280542513307295960),(351,105563720433774),(358,15503655090),(359,292766964349403167),(360,4058644027621966602257),(362,132505849684113),(363,14429708321),(365,7084391984306607366177),(369,6530723898583639588896),(370,309521583406471128460841713695),(371,131956831281248),(373,126458200187035),(374,576523981604708414),(376,576517382991372350),(383,8929260077250348171326),(389,45339440894798428784295962),(392,4353868498393367126038),(396,15906513073),(397,12027736550504451858438),(405,15436726383),(407,9335174029561080225960),(410,14362992795),(413,72845344589573134576918664),(414,968360791436935192),(415,623997044361407791259945992392),(417,136904768463029),(418,9187564043775399035049),(422,8744783628215493673102),(423,4464643543925894201366),(424,481935193411149850),(429,2596420805395902334365444822269983),(431,1117010367815032890),(432,436899196600541213),(433,75264524628593670587252920),(434,8522904704549994856480),(436,136347495817319),(440,981890282486972449),(441,132505983885488),(442,72846340961487381637496998),(445,33551270577037458050121754),(446,8892357567059395428518),(447,360331405865566222),(448,495439944778072078),(449,495439944778039310),(450,486447589735653418),(452,1026924631440031901),(454,1116980128896704608),(455,864776900026572833),(467,126458200187051),(468,1035941176878686272),(469,4169446099150908809286),(483,136904701452441),(486,282280555275775397087943393298),(490,123314123386405015691821122),(495,864744460675317792),(496,8929260079450915717270),(497,12685058214),(498,623997044361407791259610415304),(499,4612194984015662809105),(505,292188005004818560955529494560),(506,292768064666468384),(507,75264487744115471537578184),(508,544997684231733304),(509,481935193277063182),(510,73752592532275843088703636),(512,563016481593196636),(514,531473140380483654),(515,396364601467912214),(516,531473140380483606),(517,531473140380385302),(518,531472590289027094),(526,1121521663957368985),(528,60148118291459210752548878),(533,69518990471412669339074625),(535,105563317993505),(542,1026940026482163865),(544,76171514204259117092503732),(545,13893189703),(547,72543592668924207797231675),(552,9039999095636198351046),(553,50033282596890),(556,941365585442832528),(571,8486466153638326837385),(572,1139536064882999453),(574,1117019164310954048),(576,8043645190835213647905),(578,9335151509363249029277),(579,544988886527975456),(580,106114953085096),(581,517964540790104138),(582,481935743771074586),(583,414381198463688735),(585,309521584218150399996185763872),(587,118208171548817),(588,1359921),(589,13960339627),(590,9335151509361906786461),(591,16107815023),(592,576514084523606048),(593,120410483581068),(597,2454451369739769685316055043801120),(598,1884387),(599,1982691),(600,1094498968560877749),(601,307042076882487431396084695084),(610,8929151943575325261886),(612,544757697290793402271590973580),(615,981886435136315482),(622,8929260029965845135422),(624,1035941172583776318),(627,106114214789273),(628,14462751814677760114728),(629,13282196222757367775272),(633,1121529362753675448),(637,1135024762164027481),(638,1080992019110232232),(639,1117020816129196200),(640,9150666051479267508390),(641,2434136767347830231678982132613144),(644,5608458770086332391440),(645,1089941485950525502),(649,1085492867072680102),(650,864778000343506977),(651,539798076791232854780308357137),(652,9187564032779745624237),(653,9187505488733100294295),(658,16174629009),(659,138554573168812),(660,131957301805227),(661,138554371711148),(670,990912328639266987),(671,136354877857888),(673,56825306493165181198278796),(684,8892393620597372199057),(689,1089998118584795305),(690,131955220938833),(696,134704335896755),(698,105563317682209),(703,8043645193034236928064),(705,927847086958428193),(706,113812004192415),(707,297140974714950986839901093940),(708,118761685827737),(709,16108011631),(710,12550717599),(713,576514084792107040),(718,134706416533715),(725,15053083661530871677014),(728,37783396511001936975593504),(729,8486367051903113371681),(730,136901748482199),(732,2810223326565764938455114970522684324791697440),(733,118208171581585),(755,75264524642109967430238414),(757,9298140911130561970272),(760,21270183506135238876872490277729992735),(761,529894557473141550405944557600),(773,11141341326),(775,9298280542513306992820),(776,4612194984015327404091),(780,136903627522201),(783,1121529914053157045),(787,1751936541212688390),(788,1035945575932575886),(789,133054732320879),(790,9335174029561080512725),(791,15089887040847405711394),(792,118208171557006),(793,1121529913046417589),(794,136351992184922),(795,14499591248083033849922),(796,3187043),(797,4612231017211802509372),(798,126456723005504),(799,127008761364686),(801,9187577558973267247304),(802,562985691509096496),(804,3187015),(805,14647165200672710262850),(806,14942313105852063088706),(808,15052993570294320398402),(809,4722803380417313628177),(810,8596714223584733315110),(811,136354878414967),(814,1121528812594897041),(815,113810259271825),(816,563003285842886688),(825,8855301943827094438029),(827,43525941701104616490885152),(828,3948067152569081397327),(836,8855419053355559501905),(857,475416732267655761036686114833),(858,810742502202212376),(863,414381199000559647),(872,74961887021007882399752251),(881,127008022921375),(886,1090003616478707871),(887,1117019165250478158),(894,927847086018904097),(908,136354877857898),(916,4612167953620799184925),(942,927840490828922958),(951,9298276025712023183453),(1002,508960089509019718),(1005,125359158403281),(1006,113813011112078),(1009,7084387477404552478753),(1011,105563720335393),(1012,105563720744993),(1013,113813212446865),(1014,837722313356206107),(1016,4722803380417380745247),(1018,13825335392),(1019,8855148803293056737310),(1020,475416732267583703443721945118),(1021,131956832059503),(1022,86871620321313),(1027,1026937277300465809),(1028,1026937277166215368),(1031,60151143607025246289788950),(1032,576514084792041504),(1033,136354878636151),(1034,127558852329543),(1035,4612194960923368357905),(1037,86871082803233),(1038,126456320352314),(1040,8043712770668483002454),(1042,508960090112655377),(1043,563013732679901276),(1047,5111781304273764407633032434688032),(1049,8892366596800853450951),(1050,1121528814205984944),(1051,15571149026),(1052,8338793078423387160640),(1054,968376734893449369),(1055,113810192195738),(1056,4722659249834732945440),(1059,4722803382616404000799),(1065,15503589546),(1067,87420771762254),(1068,35667554925223303646330918),(1070,8412701701392228221085),(1071,1135043459901522039),(1072,4058770143805837008938),(1073,138554572120160),(1075,15503605910),(1076,1121530462063755417),(1080,136353804116064),(1081,9187347845151808798750),(1083,113811266027679),(1085,14315123807345938333762),(1086,1135006073687965820),(1087,58034195140034396565274655),(1088,1117010367815278650),(1089,1117010365936230430),(1090,1080977170870689822),(1091,136904432885932),(1093,10738720922),(1094,1139547611231617208),(1096,10671571094),(1097,12550660246),(1099,113810125045910),(1100,1117025761380720704),(1101,132504104698040),(1102,118208238706833),(1103,9150125555744053444646),(1104,9298280537558256320614),(1106,1139547611231748312),(1112,436899747295928352),(1113,15571148998),(1114,15503540366),(1115,15503810702),(1116,117661704511688),(1117,1035941174596984862),(1118,8929260079443331440723),(1119,1134992872366907451),(1120,136353267253359),(1121,8929061886975671803965),(1124,1085492868750647441),(1125,4722659247634971361311),(1126,1080949679992610849),(1127,1116979577060073505),(1130,8523422700980246069390),(1131,14429708442),(1134,13893066928),(1137,138552290541679),(1138,12953395342),(1139,133056343752823),(1140,8486340030308973068315),(1142,576527280475324478),(1145,138553096110173),(1146,131955691233424),(1147,126457662529632),(1149,563003285104230429),(1150,544988887132012576),(1151,576525630670757950),(1154,4058765631409378418702),(1155,113808983597127),(1156,138554371571884),(1158,15503655062),(1160,102816485294237),(1161,981870484633411611),(1162,15637749902),(1163,117655663566870),(1169,6530723898583773806624),(1170,4612167953620597694493),(1171,76171218835662161023672476),(1172,1085492868750647503),(1173,1089954680358510679),(1175,1040455773166624934),(1176,4243233072696968011855),(1177,9298023757610624966720),(1179,8597218683924583366798),(1180,7711315536895384223775),(1182,12684992654),(1183,11409891470),(1185,8929206034048377094166),(1186,8117288054694580748433),(1188,1085497268072218825),(1189,6973445756352802979872),(1190,91819825029150),(1191,972895730905194646),(1192,123314123386405014953541657),(1194,1040449725315760270),(1195,120410416078998),(1196,7084252354570109820987),(1197,1139547061341700269),(1198,1892401),(1201,1085485721589465289),(1203,8855301946026721869968),(1204,97867206434879),(1205,136903694655654),(1208,15369437304),(1212,114363102445713),(1213,8855432564711244300430),(1216,563012083009781840),(1217,113813011087519),(1219,9298280542513307254996),(1220,87971601793169),(1221,1135039612819472525),(1222,125908511481958),(1224,4722929492202801815581),(1227,119310837670039),(1230,4612095881731566354463),(1234,117112015798416),(1235,114363102503054),(1236,1121528813870252208),(1239,4888575734110755161662079082168345),(1246,35667554925223303713710118),(1247,13960339611),(1249,508966138433773641),(1250,508966138500882511),(1251,4612194984015662948369),(1263,136355683942519),(1264,9187577559523492823249),(1265,8965982409369064898624),(1267,136905573990553),(1269,126454307086364),(1270,8486475169637500305608),(1274,4243215057748501389391),(1275,563003285842837578),(1276,2515308503280075497729613917339700),(1277,97318121816214),(1281,136904701657257),(1282,8560329705974331457736),(1283,1121530463808970968),(1284,4243188036150737166358),(1285,1080992019110232231),(1291,4058644027621698166801),(1292,616567892008640794358029500486),(1295,13892927657),(1297,1040450275608510671),(1298,65289927304959721206308938),(1300,136905573990593),(1301,436897547735801887),(1304,1103448435065348152),(1305,13960339654),(1306,1135039612819472588),(1308,9187573055923462799573),(1311,596758433233301061579059953696),(1313,76171514199764864455123152),(1318,1035945575999725768),(1325,126458467835994),(1326,481935193277063238),(1331,544757697290793403921059741836),(1332,7383104138712932523469848743329835),(1333,4722659249284574347289),(1336,8929206035155875692742),(1337,1085494518957662409),(1338,1121523315976626377),(1339,132506990485680),(1340,8117414163180929892500),(1347,127008761258150),(1348,508960090113040416),(1349,72845418363038630533013646),(1352,8929264583050610270409),(1353,1135039612752363721),(1356,133606837706953),(1357,1026942225773822109),(1360,508960090381475872),(1362,133053390569622),(1363,1121523315238314134),(1364,118211393167510),(1366,1121521666105204940),(1367,977334450822586399),(1369,1121521666105114777),(1371,623997044361412295409798979800),(1372,9298280542513911234761),(1373,8597223188624259350678),(1374,1121523315305537689),(1375,139104932921525),(1376,13960339658),(1377,139104932790453),(1378,1135041812513849533),(1379,136905372663977),(1381,7969754636150751019153),(1382,7674777876552794341512),(1384,136905506881717),(1391,1121515068766748853),(1395,123616834470152191827386402),(1402,76171514199763214113824972),(1404,114363102486726),(1405,127008023118031),(1409,806209212203679826),(1410,1121528813870399654),(1412,1121530462130725015),(1413,136355684073591),(1424,72846340947973834312122568),(1428,4612208489314705178653),(1429,87971601784974),(1433,7711603811256632574104),(1437,1121514518809747640),(1438,4095614081911188873233),(1439,132502560841870),(1440,132502762373262),(1441,13893189830),(1442,119861331804371),(1443,132502292406414),(1447,113811265994897),(1456,4243246592293017018410),(1457,1085492866602901672),(1459,71335035919336430667890831),(1460,126458401571015),(1462,127008761061545),(1464,4722875446807444717585),(1465,105563720646689),(1468,124806650757288),(1470,1089970077414260850),(1472,837768498281513018),(1475,810742502202261534),(1476,139104932995265),(1477,569508637365048019613859307578),(1479,139104396050625),(1481,864790096045736000),(1486,12550799519),(1491,8486484121854260568154),(1492,1117024664487215272),(1494,1040455773099507878),(1496,127008760971335),(1499,1026923531391565992),(1500,87421577068602),(1501,9150566928848098377817),(1507,133056342933615),(1508,138553901154415),(1515,837755298839748666),(1518,14429716639),(1519,14429937823),(1520,118209916428351),(1521,981897975645864011),(1529,103916399698089),(1533,12550799505),(1535,127558852501670),(1536,1085466478122352670),(1539,101167016583339),(1540,3948017612972643278879),(1541,1515689),(1546,9335174027362191507637),(1547,8892380099902818549937),(1548,1121528813870096557),(1552,131957033476281),(1553,9298140884736309698590),(1554,1044952773643403353),(1558,292188609947429303471884066854),(1566,136349643120727),(1568,562985691509030944),(1572,1441947),(1573,8597218681173321253006),(1574,136904768397462),(1577,136353804386393),(1578,119861331779735),(1579,1134975281925840971),(1582,563016481593065532),(1583,563012083009683516),(1585,117657945587801),(1586,517963990832963606),(1589,414381199336292426),(1590,4722929486155488034848),(1591,517972787932479526),(1592,4353827965996922167366),(1594,9187568539678377894089),(1595,481939042305957930),(1598,7084252339176946802713),(1604,4612194984015663161404),(1610,4612194984015327404061),(1611,842272647530389658),(1612,101716235313294),(1619,125356406603948),(1622,1859763),(1624,16175112368),(1625,9298194954321929101383),(1627,1892528),(1628,96767627280414),(1630,9150670557827808231591),(1633,10738720925),(1636,15235195059),(1637,711654509138894875),(1638,1080983764786307162),(1642,98967590600800),(1643,8596759261228663439377),(1644,1035926881885814886),(1645,70376663924798),(1649,106115489857681),(1650,132502560956561),(1652,10671595665),(1653,9298240007363049431182),(1657,4612122903329330561041),(1658,123315045737123898500644930),(1659,837770697841623155),(1660,9150666051479267491982),(1662,13892976810),(1670,1121530463808970936),(1671,797205857883873336),(1673,562985691509096480),(1674,76171514199765414411894955),(1675,1085485170021507158),(1676,70376663924795),(1677,563014831989858363),(1678,4612194960923368349713),(1686,132504104640691),(1687,102815948218510),(1688,4169256928722756698144),(1690,10671595673),(1691,83570333442072),(1692,66498926925102680015872140),(1693,576525631073640507),(1698,87421711761561),(1699,11342585998),(1702,896279553872953431),(1704,33249408052505077646352398),(1711,1121528813870317752),(1713,6493974569610130817105),(1714,76171181577315914944479264),(1717,584374197137547170308611612812),(1718,66196547657538609962229900),(1720,1117025762320244814),(1721,133605092663449),(1727,1121529912375025817),(1729,6973711525362110013470),(1733,539769061058762446553242501160),(1734,1135026959979126877),(1741,9335174030110903369933),(1742,1026919682966642856),(1744,126451824091242),(1745,71334740848004539675189385),(1749,8855301930079440609313),(1751,711652310518341665),(1753,711654513232846881),(1755,9150512885652569923662),(1757,9150422813660022513722),(1760,810742502202146832),(1770,1035947775424913498),(1771,1135033564296872055),(1772,1117012568717582426),(1774,1117024663345487984),(1778,4612194978517702271008),(1779,1117019163908300858),(1782,8929151952371149709393),(1785,1080990362393010288),(1787,1089997567486255182),(1788,1040450275608486038),(1789,1089998117846769830),(1792,4464621029226963394622),(1799,963857189662777374),(1804,113810192195741),(1805,1080990368768385136),(1806,1035945572509343772),(1807,7896044216647773003834),(1811,8523422700980246143126),(1815,9150548933144977547322),(1816,8043618171438351753274),(1819,76171477310773165004947516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a4055804102a5 0xb2c6968233048a 0x7cc17a889b1712 0x204003826301c6) (w 0x7ac244405b80b2 0x20444d805b0576 0x16e02c800704c6 0x5455683bb00d1)) (q (w 0x2ac05b81530136 0xaec11982451452 0x74447281771a5a 0x16b44b8805900b6) (w 0x2040f982f51136 0x155202cc00704c6 0x111418389a51212 0x91427b8a290132))) (q (q (w 0x5dc69683430466 0x25c402e8379127a 0x51c0a4889b0b5a 0xbd402c8143124e) (w 0x98c5c480e303e6 0x1640258081000e 0x1bc42d486e6800f 0x16e0a7879480b3)) (q (w 0x16441c8a2b0f29 0x1a3a02ec0070b52 0x1e5c3ad86eb055e 0x145b984a100d3) (w 0x149403280070656 0x15541cc81b51832 0x13c20f81bf0372 0x2060da8b410bba)))) (q (q (q (w 0x2ae2e8856b13d9 0x2de2d481cd0e39 0x17420183830ebd 0x5740028cdb0b52) (w 0xcac05581af000e 0x2040278065095a 0x30642d68539000e 0x6d45a0803914ee)) (q (w 0x6e40df85550732 0xcac17f405d8bbe 0x107c2dc408182ba 0x13cc04084170fd2) (w 0xc94195815d0bc2 0x1c00288dd00ca 0x5ac1c482b714ee 0x30640df81b902e6))) (q (q (w 0x5c410a408180ba 0x2ae122805d0102 0xf7a071c04f0655 0x2dcc2504143800e) (w 0x1c002805b0a4a 0xe642a984d902f2 0x1742aa81cf01c6 0x30640da81bf1682)) (q (w 0x2d04025841f0372 0xa2c0454147836a 0x144d28ac5058e 0x12c0a385d102ba) (w 0x15545a0805d01c6 0x6e40da81bf000e 0x6d45a080411832 0x22c0e085e28117))))) (q (q (q (q (w 0x204003804b028e 0x2060da8b4100ba 0x174422d84110881 0x11646248ac506e6) (w 0x1042ec89a5077e 0x6e42aa8a7702e2 0x13c0da81bf1682 0x6d45a0805d0156)) (q (w 0x146c1b1405d8102 0x22e3f187168103 0x1cc4395857f10fd 0x8343df40ab8e5e) (w 0x38400980fc81c7 0x1a9412a87248027 0x1b7c3fc86fa81c3 0x41e0678106828f))) (q (q (w 0x27ea0a4cdbb1511 0x41c3e3414f830e 0x1da437d878f0e4e 0x54e62b878e820f) (w 0x5ae08b80f90fd1 0x336c3778d510e31 0x67e467873e82ff 0x1d9c3ce8a890f95)) (q (w 0x706003815c836b 0x1e7a0e6cde50e29 0x78434041eb9882 0x51e0a386e10dea) (w 0x1da20fbc4a10eb5 0x107c33041fd88c6 0x87e63b871e841b 0x22fc36282a70e4d)))) (q (q (q (w 0x4400c80fa8477 0x4e00980f68023 0x1cba07bc1fd0eb1 0x7bc5b141fd9266) (w 0x1d9c29b87bc8487 0xa2601b82a084c7 0x219a09cc1390941 0x1f6c590428b840e)) (q (w 0x1c0d7428d87e2 0x1cc4098868e835f 0x1caa150c38f0d9e 0xfda15bc73b0742) (w 0xe8439042bb87e2 0x7160f781c48583 0x164c250839d19e9 0x1a8412a86f88587))) (q (q (w 0xba604c833c8597 0x258a073c32d01cd 0xbbe18e892915f2 0xbd60f381ed170d) (w 0xab46d942ff97f6 0x48a156c6eb0246 0xab6156811719c6 0x9c148822701e5)) (q (w 0x2e1a113c0d7034a 0x139c17982a90556 0x5b417f41f183e2 0xab40f887e88553) (w 0x15e441341f1822e 0x45c11382fe8557 0x7c615481f11b06 0x89e276828d156d)))))) (q (q (q (q (q (w 0xa3604b82691575 0xaa6390852d0e3d 0x1b12156cbe102b9 0x244c38a80c71996) (w 0xbce00e8376818f 0xb7440880e70b25 0x39e14c80851082 0x1a6a17fc5dd0181)) (q (w 0x2ae2196c79d027a 0xdb44d443378ab6 0x1c370433d906a 0xf4421c841886cf) (w 0xb84322808a86e7 0x185c2f44389800a 0x1ac409a86a6871f 0x4b436743bb8d3e))) (q (q (w 0x1c7c254871c87bf 0x262400f8ce487ef 0x10d60fd8cda8807 0xa22220c037000a) (w 0x96c5c942898b52 0xa261d48288888b 0x74a226c2a111f5 0x175c0fe444f997a)) (q (w 0xe8c09c41fd8bba 0x141bc81c68273 0x109447e41c7800e 0x1efc15386d288af) (w 0x11fe212840488b3 0x6ba241c5df095d 0x126c01240b7816e 0x10c4df83530052)))) (q (q (q (w 0x12260b689668053 0x65626881950a01 0x124637d89810de9 0x1f1224ac6b30de9) (w 0x114453944a5891a 0x229451a830d0666 0xcf45568a39140e 0xd12199c4ed1962)) (q (w 0xf444f6434589f2 0x1e7a228c303086e 0x379439744b58bae 0x66c0d2821e896f) (w 0x3a4042804b116a 0x1b8a10fc1c1094e 0xab60c08bad055a 0x3a41bc81c1043e))) (q (q (w 0x3a41bc82ac843f 0x4240d288b4855b 0xab625782ac8213 0x17ca25fc0d10381) (w 0x17ca261c117027e 0x130c08580930116 0x235c025871708c6 0x7043018085097e)) (q (w 0x314c05e89428117 0xd62085c0870b6a 0x24fc01281770612 0x42c14882b501da) (w 0x177c4458d451122 0x180c02581a5192e 0x2f7c06980e906f2 0x11240e0821f0116))))) (q (q (q (q (w 0x1edc45e87288117 0x3a422487730da6 0x7045ef808b043e 0x182414340d38bbe) (w 0x154a076c0e9062a 0x183430481cf0432 0x180c282850d05c6 0x2f7c3bc84a90c1a)) (q (w 0xa9c06985df0382 0x325405081a50696 0x2f7c3ba803708d6 0xd0a085c0e90382) (w 0x83c0bc82910caa 0x2e743bd8d17020a 0x284085824b04aa 0x11ac3068609192a))) (q (q (w 0x1dd42548037025a 0x6942ef877901a6 0x6ac35681c117be 0x2f7c36581c117be) (w 0x161a085c08b0382 0x23c59482170736 0x1e6c5be88110622 0x31ac24582fb078a)) (q (w 0x3a430486030696 0x85e01b82a7043e 0x1e5c3e18c631411 0x45c0a28087042e) (w 0x262408a8d2f1a8e 0x177c0e08bdf008a 0x112404585e511e6 0x3b412b42178216)))) (q (q (q (w 0x7043e181ab0792 0x42c04580d30bbe 0x1e6c6f6867881db 0x3b41a58c6b0792) (w 0x23cc2ef8379042e 0x42c224808b0bca 0x1b62069c0e901a6 0x42c06986d51262)) (q (w 0x1794074844911e6 0x70406d85df0116 0x384518857681a7 0x8441e18e2f0e4a) (w 0x5dc63581030c66 0x24c0d7815700ca 0x1c6c0e084490132 0x7fc44840e1810a))) (q (q (w 0x38c407080e90382 0x22c0698449010a 0x12b4074834b006e 0x317c39040e1843e) (w 0x11240428e3101c2 0x22c2f280d30476 0x214069871f006e 0x20541c1408b800e)) (q (w 0x742069c0390392 0x312400880fb002a 0xf34038828281c3 0x244189846908ce) (w 0xde41a5817f091a 0xa6c067853307fe 0x177439287d30f1a 0x1be40ae85df0bae))))))) (q (q (q (q (q (q (w 0x1c39f80050f5e 0x1d9c01c87c50f7a 0x74402587cf009e 0xa1416f819b03ae) (w 0x574003873f000a 0x22c3e84071800e 0x1c8c2f085db0f16 0x40e0dd80ed810a)) (q (w 0x42e3cd80ef19b5 0x1e6a081c0ef0205 0x10cc1f9417f81de 0x4e621981388357) (w 0xac66d8109178d 0x12c08880ef01da 0x24e44df410981b6 0x1e2c36c862b08ca))) (q (q (w 0xac06f80d719b6 0x37e077805701da 0x8fc39e894b0521 0x13c0eb81d5000e) (w 0x3bc02b80ed19fa 0x42437b80df034a 0x3bc076802b098a 0x5f40f7837481bf)) (q (w 0x37c3cd410989e2 0x5f612a8d1281bf 0x1f2408481e916f9 0x12bc3e1862b0a5a) (w 0x6ee003873c8213 0x3820ffc2850536 0x1f3c21986bd00f6 0x11e4250841f0482)))) (q (q (q (w 0x14d41da89290f36 0x1eb41cc87c30c56 0x2f1c2668a3281c3 0x3842ab827f0c56) (w 0x3860dd82931186 0x24a423c859b0bf5 0x1eb42a6862b076a 0x6ee0f781e916fa)) (q (w 0x2f1c11782290599 0x25245e342178bf6 0x2df43d6821708f2 0x2f1a10cc1ef03d2) (w 0x8642a584af106e 0x7cc39e88c30376 0x9ec142829301c2 0x5fc07581ff0fa2))) (q (q (w 0x1f0c296810a81c3 0x3843e480ed0056 0x3ae134824481c3 0x1af448682650149) (w 0x357a046c087011a 0x24ac21287cf04de 0x88c43340a5883e 0x42e049890c81db)) (q (w 0x25420bfc023072d 0x13b468a40038006 0x2f1c02888b48377 0x3840cd81030c56) (w 0x37c44940e180ae 0x225c04c86ec83ff 0x7fc39180e10186 0x1f0c29687c90c56))))) (q (q (q (q (w 0x2f1a070c103178e 0x9aa0ffc103196e 0x87e3bc82198642 0x18ac20f80a5034d) (w 0x1f240ff8bc70212 0x69e08187c30a5a 0x88e46a81c9125d 0xac0e48bb10815)) (q (w 0x88c3bc808d034e 0x1eb4257862b01be 0x1bdc0ff810902e2 0x8a60818bc701c2) (w 0x90620589070941 0x88c3bc808d0452 0xac3d680df034e 0x38437b80ef00ae))) (q (q (w 0x4240b8862b095e 0x37e08181ff178e 0x3bc02b802b0481 0x14b43e480a50c56) (w 0x4240b8808d0f86 0x2f1c07086f703fe 0x152c26941a78206 0x164c187845d042e)) (q (w 0xa4c14d87d10816 0x2340d381c9059e 0x3bc02b802b014a 0x12bc0eb80e10dee) (w 0x1cf45e3810902e2 0x1f0c29687c903e6 0x37c39181ff0206 0x12bc3158bc7043e)))) (q (q (q (w 0xc8a015c79b0206 0x15e4598181169e 0xe945b884d901a5 0x6044cb896a811b) (w 0x142c39640a584d6 0x20e429680a5125e 0x130401b80050b5a 0x1c0c084af0e72)) (q (w 0x34e1c98434814b 0x29428088990a9e 0x74c6ce8023154a 0xdc00285630036) (w 0x12bc41b81810e6a 0x34a052c28f000e 0x9fc011854f0036 0xdc00281951132))) (q (q (w 0x12bc05282cd106e 0x9fa069c0070302 0x60439a825d1b3a 0x12bc05282cd0412) (w 0x1caa052c0d3000e 0xdc002804f11fe 0x29444c88b50e72 0x96434240d3800e)) (q (w 0x20e402780410e56 0xc3c26080d30b5a 0x22d401c84af04d6 0x2aa052c007014a) (w 0x26c17f85dd0022 0xf8c116825b10ce 0x9fc0f481770422 0x12c370873502ae)))))) (q (q (q (q (q (w 0x1c0278181014a 0x32dc10882428023 0x1cd400880ab859a 0x335a008c007014a) (w 0x34e342873b000a 0x34c459830f04b1 0x1cac008873b03ae 0x32dc0038685009e)) (q (w 0x2db40c780a68023 0x6cc0528205014f 0x60400881d3116a 0x203c4c140d3800e) (w 0x1cb404d85a30852 0x8c04386a712aa 0x1c002813881bf 0x1a1406f872b0e62))) (q (q (w 0x96c353861f0e7e 0x84443387350156 0x6cc06981ef1726 0x60400881d3116a) (w 0x1caa008c007014a 0x63c22240d38076 0x34ec39d40e1800e 0x1404d80e10156)) (q (w 0x74c0d987390e6a 0x60405281a50e1e 0x1c0088039116a 0x24c06f843481c3) (w 0x22d401b800501c2 0x1cb42d180110072 0x53c4f140e1800e 0x74c45a80a510ce)))) (q (q (q (w 0x812077c0070302 0x40e0038b930c3e 0x3bc070873f014e 0x74c45a81b3014a) (w 0x1c0c080110072 0x1b8419080d2814f 0x53c0c880991166 0x60401c81d3000e)) (q (w 0x1cac01d86e081a7 0x1cfc43380df0132 0x2e4c08182111ae6 0x74c0d980a701a6) (w 0x1a140088039116a 0x4605280070302 0x25543978c770e55 0x22d40cd80230bba))) (q (q (w 0x65425387390082 0x844166825d0302 0x79c0f68b93014a 0x29e008800703ea) (w 0x1cfc05381c30e59 0x14b410882cd04ba 0x79c0f6873b1726 0x1ce401b800503ea)) (q (w 0x32dc00880a5000e 0xde482872e8023 0xaa053cc190591 0xc0c17740d38bba) (w 0x38610382cc81bf 0x3be22f846110f5 0xb4c1dd8ce91b5d 0xaa05cc0b90d62))))) (q (q (q (q (w 0x1c35341038bae 0xec3b341098172 0x156c2f141398d36 0x6462ef802a82e3) (w 0x1062002c0070009 0x845a141a78ae2 0xaa0d9c3350642 0x177c0bc830f113e)) (q (w 0x13c01081d51686 0x1e720d9c1b30f7a 0x6cc0c08005017a 0x2c2a0d9c04f03aa) (w 0x22d20e1c5df116a 0x1f2a0e4c6570032 0x6043d88513011a 0x14020869b03ae))) (q (q (w 0x2fcc04b8278811b 0xa44166886707c6 0x6044ef81cf011a 0x1d9c00385df0386) (w 0x195c0e486050366 0x6ce0028cda811b 0x18d208ac0450229 0x1f1401c879d04be)) (q (w 0x1160e080450d36 0x1140d981a50119 0x3462022c04f1182 0x7e40bb408d800a) (w 0x2e435341c3832e 0x72604587268173 0xb3465b821105e9 0x1b7c09b849483e7)))) (q (q (q (w 0x1a8437086fb0d02 0x1a3428b8788826f 0x486397878f0242 0x7e600285310a8d) (w 0x23ea0ffc29b0449 0xd5c42e411f823e 0x42424b86f08413 0x1b4c47d812f023e)) (q (w 0xf3c2ec87bf0412 0xe4c3ee8399100e 0x10c3d187950c52 0x1469d410986ae) (w 0x4be1e9802a823f 0xaa10ac55b0429 0x164401542118422 0x87e2bb802a842f))) (q (q (w 0xaa111c55b095d 0x15a401542258ae6 0x90600282e08453 0x164a121c55b07b5) (w 0x142e04245800a 0x96600285c284af 0x16fa12dc0050b79 0xf44015425f800a)) (q (w 0x9e62ad83d884cb 0xaa141c55b07b9 0x142a242878ad6 0xad600285ee854f) (w 0xaa169c0051021 0x1416e42df8b1e 0xb86002854685bb 0x211a171c0051081)))))))) (q (q (q (q (q (q (q (w 0x156c44c42ef800a 0xc4600288ca85eb 0x194a191c55b130d 0x143f84359800a) (w 0xe962ad8a7086eb 0x26421daca390055 0x1447643bb800a 0xf362ad8a90878b)) (q (w 0x31d21e8cad10055 0x1453543d38ab6 0xf6e54c802a87b3 0xf921eec55b1549) (w 0x156c56243e58ab6 0xaf62ad82bc8853 0xaa21ac88d0055 0x141ad44459ae6))) (q (q (w 0x11262ad89de86b7 0x2c2a245c55b11cd 0x156c0c644978ab6 0x12862ad8df6831b) (w 0x38da253c55b1ae1 0x1441744af8ab6 0x5a62ad8168897f 0x11a152c55b0549)) (q (w 0x141854047800a 0xf862ad83e08617 0x158a05ec0050179 0x12c401544c38ab6) (w 0x3c600280f08963 0xcfa060c0c10055 0x14151433f8ab6 0xbb600282ec8547)))) (q (q (q (w 0xbc202ac55b00a9 0x1426e42f1800a 0x142f844c58ab6 0x133630f802a898f) (w 0x13ca269c55b0c1d 0x156c02d44d58ab6 0x137600284e080b7 0x167226fc55b1bf5)) (q (w 0x18cc01544e18ab6 0xbfe17f802a89c7 0x39a161c0050585 0x1449140e7800a) (w 0x139e0028c6c89cb 0xab2113c55b044d 0x12d401542ad8ab6 0x7f60fe802a896b))) (q (q (w 0xaa110c0050441 0xccc015437386e6 0x1146228802a8667 0xaa052c55b0149) (w 0x140fb40ab8156 0x70e0e1802a800b 0xaa0fbcd7f0055 0x10fc0d3402b83e6)) (q (w 0x9a44348619012e 0x7ce5618214834f 0x1f1a278c7fb0365 0x5da279c7870116) (w 0x224227ac1ed03ce 0x14d438f44f981a2 0x7c53c45018e22 0x1d7c5b087608a0b))))) (q (q (q (q (w 0x2e9c283450b8656 0x144e0cd850d070a 0x1efc0038d1b0e6d 0x176428384a907ee) (w 0x66c28685130bc2 0x141c2b0828087ef 0x176438e87bf0536 0x169400387370bc2)) (q (w 0xa0443087848503 0x142c19583f70b4a 0x27b2140c50d0336 0x15d4330841f0486) (w 0x1c3c386190f2e 0x1004231879687ef 0x1f1c28683f70f8a 0xa3c2f085db0f0e))) (q (q (w 0x242418383010502 0x1742147c1b70bb6 0xe3c3e28579083a 0x318c3cb8d8d084a) (w 0xa3c3ba89f5083e 0x176c2f087c70f0e 0x66c28581b7097a 0xa3e14087b70a1a)) (q (w 0x3684147808d0e3d 0x2ea2140c32b0502 0x104c109854b12d6 0x9ac26181d307ba) (w 0x6c1118181106e 0x1c441c28714851f 0x9fc2a584d08603 0x1fe03f80fa871f)))) (q (q (q (w 0x2eb21fbc1810501 0xa0411183f7051e 0x72438a4281834a 0xc0438f41c9810a) (w 0x44687827e851f 0x249436343018302 0x1b221fbc7390e56 0xad42358127070a)) (q (w 0x141414783f70476 0x84c115852b045a 0x34c0db81031816 0x14340cd82810322) (w 0xe143b44127800e 0x66c28681270f8e 0x1392093c2810206 0x1cbc357815f025a))) (q (q (w 0x149c00384cf0602 0x1b3438a878f0392 0x14ac1168505024e 0x302c109822b0206) (w 0xa040698191036e 0x57c1088c06824f 0x12f40ab80ab0426 0x57e0db81030a4e)) (q (w 0x57a093c281024e 0x49e14081270496 0x57e26684ad09c5 0xdb409381c50426) (w 0x34c08189090a4e 0x126a093c1b70502 0x49c0db89090762 0x126c18c8cb68427)))))) (q (q (q (q (q (w 0x324129422d824e 0x1b5463786d284a7 0x6cc129881c8503 0x1c72129c2a50502) (w 0x329a140c71f18de 0x31bc410407f80fe 0x125c03f82530f0e 0x8b431483ff0152)) (q (w 0xc3c5c7827f02f2 0xe5c1a685490632 0x7c00a801b0936 0x17e42fb851d0046) (w 0x84c2ed81030bb2 0x3a40db819b097a 0x126a00dc12706f2 0x49c00d852906da))) (q (q (w 0x1fe66687868037 0x1fc08183c50f19 0x17642ed8715010a 0x66e240877e824f) (w 0x6de08185a50365 0x176c38a808500fe 0x5b419742138bb2 0x9fc0eb8d30845b)) (q (w 0x9a40cd8715010a 0x1c397824b024e 0x6042ec85db0f12 0x66e2ec82130f0a) (w 0x176410981810f09 0xa3e17681ae84a7 0x91c67b896b0826 0x1e140cd825309ae)))) (q (q (q (w 0x1fc04281270426 0x88c2ec85db0e2a 0x353426b41278206 0x176c0d7841f0446) (w 0x33da0cdc103024e 0x84e08185db0b2e 0x33da129c58b0365 0x173c1a084fd02da)) (q (w 0x40c2ed819b0426 0x162c2ed828e82db 0x88c0b68c2109a2 0x2e2c074419b8206) (w 0x13440cd8213810a 0x176c0d7816d1842 0x107c09381030446 0x66e5f081c082db))) (q (q (w 0x40c2ed809907b9 0x148c24e41c182da 0x40c2d28252851f 0x10aa0cdc16d0336) (w 0x8b41338cd9051e 0x66c3d18795061a 0x10dc21d841f024e 0x1cda0cdc16d0b92)) (q (w 0x16940464253800e 0x162c0cd82530603 0xa3c5c042538206 0x914139826d17ae) (w 0x1c6c38b870f061a 0x10dc21d841f04a6 0x49c0b6819b0b92 0x49466a419b8bb6))))) (q (q (q (q (w 0x9cc13688730d6a 0x45c09187fd0166 0x5b421f81c10336 0x176c1168cf68167) (w 0x91a059c0b30206 0x135c4978c21132e 0x88c0b680b309a2 0x6e416440b38206)) (q (w 0x5b61de8558824b 0x5b20cdc32d0e7d 0x5b628f819309ee 0x1e320c9c1a319f9) (w 0xf7a064c6db0192 0x31f4398413b8276 0xdd205cc0b90276 0xe640a1413b8732))) (q (q (w 0xc1425d8a048383 0x142434742538972 0x281c117817684db 0x8be0f781e91abe) (w 0x94c133825d02ed 0x9ce29681b284a7 0x18fa147c1810b09 0x1d02147c28f0446)) (q (w 0x1ed218cc23b12b2 0x1c6c3c1808b0bb6 0x21438d85e1010a 0xcbe149863a865b) (w 0x1e8a1a0c32d0365 0x14cc3d3434d906e 0x33642d281b306db 0xcb425d84b9106e)))) (q (q (q (w 0x6440ba817302de 0x7d46798690870b 0x1e4c5c98cb103ae 0x5d40b9816f10fa) (w 0x1dc21c2c3850e36 0x6cc2d385a5131a 0x154465881f5077e 0x12f425d8309060a)) (q (w 0xc161c28103065a 0x5d441b836d19b1 0x12ec0b9816f0972 0x14b41a04305860a) (w 0xc2618287a70f52 0xc24196c5a50699 0xd0608184bb0972 0x317c23180d30f05))) (q (q (w 0xa6c18287a90f26 0x5bc5c9834110fa 0x5be38d817302ea 0x5ce25d84b90659) (w 0xc240b9816f0f4d 0x5bc0b9819082df 0xc3c1d5416f8612 0x5be003816e82e7)) (q (w 0xa0a0bac04316e5 0xf5a182c1910bc2 0xd5c2e884d505be 0x1242184c0430722) (w 0xfb431685d309b2 0xc241cc83b9100e 0x1024206841f061e 0x16437383c30de6))))))) (q (q (q (q (q (q (w 0x20447a430982de 0x1bea040c16f060e 0x9e44948435092a 0x5bc5b986810102) (w 0x103420f830f072a 0x9a4184804f0812 0x21c375808f0df2 0x16437380070786)) (q (w 0xc2604d83050dbe 0x206134802b0101 0x20437c8883069d 0x22e445a817f061e) (w 0xc0c37586e7010e 0x13c184828307ae 0xd5c221840c8103 0x1b9c1e180870102))) (q (q (w 0x383c06943098136 0x20604d80810612 0x137a184cd130df5 0x1bc437c832d9612) (w 0x190a1a0c5a50b3e 0xb2c0d5432d865a 0x3a437a832d0df2 0x1bac17486e106f2)) (q (w 0xd0404b80070246 0x1044181826507da 0x119416941ab8102 0x841cc80f50d86) (w 0x5641cb8395002e 0x48c3758415009e 0xfac1f78097000e 0xba604083cf0dd2)))) (q (q (q (w 0x105417483b912f1 0x25e20d5c1ab0102 0x20240c142e9900e 0xba206fc16f01be) (w 0x40c09b418382de 0xd5c12181910306 0x6ac06f8097000e 0x10545a18081082a)) (q (w 0x75c18840818102 0x31c0ac818881bf 0x31e00383c308a6 0x1c5414d81b70f1d) (w 0xa44063872f0f0a 0x1c1bc80e90526 0x24a40818120826f 0x6cc2d2819104ca))) (q (q (w 0x25c1bc80e90f0a 0x5da090c16f000e 0x16946f3893d09c6 0x24415f80c70e3a) (w 0x31e0b783c3000e 0x5dc05e8911095d 0x176c270893d0ba6 0x48406381910522)) (q (w 0x287c6258017026e 0x8fc11e84ad072a 0x8c01088b503aa 0xd2404b841106ae) (w 0x31e0b780811686 0x2f4090c21b0f29 0x8f4063858b06c6 0x8c01081d5116a))))) (q (q (q (q (w 0x5bc2088b43023a 0x3262063cb43003a 0x2d0c01180c70086 0x1e5426d805a823b) (w 0x174c05e879d0f32 0x16e0bc858b1416 0x75402d832d0319 0x99411183ed0822)) (q (w 0xe5440383b9076e 0x8c0638043023a 0x16e0b78b430042 0x31e00b802101e9) (w 0x2f43bf80910e2d 0x287c625823d0ba6 0xf0c45c88b503aa 0xfb41818b450102))) (q (q (w 0xd2402d830507ae 0x2d0c010801d0046 0x741ab8b42803b 0x34c2d3840c803b) (w 0xf0c0438305035e 0x16e00e8415061e 0x6ba08ec14b1289 0x40c3b741378322)) (q (w 0x1e3444088710d7e 0x6441f683c313ce 0xc3c5a2840d0b46 0xa0c1eb81370786) (w 0x52e095873a826f 0x204043805b026d 0x7600e84150136 0x1c3a02dc4fb0fa5)))) (q (q (q (w 0x1c9a040c3190476 0x1fa209bc78f0122 0x34a063c117018e 0xc140d7418384f2) (w 0xe9a0c4c01d0132 0x14443b81d30302 0x60e0c183d6831b 0xc0c18381991171)) (q (w 0xcd4088818d0306 0x66600e809900a2 0x1b1c39888fb0e81 0x6de61e84068357) (w 0xee4217826d0285 0x281c0db421b8732 0xc0c1f68a4d036f 0xe5462a83d7061e))) (q (q (w 0xf0c043821b0232 0x62404c8093000e 0x46600e804d0332 0x12b405e828309c5) (w 0xcd41cb88b306ae 0x50c5038c528437 0xe642a7821b064e 0xc0c1f483ed1172)) (q (w 0x1940c681770306 0x664049813d02ae 0x46400e8099009a 0x24cc110413d82de) (w 0xd5c141872f0206 0x7041c94183800e 0x10bc35384270306 0x13408c8053027a)))))) (q (q (q (q (q (w 0x7404c8093000e 0xfb40db41198312 0xe4c314892907d2 0x6640c483c3010e) (w 0x464049837910ae 0x4f60b7801d0132 0xd5c1eb83031171 0x4f400e8099070e)) (q (w 0x24dc2e6413d861e 0xe342044183940e 0xfa41f68183187a 0xe541cb89290046) (w 0x66408c8857027a 0xde404980990312 0x5bc00e83c3010e 0x87a08cc417003b))) (q (q (w 0x5bc186413d895a 0x6260b788328307 0x290a0c6c16f0879 0x5bc0bb419982de) (w 0x6de0b78af482ef 0x1f6a0e0c16f1559 0x5bc54d421b82de 0x8ee0b78ab28443)) (q (w 0x24a2136c16f08f1 0x5bc5db427982de 0xafe0b78b668507 0x532174c16f1c4d) (w 0x5bc464414d82de 0xc160b78d9c8607 0x329a186c16f100d 0x5bc1be431182de)))) (q (q (q (w 0x2a60b780a88633 0x113a113c16f044d 0x5bc055432782de 0x70e0b781c28157) (w 0x13d2104c16f0411 0x5bc117432d82de 0x8be03c80f282df 0x2da20f8c1f11035)) (q (w 0x746fc4341881e 0xe8c1bf434d9446 0xbec17c89f6869f 0xbec17b847e86c7) (w 0xbe417b87d486db 0xe163ea874286fb 0xe1e17d82f70809 0x11741c6c39905dd))) (q (q (w 0xd8e1b187488723 0x1d1a172c46305c9 0x40c3aa80d306c6 0x1441a7874286c7) (w 0x43c01c81410d0e 0xbdc04c80d10c62 0x14d43a6434f85f2 0x1aa42138404872b)) (q (w 0xe543a18e19027e 0x1d142d382fb05ee 0x4fe1b18749069e 0x1d140e3c5a7038d) (w 0x31c21cbc363069e 0x1d142d382fb05ee 0xe5c3a18363069e 0x24c58180ea872f))))) (q (q (q (q (w 0x109421387530d52 0x169c17d82fd072e 0x4fc1b1834f0e8a 0x169c1c3413f8e92) (w 0x1f543a7434f86c6 0xbec17e8566870f 0x3ac103839786c6 0x109c3a986a90126)) (q (w 0xd8c2d3834f084a 0x2ffc11c84d281d7 0xdf43a784ed0bb6 0x852107c363041e) (w 0xd8c04c84ed189a 0xbdc3a1820f070e 0x1d2c075874505f2 0xe5c2cf87530b4a))) (q (q (w 0xba41b18749040e 0x81c1cb85a50e96 0x3ac3a2809906c6 0x26443342078e92) (w 0x1d2c2d284ca841f 0xd8c17e82f7041e 0x81c04c824902f2 0x3ae3a480eb0e8a)) (q (w 0x7c4458b330935 0x60445a809304fe 0xe543a1805110ce 0x4fe0758007027e) (w 0x3ac103c5330e99 0x83c09f874a841f 0x1aa4134890c827f 0xdb404384270ea6)))) (q (q (q (w 0xbdc3a28917080a 0x4fa107c60505f6 0xbf407586051606 0x1d2a075c36305f6) (w 0x1d2c2d281b3040e 0x1c075815d06c6 0xc841c2874e827f 0x169c3a98745160a)) (q (w 0x1d2417c82f70b3e 0xd8c111826b0302 0x3ac0ae81b3027e 0x24bc10740eb800e) (w 0x88c07585350e86 0x4fc0c0874906c6 0x37e06f827e81d7 0x1d02075c0eb0e99))) (q (q (w 0xc0c2aa413f8206 0xde41fb813e840f 0x1e6468e8716827f 0x1cc4375868f0f3e) (w 0x118422f89f8841f 0x40c3e6421581d6 0xba670f87168493 0x37438a83c906a1)) (q (w 0x222c061871f0206 0x2140ae8bdd035e 0x37444542f7800e 0x72217cc00702ba) (w 0x45217bc2f905ee 0x456003815d01ba 0x21c08a82750d05 0x45c30487170816))))))))) (q (q (q (q (q (q (q (q (w 0x3a4042871d062a 0xbdc10980850e2a 0x84e06e8890822b 0xde404c827587c2) (w 0xbde003815d01d2 0x57217cc08506bd 0xba2109c0070426 0x4540ae82130126)) (q (w 0x1c04282f7035e 0x387c0f989688427 0xbe410981c90e2e 0xbdc0d78115083e) (w 0x216042800702ba 0x45608180d30391 0xab408a4085810a 0x216003808502ba))) (q (q (w 0x64400382ad02b9 0x2f7c0ae4115810a 0x1efa0e4c085000e 0x22c3be8cb310b2) (w 0x3a41bc860d0c12 0x1e14616876a8117 0x17840c884f30116 0x3a430686090bb6)) (q (w 0x5e40e48115010a 0x1c0ae80850b1a 0x1462045c2f1010b 0x2140d940e983d2) (w 0x1bd40958798822b 0x214176415d8e76 0x72604284f08367 0x4520f9c58b0229)))) (q (q (q (w 0x5044c44213893e 0xd2c5348c768283 0x9060428240855b 0xb72174c08507e9) (w 0x21425542dd810a 0xbc60428a3e85db 0x193217bc0eb0c95 0x3ac43d42f981d6)) (q (w 0xbf6075865085f7 0x189a1a7c0eb0c6d 0x2141e2435181d6 0xdb604289ae86c7) (w 0x32a1bec0eb19e9 0x3ac25940cb81d6 0xe1e0428e00870b 0xd921cac08507e5))) (q (q (w 0x3ac4a84365810a 0xe9e0758502872f 0x13121d5c0eb07a9 0x21426343b7810a) (w 0xf5604284dc878b 0x39a161c0eb0585 0x2141c440e781d6 0x3be07580ee8713)) (q (w 0x9ca001c0eb0005 0x4c436b4085810a 0x4ac41e86f481d7 0x1e6439d88cd1b56) (w 0x9ce27387cc8263 0x2a216dc0db05b5 0x16944de40a99712 0xabe29a82ae87af))))) (q (q (q (q (w 0x4521efce1b0229 0x16408a43e98b52 0x9fc2a7839280b3 0x88c0c0804f106e) (w 0x18a21f5c35701a6 0xfb61ab83ff009e 0x18c422d83911299 0x3940eb8c4904fe)) (q (w 0x207431e89eb0242 0xf3c10482a1022a 0xb54003839304f2 0xfac1f681af12c6) (w 0x128a1c8c04f06ae 0xf3c0c18279005a 0x9e61ab89630412 0x1e521f7c3571581))) (q (q (w 0x1b4c1f78399089a 0xe442d287bf04f2 0x34c00383ed035e 0x9e62f083eb05aa) (w 0x169434988170f7d 0xa9414081151be6 0x754187858b02f2 0x34c1ab8b43116a)) (q (w 0x6400f800704f2 0x4542d28108854b 0x9e406988b50b16 0x1fa41528019003e) (w 0x1fa2084c00701ba 0x44608b80070222 0x444021804d0235 0x81413f404d800e)))) (q (q (q (w 0x60467c8a030346 0x812088c007116a 0x8d202ac00700aa 0x23208dcc4d04ba) (w 0x282c140811b092e 0x15413f831102f2 0x1562c5830f0346 0x9449f867319f9)) (q (w 0x1f74088862900aa 0x88c00383571686 0x424027827901a6 0x1560d981ae804b) (w 0xeda088c3570c51 0xf3c22d82bb008e 0x34c1ab858b0222 0x75c174411b8306))) (q (q (w 0x46c052818104fe 0x13c01287eb0fba 0xd5c0408109009a 0x9613c80d3000e) (w 0xc341f28047041d 0x6040888341079e 0x82400e83dd12ae 0x13c5a187dd0726)) (q (w 0x9e4069800706ae 0x122c08a4025804a 0x17642f08024809b 0x4262d28114804b) (w 0x41e1e1812f020d 0x622044c1810111 0x16a43be841b04ca 0x171c1eb821f022a)))))) (q (q (q (q (q (w 0x15542a984d90b96 0x12b45e487bf0f8e 0x73c11c823d02f2 0x974133887d03d2) (w 0x9944f085188223 0x14840e08419050e 0x1df40e78111047a 0x1efc2d087d30b52)) (q (w 0x99c43e81a303d2 0x4463df85a10fa6 0x41c28c8b3b077d 0x64c15f84510a42) (w 0x7a402e8b410a4a 0x55c0bb80650346 0x34c0c8815f0222 0x16843e985a90efa))) (q (q (w 0x168408a405d8f7e 0x44612582dc820f 0x144427582f90ccd 0x46e17082a7030a) (w 0x4be06d80d10101 0x5e60c08049168d 0x6160c081f504fd 0x9020c4c8130229)) (q (w 0x168c08a420583ae 0x83e29b81148413 0x45210fc24b0481 0x1e42a142358a62) (w 0x6a415a4239865a 0x52c37a41a9853e 0x1c3c09586de8297 0x1bec095874084f3)))) (q (q (q (w 0x145408b809c8503 0x2dcc1818b730082 0x87419881ac813b 0x6b617482411512) (w 0x33da076c0ed1219 0x8760c081d7043e 0x452143c4a70229 0x804138429f8942)) (q (w 0x13ac1c289c484e3 0x6b2152c1df03b6 0xba417082a70362 0x199418d8001054a) (w 0xbec1a784630c92 0xe0c1fd82a305a6 0x61d08431085a 0x6c652e8385054d))) (q (q (w 0x6c40b284eb05c1 0xd3c32486650636 0x10b4231846101de 0x401e83a10862) (w 0x1ce03b807282cb 0x1de11b86890705 0x6c60f381e516e5 0x2720f2cc5d033d)) (q (w 0x2ee44c4409d83ea 0x14bc046423784f6 0xa8e6f3811484f7 0x1e52152c363033d) (w 0x9e438b42a78b66 0xaee0038b7284f3 0x74c0ea818f0609 0x7e416c8730857f))))) (q (q (q (q (w 0x7e626d838707f2 0x3643f3832f01f1 0x2dcc3f48117004e 0x2c46b1898085ab) (w 0x10fc191886909b2 0x81c0ae82d5033e 0x10a409282c9037e 0x4746b680f900f2)) (q (w 0x34c01380d90fce 0x2dcc3f48123022e 0xd1a058c5e5000e 0x1e64277831f0606) (w 0x1cc468d853111ee 0x2dcc091800b04f2 0x52a164c0070b06 0xb2408a8531013a))) (q (q (w 0x11cc003858316e6 0x48c1108475031a 0x1c3f480b1004a 0xa9c04b8aa6813b) (w 0x2742cf85a5033e 0x48c110802505fe 0x27605880070fd2 0x1764058c2810f3d)) (q (w 0x49204ec007013a 0x9c08e80f900f2 0x351444e842e8443 0xa0604e8117000e) (w 0xa8404a803f0219 0x45c00382810172 0x27604e80dd013a 0xdc41cc8a5d0fcd)))) (q (q (q (w 0xb5c1878583013a 0xb140bb40dd800e 0xcb413f410d858e 0x1c5b980ed0302) (w 0x107c0ae81f9054e 0x1c091843f033e 0x10e45b983030732 0x160c04b80070246)) (q (w 0x7e600382d70246 0x1622132c265082d 0xb5c09180dd03f2 0x14bc08a40dd800e) (w 0x169404b837283f3 0xa040fc814a8503 0x1c091834d054e 0x52c13d87988297))) (q (q (w 0x6341a682a70502 0x9e41d983b9061a 0xb5c003812316e6 0x245427f40dd81ba) (w 0x5740fa80490aae 0x37415d81150a5e 0xb5c153819f0b42 0x2c04f414b800e)) (q (w 0x1c08b87e90296 0x48c16b80dd0576 0xa9a0a5c2d7000e 0x168410741f9841e) (w 0x160c003819f054e 0x52e00382d70296 0x2c432182ab02b9 0x2c0bb826d1516))))))) (q (q (q (q (q (q (w 0x10c04f87e70012 0x2dcc3f48123022e 0x3040fb804388ba 0x5760038123087e) (w 0x6dc2cc826f10d1 0x9b419f80430052 0x10fc5b987e907a6 0xa60ae80070246)) (q (w 0xa4021c09707c1 0xa6003812302ba 0x10e00380430245 0x106c270830f1431) (w 0x4920aec5a50832 0x21a40098233021a 0x12a40ae80ad0146 0x1ac3f380090a66))) (q (q (w 0x10c0ba8027013e 0x10fc1538b730fd2 0x1c08b80290246 0x27416b80dd0296) (w 0x1ec6d181828087 0x5dc07e8021037a 0x2400581250442 0x5d4013809f00d6)) (q (w 0x2dcc3f48123022e 0x49400c806a813f 0x2b60138013023a 0x1bc03380190441) (w 0x25c20d83250672 0x40c0fb809f004e 0x1fa404e80290086 0x374091843f16e6)))) (q (q (q (w 0x52c00382d7022e 0x10e0f280b08053 0x9a42ea815107b9 0x89c04fc0970b12) (w 0xf34136845d0086 0xa404e834d0182 0xa6c16b80070fd2 0xf3413680b104f2)) (q (w 0xa404e834d0182 0x10e00382d70fd2 0xaf208ec0070549 0x10c0fd811d051a) (w 0x1fa406083cd04da 0xa41a68007013a 0x434056404385ae 0x1ec05d80130456))) (q (q (w 0x25c56584190486 0x1fa406e809d022e 0x10c00382d716e6 0x3061fe8264815b) (w 0x60c1bb81f519d5 0x8cc11580bb0182 0x2c0dc810d02ee 0x64033806b0012)) (q (w 0x45c07a80c70026 0x1fa4013809d01ba 0x10c00382d716e6 0xcb40374013815a) (w 0x9c06e81170146 0x1fa4009807916e6 0x2fa04ec2d7000e 0x28e004806f031e))))) (q (q (q (q (w 0x4940df82f300d5 0x60c051810d02ee 0x45c04e841b063e 0x2dcc013802901ba) (w 0x4c03d80790086 0x27616b80070fd2 0x5dc0c181bd1ad5 0x19c03580090016)) (q (w 0x1ec04e816b0032 0x9c021801300f2 0x1c08b87e916e6 0x2432005c0dd05ae) (w 0x19a009c0af016a 0x37408b80130082 0x2dcc3f480270052 0x48c00382d70016))) (q (q (w 0x644005c00705ae 0x1e415880f28027 0x2dcc13e800a8033 0x86c0374029800e) (w 0x3e404b8acb029e 0xcea021c009022e 0x18ec3f340678402 0x6340cf80670262)) (q (w 0x240098117087e 0x2dcc091802902ee 0x2c15c80b10526 0x2b2a004c0070fd2) (w 0x2dcc0218009012e 0x1fa406b801902ee 0x45c00580070246 0x1fa45b980270052)))) (q (q (q (w 0xb6c0874009800e 0x2e41508095046e 0x2c0048007022e 0x20f4674842e8027) (w 0x1c00580090026 0x4d467486d48013 0x1c39c87e7019a 0x4e6ea81148017)) (q (w 0xd9200cc4490229 0x10e3c480298536 0x34e2033c0290f31 0x197460c83b507e2) (w 0x92c102402f805e 0x1be3f6877e80d7 0x45204ac4c31751 0xda43de409d8242))) (q (q (w 0x1fe03f81148147 0x2432056c2a90229 0x14b43e340af857e 0x9a408540b18f9a) (w 0x2ee14982e8816b 0x115a05fc3e9054d 0x220c08a40c18746 0x60407680ae818f)) (q (w 0x33608880aa815f 0x35e01c8b470271 0x88c3e2842104d5 0x1e341bc818101ae) (w 0x90206bc1150b3e 0x2ac12580dd8932 0x35e06b81810022 0x240948209033d)))))) (q (q (q (q (q (w 0x33206bc0ff01ae 0x3363c787150536 0xb3a079c3630e49 0x4360c0810b8932) (w 0xa2a087c0090031 0x112c35c8567012e 0x3041bf8433035e 0x18141d18b3d0076)) (q (w 0x121c17d863902c6 0xdec23087a508be 0x1a5429a84c1019e 0x230426b830f030a) (w 0x6041bc82230fea 0xf72060c5350e3e 0x92c0704111812e 0x35a070cd13133a))) (q (q (w 0x6145b940c18182 0x238a060c0ff0182 0x44081850101c2 0x1f9c06080d706f2) (w 0x80c06b853501fe 0xa1c060c37901ae 0x604497801881af 0x36da00cc22301ae)) (q (w 0x25c07640d78222 0xdb42aa86ab043a 0x1d9c06b80050732 0xe3c5d681810eb6) (w 0x6430282230302 0x126a002c0c10e56 0x44645a83270a9e 0x155404380ed0439)))) (q (q (q (w 0xe3c088838b081a 0x9ac41b80a5061e 0x6bc1e482230302 0x6430282230432) (w 0x198438b4005800a 0x198200cc34d083e 0x40a052c71706be 0x3dc2d8411d800a)) (q (w 0x3843b441318ed2 0x47406087110e56 0x13c0bf88b4826b 0x4d400c87268273) (w 0x2943934019823a 0x4e200cc11d0032 0x4e609a80a58642 0x8541a7816709d1))) (q (q (w 0x115c22f8461075a 0x1e7c12b8259048a 0x217c3d987d300b6 0x4412580e10d3a) (w 0x14e426081790156 0x4d400c8139035e 0xe32002c005023a 0x13c088401988c6)) (q (w 0x6041118837071e 0x40c06080050eb2 0x16c0b880cc80b7 0x160a002c0050e5e) (w 0x5e45b9405b81fe 0x304002805b01fe 0x2561118094800b 0xd340d740c1800a))))) (q (q (q (q (w 0x3361ca841f084a 0x922088c457035d 0x14390878901c2 0x8940ca411d8182) (w 0x4d60c0890d10ce 0x220409a80970291 0xb8209ac7110e2e 0x16aa09cc3a1035a)) (q (w 0xa5409c8ae70756 0xdd42308365052e 0xe8430284c105de 0x1c2c3b3879d0273) (w 0x257417641498f5e 0x12d20a5c6050742 0x5240a583650536 0x40c3b44149826a))) (q (q (w 0x4d40a483650536 0x5265dd8a88826b 0x25c486824b01bd 0x1dfc6ec81810292) (w 0x47410981350eb2 0x2bea06fc0050182 0x1e641a6841f0276 0x294440411d9bba)) (q (w 0x904211811a826b 0x13040f083af104a 0x26a08dc35b08be 0x74c00f80150472) (w 0x1a6c02488b5015e 0x60405281af0236 0xa4c3e287af01fe 0x1e741b282990db6)))) (q (q (q (w 0x37c08e81350c0a 0x2940d7411b800a 0x46e06f811b0b46 0x376208ec1030fa5) (w 0x37e06f811b014a 0x38408a81030161 0x37c0608005015a 0x2b406f807e815b)) (q (w 0x21c203fc011000a 0x8ba056c12b0012 0x7c013809b07c6 0x74c45a80af065a) (w 0x2b408a401f8302 0x9e03f8005093e 0x45c5b98049003d 0x3fc00fc7e90012))) (q (q (w 0x1ce2013c02700fe 0x1cfc39d85a3010a 0x1fc0048129004e 0x11bc1694005800a) (w 0xe5c16140278736 0x9e013824d0c5e 0x1d9c21280d7035d 0x2b620a83dc80ff)) (q (w 0x167c3e9829b0219 0x1408a80f30bb2 0x1ae404b81ae8163 0x92c12a8425121a) (w 0x181429a825f04b6 0x15ec111883709b2 0x30403f825a8183 0x176426c88e30af6)))))))) (q (q (q (q (q (q (w 0x181411188370302 0x1405887f51182 0x160c29a810e80ff 0x1fe07f807f0fce) (w 0x1fe03f82f50881 0x34c03f80250009 0x168c11a4005800a 0x125c051811480ff)) (q (w 0x274002808f000a 0xa8a058c005092e 0x41c3c240c1800a 0x47206bc0cf0f1a) (w 0x2c408140df8162 0x1efc2d0808c81e7 0x30400280df01e6 0x3ce05880d281bf))) (q (q (w 0xa6c17281070f29 0xa6c07f8070820f 0x1684083878480e3 0x30408a80d700e2) (w 0x62405880df000a 0x60a038c0f3000a 0x482058c18d129e 0x14051c0a3011e)) (q (w 0x18f4046407180e2 0x1c423e80c18e1e 0x22c0d74071800a 0x1b423b89788117) (w 0x23dc0fa83b90092 0x240c4406d85ce 0x2dcc0368071000a 0x45c00280ff0246)))) (q (q (q (w 0x1b6038812b0012 0x1b439f808f0e61 0xd6434e4005800a 0x60a036c79f0ed2) (w 0x5da038c1c10316 0xdac0c38c1503d2 0x1c419e8d9b0a3a 0x1458284ed14ea)) (q (w 0x179c0b789a880e3 0x5c206bc4ed0566 0x1411180d700e2 0x35e55f817680e3) (w 0x37e276819704e2 0xc0c15984370315 0x17aa06fc4ed01be 0x70a079c8f31162))) (q (q (w 0x92c1c44107868a 0x3ca086c2170b9e 0x56408680a714ce 0x26a40eb898b0332) (w 0x13b40818a35060e 0x173a053c107083e 0x312079c21704de 0x5dc13b8d0d0452)) (q (w 0x1b4053843f01e6 0x65c5498107083e 0x1408184ed01fe 0x92c102833280db) (w 0x8a415940a79abe 0x1b42768a07014e 0x1a4557800500e2 0x1c407f806d0732))))) (q (q (q (q (w 0x85c10f85ce80d3 0x26a413881d702ee 0x1403884ed032e 0x1ac02b406d80d2) (w 0xb7c1da84370b9e 0x1a40368303077a 0x15e00284ed00e2 0x872034c223106d)) (q (w 0x1ae0c0827f0912 0x1aa036c2730f11 0x87413f406b80ae 0x60405940718302) (w 0x33dc02082be814f 0x29e0538ac30302 0x2b9c1e5820b00e5 0x3bc17e800306a2))) (q (q (w 0xf4169816508c2 0x62188001085a 0x1ac02b80a70009 0x1f340ff87208007) (w 0xa43b4406b8742 0x29e3b1871100e7 0x1e7a035c68900d6 0x1c7a033c71700ce)) (q (w 0x1c9a062c4d91302 0x3ce38a80ef89ce 0x107c0008abd0d81 0x3843d9870d06ea) (w 0x33c1ff84c10b5a 0x41c014878e820f 0x29c02a80f300da 0x14001806700d6)))) (q (q (q (w 0xb04388400380ae 0x1b607087cc80d7 0x1ac03683a100e5 0x4e408a40a78d12) (w 0x3843b487b30e1a 0x142d680ef00da 0x1c54021878e80db 0x40c03380a700da)) (q (w 0x1c72001c0570006 0x19b415640438212 0x24422f855f05ee 0x36843d0834b091e) (w 0xe7408a85390b4a 0x165c24240578736 0x351c59f81770036 0x1a4c01c86d302da))) (q (q (w 0xb441c0845d08ca 0x16946d0834b091e 0x10c14f8057011a 0x1efa02bc0050bca) (w 0x10c0ff80430602 0xf445c0405780ae 0x1a0c32e820d158e 0x5da033c7110746)) (q (w 0x1c9a036c1c50cba 0x40c05b845100ce 0x1c9c23182d301fe 0x172033c1150206) (w 0x370202ec08d0206 0x57c03681c501d2 0x9440d4802680db 0x69c38387a50d72)))))) (q (q (q (q (q (w 0x118c0678d13091a 0x3a43ae40a7835e 0x640af80a7038a 0x1741e281af08a2) (w 0x14001805700ce 0x15e08487848033 0x1b202ec0190006 0x1b2033c3990746)) (q (w 0x29e346806d8606 0x10b41ae83d91b15 0x50c1c080f10626 0x31040ec81dd142e) (w 0x1abc03380a70076 0x143c78715034e 0x40c3ac878508a2 0x64002800300ba))) (q (q (w 0x6600180190026 0xca4192862d0749 0x2a2420f8001074e 0xd2c247845f08c2) (w 0x36843d087050742 0xffc2d685a51be6 0x16946d080e3019e 0xa7c0028043022a)) (q (w 0xc02680190006 0x1c9a000c00300ae 0x375c08a40579bca 0x1760d78103078a) (w 0x1c44390810300ad 0x4dc1e18a2480af 0x54c3e68a89083e 0x2a8407f8446814f)))) (q (q (q (w 0x15c08180a708c6 0x1da407b8610814f 0x29c08187610ec6 0xc02b805d00ae) (w 0xbea02bc0010032 0x1da02ec0cb1386 0x1aba01ec03d062e 0xb741858097004e)) (q (w 0x17414d87810e02 0xba40ef81db007a 0xb4c287846f08da 0x1c54081878f0536) (w 0x1e0434487590f12 0x4c3c387850e02 0xc00c800100ae 0xbf41cf82ae8003))) (q (q (w 0x674171862f03c6 0x934128846908ce 0x1c0c6898c09050a 0x1ac414d877f0f22) (w 0x1e5c0378717034e 0x1d6c081879f0a72 0x1d6c3ca80050116 0x26740ef81608027)) (q (w 0xa14048819d05c6 0x40c3cf829b1a26 0x1e645f1877f0f22 0x1bc3cb83b70026) (w 0x600180010e2e 0x14001c4ed00d1 0x20da00cc0d30027 0x88c2ec8727018a))))) (q (q (q (q (w 0x400c806b0e42 0x200cc00101a6 0xa6c08540278bb2 0xf60c084c11142) (w 0xe445a88b70a79 0x2b401e824f00be 0x88c0c0826b061e 0x2b426b4039800a)) (q (w 0x6401c8000807b 0x9e02a8069004e 0x9c3b185d900e5 0x34c00c80010026) (w 0x23a407340198002 0x3fc3d087050da6 0x7d400d8206804f 0x27b200dc6930a4a))) (q (q (w 0x1154122841f066e 0x10dc4f6403988ba 0x8c40414057879e 0x36401680f901ea) (w 0x9c23886d2805b 0x14c0ac802c80bb 0x6e02b801b0306 0x172016c43b066d)) (q (w 0x1407f87bf0036 0x10c0d380390212 0x400c85d9005a 0x6e00c804d000a) (w 0x1d40d18c4d02ed 0x351c0e8845b0822 0x15c0c1835507ca 0xb7201cc04101b2)))) (q (q (w 0x27c57386b7049a 0xe4194843b06fa 0x1a4c0eb824f1542 0xa6c02e881705d2) (w 0x1c143d085d90f7e 0x5a201cc5a51be6 0xe4002404184ce 0x6c00c80010086)) (q (w 0xa7c00c804d022a 0x6600080d30032 0x1e7a00dc3e9035d 0x4c3cc85d90052) (w 0xedc00c87170002 0x600080d30032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,62266764097607715157966879),(1,136905372786803),(2,136352328269855),(3,193),(4,1761313),(5,7114334241),(8,1892416),(13,117660227321959),(14,14161666199),(15,1040445326262255649),(18,1794255),(19,38219077793270734001204843187739557919),(21,8523224511256399331358),(22,9298280541962410467443),(23,616566985867926131068355354738),(27,539799889626532927418401292302),(30,69823804979456082401607795),(32,136901681291379),(34,136351992373368),(35,136355549855841),(38,126458199433326),(42,117660227362926),(44,1035945572643487774),(45,927847081589350431),(48,9187528005632128393366),(50,16174653599),(51,616566985388486400244579967055),(54,75264524583555470860369936),(56,8523233530548268310560),(62,7969952806079227412616),(63,66528037494863),(64,1135012671697158205),(66,7919771755),(68,136905372786869),(70,7919747131),(71,15436030049),(74,1117024664486887539),(78,15436005472),(80,16107659376),(81,16644882543),(82,15503909071),(84,9335174030109829619916),(85,132506654802034),(87,15503376526),(88,7933054828629254676630),(89,1139547611030298790),(90,136904701108377),(91,623991301078203788449511563296),(92,105563586494497),(93,103908211294240),(94,136354878144609),(95,8486367051903650160673),(96,1035933479894696000),(99,1117010365936156702),(100,9150566931048664883227),(102,38385657297627670700020552225643757600),(105,1794162),(107,1139547610493059240),(110,91263827640352),(111,76473745654668521614459025),(114,436884901942657053),(117,8855139778499468075025),(118,15503630486),(120,436899746691670033),(128,2393596707545812392726497765933087),(129,2072690),(130,136901748523174),(132,7718420583),(136,7896044199605342699552),(138,966766),(140,972895730905170071),(143,64878770217019),(144,15435948128),(145,105563720712225),(146,9298023808194401697969),(147,16980508762),(148,14362001441),(151,1135012669885210685),(152,41875103942586316643004340282629521440),(153,3948040130970779901969),(158,1099004767009914994),(159,58034195239113588367425595),(160,87421711761553),(163,5111761489374380171312191714361374),(166,76473708761179823164465352),(169,1135026961186938955),(170,1085494515131949201),(171,1974441),(175,1121528812997615730),(184,138553096355955),(185,7342313106924676800591),(187,12081004712),(190,4612230989720387321881),(193,14228750536),(194,16175128721),(198,119311441690777),(200,1532018),(201,13892976813),(203,1121528813870252205),(205,1116998270368808993),(211,136903627587737),(213,9298023790045345349664),(215,14362820694),(216,97318390186017),(217,7718420567),(218,9150666037728257966112),(221,9298280541963484004523),(224,136903762043084),(227,113807171895383),(228,131956832059510),(230,539798076791232858629538791456),(245,9297591394451929301024),(248,842259996099223582),(249,16108011638),(252,8486367051904186966049),(254,864753807128240192),(257,119860592762970),(258,97311141593120),(264,12148170866),(265,16107815030),(273,1859699),(274,15235178610),(275,76171514199764863985188979),(278,1139547611030405301),(285,136903761952921),(288,35737886392352),(297,9187518997882849403052),(304,7600743172037384085561),(305,1117019165250486383),(309,15503999174),(310,139103053611165),(314,8486470661086647599219),(316,864793393640194081),(319,1441958),(321,102816351092904),(324,8486430120989661257792),(327,1040449174217416819),(334,10671562897),(336,105563586428961),(339,1035933478015516705),(346,68726725247036),(347,8855365002463449587776),(349,10604380193),(351,101716906524814),(357,9150296712868308394014),(358,15503655090),(361,53332488618016),(367,136905641074802),(372,35738154827808),(373,126458200187035),(376,72846488431799445993488416),(388,76168156099615345355259934),(389,5534315989077953085466),(390,116562259992721),(392,12081037484),(396,1085470326547366054),(405,15436726383),(406,12081045649),(410,14362992795),(411,9298280541962477576307),(417,136904768463029),(432,436899196600541213),(435,10603724830),(440,981890282486972449),(468,1035941176878686272),(475,126451555614816),(477,563009333156601885),(483,136904701452441),(489,9187460451637516640371),(490,15436726390),(493,132505044328562),(494,102265722683507),(495,1080990368768327790),(499,4612194984015662809105),(513,132501889867921),(535,105563317993505),(546,118209647943794),(552,9187514494833447780466),(555,544988887064903712),(556,9298194926832661831741),(574,1117019164310954048),(577,1859771),(580,1080969475833340048),(581,126458199466099),(583,414381198463688735),(585,309521584218150399996185763872),(587,136354877857907),(589,13960339627),(591,16107815023),(592,1035941171979771982),(594,9150125543098864492570),(598,1884387),(600,1017930627868434546),(603,539799890179962280573300899872),(607,623996741244356006791141400608),(612,544757697290793402271590973580),(614,1121528813870030962),(617,9298280537012527595635),(625,1121520566660407410),(627,563003285842821152),(636,10671595670),(671,136354877857888),(690,131955220938833),(696,134704335896755),(705,927847086958428193),(706,113812004192415),(709,16108011631),(728,37783396511001936975593504),(730,136901748482199),(733,118208171581585),(757,9298140911130561970272),(773,11141341326),(780,136903627522201),(788,1035945575932575886),(790,9335174029561080512725),(792,118208171557006),(799,127008761364686),(815,113810259271825),(816,563003285842886688),(827,43525941701104616490885152),(872,74961887021007882399752251),(881,127008022921375),(894,927847086018904097),(1006,113813011112078),(1012,105563720744993),(1018,13825335392),(1019,8855148803293056737310),(1021,131956832059503),(1033,136354878636151),(1035,4612194960923368357905),(1051,15571149026),(1055,113810192195738),(1065,15503589546),(1073,138554572120160),(1075,15503605910),(1089,1117010365936230430),(1090,1080977170870689822),(1091,136904432885932),(1093,10738720922),(1099,113810125045910),(1113,15571148998),(1114,15503540366),(1115,15503810702),(1116,117661704511688),(1117,1035941174596984862),(1120,136353267253359),(1131,14429708442),(1134,13893066928),(1137,138552290541679),(1145,138553096110173),(1146,131955691233424),(1147,126457662529632),(1149,563003285104230429),(1160,102816485294237),(1175,1040455773166624934),(1179,8597218683924583366798),(1197,1139547061341700269),(1213,8855432564711244300430),(1220,87971601793169),(1235,114363102503054),(1251,4612194984015662948369),(1281,136904701657257),(1285,1080992019110232231),(1325,126458467835994),(1331,544757697290793403921059741836),(1347,127008761258150),(1348,508960090113040416),(1364,118211393167510),(1377,139104932790453),(1382,7674777876552794341512),(1391,1121515068766748853),(1410,1121528813870399654),(1429,87971601784974),(1440,132502762373262),(1462,127008761061545),(1465,105563720646689),(1468,124806650757288),(1492,1117024664487215272),(1494,1040455773099507878),(1508,138553901154415),(1519,14429937823),(1533,12550799505),(1536,1085466478122352670),(1547,8892380099902818549937),(1553,9298140884736309698590),(1554,1044952773643403353),(1566,136349643120727),(1568,562985691509030944),(1586,517963990832963606),(1604,4612194984015663161404),(1622,1859763),(1627,1892528),(1628,96767627280414),(1633,10738720925),(1636,15235195059),(1644,1035926881885814886),(1652,10671595665),(1687,102815948218510),(1690,10671595673),(1691,83570333442072),(1699,11342585998),(1711,1121528813870317752),(1714,76171181577315914944479264),(1744,126451824091242),(1755,9150512885652569923662),(1770,1035947775424913498),(1771,1135033564296872055),(1774,1117024663345487984),(1778,4612194978517702271008),(1779,1117019163908300858),(1785,1080990362393010288),(1806,1035945572509343772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e62009c22301bd 0x1e5a00cc75b0a62 0x464058400b8016 0xa60c1831d031a) (w 0x4a201cc8bb0229 0x2de45d640438012 0x704316818280a7 0x514201405787a6)) (q (w 0x1b7a02ec2a10172 0x17e003870f0002 0x1a600381470dd5 0x3aa035c0d50281) (w 0x1be08b86971986 0x1ce028860b112d 0x23042198d371b6d 0x1be404786ea80eb))) (q (q (w 0x47a03bc007000a 0x1e543ce87970b42 0x22e02387170f32 0x92c0154091812a) (w 0x220c22b80cd0fee 0x1b8437580a5035e 0x22c04886f50df2 0x3ea015c007000a)) (q (w 0x122447a80830176 0x75c031815b12f6 0x24c00a849b107e 0x22d430588b703a6) (w 0x1440c08011015e 0xae003808b0056 0x56418681e71599 0xc1c136803514ce)))) (q (q (q (w 0xf4c02b81a7001e 0x17641168041000e 0x11940134035858e 0x1bc466c80350da6) (w 0x169438e87370f2a 0x8b409381f30916 0x9e0158041000e 0x943c284630569)) (q (w 0x1c743df829b0a1e 0x16943ca80070e6e 0x9c0f98da11be6 0xc340198acc804f) (w 0xc1c007815b03ce 0x69c1e9811309f2 0x5dc003809900ae 0x17640208051045a))) (q (q (w 0x8f46128c64801f 0x75449b80870126 0x18a41758023112e 0x144093800f035e) (w 0xce0128170801f 0x3e0158027001e 0x75c19683e70d05 0xd60c98310804f)) (q (w 0x1c8439380270e2d 0x39436e40278e3e 0x56403d802880af 0x123c22e80f901f6) (w 0xd24010801706a6 0x15c42e94021800e 0x10fc12384191416 0xa630c8269012e))))) (q (q (q (q (w 0xdbc014815914cd 0xe4c4bd88f50782 0x1e3c02b80210fba 0x1a12010c0070e82) (w 0x84620873907ce 0x1cea010c069000e 0x8600380211aca 0x9c01081eb0e61)) (q (w 0xd40eb8125065a 0x34c2718103000e 0x86015800f095a 0x34c01080b703e5) (w 0x86027800f0206 0x2aa432f802902b5 0x264318811309f2 0x1322013c051000e))) (q (q (w 0x4f40ad82df08f6 0x75400e8093047e 0xd4c44b8125065a 0x222c01a8023002e) (w 0x138c013862905d6 0x1440818025095a 0xac003800f0042 0x2b0c0388010801f)) (q (w 0x3c0c0802b0166 0x89450140178066 0x9a4166821102ee 0x2bc45a81a30136) (w 0xac00b800f014a 0x49407d4021809e 0x12244bd815b0106 0x126c00a806311ea)))) (q (q (q (w 0x7540e988b7107e 0x8402880b50c16 0x3c00b81810206 0x222a007c0070056) (w 0x71c021401585d6 0x2408b8014802f 0x5dc0d88192802b 0x351c00b80d309c6)) (q (w 0x542568b730092 0x3c003858b0116 0x7e003801e802f 0x86025860b107d) (w 0x45c00b8181003e 0x894166400f801e 0x70456f8182802f 0x24dc06b4027805a))) (q (q (w 0x3c31480231682 0xa61d889a68047 0x8e00780230152 0xcc03b8041009e) (w 0x56c0c6807c8057 0x18c432f80d1001a 0x60c02880990226 0x2aa4039817b02ee)) (q (w 0x272006c0070132 0xb624b82eb017a 0x264554814d0019 0xac007895b005a) (w 0x8c0b8400d8066 0x1440068041004a 0x7a401a400d8056 0x8e007815702ee)))))) (q (q (q (q (q (w 0x1dc012c0d302be 0x56a015c00f001a 0x111408984f90cbe 0xb602880990c62) (w 0xf6c00e84b10305 0xbac314889706a6 0x1c2568023005a 0x340158051001e)) (q (w 0x2a1c60b827e801b 0x3c1118837125e 0x1b7a00ec00d0302 0x2ac12580110612) (w 0x7400380050206 0x74a011c00d001e 0x440118051040a 0x74055824b0302))) (q (q (w 0x65a011c00f001a 0x221c45982bf0716 0x8c2768089160a 0x340c0801d0156) (w 0x5403b400d801e 0x3400f8015801a 0x45c00a81810042 0x3c00e8025001a)) (q (w 0x3e0848736801b 0x56061812f0615 0x3424f8011001d 0xdc395400f800e) (w 0x84a00ec007001a 0x5cc093401f801a 0x7c2d286f104d6 0x1bac37986f50dca)))) (q (q (q (w 0x3424f800f0002 0x1bd200fc223000e 0x169465c4021810a 0xa6c17481d70042) (w 0x1bcc02f801f0df6 0x3424f800f0002 0x34c25b400f800e 0x1cac39881030e82)) (q (w 0x127c00380010e76 0x40a00fc00f001a 0x34c3744021801e 0x8437d829b1912) (w 0x1c37086df001e 0x7c37a86eb0de6 0x7e04a8046801f 0x3c04c800d04e9))) (q (q (w 0x20dc01e80608043 0x26401081810dc6 0x154111801f001e 0x9d200fc00d093e) (w 0x3404c83dd0302 0x7c00c80550043 0x13e200fc00f001a 0x40c0d540238132)) (q (w 0x3c0118007003e 0x96003800d056e 0x1cdc0128289035d 0x9600680070022) (w 0x11c015c04b015d 0x340e4402d8132 0x1c440e687268067 0x5446b4035801a))))) (q (q (q (q (w 0x40c01a8099000e 0x3c00f802501a6 0x6d45448260802b 0x8945d640358482) (w 0xd201bc18110ce 0x24c61e827f03ae 0x340238181006e 0x540d78025001e)) (q (w 0x1ac3494035803e 0xe8447d88171c3a 0x16a46eb871d0ebe 0x6bc012800d0066) (w 0x3c00f80150206 0x37546f2875e804b 0x9401985a91bae 0x5408181af001a))) (q (q (w 0x221c00b4025803e 0x2eb402588b50346 0x5401a80250302 0x5600f800f001a) (w 0x340168ddd0425 0x1b5a00bc00f002a 0x139c2b285bb06c2 0x1e24081834b0f9a)) (q (w 0x1c841ef876301a6 0x3424f801f001e 0xb3200ac0150f82 0x22d40d18253195a) (w 0xac04c8bad0096 0x3400b80150302 0x6c3ca4015801e 0x5e00a800d0032)))) (q (q (q (w 0xeec36785bb0ced 0x1dfc081879f10c6 0x1c5c00b80d30f32 0x5400780070e62) (w 0x40c0f5400f803e 0x1c5c0c0827f03ae 0x7c00a80070e62 0xec00e400f801e)) (q (w 0x1b8439586850e72 0x1cba00ac00d000e 0x240634017827e 0x1c0028885001e) (w 0x34405c4019801a 0x6e08b829d1312 0x660078019000e 0x1c37e807f0335))) (q (q (w 0x640078043001a 0x2cac09686ba8033 0x45c674803f0dae 0x6439d86f500de) (w 0x660078007000a 0x343fd80bf0085 0x3a00ec00f000e 0x3324029401f8576)) (q (w 0xb345d681b103da 0x240068181196e 0x48c134801f003a 0x6600c800f000e) (w 0x6c1508d35085d 0x3e0078019000e 0x6e03b8019830a 0x9fa00ec00d0071))))))) (q (q (q (q (q (q (w 0x3c04b80ed1802 0x1bac1d181110302 0x1a0400686e50df2 0x1dc00380050036) (w 0x1c06e86e08037 0x1b8400d82cb0302 0x16003800500ee 0x1c03b801916e5)) (q (w 0x1c0004005800a 0x302000c32b001a 0x1b400a4019800e 0x34c0fe806701e2) (w 0x16a42d281af08a2 0x1cc41d487370032 0x1400680070e56 0x60068001001e))) (q (q (w 0x19c1694015803a 0x40c22880d31846 0x3437280150b4a 0x4002800f0de2) (w 0x16200ac0010dd6 0x400a800d1176 0xe001800e8003 0x5da00ac001000a)) (q (w 0x3c0f481ef0112 0x640dd88528033 0x1400a800f0206 0x169c0fc40018002) (w 0x4006805b0086 0x22ec0d94015800e 0x340008043002a 0x1e401880fc802b)))) (q (q (q (w 0x134c113823b0686 0x1fa413483c71abe 0x408b80070246 0x54006801309da) (w 0x5da009c005001e 0x56266802f02aa 0xa9c29b85a90119 0x160c0918279002a)) (q (w 0x10c15d80130fd2 0x1c0028001022e 0x1ac2000c00f001a 0x1cc43ce879f02fa) (w 0x3400384bf0e2e 0x125c00683d4800b 0x88c010863e8027 0x4e0098001001a))) (q (q (w 0x5608b8cc30001 0x4007800700b9 0x840004015802a 0xcac0098003009a) (w 0xe009800d0006 0xc06940138206 0x98c04788f68033 0x200dc00d022a)) (q (w 0x8c000401d99d2 0x1efc2498784803f 0x7c40940218b42 0x324185401f8036) (w 0x7c36880130042 0x379c40980990a7e 0x1c00c801b08fa 0x24c00240138002))))) (q (q (q (q (w 0x4c00081030056 0x1600c801d0006 0x238c04980750cc1 0x45401582030fea) (w 0x4c0018103001a 0x4c2009c0190002 0x1c443b387690536 0x5c395401b801a)) (q (w 0xc00680070e1e 0x1c942d88726802f 0x1e3c0a98360803b 0x324252401f8dba) (w 0x7400f85b10f1a 0x23cc00b85eb0036 0x4c00c80050102 0xc00680070206))) (q (q (w 0x55c0bb4005802a 0x400c815f00ca 0x600780050006 0x178400040038bb6) (w 0x3606d8000800b 0x2007c2910001 0x68400040138322 0x5e0d28000802b)) (q (w 0x200cc8dd0001 0x120c000401b8506 0x7e4888000803b 0x2010cd2f0001) (w 0x161400040238142 0xae0828000804b 0x2016c5b50001 0x2fec000402f8632)))) (q (q (q (w 0xce02280008063 0x201acbdf0001 0x7c40004037851e 0x99c0bd802a8003) (w 0x600083668073 0x4c24b80a30229 0x3c49b83428077 0x5dc00d8017066a)) (q (w 0x6e01c80490042 0x7c0eb845905d1 0x1cdc00180170032 0x1240104019800e) (w 0x7c4e38692803f 0x1efc39b801919b2 0xe400385a51b42 0x6601181f30006))) (q (q (w 0x1c004801b16e5 0x97401480268037 0xc01c8b4102ee 0xaa00fc017009e) (w 0x540e5817704ba 0x7c00c40158072 0xe6419b88b88043 0x118c33082d3083e)) (q (w 0x8408a8a5b1792 0xec00d80190006 0x7c2454021800a 0xec00d80190042) (w 0x1e5409081088033 0x37943df40198032 0x4542d284a10f0a 0xcac00280230006)))))) (q (q (q (w 0x7d4018401b8032 0x1bc43c281330d26 0xf542d284a11b42 0x6e00c80050036) (w 0xc541e4834b0201 0xdc42c180010916 0x24021800b054e 0x6c1db40018656)) (q (w 0x1400c832b0002 0x134a000c013000e 0x24dc007823d0686 0xc00b802d004a) (w 0xec0098051112e 0x122c1ea8001006a 0x3400080350026 0x2db465b40018002))) (q (q (w 0xe000801d1752 0x13442a7854b05e1 0xb345b9824b003a 0x73c017803303ea) (w 0x440038017116a 0xe00080030302 0x4400381230481 0x73c0eb82690496)) (q (w 0xac12e82bf002a 0xe00081810006 0x40018035006d 0x26) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h69 h87 h91 h95 h112 h117 h125 h128 h143
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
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
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1227,Z2173,(R u63 Z3235 63)⟩,⟨(R (R Z507 u66 66) u73 73),(R (R Z1469 u61 61) u157 157),(R Z2381 u112 112),Z3897⟩,⟨Z735,(R u98 Z1735 98),Z2699,Z3997⟩,⟨(R u91 (R u87 Z961 87) 91),(R Z1982 u167 167),Z2972,Z4125⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1303 18),Z2224,(R u63 Z3272 63)⟩,⟨Z592,Z1510,(R Z2459 u176 176),Z3919⟩,⟨Z782,Z1789,Z2795,Z4061⟩,⟨(R u87 Z1051 87),Z2019,(R u63 Z3023 63),Z4141⟩⟩,⟨⟨(R u87 (R u69 Z329 69) 87),(R (R u91 Z1388 91) u95 95),Z2265,Z3553⟩,⟨Z617,Z1541,Z2594,Z3939⟩,⟨Z805,(R u98 Z1839 98),(R Z2880 u184 184),Z4078⟩,⟨(R u82 Z1121 82),(R Z2063 u112 112),(R Z3094 u188 188),(R Z4158 u117 117)⟩⟩,⟨⟨Z398,(R u91 Z1426 91),Z2331,Z3756⟩,⟨(R Z667 u73 73),(R Z1631 u160 160),Z2655,Z3966⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1918 34),Z2927,(R Z4109 u117 117)⟩,⟨Z1202,(R u34 Z2122 34),(R u127 (R u125 Z3166 125) 127),Z1202⟩⟩⟩,⟨⟨⟨Z184,Z1242,(R Z2193 u171 171),(R u63 Z3243 63)⟩,⟨Z513,Z1479,(R u63 Z2392 63),Z3906⟩,⟨Z755,(R u98 Z1740 98),(R (R Z2724 u61 61) u181 181),Z4011⟩,⟨(R u82 Z998 82),Z1988,Z2990,Z4129⟩⟩,⟨⟨(R u69 Z277 69),(R u82 Z1323 82),Z2233,Z3318⟩,⟨Z597,Z1527,Z2499,Z3926⟩,⟨Z786,Z1799,(R Z2802 u117 117),Z4065⟩,⟨(R u18 Z1083 18),Z2027,(R u63 Z3035 63),Z4146⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2276,Z3633⟩,⟨Z628,Z1548,(R Z2619 u179 179),Z3949⟩,⟨Z811,Z1852,Z2897,(R Z4085 u112 112)⟩,⟨(R u87 Z1161 87),Z2076,Z3113,Z4162⟩⟩,⟨⟨Z402,(R u91 Z1430 91),Z2337,Z3800⟩,⟨Z700,Z1646,Z2670,Z3971⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u125 Z2943 125),Z4113⟩,⟨(R u87 Z1212 87),(R u98 Z2145 98),(R (R Z3198 u61 61) u190 190),(R u87 Z1212 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u91 Z1265 91),Z2200,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z530,(R Z1494 u95 95),(R u63 Z2399 63),Z3911⟩,⟨(R (R Z774 u95 95) u111 111),Z1751,Z2756,Z4053⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z2995,(R Z4133 u112 112)⟩⟩,⟨⟨Z288,(R u82 Z1331 82),Z2241,Z3488⟩,⟨Z605,Z1532,(R u34 (R u18 Z2551 18) 34),(R Z3931 u112 112)⟩,⟨Z791,(R u34 Z1813 34),(R u63 Z2814 63),(R Z4070 u112 112)⟩,⟨(R u18 Z1094 18),Z2040,Z3075,Z4150⟩⟩,⟨⟨(R u87 Z346 87),Z1411,(R (R Z2300 u61 61) u173 173),Z3641⟩,⟨(R u69 Z646 69),(R u63 Z1569 63),(R (R Z2642 u119 119) u123 123),Z3954⟩,⟨Z820,Z1880,(R (R Z2906 u119 119) u128 128),Z4097⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2093,(R (R Z3120 u123 123) u128 128),Z4166⟩⟩,⟨⟨(R u1 Z426 1),Z1437,Z2345,Z3848⟩,⟨Z716,(R (R Z1655 u95 95) u128 128),Z2680,Z3975⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2948,Z4117⟩,⟨(R u87 Z1216 87),(R u98 Z2154 98),(R u125 Z3208 125),(R u87 Z1216 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨(R u91 Z557 91),Z1503,Z2453,Z3915⟩,⟨Z778,Z1768,Z2778,Z4057⟩,⟨Z1021,Z2011,Z3007,(R Z4137 u112 112)⟩⟩,⟨⟨Z300,(R u91 Z1369 91),Z2253,Z3495⟩,⟨Z613,Z1536,(R u98 (R u82 Z2577 82) 98),(R Z3935 u117 117)⟩,⟨Z795,(R u98 Z1829 98),Z2859,(R Z4074 u117 117)⟩,⟨(R u82 Z1113 82),Z2047,Z3087,Z4154⟩⟩,⟨⟨Z386,(R u91 Z1421 91),(R u125 Z2319 125),Z3670⟩,⟨(R u69 Z653 69),Z1623,Z2647,Z3958⟩,⟨(R Z828 u112 112),(R (R Z1899 u97 97) u117 117),(R Z2911 u128 128),Z4104⟩,⟨Z1196,(R (R Z2114 u73 73) u97 97),(R u127 (R u125 Z3153 125) 127),Z1196⟩⟩,⟨⟨Z497,Z1446,Z2375,Z3866⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2691,Z3979⟩,⟨Z917,Z1958,Z2965,Z4121⟩,⟨Z1223,(R u98 Z2161 98),(R u125 Z3212 125),Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1228,Z2178,(R u63 Z3236 63)⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1470 u61 61) u157 157),(R u63 Z2385 63),Z3902⟩,⟨Z736,(R u98 Z1736 98),Z2710,(R Z3999 u112 112)⟩,⟨(R u18 Z981 18),(R Z1983 u167 167),Z2977,Z4126⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1316 82),Z2228,(R u63 Z3273 63)⟩,⟨Z593,Z1513,(R Z2460 u176 176),Z3920⟩,⟨Z783,(R (R Z1794 u67 67) u97 97),Z2799,Z4062⟩,⟨(R u87 (R u69 Z1052 69) 87),Z2020,(R u63 Z3024 63),Z4142⟩⟩,⟨⟨(R u69 Z330 69),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2269,Z3585⟩,⟨Z618,Z1542,Z2608,Z3940⟩,⟨Z806,(R u98 Z1840 98),(R Z2881 u184 184),Z4079⟩,⟨Z1126,Z2064,(R Z3096 u188 188),(R Z4159 u117 117)⟩⟩,⟨⟨Z399,(R u91 Z1427 91),Z2332,Z3765⟩,⟨Z671,(R Z1632 u160 160),Z2656,Z3967⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R Z2933 u61 61) u185 185),Z4110⟩,⟨(R Z1205 u23 23),(R u34 Z2125 34),(R u125 (R Z3175 u117 117) 125),(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨Z185,Z1254,(R Z2195 u171 171),(R u63 Z3244 63)⟩,⟨Z516,(R u125 Z1480 125),(R u63 Z2394 63),Z3907⟩,⟨(R Z771 u95 95),(R u98 Z1742 98),(R (R Z2726 u61 61) u181 181),Z4013⟩,⟨(R u82 Z999 82),Z1991,Z2991,Z4130⟩⟩,⟨⟨(R u69 Z281 69),(R u82 Z1325 82),Z2235,Z3325⟩,⟨Z598,Z1528,Z2511,Z3928⟩,⟨Z787,(R u34 Z1800 34),(R Z2804 u117 117),Z4067⟩,⟨(R u18 Z1087 18),Z2028,(R Z3042 u27 27),Z4147⟩⟩,⟨⟨(R u87 (R u69 Z340 69) 87),Z1394,Z2281,Z3635⟩,⟨Z630,Z1551,(R Z2620 u179 179),Z3950⟩,⟨Z814,Z1866,Z2898,Z4091⟩,⟨(R u87 Z1167 87),Z2083,Z3117,Z4163⟩⟩,⟨⟨Z403,Z1432,Z2339,Z3810⟩,⟨Z703,Z1649,Z2671,(R Z3972 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R u125 Z2944 125),Z4114⟩,⟨(R u87 Z1213 87),(R u98 Z2148 98),(R (R Z3199 u61 61) u190 190),(R u87 Z1213 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u91 Z1274 91),Z2205,(R u63 Z3265 63)⟩,⟨(R u91 Z544 91),Z1500,(R u63 Z2401 63),Z3912⟩,⟨(R (R Z775 u95 95) u111 111),Z1752,Z2762,Z4054⟩,⟨(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z3001,(R Z4134 u112 112)⟩⟩,⟨⟨Z289,(R u82 Z1332 82),Z2242,Z3489⟩,⟨Z610,Z1533,(R u34 (R u18 Z2557 18) 34),Z3932⟩,⟨Z792,(R u98 Z1826 98),(R u63 Z2817 63),Z4071⟩,⟨(R u82 Z1103 82),Z2041,Z3079,Z4151⟩⟩,⟨⟨Z353,Z1412,(R (R Z2302 u61 61) u173 173),Z3642⟩,⟨Z647,Z1606,(R Z2643 u119 119),Z3955⟩,⟨(R Z825 u112 112),(R u69 Z1882 69),(R (R Z2907 u119 119) u128 128),Z4099⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2102,(R Z3121 u123 123),Z4167⟩⟩,⟨⟨(R Z429 u137 137),Z1438,Z2362,Z3849⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),Z2681,(R Z3976 u117 117)⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R u125 Z2956 125),Z4118⟩,⟨(R u87 Z1217 87),(R u98 Z2157 98),(R u125 Z3209 125),(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨(R (R Z560 u67 67) u73 73),Z1504,(R Z2456 u176 176),Z3916⟩,⟨Z779,Z1770,Z2779,Z4058⟩,⟨Z1023,Z2013,Z3010,(R Z4138 u112 112)⟩⟩,⟨⟨Z309,(R u91 Z1370 91),Z2257,Z3496⟩,⟨Z614,Z1538,(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨Z796,(R u98 Z1836 98),Z2869,Z4075⟩,⟨(R u82 Z1114 82),Z2053,Z3091,Z4155⟩⟩,⟨⟨Z388,(R u91 Z1423 91),(R Z2324 u111 111),Z3697⟩,⟨(R u69 Z658 69),(R Z1628 u160 160),Z2652,Z3959⟩,⟨(R Z829 u112 112),Z1905,Z2912,(R Z4105 u112 112)⟩,⟨Z1197,(R (R Z2115 u73 73) u97 97),(R u127 (R u125 Z3154 125) 127),Z1197⟩⟩,⟨⟨Z498,Z1447,(R Z2376 u112 112),Z3868⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2695,Z3980⟩,⟨(R u91 (R u87 Z948 87) 91),Z1961,Z2966,Z4122⟩,⟨Z1224,(R u98 Z2163 98),(R Z3229 u128 128),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1234,(R Z2191 u171 171),(R u63 Z3241 63)⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1471 u61 61) u157 157),(R u63 Z2388 63),Z3903⟩,⟨Z751,(R u98 Z1737 98),(R (R Z2721 u61 61) u181 181),Z4005⟩,⟨(R u18 Z985 18),(R Z1984 u167 167),Z2978,Z4127⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1319 82),Z2229,(R u63 Z3274 63)⟩,⟨Z594,Z1515,(R Z2461 u176 176),Z3924⟩,⟨Z784,(R (R Z1795 u67 67) u97 97),(R Z2800 u117 117),Z4063⟩,⟨(R u87 (R u69 Z1063 69) 87),Z2021,(R u63 Z3029 63),(R Z4143 u117 117)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z2271 u112 112),Z3613⟩,⟨Z621,Z1545,(R Z2615 u179 179),Z3945⟩,⟨Z808,(R u98 Z1841 98),(R Z2883 u184 184),Z4081⟩,⟨(R u87 Z1156 87),Z2065,Z3111,(R Z4160 u117 117)⟩⟩,⟨⟨Z400,(R u91 Z1428 91),Z2333,Z3794⟩,⟨(R Z694 u142 142),Z1643,Z2664,Z3969⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),(R (R Z2934 u61 61) u185 185),Z4111⟩,⟨(R u87 Z1210 87),(R u34 Z2132 34),Z3177,(R u87 Z1210 87)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1259 u27 27),(R Z2196 u171 171),(R u63 Z3245 63)⟩,⟨Z519,(R u125 Z1482 125),(R u63 Z2396 63),Z3908⟩,⟨(R Z772 u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z4015⟩,⟨(R u82 Z1000 82),Z1997,Z2992,Z4131⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1328 82),Z2236,Z3327⟩,⟨Z599,Z1529,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3929⟩,⟨Z789,(R u34 Z1810 34),(R u63 Z2808 63),Z4068⟩,⟨(R u18 Z1088 18),Z2029,Z3071,Z4148⟩⟩,⟨⟨(R u69 Z341 69),Z1406,(R (R Z2297 u61 61) u173 173),Z3637⟩,⟨Z631,(R u63 Z1557 63),Z2630,Z3951⟩,⟨Z815,(R Z1874 u5 5),Z2901,(R Z4093 u117 117)⟩,⟨(R (R u87 Z1176 87) u95 95),Z2088,(R (R Z3118 u123 123) u128 128),Z4164⟩⟩,⟨⟨Z404,Z1433,Z2341,Z3813⟩,⟨Z711,(R Z1653 u95 95),Z2678,Z3973⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R u125 Z2945 125),(R Z4115 u112 112)⟩,⟨(R u87 Z1214 87),(R u98 Z2151 98),(R (R Z3200 u61 61) u190 190),(R u87 Z1214 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1286 u73 73) u81 81),Z2211,(R u63 Z3266 63)⟩,⟨Z545,Z1501,(R u63 Z2402 63),(R Z3913 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),Z1763,Z2767,Z4055⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),Z3003,(R Z4135 u112 112)⟩⟩,⟨⟨Z293,(R u82 Z1334 82),Z2247,Z3491⟩,⟨Z611,Z1534,(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨Z793,(R u98 Z1827 98),(R u63 Z2820 63),Z4072⟩,⟨(R u82 Z1107 82),Z2043,Z3081,Z4152⟩⟩,⟨⟨(R Z378 u136 136),Z1413,(R u125 Z2308 125),Z3644⟩,⟨Z648,Z1607,(R (R Z2645 u119 119) u123 123),(R Z3956 u117 117)⟩,⟨(R Z826 u112 112),(R u69 Z1887 69),(R (R Z2909 u119 119) u128 128),Z4101⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z459,Z1439,Z2364,Z3854⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),Z2682,Z3977⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R u125 Z2957 125),(R Z4119 u117 117)⟩,⟨(R u87 Z1218 87),(R u98 Z2158 98),(R u125 Z3210 125),(R u87 Z1218 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨Z565,Z1507,(R Z2457 u176 176),Z3917⟩,⟨Z780,Z1777,Z2793,Z4059⟩,⟨Z1032,Z2016,Z3016,(R Z4139 u112 112)⟩⟩,⟨⟨Z318,(R u91 Z1375 91),Z2258,Z3521⟩,⟨Z615,Z1539,(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z797,(R u98 Z1837 98),Z2871,Z4076⟩,⟨(R u82 Z1115 82),Z2056,(R Z3092 u188 188),Z4156⟩⟩,⟨⟨Z391,(R u91 Z1424 91),Z2329,Z3726⟩,⟨(R u69 Z659 69),(R Z1629 u160 160),Z2653,Z3960⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z2922,Z4107⟩,⟨Z1199,(R (R Z2116 u73 73) u97 97),(R u127 (R u125 Z3162 125) 127),Z1199⟩⟩,⟨⟨Z501,Z1452,(R Z2378 u112 112),Z3895⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2696,Z3987⟩,⟨(R u87 Z950 87),(R Z1979 u167 167),Z2968,Z4123⟩,⟨Z1225,Z2166,(R u63 Z3233 63),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1235,(R Z2192 u171 171),(R u63 Z3242 63)⟩,⟨Z512,Z1478,(R u63 Z2390 63),Z3904⟩,⟨Z752,(R u98 Z1739 98),(R (R Z2722 u61 61) u181 181),(R Z4007 u117 117)⟩,⟨(R u82 Z997 82),Z1985,Z2989,(R Z4128 u117 117)⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1322 82),Z2230,Z3317⟩,⟨Z596,Z1516,Z2488,Z3925⟩,⟨Z785,(R (R Z1796 u67 67) u97 97),(R Z2801 u117 117),Z4064⟩,⟨Z1076,Z2025,(R u63 Z3030 63),(R Z4144 u117 117)⟩⟩,⟨⟨Z335,(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2275 u112 112),Z3632⟩,⟨Z622,Z1546,(R Z2616 u179 179),Z3946⟩,⟨Z809,Z1850,(R Z2884 u184 184),Z4083⟩,⟨(R u87 Z1158 87),Z2070,Z3112,(R Z4161 u117 117)⟩⟩,⟨⟨Z401,(R u91 Z1429 91),Z2335,Z3799⟩,⟨(R Z695 u142 142),Z1644,Z2665,Z3970⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),(R (R Z2938 u61 61) u185 185),Z4112⟩,⟨(R u87 Z1211 87),(R u34 Z2134 34),Z3194,(R u87 Z1211 87)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u91 Z1262 91),Z2198,(R u63 Z3246 63)⟩,⟨Z525,(R u125 Z1491 125),(R u63 Z2398 63),(R Z3909 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,Z2755,Z4050⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2994,Z4132⟩⟩,⟨⟨Z287,(R u82 Z1329 82),Z2240,Z3328⟩,⟨Z600,Z1530,(R (R (R Z2539 u81 81) u97 97) u117 117),Z3930⟩,⟨Z790,(R u34 Z1811 34),(R u63 Z2811 63),Z4069⟩,⟨(R u18 Z1089 18),Z2031,Z3073,Z4149⟩⟩,⟨⟨(R u87 (R u69 Z342 69) 87),Z1407,(R (R Z2299 u61 61) u173 173),Z3639⟩,⟨Z634,(R u63 Z1563 63),(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z817,(R Z1875 u5 5),Z2904,Z4095⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2091,(R (R Z3119 u123 123) u128 128),Z4165⟩⟩,⟨⟨Z405,Z1436,Z2343,Z3823⟩,⟨Z714,(R (R Z1654 u95 95) u128 128),Z2679,Z3974⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z2946,Z4116⟩,⟨(R u87 Z1215 87),(R u98 Z2152 98),(R (R Z3201 u61 61) u190 190),(R u87 Z1215 87)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1288,(R (R Z2217 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨(R u91 Z548 91),Z1502,Z2448,Z3914⟩,⟨Z777,Z1765,Z2768,(R Z4056 u112 112)⟩,⟨(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),Z3004,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R Z299 u66 66),Z1337,Z2252,Z3493⟩,⟨Z612,Z1535,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z794,(R u98 Z1828 98),(R u63 Z2823 63),Z4073⟩,⟨(R u82 Z1109 82),Z2044,Z3086,(R Z4153 u117 117)⟩⟩,⟨⟨Z382,(R Z1415 u27 27),(R u125 Z2312 125),Z3665⟩,⟨(R u69 Z652 69),Z1620,(R (R Z2646 u119 119) u123 123),Z3957⟩,⟨(R Z827 u112 112),(R u69 Z1893 69),(R (R Z2910 u119 119) u128 128),Z4103⟩,⟨Z1182,(R (R Z2112 u73 73) u97 97),(R u127 (R u125 Z3151 125) 127),Z1182⟩⟩,⟨⟨Z462,Z1440,Z2374,Z3857⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2690,Z3978⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1955,(R Z2962 u123 123),Z4120⟩,⟨Z1222,(R u98 Z2160 98),(R u125 Z3211 125),Z1222⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1302 18),Z2223,(R u63 Z3271 63)⟩,⟨Z585,Z1509,(R Z2458 u176 176),Z3918⟩,⟨Z781,Z1780,Z2794,(R Z4060 u117 117)⟩,⟨(R (R Z1044 u5 5) u23 23),Z2018,(R u63 Z3019 63),(R Z4140 u112 112)⟩⟩,⟨⟨(R u69 Z328 69),(R u91 Z1381 91),Z2259,Z3546⟩,⟨Z616,Z1540,(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z804,(R u98 Z1838 98),Z2872,Z4077⟩,⟨(R u82 Z1120 82),(R Z2059 u112 112),(R Z3093 u188 188),Z4157⟩⟩,⟨⟨Z395,(R u91 Z1425 91),Z2330,Z3729⟩,⟨(R u69 Z664 69),(R Z1630 u160 160),Z2654,Z3965⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),Z2926,Z4108⟩,⟨Z1200,Z2117,(R u127 (R u125 Z3163 125) 127),Z1200⟩⟩,⟨⟨Z504,Z1458,(R Z2379 u112 112),Z3896⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2697,Z3995⟩,⟨(R u91 Z952 91),(R Z1980 u167 167),Z2971,(R Z4124 u112 112)⟩,⟨Z1226,Z2170,(R u63 Z3234 63),Z1226⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
