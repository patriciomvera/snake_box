import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2522920 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 4094124061) (lf 3178821) (lf 17314234374)) (node (lf 1269787) (lf 114363102478534) (lf 100066161770526) (lf 1269787)) (node (lf 1368103) (lf 6241869901) (lf 1368103) (lf 1368103)) (node (lf 97318457409704) (lf 16443662517) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 1663147) (lf 14228750536) (lf 3539291) (lf 1663147)) (node (lf 120409073901723) (lf 63228026200147) (lf 128656685744206) (lf 120409073901723)) (node (lf 15637749927) (lf 193519952724000) (lf 15637749927) (lf 15637749927)) (node (lf 3825639445) (lf 208914457788476) (lf 3825639445) (lf 3825639445))) (node (node (lf 96217938927759) (lf 15638012041) (lf 3342709) (lf 96217938927759)) (node (lf 1288047087694594062) (lf 16443449557) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 15772016811) (lf 127008761233574) (lf 15772016811) (lf 15772016811)) (node (lf 101717107957911) (lf 3522845) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 3422773267) (lf 5436448781) (lf 113259361976336) (lf 3422773267)) (node (lf 2214830105) (lf 14564368537) (lf 2214830105) (lf 2214830105)) (node (lf 1360113478899417102) (lf 15906717868) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12416524441) (lf 3457327) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 110511187435657) (lf 103916399665309) (lf 3359055) (lf 110511187435657)) (node (lf 50031738724379) (lf 113813011087502) (lf 1294366) (lf 50031738724379)) (node (lf 127005875314855) (lf 761941) (lf 127005875314855) (lf 127005875314855)) (node (lf 1466419) (lf 843831) (lf 1466419) (lf 1466419))) (node (node (lf 13758603405) (lf 15503843527) (lf 3490145) (lf 13758603405)) (node (lf 85837127663781805736280076) (lf 16309199059) (lf 128658296356966) (lf 85837127663781805736280076)) (node (lf 15637749897) (lf 15705358563) (lf 15637749897) (lf 15637749897)) (node (lf 12685058227) (lf 3227907) (lf 12685058227) (lf 12685058227))) (node (node (lf 13892968591) (lf 120410416455883) (lf 3187075) (lf 13892968591)) (node (lf 87971601793174) (lf 14564352151) (lf 87971601793174) (lf 87971601793174)) (node (lf 3288702989) (lf 128108541313192) (lf 3288702989) (lf 3288702989)) (node (lf 101167352135830) (lf 3490079) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 116560313385109) (lf 15906480331) (lf 1179664) (lf 116560313385109)) (node (lf 88521357631641) (lf 1794139) (lf 88521357631641) (lf 88521357631641)) (node (lf 96218744414351) (lf 134706483716307) (lf 96218744414351) (lf 96218744414351)) (node (lf 1414163272303001626) (lf 3162419) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 1269901) (lf 175925887434800) (lf 3539279) (lf 1269901)) (node (lf 10404224882845128286226) (lf 5436465169) (lf 119858981978166) (lf 10404224882845128286226)) (node (lf 126456052383911) (lf 121510733389981) (lf 126456052383911) (lf 126456052383911)) (node (lf 133603213615283) (lf 2007225) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 43432789811215) (lf 14027399367) (lf 3342691) (lf 43432789811215)) (node (lf 121508719730829) (lf 7852433491) (lf 121508719730829) (lf 121508719730829)) (node (lf 1342104577880981547) (lf 128108608643271) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12416622741) (lf 3482023) (lf 12416622741) (lf 12416622741))) (node (node (lf 6493974569610265067656) (lf 15772262603) (lf 3416479) (lf 6493974569610265067656)) (node (lf 1318945) (lf 14497235094) (lf 1318945) (lf 1318945)) (node (lf 12684992683) (lf 129758144512202) (lf 12684992683) (lf 12684992683)) (node (lf 3825655861) (lf 3227941) (lf 3825655861) (lf 3825655861))) (node (node (lf 30238650343447) (lf 14832738445) (lf 119856968712216) (lf 30238650343447)) (node (lf 88521290514584) (lf 1558296054712582170) (lf 88521290514584) (lf 88521290514584)) (node (lf 96218677297294) (lf 134156727894226) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816351084699) (lf 3522875) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1400975) (lf 178126521466952) (lf 3359067) (lf 1400975)) (node (lf 12550643867) (lf 114912791199888) (lf 119859250413626) (lf 12550643867)) (node (lf 3825606697) (lf 121510263619740) (lf 3825606697) (lf 3825606697)) (node (lf 133053390684339) (lf 15638143161) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 43433863667727) (lf 14564335817) (lf 3309933) (lf 43433863667727)) (node (lf 8117414155484147122316) (lf 14832804051) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12550774955) (lf 127558852821190) (lf 12550774955) (lf 12550774955)) (node (lf 3825655859) (lf 3244315) (lf 3825655859) (lf 3825655859))) (node (node (lf 7674638256168252833928) (lf 15772377291) (lf 83572547584016) (lf 7674638256168252833928)) (node (lf 2214846489) (lf 5973385241) (lf 2214846489) (lf 2214846489)) (node (lf 12684992653) (lf 1941613) (lf 12684992653) (lf 12684992653)) (node (lf 12416639157) (lf 3211559) (lf 12416639157) (lf 12416639157))) (node (node (lf 100066162573463) (lf 1504246261309063238) (lf 102265050841116) (lf 100066162573463)) (node (lf 1417385) (lf 120960977617050) (lf 1417385) (lf 1417385)) (node (lf 3288719377) (lf 2007157) (lf 3288719377) (lf 3288719377)) (node (lf 102816283967642) (lf 3473729) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 2617434119) (lf 499765) (lf 3195205) (lf 2617434119)) (node (lf 32437673631771) (lf 936862535504150670) (lf 113260301500446) (lf 32437673631771)) (node (lf 10847144912192706764806) (lf 761947) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 97318457409680) (lf 134706416484532) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 909820593553129612) (lf 1630279) (lf 3318163) (lf 909820593553129612)) (node (lf 14698373275) (lf 63228026183699) (lf 1687630) (lf 14698373275)) (node (lf 12416589993) (lf 1859683) (lf 12416589993) (lf 12416589993)) (node (lf 7852204085) (lf 3162371) (lf 7852204085) (lf 7852204085))) (node (node (lf 113810124972175) (lf 1663051) (lf 3162487) (lf 113810124972175)) (node (lf 1288047087694561294) (lf 16443482325) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 15772115115) (lf 15638257865) (lf 15772115115) (lf 15772115115)) (node (lf 101717107859607) (lf 3359007) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 5570256915) (lf 7315496973) (lf 119856431841296) (lf 5570256915)) (node (lf 270365) (lf 1777865) (lf 270365) (lf 270365)) (node (lf 1360113478899384334) (lf 15906472108) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 833265998702641304) (lf 3506479) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 109961364504713) (lf 103916399599773) (lf 3408207) (lf 109961364504713)) (node (lf 50029859659795) (lf 1712209) (lf 1425454) (lf 50029859659795)) (node (lf 127005875364007) (lf 761933) (lf 127005875364007) (lf 127005875364007)) (node (lf 11289920813158069854226) (lf 205616325640246) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 1171471) (lf 126457663258823) (lf 3514795) (lf 1171471)) (node (lf 121508719730843) (lf 16309248211) (lf 1884262) (lf 121508719730843)) (node (lf 8560118009301034123400) (lf 16242229475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12148170901) (lf 3293443) (lf 12148170901) (lf 12148170901))) (node (node (lf 113811198828687) (lf 129206509478091) (lf 3219847) (lf 113811198828687)) (node (lf 87971601793166) (lf 14564253847) (lf 87971601793166) (lf 87971601793166)) (node (lf 7315267629) (lf 1925227) (lf 7315267629) (lf 7315267629)) (node (lf 101167352037526) (lf 3522847) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1237015) (lf 14832771277) (lf 85772107743256) (lf 1237015)) (node (lf 88521357631633) (lf 1558296054712647754) (lf 88521357631633) (lf 88521357631633)) (node (lf 96768768688294) (lf 134706483716275) (lf 96768768688294) (lf 96768768688294)) (node (lf 1414163272302936090) (lf 3359035) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 1400973) (lf 175925887434784) (lf 3162451) (lf 1400973)) (node (lf 10404369013426366930962) (lf 114912858316945) (lf 126456051843126) (lf 10404369013426366930962)) (node (lf 126456052433063) (lf 121510666338508) (lf 126456052433063) (lf 126456052433063)) (node (lf 133603213631667) (lf 16443449529) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 43433863553039) (lf 14564270279) (lf 3359083) (lf 43433863553039)) (node (lf 6936696433977169445004) (lf 7852466261) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 128108608643239) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443220149) (lf 3514795) (lf 16443220149) (lf 16443220149))) (node (node (lf 7674566190327676371080) (lf 129207314800843) (lf 3506557) (lf 7674566190327676371080)) (node (lf 2214846493) (lf 14497136790) (lf 2214846493) (lf 2214846493)) (node (lf 15906218155) (lf 129758144512170) (lf 15906218155) (lf 15906218155)) (node (lf 3825655833) (lf 3260709) (lf 3825655833) (lf 3825655833))) (node (node (lf 10671562903) (lf 8707854109071898132620) (lf 126454038577176) (lf 10671562903)) (node (lf 88521290481808) (lf 1558295504352788506) (lf 88521290481808) (lf 88521290481808)) (node (lf 1450033) (lf 134156727894194) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 3350935) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1663119) (lf 1679561) (lf 3391835) (lf 1663119)) (node (lf 14698127515) (lf 114912791167120) (lf 126456320278586) (lf 14698127515)) (node (lf 11879653543) (lf 193520221225040) (lf 11879653543) (lf 11879653543)) (node (lf 3825639475) (lf 134155989614776) (lf 3825639475) (lf 3825639475))) (node (node (lf 10671497359) (lf 15638077641) (lf 3285391) (lf 10671497359)) (node (lf 8117414157133615890572) (lf 16443416787) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15772000427) (lf 127558852821158) (lf 15772000427) (lf 15772000427)) (node (lf 3825655847) (lf 3293467) (lf 3825655847) (lf 3825655847))) (node (node (lf 1812127763) (lf 1053962173398221003) (lf 85771570872336) (lf 1812127763)) (node (lf 2214846481) (lf 5973286937) (lf 2214846481) (lf 2214846481)) (node (lf 15906349229) (lf 7315742797) (lf 15906349229) (lf 15906349229)) (node (lf 12416639145) (lf 3326251) (lf 12416639145) (lf 12416639145))) (node (node (lf 1253401) (lf 1504246261309063182) (lf 113260167282716) (lf 1253401)) (node (lf 1482921) (lf 120960977551514) (lf 1482921) (lf 1482921)) (node (lf 11215841098488869093392) (lf 7852679221) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1548349) (lf 3506497) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 4764917767) (lf 499757) (lf 3293509) (lf 4764917767)) (node (lf 50029859676187) (lf 114363102478478) (lf 126454441230366) (lf 50029859676187)) (node (lf 100617059377319) (lf 6241869853) (lf 100617059377319) (lf 100617059377319)) (node (lf 97318457376912) (lf 942183) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 10537279629) (lf 13893181639) (lf 3375457) (lf 10537279629)) (node (lf 1286173) (lf 1522279351851835410) (lf 126458467762266) (lf 1286173)) (node (lf 11879653513) (lf 194621209362531) (lf 11879653513) (lf 11879653513)) (node (lf 7852236853) (lf 3195139) (lf 7852236853) (lf 7852236853))) (node (node (lf 11745353871) (lf 50033081294923) (lf 3252619) (lf 11745353871)) (node (lf 720663361889681550) (lf 14832803989) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 3288703019) (lf 15638257833) (lf 3288703019) (lf 3288703019)) (node (lf 100617327796375) (lf 3408159) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 15944596496403) (lf 14027432139) (lf 126453501706256) (lf 15944596496403)) (node (lf 270361) (lf 14564270233) (lf 270361) (lf 270361)) (node (lf 1360112928808026126) (lf 1990771) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1531963) (lf 3522863) (lf 1531963) (lf 1531963)))) (node (node (node (lf 109962438312073) (lf 103915929829532) (lf 3457359) (lf 109962438312073)) (node (lf 50031738740763) (lf 5436465229) (lf 102266795671606) (lf 50031738740763)) (node (lf 100067236446375) (lf 761885) (lf 100067236446375) (lf 100067236446375)) (node (lf 102816619602099) (lf 2007273) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43431850270727) (lf 1646665) (lf 3539297) (lf 43431850270727)) (node (lf 121508719763613) (lf 133055538430163) (lf 1917034) (lf 121508719763613)) (node (lf 1400875) (lf 16242262243) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 3326211) (lf 16443154611) (lf 16443154611))) (node (node (lf 927837191354318991) (lf 13893214411) (lf 3375485) (lf 927837191354318991)) (node (lf 87971601760398) (lf 14161600663) (lf 87971601760398) (lf 87971601760398)) (node (lf 7315365933) (lf 59930564976683) (lf 7315365933) (lf 7315365933)) (node (lf 100617260679318) (lf 3178789) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 17044108140563) (lf 15906513101) (lf 86871619387416) (lf 17044108140563)) (node (lf 88521357598865) (lf 12765561280206010400794) (lf 88521357598865) (lf 88521357598865)) (node (lf 96768768688270) (lf 134706483585203) (lf 96768768688270) (lf 96768768688270)) (node (lf 103916399648939) (lf 3391803) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1663117) (lf 175925887369248) (lf 3277139) (lf 1663117)) (node (lf 10671595675) (lf 114912858284177) (lf 128655075131446) (lf 10671595675)) (node (lf 1384489) (lf 121510666338460) (lf 1384489) (lf 1384489)) (node (lf 102266796671155) (lf 1908953) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 25840603750407) (lf 15638012103) (lf 3457387) (lf 25840603750407)) (node (lf 8117288054694580748428) (lf 5973385237) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11745468587) (lf 128108608413863) (lf 11745468587) (lf 11745468587)) (node (lf 9002857885867424759956) (lf 3547567) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 7674638247921714299016) (lf 14698537163) (lf 3539325) (lf 7674638247921714299016)) (node (lf 2214846493) (lf 14094483606) (lf 2214846493) (lf 2214846493)) (node (lf 12685025453) (lf 129758144315562) (lf 12685025453) (lf 12685025453)) (node (lf 3825639449) (lf 3309861) (lf 3825639449) (lf 3825639449))) (node (node (lf 12282175639) (lf 1695823) (lf 1245208) (lf 12282175639)) (node (lf 88521156264080) (lf 120960977617098) (lf 88521156264080) (lf 88521156264080)) (node (lf 3288719405) (lf 134156727763122) (lf 3288719405) (lf 3288719405)) (node (lf 103366643826842) (lf 3375425) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1400987) (lf 1745097) (lf 3473755) (lf 1400987)) (node (lf 12550660251) (lf 114912656949392) (lf 1523770) (lf 12550660251)) (node (lf 12416524455) (lf 193520221224992) (lf 12416524455) (lf 12416524455)) (node (lf 7852171315) (lf 208914994790492) (lf 7852171315) (lf 7852171315))) (node (node (lf 11745239183) (lf 14027399305) (lf 3482023) (lf 11745239183)) (node (lf 1302559) (lf 14295916693) (lf 1302559) (lf 1302559)) (node (lf 12550791339) (lf 1044962122311188646) (lf 12550791339) (lf 12550791339)) (node (lf 3825655831) (lf 3391773) (lf 3825655831) (lf 3825655831))) (node (node (lf 3422740499) (lf 1679437) (lf 86871082516496) (lf 3422740499)) (node (lf 2214846481) (lf 1549287205720621080) (lf 2214846481) (lf 2214846481)) (node (lf 1433647) (lf 7315742765) (lf 1433647) (lf 1433647)) (node (lf 12416639129) (lf 3359023) (lf 12416639129) (lf 12416639129))) (node (node (lf 88520954929289) (lf 1504246261309030414) (lf 119857237147676) (lf 88520954929289)) (node (lf 1482925) (lf 120410617757850) (lf 1482925) (lf 1482925)) (node (lf 97318524526737) (lf 1675403390463148084) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124061) (lf 3522881) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 92919001391241) (lf 499741) (lf 3342661) (lf 92919001391241)) (node (lf 50029725442067) (lf 114363102445710) (lf 128653464518686) (lf 50029725442067)) (node (lf 127005338443943) (lf 6241869853) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318323159184) (lf 942135) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 11611021453) (lf 15503794375) (lf 3408225) (lf 11611021453)) (node (lf 85837127663781805736280084) (lf 14698586323) (lf 1785946) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 133606435250403) (lf 15637815465) (lf 15637815465)) (node (lf 12416622771) (lf 3219847) (lf 12416622771) (lf 12416622771))) (node (node (lf 13892837519) (lf 58829979639883) (lf 3277175) (lf 13892837519)) (node (lf 720663361889681550) (lf 16443416725) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094009387) (lf 15638012073) (lf 4094009387) (lf 4094009387)) (node (lf 101167352135846) (lf 3473695) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 99516339658901) (lf 14832738507) (lf 128652524994576) (lf 99516339658901)) (node (lf 270353) (lf 1777817) (lf 270353) (lf 270353)) (node (lf 97318524510375) (lf 64329148424243) (lf 97318524510375) (lf 97318524510375)) (node (lf 1414163272303001642) (lf 3211569) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 1171597) (lf 4094107697) (lf 3490127) (lf 1171597)) (node (lf 50031738707987) (lf 5436465225) (lf 113261912113206) (lf 50031738707987)) (node (lf 126455515512999) (lf 121510733455517) (lf 126455515512999) (lf 126455515512999)) (node (lf 133602945179827) (lf 2007257) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 25840603766799) (lf 5973352521) (lf 3309923) (lf 25840603766799)) (node (lf 121508719730837) (lf 5973385299) (lf 1982578) (lf 121508719730837)) (node (lf 58827831894059) (lf 1892455) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685090997) (lf 3350935) (lf 12685090997) (lf 12685090997))) (node (node (lf 114910844690577) (lf 14698520779) (lf 3391869) (lf 114910844690577)) (node (lf 87421510402190) (lf 14497235142) (lf 87421510402190) (lf 87421510402190)) (node (lf 11879686315) (lf 1630361895557480490) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 3195173) (lf 1515577) (lf 1515577))) (node (node (lf 17044108140551) (lf 15906611405) (lf 100065759117336) (lf 17044108140551)) (node (lf 88521223381137) (lf 1558296054712647706) (lf 88521223381137) (lf 88521223381137)) (node (lf 96768768655502) (lf 133605898215603) (lf 96768768655502) (lf 96768768655502)) (node (lf 103916399648923) (lf 3506491) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 1269903) (lf 175925618933792) (lf 3211609) (lf 1269903)) (node (lf 102815008792731) (lf 114912791199944) (lf 1490998) (lf 102815008792731)) (node (lf 3825541159) (lf 121510666272924) (lf 3825541159) (lf 3825541159)) (node (lf 133053122248883) (lf 1908921) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 43433863536647) (lf 13490512009) (lf 3244397) (lf 43433863536647)) (node (lf 8117414157133615939724) (lf 14564368595) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 127008828350631) (lf 129204361732267) (lf 129204361732267)) (node (lf 1499191) (lf 3383707) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252850316) (lf 15772278987) (lf 3383707) (lf 7674638256168252850316)) (node (lf 2214846489) (lf 1777753) (lf 2214846489) (lf 2214846489)) (node (lf 15906250925) (lf 129207784521898) (lf 15906250925) (lf 15906250925)) (node (lf 3825541145) (lf 3326245) (lf 3825541145) (lf 3825541145))) (node (node (lf 12282224791) (lf 44535523139599) (lf 86871887822876) (lf 12282224791)) (node (lf 160532187676712) (lf 990912328639266970) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288719401) (lf 133605831098546) (lf 3288719401) (lf 3288719401)) (node (lf 103366643761306) (lf 3408193) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1663131) (lf 1745101) (lf 3490139) (lf 1663131)) (node (lf 14698143899) (lf 1728595) (lf 119860592590926) (lf 14698143899)) (node (lf 11342766217) (lf 193520221159456) (lf 11342766217) (lf 11342766217)) (node (lf 4094107701) (lf 208914994659388) (lf 4094107701) (lf 4094107701))) (node (node (lf 13892722831) (lf 15638143177) (lf 3309941) (lf 13892722831)) (node (lf 1288047087694594070) (lf 14832836821) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 129205167055019) (lf 127558852591782) (lf 129205167055019) (lf 129205167055019)) (node (lf 3691405351) (lf 3490077) (lf 3691405351) (lf 3691405351))) (node (node (lf 5570224147) (lf 7315529805) (lf 102264245534736) (lf 5570224147)) (node (lf 270367) (lf 1777877) (lf 270367) (lf 270367)) (node (lf 1360113478899417126) (lf 1639370194860736556) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12416622745) (lf 3408175) (lf 12416622745) (lf 12416622745))) (node (node (lf 7969822190145161560200) (lf 1504245711217672206) (lf 1277980) (lf 7969822190145161560200)) (node (lf 12081004712) (lf 1810525) (lf 12081004712) (lf 12081004712)) (node (lf 97318524493969) (lf 16443662549) (lf 97318524493969) (lf 97318524493969)) (node (lf 499771) (lf 3547567) (lf 499771) (lf 499771))))))
set_option maxRecDepth 65536 in
private def p2522920 : Prog := (q (q (q (q (q (q (q (q (q (w 0x882258c2ab059d 0x8c414244b38472 0x115c1e144b58512 0x2fc25cc3f5096f) (w 0x12f622b83f48977 0x12fe05f84b90429 0xa12260c08d017d 0xed41fe44c38526)) (q (w 0x85c1d983fa87fb 0xc9c19c43c98792 0xb961728220898b 0x1092263c45707b9) (w 0x115c1f544c9896e 0x101421183d487d7 0x4740e444cb81ee 0xf7625e83dc899b))) (q (q (w 0xbd2267c1cf0391 0x99425944d18556 0xa1a26ac28709a7 0xa5411044d78036) (w 0xed41e542938526 0xf2e09681f6852b 0x11fa26cc19303e5 0xf1a26dc4a7060a)) (q (w 0x11fa26ec3e1087a 0x23406044df83fa 0xa22271c0df09c3 0x11241f444d589aa) (w 0x62e07b818b079a 0x8421f4c077019d 0x8e416944e583fe 0x137406044e78462)))) (q (q (q (w 0x36403880c289d3 0x13ae0d3819481b3 0x58a276c3eb07e9 0xf1c1d8c3b107c2) (w 0x42c19d43e18186 0x85425c80c289df 0x113c228842689e3 0xe9c20b82dc89e7)) (q (w 0xe9e03980c885bb 0x113220bc0730199 0x10ac21444f5876e 0x13e618f83fb09ef) (w 0x10f420644fb842a 0xf8c215840e881b 0xf0e27a83c287c7 0xfda207c4c9063d))) (q (q (w 0x85227ac44f08a2 0x10a621483b307f6 0x109427ec4570831 0xece1d983ee89ff) (w 0xf14280c45107d9 0xece1d9841e8a07 0xa02074c0e9074d 0xb8417245058452)) (q (w 0xb961d883f885c3 0xf921d8c18903d1 0x4d40b643e5876a 0x141e08581cc87f3) (w 0x5b2227c451089d 0xebc1eb45098096 0x68426543af81ee 0x5c0b841a18432))))) (q (q (q (q (w 0x132e02280ca87af 0x7ca285c2cd0511 0x143e0fa850d803a 0x33a288c01903f1) (w 0x102413e4513808a 0xd4a1dbc425076e 0xb9410a4515864e 0x102622b840885cb)) (q (w 0x114420d4517884a 0x146e11282868a33 0x100a28ec40d078d 0xa0216ec21905ba) (w 0x5c2201c2870036 0xf24061451f8216 0x148609e816c8793 0x148e0a8815b06a9))) (q (q (w 0xa72292c26d06c5 0x10ca293c21d043e 0x13d4109443388ae 0xa9e153822088af) (w 0x14a60d381af03e9 0x14ae10984ed03d1 0xf341d1c4490745 0x852296c0f70002)) (q (w 0xf7a1eec16107ba 0xc621f6c3ed08a2 0x13b40f5452f8572 0xed61da83f089db) (w 0xd5a1f8c3eb0899 0xa22298c01d003e 0x6c1ab453384a6 0x5540b645358032)))) (q (q (q (w 0x46c0b6453782a2 0x14ee00e81708a73 0x104e20084490825 0x122c29ec17908d1) (w 0x150615582fc8a7f 0xa22266c4cd021d 0x5c14245438452 0x151e15f82208a8b)) (q (w 0x61a2a4c26705f1 0x3e40c1454b81fa 0x11c2854183830a 0x142e0258288830b) (w 0x7322a6c11d021d 0xe8c200454f899a 0x7321d1c2190002 0x64c0fc44018326))) (q (q (w 0x154e214831c8aa3 0xc5618a821f062d 0xb4218bc01f0511 0xb0c1b845558556) (w 0x156612982808aaf 0x156e135827100a9 0xdda2a4c54905f9 0x11441e2455d8326)) (q (w 0x91612283a28abf 0xe8e11d8231067d 0x158617c801f05e9 0x322b1c2070425) (w 0x157c20d4237846e 0x23417884c10837 0x10d421e841c8abf 0x10d6123834f05d6)))))) (q (q (q (q (q (w 0x10f606084c90641 0x162264c083017d 0x8a416a4565801a 0x15a618182f08acf) (w 0x151229cc53902e1 0x13fc18e4545803e 0x3b4066456b85de 0x15be0c983728adb)) (q (w 0x31601d80ed0189 0xc72076c1430aa1 0x101c10c4571884e 0x15ce02380ce880f) (w 0xc7a27ac4f50741 0xdfc1b845758516 0x15e611582ce8aef 0xcea2bdc10f038d))) (q (q (w 0xdca2bec3450212 0xd522bfc381031e 0xe4c0e445818486 0x160e0ee81ca8727) (w 0xdd22c2c1210691 0xbc20c7c381031e 0x101410c4587811a 0x9ec28b831e880b)) (q (w 0x8622c4c0310a2f 0xedc19042198826 0x104e215841e876f 0xd4220cc4bd0831) (w 0x8a4167441f8042 0xfc61f8839e897b 0x107e28a8327083d 0x22c5c11f0019)))) (q (q (q (w 0xeb400043ab8756 0xe961d28000875b 0x3da000c3a90001 0xf3c07b43a9879a) (w 0xf3e1e880f6879b 0x3da1e8c3d301ed 0x111c1c540f787aa 0xe2e221838a87a7)) (q (w 0xefa1dec4510779 0xffc1e043bf8856 0xe2e224838a8783 0xf321d2c44b0749) (w 0x111400043cd8896 0xf3e22283ce8003 0xeea1e8c43b07a1 0x108c1d543bb8846))) (q (q (w 0xf5621184048757 0xeb21edc3f307b5 0x70427543ad87e6 0xffe0fe821287e7) (w 0x155a202c41b0181 0x147406044238572 0x81610283ae8857 0x143a21dc2290805)) (q (w 0xa7c1ba44438326 0x9ea223c189088b 0x624267442b8856 0x91615182448893) (w 0x10e2151c40d04fd 0x5360a6835f07aa 0xa9221cc0e30aa5 0x39410942198432))))) (q (q (q (q (w 0x114615682ce8897 0xbba1afc43706bd 0x89c19c4437853e 0x13ae1938350899f) (w 0xdc22abc22705a5 0xbea160c2c10552 0x13cc18e458d8136 0x26c2a0458f873e)) (q (w 0x28c12c82fa8b23 0x10e60fe84388b27 0x7e40fb81a9032d 0x103e20780be832f) (w 0x71a2cac09903ed 0xebc22045978326 0xc4418782208883 0xc7c27983a08b33))) (q (q (w 0x662279c30d0402 0x166e0e681cb034e 0x167611382e305a5 0x882269c2b709a5) (w 0x133a2cfc2e305be 0x9ac25944cf8686 0x7fc10944b3857e 0xb4c19a81ca8b43)) (q (w 0x16960ff82148b47 0x154a122c2a10489 0xe4c1b942a183fe 0x115e22b839e8727) (w 0x7d22d3c26b0441 0x6441ba45a98326 0x64c2bd45ab8702 0x16b619384ce8af7)))) (q (q (q (w 0x32a2d7c2290671 0xf341f345b18086 0xfc144417b82f6 0xf9e12b8288879b) (w 0x135c28245b3807e 0x6ce0d981f489af 0x11422dac59905f5 0x62a2dbc21d044a)) (q (w 0x90c142418b8336 0xf5421f837c8337 0x16e61338546887f 0x10fa1bec44106f9) (w 0xa120d2c1a50566 0xaa42bb444184ae 0xe840d2839c8aef 0x64c2668400834b))) (q (q (w 0x130e12584c28803 0x652266c2250805 0xadc15645bb8352 0xece1d981ea8b7b) (w 0x32a2dfc08905dd 0xc0c15045c1812a 0x170e09e81f68543 0x52413082b50341)) (q (w 0x52605480a70232 0x154a0d0c03b0b81 0x124a130c207061a 0x88c1db42b5870a) (w 0xede16882d505ae 0x1692249c13f03f1 0x16922e2c30309f2 0x97c1d044f589ea))))))) (q (q (q (q (q (q (w 0x82c10480fe8b8f 0x84c0d1839e8b93 0x13b42d241a38406 0x22c1d544ed83fe) (w 0xc7c27f82ec8117 0x10e6182843885db 0x3de0ba817701ed 0x172e0fb81a903f1)) (q (w 0xb022e6c13f03ed 0x12414442c1864e 0xc7427f82ea8b9f 0x15c092823689ff) (w 0xe041b9423780a6 0x41c0b545d18322 0x17560d4820c8ba7 0xae42d345d782aa))) (q (q (w 0x8c42d3c2fd05f6 0xdc40d681948463 0x134c16945d986ee 0x8cc11544d3850e) (w 0xdda2edc2d505a2 0x6b41bb45dd8556 0x14b22efc2ab06e2 0x6541bb452d828e)) (q (w 0x65a1bbc2ab0bbe 0x42c0e54197827a 0x444114850a8bbf 0x5bc0b6811d0042) (w 0x48408641118096 0xd8a090c3390682 0xfb40f3433984de 0x142e114834087db)))) (q (q (q (w 0x8c614482310509 0x4822f0c2270441 0x6640e445e38452 0x166c08780fb023a) (w 0x894135829c8bcb 0x159a2f3c289050a 0x134e114854309a6 0xd8a2f4c229067d)) (q (w 0x139c26645eb82b6 0x66e145819a899b 0x1960438065014d 0x21e1a9826906ad) (w 0x29e019803908b9 0x29c241802f08c1 0x1224041847e814f 0x17ac0fb4269893a))) (q (q (w 0xe6a230c08706a6 0x7e2273c2390476 0x5c0b645eb8142 0xcea2f7c1f70bdb) (w 0x6bc0f945f1864e 0x48c08e816a8be7 0x4cc29b81f68beb 0x17ce0d385f28bef)) (q (w 0x33a2fcc2910945 0x102413d453b8a76 0x9e612382788bf7 0x10722fec24704f5) (w 0xa8e17582230546 0x7da050c0a103ed 0x17fe04e80cb0032 0x1112300c01b0a81))))) (q (q (q (q (w 0x1e4168444586f2 0x4f401e816c8c07 0x163612c858c8c0b 0xa6614c821b0535) (w 0x4742fa801902dd 0x91c178429b8246 0x8fc11984c48c0f 0x18261a2833a898b)) (q (w 0x182e0d6836d0331 0x15e21a4c23b0691 0xfa2306c2cf046a 0x640b5460f808a) (w 0x184e0cc81c68c23 0xfa2308c61102dd 0x1142904615813a 0x37c073845c8a43))) (q (q (w 0x186609683548c2f 0x98230dc26d06a9 0xb8c2db426181c6 0x187611582d28b6f) (w 0x170230fc01d0bd9 0x21c1b145c1808a 0x91c1a7462186a6 0x906120800c8c47)) (q (w 0x165a312c0750391 0x3fa313c57b0236 0xaec1c14629831a 0x17be09f85ee8c57) (w 0x18a2316c06f0759 0x18be0fc81f70416 0xb4416a82330a8d 0x64c0c683828467)))) (q (q (q (w 0x7e400b85368707 0x55c1a9454783e6 0x42c0e346318c42 0x6401082848c67) (w 0xbbc222839e8c6b 0x12041c48484888b 0x7640ed80fe8903 0x6ce0d9856e890b)) (q (w 0x18de00e80210a81 0x138431cc08308f9 0x23431c463b8182 0x18f6123855e8c73) (w 0x18fe044808d08ed 0x123a320c08508f1 0x332247c4950bfa 0xf8c13d449580ee))) (q (q (w 0x8cc17c43e382c2 0x12c22fec2ab0a92 0x183211fc235047e 0x108c258833104aa) (w 0x150411f82210b72 0x8fe15582f90a92 0x84a2dcc3910add 0xf82306c1d301ae)) (q (w 0xbc1e446438072 0x4940c0464582f2 0xdd2092c05700a6 0xecc17841818326) (w 0x192617f80b68c8f 0x101a102c2030409 0x57a184c30b0612 0xd9430943ed87da)))))) (q (q (q (q (q (w 0x151e09e85468c27 0x5b2325c0410195 0xf41fc464d8282 0x193e024816c87f3) (w 0xd7a304c1070c11 0x1464222435f879e 0xc0c20743cf889e 0x6e40f4440f811a)) (q (w 0x6fc0f344458426 0x6fe26383eb02be 0x13940dc81bb07d9 0x6fe0ff81bf07ea) (w 0xf3a1f6c4dd02c1 0x8c2328c303011a 0x194e1ab8535003a 0xec604683b10ca1))) (q (q (w 0xd522c3c2470b0d 0x62a328c14f02ae 0x1860f581e700c2 0x18ba0c5c13d0b29) (w 0x171c1ea46558132 0x5920e8c1d101ee 0x14e226ec0c309ba 0xc0c1cf45c78092)) (q (w 0x11ee103847a8caf 0xcfa2fcc5f908d1 0xd40454659868a 0x196e1618382806b) (w 0x30a32ec17d02d9 0x4140b7465f8072 0xcc1ee466182fe 0x9641aa466382f2)))) (q (q (q (w 0x199e103847e8ccb 0x19a623f8085094d 0x85c08081cf0395 0x1d42c1466b82c6) (w 0xe7c12f814c8b07 0x199c109414d873a 0x14041fa844484bf 0xcea222c3c5096e)) (q (w 0xee4048466d823a 0x116a000c0630002 0xbba031c0e301ce 0x43a048c2f1048a) (w 0x53c07f410f823e 0x9161c382b4829f 0x12b215ac0830181 0x12a21dcc49d025e))) (q (q (w 0x35426444a9870a 0x4ae080812a81ab 0x11b2337c0e508e9 0x11ca338c0df01ca) (w 0x11fa237c46f0712 0xcc2314473861a 0xb140344673893e 0xd52059c0b3016e)) (q (w 0x23422f42c58a4a 0x30c05f802f08c6 0x19de04d82f68ceb 0xa1a33cc04f04e5) (w 0xe14255467b807e 0x17ea33fc4af0cfb 0xb4a2fdc4250522 0x50c1ab46818452))))) (q (q (q (q (w 0x135611484d48d07 0x11f22c8c2590b21 0x7d2342c4c90982 0x13a40b046878132) (w 0x1a2604a80c889d3 0x33224ac03b0929 0x17f2345c0c9002e 0x1dc345468d813e)) (q (w 0x15c11e800c8d17 0x4a4120423d80a2 0xfe60be83f88483 0x6ca0d0c0eb0341) (w 0x36c32241b3831a 0x54e0a980fe8c8b 0x16fa310c15b0c41 0xfac27e81e9088e))) (q (q (w 0x80404181e8888f 0xa2c22085f88b7f 0x95c16284408d1f 0x11060828610858b) (w 0x18dc0b685ed0c01 0x193601e864c8c03 0xd5414281570a49 0x50412b804902da)) (q (w 0xa16020856c82af 0x7d409681fb07b9 0xd942f2469183f2 0x38c06f84768bcb) (w 0x1a5606f84828d27 0x2e2004c00900a5 0xadc30e40538356 0x6ae2ed82ad043a)))) (q (q (q (w 0x50429a863102d9 0x39c0728458856f 0x1a5e211831288b3 0x1a6628081ff0761) (w 0xfbc109844903d1 0x27c2b943ef87f6 0x15ce09e81f88893 0x18540c9809d0a21)) (q (w 0xa1603982848a23 0x96a2f0c5e10961 0x4641e8425b84ce 0x16940d18145082a) (w 0x84c1cf82b1054a 0xa9604682ee828b 0x187220ac4c10836 0x34418f461580ee))) (q (q (w 0x1a6e20983ee8c3b 0x35c235469d80d6 0x22410086468d3f 0x1a22350c2470403) (w 0x11ba344c0d100e6 0xd741be40e581ca 0x195c1d081190562 0xa840ff81a30b42)) (q (w 0x10b41fe824705d6 0x109c227842509fa 0x17c0a242a1863a 0x130415281ff03d6) (w 0x113c1508487011a 0xff414a83b509fa 0xc742168425084e 0x51606f848880bf)))))))) (q (q (q (q (q (q (q (w 0x122202fc4a700be 0x12ea158c4a70b0e 0xc4a237c60d00e2 0xc7a2c3c21b043a) (w 0x17ee14880330bf6 0x107c193826f0d2d 0x183601c848a883f 0xece04683b30549)) (q (w 0x10fa34bc3890921 0xa8417682b3051e 0x3442e042ed848e 0xde41ba829f05da) (w 0xe7c0c4819d06b6 0x113424581e90742 0x108427e812f076a 0xd9412386070c8e))) (q (q (w 0xa3c10c419d895a 0x13dc175831f05db 0x10fe1fa83fb09fa 0x16940d1811906f9) (w 0xa84159843f0b42 0xe7c1ad835d048e 0xa34176435b8742 0x13dc175831f055e)) (q (w 0xd6c226845309fa 0x19ba176c2470542 0xd9417680d1074e 0x674040808f095a) (w 0x7a2047c1ff0946 0x130417683b500ba 0x1a6406f8421078a 0xd9424482b1011a)))) (q (q (q (w 0x23c251805d895a 0xbfc18a841f03fe 0x6761c484aa811f 0x161c30a82ed892e) (w 0x774312435b811e 0x4b41d9848886fb 0xc4c137826706aa 0x1742bc829f0572)) (q (w 0x128c2c3808f05fe 0xec202ec1ff06b6 0xd6e1e2808f8a02 0x1a7a02ec05d094d) (w 0x19bc15043a781a6 0xb9c25184a7095a 0xb5c1b282ff083e 0x1a642b843b180ba))) (q (q (w 0x39221fc4830d2a 0x3960688459092a 0xbfc07282a10959 0x128c17382d706ca) (w 0xa86253805d0762 0xa8402f843f093d 0x17416b836505fe 0x79c0dc806080bf)) (q (w 0xe8408c814b0c32 0xff41da844f0b42 0xc742a9842d084e 0xbfc072806183fe) (w 0x17c1b282e705ae 0xc4c13782670762 0x182072c05d057e 0xbfc16b826704de))))) (q (q (q (q (w 0xb9c02f80e50ce2 0x17415f831306ca 0x17e15884ac80bb 0x111a030c6970949) (w 0x38423b40e58112 0x8a0f3c3a708da 0xa442c442a1808a 0x181c01680008563)) (q (w 0x102427e827b05d6 0x91c148831f084a 0xb604b84ca8003 0x6243800108b9) (w 0xb44169829f0545 0x64c03b83928523 0xb241c942a38c2a 0x3a604b80e88727))) (q (q (w 0xb601680ad0315 0xac4234817f0c09 0x91c25643a78912 0x1fa1d3c3a70763) (w 0x19c421fc1e1000e 0x2b407f83a70c2e 0x16ac0c580af0416 0x15ca016c02d05fe)) (q (w 0xdbc0c583a78156 0x111c01684a2888f 0x25c150402d893a 0xac2fc83b68543) (w 0x1e4338802302fe 0xa8405580ff0ba6 0x128c0c5820b03da 0x167c1c7827106ea)))) (q (q (q (w 0x111c2d5802d05ce 0xe442cb402d893a 0x111c01681810216 0x41c32c402d893a) (w 0x82c30480fe8303 0x127401685d10316 0xb618a825b00ba 0x584150c03308d1)) (q (w 0x14f410b83f5098e 0x180c05981a101a2 0xdac1cd81cf03c2 0x3fc04c850f0026) (w 0x4e4096848b0b56 0xcc425184430b2a 0xc54016849d059e 0x188c256439180ba))) (q (q (w 0x34418e84250866 0x2640fb80b3025a 0x9fa1dbc2d70646 0xedc25144478762) (w 0x9c417385ab05fe 0xc5424e83910b3e 0xdbc343439180ba 0x17418a849d0722)) (q (w 0x10441fe82108723 0xe6c11181cf088e 0x14f41b7836b059e 0xac00c81a103f2) (w 0xf721dbc48b0196 0x64092853d014e 0xc4c0fc826b025a 0x127430182b906de)))))) (q (q (q (q (q (w 0x114e338848b00ba 0x14f430b80a70d21 0xe6c03f836b000e 0x122c1db845303c2) (w 0x17424e84a3068a 0x121408481c6800f 0x1274003807f8326 0x6ec108400780ba)) (q (w 0xf942048163091e 0xc6c216842507fa 0xac0d0853d0bf2 0xde42c742118196) (w 0x88c223431b86ea 0x1e401182d50056 0x10240fd831b03da 0x13fa0f6c31d084a))) (q (q (w 0x19c40f6829f0762 0xb9c25181fb0422 0x7ec12d800705ae 0x2b405780b10156) (w 0x82407f807f0916 0xc5424e83910416 0x1e01682ff00ba 0x85c0af81cf0255)) (q (w 0x187421683fd07ca 0x4e407f83450bf2 0x60c29e800b025a 0x17fc07581f701a2) (w 0x2e245809701d2 0x180c1b6866d0735 0x190c000407f868a 0x156c035853d0c2e)))) (q (q (q (w 0x40408d811f05a2 0x7841cd833b06da 0x4e407f834500fe 0x2640fa81f70032) (w 0x2c2e880a505fe 0xbfc24e84a30ba2 0x624e84430916 0x14f42fc845909f5)) (q (w 0x29624580e90342 0x64331812508d1 0x10fc02640b1825a 0x1fe0fc802300fe) (w 0x494058c6170161 0x174407f807f0032 0x82c0fd80a50916 0x1fc2be80fe80ff))) (q (q (w 0x2bc056820b0ba2 0x9ac25180010156 0x617f849d04e2 0x122423a80710cbd) (w 0xc742168295092e 0x26405980d100e3 0xb5c24584a30ba2 0x174400582e70886)) (q (w 0xe7a005c27105fe 0x58c1ef807f889e 0xd141bc833d0202 0x68407f83710a7a) (w 0x32401582cb0592 0x29624585d10196 0x122c052867100e1 0x1c625182e705ae))))) (q (q (q (q (w 0x1c40c983930ab9 0x7ec055820b015a 0xc4c24e80010016 0x161c01680070846) (w 0x96c18a805d05fe 0x3741584001894e 0x2e1c4848c800f 0x110a016c00105d9)) (q (w 0x128a038c193074e 0x2b402c81f90162 0x43c07c809903f6 0x165c313857b0886) (w 0x1c424581930b72 0x127401682a30652 0x9ac2c3805d062a 0xca4211831304e2))) (q (q (w 0xafc2bc40018002 0x2c24d402d8572 0x50c02e849c8017 0xc4c137826706aa) (w 0x420f8587005a 0xb6039856c8003 0x14aa02ec0e308fd 0x177c0e681cf0312)) (q (w 0x130432040718216 0x92428240a5817e 0x2be103839e8157 0x3fa058c0250169) (w 0x101a059c17d02fe 0xf8a05ac2d905b6 0x9f2064c247025e 0xc0418f40dd8072)))) (q (q (q (w 0x6b4315410f851a 0x4961cd81c905a2 0xeb2095c265052d 0xfb4061415f80da) (w 0x14b20d6c02f0307 0x58402d8003022e 0xf9406180c102c6 0xeb208bc19f052a)) (q (w 0x3040b1805b0006 0xe425b84c70cbe 0x85c08b82148007 0xf94335411787fa) (w 0x74c109416187fa 0x67e28c82ea82c7 0xa720f0c10b0681 0x175c0b641ed809e))) (q (q (w 0x5540ac805883eb 0x84620d82f280b3 0x7aa12dc08105dd 0x29424c42678a06) (w 0xbfc18f40a58d0a 0x9c606b846e84df 0xc7209bc1370cb9 0x91c00342a38606)) (q (w 0xafe25b80c08563 0xa1a178c30505e1 0xee40b240438086 0xc06010828882cb) (w 0x722178c08905e1 0x41431480ff035e 0x30401585368637 0x73c2b183f5096e))))))) (q (q (q (q (q (q (w 0x27424480d30392 0x82c23f808103de 0x154433f433d8636 0x42c18d8151067a) (w 0x19fa19ec5c30637 0x4cc18d84d90216 0xdb4314850c86db 0xc6e19e831b020a)) (q (w 0x55407f433d8396 0xc6c0d7816b0bea 0x170a0aac33d027a 0x4f40aa8171002e) (w 0x2742b941558636 0x5cc06984be8637 0x20424481fb0bda 0xc6c0fc809908fe))) (q (q (w 0x13c2069c15500d6 0x114234848901b6 0x5ac015803d02e6 0x7ec06981c502e2) (w 0xf5a069c15500d6 0x34c0f981f7038a 0x1272069c13d02aa 0x16fa06dc4a7011a)) (q (w 0x8e414e41558a06 0x8e61c284ae83e7 0x15d214ec2530ca5 0xe413f431b89ee) (w 0xdb601783e0867b 0xe4617d852f05f9 0xab21c9c2650c35 0x1d40f342ad8576)))) (q (q (q (w 0x120c23d84f08577 0xeb63338214874f 0xe9c13f807f0815 0x90c02c853d014e) (w 0x1d4291800d01e2 0xcfc19d8223065a 0x136c2ea80f90af2 0x7ec0e2806b0326)) (q (w 0x1661fe8214801b 0x1fe32f851d0679 0x15f4111832d0b02 0x12242518579059e) (w 0x34105862f06c6 0xde403b806b03de 0x87414b838d071e 0x18ac1c1821f0ac2))) (q (q (w 0x360c9865b031a 0x8dc196868f01b9 0xb3c078833b0446 0xf1c20680750af2) (w 0x1224251806b017e 0x20400b80110132 0x37400681f681bb 0xe0c10e821f052e)) (q (w 0xe3c1c6818d0c56 0x360c981c500ee 0xcb407f857d0af1 0xe3c00681430272) (w 0x6343158383043a 0x264058400d8326 0x37606886930c2e 0x18ba0f7c3450cfd))))) (q (q (q (q (w 0x19fa11bc67f068a 0x9fe1cd82cb067e 0x1592165c017046e 0x86c135807501e2) (w 0x129a18ac3150722 0x1034251833d888e 0x30c1a083c70446 0xbec19684890cfe)) (q (w 0x175407c8523062a 0x64c00682cb0bae 0x122c0e281c100d6 0x134007801b0056) (w 0x5c0fb807701a6 0xa5c10f8450809b 0x13403a8670852f 0xb1c06e404d80ee))) (q (q (w 0x122c32d8383001a 0x142006c07701a6 0x18bc0128129024e 0x34434986170132) (w 0x10442fc827a804b 0x14f405383a700b2 0x37611d812a80b3 0x15c02a807d01e1)) (q (w 0x8c121805901ba 0x8dc2eb85d502b2 0x1ac0c981f703f6 0x13401280d30916) (w 0x5cc1d6402380ee 0x14f41d6405780a2 0x1d412080f100ae 0x122405f84b707ea)))) (q (q (q (w 0x8c04080110132 0x34c245806b004a 0x64c13f804d00ee 0x3600681c50382) (w 0x8e196833b0cfd 0x9606880510c2d 0x6402a85a7052d 0x13611580210026)) (q (w 0x14f405381830911 0x4a40938025009a 0xe5407f8347068a 0x4e40a180130046) (w 0x34096801903e2 0x6340c980d30916 0x3603b81c500d6 0x64c09c81ef01fd))) (q (q (w 0x142c33f4023831a 0x26426d404d865a 0x56c0fb40518146 0xd1414480ff002e) (w 0xd54341832b0662 0x64c011804d04ae 0x8e00681c5031a 0x95c34185e90655)) (q (w 0x8c00681c50326 0x8c026800c8047 0x129a006c1c50326 0xcb2011c39f0606) (w 0x136285854304ae 0x8f202bc53108c1 0xc0c1584027804e 0x47429480fe80b3)))))) (q (q (q (q (q (w 0x187c027854480fb 0x37622080fe809f 0x49e1448265050d 0x195a094c1550991) (w 0x113c0f482a506ce 0x2341e285010a32 0x1612095c30309c2 0x340e54159866a)) (q (w 0x18d42a281f8801b 0x16e42a18328831b 0x165c0a180190042 0x84c25d848883df) (w 0x20404c809d0576 0x165c0e781ef03f2 0x1ac0c9844303f6 0xa2c26d831e83df))) (q (q (w 0x18940f341f1884a 0x8de30f848a83cf 0x7c425b80bf0911 0x264040819303ce) (w 0x64c0c680a3013a 0x6360f781c300d6 0xa2419482cd0ab9 0xcdc0d980fe83cf)) (q (w 0x8414481e70212 0x154407681510032 0x63622181ef031a 0x1f62a8815100f9) (w 0xcdc07f85470a99 0x7c00b82890b72 0x72408e81af00fa 0x64c221818d039a)))) (q (q (q (w 0x1f42d441518946 0x1f60c981c9039a 0x312006c00d038d 0xc1c35040c580e6) (w 0x9e07c8026831b 0x6b20d9c20f03a1 0x20432441ad82f2 0x5620e3c2f305d6)) (q (w 0x5c0134159846a 0x5c00d85a6804f 0x7461f98374839b 0x138a0f3c40505dd) (w 0x18ea0f7c1ff06b6 0x2ea0f8c63904ce 0x13a2034c06901e6 0x9c2053c0a70a7a))) (q (q (w 0xe425140bb83fe 0xac06c420f8912 0x7fc1038478846b 0x9060ff84f4847b) (w 0x54e1a8815306ad 0xc74190828f0611 0x68c0a583a884cb 0x85410981190742)) (q (w 0x526117814884cf 0x8be03a81dd0b45 0xffa13dc2390949 0x18fc23c427f87ea) (w 0x21631c8499010a 0xc7214bc1d308e1 0x84c152c31f0292 0xef41fa8425042a))))) (q (q (q (q (w 0xaee0fe83c5096e 0x6fa163c5410001 0x38c23541bf825e 0x7ae1f881ea8597) (w 0x8a4183c2570b9d 0xb0426282208613 0xc561cb800c8583 0xbe234802f0911)) (q (w 0x130219dc1cf0019 0x122a1a0c5a10972 0x16c40314347808a 0x105a1abc0d10d26) (w 0x3ec2a5435b8076 0xd4e310835286c7 0x31e04a803b018d 0xd9e09082cd0bb1))) (q (q (w 0x8821c1c1ff0889 0xaa42bc438d824e 0x58a10ec21d05be 0x9ac2a2416383fe) (w 0x38c072827e8723 0x4bc31184a281c7 0x1284019846684ff 0x11aa019c67304fe)) (q (w 0xa5c0e981e90112 0xff41da82130372 0x136c18e81ff085a 0xa5e17382d704ff) (w 0x15221cac04709a9 0x14a1cbc2ab013e 0xdd2029c1950b76 0x25402982c9071e)))) (q (q (q (w 0xe5c14b80010052 0x67416f83950b3e 0x6dc0f28387095e 0x5940dd84e48053) (w 0xff41f284330066 0x14f4190842d084a 0x31a019c1e50bf2 0x144c245803301d6)) (q (w 0xc9c19182d7012a 0xe542cf8397052e 0xe1c257819d05be 0x74c23a40298052) (w 0xc8421683fd0b42 0x12c26a40338bf2 0x9fc0d08032818f 0xe1c2578377018e))) (q (q (w 0xb9c16b819d03ca 0x31e01481b705be 0xb9c16b81a104fd 0x12bc0f2802906ee) (w 0x178c01981b7070e 0xb5c0ce8029018e 0xada014c1b705ce 0x8a41c64033864e)) (q (w 0x11d414285f8818f 0xff42128163063e 0x91c175842109fa 0xa7c25384a30606) (w 0x15dc02280c70bb2 0x7940ce8377099e 0x12b41c384af036e 0xe1c257819d0066))))))))) (q (q (q (q (q (q (q (q (w 0x12f415480c682c7 0x6560e8839a82cb 0x3fc139817f0531 0x6541bf83810442) (w 0x84009800106c2 0x18440b88637026a 0x12f411383370662 0x14ea0bfc2d1059e)) (q (w 0x6ee0228337059a 0xffc1fa80e5094d 0x2e426d847f03fa 0x840098111058e) (w 0x73c1558167003a 0x78c0d881af067e 0xa6c0dd82d300e6 0x1140bf83690736))) (q (q (w 0x6740b181e50066 0xa41c384af036e 0x7fc07184a68173 0x11fc15584db039e) (w 0x2e40b681870342 0xb4c03981e301fa 0xda41cd829b0376 0xcc0f2804502fe)) (q (w 0x12bc0ce802902c6 0x32a05cc1b7070e 0x4c1b081870cf2 0x409a801d0042) (w 0x594110861102e2 0x2e40c083430666 0x5fc15582a90376 0x7940198163008a)))) (q (q (q (w 0xe1c2578029033a 0xd4c31885ee8003 0xbfc28b4033827e 0x2e617e82f90486) (w 0x90c212826f05e9 0x204060842b096e 0x77c0da40b98172 0x69c283406780ce)) (q (w 0x3f60af80b481cb 0x4462d284190ad1 0x10a09fc1890c65 0x10e1498221044a) (w 0x116433881a10595 0xc3c2cf85e082bf 0x177425741638622 0x23e04784ae82cf))) (q (q (w 0x12ba0b6c41104f9 0x54411c417f86e6 0x2340ff81e88303 0x9542cc8676834f) (w 0x6c615084a2835f 0x12ba0dac515095d 0xd940cc41bb8556 0x6460c884ae8333)) (q (w 0x12ba0e8c381095d 0xc9c25741df86e2 0x8e61b2832c83fb 0x12ba137c36b095d) (w 0xda4257427d86de 0xa1615484ae84ff 0x12ba0c9c193095d 0x1504257429786fe))))) (q (q (q (q (w 0xa861b2832a8537 0x12ba154c55d095d 0x63c25740ed81da 0xaae1b28450831f) (w 0x12ba165c423095d 0x16b425742f58aee 0xc4627584ae861f 0x12ba190c4b1095d)) (q (w 0xd942db43278af6 0xcb61bb84ae8657 0x12ba1a9c3650b35 0xd940cb43698ba2) (w 0xdae2b784ae832f 0x12ba1b7c4d9095d 0x16ac25743718b2e 0xdd62ec84ae86e7))) (q (q (w 0x12ba1bbc637095d 0x8fc257437f8aaa 0xe062fe84ae847f 0x12ba1c6c57f095d) (w 0x1a34257438f879e 0xea620084ae874f 0x12ba0d5c3650355 0x144425743b18c02)) (q (w 0xede26884ae876b 0x12ba1e3c443095d 0x154425743cf8bc2 0x4961b2812487af) (w 0x12ba1efc5f1095d 0x54425743e38b52 0x1f603e84ae82a3 0x1321f2c3650b79)))) (q (q (q (w 0xd94156404d86ca 0xb1e16384ae855b 0x12ba13dc36504f5 0x7bc25743658b22) (w 0x38e07184ae83df 0x12ba160c2c1095d 0x654257436786ce 0x5960b284ae832b)) (q (w 0x12ba10ec21d095d 0x58c2574397872e 0xfb61c3849682c7 0x6842908539030d) (w 0x11404e81f70416 0x7e402281f5027a 0x11604e813d03ee 0x11fa0c3c0950a25))) (q (q (w 0x8428440e181c2 0x126a0fac04b0a86 0xa7c0ef43f1870a 0xffe0e783c887e7) (w 0x193a019c1fd0065 0x3840af4135826a 0xc7416c814c81c3 0x536212844d063e)) (q (w 0x4920afc5e30489 0xc7603a81dd05ce 0xa0a200c2930cf5 0x13c2141c03f0526) (w 0x1ac22c849d03fe 0x122c29e802b00ea 0xf34024827502a2 0xe8c2d344058912)))))) (q (q (q (q (q (w 0x4bc254440b8876 0xa841c2849b053a 0x102c1e4833b025f 0x185c1f081830202) (w 0x14f420280170556 0xb2403580490916 0x149c0158489079a 0x60e1448281079a)) (q (w 0x19d4108c08d0421 0x60419dc46308be 0x90c13a846504aa 0x3412b83b88303) (w 0x73c0d6836d0202 0xa7c0c081790c8a 0x1341d181648303 0x5e60bc836c809b))) (q (q (w 0x7140bc81f90675 0x8400f804d0202 0x90c14f818104aa 0xb240c182870c2e) (w 0x13020bcc06b0912 0xc4c03441818422 0x2941c28285071a 0x1a630b8421052a)) (q (w 0xbcc04280f3038d 0x1a424d40a5853e 0x185c14f8181014a 0x2961c680fe80d3) (w 0x1a424d83850a6e 0x1a614f86170302 0x1a40a882ad0735 0xd2400a8127094e)))) (q (q (q (w 0x70c19482870b8e 0x95c010851f02e2 0x5e424582c904aa 0x12240c1824300ea) (w 0x60c00d827500d6 0xfc40c0827a80d3 0x19c40e0806b03f2 0xa1c149804d050a)) (q (w 0x1d41648489053e 0x1a401f81c30486 0x840c1801f04aa 0x60424d41798306) (w 0x1341c2800d094a 0xa14164829f00d6 0x129c0c0849c835b 0x1ac0d681c503f2))) (q (q (w 0xa1c1498671053e 0x5e412180750912 0x8412a8069007e 0x2c2034c183003e) (w 0x14fc10a40b181de 0x1a6166806881df 0x5e614282cd0801 0x48618481fd0241)) (q (w 0x185c29e83c90901 0x9b411084e7039e 0x95c29a835504fe 0xa1424584030032) (w 0x1ac024802b0242 0xf9c0bc82cd00d2 0x10ec1224121859a 0x48403482ab0a4e))))) (q (q (q (q (w 0xb342d982c9059a 0x43407c85248243 0x73415083550746 0x94c14e83070032) (w 0x4840dd85590a66 0x912090c2cd00d2 0x173c0af41798a16 0x6ec11c82cd00d2)) (q (w 0x12320afc2550242 0x6061c384910302 0x44e0cb85e30225 0x2c408986930301) (w 0xfc1448243003e 0x1ac03c84030a4e 0x8e42448069053e 0xaac15c82bd0242))) (q (q (w 0x2c60af82c9059a 0x5e2089c017062d 0x48403482390162 0x48613e81f88163) (w 0x594010823b0b5e 0x178a0bcc4d70512 0x5e402480190242 0x2c416482ed0226)) (q (w 0x182089c069059a 0x173a005c00b082a 0x19d4175848b0486 0x10b4212829509fa) (w 0xa2c14984a7063e 0xa1414f800b09ae 0xc0c0af84a68017 0x122405881130016)))) (q (q (q (w 0x1ac03482cd02be 0x5400482208017 0xa4c01f8283049a 0x1e400580d10c2e) (w 0x2c414282cd00d2 0x132a005c0770013 0x178c11d81f503da 0x47427340158b5e)) (q (w 0x78c2734061821a 0x1840fa853906c6 0x9fc14281650086 0x10ec02680150472) (w 0x93401082ed008e 0x241648257003e 0x61400480730016 0x81410940098012))) (q (q (w 0x11341fa81b3080e 0x24340400b82ee 0x7e2cf8015897a 0xbd41108143010d) (w 0x8c2021c1fd061e 0x1dc1d3404d84aa 0x7ec04083e280c3 0x2c6180851e80d3)) (q (w 0x43600a84b30a09 0xf942b3411385f6 0x1b4316411d802a 0x3ae07584948243) (w 0x155a0afc34507bd 0xb420b2c2210582 0xb040b28179850a 0x29e06d80a682cb))))))) (q (q (q (q (q (q (w 0x2960fe857d0149 0x15401280a70911 0x57c08d811f019e 0x7f429a853101fe) (w 0x7c40f38498804b 0x1a4c11e8085041e 0x33c029848909b6 0xa7c01281d102fe)) (q (w 0x122c13680a506ea 0x50c26982c706a2 0x4c12881410276 0x21c09685310a6a) (w 0x21c1bb81fd02ca 0x2fa009c1fd02ca 0x7ca012c0c3006a 0xa2414082cf007e))) (q (q (w 0x12dc21282a2806b 0xac338848901b2 0xb5c1148127072a 0xb9c23a82df0b3e) (w 0xb9c00a4053892e 0x15e0a18056810b 0x199c06083c30741 0xd7a043c4890d26)) (q (w 0x21c05481a304c6 0xf1422783bd0cce 0xeb423f85630232 0x122406084b707ea) (w 0xfd41d680870296 0x21e24480c1096e 0x4a2052c15d0a9d 0x29e244847f0d26)))) (q (q (q (w 0x352054c269010d 0x13e42d040cf82aa 0x36c05d40d58606 0x27406240bb893a) (w 0x940e9848908ea 0x84c07b838b037a 0x85413381a301de 0xcbc0fd80258916)) (q (w 0x10cc1e58622818b 0x128c029801481b3 0x199c1e3809901b2 0x7f425680c5004a) (w 0x961918303065e 0x12240358081017d 0xca41da83a901da 0x195a012c02505da))) (q (q (w 0xa7c1bc82ef00d2 0x1a618182a906d6 0x90c12383110959 0x4541028430817f) (w 0x4e41a780ff064a 0x10cc25681f7025a 0x3140a181b4818b 0x12b2062c359017e)) (q (w 0x36612182470d06 0x7ec2b480810189 0x77c1bc839d0cae 0x128c06c84ff053e) (w 0x125c17683890bc6 0xc0c012836900d2 0x13f4216829507fa 0xa8c213844f084a))))) (q (q (q (q (w 0x135411a8474804b 0x5424482df05ce 0xa8c2168295008a 0xbb401280d3092e) (w 0x5ea034c02501a6 0x854109835d0232 0xac40d181fb0742 0x20402284890b86)) (q (w 0xbb401984ad0c0e 0x57406980690946 0xff427e844f004a 0xa8c2168425084e) (w 0x25c32540258606 0x39c02e848908d2 0x1a601280d101be 0x197c123819f0789))) (q (q (w 0x1dc0a18489095a 0x25e069848b00d6 0xa7c04b801d00f9 0xf040a4409782a2) (w 0x10842b18215063e 0xbbc23f83f7084e 0x7ec0408099071e 0xc0c04b836f07ae)) (q (w 0x25e14f866f0326 0x4c2062c01505d9 0x85c13c81470016 0xff420684350896) (w 0x108420e84fd064a 0xf5417583db085e 0x12b412e8247016a 0x88c11380130442)))) (q (q (q (w 0xb6c16c82d705a6 0x2e197830303a6 0x11a41fe81a104bd 0x91c17585fb0842) (w 0x114021848b095a 0xa1414f800b00f2 0xbb4181849703a6 0x7943378475012e)) (q (w 0x2c06284a28017 0xf5a005c2d7012e 0x1374106812d0132 0x3ec07c806b078e) (w 0xdc419383a90202 0x35c069848b039e 0x12dc1fa8212812f 0x1ac1e3865f03f6))) (q (q (w 0x83c04b854f018b 0x34c0c9848b01ae 0x36624484a305da 0x1f41fa8081057d) (w 0xe0203ec0c50426 0x78c1cd40c58146 0xf3c2ea82c301f2 0x172c05682ed0b3e)) (q (w 0x1cc06585eb0142 0x6c062823f0a92 0xf5c0dd82f905fa 0xec2050c0a306ee) (w 0x1fc24585cb0166 0xb8423482cf0446 0x12240a28079000e 0xbfc1eb84a30142)))))) (q (q (q (q (q (w 0x1ac1bb824304aa 0x31417e82f90a92 0x362003c1bb0146 0xbb2050c2ed076a) (w 0x31613a80ad82a2 0x2b613a80150159 0x19bc06f80e90911 0x7ec0c5405d80ba)) (q (w 0x122c057839f08fe 0xb416e820f0566 0x113413c85f9051e 0x107427e802b081a) (w 0x1ec18182eb0522 0x88c02e80250016 0x12b4123822104ba 0x2b4251822b0026))) (q (q (w 0xb4c168829f050a 0xdf2005c007094e 0x28423a82ed0326 0xb4c056800b044e) (w 0x2c16b80248017 0x2e00384a700ba 0x5440038053094d 0xb6062801504ea)) (q (w 0x17cc0e883330735 0x18140b880b306d2 0x164234813d007a 0x129c1768033095a) (w 0x11424480070946 0xb5c0344033805a 0xce00384a70066 0xabc1ac80bf05d5)))) (q (q (q (w 0xc7c14782dd034a 0x14642278425021e 0x122432f83c5096e 0xc0c035807b00e6) (w 0x94251807900a7 0xcc24582ed00ba 0x1c253800b005a 0x194087821880b3)) (q (w 0x13f41de84f705d6 0x199c1fa83f707f6 0x11a40d0847f04be 0x10c25682470bf6) (w 0x74c16c82db00b2 0xc0c012805308ea 0xcc24582ed00ba 0x128c00584a7092e))) (q (q (w 0xf4a003c007005a 0x75404b83d1065e 0x13c403e811902ea 0x122410781fb01ae) (w 0x1dc1e3848b08ea 0x1c0db80d300ea 0x2c035802d0946 0x112400482fc800f)) (q (w 0xa6a005c255013e 0x95425a402584aa 0x1582016c025002e 0xce01281bb0722) (w 0xb142f38651004d 0xca4119807501e2 0x7401982210596 0x15840168255002e))))) (q (q (q (q (w 0x2c01281bb0136 0x95401280170a86 0x117c279845a8017 0x9542a1867c803b) (w 0x4ba012c00b002e 0x2c12a83dd0226 0xfc024848b0a7a 0x8f401283570056)) (q (w 0x1792012c025009a 0x12411840278012 0xb6012809b04aa 0x6bc10d82250069) (w 0x2c013803384aa 0x2dc0d48198804f 0x2141cc80f30392 0x163400482390b5e))) (q (q (w 0xcc01f800f008e 0x9c2a18015021a 0x954012809b005a 0x43433e40098016) (w 0x28c12a82fb0016 0x43412240098012 0x2412a829b05f6 0x150c00482ec8017)) (q (w 0x2612a800b002e 0x8f2005c09b0b69 0xfca012c09d012a 0x504332402786f2) (w 0xce07285de805b 0x16d201ac06d0755 0xf9416a4043849e 0x48c0a7404d85a6)))) (q (q (q (w 0x18a029c16f02e2 0x16606880e106b6 0x1a2422c405d8342 0xb3a02cc05900ba) (w 0x1640a2405d850a 0x774117812480b3 0xa41cb83ce80c7 0x98423e4065870e)) (q (w 0x1ce099848a80d3 0x177a03cc5f70915 0xce085803300a6 0x4fa03dc06b00e1) (w 0x14041a081a7039e 0x7fc03d84c1078a 0x124058407b811a 0x50428f407d8452))) (q (q (w 0x10f2050c03d012f 0xcc24540ad8056 0x2be08583528067 0x2c6146830b063d) (w 0x7541d780b504c9 0x3dc17240b78162 0x2fe0eb81d50206 0x13dc05880fd04c9)) (q (w 0xf6405f85a107f6 0x1bc09083a50756 0xa2c05640bf83fe 0xbe402182a6815b) (w 0xb341a940438136 0x109405b85a0818b 0x8428f40cb87ea 0xaec03584c88043)))))))) (q (q (q (q (q (q (q (w 0x7fc041830d00e2 0xad417f82ba80e3 0xe423f82690ac2 0x3462518083817a) (w 0xd206bc3050401 0x146c110403580de 0xaec060406f8526 0x103c0cd855e81b3)) (q (w 0x7fc17240df8606 0xac1ff861281c3 0x184404b817306c6 0x2be08580af00d6) (w 0x2be057823909dd 0x7fc03d860d0255 0xfb425384a3093a 0x122c10781ee81cb))) (q (q (w 0x129c24e80bd00f6 0x10642d0407b81ca 0x130413b81bd0ad2 0x128c046838309c6) (w 0x39624b84a7093a 0x125c06a81bd081d 0x35625380e5093a 0x193203dc67d00f6)) (q (w 0x7bc13b811102e6 0xc7a072c08d0bf2 0x7fc181808f084e 0x7ba047c4a301ca) (w 0x23c24584a30072 0x37203dc07b093a 0x18f2047c0b307f2 0x2f4256805f0d3a)))) (q (q (q (w 0x12740ff8303011a 0x3fa02fc07b0946 0x129a03dc1370cc2 0x122a02fc0d500be) (w 0x36423f408d812e 0x2a2059c269012f 0x21a054c2ff0b32 0x10c06ac26908e6)) (q (w 0xd0c1a580bd0152 0xac01c808c8153 0xde40a6408d8152 0x70c32f839b096e) (w 0x89c2ce833f00d6 0xd2c17f859905c6 0x28605080ae8153 0x1634005822d0151))) (q (q (w 0xc7401c847501aa 0x2f412c80a10916 0x2e02f808d0696 0x13c417b802b0041) (w 0x11fc0b9809b0b32 0x7fc038861100d6 0x314085834306a6 0x8611c810b03c2)) (q (w 0x2f417f85990165 0x9a42398096811b 0x1b405f4097817a 0x234021809680db) (w 0x8424580390686 0x8602f849d0016 0x5d432f84b70195 0x7fc1ee806d02ee))))) (q (q (q (q (w 0xcbc0db83b908ea 0x13bc245831d0072 0x127400580210472 0x1c4245400b8946) (w 0x6ec0b1847f01a2 0x127400581bb0ac2 0x8633e800b80be 0x17e40dd818f011d)) (q (w 0x8402f81bb0172 0xddc0e281708073 0xc641b2832902ce 0x87417c83810a92) (w 0x72036c02b0376 0xd942fc802d06b2 0x11fa00ec02b00f6 0x176c035809b019e))) (q (q (w 0xca40b381890376 0xe4018806d003a 0x8424e81bb031e 0xc82005c05f0016) (w 0x1ac2cf807f0446 0xbf41c085490486 0x26c041401d8376 0x122c24e81bb003a)) (q (w 0x128c02f80210016 0x761c384970017 0xde422b81b9014d 0x15840ca82ff02c6) (w 0xdfc190806b0662 0x9c2010c1ff0376 0x167c23a85490102 0x6ec0ff802105ce)))) (q (q (q (w 0x125c196849d017a 0x7600e800b00be 0x8600a82df018d 0x2ac124826b076d) (w 0x861958020805b 0x122a018c1050915 0x5c4245403982d6 0x1b609e848a80bf)) (q (w 0x122a038c10b0915 0x5a424540418082 0x126024848a80f7 0x122a025c04b0915) (w 0x41c245403d807a 0x20e0be848a80ff 0x122a046c5390915 0x17d4245408f8bda))) (q (q (w 0x26e277848a812f 0x122a050c1570915 0xadc24540a78c1e 0x2ae304848a8153) (w 0x122a057c5cd0915 0x34c24540b38926 0x13e027848a8173 0xd9a05ec0dd0915)) (q (w 0x424540bf82ba 0x316289848a8003 0x122a063c1350915 0x61c2454045808a) (w 0x14e029848a8197 0x37a03ec07d0915 0x4a067c1ef0056 0x8205fc1fd017e)))))) (q (q (q (q (q (w 0x7f405440218056 0x2fc0ce838701a3 0x2fe0db819d070e 0x34e1148127003d) (w 0x7c00a821f0729 0xb601680ba81ab 0x74042801f08ea 0xe1c0ce80010912)) (q (w 0xb42444001893a 0x21406a801f08ea 0xa5c0ca402d870e 0xe9c19080650662) (w 0x634253832d0376 0x122401481a108fe 0x14f401684a3003a 0x67425683b9037e))) (q (q (w 0x424e8387036e 0x125c000c059017e 0xa606380bc803b 0xb442c2860b0735) (w 0x77403a82e70396 0xd34120402d86fa 0x36c181811109da 0x127424484ad094e)) (q (w 0x241c6802902e6 0x7433e80a10652 0x13c01680f48053 0xfa406680cb099a) (w 0xa400e804b00ee 0xa403e801c8053 0x5e4037402980b2 0x1ac015802f0b3e)))) (q (q (q (w 0xa425380cf03de 0x122424e867d0012 0xac261802e805b 0xb424484a703de) (w 0xa433e849d0012 0x7fc010812a805b 0x1274004802d094e 0x92c00f40218912)) (q (w 0x7f42be838d02a6 0x16400e802d0042 0x7ac01383b28043 0x129c06d81ff0606) (w 0xa4004849d0772 0x122433e80210652 0x9e01580d28043 0x34c20182d70159))) (q (q (w 0x2406d8229002a 0x5602c84890042 0x97c10a82a508fd 0xefc27b83eb07ea) (w 0x6241f784db03d2 0x2940408095004a 0x54023807707d2 0xa400e849d0012)) (q (w 0x8406a80148043 0x2c244401580b2 0x312005c01d002a 0x1c40d58077013e) (w 0x7400a807706a6 0x5840b640218016 0xec29e80e0804b 0x127404f83e90056))))) (q (q (q (q (w 0xfbc18d80548053 0x137c26d80810022 0x14f401d80eb07d2 0x92008c07702e6) (w 0x9625185f90362 0xdc20982db0121 0x20417283ef0872 0xfa426f847f09b6)) (q (w 0x44012803b01d6 0x56418e84750b16 0xa4253804d0446 0xd4c080867d0b3a) (w 0x2c24e802100ee 0x4600e80150946 0x176a00ec3470065 0x96c05340218376))) (q (q (w 0x13f403b85db053e 0x73c0714025884a 0x9fc181847f0392 0x129c05480cb04fa) (w 0x7fc03b80210bb6 0x7603b801c8053 0x127400880150052 0xa60058001092e)) (q (w 0x961818025063d 0x11fc040869b05e1 0x17e402080eb07d2 0x129c12381ff004a) (w 0x127425180770042 0x4400084970016 0x7401484ad002a 0x7600084970016)))) (q (q (q (w 0x17e429e81b10191 0x91c06b847f01d6 0x4c25384ad0772 0x424b807700c2) (w 0x4e00a84a3093a 0x542fc853d0b89 0x10da012c01d093a 0x2241f785db0826)) (q (w 0xc0c01280eb08fe 0x2c0ff8077094e 0x127400a8001092e 0x4400a80770042) (w 0x4c0058001092e 0x164008800b003a 0x2005c1e50003 0x6440004007800e))) (q (q (w 0x4e10480008023 0x200ac1430001 0x274000401d8146 0x9604c80008043) (w 0x2014c1f70001 0x2c049402b83f2 0xb603980008017 0x2017c06d0001)) (q (w 0x164c00040338416 0x1061b48000806f 0x2023c0790001 0x18bc000404b8be6) (w 0x13e1b98000809b 0x202ac3d70001 0x2cc0004061815e 0x1b62e4800080cb))))))) (q (q (q (q (q (w 0x2037c0b90001 0x3400040738caa 0x1460288000801b 0x203bc3150001) (w 0x11400040798b96 0x602b8000808b 0x11e023808d01fd 0xc60ed80310019)) (q (w 0x1ec07f81d90019 0xbb2016c031005a 0x1e4023405780de 0x167c1638272808f) (w 0xd1404b826f0736 0xcc03683610156 0xa64007801b0052 0x11c0158049007a))) (q (q (w 0x9f4267403380ae 0x15c02e82cf0442 0xbd4110405d8b3e 0x9cc02e8337044e) (w 0x56c01c8057058e 0xa64019820d0bae 0x12401e801b001e 0x11c014802b01a2)) (q (w 0x3e1f68057005e 0x3c02b801701a5 0x5c03f805e8037 0x10a2015c05701fe) (w 0x17e4028831f040e 0xac04781730106 0xbc007802508fe 0x1e2007c0590036)))) (q (q (q (w 0x1a200dc00f005e 0xccc1cd82d70ad6 0x144025805f02e6 0xbc00e8017046e) (w 0x7440208057004a 0x6c0278081053e 0x19a00dc3ed001e 0x6c34986710026)) (q (w 0xfb4007801103a2 0x18402685d6801f 0x1dc04d401180ca 0xc401c80110472) (w 0x764029802d00aa 0x3c02b8071001a 0x340ec8053002e 0x11402b800f00e2))) (q (q (w 0x96400a8354801f 0xa40ad83388023 0xdc00e80150022 0x76c084800c8023) (w 0x83c33480868027 0x3c00a807309b6 0xfb400980110696 0xa8400040118912)) (q (w 0x11d2008c0110003 0x99405a82d700c6 0xbfc0218472802b 0x541d7837b073e) (w 0x12dc061806b0b3a 0x5dc0ba821307ea 0x10b40588455001e 0x5403a8474802f))))) (q (q (q (q (w 0x560588265016a 0xebc00b837b0045 0x10b422a8015040a 0x5e007817702ea) (w 0x22a005c2e90015 0x2c253833d000a 0x541dd84250812 0x80c102805b01ee)) (q (w 0x158c10980c30182 0x128c00b83fd052a 0xb4a002c00f02ee 0xb9c18e8075066a) (w 0xa5401a80c28017 0x75405b80f7085a 0x73c006800b08ea 0x3c0ba8177000a))) (q (q (w 0x2c23a40058946 0x8140e781d7001a 0xc1fa8215042e 0x1408b842d002a) (w 0x83c33e84a3001e 0x1224008800f07da 0x100c00c83928007 0xc11480d3003e)) (q (w 0x1ac1f040018002 0x242858101023a 0xfc29e4005801e 0x8e400780d3000a) (w 0x19f40018001004e 0x160a000c0590912 0x13407a40038016 0x1a2c01d80190006)))) (w 0xfb4000801307d2 0x1c00080210cfa 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2522920 : (runProg 5 (evenMask 217) (s2522920,get4 s2522920 0) p2522920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h69 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2522920 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u62 Z1510 62),Z3632,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3964,Z618⟩,⟨Z917,(R u48 Z2331 48),Z917,Z917⟩,⟨(R (R Z1230 u96 96) u120 120),(R u124 Z2995 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3741,(R u69 (R u65 Z239 65) 69)⟩,⟨Z660,Z2070,Z4109,Z660⟩,⟨(R u82 Z1000 82),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1302 18),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z334,(R u98 Z1841 98),Z3849,Z334⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2157 98),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u69 Z1065 69),(R (R Z2646 u119 119) u123 123),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1370,Z3458,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1918 34),Z3906,(R u1 Z423 1)⟩,⟨(R u32 Z789 32),(R u107 Z2253 107),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u124 Z1440 124),Z3540,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩⟩,⟨⟨⟨Z185,Z1532,Z3680,Z185⟩,⟨Z628,(R (R Z2010 u111 111) u119 119),(R (R Z3977 u56 56) u120 120),Z628⟩,⟨Z952,(R u62 (R u48 Z2341 48) 62),Z952,Z952⟩,⟨Z1235,(R u63 (R u59 Z3036 59) 63),Z1235,Z1235⟩⟩,⟨⟨(R u69 Z282 69),(R u107 Z1789 107),Z3762,(R u69 Z282 69)⟩,⟨Z695,(R u107 Z2093 107),Z4153,Z695⟩,⟨(R u82 Z1012 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),Z3321,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u69 Z342 69),Z1880,Z3866,(R u69 Z342 69)⟩,⟨(R (R Z773 u95 95) u111 111),(R u107 Z2200 107),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1088 18),(R (R Z2696 u114 114) u120 120),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3465,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1937 98),(R (R Z3914 u56 56) u120 120),(R (R Z509 u66 66) u73 73)⟩,⟨Z804,Z2276,Z804,Z804⟩,⟨Z1167,Z2946,Z1167,Z1167⟩,⟨(R (R Z1470 u31 31) u61 61),Z3553,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3688,(R u69 (R u65 Z225 65) 69)⟩,⟨(R Z639 u5 5),(R u48 Z2020 48),Z4040,(R Z639 u5 5)⟩,⟨(R (R Z967 u67 67) u81 81),Z2364,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1268,(R u128 (R u124 Z3110 124) 128),Z1268,Z1268⟩⟩,⟨⟨Z309,(R u98 Z1826 98),Z3774,Z309⟩,⟨Z717,(R u34 Z2125 34),Z717,Z717⟩,⟨(R (R Z1044 u5 5) u17 17),Z2623,(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u82 Z1328 82),Z3335,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z400,(R u69 Z1888 69),Z3875,Z400⟩,⟨Z777,(R (R (R u107 Z2219 107) u111 111) u123 123),Z777,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1395 32),Z3491,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z518,(R u98 Z1949 98),Z3930,Z518⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2300 u47 47) u61 61),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1490,Z3596,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3733,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u69 Z652 69),(R (R Z2061 u112 112) u120 120),Z4055,(R u69 Z652 69)⟩,⟨(R u18 Z981 18),(R (R Z2381 u112 112) u126 126),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u124 Z3117 124),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z320,(R u98 Z1836 98),Z3816,Z320⟩,⟨Z722,(R u98 Z2148 98),Z722,Z722⟩,⟨(R u69 Z1057 69),(R (R Z2641 u119 119) u123 123),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u59 Z1345 59),Z3445,(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨Z405,(R u69 Z1898 69),Z3895,Z405⟩,⟨(R u48 Z784 48),(R u48 Z2236 48),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1119 82),Z2753,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u124 Z1424 124),Z3500,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z1979 u47 47) u55 55),Z3945,(R (R Z559 u67 67) u73 73)⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1190 32),Z2965,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3617,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u62 (R u32 Z1513 32) 62),Z3633,(R u1 Z102 1)⟩,⟨Z621,(R Z2006 u111 111),Z3969,Z621⟩,⟨(R Z941 u17 17),(R u62 (R u48 Z2332 48) 62),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z3016 u114 114) u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z244 69),Z1746,Z3756,(R u69 Z244 69)⟩,⟨(R u69 Z664 69),Z2083,(R (R Z4110 u56 56) u120 120),(R u69 Z664 69)⟩,⟨(R u82 Z1007 82),Z2488,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),Z3317,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z335,Z1852,Z3850,Z335⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2160 98),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u69 Z1069 69),(R u124 Z2681 124),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1375,Z3460,Z1375,Z1375⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1924 34),Z3908,(R u1 Z424 1)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u124 (R u107 Z2257 107) 124),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),Z3542,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1534,Z3682,(R (R Z189 u66 66) u67 67)⟩,⟨Z631,Z2011,(R (R Z4030 u56 56) u120 120),Z631⟩,⟨Z961,(R u62 (R u48 Z2343 48) 62),Z961,Z961⟩,⟨(R Z1259 u17 17),(R (R u59 (R Z3042 u43 43) 59) u60 60),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z300,(R (R Z1795 u67 67) u97 97),Z3763,Z300⟩,⟨Z707,(R u107 Z2102 107),(R (R Z4154 u56 56) u120 120),Z707⟩,⟨Z1021,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1021,Z1021⟩,⟨(R u82 Z1322 82),Z3325,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z346,Z1881,Z3868,Z346⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z2205 107),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2700,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3467,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1942 98),Z3918,Z512⟩,⟨Z805,(R (R Z2297 u47 47) u61 61),Z805,Z805⟩,⟨(R (R Z1177 u95 95) u119 119),Z2947,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3589,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3697,(R u69 (R u65 Z226 65) 69)⟩,⟨(R Z643 u5 5),Z2041,Z4044,(R Z643 u5 5)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2376 u112 112) u126 126),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1274,(R u124 Z3113 124),Z1274,Z1274⟩⟩,⟨⟨Z310,(R u98 Z1827 98),Z3801,Z310⟩,⟨Z718,(R u34 Z2131 34),Z718,Z718⟩,⟨Z1051,Z2624,Z1051,Z1051⟩,⟨(R u82 Z1332 82),Z3337,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z401,Z1892,Z3878,Z401⟩,⟨(R u32 Z780 32),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u82 Z1109 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1400 32),Z3493,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u107 Z545 107),Z1955,Z3934,(R u107 Z545 107)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z2302 u47 47) u61 61),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1182,(R (R Z2960 u123 123) u125 125),Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3613,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1735 98),Z3735,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z653 69),(R (R Z2062 u112 112) u120 120),Z4059,(R u69 Z653 69)⟩,⟨(R u82 Z997 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1290 18),(R u124 (R Z3121 u123 123) 124),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u69 Z328 69),(R u98 Z1837 98),Z3823,(R u69 Z328 69)⟩,⟨Z723,(R u98 Z2151 98),Z723,Z723⟩,⟨(R u69 Z1059 69),(R (R Z2642 u119 119) u123 123),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u59 Z1350 59),Z3447,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1899 u97 97),Z3896,(R u1 Z417 1)⟩,⟨(R u32 Z785 32),(R u48 Z2241 48),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u82 Z1120 82),(R u62 Z2761 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u124 Z1429 124),Z3525,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z565,(R (R Z1982 u47 47) u55 55),Z3949,Z565⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1205 u56 56),(R u62 Z2972 62),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1500,Z3618,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u62 (R u32 Z1515 32) 62),Z3639,(R u1 Z103 1)⟩,⟨Z622,(R (R Z2008 u111 111) u119 119),Z3975,Z622⟩,⟨Z948,(R u48 Z2333 48),Z948,Z948⟩,⟨(R (R Z1233 u96 96) u120 120),(R u63 (R u59 Z3029 59) 63),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z275 69),(R u107 Z1777 107),Z3758,(R u69 Z275 69)⟩,⟨Z671,(R (R Z2088 u33 33) u43 43),Z4127,Z671⟩,⟨(R u82 Z1008 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1306 18),Z3319,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u69 Z340 69),Z1854,Z3854,(R u69 Z340 69)⟩,⟨(R Z771 u95 95),(R u98 Z2161 98),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R u18 Z1077 18),(R u124 Z2682 124),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1381,Z3462,Z1381,Z1381⟩⟩,⟨⟨Z460,(R u98 Z1932 98),Z3912,Z460⟩,⟨(R u48 (R u32 Z796 32) 48),(R u107 Z2258 107),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2912,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1447,Z3543,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1552 u96 96) u126 126),Z3684,(R (R Z191 u66 66) u67 67)⟩,⟨Z634,(R u48 Z2013 48),Z4034,Z634⟩,⟨(R (R Z964 u67 67) u81 81),(R u62 (R u48 Z2345 48) 62),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1262,(R u128 (R u124 Z3108 124) 128),Z1262,Z1262⟩⟩,⟨⟨Z307,Z1799,Z3764,Z307⟩,⟨Z713,(R (R Z2115 u73 73) u97 97),(R (R Z4158 u56 56) u120 120),Z713⟩,⟨Z1023,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1023,Z1023⟩,⟨(R u82 Z1323 82),Z3327,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z351 u67 67),(R u69 Z1882 69),Z3873,(R Z351 u67 67)⟩,⟨(R (R Z775 u95 95) u111 111),(R u107 Z2211 107),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2710,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3488,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z513,(R u98 Z1943 98),Z3919,Z513⟩,⟨Z808,(R Z2298 u47 47),Z808,Z808⟩,⟨(R (R Z1179 u95 95) u119 119),Z2948,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1478,Z3591,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3703,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u69 Z646 69),Z2044,Z4045,(R u69 Z646 69)⟩,⟨Z970,(R (R Z2378 u112 112) u126 126),Z970,Z970⟩,⟨(R (R Z1282 u73 73) u81 81),(R u128 (R u124 Z3114 124) 128),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z317,(R u98 Z1828 98),Z3806,Z317⟩,⟨Z719,(R u34 Z2132 34),Z719,Z719⟩,⟨(R u69 Z1052 69),Z2630,(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨Z1337,Z3339,Z1337,Z1337⟩⟩,⟨⟨Z402,(R u69 Z1893 69),Z3879,Z402⟩,⟨(R u48 Z781 48),(R (R (R u107 Z2222 107) u111 111) u123 123),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1113 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1406 32),Z3495,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u107 Z548 107),Z1958,(R (R Z3936 u56 56) u120 120),(R u107 Z548 107)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2323 u111 111) u125 125),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u32 Z1184 32),(R (R Z2961 u123 123) u125 125),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3614,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u98 Z1736 98),Z3738,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u69 Z658 69),(R (R Z2063 u112 112) u120 120),(R (R Z4061 u56 56) u120 120),(R u69 Z658 69)⟩,⟨(R u82 Z998 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1838 98),Z3830,(R u69 Z329 69)⟩,⟨Z724,(R u98 Z2152 98),Z724,Z724⟩,⟨(R u69 Z1063 69),(R Z2644 u123 123),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u59 Z1351 59),Z3452,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1905,Z3897,(R u1 Z420 1)⟩,⟨(R u48 Z786 48),(R (R Z2247 u43 43) u60 60),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨Z1129,(R u62 Z2762 62),Z1129,Z1129⟩,⟨(R u124 Z1430 124),Z3536,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z596,(R (R Z1983 u47 47) u55 55),Z3951,Z596⟩,⟨(R u82 Z910 82),(R (R Z2328 u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1211,(R (R Z2989 u50 50) u60 60),Z1211,Z1211⟩,⟨(R u32 Z1503 32),Z3619,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R u62 (R u32 Z1516 32) 62),Z3641,Z184⟩,⟨Z625,(R (R Z2009 u111 111) u119 119),Z3976,Z625⟩,⟨Z950,(R u62 Z2339 62),Z950,Z950⟩,⟨(R (R Z1234 u96 96) u120 120),(R u63 (R u59 Z3031 59) 63),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z276 69),(R u107 Z1780 107),Z3759,(R u69 Z276 69)⟩,⟨Z694,(R u107 Z2091 107),(R (R Z4129 u56 56) u120 120),Z694⟩,⟨(R u82 Z1009 82),Z2525,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),Z3320,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u69 Z341 69),Z1866,Z3855,(R u69 Z341 69)⟩,⟨(R Z772 u111 111),(R u98 Z2163 98),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u18 Z1081 18),(R u124 Z2693 124),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3464,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z497,(R u98 Z1936 98),Z3913,Z497⟩,⟨(R u48 (R u32 Z797 32) 48),(R u124 (R u107 Z2259 107) 124),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1156,Z2922,Z1156,Z1156⟩,⟨(R (R Z1469 u31 31) u61 61),Z3546,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1617 32),Z3686,(R u69 (R u65 Z221 65) 69)⟩,⟨Z637,(R u48 Z2016 48),Z4038,Z637⟩,⟨(R (R Z966 u67 67) u81 81),Z2362,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1265,(R u128 (R u124 Z3109 124) 128),Z1265,Z1265⟩⟩,⟨⟨Z308,(R u34 Z1810 34),Z3773,Z308⟩,⟨Z716,(R u34 Z2119 34),(R (R Z4162 u56 56) u120 120),Z716⟩,⟨Z1038,Z2594,Z1038,Z1038⟩,⟨(R u82 Z1325 82),Z3328,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z399,(R u69 Z1887 69),Z3874,Z399⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,Z3489,Z1394,Z1394⟩⟩,⟨⟨Z517,(R u98 Z1948 98),Z3923,Z517⟩,⟨Z814,(R (R Z2299 u47 47) u61 61),Z814,Z814⟩,⟨(R (R Z1180 u95 95) u119 119),Z2958,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1479,Z3595,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3726,(R u69 (R u65 Z231 65) 69)⟩,⟨Z647,(R (R Z2058 u112 112) u120 120),(R (R Z4046 u56 56) u120 120),Z647⟩,⟨(R u18 Z972 18),(R (R Z2379 u112 112) u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u128 (R u124 Z3115 124) 128),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z319,(R u98 Z1829 98),Z3813,Z319⟩,⟨Z721,(R u98 Z2145 98),Z721,Z721⟩,⟨Z1053,Z2636,Z1053,Z1053⟩,⟨Z1341,Z3341,Z1341,Z1341⟩⟩,⟨⟨Z403,(R u69 Z1894 69),Z3881,Z403⟩,⟨(R u32 Z783 32),Z2223,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u82 Z1115 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1411 32),Z3496,(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨(R u107 Z557 107),Z1962,Z3940,(R u107 Z557 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2324 u111 111),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1187 32),(R (R Z2964 u123 123) u125 125),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3615,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1739 98),Z3739,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u69 Z659 69),Z2064,Z4104,(R u69 Z659 69)⟩,⟨(R u82 Z999 82),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1839 98),Z3848,(R u69 Z330 69)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2154 98),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1064,(R (R Z2645 u119 119) u123 123),Z1064,Z1064⟩,⟨(R u59 Z1356 59),Z3456,(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1917 34),Z3902,(R u1 Z421 1)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u124 (R u107 Z2252 107) 124),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2776 u50 50) u56 56),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u124 Z1436 124),Z3538,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z617,(R (R Z1984 u47 47) u55 55),(R (R Z3957 u56 56) u120 120),Z617⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2329,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1214,(R u124 Z2994 124),Z1214,Z1214⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3620,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2522920 ok2522920)
