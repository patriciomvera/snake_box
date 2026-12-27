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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469696) (lf 155655) (lf 155655)) (lf 15637881001) (lf 14027432077) (lf 3457297)) (node (lf 82209907429036952849055752) (lf 3288719377) (lf 9003002018649834406036) (lf 3260741)) (node (lf 17044376608787) (lf 35737953443865) (lf 133056343867619) (lf 3211639)) (node (lf 53330676293663) (lf 1630279) (lf 202317387923504) (lf 95668115193886))) (node (node (node (lf 92919001391241) (lf 119860592590926) (lf 92919001391241) (lf 92919001391241)) (lf 12550791339) (lf 1712209) (lf 3408159)) (node (lf 3422740499) (lf 92487031301390908245950482) (lf 14564270233) (lf 3539279)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 6913024039) (lf 85771570872336)) (node (lf 88521156264080) (lf 7047159881) (lf 133605831098546) (lf 12482723875))) (node (node (node (lf 1155085) (lf 1876064) (lf 1155085) (lf 1155085)) (lf 15906218155) (lf 114912791199944) (lf 3244331)) (node (lf 17044108140563) (lf 7852236853) (lf 990912328639266970) (lf 3408225)) (node (lf 121508719730829) (lf 68723570860077) (lf 13282128667113555558440) (lf 86871619387416)) (node (lf 125356406571176) (lf 50033081294923) (lf 1908953) (lf 11677728814))) (node (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 7852433491) (lf 3391803)) (node (lf 84628054252200188107210772) (lf 3691307031) (lf 121510733389981) (lf 3457387)) (node (lf 720663361889681550) (lf 581699) (lf 129758144315562) (lf 10469269532)) (node (lf 3288670247) (lf 15772377291) (lf 3293443) (lf 128655075131446)))) (node (node (node (node (lf 1543577607) (lf 15435874368) (lf 1543577607) (lf 1543577607)) (lf 58827026571307) (lf 8707854109071898132620) (lf 3277077)) (node (lf 97317584773257) (lf 4362477585) (lf 14161600663) (lf 3211591)) (node (lf 50031738724379) (lf 101717107875993) (lf 860261) (lf 3342711)) (node (lf 53328528777233) (lf 12027628456416746422278) (lf 7852679251) (lf 10603749406))) (node (node (node (lf 109962438312073) (lf 126457662455886) (lf 109962438312073) (lf 109962438312073)) (lf 1417261) (lf 5436465225) (lf 3522847)) (node (lf 5570453523) (lf 133603213615283) (lf 51133398212635) (lf 3342675)) (node (lf 14698373275) (lf 102816351084699) (lf 128108608643239) (lf 102264245534736)) (node (lf 811043) (lf 14027399367) (lf 13724904574675183108148) (lf 14630469667))) (node (node (node (lf 13758505101) (lf 1015904) (lf 13758505101) (lf 13758505101)) (lf 12684992653) (lf 1728595) (lf 3408175)) (node (lf 10256632912558071889926) (lf 16443154611) (lf 53332555817037) (lf 3514795)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 1049465172316979368) (lf 102264782405656)) (node (lf 56628003266567) (lf 12175256455500821782594) (lf 134155989614776) (lf 128654538260526))) (node (node (lf 13892722831) (lf 96768768688294) (lf 5973385237) (lf 3326269)) (node (lf 84122774184073) (lf 101717107859607) (lf 121510666272924) (lf 3285391)) (node (lf 87971601760398) (lf 598083) (lf 8389501035) (lf 10469507100)) (node (lf 3825606697) (lf 6241755211) (lf 3514795) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 13825065027) (lf 2617368583) (lf 2617368583)) (lf 10994736874783114616866) (lf 1504246261309063182) (lf 3375385)) (node (lf 7674566190327676371080) (lf 97318457409680) (lf 14094483606) (lf 3162443)) (node (lf 50031738707987) (lf 12416524441) (lf 1908965) (lf 3375485)) (node (lf 53330676293657) (lf 15503843527) (lf 7718199347) (lf 10604027934))) (node (node (node (lf 1663117) (lf 14630518874) (lf 1663117) (lf 1663117)) (lf 4094042157) (lf 6510223437) (lf 3260709)) (node (lf 46732801155093) (lf 133053390684339) (lf 1558296054712582170) (lf 3359067)) (node (lf 51131384569883) (lf 103366643761306) (lf 127558852821158) (lf 119856431841296)) (node (lf 434217) (lf 14564335817) (lf 942183) (lf 16241279011))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 12470512450370236071954) (lf 3522863)) (node (lf 12282224791) (lf 16443220149) (lf 68725718605853) (lf 3342691)) (node (lf 18144022454287) (lf 103916332548268) (lf 58830516477995) (lf 10201333784)) (node (lf 127005338443943) (lf 129206509478091) (lf 1711436585662906428) (lf 12214337590))) (node (node (lf 11745353871) (lf 96218677297294) (lf 14832804051) (lf 3440961)) (node (lf 101715631349911) (lf 828762948696850582) (lf 1585320401323098192) (lf 3457393)) (node (lf 18144022470673) (lf 696393) (lf 8389500973) (lf 10469769244)) (node (lf 11879653543) (lf 5436448781) (lf 3178761) (lf 12483076154)))) (node (node (node (node (lf 79187223900077411688054791) (lf 15435874371) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 936862535504150670) (lf 3277083)) (node (lf 1543675923) (lf 32439284441139) (lf 1549287205720621080) (lf 3359055)) (node (lf 102815008792731) (lf 33539064422427) (lf 7047274595) (lf 3506557)) (node (lf 88521357598865) (lf 7047028807) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 1400987) (lf 128657491050586) (lf 1400987) (lf 1400987)) (lf 7315365933) (lf 6510223377) (lf 3211559)) (node (lf 117108525703317) (lf 4094107701) (lf 120960977617098) (lf 3539291)) (node (lf 121508719730843) (lf 35738222026797) (lf 1908841) (lf 128652524994576)) (node (lf 1876137) (lf 14564270217) (lf 2007273) (lf 11677466670))) (node (node (node (lf 43432789811215) (lf 1876092) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 16309248211) (lf 3359031)) (node (lf 48932092846103) (lf 3825655847) (lf 53332555702301) (lf 3309929)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 126455515512999) (lf 15772262603) (lf 3195139) (lf 12214599734))) (node (node (lf 927837191354318991) (lf 35737416622121) (lf 16443449557) (lf 3547567)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 1859683) (lf 3277173)) (node (lf 35736342749209) (lf 1745101) (lf 130307833233580) (lf 128653330300956)) (node (lf 12416589993) (lf 15906480331) (lf 3178765) (lf 133053390143546))))) (node (node (node (node (node (lf 286727) (lf 786496) (lf 286727) (lf 286727)) (lf 15637749897) (lf 15906611405) (lf 3490065)) (node (lf 88520417992841) (lf 4362477613) (lf 14564352199) (lf 3293509)) (node (lf 32437673631771) (lf 11511025036863824265240) (lf 133056612303075) (lf 3252619)) (node (lf 35736342732825) (lf 56630151028807) (lf 202317119488048) (lf 100066161770526))) (node (node (node (lf 110511187435657) (lf 13825212494) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 53331750412365) (lf 3440927)) (node (lf 5570224147) (lf 92487031319405306755432466) (lf 1777817) (lf 3342673)) (node (lf 12550660251) (lf 103916399648939) (lf 6912794663) (lf 86871082516496)) (node (lf 319523) (lf 5973286921) (lf 2007157) (lf 524323))) (node (node (node (lf 1207006484530167821) (lf 15435874400) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12685025453) (lf 114912791199888) (lf 3309867)) (node (lf 17044108140551) (lf 12416622771) (lf 120410617757850) (lf 3440993)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 15638257865) (lf 10200834072)) (node (lf 1368103) (lf 58829174317131) (lf 1908921) (lf 11677769774))) (node (node (node (lf 9961593105863934074886) (lf 15704490090) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524477583) (lf 5704933397) (lf 3506491)) (node (lf 84628054252200188107210760) (lf 11437233557518980268054) (lf 121510666338508) (lf 3506539)) (node (lf 720663361889681550) (lf 614467) (lf 1062978719843958954) (lf 95667980976156)) (node (lf 3825541159) (lf 1053962173398221003) (lf 3326211) (lf 133053121708086)))) (node (node (node (node (lf 2617319431) (lf 15704342592) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 1695823) (lf 3162391)) (node (lf 114910844559497) (lf 97318524526737) (lf 14497235142) (lf 3260743)) (node (lf 32437673615379) (lf 12416639145) (lf 893029) (lf 3449251)) (node (lf 53330676293661) (lf 12027736542807803314182) (lf 7852679219) (lf 113260301500446))) (node (node (node (lf 1171597) (lf 128656685744206) (lf 1171597) (lf 1171597)) (lf 3288703019) (lf 6510223439) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 133603213631667) (lf 50033349713947) (lf 3178841)) (node (lf 981886983952629915) (lf 846779546229620890) (lf 128108608413863) (lf 9664200720)) (node (lf 368675) (lf 14564270279) (lf 16443662549) (lf 786467))) (node (node (node (lf 11611119757) (lf 15435874405) (lf 11611119757) (lf 11611119757)) (lf 15906349229) (lf 63228026200147) (lf 3440943)) (node (lf 100615985504407) (lf 12685090997) (lf 68725987057755) (lf 3539297)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 1925227) (lf 10201071640)) (node (lf 88858040197222780681601030) (lf 12175328513094859710530) (lf 68726792364093) (lf 133052584837166))) (node (node (lf 96217938927759) (lf 792729753094504590) (lf 6241820693) (lf 3350935)) (node (lf 101715094462613) (lf 100617327796375) (lf 121510263619740) (lf 3375473)) (node (lf 87421510402190) (lf 630851) (lf 7315742797) (lf 10469531676)) (node (lf 7046832169) (lf 7315497035) (lf 3547567) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 10994736881380184383522) (lf 1504246261309030414) (lf 3424537)) (node (lf 7674638247921714299016) (lf 97318457376912) (lf 1777753) (lf 3195211)) (node (lf 10404224882845128286226) (lf 833265998702641304) (lf 1941733) (lf 3391869)) (node (lf 53330676293649) (lf 126457663258823) (lf 134706483716307) (lf 15369224222))) (node (node (node (lf 1269903) (lf 14630559834) (lf 1269903) (lf 1269903)) (lf 3288702989) (lf 6510223433) (lf 3309861)) (node (lf 10182981059645284720658) (lf 1482805) (lf 1558295504352788506) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 1044962122311188646) (lf 9664462864)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 942135) (lf 1015843))) (node (node (node (lf 17043571204103) (lf 16241279077) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349391) (lf 14698586323) (lf 3162419)) (node (lf 100066162573463) (lf 9002857885867424759956) (lf 68725987057749) (lf 3359079)) (node (lf 17044242358287) (lf 103915929829532) (lf 1630362445917470794) (lf 10201374744)) (node (lf 127005875314855) (lf 13893214411) (lf 1711436585126035516) (lf 12214362166))) (node (node (lf 13892837519) (lf 1450033) (lf 16443416787) (lf 3473729)) (node (lf 101715094462601) (lf 101167352037526) (lf 1585320401323098144) (lf 3482023)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 10469810204)) (node (lf 12416524455) (lf 7315628109) (lf 3211529) (lf 15369453626)))) (node (node (node (node (lf 40133852209159) (lf 15704342595) (lf 40133852209159) (lf 40133852209159)) (lf 12550774955) (lf 114363102478478) (lf 3490077)) (node (lf 1812111379) (lf 32439284424723) (lf 1777877) (lf 3408207)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 7047274567) (lf 3539325)) (node (lf 88521223381137) (lf 4899528713) (lf 134156727894226) (lf 10604216350))) (node (node (node (lf 1663131) (lf 133055537627226) (lf 1663131) (lf 1663131)) (lf 7315234829) (lf 101553310987325458780586000) (lf 3309863)) (node (lf 116560313385109) (lf 3825639445) (lf 990912328639266970) (lf 3244381)) (node (lf 121508719763613) (lf 35738222026781) (lf 7047274569) (lf 133050571571216)) (node (lf 1482925) (lf 15638012041) (lf 2007257) (lf 11677491246))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 133055538430163) (lf 3522871)) (node (lf 48932092846101) (lf 3825655831) (lf 68725987057693) (lf 3342697)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 130307900334251) (lf 133051108442136)) (node (lf 126456052383911) (lf 129207314800843) (lf 3219847) (lf 12214640694))) (node (node (lf 1187857) (lf 3288719401) (lf 16443482325) (lf 3178821)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 53328528793625) (lf 1876173) (lf 130307430383788) (lf 133051376877596)) (node (lf 11879653513) (lf 13758980237) (lf 3195149) (lf 12483264570))))) (node (node (node (node (node (lf 548871) (lf 827456) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 14832738445) (lf 3522833)) (node (lf 97317584773263) (lf 3288702993) (lf 14564352151) (lf 3342661)) (node (lf 50029859676187) (lf 101717107974297) (lf 1876069) (lf 3277175)) (node (lf 53328528777241) (lf 43435608825863) (lf 1990771) (lf 102265185058846))) (node (node (node (lf 109961364504713) (lf 13825253454) (lf 109961364504713) (lf 109961364504713)) (lf 15772016811) (lf 5436465229) (lf 3473695)) (node (lf 3422773267) (lf 102816619602099) (lf 1794139) (lf 3162451)) (node (lf 14698143899) (lf 103916399648923) (lf 13208337187768711561254) (lf 95667175669776)) (node (lf 352291) (lf 7047028745) (lf 68727329415253) (lf 548899))) (node (node (node (lf 10537279629) (lf 15704342624) (lf 10537279629) (lf 10537279629)) (lf 11879686285) (lf 114912791167120) (lf 3326251)) (node (lf 30238650343447) (lf 12685058227) (lf 1810525) (lf 3473761)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 15638257833) (lf 95667712540696)) (node (lf 56628003282983) (lf 58829979623499) (lf 1777849) (lf 15369355310))) (node (node (node (lf 10671497359) (lf 16241361010) (lf 10671497359) (lf 10671497359)) (lf 96218744414351) (lf 6241853525) (lf 3522875)) (node (lf 84628054252200188107194376) (lf 101717107957927) (lf 995415378645057692) (lf 3539307)) (node (lf 87971601793174) (lf 680003) (lf 129207784521898) (lf 100066027552796)) (node (lf 2751782921) (lf 1679437) (lf 3350935) (lf 12214829110)))) (node (node (node (node (lf 4764803079) (lf 16241279040) (lf 4764803079) (lf 4764803079)) (lf 58827831894059) (lf 43435743043599) (lf 3211543)) (node (lf 114910844690577) (lf 97318524493969) (lf 14497235094) (lf 3342663)) (node (lf 50029859659795) (lf 12416639129) (lf 958565) (lf 3187075)) (node (lf 35736342700049) (lf 13893181639) (lf 64329148424243) (lf 119857371365406))) (node (node (node (lf 1269901) (lf 133054732320846) (lf 1269901) (lf 1269901)) (lf 4094009387) (lf 53331750412305) (lf 3195173)) (node (lf 29138736029715) (lf 102266796671155) (lf 1558296054712647754) (lf 3211609)) (node (lf 1286173) (lf 103366643826858) (lf 127008828350631) (lf 9664225296)) (node (lf 434211) (lf 15638012103) (lf 16443662517) (lf 15435874339))) (node (node (node (lf 13758603405) (lf 15436914790) (lf 13758603405) (lf 13758603405)) (lf 15906218125) (lf 50033483997203) (lf 3457327)) (node (lf 10671562903) (lf 12416622741) (lf 53332555816989) (lf 3195235)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 59930565173291) (lf 113259898847256)) (node (lf 88859811120682653817520134) (lf 12175328519691929477186) (lf 1711436585663037532) (lf 11677958190))) (node (node (lf 113810124972175) (lf 96768768688270) (lf 7852433429) (lf 3375425)) (node (lf 119307280507029) (lf 101167352135846) (lf 53332555735073) (lf 3408241)) (node (lf 1318945) (lf 696387) (lf 7315742765) (lf 113260167282716)) (node (lf 3825541129) (lf 6241787981) (lf 3383707) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 786499) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 1504245711217672206) (lf 3522841)) (node (lf 7674638256168252850316) (lf 97318323159184) (lf 53332287332377) (lf 3244363)) (node (lf 10404369013426366930962) (lf 1531963) (lf 2007269) (lf 3416479)) (node (lf 88521357631641) (lf 1646665) (lf 134706483716275) (lf 126454441230366))) (node (node (node (lf 1400975) (lf 15369715802) (lf 1400975) (lf 1400975)) (lf 7315267629) (lf 53331750363153) (lf 3326245)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 121510733439179) (lf 3473755)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 127558852591782) (lf 15369109520)) (node (lf 1417385) (lf 14027399305) (lf 843831) (lf 100067235512366))) (node (node (node (lf 43431850270727) (lf 16242221170) (lf 43431850270727) (lf 43431850270727)) (lf 26941189316623) (lf 16309199059) (lf 3277107)) (node (lf 1253401) (lf 1499191) (lf 53332555767837) (lf 3178857)) (node (lf 1288047087694594070) (lf 35738221944865) (lf 1630362445917470762) (lf 15369175064)) (node (lf 127005875364007) (lf 129207314784459) (lf 3162371) (lf 113261912113206))) (node (node (lf 13892968591) (lf 35737416622125) (lf 14295916693) (lf 3506497)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 1585320401323032608) (lf 3506545)) (node (lf 53328528793629) (lf 1679561) (lf 130307900154029) (lf 15369207836)) (node (lf 11342766217) (lf 14027432139) (lf 3293449) (lf 126456320278586)))) (node (node (node (node (lf 9740205152083120300038) (lf 16241279043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167038635) (lf 114363102445710) (lf 3522845)) (node (lf 5570207763) (lf 63225878470707) (lf 14564368537) (lf 3457359)) (node (lf 12550643867) (lf 1414163272303001626) (lf 7047274535) (lf 3383707)) (node (lf 88521290514584) (lf 5973352521) (lf 134156727894194) (lf 11677319203))) (node (node (node (lf 1663147) (lf 14630748250) (lf 1663147) (lf 1663147)) (lf 11879686315) (lf 114912858316945) (lf 3162411)) (node (lf 116560313417877) (lf 7852204085) (lf 120960977617050) (lf 3318163)) (node (lf 121506572181645) (lf 68723839311931) (lf 7047274537) (lf 9664692240)) (node (lf 1876141) (lf 8560262142083443769480) (lf 2007225) (lf 113261375242286))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 1744981) (lf 3211577)) (node (lf 48932092846089) (lf 3691405351) (lf 105181121517887267174711324) (lf 3359083)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 129758144512202) (lf 10201563160)) (node (lf 126456052433063) (lf 14698537163) (lf 3227907) (lf 15369420854))) (node (node (lf 82209907429036952849072140) (lf 35737416622097) (lf 14832803989) (lf 3195205)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 133606435250403) (lf 3342709)) (node (lf 35736342749201) (lf 1876181) (lf 202317388120144) (lf 10469998620)) (node (lf 15637815465) (lf 14832771277) (lf 3326221) (lf 548928))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1876032) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1400875) (lf 15906480269) (lf 3424531)) (node (lf 114910844559501) (lf 4362477609) (lf 14564253847) (lf 3162439)) (node (lf 32437539397651) (lf 12416639157) (lf 827491) (lf 3309943)) (node (lf 35736342732817) (lf 56630151012359) (lf 7852679267) (lf 10603724830))) (node (node (node (lf 109962438246537) (lf 15369617486) (lf 109962438246537) (lf 109962438246537)) (lf 15772115115) (lf 53331750412361) (lf 3490079)) (node (lf 5570256915) (lf 133602945179827) (lf 51133398278171) (lf 3277139)) (node (lf 120409073901723) (lf 103916399583387) (lf 128108608643271) (lf 100065222246416)) (node (lf 417827) (lf 99135754527527676485877768) (lf 68727329415221) (lf 13825064995))) (node (node (node (lf 11611021453) (lf 16241279072) (lf 11611021453) (lf 11611021453)) (lf 15906250925) (lf 114912656949392) (lf 3359023)) (node (lf 30238650327047) (lf 12148170901) (lf 53332555817045) (lf 3490145)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 15638012073) (lf 100065759117336)) (node (lf 56628540203047) (lf 58829979639883) (lf 15638143161) (lf 126455514972206))) (node (node (lf 11745239183) (lf 792729753094504590) (lf 7852466261) (lf 3277117)) (node (lf 88520954929301) (lf 101717107957911) (lf 121510666338460) (lf 3244397)) (node (lf 87971601793166) (lf 811075) (lf 1941613) (lf 102265050841116)) (node (lf 7046766631) (lf 5436448843) (lf 3482023) (lf 12482773050)))) (node (node (node (node (lf 1543626759) (lf 1015872) (lf 1543626759) (lf 1543626759)) (lf 10994520702001000833058) (lf 1504246261309063238) (lf 3277079)) (node (lf 6493974569610265067656) (lf 97318457409704) (lf 14497136790) (lf 3424585)) (node (lf 50031738740763) (lf 12416622745) (lf 1876195) (lf 3219847)) (node (lf 53328528744465) (lf 15503794375) (lf 7718330451) (lf 10603986974))) (node (node (node (lf 1400973) (lf 13825441870) (lf 1400973) (lf 1400973)) (lf 7315234859) (lf 5436465169) (lf 3227941)) (node (lf 46730922074131) (lf 133053122248883) (lf 1558296054712647706) (lf 3277145)) (node (lf 51129237069837) (lf 103366643826842) (lf 127558852821190) (lf 113259361976336)) (node (lf 368681) (lf 13490512009) (lf 1103514964915290292) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 63228026183699) (lf 3506479)) (node (lf 12282175639) (lf 12685058197) (lf 68725718605909) (lf 3309923)) (node (lf 1302559) (lf 103916399599773) (lf 59930564976683) (lf 119856968712216)) (node (lf 100617059377319) (lf 120410416455883) (lf 1711436585663037500) (lf 102266795671606))) (node (node (lf 113811198713999) (lf 96768768655502) (lf 14564368595) (lf 3408193)) (node (lf 88520954929289) (lf 101167352135830) (lf 53332287299617) (lf 3441009)) (node (lf 18144022470681) (lf 630857) (lf 8389501005) (lf 119857237147676)) (node (lf 7046897705) (lf 7315529805) (lf 3424519) (lf 12483035194)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 11745468587) (lf 114363102478534) (lf 3244315)) (node (lf 7674638256168252833928) (lf 1466419) (lf 53332287234073) (lf 3342667)) (node (lf 10671595675) (lf 33539064487963) (lf 1892455) (lf 3473789)) (node (lf 88521357631633) (lf 5973286983) (lf 134706483585203) (lf 128653464518686))) (node (node (node (lf 1663119) (lf 126458467762266) (lf 1663119) (lf 1663119)) (lf 4094009357) (lf 5436416017) (lf 3162407)) (node (lf 99516339658901) (lf 4094074931) (lf 121510733373595) (lf 3490139)) (node (lf 121506840682651) (lf 35738222026805) (lf 127008761233574) (lf 126453501706256)) (node (lf 1482921) (lf 15638143177) (lf 205616325640246) (lf 102266258800686))) (node (node (node (lf 25840603766799) (lf 1015909) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 133605361361107) (lf 3309875)) (node (lf 48929945346057) (lf 3825655859) (lf 68725987057741) (lf 3211625)) (node (lf 1288047087694594062) (lf 11806208974138999439392) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 100067236446375) (lf 14698520779) (lf 3187075) (lf 119858981978166))) (node (node (lf 113811198828687) (lf 3288719405) (lf 14832836821) (lf 3522881)) (node (lf 7969822190145161576596) (lf 1515577) (lf 1585320401054597152) (lf 3539313)) (node (lf 18144022437905) (lf 1745097) (lf 130307833233612) (lf 126454307012636)) (node (lf 15637749927) (lf 14832738507) (lf 3326217) (lf 128655343566906)))) (node (node (node (node (lf 9740205152083657170950) (lf 1015875) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15772000427) (lf 113813011087502) (lf 3359007)) (node (lf 1812127763) (lf 63225878437907) (lf 1777865) (lf 3490127)) (node (lf 14698127515) (lf 1414163272302936090) (lf 6913024071) (lf 83572547584016)) (node (lf 88521290481808) (lf 7047094345) (lf 134156727763122) (lf 12214255651))) (node (node (node (lf 909820593553129612) (lf 827488) (lf 909820593553129612) (lf 909820593553129612)) (lf 12684992683) (lf 114912858284177) (lf 3195179)) (node (lf 1237015) (lf 4094074901) (lf 120960977551514) (lf 3375457)) (node (lf 121508719730837) (lf 68723570860085) (lf 7047028777) (lf 85772107743256)) (node (lf 1876149) (lf 1663051) (lf 16443449529) (lf 119858445107246))) (node (node (node (lf 43432789794823) (lf 15436054630) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 5973385299) (lf 3359035)) (node (lf 84628054144109948558278664) (lf 3691405335) (lf 121510733455517) (lf 3391851)) (node (lf 88521357615247) (lf 1441187618644951072) (lf 129758144512170) (lf 86871887822876)) (node (lf 1384489) (lf 15772278987) (lf 3260675) (lf 126456051843126))) (node (node (lf 82209907429036952849072136) (lf 4362477615) (lf 16443416725) (lf 3227973)) (node (lf 1269787) (lf 35737953542169) (lf 128658297356515) (lf 3162487)) (node (lf 53328528793617) (lf 125358554317000) (lf 202317388120112) (lf 10603487262)) (node (lf 12416524425) (lf 15906513101) (lf 3244303) (lf 13825065024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f02433c4590915 0x15ca434c7330502 0xa243dc486b8a16 0x9fc395486d8502) (w 0x103a436c86d0e4a 0xec41bf486f8856 0x107c1d4841a90e3 0x21d602b825890e7)) (q (w 0x187a369c71d0da5 0x21e633688778e3a 0x1c74336487b82aa 0x21fe43c835c90fb) (w 0x106a440c10f02a9 0x22160378883887a 0xd7c33bc5eb0ced 0xd7c2f48674910f))) (q (q (w 0x43c3f748898c4e 0x223627e852e9117 0x191a447c4a106fd 0x60427b48918e3a) (w 0x20dc08787f49127 0x225e43b86be912b 0x1c7432f489982b2 0x227621c87369137)) (q (w 0x18ca44fc4390e45 0xdcc0d986830d7a 0x228e0f982ee9143 0x12e2452c87d0c8d) (w 0xbdc17748a787b6 0x22ae22c84b89153 0x1074456c3f510e1 0xe341e9837e915f)))) (q (q (q (w 0x22ce38e86ea9163 0xdfa45ac0370839 0xdfa45bc43d087e 0x17ac31448b98812) (w 0x19fc38186e68c53 0x180a2b9c3730ae6 0x22ee37a86038d92 0xbba45ec22304e1)) (q (w 0x224437548bf8556 0x230e155832c9183 0x1892462c27f06bd 0xbba463c64d0de6) (w 0x70c17a48c9817e 0x10e40c784f69197 0x233e0878156919b 0x22bc20f48d18302))) (q (q (w 0x234e1068258915f 0x23560c0817d0e65 0x194a46bc391106d 0x6cc150862b0e1a) (w 0x2366068816a8ca7 0x123a46dc33d06b1 0x158246ec3a90762 0x56246fc26d006e)) (q (w 0xab2470c17b018a 0x226c33648e38586 0xd6c473c31b11cb 0x1de2474c181067a) (w 0x23ae3b7876d07b6 0x23b62f3864d04b5 0x14c2477c1590c4a 0x21e40ac48f183aa))))) (q (q (q (q (w 0x226427a48f386ba 0x1c4c38a86c091eb 0x176c356849891ef 0x23e606681648bb7) (w 0x1e0247dc0cd02d1 0x1c43da48fd91f2 0x24062f6871091ff 0x19d4481c6c90d8d)) (q (w 0xd74483c4f5120b 0x1a76379869c9213 0x193c34fc6c90d3d 0x243612d84131217) (w 0x19ba487c89709e9 0xd72488c7130e2a 0x244e36385e90cea 0x1afc48ac71d0d61))) (q (q (w 0x24662f48662922f 0x188448dc7150cc1 0x246648c86b6923b 0x247e08e811f0fd9) (w 0x1c42490c19511f1 0x1ba43184923922a 0x2ce05981b30c12 0x223a492c391082d)) (q (w 0x179c326488f893a 0x23b647686728c9b 0x191e2f6864704b5 0xc7232cc71d0cb1) (w 0x22cc30f4927852e 0x160c2f586f69253 0x24b62f586509257 0xbd2497c21704d9)))) (q (q (q (w 0x1c54389493183aa 0x17a62f486269267 0x6cc32e870f0c59 0x24d603b816a8c4f) (w 0x24de091807302cd 0xdca49cc07704d9 0x21640e0493b8cf6 0x6cc2f28634927b)) (q (w 0x18d603a82708bcb 0xcb4172803304e1 0x12fa49fc2150662 0x1c40b3494187ba) (w 0x251628a859c9287 0xcb24a3c489083d 0xcca4a4c32f0072 0x48c0b3894b806a))) (q (q (w 0x96c44886be929b 0x2546038816a929f 0x1a6420949538246 0x88c2b049558bda) (w 0x25564aa86be92af 0x157a480c9010d31 0x23b41ae495989fa 0x257638e869892b7)) (q (w 0x1c54359495f8d7e 0x258e1c8841c92c3 0x18924b2c38d0839 0x25a620989678d3a) (w 0x176e1b985db0cf9 0xb3c23e813f0179 0x107401b841692d7 0x25be1ee84b892db)))))) (q (q (q (q (q (w 0x9c24b8c1d50a69 0xcec3be497383aa 0xcec3fc4975867a 0xd243e649778ef6) (w 0x22240ac49798ec6 0x189e313830292f7 0x166a4bec2c70179 0x9b24bfc50f0a2a)) (q (w 0x260e03a89818442 0x160c4c2c5e70de1 0xec2b08502930f 0x212426888309313) (w 0x92c2b0498b8ee2 0xffc2bd498d847e 0xde4223498f8a26 0x1b724c9c3771323))) (q (q (w 0x83418f49958e3a 0x9f41af49978686 0x266e476835e9333 0x26760178035011d) (w 0x15542bf88b30db9 0x268643e86dc933f 0xdfa4d1c9950e21 0xb2c19749a588a6)) (q (w 0x239418e49a78586 0x17524d5c35b1353 0x1c31589ad8e1a 0x26c610489af8366) (w 0xd724d9c20d04b9 0x1a4dac259114a 0x15522eac5d70baa 0x155a2ebc5ed0dba)))) (q (q (q (w 0x24cc37646dd8dba 0x1b762f686dc936f 0x19844dcc7150c91 0x26ee23884ea8cc3) (w 0x1f3a472c8e5063d 0x17ac33249bd85fa 0x140628785008bd7 0x1592332c89b0e21)) (q (w 0x107a4dfc0390076 0xdc2b249c187b6 0x22cc34c49c3806a 0x179e2f386728d33) (w 0x1bc2459c22304d9 0x1bcc37045e78bce 0x8fc121826c8de3 0x271e0f8826c938b))) (q (q (w 0xc724e4c03904e1 0x8342ab429d853a 0x273638a86de9397 0x1b7a460c8c104b1) (w 0x1c3435246df9372 0x1c3434846a58cf6 0xdcc1e4867b0d23 0x273e2b485d29373)) (q (w 0x123a4e8c29705dd 0x116426149d3871a 0x275e2b4858093ab 0x107a451c8a303b1) (w 0xcc20d49d98722 0x27761a1876893b7 0x277e136803902cd 0x12344f0c47706fd))))) (q (q (q (q (w 0x9b24f1c3fd11ba 0xfdc25e49e58072 0x27a60dd829493cf 0xdfa4f5c20d0fcd) (w 0x120c25c49ed88e2 0xa4c0da829093df 0xa4e03989468523 0x9c24a3c1b50625)) (q (w 0x23042c049f1844a 0x27d603b841e93e7 0x762328c92b0ca1 0x228c17a492b83e6) (w 0x17b438885d29147 0x1c4d6867a8bdb 0xa6c4d7467b86e6 0x1940b349ad8532))) (q (q (w 0x27e615582f493ef 0x13fa4fdc2ab0665 0x244c27944ff8a1e 0x139c1bc84e893fb) (w 0x13a621c84f689cf 0x1bd24ffc03b083d 0x11642464a018d92 0x281623d859a9407)) (q (w 0x105a503c457097a 0x15c3934a0987b6 0xff420280929417 0x55444b84f2941b) (w 0x12e407f84c5141f 0x130a508c45913aa 0xaac2d049e793ce 0x285629685009427)))) (q (q (q (w 0x19ea50bc7150c41 0xea429a4a198782 0xec25c4a1b8766 0xd241ad4a1d897a) (w 0x12b42f686b0943f 0x122424384808bdb 0x10444af84f08903 0x15a42a94a218856)) (q (w 0x28961d780289447 0xcf43f24a2783fe 0x285c3594a298fa2 0x43c25888810d67) (w 0xf1c08284b0942f 0x1b8437986b49457 0x1b861e38559095a 0x28b616482d10659))) (q (q (w 0x55c517c89709ed 0x28ce02c842d1463 0x25a51ac10302a9 0xe442484a378052) (w 0x28ee26584b09473 0x276a4e3c9c704e1 0x245c27949db8076 0x5a251fc4af147b)) (q (w 0x290e0368a418332 0x220a500ca010d8d 0xaac2ce4a45879e 0xd6c17f8498948f) (w 0x174c38987150cde 0x18cc35681b3068a 0x1a0c33e86bd0e1e 0x10cc2be46ad86e6))))))) (q (q (q (q (q (q (w 0x46c0b34a498a76 0x293622c87be9497 0x586032819902c1 0x13dc527c95f081d) (w 0x294e19a833094a3 0x15f252aca2f02a9 0x45c3b14a578856 0x5ec0c28a598f02)) (q (w 0x2976022803e94b7 0x76252fc22713f5 0x1b042794a6183e2 0x1a16342837294c7) (w 0x17242bd81b50a91 0x126c2cf848d05ce 0x29963e283790b56 0x238c0db85490b91))) (q (q (w 0x16d43da4a67855a 0x5aa535c7c714d3 0x24442e94a6d80e6 0x29965328a6a94df) (w 0xc74538c6650ba5 0xa5c09487b70686 0x29ce08f876301fe 0x29d624583df0725)) (q (w 0x29de3658677143d 0x172232dc6790cb5 0xc7253cc745061a 0x28042784a7b8686) (w 0xcb43db4a7d8afa 0x2a062d5859a94ff 0x122a532ca6509fa 0x1b43c04a838726)))) (q (q (q (w 0x13d444b8156950b 0x1c94087843902fe 0x14403980690f02 0x2952543c7b70836) (w 0x1d143c0817b021e 0x124c25180bf01a2 0x2a263db848b0922 0x2a1c3de842b0726)) (q (w 0x2a2e2658a6b0556 0x2a1e54389db14bd 0xbb443681f5012d 0x9cc2d681c10616) (w 0x10ac27a858102da 0x1bb45348a870f7a 0x173438987150d82 0x159c545859f0b46))) (q (q (w 0x101c2ba83ff07f2 0xdfc3e684cb0f8e 0x1602545c7c514ca 0x2a2c3e04a8d8856) (w 0x2a3e0ec82ec9517 0xfe454584b90f7d 0x1f14532837f0806 0x74c11382ac9517)) (q (w 0xb240e085450a62 0x13f42cd85a10aca 0xdfc1fc85751516 0xc6a532c7c514ca) (w 0x1ee4538c33d14e2 0xaac2b287b7040e 0x29942b382970b32 0x2a4648b84f49517))))) (q (q (q (q (w 0x2a4e0878181095e 0x34427a81810f01 0xbbc38987150d82 0x132c2d185bd0b9a) (w 0xcf453f4a958f72 0x14e453c4a7f866a 0x13d42be84930322 0x1c5436086ed09e2)) (q (w 0x156c53f85d30e26 0x2a2c3dc8a950b3a 0x29ac54387bd0856 0x159c1ff87cd0996) (w 0x1c5622a837e8e27 0x1c4e53287c50e26 0x1f02535c3310f6d 0xfe438a47138e26))) (q (q (w 0x293453287c50e26 0x7e4179471394ca 0x172417288e28e2b 0x173411385a30b3a) (w 0x14c436484830e32 0x13c429c86c70a5e 0x132c3de842b14fa 0xffc2b287cd124a)) (q (w 0x11641bf87bf07f2 0x29942b387c508aa 0x1ab2172c71309fa 0xe8414181eb08ce) (w 0x1c642be85810b9a 0x13d436386c90dea 0x33401a81688d5b 0x6040c887810e8a)))) (q (q (q (w 0x10ac3dc86ad02da 0xffc2b289250f7a 0x11541bf83e507f2 0x1f143e1879d0f76) (w 0x1c4c27e8a650ace 0x116453246ad8996 0xb9435687cc8e27 0xb963e087130f7e)) (q (w 0x1514356c1d30a61 0x16b4153859c8e27 0x159401c84be94cb 0x19fe33f837294f3) (w 0x2a1e2be89b70b99 0x1e02545c5390af9 0x34407f8a5b14aa 0x2a242488a5f017e))) (q (q (w 0x128c3a284930726 0x1f1c2da87b51506 0xc6c19e87b89513 0x194c05484ae952b) (w 0xd0419f831703be 0x168c2d685d10382 0x1ac454a82970b3e 0x1b2438e86630e32)) (q (w 0x132c27886c70d7e 0x16143e287c30f3a 0x106c21087cd0b6a 0x89c10f80350f6e) (w 0x1f1c1e88561040e 0x1b1e35f84f4862f 0x187c3e6871d0996 0x106c0bd84211102)))))) (q (q (q (q (q (w 0xd43c087450f6e 0x158406880cf044e 0x1ee230fc0bf07a2 0x29a254ac7250326) (w 0xc5c249848d0c3e 0x158218bc7c705ca 0x10ac544461f877e 0x1f141bf83170f7a)) (q (w 0x1e0405f8a10862f 0x124c1c981250922 0x128c3a281851506 0xff43b189db1506) (w 0x279c1ea84b909c2 0x1f141bf83170f7e 0x16fc17743178f82 0x284608783208b7f))) (q (q (w 0x1522544c30d05e5 0xa9c2cf4a9783ee 0x168c2e64a998b5a 0x2a7608784b09537) (w 0x23f2341c68306e5 0x5b40c0818b14b2 0x10444af84f494b3 0xdca54fc05912bf)) (q (w 0x255427b46a58d4a 0x5ec38e86c692ab 0x1f043e6865f0996 0x1e043a2810f0642) (w 0x106c06880cf0842 0xd410387b714ce 0x2a0c53a8561044e 0xa5c3e2849b091a)))) (q (q (q (w 0x1ade36486b68cbf 0x16ac2cf82e50cbd 0x4a4261465f862e 0x158401c84c28d8f) (w 0x197c3df849b14ea 0x1ac218bc31705ca 0x29dc279465f90fa 0x1c7601e855c8d63)) (q (w 0xe44245487d8abe 0x29d633285d094cf 0x1c764ac84fd0e39 0x55a18bc2e5062e) (w 0xe042094a7780b2 0x2a8e17e835e9543 0x25a602c896902ad 0x16ba552c1f50051))) (q (q (w 0x14442a445af8a2a 0x15ee289857a8a93 0x15e22bbc5130aed 0x69410845798a26) (w 0xe2e1b0838a8423 0xf2a1e6c3630799 0xd8c1e443cb86c6 0x84e0d282128793)) (q (w 0x16a22a0c5090a81 0x69c15145a98a1a 0xa860d382a08547 0x11420e5c1a30395) (w 0x694107445186ca 0x7360d181cc841f 0x13ea1c4c3610711 0x69c32941a98352))))) (q (q (q (q (w 0x194e0d289b089f7 0x1a4d8c3631431 0x178c00345e18bc2 0x17662ec80068bc7) (w 0x1a2eec5dd000d 0x17bc00c40078bbe 0x2ae30380aa8033 0x6ca2efc62b0365)) (q (w 0x18bc0d945ef8c5a 0x18ae31881b28c0f 0xdca0d9c6330365 0x1a041b9462d8cfa) (w 0xe9e34783a686e7 0x16da317c7050b6d 0x1c1c2db46318e02 0x19f638485b68c67))) (q (q (w 0x184a2dbc6ff0b6d 0x1c2c00c46138e16 0x2ae38580aa8033 0x18021d3c70b074d) (w 0x1b2430d46018de6 0x181633c86048c37 0x187230ac6790c29 0x1c34343461d8cf2)) (q (w 0x182e386860a8cf3 0x18f231bc70d0c6d 0x1c342db463d8e1a 0x1a0638786cc8b6f) (w 0x18fa2fdc70f0bf5 0x1c3c349463f8e1e 0x176638785d88d0f 0x18b22f7c70f0bdd)))) (q (q (q (w 0x1c0c2ee462d8e1e 0x181e38186068bbb 0x1a2a33fc7030cfd 0x1ba4003468b8dd2) (w 0x18ae374862a800f 0x17d21b9c6e906e5 0x1af42f045f58d7a 0x1a0e35e86828bc3)) (q (w 0x17f22fbc66b0bed 0x19ac32245fd8cd6 0x19a633586688c8b 0x6a22f1c66b0bc5) (w 0x140a0d4c50706ce 0xe44c445038a1e 0x1a3e0bf8a328cd7 0x1a6a349c2e50e39))) (q (q (w 0x42453d46bd92c2 0x1b3617388e28d93 0x1ba618e86650b9d 0x155a379c33b06b5) (w 0x179c2c046ff8632 0x1c0e35981568e03 0xbca382c5e10cad 0x11c450247078386)) (q (w 0x167423985a08e13 0x1c364b381568e17 0x3fc0b3470f882a 0x28161a385e49313) (w 0x2866436897906b9 0x4242e989230961 0xd72519c34309a2 0x28aa53dc33d0bce)))))))) (q (q (q (q (q (q (q (w 0x26142c04aa789a2 0x2aae1c8896c9553 0x1682556c4f91445 0xcd42e94aaf89f2) (w 0x1c06380835c9563 0x167a559c2ab1291 0x2ade14b8ab58892 0x2ae629c81c30a69)) (q (w 0x10bc386c70d0821 0x11245574abb80b2 0xa5c4544aaf852e 0x26c622789b09153) (w 0x12ba55ec381081d 0x24042074abf9246 0x24062b483c70b9a 0x2b062b483c70bd9))) (q (q (w 0x2afe0848abf0ba1 0x1a7420a4ac38686 0x15f434c840e958b 0x2b260aa8780958f) (w 0x15ea55ecabd0915 0x15742b28acb8482 0x2b3e05f848e959b 0x2872464c2971191)) (q (w 0x13445614ad188a6 0x15c42b788a09587 0x2b562b4857c95a7 0x16442c48a750d91) (w 0xefc25c4a7589a2 0x2b361ed8acc95af 0x160a56cc4490919 0x53256dc35f0bce)))) (q (q (q (w 0x1f140e04add8176 0x1a96352845095bf 0x2b8622483c70959 0x13c2571c0130715) (w 0x3342464ae59206 0x2ba622484ac95cf 0x11242ae83bf0959 0x1a82575c31709fa)) (q (w 0x1a245714aed8cee 0x2bbe3168411081e 0x1732578c19106b5 0x15a42e64af39266) (w 0x64452c874495eb 0xe04224848a94b3 0x2be643784ad15ef 0x12ba57dc45b0915))) (q (q (w 0x2bfe07f8afd8892 0x2c063c088fd15ce 0x1142581c38f0a5d 0x2b8c2074b058d4e) (w 0x29643dc4ae38822 0x11441b88ae2960f 0x1c2ec86a70d12 0x12b40098b09814e)) (q (w 0x245420784110962 0x2c2e27886bf12ba 0x123a586c4fd0ab9 0x11542cd4b0f871e) (w 0x33c247447988f2 0xfb41f4840e9623 0x59c01b84be9627 0x19fc35d84dc962b))))) (q (q (q (q (w 0x1aee08f84be89bb 0x287258bc3cd081d 0xfa42a94b1988b2 0x179436d4b1b87e6) (w 0x275408f84ea963b 0x2c8647b84f2963f 0x24142794b238ba2 0x22341db848a964b)) (q (w 0x2c7a593c317071e 0xc5c1f0837506ee 0x47c4ea4b1f88b2 0x2cae1f084be9653) (w 0x2fc2484b2d8252 0xcc416282ae965f 0x243c0aa4b318666 0x2cd608e83309667))) (q (q (w 0xe042974b37844e 0x286650c87b89673 0x286259dc3350ba1 0x1c943b187b9030e) (w 0x2cf62b487c89433 0x1eda59fc56f0af9 0x2fc56c4b4194be 0x2d161df84be9687)) (q (w 0x12ba5a3c2ab05d9 0x179437e4b439686 0x138426f837e9693 0x1c9408d89f69697) (w 0x1ee40c581930ec6 0x2b2a5a6c16d0f02 0x2b2e2ae85650806 0x2d3e30386410421)))) (q (q (q (w 0x2caa5a8c5b10f8d 0x2d4e3c08b2b824a 0x128c5a580650341 0x104c1c0848f093e) (w 0x1f140b288d900a2 0x16cc3da812501a2 0x10ac27a86bf12ba 0x2d4c26287810f96)) (q (w 0x63c3924b538f82 0x23f40b3874500ca 0x2d4a47ec16d0f02 0x24ea5a6c7c1169a) (w 0x1efa5a9cb170d22 0x1a642c04b4d969a 0x21b45abc41116ab 0x5ac1df819700a2))) (q (q (w 0x2d6608d84bf02ca 0x24cc2e989790f71 0x1d8c26d84f50d82 0x16cc3da80d116b2) (w 0x1f343e4842b0ad2 0x174a5acc7810f7e 0xd0c5adc4f511ee 0x2d643e54b5d89b6)) (q (w 0x2c525accb4d0f82 0x62c3dc4b158236 0x5b43c08b150ec6 0x1d8c08d88fc962b) (w 0x1efc58a8b5896bf 0x75c2984b158f82 0xbcc16182b096b3 0x124c27b4b6185ea)))))) (q (q (q (q (q (w 0x2d745a5876296c7 0x19042a0820f072a 0x179430385550db6 0x7ac11885a70b0e) (w 0x15f42c085cd0ba6 0x1e743e187c50ad2 0x1b144c286bf132a 0x131427a86c11266)) (q (w 0x2d9409288fc96cb 0x1f243c085170856 0x123a5b3cb510f9a 0x2c525b4c38f093e) (w 0x1f043e58b4d16ce 0x1445504b158f7e 0x22b2550c16b091e 0x126c1bf4b4d88de))) (q (q (w 0x150c5814b67893e 0xdfc1ea8a789607 0x2d7253cc7c51606 0x4a433587b70ace) (w 0xf8425f86bb0ec6 0x1efc3e28ad114f2 0x1ee40c087c10856 0x2d443e68b150f82)) (q (w 0xff44384a798f96 0x6043dc487188ee 0xefc25a8abc96d7 0xcf45398a6a957b) (w 0x15ec2e9898d14fe 0x1f342b384030ab6 0x17422adcacb098a 0x1edc19e831b0b16)))) (q (q (q (w 0x156c2b08207044e 0x257449987b9157a 0x1b2c35f86c10bd6 0x1f343e58b6b09ea) (w 0x2522adc42b098a 0x25e41ae8273006a 0x5ec3dc819d1432 0x101427087450ac2)) (q (w 0x2d9c25183d50806 0x21c427886cb0cee 0x53c3e2855b0926 0x29e43e0842b098a) (w 0x5622adc7bf162a 0xd6a50cc07f01ae 0x14ac1794a6b867a 0xf5c35d4a73891e))) (q (q (w 0x25e426d8b5a94f3 0xdfc0c08a790ec6 0x15a45688b030f72 0x29fe3e687c50856) (w 0x29425adc33d06b9 0x124c1c0848315ae 0x1f242818a7e95af 0x134c2d285cc94ff)) (q (w 0x1f2c53f8b5096db 0x156c58a87c10f7e 0x10ac5b58b6494ff 0x1f343e487cb0a2e) (w 0x156c53f87cb16a2 0x156e58a87c10f7e 0x2d6a157c2af0659 0x83a53fc7b910da))))) (q (q (q (q (w 0x14ba58ac5df0c7a 0x2bfc5504b658a72 0x1eda57fc0d1091a 0x2dae19e8979166e) (w 0x174c19a8b3712f1 0x2d0c0aa4b6f8f9a 0x122c1c0886e9687 0x2dce22484ab16e3)) (q (w 0x159c5bac2270ac1 0xefc08787b716de 0x1e045a18b73095a 0x24cc2d987b515fe) (w 0x1b04314895d122a 0x296427a86cb0d7e 0x132c3e587b90856 0x2dbe3e0855b0f9a))) (q (q (w 0x2bfa5b9c2d10b5d 0x3ea57fc95d122a 0x29ec2c14b778042 0x2de64ca8a2294f7) (w 0x15f454386eb0b0e 0x1f2c29c842b0ad2 0x156c26587c9078e 0x2dee2c38552950f)) (q (w 0x2404437869b139a 0x15a43e3852f0702 0x132c54385b10856 0xf1c28187cb0f9a) (w 0x1f042ad8b6f0f92 0x26c622589b09203 0x38c06f82b90169 0x3443c0810502a2)))) (q (q (q (w 0x34456440b5817e 0xe6c05a40e3817e 0x12442e886091276 0x112c22780070baa) (w 0xe0400984490b12 0x103c2088a3b095a 0x18544ae89151266 0x13c436586bf0d82)) (q (w 0x132c3ce87bb0f86 0x124c3e585b30f6a 0xe1429f83a6816b 0x177433f86070036) (w 0x15c419f82110c82 0x12ac2e685d10642 0x1624225844f0b22 0xf1c3ce87bb0f86))) (q (q (w 0x54619e89fc8037 0x23f40cb87b910da 0x1d8c3c080d102ca 0x12bc07f8109021e) (w 0xf942d987b50036 0x128c3a287c516ce 0x1b2c2f586c30f96 0x1b0449986bf122a)) (q (w 0x124c2ad84cb09e2 0x14b42ae401b9202 0x38c2b382f30922 0x11242c484ab0b9a) (w 0xe161df85b30f6a 0x158419885671561 0xe1425780ff044e 0x1ee400d81910f6e))))))) (q (q (q (q (q (q (w 0x245436586290b8a 0x13c436089330d7e 0xf1c3e483bf0926 0x1d14265842b016a) (w 0x1f2c5b383e50946 0x1f342ad89010f8a 0x6e3e58b510f82 0x22341d58483062d)) (q (w 0xe162df859c816b 0x1afc1df89150959 0x10ac2cc84f10aba 0x124c26585c505de) (w 0x112417285b50f6a 0x1f1c24f8317090a 0x293400d85c1016a 0x2d600d849f062e))) (q (q (w 0x13f42a182e510f9 0x3fc0878b40862f 0xe6e57f87811686 0x1b2c35f8629122a) (w 0x1ee42158a5909ea 0x1f3426580b50036 0xc5c3e385b50f6a 0x87419643178036)) (q (w 0xcf43db83a78556 0xe6c00d444b866a 0xe3c349439b922a 0x1ed42da87c7111a) (w 0x1b2c35f86290736 0x10ac00d8a5909ea 0x2d426583170f72 0x2c7c58c40b58f9a)))) (q (q (q (w 0x1f0405a87bf062f 0x15a453e40b58036 0x10ac585439b8856 0x6c2c2879d0f76) (w 0x14645bc86be8957 0x14fe215839b09e2 0x12aa2adc19102a1 0x124c3e483c70a7e)) (q (w 0x2d43e087cd0996 0x14fe50084f48957 0x16fe4ae891515f1 0x296427a86098d7e) (w 0x1f241e387b90856 0x1f0425587cd0996 0xdc42a044ab816a 0x1b5c28b83718b52))) (q (q (w 0x18ac2f784ff0df2 0x168c16082310b36 0x16042e685d303d6 0x1b1436089851266) (w 0x10ac2b4839b09e2 0x1f243ce87c30b0a 0x1f3400d84590926 0x12ac3df80b50f82)) (q (w 0x2b5c5978a548737 0x10ac25e80ff0926 0x1d1408d878102f6 0x190622c84a3097a) (w 0x1b8a349c11f0289 0x19043b146c39206 0x1f0400d87cd09b6 0xe6c26284ab0f7e))))) (q (q (q (q (w 0x275408f89788737 0x25744998abd0ba6 0x296427a86bf0d82 0x1f3421585690f72) (w 0xdfa320cb19098a 0x19043e446f987fa 0x2406155832e8c83 0x1efc1cd86410035)) (q (w 0x6e3e080b50956 0x167a05ac42b15a9 0x2a3a1cdc5ad0552 0x13f458144ab8556) (w 0x106c0bd8a848c83 0x2d9c25183d10e8a 0x65c0b349798f8a 0x1d8c542c06d14fb))) (q (q (w 0x3fc08781090f02 0x6145af8780950f 0x24945a84ab182f6 0x2af63e28b6707a2) (w 0x23f2564c3910a5d 0x2d4247ec17b14b6 0x296e00d87bd1592 0x1eda56bc06d02cd)) (q (w 0x21b42b0855b044e 0xf4421e83ff0e8a 0x140c5b384a3157a 0x6c3de87c514b6) (w 0x1f343dc84930f96 0x107a2adc7c10b82 0xf7c20f4a5b80d2 0x264c57cc069157b)))) (q (q (q (w 0x2bfe252839115f6 0xf2e49d86910795 0x2ac4210805111e9 0x1d143c08417083e) (w 0x2fc06780d107ba 0x1f1c3da8391091e 0x6c3de85b10b66 0x11ec23988a691eb)) (q (w 0x22d645a89249563 0x15a456489851515 0x13d43e485030d8a 0x1f04555842115fe) (w 0x1ef452c8b510f7e 0x1ee42ad87c10036 0x172252cc7cb0f9a 0x23d43e54a8b85ee))) (q (q (w 0x156e2ad87c114b2 0x160247ac2d1065d 0x2d2c25f4a599402 0x2c2e1ef892495ff) (w 0x2c7e1bb838d15f5 0x2ba2597c9db097d 0xa1c2f24ae9922a 0xb945754b418506)) (q (w 0xad427d42e58c82 0x174419a8b6a95d7 0x12142e44b438f9a 0xbbc17681f716a3) (w 0x2d7e15584ab0b3e 0xcf418e80e313a1 0x2d7c3db8a7f150e 0x18a433b801b0f7a)))))) (q (q (q (q (q (w 0x2b7a071c7b90bd6 0xc1c185835b0896 0x2d0c2d180e305ee 0x1f1c2da87b90f6a) (w 0x1f3418b87bf05ca 0x245436586770ab6 0x112e36089330d7e 0xb9659382e51499)) (q (w 0x112e3e08b070895 0x3ec01081d905e5 0x1ed44e8c30d019e 0x106a526c7c70b6a) (w 0x2aac5264a7f877e 0x1ef447e89790e8a 0x1084279816d0036 0x112c27884390e4a))) (q (q (w 0x1bf41b8444b8f82 0x7ac11885e50db6 0xdc6160857d0b02 0x145c1b884211555) (w 0x26142c2879d0f86 0x24cc2e685d30d8a 0x29b21b8c5690d82 0x43c3c086fd81a2)) (q (w 0x1efc3db8a3f01fe 0x1ed422484590556 0x13fc2da859b0b3a 0x17342d183710f8e) (w 0x1f242b486c11266 0x25e63e6801b0f7a 0x2c02526c3710f99 0x1d1425784a3021e)))) (q (q (q (w 0xaac47e87bf0f6e 0x16743da844908b2 0x1f1c27f85b50b36 0x168c4bc816d149a) (w 0x1b0448a89330b9a 0x15a400d87bd0d7e 0x16a23dbc7cd0f92 0x274237dc6830df6)) (q (w 0x23f43a284a302da 0x1ef455587c714d2 0x32c52148fd8036 0x6040c887810e8a) (w 0x23f439247458f72 0x13cc27884210872 0x156c3e0844b0f6e 0x1ede1fb89e08897))) (q (q (w 0x24541b882e50f91 0x6c3de87cd0d7e 0x108458384f485cb 0x1d1454a43719556) (w 0x1ef417283708e8b 0x2d242d442e58036 0xd141a3828706e3 0x38c17b835b06be)) (q (w 0x1ee45a185a308ce 0x1f342c2879d0f86 0x1b0449986cb0cee 0x1f1c2da87b50e8a) (w 0xdc22d4c01b0f7a 0xb04233853d0462 0x174c2e6857d0b02 0x1f0c2d487c90ad2))))) (q (q (q (q (w 0x1f1c3e685850f3a 0x1b0449986c5130a 0xbdc160835a86e3 0x168c23380e30df6) (w 0x19dc2c287bb0f86 0x1ee43e385b50f6a 0x17345a18b3c81c7 0xe7421887b901c6)) (q (w 0x6c3de874506e2 0x1b0449986cb0f9a 0x38e3e385b50f6a 0xb0616084670df5) (w 0x13fc2cd85691535 0x1efc18b84590f92 0x112c17287cd01c6 0x1b0449987c10ab6))) (q (q (w 0xc5e0948a5e81c7 0x106a1b8c3ad082d 0x16a6034844b87be 0x13d421084390e4a) (w 0x1154540479d8e8a 0x106c458841c8f87 0x108421c872500d2 0x1c963e2874509ea)) (q (w 0xb062e982c10b99 0x1e7427f87c30e49 0x38c3e385b50f6a 0x1f0400d87bd05ca) (w 0xf4444140e38ab6 0x156e1e8841685cb 0x59a392c8870d95 0x1e7620f87458076)))) (q (q (q (w 0xab23e4c38d12d9 0xfdc4f64883858a 0x22c650084f6910f 0xf242a948fd8afa) (w 0x25e61ed86ba8793 0xecc4e8ca7906fd 0x1f1c5648ad11556 0x1f144bc85030b62)) (q (w 0x1efc26d8763098a 0x1f0407187cd0996 0x6e3e5801b0f7a 0x1efc00d84c51631) (w 0x1f0407187cd0996 0x38e237845a8037 0xdfa3b1c1f103ad 0x28042c147c187fe))) (q (q (w 0x1f1e21c84e90f8b 0x2a123e6c3dd0835 0x246418f4979822e 0x12d625a848a93db) (w 0x13a2521c38d10cd 0x1552526c43914b2 0x4242574a59840e 0x29e629c858294d3)) (q (w 0x59a543c63d0425 0xcc43e74a95822e 0x132c3f24a9b866a 0x1ed447f826c95a3) (w 0x27f256fc27304fe 0xcc419a8b0195a2 0x5462658150960f 0x1d942b48b370fc1))))))))) (q (q (q (q (q (q (q (q (w 0x160419a83490f9e 0x1f9413f835d16b6 0x1b2c33b841b0842 0x2c02593c6c5130a) (w 0x1f5c58387cf1452 0xf401d83dd15be 0x15a45ae87649603 0x1c9c3e787e1150a)) (q (w 0xa244c18039044a 0xcc2583c27315be 0x1f3c0918b3d8442 0x2c1c1ae8b5b066a) (w 0x2c9c3f286770f6a 0x106c21084f70d96 0x1f82580c0731602 0x15a40918331044e))) (q (q (w 0xcd451487e50f9e 0x1742514c35d0b02 0x12fc2c587e5098a 0x42408387d709f6) (w 0xd6c18f831b05fe 0x1f3c3b287470676 0x59c11081970332 0xe401e87b50e4e)) (q (w 0xa0c1438207006a 0x28a456f827f0512 0x19dc2f589851266 0x13dc36586c50d82) (w 0x2c043ea87db0856 0xaec04e80b2820f 0x7a411980db08d2 0xd7409a8133095e)))) (q (q (q (w 0x19dc30e891506b6 0x27619d86cb0d7e 0x276c059c42b0fa9 0x41c04e84f50842) (w 0x1d943e787d7099a 0x3fc08b8123024a 0x2a5204ec7db0f3e 0x1d943c180db80ca)) (q (w 0x64c0c581810e4e 0x15843f0423382da 0x2a6a15dc5670ad2 0x962234c35d16b6) (w 0x19dc4968469040e 0x132c25f87d68c3b 0x136c3584a29898a 0xd2426d89fc8d63))) (q (q (w 0x2c1e1a487649537 0x1f7a593c2230fc1 0x28a427a4b438b62 0x1876119861d0d96) (w 0xcc01b80510fca 0x1cc3ea842d0502 0x1f4403287270fb2 0x124c1c089549453)) (q (w 0xcca5a4c48d0922 0x28a447f4b5f8446 0x132c4838b5a91ff 0x1f44119809c9453) (w 0x2dae27e8564813b 0x1f4204ec09d0fb1 0xd0c2e942338466 0x15a459382ba96df))))) (q (q (q (q (w 0x29bc5ad42bb8f6a 0x1ed414089d694df 0xcc411382210fc2 0x2de61138332964f) (w 0x163c21984310d49 0x288c4eb845f014e 0x26544c28a3b095a 0x132c3368673122a)) (q (w 0x1f5c3f28adf08d2 0x1f4c01e83dd1602 0x2740b3816d0fb6 0xefc3ec87d111fe) (w 0x1f82234c8ff0836 0x11a647f84690896 0x2740b3816d1601 0x2b7e3ec87d111fe))) (q (q (w 0x2c0614484db1211 0x6640ca87270eca 0x2b4c2e94b7d82da 0xd6c1ae81e905fe) (w 0x1b2c36086771266 0x1f6c3cf87d309ea 0x1f645be874702da 0x23fc04e81670fa2)) (q (w 0x132c4a087d695a7 0x25063ec809d098a 0x1d1c24b849515a5 0x23fc3ec816716fa) (w 0x1c9a569c7d1013a 0x1d943e78197164e 0x2b4c19a8349067a 0x250427a86c5130a)))) (q (q (q (w 0x2740b3816d15be 0x10843ec87d111fe 0x275a234c7e508d2 0x1f841ae89418bce) (w 0x12fc39383e10512 0x132c3b287d7032e 0x41c56984c509b6 0x23fc04e816702da)) (q (w 0x11a43ea842b0fa2 0x1872083c7e50fb2 0x10b43da828100b6 0xcc4393803d0442) (w 0xcf43b287cf032e 0x41c19a87e50692 0x1f443ec84690faa 0x27647f809d02ce))) (q (q (w 0x41e1a7834d0381 0x1742234c10b0bc5 0x18761a2835b057a 0x23fe19e88e516b5) (w 0x1782569c06f04d9 0xbfc1ad4adf821a 0x9e40d94b27866e 0xf44442427584ea)) (q (w 0xcc4162833284f3 0x2dfe3ee81c096fb 0x2d923b1c2630ec5 0x88c1984b6589f2) (w 0x64c13e8a289703 0x11e627e84789707 0x9c25c2c075083d 0x13ea5c3c9c703b6)))))) (q (q (q (q (q (w 0x161450a4b898152 0x2e2e0e88530942b 0x10725c6c09d0f05 0x245c2564b8f80ee) (w 0x28925c9c4f31723 0x2896048809503f6 0x25c10183bb146d 0x2e5e0fb81da972b)) (q (w 0x2e6615485ad0b39 0x55a5cdc1d104d1 0x128c3a84b9d820a 0x6243af4b9f85fa) (w 0x265c33289ce9743 0x1a420d49978686 0x2e960e1825a9747 0x2302328c65104b5))) (q (q (w 0xd72460c9d7041a 0x2e9e19d88e591ca 0x90c5d4c2c506a5 0x12fc23886f89757) (w 0x2ebe1d48bad8986 0x16842cd82c90559 0x2ece18682ee9763 0x2d3620e8b4d091d)) (q (w 0x124424683ab0725 0x2ede22c85a0976b 0x11642cd82c90b41 0x2eee11689ae9773) (w 0x11645dc82ad0b41 0x2efe1108b30977b 0x2506144894116b5 0xbca5e0c27304d9)))) (q (q (q (w 0xe444fa4bc383aa 0x9b40f9803d03b6 0x2e1a4fac07704de 0x107420d8391007a) (w 0x1e76039879c978b 0x14bc29b81f703ad 0x2f260c8874e978f 0x2f2e19d818706b9)) (q (w 0x15ea5cfcb9f0fb1 0x198418d4bcd8806 0x2f3e1c885368cc3 0x2ebe20f8baf0835) (w 0xdfa5e8c12502cd 0xe445e34bd3871e 0x7cc15882ee97ab 0x2f5e5b081d9036e))) (q (q (w 0x7260e481c5135d 0x1ca24cbc4db132d 0x159c2b049af8502 0x18f42ef4bd9877e) (w 0xe341fe844697b7 0x21325eec41f0836 0x2f7e28785111592 0x28e25f0c27f1545)) (q (w 0x2d361c889d9169a 0x106a452c8a504ad 0xe4429a4be387a6 0x2f9e2a485c897cb) (w 0x1f225f4c24b0af5 0x108453f48dd91ba 0x2fae0e3884294ff 0x12fc26184031375))))) (q (q (q (q (w 0xfe42b24bed8ac2 0x18439143f98abe 0x15c3974bef80b6 0x160a5f8cbef0f16) (w 0x10ac47e4bf3885e 0x2fae5f587d891fb 0x1caa5fac3490ee1 0x2fde401878702fe)) (q (w 0x5925fcc4590b35 0x1d3c0bd878d0246 0x4640b24bfb82da 0x1d743be817b0f36) (w 0x5b45fd84cb099a 0x2fee21584f109ee 0x1fac3c581030ed9 0x2ffe26d84f297fb))) (q (q (w 0xdfa600c0c512f5 0x10ac2084c038f86 0x301e13f87fe980b 0xfe42af8be90661) (w 0xec41d985c897d3 0x1ffc03087869813 0x159c5aa886e9817 0x10ac2b2855f077e)) (q (w 0x83c2f0864296ab 0x303e42a81c0981b 0x9b2608c7f30381 0x48c1984c138066) (w 0x305e6098330982b 0x90c49f4c19842a 0x306e3c981c0927f 0x14c260ec8070381)))) (q (q (q (w 0xb2c1964c1f89fa 0x7e40f982689843 0x8544e283309847 0x30861618c20984b) (w 0x309e26584cd0ef9 0x5aa614c1230fdd 0x257420849c99392 0x30b61e3840e9857)) (q (w 0x9ba617c3c70821 0x2b1435a4c3183e6 0xcc2562c4ad0702 0x136c41e4c33824e) (w 0xcc2613cc270ede 0x30d60918167006a 0x2ad261bc03713a9 0x309c4c54ab58b46))) (q (q (w 0x30e62b487969317 0x9b261dc0d30919 0x1aea61ec22100ce 0x31063af8c3f87c2) (w 0x131426584db0f1a 0xe8c005801e9887 0x110c1ba84448017 0x111621584f48887)) (q (w 0x7cc611803504dd 0x3400f4c4583f2 0x1fc27b84130746 0xf1c258400d885a) (w 0x311e09084bc803f 0x1e32624c20d0aa9 0xeac4464c4b8996 0x15142984c4d876e))))))) (q (q (q (q (q (q (w 0x1e1c13f8b54989f 0x9cc0494b558f1e 0x314612e825717e2 0x2fbc629c42f0825) (w 0x1e025f7c0930e46 0x1e2c1c0826d16aa 0x87c2af82471386 0x1e125aac39109fa)) (q (w 0x310c103822714e2 0x1e3c3c3856707f2 0xa5c5aa887d0af6 0x3142538c79b09fa) (w 0x7c40fa8bef1216 0xbc60d898f0f02 0x1e2c1038241044a 0xfe45e947818386))) (q (q (w 0x13f4538870b0f26 0xe441c087808e17 0x14c401e8b0d1386 0x1c2c10f8c1b0a8a) (w 0x13f4538859d0b5a 0x2f1c5328c1a8e17 0x14dc0fb8225043e 0x7de385888d09fa)) (q (w 0x22343c985431805 0x13f40fb83f90e16 0x1c2e1ed841a83ef 0x1e0616485970561) (w 0x218a446c3b30a91 0xeb45414a71878e 0x1c446c4b558916 0x300e01a826897df)))) (q (q (q (w 0x2f12621c2b105d9 0x89446f4bc580ea 0x300e601826e91bf 0x1e54628c1f70f31) (w 0x315e09188d898ab 0x262a62cc0711301 0x73262dc4c5097a 0x1b5c31b862d000a)) (q (w 0x14240f385410daa 0x1c8c0c9878e800b 0x88c51648d591aa 0x31761038560945b) (w 0x3f262fc3ff0ac1 0x1843ea4c61816e 0xcec0c5890898c7 0x319623d8b729213))) (q (q (w 0x2fda54bc511152d 0x79400548d591aa 0x19ae287866a8017 0x1bea352c3650d49) (w 0xd8c1e546fb8a1a 0x2fde0d28c0c8797 0x72254dc18b1535 0x127c58f41c98346)) (q (w 0x29d61a18a74963f 0x18e2ee85ff00c5 0x2eba2ffc2391141 0x14ac5cb4c0d87b6) (w 0x20bc216873c972f 0x31a61e38a3298cf 0x2ed2635c51310f9 0xe4c2474c6d8892))))) (q (q (q (q (w 0x31c649989ce98df 0x6143b44c738d82 0x31de01c8c1298eb 0x277a54ac0711529) (w 0x166428049df80e2 0x2c7658e854098f3 0x31ee399842f1045 0x31f62af83f90af5)) (q (w 0x12ca63fc0d11785 0xf1c2ac4c81878e 0x321610c82689907 0xbba1ddc3bb0051) (w 0x7c45a34c87819e 0x22ec03f4c898956 0x322e28781c09177 0x16ba646c2a50381))) (q (q (w 0x10bc4164c8f88e6 0x18ac3334c918e76 0x15241d983708ccf 0x324e1118c1686e3) (w 0x111264ac1010bc5 0x325e26d8c7398e6 0x12fa64cc0c30bc5 0xf843634c9b8242)) (q (w 0x273c4db89d6993b 0xcc41a78c8c936f 0xa941954c9f8666 0x28044eb4ca1869a) (w 0x32965a086849947 0x123424883ab13c1 0xaac15285ae93c3 0xccc01989c4994f)))) (q (q (q (w 0x328608e8ca09953 0x15fa654cca90659 0x91c2af4cab8ace 0xa043914cad98fa) (w 0x32c60ea82ec995f 0x32ce01a803d0835 0xbbc17981d31919 0x12bc55a85d0996b)) (q (w 0x32de2da8794956b 0x7dc3cb4cb98f06 0x308c64541f78f32 0xc2c6454cbb9842) (w 0x23d45234cbd860e 0xe401e89d491eb 0x261428d8bf2997f 0x233c087862512d2))) (q (q (w 0x702660c059085e 0x40c3b74cc3904e 0x331e0ab88cf198b 0x332641183c71061) (w 0x9a2662c10f1989 0x16c4164ccb840e 0x333e2da885c999b 0x3346084810f0ebd)) (q (w 0x1f52669c1050ecd 0x233a66ac7e1185e 0x5a266bc259118e 0x336e0288cd981a2) (w 0x70266ec8410381 0x242c2084cdf909a 0x15c66b490b84b2 0x279c4f084bc99c3)))))) (q (q (q (q (q (w 0xedc4334ce388b2 0xec443343b7875a 0xf745aa4ce58752 0x1edc38488670a4e) (w 0x279c4ea83b706fe 0x22621dbc459097a 0x95a44cc44500c2 0x31e41994ce79776)) (q (w 0x1b1c09482270aca 0x33a62de8a4698f3 0xd6a675c27f06b9 0x15ea676c2fd02f2) (w 0x79c2a04cef880e 0xc1c0694cf18a3a 0x1844114cf3861e 0x33de03088ee99eb))) (q (q (w 0x51c0a1804f09c5 0x9f402b897a99f3 0x218c46d880a99f7 0x2440fd828e99fb) (w 0xc4466141fb812a 0xaac2cf4cff861e 0x340e4f684b09a03 0x341612682470129)) (q (w 0x55a683c4c50291 0x342e0878d0980ae 0x1a0a686c20d19c1 0xd145024d0f89a6) (w 0x2cfe2188b3e940b 0x344626b84d30d09 0x95a689c3e10ac9 0x135c6874d158426)))) (q (q (q (w 0x198633082569a1f 0x73268bc5851885 0x346612b82590022 0x10cc2be83a109ed) (w 0x134c21589b89a37 0x32a24dcc4cb09ae 0x346c4dc4ca98442 0x261448189cf13ae)) (q (w 0x19bc33986751266 0x34624dcc56906ba 0x34662ef86378c6e 0x18d268ec0bf02a9) (w 0x1ac0b34635844a 0x15ce1f985729a3f 0x24ba690c22504d9 0x132c27a492f80ce))) (q (q (w 0x349603a826c9a47 0x1a362f1868d0715 0x313a63cc3e118f1 0xa245f94c4f83a2) (w 0x174c2a784b09a4f 0x24cc4b08ab49a53 0x34ae35f8444956b 0x10e46914d2d90ee)) (q (w 0x9ae103826a9a47 0x19ea697c05f0ba9 0x11b404c800f073a 0x13cc27a85d107e2) (w 0x4d4099815702aa 0x186c2f489030e22 0x136c18e86631136 0x2cca04cc3430206))))) (q (q (q (q (w 0x3292099c10f0996 0x133453441358862 0xd6c16b831c87e3 0x95c16e831a88db) (w 0x198230dc8911136 0x19b446d82d705b2 0x175230dc33d0c36 0x1742f046618216)) (q (w 0x15fc1cf8540994b 0x34c611882390b02 0x2ad2699c8c704b1 0x2eba69ac4cb021e) (w 0x34de2b289c30072 0x34d608789271a69 0x158269cc3730c5d 0x155a69dc23d048e))) (q (q (w 0x265410685691372 0xcf413f835d0cda 0x34f6106831a9373 0xc7c18d80a515d5) (w 0xe0c213840e9a7f 0x350634b8685079a 0xc726a1c1d51805 0x21dc44d88811192)) (q (w 0x2326087835d0cda 0x522100c2010d59 0x5433046ad8336 0x351e03088ce9a8b) (w 0x272a5c4c2b51711 0x73c62149cb878e 0x35262628b449887 0x96a6a5c5190afd)))) (q (q (q (w 0x1c141514d4d8a3a 0xd341a78b7e8e0b 0x353e1108b3496ff 0x14d26a8c11d193d) (w 0x8fc1a94d538702 0x6a6aac32f0666 0x1440e1825504de 0x294382425584e6)) (q (w 0x199c1a540a5834e 0x1c1603a89c68ccf 0x23ca6abc4cb0ba1 0x15d42b04d5980ae) (w 0x356e1a4876c8aeb 0x1cba6acc27d1ab1 0x283a6aec4390856 0x151429a4a0f820a))) (q (q (w 0x358602e8ade9abf 0x9b26b1c47b194d 0x359e10a8d658516 0x354a631cc630f05) (w 0xc040d94d698386 0x35b603081589ad7 0x35be14681cf04dd 0x3e6010831101f1)) (q (w 0x26d2507c4cd141d 0x18926b8c27d00b6 0x9fc5464d739552 0x35d61f08560951b) (w 0x35de3ff805b0e55 0x35e65468a010889 0x35ee2228a0114ad 0x11126bec27f1815)))))))) (q (q (q (q (q (q (q (w 0x28ea6bfc42b0f8a 0x132c3984d81878e 0x312c3cd4d838e7a 0x3616262814a9897) (w 0x361e22289051189 0x362626c84d50d09 0xbca6c5c6291739 0x96c1af81c305ee)) (q (w 0x2a260678a889b1b 0x198c1ae8253063d 0x17cc0064d8f8cea 0x17540f685de801b) (w 0x36461a280a483db 0x1f3a6c9c9850afd 0xec2044d95821e 0x137c05c81449b2f))) (q (q (w 0xb6416d8cf69b33 0x19b417086469b37 0xc261848b768c8f 0x11b2306c60d0191) (w 0x188443b891b0cda 0xc141538c8688db 0x2dde0228090860b 0x5226cec1f30a61)) (q (w 0x185c0894d979b2e 0x1c82053c0a70bba 0x3152089c18b0326 0x12ba2eec5b50b66) (w 0x217a30bc4b11362 0x15a441549b18996 0x367e482844498ab 0x36863b6834d1985)))) (q (q (q (w 0x1db20b0c11702c1 0x7d40ec4da38316 0x218c26588389b4b 0x36a62a3837e9b4f) (w 0x1da2260c4c50981 0x8345084dab82ea 0x36b626687689423 0x1732515c4cd1455)) (q (w 0x8f40e04daf9246 0x36ce2d987829b63 0x16cc5a14db58f32 0x2d0c66787e29687) (w 0x36de0818156999f 0x5d46c5cd8b0d71 0x41455d4a2b9456 0x243c5ce4abb878e))) (q (q (w 0x5fc3904db9899a 0x230439e4dbb82ea 0x2a9a6dec7290e72 0x10b44b44d8b9b16) (w 0x36ec5d0872292d3 0x1fac03087849743 0x1e14460879a9b77 0x37062d8885a9b7f)) (q (w 0x1e0a6e1c1751469 0x70c1024dc58bba 0x81c2b389f29b8f 0x37260b8877093e7) (w 0x372e0c0817b0e95 0x37360c081910e81 0x373e3a385b50ead 0x28626e8c8350381))))) (q (q (q (q (w 0x70250cc6290c0a 0x90458647358e6a 0x136c4174dd396d6 0x7406f4dd58eda) (w 0x208402d87309baf 0x376e62a882e9bb3 0x37764178c550ba5 0xefc1e38dd31015)) (q (w 0x52423e80ba9ba7 0x263c2b0447d8286 0x37861fb803e9bbf 0x20f26f1c52d0921) (w 0x123a6f2c7fb021e 0xee60148a270772 0x15c398810f0e51 0x27626f3c15902aa))) (q (q (w 0x47c25d4de980d2 0x20b4216873a9bd7 0x37be04684089bdb 0x37c63fd820d10c5) (w 0x20b26f9c0690839 0x30aa6fac8290b62 0x123a615c6bf085a 0x37044304df78722)) (q (w 0x37ee2d8885e9bf3 0x22ba6fec2270ac9 0x33c1844dff8722 0x96c29184128613) (w 0x1bdc375892d12ba 0x380e1408bf31c03 0x275a594c3e11651 0xa043e34e058872)))) (q (q (q (w 0x28d4440876e8f8f 0x382608e832e9c0f 0x382e0e981fd0a61 0x1c82706c7750381) (w 0x45c0b24e0f8872 0x384e039844a9c23 0x3856364891914d1 0x341270bc06517a1)) (q (w 0x15de2bc857707fe 0x33623a2c0650e89 0xcc0b44d0580ca 0x2d3270dc1651c33) (w 0x25fc6714e1d80e6 0x386a4bfc459024a 0xed40144e1f81a2 0x1cea1dac08f012a))) (q (q (w 0x80c1dd4ccd999a 0x9361268cee8777 0xeda677c25110d9 0xa2c49743b78a22) (w 0x36e0cb80da925f 0x2c7247ac2a511e9 0x69458a4b1d8a12 0x15ce2858572962b)) (q (w 0x33ea6acc17d1ab1 0x5c455d4cfb82fa 0x2660ba80989577 0x26b2698c1af1a61) (w 0x5dc50c49ad834e 0x388627e859a9433 0x1ac2507c175141d 0x5d46dc46b18316)))))) (q (q (q (q (q (w 0x57e0af8c569b73 0x2112120c2410381 0xa0439c4e238ad2 0x5dc3a74e25841a) (w 0x2e72713c78d0e62 0x20f43be805702e2 0x28d2714c79b0e7a 0x10bc4604e2b82de)) (q (w 0x31f61258c7c9c5b 0x2e843998dc90f1d 0x2b3e1c08ace9743 0x228629e853b1141) (w 0xc7a6e4c4391b05 0x2adc5344e2f840e 0x29a644d8915063a 0x38b255bc1b71885))) (q (q (w 0x40c18e4c438502 0x124c56c4e2d8686 0x18e400081cc95b3 0x60d385ef09f6) (w 0x4283850b1891 0x97411882b703c2 0x8344698a11063e 0x189448d89cd0c9a)) (q (w 0xcaa000c10f0c42 0x245c00f41a7823a 0x78608484cd088a 0x8c603080011a8d) (w 0xcb215bc3c71215 0x702283c2ed04be 0x112c6ae4639842a 0x377c2254c498842)))) (q (q (q (w 0xf844ea444b87be 0x38c60e78c029bbf 0x32fc1368c13186d 0x34860338d209c67) (w 0x38d66e58dcd0f0d 0x97271bc18f0e55 0x1d226bec2571afa 0x263a71cc7e70322)) (q (w 0x9b42b0841b048e 0x38ee11283df00ea 0x1ab271ec07102d1 0xcd419546ad808a) (w 0x29060358a408657 0x38fe2658b211aad 0x1062720c4cb139d 0xcd44da4e43887e))) (q (q (w 0x3916199832f040e 0x391e091811d0ebd 0x2422452c8a506b9 0x16145eb4e49899a) (w 0x22c645885829c97 0x1d2a726c5e71189 0x36ac3c34e379c6e 0x45c065873e9b57)) (q (w 0x12bc23083ca9c9f 0x89468943cb8962 0x39461398c129a27 0x1d7a6d6cdad1001) (w 0x36ae6d5818b0302 0x394e3ff81810f15 0x395640481810f29 0x243272bc0230121))))) (q (q (q (q (w 0x52a486c51b0a3a 0xcdc4504e59858e 0x26141ae85830672 0x245457e8bb49143) (w 0x111459986bf017e 0x22843124e5b8856 0x30b2450c8770cda 0x11fc0a546bd8d7a)) (q (w 0xddc2378c6e9cbb 0x9b272fcbb508b6 0x2032730c9c3195a 0x3982731c8090b62) (w 0xebc1c94e61844a 0x203c26d87689ccb 0x64c0c8871e9ccf 0x393e0c88e4e9cd3))) (q (q (w 0x138a735c11d1b55 0x6243954e6d8e12 0x201a089c1130ed2 0x23620c4c7930302) (w 0xcf469a4e6f80ca 0x22a418e4e719236 0x198e33a866306b6 0x22a61ed8bad1411)) (q (w 0x9bc13881f90c71 0x31ae2878c6a9ce7 0xcca73ac12514d9 0x4a425f4e778442) (w 0xf745974e7987ae 0x231413f88ec965f 0x39ee13f857e91db 0x252a73ec9410fd9)))) (q (q (q (w 0x39fe62b82ab0246 0x1e2c3b68e2d0fd5 0x12ee01c84ba9d03 0x1b72665c2731995) (w 0x153412b46dd840e 0x2bce2b48af28a9b 0x2902621c05b1885 0xa244db4e83819a)) (q (w 0x31c6638866e9d0b 0x155a5e9cbd310cd 0x8845c34e878ad2 0x21844a087f89d13) (w 0xa243944e8b8e76 0x3a3e17e8ada9d1b 0xd62748c3491d09 0x3fc18e4e938bce))) (q (q (w 0x3a5e12685609d2b 0x3d407d82cd0179 0x37c402d82b681eb 0x218c39e882f107a) (w 0x1af635e801e856f 0x218c417801f1079 0x3a6e1fb83e29d33 0x12bc74ec9cf1071)) (q (w 0x3a7e49989611d32 0x143435381e90c55 0x11445ad861d0456 0x11861ad85d108c2) (w 0x1ffc407856918d1 0x18ae3b488011016 0x12ba353c0a908c1 0x16439e4c69821e))))))) (q (q (q (q (q (q (w 0x22043598c689d43 0x3a962da88089d47 0x3446374ea78fa2 0x3aae0b684f49d53) (w 0x2124407819309e9 0x1f842da885a9d5b 0x394e72988229d5f 0x3ac642281811015)) (q (w 0x1af2759c1811001 0x3a0c3a646bd821e 0xd6c69182fd0e5e 0x1c6400d86771206) (w 0xcf46ee89b90e36 0x20ac41087ff0faa 0x3ad641188251022 0x208c3ff81930e5d))) (q (q (w 0xcf463d8e849d6f 0x3a1640188450e66 0x13ea75cc1930e71 0xad416d8ebb8142) (w 0x220418e81e90506 0x18a42f58b5b06b6 0xcf46ee871b0cee 0x209441087ff021e)) (q (w 0x248c4e74ebd8f16 0x1e3c19e8a9d1247 0x200c41888451992 0x3ace759878c9d7f) (w 0x1e1a758ceb10f2d 0x5be3b4874b02de 0x340a760c1790e7d 0x340e1e381090686)))) (q (q (q (w 0x5b4708c0cd1c21 0x3b162da87d09d87 0x3b1e6e781911d4d 0x1d625e4cbc91001) (w 0x3ada764c80b0322 0x1c6448184f301b6 0x20bc3ff833d1bba 0x273c2b486fe9d6f)) (q (w 0x265448a801f078e 0x13cc36089330d7e 0x200419e8e9c9d97 0x2b9657287189d9b) (w 0x2a8a767cecd0856 0x394c75e4aa38512 0x28c2304ebd905e 0x2204634833d063e))) (q (q (w 0x1e5c3d7880b021e 0x17ac48a89331d96 0x1afc36086770c52 0x273a230c4f30d96) (w 0x2b9619e842b15ca 0x10ac54e891709e1 0x3ac41e38ae50f0e 0x242a230cecf08c2)) (q (w 0x1bfc00f4ae580b6 0x3b464ca8915078e 0x64c06681610e51 0x21ea769c7e71c72) (w 0x2ad276acced018a 0xddc2714ed7924e 0x6547084ed986ea 0x156455784ac9db7))))) (q (q (q (q (w 0x226c1e3820d1a7a 0x2112557c995122a 0x13d275cc0db1d72 0x30ae216805b1856) (w 0x39a43a8818d0e65 0x38460b68e111cd3 0x319c39e827d056d 0x16d442f42b7862a)) (q (w 0x319c756873c9dbb 0x1acc00f4c679092 0x29ac2f58d3e9d5b 0x3acc4184edf8cee) (w 0x13f42018e6c9dc3 0x249c2cf471d8e3a 0x1c6c238847b0bd6 0x159c20185d309c6))) (q (q (w 0x226c76b4927898a 0x351a736c66d0cde 0x6a76bc66d10ee 0x27b46344ee380c2) (w 0x16d43eb4ee5821e 0x1ffc19e8ddc9dcf 0x3bae1c08c2c9dd3 0x1124388848b12ba)) (q (w 0x3bb62158ac1139e 0x59a777c6c10889 0x2abc3884ef1806a 0xe8458e4ef3939e) (w 0x1a9424b874c9deb 0x112422f83c515ce 0xc7425784b10152 0x1d32258c8250b0a)))) (q (q (q (w 0x2bc477bc16d11f2 0xbf477b4ef994d6 0x3be45f7809d1d6a 0x1c6c33b87ff1046) (w 0x13bc4db4eb59dd2 0x3ad400d827f1372 0x17ac48a84b101fe 0x3ba475b871b0e22)) (q (w 0x2094408882b0ffe 0x248c00f44b19046 0xc7c353831c89df 0x1b2c36085eb1d3e) (w 0x1a9e22288f7088a 0x13bc3d788451d72 0x2ec2491c5851cda 0x123451180d109f2))) (q (q (w 0x2b043888449132a 0x3ad618a83c7139e 0x6c39c807114f9 0x1d6275bc27f0512) (w 0x3adc51481911d86 0x3fc75a88450856 0x3bb440149239246 0x12c625889231016)) (q (w 0x13c405a81eb1de9 0x10ac35f86eb13ae 0x202c40185691da2 0xcfc1a087a30ffe) (w 0x145c2588923867a 0x60473686a69d6b 0x1ebc4058797021e 0xe045b246a78b0a)))))) (q (q (q (q (q (w 0x26146168553016a 0x1c4438b895d132a 0xf1c4e785690856 0x2d9677686a68f5f) (w 0x248c75a8ebf1d7a 0x131428b84e70e3a 0x16d43ea4eb58b0a 0xcf47534eb99052)) (q (w 0x15a46d7801e9d7b 0x28a414487369b5f 0x12ba768c16d032e 0x3b4477880ff13da) (w 0x81c42188090856 0x12c404e85610b6a 0xfdc2018449098a 0x3ae4541847109c6))) (q (q (w 0x3ad42738ed91d52 0x3b6475a8ea91d7a 0x3dc09e80948963 0x1cbc210874d0336) (w 0x9cc02880bf01b2 0x13cc69184f505ee 0x29ac5ad88d11102 0x39c473686210d82)) (q (w 0x1e2c729833d021e 0x4f626288230ffe 0x321a4f6cb651d7d 0xa1c76f4b65861a) (w 0x10ac2228a290d96 0x2d9471a8a290506 0x1e443c785dd0856 0x81c2cc8ee51b8a)))) (q (q (q (w 0x100c1fb85610aba 0x2a0c224847109c6 0x3ad42c284c513da 0x139c258813d1db2) (w 0x221c62e8ee48bbb 0x13bc3538a830892 0x1e1c401810f124e 0x3ad426285dd100e)) (q (w 0x139c258813d1db2 0xe0c1f286fa8bbb 0x1af46d7846709c6 0x13fc40584610e12) (w 0x20243fe8585098a 0x1e1c08788030856 0x2d946e5844488cf 0x2b2c48a85990d7e))) (q (q (w 0x2a0c224888718d2 0x200c2da87d108ce 0xcfc40387871012 0x12c409e85dd067a) (w 0x131475a84e71db2 0x119e48d8d34827b 0x16d439344b18c42 0x2f2406681608bbb)) (q (w 0x240c39884451d66 0x20e44db87190512 0x20c438e842b1d9a 0xcf441084c509ce) (w 0x34fa353c13d1002 0x3b34143828318ba 0x17ac4998b5b14d6 0x1b2c36085b50cee))))) (q (q (q (q (w 0x200419e883309ea 0x2f240668c6e924f 0x138c20189271d66 0x13145418471110e) (w 0x1a9c41b88350b0a 0x2084418842b1db2 0x2a4454e413d827a 0xbf43f246a78302)) (q (w 0x6c33b8bef06be 0x1cf415b86cb0512 0x6540cb8eab0eba 0x1a9c3cd811702da) (w 0x20bc2158863078e 0x1d7215bc83d1092 0x1940c88163019a 0x16fc35f8c67088a))) (q (q (w 0x1a9c3cd8117056e 0x1c742158863078e 0x20bc26284e71092 0xade09e880f107a) (w 0x217c75485b50fc9 0x249c549879a924f 0x2124541842b0892 0x20bc41e84c51db2)) (q (w 0x4f615b813d101e 0x3afa15bc1731d81 0x644590446188c2 0x208c3ff874d1dd2) (w 0x27b67798844924f 0x202c13f81911451 0x27b477987590856 0x20c2549c92313db)))) (q (q (q (w 0x1ac4c44b219d9e 0x3a1442284ef032e 0x202c17e8af09313 0x10ac27886cb0cee) (w 0x2744c487af0eb2 0x2a4c00d85c518fe 0x249c2308b211246 0x131428b871d0946)) (q (w 0x4f427384930b0a 0x394c7388a629247 0x246469e4a638f16 0x16742248297095a) (w 0x1c442e885a30b36 0x211419e83c7155e 0x262400d4a939006 0x26264018a93067a))) (q (q (w 0x39a4549cd051d8d 0x4dc75b4aaf82da 0x3b2c4fe827313be 0xcf44f6801b155e) (w 0x27b62518493098a 0x28840b68cdb1d8d 0x27b440583c71d96 0x13fc49384e71312)) (q (w 0x4f424984a31246 0x13144938b21098a 0x249e09e84a30926 0x208c4108a630ffd) (w 0x1614262892708c2 0x158a230c13d0926 0x2ed417782070b32 0x8d43ea8d3f01a2)))))))))) (q (q (q (q (q (w 0x174c17b82fd0602 0x19dc2f5893315e2 0x13cc4fe86cb0d82 0x1ffc3a6833d0322) (w 0x249e2c28823104a 0x2ed44ad85991195 0x34407f816b00a2 0x16d45ad87d91cda)) (q (w 0x232e19e884304fe 0x1cca4c4c2250ac1 0x3fc6b8816b00ca 0x1f64736820701a2) (w 0x232c2da8b5b0ac6 0x210c4c4801b04fe 0x34143ec4563867a 0x158c0b68e690b6a))) (q (q (w 0x128c49388031086 0x34fa2b1c4c50926 0x3174465c31b05ae 0x29ac2e981e9046a) (w 0x143433b85eb1266 0x27f459186cb0d82 0x2abc4f6c33d09e6 0x298e2518493098a)) (q (w 0x34446c813702d1 0x194436825a826f 0x4dc02884130a46 0x257421589890036) (w 0x1b2c35f87d1125a 0x124c26284f30b6a 0x1caa291c809027a 0x148c0b6818f1526)))) (q (q (q (w 0x16142b18a630e96 0x124c251892709ce 0xfdc4918461098a 0x4f423b84e30806) (w 0x158e13f801a8a47 0x64419e89fd1312 0x148c3a788011062 0xfdc2018493098a)) (q (w 0x4f4251847709c6 0x237c00d452388c2 0x39b45ad827304fe 0x1d4419e810f02f2) (w 0x131441888030f1e 0x128c23b84e30806 0xfdc20189ec924f 0x31b24f6c4c50926))) (q (q (w 0x22046348a63817e 0x24544f688010f0e 0x13cc36586bf0c52 0x118429189271c6a) (w 0x161426289230946 0x4f423b84e30926 0x148e2b489ca88c3 0x20822fdc5fb0dad)) (q (w 0x81c67049238856 0x272e1e38a22924f 0x27b64188d470f1d 0x2a72549cee7106d) (w 0x114251ec181147a 0x1aa417e80e108c6 0x12442f187e5017e 0x1441c0801311b2))))) (q (w 0x1e6c2248a2110de 0x3fc0878111095a 0x16144318e99078e 0x20f4417881f0f66) (w 0x24544ae86cb0c2a 0x1d740c884f30d7e 0x44626284930946 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,31738066279019207557824551),(3,1805979736741134342),(5,1188999232510689289),(6,4371425231985412696714233838344356115507191822),(12,127242025229758921382625287),(13,1425454),(15,12765628834750780792858),(49,193138595101796551330933891078),(76,2535548817783202240660741470543901),(78,12215115830),(82,34456821090472030252523526),(83,205517995937372218446829543430),(85,127242468005662085500534803),(89,927841585306673206),(90,13577366647034503503951),(109,10671595665),(113,133055538471123),(122,65289816399338940839149704),(124,7969754632302258978961),(131,1026924631440031901),(136,40380047003049465958454159597665525819),(137,85771571437601),(153,309514329630138465305336471574),(154,16617317549041412627748213487919570978),(155,995396133634416782),(158,8966113035201755594811),(168,309514329630174497402702397472),(175,842273746438054043),(176,716158662683574417),(183,711654513232576545),(196,125904685375521),(211,846779546229620893),(212,194621209362531),(217,14905419600110310195234),(228,255045873673483133110347685906),(229,10846928735012546469894),(230,10847144912192706764806),(240,32342344752912630836101149),(246,2028404385679464301660219855937542),(251,1040418382992457758),(253,62870562861605474578579596),(256,1040455771153162409),(263,1342104577880981547),(264,1342130966160048171),(265,1342130966965354539),(280,18943669410329915909079727572120764447),(281,100062068129825),(288,1067478468093370536),(294,1941645),(298,3288653839),(309,792729752825872427),(314,122105197422654854925770786),(316,1058459725644292241),(328,11879694480),(329,950373334385942679),(334,11585073225236054728730),(336,11289920813158069854226),(337,11289920815357093109778),(343,8929070911221921120426),(347,702645109115854879),(349,61057653792546199668441134),(352,63140865383266934065693321275441217602),(370,1058459725644046478),(386,133602945179801),(388,7969817691493806317713),(395,1094503916765667511),(405,842270998262923325),(440,1049465170907709608),(441,14794739153262386675778),(450,8966135552647921811606),(452,1468216364308684806),(453,1468229558448218118),(461,133604757168309),(467,8966176069101918019757),(474,53198934889711963091353740),(475,133606300934298),(476,833258300242051209),(477,15637610633),(484,896368328807712184897381187660),(485,57491484122094753617131021208209915930),(486,1486246157188956235),(504,12765583798204147130397),(508,129207784546474),(545,14027440272),(546,1585320401323024416),(549,1058459723429658766),(560,8966113035201083842619),(563,1032515439619671655611281924127),(564,123615100291544634567647238),(566,86742825904327642453377050),(572,1094503917571219669),(574,56826155070416369027842188),(576,9003002016999626956948),(597,73450729886136926427529384),(600,710651029405472784137509625887),(602,995415928669298886),(605,990912328639266987),(608,986403780672307293),(622,2515266406971510306941989988876316),(627,14832844956),(628,1585320401054203921),(631,37782879880570134352855066),(637,282280554095039643588122443794),(639,15705358563),(640,16242229475),(641,16242262243),(643,56826413432934087280435375),(657,109412398843077560908603439),(671,1661881594988331040),(672,1621353597059530792),(676,128108541313192),(678,91277921253052160548397094),(685,1058460275534569670),(689,11677474865),(697,307042076882487431396084695084),(698,1058458625931321514),(699,1067481765285863566),(700,15906717868),(701,15906472108),(724,129206576603281),(727,134706416484532),(731,213862662848566),(735,124829560305550052312080458),(746,1751936541212688390),(747,1860046026913366058),(748,1769950939722170374),(749,30226429389155004641198104),(750,100065222647824),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(755,3023169),(756,3514655),(757,3547451),(758,37782916774058281973399612),(759,14499591230488700059682),(762,3318025),(763,3350793),(765,2957581),(766,3350797),(767,18112759891526742782501747786997104674),(768,3481873),(769,3514641),(770,3547409),(771,14647165183078376472610),(772,106695673011330614691487818),(773,3186967),(774,14462490561363849658374),(777,3449113),(778,3547417),(779,57491443542417847953778846112267059206),(781,37781330205429361757511722),(782,114859759342597481028821024),(783,129758144053323),(787,247605237042488134778759692312),(788,3547423),(789,8634058124475004092475),(790,14499591248083033849922),(791,219909976801334),(792,215511930290230),(793,222109000056886),(794,129206509232294),(795,963208628226785770182269026344),(796,8412557569709665771688),(798,3186987),(799,3219755),(800,133606435250377),(802,3350827),(803,11843057419692470886414),(806,3481903),(808,3837283081693209870350),(809,2170465435547780508135207559380998),(812,3383607),(813,3547447),(815,2842945),(816,117570471193471488694116358),(817,1059731987518848873676346228762),(818,3121467),(819,2515266397298923014271456770277404),(820,3350845),(821,133056746512539),(827,3547457),(828,3187015),(829,247613398103517356855681761286),(830,224308023312438),(831,14647165200672710262850),(832,3219811),(833,14942313105852063088706),(834,15052993570294320398402),(835,3219787),(837,3285319),(838,30830265051111517839310854),(839,3579064710499651502097),(840,3187019),(841,8117553768722064375948),(844,3023183),(846,3481935),(847,3514703),(850,34458075586179676921987090),(851,240188176272882659873069162527),(854,8117414155484147163281),(856,4612122915974116999197),(857,2842911),(859,3514715),(861,120960977551517),(862,264946977058590268120166260767),(865,2974049),(867,120410617757883),(868,11585118278274758623261),(870,102266997989527),(873,3383655),(878,1860080661596823626),(879,2973999),(880,32342381650910976496230442),(884,37783211994004011390222362),(888,3481963),(889,11806208973589243494429),(892,1026942225304133832),(893,35365286459720864111280180),(894,113811735699610),(895,109411771653769707727052827),(896,3984857043629607616544),(897,1562766664964194318),(898,113811198918825),(899,101167351906343),(900,133605831188693),(901,1058466322915647630),(902,24181431311140196295327758),(903,23879015370781403396653070),(905,127008761110697),(906,824256049930616982),(910,1094503917571252442),(914,1589806406348177440),(922,810742502202146832),(930,111611168940177),(945,100067437764751),(960,134704335896755),(974,113812742340767),(983,571966081029748775686446374972),(987,1026942225639629000),(992,1067478470241165512),(993,16309305557),(994,194070782279728),(995,3837359664877107675153),(996,13960339657),(998,120410483581070),(1075,133605361385670),(1076,95667176079409),(1077,13429788191944845393964),(1078,11678122033),(1079,1504255607157899334),(1080,125359158403281),(1081,113813011112078),(1082,11142049619144025038865),(1083,3383583),(1084,2629919),(1085,1445673074652561430),(1086,15839617250),(1087,1292568831210160160),(1088,10551947470165694996502),(1089,103916332564659),(1090,932357836364963985),(1091,1026942225236975816),(1092,1292568830941724704),(1093,837722313356206107),(1094,128108541386920),(1095,125358889861273),(1096,3383599),(1097,12986944725439260139551),(1098,8486484160886587252763),(1099,2892063),(1100,29319845682374531277381654),(1101,3383611),(1102,1035907085978312785),(1103,711647912471961630),(1104,3200297148941369715268855945573007669657354272),(1105,1035928531555958934),(1106,19647258394225192691089440),(1107,1058466873409683663),(1108,71032804604059206840533146),(1109,133605428519114),(1110,1026940026280878283),(1111,8412692695292820635790),(1112,3837359664879322398752),(1113,1058448728581857422),(1114,127007553347782),(1115,1026937277300465809),(1116,584376615431939793531317059724),(1117,111526358554691710335696904),(1118,1058448728514674830),(1119,1094477526137757846),(1120,37782879826509344557883406),(1121,1094478076094898346),(1122,1441187618644942880),(1123,2482463),(1124,3732416480631746550397719739105311),(1125,6368958896100940945220405467365416),(1126,1585320401054146577),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1129,11142315338119512449038),(1130,10604380193),(1131,981898531575742554),(1132,100615985512590),(1133,11806479192865622130736),(1134,13893181590),(1135,129758144102575),(1136,10551974489564368805902),(1137,102266998014131),(1138,19647258443765338347929626),(1139,1445688469694595114),(1140,309514328670813196232205615135),(1141,7490080713748104462364),(1142,2398328957002448109582),(1143,14508844000472858901004302),(1144,1044962122311065775),(1145,19647258394216945615552526),(1146,8966135536155247419546),(1147,3121505),(1148,87971601793177),(1149,87971601784974),(1150,3984965147614729855008),(1151,37781330205425513064038426),(1152,1094478076094898330),(1153,3514721),(1154,2892097),(1155,1445708812874547232),(1156,29319845686888028321480733),(1157,24181431311148993462222862),(1158,31738103154494604124217358),(1159,1292586425543950368),(1160,3121473),(1161,1589806406616612896),(1162,3383643),(1163,2892123),(1164,2842939),(1165,3416379),(1166,2580767),(1167,86322065391674),(1168,87421711761561),(1169,981897974974726225),(1170,127007553347786),(1171,423402998674928286149736914961),(1172,3023135),(1173,126456253759655),(1174,3547439),(1175,11745468561),(1176,1040432131183337622),(1177,3416445),(1178,932341340804694166),(1179,113812004143263),(1180,932341891634380959),(1181,14315123807345938333762),(1182,98967590600828),(1183,6899915550115629490349),(1184,37782879826512643830841361),(1185,96218006151322),(1186,133606032556210),(1187,833265998702682264),(1188,12617998514),(1189,102816283836559),(1190,102816283885727),(1191,1589797059895279630),(1192,96217939001494),(1193,102816082550934),(1194,29319698112943135964528654),(1195,1062978718233223343),(1196,1094504467595583658),(1197,19647258394225192422604814),(1198,3383631),(1199,29319845686895725909377038),(1200,3416411),(1201,127007553347726),(1202,114363102470286),(1203,2744607),(1204,29319366026487971778347025),(1205,14832607381),(1206,13960339654),(1207,120960977617103),(1208,1044962120432017583),(1209,1040432130981970062),(1210,85766269542459),(1211,8929061886975671803965),(1212,113810125070481),(1213,19647110820264355939139598),(1214,116560246309013),(1215,133605360918678),(1216,102816149790862),(1217,113812004274351),(1218,3481969),(1219,233653200879664),(1220,129758144315567),(1221,14631010397),(1222,129206173802669),(1223,15906513068),(1224,117112015749264),(1225,14295900304),(1226,3383659),(1227,37782879903070538155925530),(1228,11806208971939372072977),(1229,19647110820272602746191886),(1230,792727553399988360),(1231,3984978662262573498410),(1232,2974017),(1233,3121515),(1234,1026941125725356232),(1235,102816753819802),(1236,1445688469694595098),(1237,19647258443769736931311642),(1238,247607957310063223078939590662),(1239,837748699420827695),(1240,1035883995898552411),(1241,11142315338119445266446),(1242,19647258394225192691040270),(1243,4612167954170420625456),(1244,2535566149851590330361577338167328),(1245,121510196510876),(1246,6863008486290155315225),(1247,15772434587),(1248,1058466322848465038),(1249,15772434575),(1250,103915594293390),(1251,96218677321870),(1252,788221204926480526),(1253,13356005718149586182223),(1254,3416427),(1255,1711436585058926652),(1256,8412706209940329005213),(1257,118761148981398),(1258,133605361270938),(1259,1657393389530382384),(1260,127007486197902),(1261,13960339611),(1262,702630265642000443),(1263,96768768606367),(1264,1026942225169875094),(1265,1026942225169916054),(1266,96768768565390),(1267,120410617782426),(1268,99517681959056),(1269,837728358858350635),(1270,708167594758010030823435526176),(1271,990912329109029063),(1272,129204361674894),(1273,8744526850458294542350),(1274,7637785312514188632223),(1275,87971601793169),(1276,1094477526070509718),(1277,1094477526070542490),(1278,29319845722916825407553568),(1279,113812742299790),(1280,3023201),(1281,133605361385622),(1282,123617277192009961460531234),(1283,1094498968963555482),(1284,1058466322915647686),(1285,6715263390866586460175),(1286,8154384215269987958920),(1287,3579078226246335963158),(1288,94904624852840169098043423),(1289,1094498968359362743),(1290,124807925784691),(1291,27808651491856696322809878),(1292,1072082975572320985181528924174),(1293,127007620407462),(1294,14765744338),(1295,11806479192865420607517),(1297,1630371791766306890),(1298,62871485144761566481203340),(1299,109413823348873),(1300,309514329630138468605683433504),(1301,32342344752912628957028366),(1302,1103511113872875695),(1303,1292586425275514912),(1304,29319698112917294823981070),(1305,4612172457219889520669),(1306,10551803340134145040406),(1307,515043509127709532471063355532),(1308,127007687565462),(1309,12765709902292852490266),(1310,240188176272918688670088126495),(1311,29319845736440270149648410),(1312,788217356233130129),(1313,1094495120471482569),(1314,986402131606118542),(1315,1099011914909311159),(1316,1657384043413250121),(1317,986376289995956366),(1318,3984933617466851196945),(1319,1589814654229102662),(1320,29319698112943136233275424),(1321,102815746965565),(1322,29319698112917294823981078),(1323,1657384043480358991),(1324,1630397080600928354),(1325,113813011087505),(1326,7453250304037310570638),(1327,1094503914618151066),(1328,126455716888743),(1329,126457662300183),(1330,133605830877365),(1331,127008090243279),(1332,8377239354492949303023205873852442),(1333,11806479192865622130720),(1334,113810125045910),(1335,309517654212968340240143351840),(1336,1053910488633172043),(1337,8597223188622178967702),(1338,4612203982417885093917),(1339,10551893412126692425745),(1340,202325776531504),(1341,37782769146048201573662752),(1342,716158662750642318),(1343,113808983597131),(1344,133605831123154),(1345,1035946675645563080),(1346,932332544577454225),(1347,1751958533056069675),(1348,12282282137),(1349,134155989614649),(1350,13577290080341602082863),(1351,8486331036855090659496),(1352,1562802403186180128),(1353,126458468417626),(1354,96218006151325),(1355,128108541313191),(1356,133604757135541),(1357,4612122915974116933661),(1359,240188175867049786649616834577),(1360,100953275647418391828496463),(1361,11806208971388609568785),(1362,109962371203209),(1363,104576695564619044209549341),(1364,233653469315120),(1365,15503851727),(1366,1630427868067356746),(1368,1103511116020621519),(1369,133603280773303),(1370,1032515441575152628765896966170),(1371,8929061902373466005673),(1372,127006881423399),(1373,3948013102772724670481),(1374,129206509420686),(1375,309520072064724675183499501597),(1376,37782879880570134554337340),(1377,4612208486017445355549),(1378,60147454136610015368790030),(1379,3984965138268276998214),(1380,127558852821199),(1381,129207784677578),(1382,1058470171944542412),(1383,14496096279),(1384,819708464737247286),(1385,932341891634380945),(1386,1657393389530579024),(1387,932333094467485841),(1388,10067058771),(1389,3837283091039662768160),(1390,544757697290793403921059741836),(1391,122407096840658888262115334),(1392,12766097217358431739983),(1393,100957333674368742474727496),(1394,24181431311148993462222865),(1395,118761349963929),(1396,1860102650755506250),(1397,282280554205729115229634494482),(1398,2744641),(1399,55497337877413208415240027529328263234),(1401,1878069771875737692),(1402,1711436585663029340),(1403,14496194631),(1404,129206509420689),(1405,1089990971088339142),(1406,1558361475721682970),(1407,8412701696994047139994),(1408,309514329224242542239071576081),(1409,15503999177),(1410,1801502528748806162),(1411,6715317473095985897526),(1412,454636185774325024038680422306592405544966),(1413,129208120115407),(1414,1094504467595583690),(1415,127008090169494),(1416,118760544854169),(1417,1504253408134668358),(1418,30225285546890752019488808),(1419,827043686533867342118183862342),(1420,16309256411),(1421,1630361895557636173),(1422,31738066224962816010682402),(1423,133055538389193),(1425,37783211944482009621430304),(1426,1445708812874612768),(1427,11806208973589042167833),(1428,133606435152029),(1429,129207382007967),(1430,129207382007995),(1431,120960977600719),(1432,1089973926376063130),(1433,29319845686869884500394006),(1434,103366643761309),(1435,129205234262173),(1436,127558852821063),(1437,1711471770639171676),(1438,103366643802266),(1439,1657393389329195085),(1440,15089887047994768236578),(1441,15436529779),(1442,120960977158219),(1443,1094477526137757862),(1444,63474139989883294159470606),(1445,1026942225773822109),(1446,1040456872140914830),(1447,262473513392659557448776220706),(1448,1099005866588700823),(1449,454634856505781752285016908601761049657410),(1450,1049465171511754958),(1451,3984857051327128535054),(1452,8560329705972183711912),(1453,11806479192865622065184),(1454,37782916796570231252451357),(1455,1058448728716075162),(1456,1089973376687325334),(1457,1585386372356243488),(1458,12282380441),(1459,15302598860),(1460,15503794326),(1461,1094503917571096746),(1462,14020088509201847689301),(1463,14020088505352482938909),(1464,12323397934212723630154),(1465,134706416484541),(1466,129758144315579),(1467,7674566196924947480712),(1468,129205167079578),(1469,13355969693751284949066),(1470,102816485294234),(1471,6973711533059362496566),(1472,1058449279075868826),(1473,309514329630138468605683425297),(1474,113813011087535),(1475,1035927981598785678),(1476,282280555164973319511150526504),(1477,1044962122311000233),(1478,12214255646),(1479,936862535235526815),(1480,1589821252104241226),(1481,29319845736440270149992480),(1482,70427603630808318149271692),(1483,128106460790951),(1484,133605830910133),(1485,1040428282691272873),(1486,10551947455322220896270),(1487,977381181140508729),(1488,86871888756769),(1489,114363102478481),(1490,1360178899908419598),(1491,19647221500734295821754394),(1492,103915862720668),(1493,103915862761628),(1494,8412701700842472407194),(1495,8412701699742960402574),(1496,1094498968359354550),(1497,100617260572822),(1498,126457931743382),(1499,133605831172274),(1500,133605831172277),(1501,2028404386888390116774549011972102),(1502,1094498968963334326),(1503,1089973926376104090),(1504,96218677100593),(1505,1040432681274695830),(1506,114363102314671),(1507,1040455772025569454),(1508,981868288160776225),(1509,11806208973588706598929),(1510,15906611372),(1511,127008761307302),(1512,120407261962382),(1513,73450766964291902237212876),(1514,1040455772629549230),(1515,8929260061856581927062),(1516,129204025663563),(1517,11031603344631304355874),(1518,995409330659524750),(1519,15369625702),(1520,11806208971389616259097),(1521,114363102503054),(1522,127558852665510),(1523,9003047054645235482792),(1524,1058470169796755610),(1525,1035927976296177703),(1526,8670956114023967588506),(1527,100617059295386),(1528,927828394320977935),(1529,1657381842778980369),(1530,702630267789516861),(1531,19949416053143706691321862),(1532,134156727894235),(1533,871575681013843623999619924047),(1534,7600896314770914394139),(1535,12987070831177165439005),(1536,160949132097932079029763121166),(1537,11812593830),(1538,1504255607157899278),(1539,113254932553775),(1540,134154445988024),(1541,927828388952268815),(1542,8670996655768945770638),(1543,1089970077414260850),(1544,837768498281513018),(1545,96768768688283),(1546,103366643761311),(1547,846779546095444138),(1548,846779546095444141),(1549,810742502202261534),(1550,98967590600768),(1551,1094503917638443174),(1552,102816753819818),(1553,101716571013289),(1554,842269349196808334),(1555,119857237205085),(1556,87421577068602),(1557,29319845682389375690997777),(1558,12322906976431257542726),(1559,12322906976431257542670),(1560,833262699832221838),(1561,986391685037899935),(1562,103366643679391),(1563,133605360877711),(1564,1053929182612791326),(1565,972892980448051352),(1566,102816149790865),(1567,129207382007965),(1568,8670960626968637456412),(1569,4612167947022185652241),(1570,12416573609),(1571,990912328639144093),(1572,1058425086799519825),(1573,981871586695684126),(1574,1094503917571219657),(1575,127008761045161),(1576,1058472916629209118),(1577,1504245710948802574),(1578,1053955570891857998),(1579,102816619421838),(1580,102816149790879),(1581,115459191160925),(1583,1058460825156141226),(1584,65288783476248604570755208),(1585,7600878300365559554063),(1586,134706416558269),(1587,1585380328196767836),(1588,12765561280206010277919),(1589,1925349),(1592,1445724207044067388),(1593,37782879903088682245521440),(1594,702614872478982169),(1595,11812593819),(1596,129208053096635),(1597,113259362123857),(1598,1067482319471222954),(1600,12765628834200420999194),(1601,13355924648408021327914),(1602,1058442681200779430),(1603,101167352135833),(1604,73450729886136926427553966),(1605,124806650757288),(1606,8412557571359201657000),(1607,134706416476340),(1608,1089984369185931345),(1609,1058449279075877039),(1610,123615100178952994481725446),(1611,37782879903081534144643101),(1612,123615100178952994213257234),(1613,990912328102273181),(1614,129207314825403),(1615,68915671624569631903293594),(1616,842273747780321437),(1617,1589839395119824944),(1618,122406174417886809864421391),(1619,1103498469489172659),(1620,102816284008621),(1621,202326045163568),(1622,129207784317098),(1623,711647909250457630),(1624,1040432681274720431),(1625,13960339627),(1626,69823878640316744065187990),(1627,126454440845342),(1628,126456052301854),(1629,8375664084311025746090),(1630,124806986391724),(1631,16309248171),(1632,255043154070035871857494974481),(1633,927840490828922958),(1634,981870484633411611),(1635,86446239585456102966550542),(1636,981897975645864011),(1637,96218407903275),(1638,8929151952371149299727),(1639,16242229430),(1640,711654509138894875),(1641,6862891406993494630427),(1642,827014676003959742973000204302),(1643,225322920576877649162462814222),(1644,100616052662414),(1646,98967590600800),(1647,1035926881885814886),(1649,1094500068474699926),(1650,133605361328329),(1651,3367548648892260790728930442054176270729756678),(1652,1094498966815842487),(1653,1441187618913378336),(1654,11806208974138932191257),(1655,9664077871),(1656,197919140020263),(1657,101716973568151),(1658,927794302950825999),(1659,23878056036510077672480790),(1660,539805937133561809179447034001),(1661,2398328957001978265617),(1662,11806970107764993884208),(1663,927843239607869518),(1664,1099011913835569335),(1665,309517351981630540618521722909),(1666,100616052662417),(1667,6936696433977169379421),(1668,10551749296938616569873),(1669,86441553675605619815735313),(1670,264946673646399610962649014289),(1671,122408351372412926619615298),(1672,123315045737123898500644930),(1673,129207784661167),(1674,747805852612901954708832616486),(1675,6863017558368784269427),(1676,411078048925814595148352666896638757109794),(1677,13578388964699202461728),(1678,1288112508703596570),(1679,788217906391629969),(1680,129204428857489),(1681,12987070831177366765585),(1682,113811266068650),(1683,1657381842779119633),(1684,7708172341677700124820318760296474),(1685,1855536378965254176),(1686,1292586425543942176),(1687,117570950840342602533978127),(1688,1657522581810946093),(1689,1292559484488859662),(1691,8670996659618042208458),(1692,282281160255194034617839009846),(1693,129206173704365),(1695,52174511276858908223245567086349860904),(1696,555396320233986056471815510634630555992130),(1697,127005875372207),(1698,963137300016940955029874106391),(1699,86441553765684210439553055),(1700,120406858768459),(1701,1657384043413266480),(1702,11142306355109513519118),(1703,103366643802269),(1704,8412557571358597644445),(1705,127558852329543),(1706,842272098311438490),(1707,14020088509750865256508),(1708,2398346971400487747601),(1709,7600761188634916823101),(1710,113259362132049),(1711,127006881947814),(1712,1002758937318736161087940681743),(1713,1103503417291497651),(1714,788225053955334286),(1715,842269349196734606),(1716,127558851551271),(1717,1000285777286411091199117246489),(1718,10551893420373096783894),(1719,824254950418817166),(1720,23878683284360327426474001),(1721,157787166998576),(1722,129758144454826),(1723,927820692370874383),(1724,32644576212319888159924256),(1725,3984965147614998290464),(1726,11142761248908380553254),(1727,3837359667078278545440),(1728,104576695564622343550132250),(1729,981863890114289680),(1730,6936682921528617173085),(1731,29319845682384428492775456),(1732,123314123386407213708361757),(1733,309517351944682983435171766286),(1734,6491118844266153468700924303376398),(1735,1059696320886729280101571313679),(1736,2535583470735090244818513565016070),(1737,233653469511728),(1738,6863008500583537827867),(1739,584374197137547170308611612812),(1740,66196547657538609962229900),(1741,23878388113937700028153887),(1742,1044962122311082153),(1743,1445708812874539040),(1744,62266653421680964301078556),(1745,7600761173241754034209),(1746,126455515504777),(1747,1053962166686457949),(1748,1049464071731642537),(1749,86871888371745),(1750,981870487184056384),(1751,37783211989518006096617498),(1752,1026919682966642856),(1753,100066162270238),(1754,133053122068510),(1755,10551803340134145040398),(1756,3579078221848289452046),(1757,7600896314764337471503),(1758,579412158749192656499387793422),(1759,460561451131999786250342219790),(1760,128658296430698),(1761,10551974491763392094230),(1762,129204831371294),(1763,8560118009301033877543),(1764,981863890114289745),(1765,83569393541151),(1766,711652310518341665),(1767,126456052252696),(1768,981883686357368922),(1769,73450766716523544792621120),(1770,927827291655610446),(1771,381160117260342301880228378392609048100870),(1772,8043708236831480209423),(1773,128656685768782),(1774,14020579451587936239676),(1775,133606435152026),(1776,8154384211972057055372),(1777,1040456322586566806),(1778,981886981669904411),(1779,708167595791243854139286085654),(1780,127007486197905),(1781,990912328639266973),(1782,8929151952371149709393),(1783,584374197026853189020225249420),(1784,1053944575707963435),(1785,114363102445713),(1786,133056343687246),(1787,127008090218646),(1788,133056612319338),(1789,15436054643),(1790,129207784521915),(1791,8523422702080093708430),(1792,111527207249060129654824974),(1793,31435871699590946763186190),(1794,13577366647034033340433),(1795,86446239585456102966550550),(1796,103366643826845),(1797,1040455771018895529),(1798,810742502202245148),(1799,702640713217220636),(1800,716158662078898209),(1801,129206576603295),(1802,37782326473739374294351901),(1803,120407261962385),(1804,87971601801366),(1805,10738720918),(1806,1040456872140988566),(1807,12282232991),(1808,1099011915513651410),(1809,128651249950816),(1810,8633724777281293246507),(1811,8043492068451037167649),(1812,86446239594516636052193327),(1813,10551803339584254976022),(1814,11585118260681968443421),(1815,1414224295265525786),(1816,100617126535337),(1817,133605361057967),(1818,86871619936289),(1819,684626314707599393),(1820,837753100084658209),(1821,15772278959),(1822,96218006151318),(1823,37783211944481459865616416),(1824,14020088504803062931516),(1825,7637861884154690543758),(1826,463043377573595008880301309966),(1827,102814739316764),(1828,29319808793399880902377501),(1829,8486340044054076768371),(1830,1661864000386097184),(1831,453134114898949621847144275996),(1832,96218677207089),(1833,113260301500449),(1834,1035914782559707169),(1835,62871558931738411075223692),(1836,66497856869826268782346380),(1837,4665464269455915510616445226835994),(1838,74054823978158554413744268),(1839,1089997568292274326),(1840,15772434607),(1841,16242229312),(1842,126457663250569),(1843,85768417288256),(1844,83572547919905),(1845,842260002139545633),(1847,100615985512593),(1849,68915671633582329186009230),(1850,120410416078998),(1851,102816284008602),(1852,120960977576123),(1853,1657384043480096815),(1854,4422025845073558185439650098970641),(1855,133603213631647),(1856,777488611213829415970521333810),(1857,96217938993297),(1859,1630371791766110250),(1860,1035930730847658126),(1861,4908922536242453637950003529392160),(1862,837748699890663473),(1863,31435023081796367640952857),(1864,37782879880564086099124241),(1865,1661864000654606384),(1866,1414215499172503602),(1867,129206173646989),(1869,1053963823470985419),(1870,114856586921469712085499964),(1871,1032512722968162813316231036954),(1872,648586521364127759),(1873,27808651527885493341773846),(1874,15435563063),(1875,15436529728),(1876,8486475164689026703519),(1877,1585355586030764112),(1878,10588913034053053702170),(1879,128658296979562),(1880,128653464518689),(1881,981871586695659553),(1884,126457663111246),(1885,282280554095039643588122443799),(1889,87421711753249),(1890,12214657088),(1891,1035927980054683681),(1892,1053925882802741281),(1894,114856586921469712085499963),(1897,6862904954078877925409),(1898,19647258425742143007178777),(1899,97019654687312215718232095),(1900,14832845001),(1901,10671595673),(1902,15436054583),(1904,119857371365409),(1905,95662813470735),(1907,119858982084698),(1909,12323321316393806856271),(1910,534827879851187367439472648252),(1911,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14413f8d4d0b05 0x11464c481370036 0x11443cd810f1cb5 0x1edc273883d0856) (w 0x2614365892d1db2 0x1f940c884f30d8a 0x128c3ae882f0b6a 0x1c7442f8493098a)) (q (w 0x138c201880f0222 0x4f442c884908ee 0x5f4397411188c2 0x2d6209ec7ff0f16) (w 0x114628781b90a22 0x198a230cec91089 0xfc43b644638676 0x182422246a99042))) (q (q (w 0x1dc40b9878e8c13 0x6a4c4cdab1006 0x10ac3c54a219a86 0x39a471b8802953b) (w 0x2bc62da87d8955f 0x1ffa590c9151a55 0x240c3314c5d9b46 0x31be4b8801a98db)) (q (w 0x3abc75c8ae10b35 0x4245344ae189fe 0x1d040c1875e94d3 0x20ba0b7c16f056e) (w 0x9cc6a142b79ab6 0x336e76e87e498ff 0x1cac1e3842f15c9 0x33aa670ccef1016)))) (q (q (q (w 0x31542e64d2b9222 0x34f6038803e9a6b 0x18e2615c3c71855 0x10b454f46398552) (w 0x7c02a80a6953f 0x257448a8411095a 0xf1c21684f50d7e 0x29e08c894280ab)) (q (w 0x1e243bf80550e45 0x18e419740558f2e 0x30ac39546398662 0x55a615c7ff1016) (w 0x11245624d5b9d5a 0x1e12562c48d091e 0x1f9c3f781811da6 0x2bc657888429b47))) (q (q (w 0x3aa415580d10709 0x32e40c08ec49b57 0x240271bcaf11caa 0x245407f87111676) (w 0xf1c03084ad1ab6 0x212441188450f1e 0xe1624283849677 0x272a6adc1191241)) (q (w 0x275a72dc6b50de2 0x240c375844506aa 0xd5621586e3132a 0x6a43688645041d) (w 0xd1c1aa8a230aae 0x1fbc1e387af0ad2 0x1fac3fb87fb0fce 0x353a107c2510a2e))))) (q (q (q (q (w 0x2c52053c0a70276 0xd742aa82f90506 0x77c33b899506b6 0x3774645871b0e22) (w 0xe6c6a78335069e 0x20ac41284f904a2 0x175a322c82f18aa 0x37741998711040e)) (q (w 0x16646a783350272 0x31543ea8e530c8a 0x13e441787ff1056 0x13142c2820f014e) (w 0x272c4d189ce8baf 0x1722322c849108a 0x355c02885a31ce6 0x1b04314893302b2))) (q (q (w 0x218c3cb84450d96 0x18262878609078e 0x268e188802101f9 0x191430488d51c6a) (w 0x4fc1a7813b1916 0x353c2968527066a 0xe6c246848b017e 0x29e05384f9098a)) (q (w 0x353c304c1391ced 0x29c2eb4e6d8b32 0x13142c2820f1cda 0xd1c1438b14814f) (w 0x18741ad835f0aaa 0x1b0433b89951266 0xbf427986cb0d7e 0x31543ea874d0322)))) (q (q (q (w 0x209441787ff1056 0x46469e45d79046 0x1446ae8b48962b 0x34c71a803f051a) (w 0x4e40e086451736 0xcd41a78323162a 0x10142cf85d71a9e 0x124c2518b670b76)) (q (w 0x143c27c8251014e 0x16141078e6d0736 0x16f45a340a7898a 0x39b40538d0103aa) (w 0x29e2628585041e 0x20bc4158c550aa9 0x34060e88d5e8baf 0x353c1a78c4f0381))) (q (q (w 0x1c245cc84e306f6 0x1614262820f014e 0x29e2738e9b0222 0x9fc2158355136d) (w 0x1f9c3f7801b1396 0x83e3f587f70ff6 0x1d3433b819117c1 0x17242eb83110dca)) (q (w 0x25241988595040e 0x34f664584f9023a 0x34f46afc21b1669 0xe6c41187ff0faa) (w 0x2acc00d848b0a4e 0x16c6c387329a7b 0xd7c336889104b2 0x36c0b68cef19c2)))))) (q (q (q (q (q (w 0xbdc1888c3b08fa 0x252401785950b92 0x6c1cd8c8b023a 0x2acc59a821b040e) (w 0x83c24585271a7a 0x44427380a709f2 0x2c945f04b35898a 0x1f543a68191164b)) (q (w 0x231269ec8230ffe 0x200c5cf89cb1342 0x1d624d0c849108a 0x320c40587e117c2) (w 0x1b2c35f8677132a 0x81c0b689a109e6 0x13e408e833108fa 0x10ac20949a18926))) (q (q (w 0x39c661c8d789cdb 0x2acc00d89a11a79 0x128c249839b098a 0x2cd42878b67080a) (w 0x139c05384f9041e 0xb024d0c4c50222 0x2f8424b866f1266 0x1f543a68d3d1ca6)) (q (w 0x204441787ff18aa 0x212259ac823104a 0x16647044e239c46 0x29c27c820f1342) (w 0x2686262811109ce 0x357467580db1ca5 0x9fc38d89b70cee 0x1ffc41587bd1bba)))) (q (q (q (w 0x202a704c823105e 0x1afc1ac8c671dda 0x39b4350895d0cee 0x122c2e4838105ee) (w 0xccc67785990b2a 0x59c028803501b6 0x39ce00d84f90c8a 0x202c6778bf11369)) (q (w 0x81c01a86e103f6 0x1664271833307fa 0x83c61d844908e2 0x191471a801b0222) (w 0x30aa370c4c509f2 0x33bc46a8bf11c8a 0x172407e85950042 0x6c73986e10622))) (q (q (w 0x83c70486450a8a 0x1b8626284f90222 0xaac65e81d305d9 0x13e410786e11ce7) (w 0x202a370c4c50222 0x33541e382d906b2 0x24b44ae825b0822 0x13c436586bf0cee)) (q (w 0x14406d8cef1aba 0x2c8c431435982ce 0x167c10385a31906 0x13cc35f89950666) (w 0x1441c08e6c99ab 0xc8c069803f0922 0x1afc4ae833519aa 0x33ac4054cd589e6))))) (q (q (q (q (w 0x33542248b93078e 0x38d427986cb0cee 0xd6619a84f906b2 0x191266acceb101d) (w 0x124c2518d3d06b2 0x4e419a8e9b0dc2 0x6c09d813f0282 0xd3c1a68c8b1ce6)) (q (w 0x139c27c820f1342 0x83e05384c50222 0x1bac71c84a30b7d 0x10ac2b489d71af2) (w 0x1fbc00d83c704fe 0x1fac3fb87fb0fce 0x35744838be086b3 0x30d40cb874d02da))) (q (q (w 0x168c69a45bf9ab6 0x26542a285c90e22 0x86c2eb81c119fe 0x19164178331040e) (w 0x2812370cd2b139d 0x86c36881c103be 0x47419886450352 0x1e9c41285170b0a)) (q (w 0x2cd472986e1105e 0x2e642c287d50b7e 0x20ac3ff882f1046 0x38222dfcab30f7a) (w 0x16fe26285bf066a 0x1ccc1e38c7b15c9 0xbdc6e34645908a 0x19dc496835f04ae)))) (q (q (q (w 0x19146ae8eab0d96 0x86c67081c10a8a 0xa446778025040e 0x30d40cb833102da) (w 0x1b4600d81191ab6 0x86c322819b03f5 0xcc40698207006a 0x200c00d827f023a)) (q (w 0x1e3c1e38061158a 0x1722322c01b108a 0x151461d85971b3a 0x235467b80548f7b) (w 0x123450680bf19de 0x165c0e181f103ea 0x1ef418885c90a62 0xd410d81c10a8a))) (q (q (w 0x131408e832f0662 0x1565cc837b025a 0x19122cbc27f1afd 0x10141fe86d100aa) (w 0x13141ac85bf1732 0x2acc00d837b07ca 0x1b8202ac4c506b2 0x212442288031c22)) (q (w 0x13d44898c2a8c8b 0x1184776880e9343 0x19146ae89a11cd2 0x6c6ad80db19de) (w 0x23544d18c3a88c3 0x337456086e10892 0x6c42488451006 0x1ce4776873c8c8b))))))) (q (q (q (q (q (q (w 0x81c01a8d7103f6 0x1ef44d180789343 0x26823dec333007e 0xd40fd8ce111aa) (w 0x19140e087bd040e 0xcd4230801b1732 0x1c4c0e04461869e 0x4ec1a78b9908c2)) (q (w 0x16fc02a8139027e 0x10141fe83e506f6 0x300202ac4c506b2 0x1e3c3a8827f00c2) (w 0x4fe40187d9173e 0x3462230c0c51ad9 0x142415c823905b2 0x35fc6c38d7919d6))) (q (q (w 0x202a2dfc1a304fe 0x70c2df85331dd6 0x24b44ae842b1afa 0x13cc36586bf0cee) (w 0x7040ef8545027e 0x11f4103821b02da 0x2e6428b811d0662 0x2acc249801b1a7a)) (q (w 0x6c69e86d10946 0x128c2498b991566 0x1d440bc813e8b7f 0x16fa09fc8030f1e) (w 0x16fe202837b098a 0x24cc48185d118cd 0x70c12d86490c9e 0x33bc2a285a30a66)))) (q (q (q (w 0x121406d81c10b36 0x59c0b28051090e 0x202a299c01b1732 0x24cc66a8ceb139e) (w 0x13cc36586c10cee 0x6c299813f1c6a 0x4fe70484a30926 0xe1615583851425)) (q (w 0x4e41a7813b027e 0xd6402a85bf066a 0x83c38484e306f6 0x4442628ed9014e) (w 0x111202ace9b09ce 0x13e452c40a79206 0x744627899504d2 0x26dc6e8871104e6))) (q (q (w 0xcd41a6834f1d3a 0x10ac41c85691a9e 0x3acc6ad8bc88273 0x20c409c87bf1af2) (w 0x1fb440088390ad2 0x131402a8821107a 0x2a7a02ac4e70222 0x16d43e7413982fe)) (q (w 0x4de0388136827f 0x2654437851f1395 0x60422286bf12ba 0xd6409f81370f0a) (w 0x1fdc1e384c50fce 0x1fd43f787fb0fd6 0x83e1108b14826f 0x3fc38886dd0661))))) (q (q (q (q (w 0x15a41e38daf0b9a 0x2bc435f8bfa86b3 0x166c5708485122a 0x2ed2299c49309fe) (w 0xd7440145bf81a6 0x2b0422485be8c8b 0x14cc2d18359066a 0xd662518eaf19b6)) (q (w 0x15f427a851b1ca9 0x261434e86bf185a 0x1ad448a85690856 0x3abc299c3c7095a) (w 0x2a0c66d844915e2 0x3b6474d820f06b2 0x1c242718eb9080a 0x154088813709fe))) (q (q (w 0x2022107c4c509ce 0x3b1c2da85691af2 0x356c04e8cdb1d5e 0x13cc57986c086b3) (w 0x166c54185a30926 0x336c75785330892 0x13fc57883591c6e 0x131475c820f0036)) (q (w 0x3b6408884e7026e 0x1824559420f80aa 0x268467043598556 0x382446a82071676) (w 0xcd409d80970666 0x2acc6d281b5023a 0x33a45a38c890956 0x291c2d182ab098a)))) (q (q (q (w 0xd6400d8a130892 0x83c6d5838509fe 0x3b6408884e7026e 0x1c24271840507fa) (w 0x3b9a09bc05509fe 0x1fb441b84e706b2 0x83e02a8111026e 0x35e47738dab1d65)) (q (w 0x13144008ed91062 0x20dc08887ed1042 0x83c3df883d0ad2 0x15427f81371072) (w 0x11c423b8a8280ab 0x9cc19a8c16826f 0xdf4271420f86b6 0x4fc3fa435986f6))) (q (q (w 0x15438e8111027f 0x138c1fb840316ea 0x3b6402a871d026e 0x9fc6dd825886f7) (w 0x11de112801a870b 0x1f9c1038ea9070a 0x95c28e88b08a67 0x124c112801b04fe)) (q (w 0x10ac365892d0a66 0x1f9c3f78da3088a 0x44426287eb0fea 0x1584103837b09ce) (w 0x4dc27183f70806 0x89c76c80550e3a 0x138c20183f70ac2 0x15438e8ed9026e)))))) (q (q (q (q (q (w 0x446144897a80ab 0x184c338437b80b2 0x83e107835e8a67 0x50a2dfcc5d1045) (w 0x4dc22d4609823a 0x26aa09bc0551506 0x2f0c17a82f7052e 0x9b400d46d183aa)) (q (w 0x1ddc1a187f48dbb 0x5544408cd28e3b 0x1efe02c81588f7b 0x160c2c082391639) (w 0x268e02b81589343 0x442506c3cf1249 0x1bc6da873b018a 0xbf42818bc7171e))) (q (q (w 0x1d6c1e880510322 0x2d9c4238dff115a 0xe4442a849b0946 0x1fe2456c2d5199e) (w 0xd744408335167a 0x160c37b86770c52 0xf424780bf1782 0x14e45e3803b006e)) (q (w 0x108441d85031592 0xe4445683df12da 0x1dea52cc2d5199e 0x29640b68173028a) (w 0x215444380310076 0xe4457d8475163e 0xb5466788ad14ce 0x5b41398e8e94b3)))) (q (q (q (w 0x3344a1826d0eb6 0x25b42108a590f32 0xec01b803d091e 0x2b2429c8391178e) (w 0x333c45683df0a06 0x22b640683dd05aa 0x128c22d80d31471 0x264457d4a598936)) (q (w 0xe44039806914b2 0x333c45689d9124a 0x96a4c8cb1f05aa 0x1f2c14088b11572) (w 0x18a4470879900ee 0x63c46686cb125a 0x211c3ad843d0e76 0x215424984a316ce))) (q (q (w 0x14449284210722 0xb5466788ad13b2 0x5fc0e188ee91c3 0x22a44238a1b0502) (w 0x1f2c5ea8db50a06 0x1cc01989910e76 0x123c05f8de9170a 0x24944ec805111c2)) (q (w 0x333c42a8391115a 0x191c4bd48ad85aa 0x191e6cd827f118a 0x34ba470c06104fe) (w 0x5540ac85df0202 0x26aa4c8c2db05f2 0x28d44d5c2df05b6 0x1dec4bb810308da))))) (q (q (q (q (w 0x2b3c2094a598ff2 0x1cec02c837b153f 0x13d426d877b0336 0x19b433a895d1206) (w 0x21940b6880d0946 0x22b441688470856 0x1dec0cd873a9573 0x2ae41af8a1f0512)) (q (w 0x2ae6432816d101a 0xbec26d890f1321 0x1afc2f7800c9323 0x21dc1a386010d3a) (w 0xa243df88f30c4a 0xa0c489400d80b2 0xd2426d899109ea 0x3439d819b0ef6))) (q (q (w 0x2ae416d82f905f6 0x3543d8881d10a6 0x10ac432816d101a 0x2ae6456882d108e) (w 0x1dec39d83491601 0x2ae43cc81950332 0x5b442388650856 0x2ae640688ad105a)) (q (w 0x1fe41a48d5b0ef5 0x2d4a562cb5b06ba 0x15bc2698acf8742 0x160427a84f71a46) (w 0x26144818d2713ae 0x19b4339867512ba 0x20744298289158a 0x3342478381101a)))) (q (q (q (w 0x22b4416842b0946 0x134c2658ace95c3 0x160427a84f70ade 0x261448189d70b06) (w 0x19b4339867512ba 0x203440e8853158a 0x128c066848f0702 0x2b16456882d0856)) (q (w 0x2b1413f8a410035 0x3344068ae10e76 0x359c39d4a41908e 0x104c14487f900a2) (w 0x19dc4ae835f14d6 0x2742562c6cb0d7e 0x132c3bd883b08a6 0x2b1427a84c509b6))) (q (q (w 0x215417b83110382 0x6c215838f0702 0x36d44068ccf11c2 0x22b441682d51482) (w 0x9c1458c0293a3 0x17241018b970382 0x215464789d101f6 0x6c247838f1572)) (q (w 0x333c251848d11c2 0xb545208db5101a 0x29624e8c8ad105a 0xb1c05b82cf1292) (w 0x128c4e8830f01ee 0x29046da8ab9101a 0x367c1ad49d185aa 0x1fe252cc8ad105a)))))))) (q (q (q (q (q (q (q (w 0xd2419e877b034e 0x12c34941a7866a 0x136c265877b1076 0x12c3044693898a) (w 0xd2419e877b0ff2 0x7043498a59066a 0xbdc187831101d6 0x274455c880d10aa)) (q (w 0x1dec6a787f88097 0x3ae19a8349067a 0x32304c34d1679 0x11452c873b05f6) (w 0x214c0a38143098a 0x2fc55c80d50f62 0x36d4470801b01d6 0x2744456882d1482))) (q (q (w 0x512349c2d5101a 0x9c5a58ac5808a 0x1a4c16885c90a86 0x18243fc81331076) (w 0x10ac4e880bf10aa 0x203466788e10036 0x20b416a8a411b6a 0x2dc15981b7115a)) (q (w 0x128c0258ab918c2 0x2ccc265883a804f 0x36d401380ff023e 0x10ac4e880bf1482) (w 0x9e456882d05aa 0x1b142b882831551 0x136c52c84451322 0x10ac3d8881d10a6)))) (q (q (q (w 0x2182025c8ad105a 0xd744e782731a42 0x3433b89330e76 0xbe417d86cb0d82) (w 0x1ec44298a59088a 0x6c07580bf01aa 0x20b45208db511c2 0xb5440689d1115a)) (q (w 0xa2c14681c0801b 0x514074808f0d27 0x23ca4c8c04500ce 0x1cec52cc0590512) (w 0x132c41d811f1322 0x1dec013800d098a 0x238400d80eb0096 0x20b442a89d1017e))) (q (q (w 0x36d455c880d115a 0x219442382d51482 0x9e0668e1a801b 0x604423404b9572) (w 0x2034006804b1b6a 0x125c342400d85aa 0x28141f4804b892a 0x104467684f7088a)) (q (w 0xa1c34e866d0d7e 0x5644bd862510ee 0x3ae17e842b018a 0x11145028b130095) (w 0x19b435f8ced09ee 0xacc0e049918856 0x26b43fc80a51ace 0x21dc32c815505c6))))) (q (q (q (q (w 0x95413781d11322 0x21541398283050e 0x1cec470801b199e 0x14406282fd06f6) (w 0x203471a80eb00be 0x343ad884710ca 0x20b4429881d0f62 0x264616a8db5115a)) (q (w 0x255c3fc84690095 0x275c2b383eb10c2 0x1ec440e88530b02 0x55427b86f7077e) (w 0x19d433b88771206 0xb8a4e8c35f0cda 0x33b453581551b22 0x1a8433b86290cb6))) (q (q (w 0x10344e882551322 0x6c17e842b018a 0x38d4075805f11c2 0x1d6c4238865101a) (w 0x214c40e87b1001a 0xb546da88ad105a 0x95405282e29323 0x29ac1af8155068a)) (q (w 0x19dc314865b19da 0x2bba052c2fd018a 0x111424a849709ae 0x29435086cb09ee) (w 0x10ac075805f1322 0x211c432880d1c6a 0x1ec440e88531b6a 0x22b441685b505aa)))) (q (q (q (w 0x2b8a052c00d0eb6 0x20ec344811b168a 0x135c265862d0ef6 0x125424b84c509b6) (w 0x214c36584f7088a 0x343ad85b5103a 0x22b4416842b014a 0x46453e873a81d7)) (q (w 0xd7c3fc877b0512 0x1d6c17e8a6b143e 0x203408cc0a5001a 0x144075867704ab) (w 0x20ec0cb8a4a81d7 0x196e26d84cb0ef6 0x3ae42380eb10c9 0x19dc028825510c9))) (q (q (w 0x242a075c0eb0d42 0x25da12ac3c7041a 0x9b45e88221032e 0x6c39d827300d6) (w 0x2f841ad8aa306be 0x1d6c40682fd014a 0x4946a44991801a 0x19d44818445014a)) (q (w 0x2644336895d0822 0x211c07588ad105a 0x20b421588469323 0x8ec263857293a3) (w 0x348c2228399078e 0x104c208858100fa 0x25744c286011206 0x19b4339867515b6)))))) (q (q (q (q (q (w 0x8ee17e8aa30512 0x6c33b806b0231 0x132c2228d870d96 0x211c11d873b10ca) (w 0x203417e89911076 0x343ad882d103a 0x3ac45680a513a2 0x20340c8884680d7)) (q (w 0x36006875b00d6 0xd7467582731441 0x2b6c0c6875a80d7 0x343f182f7061a) (w 0x333432840a58512 0xbcc5e181c30f96 0x343f18289014a 0x96a052cc910e76))) (q (q (w 0x70c0ea87cb199a 0x104a075c00d0fc6 0x20b466681199aa6 0x2614693853901d6) (w 0x19b4339889112ba 0x1cec1448c91105a 0x22b62f486628477 0x40c5e5887902ad)) (q (w 0x274608e81489323 0x257450fca9f02b1 0x258c4164a4190ee 0x20324b1c05100c2) (w 0x117c3524a4b84fe 0x1a96265886488bf 0x160253ec8471666 0x1afc37584f507e6)))) (q (q (q (w 0x27c0644aa38862 0x56412d8157002a 0x172407c85489553 0xe341bf847308ea) (w 0x15c030873b105a 0x2a8c43b88911552 0x16dc1b9851707ca 0x123c35586af0c16)) (q (w 0xc340678499091a 0x2074429885501aa 0x1f8c40681810926 0x3e64238799001a) (w 0x7040e1830b05e5 0xdce103821b04ae 0xbcc54b8c8f0b91 0x90c0ce808e8933))) (q (q (w 0x182e1988c9f0492 0x20ec3bd84cd095d 0x182c07f8129023a 0x12641858a270382) (w 0x94445182a506e6 0x1f8c02b873b108e 0x2d3448a8891001a 0x1234224885500a2)) (q (w 0x184416848f071a 0x2d345eb86ab8f32 0x20b4028825110aa 0x343f1879900c2) (w 0x289e53d88648d5f 0xfc10382570a3a 0x19f402283dd0862 0x11a43bd883b1276))))) (q (q (q (q (w 0x214c71588810cc2 0x17402887b1103a 0x18441680570e76 0x60405f815501fe) (w 0x2aa6423800d101a 0x15ac42e85210aa9 0xf412b88611bd2 0x33aa55cc207044e)) (q (w 0x203437b867714a6 0x16042b7886494a7 0x211c2188ab914a6 0x2bfc2448e4294a7) (w 0x1dec41d83dd0d8e 0x1a142ea8c95021a 0x2aa43fc8a531276 0x1abc05f815501fe))) (q (q (w 0x215443b8891132a 0x6043d8881d10a6 0x1443ad8847101a 0x20b402b873b00ba) (w 0x2192357c79900c2 0x33ac3428301140a 0x214c3368aa3118a 0x211c40687b1103a)) (q (w 0x33c4218898694a7 0xd7c36a893b0ce6 0x30406180d90baa 0x2244357815904b6) (w 0x3e43ad8a5310ee 0x124c3d8881d10a6 0x211c3cc880d0302 0x261e030841281f3)))) (q (q (q (w 0x2aa621184c909e9 0x323a55cc43900fd 0x2b3e177848d0592 0x261455185ff0b01) (w 0x189443b82ff0602 0x6040ac897b11e6 0x2b3e56785c88bff 0x1afc03f80dd09ed)) (q (w 0x21dc144837b0c02 0x1cec6f6882d0c4a 0x144033807502b2 0x2c6a06ec80d108e) (w 0x22821bdcb130a3e 0x13d41bd804b1682 0x21dc4e6869d0d7e 0x10ac24a86210c4a))) (q (q (w 0x147e28d8a5686f7 0x265434f86eb081e 0x15ac1e185570dc6 0x55402f84690d0a) (w 0x125c215837b02b2 0x4cc41d437b892a 0x21cc2108865175a 0x21541bd882d1966)) (q (w 0x211c3d8881d10a6 0xe4103885d101a 0x20ea1bdc2b3007a 0x108452a810f175a) (w 0xe442a8cb310e6 0x85c607837b007a 0x8843fc822510c2 0x37460181cf04da))))))) (q (q (q (q (q (q (w 0x33c3ad88471c6a 0x350c05f80d10f32 0x21921e1c00d0fc6 0xa8418d88a1867a) (w 0x56402f80070caa 0x1b2c08586290bd6 0x20b4215889314aa 0x303c159837b0786)) (q (w 0x89410b87f910c2 0x73c13682070442 0x3743d8881d1806 0x1d6c423880d1c6a) (w 0x350c0688799019e 0xa8605f800d0fc6 0x273a1bdc3f50881 0x52c38883c3898a))) (q (q (w 0x26418d877b1136 0x81c0178039067a 0x3984136886510c2 0x1fe415882c5058e) (w 0x211c3d8881d10a6 0xbbc14b8501101a 0x343f18d430542 0x3a443bd46559302)) (q (w 0x12fc4308c9f098a 0x215472f886517d2 0x140400687e3101a 0x344c74588649303) (w 0x26043fc8cc11076 0x1cec6f6882d0512 0x19c03a8033006e 0x21742808655006a)))) (q (q (q (w 0xa8417981cf1a86 0x20340c0800d0fc6 0x259c6024655908e 0x1dc4f289349303) (w 0x397c0928bee93cb 0xa8432a879913ca 0xa8600687e31a86 0x276c3bd84211c91)) (q (w 0x49441d8e5f022e 0x98c62b88d90ff2 0x203442382f31786 0x344139800d0fc6) (w 0x98e150800d0fc6 0x25cc32ac03d13b1 0x279603a800d0fc6 0x121c570c3710b91))) (q (q (w 0x2adc158841f0592 0xbb41388221007a 0x21c14a4aef80ea 0x21e01f841b048a) (w 0xccc0d388c90ff1 0x21c1ee883b10ca 0x98c3cc818104e6 0x73c03a8847101a)) (q (w 0xa8412f800d0fc6 0x20ec262896e810f 0x10842448a7d1666 0x3fc01d89db083e) (w 0x279457782eb010e 0x60400687e300ea 0x211c40682630f32 0x10ac5134087817e))))) (q (q (q (q (w 0x1fe428188f10a72 0x3744b98221044a 0x1e640c082a104e6 0x1d6c4168847101a) (w 0x98c05f8087019e 0x1fe206ec00d0fc6 0x1bdc283867716b6 0x10ac4eb81a78592)) (q (w 0x2dcc43285af10c2 0x2d541bb85c91cc2 0x1f8c24383930912 0x6041508273001a) (w 0x20b4423880d0f32 0x3742808263010e 0x275c5b981a6848b 0x21944308473191e))) (q (q (w 0x1f8c2e48e610916 0x6041508273001a 0x1404131880d0f32 0x211c215824501ba) (w 0x375a0d3c087105a 0x17842fa82458136 0x17c11c853b0366 0x16042c182b90602)) (q (w 0xd741af81590f7e 0x19dc3148615130a 0x295444986cb0d8a 0x1fe2164c42b0302) (w 0x3fc3bd8609144e 0x303c1ae81550262 0x1bdc14586770c52 0x1642c18d7f0e76)))) (q (q (q (w 0x69c2ff853903fa 0xb242498495092e 0x1ec440e88530856 0x1e640c082a104e6) (w 0x1d6c4168847101a 0x98c05f8087019e 0x37442e800d0fc6 0x273c08f8d84810f)) (q (w 0x1dec499883b008a 0xcf404c866f1192 0x3984432886116b6 0xb1416382950ff2) (w 0x207442981bb054a 0x60415082730f62 0x211c40682630f32 0x2f0c28082f3039e))) (q (q (w 0x1f8c04382ef052e 0x124c56740dd801a 0x240c2c184f70a72 0x69e3398675130a) (w 0x353c43283490ef5 0xd7412182ef0562 0xa2c39d8439034e 0xbcc0e780dd181e)) (q (w 0x9cc00687e3010e 0x98c3cc81810542 0x178a043c80d108e 0x85c60740dd8182) (w 0x343f1830b060e 0xa2c56941a7810e 0x348c222873b105a 0x159c6ba42638996)))))) (q (q (q (q (q (w 0xa2421c85811d16 0x98c41d892f0e76 0x19cc33a89851206 0x303c17b87f914d6) (w 0x1d6c0c8830b060e 0x211c00687e3061a 0x69c4328087101a 0xb260908c9e8543)) (q (w 0x20b4385806f0e75 0x1114210843910c2 0xd2426d84f5139e 0x98c41d82c90ef6) (w 0x19bc33a89331206 0x21940d382a1041e 0xc34607875b0322 0x21c17b83070616))) (q (q (w 0x1f8c406884710aa 0x7e455b4087801a 0x1e6471a897a834f 0x1f8c05f80d1019e) (w 0x98e4068847001a 0x15c150cd3302b1 0x193452582588a0f 0x21c3e581590c4a)) (q (w 0x160a2d7c207017e 0x1afc37a86af0a76 0x21c3e58a4b1206 0x13dc24b80f88bff) (w 0x292c22e85ff8bfe 0x108421e848706fe 0x1d6c6598873083e 0x215442e80cf007a)))) (q (q (q (w 0x1cec423800d0fc6 0x1f2c030882d00ae 0x20b432a8799010e 0x1e6401a85af00c2) (w 0x1f8c06880870f96 0x32c3ad45af801a 0x1f8c0c081910f32 0x18264068847001a)) (q (w 0x3443cc45af8b5e 0x28ba357c00d0fc6 0x95a385cd6d0856 0x2b7c53e496f83c6) (w 0x27641ee883b0c66 0x2fc3d8881d0a2e 0x174028800d0c12 0x1f2c3578061105a))) (q (q (w 0x2d9c2ff4633810e 0x292c22e863310ba 0x108421f843d06fe 0x53c304884710aa) (w 0x343f180cf0eb6 0x21c3e58061105a 0x125407c445d8d5e 0x21c3e58847092e)) (q (w 0xc64080866681f3 0x275c15c8ce7045a 0x26141af835d04ae 0x147429e8677125a) (w 0x295445886cb0d8a 0x914652410189ee 0x1fe2122c05d0bea 0x9140d983390662))))) (q (q (q (q (w 0xae4180833501fe 0x18541af835d02aa 0x207442986770c52 0x21c3e5880d0f62) (w 0x1ec2d78609017e 0x1f8c067875b01f2 0xc66357814f001a 0x8242b68d4b0aa9)) (q (w 0x17fe68788648b5f 0x19ea319c81d10a6 0x382235c46b0136 0x35aa299c8c50a66) (w 0x18cc235853305fe 0x20343d8881d10a6 0x1b2c279805d017e 0x1f2c52580f90632))) (q (q (w 0x1f8c067875b010e 0x211c357814f001a 0x2bc06f446b8c12 0x17d46528683003a) (w 0xd7c17f83010366 0x188c43b86130cda 0x1bdc2d7846b02aa 0x10cc21883190dca)) (q (w 0x214c52580f90202 0x203442387b1103a 0x1ec0a78609017e 0x218402e80cf0eb6) (w 0x343f1845d0b52 0x21c3e58061105a 0x11744b1885d0d5e 0xc6635780870f96)))) (q (q (q (w 0x34e222eca4b01f1 0xafc13a446b892a 0x134c43242bf81c2 0x56443b86bf09e6) (w 0x211c35780bf0632 0x8b415045338c12 0xc0413a81b311e6 0xafc1ad427585fe)) (q (w 0x1ec4429827504c6 0x1d6c04387cb101a 0x184c00687e3019e 0x56443b866d0c46) (w 0x1abc30480bf0632 0x98c219868284c7 0x13dc27983ed0a66 0x1afc423881d10a6))) (q (q (w 0x2fc18c815910ee 0x1d6c22e86af0c12 0x53c00687e3019e 0x98e04387cb0d5e) (w 0x13dc27984350bfd 0x2074067875b01f2 0x53c423800d0fc6 0x23bc0f182b90366)) (q (w 0x141c11687b119f6 0x214c4068d5904fa 0x15c0ac88770d7e 0x21c3e582630e76) (w 0x98e3578609017e 0x2eea004c00903d9 0x96404f801503c6 0x24b40ac815704b6))))))))) (q (q (q (q (q (q (q (q (w 0xc0a0f6c2b90c52 0x17bc2ea865d0182 0x1ec440e88530bbe 0x1c1c12b4275801a) (w 0x1f2c00687e3045a 0x45215fc263010e 0x18643428d89098e 0x178a08ac0070bc6)) (q (w 0x55c12d809f002a 0x18443b88911ada 0xd740f686a08607 0xe04336898706be) (w 0x2074429848f1482 0x124c131880d0f62 0x1e6404387cb00c2 0x1f8c0398c568633))) (q (q (w 0x2d6c4354435801a 0x1fe4373836f041a 0x32d43038b1d1a32 0xbdc15c81ef0472) (w 0x19dc496835f06ba 0x13a43e38a4d0d96 0x1f8c3d8885310aa 0x98c4068847001a)) (q (w 0x145c04387cb1496 0x11762498df686df 0x202299c26306de 0x81c1d2824f0082) (w 0x7bc19a8d191342 0x26141af835d0572 0x159c33b892d0c0a 0x1f1c52686cb0d8a)))) (q (q (q (w 0x206114843909d2 0x1ec4429853308ba 0x292c1318847001a 0xa4439d85170f96) (w 0x2682127c087101a 0xe840f788910dd6 0x1ec417980a501d6 0x145c131800d0fc6)) (q (w 0xd741af82b905ee 0x1cec21c824f0476 0x21c3e58a4b108e 0x2041b740a5901a) (w 0x214c39d8291014a 0x2034423800d0f62 0x145c04387cb1496 0x8e42db85de8103))) (q (q (w 0xd742c082b903de 0x1b1433b898506be 0x214c45884f70d96 0x2034423800d0f62) (w 0x29604387cb1496 0x2d32075c1ef1639 0x70c11dc25b00a2 0x98c42a82f705e6)) (q (w 0x20b404387cb1496 0x211c28b80a50856 0x20ea127c00d0fc6 0xdbe42387cd0d4a) (w 0x98c42a81e70475 0x294215882d1496 0x211c04387cb0a2e 0x2c741a288648477))))) (q (q (q (q (w 0x29421987b10476 0x1176423880d0a2e 0x1b52299c5cb10c9 0x11742a0822d0c6e) (w 0x13cc299857f0476 0x93c46286751206 0x1f2c525880d001a 0x145c0528433010e)) (q (w 0x1441b7423b908e 0xbdc17981c304b6 0x19dc481835f09e6 0x203411d86f70dea) (w 0x21c3e58a4b04c6 0x294215882d0842 0x343f188470a2e 0x7bc1148b1c8477))) (q (q (w 0xbdc15c857f196a 0x1bac279835f0a66 0x193c44889030cda 0x1f8c3d888550476) (w 0x292c131880d001a 0x29421980870f96 0x34620f7c8470a2e 0x22843fc423b92de)) (q (w 0x20ea0f7c80d03de 0x131443284cb165e 0x10ac41681ef13fa 0x203442380a50842) (w 0x145c04387cb1496 0x7be6fb882c814b 0x25746bc83eb15c5 0x12542358a5309b2)))) (q (q (q (w 0x6643bd875b092e 0x18bc3458e1b032e 0x98c406881d10a6 0x292c18c80810a2e) (w 0x10ac05280870f96 0x124c0f7800d108e 0x2f5a040c263014a 0x123424c88a3054a)) (q (w 0x3e421a8bd6814b 0xe34052830d0eb6 0x343f18493091e 0x21c3e58a4b04c6) (w 0x3fc30541ef8102 0x1aac034837302ae 0x21545eb84350f32 0xc2c60783b91496))) (q (q (w 0x19b44488877060e 0x19d448184e90e76 0xe3405282f7118a 0x1f8c1318081091e) (w 0x203404387cb001a 0x253a127c84703de 0x23343e380570a3a 0xd7c0f6835c8633)) (q (w 0x17a40aa41ed8cee 0x177c13a864f0cc2 0x214c106833904ae 0x292c40687b1103a) (w 0x5521b7c0870f96 0x9d42198245848a 0x1bac2d784f70366 0x273430985e91206)))))) (q (q (q (q (q (w 0x1924325864f1122 0xc643d8881d10a6 0x292c040885d03de 0x21c3e5805d108e) (w 0xdce406830105fe 0x13cc0988d110ccd 0x185443b86cb02aa 0x7405780df0c22)) (q (w 0x17d408084330d0a 0x339c2f281b304ea 0x70c1b78373057e 0xbdc17f830105e6) (w 0x2074429835f06ba 0x203400687e30f62 0x218402e83e504c6 0x1d6c18c873b05ca))) (q (q (w 0x1f2c525885d03de 0x93c5b38847010e 0x2be040805110aa 0xc040d982750489) (w 0x1ec440e885305fe 0x21740f78319101a 0x1744238a4b0102 0x39206fc0870f96)) (q (w 0x17cc342801d0162 0x32942ec85e30366 0x26c0aa401d80ba 0x15fa04dc0c101c2) (w 0x7141c485250a9a 0x176400e86890a7a 0x13dc21980df0136 0x184c4c289030b5e)))) (q (q (q (w 0x21dc44886d3132a 0x19b433886730cea 0x1cec1728861015e 0x2074429831900ba) (w 0x1f2c52588470f62 0x7bc205885d010e 0x93c5b383e50eb6 0x76028808110aa)) (q (w 0x1dec26681251075 0x13cc274873b032e 0x2f5a04dc1ef108e 0x1e6446c816902be) (w 0x343f18051003a 0x76040808704c6 0x2be33b892d1b19 0x1b446c809b02d1))) (q (q (w 0x2bc36584e90e76 0x1f2c1318a4b003a 0x343f1880d010e 0x15fa04dc84703de) (w 0xd7429980b18a3a 0x21dc326866d04b6 0x292c40681570c4a 0x20442e80870f96)) (q (w 0x23bc061827481bf 0xbfc18082f30386 0x16bc3ad835f05ee 0xb94430885d0dca) (w 0x1cec42a824f16ce 0x26c3cc808109d2 0x1bdc42381ef0d96 0x1f2c1318a4b015e))))) (q (q (q (q (w 0x343f1880d010e 0x30408a40e1803a 0x22440ac88d30186 0x37c070866d10ee) (w 0x207442982e510c2 0x2d9c1f2875b0f62 0x13cc37b8855049e 0x13a439d84f70866)) (q (w 0x292c00e80af0d96 0x203404387cb04c6 0x211c0f7800d0fc6 0x1cec034809b0f32) (w 0x7405786cb09d2 0x2034423800d0fc6 0x21c3e58a4b04c6 0xe34052401d83de))) (q (q (w 0x74251830d091e 0x98c043800d0fc6 0x2a5c179401d8102 0x26e2478acf075a) (w 0x15ca052c4a3061a 0x1e642a784950cb6 0x2a3427b8051199a 0x266c12b886f130e)) (q (w 0x22444ae89851206 0x19d429d851d0452 0x2b6c607866d0ce6 0xc1c18588c51b0e) (w 0x123c1c0809b05ee 0x1f2c525880d103a 0x74416842b10ba 0x204052875b108e)))) (q (q (q (w 0x343f1808704c6 0x7b436584f68137 0x214c3cc80f900c2 0x292c40687b1103a) (w 0x74416842b0f96 0x204052875b108e 0x343f1808704c6 0x65c0af89768103)) (q (w 0x14466688d902d2 0x1b2c33b80af06ba 0x20404d849309ee 0x292c00e882d0856) (w 0x2034423800d0fc6 0x3613180870f96 0x1d6c3bd81610e75 0x6440c581930f32))) (q (q (w 0x2034131800d0302 0x21c407e400d908e 0x48c5bc401d828a 0x21e0348b768103) (w 0x26e02281170289 0xd6a052c223138d 0x10ac4aa40df85fa 0x3961a48cea81c3)) (q (w 0x282207cc27f13f9 0x21d2080c3b10756 0x132c25641158502 0x57e34c84128263) (w 0xf0a0b0ce5b154d 0x75429b41ef866a 0x91604684468453 0x272a127cbab04d9))))))) (q (q (q (q (q (q (w 0x92404b42638d86 0x1acc25942758486 0x2114686878e857f 0x3fc25743198e66) (w 0xdce1df837086df 0x276c6598075007d 0x3fc49a438987ba 0x8e4117831e8757)) (q (w 0x10444b38a768773 0x43c15f88ce8787 0x117648e831e886b 0x11ae70387bd0fd9) (w 0x3b5224cc4c509e9 0x9fc56d44d982f2 0x83e111820e8a67 0x2ad229bc2890b01))) (q (q (w 0x8646b2454d89a2 0x17be1ed84c28b5f 0x4e22fac4cb09e5 0x22240ab4139878e) (w 0xd7c16c82568bff 0x191a303c677125a 0x6ec147460980c2 0x3fc31c428f836e)) (q (w 0xd7416d833502aa 0x182e33b862906be 0x462308c87702ad 0x2e6c13881fd00a2) (w 0x132c222411983a2 0x185621c84f48c27 0x13da30cc00b1571 0xa24702462f8856)))) (q (q (q (w 0x18de036841c8c67 0x96c12e8e25135d 0xf0e02c83c28c73 0x191e21484250d09) (w 0x1b12325c03d083d 0x196e03e84f70c02 0xa5232ec1f91805 0x199e601827100ce)) (q (w 0x21ec1ad46718442 0x1a266e588028cf7 0x32ba345c27f04ad 0x24b4314825902b2) (w 0x1aae1d884468d4b 0x12ca357c5b10019 0x179c54646b38892 0xf7c11285648d87))) (q (q (w 0x10e46b981568dab 0xf6c69b46e780ae 0x1cee3368cea8e0f 0x242a361c6c319d5) (w 0xbf4600475b840e 0x1ec61138c148f33 0x23ba3dec0610829 0x5f44d147cb80ae)) (q (w 0x2124602882e8f9b 0x12fc4dd84c28fc7 0xa2443f8a768ff3 0x20760be8a58901b) (w 0x37d44048a590e6d 0x1abc3ca482d8d5e 0xaac59e8335105a 0x235403a8033017e))))) (q (q (q (q (w 0x15ea416c07100ce 0x17242b08ca706f2 0x34042a28503090e 0xaac0da882d189e) (w 0x20b601b822105ce 0x2cf460182430ce1 0x19c6019882d05d6 0x1a22416cbf30e45)) (q (w 0x38d43a8878f02f2 0xd744888d568d13 0x211e13f89d69077 0x317a416c82d0f15) (w 0x3974653485387ea 0x388c73d48559ac6 0x11cc22d485d9006 0x2196067816e90c3))) (q (q (w 0x20dc3ca8a2b0eed 0x1b1a435c6af1bf2 0x1abc4214875890a 0x1ffc15b88f290f7) (w 0x3943ff48898f16 0x203a450c76d105e 0xbc19848cd84fe 0x1e54030886a926b)) (q (w 0x1e3c2cb878690d7 0x1cec40145978f16 0x25566b6870b10ee 0x1db44118a0f1041) (w 0x312c2cb496392aa 0x22646fa45978f1e 0x25de675880892df 0x35b443b86af0cda)))) (q (q (q (w 0x208c265896e9343 0x165c4d0882f1042 0x24cc2e88e2892df 0x1054350869b0c52) (w 0x9d46778bf11112 0x2634014819d077e 0x14c41c08503019e 0x2ea40da8a830a6a)) (q (w 0xbac05f82ab1316 0x35b43c34029866a 0x9d633b862906ba 0x1ef24d0cc4b0f1d) (w 0x20ea4b3cd6d12ce 0x1e6c3c689a384fe 0x20824d7c78f0f0e 0x20bc41187ff1346))) (q (q (w 0x140c30f89669347 0x2a0c24587130702 0x327c2bd89af1346 0xcd41928029069e) (w 0x14542d180d1017e 0xddc22085b90b76 0x323c6538379143a 0xa61558d63054a)) (q (w 0x140c4c38c4918f5 0x6742988381144a 0x1a740678a830916 0x187e05f81550c4a) (w 0x1d7c3cd8349135d 0xadc4d149af8f0e 0x4744d7861f0ffe 0x187e07f8033005a)))))) (q (q (q (q (q (w 0x287430f80290661 0xddc1bc84411ac6 0x16e41528c8f194e 0xbac06885a30b76) (w 0x1c4c54140298556 0x89c10d85030382 0xddc2dd85150052 0xaac1528c8f194e)) (q (w 0x235408e8ac48053 0x9c230fc16d1312 0x19c617582210ce2 0x172429c854512dd) (w 0xdf41bc8c9f16ce 0xdf61988335017e 0x14444b78545193d 0x25be19883350a72))) (q (q (w 0x81460d89551985 0x2ec0a28083010a 0x25bc2e48493019e 0x6c05f84bf06fa) (w 0xcc41a7833500f2 0x1e3c07c87868107 0x2144aa8df4810b 0x124c243853501f3)) (q (w 0xcd405f896f0b92 0x36a464f437d8662 0x137c24285c90a22 0x13141be84e10d8e) (w 0xcc01b801b0106 0x67451b40838056 0x1fe41ba83fd019e 0x111442e437d89ce)))) (q (q (q (w 0x24cc4c286bf1bba 0x564310862510ee 0x258c042485d8b2e 0x217429c85c90926) (w 0x26341be84bf1316 0x20c5d58ba9036a 0x2fc15282ab0052 0x14400d82eb05ce)) (q (w 0x19c403c802b006e 0xcc198833501a2 0x3b465385c880f3 0x1722041c2e70172) (w 0x20c05d847f0936 0x2bea041c2e7054a 0x1a22042c44106f2 0x1e60688079019e))) (q (q (w 0x50442087b7007d 0x3b64c48e350c3e 0x20bc41184cb1041 0x131425e89a112aa) (w 0xcc419a80ed01f2 0x21ac6fa40ed8926 0x2fd440141418d5e 0x3e40a0884906fb)) (q (w 0x4744df898b1312 0x126c05d80ed0252 0x2fc0678485093e 0x2102076c5010926) (w 0x14d407640f98312 0x187a076c01b090e 0x358c653802908fe 0xa606886710036))))) (q (q (q (q (w 0x11410181fd011d 0x262446a811d193e 0x311a0a0c51102da 0x2bfc5a583d7134a) (w 0x6c64f896f0a8e 0x31ea0c4c1410a22 0x1a84208847f9aba 0x33bc5f8888904ea)) (q (w 0xdee1d9837a84eb 0x25404980ef0339 0xfc1df827506f6 0x6245d58ba90492) (w 0x2fc1558331066a 0x1e40a086710036 0x10842c140ef81a2 0x626047809104e6))) (q (q (w 0x33bc2228c7b0b05 0x33c1dd819d0312 0x261433686bf1142 0x165c0aa862510ee) (w 0x4a4016811d1316 0x14e40a080ef01fe 0x344338801b017e 0x3b42e440ef80f2)) (q (w 0xa94155807901de 0x19c406882eb05ce 0xa8460d40798052 0x33bc5f88025040a) (w 0x3b600d88d50522 0x1e1c3cd89a11ce1 0x21ea077c78b0f1e 0x3be0778df50e16)))) (q (q (q (w 0x3bc0b68cf91311 0x127c24d80bb01da 0x14c42498875019e 0x140c00d80bf0b92) (w 0x5b404788d481db 0x24c5d6808481df 0xe4c01e802f006a 0xa8437b882c810b)) (q (w 0x2146778bf10d4a 0x151410181fd01de 0x14442e081c10a8e 0xbc01e80ed0a72) (w 0xc8c194821b044e 0xa403c8207006a 0xa9415586710036 0x34417582e7017e))) (q (q (w 0x13d413f8ca28053 0x37e4421880910be 0x26c442140798d5e 0x151403c86af11ae) (w 0x2ebc0e0841f0842 0x86c113803d1966 0xa9415580350652 0x1444338801b0052)) (q (w 0x140c5e78078810b 0x626370884481db 0x2022101c8491006 0x1cac6f986af0722) (w 0x9d621084390dc2 0x1ce46f983911bf1 0x1abc1c8885e86f7 0xdec13a873d1be6)))))))) (q (q (q (w 0xcc419a82030872 0xdee076842113b6 0xeee3578bcf10bd 0x165e094811d1315) (w 0x15fc5e785691bf1 0x9fc6758673130a 0xf7464d46a58a06 0x1a942628e671002)) (q (w 0x1a94401482d8996 0x165c1988335105a 0x6c281837b0776 0x92c198437b8a72) (w 0x151420f81c10066 0x15846fe85010a4e 0x1444042837b07be 0xa417582a50556))) (q (q (w 0x2f9428040858ce2 0xbac15583df1bfa 0x111a1bdc0850052 0x106c01f804d008a) (w 0x2c7c01246a590e6 0x1a41488205019e 0x3b2012cc9f0d4a 0xfc03486af113a)) (q (w 0x2ea44c582490406 0x6c01482e7004a 0xdec28185310ce2 0xcd417580850556) (w 0x25864a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,31738066279019207557824551),(3,1805979736741134342),(4,2028404385679464301660220191555593),(5,1188999232510689289),(6,1982578),(12,127242025229758921382625287),(13,1425454),(14,37887237359087562859652910133361606792),(15,12765628834750780792858),(18,37887419945348602958087884723402760224),(19,10738720921),(20,927844339857907863),(37,123314123386405014953541657),(42,133605495619790),(49,193138595101796551330933891078),(53,11806956639297712128032),(60,73148646198790058339065888),(64,129205167079583),(65,70124597444189208142078101),(66,8597025012096297000992),(67,7674777867757506666632),(76,2535548817783202240660741470543901),(77,8117288055794293702801),(78,12215115830),(82,1058448728514699406),(83,1932097572630552608),(85,127242468005662085500534803),(87,1072111387911702669827462397966),(88,1657384043412848679),(89,927841585306673206),(90,13577366647034503503951),(109,10671595665),(110,123615100178952994213257222),(111,11806208974138932199449),(112,3579064710502268796942),(113,133055538471123),(114,11806479192864816627741),(117,31738066224965565326655522),(118,599233708812271203494698278944),(119,6493965560761608634401),(122,65289816399338940839149704),(124,15369224225),(128,1058466323519627465),(131,1026924631440031901),(136,19647110748206211541377038),(137,85771571437601),(138,1360112928807968785),(140,100953829121806994521063503),(152,12765709902292852555850),(153,309514329630138465305336471574),(154,16617317549041412627748213487919570978),(155,8486497689285307252936),(156,32342344757422828875407377),(158,927828394321231905),(159,126456320933946),(160,70426828899087917700464673),(168,309514329630174497402702397472),(175,1661872248266997774),(176,37782879907591732116840477),(183,86871888822305),(196,579393720859610154870606520352),(211,8929061901823307538601),(212,194621209362531),(217,14905419600110310195234),(228,255045873673483133110347685906),(229,10846928735012546469894),(230,10847144912192706764806),(240,32342344752912630836101149),(246,71946493676246668789299004826024402958),(247,1711489367120257131),(251,1040418382992457758),(253,62870562861605474578579596),(256,1040455771153162409),(263,96722736381154319414001696),(264,1342130966160048171),(265,1342130966965354539),(276,1040455772025577647),(280,18943669410329915909079727572120764447),(281,100062068129825),(285,411078048925822023393198867443441444667426),(288,1067478468093370536),(290,941364485729689761),(294,1941645),(295,6973675500414187045006),(298,264946674421302480245042307086),(305,13023964324822814253135),(309,792729752825872427),(314,40213345640799013217220406709320015904),(316,1058459725644292241),(327,12148154542),(329,950373334385942679),(334,11585073225236054728730),(336,14508844018487257410486286),(337,11289920815357093109778),(343,8929070911221921120426),(347,927827290380312637),(349,61057653792546199668441134),(351,1292583126337929242),(352,63140865383266934065693321275441217602),(356,68916852234211894783967389),(370,1058459725644046478),(385,8377647825138995449960361045000223),(386,133602945179801),(388,7969817691493806317713),(395,1094503916765667511),(396,4746475079831776750219332352860192),(405,842270998262923325),(426,898782251401089168259009749053),(428,15369740506),(439,1558330689396105298),(440,1049465170907709608),(441,1049465170907430987),(445,8670811988391135207456),(446,85770296361021),(450,747778050270980239340666740778),(452,986402681496395916),(453,1468229558448218118),(461,133604757168309),(467,8966176069101918019757),(469,932341340804661275),(474,53198934889711963091353740),(475,133606300934298),(476,1414190210337841178),(477,1089995368530493564),(481,24181431311140196295327761),(484,896368328807712184897381187660),(485,57491484122094753617131021208209915930),(486,1486246157188956235),(504,12765583798204147130397),(508,129207784546474),(538,27506087995559712257204238),(545,14027440272),(546,1585320401323024416),(549,1058459723429658766),(552,127008962429102),(558,1292566082363932698),(559,34458075608697675058839570),(560,86441110935733452277014553),(561,1059731987518848873124778450970),(563,1032515439619671655611281924127),(564,123615100291544634567647238),(565,86446239720617418101612566),(566,86742825904327642453377050),(571,15771983918),(572,1094503917571219669),(574,56826155070416369027842188),(575,13825605713),(576,9003002016999626956948),(588,1585388571379499040),(597,73450729886136926427529384),(600,710651029405472784137509625887),(602,995415928669298886),(605,990912328639266987),(608,986403780672307293),(620,2398346975798534291481),(622,2515266406971510306941989988876316),(627,14832844956),(628,1585320401054203921),(631,37782879880570134352855066),(637,282280554095039643588122443794),(639,15705358563),(640,16242229475),(641,16242262243),(643,14508844018487257410486289),(655,13577290083641345040455),(657,109412398843077560908603439),(665,3837283091039662759968),(667,1657384041869484049),(671,1661881594988331040),(672,1621353597059530792),(676,128108541313192),(678,1032515441575152628214060523546),(685,1058460275534569670),(689,11677474865),(697,307042076882487431396084695084),(698,1058458625931321514),(699,1067481765285863566),(700,15906717868),(701,15906472108),(715,12550627421),(724,129206576603281),(727,1058442131310518414),(731,213862662848566),(735,113260167282721),(746,1751936541212688390),(747,13356496664934795034666),(748,1769950939722170374),(749,30226429389155004641198104),(750,100065222647824),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(755,3023169),(756,3514655),(757,3547451),(758,37782916774058281973399612),(759,1058466323049865370),(762,12987070831177367224352),(763,3350793),(765,2957581),(766,3350797),(767,19647110820264355939172366),(768,3481873),(769,3514641),(770,3547409),(771,130868618297737561342558240),(772,23878683261842879380979743),(773,589409439432289817642180869007072496451615),(774,14462490561363849658374),(776,1860004240370647054),(777,12987070831177367150624),(778,1585320401322639377),(779,57491443542417847953778846112267059206),(780,45199106653009771711634650008819736590),(781,37781330205429361757511722),(782,114859759342597481028821024),(783,990894732963119137),(787,247605237042488134778759692312),(788,3547423),(789,8634058124475004092475),(790,14499591248083033849922),(791,1585320401054588960),(792,215511930290230),(793,13577366647034033479697),(794,129206509232294),(795,936862535235395729),(796,91282533294879697443012622),(798,3186987),(799,3219755),(800,133606435250377),(802,1441204661343617056),(803,15052993570294656000066),(805,113812742430862),(806,3481903),(808,3837283081693209870350),(809,2170465435547780508135207559380998),(810,127007485943950),(812,3383607),(813,240186966941090537341242687500),(814,101716571005094),(815,2842945),(816,117570471193471488694116358),(817,1059731987518848873676346228762),(818,3121467),(819,788224504199708838),(820,3350845),(821,133056746512539),(824,842273747646144663),(827,3547457),(828,3187015),(829,19647258430245742634549270),(830,224308023312438),(831,14647165200672710262850),(832,3219811),(833,14942313105852063088706),(834,15052993570294320398402),(835,3219787),(836,10604445729),(837,1360122824748253222),(838,30830265051111517839310854),(839,3579064710499651502097),(840,3187019),(841,1026919682966675601),(844,3023183),(846,3481935),(847,3514703),(850,7637861867109508923534),(851,240188176272882659873069162527),(852,856720401243413320762238025787),(853,119311039037584),(854,8117414155484147163281),(855,1982567),(856,4612122915974116999197),(857,1558361475654434842),(859,3514715),(861,120960977551517),(862,264946977058590268120166260767),(865,32644576153765396087169056),(867,120410617757883),(868,11585118278274758623261),(870,102266997989527),(872,4685689757393953241241532473016346),(873,3383655),(874,129207784562863),(878,96768432914478),(879,2973999),(880,37782879880555839426519072),(883,267424366707866911988567457809),(884,37783211994004011390222362),(888,3481963),(889,11806208973589243494429),(892,1026942225304133832),(893,35365286459720864111280180),(894,113811735699610),(895,109411771653769707727052827),(896,3984857043629607616544),(897,1562766664964194318),(898,113811198918825),(899,1058471271926030543),(900,133605831188693),(901,29319698108421941600968726),(902,24181431311140196295327758),(903,23879015370781403396653070),(905,127008761110697),(906,824256049930616982),(910,8486340029207381065789),(914,1589806406348177440),(922,810742502202146832),(925,1855518784631463968),(930,111611168940177),(941,51684530623402246461054990),(945,100067437764751),(960,134704335896755),(972,19647073926776208520060942),(974,113812742340767),(983,571966081029748775686446374972),(984,129205234262175),(987,1026942225639629000),(990,12322780866295170981919),(991,10551893412126692392977),(992,1067478470241165512),(993,16309305557),(994,194070782279728),(995,3837359664877107675153),(996,13960339657),(997,14508844000472858901004305),(998,10551830369978246414353),(1009,1504315533561511950),(1020,986400482137440410),(1030,23878683284352080351019025),(1038,2914878330609317625873),(1053,309520072249192106574746091552),(1059,13577366647032892629039),(1065,129206643695786),(1066,606647445663264762987791204492),(1072,134706416533715),(1074,824245603697614881),(1075,133605361385670),(1076,95667176079409),(1078,11678122033),(1079,1504255607157899334),(1080,125359158403281),(1081,113813011112078),(1083,3383583),(1084,2629919),(1085,16242229344),(1086,15839617250),(1087,1292568831210160160),(1088,10551947470165694996502),(1089,103916332564659),(1090,932357836364963985),(1091,1026942225236975816),(1093,837722313356206107),(1094,128108541386920),(1095,125358889861273),(1096,3383599),(1097,12986944725439260139551),(1098,8486484160886587252763),(1099,2892063),(1100,29319845682374531277381654),(1101,3383611),(1102,1035907085978312785),(1103,711647912471961630),(1105,1035928531555958934),(1106,19647258394225192691089440),(1107,1058466873409683663),(1108,71032804604059206840533146),(1109,133605428519114),(1110,710632896440371636154793197594),(1111,8412692695292820635790),(1112,3837359664879322398752),(1113,1058448728581857422),(1114,127007553347782),(1115,1026937277300465809),(1116,584376615431939793531317059724),(1117,111526358554691710335696904),(1118,1058448728514674830),(1119,1094477526137757846),(1120,37782879826509344557883406),(1121,1094478076094898346),(1122,1441187618644942880),(1123,2482463),(1124,3732416480631746550397719739105311),(1125,6368958896100940945220405467365416),(1126,8321900591),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1129,11142315338119512449038),(1130,10604380193),(1132,100615985512590),(1133,11806479192865622130736),(1134,13893181590),(1135,129758144102575),(1136,2914878327861612380191),(1137,102266998014131),(1138,19647258443765338347929626),(1139,1445688469694595114),(1140,309514328670813196232205615135),(1141,7490080713748104462364),(1142,2398328957002448109582),(1143,14508844000472858901004302),(1144,1044962122311065775),(1145,19647258394216945615552526),(1146,8966135536155247419546),(1147,3121505),(1148,87971601793177),(1149,87971601784974),(1150,3984965147614729855008),(1151,37781330205425513064038426),(1152,1094478076094898330),(1153,3514721),(1154,2892097),(1155,1445708812874547232),(1156,29319845686888028321480733),(1157,24181431311148993462222862),(1158,31738103154494604124217358),(1159,1292586425543950368),(1160,3121473),(1161,1589806406616612896),(1162,3383643),(1163,2892123),(1164,2842939),(1165,3416379),(1166,2580767),(1167,86322065391674),(1168,87421711761561),(1169,981897974974726225),(1170,127007553347786),(1171,423402998674928286149736914961),(1172,3023135),(1173,126456253759655),(1174,3547439),(1175,11745468561),(1176,1040432131183337622),(1177,3416445),(1178,103366643630221),(1179,113812004143263),(1180,932341891634380959),(1181,14315123807345938333762),(1182,98967590600828),(1183,6899915550115629490349),(1184,37782879826512643830841361),(1185,96218006151322),(1186,133606032556210),(1187,833265998702682264),(1188,12617998514),(1189,102816283836559),(1190,102816283885727),(1191,1589797059895279630),(1192,96217939001494),(1193,102816082550934),(1195,1062978718233223343),(1196,1094504467595583658),(1197,19647258394225192422604814),(1198,3383631),(1199,29319845686895725909377038),(1200,3416411),(1202,114363102470286),(1203,23879015370789649801011222),(1204,29319366026487971778347025),(1205,14832607381),(1206,13960339654),(1208,1044962120432017583),(1209,1040432130981970062),(1210,85766269542459),(1211,11806952091167528181792),(1212,113810125070481),(1213,19647110820264355939139598),(1214,116560246309013),(1215,133605360918678),(1216,1292586424671485966),(1217,113812004274351),(1218,3481969),(1219,12322785372643577421855),(1220,10604478497),(1221,14631010397),(1223,15906513068),(1224,160950038533970314825782403086),(1225,14295900304),(1226,3383659),(1227,37782879903070538155925530),(1228,11806208971939372072977),(1229,19647110820272602746191886),(1230,792727553399988360),(1231,3984978662262573498410),(1232,119857371389982),(1233,65894057750016100112130080),(1235,102816753819802),(1236,1445688469694595098),(1237,19647258443769185967489047),(1238,247607957310063223078939590662),(1241,11142315338119445266446),(1242,19647258394225192691040270),(1243,4612167954170420625456),(1244,2535566149851590330361577338167328),(1246,6863008486290155315225),(1247,15772434587),(1248,1058466322848465038),(1249,15772434575),(1250,103915594293390),(1251,96218677321870),(1252,788221204926480526),(1253,13356005718149586182223),(1254,3416427),(1255,1711436585058926652),(1256,8117414171977224265868),(1257,118761148981398),(1258,133605361270938),(1259,1657393389530382384),(1260,127007486197902),(1261,13960339611),(1262,702630265642000443),(1263,96768768606367),(1264,1026942225169875094),(1265,1026942225169916054),(1267,120410617782426),(1268,99517681959056),(1269,837728358858350635),(1270,708167594758010030823435526176),(1271,990912329109029063),(1272,129204361674894),(1273,8744526850458294542350),(1274,7637785312514188632223),(1275,87971601793169),(1276,1094477526070509718),(1277,1094477526070542490),(1278,29319845722916825407553568),(1279,113812742299790),(1280,3023201),(1281,133605361385622),(1282,123617277192009961460531234),(1283,1094498968963555482),(1284,1058466322915647686),(1285,6715263390866586460175),(1286,1040451924406165709),(1288,94904624852840169098043423),(1289,1094498968359362743),(1290,124807925784691),(1291,27808651491856696322809878),(1292,1072082975572320985181528924174),(1293,127007620407462),(1294,14765744338),(1295,827030392408090240864179445774),(1296,127005875372078),(1297,1630371791766306890),(1298,62871485144761566481203340),(1300,309514329630138468605683433504),(1302,1103511113872875695),(1304,29319698112917294823981070),(1305,4612172457219889520669),(1306,10551803340134145040406),(1308,127007687565462),(1309,12765709902292852490266),(1310,240188176272918688670088126495),(1311,29319845736440270149648410),(1313,1094495120471482569),(1314,986402131606118542),(1315,1099011914909311159),(1316,1657384043413250121),(1318,3984933617466851196945),(1319,1589814654229102662),(1320,29319698112943136233275424),(1322,29319698112917294823981078),(1323,1657384043480358991),(1325,113813011087505),(1326,7453250304037310570638),(1327,1094503914618151066),(1328,126455716888743),(1329,126457662300183),(1330,133605830877365),(1331,127008090243279),(1332,1022612225890252600466699935773),(1333,11806479192865622130720),(1334,113810125045910),(1335,309517654212968340240143351840),(1336,1053910488633172043),(1337,8597223188622178967702),(1338,4612203982417885093917),(1339,10551893412126692425745),(1340,202325776531504),(1341,37782769146048201573662752),(1343,113808983597131),(1344,133605831123154),(1345,1035946675645563080),(1346,932332544577454225),(1347,1751958533056069675),(1348,12282282137),(1349,134155989614649),(1350,13577290080341602082863),(1351,8486331036855090659496),(1352,1562802403186180128),(1353,126458468417626),(1354,96218006151325),(1355,128108541313191),(1356,133604757135541),(1357,4612122915974116933661),(1358,927828391167139870),(1359,12323397862743259406350),(1360,100953275647418391828496463),(1361,1855536377958367264),(1362,109962371203209),(1364,12986944727088460570656),(1365,15503851727),(1366,1630427868067356746),(1367,10201727009),(1368,1103511116020621519),(1369,133603280773303),(1370,1032515441575152628765896966170),(1372,82210534618335458973827080),(1373,3948013102772724670481),(1374,129206509420686),(1375,309520072064724675183499501597),(1376,37782879880570134554337340),(1377,4612208486017445355549),(1378,8117288054694580748433),(1379,3984965138268276998214),(1380,127558852821199),(1381,129207784677578),(1382,1058470171944542412),(1383,8929269085548578267286),(1384,819708464737247286),(1386,1657393389530579024),(1387,932333094467485841),(1388,10067058771),(1390,544757697290793403921059741836),(1391,122407096840658888262115334),(1392,73752961471657618573820072),(1393,100957333674368742474727496),(1394,24181431311148993462222865),(1395,118761349963929),(1396,1860102650755506250),(1397,282280554205729115229634494482),(1398,2744641),(1400,15436529760),(1402,1711436585663029340),(1403,14496194631),(1404,129206509420689),(1405,1089990971088339142),(1406,1558361475721682970),(1407,8412701696994047139994),(1409,15503999177),(1410,1801502528748806162),(1411,6715317473095985897526),(1412,454636185774325024038680422306592405544966),(1413,129208120115407),(1414,1094504467595583690),(1415,127008090169494),(1416,118760544854169),(1419,827043686533867342118183862342),(1420,16309256411),(1422,31738066224962816010682402),(1423,133055538389193),(1424,1562802403186171936),(1425,37783211944482009621430304),(1426,240188176162134630989832650777),(1427,11806208973589042167833),(1428,133606435152029),(1429,129207382007967),(1430,129207382007995),(1432,1089973926376063130),(1433,29319845686869884500394006),(1435,129205234262173),(1436,127558852821063),(1438,103366643802266),(1439,1657393389329195085),(1440,15089887047994768236578),(1441,15436529779),(1443,1094477526137757862),(1444,63474139989883294159470606),(1445,1026942225773822109),(1446,1040456872140914830),(1447,262473513392659557448776220706),(1448,1099005866588700823),(1449,454634856505781752285016908601761049657410),(1451,3984857051327128535054),(1452,8560329705972183711912),(1453,11806479192865622065184),(1454,37782916796570231252451357),(1455,1058448728716075162),(1456,1089973376687325334),(1457,1585386372356243488),(1458,12282380441),(1459,15302598860),(1460,15503794326),(1461,1094503917571096746),(1462,14020088509201847689301),(1463,14020088505352482938909),(1464,12323397934212723630154),(1467,7674566196924947480712),(1469,13355969693751284949066),(1470,102816485294234),(1471,6973711533059362496566),(1472,1058449279075868826),(1473,309514329630138468605683425297),(1474,113813011087535),(1475,1035927981598785678),(1476,282280555164973319511150526504),(1477,1044962122311000233),(1478,12214255646),(1480,1589821252104241226),(1481,29319845736440270149992480),(1482,70427603630808318149271692),(1484,133605830910133),(1485,1040428282691272873),(1486,10551947455322220896270),(1488,86871888756769),(1489,114363102478481),(1490,1360178899908419598),(1491,19647221500734295821754394),(1492,103915862720668),(1493,103915862761628),(1494,8412701700842472407194),(1495,8412701699742960402574),(1496,1094498968359354550),(1497,100617260572822),(1498,126457931743382),(1499,133605831172274),(1500,133605831172277),(1502,1094498968963334326),(1503,1089973926376104090),(1504,96218677100593),(1505,1040432681274695830),(1506,114363102314671),(1507,1040455772025569454),(1510,15906611372),(1511,127008761307302),(1513,73450766964291902237212876),(1514,1040455772629549230),(1516,129204025663563),(1517,11031603344631304355874),(1518,995409330659524750),(1519,15369625702),(1520,11806208971389616259097),(1521,114363102503054),(1522,127558852665510),(1523,9003047054645235482792),(1524,1058470169796755610),(1525,1035927976296177703),(1526,8670956114023967588506),(1527,100617059295386),(1528,927828394320977935),(1529,1657381842778980369),(1531,19949416053143706691321862),(1532,134156727894235),(1534,7600896314770914394139),(1535,12987070831177165439005),(1537,11812593830),(1538,1504255607157899278),(1539,113254932553775),(1540,134154445988024),(1541,927828388952268815),(1542,8670996655768945770638),(1544,837768498281513018),(1545,96768768688283),(1548,846779546095444141),(1550,98967590600768),(1551,1094503917638443174),(1552,102816753819818),(1553,101716571013289),(1554,842269349196808334),(1555,119857237205085),(1556,87421577068602),(1558,12322906976431257542726),(1559,12322906976431257542670),(1560,833262699832221838),(1561,986391685037899935),(1562,103366643679391),(1563,133605360877711),(1564,1053929182612791326),(1565,972892980448051352),(1566,102816149790865),(1567,129207382007965),(1568,8670960626968637456412),(1569,4612167947022185652241),(1570,12416573609),(1571,990912328639144093),(1573,981871586695684126),(1574,1094503917571219657),(1575,127008761045161),(1576,1058472916629209118),(1577,1504245710948802574),(1578,1053955570891857998),(1579,102816619421838),(1580,102816149790879),(1581,115459191160925),(1584,65288783476248604570755208),(1585,7600878300365559554063),(1586,134706416558269),(1588,12765561280206010277919),(1589,1925349),(1590,874040981626041832441477595162),(1591,1044962120432017454),(1592,1445724207044067388),(1593,37782879903088682245521440),(1594,702614872478982169),(1595,11812593819),(1596,129208053096635),(1597,113259362123857),(1598,1067482319471222954),(1599,127005875363889),(1600,12765628834200420999194),(1601,13355924648408021327914),(1602,1058442681200779430),(1603,101167352135833),(1605,124806650757288),(1606,8412557571359201657000),(1607,134706416476340),(1609,1058449279075877039),(1611,37782879903081534144643101),(1612,123615100178952994213257234),(1613,990912328102273181),(1614,129207314825403),(1615,68915671624569631903293594),(1616,842273747780321437),(1618,122406174417886809864421391),(1620,102816284008621),(1621,202326045163568),(1622,129207784317098),(1623,711647909250457630),(1624,1040432681274720431),(1625,13960339627),(1626,69823878640316744065187990),(1627,126454440845342),(1628,126456052301854),(1629,8375664084311025746090),(1630,124806986391724),(1631,16309248171),(1632,255043154070035871857494974481),(1633,927840490828922958),(1634,981870484633411611),(1635,86446239585456102966550542),(1636,981897975645864011),(1637,96218407903275),(1640,711654509138894875),(1643,225322920576877649162462814222),(1644,100616052662414),(1645,15436529788),(1646,98967590600800),(1647,1035926881885814886),(1649,1094500068474699926),(1650,133605361328329),(1652,1094498966815842487),(1653,1441187618913378336),(1654,11806208974138932191257),(1655,9664077871),(1656,197919140020263),(1657,101716973568151),(1658,927794302950825999),(1661,2398328957001978265617),(1662,11806970107764993884208),(1664,127006881996969),(1665,309517351981630540618521722909),(1666,100616052662417),(1667,6936696433977169379421),(1668,10551749296938616569873),(1669,86441553675605619815735313),(1671,122408351372412926619615298),(1672,123315045737123898500644930),(1673,129207784661167),(1674,747805852612901954708832616486),(1675,6863017558368784269427),(1677,13578388964699202461728),(1678,1288112508703596570),(1679,788217906391629969),(1680,129204428857489),(1681,12987070831177366765585),(1682,113811266068650),(1684,7708172341677700124820318760296474),(1686,1292586425543942176),(1688,1657522581810946093),(1693,129206173704365),(1695,52174511276858908223245567086349860904),(1696,555396320233986056471815510634630555992130),(1697,127005875372207),(1698,963137300016940955029874106391),(1699,86441553765684210439553055),(1702,11142306355109513519118),(1703,103366643802269),(1704,8412557571358597644445),(1706,842272098311438490),(1707,14020088509750865256508),(1708,2398346971400487747601),(1709,102815008792729),(1710,113259362132049),(1711,103366643785885),(1712,1002758937318736161087940681743),(1715,842269349196734606),(1716,127558851551271),(1718,10551893420373096783894),(1719,824254950418817166),(1721,157787166998576),(1722,129758144454826),(1723,927820692370874383),(1724,32644576212319888159924256),(1725,3984965147614998290464),(1727,3837359667078278545440),(1728,104576695564622343550132250),(1729,981863890114289680),(1731,29319845682384428492775456),(1733,309517351944682983435171766286),(1735,1059696320886729280101571313679),(1737,233653469511728),(1738,6863008500583537827867),(1739,584374197137547170308611612812),(1740,66196547657538609962229900),(1741,23878388113937700028153887),(1744,62266653421680964301078556),(1746,126455515504777),(1747,1053962166686457949),(1750,981870487184056384),(1751,37783211989518006096617498),(1752,1026919682966642856),(1753,100066162270238),(1755,10551803340134145040398),(1756,3579078221848289452046),(1757,7600896314764337471503),(1758,579412158749192656499387793422),(1759,460561451131999786250342219790),(1760,128658296430698),(1761,10551974491763392094230),(1762,129204831371294),(1764,981863890114289745),(1766,711652310518341665),(1767,126456052252696),(1769,73450766716523544792621120),(1770,927827291655610446),(1772,8043708236831480209423),(1773,128656685768782),(1774,14020579451587936239676),(1775,133606435152026),(1776,8154384211972057055372),(1777,1040456322586566806),(1778,981886981669904411),(1779,708167595791243854139286085654),(1780,127007486197905),(1781,990912328639266973),(1783,584374197026853189020225249420),(1784,1053944575707963435),(1785,114363102445713),(1786,133056343687246),(1787,127008090218646),(1789,15436054643),(1791,8523422702080093708430),(1792,111527207249060129654824974),(1793,31435871699590946763186190),(1797,1040455771018895529),(1798,810742502202245148),(1799,702640713217220636),(1801,129206576603295),(1802,37782326473739374294351901),(1803,120407261962385),(1804,87971601801366),(1806,1040456872140988566),(1807,12282232991),(1808,1099011915513651410),(1809,15704367200),(1810,8633724777281293246507),(1811,8043492068451037167649),(1814,11585118260681968443421),(1815,1414224295265525786),(1816,100617126535337),(1817,133605361057967),(1820,837753100084658209),(1821,15772278959),(1822,96218006151318),(1823,37783211944481459865616416),(1824,14020088504803062931516),(1826,463043377573595008880301309966),(1827,102814739316764),(1829,8486340044054076768371),(1830,1661864000386097184),(1831,453134114898949621847144275996),(1832,96218677207089),(1833,113260301500449),(1834,1035914782559707169),(1835,62871558931738411075223692),(1836,66497856869826268782346380),(1839,1089997568292274326),(1840,15772434607),(1841,16242229312),(1842,126457663250569),(1843,85768417288256),(1844,83572547919905),(1845,842260002139545633),(1846,1504255607157866510),(1847,100615985512593),(1850,120410416078998),(1851,102816284008602),(1852,120960977576123),(1853,1657384043480096815),(1854,4422025845073558185439650098970641),(1855,133603213631647),(1856,777488611213829415970521333810),(1857,96217938993297),(1859,1630371791766110250),(1860,1035930730847658126),(1862,837748699890663473),(1865,1661864000654606384),(1866,1414215499172503602),(1867,129206173646989),(1871,1032512722968162813316231036954),(1872,648586521364127759),(1873,27808651527885493341773846),(1874,15435563063),(1875,15436529728),(1879,128658296979562),(1880,128653464518689),(1884,126457663111246),(1885,282280554095039643588122443799),(1889,87421711753249),(1891,1035927980054683681),(1894,114856586921469712085499963),(1899,97019654687312215718232095),(1900,14832845001),(1901,10671595673),(1904,119857371365409),(1905,95662813470735),(1911,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80e3638c8f16a1 0x9fc2658275136d 0x20d44208851100e 0xa941018025040b) (w 0x140c1dd808505ce 0xa4338801b06f6 0x9619a82ab05d6 0x1c6c33b86af12ed)) (q (w 0x388c2b48da68493 0x168c12485d10b9e 0xf4c1028b670b92 0xb9c19a802507ba) (w 0x140c1dd80850a62 0xa4338801b06f6 0x3b2012c2ab05d6 0x3b64ed85970842))) (q (q (w 0x172442a898b00f1 0x107c1018421090e 0xd4017803d1966 0x14c417382a50662) (w 0xdec07680850a06 0xbac01486710036 0xc8c01240798556 0x21c42e4402580f2)) (q (w 0xf7430f8c6506b2 0x50435281fb0106 0xb9c1558323069e 0x1a408e816d0ce2) (w 0x262446a80450052 0x11f2014c0d1004a 0x4740228029019e 0x940b6898911aa)))) (q (q (q (w 0x140a012c0d1054a 0xa65e789d907be 0xed203cc9bf17d1 0x88c2af4047808e) (w 0x21626581388107 0x233413f85691015 0x200a076c5830afa 0x55a042c7ff010a)) (q (w 0x2312000c10f0002 0xe7c07541398cee 0x70c13f88a48283 0x702101c207066a) (w 0x276a102c1f3134e 0x702124cc77011a 0xfd420e42759c62 0x141c3cd4291883e))) (q (q (w 0x355a152cdf10e7a 0x2a5a192cc690b1a 0x9417943598a56 0x32cc4ed833286f7) (w 0xc1c65481c0876b 0x7cc41382ab1256 0x291c296848e8777 0xba41dd85c50b7a)) (q (w 0x1a2c36f85d68777 0x13440b986e088fb 0x4a409188210f16 0x11f410383330a63) (w 0xcd44158da1105e 0x20bc298876c88fb 0x11f410d834f0666 0x13f44158ab3066a))))) (q (q (q (q (w 0x1ffc1558a4709f2 0x75400d81d30386 0x16fc09489a288fb 0x86c19a834f0666) (w 0x168c2d681c11566 0x7540e9801b08fa 0x6a23ec2ab104e 0x19b4675835d1ca2)) (q (w 0x1e2c0b9815510ee 0x3fc08e81230eda 0x2fc3ff82ab0666 0x26740b3813c8a63) (w 0x229409ec16d006a 0x6c6d28a6104fe 0x14c410383270442 0xbbc0e187ff066a))) (q (q (w 0x252423e82ab0776 0x2b7c41043bb8556 0x20443c58155197e 0x18ec06880bf0f4e) (w 0x4428b8877039a 0x229427f866d136a 0x6c6748ceb04fe 0x7fc32e8227027a)) (q (w 0x8fc66181df03f2 0xb2c2988207064e 0x27e45a38949066a 0xaac16a87ff0776) (w 0x33a44ec84fe8023 0x4f20ffcb47027b 0x2d1c1138035007a 0x18842a6880e827b)))) (q (q (q (w 0x1e1c400876902aa 0x159c2b081fe864f 0x1bdc01d827f0b02 0x47409483270272) (w 0x2fc07f8ab3066a 0xcc138801b0246 0x2d1c17b82ab0666 0xccc08e812310ca)) (q (w 0xaac1da8421027a 0x9cc63b85628273 0x7fe336813d86ba 0x1e6a0b7cc8702dd) (w 0x6a1dac66f0a9a 0xed409e43bb98ee 0x21dc0aa8e470f1a 0xcd4155816f03fe))) (q (q (w 0x48c08e80ff1566 0x2624193416f8252 0x474091812902de 0xaac559833501fe) (w 0x5be09c82e9017e 0x107c27f84891425 0x23d428a81c083ff 0x7fc0e9852d0b3a)) (q (w 0x8fc01a803d083e 0x4e40b789fb14be 0x251209ccab30556 0x27ec11f82051916) (w 0x5be16581f30556 0x14b46458ca91255 0xec019841f19d2 0xbbc0f982cb02de)))))) (q (q (q (q (q (w 0xaac559813905ea 0x5bc48040118022 0x4e615582ef05ea 0x9020b7c37b05d9) (w 0x378c27f41ff8a26 0x26a102cbb708b2 0x1344681409b832e 0x5e60bc8798847f)) (q (w 0x2d3a023c1b5008d 0x5cc4c84241834a 0xbb62178e0282e7 0x1b9a17ac50d0795) (w 0x16c17643278502 0xdee26587ae85db 0x15c13e887f02ad 0xf2e249862e876b))) (q (q (w 0x18ba23ec27d0a0d 0x24e400d45079206 0x14c61af88c504e6 0x5622c6c1291ced) (w 0x1f0420d45bd9302 0x4243b845bf90e6 0x12b407f8d068cbb 0xeb41ac46718966)) (q (w 0xeb6750879a86b3 0x1d9a352c56916b9 0x131426d84bf123e 0xfd41f146df894a) (w 0x1b9e019804687c7 0x1e6601980371759 0x12323d7c6cd0b3d 0x1fba3e0c0d108aa)))) (q (q (q (w 0x1c0c257482d9c72 0xcf425888d08e07 0x1d3c06287d68963 0x4ac016814c90ab) (w 0x2e2c0fe8b9a8257 0x21966b3801a90bb 0x1cc2435cb21095d 0x1ca4395873d1452)) (q (w 0x1e6c514878690eb 0x320243fc78d0f0a 0x11746634889821e 0xa2466048a1998a) (w 0x132c42f87fb101e 0x17762ee873691af 0x22e238ac1f10e29 0x3a7c33748b9877a))) (q (q (w 0x2406538883c91eb 0x26223f1c82f0fc6 0x53248fc16d0292 0xf0a0a6c0bb033e) (w 0x1e3c411873318f6 0x20c44118845078e 0x251616d8a6a9257 0x21d63998d5d10e9)) (q (w 0x34824aac33d09b1 0xa2439149638516 0x21fe43f896f8f0e 0x20ba4bbccf50f1d) (w 0x255440149818996 0x2636491890892ab 0x25d43b383490ff5 0x4ae09581469323))))) (q (q (q (q (w 0x376a4c0c9811041 0x268e2c1857f0856 0x18d24d2c33d14dd 0x7fc2b2463583aa) (w 0x61c39941ff8aba 0x44e08987711006 0x15820c3c42b0ffd 0x15240da857b0072)) (q (w 0xdfc3fc847b0b92 0x2b2c2878b4b09fa 0x32cc2b0454987b6 0x152420183fd135f) (w 0x8642ba454987b6 0x15d61f088aa8433 0x3442333c2250ccd 0x109e27984f7084e))) (q (q (w 0x174c30e82350bbd 0x8d61ae835b03d2 0x24cc4e68b7b0b9d 0xc7407f8dde9363) (w 0x166c2cf84ff052e 0x2c6426285d10b46 0x26ee499891b08b2 0x18bc53d83a11a21)) (q (w 0x9fc2158303088a 0x33ac33a89030cda 0x8ac12049e5867a 0x199418f4a0f8636) (w 0xc345394a278ba6 0x2aec3f04a2b819e 0x20da517c7650e4e 0x19b43794a378d5e)))) (q (q (q (w 0x41466887669483 0x2002082ccc50fda 0x1022525c74f05fa 0x5f44064a53806e) (w 0x20366ca87d682fb 0x14da52cce930b01 0x9fc2c04a61885e 0x29c64ea805494df)) (q (w 0xf9e1f383ef0aa5 0xa0402b81731005 0x28c20b9c7710f1e 0xfbe02b81030872) (w 0x32bc3cd8a9b0f0d 0x17e21f7c07b07de 0x10c12d81591a8a 0x196c518892d0c52))) (q (q (w 0x15c36585710ade 0x1d842748281149a 0x383c3af877d0ed6 0x1ec5d0817307de) (w 0x1afc26d861487df 0x154e02b8db710ee 0xee426a83a10ae5 0xc9c30a858311a6)) (q (w 0x154c40f84390502 0x246c4c2864d0d7e 0x36dc310862510ee 0x1e1a1dcc0570206) (w 0x1e6c26d84391212 0xee603d83b9195e 0x2c00a86610be1 0x96c0ac81571572))))))) (q (q (q (q (q (q (w 0x24b431486051432 0x1da226ac0570502 0x343c36c8cf112b6 0x160c2c083a10b96) (w 0x135436586f70c2a 0x1dcc3b0828100ae 0x383c3af877d0ed6 0x2e840b983ef0772)) (q (w 0x35c55c417380f6 0x193c1d086030bb6 0xa0412d88ef0ca2 0x286430c40d780ae) (w 0x33c42c186f70c0a 0x344468785f70db2 0xe8c45d85828773 0x7b43b443ef8742))) (q (q (w 0x1dac1dc86150d96 0x15c1f787610ee6 0x134c06b43b98502 0x22444818aa30c2a) (w 0x1dac1dc825b0c9e 0x35e02b82810ee6 0x10c12c8a870bf1 0x15c42b4856f125a)) (q (w 0x13a4526865b0d96 0x1df4140805701ae 0x1ee03d8e0f0ebe 0x123206bc51d01d5) (w 0x1aa1dcc455093a 0x236c41644d5920a 0x83430d455386be 0x1d440c5874a8be3)))) (q (q (q (w 0x131430a45f78e7e 0x16cc3e845f99206 0x196e0198c368c33 0x20b60198a5f1d4d) (w 0x5dc40188d70c29 0x16d43e880cf0e96 0x2fc0ad88770d7e 0x5de3f3810f1012)) (q (w 0x123c249868f1005 0x1f9c087872b0ffe 0x25a2347c7871002 0x1a3c1c0880311aa) (w 0x20b43f3810f02ee 0x19c3ff87870e56 0x2004028807500e2 0x4475341778cb6))) (q (q (w 0x2004193810f0fce 0x1cac0bb801b0cb6 0x15842b3880311aa 0x102c3c38035006e) (w 0x113c346417780d2 0x30bc20784ad0026 0x196e1e3895d122a 0x1a3e2ae89f30ac9)) (q (w 0xe44416c3df1709 0x235e2e0852e9177 0x11e623c8c4d06fd 0x275a4b4c10f0965) (w 0x15c0f649f399de 0xd243bb4a7384fa 0x170c0b74a7d90be 0x2a9e17b816e950f))))) (q (q (q (q (w 0x210c3fa89b910bd 0x220255bc8191096 0x22c243cca6b10f2 0xf7c4d74ab984fe) (w 0x2aee03a8e88935f 0xf4c0248cb3007d 0x3062565c06913b6 0xcd44c8801b04e6)) (q (w 0x2b4e1ad88c506be 0x33bc198833512b5 0x254c03280350036 0x5ac0b2805102da) (w 0x5bc09181c30ed2 0x1abc3bb4953804a 0x2f0c771815695b7 0x11143658e5f0c52))) (q (q (w 0x1dc43b681290b2e 0x254c4c4875f004a 0x1dda577c0ff0556 0x107c3578af38722) (w 0xaac57780330076 0x1845a6876c95df 0xcc419a895b00a2 0x32d400d821b04fe)) (q (w 0x70c3b487751786 0x1d7c0b78aef004a 0xaac56d89531312 0x2b6e4fb811292a7) (w 0x6c101816d1312 0x5bc3b483330442 0x1db2101c9531292 0x2bbe210842b13b6)))) (q (q (q (w 0x39ac72385971666 0x1dc410180ff0246 0x80e4a982ef017e 0x4f40b68e191311) (w 0xa5c18e889b0cda 0x1d9c3b4899105de 0x1d7a4a9c0ff0406 0x19b443b815501a2)) (q (w 0x80c3b48991027a 0x2c064a980bf01fe 0x254c5808e4f1311 0x17da4a9c7690ee2) (w 0x5b44c4819111f2 0x2c4e038801a9603 0x70c028828912b6 0x664179816b0e42))) (q (q (w 0x80c4c888f90196 0x1dc43b489531602 0x2c564a98e6e91f3 0x23e458a81a11c3d) (w 0x1de45f6876e91f3 0x383c14489411452 0x1da43be87710e42 0x1db44f2801a962b)) (q (w 0xd458a806900ce 0x1dac3b08773006e 0x2c563b4877d0ee2 0x1b844648bc10035) (w 0x1fe43bc876f1316 0xfc12680490ac2 0x1d7c58a89910efa 0x1dc43b48b0111f2)))))) (q (q (q (q (q (w 0x126101876712a6 0x1ddc27f8a650d5d 0x1ac14b88e6849b 0x8940e0824d1962) (w 0x26443ba8d6f125e 0x2c0447c875f162a 0x1d9c4a987710ed2 0x1dba126c2070406)) (q (w 0x2794464876d175e 0x124126801b04fe 0x1dac3b087730eea 0x1d7c58a89910efa) (w 0x1dc43b48b0111f2 0x126101876712a6 0x26e44f288c911d5 0x1dac3b0877304fe))) (q (q (w 0x80c3b389910efa 0x1dc43b489531602 0x2a62126c8f90ebe 0x2324357876f08b2) (w 0x25cc0e082730eee 0x6c6b7892f04da 0x1dd4024803d049a 0x23e43af8b151322)) (q (w 0x254c3b887691602 0x12fa024c2030ece 0x1dbc33a83e10bf2 0x25044648b5b0ef2) (w 0x1243908e0f0512 0x80c3b389910efa 0x1dc43b489531602 0x11aa024c8f90ebe)))) (q (q (q (w 0x19bc3108a6b05b6 0x1dbc2d9877b08ce 0xc5402487650ee2 0x80e3b4877d067a) (w 0x9365af8ba91701 0x383c6f985b515e5 0x1243b287710842 0x262456b81128bf3)) (q (w 0x5cc03d47f982da 0x44c39080730036 0x1dc46f489d9170a 0x1d942da87770722) (w 0x2ba435f48e78092 0x262c5b384f514ce 0xf741e987f90ede 0x1ddc47383bf0076))) (q (q (w 0x1dc43ba85f90b6a 0x12b22fcc0490eca 0x219a473ca3b1612 0x239a47cc3d716ce) (w 0x4c47c876f1316 0x24542078c050702 0x1dac3b0877512ba 0x1dec3b8842b0efa)) (q (w 0x116462d4013877e 0x1d1408948e7984e 0x11143a2c16d1312 0xec00986bf11ce) (w 0x16d42fc876d0ee2 0x1243b285b30ef6 0x23e603288fa91cf 0x26240c881130bee))))) (q (q (q (q (w 0x2dac3bc48fb82da 0x1dbc07f8039003e 0x254e0328e1702ce 0x6c3b3827318b1) (w 0xbf45f08a6b06be 0x1df44a981990e7e 0x16d43bb85b30ef6 0x2454365867711ce)) (q (w 0x1d9447d84450d7e 0x17e43b687690092 0xa3430549538ee2 0x2752305cc3d04e6) (w 0x26443b38203027a 0x1d7c470801b0c16 0x16cc3bd877512a6 0x1114365867711ce))) (q (q (w 0x1da4024876511f6 0x4f63b885f90eda 0x18cc2b38b0d0ef1 0x261409e872114c2) (w 0x1db43be84450d8a 0x1ddc2d9877b0bf2 0x1d9447d88e70b6a 0x4f63b887690092)) (q (w 0x4f426288ab184d 0x1dc42d9877b11ce 0x1b72024c0490eca 0x1dc209ec27304fe) (w 0x1dc2101c76911f6 0x30f439045f995de 0x9cc144801b0ece 0x1df41af88c514d6)))) (q (q (q (w 0x182e02482f70ed2 0x1db42108ba31c1d 0x19d4481844509ea 0x1b763b882030c16) (w 0x1dda473c9cf0ef1 0x385c08948fb97ca 0x1dc4613816d1312 0x22ac3bd49538dba)) (q (w 0x183c02580c9053a 0x3c05080070bc6 0x55c0aa831d1126 0x19d443b889b1206) (w 0x26443b3860b0cda 0x49409485f90ebe 0x1da43b587610ee6 0x12fc07f877d09ae))) (q (q (w 0x1b742628771184e 0xa7601d80c992a6 0x6c70680511861 0x2314569815704e6) (w 0x1da433b862906be 0x18422fcc04905ee 0x2b4c612866d00a2 0x1de41038e868c1f)) (q (w 0x183c1a9824d0662 0xefc17b87690efa 0x269c2fc86e50192 0x9363af8049053a) (w 0x55c03083dd0ed9 0x6c462866d10ee 0x1ae451d876f049a 0x1d7c14e89a70bf2)))))))) (q (q (q (q (q (q (q (w 0xbdc3b4877d0ee2 0x93606483bf0092 0x16d41ee80130ed9 0x5ac01287650b66) (w 0x1c82009c1270192 0x1db4475806d0c66 0x4c1df8051180a 0x28ec3b781271aaa)) (q (w 0x19cc4ae8915130a 0x1da43be87710cda 0x93430580c9077e 0x4c01d89a68027) (w 0x251a009c0c90092 0x5ac1a9802501e2 0xf401b833102ce 0x3fc4d38d550192))) (q (q (w 0x9602482030026 0x18242da88fb0ed9 0x1d7c2e1876503ae 0x6c13f81b5004a) (w 0xf41988353184a 0x4c07f8037134e 0x1da402480c90406 0xc340ce804680db)) (q (w 0x6c03d872100da 0xcc41a98243184a 0x3243b8803d006e 0x4c07f89a7062a) (w 0x4e01280490406 0x239a012c5b10eed 0x1df41ee83df1316 0x2d428c8ae2808f)))) (q (q (q (w 0x24ec3bc86791446 0x135c269839707c2 0x1114437862f184e 0x240c023876d0856) (w 0x25744ca8933130a 0x19b433786730cea 0x4c4c887450c16 0x1df43b480c9077e)) (q (w 0x4e3b587730ee2 0x29aa023c1b713d1 0x31f42af40499352 0x1ee4a0878680db) (w 0x81c3ee8b4d170d 0x55c18f87d500a2 0x19b443b889b14ee 0x2fc19e83b50036))) (q (q (w 0x3261448b5a816b 0x19b406440b5816a 0x2d605a815510ee 0x2d423689ab02a9) (w 0x1940b140b5867a 0x12245d840c9822e 0x16ec71040f1978e 0x936678825a8407)) (q (w 0x202a14ec2810b06 0x11b22fcc7390512 0xb6c024446d867a 0xcf4236888105be) (w 0x182e148837e8093 0x2b9a307cb190019 0x6143ca8dcf0946 0x1b7616a85b502ea))))) (q (q (q (q (w 0x1c743a2c9bb0d81 0x126c22a8a828ec3 0xcf406f477386ee 0x13843b084f081bf) (w 0xf5442f88ab098a 0x10ac426849316ce 0x2ec427f85b51052 0x16cc006831508b2)) (q (w 0x2ca4275476185aa 0x1d842ba8a8306ea 0x116418a8bb109fe 0x210c2d9800d05aa) (w 0xff44ed47618b6a 0xdfc45385ef0ef7 0x21345d88a4309fe 0x1d145ff48e788b2))) (q (q (w 0x2d2c3bb871d0dba 0x2d9c1e7885f1156 0x1d844738493093e 0xb5422c884d062a) (w 0x16d442185b3001a 0x1b342a488a68e8b 0x1f0c501859f09fe 0xddc24d85ab0ee6)) (q (w 0x3422c83150e8a 0x134455f45498b66 0x1b3618a87770e3a 0x111407f89211d8d) (w 0x1c6448a8903095e 0x202419e85d10e22 0x152454984cb0b6a 0x3954222474585aa)))) (q (q (q (w 0x1e5463489150d7e 0x1d123b0c8430996 0x20a454987610b46 0x16d4421854910be) (w 0x37c404474585aa 0x1d86365867701bf 0x26c2ee818f088a 0x20a45738dcf0176)) (q (w 0x2a4c42184cb0ee6 0x16d42a4805510be 0xb543a284490b5a 0x4ca04dc5b3001a) (w 0x2fc04d87951caa 0x2a4c3a28449091a 0x210c215854910be 0x26e2da882905aa))) (q (q (w 0x112438c86dd014d 0x1ddc38e86cd0ba2 0x20a418a85a30136 0x217c54988430996) (w 0x26e2da82d50a92 0x1afc222818b1011 0x16d43bb871d14d2 0x132c18a85b3001a)) (q (w 0x63e16a85491526 0x64c06680c90e6d 0x5b44048e551d8e 0x217c421809b031e) (w 0x26e2da882905aa 0x273c14382d7141d 0x28a41ad861d19d6 0x132c2da884b067a)))))) (q (q (q (q (q (w 0x202416a85491526 0x1b0433b85eb1266 0x26c222818f8d96 0x217c421842b0996) (w 0x15242da88291526 0x37c6e7409b85aa 0x13c436586770946 0x124c2a48a930996)) (q (w 0x26c42188290856 0x210a06fc5b505aa 0xb5425185b51d8e 0x13c406f8cda89e3) (w 0x220204dc2d50136 0x119c236866f128a 0x343ca8e55021e 0xb542a48a930b66))) (q (q (w 0x16d442f8809067a 0x1b3608b8a6c81bf 0x17b40db83730b91 0x167422482ad11c6) (w 0x3abc27f85691762 0xc5404d88430996 0x16cc00685491526 0x217c16a8809067a)) (q (w 0x6dc57043738b6a 0x22722f6c2ad11c6 0x1ddc2be80ff150a 0x24545348985095e) (w 0x132c2e987110e2e 0x26c42180df1526 0xcf42d9800d0a92 0x16d442f82d51012)))) (q (q (q (w 0x122403982908afb 0x1b7401c8a6c8dbb 0xdfc2be85670ac2 0x37c29c83710a8e) (w 0xdcc2da884d1086 0x17b42cf84550892 0x3416a83150136 0x29a452045478b66)) (q (w 0xa4c366457d8316 0x172417b857d0eee 0x132c2f6859f0a8e 0x26c42180df1526) (w 0x16cc00683150a92 0x217c16a8809067a 0x26c1b983df0b6a 0x151e062888086e7))) (q (q (w 0x13c427987611b9d 0x132c1b984930946 0xb542a48a931086 0x2f8a1b9c5b510be) (w 0x1f241bf44f180e6 0x213442180df09e2 0xdcc2d5809b0b6a 0x31a206fc5b3001a)) (q (w 0x13d2278c9150892 0x210c2658421031e 0xb542a48a9301be 0x20220c7c5b510be) (w 0x210c2ee818f0326 0x16d442680df116e 0xb541b985ab0136 0x175a04dc5b3001a))))) (q (q (q (q (w 0x1ce206fc20d1906 0x376406f882b00b6 0xc74084873e81bf 0xd6c16b8a4b05fa) (w 0x25d436586770bd6 0x63e4c5862b09e6 0x3427e84a30926 0x37fa1b9c09b0b66)) (q (w 0x279a2a4c50f00e6 0x39622ebc459024a 0x167a156c2ad1106 0x45c15684850b76) (w 0x175c1b98055009a 0x126c2a4850f16ce 0xc542d9800d0136 0xb6467e45bb85aa))) (q (q (w 0x265406f863911a6 0x1b2c35f8677125a 0xc5423f8cef09ee 0x37c0cb80c881bf) (w 0x124c08b89510036 0x175c1b984fd09f2 0x126c2a4850f16ce 0x16ec2d9800d0136)) (q (w 0xd7c144873c8193 0x250438f40df94d6 0x37c17e875d0eb2 0x28ec37f837a81bf) (w 0x1ffc4008569078e 0x265406f880f1016 0x1b2c35f8677122a 0xdce04d847f09ee)))) (q (q (q (w 0x16ee5ef80771bfd 0x80e101848311ad 0x80c0c780db06e5 0x342da8bbd0b76) (w 0x124c04d83150b66 0x32416a849b0946 0x124c06d818e86e7 0xdcc5ea82030946)) (q (w 0xc54064809b177a 0x63e16a85b3001a 0x37c40789f31015 0x1b1433b89850406) (w 0x63c23f84f70d96 0x3241b9801b17aa 0x124c04d85b3001a 0x200a064c2d50946))) (q (q (w 0x148c372867717c2 0x6c5ea88231092 0x20c442284a30ea2 0x3418a809b177a) (w 0x37e16a80c90b66 0x11fc39989411005 0x28cc3b880db031f 0x16ec66488491c46)) (q (w 0x16d45de883101be 0x26c18a85b3001a 0x32416a88450936 0x126c2a4818e81bf) (w 0x26c42480df108a 0x28cc3b880db0192 0x152466488490ad2 0x175c41888450936))))))) (q (q (q (q (q (q (w 0x26c4208b6701be 0x32606485b3001a 0x3406484fd0405 0x3982064c09b0b66) (w 0x250439940df89fa 0x262c06d818f88fe 0xcf441888231582 0x80c1c882908407)) (q (w 0x2124422880306fe 0x2f7c30542039082 0x36c39843738722 0xdec4a086a50ede) (w 0x120e19e809b0856 0x17ac10388cb14d5 0xa0c143813d0cee 0x26046ee89a50e36))) (q (q (w 0x37c2b48483104a 0xcf42d9800d0136 0xf1c5c884448907 0x120c3ff88010996) (w 0x12242dc852e8907 0x45c156816b0b3a 0xdfc0f08013009a 0x120c4178859107a)) (q (w 0x37c5d884490406 0x1f0c038837300aa 0x26c5de85b51606 0x16cc00682d5062a) (w 0x65c1f8877883c3 0x9cc2fc891513be 0x10ac2228a290d7e 0x218c6d388391016)))) (q (q (q (w 0x80c1b981e11056 0x2c0c06f85b500e2 0x11243e1809b177a 0xb542d9800d1762) (w 0x11541b941e1862a 0x1ebc2e4448394ce 0x102414684428a47 0x16ac2d6837f0382)) (q (w 0xbc02a85790a46 0x9c465f8217007a 0xe3c29685271806 0x143c246848b14ce) (w 0x14b424489c88a5f 0x3b3441e45b980e2 0x19b43378a691266 0x4c315833b0de6))) (q (q (w 0x27d4538814b1316 0x97c01c803d005e 0xb2c29a82f708b2 0x123c0668313059a) (w 0x164c2e48c450b72 0xc5406f80710a5e 0x3416a809b03c2 0x263212fc0c90b66)) (q (w 0x18ac10189750afa 0x2340448bc5077a 0x9cc17b84550892 0x36c00984591316) (w 0x6ec12f826d052a 0x16e424780cd0626 0x14bc2c985c9188a 0x78406f831500e2))))) (q (q (q (q (w 0x16cc006809b0192 0x23d41ab408985aa 0x1e7407f862b12ea 0x36c4c580891a3e) (w 0x97c1368273052a 0xbdc62283130376 0x164c22c84490b92 0x14bc2dc848f019a)) (q (w 0x78418a80df00e2 0x16cc00680c90136 0x37bc0b3408985aa 0xf40178579052a) (w 0x9c402a82170072 0x14a4241837f1806 0x16e40448d010a86 0x1c4297845908aa))) (q (q (w 0x16d406f81e10a1e 0x34064809b062a 0x1a645f940898b66 0x37e3e284f4811b) (w 0x5640aa80530cc1 0x1b46568c9280a7 0x253c30a41e18446 0x17642f942038502)) (q (w 0x9b608d892084bf 0x12f41df84c512bd 0x126425c42cd8986 0x1c3443b83bf0d7e) (w 0xb3616680ff02ae 0x18741a3809f0011 0xd740ac815700fe 0x18a430289331332)))) (q (q (q (w 0x13d436586c10cee 0x2602b827d0996 0xd5e716891d1b6d 0xb4e05b830f05a5) (w 0x12a187c2c31261 0x197c51d40dd81ba 0x90c65d43bd96b6 0x1efc02c8a9e8973)) (q (w 0x32c425c832c8a5f 0x323225cc1d504d2 0x9a440381f9127e 0x7540b7822303aa) (w 0x2d7c25c89be8afb 0xa5225cc2230afa 0x308c0ea82691a76 0x25cc01b80671962))) (q (q (w 0x91c4ac457d844a 0x350c0fe8db1183a 0x7544038c1f054e 0x75433345b98afa) (w 0x16ec0dd82b08b77 0x12e42dc81a70afa 0x350a25cc7b91a86 0x20022bec7b904c2)) (q (w 0x1a24261842b0266 0x12243c3880f1006 0x8a43ff88d9019e 0x12e42818bcf017e) (w 0xf45b087b903aa 0x7543f3857d0072 0xca459e457d8f72 0xca63dc857d0646)))))) (q (q (q (q (q (w 0x201c1838db11805 0xca4658820103aa 0x8063dc84b90a06 0x1cac046c08d18a5) (w 0x14e403a80670ffe 0x140c114838111e2 0x9cc4b980510972 0x1ee40ea820104d2)) (q (w 0xca603a87b88403 0x20022becd430f71 0xe044ae8c2f10ce 0x171c5f9808d0dd6) (w 0x236395842f0a72 0x257437589d7101d 0x2344b8838118a6 0x80425c880b04e6))) (q (q (w 0xca43ff842f0f72 0x1efa046c57d0e56 0x464350862911aa 0x2fc3ff842f0f0e) (w 0x2346a182611786 0x1ee4395832900e2 0x15f64ea880084c3 0x200c46a85bd1ba6)) (q (w 0xcc01b8261183a 0x32c45e182a7017e 0x1ffc0388787011a 0x23610087b90652) (w 0x1a6c4e68c830af9 0x1ffa130c38118a6 0xe401e82610722 0x382c0fe84f912e2)))) (q (q (q (w 0x80425c880b052a 0x25cc11e82070e56 0x1ee40ea808d04de 0xe4402c87fe811b) (w 0x7f406889710f0e 0x754028826f0e2a 0x1ffc02c878684c3 0xa9c498865501a2)) (q (w 0x9bc11e8261183a 0x1cac046805112e6 0x23610087b903aa 0x80415383071961) (w 0x1ee4145828d183a 0x1ee40ea8c03011a 0x806087815a811b 0xcc2084c1090ed1))) (q (q (w 0xefc10384bf03de 0x7be2b48a230aaa 0x1a82130c2971961 0x594550816d015e) (w 0x348400d428d81a2 0x131c264893a8653 0xdfc1c686368afb 0x36c2fb45b9916e)) (q (w 0x16ee73487511b9a 0x138426f8b6717a5 0x175e5db800c89bf 0x322f6c5bb0e95) (w 0x1643ea446788ce 0x1a8420945f38e4e 0x21a46648ae48bf3 0x11fc42287331046))))) (q (q (q (q (w 0x11746db460b8036 0x5c602b810302e2 0x2f522d0c5a10019 0x3394006462b84a2) (w 0x157c1df875a8c6f 0x184100455f8aba 0x16762ce800c8403 0x377232ac0110d5d)) (q (w 0x63403d465f856e 0x1e1c3cd87230f0a 0x39f4398407b8e82 0x636400883d1c4e) (w 0x1a66087833d0639 0x1a92357c06714b9 0x2d2c6f5417582ea 0x3a0c3ca46cd87ba))) (q (q (w 0x1a940c281750bda 0x38ec42d86cd0eee 0x114c36387f510be 0x106c4398421116e) (w 0xf74034884d1086 0x1e5414b80988dbb 0x2ac409285010b3e 0x265c42d8c0d159a)) (q (w 0xde442588190f5a 0x114c42f86c70fea 0x1a442183dd109a 0x3236ec6dd0036) (w 0x116400646f392b2 0xac62c282b088b3 0x32153c2a70019 0x16b400642a98552)))) (q (q (q (w 0x166e2cd800c8b5b 0x322cfc59f0019 0x161428144fd89fa 0x16562ca800c8a07) (w 0x322ccc5990019 0x161422d45938b26 0x115622a800c88b7 0x3222bc4570019)) (q (w 0x16ac00642ab8556 0x19ae2c2866a8b57 0x140237fc9d50019 0x284c00645018b0a) (w 0x1c5e503800c8e2b 0x3238eca5f0019 0x2a64006471f93f2 0x1cfe2c28afa8e73))) (q (q (w 0x32384c7090019 0x190400647458f86 0x1d6e586800c8c83 0x323b0c8670019) (w 0x290c00644ab8956 0x1ebe2c28b1e8ef3 0x323dccbbd0019 0x16145b047bf9772)) (q (w 0x1f165cc800c8f87 0x323e4c585177d 0x291c006480797f2 0x216e461800c9053) (w 0x32433cb470019 0x2ec4006439b8736 0x230e65f800c9107 0x3245fc8bf0019))))))))) (q (q (q (q (q (q (q (q (w 0x280c00643a7874e 0xede1db800c9197 0x32471cce30019 0x2ad400648e794ca) (w 0x23d65b5800c91d7 0x37d2182c3050019 0x25fc00648fb8b0a 0x24862c28e62923b)) (q (w 0x3249fc5851cbd 0x39fc00649479c66 0x15602a800c929f 0x32455c8ab0019) (w 0x2f4c00649539566 0x257e4fd800c92b3 0x2b3a0d3c585034d 0x161415749758b0a))) (q (q (w 0x25fe60f800c855f 0x32008c0110019 0x4e4006454d8a9a 0x26362c28b308273) (w 0x21ea071c58501c5 0x814006487b8b0a 0x1f063e0800c840b 0x2182014c5850051)) (q (w 0x2a0400648618b0a 0x15d62ba800c9333 0x28da4d3ca710019 0x2ca400645858b0a) (w 0x12c6258800c9353 0x3223cc4790019 0x148c00640f181e2 0x120e241800c8a47)))) (q (q (q (w 0x3218bc3170019 0x1dcc00643b98772 0x5de0bb800c8ee7 0x1a2a006c4df0019) (w 0x137e3f68839041a 0x1e1c3f38a111015 0xcf452c49ab9002 0x30b24ddc8491c46)) (q (w 0x35ec4ae865b0732 0x1f9427a85690d7e 0x1f643ea87d70fc2 0x16c42d987d30f3e) (w 0x272624985c88cb7 0x36c62c89c70529 0x1c40918331069e 0xccc038824f0442))) (q (q (w 0x93e09182210662 0x4a4eac11712a1 0x3342fb81838306 0x5b471e816d152a) (w 0x277e2f58e2e8bef 0x1dc4ec803d1271 0x1ffc11f87689273 0x16c43fa423f9016)) (q (w 0x200426f801a93cb 0x15fa26fc1c303aa 0x4d20a0c5810282 0x6442dd41358866) (w 0x27a660e8cdd0b77 0x1f424f9c05f02b5 0x173a4fac01b01ca 0x30f439349f98ace))))) (q (q (q (q (w 0x1f9454d82730512 0x1f443ec87650926 0x1b2c33b89f493f7 0x1f640c287e517fe) (w 0x1d9424984a30e8e 0x273c120418593f6 0x24cc18d827f0506 0x1b042d3858b0bd6)) (q (w 0x2ffc59181e90d96 0x62c26d86b11536 0x1d9419d84930fb6 0x1f643f281850f9e) (w 0xb1c19741858fa2 0x61409081470176 0xfec5b3414788de 0x51c1a680bb028a))) (q (q (w 0x1f7464d8c4708de 0x2d2a05dc1850242 0x6143ee80bb093e 0x324c3f040bb8946) (w 0x29cc00d80470c66 0x1f4c3cf87db0e4e 0x27420a3c7d10fca 0x1b2c0c28147009e)) (q (w 0x2d9c2fa86c5130a 0x124c05d87d70fca 0x21b20a3c7dd0fb2 0x196c2f9807d12ae) (w 0x13c492872708fe 0x1041fd84070802 0x132c0c2814715ba 0x17d436586051686)))) (q (q (q (w 0x1f9424d87dd16ce 0x1f5c3a3817b0926 0xaea020c7d90176 0x16245c983bf19d6) (w 0xcd471f85d30fa2 0x24cc36586770996 0x14d20a3c5f50d82 0x9cc39381c3172a)) (q (w 0x96408a825d0702 0x6c1038061130e 0x10ac32d89570ac2 0xfdc20289250faa) (w 0x51c02088710806 0x2d0c496895d16ce 0x132c2fa86cb0d7e 0x128c3a3817b0fca))) (q (q (w 0x124c3ee80bb0fae 0xd42020c7830fb2 0x8cc3ec40bb8486 0x15a41e38b56828f) (w 0x8ce14b859e82f7 0x58a15dcb7f1701 0x159c4d24163822e 0x21dc4ae852e858f)) (q (w 0xcbe49985ce8637 0xbdc4bd43518cde 0x78627e81e087f7 0x200210bc2171a49) (w 0x197441841098212 0x60c63a8802880b 0x364c33941838bda 0x2d9a203cceb04fe)))))) (q (q (q (q (q (w 0x11644f3846f8fba 0x10ac52784f48a5f 0xe043ea87d9028e 0xefc29787610ef2) (w 0x1bfc4f3837f098a 0x13fc22c8717097a 0x4a425e452f8fba 0x14ba2f6c4590f72)) (q (w 0x279c5b38959193a 0x14be3ee87b908b2 0x14ba2f9c1290f71 0x14be2f685f30e12) (w 0x2c8c18e85a30465 0x1f940a387cf0686 0x1d944d380ff0252 0x131422c8b4b0f6e))) (q (q (w 0x1f6431786cb0bd6 0x124c3ea87dd0c1e 0x2740694233828e 0x8cc1ba89e10942) (w 0x8ce3ee84590c1e 0x276c37f44a187ba 0x183c3ee88710942 0x2ccc3c142338466)) (q (w 0x3fc4ed81250842 0x299c27f87d90bde 0x13142978459028e 0x8cc46580bf0c1e) (w 0x24cc5b787e48943 0x158451a85670c42 0x230c3e787830eca 0x12dc64e81251352)))) (q (q (q (w 0x2fc30784c5028e 0x12de22c82331196 0x12de25b83e10dfd 0x51c2e880a70e31) (w 0x1f6425087d5098a 0x1f945a587650686 0x1d8429784ff071e 0xd0e30787dd0466)) (q (w 0x167c14b80991719 0x1f6c3e783430b46 0x1d9422c87d30f3e 0xe3c3f287d91696) (w 0x8cc3b0852f09fe 0x26625b860f0fba 0xdc4b382710f69 0x1e0c36388c3077e))) (q (q (w 0x13fc2968099013a 0x14bc22c8147096e 0x232c05f87610702 0x26625087d50466) (w 0x140a119cbd51685 0x22dc11983910ab6 0x318a1a1cb4306f2 0x1f42250c40b01b6)) (q (w 0x14d40e1825b04fe 0x1b2c49687b50942 0x58a250c1470c5e 0x104c0288c63032e) (w 0x17042508381090e 0x2d0c3da81850886 0x1afc4ae842b0816 0x124c0a387d90c5e))))) (q (q (q (q (w 0x244552853482c7 0x2a9404b44a1944a 0x3841c085350ec6 0x7b2250c4a100a2) (w 0x1f443c18c6304fe 0x13c2e084a1032e 0xdd43e9879f0fb6 0x51c31786cb0816)) (q (w 0x17ec14e44a18926 0x1fc1d285710086 0xa04526805b00fa 0x58c25087270f8e) (w 0x1b144968605130a 0x124c215862f0d96 0x1f640c2812d028e 0x1f943da846f07ca))) (q (q (w 0x2f920b1cb430946 0x1b2c29c892d174a 0x1c9c27487c70502 0x124c6ff834300a2) (w 0xde43ec87dd028e 0xa765a187b508de 0x58e14e81630fa9 0x1f844eb82731879)) (q (w 0x18bc36289850856 0xaea14ec1470faa 0xa741118119023a 0x10ac31786bf12ba) (w 0x1f940a387d51686 0x1bc6ff8b428233 0x1f74249819f0232 0x11bc1bc87d9030a)))) (q (q (q (w 0x10602084a302c6 0xc74190822d0421 0x2b44634801f0b22 0x17ac48a85e10c86) (w 0x295436586bf0182 0x1f5402f842b0c5e 0x1f4c3cf80511bfe 0x43c1bc87dd028e)) (q (w 0x1f3c25187471686 0x11bc12887830082 0x4660b184930fb2 0x1f54393806f1bfd) (w 0x464518842b0872 0x51c249810f1686 0x11bc1bc87d90fba 0x1043e7878302c6))) (q (q (w 0x108450680b28233 0x51c5ad87d08423 0x162c4fc8408853b 0x1f6c3f08a0f07aa) (w 0x235c1df89ee8577 0x152c2b485031362 0xa24393804f0576 0x1f44593833d050e)) (q (w 0x1d1c12887e5053a 0x17ac0c284e10946 0x1b2c33b86c11266 0x11bc0b1821109ee) (w 0x2d0c3ec8493028e 0x1043e781190fae 0xfd408f8bac8083 0x6141ba87dd0082))))))) (q (q (q (q (q (q (w 0x27408c87d708de 0x26444ee880e8083 0x58e11782128233 0x1440308c570f25) (w 0x143c041801b0abe 0x16c466f41858a26 0x23c40df81b9037a 0x144428785b30fba)) (q (w 0x27a474187348423 0x6e460e819301f2 0x8be42081bd037e 0x29ac27982f71391) (w 0x1c6c38c86771206 0x20d4265822f139e 0x144428a850f100e 0x307449e833d1082))) (q (q (w 0x1fcc0de81bf0372 0x8be1088c6b10a2 0x3e43ba80db0e69 0x6c4dc818b0326) (w 0x24f46358851045e 0x307440b85050fe6 0x21040de81bf0372 0x1d546ad8774845f)) (q (w 0x30740c8818b01f2 0x21040de81bf0372 0x128c4ba40f9845e 0x211a0c8c0cf061a) (w 0xbdc49e88c50bce 0x307428885150b92 0xa760de81bf0372 0x1b144c2884710b1)))) (q (q (q (w 0x3e414e84930c5e 0x209c215818510a2 0x20a42d8884d1592 0x210428885150a1e) (w 0x6e460e827f045e 0x35e207cc1bd037e 0x21320c2c4cb0ad2 0x3e43ee85b508a2)) (q (w 0x353c3ba40f98036 0x24f41bd83350692 0x201c5648835104e 0x20a43ee85b5109a) (w 0x3e4041821110a2 0x144c28885150a1e 0x6f40df81b9183a 0x14da041c22f1082))) (q (q (w 0x1a446a40f98872 0x6f62d884588373 0x440dfc89f10fd 0x64c20581bd0b62) (w 0x6f63ca87870e46 0x286c26281c30405 0x264c39f88a9097e 0xe440c9803300a2)) (q (w 0x1e1c01b89250e46 0x1d40de84850036 0x14e432842118106 0x8be5e78ac90386) (w 0x108411782110a05 0x9f40de8037124a 0x1d400d87230f0e 0x4443f421180a2))))) (q (q (q (q (w 0x2494210821108b2 0x1c8c3c38193037a 0x37a0dec40b006e 0x172409e85391342) (w 0x37a4014803d05d2 0x2aac210844700d2 0x1e3c3c385b10f2a 0x115423980cf0d12)) (q (w 0x12141bb837908a6 0x8be5c884f48423 0x20c14ec8b71be5 0xaec44f807a8577) (w 0xec22d879712be 0x1e3c1ee83df007a 0x1ee2448211019e 0x1ec3c781bd083d))) (q (q (w 0x22dc20c41bd8912 0x1ec0de834380d2 0x1ee04184890422 0x18f42bf85690425) (w 0x1fc43fa85df0a3a 0x32aa0dec1a316b6 0xa9442f85610a3a 0xae40f1822d037a)) (q (w 0x33ac01a88ef0542 0x18944c2827f118a 0x1440ac88770cda 0x5dc0998df0837b) (w 0xa8440188010fce 0x2fc2108689037a 0x102c0088051019e 0x6f600d886d082e)))) (q (q (q (w 0x70c4c28a7917c9 0x10840ac88ef0c4a 0x11640de8aab0d12 0x33bc02880cf017e) (w 0x1ec52d80750036 0x2aac50d8bac837b 0x8346e041e38106 0x14042d887f50e0e)) (q (w 0x25ec55382118106 0x70c2d881e31012 0x1cfc46a88ef0542 0x6c67781bd0066) (w 0x296c24280bf00ea 0x296c4c9805100f6 0x19543f341bd882e 0x6f60de841e83c7))) (q (q (w 0x379c150c10f057d 0x1954152c7310e52 0xefc205873707ba 0x16c446987f4857f) (w 0x35c2c143a59b82 0xe9422a837f072a 0xf7c04181a50842 0x11f43e581c302de)) (q (w 0x261467d82b905ee 0x180403e82370c9a 0x108402b87cd0c4a 0x112415f8d5904fa) (w 0x200421a81e281af 0x1cac40483dd00ae 0xefc224840b01ae 0x444c9873e81af)))))) (q (q (q (q (q (w 0x200402b84350fce 0xefc224840b0e56 0x1ec20e88d507ba 0x120a0f1c1bd090a) (w 0x8de28b80291436 0xa9215fc27d0f95 0x70c17582bf0666 0xf401d81e3046e)) (q (w 0xefc22480d707ba 0x6f4148841d11aa 0x35e05f807b090a 0x5320f1c2a11101) (w 0x16c422a88e709c6 0x235435c862908d6 0x4140cf86708543 0x1fd2152c4490966))) (q (q (w 0x11240f182a50542 0x440c642a191aa 0x102c41c88370b62 0x7020c6c421019e) (w 0x1fd42d889c511ce 0x112446a81e30542 0x21842e442a18106 0xa440c682a10022)) (q (w 0x1074382888d0062 0x25cc13882e909fe 0x12141ee83df007a 0xefc06780d70036) (w 0x102c05f807b037a 0x161206bc1bd006e 0x2fc19989e503c6 0x8dc22a868905ce)))) (q (q (q (w 0x1ec224841d116e 0xba41df80cf090a 0xec1ee80d700d2 0x6f401e8083037a) (w 0x20dc0f187f4831b 0x2fc11b85b102de 0xa8622a84850892 0x1fba152ca970b91)) (q (w 0x78c2568de50996 0x18a448a84df02aa 0x3b437b86eb125a 0x2b2400d85390666) (w 0xa8417582a512e6 0x10842428449017e 0x1a2422a850308e6 0x1ec20e88b7087e))) (q (q (w 0x1a40c683bf019e 0xf41ef83dd01ae 0x1ee04181bd0076 0x35e018803b0289) (w 0x1f9a076c0830685 0x2b120b9c72b02e6 0x122403d418d8336 0x4644c887e680f7)) (q (w 0x1ccc6c184f48233 0x1154244829c837b 0x35cc0ac429d8106 0x22ec27e8bc68543) (w 0x5dc4bd8cb8854b 0x302417b88d519de 0x15842c983ff06fe 0x25b401a83df1386))))) (q (q (q (q (w 0x14415284550036 0x1ec05f80750106 0x122455e829d0912 0x13d475187ee853b) (w 0xafe2d987d6854b 0x1cfc4c98aab1685 0x1214244829d00f6 0xd0e2d987e4853b)) (q (w 0x51a1d2c5b30fb1 0x2be414e43e58b66 0x6d44c7429d8912 0x14042b08a1b03ae) (w 0x1c1c41680350f32 0x20c50489c107b6 0x122403d829d08b2 0x10fe5e78b42853b))) (q (q (w 0x122403d8b850465 0xf7414e84590a06 0x114603d8cb88467 0x166446a833310fd) (w 0xf401d83b31592 0x145c3c789d906e6 0x20c22a88b70842 0x14a40f985c888d7)) (q (w 0xcac4e7446f83ae 0x24cc625879b1b7e 0x14d429c85830dda 0x32bc2cc859308de) (w 0x1d401a801b17aa 0x22dc23580510066 0x1e5c03d823308aa 0x22d4210878f053a)))) (q (q (q (w 0x20c2288489090a 0x1fea195c07b1b66 0x1f3a228c83d03c6 0x11ae2d987d703c6) (w 0x7763e48bd503b9 0x6340ee898908d5 0x1a420f83bf0076 0x2fc069896d1326)) (q (w 0x140c195807b0892 0x1cfc2388475053a 0x77611984850912 0x11ae0b680d71311) (w 0x10fa239c03313fd 0xa7403d850303ba 0x7c402381c083bb 0x1d44c18c25046e))) (q (q (w 0x10fe04188b5023a 0x164c237894b046d 0x22d421f8bd50b32 0x34c08e818d087f) (w 0x1ec242848903ba 0x2fac21c82a088df 0x15c66d87cb0ad2 0x2aec757801b0502)) (q (w 0x4740c6846f0bba 0x34c195829d017e 0x1afc30a42a180f6 0x23bc4c5887717d6) (w 0x177402b828102b2 0xcca237cabb0036 0xecc56484758b32 0x145c20f8483007a)))))))) (q (q (q (q (q (q (w 0x11d45ea447d916a 0x11cc23e8075006a 0x2fc15082bb08de 0x11541958233090a) (w 0xa8603d848903ba 0x25f405e82cf1291 0x47421f40bd88aa 0x3a9c6ac85dc8577)) (q (w 0x522167c01b066a 0xaec55d82cf126a 0x22dc04342bb823a 0x39c07480bd0576) (w 0x122424280bf0542 0x34c0ee84550656 0x221a05ec08300f6 0x3b4022819b1cae))) (q (q (w 0x39e04188b700d2 0x2aec01e82cf0661 0xa8608e8aab0832 0x115415083fd09c5) (w 0x22d450d86f88543 0x18545f542bb8106 0x23bc0e182bb0bba 0x6c43b8cef0d7e)) (q (w 0xa84028807502b2 0x39e262845501ce 0x13941e983fd082d 0x8cc05f80bd01ce) (w 0x12240ee84550656 0x2a4a05ec07b01a6 0x2e12073c13f1d46 0x379c256801b077e)))) (q (q (q (w 0x1b2c35f8629122a 0xcfc2ef42a1854a 0x273c02981eb050a 0x26144998ad513ae) (w 0x1b143608de50c52 0x1fb427a8b330d96 0x20cc41c88310e62 0x22dc15088130f52)) (q (w 0x112407388b50842 0x2002029c08308aa 0x22dc41e8d831282 0x20c43f68a93116a) (w 0x2f402984551072 0xa74119832b03ba 0x20c05f807b0912 0x7ae434831881cf))) (q (q (w 0xa0419082dd0e4d 0x2f9429c85831c4a 0x276402886390386 0x7ac2658cdb021e) (w 0x26143268b850036 0x188431283bf1236 0x1fea0f5c88103c6 0x3b2142c7ef0996)) (q (w 0xa140f181eb077e 0x14c22a844901ce 0x8cc19581dd017a 0x2fc03d8489053a) (w 0x1f642658cda81cf 0x2aac09f8a930136 0x2f402980e70842 0xa74119832b03ba))))) (q (q (q (q (w 0x14e05f807b0912 0xf4c0188e5706fd 0x20c45b806901da 0x39e04d813e817b) (w 0x14c0b680bd11a9 0x1154244807b01a6 0x16cc04e405383ba 0x3b6244879c80f7)) (q (w 0x202c3f386a5101d 0x14a0eec7691006 0x2ab458141eb81a2 0x1154421837f1092) (w 0x19b44ca85b30b6a 0xf442280830a62 0x1d4417e83df07a6 0x7ac02987d91006))) (q (q (w 0x9144a14233877e 0x2b245ea83b31272 0x75c0f98c08848b 0x11c1898c0883af) (w 0x16e40eb8939138e 0x140c2c984550906 0x145c5558237048a 0x348a0ebc08300e6)) (q (w 0x336c0f9c9d71402 0x108445b85dd10da 0x11545c3841d0106 0x75c7578a931686) (w 0xf7c01d83d3007a 0x1214244807307ba 0x33411981eb00a6 0x75e029829300a6)))) (q (q (q (w 0x14c0eb816d01d9 0x3b621c81f280a7 0x3abc54985dd19b6 0x127445741d795e2) (w 0x122a0f9c083090e 0x4cc3f2423380a6 0x51c3ec87d70f9e 0xbc74b42378f06)) (q (w 0xa1622d8054848b 0x1360268de10291 0xa4e1bc84e10509 0x223a14ec08306fd) (w 0x20c4f142a18106 0xaee04188ae854b 0x2d9a0e0c0830381 0x20c43842cf8106))) (q (q (w 0xc4e0418b4a85bb 0x2eba18cc0831699 0x20c3db432b8106 0xece0418c9e86ff) (w 0x238a20cc08313c1 0x20c70e441d8106 0x11be0418afe887f 0x72239c08312b1)) (q (w 0x20c164401d8106 0x41e04181068593 0x22da23ac0831b61 0x20c383447d8106) (w 0x12160418d508907 0x1e6213ac08304e9 0x20c2df44878106 0x128604188b8893b)))))) (q (q (w 0x3223cc08308f1 0x20c366400d8106 0x20e0418692896f 0xd7226fc503179d) (w 0x10a270c78712de 0x17a403e8157025e 0x193c12640438c06 0x18b42fe86d70086)) (w 0x142c2b6856b0d0a 0xfbc23285810b06 0x438502 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(2,31738066279019207557824551),(3,1805979736741134342),(4,1393932703973667667987760962823637930990624785),(5,1188999232510689289),(6,1040453024655581298),(8,102816619053134),(9,1277980),(12,127242025229758921382625287),(13,1425454),(14,4239479217460481894408915371786376),(15,12765628834750780792858),(18,126454307119132),(19,10738720921),(20,1040445324517294195),(32,119309226369078),(33,500913424418549512115437231872110378491918),(35,12148154512),(36,309512515282083773737479692314),(37,123314123386405014953541657),(38,61964384996721368115658894),(41,14161666199),(42,121510666289266),(49,193138595101796551330933891078),(53,11806956639297712128032),(54,129207784415402),(60,129207784399018),(61,12215115891),(64,129205167079583),(65,98967926202513),(66,62264291878107022088200209),(67,7674777867757506666632),(68,788217349924118560),(70,127005874454574),(76,120408737988662),(77,15435522103),(78,12215115830),(82,1058448728514699406),(83,1932097572630552608),(85,127242468005662085500534803),(87,1072111387911702669827462397966),(88,1657384043412848679),(89,927841585306673206),(90,450647955630083836779513987089),(93,103916332548273),(94,7822351841238105399441),(100,977368534273679392),(107,990903529190432916),(109,10671595665),(110,16617317561419301641822435184342130694),(111,3837359667078345654304),(112,3579064710502268796942),(113,119861331779699),(114,11806479192864816627741),(115,126456320933943),(117,31738066224965565326655522),(118,37782879903088130409103377),(119,6493965560761608634401),(120,69823804848835749483831410),(122,65289816399338940839149704),(124,1657384043010334737),(128,1058466323519627465),(130,8043618172539943247899),(131,103916399558813),(132,981870484969185307),(136,19647110748206211541377038),(137,10470162465),(138,1360112928807968785),(140,12483526717),(149,544759510679549847462653173908),(152,12765709902292852555850),(153,309514329630138465305336471574),(154,2028481146123219287888522199310370),(155,8486497689285307252936),(156,842273745968218226),(158,93468018352177),(159,126456320933946),(160,911156513674562002119505051682),(163,12214255649),(166,4462655056206179555914122150412428),(168,309514329630174497402702397472),(175,1661872248266997774),(176,37782879907591732116840477),(177,1342132619454136363),(183,102816686727334),(184,18136064221712409658892305),(185,6862900449932648906799),(186,37782879903082083833339933),(187,71032878336965364289519680),(188,2398324453952106733582),(189,37782879876060487411433486),(190,2914878330609317658641),(193,10470228001),(194,309517352166097981356019933216),(195,113256207884352),(196,579393720859610154870606520352),(198,8117274542246364086417),(199,510074822127250756277165842464),(200,127555630997619),(211,6863013051470286495859),(212,194621209362531),(217,14905419600110310195234),(220,113810057846817),(222,12987489691780497276944),(223,65893320069440622446247966),(224,12081004712),(228,255045873673483133110347685906),(229,10846928735012546469894),(230,10847144912192706764806),(235,70730646931614497103020064),(238,8633913981794037268512),(240,1058472918575865970),(241,27506087995559712257204246),(245,116012369764503),(246,71946493676246668789299004826024402958),(247,940943845724080294949532033122),(249,977394928861765774),(251,1040418382992457758),(253,62870562861605474578579596),(255,1058470170803470504),(256,86441553765684210439544854),(257,29319845538254395399086094),(258,8634062612682207576178),(263,96722736381154319414001696),(264,69521315234092847494193195),(265,1342130966965354539),(267,113811266068653),(268,1058458625931337901),(276,1040455772025577647),(279,29319845736436971480891424),(280,18943669410329915909079727572120764447),(281,118761148956823),(282,64475265903537215234865257122017591328),(283,65893320177534708943863830),(285,411078048925822023393198867443441444667426),(287,579418203821215273038163435562),(288,32040223802814887383883816),(290,15772237965),(292,932341340938920081),(295,12550791327),(298,264946674421302480245042307086),(303,1193490187418746886),(304,1040432681274695731),(305,13023964324822814253135),(309,792729752825872427),(310,120407194837145),(314,824257699667894444),(316,1058459725644292241),(322,995415378645115086),(326,35892867960861675912731335517142376462),(327,12148154542),(328,113813212414094),(329,995411529951715485),(334,14228750536),(336,14564294809),(337,11289920815357093109778),(338,121510129442966),(339,100617462112370),(340,102816485367922),(341,102816619585650),(342,66497783087353573571510412),(343,6936818044912748806259),(344,102266662445171),(347,927827290380312637),(349,977397681265098894),(351,119858982183002),(352,63140865383266934065693321275441217602),(355,71633466912552109795049504),(356,8080516178031825715357),(358,542281209391555010140188172302),(359,1777868),(361,9002857884217955819673),(366,14832836817),(370,1058459725644046478),(374,468430991397347345),(378,7018003432872599576237763172302874),(385,8377647825138995449960361045000223),(386,100617461899378),(388,7969817691493806317713),(391,8523229028602338467990),(393,121510733349021),(395,1058466321506164850),(396,127007485771918),(397,124829560228981707861385233),(402,517286689366230118061172669833153459150879),(403,32644576009632064123125777),(404,129204428611630),(405,986402131404865678),(407,1878069771875745852),(417,12214829171),(424,1445724207648178236),(426,898782251401089168259009749053),(427,37781108803955435071840270),(428,15637995687),(439,1558330689396105298),(440,1049465170907709608),(441,8523350638987691802726),(445,69820078250701754777329724),(446,85770296361021),(447,121510599155912),(450,747778050270980239340666740778),(452,986402681496395916),(453,1468229558448218118),(461,115461271756914),(466,12214755424),(467,8670816494190054449266),(469,932341340804661275),(470,711647914283884559),(473,6899906535768945041562),(474,19647258389713345988214801),(475,128107802738802),(476,117108257243250),(477,11812429870),(478,2535541388329872973888874172645402),(481,24181431311140196295327761),(484,896368328807712184897381187660),(485,1585386372356235296),(486,1486246157188956235),(497,1053962173599563979),(498,12214755361),(499,1630361895557537869),(503,26901551294266455890206734),(504,12765583798204147130397),(508,129207784546474),(509,55915217450096557952253966),(514,981870487116668955),(515,3984965130020664500256),(524,121510129402006),(526,120406859235442),(531,8276094665860160089353458796740640),(538,27506087995559712257204238),(543,127007485845654),(545,14027440272),(546,1585320401323024416),(549,1058459723429658766),(552,539798076754199746246133145622),(554,14295916658),(555,120410819158130),(556,14698569842),(557,119860996235379),(558,1292566082363932698),(559,34458075608697675058839570),(560,86441110935733452277014553),(561,1059731987518848873124778450970),(563,1032479775902164654429017956383),(564,123615100291544634567647238),(565,990903529056141345),(566,86745039536134485736423450),(567,986399382491603098),(569,8523382169133691535474),(570,98967926169768),(571,15771983918),(572,1058472920589369458),(574,116562259992721),(575,13825605713),(576,9003002016999626956948),(577,129207784661199),(578,842273747042107549),(579,120410550632591),(588,1585388571379499040),(590,1067469673812541582),(592,39216931939441972540383522010923368584),(597,69520134538887693346340978),(600,309519467786282299260091490318),(602,995415928669298886),(603,986403781008228509),(604,1058472918306521134),(605,990912328639266987),(608,986403780672307293),(618,13024441748162542534688),(620,2398346975798534291481),(622,2515266406971510306941989988876316),(623,1053969320290599027),(624,11806627855084101566494),(627,14832844956),(628,1585320401054203921),(631,37782879880570134352855066),(632,15237960914989107077151),(637,282280554095039643588122443794),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(643,1932097572362117152),(655,13577290083641345040455),(657,73753035258635561605455986),(665,3837283091039662759968),(671,1661881594988331040),(672,1621353597059530792),(675,86441553675610017862246425),(676,8523418198480466337951),(678,1032495794575179479080858001434),(681,96720928442581621129281584),(685,1058460275534569670),(689,11677474865),(697,307042076882487431396084695084),(698,129207382007922),(699,1067481765285863566),(700,15906717868),(701,15906472108),(702,117269494288334069109948482),(706,126458467868762),(710,120409074057391),(714,134705409581170),(715,12550627421),(716,124808731189362),(717,134155586912370),(718,134155586650226),(719,134154512908402),(720,124258908258418),(724,129206576603281),(725,16443416690),(726,16443154546),(727,1058442131310518414),(731,213862662848566),(733,83569393803297),(734,29319366044502370287796238),(746,1751936541212688390),(747,124259512238194),(748,1769950939722170374),(749,30226429389155004641198104),(750,126456052187152),(751,14315123789751604543522),(752,1823994135250616326),(753,1842008533760098310),(754,15089887040847405711394),(756,3514655),(757,3547451),(759,1058466323049865370),(760,37782879758955350617096239),(762,12987070831177367224352),(763,96217938272289),(764,1945599024791339022),(767,19647110820264355939172366),(770,3547409),(771,130868618297737561342558240),(772,23878683261842879380979743),(773,70730204155709134499217450),(774,14462490561363849658374),(775,14765744242),(776,1860004240370647054),(777,12987070831177367150624),(778,1585320401322639377),(779,57491443542417847953778846112267059206),(780,12214755392),(781,37781330205429361757511722),(782,114859759342597481028821024),(783,990894732963119137),(787,247605237042488134778759692312),(788,3547423),(789,1040455772629549103),(790,14499591248083033849922),(791,1585320401054588960),(792,215511930290230),(793,13577366647034033479697),(794,1058472919918108847),(795,120410550640754),(799,3219755),(800,129208120057970),(802,1441204661343617056),(803,15052993570294656000066),(805,113812742430862),(806,3481903),(808,3837283081693209870350),(809,2170465435547780508135207559380998),(812,3383607),(815,114856586867443558987186241),(816,117570471193471488694116358),(817,1059731987518848873676346228762),(818,3121467),(819,1058442131243597990),(820,3350845),(821,129757607059571),(827,3547457),(828,3187015),(829,19647258430245742634549270),(830,224308023312438),(831,14647165200672710262850),(832,3219811),(833,14942313105852063088706),(834,15052993570294320398402),(835,3219787),(836,10604445729),(837,1360122824748253222),(838,30830265051111517839310854),(839,71032730740451889146880014),(840,3187019),(844,94905288935630121780789279),(846,3481935),(847,3514703),(850,37782879903082083833348125),(851,240188176272882659873069162527),(852,856720401243413320762238025787),(853,119311039037584),(854,8117414155484147163281),(855,7453272829182474403985),(857,1558361475654434842),(859,3514715),(861,120960977551517),(862,264946977058590268120166260767),(865,32644576153765396087169056),(867,120410617757883),(868,11585118278274758623261),(872,4685689757393953241241532473016346),(873,3383655),(874,129207784562863),(878,569518614619144127645485342746),(879,66196141946244982651985978),(880,37782879880555839426519072),(883,6494033124652630605969),(884,37783211994004011390222362),(888,3481963),(889,1062978720179241074),(893,35365286459720864111280180),(894,113811735699610),(895,120410080493682),(896,3984857043629607616544),(897,27808651527870649867649038),(900,124259646742642),(901,29319698108421941600968726),(902,24181431311140196295327758),(903,23879015370781403396653070),(905,127008761110697),(906,1017928977057505394),(910,1058448729051447410),(911,842273746773524594),(914,1589806406348177440),(924,115461003321458),(925,1855518784631463968),(927,981903480251269235),(930,15168348274),(941,1062978720179503218),(944,120411020378226),(953,126458133069938),(957,121509928083611),(960,134704335896755),(983,119860660609139),(984,129205234262175),(988,1017933924792713330),(990,12322780866295170981919),(991,124259512262770),(992,972894629782610034),(993,837770147146154099),(994,124257364779122),(995,3837359664877107675153),(996,842273197621723251),(1009,12323479003411378044942),(1020,113809923719201),(1027,134155586986098),(1030,8043618185727237677083),(1038,2914878330609317625873),(1053,309520072249192106574746091552),(1059,13577366647032892629039),(1065,129206643695786),(1066,8043600154838469697559),(1069,846779546565165170),(1070,1040455770481967273),(1074,842268247806033966),(1075,842274297670320242),(1077,29319845736436971413438490),(1079,1504255607157899334),(1081,113813011112078),(1082,65894058065304357106352144),(1083,3383583),(1084,309512515282083774287235506198),(1085,15435980896),(1086,15839617250),(1088,10551947470165694996502),(1089,1017928976990388338),(1090,932357836364963985),(1092,104576031409769848825667615),(1093,837722313356206107),(1096,3383599),(1097,12986944725439260139551),(1098,8486484160886587252763),(1099,2892063),(1100,29319845682374531277381654),(1101,3383611),(1102,1035907085978312785),(1104,539789007449265794708884676622),(1105,1035928531555958934),(1106,19647258394225192691089440),(1107,1058466873409683663),(1109,120960977551474),(1110,710632896440371636154793197594),(1112,3837359664879322398752),(1113,1058448728581857422),(1118,1058448728514674830),(1119,842274297670189170),(1120,37782879826509344557883406),(1121,14698242162),(1122,1441187618644942880),(1123,2482463),(1124,3732416480631746550397719739105311),(1125,120411019985010),(1126,8321900591),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1129,11142315338119512449038),(1130,10604380193),(1131,127008761389254),(1132,100615985512590),(1133,11806479192865622130736),(1134,13893181590),(1135,129758144102575),(1136,2914878327861612380191),(1138,19647258443765338347929626),(1139,124257096343666),(1140,309514328670813196232205615135),(1141,1032495794575179479632694444058),(1142,2398328957002448109582),(1143,14508844000472858901004302),(1144,1044962122311065775),(1145,19647258394216945615552526),(1146,1058472919582457970),(1147,3121505),(1148,87971601784977),(1149,126457662562382),(1150,3984965147614729855008),(1151,37781330205425513064038426),(1152,1053962167894270027),(1153,3514721),(1154,2892097),(1155,1445708812874547232),(1156,29319845686888028321480733),(1157,24181431311148993462222862),(1158,31738103154494604124217358),(1159,1292586425543950368),(1160,3121473),(1161,1589806406616612896),(1162,3383643),(1163,2892123),(1164,2842939),(1165,3416379),(1166,120407194779762),(1167,8117414156033902870561),(1168,15435980864),(1169,981897974974726225),(1170,127007553347786),(1171,423402998674928286149736914961),(1172,3023135),(1173,579421832443497172223551340570),(1174,3547439),(1175,11745468561),(1176,1040432131183337622),(1177,3416445),(1179,113812004143263),(1181,14315123807345938333762),(1182,98967590600828),(1183,1035947774888296563),(1184,37782879826512643830841361),(1186,96718677547955176427749399),(1187,120408335835250),(1188,12617998514),(1190,102816283885727),(1191,102816619421810),(1192,96217939001494),(1193,103366643867762),(1194,37782473903561930608689177),(1197,19647258394225192422604814),(1198,3383631),(1199,842273747041992818),(1200,3416411),(1201,129204361732241),(1202,114363102470286),(1203,23879015370789649801011222),(1204,12765556771658043711519),(1205,14832607381),(1206,13960339654),(1207,86871082672158),(1208,1044962120432017583),(1209,1040432130981970062),(1210,8560262128888095883379),(1211,927828391099752463),(1212,113810125070481),(1213,19647110820264355939139598),(1215,1058473471284396146),(1216,981897974974750798),(1217,113812004274351),(1218,3481969),(1219,12322785372643577421855),(1220,10604478497),(1221,14631010397),(1222,842273197286178931),(1225,14295900304),(1226,3383659),(1227,37782879903070538155925530),(1228,124259109847154),(1229,19647110820272602746191886),(1230,792727553399988360),(1231,3984978662262573498410),(1232,119857371389982),(1233,13577857593819712462896),(1234,37782916774043986778521632),(1235,995408780903792754),(1236,129207314391154),(1237,777497074875284440977139712047),(1238,247607957310063223078939590662),(1239,129758144364751),(1241,11142315338119445266446),(1242,19647258394225192691040270),(1243,4612167954170420625456),(1244,2535566149851590330361577338167328),(1245,70725702582641667231645744),(1246,6863008486290155315225),(1247,15772434587),(1249,15772434575),(1251,96218677321870),(1253,13356005718149586182223),(1254,3416427),(1255,1711436585058926652),(1257,118761148981398),(1258,96217939026070),(1259,1657393389530382384),(1260,127007486197902),(1261,13960339611),(1263,1950152650922614810),(1266,126456320385082),(1267,120410617782426),(1269,837728358858350635),(1270,708167594758010030823435526176),(1272,129204361674894),(1273,10551893411576601034759),(1275,87971601793169),(1276,1711498158918238268),(1278,29319845722916825407553568),(1282,123617277192009961460531234),(1285,6715263390866586460175),(1286,1040451924406165709),(1290,124807925784691),(1291,27808651491856696322809878),(1292,1072082975572320985181528924174),(1294,14765744338),(1295,827030392408090240864179445774),(1296,127005875372078),(1297,1630371791766306890),(1299,37782916774041237999403034),(1300,309514329630138468605683433504),(1301,1049465721267347609),(1302,1103511113872875695),(1303,579410950266383153657041829919),(1304,29319698112917294823981070),(1305,4612172457219889520669),(1308,127007687565462),(1309,12765709902292852490266),(1310,240188176272918688670088126495),(1311,29319845736440270149648410),(1314,986402131606118542),(1316,1657384043413250121),(1320,29319698112943136233275424),(1321,8707854109071897649292),(1322,29319698112917294823981078),(1323,1657384043480358991),(1324,3984857043629607682096),(1328,1657384041802375185),(1329,126457662300183),(1331,127008090243279),(1333,11806479192865622130720),(1334,113810125045910),(1335,1657384041869484079),(1338,4612203982417885093917),(1341,37782769146048201573662752),(1342,1035913683047817277),(1343,113808983597131),(1347,128105655492774),(1348,12282282137),(1349,134155989614649),(1350,13577290080341602082863),(1351,8486331036855090659496),(1352,1562802403186180128),(1353,126458468417626),(1355,128108541313191),(1357,4612122915974116933661),(1358,927828391167139870),(1360,100953275647418391828496463),(1361,1855536377958367264),(1364,12986944727088460570656),(1367,10201727009),(1371,69520097298577837082927136),(1372,31435650374691410231549984),(1373,1035941726299537583),(1376,37782879880570134554337340),(1377,4612208486017445355549),(1379,3984965138268276998214),(1380,127558852821199),(1381,114363102503057),(1386,1657393389530579024),(1388,10067058771),(1389,720663362023931937),(1391,122407096840658888262115334),(1397,282280554205729115229634494482),(1398,2744641),(1400,15436529760),(1402,1711436585663029340),(1403,14496194631),(1406,1558361475721682970),(1409,15503999177),(1410,1801502528748806162),(1411,6715317473095985897526),(1413,129208120115407),(1415,127008090169494),(1416,118760544854169),(1417,10671480878),(1419,827043686533867342118183862342),(1422,31738066224962816010682402),(1426,240188176162134630989832650777),(1429,129207382007967),(1430,129207382007995),(1433,29319845686869884500394006),(1435,129205234262173),(1436,127558852821063),(1439,1657393389329195085),(1440,15089887047994768236578),(1441,15436529779),(1444,63474139989883294159470606),(1449,454634856505781752285016908601761049657410),(1452,8560329705972183711912),(1453,11806479192865622065184),(1454,37782916796570231252451357),(1455,1058448728716075162),(1457,1585386372356243488),(1458,12282380441),(1460,15503794326),(1462,14020088509201847689301),(1464,12323397934212723630154),(1467,7674566196924947480712),(1470,102816485294234),(1472,1058449279075868826),(1473,309514329630138468605683425297),(1476,282280555164973319511150526504),(1486,10551947455322220896270),(1490,1360178899908419598),(1491,19647221500734295821754394),(1493,103915862761628),(1497,100617260572822),(1498,126457931743382),(1505,1040432681274695830),(1510,15906611372),(1511,127008761307302),(1514,1040455772629549230),(1516,129204025663563),(1517,11031603344631304355874),(1518,995409330659524750),(1520,11806208971389616259097),(1523,9003047054645235482792),(1527,100617059295386),(1528,927828394320977935),(1531,19949416053143706691321862),(1534,7600896314770914394139),(1537,11812593830),(1538,1504255607157899278),(1539,113254932553775),(1541,927828388952268815),(1544,837768498281513018),(1545,96768768688283),(1552,102816753819818),(1553,101716571013289),(1554,842269349196808334),(1555,119857237205085),(1556,87421577068602),(1558,12322906976431257542726),(1559,12322906976431257542670),(1561,986391685037899935),(1562,103366643679391),(1564,1053929182612791326),(1565,972892980448051352),(1567,129207382007965),(1568,8670960626968637456412),(1569,4612167947022185652241),(1573,981871586695684126),(1575,127008761045161),(1576,1058472916629209118),(1578,1053955570891857998),(1579,102816619421838),(1584,65288783476248604570755208),(1585,7600878300365559554063),(1588,12765561280206010277919),(1590,874040981626041832441477595162),(1591,1044962120432017454),(1592,1445724207044067388),(1593,37782879903088682245521440),(1595,11812593819),(1596,129208053096635),(1599,127005875363889),(1602,1058442681200779430),(1603,101167352135833),(1605,124806650757288),(1611,37782879903081534144643101),(1612,123615100178952994213257234),(1614,129207314825403),(1616,842273747780321437),(1618,122406174417886809864421391),(1624,1040432681274720431),(1625,13960339627),(1627,126454440845342),(1628,126456052301854),(1630,124806986391724),(1636,981897975645864011),(1637,96218407903275),(1643,225322920576877649162462814222),(1644,100616052662414),(1645,15436529788),(1646,98967590600800),(1647,1035926881885814886),(1653,1441187618913378336),(1654,11806208974138932191257),(1655,9664077871),(1656,197919140020263),(1657,101716973568151),(1661,2398328957001978265617),(1664,127006881996969),(1666,100616052662417),(1668,10551749296938616569873),(1669,86441553675605619815735313),(1671,122408351372412926619615298),(1672,123315045737123898500644930),(1673,129207784661167),(1674,747805852612901954708832616486),(1675,6863017558368784269427),(1677,13578388964699202461728),(1678,1288112508703596570),(1680,129204428857489),(1681,12987070831177366765585),(1684,7708172341677700124820318760296474),(1686,1292586425543942176),(1688,1657522581810946093),(1693,129206173704365),(1695,52174511276858908223245567086349860904),(1696,555396320233986056471815510634630555992130),(1699,86441553765684210439553055),(1702,11142306355109513519118),(1703,103366643802269),(1706,842272098311438490),(1709,102815008792729),(1710,113259362132049),(1711,103366643785885),(1712,1002758937318736161087940681743),(1716,127558851551271),(1718,10551893420373096783894),(1719,824254950418817166),(1722,129758144454826),(1723,927820692370874383),(1724,32644576212319888159924256),(1725,3984965147614998290464),(1727,3837359667078278545440),(1728,104576695564622343550132250),(1731,29319845682384428492775456),(1733,309517351944682983435171766286),(1735,1059696320886729280101571313679),(1739,584374197137547170308611612812),(1740,66196547657538609962229900),(1741,23878388113937700028153887),(1747,1053962166686457949),(1750,981870487184056384),(1751,37783211989518006096617498),(1753,100066162270238),(1755,10551803340134145040398),(1756,3579078221848289452046),(1757,7600896314764337471503),(1758,579412158749192656499387793422),(1760,128658296430698),(1761,10551974491763392094230),(1762,129204831371294),(1764,981863890114289745),(1767,126456052252696),(1770,927827291655610446),(1773,128656685768782),(1774,14020579451587936239676),(1778,981886981669904411),(1780,127007486197905),(1784,1053944575707963435),(1787,127008090218646),(1789,15436054643),(1792,111527207249060129654824974),(1801,129206576603295),(1802,37782326473739374294351901),(1803,120407261962385),(1807,12282232991),(1809,15704367200),(1821,15772278959),(1824,14020088504803062931516),(1826,463043377573595008880301309966),(1829,8486340044054076768371),(1830,1661864000386097184),(1833,113260301500449),(1834,1035914782559707169),(1840,15772434607),(1842,126457663250569),(1843,85768417288256),(1845,842260002139545633),(1846,1504255607157866510),(1850,120410416078998),(1852,120960977576123),(1853,1657384043480096815),(1856,777488611213829415970521333810),(1862,837748699890663473),(1866,1414215499172503602),(1871,1032512722968162813316231036954),(1873,27808651527885493341773846),(1874,15435563063),(1875,15436529728),(1879,128658296979562),(1880,128653464518689),(1884,126457663111246),(1885,282280554095039643588122443799),(1889,87421711753249),(1894,114856586921469712085499963),(1899,97019654687312215718232095),(1900,14832845001),(1901,10671595673),(1904,119857371365409),(1905,95662813470735),(1911,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5404f825f0015 0x5640ab807f0346 0x18a43028a1904b6 0x13d402186f7125a) (w 0x732005c28109d2 0x178431d851d05c2 0x68c00a809f03ca 0x5640ab807f0b06)) (q (w 0x18a4302898504b6 0x2c36586c5125a 0x288c40f400b8502 0xd8c32489cd002b) (w 0x1474002404386ce 0x1bac0ac857f05c2 0x288c37289950c52 0x10c12d881f0ad2))) (q (q (w 0xda41b5836706c6 0x14c6fb404386da 0x1fe249807d94ce 0x25a2097c2cf00f9) (w 0x4c20e6c36506c6 0x2062098c36506c6 0x2fc59941e58b6a 0xeac3c4424d854a)) (q (w 0xd941b181cd0966 0x1e240c0881484bf 0x5b461a82a58ffa 0x8241a2814086d7) (w 0x181c375835d06be 0x15a437289950cee 0x1e941b383631446 0x207c1b6c5b504fe)))) (q (q (q (w 0x20521b5c7fd06d6 0x1c444eb89cf09da 0x288c1b689950dd6 0xd8c1b58335103e) (w 0xdae3fe827f06ce 0xfe21b6c0bf0839 0x19043a2829d044e 0x79440d83ab89fa)) (q (w 0x7963dd836b0b66 0x7943f485f1103d 0xfe21b5c7bb04fe 0x1d1430d829d040e) (w 0x206c32084fd103e 0x16cc3fe827f06d6 0x1fa43dd82d501ce 0x13f45ea41e583ca))) (q (q (w 0x13961ee832a86d7 0x1f41c884fd11ad 0x21bc51188111036 0x4c435a869d0de2) (w 0xd9c1b18361103e 0x13b62da88190b66 0x78627e81e10f71 0x1f40378a45059d)) (q (w 0x21bc31988110e5a 0x1b8c4ca869f0dd6 0x1ff40f0881b1446 0xd842768813103e) (w 0x16cc16a836706c6 0x20540f285b51032 0x1dac1068ba683c3 0x4a408f89890fd2))))) (q (q (q (q (w 0x206c3fe80ff024a 0x1c4c1f081fe83cb 0x13b622c873909fa 0x1daa282c1e10fa6) (w 0x26a43c487e91b86 0x2ed405f80d1062e 0x7843e98459102a 0x5600a881a862f)) (q (w 0x18a42058367062e 0x21bc34d89cd0d42 0xc5e1b08363102a 0xd9c18b85050029) (w 0x2054437869b139a 0x93218bc36106c6 0x276c126c4c50842 0x3fc09287890302))) (q (q (w 0x20543fe88a70bde 0x141618b881108b2 0xe243dd827f03c9 0x47c3c48989049a) (w 0x1bfc07f8125005a 0x204428283dd143a 0x20543fe8459062e 0x936068891c83cb)) (q (w 0x8ba18bc4c51439 0x132c117c36506c6 0x205440f842b0b76 0x204c3fe8b650022) (w 0x7843e982ab03ca 0x1e2415284348a0b 0x1cb45c1881e8a1f 0x106c210847d102a)))) (q (q (q (w 0x1fa40f288130ffa 0x143a288c8110a0a 0xd941b1805100e6 0x14143f481e51026) (w 0x2fc0f1450f9022 0x1f042468789054a 0xd941b184550936 0x14143f481e10fa6)) (q (w 0x1442152c1e51026 0xa94408850f07be 0x3fc46c8788854b 0x1b8c35b84b3039a) (w 0x206c10685590a1e 0xd941b38363054a 0x79440985050fd2 0x1daa152c1e10fa6))) (q (q (w 0x3fc0b686b708c6 0x2fbc0b4825f13aa 0x14143f487fd01a2 0x1f4c40881e51026) (w 0xd8c00a425f83c2 0x1ad43788e3b06ce 0x1fa412f8789039a 0x20440f288130a0a)) (q (w 0x1eec03a82a50f76 0x25ca00ac811054a 0x21bc40a425f8c96 0xd840e686b50d3a) (w 0x1fa40f2881306c6 0x23620e6c0150a0a 0x1a6c4b084b301fe 0xd8c1b0881510de)))))) (q (q (q (q (q (w 0x204c0f087d306ca 0x7343c4801503ca 0x2054098881e839b 0x14420a869b12c2) (w 0x7944098015039a 0xa3200ac36306c2 0x124c5f787bb04fa 0x65c396842d14a2)) (q (w 0x23640b2805102da 0x3443fe836306c2 0x73608b81e10fa6 0x206403e849309d1) (w 0x9f405786cb0b62 0x73440880770f76 0x236402880150ffa 0x5940cb872d02da))) (q (q (w 0x7843e980d1022e 0x14462b41cd902a 0x21bc13f86a1015e 0x3443fe836306c2) (w 0x93c3dd81e10fa6 0x21bc576806a83cb 0x20440f287e90676 0x16c440c836306c2)) (q (w 0x1ff40e6876b0316 0x5440a81e10fa6 0x542d88819087e 0x62e0f087d301a2) (w 0x73600a85b11031 0x10d405f80510631 0x6041b2836303c6 0x20543fe818b0f12)))) (q (q (q (w 0x40424341e5839a 0x73403e89d9124a 0x1fa40f2881307b6 0x2da41f0846e8203) (w 0x40c409876b03cb 0x2fc387843501fe 0x404408896700c2 0xd941b183610fd2)) (q (w 0x1ff40c587890302 0x2ba080c1cd102a 0x1ef403086a104fe 0x1e240c0836306c2) (w 0x1f4c40a87fd0316 0xb74492428d83c2 0xb7625f82a580fa 0xa34408812907b6))) (q (q (w 0x28e2080c101039a 0x5419dc07d01c6 0x4041468811039a 0x2c2c6b688108203) (w 0x8bc35c84210c52 0x1e240c084cb0262 0x73440a87fd0316 0x259a098c101017e)) (q (w 0x1e240c0836306c2 0x8be40a87fd0316 0x229a098c131103d 0x4c440983db054a) (w 0x2fc117881103d6 0x7340f087d30202 0x14e42108ab88203 0xe44564849312da))))) (q (q (q (q (w 0x62c3c4818100fa 0x140c0e688150ffa 0x10a098c0150202 0x62c3c4818104fe) (w 0x204403088150ffa 0x1e24080881b0262 0x332c2c140438316 0x25744e686eb0ab2)) (q (w 0x2044437842b0d36 0xd9c1b183610722 0x14e411481d5102a 0x542a5850311e2) (w 0x10c3dd81e10fa6 0x10544084101839a 0x8944b9805100ea 0x7843e9836306c2))) (q (q (w 0x73402187bb0d42 0x21ba098c1011036 0x160a0f5c36306c2 0xd7c15980eb0856) (w 0x9cc23a835d0672 0x22f413787e9034e 0xda43d2805112e6 0x145c3fe87890302)) (q (w 0x4c433b81011036 0x7540f5895d0dd6 0x205402187bb039a 0x540f087d30316) (w 0x7041398c84834f 0xbdc161830b06be 0x56405f89311786 0x62c3c48181034e)))) (q (q (q (w 0x1f4c0ea88150ffa 0x73402187bb03c2 0x18a433b81011036 0x83c3e141a78262) (w 0x60400a8bc305ee 0x20543fe818b0f12 0x73402187bb03aa 0x40440d81e10fa6)) (q (w 0xa2080c1310cee 0x40405f815900a2 0x4c431481a71022 0x5402187bb03aa) (w 0x1ff40c587890302 0x73440a81e10fa6 0xa61c7829c802b 0x3262021c4eb1439))) (q (q (w 0x17d2080c0150182 0x8fc4074131912e 0x62e205854b041a 0x27c00b83990d19) (w 0x18438580e11462 0xa7200bc0150856 0x2940ed409f88a6 0x2df40e041a7917a)) (q (w 0x73611180a5184a 0x10620cbc1971a09 0x5520f0c4e308e2 0x15144bf41eb88ba) (w 0x21246a7837c841f 0x26f43a44223866a 0x1b2c33b815106be 0x1c9430a422f8bea))))))) (q (q (q (q (q (q (w 0x11e458741938326 0x1154246423f853a 0x8fe23c823f051b 0x11fc6778bf10d1d) (w 0x1c4c47381c08567 0x24c15942c389fa 0x83c0f881f502d6 0x13f44e189bf0382)) (q (w 0x228438187ec8127 0x7c42038c0a83e3 0x262c4c48119020a 0x14e40b582ad18a2) (w 0x6dc2d68b590b3a 0xb0c44184490126 0x157400d856707fe 0x87c1138319134e))) (q (q (w 0x270c01783d9044a 0x8fc1fc8207137e 0x8fc1fc88c309fa 0x35840aa402f89fa) (w 0x1f5a049c01502b2 0x11f42d441f18132 0x122c03486aa83eb 0x1f2107c41f082e)) (q (w 0x89c03c421f8946 0x8fe12888a280f3 0xd741ad81e91a7d 0x29aa156c6770bd6) (w 0x194a159c4cb120e 0x5400342c3802a 0xd8600a85e0800f 0x13721b1c0150bc5)))) (q (q (q (w 0x5433f4365802a 0xda600a868286cf 0x1a121edc0151275 0x543164415802a) (w 0x10b600a85d4882f 0xb0221ac0150bb1 0x5437d42c1802a 0x117600a8b52887f)) (q (w 0x11a2231c01515bd 0x545fb4469802a 0x72600a81c888e3 0x344223cc0151a1d) (w 0x544dc4487802a 0x138e00a8d4089bb 0x26b2274c0151949 0x543304505802a))) (q (q (w 0x144600a85728a1f 0x12a0f6c01503d9 0x54181404b802a 0x144e00a85da8607) (w 0x18a28ac0150c8d 0x5409a4063802a 0x109e00a8426826b 0x15f2004c0150011)) (q (w 0x5406e452f802a 0x2e00a800a81bb 0x184200ac11d12bd 0x39a298c66d01fe) (w 0x53c08240e785aa 0x14de0918e6a820b 0x130a0bfc17f064d 0xf740928e7500a6))))) (q (q (q (q (w 0x200c02b800a864f 0x2e395880b0f0e 0x21ca2acc3dd0dfd 0x15762ac803307ba) (w 0x1f9c3fd86e10fed 0x11643bd8a1c8abf 0x34ec373456d8ab2 0x33c0ce844b17ba)) (q (w 0xa7438484ff0832 0xf7401980390ada 0x116408f8a1d0aba 0xcc4ec83270ab2) (w 0x1e3a0cec3dd0ab2 0x10664018733076a 0x203c39e83b50f35 0x1ca45ae87208897))) (q (q (w 0x23944ec82108ab3 0xf743c387850abb 0x49401980ff033a 0xed42ae87288adb) (w 0xcc07f819d07ba 0x15821daccef0ada 0x202c499858b13f2 0x15c106862106ae)) (q (w 0x1cac3b481711a12 0x33bc2b683b50fce 0x4640ce83dd0896 0x5c6092803901fe) (w 0x370439b894110bd 0x108449089e50b62 0x6c4b983891c76 0xcc01c819d02e2)))) (q (q (q (w 0x16c436e402d805a 0x25cc439829d004a 0x3fc0ce83dd110a 0x23fa012c0330072) (w 0x8443fa885f04fe 0x3fc1ee85b113b2 0x9400d819d0066 0x27644044025805a)) (q (w 0x6741ee80250b62 0x9609289890066 0xf744da82dd0421 0x6c6778173033a) (w 0x144034807300ea 0x139408c80250ff2 0x14c7254025804a 0x5c603a832a805b))) (q (q (w 0x5ce012811f07ba 0x12dc1ba838d041d 0x674016820f87ba 0x52416282b0805b) (w 0x87c2e3819f05de 0x30fc02985031592 0x83c034802b00e6 0xb44ec807d054a)) (q (w 0xf74012811f02e6 0x10e44014025833a 0x37ea005c72b0016 0x370400d800b0dc2) (w 0xd40dc8331066a 0x1314193832b00d2 0x12fc0ce82a518f2 0x5c4012812907ba)))))) (q (q (q (q (q (w 0x2e1ee80250252 0x1f3c3f289410e4d 0x1f62012c7e10fa2 0x1f3c3b287e502ea) (w 0x3943af402d8fc2 0x1c9a029c7870f36 0x2d0a0b8c7d90c2a 0xf7437f84bf054a)) (q (w 0x39c04c41738016 0x4a400584830a02 0x2d0c3dc417582e6 0x5cc094800b033b) (w 0xcc4ec817509fe 0x562005c3dd02e6 0x116425e4173817e 0x9f402d825882eb))) (q (q (w 0x38044868582841f 0x391407f85fe8423 0x203c15582f7119a 0x9f63fd801100c2) (w 0x2fc0e188cd11dd 0x18413e88bf10ce 0x212213ec7fb0022 0x6a158c80f0302)) (q (w 0x184008427d84fa 0x55c02888b30036 0x2061558080858b 0x21dc04082c50f35) (w 0x90c07f835b0cda 0x8741d3895f066a 0xc5413e4081901e 0x240435985a0843b)))) (q (q (q (w 0xd7413988b309fe 0x21dc41e89610cda 0x5542c680330c42 0x88419a895f01fe) (w 0xbbc4a98cb1017e 0x9f610e880f0556 0x2ed441e89010d65 0x245438f8931040a)) (q (w 0xd6c33d866d017e 0xcb44af833501fe 0xc2c49e82150102 0x102c13e82f7060e) (w 0x4410e880f0556 0xd3c0918d548103 0xc2c49e82ab12a6 0x816040879b060e))) (q (q (w 0x88400d88cd1149 0xcd40918333040e 0x81443389530386 0x203c15580810f36) (w 0x5b4155894c8103 0x20604082b10f36 0x462102c3690db1 0x336210ec123022e)) (q (w 0x185439e427d80e2 0x239c04188491316 0x57433185b11206 0x3fc27f827d02da) (w 0x1c44b9885f043a 0x45c63b880f0072 0xac609187fb024a 0xa9c0ae830705dd))))) (q (q (q (q (w 0x31dc2b082471916 0xec2b28501138e 0x9f401c807112e6 0x17dc04440718562) (w 0x48c3fd880f0fca 0x8ac575407180e2 0x1abc14a415d83d2 0x17d20f4c2251a76)) (q (w 0x27ac405422b8096 0xa5627e888284fb 0xac63f381810f09 0xb163cd8181101d) (w 0x3f618882a101f9 0xb3216ec29711d5 0xc9e03083118856 0x233a195c5691af5))) (q (q (w 0x22aa196c4cb121e 0x8946ba4357898a 0xae41d080ea86d3 0x1afc1ae835f0c5e) (w 0xc3c5e143898cda 0x19a40d6834a861f 0x132c264804b01ba 0x19e41ed41ad8186)) (q (w 0x104c208838b0782 0x6b427a86bf12ba 0x3641af835b0506 0x18a446781590186) (w 0x36e424b84950cee 0x144452b41ad8856 0xe9e14382830a82 0x160c2c082390711)))) (q (q (q (w 0xc33683a706ba 0x1b5c0ab838b10ee 0x105c26584a90cf2 0x30bc55484f507b6) (w 0x1b2c37b84130822 0x125c24a81ad0d42 0x14442c040038856 0x6b635086f7185a)) (q (w 0xbfc06c88810695 0x19dc314835d06be 0x24a40aa4239835a 0xd8c2a0810d0b06) (w 0x8e40d581af0202 0x19e433486d70716 0x1324297804b082e 0x125c24a84cb099a))) (q (q (w 0x6ae001805f0856 0x6be27a89170c2d 0x2ae05680ab0c45 0x372056c10102a9) (w 0x7b436542398186 0x200408787e68697 0xe9e21a860c8717 0x27da1dac915095d)) (q (w 0x1f21e0c3151852 0x11ba0f9c31903e6 0xf6469d43dd87ae 0x123c0718490886b) (w 0x11be72a88428897 0xac43f744918b6a 0x9c40fc84748563 0x1aec4c4426f84de)))))))) (q (q (q (q (q (q (q (w 0x51c0678b6888eb 0x269c2d885b308de 0x1a24189800b023e 0x212223ac4751312) (w 0x2dc05d42c5858a 0x12de022818d0292 0x24404783a9096a 0x3664150829d0046)) (q (w 0x5b4022803707ae 0x47c46a89890d12 0x2aba1ebc98908ea 0xf5c136816d1c2e) (w 0x4941eb816d15b6 0x11f420d426d87ae 0x60c47c811287af 0x12d606d847582da))) (q (q (w 0x11d425a8ec3155d 0x12d613f85f088eb 0x258444489a10959 0x133661683c70d36) (w 0x116c272c3790881 0x13347588511805e 0x9b477082b10842 0xea41c983811ca6)) (q (w 0x112423a8689019e 0x1574251848c8abb 0x157623a8689019e 0x11022b2c4a30d11) (w 0x3a4077456d87fe 0x214c0c684b7006a 0x21f4335844107fa 0x2624022868902da)))) (q (q (q (w 0x15b4244829511aa 0x11d41d483930aba 0x3bc288848c81df 0x9b42b283a90726) (w 0xa1c28240ef88ea 0xb5c10589f314b2 0xc7c41f878f1c46 0xf1c19e8a3b063a)) (q (w 0xa5425389ce852b 0x2584499848d017e 0x1a6c22486290bd6 0x3ac461684cd0d42) (w 0xb1419e856501de 0x9b477082b10842 0x51c1c084751ca6 0x11d42b240ef8aba))) (q (q (w 0x129e22a848a852b 0x33cc63045058b66 0x3ac2045c0830116 0x99c1e381db0de6) (w 0xffc07f80390966 0x8c0748441028a 0x19c045808f0042 0x114729868902da)) (q (w 0x7da133c8d51312 0x1a62220c9a11582 0x246c33688db05ae 0x804310887704fe) (w 0x82c14385de8967 0xa6c75889bb085a 0xe447a82d70532 0x35c4f98699063e))))) (q (q (q (q (w 0x3a431485eb028a 0x22c133808f0d72 0x20fc259801b00ce 0x11040c0810f0f56) (w 0xa1407382c5067a 0x3b84210816d0e7e 0x2c440a38e5304da 0x23544c480450d12)) (q (w 0x112424780bf0562 0x3bc23a82950916 0xa5458881470a0a 0x3be23a868901de) (w 0x116c24680cf0c31 0x132c162418184da 0x6043ad8eb10d7a 0xe4c14e83f507fe))) (q (q (w 0x1a2421083810752 0x200c7298ee10562 0x11d4077878704da 0x2b047584181852a) (w 0x4ac1ff83350eb6 0x8c074829d01ae 0x6c028808b011e 0x1ae4314820102b6)) (q (w 0x5b416284cb18d2 0x200c7298ee10562 0x11407787870716 0x11d434488d51312) (w 0x123c05f826d00aa 0x60414a848b0892 0x2c440a382b10136 0x11d434482950302)))) (q (q (q (w 0x9b414a81810e7e 0x22c1bb84e48117 0x33c04d81468117 0x1f423e82b10772) (w 0x2354344843d0542 0x11bc2d8808b08ea 0x235421e82a100fa 0x22e23a808b0d12)) (q (w 0x35e22a85ab0b3d 0x252077c06f0035 0x4ac0c680bb0066 0x16d40a3415b808a) (w 0xcc25b4181819e 0x63602280970122 0x6e41c98181091d 0x63401184a308de))) (q (q (w 0x22c46a86891312 0x56a0c0c47502da 0x76c0748271051e 0xe41c98b11091e) (w 0x60404a84b713b6 0x9b40c680210046 0x262402286890946 0x11d40b6808b11aa)) (q (w 0x11ec0798be682b7 0x21c14e81e10042 0x56c76c81371596 0x128c46a898904da) (w 0x11d40b6808b0d12 0x25d41ac87c2810f 0x3ce0678b11061a 0x15409bc5b3028e)))))) (q (q (q (q (q (w 0x56e043826d00fa 0x33c1868a2b12e9 0x76e24084a68303 0x76c14e85770811) (w 0x70416882cb01ee 0x23d401080230486 0xcc01c8091012a 0x5b40a2846b0256)) (q (w 0x114043826d0116 0x56c23a88d51312 0x3a40c640f7826e 0x56c46a808b02da) (w 0x3a623a898901ee 0x8404b81f901f5 0x92c529809481f7 0xa7407d81c10176))) (q (q (w 0x5b4074848f071e 0x235402280870116 0x3dc05c80b702b6 0x365a043c4751312) (w 0x8c0e0829d048e 0xcc04880950042 0x2dc05c8087123e 0x2354022815b01ee)) (q (w 0x22c23a816d1312 0x92c2bc40878946 0x11d404386888117 0x18dc01b8b76810f) (w 0x5d437f83130046 0x2624344816d0242 0x1242011c08711aa 0x47438e81470756)))) (q (q (q (w 0x11ba074c0871312 0xa742da84a1071e 0x25c20481fd0542 0x2e400a814702da) (w 0xd340e080210c3e 0x6e402a891f069e 0x11408e8023007e 0x235434480871312)) (q (w 0x24cc7208802812f 0x30bc0bd869b04fe 0x3b842bc80970842 0x1abc00d80e91d62) (w 0xd3c19a8e5300a2 0x6e402a891f058a 0x11408e8023007e 0x25e4c4808711aa))) (q (q (w 0x2de05b834d0285 0xcd44d089b70589 0xf1c485891f00c2 0x2e423e8e5300aa) (w 0x9cc0fc8421003a 0x704010899d0122 0x86c11080350036 0x3ac40118ee1040e)) (q (w 0x235402280b701d2 0x21c3448989023a 0x2e400e40f782da 0x23c1f181f908fa) (w 0xa72047c0210122 0x15405c80bd071a 0xd3c0a48143009a 0x25c01b808f0382))))) (q (q (q (q (w 0x11407480b701ee 0x21c0b68023023a 0x8e46a89890d12 0x2624043834f1abd) (w 0x4744c68022811f 0x70418480871312 0x5b434488d5011e 0x262408e80b70aca)) (q (w 0x25e0b680870d12 0x5b41d8830907c9 0x2f601188d50d12 0x247c1918c8707c9) (w 0x2e405e829d07fa 0x267404881f9003a 0x7040108097006a 0x21c0b6811d016e))) (q (q (w 0x8c46a89890d12 0x262446a8045011e 0xf0429b8164803b 0x5b40c18113019a) (w 0x2aba010c087003a 0x740108d5b01b6 0x1164166401d810e 0x20f454d88308043)) (q (w 0x6a011c76f1002 0x309400d4045842a 0x23e052801a810f 0x6a048c33906b9) (w 0x115c4cc4097839a 0x2de4458830814b 0x2f605b88ff1091 0x3a60d281a304b9)))) (q (q (q (w 0x2f0a07bc62902b1 0x9fc12d40fb84de 0x75418780fa8227 0x4ae05f802e81f7) (w 0x2fc09bc05101f5 0x1fbc6c087f68287 0x56e05f86d0828b 0x982003c0071609)) (q (w 0x246c43c869905ee 0xcf40ad88810c42 0x1d412f415b821e 0x50c518416d8722) (w 0x8944b9414394aa 0x28c20c6c0670307 0x10403e41b980a2 0x10ac1c48582839b))) (q (q (w 0x1c3409b801a83b7 0xb5428b83c70462 0x3ec00d4137821e 0x7e62cc8b4883c3) (w 0x7f6284850b0afd 0x1bc18c81f301a5 0x7ce0ea87c280df 0x80621184d709e9)) (q (w 0x179410ac04b084d 0x76a10dc20105fe 0x6ec33341db8dd6 0x19b404881da8377) (w 0x6e621081b88123 0x47c25e83dd013d 0x76e24487c2813f 0x552118c03d12e5))))))) (q (q (q (q (q (q (w 0x230c4b9424788da 0xb340288dbb0036 0x97e3f5814f08b2 0x6c030827f03d9) (w 0x31e063815884c3 0x177a0d1c1a30d15 0x99e087850f1066 0x1a620c9c2890325)) (q (w 0x226c48a8933064a 0x9b619e866d0cde 0xa72142c35106b5 0x842147c47d12ca) (w 0x4f214ac27f00c2 0x13142ba4299840e 0xa1c120429b888a 0x2d6c67582b50506))) (q (q (w 0x21dc48d866d0d32 0x21e444081eb0c42 0x572120c10f067a 0xc7c5358b5b0142) (w 0x21dc48d866d0d32 0x576087833d0c42 0x2ed2162c32f0c41 0x2b642fa42cb817e)) (q (w 0x21dc4b086bf095e 0xa72168c4cb0c42 0x19ba184c2a113a6 0x73c0e0430f88ce) (w 0xa9e17782f3054e 0x132c0998a7f142d 0xc665ec85d285df 0xc7e49680e903d9)))) (q (q (q (w 0x1ccc424833d02f9 0x5f63f78823016e 0x11c02883fb1a2d 0x2fc601818304e6) (w 0x23c2023c1d503e6 0x2aa023c0470a06 0x2b45a0844f053e 0x14bc20a80dd085a)) (q (w 0x17c0d781ab0992 0xe24b8003092a 0x260419e826d00d5 0x10ac055c7eb105e) (w 0x3b5c00d40ad9246 0x212419e815b00d6 0x6ae3f788231062 0xd7a0d7cc7f0b05))) (q (q (w 0x3ac58e81f3850e 0x1e8428b81af0742 0x6ba075c06b068e 0x14407041af8a72) (w 0x25c428183810306 0x98407581af11e2 0x19dc4c289330c3a 0x13d436586c50d82)) (q (w 0x1e843f687fb0996 0x56c77140eb8fe2 0x6043ae4261865a 0x1ecc0a184930006) (w 0x43c28b815b10ae 0x21dc3d980908007 0x6c13f8d471452 0x562001c5170006))))) (q (q (q (q (w 0x50e234810100be 0x12c0a18d1d0da1 0x20cc3d481810e9e 0xe6424343238926) (w 0x9fc181898714f6 0x13d410083230036 0x21dc4ae89031126 0xcf4035866d0cea)) (q (w 0xc3d48833107a 0x2ac410400381d6 0xe0d580ad0006 0x1f3a055c5b30165) (w 0x245457e40ad8b66 0x2fc02086bf091a 0x132c09985b309ea 0xbe413340eb821e))) (q (q (w 0xd0c07582be8647 0xc1d280ab015a 0x2ae21587ea8007 0x20bc19e830f00d5) (w 0x2b649180ab0856 0x35fc00d853911e1 0x1fdc5a0838509fa 0x272c30e83470426)) (q (w 0x24b44ca893300d6 0x1afc36081a90cee 0x13d4340863f0d96 0x1fac26586310cfa) (w 0x53c3f887a10ff6 0x14ba075c2d50a2e 0x2ccc3ae8857092e 0x2fc067813314aa)))) (q (q (q (w 0x9844314213821e 0x16dc109802f026e 0x28a209bc2d50a2e 0x20ba0adc15b0ac6) (w 0x3ae075815b026e 0xe5c1d08ad5162d 0x134c3188687082e 0x240c44984f50402)) (q (w 0x19cc33a895d130a 0x20f419e806b0cda 0x3ac3f688331042 0x145c16a81ab015a) (w 0x244453540ad8006 0x220409582db1bba 0x20bc19e810f08da 0x248c055842b1302))) (q (q (w 0xbec0f940eb8166 0x6cc6988234826f 0x1874231842d0db2 0x17c063415b821a) (w 0x5140958b32818f 0x24cc09b80c702b6 0x19dc3148915130a 0x1b2c35f86c50d82)) (q (w 0x1fac3e784cb09ea 0x145c3f887a10ff6 0x13bc01787e0828b 0x1f5405f833d0996) (w 0x43c0a782370fca 0xacc16d813282b7 0xa7411283f88357 0x7ce27e86410e8a)))))) (q (q (q (q (q (w 0x24042288af7081d 0x238434e801b03e6 0x220452a86250926 0x1332109c1ab021e) (w 0x123424784490702 0x314431875d0946 0x53c10980bf0256 0x56c0d5882f0356)) (q (w 0x3b320a2c0eb028a 0x1bba0adc4f511ee 0xe8c68d805f0032 0xb642898267072e) (w 0xcf45358ced05f2 0x346c23484148033 0x19cc43b8985018e 0x6644980190cda))) (q (q (w 0x18a453580c70645 0x91c00c86cb0cee 0xa0c0ad84d709a6 0x20e42b48701050e) (w 0x1ea4470801b03e6 0x663f6833d1066 0x23a410380670279 0x6c39882db05be)) (q (w 0x15a426e89410e02 0x20cc00c812b1072 0x20f43f6833d0fae 0xc07581451042) (w 0x1243ec4003815a 0x1fbc41880b71092 0x31b2001c0ad0006 0xe541c94019817e)))) (q (q (q (w 0x37424785130093 0x111400c8132815b 0x31e19e84cb0856 0x23ec4f2810f1bf6) (w 0x2204531888881d7 0x3aa095c877122a 0x3ae00185850006 0x25743658629143d)) (q (w 0x14e46bf41458d7e 0xc1c11285c9027a 0x16bc6b78c110b5a 0xc6c0a2872900a2) (w 0xa9a0d5c4450d7e 0x5641df80bf0432 0x7a408241f38822 0x3474153410581fe))) (q (q (w 0x35bc69083d9020a 0x14402c87290b5e 0x6ac16785c503e6 0x1b2c35f862912ba) (w 0x4163fd84cb088a 0x36ec0d5c27f0421 0x6a0f4c7eb029e 0x1fac05581e9020a)) (q (w 0x159c28f41058fea 0x261434e85610826 0x23443868625077e 0x10340d641e9821e) (w 0x114424b84950c52 0x1d744408a551666 0xc1419c80bf0892 0x322c46482a70e72))))) (q (q (q (q (w 0x16bc6b7813d197a 0x39840f48051075a 0x217c087814f044a 0x119c36084f4835b) (w 0x10ac0d6833d0996 0x2d6c112813c835b 0x12c423380510cde 0x6b60d6882f067a)) (q (w 0x10ac13f82110121 0x189443b864d01d2 0x2d6a074cd4700c2 0x20bc0f4c33d061e) (w 0x6b400d80e904fe 0x3a60758003020a 0xcac27a851904c5 0x2ac3fb87fb0996))) (q (q (w 0x9d2082c7f50fd6 0x2dc20d6c083125e 0x114431284490d3a 0x2fc05641f39102) (w 0x1afc317849303e6 0x17c3d988570256 0x1a9c38684c70992 0x43c43189010856)) (q (w 0x31e082810f018e 0x220434c82b51d75 0x19dc31485eb14d6 0x269438d82870506) (w 0x260419e8c55139e 0x31c4158825105e 0xc074810505aa 0x159c46f40c781d6)))) (q (q (q (w 0x24cc5ad85d304e6 0x111436586c10cee 0x4f453d40e9867a 0x172429c822500ce) (w 0xd9a082c5ad060e 0x1a7434a84130706 0x5642de8625079a 0x16bc6b781c08257)) (q (w 0x414095805103e7 0x152c419881d0e62 0x8e43a74105867a 0x5142cc862f1766) (w 0x41405f81531692 0x138a095c8330f52 0x1afc314895d0286 0x128c317874f0d96))) (q (q (w 0x20cc3d4812b0926 0x12422e412b8a96 0x123c33183810d3e 0x20cc41b8105017e) (w 0x134c26b833d0a96 0x12641e882101d2 0x124c317801914a9 0x248c41b812b0092)) (q (w 0x3a426984d7067a 0x1fb4730883d1042 0x248c41082950036 0xaf421f4019906e) (w 0x19b42e78d1b14d6 0x189443b8933130a 0xcf40ac81450c42 0x1b4c2a885248093))))))))) (q (q (q (q (q (q (q (q (w 0x2b1c37b86eb055a 0x14ec1c18a490396 0x143c1b083db0c76 0x1c041418287052a) (w 0x346c28940e98216 0x1240a286eb0186 0x39b4070849312ba 0x1d3a024c05f070e)) (q (w 0x22b435f80cf0436 0x1ea40aa867b10ee 0x2b2082c33d1066 0x198c481862f0926) (w 0x1240748105017e 0x134c38082870506 0xcf40ad856909ae 0x20843f682d5107a))) (q (q (w 0x20dc3d488331246 0x3ac06380191072 0xc1c15340198006 0x1442d78d6f19ba) (w 0x5744f688cf0036 0x21240be8241017e 0xb540a7854b0b62 0x20fc00188430fde)) (q (w 0x12600c88311046 0x232434c82871711 0x188417b820b1236 0x220443c81eb03c6) (w 0x1a056c33d05aa 0x1adc02f88890146 0x2fc0ae8663119e 0xcf427784cf015a)))) (q (q (q (w 0x20fc3d582d51092 0x21ec66488311046 0x1fbc05b8049108a 0x2d0a003c0030032) (w 0x3bba00cc0070006 0x336c19e84cb08ce 0x64549813f1d72 0x1c57880070006)) (q (w 0x34ec33340038006 0x76c68083e11806 0xefc36f400783aa 0x1a84365841109ea) (w 0x1c00d827f03da 0x1e3d087f10622 0x36ec00cc1830035 0x53c3fd800700a2))) (q (q (w 0x1e00180ab0fd6 0x8a40d7838102bd 0x7b437b404991e2 0x12400d827f108e) (w 0xcaa024c7a10fe2 0x14e40ed80390982 0x23c411489730462 0x1446dd801b03aa)) (q (w 0x1fdc28187fb0092 0x2ac3f5814f000e 0xc055825f0006 0x111408c84d4800f) (w 0x345a024c4c50626 0x2b62a285c30376 0x160c42b831f0ded 0x31e030827f14f6))))) (q (q (q (q (w 0x31c00d81d50159 0x11a074c5390856 0x1441664047831a 0x7544b8818303b6) (w 0x119434883da81d7 0x13d41cb83e9079a 0x1b2c4c384111126 0x31c284831f0d42)) (q (w 0x3ac00d806104fe 0x1c25280e90856 0x5ca074c0030a96 0x124c350848d0c52) (w 0x38621580e10826 0x1444b982310975 0xe040ed804901c2 0x150c28181d50452))) (q (q (w 0x6c21580c681c3 0x1c001853901c2 0x2ce44c340e181d2 0x31c284831f0d42) (w 0x6c030842b04fe 0x3a4070850311e2 0x162c74040e1800e 0x131418980e98ba2)) (q (w 0x41661f8bfc81d7 0x6c24384331571 0xd8c1d380dd0ba2 0x3c2c5829f01f6) (w 0x55418e8051017e 0x2cfc075810502ae 0xb540a785390a86 0x226c43b87a7104a)))) (q (q (q (w 0x261433789330cda 0x20bc19e806b0ce6 0x14d417485c881bb 0x127c1c78b690b46) (w 0x20bc26280eb0ba2 0x30fc6ea80e881d7 0x226c49980dd01d6 0xcf4035866d0cde)) (q (w 0x4d206ec14f105e 0x2b544d184d30b4e 0x261429c8ddd0b9e 0x19bc33988f11266) (w 0x13742b4806b0036 0x140c415882f067a 0x3843d3882501ba 0x11ca06ec0070006))) (q (q (w 0x3861ba8377093e 0x38422c80491439 0xf22024c00301ba 0xd9c36786950352) (w 0x346c26b84d308f2 0x24cc4c289031bba 0x19bc3398675132a 0xcf462a806b0cda)) (q (w 0x1244158825105e 0x145c00380dd09da 0x512003c003094a 0x13141898445093e) (w 0xbfc14240498856 0x3cc5a087570b4e 0x27c1ca849f090e 0x31cc3808777098a)))))) (q (q (q (q (q (w 0x217c19e85690d4a 0x27942808d131b82 0x16c43d6884b0006 0xf3206ec0070856) (w 0x301434b844507d2 0x257418186cb11a6 0x9fc048831f1122 0x1eb406e801b00c2)) (q (w 0x279425285b11096 0x1c47d8003000e 0x116418b8b3281bb 0x116439c81ac81d3) (w 0xc22c82cd08fe 0xbac13840eb81ba 0x26a427f85d71186 0x12f420e89e709d6))) (q (q (w 0x3ce02884590ee6 0x1cf41b485670ab1 0x1440f989a908fe 0x2fc21580e881f7) (w 0x3cc07f8459176a 0xc00380dd01d6 0x168c07f86e881d7 0x16842cd84bd052e)) (q (w 0x42e22c8310820b 0xe043b0412b80c2 0x2fc1678967026b 0x130c20e89e7077e) (w 0x4ac00d414388b2 0x3ae00180dd01d6 0x18844d489331bb9 0x5d405f84c502b2)))) (q (q (q (w 0x53c07f8bfd083a 0x56e4a3801a8257 0x19b41ae8ceb04e6 0xcf4095815710ee) (w 0x20aa095c7eb105e 0x3cc00d84dd1352 0x1fac41280ff17fa 0x3754599415f905e)) (q (w 0x2ed44d4847f017e 0x5ce028845903e6 0x13142e886650639 0x168408285a3052e) (w 0x116427f8c55100e 0xb2c0aa417d905e 0x5cc00d8d8f0bd2 0xcf4095815f02fa))) (q (q (w 0x53c22c8739105e 0x1c06e80eb0fd6 0x2b402340078006 0x2d0428a404783aa) (w 0x16942d38ad50afe 0x388c47885cf0a72 0x1eac02388450a06 0x19bc4998823107e)) (q (w 0xcf40358673130a 0x11e00387ef1092 0x3fc3b881e51089 0x55c6db88d3017e) (w 0x6c4bb827f1ada 0x19b443b8891008e 0x53c424833d00d6 0x1c41187ef0006))))) (q (q (q (q (w 0xd5a023c00710f6 0x6a451189cf077e 0x19bc34089951266 0xcf403586310cda) (w 0x145c3f782d51092 0x2f3206ec4ed108a 0xda450e84eb086a 0x3ae22c89a9128e)) (q (w 0xab4175806704d5 0xa241418bb50e66 0x173c4d2871b04e6 0x175c08285a3098a) (w 0x3ac27f8e23100e 0x1dcc22c883f05aa 0x3ae3f78849067a 0x25dc0a1853119d5))) (q (q (w 0x212419e80eb0036 0x37441187ef029e 0x1e0018007008e 0x11e144831b0121) (w 0x122c0288a1513e1 0x15ea06ec5030622 0x277a075c36912c6 0x1d942b086cb0206)) (q (w 0x13141498403088a 0x159c1b441038faa 0x12fc08f876516ba 0x37407583d50206) (w 0x11c39387e5067a 0x1f543cf80410166 0x11e28185170f9e 0x11141d084d30009)))) (q (q (q (w 0x51400b895b0ade 0x184063827f0d86 0xc4c04f40c7867a 0x11c5818d13005a) (w 0x1f9405980c70036 0x1f543e7879f0082 0x16cc00385170006 0xb4280819c805b)) (q (w 0x3a2016c0070006 0x16ac23989e701fe 0x1d8405f85270a46 0x1ee4023c4591196) (w 0x31407f8a54813f 0xb3c3a480c793ce 0x2ac04f84930946 0x136204fc09908b2))) (q (q (w 0x1d72055c9e701fe 0x124c25182cf018e 0x2952063c459008e 0x1b2c07f8677128a) (w 0x124c167862f13ce 0x116421580c7008e 0x279c2f58e94818f 0xa14239871b05ae)) (q (w 0x148c2d185ab0b9e 0x116446587610a4e 0x2ac3a640dd867a 0x315406e84a3059e) (w 0x27c063882f067a 0x116404c87b909fa 0x27e01680070006 0x2b0c268858b1c29))))))) (q (q (q (q (q (q (w 0x13dc2fa89228157 0x1f94265886a818f 0x114c01440e98892 0xdca014c48d091e) (w 0x3ae28b807d0936 0x3da081c5b30399 0x13dc08786cb10aa 0xb042fa40f79462)) (q (w 0x10cc21889330d7e 0xc22082c62110ee 0xa741c682a10466 0x50e691885e8257) (w 0x1fb43948d230ff5 0xf3c1fe88aa82bf 0xa040764173941a 0x60e3f6872902fb))) (q (q (w 0x1b8a0c6c9030535 0x16c6a641a98a0e 0x3aa0d6c2ed0502 0x73c00d40eb8f5e) (w 0x6ee134801a835f 0x6a0e5c2710035 0x75400d41cf8442 0x76e132801a83ab)) (q (w 0x6a03ac0750035 0x19c00d407780ee 0x7460e8801a80cf 0x6a0f1c28b0035) (w 0x9440ec41e59306 0x7ae4e3801a83b3 0x6a0f9c2510955 0x944725420b84f2)))) (q (q (q (w 0x8663e4801a8427 0x6a10dcc130035 0x23c400d42219846 0x8a61288a8e844b) (w 0x6a0fdc25103f5 0x2fbc00d42319c76 0x8d6730801a8467 0x6a11bcc4f0035)) (q (w 0x2d7c00d42399702 0x91e36a801a8483 0x6a12fc58d0035 0x9d400d42498492) (w 0x98e31a801a84c3 0x6a132c85d0035 0x9440784267945a 0x226044801a81e3))) (q (q (w 0x182a134cabb0035 0x254400d426b84a2 0x20e041801a84e3 0x6a10bc2170035) (w 0x275400d424f849e 0x946128836a84eb 0x6a0d3c1a70035 0x1c400d42238446)) (q (w 0x9be137801a80e3 0x6a056c0ad0035 0x5b400d406f80de 0x3ee07d801a82db) (w 0x7a00dc0f30035 0x29d4055401f9522 0x3ce2b380f88157 0x1cda07cc3b90255))))) (q (q (q (q (w 0x144177427981b6 0x36c39542818962 0x13f4078802e8507 0x1fbc016878481e3) (w 0x149c24542878fce 0xa4e15882868517 0x1caa14ac1bf0f1d 0x4cc177843901de)) (q (w 0xa7e401880f1002 0x1fba123c4fd048d 0x8d2150c7e7013e 0x39c2d982a789fa) (w 0xb5407385b301e2 0x1e6c19e84e081e3 0x15a41a38140855b 0x3bc74681788283))) (q (q (w 0x126c15d874900a2 0xa8403e83910946 0xac616a813f0fce 0xace1c88291025d) (w 0x46c0ba42b580ee 0x136c3f687670237 0xaee639837b098a 0xbf437b86770aa5)) (q (w 0x1ca43a4828914c2 0xaec08c80db1db6 0xac43c282b50fd6 0x15a43f385b30fde) (w 0x4fc07887f70ff6 0x8bc3f642b185aa 0x1f40b984930946 0xb5407382a1025e)))) (q (q (q (w 0x1fec3f7827f0b66 0x18aa117c7e70562 0x4bc03e83790a92 0x132c08d87ec8543) (w 0x1b0c6bc8119098a 0x1e1409f82a10fd6 0x1fbc3fd8569045e 0x3c43fb85b305aa)) (q (w 0x104208dc2b10fce 0x298402d842f0a9e 0x7408d413f841e 0x1d2c062829e8237) (w 0x83e097821f02e6 0x3fc3a580c514a9 0x11c0ba84930946 0x11e16a87b9001a))) (q (q (w 0x20041c584cb003d 0x1ffc0c381dd008e 0x39c0448787041e 0x3c4405811b0b66) (w 0x7e00e8803101e 0x20042fa88970a8d 0x87c0b984930e96 0x2002107c12f00fa)) (q (w 0x302c0ee8047065a 0x39c0a7820f030e 0x3c44078803003e 0x772023c5b30236) (w 0x61c0a7cc430506 0x11c3c382a10ffe 0x202c08d82d501ce 0x7c401880f01e2)))))) (q (q (q (q (q (w 0x44439e401f803a 0x1bc17e80c500a2 0x4bc1c8875d0522 0xb543cd809f043e) (w 0x1cc41df8a3c808f 0x108421c8dc9124a 0x1bc249805101ee 0xe4403e81730522)) (q (w 0x16cc04f821f025e 0x22416a80e7003e 0x1bc14a40f78236 0x39c2d9812f02e6) (w 0x1be08d808905aa 0xefc24981a91445 0x1ee445584f901ba 0x1e2c63984c51342))) (q (q (w 0x3dc0fb8c3900de 0x16cc0788047067a 0x46c04480e7003e 0x2dc4aa404785aa) (w 0x87c097875102e6 0x1be424811b0b66 0x1d444f380ff12a9 0x116406e84a3059e)) (q (w 0x1e3c03780030f72 0x388c42480890136 0x46c2d982d5008e 0x5e2023c01f01e2) (w 0x1d743cd829100a2 0x87c150812f0722 0x814678406f85aa 0x22441d084650d16)))) (q (q (q (w 0x24431784450ad6 0x1bc41789a3151a 0x37c430386cb0dee 0x46c43187b310ae) (w 0x9fc073851701e2 0x20e2044c047003e 0x1d643cb81730a8e 0xb5410f82a1025e)) (q (w 0x369c09a845c8123 0x32451483a109a6 0x10ac31784450402 0x27c41589a303ee) (w 0x25744c289030122 0x19cc33a884f10ee 0x2245ad85f10cda 0x7c08d85b304fe))) (q (q (w 0x22607380f1008e 0x22442284b51091 0x7c08d80f1008e 0x24041e1401f803a) (w 0x11e3cd882f0e7a 0x732044c01f0139 0xa644d24091803e 0x20dc44a84cb144e)) (q (w 0x217c19e85690016 0x250204dc8090fea 0x26c0778737113a 0x202442f88430f2a) (w 0x8c46e085b10fea 0x9d405580128137 0x3443fa885f106e 0x2d0c04d800b0b62))))) (q (q (q (q (w 0x82c07c87468137 0x29ac2fa817101b2 0x119c05f866f0d82 0x2643eb82810996) (w 0xcf43c187d90136 0x7c3e887cf0fca 0x1a640548c68813f 0x3c2f5891500c6)) (q (w 0x273c467871b0e22 0xbbc26580b502ba 0x1f840ce87d7101a 0x26c205809f09fe) (w 0x1e0c3ec87db0f3e 0x1f443e787e5067a 0x28a40f8400f803e 0x3bc39382890872))) (q (q (w 0x1f3c3ec87e5001e 0x3e04d801f0fa2 0x9cc04180ed0e51 0x27e10b826080c7) (w 0x1fec3f780630fd9 0x24243be40638fee 0x2e409540b59316 0x13140a4814b033e)) (q (w 0xec01883d30d4e 0x1e042e44031877e 0x128c179848d152e 0x2e65b2830d019e) (w 0x264c2238401029a 0xc4439841b17ba 0x20f439e8439016a 0x3b44004031901e)))) (q (q (q (w 0x1cc205ac80b0e56 0xbd2064c8390c66 0x26944e783eb073a 0xef40a88a291076) (w 0x261406484cb021e 0x19bc33989151266 0x2d45ad833d0cda 0xc614a840b0062)) (q (w 0x105433d81010ea1 0xbdc18683ed099e 0x232438089a5086e 0x212405b8733067a) (w 0x1eac41f88311c46 0xa5403180311006 0x27c13980bb0106 0x8c427f800b11ce))) (q (q (w 0x3e03a800f0136 0x2e40d040318112 0x5a413a88dd0492 0xc403b80d111b2) (w 0x9b45ad400f801e 0x18e048800e8063 0x75426f800f04c6 0x92031c00f00c6)) (q (w 0x9600f87270872 0x1f6401280ef0565 0x7c0078063048e 0x3e00e800f02da) (w 0x942012c0d10425 0x119c3eb4063839a 0xcf45ad866f0132 0x51c3e78b430fca)))))))) (q (q (q (q (q (w 0x7c3e8827f0f06 0x7c0078063001e 0x137400f87e480c7 0x1f3c3e880630fc2) (w 0x3c00f81470fb6 0xc2031c01f0fb2 0x9fc41b885f0996 0x3c28084830b62)) (q (w 0x1de2d887948063 0x248403b803110f5 0x127443e403193ca 0x2461ef87451386) (w 0x123404dc5390a45 0x10842d5845501be 0xb3c439841b053a 0xc7c365815e813f))) (q (q (w 0x9fc3f8805100d2 0x1ca205ac00f0fce 0x27c210843d0012 0x1e841ef80b50836) (w 0x3c3f3827f0fe2 0x2c3fd87ed0996 0x2ee01887850fde 0x376167828d051d)) (q (w 0xb44685872b05ca 0x20040bb82ef017e 0x1e1c401880f0716 0x26c06e40e7801e) (w 0x111c2d5845514f6 0x21cc20d829d0842 0x26e007827f059e 0x1a42b080f30e61)))) (q (q (q (w 0x19cc4c2809b006a 0x9fc1ef883d16b6 0x77c2f240f1801e 0xdc402583370672) (w 0x148c3ae8a551192 0x37405c80bf05ce 0x132406b85ab08aa 0x27c14e8421088e)) (q (w 0x9fc16788730836 0x215c3d9810f001e 0x1cf42b3817e813f 0x27c01a80690ac2) (w 0x3c408783df001e 0x2c07881e90016 0x106204fc00f04fe 0x212419e809b00d2))) (q (q (w 0x39c1ef809f016e 0x18c05d800b001e 0x1a404d409f8062 0x27c3c781bf0f36) (w 0xc400580e707be 0x249c2b0409b8176 0xde4172849d0e7a 0x2c412d409f87a2)) (q (w 0x18942b0864d0ace 0xc7c46782070dee 0x20f404f805119ae 0xf443cd885f10ae) (w 0x81c08a409f84fe 0xb9424e87310ac2 0x101a058c3d106f2 0x81c28e85610ace))))) (q (q (q (q (w 0x2c402889b512b6 0xcf41e88467106e 0x2d6c33688910cde 0x1a417240b184fe) (w 0x3c04f80b1037e 0x106402882e48163 0x1e3c41880b7119e 0x2d6c33688770162)) (q (w 0x39c13f809f067a 0xc405d800b001e 0x108419640318136 0x3ac1c880510ab6) (w 0x200c4078801025e 0x2c01887e70f0e 0x1fbc05a80ea8137 0x27e00580310f0a))) (q (q (w 0x23cc19a81490231 0x67c019833b017e 0x156c6f482a50802 0xe44028812f07a2) (w 0x3c13f821f01d6 0x2c604d800b0062 0x1e6c13f807f02a1 0x27c058878f0f1a)) (q (w 0xc4007800b0136 0x7fc1e8812e80ff 0x1fc27e871311ce 0xc600e80630062) (w 0x2ada03fc4dd10bd 0x3c4908dc10b62 0x9ec0d9409b8062 0x7244d9825709d2)))) (q (w 0x31a448c89aa813f 0x20043f380a30142 0x2a448d89aa8163 0x2c40aa8ea30c42) (w 0x2a6400838b0fce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,8043708259919546548255),(2,31738066279019207557824551),(3,7600896328508702457887),(4,170157800778035604002375252347094693044241),(5,1794255),(6,1040453024655581298),(7,13893058606),(8,102816619053134),(9,1277980),(10,842273747042017394),(11,2129905577471137720512482541568031),(12,1058472918307160110),(13,569518614360781629171102498831),(14,33),(15,1523767),(16,542252195171884259039995224078),(17,981870486714253360),(18,8486340044053069848623),(19,10738720921),(20,1040451924943011990),(22,62266542416916110274461727),(23,129208119640178),(24,129206509322398),(32,119309226369078),(33,986404880721215644),(34,102815948431406),(35,4746623651377128834870728966012954),(36,547235691845476514194239250446),(37,15052993577442018426905),(38,61964384996721368115658894),(41,11806627861680298917918),(42,121510666289266),(49,113811937214622),(51,9731956782),(53,11806956639297712128032),(54,129207784415402),(55,69823103593273442206875695),(56,87421577297966),(58,13892706350),(59,126454441336862),(60,15772434619),(61,12215115891),(62,15503917263),(63,4665219158839589454759384016347168),(64,102816619135090),(65,98967925956654),(66,62264291878107022088200209),(67,842268248410013742),(68,12483739807),(69,15906717885),(70,127005874454574),(71,1058448728111824942),(72,129207784562802),(73,1002817873374779577945752330262),(75,1058448727105191982),(76,120408737988662),(77,8486434621294444961824),(78,12215115830),(79,3367558182947005088818055219702781032131715090),(82,124259512524914),(83,1932097572630552608),(84,38884340902563835925114182908235735059),(85,563013181447299101),(86,581902246916354813552973733934),(87,1072111387911702669827462397966),(89,927841585306673206),(94,4422025836307296327102214801981471),(99,106393515834313753963986976),(100,911194599117916341342168629313),(109,10671595665),(111,3837359667078345654304),(112,127008291496050),(113,119861331779699),(114,11806479192864816627741),(116,522465706282301162934956720154),(118,37782879903088130409103377),(119,113809185431598),(122,65289816399338940839149704),(124,932357283320610930),(125,2620635682412164834012763997790540883353010191),(126,7527032778381721763976),(128,1841990941372784663),(129,127007486034035),(130,47688589932267287043209083848093212704),(131,103916399558813),(132,981870484969185307),(133,66192894918442349804904462),(137,1360122824748220430),(140,12483526717),(149,116562125750425),(151,15503843532),(152,10588994101595125514272),(153,309514329630138465305336471574),(155,1441187618577784864),(156,842273745968218226),(158,93468018352177),(159,911224825362293052977612972049),(160,61147023372256585026201150550756950050),(161,106393958087781768180793361),(162,106695672934762270240792590),(167,318535203214113045427918098109307145281568),(173,120408335335470),(175,106393515744252206776795168),(176,37782879907591732116840477),(177,1342132619454136363),(183,102816686727334),(185,1040451924339040370),(186,120960977158258),(188,2398324453952106733582),(189,37782879876060487411433486),(190,37782879903088130341994513),(192,1040450273460559987),(193,4422025850816619987966331267178528),(194,309517352166097981356019933216),(195,113256207884352),(196,579393720859610154870606520352),(197,47152054978073312753049647),(198,129665965109734619543625760),(199,510074822127250756277165842464),(200,127555630997619),(201,436899745752350737),(203,100615985537169),(209,1360122824748253219),(211,8671005645374336647214),(213,3800389610589429030926),(214,1360143717616705553),(215,100616656707630),(217,14905419600110310195234),(220,63171650280566999824457754),(221,96768433111086),(222,12987489691780497276944),(223,65893320069440622446247966),(224,12081004712),(229,93469629595694),(231,12550758446),(232,127004935774254),(234,127005875298350),(235,70730646931614497103020064),(236,126455112851503),(237,94019452526638),(238,8633913981794037268512),(240,1040432129304018990),(241,97318390079534),(242,113812004274222),(245,93469830922286),(246,8782530966035846037480816169443342),(247,940943845724080294949532033122),(249,69520134538887692943245359),(250,129206845038737),(252,4604550207901917882464989379559438),(253,62870489020577737673375791),(254,24696889392),(256,12987070831176561827872),(257,29319845538254395399086094),(264,3800389610588288180238),(266,8276094665860160089348510792810521),(268,842273196212117550),(269,96768433020974),(270,10671579197),(271,15503843481),(272,101716235460654),(273,102810780147758),(274,1044962122311065646),(276,8486331036855090610223),(277,8276094665860160089355107862577177),(281,100615985512494),(282,15772434478),(283,127008760995886),(284,1058449279075696686),(285,411078048925822023393198867443441444667426),(287,1035928531555762223),(288,1058448728715903022),(290,15772237965),(294,120408805466226),(295,12550660142),(298,264946674421302480245042307086),(303,120409074057262),(306,1040455770146414638),(307,1103511113872875566),(308,1035941726299537454),(309,70730204155692638603173930),(311,833264898251276334),(312,87421510402094),(314,87421711728686),(316,1035915336006549520),(318,1053944571681431595),(322,37783211994006760236449824),(323,7600896314768162766880),(325,1049465722005815506),(327,954876934147416206),(329,927843788423847994),(333,106394143082153007930531872),(334,14228750536),(336,1040445325591175215),(337,11289920815357093109778),(339,129208119345198),(340,102816485367922),(341,102816619585650),(342,96719895388851710623744030),(343,6936818044912748806259),(345,15503843470),(347,927827290380312637),(352,7707625168855826912316079257256008),(353,264949393471234821048244518918),(354,1292601820317581372),(355,71633466912552109795049504),(356,8080516178031825715357),(359,1777868),(361,9002857884217955819673),(366,1032479775902142136430881038362),(370,1058459725644046478),(378,7018003432872599576237763172302874),(385,1022662088029581465168818470943),(392,66196436693304502038814734),(396,114856623598785077390696508),(399,1072086299564922611997035716622),(403,66196436693304503045455903),(404,129204428611630),(405,37782879934616629288755232),(406,309514329630138465305336471566),(413,1040451374582775923),(421,7159938197743712403565036066562062),(426,898782251401089168259009749053),(433,224852409729030),(434,307039356319764441765379637276),(438,120406858940439),(439,1558330689396105298),(446,85770296361021),(447,121510599155912),(453,981886977643372571),(461,115461271756914),(469,129208119943282),(473,6899906535768945041562),(474,1860037229746470938),(475,128107802738802),(476,117108257243250),(477,11812429870),(485,1585386372356235296),(491,954876934013198478),(499,1630361895557537869),(503,26901551294266455890206734),(504,12765583798204147130397),(514,981870487116668955),(522,1837523629186318408),(526,120406859235442),(545,14027440272),(546,1585320401323024416),(549,119860056211571),(554,14295916658),(556,14698569842),(559,34458075608697675058839570),(560,86441110935733452277014553),(561,14942272545964605792262),(568,2140029502325308669958),(571,15771983918),(574,116562259992721),(575,13825605713),(578,842273747042107549),(588,1585388571379499040),(590,1067469673812541582),(595,118761551609970),(604,1058472918306521134),(622,309517352276805459699057418272),(627,14832844956),(628,14942074387581001416719),(632,15237960914989107077151),(637,282280554095039643588122443794),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(665,3837283091039662759968),(671,1661881594988331040),(672,1621353597059530792),(678,1032495794575179479080858001434),(687,70729023050615381633130528),(698,129207382007922),(700,15906717868),(714,134705409581170),(715,12550627421),(716,124808731189362),(724,129206576603281),(725,16443416690),(726,16443154546),(750,126456052187152),(754,15089887040847405711394),(756,3514655),(757,3547451),(762,12987070831177367224352),(764,1945599024791339022),(767,19647110820264355939172366),(772,23878683261842879380979743),(775,14765744242),(777,12987070831177367150624),(787,247605237042488134778759692312),(788,3547423),(802,1441204661343617056),(806,3481903),(808,3837283081693209870350),(812,3383607),(815,114856586867443558987186241),(817,1059731987518848873676346228762),(827,3547457),(830,224308023312438),(836,10604445729),(837,1360122824748253222),(846,3481935),(852,856720401243413320762238025787),(854,8117414155484147163281),(859,3514715),(861,120960977551517),(862,264946977058590268120166260767),(865,32644576153765396087169056),(867,120410617757883),(868,11585118278274758623261),(880,37782879880555839426519072),(894,113811735699610),(895,120410080493682),(896,3984857043629607616544),(902,24181431311140196295327758),(906,1017928977057505394),(924,115461003321458),(925,1855518784631463968),(930,15168348274),(944,120411020378226),(953,126458133069938),(984,129205234262175),(991,124259512262770),(993,837770147146154099),(994,124257364779122),(995,3837359664877107675153),(1009,12323479003411378044942),(1053,309520072249192106574746091552),(1059,13577366647032892629039),(1065,129206643695786),(1066,8043600154838469697559),(1069,846779546565165170),(1074,842268247806033966),(1075,842274297670320242),(1082,65894058065304357106352144),(1083,3383583),(1085,15435980896),(1088,10551947470165694996502),(1096,3383599),(1100,29319845682374531277381654),(1101,3383611),(1106,19647258394225192691089440),(1112,3837359664879322398752),(1120,37782879826509344557883406),(1122,1441187618644942880),(1123,2482463),(1132,100615985512590),(1136,2914878327861612380191),(1138,19647258443765338347929626),(1142,2398328957002448109582),(1143,14508844000472858901004302),(1145,19647258394216945615552526),(1149,126457662562382),(1150,3984965147614729855008),(1153,3514721),(1154,2892097),(1161,1589806406616612896),(1162,3383643),(1165,3416379),(1166,120407194779762),(1168,15435980864),(1173,579421832443497172223551340570),(1174,3547439),(1177,3416445),(1179,113812004143263),(1183,1035947774888296563),(1188,12617998514),(1191,102816619421810),(1193,103366643867762),(1197,19647258394225192422604814),(1198,3383631),(1199,842273747041992818),(1200,3416411),(1203,23879015370789649801011222),(1205,14832607381),(1206,13960339654),(1207,86871082672158),(1210,8560262128888095883379),(1211,927828391099752463),(1212,113810125070481),(1213,19647110820264355939139598),(1216,981897974974750798),(1218,3481969),(1219,12322785372643577421855),(1220,10604478497),(1221,14631010397),(1226,3383659),(1227,37782879903070538155925530),(1229,19647110820272602746191886),(1231,3984978662262573498410),(1232,119857371389982),(1233,13577857593819712462896),(1235,995408780903792754),(1239,129758144364751),(1241,11142315338119445266446),(1253,13356005718149586182223),(1254,3416427),(1259,1657393389530382384),(1267,120410617782426),(1278,29319845722916825407553568),(1282,123617277192009961460531234),(1285,6715263390866586460175),(1294,14765744338),(1296,127005875372078),(1297,1630371791766306890),(1299,37782916774041237999403034),(1300,309514329630138468605683433504),(1303,579410950266383153657041829919),(1305,4612172457219889520669),(1309,12765709902292852490266),(1311,29319845736440270149648410),(1316,1657384043413250121),(1334,113810125045910),(1335,1657384041869484079),(1342,1035913683047817277),(1347,128105655492774),(1348,12282282137),(1349,134155989614649),(1350,13577290080341602082863),(1353,126458468417626),(1358,927828391167139870),(1360,100953275647418391828496463),(1361,1855536377958367264),(1376,37782879880570134554337340),(1380,127558852821199),(1400,15436529760),(1402,1711436585663029340),(1409,15503999177),(1411,6715317473095985897526),(1417,10671480878),(1426,240188176162134630989832650777),(1429,129207382007967),(1430,129207382007995),(1433,29319845686869884500394006),(1435,129205234262173),(1441,15436529779),(1444,63474139989883294159470606),(1453,11806479192865622065184),(1457,1585386372356243488),(1458,12282380441),(1460,15503794326),(1462,14020088509201847689301),(1470,102816485294234),(1486,10551947455322220896270),(1490,1360178899908419598),(1491,19647221500734295821754394),(1493,103915862761628),(1498,126457931743382),(1510,15906611372),(1511,127008761307302),(1517,11031603344631304355874),(1520,11806208971389616259097),(1538,1504255607157899278),(1539,113254932553775),(1541,927828388952268815),(1552,102816753819818),(1555,119857237205085),(1559,12322906976431257542670),(1561,986391685037899935),(1564,1053929182612791326),(1565,972892980448051352),(1567,129207382007965),(1568,8670960626968637456412),(1573,981871586695684126),(1585,7600878300365559554063),(1588,12765561280206010277919),(1591,1044962120432017454),(1592,1445724207044067388),(1593,37782879903088682245521440),(1596,129208053096635),(1605,124806650757288),(1611,37782879903081534144643101),(1614,129207314825403),(1616,842273747780321437),(1625,13960339627),(1627,126454440845342),(1628,126456052301854),(1636,981897975645864011),(1645,15436529788),(1646,98967590600800),(1647,1035926881885814886),(1653,1441187618913378336),(1655,9664077871),(1656,197919140020263),(1661,2398328957001978265617),(1674,747805852612901954708832616486),(1677,13578388964699202461728),(1684,7708172341677700124820318760296474),(1686,1292586425543942176),(1710,113259362132049),(1716,127558851551271),(1718,10551893420373096783894),(1723,927820692370874383),(1724,32644576212319888159924256),(1731,29319845682384428492775456),(1733,309517351944682983435171766286),(1741,23878388113937700028153887),(1747,1053962166686457949),(1750,981870487184056384),(1751,37783211989518006096617498),(1753,100066162270238),(1755,10551803340134145040398),(1758,579412158749192656499387793422),(1760,128658296430698),(1762,129204831371294),(1767,126456052252696),(1770,927827291655610446),(1773,128656685768782),(1778,981886981669904411),(1801,129206576603295),(1807,12282232991),(1809,15704367200),(1830,1661864000386097184),(1842,126457663250569),(1843,85768417288256),(1852,120960977576123),(1853,1657384043480096815),(1871,1032512722968162813316231036954),(1874,15435563063),(1875,15436529728),(1879,128658296979562),(1884,126457663111246),(1901,10671595673),(1911,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13cc52483c508bd 0x240c37584af1476 0x1924327889112c2 0xd0419f80a9013e) (w 0x203c2b484cb144e 0x9f4401838b1002 0x1e8c40288091016 0x26c005800f0fce)) (q (w 0x14844cf40a98062 0x2c613f868b0a3a 0x24cc05ac2c109e5 0x1bb421984311206) (w 0x2de2bf80df0dea 0x245404980a3095d 0x17423184e910ee 0x1c4455180b48147))) (q (q (w 0x28c08940b58d7e 0x14ec0d980b51122 0xd1405b851d0a7a 0x132c2af80b9868e) (w 0x1fb413f87fb0ad2 0x1fc43fb87f50fde 0xbd205dc00f0f42 0x20ec2198431122a)) (q (w 0xcf4514810f0cda 0x218c6d3883916b6 0x113463440d7908a 0x188420a8961098e) (w 0x30445881550866 0x1794544875d0096 0x15ac0e1851d038a 0x1ecc058868b013e)))) (q (q (q (w 0x27e13f820d10ae 0xbc427d81df03b1 0xa5c05f80a105ee 0x19b41908881118a) (w 0x193c448891b0bd2 0xcdc19c809f0c92 0x379442b883d11ca 0x3c106827f003e)) (q (w 0x143441d8832813f 0x9fc04f84dd067a 0x212c03f409f801e 0x35c10680bd013e) (w 0x2ec007840b04fe 0xc404d800b0152 0x13743cd406380c6 0x1e1c3c7879700ff))) (q (q (w 0x18c04dc7850f22 0x26ca031c00f0062 0xe2c0e18157118e 0xacc0058bcf00a2) (w 0x202c3f3800f0a06 0x28602882b2813f 0x27c00588010002 0xc400f87e71016)) (q (w 0x60318517001e 0xaca04fc2b90281 0x2c3fd818300d2 0x18c01887f70fde) (w 0x124c0dc40a9801e 0xe4403e82b312da 0x379441984dc8177 0x83405e80bb021e))))) (q (q (q (q (w 0x3c13f840b01ae 0x18c00080a90016 0x3c018809b0062 0x945a14001803a) (w 0x2012c001001e 0x126c24e40318112 0x166401c8561091a 0x29b41ef80730122)) (q (w 0x3c01880d1047e 0x1f92012c0250002 0x1f6c3ec87e109ba 0x3c00f87d10f9e) (w 0x265c3b44031804a 0x1cac53680db01fe 0x2c400817d01a2 0x1f9c4058803101e))) (q (q (w 0x940188001001e 0x874265855e80c7 0x1cc00588d90fda 0x400787ef0ff6) (w 0x1cea012c0250062 0x87414b831d1136 0x34446c823f01fe 0x94000807300c6)) (q (w 0xaca007c00f0062 0x74007800100e6 0x1e0c04c80028003 0xb43ec40038fa2) (w 0x400f87d10f06 0x3c25c8920801f 0xe040568c6e804b 0x19b4028895d0826)))) (q (q (q (w 0x1e540ea806b0032 0x1e6c215833d0b62 0xa1c003878b0f1e 0x66012800f0002) (w 0xe000801f0005 0x1ce4188805901f5 0x43ff878708b2 0x9600c80031006)) (q (w 0x2fc35f84f11769 0x20042658133088a 0x200c4078187004a 0x1f9c25c87870ffe) (w 0x9600c80030002 0x56c04186770559 0x116414d87390d96 0xb6000878b0f0a))) (q (q (w 0x6fc51482730651 0x1e6c215802d0f1a 0x1c3c2878b0f1e 0x9400c80030002) (w 0x960248c3e8033 0x4c7338d2d1b6d 0x20044018787004a 0x61c605880f065a)) (q (w 0xa4c3c387ff1006 0x104a012c0010032 0x3102016c25b1ad2 0x240c22284c509b6) (w 0x2d6c51486750f1a 0x1e3c215827f0f36 0x3c01280070f16 0x9600080190526)))))) (q (q (q (q (q (w 0x203c196810b1001 0x1ffc40181871816 0x400c87e70f0e 0x6343c64031804a) (w 0x1e6c5ad8a290cea 0x1e2c3c7842b04fe 0xc01880070f0a 0x660008019004a)) (q (w 0x1c32012c08d1241 0x1ffc1c58801078e 0xcfc16240318002 0x4042f281590b4e) (w 0x12c0a282008093 0x5c47e40598926 0x1d2c0248058802f 0x9dc00b84930302))) (q (q (w 0x203c2b488c104f6 0x9460585b11012 0x1ffc401880b030e 0x3c3d188050f0e) (w 0x960008019050e 0x9cc2d88a210f29 0x1e6c61c833d0e02 0x1e3c3c5842b050e)) (q (w 0x400c8025000e 0x1e3c3cb807f001e 0xa1c01280070f22 0x3e0008019001e) (w 0x1164188811f0035 0x1c04688030ffe 0x146c35e401b8002 0x6c40084cb0656)))) (q (q (q (w 0x234404880f03ba 0x1ffc401880b030e 0x400c80070fce 0x268200dc00f0006) (w 0xcf463984c50c1e 0x1e2c3c787970f36 0x6400d87850f0e 0xc200dc00f0002)) (q (w 0x202c0c38c0b0216 0x6400387ff1006 0x6c00780030002 0xe00c801b0136) (w 0x9c2003c01f013a 0x24fc007c0d1024a 0x406887c303aa 0x1f0a00cc003000e))) (q (q (w 0x1314101401b8386 0x14459581c30e56 0x49446c87c300ca 0x35dc5d2402581a2) (w 0x36c49687c319de 0x2ac22287690d96 0x43ff87e70996 0x940a7880a8063)) (q (w 0x61c40780311002 0x400c87e70ffe 0x96003800301a2 0x194595847f0931) (w 0xd92018c12511b2 0x4b423283f30b96 0x13dc27a858107de 0x11fc6de81a112b6))))) (q (q (q (q (w 0x12943e180650386 0x14e40c881fd02ca 0x1bdc36580311346 0x49446c8051015e) (w 0x9413f800301a2 0xc600c80070002 0x1faa024c0af0bf1 0x123422284490d52)) (q (w 0x19d424989151206 0x46467589fd0cda 0x16613f80011316 0x14410180491301) (w 0x70c08b838111b2 0x1f0c225847f10ea 0x9fc0188059032e 0x400c80d1004a))) (q (q (w 0x2ba012c003000e 0x344028806519de 0xcf400d895a8063 0x49446c80511092) (w 0x1f6406888030fde 0x16c024401b803e 0x9fc411847f0e66 0x1dc405588488093)) (q (w 0xe0402440639062 0x6c03181970896 0x1f6400087ef01a2 0x200c13f8003003e) (w 0x9d200cc019004a 0x6e00f87d101a2 0xc00f800f0fa1 0x1afc48a83f0801f)))) (q (q (q (w 0x36b45da84450892 0x6c3b4800f1002 0x1ffc3f3800301a2 0x7c3e8808d0002) (w 0x6e58981e0801f 0x8ca012c4591769 0x3445da844906de 0x111435f89150093)) (q (w 0x1fac3fd87ed0996 0x4f416340638002 0xe4038898b0ac2 0x2c4c11982750076) (w 0x1114410403981a2 0x198c35b89030092 0x9d410e80ff1316 0x18c06880010466))) (q (q (w 0x3440078001004a 0x6c0018019000e 0x1e001800701a2 0x9fc3eb8a290fc9) (w 0x1f443e780b30132 0x92007c001003e 0x126000802581a2 0x42408c82dd0d91)) (q (w 0x6b439580db0ed2 0x1b2c360892d0bd6 0x200440784cb088a 0x1f9c3ff88090092) (w 0x1c00780010006 0x28a441740638032 0x1c600087eb1042 0x8443658143106d))))))) (q (q (q (q (q (q (w 0x21d4038805b015e 0x12402c819708fe 0x3c068806304fe 0x400380190006) (w 0x33bc6bb82548093 0x934400818b01b6 0x61c068802f1016 0x7c3f387ff0fa2)) (q (w 0x3c00340638002 0x1374417400f8032 0x43f588251056 0x57c51480c880e3) (w 0x1a8436586f70fc6 0x65c43a805b015e 0xbc038842b00b2 0x9fc00780d1049a))) (q (q (w 0x4003800300c6 0x6a003c0190092 0x65c0c7400f81a2 0x388c6648a330ee2) (w 0x20c44248039108a 0x440187ef004a 0x7c00387d90006 0xa5c11f401b8032)) (q (w 0x19446c80ff063a 0x224444d81ad0e66 0x212419e8b5b0cda 0xc00088230fde) (w 0x9fc421801f0fb2 0x34400388030036 0x7c00387d90006 0x1f6400780028037)))) (q (q (q (w 0x3e00d801f000e 0x65c3b88405174d 0xbc422820d04d6 0x3c13f80d1049a) (w 0x1f643f788030036 0x7c0018019000e 0x852000c01d0002 0xc5400040038402)) (q (w 0x3e1348000800f 0x200ccc790001 0xd34000401b8552 0x961138000803f) (w 0x201cc1290001 0x49c00040498242 0x16e091800080b3 0x2031c11d0001))) (q (q (w 0xccc00040718662 0x1fe00382a280e7 0x2041c2ab0001 0x73c0004045808a) (w 0x2361a780008113 0x2048c1e50001 0x2524000409b8e2a 0x2ae59680008153)) (q (w 0x2056cb370001 0x1b1c00040af83e6 0x2f63e280008177 0x11c2064c2190001) (w 0x30cc00040d7800e 0x21e043800081bb 0x2073cc210001 0x327400040eb8766))))) (q (q (q (q (w 0x3ce42d800081e3 0x345207bc8670001 0xe6c00040fb800e 0x42e65080008213) (w 0x2087c8650001 0x254c00041119cf2 0x4564af80008227 0x208bc2af0001)) (q (w 0x90400041198472 0x47616480008237 0x2083c1070001 0x1214000408f811e) (w 0x4863d88000823f 0x2008c0110001 0x5bc000412384be 0x49e09c8000824b))) (q (q (w 0x2094c5970001 0x2a1c000412d84ce 0x4d64a780008267 0x209cc1ef0001) (w 0x1c0b1414196fa 0x50e1278000800f 0x20a3c9370001 0x69c0004015802a)) (q (w 0x25e04b80008293 0x20a5c2230001 0x1e4000414d8756 0x6040800080f3) (w 0x20604381eb0381 0x1d840e083af01f9 0xb3c14e808d0276 0x279c069896b0086)))) (q (q (q (w 0x1164038841d02ea 0x13fc3df80a50072 0x21e0448b430032 0x3f618581af0249) (w 0x1c419a8c9710bd 0x23ec6e087770072 0x3f408e80190b62 0x21ec04380890016)) (q (w 0x6404181228033 0x35a00cc01d010e 0x14404b4087845a 0x25e0aa815901fe) (w 0x3fc0a981f90235 0x1440a440d7817e 0x18a404b80d702ae 0x10ac26584f50d96))) (q (q (w 0x8d475c8cdb1526 0x25e00c800f1686 0x155c02f810d010d 0x24544ca8c2f1476) (w 0x13d463986bf12ba 0x10ac2b483c70996 0x3ae47578cdb1526 0x640078cb9012e)) (q (w 0xd72007caf1003a 0x42c1398a7d18e2 0x202442f80890122 0x21e077810e80bf) (w 0x21c39b828901d9 0x2024265805f19be 0x16c46e0883710be 0x17e280823501fa)))))) (q (q (q (q (q (w 0x76c0e083070249 0x17a043c0fd008a 0x21ec00c800f003a 0x24542c784ac80bf) (w 0x11141aa86bf1396 0x20241e384cb18e6 0x23ec6e0883710be 0x8d402f80190b62)) (q (w 0x17e00e887b0a02 0xd74048c0510279 0x15343c6880102ae 0x1b2c36086770c52) (w 0x3fc19a898b088a 0x3cc00a80010026 0x20c00884770236 0x262c74f8eee812f))) (q (q (w 0x3cc00a80ff066a 0x26c2248089022a 0x102c00c809709fe 0x25e007805f0022) (w 0x18841ae80911739 0x3fc19a854d0cde 0x3cc00a80010026 0x24604184770236)) (q (w 0x52c08a81291581 0x33740008449008a 0x13fc42280bd0136 0x1e3c41888030122) (w 0x4407e8019012e 0x50c00e800f00be 0x660a08080801f 0x203c39580851001)))) (q (q (q (w 0xcc04740459016 0x2062c38dae80bf 0x21619d821f01a5 0x1e5c3c680ed0e45) (w 0x23e3cd896f0f1e 0x28bc6c58051021d 0x1f943eb87650faa 0x16cc6d981c10fc2)) (q (w 0x3c01c80848123 0x90c10d40858192 0x8d408b805f1916 0x24202fc0890192) (w 0x17c281826500c6 0x32401c8085001e 0x3a4145405f8112 0x1f5c3ea87d90b92))) (q (q (w 0x4b407385b30082 0x582048c0ff046a 0x1d943ea84d10102 0x36cc3f087e50fae) (w 0x17c03180910b66 0x32407f80850072 0x17e00e8089001e 0x172416789a70811)) (q (w 0x8dc2a282210b2a 0x1c404681070af2 0x19c221802b006e 0x3c00c807300ea) (w 0xa742cc8b028103 0xb3c00784a70916 0xe3c3a2829c810b 0x269c20480850a5a))))) (q (q (q (q (w 0x2eac12581bb001e 0xac221808106a6 0xa9c03a8067006e 0x22400c807100e6) (w 0xaca00cc05f001e 0x19e00c800f0066 0x70401981d10395 0xd244894073801e)) (q (w 0x24ac023804509ea 0x11fc01c8129011e 0x86c07f827303c6 0xa9c031801300e6) (w 0x19c0448019001e 0x50200cc01d00be 0x1912022c0190112 0x124c3378023147e))) (q (q (w 0x14a420f85c91d3e 0x72c13983350a5a 0xeec054812901ce 0x22401c803b0066) (w 0x6c05e800f00c6 0x42407f84490b5a 0x17c1538019008a 0x7c1694023801e)) (q (w 0x16b401189890d12 0x6602f80190036 0x46c08c80eb1755 0x140c09982248037) (w 0x45407e81bb0036 0x494183826f010e 0xcc00c800f03aa 0x754092830704de)))) (q (q (q (w 0x3e0a1800f0032 0x33ac1168bdb01f5 0x6613f81370d16 0x6e0d281a30f45) (w 0x14e4448895d0059 0x9fc46285330cda 0xf840128560803f 0x131435d87648047)) (q (w 0x301422284db077e 0x2e72016c6cb0d42 0x442019c66d10ee 0xa40a284f5098a) (w 0xb43148d6d017e 0x3c3ea80410166 0x9fc1a487008053 0xa601487d8805b))) (q (q (w 0x1f6405981450c25 0x1f9402080290fae 0x2d0c0078c630faa 0x10403e85b30f06) (w 0x2f32014cb430b66 0x9401180710496 0x2d22011c0ab0072 0x51444c80bf01c6)) (q (w 0x203c40086130996 0x29a01dc42b00c2 0x96c08f864f1316 0x4940e181d3004a) (w 0xec13f801f05ee 0xee00780610856 0x10619a80ad056d 0x245449983190959)))))))) (q (q (q (q (q (q (q (w 0x20ec336866f0b12 0x20844c0804119d6 0xec41787ff180e 0x49201dc025001e) (w 0x392020c30b03a6 0x25dc41888030066 0x8c007803b1092 0x94020811f0026)) (q (w 0x241430940138052 0x8c08f878d00a6 0x3c020879b004a 0x4c3c5878f0052) (w 0xce28080788027 0xf408e40138026 0x131473388010d76 0x124c0a284450c26))) (q (q (w 0x200c0c38569002e 0x145c40787a31016 0xf2c4ba401780c2 0x193c05f85391206) (w 0x70c12d88ef0ca2 0x10ac00f82f7024a 0x23b200fc27f00c2 0xee13f895b013e)) (q (w 0x1b6c17b8a050509 0x33c40f381250b4a 0x109401d81c3000a 0x1bdc5378e7b0852) (w 0x388c4228849063e 0x9fc00f87ab107e 0x10428b82d5002e 0x2db4002401780c2)))) (q (q (q (w 0x29bc68d803b0862 0x1b2c37b871b1346 0xf408f4005863e 0x17342628dd5097e) (w 0x20bc01c81390b0e 0x434257401f9056 0x12c57a83630b12 0x7c41080c71302)) (q (w 0x14e421881910e9a 0x1bdc38d89a314de 0x10435c86cb0dca 0x208c6ed800500ba) (w 0x301c41582d5104a 0x145c3d3882f0ffe 0x8ec103811e803f 0x23141a282b7068e))) (q (q (w 0x7c33b892d00d6 0x2094020851705aa 0x301c3ff882f0f4e 0x3c0148017001e) (w 0x15a400240178026 0x1eb4425885f1086 0xb540308dc10b62 0x5c49088fb04fe)) (q (w 0x16009800f0052 0x644067852b091d 0x81c11d40178946 0x19dc496811d118a) (w 0x26841a283470ebe 0x35e4361802d0dee 0x1043cd8569108e 0x1dfc16a878f153a))))) (q (q (q (q (w 0x4c3cb878b0f22 0x14014878704fe 0x1403b8517001e 0x25b401a8852800b) (w 0x141c882b3025e 0x142c73d40138066 0x1a4395401f8a12 0x200c24985390f8e)) (q (w 0x202403e82b31592 0x23ba014c5b1001e 0x2f3c0e1833b017e 0x33ba016c00f0016) (w 0x3c159802d00d2 0x1400980a10a06 0x108429f8a6e805b 0x29f403180711966))) (q (q (w 0x210c26586e1066a 0x140c014885f0ad2 0x2c41b80131b82 0xb400285b1001e) (w 0xacc034808e8053 0x1400980290016 0x1600e802900ee 0xd24370401380f6)) (q (w 0x5c544402989b6 0x5c07581a0802f 0x236470f8065006a 0x5e00980050082) (w 0x1a843658b631541 0x10ac06888d90062 0x5c47d88091086 0x4c002800f0b62)))) (q (q (q (w 0x40c009c00500b6 0x1bf400240179686 0x1402d80170026 0x34c0174005803a) (w 0x2fc07f81268027 0x440078d6d02ae 0x440078061000a 0xbf43ea4017800a)) (q (w 0x14009402d8e9a 0x373c18180028027 0x9fc75c8cdb15e2 0x231433a89030cda) (w 0x261400d801f1972 0x231433686731122 0x1a2400780131d4e 0x1f7c05982108007))) (q (q (w 0x9fc0308d9b15e2 0x1e0a00fc02d001e 0x3a9c00f874105fa 0xe34480130006) (w 0x13f4089802500d9 0x184c4004013800a 0x5c43b86bf0536 0x400887871006)) (q (w 0x7e3448003000a 0xd4c12e82070029 0x44c0db81b50386 0x3c00280af01ee) (w 0xbe19a8112805b 0x19b401682f706b6 0x5c31288770c9a 0x3c002801100c2)))))) (q (q (q (q (q (w 0x15d44d0402d8026 0x440078d87098a 0x2292018c78f000a 0xd4c13f8015040e) (w 0x6dc0da81c3066a 0xbdc05780f70226 0x1a2400f802d0062 0xc009800f000a)) (q (w 0x124c3b088008007 0x261c27b8c2f0702 0x200c0c38005001e 0x7e60580031016) (w 0x21dc35f86250d3a 0x1ffc3e8878708c2 0xb6344800f0e96 0x264059817b0fad))) (q (q (w 0x23843f087e50fb2 0x3c030800504fe 0xce069841c8063 0xcc4c082c1018d) (w 0x275c68d80ff0862 0x24cc4c2890302aa 0x19bc339867510ee 0x301c6ed8be10cda)) (q (w 0xb43448005001e 0x20ac4178823104a 0x1f543a680c50006 0xb434480030062) (w 0x30e47268a8c8063 0x1a24001879b001e 0x1e0c17e878f0f16 0xb60188741005a)))) (q (q (q (w 0x96c17b81c301ed 0x14007827f118a 0x4400f800e8063 0x1afc312869d000a) (w 0xb4344801710ee 0x21dc3368030803f 0x18400b86250c9a 0x1a240028011001e)) (q (w 0x1b0a00bc02d003e 0x440078c39005e 0x14000878f000a 0xc34480170f0e) (w 0x140a64001805a 0x31ca00bcea50007 0xf426280dd066a 0x7402c86ff02ea))) (q (q (w 0x155c12989d6803f 0x25744ca8985180a 0xf1c30986bf0d8a 0x203c2b4801f1002) (w 0x3c3ff8005030e 0x400b880b003a 0x200bc8030fa2 0x1400b801f826a)) (q (w 0xb622c80f0802f 0x2bc466d86131525 0xcd467586751206 0x5c007801d0242) (w 0x14000802d0006 0x361a017c0031d72 0x13141bf85ab1516 0x5d41db89e7053a))))) (q (q (q (q (w 0x16422c86ff01c2 0xc600e8005001e 0x240c06d813f0379 0x309c448895d130a) (w 0x19b433986751b4e 0x10ac00e88c51b0e 0x15a450286c28067 0x1f6c3f087e50cfa)) (q (w 0x3c17e83010f3e 0x1d3a01cc005003a 0xe43ae8759030a 0x7400780310066) (w 0x1640ba40318a2e 0xdf437084c51316 0x261409f873301b6 0x19b4339889112ba))) (q (q (w 0x1f64422884917c2 0x7400780310ea2 0x400b802f000a 0x36c6ea865e8063) (w 0x24cc4c289d71aba 0x20ac5f0866f0ce6 0x208c3a687d5105e 0x7401780010062)) (q (w 0xc6007801704fe 0x10c06e813b02cd 0x5d44f3803d006e 0xe602c84590dfe) (w 0x3ae401982fd1b9d 0x1dcc04e803915e2 0x3c00b80010062 0x29f2000c005005e)))) (q (q (q (w 0x7c000401784f2 0x447534001800a 0x14000801f8816 0x3140988158805f) (w 0x1f444018801101e 0x17d2018c7870e96 0x1d0c3a780338696 0x1bc0bc87510ea6)) (q (w 0x140978173001e 0x1f424982b300a2 0x1f6401987e48073 0xe43cf87db0fae) (w 0x5cc2058011001e 0xacc0288005025e 0x1e3a019c07d0926 0x1d043c189a1164a))) (q (q (w 0x124c018827f0066 0xacc03e817300a2 0x102c008800f025e 0x2018c0050002) (w 0xc401740338016 0xa3c22a8c3a805f 0x1cdc01cc2e5059e 0xbf40bc8cfb00a2)) (q (w 0x446e7800f0b6a 0xe201dc0050816 0x33ec4bd872700a2 0x142058011001e) (w 0x1b2c551822a807b 0x23cc0f68877140a 0x282a020c27f02b2 0x4400780510072))))))) (q (q (q (q (q (q (w 0x1f6201cc0050816 0xf418080390082 0x2a4c01d879f0fb6 0x102c0088cdb1b9e) (w 0xee007827f000a 0x39ec321800704b1 0x19b428e84631122 0x9fc1af88ed0bfe)) (q (w 0x3642fa87d8800f 0x7b436586f7000e 0x1e7c3ed87df0072 0x336c6e780c3018a) (w 0x102c008803b10aa 0x9fc000854b0066 0x3c018802f000a 0x420580111b8a))) (q (q (w 0x6c403f4007800a 0xe7c678854105c6 0x39ec08686570db2 0x26140aa809313ae) (w 0x19b433988770cb2 0x16d417e8be10f5a 0x3c13f8005018a 0x12a437040398ad2)) (q (w 0x14f40d98a23068a 0x2c473d82090a32 0x26544c281550126 0x19b433988771122) (w 0x14ec05a403b8ad2 0x132c02080b70146 0xbfc1a387d90366 0xec1af835d0602)))) (q (q (q (w 0x15a4007827f000a 0x34a201dc7db0f3e 0x54c1a2843b09a6 0xb0c351841500ae) (w 0x14f408083e71336 0x39ec29d85190a3a 0x24cc4c280b113ae 0x19cc4488915132a)) (q (w 0x9fc1af866d0cde 0xf606080c30ad2 0x1bac2aa85191cf5 0x2c43248891139a) (w 0xf418082ff0586 0x1f7c01d80c30182 0x15a401c879f0fb6 0x3abc66d8dcf1526))) (q (q (w 0x14000840b0022 0xbc0038cb9001e 0x14000840b0022 0x1e00e80330062) (w 0x4400382a1001d 0xbe00280010816 0x13d42b38421135d 0x5c49989030ba6)) (q (w 0x2f840c9866f0cea 0x16d457884cb05fa 0x2c5498cdb1b9e 0x44007809d1d4a) (w 0xbc00380010816 0x1400f400b800a 0x1b8200fc001005e 0x2bc407684cb002e))))) (q (q (q (q (w 0x2a4c0058eaf19b6 0x102c008827f0066 0xbc0028001000e 0x5e2da800f003e) (w 0x132c4bc8b070dc1 0x3abc66d8af103ae 0x9fc0198a930016 0x4003840b0022)) (q (w 0x3c00f802f000a 0x2cca000c01d002e 0x1e2658155020a 0x3ae2005c4211c25) (w 0x460078ea511c2 0x318c3ef80b30355 0x2bc400887d10faa 0x25ea008ccb9001e))) (q (q (w 0x2cca00bc8ef05b2 0x16a401f842101fe 0x7e01283df048a 0x5c02880570bba) (w 0x1772017c00f04fe 0x64c1e8805107ae 0xb8407c83b911da 0x3c01780bf05b6)) (q (w 0x189a017c0050002 0x25ec0e28345068e 0x35400788ef11e6 0x7c50540318002) (w 0x1e7c007803100a2 0x2200fc7df0fb6 0xee40fa85dd0872 0x1e7c3ed801f017e)))) (q (q (q (w 0x132c753827f005e 0x336c5788a930022 0x140118001001e 0x2004cdc50006) (w 0x46002808316ca 0x6dc0da801506a5 0xc340898229004a 0x140418001001e)) (q (w 0x2600e80090026 0x61c60580210ffd 0x410f800f000a 0x1400681748027) (w 0x4c401400d8092 0xc9c00740139d4e 0x3754370882e802b 0x116400a882b056e))) (q (q (w 0x3c0008005043e 0x182410f8822802b 0x3c00a801f84fe 0x13aa00ac00d0002) (w 0x116450e80bb07ee 0x13fc010c005014a 0x259c75c4023802a 0x279c1c083bf0256)) (q (w 0x128c22c87610dfe 0x13fc052800f0002 0x8c024836d000a 0x240098015000a) (w 0x13d2009c0050132 0x61c60587ff028a 0x3c00084a3043e 0x200c400880f0996)))))) (q (q (q (q (q (w 0x182441740158026 0xa4415402384fe 0x9fc01186090eda 0x240078001043e) (w 0x21241be8188804b 0x54007898b004a 0x1ab2012c0090026 0x5f4370872f066a)) (q (w 0x260403188211056 0x15413f80230c12 0x3c0028001043e 0x54012801f0012) (w 0x560098001001e 0x7ec04a823d0099 0x5c003805101fe 0x66c007800504fe))) (q (q (w 0x19b2003c04f0002 0x23142248153076a 0xb8416d848d1336 0x11f419a8007017e) (w 0x212c3bb86e10256 0x15a401484cb1d72 0x75c66d86090b6a 0x9fc7578af11526)) (q (w 0x1400084a30e8a 0x5427f8ea7001e 0x1f52003c0090026 0x132c2b48d79043e) (w 0x1f5c3e880010fca 0x5600780090fc2 0x132c2b480b90dc1 0x1e7c002827f0fca)))) (q (q (q (w 0x1f7c00787d70fb6 0x1f443ec87e1002a 0x1e0048013000e 0x343c58c4b1af1) (w 0x30e4014875f043e 0x1e1c00780010f36 0x2400387970f1e 0x440038783196e)) (q (w 0x33448e4007803a 0x260038001000a 0x3600380270001 0xd4204808b00e1) (w 0xa740b580370056 0x3345b483b900b6 0x110c0038001000a 0x340ca84e70332))) (q (q (w 0x2400380030002 0xe003800f0542 0x1dcc2478e6501e9 0x140668edb0946) (w 0x6640a380010332 0x3a9a004c0070002 0x71c00c400d8006 0x6c53e82b9013a)) (q (w 0x19dc49688c506ba 0x13d406f86cb0a12 0x40038edb001e 0x3b6c016898b15e2) (w 0x142a580070002 0x3c001800919de 0x2423f800d801a 0x2c00640118006))))) (q (q (w 0x22005c011000e 0x840eb40098006 0x1c27f80011db6 0x24677800b0006) (w 0x49a001c01d001e 0x1c00180cb00b6 0x1000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h56 h59 h69 h95 h107 h123 h124 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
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
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4069 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1011 82),(R u98 Z1944 98),Z3395⟩,⟨Z379,(R u56 Z1192 56),Z2166,Z3637⟩,⟨Z619,Z1411,(R (R Z2538 u81 81) u97 97),Z3852⟩,⟨Z787,Z1746,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3963⟩⟩,⟨⟨⟨Z184,Z4104,Z184,Z184⟩,(R u69 Z1063 69),Z2011,Z3462⟩,⟨(R u1 Z420 1),Z1259,(R u107 Z2258 107),Z3688⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),(R u59 Z2609 59),Z3896⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z247,(R Z4134 u112 112),Z247,Z247⟩,(R u82 Z1109 82),(R (R Z2058 u112 112) u120 120),Z3521⟩,⟨Z513,(R u18 Z1306 18),(R Z2327 u125 125),Z3759⟩,⟨Z717,Z1509,(R Z2671 u60 60),Z3919⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1854,(R u128 (R u124 Z3114 124) 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z320,Z4159,Z320,Z320⟩,Z1158,(R u34 Z2125 34),Z3591⟩,⟨Z588,(R u59 Z1361 59),Z2364,Z3806⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨(R u18 Z971 18),(R u69 Z1898 69),Z3325,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4073 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,Z1955,Z3417⟩,⟨Z396,(R u56 Z1202 56),(R u107 Z2211 107),Z3644⟩,⟨Z628,Z1428,(R u34 (R u18 Z2557 18) 34),Z3857⟩,⟨Z792,(R Z1768 u43 43),(R u59 Z2915 59),Z3967⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4108,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1076,(R u56 Z2017 56),Z3467⟩,⟨(R u1 Z426 1),Z1268,Z2285,Z3706⟩,⟨(R u69 Z664 69),Z1490,Z2624,Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R Z2989 u60 60),Z3997⟩⟩,⟨⟨⟨(R u69 Z277 69),(R (R Z4140 u112 112) u126 126),(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1119 82),Z2064,Z3538⟩,⟨(R Z536 u43 43),(R u82 Z1323 82),Z2331,Z3763⟩,⟨Z721,Z1516,(R Z2696 u120 120),Z3924⟩,⟨Z936,(R Z1874 u5 5),(R u124 (R Z3121 u123 123) 124),Z4029⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3604⟩,⟨Z593,Z1375,(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1714 34),(R u56 Z2755 56),(R Z3946 u96 96)⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z3337,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u5 5),(R (R Z1982 u47 47) u55 55),Z3432⟩,⟨Z401,(R (R Z1232 u96 96) u120 120),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3661⟩,⟨Z637,(R u124 Z1440 124),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z796,(R u107 Z1789 107),(R u59 Z2928 59),Z3973⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4124 u112 112),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1087 18),(R u56 Z2025 56),Z3493⟩,⟨Z475,(R (R Z1286 u73 73) u81 81),(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z681,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3908⟩,⟨(R u18 Z891 18),(R u98 Z1836 98),(R u63 (R u59 Z3029 59) 63),Z4011⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,Z1129,(R Z2088 u43 43),Z3543⟩,⟨(R u107 Z557 107),(R u82 Z1332 82),Z2339,Z3774⟩,⟨Z726,(R (R Z1548 u96 96) u126 126),Z2719,(R Z3931 u112 112)⟩,⟨Z950,Z1881,(R (R Z3200 u61 61) u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3616⟩,⟨Z597,(R Z1391 u123 123),(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨Z779,(R u34 Z1720 34),(R u56 Z2768 56),(R Z3952 u112 112)⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z3351,Z4057⟩⟩⟩,⟨⟨⟨⟨Z113,Z4091,Z113,Z113⟩,Z1053,(R Z2006 u111 111),Z3446⟩,⟨(R u1 Z408 1),Z1236,(R (R Z2247 u43 43) u60 60),Z3680⟩,⟨Z647,Z1455,(R u59 Z2596 59),Z3878⟩,⟨Z808,(R u34 Z1802 34),Z2958,Z3978⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4128,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1094 18),(R u56 Z2031 56),Z3500⟩,⟨Z498,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3741⟩,⟨Z707,Z1502,Z2647,Z3913⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R u128 (R u124 Z3108 124) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z309,(R Z4152 u126 126),Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2102 107),Z3572⟩,⟨Z575,(R u59 Z1350 59),Z2344,Z3799⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1888 69),Z3319,(R Z4041 u112 112)⟩⟩,⟨⟨(R Z351 u67 67),Z1187,(R u98 Z2157 98),Z3620⟩,⟨Z615,Z1395,Z2488,Z3847⟩,⟨Z783,(R u98 Z1739 98),(R (R Z2801 u120 120) u126 126),Z3956⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3372,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4070 u96 96) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3397⟩,⟨Z384,(R u56 Z1197 56),(R u107 Z2198 107),Z3639⟩,⟨Z621,(R Z1418 u60 60),(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨Z789,Z1752,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3964⟩⟩,⟨⟨⟨Z185,(R Z4105 u112 112),Z185,Z185⟩,Z1064,Z2013,Z3463⟩,⟨(R u1 Z421 1),Z1260,(R u124 (R u107 Z2259 107) 124),Z3696⟩,⟨(R u69 Z658 69),Z1478,(R u59 Z2614 59),Z3897⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),Z2965,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z4135 u112 112),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u82 Z1113 82),(R (R Z2061 u112 112) u120 120),Z3524⟩,⟨Z517,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z718,Z1510,(R u124 Z2681 124),Z3920⟩,⟨Z917,Z1855,(R u128 (R u124 Z3115 124) 128),Z4026⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4161 u126 126),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1161,(R u34 Z2126 34),Z3595⟩,⟨Z590,(R Z1362 u31 31),(R (R Z2376 u112 112) u126 126),Z3808⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z3943⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),Z3327,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4074 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z1958,Z3422⟩,⟨Z398,Z1211,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3647⟩,⟨Z630,(R u124 Z1429 124),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z793,(R Z1770 u43 43),(R u59 Z2916 59),Z3969⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4109,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1077 18),(R u56 Z2019 56),Z3488⟩,⟨Z429,Z1274,Z2294,Z3725⟩,⟨(R Z667 u73 73),(R Z1494 u95 95),Z2630,(R Z3903 u96 96)⟩,⟨(R u18 Z886 18),(R u98 Z1827 98),(R u124 Z2994 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4141,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1120 82),Z2070,Z3539⟩,⟨Z544,(R u82 Z1325 82),Z2332,Z3764⟩,⟨Z722,Z1525,Z2700,(R Z3925 u96 96)⟩,⟨Z938,(R Z1875 u5 5),Z3197,Z4031⟩⟩,⟨⟨Z334,(R Z1178 u119 119),(R u34 Z2135 34),Z3613⟩,⟨Z594,Z1381,(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1715 34),(R u56 Z2756 56),Z3947⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3339,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u5 5),(R (R Z1983 u47 47) u55 55),Z3434⟩,⟨Z402,(R (R Z1233 u96 96) u120 120),Z2223,Z3663⟩,⟨(R Z639 u5 5),(R Z1441 u96 96),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z797,(R (R Z1795 u67 67) u97 97),Z2946,Z3974⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4125,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1088 18),(R u56 Z2028 56),Z3495⟩,⟨(R Z483 u2 2),Z1288,(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),(R Z3909 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R u63 (R u59 Z3031 59) 63),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z305,Z4147,Z305,Z305⟩,Z1132,(R u107 Z2091 107),Z3553⟩,⟨(R (R Z559 u67 67) u73 73),Z1337,Z2341,Z3784⟩,⟨Z735,(R (R Z1552 u96 96) u126 126),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨Z952,(R u69 Z1882 69),(R (R Z3201 u61 61) u64 64),Z4036⟩⟩,⟨⟨(R u69 Z341 69),Z1182,(R u98 Z2151 98),Z3617⟩,⟨Z599,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),Z2778,Z3953⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z3352,Z4058⟩⟩⟩,⟨⟨⟨⟨Z150,Z4093,Z150,Z150⟩,(R u69 Z1057 69),(R (R Z2008 u111 111) u119 119),Z3456⟩,⟨(R u1 Z411 1),Z1247,(R u124 (R u107 Z2252 107) 124),Z3682⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),(R u59 Z2602 59),Z3879⟩,⟨Z814,(R u34 Z1803 34),(R (R Z2959 u123 123) u125 125),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4130,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1095 18),Z2033,Z3505⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1302 18),(R Z2324 u111 111),Z3745⟩,⟨Z713,Z1503,(R u56 Z2653 56),Z3915⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R u128 (R u124 Z3109 124) 128),Z4020⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3579⟩,⟨Z581,(R u59 Z1351 59),Z2345,Z3800⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2733,Z3937⟩,⟨(R (R Z967 u67 67) u81 81),Z1892,Z3320,Z4042⟩⟩,⟨⟨Z353,(R u56 Z1189 56),(R u98 Z2160 98),Z3632⟩,⟨Z616,Z1399,Z2512,Z3848⟩,⟨Z784,(R u98 Z1740 98),(R (R Z2805 u120 120) u126 126),Z3958⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z3373,(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4071 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,(R u98 Z1949 98),Z3399⟩,⟨Z387,(R u56 Z1198 56),(R u107 Z2200 107),Z3641⟩,⟨Z622,Z1423,Z2541,Z3855⟩,⟨Z790,Z1753,Z2912,Z3965⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4106,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u69 Z1065 69),(R u56 Z2014 56),Z3464⟩,⟨(R u1 Z423 1),Z1262,Z2276,Z3697⟩,⟨(R u69 Z659 69),Z1479,(R Z2617 u55 55),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2971,Z3989⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4136 u112 112),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1114 82),(R (R Z2062 u112 112) u120 120),Z3525⟩,⟨Z518,(R u82 Z1319 82),Z2329,Z3761⟩,⟨Z719,Z1513,(R u124 Z2682 124),Z3922⟩,⟨Z924,Z1860,(R u128 (R u124 Z3116 124) 128),Z4027⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4166 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1167,(R u34 Z2128 34),Z3596⟩,⟨Z591,Z1369,(R Z2377 u112 112),Z3809⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u18 Z973 18),Z1905,Z3328,(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4076 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z1971,Z3424⟩,⟨Z399,Z1214,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3651⟩,⟨Z631,(R u124 Z1430 124),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z794,(R u107 Z1777 107),Z2922,Z3971⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4111,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1081 18),Z2020,Z3489⟩,⟨Z462,(R (R Z1282 u73 73) u81 81),(R (R Z2297 u47 47) u61 61),Z3726⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),Z2636,Z3904⟩,⟨(R u18 Z887 18),(R u98 Z1828 98),(R u124 Z2995 124),Z4005⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4142,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1121 82),Z2071,Z3540⟩,⟨(R u107 Z545 107),(R u82 Z1328 82),Z2333,Z3767⟩,⟨Z723,Z1532,Z2707,Z3928⟩,⟨Z941,(R Z1877 u5 5),(R (R Z3198 u61 61) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨Z335,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3614⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),Z2450,Z3827⟩,⟨Z777,(R u34 Z1716 34),(R u56 Z2757 56),Z3949⟩,⟨(R u18 Z984 18),(R u34 Z1916 34),Z3341,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4085 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R (R Z1984 u47 47) u55 55),Z3439⟩,⟨Z403,(R (R Z1234 u96 96) u120 120),Z2236,Z3665⟩,⟨(R Z643 u5 5),Z1447,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z804,Z1799,Z2947,Z3975⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4126,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1089 18),Z2029,Z3496⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),Z2307,Z3738⟩,⟨Z695,Z1500,(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R u63 (R u59 Z3036 59) 63),Z4017⟩⟩,⟨⟨⟨Z307,Z4148,Z307,Z307⟩,Z1135,(R u107 Z2093 107),Z3559⟩,⟨Z565,Z1341,Z2342,Z3793⟩,⟨(R (R Z747 u31 31) u47 47),Z1620,(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨Z961,Z1886,Z3317,Z4038⟩⟩,⟨⟨(R u69 Z342 69),Z1184,(R u98 Z2152 98),Z3618⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨Z781,(R u98 Z1735 98),Z2789,Z3954⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z3357,Z4059⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4097,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1058,(R (R Z2009 u111 111) u119 119),Z3458⟩,⟨(R u1 Z415 1),Z1248,(R u107 Z2253 107),Z3684⟩,⟨(R u69 Z652 69),(R (R Z1470 u31 31) u61 61),(R u59 Z2603 59),Z3881⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4132 u126 126),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1103 82),Z2041,Z3517⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨Z715,Z1504,(R u56 Z2654 56),(R Z3917 u126 126)⟩,⟨(R u82 Z912 82),Z1850,(R u128 (R u124 Z3110 124) 128),Z4022⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),Z2117,Z3582⟩,⟨Z585,(R u59 Z1356 59),Z2354,Z3801⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1893 69),Z3321,Z4043⟩⟩,⟨⟨Z377,Z1190,(R u98 Z2161 98),Z3633⟩,⟨Z617,Z1400,Z2525,Z3849⟩,⟨Z785,(R u98 Z1742 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3960 u126 126)⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z3380,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4072 u96 96),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1023,(R u98 Z1950 98),Z3405⟩,⟨Z395,(R u56 Z1200 56),(R u107 Z2205 107),Z3642⟩,⟨Z624,(R u124 Z1424 124),(R u34 (R u18 Z2551 18) 34),Z3856⟩,⟨Z791,Z1765,(R u59 Z2914 59),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4107,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1069 69),Z2016,Z3465⟩,⟨(R u1 Z424 1),Z1265,Z2283,Z3703⟩,⟨Z660,Z1481,Z2623,Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),Z1824,Z2972,Z3993⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4138 u112 112),(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1115 82),(R (R Z2063 u112 112) u120 120),Z3536⟩,⟨Z529,(R u82 Z1322 82),Z2330,Z3762⟩,⟨Z720,Z1515,(R u124 Z2693 124),Z3923⟩,⟨Z935,Z1866,(R u124 Z3117 124),Z4028⟩⟩,⟨⟨(R u69 Z329 69),(R Z1176 u95 95),(R u34 Z2131 34),Z3602⟩,⟨Z592,Z1370,(R (R Z2378 u112 112) u126 126),Z3813⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2753,Z3945⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z3335,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4078 u96 96) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1044 u5 5),(R (R Z1979 u47 47) u55 55),Z3427⟩,⟨Z400,(R (R Z1230 u96 96) u120 120),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3654⟩,⟨Z634,(R u124 Z1436 124),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z795,(R u107 Z1780 107),(R u59 Z2926 59),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4113 u126 126),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1083 18),(R u56 Z2021 56),Z3491⟩,⟨Z463,(R (R Z1285 u73 73) u81 81),(R (R Z2299 u47 47) u61 61),Z3729⟩,⟨Z680,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),(R Z3016 u126 126),Z4007⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,Z1126,Z2083,Z3542⟩,⟨(R u107 Z548 107),(R u82 Z1331 82),Z2335,Z3773⟩,⟨Z724,Z1534,Z2710,Z3930⟩,⟨Z948,Z1880,(R (R Z3199 u61 61) u64 64),Z4034⟩⟩,⟨⟨Z336,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3615⟩,⟨Z596,(R (R Z1390 u95 95) u123 123),Z2453,Z3828⟩,⟨Z778,(R u34 Z1719 34),(R u56 Z2767 56),Z3951⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z3343,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u69 Z1052 69),(R (R Z2005 u111 111) u119 119),Z3445⟩,⟨Z405,Z1235,Z2241,Z3670⟩,⟨(R u69 Z646 69),Z1453,Z2594,Z3877⟩,⟨Z805,(R u34 Z1801 34),Z2948,Z3976⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4127,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1093 18),(R u56 Z2030 56),Z3498⟩,⟨Z497,(R u18 Z1293 18),Z2311,Z3739⟩,⟨Z701,Z1501,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R u59 (R Z3042 u43 43) 59) u60 60),Z4018⟩⟩,⟨⟨⟨Z308,(R Z4151 u126 126),Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),Z2096,Z3560⟩,⟨Z574,(R u59 Z1345 59),Z2343,Z3794⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1627 u31 31),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1887 69),Z3318,Z4040⟩⟩,⟨⟨Z346,(R u56 Z1186 56),(R u98 Z2154 98),Z3619⟩,⟨Z614,Z1394,(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨Z782,(R u98 Z1736 98),(R (R Z2800 u120 120) u126 126),Z3955⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3359,Z4060⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4101 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u69 Z1059 69),(R (R Z2010 u111 111) u119 119),Z3460⟩,⟨(R u1 Z417 1),Z1254,(R u124 (R u107 Z2257 107) 124),Z3686⟩,⟨(R u69 Z653 69),(R (R Z1471 u31 31) u61 61),(R u59 Z2608 59),Z3895⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4133 u112 112),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1107 82),Z2044,Z3519⟩,⟨Z512,(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨Z716,Z1507,(R u56 Z2666 56),Z3918⟩,⟨(R u82 Z914 82),Z1852,(R u124 Z3113 124),Z4024⟩⟩,⟨⟨⟨Z318,(R Z4157 u126 126),Z318,Z318⟩,Z1156,(R u34 Z2119 34),Z3589⟩,⟨Z587,(R u59 Z1357 59),Z2362,Z3803⟩,⟨Z752,(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3940⟩,⟨Z970,(R u69 Z1894 69),Z3323,Z4044⟩⟩,⟨⟨Z378,(R u56 Z1191 56),(R u98 Z2163 98),Z3635⟩,⟨Z618,Z1406,(R (R Z2537 u81 81) u97 97),Z3850⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3961⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z3385,(R Z4067 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
