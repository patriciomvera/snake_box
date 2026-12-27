import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 7047094345) (lf 1085497268139327664)) (node (lf 96216999387275) (lf 11745419407) (lf 123709085573325) (lf 1933500)) (node (lf 10268893319) (lf 16443220149) (lf 15101141145) (lf 3219847)) (node (lf 10805829787) (lf 11658630518499585720364) (lf 127558852821158) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 99739700883462732043010058) (lf 133605898215603)) (node (lf 1771031555610981269512) (lf 106114751783057) (lf 8855446076609906966728) (lf 8657969249)) (node (lf 10268876937) (lf 1515577) (lf 120410617757850) (lf 133050571571216)) (node (lf 53328528793617) (lf 1581231) (lf 132506789404841) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 15435874405) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 14027432077) (lf 16443416757)) (node (lf 5570453523) (lf 32439284424723) (lf 14698569875) (lf 3326245)) (node (lf 120407194837147) (lf 136902151184567) (lf 53332689952801) (lf 131951596797976)) (node (lf 123705863954585) (lf 12953559225) (lf 4501501009324950503466) (lf 133052584837166))) (node (node (lf 112710479126669) (lf 12685025453) (lf 113813011087502) (lf 576527280542384184)) (node (lf 99516339626131) (lf 8929061900174174208146) (lf 1630359) (lf 3318163)) (node (lf 1286173) (lf 549472143847866410) (lf 860261) (lf 136349911810076)) (node (lf 352291) (lf 1630279) (lf 7449960495) (lf 113262180548666)))) (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 15638012103) (lf 1990771)) (node (lf 113809185431687) (lf 35737416622121) (lf 132505178595529) (lf 1056879)) (node (lf 10671546503) (lf 31339772796967) (lf 1794139) (lf 10939924496)) (node (lf 10671579279) (lf 12685107373) (lf 127008761233574) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 14630559834) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 120410416439435) (lf 133605831098546)) (node (lf 97317584773263) (lf 132504104607917) (lf 1728595) (lf 3187075)) (node (lf 6789122479188201341064) (lf 35737953558553) (lf 51133398294557) (lf 10939990040)) (node (lf 53328528777241) (lf 1532063) (lf 136905372803273) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 44535523139655) (lf 8121147447)) (node (lf 14161191059) (lf 92487031301390908245950482) (lf 1744981) (lf 3277117)) (node (lf 120407060603019) (lf 106115288703129) (lf 576514084926357536) (lf 10940022812)) (node (lf 106113677893785) (lf 106115557105825) (lf 13429734148748914294828) (lf 12214362166))) (node (node (lf 918828892453707914) (lf 15906218125) (lf 53331750412361) (lf 16712016057)) (node (lf 954862087250813074) (lf 7852171315) (lf 2040021) (lf 3342697)) (node (lf 103914654638235) (lf 12685107379) (lf 65427989127239) (lf 102265185058846)) (node (lf 1400995) (lf 127007486189767) (lf 1974385) (lf 126456320278586)))) (node (node (node (node (lf 89070240874630) (lf 16107044931) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 14027399305) (lf 65428660052019)) (node (lf 113811198697611) (lf 62125695688721) (lf 132505178595473) (lf 1007711)) (node (lf 1253401) (lf 531455546046693398) (lf 4501428942933745877018) (lf 105562780467216)) (node (lf 18144022470681) (lf 106115557073053) (lf 62129454243881) (lf 14631067738))) (node (node (node (lf 40133852274697) (lf 133055537627226) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 1679437) (lf 13724904574675183108148)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 12470512450370236071954) (lf 3178773)) (node (lf 50029859676187) (lf 66524816023605) (lf 12839352759550854397980) (lf 105563317338136)) (node (lf 35736342700049) (lf 864793395251757214) (lf 1080992019110232232) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 58827831861259) (lf 4058707078566841466894) (lf 13798705064518622167094)) (node (lf 12013756563) (lf 133603213615283) (lf 7852433429) (lf 3260741)) (node (lf 120409073901723) (lf 136902151184537) (lf 15101198496) (lf 105563585773596)) (node (lf 123708011454621) (lf 680003) (lf 15906480301) (lf 12214640694))) (node (node (lf 43432789811215) (lf 61026184060967) (lf 62127843434513) (lf 8255332411)) (node (lf 30238650327047) (lf 7852236853) (lf 1843353) (lf 3285391)) (node (lf 103914386137229) (lf 846779546229620890) (lf 65427854647335) (lf 119857371365406)) (node (lf 1384611) (lf 15503843527) (lf 4722875450107926020144) (lf 136351925076026)))) (node (node (node (node (lf 4764852231) (lf 123159127523406) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 1663051) (lf 4501537041969656250418)) (node (lf 6420178585566483398790) (lf 97318524526737) (lf 132506252353737) (lf 576527830432464990)) (node (lf 101715094462613) (lf 12416639127) (lf 14698561738) (lf 123154966773776)) (node (lf 18144022437905) (lf 12684992669) (lf 108807456308923179341512744) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 15033253984) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 14027432139) (lf 16443662549)) (node (lf 1204243) (lf 8855234388183685070992) (lf 133605361361107) (lf 3195173)) (node (lf 50029859659787) (lf 66524279021593) (lf 6376087631) (lf 123155503644696)) (node (lf 88521357631641) (lf 576496490458316848) (lf 61030076801067) (lf 11677769774))) (node (node (node (lf 86321394720907) (lf 133057014022256) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 114363102478534) (lf 4722911483303528562744)) (node (lf 15944596496403) (lf 133603213598867) (lf 2007253) (lf 3162443)) (node (lf 8043618172539944263826) (lf 1531963) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 123708011454609) (lf 1679561) (lf 7584211023) (lf 133053121708086))) (node (node (lf 25840603750407) (lf 495421800352890894) (lf 62128917192777) (lf 16443613373)) (node (lf 87421443301511) (lf 16443154611) (lf 16711950549) (lf 3162487)) (node (lf 846764701413228684) (lf 35738222026781) (lf 128108608643271) (lf 131951999451166)) (node (lf 1482921) (lf 1035941177416278150) (lf 132507057660081) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053792796736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 7047028745) (lf 132506990543024)) (node (lf 113809185431691) (lf 792729753094504590) (lf 132505178595533) (lf 16376496316)) (node (lf 12282175639) (lf 16443154581) (lf 16711950489) (lf 83572547584016)) (node (lf 10805829783) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 120410416455883) (lf 134156727894226)) (node (lf 2951695242168969052168) (lf 132504104607919) (lf 8265082710607389065360) (lf 8657969217)) (node (lf 12416393365) (lf 35737953558581) (lf 53332555817045) (lf 136349106503696)) (node (lf 53330676293663) (lf 1581215) (lf 136904835915977) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 868453) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 15906480269) (lf 1117027414004367540)) (node (lf 3025491222364862709779) (lf 63225878470707) (lf 16309182611) (lf 3162407)) (node (lf 102814874558611) (lf 101717107875993) (lf 53332555735073) (lf 133051108442136)) (node (lf 123705863954577) (lf 12953559217) (lf 4501501008774590709802) (lf 136351119769646))) (node (node (lf 112711552868493) (lf 15906250925) (lf 1712209) (lf 16712114409)) (node (lf 117108525670547) (lf 1482805) (lf 14161600663) (lf 3162467)) (node (lf 51131384569877) (lf 549472143847866394) (lf 893029) (lf 10940039198)) (node (lf 417827) (lf 56630151012359) (lf 7449927759) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 13490512009) (lf 67627817787443)) (node (lf 113810124972175) (lf 26941189333009) (lf 114912858284177) (lf 1056863)) (node (lf 12282224791) (lf 65424767508531) (lf 51133398278219) (lf 95667175669776)) (node (lf 10671546511) (lf 12685107357) (lf 1908841) (lf 548899))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 113263389532298) (lf 2007157)) (node (lf 97316510998665) (lf 132503030833297) (lf 63228026200147) (lf 3260675)) (node (lf 1269787) (lf 66524816023607) (lf 51133398229021) (lf 95667712540696)) (node (lf 35736342732817) (lf 1499311) (lf 136905372803241) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 15435907174) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 61028331806795) (lf 7986896999)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 6241820755) (lf 3178821)) (node (lf 120409073885339) (lf 136902151184565) (lf 4722803383716721328160) (lf 95667980976156)) (node (lf 123705863938201) (lf 869298094524989600) (lf 16175177933) (lf 113261912113206))) (node (node (lf 1171471) (lf 1433647) (lf 44535523123217) (lf 136905574121656)) (node (lf 1237015) (lf 4094107701) (lf 1745049) (lf 3178861)) (node (lf 86322065875085) (lf 12685107355) (lf 65427989127207) (lf 105563719991326)) (node (lf 1466531) (lf 113812943986823) (lf 62129856716849) (lf 12483117114)))) (node (node (node (node (lf 2617319431) (lf 16241279043) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 1908937) (lf 63228563054643)) (node (lf 113810124955783) (lf 35737416605713) (lf 132506252353741) (lf 974959)) (node (lf 252219172996694036) (lf 531455546046595094) (lf 4501428942933745811482) (lf 9664225296)) (node (lf 18144022470673) (lf 12953559213) (lf 66527500755017) (lf 15033172003))) (node (node (node (lf 84122371432583) (lf 136354072559706) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 5436448843) (lf 13724918087123332661300)) (node (lf 7674638256168252850316) (lf 132504104607889) (lf 14698586323) (lf 3277077)) (node (lf 50031738724379) (lf 35737953443865) (lf 6510338139) (lf 10201096216)) (node (lf 53328528744465) (lf 1581121) (lf 1117020816129196200) (lf 113261375242286))) (node (node (node (lf 7453250302387237781643) (lf 16107044970) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 783720904639398026) (lf 4058707078016750108686) (lf 2039929)) (node (lf 14161240211) (lf 133602810945683) (lf 1745107) (lf 3293509)) (node (lf 120409073868947) (lf 9150449853405433594024) (lf 1859683) (lf 113260167282716)) (node (lf 106113677861009) (lf 811075) (lf 131957301805228) (lf 126456051843126))) (node (node (lf 43433863553039) (lf 495422350444281894) (lf 62128917192781) (lf 8255266907)) (node (lf 87421443301523) (lf 12416622771) (lf 2040009) (lf 3277173)) (node (lf 6936696433977169445004) (lf 1548349) (lf 4353927054535982596166) (lf 123155906297886)) (node (lf 1417379) (lf 13893165191) (lf 4722875450107657584688) (lf 12885450816)))) (node (node (node (node (lf 9597689991) (lf 13825253454) (lf 9597689991) (lf 9597689991)) (lf 8486322021408760414342) (lf 58829040082955) (lf 134706483716307)) (node (lf 7600842263877932630150) (lf 132503030849709) (lf 123709085524113) (lf 8658034801)) (node (lf 10268893333) (lf 12282388631) (lf 120410617757850) (lf 126453501706256)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 108807751456828358694338600) (lf 868387))) (node (node (node (lf 900803498022609030) (lf 131956428636256) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416524425) (lf 15906480331) (lf 16443662517)) (node (lf 3422724115) (lf 1466419) (lf 120410819158163) (lf 3227941)) (node (lf 50031738740763) (lf 101717107974297) (lf 6376087583) (lf 10201374744)) (node (lf 88521357631633) (lf 576496490458316832) (lf 67627146371115) (lf 126455514972206))) (node (node (node (lf 112709673787531) (lf 136355548954736) (lf 112709673787531) (lf 112709673787531)) (lf 7315234859) (lf 936862535504150670) (lf 576527280676700216)) (node (lf 46731190542357) (lf 6863008549520194945170) (lf 1745045) (lf 3162451)) (node (lf 8043618172539944263818) (lf 33539064487979) (lf 15436898466) (lf 10469851164)) (node (lf 7084274890716363292816) (lf 1745097) (lf 7584210991) (lf 136351656640566))) (node (node (lf 43432789794823) (lf 11879702695) (lf 53331750363153) (lf 1999084)) (node (lf 100615985504407) (lf 12685090997) (lf 15101239449) (lf 3252619)) (node (lf 846763051944411276) (lf 33539064504349) (lf 128108608643239) (lf 133051511095326)) (node (lf 1482925) (lf 1646665) (lf 132506789224625) (lf 12885729344))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 14027399367) (lf 132506722107568)) (node (lf 87420906365063) (lf 1450033) (lf 114912858316945) (lf 1056891)) (node (lf 10671546515) (lf 9002857885867424759956) (lf 16711753881) (lf 85771570872336)) (node (lf 10805829775) (lf 12953559227) (lf 1044962122311188646) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 113813212455051) (lf 134156727894194)) (node (lf 97316511015053) (lf 132503030849681) (lf 8855378520966094717072) (lf 8657838145)) (node (lf 12416458905) (lf 31339772813337) (lf 53332555817037) (lf 85772107743256)) (node (lf 18143888220177) (lf 1532087) (lf 136904835915945) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 16107044965) (lf 13624254603) (lf 13624254603)) (lf 32438747504683) (lf 1062963875027697804) (lf 8121147507)) (node (lf 10403094675) (lf 63225610002451) (lf 133605361344659) (lf 3211559)) (node (lf 120407060603027) (lf 136901614297257) (lf 576514084926357584) (lf 136349643374616)) (node (lf 123708011454623) (lf 12953559201) (lf 1941613) (lf 102266795671606))) (node (node (lf 112711552966797) (lf 12684992653) (lf 53331750412365) (lf 136905641238713)) (node (lf 99516339658901) (lf 3825639475) (lf 14094483606) (lf 3211625)) (node (lf 2213753419977885646860) (lf 549472143847800858) (lf 958565) (lf 95668115193886)) (node (lf 811043) (lf 12027736542807803314182) (lf 7449927727) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 15435874371) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 1712329) (lf 64329148424243)) (node (lf 113811198713999) (lf 35737416622097) (lf 132506252353743) (lf 1007735)) (node (lf 12282159239) (lf 65424767508519) (lf 67626206978123) (lf 100065222246416)) (node (lf 720663361889681550) (lf 106115557138589) (lf 66528037642343) (lf 13825064995))) (node (node (node (lf 7305658333200028598407) (lf 14630600794) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 119860459298954) (lf 66528306159701)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 63228026183699) (lf 3293443)) (node (lf 17044376608787) (lf 66524279136281) (lf 53332555767837) (lf 100065759117336)) (node (lf 53328528777233) (lf 1499295) (lf 132506789159081) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 4058707078566841499718) (lf 7986896951)) (node (lf 12013723795) (lf 100617462112403) (lf 7852433491) (lf 3195205)) (node (lf 120407194820755) (lf 106115288604825) (lf 576514084926259232) (lf 100066027552796)) (node (lf 106113677893777) (lf 581699) (lf 16175177901) (lf 119858981978166))) (node (node (lf 43431850270727) (lf 26941189349391) (lf 62128917192783) (lf 8255332459)) (node (lf 30238650343447) (lf 7852204085) (lf 1843401) (lf 3244397)) (node (lf 103914386186389) (lf 103916399648923) (lf 57731273252903) (lf 10603749406)) (node (lf 1859747) (lf 15503794375) (lf 4722875450107926216784) (lf 131953878499386)))) (node (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 1646729) (lf 4501537042520553046098)) (node (lf 113811198697607) (lf 62126769446929) (lf 123709085556881) (lf 974943)) (node (lf 252219172996694024) (lf 531454995955236886) (lf 4501428942383386017818) (lf 113259361976336)) (node (lf 35736342749213) (lf 12953559197) (lf 66527500754985) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 15033213024) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 7315497035) (lf 16712114419)) (node (lf 7674638256168252850312) (lf 7084346957107568115856) (lf 16309199059) (lf 3293461)) (node (lf 32437673615379) (lf 66524816023593) (lf 6510338127) (lf 113259898847256)) (node (lf 53330676293657) (lf 35738222010417) (lf 1117024664621220008) (lf 119858445107246))) (node (node (node (lf 24740957921293) (lf 16241279082) (lf 24740957921293) (lf 24740957921293)) (lf 837764100167843978) (lf 114912858300559) (lf 66528440295481)) (node (lf 14161436819) (lf 133603213631667) (lf 16443416787) (lf 3342661)) (node (lf 120409073868939) (lf 9150418326558640242840) (lf 63229100089443) (lf 119857237147676)) (node (lf 123705863905425) (lf 598083) (lf 7584211051) (lf 12214681654))) (node (node (lf 25840603750411) (lf 495422350444281870) (lf 53331750395921) (lf 8255266875)) (node (lf 100615582834835) (lf 12685058227) (lf 1646745) (lf 3309941)) (node (lf 720662262378037388) (lf 35738222026805) (lf 4353927054535982596134) (lf 126454441230366)) (node (lf 1482915) (lf 127007486173319) (lf 132507057856721) (lf 113262583201856)))) (node (node (node (node (lf 10134560903) (lf 126457662455886) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 58829979639883) (lf 134706483716275)) (node (lf 7600842271574514024582) (lf 97318524493969) (lf 132505178546321) (lf 8658034785)) (node (lf 101715094462601) (lf 12282290327) (lf 14698561690) (lf 9664544784)) (node (lf 53328528793625) (lf 1581243) (lf 136905372803303) (lf 1335402))) (node (node (node (lf 900812294652502150) (lf 133055940280416) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 13758980237) (lf 16712114389)) (node (lf 3422773267) (lf 32439284441139) (lf 133604958691475) (lf 3260709)) (node (lf 87421711769747) (lf 136901614297269) (lf 6375989279) (lf 126454038577176)) (node (lf 123705863954589) (lf 576496490458251296) (lf 4501501009324950700106) (lf 11677810734))) (node (node (node (lf 112710479093899) (lf 136355683172466) (lf 112710479093899) (lf 112710479093899)) (lf 4094042157) (lf 114363102478478) (lf 545000433883349048)) (node (lf 10182981059645553156114) (lf 8929061901273753084066) (lf 1728711) (lf 3277139)) (node (lf 8043618171440365453450) (lf 67624059232307) (lf 16242204834) (lf 131951865233436)) (node (lf 8265006124671624773784) (lf 1745101) (lf 7449960551) (lf 105565599039546))) (node (node (lf 43433863667727) (lf 97318524477583) (lf 62127843385361) (lf 16376496316)) (node (lf 10671562903) (lf 16443187381) (lf 16711852185) (lf 3277175)) (node (lf 846764701413179532) (lf 33539064438813) (lf 127008828350631) (lf 136350046027806)) (node (lf 98967590600866) (lf 5436416071) (lf 132506990739664) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 13825065027) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 1646791) (lf 1085497268139327664)) (node (lf 96216999387271) (lf 35737416622125) (lf 123709085573321) (lf 1056887)) (node (lf 12282159251) (lf 1499191) (lf 1117015867118911640) (lf 86871082516496)) (node (lf 10671579287) (lf 12685107381) (lf 127558852591782) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 123159932829786) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 120410282221707) (lf 134156727763122)) (node (lf 114908697059469) (lf 106114751766673) (lf 8855446076609772716176) (lf 3162371)) (node (lf 12416393353) (lf 35737953558569) (lf 53332555816989) (lf 86871619387416)) (node (lf 35736342732825) (lf 1532079) (lf 128108608430249) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 16241279077) (lf 10403045515) (lf 10403045515)) (lf 58827026571307) (lf 1695823) (lf 8121147495)) (node (lf 12013707411) (lf 63225878437907) (lf 1089990970819895442) (lf 3162419)) (node (lf 102814874558603) (lf 136901614297241) (lf 436900847076114464) (lf 86871887822876)) (node (lf 88521223381137) (lf 12953460897) (lf 13429720636300764741676) (lf 105565330604086))) (node (node (lf 918828891648401546) (lf 15906349229) (lf 62127843434573) (lf 16712114361)) (node (lf 117108525703317) (lf 4094074931) (lf 1843413) (lf 3309929)) (node (lf 3394471143134332141588) (lf 549471593488007194) (lf 1892455) (lf 100066161770526)) (node (lf 1368227) (lf 13893181639) (lf 7449731119) (lf 12483076154)))) (node (node (node (node (lf 1335443) (lf 868419) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 15638077641) (lf 65428660183123)) (node (lf 113810124955787) (lf 62126769446959) (lf 123709085573265) (lf 1007727)) (node (lf 6715326495144419672198) (lf 531455546046693414) (lf 4501428942933745877066) (lf 102264245534736)) (node (lf 1318945) (lf 12953559221) (lf 62129454243913) (lf 13825761358))) (node (node (node (lf 13745036271623) (lf 131956025983066) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 119860593516682) (lf 66528306159669)) (node (lf 7674566190327676371080) (lf 132504104607913) (lf 12470404363979179180050) (lf 3350935)) (node (lf 32437673631771) (lf 35737953542169) (lf 53332555702301) (lf 102264782405656)) (node (lf 53330676293661) (lf 1433759) (lf 1117024664621465800) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 58827026554891) (lf 4058707078566841499662) (lf 7986798647)) (node (lf 14161207443) (lf 133602945179827) (lf 7852499029) (lf 3227973)) (node (lf 120407194820747) (lf 136902151184553) (lf 15101206689) (lf 102265050841116)) (node (lf 123705863938193) (lf 614467) (lf 132507057627309) (lf 123157516910646))) (node (node (lf 25840603766799) (lf 61026184060971) (lf 53331750412305) (lf 8255332443)) (node (lf 30238650327059) (lf 4094074901) (lf 2040033) (lf 3342701)) (node (lf 103914386186381) (lf 12550824091) (lf 65427854876711) (lf 113260301500446)) (node (lf 10773348927599370633250) (lf 127007083520135) (lf 4722875450107926216752) (lf 133053390143546)))) (node (node (node (node (lf 2617368583) (lf 119860592590926) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 15638012041) (lf 4501537042520553046066)) (node (lf 113811198828687) (lf 106114751783085) (lf 132505178579089) (lf 909407)) (node (lf 84122774184073) (lf 12416639143) (lf 120410684874907) (lf 119856431841296)) (node (lf 53328528793629) (lf 12685058205) (lf 66528037642313) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 6241787981) (lf 136905641320629)) (node (lf 7674638256168252833928) (lf 8855301943827497320616) (lf 14295916691) (lf 3178789)) (node (lf 32437673615371) (lf 66524816023577) (lf 6510338079) (lf 119856968712216)) (node (lf 53330676293649) (lf 35737953509409) (lf 67627280851019) (lf 123156980039726))) (node (node (node (lf 42333143965709) (lf 16643981418) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 113813078204559) (lf 576527280676700264)) (node (lf 7748434236364146507923) (lf 133602945163411) (lf 14295916693) (lf 3211591)) (node (lf 6862900449933387776138) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 123708011454617) (lf 11953940565911115726914) (lf 7584211047) (lf 131953610063926))) (node (node (lf 43432789794827) (lf 495422350444249102) (lf 62127843418129) (lf 8255135803)) (node (lf 10268893331) (lf 12148170901) (lf 2039961) (lf 3342709)) (node (lf 846764701413228692) (lf 35738222026797) (lf 4353927053985891008550) (lf 10604068894)) (node (lf 1417385) (lf 15503777927) (lf 132507057856689) (lf 119859653066816)))) (node (node (node (node (lf 13355786375) (lf 13825294414) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 58829174300683) (lf 134706483585203)) (node (lf 44533509398537) (lf 132503030849705) (lf 132506252353681) (lf 8658034753)) (node (lf 101715094446217) (lf 828762948696850582) (lf 14698496154) (lf 131951059927056)) (node (lf 35736342749201) (lf 1581239) (lf 132506789404873) (lf 16107044899))) (node (node (node (lf 900812294652559497) (lf 136354475212896) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749897) (lf 15906513101) (lf 16712114357)) (node (lf 5570256915) (lf 63225610018867) (lf 16309248211) (lf 3309861)) (node (lf 87421711769739) (lf 106115288719513) (lf 1843297) (lf 10201415704)) (node (lf 88521357598865) (lf 576496490189815840) (lf 4501501009324950700074) (lf 131953073193006))) (node (node (lf 95118293082253) (lf 15906218155) (lf 114363102445710) (lf 576527280676601912)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 1728663) (lf 3244381)) (node (lf 8043618172539877081226) (lf 67624059232299) (lf 827491) (lf 133051376877596)) (node (lf 319523) (lf 14228750536) (lf 7449960527) (lf 12482797626))) (node (node (lf 87420906365067) (lf 11879702671) (lf 62128917192721) (lf 1999036)) (node (lf 100615582834823) (lf 12685058197) (lf 16711950537) (lf 3187075)) (node (lf 1302559) (lf 35738221977629) (lf 127558852821190) (lf 11677319203)) (node (lf 1368103) (lf 7047028807) (lf 132506990739632) (lf 12885770304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217e38c82910f6d 0x1eba2e3c5630b8d 0x1c42430c291052a 0x2186430870b051e) (w 0x11b42ec85350899 0x175c2ec881c90c7 0x77c0f2857490cb 0x21a620683de90cf)) (q (w 0x21ae230840508b9 0x1eea436c6470ae5 0x1efa437c84d0bb6 0x21be43785d70bca) (w 0xefa438c06f04e9 0x8142bb4873851a 0x20dc2c6883e90eb 0x21e61bc83bc90ef))) (q (q (w 0x21ee046848508b9 0xf7a43ec295077d 0x191c32b487f89ea 0x14dc2a648818b1a) (w 0x1a62442c1a31107 0x11fc38d48878cee 0x11fc3834889909a 0x175c34c488b8ef2)) (q (w 0x223e195830e911b 0x21a2448c2330b69 0x225622f88938872 0x225e242848b07bd) (w 0xefa44cc4630a99 0x149c3ae489b851e 0xde43ae489d905e 0xeec1bc8754913f)))) (q (q (q (w 0x11fc0d9854c9143 0x19cc33a87e29147 0x17542ee884c914b 0x225644a8460914f) (w 0x22a632386490fa5 0x22a43ed864f10a1 0x22ae023851e9153 0x22b629985370ee1)) (q (w 0x22b4413853b0ee5 0x22c61268274915f 0x1c62459c7650ed2 0x4245ac1a3033e) (w 0x1b1a45bc1eb05b2 0xb2435b86c78dfe 0x163432f42c983de 0x22ee24183de9173))) (q (q (w 0x224a45ec40507f2 0x14742a888bf89a6 0x18d431348c18a3e 0xe8c1d087649187) (w 0x1eac04b87ca918b 0x23261ca876a918f 0x42465c5370a95 0x1f92466c1450292)) (q (w 0x1fda467c7dd0d4a 0x42468c8270d4a 0x1e2400847918f22 0x23563ca801091a7) (w 0x1b523c3c7870021 0x235e36083d70d5e 0x154246cc3f108b1 0x13ec1ef88db8902))))) (q (q (q (q (w 0x10a43fa48dd8a02 0x2386211851e91bf 0x205a43fc4eb10fd 0x205a471c7b5012e) (w 0x2062472c791011e 0x562473c8d5011e 0xf7a0acc15b0016 0x23a63fa815b8902)) (q (w 0x23ae0a6814f0021 0x23b62a888930a31 0x23be41286490f95 0x20fa3c2c7850021) (w 0x23c63e787f90656 0x1df2479c6cb07ad 0x166247ac7670c92 0x1b0247bc5db0bca))) (q (q (w 0x147a357c1ef0d5e 0x33c28e46c18852 0x23e62718460819f 0x17f247dc08f11a5) (w 0x23ec3fa48fd8b96 0x2014322880291f7 0x1f1c324880491ff 0x1f3c324883e9203)) (q (w 0x241631a86249207 0x241e3b5869f0ef9 0x242634d86a31009 0x242e3b9869d0ef9) (w 0x243634d86a1107d 0x2012487c5cb0c05 0x20fa488c7f90d3a 0x244648886a50d3e)))) (q (q (q (w 0x244e10485a10b0d 0x24563e7869d0fb5 0x117c22c804b0131 0x1fac33b882c922f) (w 0x14f43b248a5914a 0x10a428c49198f66 0x1de42ea87769237 0x1dd42f1876e923b)) (q (w 0x1dbc2ef8776923f 0x1fa41bc87589243 0x1d7c1bc87ee9247 0x249e2f387f4924b) (w 0x24a63be853b1065 0x24ae3be853d1049 0x423c0c7810021 0x14dc3ba478f8f1e))) (q (q (w 0x15543bb492d906e 0x155441c492f8ef6 0x24c64978537107a 0x1e563ca85370ec5) (w 0x24ce41b869d10a1 0x181210cc1e70431 0x16ca49ac22d0466 0x24de30185ff081e)) (q (w 0x24e62ee85d710a5 0x1fa43ba812f0eb1 0x20ec34e885a9277 0x104c302490d921a) (w 0x10e4253493d881a 0x24fe22f8461081a 0x250642985e10f7d 0x25042ed85d50f79)))))) (q (q (q (q (q (w 0x250e2f088389283 0xfd422f49458f6e 0x25261268364928f 0xd560fb81fb06a9) (w 0xd8a4a5c68b10e5 0x8d415a494d8586 0x25461f9802c929f 0x238c045894b0e2d)) (q (w 0x14d429988170fee 0x254e0db894a91c7 0x424aac28504e9 0x117a4abc109020a) (w 0x93413c495988c6 0x209a4aec69712b7 0x1a9a4afc8190a72 0xc35b89618dfe))) (q (q (w 0x91c127896383de 0x259e076831292cb 0x25a642b832b0ffd 0x25ae34b828d04e9) (w 0x1a9e35486a70005 0x117a354c32d0cb5 0x1a441b2496d8052 0x25c6161836092df)) (q (w 0xc4a4b9c14d11a9 0xa141de49758652 0x25e615d831092ef 0xc4a4bdc3730775) (w 0xa141df497d83fe 0xca4195874492ff 0x260e2aa85c29303 0x26163f8824d0f85)))) (q (q (q (w 0x261e41e85351045 0x26263e785350f95 0x262e41f85351049 0x205a4c6c1510a39) (w 0x257e4af85330a6a 0xf7a4c7c2050625 0x32c00849918912 0xb0c1b349938042)) (q (w 0x9e24cbc691132b 0xcac1df4999840a 0x11fc14885f29337 0x254a4cec6970d16) (w 0x14dc3b749538656 0x14f43b9499f8a6a 0x19ea4cfc99f1032 0x268e32d89a18c56))) (q (q (w 0x1a2c4d2c3790775 0x26a6161830e934f 0x26ae31583730cfd 0x26b639385370e71) (w 0x9d24d7c32b0ed5 0x14dc3b349b180d6 0xb0c30c49b38f9e 0x26de2e285f0936b)) (q (w 0x424dcc29104e9 0x136432147958f2a 0x26f610282769377 0xcb44dfc0ed0621) (w 0x270e16183109383 0x26824e2c20512b9 0x1d924e3c6150b8a 0x14724e4c7b70a6e))))) (q (q (q (q (w 0x14dc3bb49cb82a6 0x9344cb49cd9072 0x19ea4cbc83d0fca 0x15da4e7c6810602) (w 0x17142de45778d2e 0x274e2e2867a93a3 0x275646a85350f1d 0x117a4ebc2ad0159)) (q (w 0x17e42e949d98912 0x27762e2868093b7 0x170a4efc59f0bf9 0xef24f0c6970d22) (w 0x14cc47249e386e6 0x257c223809311ce 0x239e195894a91cb 0x27963f185330fc9))) (q (q (w 0x18124f3c5c50bf9 0x14cc41549e9850a 0x14cc41649eb906e 0x14d440e49ed9072) (w 0x1bfc36d49ef906e 0x18ac32d46db8d96 0x1b6637f86d893e3 0x27ce04980970f01)) (q (w 0x21f24fac58b0cbd 0xe1433f49f78d16 0x27ee31e867e93f3 0x27f63df828d0e3d) (w 0x27f24ffc26b051e 0x1a2c45c49fd90c2 0x53c4694a018d2a 0x280e28c851f01a6)))) (q (q (q (w 0x2012502c8eb0a3d 0x139c1ef4a07865a 0x282e27283e71413 0x10a421180110982) (w 0x28363b5853b0fee 0x234c29d84290fed 0x283e08581070ed6 0x1e2450783ad1419)) (q (w 0x283e1d6876a941b 0x284e3fa8a118a7a 0x14dc5074a0d941a 0x285626983de941f) (w 0x1fe250bc4ed1416 0x1fd2506ca0f141a 0x134c4498a1108be 0x8c013802b09ca))) (q (q (w 0x8c2308a0d941a 0x1482507ca130056 0xfc42304a13897e 0x1fd424388e89433) (w 0x2876023845c9437 0x12cc4698a1b0a3e 0x146450fc7f50982 0x14dc29d87f90fee)) (q (w 0x283c50883ad0ed6 0x139c50d4a0d941a 0x1392508c447141f 0x1482510c0270056) (w 0x1fdc3b58a2111d6 0x1fe429985371447 0x1172508c7891422 0x14643fb4a25812e))))))) (q (q (q (q (q (q (w 0x874512876b0a76 0x284446c8a0d0f12 0x8c015845a944f 0x28465088a271453) (w 0x1fd429e85391445 0x1162508c7891422 0x24c47d4a2387ce 0x14ec3b548fb8fea)) (q (w 0x287c10e87f7144a 0x1fd450d88d91452 0x139c5088a0d0f12 0x5444d487dc943f) (w 0x1cc4402832d0a3e 0x7fc34a84f109de 0x14f43b58a0d0f8e 0x14e43fb84bf1006))) (q (q (w 0x118250fca11143e 0x130447d87f50056 0x1fdc29b876b0a6a 0x284450f87f90a66) (w 0x14dc3fb876b1406 0x280e50f87f90a66 0x1fdc508c4231411 0x1dac29b853b0ff2)) (q (w 0xfc41f3821d075e 0xac5018a0d0f12 0x234c21383de943f 0xfb428e84c10966) (w 0xac47583af043a 0x14e43b587f70f12 0x283450f87f50a7a 0x101c1fc4a1f9406)))) (q (q (q (w 0x1fe450887f4944b 0x4143b585370a7a 0x287c50184c109ca 0x130c2ae857e9423) (w 0x255c10b84e50466 0x14ec3fa876b012e 0x283450887f70a72 0x280c0258011143e)) (q (w 0x13b43fc4a278f12 0x1fe2515c5331453 0x414276876b0a6e 0x28ac3fb84c109ca) (w 0x12c0088a1f144e 0x872513c7891406 0x28343c48a270502 0x2836507845e843b))) (q (q (w 0x14e429987f50ff2 0x87450f8a110fee 0x117a508c7890022 0x14d45144a27881a) (w 0x284451387f51453 0x1fe2508c21d143e 0x10a424387f70a66 0x280c51487f508be)) (q (w 0x289e508821d143e 0x14cc29a88df0fed 0x287c2238a0c91bf 0x284446f87f9043a) (w 0x109c504421d9406 0x1fe451385390fee 0x28365018a1111be 0x876506821d0fe9))))) (q (q (q (q (w 0x87450188bf1441 0x8740118a1f08be 0x1ffc039895c941b 0xebc38887dd0f5e) (w 0x145c0c681c30752 0x8c50181ff1442 0x14f43b5821d004e 0x14e43fb85350ff2)) (q (w 0x1a0210eca0d0fea 0x8e42d9495d8736 0x1702501c5fd0c06 0x13641ef4a0d8b8a) (w 0x283250fc3e71423 0x1ffc20c86970d22 0x57406984e4941b 0x289c28b84e4944f))) (q (q (w 0x287c33d4a27809e 0x154250fc04f0856 0x56429987f90302 0x28a621c84230fee) (w 0x162c13086071001 0x195c1cd87fd1102 0x18ac18083f7100a 0x19ec34088eb09de)) (q (w 0x14f429a876b0ff2 0x10e451487f5085e 0x1a2c5068a27143e 0x283602787890d2a) (w 0x287e27384ed07bd 0x1dac29b8a170ff1 0x289e027842b075e 0x28a621183af02b1)))) (q (q (q (w 0x1daa515c2610735 0x28a43fa853d075e 0x283412687af144e 0x1392506c7dd0ffe) (w 0x145c4668a2787e6 0x6f42a848cd8f12 0x10e43fc876b1453 0x1fdc21685330a76)) (q (w 0x1dac29e87f4945b 0x13c5168141119a 0x14f40a8876a919b 0x28b602787f5085e) (w 0x145c0a98a2711a5 0xea43b54a2f809e 0x28b451787f70a76 0x1ff2466c8cd141a))) (q (q (w 0x1ffc2ae89c50b12 0x1f1c25f807309ba 0x1c4428e87dd0f5e 0x70c1d483af075a) (w 0x1dac3fc87f7031a 0x1e2429e85350a72 0x2542506c8cd043a 0x13041ef88d3082a)) (q (w 0x147421184290966 0x28343fa88cd043a 0x28b6246860292a3 0x268a517c4ff07bd) (w 0x10ec2778805065a 0x70450b87c70e62 0x1fe43b5818d075a 0x25443fb85330a76)))))) (q (q (q (q (q (w 0x1a2c4668a0d0fea 0x61446d48cd8d2a 0x285c466853b0ed6 0x108c50f49518fee) (w 0x23ea4a8c9511347 0x14dc3fb876b0982 0x25443fc84e50a66 0x2546466844708ae)) (q (w 0x1542506c1f706ad 0x13942698893030a 0x1fe429e876b119a 0x285e4a887f50a6a) (w 0x44518c4c10a39 0x1e2450b802511d6 0x14f43b588cd0096 0x25443fa85390fee))) (q (q (w 0x1ff44e287fe919b 0x1ebc3e3858700e6 0xebc1d6803f047e 0x23ac0a8802d0fba) (w 0x14f4388876b031a 0x1e242a78a1b092a 0x147a01fc3d9043a 0x14f43b588cd0302)) (q (w 0xfc22d85510fea 0x11643fa403f919a 0x15440c2876b0a7a 0x287c46684f1007e) (w 0x62428f421d8966 0x286c29e876b119a 0x287c278803f043a 0x118201fc4e50966)))) (q (q (q (w 0x13043fa876b11f6 0x1fe427285350a6e 0x116201fc8cd007e 0x118447d84b71436) (w 0x1fd446685330ff2 0x1fdc29d876b0a72 0x146201fc4e5007e 0x233428c421d81a6)) (q (w 0x23ae01f87f709ba 0x23342a8818508b9 0x14ec3b585390fea 0x9d24a8ca0f11d6) (w 0x14e447549c580e6 0xfcc50248eb92a2 0x23343c485370ed6 0x14d43fa85330fee))) (q (q (w 0xfe475803f0ff2 0x255c46f808f11f1 0x1fd429b876b0f12 0x148401f87f90a6a) (w 0x1dac4ab88df029e 0xfc3c487f90a6e 0x15d61028574919b 0x23a446fc42308b5)) (q (w 0xa427684e7143e 0x1e244c980cb11a6 0x1dac29e851d0fea 0x233401f878912ae) (w 0x23a60278518919b 0x233646688eb8a3a 0xfa47cc9c70b79 0x17ba466c8cd09be))))) (q (q (q (q (w 0x109422d49518b1a 0x1fe43fa84e1143e 0x23ec3c489570a66 0x14ec3b581050a72) (w 0x283c01f88cd0fee 0x1fdc29987f90a72 0x1a2c2f9403f919a 0x154c2de47898d2e)) (q (w 0x56e243815a919b 0x42243c48d08b1 0x258436547298e52 0xbc365c3d70006) (w 0x45406d80d90062 0x258a06dc1a50226 0x20ca47dc2bd0582 0x424abc8250a72))) (q (q (w 0x12641ef41f183e2 0x1f3429c87ca8933 0x1cd429c873692c3 0x235e46b81ee92c7) (w 0x15424c9c4710be1 0xdcc34049c7881a 0x283e26c867a940b 0x20e250bc68b077d)) (q (w 0x1eda50dc81f0a6a 0x1532519c7b30a6a 0x13c2304a3588fe 0x139251bc08f031a) (w 0x1bc3864a39880e 0x12fc28c4a3b8f56 0x28fe32486a8947b 0x2906068836d02ad)))) (q (q (q (w 0x1542521c2d50c51 0x1a62522c1d9092a 0x10142c34a478c8a 0x4bc1b24a49881e) (w 0x19fc133867a9497 0x1464027842a949b 0x1a7c1dd4a4f8a3a 0x294e351869894a3)) (q (w 0x113a52ac2af0bfd 0xf252bc5d908da 0x181200fc01f0816 0x4ec289440b8b3a) (w 0x140427d83de94b3 0xa142c5860494b7 0xcdc1df865f14bb 0x28be27c8a2e94bf))) (q (q (w 0x144a24cc4930931 0x2986339841d0262 0x1532531c41d0b85 0x64c3924a6588de) (w 0x6c01e4a678e06 0x139200dc0b70166 0x8c48b4a6987e2 0x13c50e4a6b88be)) (q (w 0x29b62f38698943b 0x1eec537c6470d31 0x29ce045845e94e3 0x17b253ac2d50c49) (w 0x1c42294a7788da 0x25e43134a798e16 0x29f6293854894f7 0x29fe10685a10b01)))))))) (q (q (q (q (q (q (q (w 0x1a62540c4690a99 0xe2c3a54a838bc6 0x1b541eb4a858a4e 0x2a1e01981288dab) (w 0x1efa544c6390c45 0x163443648819102 0x1eec3df886f10db 0x2a360da83ba9517)) (q (w 0x2372547c8c50f5d 0x6842a64a9183ae 0x220644087ba9527 0x116254ac1b50a91) (w 0x151254bc45d004a 0x842304a9988c6 0x1d9254dca2707e6 0x17c254ec70b0116))) (q (q (w 0x68c3b24a9f88da 0x29de3508a769543 0x18c436986e10de9 0x11b42a24aa387ae) (w 0x16941068580954b 0x1b3e36783d6954f 0x1622554c3f50b11 0x1532448c57f1122)) (q (w 0x18d433d4aab836a 0x6840db8a8e955b 0x2ac609d8366955f 0x1c2a559c1b70e15) (w 0x8cc2d84ab5955e 0x139408185068b63 0x1b4e36983d6956f 0x195a55cc1a70775)))) (q (q (q (w 0x2aee2c686470d36 0x2af60ce81b5151d 0x2afe27b872b0a92 0x2a760d181b71539) (w 0x113a560c4931405 0x1c42284ac380e2 0x1b6e36d83d6958b 0x6843d782b30e15)) (q (w 0x19dc52c4ac78346 0x19dc099851294b3 0x2b2e0d185489593 0x17f2566c6390cf5) (w 0xcdc5284acf8b3a 0x2b4e44087c295a3 0x1f0a56ac329077d 0x156a56bcaad0d36))) (q (q (w 0x7ac170455b83da 0x85e0f3821685c3 0xb7a2aec1ed0ab9 0x7a412a42df83d6) (w 0x7a60f4825284ab 0xb7210dc1e70435 0x7ac16d425383d6 0xb761d989fc85b7)) (q (w 0x27ca472c8e5115d 0x15842cc49f3811e 0x18c62b286308b33 0xf92442c6a51109) (w 0xf3c21043e5879a 0x166e2b0859a8843 0xb2a319c5650c65 0x158c2e442cb83c6))))) (q (q (q (q (w 0x12be1e884ae8b93 0x81a258c3d10961 0x7942ac420783be 0x7960f285568ab3) (w 0x28fa2abc56111ed 0x1a8445148f78d3a 0x27f63508a349147 0x22b2164c1e30591)) (q (w 0x7844b248ad91c6 0x2596352854891c7 0x299251ac5350a99 0x14cc2884a3f8a7a) (w 0x2b1629e8ac494cb 0xa56cc69f0a99 0x1aac00146ad8d5a 0x1aae35b81ee8007))) (q (q (w 0x7ba35bc6b903dd 0x1af40f746b98d76 0x7be35f81ee8d77 0xf5a35ec6cd07ad) (w 0x1bf432843d78da2 0x194637c86508d7f 0x1b0a366c6ff0dc5 0x1bfc32846c38dfe)) (q (w 0x1ade38086b68ca3 0x1ae235ec7010d79 0x1bec36746b98df6 0xe37880028d9f) (w 0xf5a35dc6f10d75 0x1b8435a43d78de2 0x1ab637086ac8d6b 0x42368c6e10da5)))) (q (q (q (w 0x7d400841e783ce 0x7b60f6801083eb 0x420f5c1eb0021 0x1d8c00841f383e6) (w 0x1b863cc80108da7 0x42371c7a50021 0x1d2400846f18f42 0x1bee3d480108df3)) (q (w 0x4237ec79d0021 0x240fe40118e12 0x3600681fc8013 0x1562007c00f03f9) (w 0xf4c0f241fd87a6 0x7f62af81fc83cb 0x276a0f2c55f03c9 0x19244474559887e))) (q (q (w 0x1c0629a8a568dff 0x2702384c53b14b1 0x68451f47498c92 0x1e661f084588ec7) (w 0x18e43cec55b0c45 0xf1433f47a187be 0xf7c25a87a08f4b 0x3400481ea8f43)) (q (w 0x14e446d87b28f53 0x19cc2ee8a6f0f6a 0x1a62447c7bd0f6a 0x19cc34c49db8bba) (w 0x1d944f9845e947f 0x28fc29c853b0f66 0x35444784dd0a9e 0x1ef42ee855b0c4a)))))) (q (q (q (q (q (w 0x1eec32387b50f42 0x1e7627787c30f3a 0x1efc447c5cb0cf5 0x13bc3e14a578d36) (w 0x1e843ce8a5714b3 0x295e24988808f3b 0x220456dc5cb1405 0x1f0c31587a114ae)) (q (w 0x165446b48818f3a 0x18d444045938b26 0xeb43b245958f3a 0x295e20e85149103) (w 0x1a6c3df85cb1581 0x1e742ca86350f86 0x2b4439545958f42 0x55c0e281c10f5e))) (q (q (w 0x1a041b9836d02d2 0x63c31480d10f86 0x10ec21c85510c6a 0x14743118519084e) (w 0x109c28f479d8ab6 0x165425f879c9583 0x2b5c3df45958f42 0x188a3cec43f0926)) (q (w 0x13543144ad78c6a 0x76453c4add8c4a 0x2b7e4a0869894f3 0x10b2570c5df0d31) (w 0x117c22c8ae38096 0x154c4e985bc95cb 0x18e420e86730bbe 0x1ef42238a4f0f6a)))) (q (q (q (w 0xcdc1dd49d387be 0x15440c783c50f5e 0xdcc13385d3091a 0x1cac3e1867b0cfe) (w 0x1ecc1ef84fb145e 0x2a241ef863913a6 0x99c2e949d387be 0x274a544c67b0cfe)) (q (w 0x1ef24e9c3df096a 0xfd43c04ae795c2 0x1c2c430899295d3 0x11c45614993839e) (w 0x2bb60e7855095d7 0x23643d94aef892a 0x180a578c419083a 0x192434c4af392fe))) (q (q (w 0x2bde1e3860295eb 0x3400780090f01 0x2bee2e288cc95f3 0x1ecc3858ac31189) (w 0x21840d883bc9587 0x13c43958ac30f5e 0x25043d98373083a 0x120438586810f7e)) (q (w 0x118c24a843f0926 0x1a02561c9d30f7a 0x236421d8afd878a 0x2bf62e58afc95ff) (w 0x1ecc2ef8aeb0f7e 0x29143b2870b15fe 0x2bfe2a88af1038a 0x1eb2580c97b0d01))))) (q (q (q (q (w 0x63c5804b03934a 0x2bfc3d783370aa2 0x1cac3e187bd0b2a 0x2c164e98ac309e2) (w 0x2bd43d583a51605 0x23643d989930e96 0x19cc58285c50876 0x1ebc19b8551031e)) (q (w 0x1f0c3de859515fe 0x274c56184f10e56 0x2c024c9c9410f7e 0x1ebc19b89930b96) (w 0x13c40c7872b15fe 0x1ef43e18ac30aa2 0x264e27789d30b2a 0x1a62561c3850d01))) (q (q (w 0x10e451e4aff8cea 0x274c4c987b51603 0x2bac57b87be9607 0x108c21d87b30bbe) (w 0x1d9425f85190832 0x1ef452281c50e16 0x98415a4b058aa2 0x17f430186810b42)) (q (w 0x4343c04b078b96 0xdcc5284b09820e 0xcdc21d8b0b8d02 0x13c425f872b0a32) (w 0x15440c78b050f5e 0x1f0c4e989930f6a 0x10e428c49939606 0x264e27789929607)))) (q (q (q (w 0x414582c4c309c9 0x12041f8845f13e6 0x14e429d87b30eca 0xfdc2724b0d8f6a) (w 0x5343c08109161f 0x146421384231232 0x264c58684bf0a3a 0x1d224c9c59513a6)) (q (w 0x1eac313872b0576 0xe7c46284d309f6 0x13e43e1869f0f5e 0x274e4c983df0c72) (w 0x2bda586c48d0aa1 0x1a6c3d787bf0b96 0x18d43d24af78d3e 0x2bdc3e186a30f5e))) (q (q (w 0x264c4e9879d0aa2 0x2c462ce88fc8f4b 0x2bdc3e187a50f7e 0x274c3ce85950aa2) (w 0x155430a45959326 0x1e9633786988f3b 0xd3c57c49938c8a 0x171430149d38696)) (q (w 0x2c4e2e285ec95ef 0x19fa58ac5d90d31 0xe2c33f4b1789aa 0x291e52387c29633) (w 0x22e24bdc97b0cfd 0x26ac32d48b9866e 0x1eaa58ec3bb1637 0x1b942cc4b1f875a))))))) (q (q (q (q (q (q (w 0x19b456f45998d6e 0x2c543df46e58f7a 0x287454b878095bf 0x19c434c4b218a2e) (w 0x177c20e844c9647 0x2c961ca8176889b 0x2c9e0a7814d0f01 0x19ea594c63d1511)) (q (w 0xc043214b2b8c7a 0x5e406280e8965b 0x942724b2f82fa 0x19ec59686809663) (w 0x1d92599c43f165b 0xe7c1d687af110a 0x125c55983bc966b 0x2ace2ff85fd050a))) (q (q (w 0x2cde2de825b0b91 0x1ebc57c85a11565 0x18ec1b983950732 0x1d2c2e5867b0d02) (w 0x2bec3114ab38a4e 0xf7c31c84b50cf6 0x6bc4b24afb9566 0x16841308af89673)) (q (w 0x151423185fd0c06 0x2cee447863b0d02 0x1a02258c6db0961 0x2a943df46db950a) (w 0x218c00c83e4950b 0x6623685d9089e 0x1a02365c07b0d95 0x68c3a587af072a)))) (q (q (q (w 0x154c30c4b3d832e 0x2d06254850e967f 0x1a025a1c8cd0c45 0x177c3de4b4584c2) (w 0x1abc3774b478f66 0x2d2654287b68ddf 0x6635e86d70031 0x6600c85970bd9)) (q (w 0x19cc20e8adf0c8e 0x1ec43dc85c50f7a 0x1efc23685d90f86 0x17b633b8b148b2f) (w 0xeb43b28b3d1469 0x1eb42f686490f56 0x149429185970db6 0x1edc3df846d1692))) (q (q (w 0x2b9a2cbc7b30f86 0x17b633787c30c8a 0x2d0a56fca0f1659 0x19cc20e863909a6) (w 0x17142e587bd07be 0x191c59d87ba9687 0x283c1ef87c30d32 0x19cc3de4b3b9686)) (q (w 0x1f045a38b3b1693 0x165c3d987b70bda 0x2d0c3d94b3b8f6a 0x2d0e3e08b470f6a) (w 0xf7c33b8ab314e1 0x2d0c36d8a0f0f5a 0x2cec2f687c1168e 0x1ecc3e187b70b2e))))) (q (q (q (q (w 0x167c2bf45978f6a 0x162c4f346db87da 0x180c20785fe94e3 0xfdc10a85889677) (w 0x2d1e15986049687 0x13245a5c5cb07bd 0x144c28780bf0962 0x1b6a05fc7b10f72)) (q (w 0x11a423280bf119a 0x107434985c50a8a 0x1f0c32387bb0f7a 0x17b455287bf15ce) (w 0x180c5638880817f 0x2fc2a284630a92 0x1efc57386490f56 0x17fa05fc7c3154a))) (q (q (w 0xbb431844b192ee 0x12d431142ed8cbe 0x154c36d8afa8a1f 0x17143de841d0b7a) (w 0x233610685869103 0x18e4287497787da 0xbb617686568a1f 0x1eec05f86931101)) (q (w 0x1f043e18ae70c8e 0xfb42c348818bda 0xf7c2d0897695f7 0xe641cb863915f2) (w 0x2acc44086810cf6 0x1f0405f85270e96 0x1eac32387bb0bda 0x17b63e18ae70c92)))) (q (q (q (w 0xb3e167863b0c49 0x17143de841d0031 0x148c29287b10f72 0x2b9c3238693017e) (w 0x17b43df846d0f86 0x8342d385868033 0xfb41cc839715f2 0x165a106c6810f76)) (q (w 0x6410685090a7e 0x2b9c32386490f56 0x111c05f85270e96 0x6bc54740198f86) (w 0x1b7c29840bf832e 0x304257420d8d9e 0x32060c6170c2a 0x40427244af871a))) (q (q (w 0x10f4057453187ee 0x169e0868b0e8b2f 0x10f40928127015d 0x224c5278507063e) (w 0x1364203857d0e16 0x189c31484e50ec6 0x3440838765013a 0x13c2d38781164e)) (q (w 0x1f0425f85190a3a 0x192432287bb0f56 0x1f0c2238ae70c8e 0x6600c87b50a7e) (w 0x1ba2092c2b30795 0xc742c341278d5e 0x17b61f6859f1472 0xeb43d78acb0ec9)))))) (q (q (q (q (q (w 0x1b7e32487ab073e 0x11b4374c19d1105 0x25de3158aba9103 0x3e40a080850319) (w 0x6dc395874b0e16 0x1d940c78abd035e 0x1602547c8c50f5e 0x1a02204c5890812)) (q (w 0x11b42a64acb86d6 0x27d64fa8586961f 0x2c9e12f805103d1 0x1f045a6c66d0f79) (w 0x19d43de4b4f8032 0x2d4e1b6868096a3 0x13941fb855b0c52 0xf7421d85070202))) (q (q (w 0x54c3c08a4f07b2 0x14640278b510f5a 0x111c5a784bf0a3a 0x18925a7c0190a7e) (w 0x1ed25a8c63b05a2 0x6600c8b4f1692 0x15425a4c0df01ad 0x2d562738b4f8932)) (q (w 0x191459685cb0dc9 0x1b961ee87c30f82 0x28225abc5cb1659 0x13b400c87b70dca) (w 0xeea372c0190f6e 0x107422749ab9356 0x2d6e276859496b3 0x6600c87b70dca)))) (q (q (q (w 0x1eb2372c2dd077d 0x192c34c4b5d8752 0x11b42a54b5f8f76 0x1eec3258a8296c3) (w 0x1a643268b1e9507 0x1f043b287bd0bbe 0x2d8e0158216963f 0x147c254841911f1)) (q (w 0x2d8c2bf48f98a3a 0x19c45ae4b638b02 0x2c7e3e08765163e 0xf7a5aec5a907bd) (w 0x15fa5b2c4f309d2 0x13f41ef4b678b46 0x1dc36544fd8a0a 0x2da60a2851c8d97))) (q (q (w 0x13dc3954b6b8982 0x2dbe00c819d16db 0x14642e588930bf9 0x15fc26e8b6509d2) (w 0x2dbc2a64b718b3a 0xcf43354b6f88da 0x2dbc3df4b738c7e 0x1f045af801916e2)) (q (w 0x157458f87b70f6a 0x1a0258fc7bd0bbe 0xe1c33f4b5f8712 0x2d3458f4b6f8c7e) (w 0x162c2bf4b1f8f82 0x642778b1e969b 0x2dc61cc8680963f 0x2dd61ed83dd1411))))) (q (q (q (q (w 0x2dde1cb839915f1 0x2a125bcc5d10d01 0x2c4c3414a858b3a 0x2a94293874b16ee) (w 0x16742d287bf08da 0x1edc58f858b0cc6 0x3a2552c0190d26 0x5e40be8765027a)) (q (w 0x28d4032818f033a 0x1cac5538af916ee 0x2d94293874b16e6 0x1eac2a284f709d2) (w 0x23f43df4b138c9a 0x1574589846308da 0x2d943db8b1f154a 0x2b9a47ec0190f82))) (q (q (w 0x23f43e08b1f0cde 0x1f0458f866f1506 0x18a247ec01909de 0x2a143dd4a83898a) (w 0x2d1c54a87ae950b 0x11b423787bf0e16 0x259254ac54508c6 0x2ddc3a54aa5836a)) (q (w 0x1694573c5270cfe 0x2cd2542c7bb150a 0x19ec2e587bf08da 0x1eba589c64f0f56) (w 0x1d2c1b98395151a 0x2a5419085270cfe 0x1cac5898a850cd6 0x6431a8b6509ee)))) (q (q (q (w 0x1462542c7b711fa 0x2d945568a958876 0x1ed400c8b13897e 0x177c51f88fd150a) (w 0x2c4c3da4a3f8f7a 0x28fe00c88fd147e 0x2ab2542c5cd0cf9 0x165258fc3df0b96)) (q (w 0x6447e8a3f09fe 0x13fe1f8857e8033 0x1eec46c843b0cf5 0x157427f48fd8c96) (w 0x28fe3e0864b0f76 0x1e0259acabf0f6d 0x18ca5bdc0890106 0x2df630a861905d2))) (q (q (w 0xf7a5bfc63d07bd 0x2cac1ef4b299652 0xc1607083049657 0x11725c0c9db0f75) (w 0x34c59040498092 0xf745a08ab69643 0x12c011842d042e 0x236422f8af10826)) (q (w 0x1f043de866d166a 0x13fc1f885890466 0x1ed400c87b30aba 0x118c2a287b695e3) (w 0x41c534454595e2 0xf7c3c082170966 0x104c21184290046 0x8cc1f888d908be))))))))) (q (q (q (q (q (q (q (q (w 0x16242a28a9915e3 0x15743db83f109fe 0x21fa2a2c0190f66 0x1cac22c8b418846) (w 0x19145c04b83957a 0x1f043de866d0f86 0x2be22a2cb350a8a 0x19fc59ac393071e)) (q (w 0x2e1e17282c8970b 0x1eba5c4c41908b9 0xe7c1d68aa19542 0x2e361f587809717) (w 0x2db25c7c023042d 0x2afc3e14b6d957a 0xea45504abf8f6e 0x10a451e4aa1873a))) (q (q (w 0x643d98b091723 0x152454c8b829727 0x104c4484a998f6a 0x1a6436f87b69707) (w 0x1ef44a08a990ce6 0x1ecc55f87b707e2 0x2da43a546df8032 0x22c2628765032e)) (q (w 0x34428e4a9996f6 0x2bfc3de4b958c4e 0x21bc2a48aa10f5a 0x2afc36f87bb0c8e) (w 0x10ec2fe46df8f6e 0x2e5e241859d11b2 0x1ef25ccc4dd08b1 0x120c4c84b9b93b6)))) (q (q (q (w 0x288e2448a229323 0x117a5cec2610cf9 0x2b8e1f888d915c6 0x2e7e1ec83e715c9) (w 0x29525d0c2f505b5 0x172c3d04ba38b42 0x130c07b84e4974b 0x280a5d3c45f16f6)) (q (w 0x12445d383f1174a 0x2ea617a867e974b 0x2abc3958ba50e15 0x1ecc3298549157a) (w 0x2a645724ba58032 0xf9c24483d908be 0x2e942a48aaf0e16 0x643d986df157e))) (q (q (w 0x1bd22a2c5450f6e 0x115c28d46df8da2 0x12ec28e445789ca 0x25664ac8882957f) (w 0x2da25d2c2151551 0xfd42c34bab898a 0x10fc47e4bad842a 0x198c2d28b770d06)) (q (w 0x1f0c3dd8a3f16ca 0x23f63e086450c96 0x1a0251fc4d3098d 0x23645718baf8876) (w 0x8cc5bb854d08c6 0x1d2c2ae85890afe 0x15143db87b50a4e 0x2ec600c87b307e2))))) (q (q (q (q (w 0x2ece06980cb14d1 0x19bc5d88b9b0f75 0x149c3a588fd0f82 0x1ecc2a287b70f6a) (w 0x2e0c2bf48fd8032 0x2d5e1ee8b569707 0x1a0432085cd15f1 0x167c5bb8ae707be)) (q (w 0x2e6e293874b0b42 0x13fc2c4889915e1 0x23f43db83f10aba 0x2d9a47ec0190f66) (w 0x8b410b4af187d2 0x1ef433689da96cf 0x1b7e36f8b7c93b7 0x276a5d8c43f07bd))) (q (q (w 0x1f0447e87bb0c96 0x1b4437a82ec91fb 0x10ec556850685db 0x23645d383d907ba) (w 0x27f4231870b15c6 0x643d983f10a9a 0x276e3df88fd0f6e 0x2ed62d283450cd5)) (q (w 0x276c559889915c5 0x15143db80190f66 0x116244cc7b511fa 0xf7c26e843f0876) (w 0x18d4556862309e6 0x276e32387c30a1e 0xf7c2e58aad1405 0x2ede2ad850f173e)))) (q (q (q (w 0x156c2ee89db0d31 0x643d988990f76 0x1ed43de867311fa 0x18ac31a8ad29133) (w 0x844ac876493b7 0x29a45d987810212 0x23dc3d5495987e2 0x18ac1f384e51726)) (q (w 0x156c28786230a0e 0x108c43f872b12b2 0x146448d851d0f86 0x23f43db84bf1626) (w 0x226600c87b31132 0x108c4708b210a31 0x25661f5845e91fb 0xdb43d6867506c5))) (q (q (w 0xaec2e988e10256 0x19fc312837304ce 0x1ef400c87b30cf6 0x2db43e14ad393b6) (w 0x12ec5b44b218c8a 0x10a45744b6987be 0x1eaa574c45d08be 0x2db63dd864f1716)) (q (w 0x1edc44c8b210f49 0x2c861a489ba8f4b 0x1f043da89410f49 0x2e4e09e818c8f4b) (w 0x2cc057823716ed 0x287402c817916ef 0x10f45bb86809773 0xf9c27583df0876)))))) (q (q (q (q (q (w 0x21fa5bbc45d08be 0xfc45d38bbb890a 0x1edc44c8abd0e56 0x174a5d3c0190f66) (w 0x18e433d867f0732 0x2ef6242848b07be 0x1ebc1428a9d0169 0x17141ca80370be2)) (q (w 0x276c33d867f15ce 0x2e9c4378abd0e56 0x1d2c2a1818f177a 0x1edc44c85450a4e) (w 0x2ad43df80190f66 0x1edc3da88990f4a 0x1cac0c78b768a87 0x1d2c2a18491157a))) (q (q (w 0x1ecc2a287b50a4e 0x1e963db88990032 0x19fc1e583511641 0x2a743d783950566) (w 0x63c00c87b30f4a 0x15143da85270e96 0x150c44c8abd0e56 0x2acc5db47a58f6e)) (q (w 0x2ee421649db8f6a 0x2e6c5db4ab388ba 0x2acc54e87af168e 0x1c2c24887a513b6) (w 0x149c3a58543155e 0x63c00c87b30f6a 0x150e3db85451132 0x117c1f48b6915d1)))) (q (q (q (w 0x2ca40a28b8c8a8b 0x155454587c311f2 0x19b42a287bb0c96 0x2ee43de894107c2) (w 0x22640c788fd08be 0x1e962a180190f66 0x2cf40be82690ba5 0x39c0c788c5072a)) (q (w 0x276e55e872b07be 0x3cc545c4290f01 0x5040c68a8f0a3e 0x276c3d783b10346) (w 0x63c3d284850916 0x2af43958aa11716 0x22642a180190f66 0x37c59247a58f6e))) (q (q (w 0x2a745bd87af028a 0x1cac0c787a513b7 0x1edc2a18899157a 0x2b4a3d2c0190f66) (w 0x2a645de8ae90ab6 0x1ecc3d287c11756 0x150c05f874b0032 0x16f23d2c7b71132)) (q (w 0x17742aa857314e2 0x151420c83e10f76 0x1ecc3de845d08be 0x63c4ed4a718032) (w 0x2fc3a58abd0e56 0x2a3c56380b493b7 0x1f045d587810066 0x2ee42a28b6d14e2))))) (q (q (q (q (w 0x23f43de867513b6 0x1e9455084910f5a 0x1ecc55e872b031e 0x150c05f874b0032) (w 0x1edc55a87b71132 0xe340b940bf9132 0x151627780be8a87 0x1ed44a0866f148e)) (q (w 0x2d5c50447a58f82 0x1e945cf8545017e 0x1ecc05f8b7502b6 0x1e9605f8b5b0032) (w 0x19b44a084ef148d 0x1eb605f87bd0f82 0x157453585831701 0x19b42a287c30c8a))) (q (q (w 0x2a420987c10f7a 0x282449e840708be 0x1e942a887ad11fa 0x643d98b7502b6) (w 0x160c3dd4899817e 0xad434c822d0bba 0x117c0548899038a 0x17342098407127a)) (q (w 0x1f0c5968a090c8a 0x19b43d6854511fa 0x1ef42a887c10aba 0x2fc5ba815b0f4a) (w 0x2fc5ad80190f66 0x16ac3318b848033 0x151631f867e817f 0x17341578af9166a)))) (q (q (q (w 0x1e9605f85fd0c0a 0x1a743e186a50f5e 0x2dfa3d6c6a10f7e 0x1a043ddc67f0b96) (w 0x1a0452a8b349133 0x274c26c866a93b7 0x172c4e9c5cd07be 0x1ebc20680bf13b6)) (q (w 0x1efc34e87c30d4a 0x19f24edc7ad0d42 0xaa459a8af90c7e 0x1eda504c5ff14aa) (w 0x1a6c52c49db93b6 0x291e00c89db0f7e 0x28252cc4ef13b5 0x1abc1f28055002a))) (q (q (w 0x1af436a83390dae 0x18ac294846b0cba 0x1a0c289844f05c6 0xf242b38a7915f2) (w 0x107414282390552 0x172c3de86031406 0x287c03881310862 0x1cac3b2874b0e16)) (q (w 0x75c0e281d103b2 0x162c2098551031e 0x1a143bf87b10f72 0x1a7c3d786890d0e) (w 0x19fa00ac0190f86 0x172c50f40558c76 0x1ed452c80150bfa 0x291c00c89db0f66))))))) (q (q (q (q (q (q (w 0x2862738498802b 0x644ed8a47002a 0x1d2c2938546802b 0x2abc31e867f072a) (w 0x120c244870b07be 0x1ed43d684630922 0x1a743e186a50f5e 0xc421e4c6a10f7e)) (q (w 0xf2400c43e581d6 0x13bc3db43c9802a 0x287a2a3c3c908d7 0x1efc2ca865d96ae) (w 0x642a387c30d36 0x12345cf83c90f6e 0x151c3e1869b0f7e 0xf243db80150032))) (q (q (w 0xf262698a4e802b 0x1af62e5854787be 0x1eb420680bf1412 0x1a843d787c30f7e) (w 0x5400c86a50d3a 0x2b7a385c46b0daf 0x1efc27685950d7a 0x1edc38587c30d36)) (q (w 0x1af600a80190dae 0x1a843d787a50f7d 0x11ae00c846b0d4a 0x2caa36bc481145d) (w 0x1efc24180bf13a6 0x1edc35286a10f5e 0x64235840d0dae 0x23f450f40bf8d7a)))) (q (q (q (w 0x1a6c3db87bf091a 0x1af405f87c30d3a 0x17f200ac0150032 0x662e5867b0cc6) (w 0x2fe20982390b69 0x1f5211cc43d00cd 0x177c3e5446b8ce6 0xfc445446bd8faa)) (q (w 0x1d2e09e87848e17 0x115a121c24304e9 0xcdc3ed44578982 0x1e96293854a8eff) (w 0x1eb623084850859 0x289c1f9851708c1 0xfcc26988948f73 0x4fc3a547bd944e))) (q (q (w 0x1efe14a83bc8e97 0x1f3247ec07d04e9 0xa3c1de49d3883a 0xa1c14486aa93b7) (w 0x291e2938b389413 0x7ba487c497121d 0x1e1252cc2870512 0x1f52538c00f001a)) (q (w 0x9ec2c34a798bbe 0x17842ee87ab0fa6 0x101c20987d5127a 0x1c340d089fc951f) (w 0x1a5c463808d0ece 0x117c2ed87ab0f96 0x101c54787d70f96 0x2d9a463ca79081a))))) (q (q (q (q (w 0x1f3a53cc02304fa 0x2e52463c8c709da 0xf7457284d909a6 0x117c1408588951f) (w 0x177c3e585e10f56 0x15743ea85dd0fa6 0x10ec13f86029533 0x1e1454c8a8f07be)) (q (w 0x116422f804b012a 0x1f5c2f087ab118e 0x1f542ef87cb0baa 0x29c60048a70918f) (w 0x1d9a547c5e30f95 0x1a245494a99875e 0x12343e784630d2e 0x17543eb84910e1a))) (q (q (w 0x1f542ef87cb118e 0x1f542f087ab1532 0x17741f887d2918f 0x147a463c8c70faa) (w 0x28141de421d843a 0x2a761cb867e9527 0x2a861ef84d90cfd 0x287a557c2090b01)) (q (w 0x231c35e4ab38872 0x2ad621c842c918f 0x1a6255ec48f0aa1 0x8dc00f4ac78d4a) (w 0x5f2569c0af0166 0x6a062c179018a 0x2b9e05b823f082e 0x2ba613082630d01)))) (q (q (q (w 0x1e12590c2330435 0x180a592c0890106 0x10742894b2b84c2 0xd241a68a70966b) (w 0x2d1e1f483de967b 0x1bd43184b5b91c2 0x1a2c1dd463185d2 0x1d5c1bc8773032a)) (q (w 0x22bc0a987e5028a 0x2d9e27b87388deb 0x1bd45b4c32911e2 0x87237ac9b3007e) (w 0x2db6457899f0846 0x189c4cb83a11391 0x2db41ef84d9139a 0x3440a9812b0dea))) (q (q (w 0x130406584e507ce 0x1bd64d9899f115e 0x18242aa89d115bd 0x273420c86910d2e) (w 0x22bc4cf842316ca 0x188c31588f6932f 0x159c2ad89970ef6 0x26b45b2877d0a2e)) (q (w 0x22bc4cf842310fe 0x28844fa49978a6e 0x1dd45d983f10f2a 0x1df44d6832d132e) (w 0x10a428b8b6510fe 0x267c34a868b0846 0x1de24cbc537115e 0xf7c2c58483133a)))))) (q (q (q (q (q (w 0x10342c387071392 0x8c04480950966 0x118402387951536 0x267c5d988d907e2) (w 0x2ec24cec537115e 0xe944d949f5881a 0xa444598277040a 0x1c1c4e484830ef2)) (q (w 0x1ac044809507be 0x1a5c54b8461081a 0x12cc4ce89cd125a 0x22bc29b83f3144e) (w 0x268430a4a21933e 0x1d1a5b6c6910d2a 0x288428f4b75835a 0x26ca510c773115e))) (q (q (w 0x32c4cb8795021a 0x146c065879496ef 0x2dfe12685be96f7 0x55422287690b8a) (w 0x116a5c0c6910d2e 0x117a5c2c3f30112 0x170a5c5c3f30112 0x4343ca4b8d8aa6)) (q (w 0x1a5c47c4b95820e 0x139247cc6910d2a 0x267c457842916ee 0x267c54d8b7a96ef) (w 0x11c28d4a9b915e 0x1e5228dc42908c2 0x11625bdc091012a 0x8451044898912)))) (q (q (q (w 0x288445587949443 0x22bc260899f08c2 0x2e0421f8b6c9157 0x273428f80430952) (w 0x1e5425f89310ef6 0xf9c1ef84c107e6 0x22bc259899f1156 0x98410d82829443)) (q (w 0x18fc10dc39b03ee 0x2cb434083ab0742 0x272450e843f0cf6 0x11c0aa81491442) (w 0x1e541ef851f009a 0x267c45583f307ce 0x12cc25f84c10ace 0x23e44e648ab915e))) (q (q (w 0x145c25f89310ef6 0x1472455c8af1156 0x23e64578519132e 0x9343a3837912dd) (w 0x1e543b4803f028a 0x26cc1f983a5073e 0x10a447c812b16ee 0x1dcc4cf85190a3a)) (q (w 0x25be45589cd115e 0x26ca4cbc2950be5 0x27241d588f991f2 0x22ae3b988ab12de) (w 0x29a428d8b9511f1 0x22ac3ba83f10ee6 0x2e0a47cc8af133e 0x15745b283df0db6))))) (q (q (q (q (w 0x22ac3ba83f10846 0x22bc25984bf133e 0x25bc4ce851e92df 0x22bc45587750ee6) (w 0x25f42c448ab91f2 0x23e453d855c91f3 0x13a44d6883f065a 0x3ac34a84eb09b2)) (q (w 0xfc428d8b951366 0x29a445788ab0a6e 0x1aa441f48f9933e 0x189c211862b16ca) (w 0x26cc34a868b1426 0x26b40668bb3172a 0x2254010879501ee 0x14dc1f8851b11f2))) (q (q (w 0x267c53488af1156 0xf7c2118a9a92df 0x25bc2ae857f0826 0xfc4534851b11f2) (w 0x139247cc8af133e 0x267c457851b1536 0x27241d387e492df 0xc4c18882050586)) (q (w 0x3ac47c892d0d2a 0x26cc5b2883f065a 0x26b4272851b172a 0x267c4b7842310fe) (w 0x20f44558537115e 0x7aa4b7c8ab0a6e 0x18a444a80cd0042 0x156c28d896f0a1e)))) (q (q (q (w 0x23e4457899f09ca 0x267c21185188a37 0xf9c47c87a1115e 0x170a3d0c99f0a36) (w 0xeac4e4896f849a 0x147420c87e50dea 0x1a4434b85191396 0x27344558537115e)) (q (w 0x23e449687a11262 0x267c28d83f30f2a 0x7dc14d89368a37 0x1e86528803e8deb) (w 0x267c457891b0a35 0x93456587e48a37 0x217c4e4869704ea 0x1ac4e688ab0a6e))) (q (q (w 0x116420683df087e 0x1e5404a80890a2e 0x12cc44a84c1008e 0x267c28d84dd115e) (w 0x23e634b82768a2f 0x272249bc26b10be 0x116424289370122 0x8c5b287950846)) (q (w 0x1ac2c48b8303fe 0x22ac29b899f112a 0x137445784b30982 0x225249bc5e90a36) (w 0x12cc260899f16f6 0x25f628d84dd115e 0x145c45786c1133d 0x103447084a6933b)))))))) (q (q (q (q (q (q (q (w 0x145c45785e9133e 0x2d9443b85f2894f 0x1a2c25384590846 0x24dc26e899f0d2e) (w 0x22bc28d84bf0aba 0x22ac29b897d10be 0xce444d803e894f 0x18bc36a86af073a)) (q (w 0x1f940cc8abb0c5a 0x93412389ad107e 0x108c4f0887f16ca 0x11dc23e84590832) (w 0x22438c84a708c6 0x267c345899d0f2a 0x13043c988351016 0x25f44e484dd107a))) (q (q (w 0x24dc4968931139a 0x12fc45585370aba 0x267c44a88af0a36 0x146c26e88af0966) (w 0x1a5c4f385bc8673 0x104c49689310d22 0x27342ae83df0db6 0x12fc20c84231126)) (q (w 0x22bc25983391076 0x146c4558537133e 0x116451188ba894f 0xce441d84a70a2f) (w 0x22ac29b899f09ba 0xce6457851b0966 0x128a253c24d12d5 0xca41dd451b8872)))) (q (q (q (w 0x1e5619483108c5b 0xb6a455c10911a9 0x22be314862305f2 0x117a45dcab508bd) (w 0x25d401f492d917e 0x18b61bc862c9263 0x130449bca2509c9 0x25f625f862892d7)) (q (w 0x267615d82c3107a 0x12fc31182f90c51 0x267c16d8628933f 0x1a543ca49ad897e) (w 0x53c0a689d48f2b 0xce24d9c95f0672 0x4143c849c9875e 0x8cc10b49cd8212))) (q (q (w 0x2cfc10bc57f0b12 0x24c26188310586 0x12a4269889511ca 0xce4348869514d2) (w 0x1f344af83f11392 0x10644b7882c93ab 0x62c10b84610aa6 0xea43f189d50212)) (q (w 0x1a4434b83f1075a 0x27243da895f0672 0x20bc248871693ab 0x2b524f0c28f051a) (w 0x278443f8737036a 0x279e230845f0872 0xca441984f70e6d 0x1c5c0db894b12a6))))) (q (q (q (q (w 0xfc34589e70116 0x279e1d687cd0746 0x254e04589530e2d 0x22f4501843b08b9) (w 0x226c2a087889427 0x284c417858d051e 0x13dc419832b12a6 0xfcc345887f09d6)) (q (w 0x8fc05a454187ce 0x278430287170b66 0x20bc50b8285051a 0x1a5434588331172) (w 0x10f456945b38652 0xa344f0871708ba 0x22b42d98b65077e 0x150439b81b50652))) (q (q (w 0x1f341d1803f0d16 0xce44f383e7075a 0x27243da882712be 0x1cda2d9c9d513d6) (w 0x93441c48ad836a 0x254e1d183389173 0x2d224eac1ab10f1 0x1ac47c49e18986)) (q (w 0x257c0458719051a 0x1edc4a9803f0672 0x23e64e485b30a66 0x12a426189b51079) (w 0xfc410b8a690aa6 0x1a5447c8205106e 0x27243db895f0d22 0xea43f283ad0f9e)))) (q (q (q (w 0x41400385b30a66 0x2da43e748f98672 0xde434583b89427 0x10ec13480689443) (w 0x1244301845d0166 0xa3c146883b0e32 0x1d5c5098a21050a 0x41447c818d027a)) (q (w 0x27243db895f0016 0x1f941d68953007e 0x16cc29983390752 0x2e2c50e88d491f3) (w 0x20ec38c8a218922 0x2352511c28f051a 0x29ee22f8a1d07e6 0x285a54dc4d3144d))) (q (q (w 0x4fc3ab81ab1426 0x120c1ef8a9b11aa 0x288c1d68a210e32 0x27243db8953007e) (w 0xce40c68a7b081a 0x16cc29988f911ca 0x69c39c4a2192be 0x21dc50984f7142e)) (q (w 0x288c09f87570f12 0x29ec2318953007e 0x257c47c88e5031a 0xeb44e487b70ace) (w 0x14cc510883b0672 0xfc441b47898b66 0x1ef446a8a370f12 0x16cc299895f0672)))))) (q (q (q (q (q (w 0x27da3c4c8f911ca 0x6c450b4a218362 0x27aa511c329051a 0x257c34a83f1131e) (w 0xca407589c90f6e 0xfc3c480fd0e72 0xce41d687cf12a6 0x1c624c7c5b30a66)) (q (w 0xa3c146883b0922 0x29ee34a8312946f 0x81441b8b8d042d 0x106441c824d14f6) (w 0x1ce4194898f08c2 0x1e24075810901fa 0x1f3c3f288f911ca 0x254c01f83ad0752))) (q (q (w 0x257c2d985330f6e 0x272419c86910d2e 0x1e2620c85c28b67 0x2352472c14f12e5) (w 0x11540c680f901e6 0x16cc19c851f0852 0x1f944ea875691f3 0x257e1d6833892a7)) (q (w 0x251a45cc8b90fc9 0x252441c49738126 0x4ac4e487b70d22 0x1f940a0875706f2) (w 0x252619c85b302a2 0x1f3c19488f90e71 0x3a247cc94912be 0xc0c0c688d501f2)))) (q (q (q (w 0x10a422a80c909ae 0x147428f81770cfe 0xee41b983790eae 0xce43458a3711f2) (w 0x25244e487b70b66 0xe415880b488ab 0x2403385d30126 0x9a446a83df01d2)) (q (w 0x10a406484d70606 0x5dc0bc867f0d02 0x1d5c470851d0a3e 0x1a2c1dc837306f2) (w 0x11544a485b30672 0x3cc21488d48607 0xce40c6845d01f2 0x238427e44d78b66))) (q (q (w 0xc0c47883290e72 0x257c3e783b30b66 0x135c00f43039292 0x22c05a823f08be) (w 0xa3441d87190c0a 0x11541818285051e 0x25244e487b70672 0xc0e19c83a90fca)) (q (w 0x21403f8a3111a9 0x288c4c444558672 0x115438c8339075a 0xee226bc9c90f6e) (w 0x284c27b898b1636 0xeb41d986950d16 0x115438c828d0672 0x135c39c89c90f6e))))) (q (q (q (q (w 0x147a22ac5b30606 0x270c4c344d78096 0x1f9434a84bf11f3 0x1ce419480eb0752) (w 0xce41d6898901fa 0x262434a88f89293 0xce41d487e5075a 0x23e45c689ac91f3)) (q (w 0x148420c8a1b049a 0x41439c83291292 0x11540c680eb01fa 0x1edc2d986910d2e) (w 0xc0c1d689891392 0x115619c83a90fca 0x15de10286950aed 0x15dc2a9899d06c5))) (q (q (w 0x13941f083f713de 0x26244e487b70d22 0x12fc4a689868aef 0x61c3ab83790aee) (w 0x115409581411366 0xeb41d489890fca 0xc0c2d983390d22 0xc0c1d187f88607)) (q (w 0x62419c43038672 0x15de209858688ab 0xa3413a824d1435 0x1ac34b80850e2a) (w 0xe8c01f89c90f66 0x14d419c83a90fc2 0x135c3c746918606 0x14d422a85b30982)))) (q (q (q (w 0x16cc28e86910606 0x414394445588aa 0x1a461f8858889af 0x23c4f9894b0021) (w 0x23e619c80930116 0x1bea0c5c18b0671 0x23e4195894989ee 0x22c0088303036e)) (q (w 0x252e19c808f0126 0x252c4afc3a3007d 0x1154049808f0f0a 0x23c39483ad0672) (w 0x252e19c84550126 0x252c22bc14d08ad 0x62c19c84550b66 0x115422b85b29297))) (q (q (w 0x23e20c5c18b0672 0xe8c3c2803f0652 0xce4049808f075a 0x252c0c580110366) (w 0x1154047808b0126 0x1ca20c5c3030672 0x1156194832b1292 0x1be422a81af134d)) (q (w 0x262a22ac7850f0e 0xca4195873509ee 0x1f843a981af134e 0x14d422a87b91312) (w 0x5041d483ad0606 0xfc2d9818d029e 0x115619c818b0746 0x115e214814f0a3d))))))) (q (q (q (q (q (w 0x81434a83a31261 0x7b42c486e10f0a 0x14723dcc45703ce 0x3ac3dc84e3030e) (w 0x115c08580fd09ae 0x42422b87810212 0x115e25f851c830f 0x1f843ca82c3130e)) (q (w 0x1cd41d183a9007e 0x4240c389b31312 0x1154075810b01fa 0x14d42d989c90672) (w 0x33c0c641878606 0xce40c58187029a 0xfc410b40cf8b66 0x33c0c08338830f))) (q (q (w 0xc0e148870e8317 0x115606781830671 0x13043de86c10e51 0x147a271c7370a3a) (w 0xa3c56a45b39682 0x130421487848f03 0xeb428e87bd0a3e 0x1f3c29987cd0306)) (q (w 0xce40c583ad019e 0x1c6429987168f2b 0x1ce429987368f73 0x1edc29987b491f3) (w 0x138c0c78ad49263 0x1e02271c5090b66 0xfc067818f0d16 0x254a2d9c3390746)))) (q (q (q (w 0x279a4a4c68b0a66 0x1ee44a488270a82 0x16cc47c81b9037e 0x33c345828f09c6) (w 0xfc1d487950ace 0xce40c584550746 0x147c2608a8a89c7 0x14cc3de87b50a3a)) (q (w 0x272422a84e30f6e 0x79c20444e38316 0x10a42ae83df0dc2 0x12fc25984c10846) (w 0x60c3de851d0a3e 0x138c19c818b019e 0x1f3c29987cc8a83 0x1e564e489308b67))) (q (q (w 0x117c22a88bf14d1 0x15044f583f11432 0x24b4534445589c6 0x2252271c3f11432) (w 0x20ba2a0c4d309ba 0x9ca3dbc83b0a66 0x27b4301824d050a 0xf7c45e845d0876)) (q (w 0x1ef422a87b70d2e 0x27ac10283a913ca 0x1e541d685b309c6 0xce42a08a3909ca) (w 0x13644c0897a88ab 0x1a2c22a84eb09d2 0xeb42d980cf031e 0x115619c83a3007e))))) (q (q (q (w 0x11522d9c3f10b0d 0x60e19c80cf0306 0x147222ac24d1305 0x60e0c581830a82) (w 0xe8c01f83ad1425 0x63c34583bf0672 0xce41d1803f019e 0x1ce431687568317)) (q (w 0xa3438c81bf0376 0x63c34587e50316 0x26241d489c91466 0x33c1d1803f075a) (w 0x18b43a9418b8672 0x1c540df81bb0e6a 0x1d4a2a0c18f051a 0xca41bc87350372))) (q (q (w 0x1f842a083bf077a 0x63c345818b0a6a 0x26241d489c91466 0x33c1d1803f075a) (w 0x28c20c1c1830672 0x9341b0418b829a 0x13940128a248a83 0x8c01285888c5b)) (q (w 0x1e5614782748d2f 0x33c19c81850305 0x60e0a0851e819f 0x20da19cc4631711) (w 0xfac4ec47b7840a 0x22f6262851c8f73 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,11677712430),(12,136905372598477),(13,515043509127709532471063355532),(15,109412682498185),(31,12885680192),(36,936862535503929483),(42,16308994229),(80,16175079633),(95,136355549880497),(96,836884343148369394202361675860),(98,846764701413171340),(103,1835103),(109,16616891573866337339903824486547464202),(146,8892199941622528737425),(147,13318999609771288756258),(172,981886983952629915),(173,123709286916303),(193,120410080534685),(195,8523413689381267292294),(197,14698143891),(242,194620672491619),(243,91819019944070),(244,95669055742090),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(254,194621209362531),(259,10847144912192706764806),(262,247616118703174372530829410332),(267,8523413684433464967302),(268,1035923583082487942),(269,313091682872998208164800610350533086134406),(270,14698496147),(284,914325292021031050),(289,770176012641493006),(297,1089973376620331187),(298,102266125508746),(356,282280554095039643588122443794),(357,11289920815357093109778),(359,133605830877365),(365,837769598330101906),(366,1080959577744744497),(367,1089971177462849682),(368,1089973376486105234),(374,21270102396309003313164145868476579906),(385,6862837375892594237487),(386,73751411801025943633633427),(412,113808983597131),(426,1116994424628682904),(484,120410819117260),(491,14794739153262386675778),(498,680108418677530674),(516,127008761258150),(517,1121528813870252208),(528,12175256455500821782538),(550,3948026620171965292614),(554,302092130261712345670204481583),(555,16309248154),(565,100063813263414),(579,1085491219147604166),(580,1085481323207401670),(588,132506252378321),(595,32342270848831749764554766),(599,7121294487350735511691),(600,72846488539889685341110304),(619,5866749245605387747352),(625,127007485771918),(638,16711778457),(639,127558852821199),(647,16309305557),(651,1085484072322023622),(653,8265082710607321956496),(664,127007687123079),(672,4501487472134567903279),(673,58337349238422802915295372),(674,16711647413),(675,120410349338824),(683,13282155690358707970088),(684,130306155094188),(685,1884387),(686,1982691),(698,35667370430758769427669039),(699,127007083511974),(713,20106703344301110340738612848971055138),(714,1094498417932353582),(715,62871706699349633019265160),(716,2271889873848535090615370251567138),(717,13282196222757367775272),(723,127007687368839),(728,1080992019110232231),(729,127558852665510),(739,1639370194860736556),(740,1639371844329504812),(758,1085494517883805879),(790,1035943376841785487),(792,1819518578539003955),(793,1675405039931916340),(808,14352107386729908715574),(814,136355684163809),(840,127008761307302),(843,127008760782983),(851,14351864145614343323654),(852,4722911483303528161305),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089887040847405711394),(858,3318037),(859,14499591230488700059682),(860,14647165183078376472610),(861,14794739135668052885538),(862,113261912383542),(863,14757935756351518851126),(864,120410416038027),(865,3186983),(867,3186995),(869,16617053865335653605904364094353457167),(870,3187043),(871,14647165200672710262850),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,136904298864847),(876,3187019),(877,132506655146185),(879,166077735870963833574914543573239759175746),(880,1035908187906162790),(881,1089951383434608754),(882,72541969292404120854396960),(884,576514083986333721),(887,13466573562360965169186),(888,1080944184179867760),(890,9150670557827942441133),(892,702641815480746012),(893,1116972981198831736),(894,80273610948714),(895,544971292731129894),(896,508960089509019662),(900,414381198463688735),(901,1117006520397512823),(916,684627416971264024),(932,544965794837291033),(933,6715331001493094449206),(945,576514083919224849),(959,9150404751430072582169),(960,38689795484593007452487705),(962,819735405792378934),(963,837749804301860922),(964,7489927593560938135594),(967,927821796849270862),(968,981864992377716826),(970,4169459592354651783182),(972,114363102478407),(974,36876591452328371157786706),(976,7084094712090208960544),(978,38689205319406831364472861),(980,810746350761476242),(982,65894168840374084862853258),(987,8486511133003174240295),(988,1085481323139809415),(989,1121528814272839868),(990,113809520967815),(991,4722875425365692776465),(1071,8264925050529462878257),(1072,864786795631353905),(1073,508960089509019718),(1074,126457662546031),(1075,531485236149411875),(1076,14228791500),(1077,113813011112078),(1078,4464621033075656900678),(1079,131956831797359),(1080,4058499894839557218321),(1081,4722659247634904252433),(1082,35667370426252419142180911),(1083,9150621011627119288416),(1084,4722659249284238802973),(1085,932357836364963985),(1086,4722875425365424341009),(1087,1671321),(1088,4722875442959153881113),(1089,576514083986341919),(1090,53331683188767),(1091,4722897968105123438651),(1092,8855473062466563088465),(1093,8855148803293056737310),(1094,4722915986902954598494),(1095,16376537293),(1096,9150666051479267770566),(1097,14228791499),(1098,116562125701262),(1099,116562259992721),(1100,136905372532924),(1101,4722875425365424463904),(1102,8855419025868775497821),(1103,8855139778499468304443),(1104,539789009958162612968028045344),(1105,508960090515251217),(1106,14631256187),(1107,131956831281259),(1108,136354878374007),(1109,8264857500385557954656),(1110,8043465016613079097377),(1111,8966135548799832473746),(1112,4058765613815044628494),(1113,460566288716981280709896552462),(1114,1008885485730537503),(1115,1094477525801844870),(1116,1008908577555210283),(1117,8043712772873949134986),(1118,133605360877715),(1120,123709756276890),(1121,136905506832562),(1122,12952387614),(1123,12214722614),(1124,851267201528234014),(1125,4722803382616404000799),(1126,1044962120432017577),(1127,1008911882130563130),(1128,1008926176184377434),(1129,864771402066083904),(1130,1008886590141939808),(1131,2028448957264014187371642338213922),(1132,127007553347786),(1133,123708951339168),(1134,123708950970521),(1135,8080610766820489085070),(1136,120410416455834),(1137,2170465435547780508135207559380998),(1138,8265127720761850642528),(1139,36573511217480752852893713),(1140,120410617372811),(1141,14698561675),(1142,1013430326910402720),(1143,1117005969500332110),(1144,9150593972441799458873),(1145,14315123807345938333762),(1146,1116992773750186014),(1147,544999333096251417),(1149,16616688732438838669006218255830958086),(1150,4058639506978097152031),(1151,1117025761380720704),(1152,1116998272918937664),(1153,1117015865104982112),(1154,136905506963634),(1155,1116998271308406814),(1156,136352327802993),(1157,1117015863494451230),(1158,136355549806721),(1159,132504909906065),(1160,136354475802753),(1161,1085494517078286505),(1162,1117015865105063990),(1163,62871780463815627174445190),(1164,927837191353917486),(1165,120410617798795),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,8486340029205837258813),(1170,8929061886975671803965),(1171,927847083804196911),(1172,1117012564959494239),(1173,1117005967889727583),(1175,1089957978155278366),(1177,1117019166458519654),(1178,132505111175335),(1179,1035943376841785478),(1180,16107036775),(1181,8486340030308973068315),(1182,16174882992),(1183,8855446075509857976462),(1184,16107552879),(1185,123152752181295),(1186,123156980162656),(1187,1040445877024571527),(1190,4501523500931586908186),(1191,7084382987553988771984),(1192,38690090848701209583083568),(1194,797197610338566158),(1195,1117012568180719711),(1196,936862535436583047),(1197,4058765613814977445902),(1198,8707727996186025885852),(1199,10671087680),(1200,981897980679020598),(1201,981897978665754648),(1202,436900847075991584),(1203,4353683833213707083801),(1204,1116998267818156087),(1205,8486488675484553076870),(1206,936862532081139847),(1207,36876296263881447094837295),(1208,4501523500931586908202),(1209,1040445877024710791),(1210,4353724365610353369110),(1211,134698295500903),(1212,806209208243904534),(1214,133605831172274),(1215,797207507151290400),(1216,1116976274834137143),(1218,9150422825756194070571),(1222,120410617634975),(1224,132505379938511),(1225,4722911481653858386011),(1226,4501523500381562552346),(1227,38689795687281930933903377),(1228,4058747597217444741134),(1229,4722911454162376327200),(1231,133605831172277),(1232,1933429),(1233,123709756661963),(1234,4722659249284775673885),(1236,4353949547791953354790),(1237,576525078096183328),(1238,8966135553747634798738),(1239,7084261359569871495198),(1240,644075223075119146),(1242,36876591447815424003498039),(1243,8744333213820420489264),(1244,4169459582458711384078),(1245,136355885498548),(1246,4058747597217511890958),(1247,4353683833214512390169),(1248,4464643520833666670617),(1249,4353949547791953354774),(1250,4058639506978097152017),(1251,15101141152),(1253,120410617634963),(1254,981872140075745370),(1255,1933493),(1256,8744306190573187645514),(1257,8043600130098720235574),(1259,58336906516558436010918024),(1261,4722875425365692899360),(1262,1540205),(1263,1085497268072218825),(1264,73448811289628777125167251),(1265,851250702679670816),(1268,132506722107441),(1272,1103452285571088440),(1274,15906537681),(1275,4169392038360845123601),(1276,16376144059),(1277,16711852220),(1278,508960090515308561),(1279,1080943079768596527),(1280,544997684231790648),(1281,9150670557827942711496),(1282,1933373),(1283,9150449786876590481433),(1284,117269494144196338226946082),(1285,1013425378772484246),(1286,9150449853405299318936),(1287,1933525),(1288,16443343048),(1290,14161641672),(1291,427877702486589472),(1292,127007486197902),(1294,114363102093451),(1295,1843404),(1296,4169392038360845066257),(1299,115462613680263),(1300,123709018071197),(1301,7084401006900703273116),(1302,1085497267669557424),(1303,16711950540),(1304,14698102931),(1306,576514083986726944),(1308,14094508182),(1309,6715398548333900587023),(1310,16309248202),(1311,133055538421906),(1312,6973675491067398676618),(1313,1094498968359362743),(1314,123708817023121),(1315,436900847008882717),(1316,127007620407462),(1317,4501275802401184669725),(1318,1999021),(1319,120410617790668),(1320,544971293066723360),(1321,4501537040870950027329),(1322,1085497268139204777),(1323,36876185524866361928048666),(1324,122105197422654854925770786),(1325,15101165721),(1326,132505110650929),(1327,596749967801084736518568017945),(1328,32342234076958386618097693),(1329,36876296263881448235851818),(1330,4501442453732627988506),(1331,5756068777307792465944),(1332,127007687565462),(1333,62871780463815627778539664),(1334,4722915986901679333423),(1335,4722915988552020713566),(1336,819754099772031030),(1337,936862535235395729),(1338,1099011914909311159),(1339,4169459615997977436239),(1340,100067437764751),(1342,4722803383716653826077),(1343,1085494518957400233),(1344,4722803383715848855584),(1345,1094498968963268755),(1346,134156593365165),(1347,55616491349509745386070151),(1348,16376529100),(1350,4722803367771655045145),(1351,927841586246377526),(1352,123708951240857),(1353,1062919885166084128),(1354,130306826453197),(1355,114363102478471),(1356,100067302621214),(1357,117111881121927),(1358,16376045725),(1359,38689795687284131098124336),(1360,13691846844),(1361,289712427268365160154757873716),(1362,436900847075991577),(1363,1121523315976364201),(1364,1040455772629418119),(1365,4722803383715915898905),(1366,16712098028),(1367,1044962122311000233),(1368,4501415413990170116127),(1369,15101206731),(1371,74961665912330613857763511),(1372,4722659249834531463193),(1373,66528239034471),(1374,123708950970513),(1375,120410818691219),(1376,120410281820299),(1377,15839273147),(1378,4058644027621698166801),(1379,4501537039220810170433),(1380,3468402267055859392541),(1381,15839223963),(1382,16309387477),(1383,1121528814205984976),(1384,544971293066526745),(1385,62871485144761566481203340),(1386,4722659247085215547417),(1387,136905506963666),(1388,4464548966683982176288),(1389,9150670554527931408584),(1390,133605831123122),(1391,16644980972),(1392,4722915986902551871567),(1393,1040451374650351820),(1394,981899081869263046),(1395,70427603630808318149271692),(1396,1450157),(1397,34156213111191290935238673),(1398,123709018054801),(1399,123708816728209),(1400,1121523315976560841),(1401,72846488431803294284185632),(1402,4722915988552020639799),(1403,132505111232621),(1404,810743601982406702),(1405,127558852616358),(1406,132504910045345),(1407,4722897968105995878459),(1408,133605361328333),(1409,120410617815245),(1410,133603951558803),(1411,72846303964404896910131344),(1412,824254399454986286),(1413,1062916036875452448),(1414,132506252337312),(1415,4722875442960160907296),(1416,1121528813870252237),(1417,16712098011),(1418,4722915986902954524751),(1419,14295916732),(1420,16376094877),(1422,4722911483300105617440),(1423,1121529914053001416),(1424,1049465169229701254),(1425,4722897970854976274491),(1426,7637771781922016583734),(1427,130305752416427),(1428,136905305456840),(1429,1085497266528559277),(1430,136355684122836),(1431,64080005226082965445083276),(1432,115458788417671),(1433,1117025762723635405),(1434,36876185524866912287842330),(1435,7383099186952775381948749146832939),(1436,436900847075991581),(1437,132506990485680),(1438,7121276478450052571190),(1441,127008761110663),(1442,15839142061),(1443,1040448076048335047),(1445,132507057684680),(1446,127008761233513),(1447,132506252378272),(1448,133605830910133),(1449,129754922901659),(1450,16175079584),(1451,136355684163789),(1452,33249408066022474269712398),(1453,8523382166934332694682),(1454,1121528814004502732),(1455,15839223981),(1456,38689795628729639025369120),(1457,8560329705972183711912),(1458,2040012),(1459,136904230830104),(1461,14698127507),(1463,16711639221),(1464,15839109277),(1465,136904768413877),(1466,5829873742162616893457),(1468,13758857389),(1470,921064265893571236389595021394),(1471,36876296268389996135145519),(1473,1117024664487215302),(1474,936862535503716487),(1475,282280554205729115229634494482),(1477,114363102011527),(1479,819750800968704143),(1480,133605361311883),(1481,5903674262249538740366),(1483,1121528813870244045),(1484,116012437070026),(1486,134156257730733),(1487,119860727767241),(1488,851282596369686674),(1489,1085497268072095913),(1490,1040455772629557383),(1492,16376045747),(1493,133605360902291),(1494,1044962121035997319),(1495,13758980284),(1496,130306356682952),(1497,127007485812883),(1498,1121530463137489065),(1501,114912857890961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160245fcb170a39 0xa341de48f98b3a 0x24c62aa85be925b 0x185a4a4c6d70aa1) (w 0x11c44cb494b8aaa 0x1c1a4a9c5d90d46 0x1c524bdc07300fa 0x25ee4bd876f00de)) (q (w 0x17ca4c1c4ef019d 0x1edc3e7498788e2 0x26263508b0e8f6f 0x1fe43b581a10e21) (w 0x1dbc09787529317 0x176453b498f8fc2 0x1de4097875c932f 0x1f43b5499d8fda))) (q (q (w 0x2437149a78fea 0x243c349b3801a 0x1b4a4e4c00f001a 0x27560078009001a) (w 0x24006800f11a5 0x11bc23f882093b3 0x1d3c53e87e293cb 0x27ae24c860493cf)) (q (w 0x27b63f285270e9d 0x5f206dc43101b5 0x24da4f7c5510882 0x12dc1ef49f38986) (w 0x286e31a867c9427 0x28a511c5550fa5 0x154c2df40318062 0x28ce556877a944b)))) (q (q (q (w 0x126e24a849b07bd 0x28de14f829b13a9 0x16c633584130b61 0x17ca53bc1490a3d) (w 0xf742514a7b8bb6 0x20c04486d29517 0x1dec50d877c956b 0x2542587c64b0c8e)) (q (w 0x275258bc5e5051e 0x275258dc2ab0562 0x17f430285cd045a 0x25ec2f38276967f) (w 0x167c59f89910ede 0x26425a0c1ff07b6 0x16a43034b4989b2 0x191c587877d04c2))) (q (q (w 0x181e2e689df0eea 0x191c3258a330ef9 0xa6c5a087649467 0x1dd42c38b3b050a) (w 0x103c202849d1466 0x181e2e681fb0c0e 0x6bc34a86870f49 0xf7a519c76b0ee6)) (q (w 0x12fc31c85190872 0x2d062ce85fe961f 0x1914325877d0eea 0x1264519877096d3) (w 0x19ec2318639161e 0xe4c3a38b690ef6 0x1734340839904c2 0x2c3e2e68b2a9467))))) (q (q (q (q (w 0x181c2e686811466 0x28ce2e686808c0f 0x1dc45b4c5391325 0x1df44838921149e) (w 0x18e426a863d0ef6 0xe4c24c84930cf6 0x241e2e686810ede 0x1a943bb892115fd)) (q (w 0x181c48380cf0ee6 0xe4c3b583890ed2 0x19ea303c5cd0d02 0x181e2e686071692) (w 0x146428e804f02ad 0x2d26352854c920f 0x2db631f83870cf9 0x2a9629f80cf1549))) (q (q (w 0x2d92546c6a51519 0x6bc2584b778b96 0x1a041b9838b0e8e 0x12c62d586a516ee) (w 0x12c6258839d0ed5 0x2dee51784930031 0x2dbc4ea84b10ee6 0x2e065bb867a8963)) (q (w 0x2a343b54b898cc6 0x1dcc3358321069e 0x172c27e8a2f0e4e 0x2a3633f867b06e6) (w 0x1d942ee892f16fd 0x16042e28a370eea 0x15742fe8605167e 0x1ddc33a8a8d0c6a)))) (q (q (q (w 0x6dc5a4492f8ed2 0x283c24c89830ee6 0x17e4383876b08c6 0x28de4978b1b055e) (w 0x19aa546c6a51555 0x2a343b58aab869e 0x1c9c06787730c7a 0x172c27e8a2f07be)) (q (w 0x10342318a370bfe 0x2e2425889d5125e 0x24be31f867a8963 0x18fc33f82fb0cd5) (w 0x1dc2258cb890962 0x12741ef4a37883a 0x2c6e0a5851c951b 0x19a411e84130b69))) (q (q (w 0x2d262d28580967f 0x57a5c4c4c30c51 0x103c2da4b8d809e 0xf6c1ee84a4881f) (w 0x2e560ad845c8b6b 0x2e6e1c8838d13a9 0x1a04021844300cd 0x2752033c17702fa)) (q (w 0x25ea5d3c2af0552 0x27525dbc48d093e 0x1dca5dcc34f0696 0x22d645a8707036e) (w 0x5f254ec63b1539 0xaa45384bbd81ca 0x65c53e4bbf855e 0x1f2c21e845c94fb)))))) (q (q (q (q (q (w 0x1ac03e8a3b015e 0x9343ea4bc18f56 0x231c5e2c2751787 0xab400f845e978f) (w 0x1f451d8bc10f96 0xe843d583c700d6 0x2f1a5e0c3a30ece 0x1f141d087ab050a)) (q (w 0x2f0627b8bc1073a 0x2f1e3eb846d0f95 0x1a025e0cbc116c9 0x2a841e18bc9887e) (w 0x2a861e18bc1081a 0x29c25e0c6a114f5 0x2f125e5c2a7055a 0x176c1ce87c5050a))) (q (q (w 0x28ec5df87d70f56 0x2f2c1d083a30ece 0x2f36273815a977f 0x14f43e58bcf8aa2) (w 0x4bc1b14bd1819e 0x2f5603e87ca97a7 0x1f525ebc5e10d31 0x191433886990bc2)) (q (w 0xf0c33f863b0fb2 0xe743e283a10f56 0x1d9c5e88bbf0fb6 0xf1c2a889150746) (w 0x179c5e24aa19542 0x2f4632083de978b 0x2f125ecc43f0cfe 0x1f41ce87c5050a)))) (q (q (q (w 0xe8c3b383a10f56 0xae42fc8680978b 0x22c62f088b08573 0x7e41d083c30571) (w 0x7e65508bbf03f6 0x7e42458bd90d01 0x1f2c5508bbf0786 0x10fc50841f9978a)) (q (w 0xae620686810cfe 0x2a861bc81af0779 0x2efe07980f90f09 0x2576221806112b9) (w 0x8e22acc2630ab1 0xe7c0fc4239808a 0x2cf619f8b3c83f3 0x2ad245ac8b51315))) (q (q (w 0x3ec5df498b8116 0x1ea600787a8956b 0x2982305c60b0c61 0x10345cf46318a72) (w 0x14de29b8ac694c3 0x261a5b0c6a116c1 0x19d45bf49878bb2 0x2c5e34d8b1696ff)) (q (w 0x2baa58ac6a11629 0x15842c94aeb8a7a 0x2da62ef8b688b27 0x25725dfc69d0a99) (w 0x1a7c579406380c6 0x297e34f8a5e92bb 0x2dfa579c53516c1 0x14cc5234b618bc2))))) (q (q (q (q (w 0x262629a8988948f 0x298a3c0c6a30f01 0x14d458a4b7f8bbe 0x2bae2ec8aea962b) (w 0x2cc25e2c6a31135 0x1c0ab4b318042 0x175c4364bd9800a 0x95612f825490db)) (q (w 0x1d4212fc46d1469 0x7643834bdb8352 0x1b40514bdd8ee6 0x28e093859a80db) (w 0x2062093c3010cd5 0x1bea2cdc71908e2 0x2f7e004800d001e 0x43a5f0c41d0b81))) (q (q (w 0x105c01e4be38196 0x1a62218068882f 0x24006800f03d9 0x2f9e00781e697cb) (w 0x188a5f4c6bb0d91 0x52c28f4beb897e 0x1dbc4c3870697db 0xa443834bef8b1a)) (q (w 0x28b61578a2c97e3 0x19ac555834b17c9 0x135e08484d69557 0x24006800f0e51) (w 0x3400486fc97e7 0x15a44c34bf5801e 0x11c433b8ac50d32 0x34004878e97ef)))) (q (q (q (w 0x8143e54bf9801e 0x19e42ff4bfb903a 0xae43024bfd8cd6 0x300615785ab17ff) (w 0xf7c601c5cb0d01 0x15543278574980b 0x16a444c45758bc2 0x17dc3354c0797fe)) (q (w 0x17844254c098cfa 0x4bc3aa4c0b8bca 0x30266048c06981b 0x2d8a607c55516c1) (w 0x252c3704c118b3a 0xc1c32682c31822 0xaa43368be503f2 0x26cc5fa839d0f0e))) (q (q (w 0x18fc007800d0012 0xe84604862b0c6a 0x252e60382a91802 0x150616186710a81) (w 0x150457cc3a115f1 0xe144e4837317ea 0x2f943d489051366 0x252c1c78393001e)) (q (w 0x15041cf8a708a83 0x15064a5838f0726 0x19aa600c06f04ed 0x17842e04c078c6a) (w 0x209a604c675049a 0xd92609c819083a 0x19c44a64c158cea 0x303609d8c0c929b))))))) (q (q (q (q (q (q (w 0x150415785ab17f9 0x252e1e085419296 0x252c2a086650cfd 0xd2c2e68af89297) (w 0x27225fec541069e 0x2d8c3708c0f073a 0x1b8c4a58bfd04d6 0x3c0048bf5120a)) (q (w 0x17345f2800d0f52 0xd3c1a0834b0b8a 0x8144d4494b8a82 0x26cc1ce89c90c9e) (w 0xc840f586e1120a 0xd3c5f2834114e2 0xd2c00485410696 0xd3c0068541069e))) (q (q (w 0xd2c00785410696 0x9ac6088541069e 0xd2c1a78be50682 0xd3c1a58af90a82) (w 0x199454243418a82 0xe4c15485410bfe 0x208a1a0c94b0682 0x19b43f5454180e6)) (q (w 0x193c42746658ce2 0xb0c32683109297 0x2a165e187c49353 0x1be446a85270f21) (w 0x3c00488d495f3 0x4ec3a34b63801a 0x14ec3b74bc38266 0x2d643e54bfd8a72)))) (q (q (q (w 0x67438c4c178faa 0x340084c198332 0x3c00486e09837 0x3c4d94c1d801a) (w 0x1f6c10288509367 0x17841268870983f 0x2154390877b1843 0x309624886049847)) (q (w 0xeea613c53d08a5 0x2062614c3290336 0x1f413b4c2b80fa 0x179434c4c2d8bce) (w 0x30c657883de985f 0x21864ff88611001 0x30ce2f385e1103d 0x30d6351869f10b5))) (q (q (w 0x2cc0578237056d 0x28360fd8a0c986f 0x2ca61cc6770a25 0x2aa2131c26904c6) (w 0x5c1034aa98426 0x1aac361827304ea 0x1b0e26289ca802f 0x1a9a61dc089128d)) (q (w 0x16743354137826e 0x8261048b48987b 0x1234302857908bd 0x30fe5778a5a9693) (w 0xd8a620c41d0b79 0x11242b9430b8616 0x310e34f899a8893 0x296a622c6350cfd))))) (q (q (q (q (w 0x1a8c1df4c47887e 0x2a863528aa09893 0x185a625c2b90aa1 0x133431945b98b72) (w 0x18ce0e588dc899b 0x126a5e9c37917a5 0xeea626c55109f6 0x6d44bf430b8616)) (q (w 0x314620e8c08989f 0x1542629c5c516c1 0x315e0e18c55893e 0x4da62cc2b31849) (w 0x80447d4135826a 0x4de122824b0406 0x79430b84cd0c31 0x1aac35786cd0dee))) (q (q (w 0x133652489de83cb 0x1ab230bc5a51555 0x19fa03cc07900ea 0xdcc62246f78c72) (w 0x2bb624f8aec98b7 0x2b7a55ec1d91579 0x1812623c551188e 0x1bc4dc4c5d891a)) (q (w 0x18142e78b5c98bf 0x125c54645cf8c06 0x2e1a2e7c5cf151b 0x2f61b28361017a) (w 0x2c5a5aec05f0165 0x1bbc2e44b178b8a 0x167c24e86048ddf 0x2e1e2c68a7a893b)))) (q (q (q (w 0x2a0a630c5ad07bd 0x15ac13b4a8385ae 0x318e2e28c508ad7 0x5f20eac1d51899) (w 0x24e44254c4d80be 0xcac1dd48a7914e 0x21542ef882298cb 0x31a6146899a98cf)) (q (w 0x2d021c1cbe90705 0x20625f4c26704c2 0x17544174c6b8bce 0x177c2ea882098db) (w 0x1c54236871e98df 0x179440e49e593ca 0xac43024c718bce 0x1f5a639c4910b56))) (q (q (w 0x31de3e58c759312 0x1fd25eacbd50ecd 0x1dfc3964c799312 0x281c398477f9302) (w 0x19cc42a4a079302 0x302c34c4c7b8cde 0x26f62f289bc98fb 0x1ea263fc25904e9)) (q (w 0x226a640c2ab0562 0x19cc41c4c838656 0x207c3368822990b 0x2a7e1478a9e990f) (w 0x20824e2c28d1389 0x1c32644c5e70bb6 0xeec14687230656 0x16b43024c8b877a)))))) (q (q (q (q (q (w 0x1cc38845ad87be 0x1a9c3754c8d8fea 0x323e29386308dd7 0x3246297852d0da9) (w 0x31963b38c650ef9 0x1a3c1b2826f0779 0x21e643c875484df 0x15962b285610cad)) (q (w 0x324e3a98a47102d 0x9b61de826d06c9 0x32563a686490ec1 0xc4a5aec2ab16b9) (w 0x19b4418427184e2 0x5e263dcc7b105a 0xdc0564c9780be 0x240078c1a9933))) (q (q (w 0x326e17c87a89837 0x3276002800702bd 0x325a64fc06102e9 0x39c0ba4c978732) (w 0x328e07281289943 0x5da652c28d1841 0x1e3a653c0e5072e 0xe6a654c149028a)) (q (w 0x215a655c67b0602 0xc346164985930a 0x1812656c3bf185b 0x19144114caf8b42) (w 0x320e34f8c829963 0x276a171c2e314b1 0x1a241374cb38d46 0x32d601b812884df)))) (q (q (q (w 0x1dd437fc2050dfd 0x32e6336877a996f 0x32ee0d781b70e09 0x32f64298673105d) (w 0x32fe3e5832b1049 0x3306538832b17bd 0x34004800f0df1 0xe641cb89c89987)) (q (w 0x1df43238774998b 0x2400786f0998f 0x6bc3a94cc9801a 0x2d365a689969997) (w 0x19aa666c9010d31 0x191c6174ccf8c6e 0x33460cb8750985f 0x1d42558c24d1561))) (q (q (w 0x19c43ee4cd38a4e 0x1dec326876699ab 0x193432587d299af 0x33644a587d899b3) (w 0x336e33a8bf49297 0x19d442a4cdd9392 0x1a6466fc6650fde 0x338e1c98a3299c3)) (q (w 0x3396429834110ad 0x339e3f08675103d 0x33a61c9838f17c9 0x33ae41986490f99) (w 0x215a674c5a519d1 0x1da2676c7f10cea 0x1c12677c7770cea 0x2f7a678c1970342))))) (q (q (q (q (w 0x20ca679c393071e 0x1de267ac8570ce6 0x19d43ea4bf197e2 0x9344294cf78f8a) (w 0x2dd43834cf98fda 0x1f43b44b7599e2 0xc0c3f64cf18fc2 0x33ee325884a8607)) (q (w 0x33f63b486770ee1 0x2b421c80390941 0x19243f844a18166 0x64c3ab4cff8f8a) (w 0x1dd4537877c9a03 0x1d040da88009a07 0x19bc33b87ee9a0b 0x68c0ce87309a0f))) (q (q (w 0x1f8c33888309a13 0x6d43934d079a0e 0x19dc3974d0b8346 0x192442d4d0d8e6e) (w 0x193c39e4d0f8fae 0x19bc3a14d118e5a 0x19dc3e2466f8e6e 0xe5c4ec4d138f9a)) (q (w 0x3400487909a2b 0x19bc34c4d17801e 0x6740cb87248cdf 0x1c9c0d487469a33) (w 0x32e43bb4d199a32 0x2cd63398b349973 0x346e15382b31991 0x34760d081b30e4d)))) (q (q (q (w 0x3474383819d0e05 0x73415383ca9a3b 0x34861c689b29a3f 0x1fb2691c7a91209) (w 0xbb2692c8530cea 0x2aec23c8437099e 0x1fa433a884a85db 0x347e1c88d1e9a4f)) (q (w 0x180a2bec57d09c9 0x34a657188d90876 0x34ae3f486470fe1 0x7b2696c3dd0a0d) (w 0x213a697c107021a 0x12ba698c6450c8e 0x192c42e44af8722 0x7e00f80b09a67))) (q (q (w 0x1c8469ac6450e45 0x208c23787209a6f 0x34ee1f88b829a73 0x34ce6988d3310a1) (w 0x209269ec64510b5 0x192c4264cb19962 0x207432588229a7f 0x340048be69a83)) (q (w 0x350e6998c7c97cf 0x351631a84df0c45 0x351e3f08677102d 0x352627284070a0d) (w 0x22522d8c6350b61 0x13545274d4b87e2 0x19fc34086430ba2 0x27b64f687e29a9b)))))))) (q (q (q (q (q (q (q (w 0x5da670cd3319c1 0xf8455b4d4f839a 0x29ec2b484509aa3 0x354e21d8ae48ad3) (w 0x15226aaca6b0d21 0x16343238bbf05da 0x2efe236873485db 0x12be0e484af0795)) (q (w 0x215a6abc14f08ad 0x104401e4d598c8e 0x2092208c0ad0166 0x1c826adc72300e6) (w 0x8fc20b45418a82 0x1a61348068882f 0x135a430c26b10c1 0xab468d44d781fa))) (q (q (w 0x33161c58cc49a37 0x2dfa226c5390899 0x14d45404b7f8ce6 0x254634d89508a6b) (w 0x2f5a051c5610145 0x78c09b4a818cea 0x2a7e2f38a9e826f 0x271253ec53314f9)) (q (w 0x67c49649c58bce 0x35760cf887297af 0x1bba558c6731561 0x1a7432d46ef8ac6) (w 0x35862f382749abf 0x29b247dc1e311f5 0x191c32f4a6d8a7a 0x14ce29987a49ac7)))) (q (q (q (w 0x14d23d2c5d917ed 0x175c4a845358d3a 0x2cd629c8b3492a3 0x2a7a5fbc6391511) (w 0x1a7c6344a9f8d46 0x173e15585ce98d3 0x28ca299c1970a65 0x14e43d24d658732)) (q (w 0x2a2e1ed8a8a8f4b 0x22c26b3ca3f1661 0x19d43974d698522 0x19dc38b4d6b8e7e) (w 0x1bc6b44d6d8e1e 0x33e4148871c9ad3 0x6643824d6f849a 0x299e53387269ae3))) (q (q (w 0x35ce3bc81910eb9 0xf2a6bac38d16c5 0x6446b84d77871a 0x13ec5a74d7194ce) (w 0x35ee5ac87e29af3 0x35f63ac81331055 0x219442685e31041 0x21542ee884e90cb)) (q (w 0x1c6468087729aff 0x11f43684b7596ea 0x1fac2ee87e888fb 0x20ac2ee882c9a03) (w 0x35ce6b987409b03 0x235a6c1c1910ead 0x11f22c7c5910b1e 0x6443af447788ee))))) (q (q (q (q (w 0x125450f447d8e86 0x1fac6bd87e08b23 0x31f663e801491af 0x35561f8848d1aa9) (w 0xb243628001040d 0x2d82000c1e30d6e 0x884000855f0ac6 0x305413c825d05ce)) (q (w 0x612688b11562 0x20720f1c13b0bc2 0x2aec3ba42078bbe 0x1dda173c7790efa) (w 0x2fbc3ba455f9166 0x20aa2b1c7790efa 0x20aa35bc7e90cee 0x69438346c5910e))) (q (q (w 0x22ce6b88a670e8e 0x1fc2533c6710fd9 0x20ca5f7c85d0ce2 0x19d441c4d718a4e) (w 0x30343b84d7b8fca 0x1cc4584d859786 0x362603e81e29b0f 0x358a6c5c2ad0795)) (q (w 0x13646a44d638b1a 0x130c16b81070c4e 0x363e19b8bc49b1b 0x364646986f10e52) (w 0x364e6848d0b0ed5 0x1c4210cc2310431 0x6d439741b38366 0x34cc5294d958fba)))) (q (q (q (w 0x366653787fc9b2f 0x19ba6cdc6730fed 0x363c39e466f8c8e 0xf9c47083de9b3b) (w 0x1cec39982ec9b3f 0x19ba39dcbc5066e 0x2f1439d83370c12 0x19bc36287e88cdf)) (q (w 0x19bc3238d9c8cdf 0x1fdc32388868cdf 0x1b1643787fd0fba 0x294a337c66f0029) (w 0x294a39dc647114a 0x325c61b4d9d8c8e 0x20c0e380591b43 0x11b440e84631112))) (q (q (w 0x20ac52387590a9a 0xe7c362866f0e76 0x200a337c3a510de 0x1f7432384571646) (w 0x1b046734b238ffa 0xa3c5298a7b08da 0x368e00a858d0c8e 0x147c21489891039)) (q (w 0xe7c3378b231b46 0xf7a337c3a510de 0x368424584851942 0x1dd2245c0590106) (w 0x122c3b7846d170e 0xeb46c988b50e8e 0x2c8e14781af0346 0x63c00a853f0d8a)))))) (q (q (q (q (q (w 0x6ce0d987308d8b 0x12842368285170d 0x122c28f87f50096 0x1dac0cb875100b2) (w 0x1ff41d68d93116a 0x1b140c780150a7e 0xe7c337818f1646 0x12861d280150a7e)) (q (w 0x147c20c84550ffd 0xbb63fd87f305da 0xbb422ac6750ffd 0x1f7400a88870fee) (w 0x5da176c39f0c8e 0x19be01b8c971a2a 0x3c02f839902e5 0x19bc094833b0686))) (q (q (w 0x3d40cb875101be 0xeb46c988b50ed6 0x1ff446982ed031e 0xe94437853f073e) (w 0x19dc3c842ed8942 0x71c094466f8f0e 0x19dc43c46c581be 0xc7c10c86c513ce)) (q (w 0x343433782d701ea 0x336a10ccd071ada 0x1e1c0f881f303ea 0xc7a43cc0f50ff7) (w 0x18a24f3c1eb03ce 0xb5c2628b238ab6 0x35ac43c89e719be 0x27f419083370432)))) (q (q (q (w 0x546ce828f178a 0x363416b89e090f3 0x14fc4438d31020e 0x1d624f0c82b0fd2) (w 0x278641589e1148e 0x278428e84c51b2d 0x20ac45e884e93c3 0x1b844f086770ce2)) (q (w 0xe9443788790fd2 0x1b4a43cc2ed0942 0xe5c00748bd875a 0xdc64b817713c3) (w 0x1d1c07a86c501be 0x22f41d68d93116a 0x63c29f865f0642 0xeb43ba858d0c8e))) (q (q (w 0xbb443c81af0346 0x3662176c39f0942 0x189a250c7dd08aa 0x2e7461b487992ee) (w 0x254423185c50166 0x128245ec015170e 0x33443b544a190de 0x93415d8366970f)) (q (w 0x11b450e881c973b 0x21bc6ce8ad908c6 0xe7c1d282ed0942 0x1cee39d86b69943) (w 0x339a668c6750e39 0x29ec231846d08ba 0x3284027828f0b1a 0x541d284a1008e))))) (q (q (q (q (w 0xef266dc2ed073e 0x5241478cdb1246 0xe942508ca10e76 0xbb41cf886f002a) (w 0x294c5918d308e77 0x1b8406880d310de 0xbb4250886f1b3a 0x328639d839f074a)) (q (w 0x2f1419083370431 0x86600a828f13fa 0x336e06581030e51 0x344069887919bd) (w 0x5144f3415782ae 0xcdc66d83ad02ae 0x546938bc50642 0x128439d8ca10432))) (q (q (w 0x55e1cf83a505da 0x1dd4173862b1179 0xa3c29f83ad116a 0x55c0d1818f002a) (w 0x10c1cf83a50942 0x1d1a10cc2ed008e 0x4f43ac42e78292 0x340c0d78a6f0dc2)) (q (w 0x55c0d1886f0432 0xe7c1d282ed0942 0xeb41738cfc8433 0x1b4c0a2874685cf) (w 0x86417383ad19fa 0x12840ab81af0346 0x55e1d2839f05da 0x214a0e3c1c70915)))) (q (q (q (w 0x1fb44378a6f0cea 0x55e0ab884d074a 0x17ca10cc33710e5 0x189a173c3bf0caa) (w 0x17ac1df42ed896a 0x19b4401448b8a9a 0x19dc3fb44a18ffe 0x334c3fb45eb8fba)) (q (w 0x122e24586988cab 0x2e1c0d781a30e8d 0x1fd40d1876e8e77 0x1ff40d1877490f3) (w 0x1fdc52b87f4917b 0x68c36949e78ffe 0x19dc4174a5791a6 0xeac0ab4a6f8fda))) (q (q (w 0x2e1e446885a82af 0x1fc43e1828f1541 0x71c074817a9943 0xb3c610872300b2) (w 0xa3c2ad88570a1e 0x2c402885b0f86 0x15a20e3c7f11a66 0x15a62eb846d00fa)) (q (w 0x209465081c70ec1 0x20141478b870ad2 0x216c42887c3073e 0xa3c1d6877d13c6) (w 0x20141d2885b0f86 0x36320e3c157073e 0x20cc523876101be 0xb5c261845701ae))))))) (q (q (q (q (q (q (w 0x1bec4468d33020e 0x214442d853f038e 0xeac1cf8157100a 0xbde17b817a838f) (w 0x1df438483391195 0x163a19cc8330fe2 0xef42f9837706ea 0xeac3e145698bae)) (q (w 0x1f0e1d28cec8b1f 0x1f0a465caf31049 0x232a0e3c1c702ae 0xe9402383ad0672) (w 0xce60ab885b038e 0x1e9c50e84630ad1 0x1f0e3f88849102a 0x1f0c412846d0ad1))) (q (q (w 0x212440a87a7051e 0x148c292858f0fe2 0xe9442888330672 0x216c1cf8805038e) (w 0x276c42d433982ae 0x5242c7876106f2 0x20141d287f10672 0xce60e3839f02ae)) (q (w 0x156c3148d331119 0x216c06980d110a2 0x71c0ab83390df6 0x15a60278a3c8673) (w 0xe7c40289db0b1d 0x1bec0a2876106f2 0x2fbc33b88330ad2 0x71c19c83a50fe2)))) (q (q (q (w 0xe7c0ab880510b6 0x68c1d6877c838f 0xe7c0ab8805038e 0x1ff42ee87fe82af) (w 0x1260288048838f 0x1461d58d430029 0x2e7c19ccadb07bd 0x362440e85699322)) (q (w 0x212c18383ad198e 0x31f469586470a1e 0x18241d28157002a 0x163e1d5855b00a2) (w 0x11641ec843b1405 0x120c19c47c395ca 0x30bc415488d87ba 0x280e1d580149197))) (q (q (w 0x22922c7c58f1196 0x163e2c788cb874a 0x212a572c2f91751 0x115c0284207840e) (w 0x19b43a140518b1e 0x19b44254b878e7e 0xe9466f4b9f909e 0x163a028c0511753)) (q (w 0x207a028c05108ae 0x81e10385dd0bc6 0x1dda501cc0b1405 0x33825f7c7750bba) (w 0x18a2501ca03074a 0x7aa617c0d101a6 0x12fc4be88e991d2 0x280c2ad858f185e))))) (q (q (q (q (w 0x6d4381405180a2 0x6bc37c458f836e 0x1d440d687109407 0x106461341ad9976) (w 0x29341cd867e98fb 0x32ee1d68bd89943 0x2ff43b8853d102d 0x56a669c3ad17fb)) (q (w 0x32ea66dc48117ee 0x2a5434088ed02d2 0x290c2738a1f0a3a 0x2a5a521c0cf097e) (w 0x2a6c0ad83df0846 0x32ee067810d09da 0x2082670ca1f019d 0x158c29e881d12a2))) (q (q (w 0x24641cf803f13fe 0x73c1d5892b0d16 0x10ec2a8851f17b2 0xf7459685c5087e) (w 0x260c0678cbb19c2 0x1c9a2b1c55b1486 0x20724ffc7791b1e 0x20825ecc7750a7a)) (q (w 0x158a65dc7790a7a 0x1cd22b1c3ad074a 0x2d5a67ec7270a7a 0x33844c1855b1486) (w 0x15742c445638ac6 0x8542d383f7097e 0xb7450b45638ac6 0x20ac29d8774942f)))) (q (q (q (w 0x20bc6c787369487 0x16540c789ff0a76 0xe7c1d588db007e 0x13b44c1892907be) (w 0x289c26380cf09e2 0x158c5fe8a9b000e 0x131c5134595821a 0x359a46dc0071536)) (q (w 0xeb42ca49ff800e 0x20bc29c88208b2b 0x34560c78d8e9a07 0x1c5a3e1c3f30f85) (w 0x1f0c6694d318a72 0x260c0678ce10926 0xc7a3e1c5950ac6 0x1a443108587167e))) (q (q (w 0x30ec4a78d28967f 0x28345fe80cf0932 0xe7c1d5831f075a 0x131c2ca85890c42) (w 0x169c1fb84f109ce 0x158c08687c3042a 0x158e06780071306 0x2a0c2b1891b03d5)) (q (w 0x1e3a2cac4bf0c52 0x24da310c6d30a7a 0x158c31485950636 0x1e422cac55b097e) (w 0x1de23e1c6d30a76 0x9024a7c82f0a76 0x17444a8800d050a 0x20c222803b0b8a)))))) (q (q (q (q (q (w 0x16bc212845b0082 0x56c27684e1143e 0xee6a2850f019e 0x1ed43f18d690e2d) (w 0x1d92020c53b105a 0x24a2120c7b50a76 0x40c16789050076 0x41c3e18bfd1486)) (q (w 0x1654085894f0ac6 0xee18e83190636 0xea176c63905d9 0x14ec393403b8ab6) (w 0x2aec49443198e6e 0x189c2d7c4ef0c56 0x1d9606782d70986 0x1ddc3b48bf11161))) (q (q (w 0x20c120894f0082 0x11741d2806b0122 0x1f0c25a83df084a 0x158c521894f0eca) (w 0x1062ca80cf09da 0x10431185af019d 0x1062ca8a43129e 0x12040ad84b51415)) (q (w 0x154468a803e8b5f 0x156c0204765873e 0xee067803b0b5e 0xea020c2d71711) (w 0xee2ca8cd3075a 0x66c1d58d911611 0x158c37d81030e52 0x72c1cd4595807e)))) (q (q (q (w 0xe941ab867f11ba 0xe7c2ca831f1376 0x7d40f386d30076 0x33c0f881f303d6) (w 0x33c27785630c42 0x24dc2118a0a86af 0xd5c08384c1043a 0x282a1abc0cf0ac6)) (q (w 0x2cb22cac4ed1426 0xfc1d58241162e 0x290c01d8929073e 0x41c2ca83dd129e) (w 0x1f0c27780cf17fa 0xd5e2b180cf06ae 0x147c25980471729 0x165606784291236))) (q (q (w 0x137c50f8a9515bd 0x99c6a64621819e 0x12cc59685d303f6 0x260c31045d3949e) (w 0x363c48c46218076 0x63c1cf83ab007e 0x10fc278855119fa 0x33c49585d3165a)) (q (w 0x188449b84b31976 0xec1ab85950ac6 0x56c3b2403b9306 0x253c27884e70632) (w 0x33c5fe83ab0482 0x33c277803b1252 0x9060a68abe8077 0xce201dc3ad0075))))) (q (q (q (q (w 0x13bc1abc4e709da 0x33c2e9c48d0b2b 0x1d96083896a8c43 0x1f0e21381550a3d) (w 0x28406785950075 0x2c1201dc0cf0076 0x16562ae81ed1a5e 0x34a405483ad1aa9)) (q (w 0x22445aa86910422 0x13b450f84230b2a 0xfc422f804b09de 0xec2b180cf11b2) (w 0x158e26089ca8077 0x12fc26e855d1121 0xfc1b98ad08b2b 0x246e54a839f0d02))) (q (q (w 0x63c1d58bc51231 0x33f449583370aa2 0xfc01d80cf09e2 0xeb401d8cbb073e) (w 0x1ed248cc0cf09de 0x1c5229cc7b30a72 0x13bc5ab47b39a62 0x33c48c87b5943e)) (q (w 0x24dc25f891a926f 0x63c2788a1f19fa 0x33c2778b551256 0xec1d68bfd1232) (w 0x287c21f8ade8077 0xec067891989de 0x12fc55985189237 0x2ff401d80cf1236)))) (q (q (q (w 0x33c5e6803a9237 0x1f2a01dc3ad1236 0x14f601d87670a7a 0x2a523dac7b5019d) (w 0x139c3da8b2d0b2a 0x33c2778a1f09da 0x1ed45008cba8b2b 0x24ac2788cfd065a)) (q (w 0x2f6429e80cf09de 0x2c0c52745958b2a 0x246e0eb803e8f6b 0x33c196832b19fa) (w 0x3b44d4453d8a7a 0x268c5cc8518926f 0x33c48c8595019e 0x10ec53c86028b2b))) (q (q (w 0x23643488d4b15c6 0x1d9c29d87cc92d7 0x246c18c453b8076 0x14ec067832d0656) (w 0x15744b58d3a9237 0x1884500894e92d7 0x139c48d896b1486 0x33c5fe803b0aa2)) (q (w 0x33c27785951252 0x16540678bfd179a 0x25741e3803e8b2b 0x27c248dc18f0c06) (w 0x2a542a8867b0a7a 0x1a2c4958a4f0f6a 0x165425f80cf0d2a 0x165425f85191346))))))))) (q (q (q (q (q (q (q (q (w 0x123466d453d819e 0x14f64c1853c8b2b 0x246a34aca011485 0x287c31088d90876) (w 0x1e8248dc0cf0aa2 0x10ec3408373078a 0xcb450f8bfd11b2 0x13bc49484f10632)) (q (w 0x33c2a8818f0a76 0x246c4a786950a7a 0x13c418c832d17fa 0x14ec06784ef1252) (w 0x120467043198a7a 0x33c29e8bfd0632 0x14ee0ec897a8633 0x1f120c0c1810631))) (q (q (w 0x1f5438687ab094e 0x71401f81c30076 0x33a253c0cf0632 0x1cc253453d8cba) (w 0xec3e5870d0f56 0x129e06783190386 0xfc0e1818f142d 0x281c0678319038a)) (q (w 0x33c18c81c5094e 0x33c27883190752 0x154429e8319075e 0x60428e44a7819e) (w 0x33c2a884a7097e 0x129e2e5895c8303 0x15440e2803f031e 0x340a29ec0cf0632)))) (q (q (q (w 0xfc0c7853d13ee 0x281c0e187b312ae 0x714278803b12c2 0x60450f83190aa2) (w 0x12e45274181819e 0x6c4382453d87ba 0x23c0c6465d834e 0xc640c28d4a8d2b)) (q (w 0xc620c2c0cf09ce 0x188437287a1875e 0x71401f877f030a 0x1544278818f0386) (w 0xc6401d80cf0d16 0x239c29c41818302 0x14e63bf83be830b 0x6120c0c9830301))) (q (q (w 0x63c0e2803f0f42 0x33c24f8b550f66 0xec4b081810632 0x16443d9403f92ae) (w 0xcb40c080cf1442 0xc644af803b12c2 0xee01f8d0312ae 0x33c01d84f112c5)) (q (w 0x60201dc0cf09de 0xee067803b179a 0x33c3da84bf1231 0x33a01dc03b0302) (w 0xee01d8181179a 0x1f5201fc3a90fd9 0xec57a40cf8c92 0x61601d86988303))))) (q (q (q (q (w 0x214a18cca070f8d 0x1fc2310cc6f0bb2 0x9346b0468b9886 0x1fac318874e8d33) (w 0x1c12318c7e30fc2 0x2072382c19f032a 0x1dca3d0c8250c8e 0x1ece68e87391832)) (q (w 0x1ffa3dac8791031 0x1fda43cc8390346 0x6dc38a48e78346 0x152a48dc8190fea) (w 0x239c3b849298076 0x24ae43c877691cf 0x253e3b881950ea9 0x1d4439881910ed5))) (q (q (w 0x257e0cd872492af 0x1fda4b0c03b1591 0x6d439f48ad915a 0xec2a449638ffe) (w 0x33e06788568a93 0x68c579496b873e 0x271612689c49307 0x163c39c81b10e31)) (q (w 0x1fd42ef87fe8b1f 0x20b42ef88169397 0x23f612688fc93ef 0x52500c8e7104d) (w 0x281e01d8c330742 0x1ff2505c64f0f99 0x207a509c8050c8e 0x1f2a50bcc6f0c42)))) (q (q (q (w 0x1f5240ec81d0c9e 0x1f5a510c84b0c9e 0x257a521c84d0c9e 0x191c426495f832a) (w 0x2afe1d687c69567 0x20ba564c39f1205 0x20aa568c81708da 0x191c3b04a0b9416)) (q (w 0x1442579c92306f2 0x356442545118076 0x242461a880095eb 0x2c1601d8ccc9213) (w 0x1dca4b1c9631071 0x1cec3fc8757032a 0x20642ef88388e77 0x2ace559885a9613))) (q (q (w 0x2bca443c03b110d 0x11b43bc4af386b2 0x1a944004b178ede 0x6cc3fc4b898d42) (w 0x193c3e741b38b1e 0x2e664818184972b 0x2f3642b869b10a5 0x2f66419869b105d)) (q (w 0x2ff640c869d1049 0x30665b1869d17bd 0x30d63be869b0ef1 0x9344c2869d1071) (w 0x31be01d8359002a 0x32ee419869d104d 0x2002665cccb0fe9 0x185c2ad489f913e)))))) (q (q (q (q (q (w 0x334e327874c999b 0x257c39381a70e8d 0x218413a495792ae 0x814386495f92f6) (w 0x2e5441b4cdb8e36 0x33862368852972b 0x84e1fb82130b11 0x114c228841d19c1)) (q (w 0x8bc2c34ce18076 0xfdc1078586845f 0x213410287d699fb 0x345608c81729a07) (w 0x34763a381ab0e0d 0x20ea698cccb1031 0x1cea6a1c75d035e 0x68c3be4d458752))) (q (q (w 0x68c3b34d4d907e 0x19cc39b4d558f9e 0x11ac3e64d598e7e 0x28de51b877688d7) (w 0x3472691cbe51a45 0x193442e4d1d8e0a 0x19143ed4d618c92 0x215a6b3cd610fb2)) (q (w 0x36364128d698bbe 0x144c01d844b0a95 0xec2a6444b8076 0x152e01d88a28a27) (w 0x2b6228ac03b0a29 0xec227454d8076 0x114601d8450889f 0x2592229c03b08a5)))) (q (q (q (w 0xec4fe48a38076 0x264e01d899292cb 0x2bfa00ac03b0029 0xec59c49fd8076) (w 0x2bfe01d8c1695b3 0x2a0259cc03b1871 0xec5704a818076 0x2b1e01d8ac695c3)) (q (w 0x235a529c03b14a5 0xec5ac48d78076 0x14601d805096b3 0x55a4f3c03b13cd) (w 0xec24541578076 0x122e2ee81848077 0x305e350834110b1 0x113a61cc3a30ef5))) (q (q (w 0xd926c8c5190832 0xe8400a4d97981a 0x36764cc87749b33 0x2d926d0c42311b1) (w 0x369646c8da3890a 0x8422f843916c9 0xc1c4a583f111b6 0x108c5b24da79ac2)) (q (w 0x1c826d3cd611b4e 0x157410b808d10fa 0x2e5c0da832910b2 0x2d9441e8d4b0e86) (w 0x1a1c27784e909ee 0xc1c4a583f11ac2 0xebc3bd4da99b4e 0x15741d082169b57))))) (q (q (q (q (w 0x369c6d4880307e2 0x1c8210bc3071296 0x1d0c24288590a96 0x13dc5b2883d0a2e) (w 0xfc46b084ef09d2 0xc1c4a5821711b2 0x145e1f08450842f 0x30b61478c2d1789)) (q (w 0xc2a6d3c4f71ac1 0x52185c68d0d0e 0xe9c00a4da9875e 0x36be2778d609b5b) (w 0x2d04302843f16c9 0xefc2ce82851b63 0x35843438c2d10b2 0x85c41183071296))) (q (q (w 0x369c3a1819b0652 0x16741528db09b67 0x335c6d980151ac2 0x220a6d8c3071296) (w 0x369c3a1819b0d0e 0x36c412f88589b67 0x66c10b88230d0e 0x36bc41e8da70e86)) (q (w 0x36ca6d8c30719ae 0x36bc41e8db11a72 0x36be1838cd7042e 0x20f26d8c3411ac1) (w 0x358434384ef1102 0x369c3a182171046 0x36bc4018db110b2 0x200a10bc30719ae)))) (q (q (q (w 0x1e043e048818742 0x1d0c1d183af1006 0x20f266bc2171b4e 0x36c60da8daf89de) (w 0x36c46d9c3a31005 0x369c3a18d6119ae 0x172c5a04cd7842e 0x8b46d8cb651b4f)) (q (w 0x21642ce855d0b02 0x3584183894b19ae 0x36d42ae8c109b6b 0x335c42c8217075e) (w 0x85e183894b1ac2 0x2b3a4a5c4931621 0xeb43bd4cd78b9a 0x36d61d580149ac3))) (q (q (w 0xe7c4014db793b6 0x85c1d587d89b73 0x85c1d687d89b77 0x13c410c87429b7b) (w 0x67c42e83ab0f82 0x13bc1cf88031a6e 0x1dec10b87d90d0e 0x20c22f42199b7a)) (q (w 0x1dec0cd83be9a6f 0x7543a183371b7a 0x1a1c1cf88030432 0x13bc42e82170fb2) (w 0x73c49283ba9b7f 0x36fc147885916aa 0x7543a1819b066e 0x8641d283ab0f82))))))) (q (q (q (q (q (q (w 0xe7c4018dbd0ef6 0x1f6434384ef10ba 0x26ac3304219842e 0x10ec1ef46618d0e) (w 0x200c0c78660924b 0x198610b87d9073e 0x1b340fe8b6110a9 0x159c33083311412)) (q (w 0x1e8c4238d3310ba 0x180c2e283a50fde 0xa3c42c86050b16 0xe7c40183ab0f82) (w 0x2152330c2170fb2 0x211c1da80bd049a 0xa241d287ef0d1a 0x200c1d587c1050e))) (q (q (w 0x2f610b87d9073e 0x2f41dd83730f75 0x1f0414788590d0e 0x1f641cf88030756) (w 0x19842d480bd842e 0xa3c42c86030c0a 0xe7c1d588030f82 0xa1e0c782170fb2)) (q (w 0x1f641cf828f1005 0x1f46da4289842e 0x198603e8450876b 0x1eee10b8db90fb1) (w 0x26ae08681070dc5 0xefa504c46d08a1 0x1a1c08581031b26 0x86441e82170fb2)))) (q (q (q (w 0x144a085c7bb0766 0x3ec3a14db988c6 0x1f640d181b50ef6 0x1eec10c883d042e) (w 0x36f66de877a81f7 0x36e26dfc22304e5 0x3ec10c883d0d0e 0x370634385129b73)) (q (w 0x208c03584e108bd 0x36f46dd87c100fa 0xbbc52c4db99b72 0x137c28e42ef8226) (w 0x14b4418875f0292 0x85c3ec89ab0a46 0x86441e86870a92 0x31fc1de4dc381f6))) (q (q (w 0xcbc1998a5903de 0x42c17783ba9b8b 0x1a1c3d188471b8a 0x36ec3e087bb0d26) (w 0x85c3ec81030e86 0x42e07d80eb1b72 0x11a441184e11a6d 0x10dc6e1810b0da2)) (q (w 0x211c289854908c6 0x86441e86871026 0x3ec10b87d91356 0x148c6cf88308217) (w 0x1b5448b8a1d0992 0x15242318d3908f6 0x204c4d5810d0a26 0x86441e82170fb2))))) (q (q (q (q (w 0x88c17586af02fe 0x9643d18d5d04ee 0x2f5c349828d10e2 0x1bc42386870f76) (w 0x36ec3e0810b0e42 0x144a111cdbd01f6 0x42c390822308ea 0x86441e868701f6)) (q (w 0x42e1d287d881f7 0x13f420b4223842e 0x309430180b50876 0x34cc5c5845d050e) (w 0x124414280fb09c6 0x36ec3e0828d0e42 0x130453442598f76 0x8646e0883c850f))) (q (q (w 0xa1405e860285df 0x1b4417140bd8b52 0xf7c2d084c91366 0x127430285cd0b96) (w 0x1e8c40988470c06 0xa146dd87c10f76 0x2ddc30142e39a66 0x34e423182e3050a)) (q (w 0xbbc411846508d2 0xe0a171c219107a 0x20f43578c911162 0xefc1de82eb0432) (w 0x36ec3e087bb0d0e 0xe0e42388130f46 0x105e3a184fd10b9 0x11d63dd8333066a)))) (q (q (q (w 0xef423a8c7f0705 0x1eec3498687077e 0x21546dd87c100fa 0xbbc41184690b96) (w 0x11d61718219107a 0x11d43dd86871525 0x20f4343854905c6 0x157461842e38432)) (q (w 0x2b3c61e84d90b96 0x1eec34383bf0642 0x1d0c5d7887e88eb 0x11d442e88d9066e) (w 0x1dec17182ef08c6 0x1eec1de8373077e 0x2ddc34044758d0e 0xef41b984751a66))) (q (q (w 0x26ca23ac7bb0d0e 0xa1c69444c98b9a 0x181207dc6e301f6 0x22407d8d33017a) (w 0xa3412c87210106 0x118c1718475050a 0x36ec3e087bb05de 0x85c3ec83ad0ef6)) (q (w 0x3ee12685c6817b 0x17ba051c22b0145 0x5c139822513ba 0x1e8c4238855049a) (w 0xa2410b86930d0e 0x1fbc2b38dbb0f82 0xddc1b980bd10b2 0x1eec11187ef06ea)))))) (q (q (q (q (q (w 0x5e6df80168447 0x1eec343822313b5 0x36ec3e080bd10b2 0xa242428c228447) (w 0x36ec3e080bd10b2 0xeb41118d3316ca 0x85c3ec83a50fde 0xddc1c18854844b)) (q (w 0xa243dd8687077a 0x36ec3e080bd10b2 0x85c3ec83a50fde 0x152423c83bf0666) (w 0x86441e86870a26 0x2f442c82890f76 0x8ae3a18dbb0f82 0x1ac22e843b1525))) (q (q (w 0x1eec34382250456 0x1f0405e88590512 0x88c6998b651b76 0x88e1118d3309ee) (w 0x2164111825f1045 0x86441e8687017a 0x2f40d18d60817b 0x1f6410c883d0f76)) (q (w 0x337c0c240bd842e 0x208c2f383a9017a 0x6341d787c10116 0x6dc39086a5027a) (w 0x1dec0c781af0ebe 0x1fc37142178346 0x2a340574219810a 0x896073816b0447)))) (q (q (q (w 0x5bc4d982fd0cfd 0x2d45ae80af0562 0x5bc2ac80ac8457 0x8ac54682b9141e) (w 0x612112c2250252 0x89442c822b8bb6 0x50437180331a0e 0x85c10c818d027e)) (q (w 0x2f41d483af0f82 0x1d7c0db87210d4a 0x1dec0da8743035e 0x61210bc18f0346) (w 0x176c3528225817a 0x88a12cc7c110b2 0x9640ba811701ce 0x4fc1d483af19be))) (q (q (w 0x3e410c86e300b2 0x1d7c390821701e6 0x6bc0db877b0e86 0x39e0c781a3036a) (w 0xe340b789d71365 0x1a8411542178722 0x39c6d94219817a 0x347c15689b28447)) (q (w 0x45c08c80e5015a 0xacc10c8858822f 0x47425741199006 0x1f0408c80ad006e) (w 0x51c0a48d071102 0x1d0c4018059008e 0xd244d941198e42 0x86608b817c823b))))) (q (q (q (q (w 0x17142c38951109d 0x13f442e80bf15be 0x18414282b310b2 0xd3408e422b8ebe) (w 0x17c11583cb023b 0x7401482170432 0x4643718021004e 0x1c843a188030196)) (q (w 0xe541e5401d8ebe 0x17c08cc11d0053 0x3941c68d4e842f 0x17c10b82ad1366) (w 0xab464c42178ebe 0x5cc1c8838d1366 0x45e3af8217022e 0xab44d980e50a85))) (q (q (w 0x347a08cc119014a 0x46402f83911a2a 0x1c843af801d022e 0x6740d081970e86) (w 0x200c0c782230ef6 0xe440bc401d81ce 0xab4014411780be 0x45c08e80e51366)) (q (w 0x5cc01b8d208233 0x45c08e81190252 0x5c46c589b28233 0x26ca0b8c11d01ca) (w 0x4a401b80ab1aee 0x45c08e811902e2 0x6840cb87210ebe 0x200c0c783a30ef6)))) (q (q (q (w 0x4a208bc01d01ce 0x5bc0b583cb0156 0x5c6091817c8233 0x85e02f83911a3e) (w 0xe340b68cb51365 0x2ef44d94219823a 0x46410c83cb055a 0x1c843af8217023a)) (q (w 0x200c0c781a1032e 0x30e408b801d01ce 0x30e200ec0e71006 0x200c00e8743033a) (w 0xe5415c401d81ce 0x20f40c780e78aa2 0x4dc1894117803a 0x4762f381848233))) (q (q (w 0x7fc2b68587109d 0x150413b898708a2 0x208c2ec87210522 0x45c23e8c38842f) (w 0x86609b8276822f 0x20f4111c18f0aa1 0x13ec24c422b803a 0x45c00e883d0456)) (q (w 0x9662ec81848457 0x16d42818b3314b5 0x237411581d50aa2 0x45c00e883d031e) (w 0x740ea883c822f 0x162c1f082168457 0x208c2a0895308a2 0x120434f88591912)))))))) (q (q (q (q (q (q (q (w 0x140c52d885d0926 0x7441e855108c6 0x1dec0c783af0f82 0x200c1158721033e) (w 0x66c6d54217822e 0x45c40182170e86 0xa3c62b88588457 0x66c3bd822b0f82)) (q (w 0x6c4390801d107a 0x45c40182170e86 0xdcc2e286828457 0x217419b83b90be2) (w 0x136451786a30bb6 0x154442c84630936 0x66c3bd818f18ae 0x1c8400e883d15de))) (q (q (w 0x1d0c0d3875f0362 0x36a408b8803042e 0x1d0c0cd877b0456 0x7608b8803042e) (w 0x45e02c813f02e9 0x200a10bc6851639 0x105401e422b873a 0x9ce63e851884bf)) (q (w 0x2152144c07d184d 0x17c405e8a6d0b6e 0x144a171c5d9089e 0x612177c46d0d46) (w 0xcdc34f80bd042e 0x13ec42e8743003a 0xe0e42a85e109f2 0x337c63d836b0a39)))) (q (q (q (w 0x61426c867f09a6 0x1a9442a85e1017a 0x6121c1c383107a 0x176c52944159afe) (w 0x11d62ed8c5e88a3 0x11f634e8c1710b9 0x2002257c06b08a5 0x66439844f992ca)) (q (w 0x1506108858889f7 0x1c422a1c4190a29 0x41446944f989f2 0x107428a456d8212) (w 0x16a637585c88b13 0x1a22dac4630899 0x1a622e80b1008a 0x16de4ec86a516c5))) (q (q (w 0x1c6441c8c210ee5 0x20ec35187f88b8f 0x198c44785c99712 0x13a45b289910bfa) (w 0x2d942e584ef0b92 0x16da375c4ef0b92 0x1eee5b6867d0712 0x172c301827f160d)) (q (w 0x13b419c83df1a96 0x2444484848d09ce 0x16ac3dd46eb8dd6 0x20dc35287fc8f77) (w 0x20e435287fe9063 0x273c58785b6909f 0x1a9440148818d02 0x1a7c4ec4951907a))))) (q (q (q (q (w 0x2a46a5498797be 0x287c1ee85cb0c06 0x1bac2a884ef1212 0x26ac2e989089357) (w 0x2ddc44049ab89de 0x244437585c918e6 0x123c2e448819356 0x1bae44086eb0922)) (q (w 0x1bac3fa86a51031 0x1a2434385729103 0xb1c30c45738aaa 0xb1e3438685095a) (w 0x298c12882490b51 0x219c3448685058e 0x1a1c2b983cd07c6 0x22042e485e90d12))) (q (q (w 0x17f42c585bd0aaa 0x15545b284310b96 0x24442e486890d0a 0x2e02163c881083a) (w 0xb1c4a883e38c6a 0xb1e2e4891111a2 0xb1c27980190a8d 0x172448886eb109e)) (q (w 0x198c3dd42c79062 0x2ddc2e489110bfa 0x172448882c7119e 0xb1c5bb8ace858f) (w 0x1c62163c5c91222 0x1bac0398c8d0d4a 0x2d6442744ad9102 0x2b2c28f857391a2)))) (q (q (q (w 0x17e423188810d12 0xb1c206851b0b92 0x1a6442745a98dd6 0xa1444085a9119e) (w 0xac415585b68b53 0x24442fc892f0b52 0x23422d4c2c70b92 0x118c440868916b2)) (q (w 0x134c52782c7109e 0x17243758a8d092e 0x18ac3ce44d3858e 0x146433d884f0952) (w 0x10fc28d86870d0a 0x2a2c58f89510946 0x15cc48885c90dd6 0x128c21f8b411062))) (q (q (w 0x1bac34485a909a6 0x118c44085c91222 0x2a32269c2c7081a 0x1724163857389d2) (w 0x15cc25645a99222 0xb1c2e4891109a6 0xa7c49785b6895b 0x134e2e489110536)) (q (w 0x134c2ff8663111d 0x542d484a3087e 0x1724163840d095a 0x284163c6eb1222) (w 0x12b627382c68143 0x253218cc77f0631 0x287c16344d386f2 0x12b42b383388b53)))))) (q (q (q (q (q (w 0x104c16380a116f6 0x214434f87fc895b 0x168458789868b6f 0x2dec05084ad0b6e) (w 0x17f434089cf058e 0x172c2d440a18142 0x126c2a840a18142 0x1f5a0e1c1c3095b)) (q (w 0x13bc48445a9875a 0x113a050c2c70142 0xed422742c780e2 0x16de2e58a4e876b) (w 0x14522e4c4b307bd 0x2840c245f98276 0x90612083de8c33 0x20e2375c66d0309))) (q (q (w 0x66c56a479d8bba 0x20c665f87f48f77 0xd4a427c4910c05 0x5d2333c66705fa) (w 0x37c0ba4867814e 0x18c64f686309103 0x32b2093c2fb024d 0xd2c66748cf8d0e)) (q (w 0x242614787ba91a3 0x2302488c1c111b9 0x17540c2495182a2 0x14f44e383de930f) (w 0x26ae55e81d9148a 0x35e2114c2290b31 0xcac52845998396 0x276653c845e93af)))) (q (q (q (w 0x190433f45838b06 0x276e2f081848c83 0x14724eec39d0141 0xc0a4f6c61f06de) (w 0x294e13b82791ade 0x228605088a10fed 0xb7a210c4330841 0x144a219c4c1097e)) (q (w 0x149c4b04a638142 0x2a4e1d9861892c3 0x2c7620e85df089d 0xb1a599c3a30141) (w 0x6544d24b5d883a 0x50c0a386f096db 0x10d621a86ee9713 0x1f724a7c94f0fed))) (q (q (w 0x1daa5d7c7f10656 0xada5dec0a1077e 0x22825ebc1f303e2 0x1fb2450c7e3129e) (w 0x21724a7c82f0276 0x305e3ec88031906 0x26f2610cd090ff1 0x19340c249bd80d6)) (q (w 0xf4c2de880e9847 0x192c05e4c25879e 0xa0c02482549863 0x181430183f11642) (w 0x5212acb8b08be 0xa0e05e83af023a 0xa0c3bd80bd14d9 0x215466f89da8507))))) (q (q (q (q (w 0xea41d78015017a 0x2152590c3a30142 0x2841124c398bc2 0x175442a42258766) (w 0x23412a4225844a 0x95624883ab054a 0xecc62fc0a113b5 0x30e661c818498fb)) (q (w 0x31f400a4c7f817a 0xca4195841698fb 0x323607584e2882f 0xcac20b8b9710b9) (w 0x2f45498d7f077e 0x32461d980a1003a 0x105c42e84830815 0x197c42e44178656))) (q (q (w 0x32662c0858b0b3a 0x323420b831303fe 0x10541d980a1017a 0x28405e8c91050a) (w 0x32362ae88590766 0x2f420a80bd1931 0x32461d980a10aba 0x28405e84170829)) (q (w 0xeac3ec8c910766 0x1f64646827f0502 0x2f442a8c7d0756 0xeea112c22510b2) (w 0x884113830f06b6 0x612110c3b30142 0xecc050822518ce 0x7446254225817a)))) (q (q (q (w 0x107c2e04227872a 0x80c34088fb0b8a 0x9e41b9837d0402 0x1d7c0978c1506ce) (w 0x179c4238813044e 0x934590877b00fa 0x54141847d107a 0x21541cf87d90742)) (q (w 0xe8463f80148507 0x21521adc2251006 0x9d4142860318a6 0x23ec366807503fa) (w 0x4dc1b2837d0d56 0xaf410282010406 0x217419683110626 0x211c4098341091a))) (q (q (w 0xe8400a80bd0f46 0x2a443a1812f01da 0x2c843bd82831046 0x89c3af839f0fb2) (w 0xa44458885480eb 0x15440ec872100de 0x2c843bd83a1002a 0x216434d885d0dae)) (q (w 0x208c1ad868900ea 0x1fbc11288030506 0xa0e1f4848880eb 0x1d441e847d1871) (w 0x89440183a1002a 0x1a3c13a4075817a 0x8941af83bc844b 0x1d2112c68500fa))))))) (q (q (q (q (q (q (w 0x10e42cb407599be 0xd7e1ce807486b7 0x14721bec3a90ef5 0xf6443f44158966) (w 0x107e286844e882f 0x154223ec68d042d 0x1f417144898396 0x1a144f142e38d0a)) (q (w 0x165e19489be8a1b 0x251a16fcae505bd 0x1a1444d46d788c6 0x239c62588268ebf) (w 0x75438b477b831e 0x200e0e980b68fdf 0x1efe351819f0f7d 0x208e0c28c31106d))) (q (q (w 0x226e3bc86a10ee5 0x1ce43b9819b1841 0x2bbc51748fb9b26 0x2c860da8bbe93c7) (w 0x166e4f2859b1075 0x20e24f2cc330c31 0x217c6004bbf96b2 0x209a42fc5db0e32)) (q (w 0x171c3f24c018cee 0x31bc34e87e49843 0xd045fe4c67930a 0x31be20080a297fb) (w 0xcf619e86371879 0x31f6230843908bd 0x31fe664869b17bd 0x323638c869d0e45)))) (q (q (q (w 0xfc4261810709c9 0x32661d38cde9923 0xf7a630cc6113d5 0xe0c00a4cad927a) (w 0x8ac5ab8cad1932 0x2b545c34cb599be 0x2a3439084f7051a 0x1f6434285ab0c0a)) (q (w 0x18f41a084a1003a 0x545d48cb50cfe 0x2dbc34084c91932 0xf7a264ccdf196a) (w 0x17fc21f84f30706 0xe244d985ab0c0a 0xd042508b6f0992 0x326400a8cdf196a))) (q (q (w 0x1f6456a84a08707 0x337c34283a506be 0x13261c18285003a 0x132626484f70e85) (w 0xa1400e86851335 0x132442e87d90706 0x337c1d28cdf0456 0x13260aa86e28707)) (q (w 0x1a3c13b828f0455 0x168c1ce8c168b57 0x216466f855d0b0a 0xfbc183801d0706) (w 0x16ac0ff8205173e 0xfbe66f838310b2 0x1c841f5889708bd 0x1ac03e806f190e))))) (q (q (q (q (w 0x337c6d683db07de 0x337c1be8cdf0216 0x225c1f988de8217 0x1f40378c870e42) (w 0xdf61ee8c7b00d6 0x321c3808daf182d 0x10fc13a8a970b76 0x2154347837d0876)) (q (w 0x2b2c1d48cb9003a 0x337c1ce84a1051e 0x28441c18859002a 0x42c66f836b0cfe) (w 0x13bc236883c86d7 0x19ec321828f05c6 0x321c56189cf0942 0x12cc1ef88e10876))) (q (q (w 0x32e41b5851d0a3e 0x216466f80150752 0x42e63d810b0706 0x2541f9842308c1) (w 0x337c1d3810a85c7 0x54c264410b9752 0xdf606a851c86d7 0x42c3718c7b06d6)) (q (w 0x1e412143db99be 0x95c1c481ef06e2 0x1e619183270d1e 0x1e40f4850d06e1) (w 0x7442388130f46 0x9ac63d8cdf06d6 0x1f641c18859051e 0x42c37180b91752)))) (q (q (q (w 0xe0c42c801d178a 0x337c1d48cb907b6 0x42e3e18b2880f3 0x32e448485050e85) (w 0x42c42c86850752 0x31ec66f838300f2 0x2ea460b8ba90fb2 0x741c188590766)) (q (w 0x337c6d68cdf0456 0x1a141948ab8803b 0x1d6c1c284a106e6 0x2ea43ea8cdf0716) (w 0x20e203cc01d0cda 0x29440c781af188e 0x12841b988570656 0x337c1c5875b070a))) (q (q (w 0x1e439f8ba90faa 0x1cfa085c01d0cda 0x19b403c81e989ee 0x215a03cc10b003a) (w 0x75438e410b9336 0xc6410b88568457 0x2ea434684f109de 0x52c3ad81950766)) (q (w 0x54465c801d0cda 0x85a121cc7b19be 0x1a345b288570656 0x1d6c0ca8ba90faa) (w 0x32e400e866d0296 0xc8e63d8cdf02a2 0x2a5c00a8a9f190d 0x54c0aa86fd074e)))))) (q (q (q (q (w 0x90c41c85c518f6 0x172c429843b087e 0x1e466f86810646 0x772121c01d0cda) (w 0x2c605980b10066 0xc8e1b883a7164d 0x147c19180d505bd 0x31ec12186810a3a)) (q (w 0x1e65d4807919be 0x337c03c839d0ffd 0x1de200ec01d0cda 0x11543ee4079978a) (w 0x12fc2be855a8487 0x2c4c00e42df92fa 0xdae1d28327914a 0xcdc25f89f10c4d))) (q (q (w 0xdac676839f0486 0x229400e868d0d0a 0x189a1b8c3a51ad6 0x245a1c1c6390972) (w 0x40c18f43db9a6e 0x9dc1478cf887d7 0x19d43f243ef84f2 0x115612188790346)) (q (w 0xb7a230ccd10e1d 0xe9400e88a5063a 0x294218ec37107d6 0x1a041b983990e0a) (w 0x75428083df0ba2 0x180c30d8b0287d7 0x13341ef8ae90cf6 0x2c2a18bc5cd062e)))) (q (q (w 0x2a22250c3df0ba2 0xf642ad83170c56 0x33bc1f584550942 0x90c1a1833b19ba) (w 0xc741908371067e 0xeb41b58ced0706 0x196c00e83a5114a 0x33b4190868d0d0a)) (q (w 0xc5e1d2831d06d6 0xc5c1d2897d1149 0xe0c00e4317803a 0xe8c677431d914a) (w 0x6841a1c243067f 0x1b5c461036e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187038371360376796533556528132401610766),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1425454),(11,149741191130541283453327168935843458269218),(12,136905372598477),(13,515043509127709532471063355532),(14,1982587),(15,515043206896254624415253381260),(20,869295894964732061),(24,24181209833117721066348558),(29,316949526648496158048027869216),(31,131952066560058),(32,133605830877331),(36,114363102224523),(40,74961887142613322904313953),(42,16308994229),(49,7564029863616033464461),(51,6936750478822166659216),(52,586846450401634976841080094856),(54,24181431194046605044023303),(58,16241868914),(60,72541378640769807959719966),(80,1572993),(81,297137347494716231541116469282),(88,37222603098597377640277616519279640711),(94,16241320050),(95,136355549880497),(96,836884343148369394202361675860),(98,846764701413171340),(103,136351656632426),(109,34063495796373845811856466886757851146),(115,123708011446429),(125,110016271317445334008168491),(133,74958123660007176797552672),(139,5903674262249404506251),(140,19608141342213793200166123206951133206),(142,576527830432210991),(146,8892199941622528737425),(147,136904768463029),(154,117570471193471488694116358),(155,247607957310063223079140941863),(171,74962256289190918019350625),(172,981886983952629915),(173,123709286916303),(184,6936809025617322516620),(192,576527830633791543),(193,120410080534685),(194,70376932425838),(195,8523413689381267292294),(197,14698143891),(214,864776900026572833),(217,1008911879848984609),(225,123709286506641),(227,126456723005504),(234,15100747921),(241,2312459644815663473045342135771150),(242,1360508812254935739502189928356846109486022690),(243,91819019944070),(244,16710975512),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(252,12953460790),(254,194621209362531),(259,15436726383),(260,1121523315976298665),(262,247616118703174372530829410332),(265,127008761045127),(267,4538444042563010101280),(268,18278913346428877290350811951474761742),(269,313091682872998208164800610350533086134406),(270,14698496147),(272,292173496492882008218435657760),(273,15101198369),(274,304557128347483404903075020831),(275,15101075613),(276,2271889873848535090615370587144226),(277,123705326649360),(279,1044962120432033961),(284,111611974123661),(288,986400482003247251),(289,105565599522880),(297,1089973376620331187),(298,1085481322133446801),(300,576527830432489551),(303,92369178402950),(305,8744693534779314937998),(310,2596450506284257890817111471898639),(311,33550089841283958229434394),(312,35667407108047743165521942),(313,66196436751851299744768014),(321,1085494517682487497),(323,1040451924338589843),(324,4058639521273291857951),(348,1712316),(355,4058644027621966602257),(356,282280554095039643588122443794),(357,11289920815357093109778),(359,133605830877365),(365,837769598330101906),(366,1080959577744744497),(367,1094495117921018006),(368,1089973376486105234),(369,986402131606364295),(371,2596448046726633469427593897181216),(374,16309199026),(375,508960089508945952),(379,6936791021664173506700),(385,8855274904080005603375),(386,73751411801025943633633427),(389,35967941480513217115717658),(395,12282380411),(396,1116998272919207993),(398,117110472065147),(401,8744671025029327503514),(403,16711630971),(412,9150670554528199868616),(414,9187573055923462529205),(415,106115355336734),(416,16712081601),(417,102262836297758),(426,1116994424628682904),(427,1117025214175912144),(429,7564079388915934544008),(431,16241926258),(437,837748703783297057),(446,120408536989843),(449,133605361361074),(474,6752003770922473963551),(484,120410819117260),(491,14794739153262386675778),(493,62871780463815627174404230),(497,16712098033),(498,680108418677530674),(503,72542411861104866728656910),(516,127008761258150),(517,1121528813870252208),(519,1117024664621293736),(520,435805674616520401644369838214),(522,14698586266),(523,1646745),(527,37178527655730861717446670),(528,12175256457150223441930),(537,986404329086156979),(538,33853944677216247882252322),(548,292187098568775839153209860171),(549,2596450520188270024089781601042458),(550,481935193277063238),(551,495439944778072078),(552,549504033309073455),(553,495439394686681102),(554,8265006138413170303007),(555,16309248154),(560,102264246067216),(565,119858982248502),(570,508932599234945041),(571,122407908650548009959440401),(574,554009278982586400),(579,1085491219147604166),(580,123709018054809),(581,576527830432440423),(588,132506252378321),(589,123709286916241),(590,1085494517279621265),(595,72845455400620519376486432),(598,123709286514833),(599,644075225155715142),(600,1121528809910419486),(617,4243043903368260198426),(619,87421308977176),(625,127007485771918),(636,8855301925680387194912),(637,7084234306634415071249),(638,16711778457),(639,127558852821199),(647,16309305557),(648,549489738181656602),(649,70375254392864),(650,549489187821797402),(651,896276804355612686),(653,8265082710607321956496),(664,127007687123079),(665,4722803382066648178717),(666,544988886527975456),(667,4501537039220809932831),(668,74960116115567355575533600),(669,68009678281164508784615439),(670,133605361361102),(672,1040455772025577647),(673,914297800673083418),(674,16711647413),(675,120410349338824),(676,70375254491168),(677,62128916733969),(678,544988886595018784),(683,13282155690358707970088),(684,15906513073),(685,1884387),(686,1982691),(687,56221470790647125033336846),(689,14698373267),(690,70376865316965),(692,9150670554528602554575),(693,35969601890166022993207310),(694,864778549764112448),(697,136905372606609),(698,4243233079294842822703),(699,127007083511974),(705,574474002033364376239985836209),(708,4501487489178541875226),(711,1008889889078911009),(712,15101206673),(713,2454431560583041301546289728946210),(714,133605763981519),(715,4353724365611158724633),(716,132506251927705),(717,1080987069696835665),(723,127007687368839),(724,131952066560054),(726,8892285521011907362985),(727,1094498418536603798),(728,9187573055373639614631),(729,127558852665510),(730,941311152100073542),(731,1085497817022742734),(732,302093037177474018723880124459),(739,67705675718117652861157423),(740,120410684883144),(743,1121528812594897041),(745,132506588029135),(757,981890284366291008),(758,1085494517883805879),(764,4501415426636164587551),(771,1085482420772519966),(773,1819521877275213875),(779,75264635322574957832405161),(780,105561304514670),(784,131955220668495),(790,1035943376841785487),(792,67707889606679159437213727),(793,123708950945945),(800,14295728309),(808,14352107386729908715574),(810,8043645193034236928064),(814,702640711069343769),(816,4058644027621698297887),(818,12483256435),(819,1103487474238668968),(823,8043618165941666365563),(837,74960263297668294092652576),(840,127008761307302),(842,7637672709877644050571),(843,127008760782983),(844,3947959048583220944910),(851,14351864145614343323654),(852,4722911483303528161305),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089887040847405711394),(858,3318037),(859,1035947773545898086),(860,14647165183078376472610),(861,14794739135668052885538),(862,113261912383542),(863,14757935756351518851126),(864,120410416038027),(865,133605361148051),(866,55616380669045303061651592),(867,3186995),(869,16617053865335653605904364094353457167),(870,3187043),(871,14647165200672710262850),(872,14942313105852063088706),(873,711649014735487006),(874,15052993570294320398402),(875,1040445322906624081),(876,3187019),(877,132506655146185),(879,166077735870963833574914543573239759175746),(880,1035908187906162790),(882,72541969292404120854396960),(884,576514083986333721),(885,576525631207882859),(887,33853944681719847509622818),(888,1080944184179867760),(890,9150670557827942441133),(891,16309199036),(892,702641815480746012),(893,1116972981198831736),(894,80273610948714),(895,4464575972337149952047),(900,414381198463688735),(901,1117006520397512823),(916,684627416971264024),(925,1008911880251736097),(932,544965794837291033),(933,6715331001493094449206),(943,4538407984628328947744),(945,576514083919224849),(946,8486488675486767669382),(957,8043645210630516588577),(959,1116992773347090489),(960,4169256924873861890073),(962,819735405792378934),(963,837749804301860922),(964,7489927593560938135594),(967,927821796849270862),(968,981864992377716826),(970,4169459592354651783182),(972,114363102478407),(974,123152752238688),(976,1117019165250478158),(978,2596428234849489828522301130530833),(980,98968060395688),(982,65894168840374084862853258),(985,1008893188151312417),(986,8265069192108837552161),(987,8486511180284925698087),(988,1085481323139809415),(989,4722659247085215539225),(990,113809520967815),(991,508942496047554577),(993,120410282090635),(1015,1013429773194182672),(1021,837749804301860987),(1025,62871263855890825760309384),(1038,1035941176207663182),(1041,73148498597835664926818400),(1048,9150512907648506642489),(1063,1085497266461343889),(1071,554649731186174852289863663647),(1072,1080969473349263407),(1073,508960089509019718),(1074,131956832059503),(1075,63172277740117775260721295),(1076,14228791500),(1077,113813011112078),(1078,544997684231815238),(1079,131956831797359),(1080,4058499894839557218321),(1081,4722659247634904252433),(1082,35667370426252419142180911),(1083,9150621011627119288416),(1084,1008911876761067551),(1085,932357836364963985),(1086,4722875425365424341009),(1087,1671321),(1088,5903665253401217884300),(1089,576514083986341919),(1090,53331683188767),(1091,576525630872182843),(1092,8855473062466563088465),(1093,8855148803293056737310),(1094,9150670554527864299720),(1095,16376537293),(1096,9150666051479267770566),(1097,14228791499),(1098,116562125701262),(1099,116562259992721),(1100,136905372532924),(1101,1080987066475487262),(1102,8855419025868775497821),(1103,8855301932278463569979),(1104,65893541556477997068533816),(1105,53332488495136),(1106,14631256187),(1107,16108011631),(1108,136354878374007),(1109,8264857500385557954656),(1110,8043645190835213647905),(1111,8966135548799832473746),(1112,481917598943272974),(1113,711654513233231905),(1114,1008911880251637793),(1115,1094477525801844870),(1116,1008908577555210283),(1117,8043712772873949134986),(1118,8486367051903113371681),(1119,120410818969754),(1120,123709756276890),(1121,136905506832562),(1122,12952387614),(1123,12214722614),(1124,851267201528234014),(1125,14631231611),(1126,1044962120432017577),(1127,294653608033182348305372545055),(1128,1121529913448865973),(1129,864771402066083904),(1130,1008886590141939808),(1131,65894058065285667556376590),(1132,127007553347786),(1133,1089990970483851399),(1134,123708950970521),(1137,2170465435547780508135207559380998),(1138,8265127720761850642528),(1139,8043645194133748531233),(1140,8080619758623225168006),(1141,14698561675),(1142,1013430326910402720),(1143,1117005969500332110),(1144,9150593972441799458873),(1145,14315123807345938333762),(1146,1116992773750186014),(1147,544999333096251417),(1148,1121528813870399654),(1149,1008911880251703329),(1150,33249407998450885525364767),(1151,1117025761380720704),(1152,1116998272918937664),(1153,1117015865104982112),(1154,136905506963634),(1155,8080619762471717273746),(1157,1117015863494451230),(1158,136355549806721),(1159,132504909906065),(1160,123708950962329),(1161,1085494517078286505),(1162,1117015865105063990),(1163,62871780463815627174445190),(1164,16242188497),(1165,8265069192107898028065),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,8486340029205837258813),(1170,130306356633800),(1171,927847083804196911),(1172,576514084792041504),(1173,1008911880251326497),(1174,4722659249833927507985),(1175,16712040629),(1176,36876480744838482845556778),(1177,1117019166458519654),(1178,132505111175335),(1179,4243016880121228550169),(1180,16107036775),(1181,8486340030308973068315),(1182,16174882992),(1183,8855446075509857976462),(1184,16107552879),(1185,123152752181295),(1186,123156980162656),(1187,1040445877024571527),(1188,136904298848416),(1189,1121528813870391501),(1190,517946946456313882),(1191,8855419042361449373723),(1192,1013430325232271519),(1193,508963937799643153),(1194,797197610338566158),(1195,864778000343957537),(1196,936862535436583047),(1197,4058765613814977445902),(1198,72846488431799445993488416),(1199,594273485620954057571888914474),(1200,436899196600541213),(1201,1008911879848673313),(1202,62128916791313),(1203,4353683833213707083801),(1204,1116998267818156087),(1205,136352394829930),(1206,936862532081139847),(1207,36876296263881447094837295),(1208,4501523500931586908202),(1209,1040445877024710791),(1210,4353724365610353369110),(1211,134698295500903),(1212,806209208243904534),(1213,927828394320977935),(1214,133605831172274),(1215,797207507151290400),(1216,1116976274834137143),(1217,4169401060405050613791),(1218,1116994973847191595),(1219,576527830432489579),(1220,62128917176352),(1221,932325396946477086),(1222,120410617634975),(1223,7600896314770914394139),(1224,132505379938511),(1225,576527280475324507),(1226,4501523500381562552346),(1227,508966138500882511),(1228,4058747597217444741134),(1230,8855274911783164182555),(1231,133605831172277),(1232,1933429),(1233,123709756661963),(1234,4722659249284775673885),(1235,7600923336362504347663),(1236,517946396499173398),(1237,1094498419207577745),(1238,8966135553747634798738),(1239,7084261359569871495198),(1240,644075223075119146),(1242,36876591447815424003498039),(1243,8744333213820420489264),(1244,4169459582458711384078),(1245,136355885498548),(1246,644071375254192175),(1247,4353683833214512390169),(1248,4464643520833666670617),(1249,4353949547791953354774),(1250,3947959051882494025745),(1251,15101141152),(1252,837768498281513018),(1253,113262583472192),(1254,981872140075745370),(1255,1933493),(1256,8744306190573187645514),(1257,8043600130098720235574),(1258,810742502202261534),(1259,544971293066715168),(1260,7674777888649905578151),(1261,576527830432440367),(1262,1532033),(1263,1085497268072218825),(1264,851274898848587923),(1265,136904298438801),(1266,927847084542836783),(1267,65894058092313862524633114),(1268,132506722107441),(1269,1085495068646342832),(1270,1103515514066919603),(1271,8301958174457740894356),(1273,8966153560996902494342),(1274,15906537681),(1275,119860592762970),(1276,16376144059),(1277,16711852220),(1278,576525630872313915),(1279,133055537864839),(1280,8265123235304366096417),(1281,47153494035810483368894497),(1282,1933373),(1283,13826007151),(1284,4169459609948985540622),(1285,1035947773277429850),(1286,1116998273120706712),(1287,1933525),(1289,1117019164310954048),(1290,14161641672),(1291,16107815023),(1292,127007486197902),(1293,136905507045564),(1294,114363102093451),(1295,1843404),(1296,126456051982442),(1297,8486321992267675230262),(1298,8375371309099063795754),(1299,115462613680263),(1300,123709018071197),(1301,7084401006900703273116),(1302,8892393616749014556841),(1303,16711950540),(1304,14698102931),(1305,16174776493),(1306,576514083986726944),(1307,981871585487577118),(1308,14094508182),(1309,6715398548333900587023),(1310,16309248202),(1311,133055538421906),(1312,6973675491067398676618),(1313,1080990366620901488),(1314,123708817023121),(1315,53332421386269),(1316,127007620407462),(1317,4501275802401184669725),(1318,1999021),(1319,120410617790668),(1320,544971293066723360),(1321,72542412014251993070878734),(1322,1085497268139204777),(1323,58034269170230913495998497),(1324,122105197422654854925770786),(1325,15101165721),(1326,132505110650929),(1327,72845455022316501409726489),(1328,14631428297),(1329,105559626481696),(1330,4501442453732627988506),(1331,1080966173405634672),(1332,127007687565462),(1333,62871780463815627778539664),(1334,4722915986900672438303),(1335,1080983769819603056),(1336,819754099772031030),(1337,936862535235395729),(1338,1099011914909311159),(1339,120410080518283),(1340,100067437764751),(1341,4722875446807511826479),(1342,576514084724531229),(1343,1085494518957400233),(1344,576525630670594095),(1345,1094498968963309715),(1346,837769589873303595),(1347,55616491349509745386070151),(1348,16376529100),(1349,1008923428546789520),(1350,132505379938449),(1351,927841586246377526),(1352,123708951240857),(1353,67078129041473),(1354,130306826453197),(1355,114363102478471),(1356,100067302621214),(1357,117111881121927),(1358,16308936861),(1359,4169450602749730758703),(1360,436884901942657053),(1361,289712427268365160154757873716),(1362,53332488495129),(1363,1121523315976364201),(1364,1040455772629491847),(1365,9187577554575019221164),(1366,16712098028),(1367,1044962122311000233),(1368,3948013091778883608607),(1369,1117024664419229808),(1370,716156463526002742),(1371,74961665912330613857763511),(1373,66528239034471),(1374,123708951240849),(1375,105563787100214),(1376,120410281820299),(1377,15839273147),(1378,4058644027621698166801),(1379,549504033108009025),(1380,1117015865843179616),(1381,15839223963),(1382,16309387477),(1383,1121528814205984976),(1384,8855419053355559501905),(1385,62871485144761566481203340),(1386,4722659247085215547417),(1387,136905506963666),(1388,53332488495133),(1389,9150670554527931408584),(1390,133605831123122),(1391,16644980972),(1392,576527830432440399),(1393,1040451374650351820),(1394,1482931),(1395,70427603630808318149271692),(1396,1450157),(1397,508950193568473105),(1398,132506251927697),(1399,123708816728209),(1400,1121523315976560841),(1401,74961887021007882399752251),(1402,136354877857898),(1403,132505111232621),(1404,67707889381477186628796509),(1405,127558852616358),(1406,132504910045345),(1407,62266394820442224933126158),(1408,133605361328333),(1410,74960485185556822413393984),(1411,72846303964404896910131344),(1412,123159127646304),(1414,132506252337312),(1415,132505111339181),(1416,1121528813870252237),(1417,16712098011),(1418,549504033309335631),(1419,8855364983771751915550),(1420,16376094877),(1421,120410617634973),(1422,481935193277063182),(1423,1121529914053001416),(1424,62265288029311899844223009),(1425,133606099534002),(1426,7637771781922016583734),(1428,136905305456840),(1429,1085497266528559277),(1430,136355684122836),(1431,64080005226082965445083276),(1432,14094033031),(1433,1302657),(1434,481935743771074586),(1435,7383099186952775381948749146832939),(1436,414381198463688730),(1437,132506990485680),(1438,869296444452053046),(1439,4929219814729464436649060711317654),(1440,1121528814205984944),(1441,127008761110663),(1442,15839142061),(1443,1040448076048335047),(1444,72846304049984285953097870),(1445,132507057684680),(1446,69823804902841007431491663),(1447,132506252378272),(1448,133605830910133),(1449,129754922901659),(1450,16175079584),(1451,136355684163789),(1452,4058765631409378418702),(1453,8523382166934332694682),(1454,33249408052505628006146065),(1455,15839223981),(1456,486447590205251631),(1457,1008905284121591904),(1458,2040012),(1459,136904230830104),(1460,4722911481653657034831),(1461,14698127507),(1462,4722659249284775665693),(1463,16711639221),(1464,15839109277),(1465,136904768413877),(1466,1008893188419747873),(1467,16712081645),(1468,13758857389),(1469,16712081633),(1470,921064265893571236389595021394),(1471,481939042305957930),(1472,16712106225),(1473,1117024664487215302),(1474,936862535503716487),(1476,8855279414832968810608),(1477,114363102011527),(1478,8043694749126906568850),(1479,819750800968704143),(1480,133605361311883),(1481,5903674262249538740366),(1482,1035951071812313184),(1483,1121528813870244045),(1484,74961665777177539824697440),(1485,7121294485151041167390),(1486,6604483876370390573082),(1488,851282596369686674),(1489,1085497268072095913),(1490,1040455772629557383),(1491,8892199937224012447774),(1493,133605360902291),(1494,1044962121035997319),(1495,9150449853946866901047),(1496,130306356682952),(1497,127007485812883),(1498,1121530463137489065),(1499,8892344068353730928655),(1500,9187347845151808798750),(1501,114912857890961),(1502,7084261323835139424286),(1503,67703904614511047260889102),(1504,4169432588351288246319),(1505,711654509138894875),(1506,508942495779250208),(1507,8855364996965891448886),(1508,14027432124),(1509,7121262966551994310710),(1510,136355549028458),(1511,15101190304),(1512,134703866249397),(1513,4501298320399858393117),(1514,7600878300365559554063),(1515,72542633523834856305410182),(1516,1117024663614005338),(1517,7084252339176946802713),(1518,7121168378859754864656),(1519,1116991675178483832),(1520,36876296268389995665547306),(1521,6715326496793754263686),(1522,124806650757288),(1523,98967590600871),(1524,1121528813870096557),(1525,134156727894235),(1526,120410080764061),(1527,126454441304094),(1528,8855148803289835233310),(1529,810742502202212376),(1530,98967590600810),(1531,133606770647244),(1532,927840490828922958),(1533,8486430115490425069607),(1534,8892339563107185598542),(1535,132506721943728),(1536,1008926171553595451),(1537,16174915772),(1538,132505379864764),(1539,136905507012792),(1540,486447588594638895),(1541,15435948079),(1542,981870484633411611),(1543,4243237584543737667631),(1544,75264524642109965081100456),(1545,8265123242997524987979),(1546,481918149437243418),(1548,9150593965844059193473),(1549,810742502202146832),(1550,1035926881885814886),(1551,9150620988537844391975),(1552,67706708798862566141329455),(1553,576527830231138359),(1554,67077592154179),(1555,4058639521273291726862),(1556,4722659249834464370713),(1557,8265069139324829949967),(1558,294663884419202946561789394975),(1559,133605830647955),(1560,16241320039),(1561,13825335343),(1562,1117024659587473438),(1563,4868293345967603203088656224075916),(1564,8928800659505855479855),(1565,1040445877024596103),(1566,1121530463808970936),(1567,123705595469969),(1568,36876296268389996135407695),(1569,544971292731113504),(1570,16712097980),(1572,508942495779258400),(1573,15101034656),(1574,6936754982421794029713),(1575,6530723916176161177625),(1576,3984978655114472939567),(1577,1067411942136045615),(1578,132506251952273),(1579,132506251944081),(1580,1085495067438227601),(1581,16712097853),(1582,1085495068646301872),(1583,864758206584152111),(1584,8892344070006086434985),(1585,8744238626131537256495),(1586,614073271440088705760091176990),(1587,9150593969142727974955),(1588,4464404830053214715921),(1589,1008919573678522415),(1590,1080983764786307162),(1591,297137347494756763937762803746),(1592,126457662529583),(1593,1121528812259319953),(1594,8855256863844382195744),(1595,8855364996965891227680),(1596,7600923311625707454496),(1597,16242131067),(1598,113813212414094),(1599,9150666023438097121409),(1600,1085466478256726161),(1601,4464621008333423632416),(1602,123153557487707),(1604,131955220668463),(1605,614073270923579871696223854624),(1606,1117015862554927120),(1607,3948040130970779901981),(1608,1094501716937072787),(1609,8043708243429019992129),(1610,1116992773615968284),(1611,779210707002671249),(1613,134702188298408),(1614,981886983952621703),(1615,7563885732483294199953),(1616,1098983874678390940),(1617,55617266144289887205113992),(1618,3947895998188370518033),(1619,815239504021635225),(1620,8080601732130087682126),(1621,8707727997835695980700),(1622,132505379897520),(1623,1085494517749383337),(1624,1117025762320244814),(1625,508942496047685664),(1627,569500175105554534359414202398),(1629,1117015867520983130),(1630,131956026073200),(1632,74960116241692341310070841),(1633,810742502202245148),(1634,103915124400186),(1635,1117019162029252638),(1636,1080962878159519856),(1637,7600923335265207566369),(1638,9187577551823958278313),(1641,819740902075195420),(1642,864793391291850816),(1643,1121528813870252205),(1644,126456051982451),(1645,8486322008206566809616),(1646,837768498281513083),(1648,72539607897473163519901710),(1649,16174817453),(1650,106110926061674),(1651,113262180917326),(1652,9187528014429362331837),(1653,1117012566570098778),(1654,136351925100664),(1655,102265185591326),(1656,7600896314764337471503),(1657,1116998823144915064),(1658,136354072584312),(1659,102266796204086),(1660,1080966172666880043),(1661,126451824091242),(1662,127558852354183),(1663,1116994974384054330),(1664,126456320352314),(1665,8855473083357954695207),(1666,8855301930079440609313),(1669,711652310518341665),(1670,981886983549706264),(1671,1117024661198004336),(1672,1035927980054863896),(1673,981886985562972214),(1675,981883686357368922),(1676,711654513232846881),(1677,869293696008462448),(1678,711654512695713825),(1679,869295894763380881),(1681,1121529909959033000),(1682,131953878589552),(1683,126456320450662),(1684,8892371094902654230704),(1685,1117019163908300858),(1686,1117015866649149592),(1687,124806851911818),(1688,8265069192108703334433),(1689,136355684073591),(1690,1116971880411979792),(1691,936862535235281035),(1693,1117024664487215311),(1694,1117024656970113136),(1695,1080990362393010288),(1696,1089997567486255182),(1697,8855446047466539458593),(1698,1008911882197893153),(1699,981897980947685454),(1700,9150593983438795243670),(1701,127007821783182),(1702,9150593953745940783137),(1704,74961665912330613857640519),(1705,8744738590020196720838),(1706,8264961087019841667105),(1707,133605360918667),(1708,119856968982552),(1709,9150512881256066572303),(1710,4722659247634904244241),(1711,545000433883291704),(1713,576527280341049400),(1714,16174653597),(1715,136355683680375),(1716,136347495817295),(1717,102264782938136),(1718,981886983012835344),(1719,72542412014223955658661931),(1720,9150566911255912357917),(1721,8855148809893817745441),(1722,67706967192906584519057504),(1724,132506251952281),(1725,123157785567328),(1726,8486484144393913065499),(1728,126458467835994),(1729,8264843959342521901081),(1730,981871590654828571),(1731,3947959048583220944913),(1732,2312459644815663563120083932143647),(1734,136353267253359),(1735,4464621008332886638617),(1736,8080619720685040295950),(1738,7084387477404552478753),(1739,65892213102620431249391647),(1740,1581102),(1741,981890280138301504),(1742,569500174699681124342946840590),(1743,986404880519848090),(1744,1040451924406165709),(1745,136903225106577),(1746,1121523314701451409),(1747,1121528813870227632),(1748,1302574),(1750,1531950),(1752,136905372786864),(1754,1499182),(1755,6752084853856768852000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229400e8b0110d1 0x19d43ad431d863a 0x65c19f43718e9e 0xf2a19fc1af0486) (w 0x5f21f5c2ad069a 0x9a468f8803023e 0x18ec1f58cdd054e 0x741ca86810cfe)) (q (w 0x7c4045895884d3 0x18402c83df0856 0x21403f8bd68857 0x2dc057829d0562) (w 0x329c66e80370856 0x60c28e8c970972 0x9a422a8cef0282 0x745d5853f031e))) (q (q (w 0xdac452833f06e2 0x6d40ce83428307 0x35ea0c1c1831ad6 0x63c18e81830aa2) (w 0x1a04191851e8307 0x3512134c38b0296 0xe7439d431d870a 0x154413483238752)) (q (w 0x1c4219fc183031e 0x34743a8876b0326 0xdae4ab81d50687 0x63c1c2831d12a2) (w 0x18e45d8431d84d2 0xc8c4e3867f0d02 0x63c00e8269063a 0x209a134c183067e)))) (q (q (q (w 0x19cc495431d990a 0x60c29f83a911ce 0x8ac39f432384d2 0xea43bb819b033e) (w 0xc8c18e87ff0306 0x1fbc6ac422b84d2 0x1fdc3aa81a70356 0xe2c1d4877a867f)) (q (w 0xc741158673067e 0xe7413481830646 0x111c31041838306 0x9a61a080a08457) (w 0xfaa191cbfd0141 0xf745fb41d383a6 0xfae0038764867f 0x45a215c5e70cc1))) (q (q (w 0x179c14441178376 0x14634e80508513 0x17e222ac3591add 0x8ac67044a18cee) (w 0x1326351887c8973 0xf6a114c5610451 0x1a6c32f43db800a 0x14063518db6899b)) (q (w 0x29a201dc6a50075 0x1a242254505967e 0x14360508b048897 0x61207dc25b01f5) (w 0x2841de425b8d3e 0x194c02843bd8766 0x158634d8d6280a3 0x1412264c19f0991))))) (q (q (q (q (w 0x1a4c173450587e2 0x609d800085cf 0x15f61a683490011 0xef22d5c2850779) (w 0x1a1435445bb86e6 0x366c3ff46218d1a 0x1182330c3bb0c7b 0x19d43ef446198d2)) (q (w 0xe1c5f2466d901e 0x169433f869f8712 0x2b2c28e46a38c6a 0x8c44a46a98cf2) (w 0x23ac3618a4f03ce 0x156c2c3840707b2 0x101c209801d0c52 0x1c0654a86808dc7))) (q (q (w 0x1dc2382c9af0ecd 0x7b2390c7770ce6 0x14c40f6474387ee 0x156c43f87c30ac6) (w 0x33dc23584bf12fa 0x7418b83190656 0x1d0a298c3b30ca6 0x355c22b84e5029a)) (q (w 0xea43904743897e 0x7b40a7851c8ecb 0x2e2a3b8c109020a 0x60c23e477b912e) (w 0x243c43f447d8a62 0x1e8e31589f88a63 0x1fbe452839d0c79 0x2494340481388fa)))) (q (q (q (w 0x12fc1768a3d0dc6 0x189c35486e3803a 0x20f600e8813097e 0x181467389891a49) (w 0x1a0444984230786 0x13c454a8d7b0a32 0x195c6b5858b10fe 0x12fc34686850c42)) (q (w 0x20f467b8243003a 0x204c25f86270c56 0xc5c176818308fa 0x1b8c6764317803a) (w 0x1aa400e84bf1186 0x12fc461862719da 0xe14330447d803a 0xc84452868506e6))) (q (q (w 0x156c3518c07188a 0x11f44528cf5120a 0x60e00e8183062e 0xc5e0c386971a95) (w 0x11f64358bb108b9 0x1684330c9350b0d 0x1b8e03982788d47 0x1a6c3b0812f0fe1)) (q (w 0x1c7a409c17f133a 0xf2241ec7230d36 0xf262a88b4f0926 0x184e28a861316fd) (w 0x14a629585290da1 0x1d72295c38f00a9 0x1fc2423c7610d36 0x298a42ac7ed0d36)))))) (q (q (q (q (q (w 0x36543f24859873e 0x34646c1873890bb 0x21ae57287a890d3 0x1faa43cc3a110f1) (w 0x1a3c225813b074e 0x179c00a85df13ee 0x149c6b2875a90fb 0x179c00a887910fa)) (q (w 0x2c242ef89f7142e 0x564021817c90f3 0xcdc3f8415982be 0x1e8c31e487d8e5e) (w 0x205c09d87e08f47 0x304c28a48df8ede 0x130c16c862891c3 0x239e023815e85b3))) (q (q (w 0x23f2484caff0f99 0x99c3d448fd851e 0x24964828c45155a 0x25460c781790e75) (w 0x1df24accd4d1009 0x2ebc3e247058e0a 0x2004195885a9337 0x17ac0c2499d8fae)) (q (w 0x209c5df8818935f 0x2a3420284a29367 0x10162ff86050b96 0x209441f898910b5) (w 0x1f1432787e88947 0x27c66698758938f 0x284662282671559 0x33ac4778c41019d)))) (q (q (q (w 0x2ae63248a9294c7 0x2b2e3bc82950e0d 0x3122362c0f70d89 0x26ba580c76b0e0a) (w 0x30ac3b949af8142 0x2c061478b009607 0x1cd254fc5c5153d 0x144c40c4b058f02)) (q (w 0x2c1658287ca9617 0x2c9e3bc807d1041 0x18820acc15902ed 0xcb434682170f46) (w 0x31ec0c182d508d6 0x13c46ac818f114a 0x294210bc4ef19ea 0x18f41b9838b0cba))) (q (q (w 0x126c21f8ac30d02 0x139c50f82170aa2 0x11ac2788d59065a 0x229463d818305aa) (w 0x1d9210bc4ef19ea 0x188631e88a50346 0x197665e8c8319e9 0x1d7c43f85cb1979)) (q (w 0x33d42cb832b1ab2 0x1c846228681002a 0x1a341d48369074e 0x60c16a846b0576) (w 0x18f431088a518f6 0x85c18e88a5073a 0x11ae2148a76863b 0x18860a7814d11a5))))) (q (q (q (q (w 0x1d7e3e286710fb1 0x1d5c3fc81ab0e31 0x11b43fa41ad835a 0x11b43f647659002) (w 0x6d4600885c8f47 0x189a3ecc5eb1a1a 0x285631d8ae5142a 0x1ea45f28add07bd)) (q (w 0x166c2894a15942a 0x1fc433b8832967f 0x16342664b87864e 0x1c9c19b877c899b) (w 0x2ea61d088fa973f 0x2ebe00e86450309 0x2c8a5d8caef143d 0x2c8e16b84c31922))) (q (q (w 0x24b61d980a11259 0xe743b44bbf9b6a 0x2fde228801497af 0x25725fec3a71a01) (w 0x17543f54c178632 0x42c3ea4c2b8fda 0x177c3ad410b8ffe 0x4c45e1874e9883)) (q (w 0x277a5e1cc0d0fc6 0x18f428649df8b9a 0x18f662087528a1b 0x30363a983790fe9) (w 0x32ba620c3790a01 0xe7c30c4c47855e 0x31a619381849893 0x32163e3819f0e19)))) (q (q (q (w 0x1d72643c5df17e9 0x27ca0cac779032a 0xb440c149f3800e 0x313c41f42d1803a) (w 0x1bdc60284ed127a 0x24f640280a106e6 0x161c49a805517c9 0xfb42cf86db13be)) (q (w 0x15615c8c0307be 0x1cc21f6caa517b5 0x1c963928739035e 0xfb61f681b50ca9) (w 0x1fe44efc1a70ead 0x1f521f6c72507da 0x4044694a239446 0x12fc5984aa581ee))) (q (q (w 0x31a61d28c68989f 0x23e45a0822d1821 0x1c7c0cf87789933 0x32143b34cb59002) (w 0x1c442cc84fa990b 0x67c2cc870289f7 0x2ce227dc4fb0336 0x3e40c64b39883a)) (q (w 0xbfc0bc40f9810a 0xbfe005805901d2 0x32e605082430309 0x32fe39f85dd0e79) (w 0x333e38f806f0ef1 0x19ec21f843b152d 0x2b9417084fd0c6a 0x3fc1d2831f000e))))))) (q (q (q (q (q (q (w 0x31f427e40ff868e 0xae07f802b0046 0x3fe1d283271891 0x2ca227ec59d1759) (w 0xfd45d685a318fa 0x2e942ae8c4f09fa 0x34bc28288da975b 0x2eb45d28215000a)) (q (w 0xeb447d421589fa 0xeac5fb44fd873e 0x25b6010896c91b7 0x108c21d8aad147d) (w 0x4345138a9716ca 0x120c5b24bad800e 0x222442c4bad975a 0x2ab25fbc215175a))) (q (q (w 0x118c54b8b650876 0x3fc5fb8c3110b2 0x8545d6826b10de 0x22408687bc81ff) (w 0x308207fc0ff042b 0x20ec14783a5075a 0x545d684ef01fe 0x31a207fc2150756)) (q (w 0x8561cf80a11862 0x1dec388847f0a25 0x20043fc810d1536 0x13bc1cf80a101fe) (w 0xac27e40ff975a 0x328a015c4ef01fe 0x13e43fc40ff8676 0x7462787bc8677)))) (q (q (q (w 0xc6e46581830636 0x289a27cc28f1781 0x30043f244fd821a 0x2a5e16b818290b3) (w 0x1fea54dca3907bd 0x7418d83a5152e 0xc6e465801d1722 0x1fee050869d19c9)) (q (w 0x14a465c36b0e75 0x2874212805b0092 0x179c30c40498106 0x2a5e6748aaa80a7) (w 0x2aae50f8afd16a9 0x2bf608481050df5 0x1d0c0a681511359 0xea4457415188ae))) (q (q (w 0x24f46874743897e 0x2f434383bb0f02 0x192440283070c9a 0xebc4c285c2915f) (w 0x215c3a185530752 0x2bf40a785210832 0x1a4c25f8151020a 0x22a432680bd0d1a)) (q (w 0x1c8a290c649060e 0x6c448187611762 0x192418381b5034e 0x4fc03f818c8e87) (w 0x37c64f887e927b 0x24f407c86fb15fb 0x186c52640f981fa 0x2bc5468891056e))))) (q (q (q (q (w 0xb4030820f015a 0xcc20b887f09ca 0x62409e86fb07ee 0x24f427583af01f2) (w 0x6bc3b081b70e46 0x3f445484f11206 0xe8c40287430e8a 0x2f4183818f0c92)) (q (w 0x22c27144178c9a 0x3e45238c948e87 0xe8c4028ceb0312 0x148432484f11206) (w 0x2ce442b40f9860e 0x33ac64a85270fe2 0x291e0958649060e 0x2a3421f8b71056d))) (q (q (w 0x18410780ad015e 0xfdc019887f005a 0x291c49e813d0df6 0x1d0c41280f9031a) (w 0x19241d183af0752 0x3f4278890309d6 0x3e618388a90a42 0x20946ad869910ad)) (q (w 0xc1c454818909c6 0x1c8c14683a90fe2 0xe8c40283af002a 0x22c442b45218c92) (w 0x5414686490fe2 0x1c8c290818d00d6 0x20141d783a901f2 0x3e607e86490746)))) (q (q (q (w 0x1c8c64a828d1541 0x7040df81b91206 0xea43f8830701f2 0xe8c40283af002a) (w 0xc6445740f98c92 0x5420b80f90e8a 0x192418383af0746 0x6e6324877d01f3)) (q (w 0x1ffa20bc4ef0b35 0x2f2290c71d052a 0x3e41f1c64d07c6 0x2f9c5f288f8915f) (w 0x17dc57d83de948f 0xbb431d89cf111e 0xa7c13d886b17be 0x14ac5ef4aa195d2))) (q (q (w 0x2ba455083b1055e 0x2f44578359060e 0x2a8632483e30c9a 0x13fc34885fb13b1) (w 0xe844ac49d987e2 0x2bee324818f16aa 0x172c34083730615 0x143c1d083df100a)) (q (w 0x1b6c32680bd15f6 0x1df41838ceb0276 0xc2e457864907c6 0x172c3408ba319e5) (w 0x1b6c28783b107be 0xd6432680bd0616 0x22bc32483e3060e 0x2e3c01387bc8617)))))) (q (q (q (q (q (w 0xf7a013c691030e 0x30bc28e4afb98fa 0xc1c18584bf135a 0xc2e1ac864d017a) (w 0x15e44498a950c01 0x2ecc272853d149e 0x12fc28c851d0196 0x224c54a86029673)) (q (w 0x2dc628c853d149e 0x124448187b31105 0x2dc44b68b4908c6 0x2cc41fb84e50202) (w 0x12fc4758b390df6 0x19243be83070d0e 0x283a59cc64d017a 0x2ce469489910bea))) (q (q (w 0x22bc1f18aa10616 0x11646a986009693 0x220c43f87b28c03 0x180423184830922) (w 0xfc45a48c5d1206 0x2a841858b390d0e 0x19241f1877d060e 0x1a4c1634601915e)) (q (w 0x13ac3748744858f 0x127c48186490d0e 0x118c1638723151a 0x1804412841d0efa) (w 0x2ce4675864910ae 0xf8c4578aa10616 0x2bdc53142c7860e 0x1a343498601058e)))) (q (q (q (w 0x2a841858b390aa6 0xb1e18383e3115e 0xb1c18383e31151 0xc2e2618ba0858f) (w 0xf8e31a8ad70c4a 0x193405e83590ab6 0x2f462283071152 0x180618388a90c9a)) (q (w 0x2cfa374c10514d1 0x265c64948af8d0e 0x162c2a4889d0caa 0x311465085c5024e) (w 0xd643438635155a 0xe8c0bf81b9058e 0x1ba2093c64d017a 0x24c04781ed0986))) (q (q (w 0x1dc40a8408f9a96 0x2e8417b4151897e 0x45c59f42f785b6 0x1a1c313863701d2) (w 0x137c27b84ef058e 0x7b402e813f05ee 0x54409381050212 0x6e4274808f16ca)) (q (w 0x193405e860102fe 0x22ba074c30706b2 0x6ec49e42f7858e 0x49c27782f709bf) (w 0x6e4274808f02a2 0x2f4183860102fe 0x2cfa17bc0e90c9a 0x19ac11d802d010a))))) (q (q (q (q (w 0x2a745f285a5041e 0x13bc16386871422 0x13a40478151024e 0x139430d817f0372) (w 0x180417b81ed07ee 0x193405e830701d2 0x5d40dd8b3e805b 0x2ab44618443018e)) (q (w 0x4f427782c70d0e 0x23c5b28151024e 0x130c0bf81b909d2 0x193405e8307005a) (w 0xf8c622402d8c02 0x5fc0dc802d01d3 0xc1c32680bd06b2 0x2f41ac80e8805b))) (q (q (w 0xc1c0bf81b90c9a 0xebc4b78014824f 0x154c04781511826 0x1a343498839024e) (w 0x13a4300864d017a 0x6e418384ef005a 0xfc457d402d82fe 0xe341c8800e824f)) (q (w 0x15e406684e48477 0x1b217bc6230c4e 0xe9c03a402f805e 0x1d65228a2e80db) (w 0x2f605e801d1871 0x2f210cc21910e1 0x2f63e0835f0142 0x2f21afc3891465)))) (q (q (q (w 0x284614406d80da 0xf6456d40bd8766 0xe7c1d587ae87c7 0x1dc65ac87f68dd3) (w 0x523a8c1330ea1 0x1cfc34885e104fa 0x1cfa13ec1270aba 0x1d0434d86470916)) (q (w 0x13bc3a287350ba6 0x268c51e448b8e7a 0x122e39a848b063a 0x1cd40ad879910d9) (w 0x174e277874509ce 0x1d042e9843b15bd 0x122c0368555111a 0x287c27784ed0e7a))) (q (q (w 0x3122245c73f0e6a 0x1a446948a7904fa 0x1824322855d1a76 0x352c277874509da) (w 0x122c46c8423063a 0x287c39a84e702b6 0x108c18e818484fb 0x139c0ad848b11b2)) (q (w 0x1c0a276ca1f0e6a 0x1dec00a8727194a 0x1cbc39483ab12e6 0xe7c1d28c910e62) (w 0x34a22e9c7350e7e 0x1a6c3a086810786 0x1cc23ccc7450142 0x2d54151818f182e)))))))) (q (q (q (q (q (q (q (w 0x175400a87411a52 0x19243cc84ed0bc2 0x9f403685d30e5a 0x236421284230876) (w 0x1d1450f873f0916 0x139c39a815b09de 0xa8e5d7806c84fb 0xc741b489ed0cfd)) (q (w 0x1bac03681850306 0x2841d2872d0c92 0x1cfc13e85df073a 0x612245c4ef0e8a) (w 0x1cfc2ef848b1ad6 0x7dc00f44ed84fa 0x28ac272809d03b6 0x32c1d681690736))) (q (q (w 0x23b434089cf0e52 0x10f421d85a70a3a 0x12fc1d584270872 0x1924036872d147a) (w 0x1d142738a1f0c8a 0x122c13e844709de 0x1cfc2ef83b3030a 0x7e2458d6b04fa)) (q (w 0x1cc41cf81810e59 0x177c2778745003e 0x122c6b5827d0e7e 0x1a041e18602803f) (w 0x1d0404ec4990b96 0x287c00f80a10d36 0x7e277874509ce 0x2743a082910d31)))) (q (q (q (w 0x139c1d0872b00e6 0x122c397873f04fa 0x27650f8a450e06 0x27604e80a109d9) (w 0xeb43958d890e4d 0x1914324872d0756 0x9f42778745013a 0x122c39785670e7e)) (q (w 0xc2a00fc01f0e6e 0x19fc3118625073a 0x13bc3a28977073e 0x1d0400f855b0e7a) (w 0x1c0c5778ca0813b 0x18ac4a98a75059e 0x1cc432f8abb0632 0x156c13e8a1f013a))) (q (q (w 0x1d042c6869b0c8e 0x7c39e84ef0e8a 0x191c570827c813b 0x13bc3a287410d36) (w 0x7c39e809d003a 0x7c1ab409d8e7e 0x139c04e849909de 0x1cac2f0873e803f)) (q (w 0x23ca0b4c3af013b 0x45a13ec5230a4a 0x136c17f42cf85fe 0x1f6217fc13f022e) (w 0xecc39c8d0b0752 0xd5e622806c8617 0x2ab21e1cc2300d9 0x1b4590828f136e))))) (q (q (q (q (w 0x3e4163864d0e82 0x2b1c3968d0b0d4a 0x342c1d683af0e56 0x5a41d4885d088e) (w 0x342c1d985090616 0x10945b2448b8e72 0x138c50c84d7084b 0xeb43968d1101f2)) (q (w 0x18456944ed8116 0x29ca2c6c48518fa 0xf9e44b83df07ce 0x122c39a84ed0309) (w 0x5a435285090616 0x5a62c787391a16 0x63426080850e51 0xb3a185c4d70a3a))) (q (q (w 0x1cdc0a0830b082a 0x163c685872502d2 0xc2e39c818f0766 0xf0a245c97d00d9) (w 0xf0e2e08419147a 0x1a843a283410e81 0x9341e144ed8d3a 0x13b439f86750bc2)) (q (w 0x21a41ca86810b8a 0xe8c395872f0e4e 0x1cb439c83a1073a 0xf0e1858731073e) (w 0x163e38680710f95 0x1dca2e9c9650e19 0x5435087b710be 0x1f5c68183148d4b)))) (q (q (q (w 0x1f3a352c0150d4a 0x1ce2375c7d70d42 0x68441f44ed89da 0x22e2392c77d0e46) (w 0x319c1a08cf90d42 0x3441be4729802a 0x22940c18ae505b6 0x207c55e871c86fb)) (q (w 0x2702395c07d00de 0xd5a08cc32d0232 0x814329868703ca 0x4d4342836306e6) (w 0x78412282010d56 0x203c42181370406 0x541ac8a85049a 0x1fea09ac0a1073e))) (q (q (w 0x9a442941e58d42 0xf2658683c886b3 0x7143bb80ed0231 0x2841cf87d50d0e) (w 0x79441c880f1086 0x1cde1d187768233 0x79441c811916a9 0x1cfc0eb8d788233)) (q (w 0x1fac1ac89850232 0x79441c826b0142 0x466050839d10a6 0x4d64df83250269) (w 0x1ddc395821904ee 0x71439f871d08aa 0x1a2434381d703b2 0x210c1cf87d504d6)))))) (q (q (q (q (q (w 0x2f341ce87eb101e 0x79441c81190bd2 0xcfc24d42198142 0xb0c09b806d14a6) (w 0x210c1cf87d50d12 0x2841ce87eb101e 0x4642f482190aa2 0xc5209bc1e51072)) (q (w 0x1cac0768137026a 0xe7c3ea826b0d0e 0x17a45e6839d0fd6 0x2840f288390232) (w 0x140c050873f0e6e 0x20e408c85e9179a 0x1ca4050411983ca 0xe74277813584d6))) (q (q (w 0x2d5442a41378142 0x2841ce8135026e 0x238a09bc119049a 0x80410182c5057e) (w 0x86634383130622 0xe7c3eb869b0fb5 0xc436842bf8142 0x59c02b84cb08ee)) (q (w 0x4b4061838102ca 0x1aec47186c901b2 0x1a1c4df832503de 0x9340f080a10766) (w 0x9dc1018201048e 0xc603780ed0d12 0xc418480db145d 0x1da4076806f04ee)))) (q (q (q (w 0x1cbc3a7870f0606 0x75c0e881d9038a 0x1f7c09a8cf910aa 0x1a244ee8a850fce) (w 0x9340f080a1073e 0x4dc0c78119049e 0x18e463089c88063 0x1a0433f85cd0b96)) (q (w 0x1b41e383c50a56 0x1cbc4c2832d0432 0x1f7c09a81d704d2 0x93413580a10fce) (w 0xe7401881370232 0x27743e240318142 0x1cba02bc0a1073e 0x3b44ee813503ae))) (q (q (w 0x4dc02b80a10062 0x2f5a018c119049a 0x93409b80a1038a 0x4d2018c0310232) (w 0xc60508031073a 0x15d202bc4ed0141 0x79441c40c38b16 0x36e1d1890a81b3)) (q (w 0x28415482af10d5 0x4b6076801e8233 0x76409ac8711079 0xd9a09bc0a10d12) (w 0x312c48641659026 0xbe41298c4502cf 0x4641ce83c70cfe 0x216a08cc0a1073e))))) (q (q (q (q (w 0x20f414887410e92 0x312c0eb81d9026e 0x2841d18c35057e 0x172c6308c9a83cb) (w 0x79424c86030b9a 0x94c33f82bb0c72 0xe7408c8031073e 0x94a08ccae50142)) (q (w 0xe7c08c8545188a 0x188a08cc0a1073a 0x3540f2c5c5144a 0x94c16d86351436) (w 0x1a24342890d0a8a 0x364050839d073e 0x8662e28a248403 0x1a2434281e50cf9))) (q (q (w 0x2841cf82db01aa 0x79431c8a9a83cb 0x33408c803101b2 0xe7c1ce82db01aa) (w 0x8046018ae50142 0x24ca08cc1190062 0x2b9412940c38186 0x2841cf839d0232)) (q (w 0x4be09783668233 0x25ea0f2c5950aa1 0x21520f2c1e5095a 0x13bc3428c351b2e) (w 0x34406a83950a3a 0xe7c1ce83a31742 0x4641b980310142 0x284157800e8403)))) (q (q (q (w 0x1a141b08768848f 0xc41d183730576 0x93e0508119070a 0x1a243428d9711ad) (w 0x9a624684630062 0x188c33c8a2d13e5 0xdcc1348caf0ab6 0x91c3d4824f0a3a)) (q (w 0x3541ca80d1019a 0xe7c1c282531742 0xbd405083930402 0x28b429d424f8232) (w 0x2edc05086790aa2 0x2edc657855b0c46 0xe8c12387a9049e 0xe4c5d0825301aa))) (q (q (w 0x2841cf8201070a 0x1fc2100c11905ea 0xd82123c7e50d3a 0xaec08c83730062) (w 0xe141a082470d0a 0x93e10081190142 0x2b5c2ad861717c9 0x2e8412980d50c6a)) (q (w 0xe7c48683850726 0x80412782f50142 0x25c403640d58232 0x80634289708233) (w 0x1b2127c6891331 0x27a413a42698c52 0xbe655580a0858b 0x30641ef838f0c81))))))) (q (q (q (q (q (q (w 0x2841a085cd0b96 0x273c1308c188613 0x2841a086810c06 0x18142ae8582864b) (w 0x30642cf83e90a56 0x311c19285cd0612 0xc960508341073e 0xc941acc9991265)) (q (w 0xd0448a80310d12 0xbe419180a1073e 0xe064e78c1886c3 0x2454018868906b1) (w 0x32340378359873e 0xbe405083411216 0xd045d18380878f 0x17d427f43818142))) (q (q (w 0xf1c2ae8ce30702 0x242c646806f06c2 0xbe419180a10682 0xdcc1ca8d96878f) (w 0x18e412383830cfe 0xd844c883c7073a 0x1bc06a80310d0a 0x2841a0890b191a)) (q (w 0xe021e3c2f90646 0xc9449943818612 0x364295806d181e 0xe7412385c50922) (w 0xbe419182b3109e 0x91e1e380a10682 0x1ac05a81cd00d1 0x91c60c823f06c2)))) (q (q (q (w 0x316442784910b9a 0x2841a083c70566 0x3062034c2f90646 0x8fe0508393071e) (w 0x1a605083a300d1 0x30a123c5830c09 0xe7c48a8a551746 0x3232061c0a10682)) (q (w 0x8143448a8d0dc6 0xbe6050839f122a 0x180c061806d15ba 0xc45d1855b1266) (w 0x364034834101aa 0x16b2061c0a1055e 0x3540188add05f2 0x284157834100d2))) (q (q (w 0x159c2ad80c30b96 0x28403e80da85f3 0x1a2434285c081b7 0x29240ff82788647) (w 0x107465d838307be 0xc434480db0646 0x171406c806901aa 0x24cc65780c30b96)) (q (w 0x284157834105f2 0x118c34485168187 0x24cc2d08caf0afe 0x30c2ae80db049e) (w 0x24540348031055e 0x30e050839f0682 0xd0411f83090d01 0x8fe061840d0142))))) (q (q (q (q (w 0x93e050834106b1 0xc4344859f0589 0x2f8211fc24f047e 0xe02162c6890d0a) (w 0x8fc06180a119c6 0x2841a080db049e 0xe8c4ea40c380d2 0x172c50f80c281b7)) (q (w 0x292c06d423f8d02 0x330c4e480a10d0a 0xe141ca8393071e 0x284018823f06e6) (w 0x1fac16287e281b7 0x1dda11fc0690062 0x365c51b424f9b2e 0x93e342824f0646))) (q (q (w 0x1cc5db8bdd0aa1 0x1ce29f80a100fa 0xc4599824f047d 0xe541c2837300d2) (w 0x93e33d85c50142 0xabc162c4990c05 0x36c050824f0cf2 0x93c33c8a0f0186)) (q (w 0x93c1e283c8849f 0x274a127c0c30142 0x170426a84190a32 0x19fc60185c5195a) (w 0xabc34486850d02 0xe7c3ea80a1073e 0x28406d80690062 0x8f45ff42f9849e)))) (q (q (q (w 0x8f605082af0796 0x1b45e18995047d 0x19fc26a8639149e 0x1a046018c610b8a) (w 0x2ccc2238685073a 0x8f405081d1055e 0x1a406180db049e 0x28da11ec2f90062)) (q (w 0x19fc19184d5149e 0x2e8c4f585c50b96 0x2ccc3bb84470b42 0x1a46ce80a1055e) (w 0x93c599823d0ece 0x2841cf80c301b6 0x1a403980310d12 0x1bba034c0c31666))) (q (q (w 0x1ab45b085c30836 0xb04102820303fa 0x1f5c4dc870c80e7 0xc4050839f0d12) (w 0x1a843f240c380d2 0x1a843ab40db8fda 0x1a845b142038eba 0xa44681423d9992)) (q (w 0x1a2413c827519b6 0x1a401880a1073e 0x7145258c34847f 0x243401880a10d0a) (w 0x23045ec424f80d2 0x4ce486812b0266 0x1512160c94912f5 0x1a8466742f9871e)))))) (q (q (q (q (q (w 0xc2644d806f0e32 0x28415382ad0479 0xc964b880da8647 0x8f2181c30310e1) (w 0x10242d283df16f2 0x1a9413c81ff0b02 0x1a1c4fd81cd0612 0xc4135839f0d12)) (q (w 0x1a405083a305f2 0x4be0978202839b 0xc434280ed039a 0xb0c2ae83a31136) (w 0x2841ce80db00da 0x72409741cd80d2 0xc434281cd00ae 0x1b416183a31136))) (q (q (w 0x1a4050839d01b6 0xc8c1848274825f 0xbe40188689050a 0x73603480a10746) (w 0xc841a8893700ad 0x1b409781cd0796 0xe8c44d839d01b6 0x286a02bc0690142)) (q (w 0x1a1402b89050432 0x15e06a80310d12 0x15a097c3030e1d 0x13bc06c405789de) (w 0x28ec061405780ae 0x30e13580a1073e 0x1c343eb803108e9 0xe7c03486eb00ea)))) (q (q (q (w 0x1d9a06cc0570142 0x15c06c81cd8746 0x1f2a02bc0a1073e 0xa440e289491b0e) (w 0x1d4061870d0ece 0x1bac3ea87d70f8a 0x15c1c28069073e 0xb0445840c38142)) (q (w 0x2ccc3bb8bf10ed2 0x28402b838500d2 0x2841e2805681b3 0x18d46668d228407) (w 0xc41004219920a 0x86403680c306e6 0x35402b8393071e 0x1a2409742018142))) (q (q (w 0x15c1c280690062 0x362097c2010142 0x1b4192812f0406 0x35401886850432) (w 0xe3c1c9837300d2 0x30c0508057070a 0x36c10c811881b3 0x1a406a80310d0a)) (q (w 0xe141c7839306e6 0x15e06180a100ae 0x15c06c80750141 0x12b40f2823e80af) (w 0x28448683a3067e 0x8fa061c05700d2 0x30c0ec883d00de 0x24341d18c350ace))))) (q (q (q (q (w 0x30e02b80690142 0x7f42e184350b7d 0x1e7c42286ab0d9a 0x20f4423829106f6) (w 0x1a2434281d903a2 0x277442a8bcd0062 0x1a4050890d043e 0x2434625825d00ae)) (q (w 0x1a402b806d0186 0x4dc25681348187 0x30d419f80310d12 0x1a4050890d0746) (w 0x292c42340d580ae 0x15c034816681b3 0x744127884681b7 0x28406a80c301b6))) (q (q (w 0x1b44ee8855121a 0x362061c05700d2 0x30d40618373072a 0xc405086850746) (w 0x15c03489dd10aa 0x31fc1c981668187 0x284034852b00ae 0x9e4366807281ab)) (q (w 0x7bc355832d137e 0x2114408885b0e82 0xdec14582910f3e 0x30d4127806f10e2) (w 0x7440e2883d108e 0x95c06a81d703b2 0x1a24343868518fe 0x2f3415f890d0062)))) (q (q (q (w 0x14ac02b89dd10aa 0x30c050806900da 0xc4342816480df 0xafc03788550586) (w 0xd9a039c06900ae 0x1cc61a81c50266 0x24340188685108e 0x2841ce88550586)) (q (w 0x1a402b82bf00de 0x156417e83ca8063 0xe5433f86811376 0xc448685510142) (w 0x1a402b806f0c12 0x1bc0e8803080df 0x1a40508057121a 0x15e5228a1e8063))) (q (q (w 0x1eca034c8c300d9 0x3662037c18f024a 0x103a018c0a10062 0x1ce2bf845f0bf6) (w 0x2b82050c0310309 0x27cc03640c38062 0x1dac5658bbc81ab 0xc408e40d98e0a)) (q (w 0x466185873081b7 0x47601885d90be5 0x1c0a092c03104b1 0x1c9a097c7070336) (w 0x4be09781b1033e 0x36d2099c03114d9 0xc461141358bce 0x1f5c58a87ce826f))))))))) (q (q (q (q (q (q (q (q (w 0xc40c041658f96 0x60625f806c82cf 0x1b20c2c60905c1 0x18dc03641d785a6) (w 0x79631d806c83b3 0x1b20fec62500d9 0x189c03642018c46 0x86630486428407)) (q (w 0x157211ec8b700d9 0x1874036423f8c12 0x95e30d806c849f 0xee212cc031077d) (w 0x1824263425d8062 0xa4601885128517 0x1b215fc0310a91 0x18e403642c18c6a))) (q (q (w 0xb86018865a85a7 0x195a17cc0310cbd 0xc432c42fd8062 0xc2625a806c8607) (w 0x1b2185c4bd00d9 0x130c0364323898a 0xd6630f806c864b 0x17ba1b0c0310be1)) (q (w 0xc4494437b8062 0xb5616a806c8703 0x1b2129c60904a5 0xc41dd42d785ae) (w 0xeee30488fe8773 0x28d21dfc6091375 0xc43b143c78062 0x1026556806c87d3)))) (q (q (q (w 0x1b2207c0311105 0xcfc036441b959a 0x10d63048b2c867f 0x264a22ac50f00d9) (w 0x2c4c03644758062 0x12d63048ade88ef 0x1b225ec60916ad 0x26b403644bf9756)) (q (w 0x13164cf806c8987 0x221a263c03115a9 0xc45b444ed8062 0x144e0188a7a8a1f) (w 0x27f228bc90500d9 0x2fac036453b8062 0x156650d806c8a93 0x1b22aecc0700d9))) (q (q (w 0x2d44036445788ae 0x160e01887a48aeb 0x1b22d6c0311501 0xc463245bf8d86) (w 0x9b6018826c8b83 0x15922f7c03114f9 0xc443945658062 0x17ce0188d5c8be3)) (q (w 0x34ca299c0310a65 0x18246a045fb8c12 0x186e3048cb08c2f 0x1b22d8c5b100d9) (w 0xc40ab461d9aae 0x106020806c82af 0x1b230fca8300d9 0xc417342ed85da))))) (q (q (q (q (w 0x188e30489fe85cf 0x1b2282c50500d9 0x182448c45af8b5e 0x189e617806c8c4b) (w 0x14e2314c6091acd 0x14f403645398062 0x18d651e806c8a7b 0x1b231bc0310f75)) (q (w 0x2c7c036463995ae 0x19060188b6c8c77 0x2692321c9ab00d9 0xc464546578062) (w 0x196e468806c8cb3 0x208a32fc9ed00d9 0x1b233cc6090062 0x182451f433d867a))) (q (q (w 0xb7e16f806c8cfb 0x72342c60918f5 0xe0c036401d8c12 0x1a1e648806c8707) (w 0x1b2344ca1100d9 0x14ac036469b9a46 0x1a7654e806c8a57 0x1d7a350c92500d9)) (q (w 0x316c03646a58c12 0x1aee01889da8d5b 0x1b2361c0311731 0xb6403646c99646) (w 0x1b3650a806c85b3 0x1b2085c0310215 0xc44bf405580aa 0x3a6074806c8dc7)))) (q (q (q (w 0x1b2375c6f700d9 0x23c03642f785ee 0x1b9601886e4811f 0x1b2377c031130d) (w 0x54403645958b2a 0x856304821482a3 0xa8a036cc4f00d9 0x2c2a151c6090062)) (q (w 0xcac5c340318062 0x227c3f646099a26 0x1f7455887fe8def 0x282381c7f70ed6) (w 0x35c441f47299152 0x184e20e86128e57 0x2823a4c8650141 0x3364050475f942e))) (q (q (w 0x1e6632780a08ec7 0xee23d2c2070141 0x177c3f547af86e6 0x2f423ddc7e10f6f) (w 0x1f06340867f0b96 0x2823f3c6290141 0x178400a47fb9866 0x208e16380a09027)) (q (w 0x5e241ecc6d1059 0x1f5a0bcc0c502be 0xdea423c7d50baa 0x2821b0c36118de) (w 0x229c050437b8c96 0x5a60da816890ab 0x113242fc9890f95 0x21b60b487f50eca)))))) (q (q (q (q (q (w 0x282438c1370fad 0x313459e4873918e 0x1a940504883872a 0x223646388878c52) (w 0xa4244dc527057d 0x116442f489f88de 0x10ec54a87d709ba 0x1f3c34085cb087e)) (q (w 0x336222ccb6509de 0xbbc22887cb11b2 0x172c21f843b0fae 0x198c67e876285df) (w 0xe2453882ef0cf6 0x1e141ce87c708b2 0x5446385630f86 0x745b784ef0f9e))) (q (q (w 0x226c3e642ef96ca 0x1f3c0d483a705de 0x1d3427b872d09de 0xfc4592845e88b3) (w 0x262423f87cb0e1a 0x7412d456388c6 0x1f6c463839d0f8e 0x1d8a22cc4590c52)) (q (w 0x8fc35285cb1932 0x32cc3eb47c3910e 0xde446381af0f86 0x5422c87c50e9a) (w 0x1f3c27788868f87 0x1f0e22c88c70f86 0x32aa443c8c70fcd 0x22be2e5868117d2)))) (q (q (q (w 0x1f2c05683e90e19 0x198c2c084ff0502 0x19ec538826104ca 0x1d9c10489cf0d02) (w 0x2d343e54265875e 0x10ec54a88d909ba 0x1f5c13285c5087e 0x8240ee803d115e)) (q (w 0x21cc66c83af0426 0xecc35285270f9a 0x1d3429f823f07b2 0xafc22c888d09ee) (w 0x1f9a104c74d035e 0x8243e7821389de 0x116435288c70f86 0x231c5b287e68413))) (q (q (w 0x82422c86a504cb 0x1a9446382128413 0xf64696421388b2 0x10842c984488b03) (w 0x16f412882490c5e 0x1f4c51189310182 0x1b641eb86dd0f06 0x3063e487d111e6)) (q (w 0x30427f86db18ed 0xfec4638291047e 0x288a1fdc7d50826 0x1f5454485bd188e) (w 0x14641c7841914e2 0x1364259867f149a 0x17142c083fb07be 0x14b423187cd096a))))) (q (q (q (q (w 0xafc14885270a5e 0x1f1446387db0c52 0x8243e384590d4a 0x84c3e781a90222) (w 0x12a45be438f8e9a 0x1bcc46c85191446 0x11e43e583d70846 0xd043e687d71312)) (q (w 0xa44293852d08c6 0x1a943e487d1057e 0x6a410487c708b2 0x194c3a682130f9e) (w 0xfee1c78b650862 0x33641d0831710bd 0x6a410487c7047e 0x13a43a682130f9e))) (q (q (w 0xd043eb83fb071e 0xe3e10487c7071e 0xafc1fdc1970399 0x158c23c80c08843) (w 0x1f5410e83fb0522 0x1f5c25a85c50876 0x149c29687cd097a 0x10c43ed86290842)) (q (w 0xe3c396887f09ee 0x8243e382130f9e 0x231c22c87c50d4a 0x7405040c18e9a) (w 0x1d9c1d187c68413 0xe3e0ea870c8427 0x7060e281c10631 0x221a0e2c1f90795)))) (q (q (q (w 0xfee27781f9803a 0x1f5a090c121015d 0xa4423189890c06 0x293a210c3fb0f9e) (w 0x112631a81810872 0x7c24a81990e19 0x1a0222cca1f09e2 0x1cb41ca84eb13ea)) (q (w 0x65c0ce87c70e9a 0x1d9c22c87cf1aaa 0xe3e1c787ce88b3 0xe3a24ac1af0356) (w 0x1f1c0e681970326 0x16455a438f892a 0x200a24ac18d015e 0x2f2c08f805f08b2))) (q (q (w 0x7141a48883167a 0x63c6aa87c7072a 0x22043c2411f83aa 0x29c03f80850e96) (w 0x29c07e818c814f 0x11640b682b888b3 0x29c411a812888b3 0x45c1cb8399156a)) (q (w 0x29c056845902fa 0x6340b782b8815b 0x29c0568059156a 0x19fc11a8666814f) (w 0x5ac0b78ab50252 0x2d4057849500b2 0x21fa053c0a70746 0x2bf43c240ad80c2))))))) (q (q (q (q (q (q (w 0x29c03f80850e96 0x325c6538a70814f 0x29c01980370e96 0x1d32053c18f023e) (w 0xcfa053c0a7071e 0x1f3c62b81c30182 0x1d340c881a90ece 0xcfa05ac0a70e5a)) (q (w 0x1f3c0e18c5707f6 0x1cb41d187c7036a 0x39c3e34117814e 0x1d9c0ce819b0f9e) (w 0x29c39680b5022e 0x48c4f740a7831e 0x1cb43e781c514b6 0x32140cc81a1072a))) (q (q (w 0x29c386818f0ece 0x344c05040b58746 0x1f3c278872c81cf 0x2d43e381b70362) (w 0x84a05ac0a70e1a 0x2d43a681930356 0xd4a053c0a70e1a 0x176c05040b585f6)) (q (w 0x47e1908258822f 0xe543e383190771 0x29c24d86eb06e6 0x15441fd89e3187e) (w 0x268c5f6416b839e 0x1f1c1be825a82df 0x7445e741918fb6 0x5be0b781910327)))) (q (q (q (w 0x6463ed8d1304b5 0xe9c0d4c5f10f55 0x64438680a70357 0x5bc0c987c70632) (w 0x17cc6d6416f82d6 0xa5469487d68323 0x23644d18259050a 0x1f1c18c8a1f0902)) (q (w 0x231c0b788a90326 0x5be0b5870d014e 0xebc3eb8bc50f55 0x64e05381bd16aa) (w 0x10ec04f86351211 0xa142498603022a 0x163c26482590fae 0x1f1c18c81930ece))) (q (q (w 0x1cb40b5870d014e 0x287c1fd88c702de 0x2d740e6409f81d6 0x224c31a87d50f9a) (w 0x27c0e8855108c6 0x1f2c0b5870d09ca 0x139c1fd88c702de 0xb746c387d4813f)) (q (w 0x1f143e383af0f56 0x6f41d483a316aa 0x118c57f41938e1a 0x6ac3e241c3918e) (w 0x29c3ea841d0942 0x7443e383190f96 0x1c342c781c30aa2 0x1f34254816f02d6))))) (q (q (q (q (w 0x27e1fd809f0302 0x5ac04f81930ecd 0x1eba04fc16f0f96 0x114a0c9c7c70632) (w 0x107404f83e1118e 0x6320d5c16f0f96 0x1c43b381bd0e96 0x23ac3c241c380d6)) (q (w 0x1f540d587cd097e 0x13840e184dd07f6 0x1f2c454809f07ee 0x27e0b5870d02de) (w 0x5be27683a70f89 0x6ae1ce84ed0f89 0xb820e1ca990f55 0xc640d441c58c56))) (q (q (w 0x1f340d5816f0f8e 0x1c3404f88c7014e 0x33dc050416b82d6 0xfec46381811636) (w 0x28204fc09f02d6 0x16ec1ab416b8bc6 0x13c4277809e82df 0x6a627788a8813f)) (q (w 0x2b9433f836905b5 0x84e1638cfe8357 0xbee4fb85270c79 0x1a24183835f0425) (w 0xd7e05083538c9a 0x2a3424c851b0c69 0x98459d8b0f1322 0xe3e2e6841b0d02)))) (q (q (q (w 0x17fa229c3270141 0x4ac4a644598cc6 0x293413084588927 0x1cea24ac5cd0d02) (w 0xf260c783c9075e 0x10d426a84930a39 0x28cc2e68373149a 0x294221ac38f092a)) (q (w 0x1fac05088130792 0x10d43f887dd1336 0x338c1a98307003a 0x28cc1cc838906e6) (w 0x521e4c38f092a 0x124e1d784358ff6 0x34c224ac58b05f1 0x6dc6b6449b81b6))) (q (q (w 0xfb226ac5eb10b2 0x6b4595849710fe 0x2d541c983990b9a 0x2821c9c18f0792) (w 0xe4c51943ed8bca 0x1d3c0d787e48727 0xa6c60844978fba 0x1faa0fbc1f71682)) (q (w 0x146e3ad87ff0cae 0xf241afc68506bd 0x1fa46058dac8ac7 0x17945fe80148b1f) (w 0x19ea2c7c5630b1e 0x5414d86f508b2 0x1ff222cc5cd0bca 0x11646be875909a6)))))) (q (q (q (q (q (w 0x163c1e48ce31aca 0x1fda1afc3c906be 0x8fc0fb44598ea2 0xee43ee41f78b9a) (w 0xc0c412458f9336 0x36144a645939062 0x158c2f38015075e 0x2d7c51983730b1e)) (q (w 0x7dc2e6839319c6 0xc1c1e48d6506be 0xebc32c80148ac7 0x213c4a68d8508b2) (w 0x293431585630b26 0x9842ff858b0b1e 0x7dc5198b5f06e6 0xd4c2e6830706be))) (q (q (w 0x338c6b283930792 0xc0e195830283ef 0x118c3b0872b0701 0xc0c32a838086bf) (w 0xe4c1e4835306be 0x17fc2c58ce31aca 0xd7e2e6860308c6 0xd7c41f83030ff1)) (q (w 0xd4c2e685ff0b16 0x2d140fb868919c6 0xc0e2e689a10b9a 0x106c34082610589) (w 0x7de0fb83030b9a 0x2c3441b83af1179 0x180a162c3b3031e 0x2d94181c5cb0906)))) (q (q (q (w 0x16ec3414353840e 0xca43e98b730bee 0x18fc1428207058a 0xd4c14d829f183a) (w 0x204c45383410ffa 0x81c16282591096 0xd043fe8353050a 0xb164258813114e)) (q (w 0xb1616284f70e79 0x1f143e685dd09d9 0x17c05b43538fa6 0x68400842ab8556) (w 0x101c2bb435f91aa 0xf2640980a08703 0x22aa20dc3ad014d 0x6d44ef4459820a))) (q (q (w 0x158c5ed87f88ac7 0x34643b945638232 0x163e00e81368aef 0x542c9cc890141) (w 0x193408b45bb875e 0x45c00a45e38ce2 0x1ff40d787588bef 0x189c22b41af906e)) (q (w 0x2d4c28e44c38986 0x122c0c08a1f152a 0x122c32f85488c5f 0x1024283463d8986) (w 0x64c34045078a7e 0x1f3c27780a71586 0xfdc27281010a0e 0xf641ee8a950ab6))))) (q (q (q (q (w 0x103a0c9c1810c7a 0x293c4a3850788c6 0x18f4053855b0c7f 0x6044c6876700da) (w 0x64e0c98a1f0f9e 0x139432ac3f70ab5 0x31d232cc63d0302 0x2a542c087cb159e)) (q (w 0x118c2ad863f128e 0x241c04f87cf081e 0x196408081090ece 0x29c003806d0326) (w 0x5920c9c1810c7a 0x59632984ef0d7e 0x1f3c27883190cad 0x1f1c3eb81651312))) (q (q (w 0x1eac00183a10bfa 0x15e45ea807700f6 0xfe467b8c270ace 0xf7c54a84230f96) (w 0x101c46384d91126 0x13943a6820307c2 0x12fc06887c50ece 0x2e42df814d0196)) (q (w 0x106402781930f0a 0x1f243c186350a3a 0xe31e8181014e 0x1de235821d0f09) (w 0x12f203dc4630521 0xa4423181658032 0x1f3c05389890fae 0x9920c9c26507f6)))) (q (q (q (w 0xc5c3e5421d803a 0x8741ee8a230326 0x132c30a8553003a 0x1f243e8820d099e) (w 0x874060843102c2 0xfec3e782bf0a12 0x1f5a0b0c01d014e 0x118c0b0847902ca)) (q (w 0xfec3e780a70522 0x8fc18b4161843a 0x58466c821d07ba 0x64e053829082cb) (w 0x11b43eb85cb1931 0x5943e5823f0326 0xfec3e7816119b2 0x2e1403b4161843a))) (q (q (w 0x118c3e5870d0846 0x1f5c148898908fe 0x1f3c0538161097a 0x1de10e80c107f6) (w 0x11ec291850b0dbd 0x288c14882bf0b86 0x29c3e487d119b2 0x227c3e541618faa)) (q (w 0x8fc5428161062e 0x10c41ee87ab014e 0xac421041618ca6 0x172c340839714e2) (w 0x29c23687d71aca 0x87406083fb0f9e 0x64e18b8cd882cb 0x8741ee823f10e6)))))))) (q (q (q (q (q (q (q (w 0x1c340b287cb003a 0x7e4463801d02c2 0x1f3c10e80770f9a 0x1f3c053829107f6) (w 0x29c4c4407787f6 0x185428585bc82c3 0x29c17787cd057e 0x1f542e2862b003a)) (q (w 0x2364511823f0326 0x1f5c58c81610f96 0x1f3c1ec83dd180a 0x10fc21d88c707f6) (w 0x30403b838b0d02 0x369a03bc1f9043a 0xe9c03b40c1854a 0x1f5c060870c82c3))) (q (q (w 0x3063e5846d08de 0x1f2c386808d1a95 0x2c443eb846d08fe 0x13b466c829108c6) (w 0xfec3e788c7014e 0x1f1403b821d07ba 0x3684060416182c2 0x87403b829108c6)) (q (w 0x33641fd87cf014e 0x231c05081610f9a 0x94a03bc1f9003a 0x17643eb40c185ea) (w 0x59650188d282c3 0x4446a81b711a5 0xd601a81288327 0x285c14f8c8717f1)))) (q (q (q (w 0x1d042ea873e83f3 0x5340a78786843b 0x99618d80a084a7 0x2352177c6450141) (w 0x22d404183f994ae 0x20c44b845a87f7 0x101e3ce88368107 0xfb2210c3791965)) (q (w 0xde413744318636 0x204c3ff87eb0eb6 0x11ee0d1880088d7 0x282265cced0141) (w 0x7240ba45099af6 0xd7e1af86d28a17 0x1cba2bcc86f0141 0x21522dec769033a))) (q (q (w 0x15544da45bf803a 0x155637e86e10f0e 0x1daa30ac601138d 0x60a31ec7791602) (w 0x2b9416d463f92f2 0xfb437046598306 0x138427588948cbf 0x17602e850a89c3)) (q (w 0x51c0a4839502b1 0x17443f46678392 0x14087811b0cce 0xf745a7405d873e) (w 0x20e42ea85088237 0x204c3bb46679076 0x1a0e0b3877c8ce3 0x96418683a50f91))))) (q (q (q (q (w 0x1a961ce87f30142 0x193432484771029 0x145440483a50f92 0x4ac1e883cf0142) (w 0x14541b781828a2b 0x9ac40988b10fbe 0x2024219851c8a2b 0x7433982d105aa)) (q (w 0x9dc28a86a50306 0x9ac40988b10fbe 0xa3c1ce87f28a2b 0xa2440345158a2a) (w 0xa141468713109e 0x20442e283cf079a 0x205427b87328d4b 0x1fcc3528c430c6e))) (q (q (w 0x14566128515073a 0xf3c00a881312dd 0x1a963ef866d07a6 0x208a35fc39d0742) (w 0x177c1d387df0cda 0x68c277880a8da7 0xea43b6807d0a2a 0xb1c32487df102a)) (q (w 0x542ef87f30186 0x30e35f88070da6 0xf3c1e682890ed9 0x54061866d0752) (w 0x1982061c8070da6 0x168445f899116b6 0x7dc3d4836f06d2 0x60c33982d11012)))) (q (q (q (w 0x2d92144c0c30cda 0x192440a82d1972e 0x1afc06186190a2b 0x19861d388130512) (w 0x120c6d084a11011 0x19ce1e883cf10fe 0x36c411482f91029 0x1c4c15e82850526)) (q (w 0x1e2c04685970c6e 0x1a942b385e907aa 0x19cc39983290a2a 0x1fcc06186610fbe) (w 0x141c22f42298d7e 0x66c1f8880b0452 0x19843ef86730e66 0x8a635f87f30186))) (q (q (w 0x202411489a3090d 0xa241e883cf0bf2 0x30c1f886610fbe 0x30c1d7876c8187) (w 0x30e40786610d4a 0x8a61e883cf0bf1 0x8a2144c3a90ed9 0x8a63ef876d0cee)) (q (w 0x19b2149c8750f61 0x19b43cc42bd874e 0x203440785dd074e 0x203c2ee82930186) (w 0xf34061880d0c9e 0x75439940c387a6 0x68c0cd87131016 0x8bc2ae419f833e)))))) (q (q (q (q (q (w 0x1a6c03485a509ba 0x8be1c4838706d2 0x2044147819f04b1 0x205419582890186) (w 0x1ccc47d8780833f 0x20443d884f709de 0x67c1d487f30186 0x67e1ce87b10fe6)) (q (w 0x67e0cf86a5101d 0xa2604a83f31129 0x203a149c2bd033d 0x204414980a10baa) (w 0xebc11442938186 0x1472114c19f074e 0x2d9427b82e317c6 0x218c40342bd94d2))) (q (q (w 0xf3c1e683af057a 0x67c0618811060e 0x192440a864f101a 0x193411488090302) (w 0x13bc40a40c38526 0xa4c061880b0c92 0x30c1d587c88187 0x8a61d286a4833f)) (q (w 0x203a149c2c11701 0x30c3e4826b0452 0x30c0cf87b08187 0xfc427388948187) (w 0x6c13082b6833f 0x8a62488b8a8037 0x1daa15ec6850fcd 0x4bc39887110332)))) (q (q (q (w 0x14942918aa2825f 0x41c14341998186 0xe1e0d3865685c7 0x23a21c4c6490c7d) (w 0x115c27280d107ee 0xf3618e81830302 0x2a4a138c27104b1 0xf4613583cf9282)) (q (w 0x1d021e9c1bb1725 0x106425743d589ee 0x122c02081ea87e7 0x121e325864f0006) (w 0x740c182d51a49 0x12be44e82be85ab 0x200228ac39d1001 0xdcc1c2864f817a))) (q (q (w 0x198668780a0870b 0x2862336ca1706ae 0xe1433646739176 0x1d041d287d7197a) (w 0x19cc08487790202 0x8600283f70042 0x27e458c8d05095d 0x32f433082c109ee)) (q (w 0x1982257c22b074a 0x32f4257883b09de 0xbe2115c22b074a 0x216c6878741065a) (w 0x12be3eb84ef09e2 0x145668783d10a29 0x1d0440088610c6d 0x1de428a84f7073a))))) (q (q (q (q (w 0x1dec04a8093002a 0xc24115882109c6 0xfdc3eb802109ca 0x1022010ccbd074a) (w 0xb746d2822b8876 0x23c40087790c6e 0x13a45b28187073a 0x14563eb84f70e82)) (q (w 0xdcc336c3571a1d 0x1f5c3a080bd0142 0x1982352c7790bce 0xea42f386a509ee) (w 0x19864008cbd002a 0x1bc2352c4f71a75 0x352235fc15302aa 0xa1c45346d385da))) (q (q (w 0x156c24346d9942e 0x1b760058007109a 0xafc29686cb04e5 0x2084207846908ca) (w 0x13941f086dd1766 0x2e40c186d90142 0x34406588450f3e 0x5143ae819701a6)) (q (w 0x536061814d0ef2 0x5420c8cf90b85 0x1041d586350aa6 0x1b6405086451a1e) (w 0x13bc42d88530306 0x54c068814d1076 0x200437b80bc8083 0x28c4065804081a3)))) (q (q (q (w 0x32e16b80688083 0xe8c400414d8646 0xc8e1d4877882a7 0x147a365c1571075) (w 0x218426342398472 0x285c5ac44c79002 0x63236cc82110a6 0x2820dfc1bf0116)) (q (w 0x322402083a914de 0x6e236ec3af002a 0x17c236fc17f09ee 0x13dc41d899d036e) (w 0x1b740df871f09e2 0x1f5c1d780150dbe 0xeb407983a31002 0x2274278883a81e7))) (q (q (w 0x1b76079813d0082 0xafa0a9cd4302a5 0x13c40a9883b0dba 0x2502079c0f3027a) (w 0x19dc4388153875e 0x1b761d68041105e 0x29a41d68a430141 0x20bc33b86dd064a)) (q (w 0xe1a36ec1530082 0x41436e43878652 0xf4c0c784c68dbb 0x1d0409e8105031a) (w 0xeb43eb83a301e6 0x282263c3af002a 0x1d740d386f3805a 0x104417867702a6))))))) (q (w 0xeb43eb83a31002 0x20ea0d3c0f30e82 0x3e401689e31a0a 0xeb43eb83a301e6) (w 0x1c1d786dd0136 0x2840d384c70016 0x104417867702a6 0x137)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943730269941452245670600162125537294),(1,120408737988662),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1425454),(11,149741191130541283453327168935843458269218),(12,136905372598477),(13,326705636228948679571119993354664251891852),(14,1007731),(15,15100739608),(16,72544072554527336459812976),(19,8523413689381267292328),(20,869295894964732061),(21,136903090692231),(22,716137765653635104),(23,24181431194046605580967943),(24,1008919571598000160),(26,55616823422429918951276679),(29,36876591438807673852067872),(31,131952066560058),(32,131956093378672),(36,936862535705043083),(40,1035928528602734689),(41,864758206583922735),(42,1085494518017917042),(43,15101075601),(46,7121154867514808877195),(49,7564029863616033464461),(51,6936750478822166659216),(52,136903291977842),(54,120406120915058),(55,596754805902741702082668199969),(57,614088083290492036487918715022),(58,136904298733713),(59,12214755382),(60,72541378640769807959719966),(61,14026547232),(65,7822351843439678726283),(71,8523418195731351330930),(77,1080951331609247803),(78,95667713073176),(79,123707273224246),(80,8188248174),(81,297137347494716231541116469282),(83,12214255649),(86,86321931624589),(88,37222603098597377640277616519279640711),(90,9150449855604658192552),(94,292766964819157017),(95,136355549880497),(96,851282596369686643),(97,67),(98,846764701413171340),(101,1121511768218296434),(103,136351656632426),(104,594269254159215452690130919449),(106,1035941174060408946),(108,614090802119094960408179769374),(109,67078128787503),(115,8043618185731533291574),(116,1121520564512931954),(124,136350113128503),(125,13429720619805338624043),(127,55315034689386229911437448),(133,9150449851751064797216),(139,67078129066031),(140,1008911879848075288),(141,132506252320928),(142,508963937866866736),(143,101709188038688),(144,62870046267196970477142156),(146,67078129066063),(147,1040448076048302222),(150,1013393482733314071),(151,864778000075456545),(153,549504031027224607),(154,12281831503),(155,67077927714871),(166,1121516716020621426),(168,8523418199577964306546),(171,9150666050926625734753),(172,539798683504857145659517730962),(173,123709286916303),(176,1080963973576777782),(178,58034195383254618657792033),(179,67078330368055),(180,8264825945497660825633),(181,67078128984143),(183,1121458983740506144),(184,6936809025617322516620),(188,539798683504857145659517665418),(192,14698569842),(193,1458299),(194,837768498751094899),(195,8523413689381267292294),(197,14698143891),(200,842208868204535825),(201,67706930105748257946779681),(202,8855148809891133005857),(204,289712427268423716297037643828),(207,127008694198414),(212,126458938179703),(213,134152633868434),(214,1008911880117420065),(215,8486511185786510819361),(217,1008911879848984609),(220,136347428249630),(223,7637668203529170501777),(224,9150598470542459920441),(225,100059182383134),(226,134698295541816),(227,126456723005504),(230,106115086336030),(233,869298093518168209),(234,15100747921),(235,99517816004722),(236,136905640812658),(241,2312459644815663473045342135771150),(242,16443154546),(243,91819019944070),(244,16710975512),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(251,16174653495),(252,7600869303619786473583),(254,134155586650226),(256,134155586912370),(257,134154512908402),(259,15436726383),(260,7919788142),(262,247616118703174372530829410332),(265,9150670530336930062391),(266,1121496920247615591),(267,15101280379),(268,1117027411990839411),(269,313091682872998208164800610350533086134406),(270,131951596789784),(272,292173496492882008218435657760),(273,15101198369),(274,304557128347483404903075020831),(275,15101075613),(276,132505043869831),(277,136902956638322),(279,1121523313493368946),(284,986382886730072205),(285,869298643206906003),(286,842271545871089778),(287,1859699),(288,986400482003247251),(289,105565599522880),(291,596757225156504630926211858614),(295,134705409581170),(297,8080511661237051899962),(298,1085481322133446801),(299,134705409843314),(300,35737886392352),(301,549505682912428097),(302,35738154893360),(303,92369178402950),(305,8744693534779314937998),(306,113811735363694),(308,124258908258418),(310,302077016844076551863307288591),(311,33550089841283958229434394),(312,292187399361173012236890013718),(313,66196436751851299744768014),(318,117269494288334069109948482),(321,1085494517682487497),(323,1040451924338589843),(324,116562125512839),(325,981901281160478835),(328,6510215200),(329,16712081522),(337,8121114734),(341,72845455256526777952116872),(348,1712316),(350,1117012566570066030),(351,6510313504),(352,16712114290),(354,136904633606246),(355,132499137585207),(356,282280554095039643588122443794),(357,11289920815357093109778),(359,524934939556557586977948573835),(360,136905372786895),(361,16443416690),(362,131953677262960),(363,100617327632498),(364,124257364500594),(365,837769598330101906),(366,1080959577744744497),(367,986386186137419890),(368,66528373276728),(369,1040451924338860179),(371,36574396877382818128592928),(374,14295646322),(375,67078330409070),(379,9003060573691125588082),(380,66528373178424),(381,8043708243429959671901),(382,66528373276776),(383,5903674262249672941707),(385,132505044361392),(386,73751411801025943633633427),(388,14295916658),(389,117112149532786),(395,8523413692131724148910),(396,1116998272919207993),(397,13893034107),(398,1785979),(401,131953945608222),(402,14161174642),(403,16711630971),(412,9150670554528199868616),(413,8855446067259896234016),(414,9187564043223428407410),(415,16107872370),(416,16712081601),(417,864778000343892001),(425,69521278246026909078872118),(426,1116994424628682904),(427,16711647346),(428,134704335839346),(429,7564079388915934544008),(431,67705675727151245697269793),(432,19940712121438404135620792215157440546),(437,1013415479879106593),(440,102265051373596),(445,67077927714919),(446,12483739771),(448,15503794342),(449,120410818887794),(450,72542522888372319353561113),(451,292766415063326745),(452,554009278378598422),(455,132505849405554),(457,132502761431073),(474,6752003770922473963551),(476,35738154893344),(477,1116998268691046464),(478,35738154827808),(479,136355884990579),(481,1008926723255050264),(483,53331683303456),(484,95665699864683),(486,127003660345458),(487,1080959576268783681),(488,1080930988697591855),(489,5866771763054372855950),(490,136905304703000),(491,14794739153262386675778),(493,7674777888649368551563),(497,1117025214175772877),(498,680108418677530674),(499,954876934147530897),(500,53331615801361),(501,1035948324644380819),(502,67078128984111),(503,72542411861104866728656910),(505,914309346820218950),(508,67706930159792552986853409),(509,554659706595276793534137548833),(514,72846340929954487597588656),(515,126458870489184),(516,16712040562),(517,1121528813870252208),(519,53331682918431),(520,435805674616520401644369838214),(522,14698586266),(523,1121528262436192337),(525,10670751777),(527,37178527655730861717446670),(528,4169256927072885145629),(530,136903090856075),(533,360331405596942367),(536,932345736099323951),(537,986404329086156979),(538,113261375602806),(548,120410550681714),(549,302090920856209824533436432410),(550,481935193277063238),(551,495439944778072078),(552,549504033309073455),(553,136901680873582),(554,15168348274),(555,14698102898),(556,1008893737839968352),(560,460557220482111602338044436512),(565,475425196556367666036731019290),(570,66528171901019),(571,16711901298),(573,8855301908088200896543),(574,1067469673812541582),(579,8338914685510407348327),(580,123709018054809),(581,124259512238194),(585,113260368969846),(586,128101225775160),(587,8265006138415385100321),(588,132506252378321),(589,554659404363812869481771163681),(590,1085494517279621265),(592,409872651033993247),(593,9150666047629634240544),(595,72845455400620519376486432),(598,123709286514833),(599,1080987617841774696),(600,1121528809910419486),(602,16644931699),(604,8854874054577520951310),(606,136355616759923),(607,120407060537458),(609,1017933924792713330),(610,124259512262770),(612,508942495779119121),(613,1116994970223296622),(614,545000433682014264),(617,4243043903368260198426),(618,67707889543628763849252897),(619,87421308977176),(623,716158662482206859),(624,113809722368142),(625,127007485771918),(630,64878568759355),(636,4169432588351288385583),(637,72846082531392026856136735),(638,115462613950599),(639,127558852821199),(640,824220858578337824),(642,72544072504985543616151666),(643,114905474924575),(644,1008908579032121440),(645,7121150362266048299148),(646,9150566950844035350592),(647,544998784011821135),(648,549489738181656602),(649,508963937866612783),(650,41377089719101249905945520520779677808),(651,136904365719666),(653,7084387479604179697696),(656,864770300876505137),(660,122407429003680743806222365),(661,12953493618),(664,132502963560593),(665,436899197002965021),(666,544988886527975456),(667,4501537039220809932831),(668,9150404799259365212192),(669,64878568890427),(670,120410819117170),(672,1040455772025577647),(673,914297800673083418),(674,16711647413),(675,120410349338824),(676,134155586986098),(677,62128916733969),(678,544988886595018784),(682,38219077768522814913067967936474005559),(683,13282155690358707970088),(684,136905036890226),(685,1884387),(686,136904768422002),(687,56221470790647125033336846),(688,66528037625912),(689,1008911880117485601),(690,8121139301),(692,9150670554528602554575),(693,35969601890166022993207310),(694,864778549764112448),(697,136905372606609),(698,124257364779122),(699,8264852999535111446558),(700,1080990366084055158),(702,869296444452053127),(704,136354475909272),(705,279805582076014257052965920785),(708,4501487489178541875226),(710,62569475050789542951002254),(711,7718420535),(712,15101206673),(713,1080977168454828079),(714,123709085573234),(715,4353724365611158724633),(716,132506251927705),(717,1080987069696835665),(723,127007687368839),(724,131952066560054),(725,97311141625888),(726,64878367170607),(727,1013424829016227954),(728,9187559539074112217202),(729,127558852665510),(730,941311152100073542),(731,1085497817022742734),(732,302093037177474018723880124459),(733,1080977170937888886),(734,6862900447730471485473),(735,131956831338611),(736,74960116142554318387806238),(739,67705675718117652861157423),(740,120410684883144),(743,1121528812594897041),(745,6715263423305535111200),(753,517976083514449967),(757,981890284366291008),(758,1085494517883805879),(759,53332421107741),(760,292764765259038737),(761,292764765259030545),(763,95665699864689),(764,4501415426636164587551),(765,136354877857907),(768,126451823632439),(771,1085482420772519966),(772,8043618185731868467257),(773,1819521877275213875),(777,302092130150959810438226067482),(778,1035930181091385399),(779,1035941171979771982),(780,105561304514670),(781,1117005965272440910),(782,120407194689650),(783,1017933924591100018),(784,8080538682834816122944),(785,119856365101171),(786,15101206643),(787,124255217016946),(788,136351656632435),(790,1035943376841785487),(791,1017937225542230130),(792,67707889606679159437213727),(793,123708950945945),(794,14698496114),(795,292764215570325529),(796,136904365981810),(797,1121528812595118194),(798,614090802119094960401670209566),(799,554007629111156758),(800,292766415130451997),(801,1013430325634801778),(807,72542633231038202255761433),(808,14352107386729908715574),(810,15235342471),(811,292766415130460189),(812,102266796392571),(813,1121523863517569138),(814,614090803078059888729798336544),(815,69518621698681124779114543),(816,4868318104768868571083761429381199),(818,12483256435),(819,1080987068354445408),(822,8855283932174075445360),(823,8043618165941666365563),(824,95668115726366),(825,8523377660585321808010),(828,8486511147300852449376),(830,119860928594035),(833,9150296696378653859870),(834,14630740083),(835,1040445325658185842),(836,16711524466),(837,74960263297668294092652576),(840,127008761307302),(842,7637672709877644050571),(843,127008760782983),(844,3947959048583220944910),(845,1121495274805854322),(846,12147990642),(847,124807254859944),(848,1121520564110164082),(849,1085494517749563561),(850,1080990919330226329),(851,14351864145614343323654),(852,1103502319323422907),(853,14315123789751604543522),(854,16711041085),(855,15089887040847405711394),(858,3318037),(859,1035947773545898086),(860,14647165183078376472610),(861,67078129016879),(862,113261912383542),(863,8855423546513719083120),(864,120410416038027),(865,9150593966940214902880),(866,6789108968389117878408),(867,3186995),(868,113811735601266),(869,74962256289213461296103536),(870,918844286690459762),(871,14647165200672710262850),(872,14942313105852063088706),(873,74961665903305819195359346),(874,15052993570294320398402),(875,1040445322906624081),(876,8855364958482581815310),(877,132506655146185),(879,87421443039287),(880,1035908187906162790),(881,97311141593120),(882,8855220860884946976800),(884,12281446446),(885,14295728242),(887,67078129066091),(888,1080944184179867760),(889,5866614115071276015648),(891,8855301948774091194429),(892,702641815480746012),(893,1116972981198831736),(894,80273610948714),(895,4464575972337149952047),(896,120410617782460),(897,65893541556477990894190639),(898,9150449851754554531870),(900,414381198463688735),(901,1117006520397512823),(912,119857371635742),(914,9150593953747551846433),(916,1117019163639890030),(923,12952879134),(925,1008911880251736097),(929,1040445324047597713),(932,1080990368231538806),(943,131955220758646),(945,1035927978041565294),(946,8855365002463449587776),(952,539799889626532927418401292302),(957,116562125267079),(959,1116992773347090489),(962,819735405792378934),(963,837749804301860922),(964,7489927593560938135594),(967,927821796849270862),(968,981864992377716826),(970,4169459592354651783182),(972,67077592113207),(976,1117019165250478158),(977,8855274878243026100282),(978,126457662619766),(982,65894168840374084862853258),(983,103908211359776),(985,1008893188151312417),(986,8265069192108837552161),(987,102262031114298),(988,1085481323139809415),(989,113262180819002),(990,113809520967815),(991,508942496047554577),(992,132504574460085),(1004,67707889543628764386123809),(1011,1116992771334234222),(1015,14630740032),(1021,113257885909039),(1033,11677851755),(1038,1035941176207663182),(1041,1085434587788042295),(1048,9150512907648506642489),(1054,131956025974874),(1059,131953610055734),(1066,131956831371382),(1070,8265006138415116664865),(1072,1080969473349263407),(1074,131956832059503),(1075,63172277740117775260721295),(1076,8264852999535111446559),(1077,12013895848),(1078,39881383643388024394499488351777243169),(1079,131956831797359),(1083,9150621011627119288416),(1084,67707889606672009591906335),(1085,932357836364963985),(1086,9150422813657874776121),(1087,1671321),(1088,5903665253401217884300),(1090,53331683188767),(1092,8855473062466563088465),(1093,8855148803293056737310),(1095,16376537293),(1096,9150666051479267770566),(1097,14228791499),(1099,116562259992721),(1100,136905372532924),(1101,53332421115933),(1102,8855419025868775497821),(1103,53331615809553),(1104,65893541556477997068533816),(1105,53332488495136),(1106,14631256187),(1107,16108011631),(1108,136354878374007),(1110,8043645190835213647905),(1113,711654513233231905),(1114,1008911880251637793),(1118,8486367051903113371681),(1120,123709756276890),(1122,12952387614),(1123,12214722614),(1124,851267201528234014),(1125,105563720744993),(1126,1044962120432017577),(1127,294653608033182348305372545055),(1129,864771402066083904),(1130,1008886590141939808),(1132,127007553347786),(1133,824225809937866817),(1134,123708950970521),(1135,8043708259925788049435),(1136,4543799555339283798409370728546330),(1138,8265127720761850642528),(1139,8043618172539877081231),(1141,14698561675),(1143,1117005969500332110),(1144,9150593972441799458873),(1146,1116992773750186014),(1147,544999333096251417),(1148,1121528813870399654),(1149,1008911880251703329),(1150,279807698286494396312000520223),(1152,1116998272918937664),(1153,1117015865104982112),(1155,8080619762471717273746),(1159,132504909906065),(1160,123708950962329),(1161,1085494517078286505),(1163,62871780463815627174445190),(1165,8265069192107898028065),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,8486340029205837258813),(1171,927847083804196911),(1173,1008911880251326497),(1174,292766964282294289),(1175,16712040629),(1178,132505111175335),(1180,16107036775),(1181,8486340030308973068315),(1183,8855446075509857976462),(1184,16107552879),(1185,123152752181295),(1186,123156980162656),(1189,1121528813870391501),(1190,517946946456313882),(1191,8855419042361449373723),(1192,67706930294907139951525921),(1193,508963937799643153),(1194,797197610338566158),(1195,864778000343957537),(1196,9150593972440189042721),(1197,4058765613814977445902),(1198,72846488431799445993488416),(1199,594273485620954057571888914474),(1200,436899196600541213),(1201,1008911879848673313),(1202,62128916791313),(1203,4353683833213707083801),(1204,1116998267818156087),(1205,136352394829930),(1206,114363102060679),(1210,4353724365610353369110),(1211,134698295500903),(1213,927828394320977935),(1216,1116976274834137143),(1217,4169401060405050613791),(1218,1116994973847191595),(1220,62128917176352),(1221,932325396946477086),(1223,7600896314770914394139),(1224,132505379938511),(1230,9150666030035837517881),(1233,123709756661963),(1235,7600923336362504347663),(1236,517946396499173398),(1239,8043645209528320770112),(1240,644075223075119146),(1241,67707889606637373969006606),(1246,644071375254192175),(1247,4353683833214512390169),(1248,4464643520833666670617),(1249,4353949547791953354774),(1250,3947959051882494025745),(1252,837768498281513018),(1253,113262583472192),(1254,981872140075745370),(1255,1933493),(1256,8744306190573187645514),(1258,810742502202261534),(1259,544971293066715168),(1260,8892371099300633428145),(1264,851274898848587923),(1266,927847084542836783),(1267,65894058092313862524633114),(1269,1085495068646342832),(1272,1035927980323299356),(1275,119860592762970),(1280,8265123235304366096417),(1282,1933373),(1283,13826007151),(1284,4169459609948985540622),(1285,1035947773277429850),(1286,1116998273120706712),(1287,1933525),(1289,1117019164310954048),(1291,16107815023),(1292,127007486197902),(1294,114363102093451),(1295,1843404),(1296,126456051982442),(1299,115462613680263),(1300,123709018071197),(1301,7084401006900703273116),(1303,16711950540),(1307,981871585487577118),(1308,14094508182),(1312,6973675491067398676618),(1313,1080990366620901488),(1315,9187564043223227007144),(1317,4501275802401184669725),(1318,1999021),(1319,120410617790668),(1324,122105197422654854925770786),(1325,15101165721),(1326,132505110650929),(1327,72845455022316501409726489),(1328,14631428297),(1330,4501442453732627988506),(1331,1080966173405634672),(1332,127007687565462),(1333,62871780463815627778539664),(1335,1080983769819603056),(1336,819754099772031030),(1339,120410080518283),(1343,1085494518957400233),(1346,837769589873303595),(1347,55616491349509745386070151),(1348,16376529100),(1349,1008923428546789520),(1350,132505379938449),(1351,927841586246377526),(1352,123708951240857),(1353,67078129041473),(1354,130306826453197),(1355,75264635322574957832544428),(1357,116562327077014),(1359,8744265651027836411951),(1362,864775251229229120),(1363,1121523315976364201),(1364,1040455772629491847),(1367,1044962122311000233),(1368,3948013091778883608607),(1369,1117024664419229808),(1371,74961665912330613857763511),(1372,549505682375188535),(1373,66528239034471),(1375,105563787100214),(1376,120410281820299),(1378,4058644027621698166801),(1380,1117015865843179616),(1383,1121528814205984976),(1384,8855419053355559501905),(1388,53332488495133),(1393,1040451374650351820),(1394,1482931),(1395,70427603630808318149271692),(1396,1450157),(1397,508950193568473105),(1398,132506251927697),(1400,1121523315976560841),(1401,74961887021007882399752251),(1402,136354877857898),(1404,67707889381477186628796509),(1409,8265069173412978876431),(1410,510086307918688286936800813088),(1411,72846303964404896910131344),(1412,123159127646304),(1414,132506252337312),(1415,132505111339181),(1416,1121528813870252237),(1418,549504033309335631),(1419,8855364983771751915550),(1420,16376094877),(1422,481935193277063182),(1426,7637771781922016583734),(1427,8855364983772758269967),(1428,136905305456840),(1431,64080005226082965445083276),(1432,14094033031),(1434,481935743771074586),(1435,7383099186952775381948749146832939),(1441,127008761110663),(1443,1040448076048335047),(1445,132507057684680),(1450,16175079584),(1453,8523382166934332694682),(1457,1008905284121591904),(1458,2040012),(1459,136904230830104),(1461,14698127507),(1465,136904768413877),(1466,1008893188419747873),(1467,16712081645),(1469,16712081633),(1471,481939042305957930),(1473,1117024664487215302),(1474,936862535503716487),(1476,8855279414832968810608),(1477,114363102011527),(1478,8043694749126906568850),(1482,1035951071812313184),(1483,1121528813870244045),(1485,7121294485151041167390),(1486,6604483876370390573082),(1487,9150296712868308394014),(1490,1040455772629557383),(1491,8892199937224012447774),(1492,1008902534402867233),(1496,15100780689),(1497,127007485812883),(1498,1121530463137489065),(1500,9187347845151808798750),(1501,114912857890961),(1503,824194469963497489),(1506,508942495779250208),(1507,8855364996965891448886),(1508,14027432124),(1513,4501298320399858393117),(1519,1116991675178483832),(1522,124806650757288),(1523,98967590600871),(1527,126454441304094),(1528,8855148803289835233310),(1529,810742502202212376),(1530,98967590600810),(1532,927840490828922958),(1533,8486430115490425069607),(1537,16174915772),(1538,132505379864764),(1540,486447588594638895),(1541,15435948079),(1542,7600923335263932358715),(1544,75264524642109965081100456),(1546,481918149437243418),(1549,810742502202146832),(1550,1035926881885814886),(1551,9150620988537844391975),(1555,4058639521273291726862),(1557,131953878491194),(1558,294663884419202946561789394975),(1561,13825335343),(1563,4868293345967603203088656224075916),(1565,1040445877024596103),(1566,1121530463808970936),(1567,123705595469969),(1568,6752017273473676345373),(1571,1085494517749522601),(1573,15101034656),(1576,3984978655114472939567),(1577,1067411942136045615),(1578,132506251952273),(1583,864758206584152111),(1585,8744238626131537256495),(1589,1008919573678522415),(1592,126457662529583),(1593,1121528812259319953),(1596,7600923311625707454496),(1598,113813212414094),(1600,1085466478256726161),(1601,4464621008333423632416),(1604,131955220668463),(1607,3948040130970779901981),(1610,1116992773615968284),(1612,75264524664630714949877934),(1614,981886983952621703),(1615,7563885732483294199953),(1618,3947895998188370518033),(1620,8080601732130087682126),(1622,132505379897520),(1623,1085494517749383337),(1625,508942496047685664),(1626,8855301933380123099169),(1627,569500175105554534359414202398),(1628,864793390956265536),(1630,131956026073200),(1631,126454038650904),(1632,74960116241692341310070841),(1634,103915124400186),(1635,1117019162029252638),(1636,1080962878159519856),(1637,7600923335265207566369),(1642,864793391291850816),(1643,1121528813870252205),(1644,126456051982451),(1651,113262180917326),(1653,1117012566570098778),(1654,136351925100664),(1655,102265185591326),(1656,7600896314764337471503),(1659,102266796204086),(1660,1080966172666880043),(1661,126451824091242),(1663,1116994974384054330),(1664,126456320352314),(1670,981886983549706264),(1671,1117024661198004336),(1675,981883686357368922),(1676,711654513232846881),(1677,869293696008462448),(1679,869295894763380881),(1683,126456320450662),(1684,8892371094902654230704),(1685,1117019163908300858),(1687,124806851911818),(1688,8265069192108703334433),(1690,1116971880411979792),(1691,936862535235281035),(1693,1117024664487215311),(1694,1117024656970113136),(1695,1080990362393010288),(1699,981897980947685454),(1700,9150593983438795243670),(1701,127007821783182),(1704,74961665912330613857640519),(1711,545000433883291704),(1714,16174653597),(1716,136347495817295),(1718,981886983012835344),(1721,8855148809893817745441),(1722,67706967192906584519057504),(1725,123157785567328),(1728,126458467835994),(1730,981871590654828571),(1732,2312459644815663563120083932143647),(1734,136353267253359),(1735,4464621008332886638617),(1736,8080619720685040295950),(1740,1581102),(1743,986404880519848090),(1744,1040451924406165709),(1745,136903225106577),(1747,1121528813870227632),(1748,1302574),(1750,1531950),(1754,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa079c4ed105d 0xe14625403f8136 0x1fb204dc03f0ef2 0x104417809b09da) (w 0x54e2778d0e8137 0x2e243f641a7860e 0x1544220817501e6 0x37c020800714b6)) (q (w 0x26e0d3809b0e82 0x26c079c3a11281 0x2f41b98c4a834f 0x1de43a081a71002) (w 0x26c50b88dd007e 0xc2c26c82028137 0x1f5c16b855102b6 0x118c36c41a78136))) (q (q (w 0x2ec438f80710aa2 0x10441781a71042 0x2f20d3c03f0ef2 0xeac372430b86e6) (w 0xe163a0885b066e 0x63c1c286ad177d 0x1c7c0e888010396 0x19fa1c2c1a7039e)) (q (w 0x216c68781c5838a 0xca405e83730d5a 0x1d0440083850fae 0x1de40d381cb03a2) (w 0x105c01741a7807e 0x1aac42d824b0d4e 0xddc4108c8912be 0x67c1758333066e)))) (q (q (q (w 0xb7404c86e5125a 0x2e400383ab002a 0xe7c40088450f3e 0x1c7c3a0803f0fda) (w 0x15e2017c0c30016 0x1a140178d3f0756 0x2ec41d28041034e 0x214c287885a805f)) (q (w 0x72c46e88210a06 0x69c020882f005e 0x1d0461f8cb4805f 0xfc3bc802f0336) (w 0x1f5a017c39f1002 0x28204cc02f0136 0x270c3f6409b9272 0x64438f41cb8c9a))) (q (q (w 0x200419481cb039e 0x4b404c874103a2 0x69c01787d709e2 0x229a017c03f0ef2) (w 0x8fc0508a171a76 0x10434284ef1a7a 0x6461ce8a6e8133 0x6440a980f30141)) (q (w 0x2cdc5bf4153873e 0x19b430c4191883a 0x2f41d383731282 0x32f440087d701a2) (w 0xcbc1648bd281a3 0x292c1dc82490666 0xc1c1d287ed0dee 0x20044298cbd01a2))))) (q (q (q (q (w 0x13c43a08d7302a6 0xbc3ae88450172 0x264020803f0ef2 0x20846c48852805f) (w 0xc1c020882f0d0e 0x542b3803f0ef2 0xe941d581570fda 0x266017883b000e)) (q (w 0x16c428b857b0ab9 0x3d416b8347063e 0xc9406540998132 0xb5c19281070da6) (w 0x74a04cc099005e 0x10040cc40b9872a 0xb8417c82bf05d2 0xd8a065c40f0622))) (q (q (w 0x8f417887ed14de 0x100410181990576 0xb8417c82910c56 0xc94422800b000e) (w 0x20ec04c8d0f10b6 0x346020882f005e 0x3d601782bf1075 0x7240bc844310fd)) (q (w 0xe543408741073a 0x2274068899d065a 0xfc020800b01ea 0x216c3eb802f1076) (w 0x18406240d18132 0x1d0443f81a10e3e 0x1de40cb875d033a 0x63c017883b007e)))) (q (q (q (w 0x2e411d40f581a2 0x1d0438f875d01ea 0x6740d081971002 0xfc3bc80d10346) (w 0x193a068c02f1076 0x1d741ab8373072a 0x34407ac3d50bde 0x10441780990fae)) (q (w 0xbc41d803f0ef2 0x346061820c805f 0xf5a0a9c0c30d9d 0x30c36841998186) (w 0x72606186d4834f 0x14a20e8c0c30d4d 0x30c13e41d38186 0x83652185788187))) (q (q (w 0xafa11dc6bf08ad 0x3b405e811302c6 0x33220b1c1a30652 0x5414c829d098a) (w 0x10f459380b10ab6 0x112428c871f04e6 0xf841fb83e910ca 0x21fc51384e51042)) (q (w 0x1d740b187410202 0x20040bf84570296 0x1f5c036883b073a 0x8ec1918181074a) (w 0x285c1c480a08163 0x216c4c08d0f0846 0x13bc50f87d70c6a 0x115c35f84f1021a)))))) (q (q (q (q (q (w 0x3ac058839d1002 0x139432a862e8493 0x60405882490476 0x8361d3820c8163) (w 0x8ee0588cbd074a 0xc943788091079d 0x92668784e314d2 0x832125c2890029)) (q (w 0xe940588cbd0042 0x28428a8d0e8043 0xe940588cbd1282 0x1bc2010c23b0042) (w 0xe9c010420d8122 0x2c41ce86608043 0xe941d380211042 0x2c618386148043))) (q (q (w 0x21a211dc3a704a9 0x2c02e425582fe 0x84e183821280bb 0x5a212ac2550aed) (w 0x193435d41698a7e 0xa26223887884fb 0x155214ecb091365 0x5fc4af42c98162)) (q (w 0x13dc27886ca85bb 0xbae23f870e85c3 0xbc645a84fb0685 0xcec1cf88610779) (w 0x225c0ad868106e6 0x232c50e847d1322 0xe7c21485190966 0x11c0a48015075a)))) (q (q (q (w 0x17ec05043238d82 0xc8e1d58322868f 0x11f44e7821b0d01 0x5241d385190966) (w 0x2864191804d0742 0x147c04880050852 0x2474050404d8852 0xd8e2ea875a8437)) (q (w 0x2821c2cc0b0411 0x55419184c30cca 0x54605855b0d82 0x3364261404d809a) (w 0x5542ad804d074f 0x11c50c83230d82 0x52026c4290d82 0xcc1ad43239816))) (q (q (w 0xf3e25484a086b7 0x144a1e3c463078d 0x191c05043d58ad6 0xfa6638861887af) (w 0x66c41d8c3f0e81 0x1de40ca8cb50346 0x193404d41959002 0xca407681ca8137)) (q (w 0x26e04d884c8337 0x26c3528a171525 0x1d04533823f0c9a 0x1834532409b8336) (w 0x182c16581390a4a 0x1ad436381d10332 0x134406e86b10d66 0x44c20180130176))))) (q (q (q (q (w 0xc4c174819d022a 0x3b44df88f705f2 0x2ee0e886aa8027 0x44429f83af1751) (w 0x44e1d1867081bb 0x4444b1819d01ba 0x37629f80dd1026 0x4563c785d90de1)) (q (w 0x1c72089c3a10225 0xe8440981130342 0x4e62f38da88227 0x11ec3bc41998f1e) (w 0x1f740d187688337 0x17c1cc817c8397 0xb2e06d878e83a3 0x20ba174c46d1b21))) (q (q (w 0x2702189c8170bb2 0xe5c3e044038586 0x108e30b80a0882f 0x36d2214c2b1195d) (w 0x4ec3ee444994b2 0xa5c45a447b8fee 0x6743be42978532 0x3740b342998e8a)) (q (w 0x11f41ce8cee88fb 0xe7c053819d0532 0x11f606e80a08533 0x2da14cc3a30531) (w 0xa9c6d18b8b04be 0x1ecc1a78bb900be 0x1804050425f831e 0x75c0ec8202898b)))) (q (q (q (w 0x8c42d984c483af 0x275415680b715ce 0x16344c5832503ae 0x4dc5b2848500c2) (w 0xc9c2de825f1a3e 0x63c3d98d19073a 0x37429f839f014e 0x75e1d18299033a)) (q (w 0x275432d858b0a25 0x2c5c09b8779050a 0x29c5cd83cb00de 0xc9c0eb80dd073e) (w 0x14fc68c88c5073a 0xa640ce8bb9031e 0x23241e5406f8746 0xecc5dc806f055a))) (q (q (w 0xe8c29f87b31a32 0x1be0ce818f0532 0x67602f84e9165d 0x1bc0ebc1fb0722) (w 0xa641d187b31a32 0x29a037c53f031e 0xf2a118c39f0bc6 0x1cba12fc2ad069e)) (q (w 0xe8400a839d0462 0xd5a14cc3410e82 0x1bc68c8299071a 0x2fcc1ca825e8533) (w 0x34643d9818f0532 0x63c0eb853f00de 0x75e68c853f0f66 0x97e1cf83551a3d))))))) (q (q (q (q (q (q (w 0x1bc1e1839d1a19 0x27405042998a7e 0x29c0eb87450c92 0xe840378299073e) (w 0x27613e873e80df 0x1ce2037c3a300dd 0x6e405041d7803e 0x1c740d2875a8533)) (q (w 0xd560c180a0834b 0xe341e582f3128a 0x97e564825f16c6 0xbce1e58d1f1ae9) (w 0xd2c1e0819d16c5 0xe840c7825f05e6 0x35ec361419d80de 0xd3c4a2839f073a))) (q (q (w 0xe84037818f0052 0x1aea014cbb1033a 0x5456488391af6 0x20ec2ed858f06ae) (w 0x2d8c1c680150566 0x2ec41ce82a7055a 0x29c03783a10052 0xc740504029873e)) (q (w 0xa402b825480df 0x89c3d940298746 0xa61d180291166 0x2e4014419d89e2) (w 0x37c0e8800e8173 0x744091815883a3 0x5661ca83cb0692 0x19fa02fc05f02e1)))) (q (q (q (w 0xe7c5f284c3077e 0xf2c1a483510172 0x17c014818f072a 0x63c1ca83cb0052) (w 0x63c0ac802880bf 0x5202fc05f0172 0xe7402f4159849a 0x5c60808a8680bf)) (q (w 0x2ae36280ab0189 0x2ac0fa805902f9 0x2ae1a480e502e2 0xe7c05385e30985) (w 0x2f7a062cbe51392 0x19bc118869b02ce 0x2400785db018a 0x2ac4e48d1b001a))) (q (q (w 0xe7c0538029073a 0x5415380b9031e 0x17e1ca805f0542 0x282055c3a10ce1) (w 0x13dc0dc80b999de 0xe741cf80a70156 0x2b2428440c58052 0x542ed84f703a3)) (q (w 0x67441d80290742 0x176c1b880a0844f 0xe8427b8015192a 0xe7c11381970eba) (w 0xe74062805f0052 0x17c159853080bf 0x1384271405f8052 0x3940fd8066818b))))) (q (q (q (q (w 0x67402f8b75071a 0x22033c18f0052 0xd6080857d006a 0xa407b805d06bd) (w 0x1760ce805f16ea 0xf2a0cbc39d1939 0x4a61a68129046e 0x3c032c06510fd)) (q (w 0x65c02e835f0252 0x63c0bb817d0086 0x67402f8b750052 0x17c5ba839500ce) (w 0x5141af400f833a 0x142a02ecb750292 0xe4401a805d0472 0x17c5ba8029031e))) (q (q (w 0x4a60078067033a 0x5f402e80650069 0x63c007812902ee 0x67402f8b750052) (w 0x6845b1400f80ce 0xabc1548ba71836 0x24006835e806b 0x1960b380a680bb)) (q (w 0xe4c1e5834d00b9 0xe7c053818f072a 0x37c033803516ea 0x17c5ba8029001e) (w 0x13dc0144035833a 0x14242ed8d9880bb 0x29c3928649073a 0xd441d805f073e)))) (q (q (q (w 0xd5201ac05d033a 0xb6c02e87250c92 0x3c1ce811301be 0xd41cf80a700ce) (w 0xa40ce805f16ea 0x34ac050400f8746 0x6e426a86188053 0x3c48d85e7014e)) (q (w 0x115c00e8618806b 0x246c0dc85e7006a 0x6241d484f1014e 0x21404984f7075a) (w 0xebc00a817f001e 0x17633e84e4806b 0x1ff438d81b7106d 0x19e07c861880bf))) (q (q (w 0x29c049c0b10141 0x1962089c01518e2 0xebc0898129800e 0xd43de83a9075a) (w 0x741e641138212 0x5400789e4832f 0x29c27b80f9075e 0x44c0cb87bd075a)) (q (w 0x154201ac109006a 0x6340a085630c4a 0x1c8a089c00f031e 0xc6417c88050362) (w 0x161c00f84ef0b16 0x44c04280230366 0xd400780a70c9a 0x1c08483f700ba)))))) (q (q (q (q (q (w 0x13bc0334113875a 0x30cc1d680a7001e 0x6243de83af002a 0x238441340678212) (w 0x258c00789e7036a 0x6243de80670232 0x12a401a800f0256 0x4241fb84e50302)) (q (w 0x144c25740678226 0x15442c5886108c6 0x540d9858716aa 0xeb41d780850046) (w 0x3c0c78067031a 0x65c1fb80350212 0x31c410440238212 0x6cc3128a2880cf))) (q (q (w 0x9f44b14113801e 0x16442a84197803a 0x7413e81a4833b 0x65c00f819d0226) (w 0xeb40538035001e 0x44e0c783af002a 0x158c0a087d90141 0x6340ce8035001e)) (q (w 0xea41d680a70162 0x42404287bd18e2 0x8c0c783af002a 0x35b40d885ea832f) (w 0x68401187488343 0x129421c86350752 0x16bc5aa801f081a 0xd40d981130212)))) (q (q (q (w 0x44e0cb818f001e 0x8c08980b10835 0x65c0d985510752 0x8e007818f006a) (w 0x23ec45a835b10fd 0x3c0c786350446 0x256201ac06d0046 0x179c01a84f70546)) (q (w 0x2243da8087002a 0x1cec43f8061015e 0x22d447d8033031e 0xd60118223001e) (w 0x5f2089c8bd106d 0x39407f8171016a 0x40415582b10012 0x63c01980b709ee))) (q (q (w 0x22d439d887f00c2 0x2d6007802309e2 0x24ac28485ad0395 0xadc46681130c8e) (w 0x141d2817904c2 0x1ed400a85e7004a 0x2bc04380b70112 0x22d439d8061031e)) (q (w 0x3960e587e4804b 0x44c07fc3cd0141 0x940538649137a 0xd431180b5017e) (w 0xa1427b89590202 0x21c00a85e7016e 0xcc05780890f6a 0x1cec43f8061031e))))) (q (q (q (q (w 0x8c278800f116a 0xce5d8812e804b 0x21e47d803592ae 0x96011800f004a) (w 0x2d647d8bb112ad 0x13c4011800f0069 0x2fe45280a0816f 0x23ec43f843f0cf5)) (q (w 0x8c05b800f004a 0x29c32482fc82e3 0x83c2c2831f0b16 0x23ec27b89590202) (w 0x95c01180b7001e 0x44c1fb84e506b2 0x57c0ba81231576 0x8641cc86350012))) (q (q (w 0x63c0b8862b0602 0x40439d8007000a 0x110444984f712b2 0x13ac546819510fe) (w 0x9405b88b511f6 0x1cec1c5800f0046 0x2f240078023016e 0x2dc47d802510fe)) (q (w 0x1cea003c00f0046 0xfe2004c00f16d6 0x1cec003800914ee 0x109c43f4023801e) (w 0x23ec003800907f2 0x13c4004c023001e 0x8e004800f0066 0x24011800f06d5)))) (q (q (q (w 0x29c26984c28013 0x188412981ed0df2 0x4ac0a78141075a 0x62c003800f0a3a) (w 0x1be426980a68047 0x5041d6862104a6 0x1c007812b029e 0x230401181810316)) (q (w 0xb2c00a4023831e 0x135c32683af037e 0x130c05380110232 0x7b41d681b7036a) (w 0x1c00788d511a6 0x4600480230316 0x29c48d864d01b5 0x3f41d6845709be))) (q (q (w 0xebc00a804d001e 0x163c06e8c6a804b 0x1341d780150232 0x941d680a708ae) (w 0x24011800f0022 0x1fc0b288d48023 0x158c0d680fd031a 0x62c003800f0022)) (q (w 0x460048023031e 0x960a0816511c9 0x62c0118011029e 0x26003800f0012) (w 0x29c008c6df0141 0x22c69885e7075a 0x158c0d683af002a 0x3c24d4033801e)))))))) (q (q (q (q (q (q (q (w 0x10ec25a8626816f 0x1d0c44b845d0ab6 0x13ac1ef84f7016e 0xeb40538a390dbe) (w 0x6b41d780150066 0x34c007856301fa 0x42019c00902ba 0x5469880118bce)) (q (w 0x29c0078563075e 0x6b401983ad037e 0xce007856301fa 0x17946658743035d) (w 0x6b41d780150bce 0x2de007856301fa 0x30da091c89708b9 0xf7c22282631046))) (q (q (w 0x28201cc0af0072 0x10fc204814f81f2 0xe601c840d07be 0x125c05b813709d6) (w 0x13c1d680a7075e 0xcc03f818d0086 0x3c2b180fd035a 0x253401c40b7831e)) (q (w 0x540918d310bce 0x4ac1d680a7075e 0x1fc0c68043009e 0x158c07e81ad0066) (w 0x1fe43ab8379031e 0x13ac0078497016e 0x53a019c00f0ac6 0x25141d680a709d2)))) (q (q (q (w 0x2d9407c4039875e 0x29c249804f87ba 0x5a42b6407f875a 0x2de00780fd139a) (w 0x3f4027847d0231 0xe41d680a7001e 0x13e1f680148073 0xf4c1d786e10162)) (q (w 0xe4091c4df0e86 0x29c003807f0116 0x48a01cc033075a 0x22c1d680a7000e) (w 0x225c02483e680ff 0x48e004807f016e 0x2bc05982370079 0x57609f82ce807b))) (q (q (w 0x2de0c780fd016e 0x11142e5886d12c5 0x32427283e107e6 0x234c3fa818902ea) (w 0x4640b4803d01ba 0x1c007818f115a 0xe409180b709be 0xcc03083d90012)) (q (w 0x37609e8880807b 0xdcc4a6869b029d 0x63c0ba817d0256 0x1c3c383ad014e) (w 0x1bf463184448233 0x1e443c3878f085e 0x24003818f01ba 0x5403084df0246))))) (q (q (q (q (w 0x19343fd414f875e 0x2dc0a7803c82bf 0xf601980090072 0x63c3c380dd10b9) (w 0xebc0af8014829f 0x59609183ad014e 0x1ac0c6816d0d01 0xebc00a828f0d32)) (q (w 0x1bc408a811917ea 0x1e3c0fa81f303e2 0x1c007818f11a6 0x31c034411589be) (w 0x37419281750b02 0x59408a813d00d3 0xf4546843f029e 0x1c007818f00c2))) (q (q (w 0xe409180b709be 0xc9201ec0330012 0xebc51c801502be 0x31e1d680a707be) (w 0x1e44469887f02d1 0x24003800f018e 0xe405b84df0246 0xf601e80330012)) (q (w 0x235401c807f018d 0xcc01e800709be 0x18409b8068816f 0x206409e85e7016e) (w 0x1c26f807f11aa 0xebc00a83ad014e 0x1a60c78033007a 0x1a407e815d08b1)))) (q (q (q (w 0xcc0c78039007a 0xf609f86948073 0x246c1d780110029 0x3c0d983ad014e) (w 0x180c43040118072 0x26f422e4069850a 0x110446c805f00d2 0x64c06e843d0886)) (q (w 0x541d680a710fe 0x3f400883af007a 0x63c01980390366 0x164a008c007001e) (w 0x6e42a8811b02b6 0x5fc0c783dd09de 0x541d680a70022 0x460088a1f075e))) (q (q (w 0x2ec4008800f1195 0xcc278812e8067 0xa2a019c00f0022 0xe61ee84411102) (w 0x361cc83970019 0x280201ec44d1255 0xf843da80090b6a 0x17e008800f0066)) (q (w 0x24aa034c5d908e9 0x44007803300be 0xe4069828a80bf 0x17640cd883a8073) (w 0x21dc1db811c80ff 0x44c0ab82e10ac2 0x23ec27b8959000e 0x95c44840b7801e)))))) (q (q (q (q (q (w 0x59c05380b70cf6 0x118c0c784e50072 0x13dc4ac84f50e76 0x10fc27588b5151a) (w 0xe600788fb10fe 0x2401c810300c9 0x13dc4ac805f0f6a 0x3c008803311f6)) (q (w 0x1ed445a8a8d00fe 0x4401988fb09d6 0x240458a4039801e 0x1fe44f384a9156e) (w 0x20043b5800908f6 0x22d43da8039151a 0xcc47d84f709ea 0x280201cc00f0022))) (q (q (w 0xe41f087b5007a 0x44019800908c6 0x13ac47d4039801e 0xcc01c8011001e) (w 0x23ec5dd88b48067 0xe60198011001e 0x123c09786330685 0x4400780330072)) (q (w 0xe627888b48067 0x5201ec00f025e 0x191c027405f811a 0x13c400789590226) (w 0x27840bc407f8022 0x2bc0598037052e 0x1241fc807f011a 0x1840048007031e)))) (q (q (q (w 0xf427a84eb07be 0x3c278873b0066 0x3c01e80b50022 0x3c043403d8022) (w 0x5aa059c01100ff 0x3c4ac81130c8e 0x3c008803d0f6a 0x23ea01ec0b309e2)) (q (w 0x3c00884ef09ee 0xeac032403d807a 0x11142e28c09002a 0x24ac21785df083a) (w 0x25643da8a010016 0x13c427b8bb301ca 0x13d41ef806102ea 0x44004800f031e))) (q (q (w 0x37c01e84eb0066 0x232c008800f0072 0x3201cc011001e 0x482006c0af006e) (w 0x63c4a8817d11ce 0x2401988b50e76 0x1c01c83f900b2 0x4427888b50e76)) (q (w 0x31444954037801e 0x16407284450b8a 0x1ed400a88b50e76 0xcc1fd804b0102) (w 0x13d41ef80091402 0x1c01c83f909d6 0x3c00884f1116a 0xfe402c8037001a))))) (q (q (q (q (w 0xe4278873b116a 0x44003800f031e 0x3c00880870066 0x7c0ce81a08013) (w 0x24007818f0046 0x7422b400d80fe 0x343ec85630282 0x36004800f00fe)) (q (w 0x62c22b861d0049 0x2418e8007001e 0x342788009003a 0x36278800c8023) (w 0x3407286751255 0x2600780090022 0x240a3838b12a1 0x2202006c00f0e76))) (q (q (w 0x63c00683f90286 0x1cec47d8009000e 0x1cec45a80ad001e 0xd2003c00f11f6) (w 0x3600780070222 0x1c00684f1003d 0x197a003c0090752 0x130c33740098c02)) (q (w 0x1a82006c1ed003a 0x3e432681f503e2 0x66405081ed0f0a 0x22007c3ad001a) (w 0x7b4006800f030e 0xea41d687850f0e 0xee2004c3af002a 0x1c18783ed06ba)))) (q (q (q (w 0x1824050400d840a 0x5041d483ad001a 0x2140dd8109031a 0xebc00a85e50012) (w 0x5041d483ad01ce 0x2140dd8109031a 0xebc00a85e50012 0x342f5804e801b)) (q (w 0x5041d783a30752 0x2140dd8109031a 0x1ef421a400d8012 0xebc0048109010a) (w 0x741e686b6801f 0x5041d4800d001e 0x2140dd8109031a 0x156c074400d8012))) (q (q (w 0xeb466c88a9001f 0x16243ea40118752 0x13943e687cb0952 0x1a3400883f7005a) (w 0x1ef41d68007001a 0x4240c681410256 0x3600480850376 0x19344c482930fd9)) (q (w 0x1f843e2800719fe 0xfdc02e80fe8023 0x4a402740238212 0x42404287bd0022) (w 0x4401183ad0fd2 0x6340a087bd1866 0xeb404281bb0212 0x2400687e5002a))))))) (q (q (q (q (q (q (w 0xf7a004c3af0752 0x2a343028413193e 0x5403380d4801b 0x4608283d30116) (w 0x4141e9808b0b75 0x5d2011c325003a 0x324011800d014a 0xf4c09e81bb096e)) (q (w 0x5ca011c009020a 0x340308c8105ea 0xac4523400d9536 0x3524546840b0b9e) (w 0x9606f80e101c6 0x30405282f70c09 0x3426c817702ea 0x6ec01280d710ce))) (q (q (w 0x4f41e983a9075a 0x1364544400d820a 0x327c54d402587ba 0x114c6a44025804a) (w 0x322401280df01c6 0xea40088023001a 0x4f40dd83af002a 0x2408283d30116)) (q (w 0x1f8401687ca8023 0x1f9401687ce8047 0xeb400380231312 0x4141e9808b0752) (w 0x2b3a011c0110012 0x18a454684f31696 0x9619284b719b2 0xfc012800d0c59)))) (q (q (q (w 0xf4c04580110046 0x261d68009020a 0x137c07e81bb05fd 0x2c0c14e40098012) (w 0x30ec1fa87ac801b 0x13dc0674005800a 0x302c6cc4011873e 0x13dc15188568047)) (q (w 0x36c40f40238046 0xe7c1d08015062e 0x13ac11f801d0022 0xce1ce87ea804b) (w 0xde00883a1009d 0x212a011c0250045 0xe742614025806e 0x8c1cf8025063a))) (q (q (w 0x1f46c840258ab6 0x7dc2958bf4806f 0x28201cc39f0faa 0x3dc0f640118022) (w 0xe66238038807b 0x94011887f0906 0x4600880f3140e 0x441e680f70cb1)) (q (w 0xe740128023073e 0x8e1ce88a48023 0x2362012c9650e39 0x8fc14884630456) (w 0x1c5b284e9062e 0x28201fc3a1073e 0xe74193404f8046 0x288460580a100b3))))) (q (q (q (q (w 0xe8400a839f007e 0xe8400a87fb007f 0x19340a8405980b2 0x17401b877680bb) (w 0x130c0c0885308da 0x1643268a21058e 0xe7c3ea839d0fd6 0x5401f8c33103e)) (q (w 0x1c4c440378742 0xca02cc03f103e 0x1761cf87d5058e 0x28402e805910a5) (w 0xfc61980370046 0x32a01bc3a1002a 0x3b400989bf0586 0x210c3cd83a30eee))) (q (q (w 0x1f5419680cf000e 0x1cfc01b8857073e 0x10dc06840138022 0xbe415f84cf0802) (w 0x210c196840f11ee 0xdc0678857000e 0xe7c3ea87770026 0x4e1d180110e7e)) (q (w 0x69c37385570141 0x1f540768736807f 0x166008873f073e 0xa4202ec32d0c7d) (w 0x87c17c803f0802 0x543158a4d17ea 0x16402e832d0742 0x1cfc01b8857019e)))) (q (q (q (w 0x1c1cf87d50022 0x14ac297852d1086 0x33c1968d5f0026 0x4439f803710ae) (w 0x1c15f839f0faa 0x4c4d480328027 0xdc42b832d00b2 0xe7c3ea80110e7e)) (q (w 0x42c52e82f88023 0x118c3298011000e 0x1c01d88530522 0x193400e80110ffe) (w 0x741bd4013860e 0xde34281368067 0x32a01fc69d05f5 0xa1420540598aca))) (q (q (w 0xdcc280406588c6 0x1fe54787d280cf 0x20642885dd10ad 0x9e2042c5dd0fa9) (w 0x1f4a045c1e103be 0x282052c7d70bae 0xd8c3ae40ad9856 0x20fc44d8760815f)) (q (w 0x5fc39d86451066 0x3252059c6850142 0x1cec1d589031136 0xeac3e640b582fe) (w 0x20e205ac213016a 0x18c4000875b1136 0x542b3817f0e76 0x69c22483bc8003)))))) (q (q (q (q (q (w 0xde45e982e50a5e 0x228415f85350a5a 0x1fdc41987cd0eaa 0x441488270fc6) (w 0x2d400a807d0116 0x1cec223868d0426 0x22e05f80b302fe 0x215c4c286131561)) (q (w 0x2ce00a87f10276 0x191431488330756 0x2d634280a10d0a 0x29c414f83c7195d) (w 0xeac481869d1aca 0x2de10980b50116 0x118c4e483e10d45 0x2c7434e8d65184e))) (q (q (w 0x1c72060c7eb083a 0x118c2378caf0562 0x168446683e10856 0x20e434e8d6517ea) (w 0x5fc1d880c11b12 0x84c05a808b0ace 0x2fc05b801500fa 0x25542ff40b7800e)) (q (w 0x29fc03e855318a6 0x345c00a824d0b42 0x1a746b283ab105a 0x2dc05f87e319d6) (w 0x1fc2045c08b016a 0xeac31440b588ea 0x13b434286450166 0x273c51540b3816a)))) (q (q (q (w 0x2c1c2e58bb1121e 0x139c02a854f143e 0x33fc05acb550756 0x243a05bc08b0166) (w 0x13c450f81db054a 0x5fc1d5809f16aa 0x362405a80ce817f 0x84c05b80bf002a)) (q (w 0x28404580b30ace 0x1a1417740b3914a 0x2dc05a8cea816f 0x284059808b1066) (w 0xcac009408b914a 0x111c58486bd0167 0x111c6b489cb0bbe 0x22a05bc08b026a))) (q (q (w 0x1edc04540bf826a 0x146c2cc873e8183 0x363435e89690806 0x22c2ef8693088e) (w 0x2fe05b80bf0182 0x2fc0c78c5505e1 0x1baa05bc17f016e 0x168448984050f5e)) (q (w 0x25a401f8bf503f2 0x2c244e586bd0896 0x542ef868f0512 0x22c2f380b71b6a) (w 0xfe060813b088e 0x16841b986eb13d5 0x1cfc5fa81f9017a 0x19043ad85990d3a))))) (q (q (q (q (w 0x1af44b487bb03ee 0x111c6da803f1396 0x22c2f380150bbe 0x22c4fb8007016e) (w 0xbbc3f8403f888e 0xfc23a88248117 0x2fe1088690816f 0x34dc03080a902f1)) (q (w 0xfc45718d2900e6 0x1a1404540618922 0x34a41b985aa80e7 0x329469a849100c2) (w 0x20fc42b889b0ec2 0x5411f817f0c8a 0x29fc03984ed0776 0x1ce11f80b7017e))) (q (q (w 0xfc469480a914d5 0x22e246819f0d22 0x2dc05f8073161a 0x1a143f3817f047e) (w 0x2de6198db480e7 0x2fc40940c180e6 0x245a05fc23f0fd6 0x9bc231837300c2)) (q (w 0xfc409d817f0522 0x204c3ff846b002a 0xfc42a08015128a 0x2fc09d8ba514fe) (w 0x1860608073047e 0x2c3411f83ab0115 0x1860bf80c100c2 0xd9c12882210175)))) (q (q (q (w 0xc4407880ef04b2 0x19fc20b83be8117 0xdcc606823f0db6 0x1f8446f87cb129a) (w 0x20fa05dc03f02fe 0x273c5f340bf881e 0x34a42d081f70bea 0x276434884ff118e)) (q (w 0x1cc03080bb047e 0x359434e8be480c3 0x4606826c80e7 0x237c3f087f500c2) (w 0xfc00a8d4702fe 0xc623180308003 0x1a74018842917f1 0x2d418380011aca))) (q (q (w 0x543fa8ca50e2a 0x1843f0881f0756 0x23bc0504001807e 0xfc6a380010177) (w 0x30632087528003 0x7e45fc807b195d 0x204c40c80c10d3a 0x287a03dc1f7103e)) (q (w 0x2d542a780c1894e 0x1f2c418882500f6 0x1f840008c331b6a 0x6030803f0fea) (w 0x1be203dc5a11199 0x22446a8af915b2 0x2b8c1ed845f160e 0x99c50740c787e2))))))))) (q (q (q (q (q (q (q (q (w 0x120c4c882b90d9a 0x32e0f386908193 0x31c583808900e6 0x32457183db08be) (w 0x298434383ab016a 0x234a05ac3f100f6 0xf6c22f8b070112 0x1ec05a80c915c6)) (q (w 0xeac1f8868714c2 0x4030817f00f7 0x117c13f8d28818f 0xfc453089130192) (w 0x34614f8cae8193 0x31c064c0c90761 0x6030817f0002 0x2ada030c3ab0791))) (q (q (w 0xf641ee8419079e 0x31e1f88ae311b2 0x12a45348b310079 0x160420c83170942) (w 0x23641ed845f07ba 0xf61f8817f15c6 0x20b42a088130545 0x205c41983f1047e)) (q (w 0x5fc03d803f0002 0x1ee01f8001102e 0x8fc069c49509fd 0xcac675803f102e) (w 0x1ec3e687f71066 0x5fc06440d58002 0x403d803f102e 0x1fb2000c00701aa)))) (q (q (q (w 0xfe3f087f100d2 0x5406d89891a79 0xeac2fb407b8756 0x1ee03d88210c36) (w 0x20fc41d86450249 0x153203dc07b1032 0x403d40c988da 0x4943f6407b8d0a)) (q (w 0x216a06ac6290fc2 0x1f5a06bc629024a 0x1a4000809b8136 0x376000868501ae) (w 0x208406fc8310075 0x1a1403d862901ba 0x176427640dd8002 0x35406e88191076))) (q (q (w 0x1ec31486850002 0x35418980a081ab 0x1a14000807b0c52 0x356000803e80f7) (w 0xdd44a983ff0145 0x2b143df825906ee 0x1e9c391829508e2 0x31043b040a38bb2)) (q (w 0x159c42d80a31762 0x38606d8db481bb 0x37634280dd0c8a 0x11d4071c5db1b69) (w 0x35406e8821104a 0x26c06ac07b0002 0x35406b80690002 0x1cd2034c0010d0a))))) (q (q (q (q (w 0x20943e5840309e2 0x354314803f00d2 0x20ca01fc07b0002 0x401f831305de) (w 0x73c625403f8d0a 0x20fc4b2872280d3 0x411f8d3a80f7 0x38c276403f807e)) (q (w 0xfe003803e8137 0x1ffa06ac06b0189 0x1fdc06bc4ed0baa 0xfc1dd88010fba) (w 0x36246da403f8002 0xfc06ec56710a6 0x1924687882f0fda 0x4410800110b6))) (q (q (w 0x38c50b84ec81c7 0x38e000882f0fda 0x1f843f880c90fc9 0x20944c4883e81cf) (w 0x3c66c4883881df 0x159c06483ab002a 0x32607380ef060e 0xafc0f78523034d)) (q (w 0x2f142398479066a 0xdd41d580150a9a 0x1e3440d850106ee 0x39c07780c91032) (w 0x11b420789028193 0x32606488ef1206 0x20cc4138ad10a99 0x260a064c0c901cf)))) (q (q (q (w 0xeac00a8cf1083e 0x5fc3f2846d01c2 0x176427685d90192 0x26c3f040e18192) (w 0x26e07380c901c2 0x38c06488a50249 0x37a070c001007e 0x32407088191a8e)) (q (w 0x401f80e30136 0x964278887c8137 0x3261d58015051e 0x1d6a06fc09b01c6) (w 0xde4231873f0912 0x32cc42b82e7066e 0x546c4828f178a 0x26c07185670756))) (q (q (w 0x37e06f8307007e 0x1c54070cca50029 0xdcc60680690756 0x37c3f0881f0a02) (w 0x285c050809b01c6 0x5206fc8a50002 0x1f8c41683ab11fa 0x285c07180df102e)) (q (w 0x19043b040df8002 0x39e0ea8bb10632 0x1dfa051c8ef0146 0x1d341bc83b903aa) (w 0x28c324809f0e1a 0x23bc67f841d15d6 0x37c05080cf19d6 0x38c04d8a17114a)))))) (q (q (q (q (q (w 0x31a04dc0010ace 0x28e3f6883b0a0e 0xf6c38780890f0d 0x1534231847f08be) (w 0x1f941f886870756 0x5c5e240df8fe2 0x544c2828f002f 0x14041bb83750756)) (q (w 0x1e9c42483070ace 0x26c05180df0d26 0x38e0bf8001007e 0x2e34022817b0ead) (w 0x2864339837306f2 0x78c26d806b077a 0x15342e38839112e 0x31c00a8463051e))) (q (q (w 0x38c1f886870756 0x159c0bf80a301be 0x26c183803f0002 0x1ac0f18014808b) (w 0x1fb4429819f0756 0x1c8a051c3070ace 0x1d8403483ab01c2 0x215c280837306f2)) (q (w 0x546c7801e818f 0x32406383ab09e2 0xfc00080450146 0x2243c840458136) (w 0x11fc1ed845f0e2e 0x2362044c54d08c6 0x209c273815b0f12 0xeac00a824d0112)))) (q (q (q (w 0x1a1c5c18553105a 0x1f8c419882f07e2 0x40bf8693008a 0x11604d831b007e) (w 0x236c18d806110a5 0x11404d831b0002 0x19cc005810e808b 0x23400284e3018a)) (q (w 0x1ec32485d2800b 0x2fa005c9031a1e 0x1401e84630a9a 0x1c2c0bf89030016) (w 0x28141dc400b99d6 0xc640ad88d90876 0x2c27884e7143e 0x11404d800119fe))) (q (q (w 0x2c00080ac8017 0x2541244061914a 0x1402c893f01d6 0x20ec42d817f07e2) (w 0x26741e880150fae 0x11404d803f0002 0x13b202cc8a50016 0x13b2044c8570baa)) (q (w 0x1c62046c32b108e 0xec00a80050992 0x5fc1f8808d178a 0x26c00080590112) (w 0x184452800b008a 0x16604a820c8077 0xbc1e88015033e 0x2c04d803f0002))))) (q (q (q (q (w 0xec030813b114a 0x1a429082588137 0x17541dc80af06e6 0x22404684ed0c82) (w 0x4030803b0136 0x2a4a01dc00b008a 0x2c01d88a5107a 0x36243ff400b8002)) (q (w 0x1fdc2b383070dd2 0x24044d7403b8fba 0xfc3fa85d90076 0xee000800b1002) (w 0x67c22f85070ff1 0xfc43ff81e300d6 0xfc37483070ace 0xec00587dd0fee))) (q (q (w 0xec48080d68077 0x2c3fb87dd1002 0x1fb2000c0070002 0x36c3fa400b822e) (w 0xfe0b087ca8077 0x209442b807d12b5 0x12cc00040459866 0x18436d83de80c3)) (q (w 0x8fc00084bd149e 0x147456085c880c3 0x12f42a340698292 0x128a044c23f0db6) (w 0x285a046c0610546 0x1c000808d0112 0x26e4e580a0811b 0xb8c37d40a38776)))) (q (q (q (w 0x4026823f174a 0x79a05fc01d0fce 0x2e94026869105c6 0x1dc19580d2818f) (w 0xa8c05f40c98c8a 0x8fc06340bf811a 0x2d6c2cf824681af 0x147425d899107be)) (q (w 0x2aa437d40df828a 0x13411f84bd01be 0x204c1618bd30ec2 0x743f888570fb6) (w 0x404680bf01ae 0x406b80c881bf 0x34ec11f808d01be 0xa8a06bc08d047e))) (q (q (w 0x37e3ff86e90bc2 0x38643f84631b41 0x34c1438aa50631 0x234c1dd8805009a) (w 0x37c05f88131552 0x4046804d047e 0x23606b87ff100a 0x1f429e8d5104e5)) (q (w 0x6041d585ed002a 0x2346c68825017f 0x5fc4ac84a30002 0x31c6978a6881a7) (w 0xa0a06bc04d0302 0x35c00040df8f12 0x34e04680d301c7 0x33b4077c2130141))))))) (q (q (q (q (q (q (w 0x128c6c680d30fb6 0x1d1207cc17f12b2 0x3860b1840f01c2 0x1ce1d8891300e5) (w 0x1b5a070c0e10fb5 0x12fc37d840f00da 0x3e40708761009a 0x5fc4ac883f01a6)) (q (w 0x2036c001011a 0x1f84069c08d017e 0x33c46da40e18f76 0x1f840bf81811b22) (w 0x3843f6846d0f76 0x404687e10fca 0x23434980be81c3 0xeac0ac40f98002))) (q (q (w 0x207c4c78c0d06ca 0x1a34070817f01f2 0x2fc654851c81f3 0x6042d3869301f2) (w 0x28205fc08d0002 0x2dc06980f999ce 0x10448340bf817e 0x5fc03e8d9108da)) (q (w 0x3034659882081a7 0x122a069ca1701a6 0x12fc47581eb03da 0x169c06980fd8302) (w 0x41d580150302 0x34e05f80e1011a 0x5fc581824d0f29 0x20e407fc83b1b6a)))) (q (q (q (w 0x2fc50b80d30207 0x282069c00701c2 0x33432c40e18f76 0x33fc0708183079a) (w 0x1d6a066c08d01a6 0x177c19580e18cae 0x3f41fb80728213 0x30341dc40738986)) (q (w 0xaec1f2410f8656 0x44655c8183079a 0x5fc039810f0212 0x334001832b0c92) (w 0x1b4000808d01a6 0x1924195811080e7 0x1b404680010006 0x1ce0398a1701a6))) (q (q (w 0x392066ccff0141 0x1ca069c17f0a76 0x2340714073800e 0x1bbc41d40e380e6) (w 0x43e10980028213 0x19fc2e681e51981 0x192400141118d02 0x79457282028227)) (q (w 0x604489838f17ca 0x301208ac4c307e2 0x4661b9867f05a6 0xe0c0f2888f07bd) (w 0x444587886b1982 0x4541d8411181a2 0x25b208ac00102fe 0x2ecc20781ed08c6))))) (q (q (q (q (w 0x38c08a80728237 0x46c22b4115811a 0x130c0c08a690237 0x38c039811d809a) (w 0x4543338001011a 0x23403680e30226 0x251406941158002 0x5fc49588b50476)) (q (w 0x68c33a81090346 0x44c08a80e51256 0x234036807301c6 0x3642036c17f0002) (w 0x23405f87650302 0x1ffc2f087f90002 0x1ba40bf89a70fea 0x404680d700da))) (q (q (w 0x2404121809a80e7 0x2fe03680730137 0x2343fc8073023a 0x32e2046c06d0002) (w 0x1ce03680731202 0x204c2ea823b0335 0x2fc04688b500e6 0x5fc03687ff0ff2)) (q (w 0x261403e879480db 0x22442d83ab002a 0x216a039c6450c36 0x1cc0504089822e) (w 0x28c05b801d0002 0x283418f4073803a 0x29041cd810705be 0x273c34084f1120e)))) (q (q (q (w 0x169c4758a9501fa 0x1b40c08457149e 0x1ce0bf800100e6 0x2022c0450fe1) (w 0x236039823f018e 0x404680d700e5 0x18a4030875e80e7 0xe02030c073003a)) (q (w 0x23665683df04f6 0x1a044ae8b0f17bd 0xf642e58111139e 0x14f424c80d1011a) (w 0x184039806d0762 0x1c8a046c17f0002 0x18d420c8aeb01ce 0x23bc67f81131a1e))) (q (q (w 0x4030807300da 0xdf40504061811a 0x23450b80730147 0x186039809b00c2) (w 0x34ec03684bd143d 0x18d2039c061047e 0x1b4039808d9346 0x2002000c00100c2)) (q (w 0x2030c7ff0dde 0x17ec3d24001800e 0x822036c01d0002 0x340415140738bf6) (w 0x13b204dc0010fe2 0x42fd88330102 0x546058618816f 0x7400085fb0756)))))) (q (q (q (q (q (w 0x2fc1a987d4817f 0x2a4a05fc0010bf6 0x1e5c04540c7803a 0x7405985dd1082) (w 0xdd4161832b0bf6 0x360409d894d06ee 0x42fd80b7018e 0x13b2045c09b017e)) (q (w 0x17ec0458827080e 0x282045c09b0002 0x7400085fb0102 0x1ce00080728167) (w 0xb22042c0850fa5 0x117c25484c1012a 0x10544c88d9f0a3a 0xc8c026801d0256))) (q (q (w 0x100c43f873e812b 0x16e41b340b7810a 0x25341b9867f0c56 0x21405b80950586) (w 0x17ec03983230756 0x2cc25e801d0002 0x1b6036809b0116 0x16fa039c001068d)) (q (w 0x1b600085fb00da 0x32fc103848d14bd 0x81c24683e314b6 0x1b400085fb00e6) (w 0x229c039406d8166 0x1b600e800100da 0x1b40008cd5068d 0x1b60368001038e)))) (q (q (q (w 0x20aa014c0010051 0x1ce09d883307ae 0xa2045c1cf0959 0x115a039c00100e6) (w 0x1b403980958256 0x4340284073914a 0x1cc03680948137 0x256452802880e7)) (q (w 0x2614022856f16fd 0x214441280db15ea 0x15a2022c0151066 0x114059c55b08aa) (w 0x1f41ea40458756 0x209442d8089051e 0x216c428846d1b6a 0x2bcc65940b7904a))) (q (q (w 0xa3c2c187231762 0x209442d88510112 0x22605b883f1b6a 0xc2442d877b00f5) (w 0x1ee29f815709fa 0x1c8c1bc81cf0ec1 0x165465283bd0aa2 0xeac00a828f10ae)) (q (w 0x20cc044807b107e 0x4394804510b6 0x20aa022c09500da 0x191c3d08af51b12) (w 0xeac00a83070142 0x439480b300f7 0x403d408980da 0x1ca40368095008a))))) (q (q (q (q (w 0x150c5c2407b8002 0x12a42a684631112 0x146323805109fa 0x1c6c1de81cf15e5) (w 0x2bd42ca8ca50aa2 0x20dc1d58015051e 0x191c559882b00a2 0x22403680010142)) (q (w 0x1ec0398095008a 0x11645280010e52 0x156c57a8b9d0915 0x1461d580150142) (w 0x7ac16987b90671 0x7aa03dc2690402 0xa2044c26911d6 0x1cc036800100a2))) (q (q (w 0xa60008729008a 0x156c0c0810d0111 0x13941f0827280a3 0x5403e805100e7) (w 0x1f841f581810756 0x26c03940518636 0x2bb448340738302 0xa3438e80731af6)) (q (w 0x5fc6768ce7044a 0x6041d580150cea 0x339a039c31b07d6 0x5418d807300fa) (w 0x11401480510756 0x1522028c00100da 0xb54693855b12ee 0xa4000805119da)))) (q (q (q (w 0x20fa014c04500da 0x130a028c85b05d2 0x402280290ab6 0xeac191402980da) (w 0xa40598206808b 0x712039c00100da 0x29419583b906e6 0x204349804500e6)) (q (w 0x130a022c0010052 0xa42ad83230756 0xa603680450002 0xa450981c71971) (w 0x9da014c0070002 0x2f9c14d801512f6 0x172c142822d125e 0x7fc0bf8b651b4e))) (q (q (w 0xad2022c02911f2 0x335c205893504f6 0x11611f804480db 0x291c1528b731821) (w 0x167466b840b0852 0x8fc02280738ae6 0xe0436640458052 0x102c588806d046a)) (q (w 0x1b62ce855d19ae 0x2a2c33d840d1695 0x11401482c100da 0x76408f866a80db) (w 0x102c2148285148e 0xa4022859d19ae 0xa4036857300da 0x1b609b8076808b)))))))) (q (q (q (q (q (w 0x2ac2040c5230a21 0x214c20e84a10c22 0x3ea044c8210fda 0xcbc1b086b90dda) (w 0x9d412c82450666 0x20ec0eb8467051e 0x1f943c988351032 0x22456840959606)) (q (w 0x26e06182be8113 0x1abc0e484ab0101 0xccc19783bd06ee 0x1e3446f8735178a) (w 0x11e4147881b0fc2 0x2060bf846d08e6 0x2b4404080890141 0x5404a8029064e))) (q (q (w 0x159c329817f0756 0x1b401484f7008a 0x32040c029064e 0x5fc1d58015110a) (w 0x1b6193806c801b 0x360148081001a 0x372040c7a30fc1 0x32ca044c821060e)) (q (w 0xeac1ab801506e6 0x2b440408089012b 0x20640788826816f 0x2fe18385670fca) (w 0x14cc3a78cc506ad 0x22441740c38fc6 0x2fc05b80c3012a 0xb045da83ab002a)))) (q (q (q (w 0xdcc05e87348113 0x3d4236835709ee 0x2d9a05bcbc715a2 0x1f3c1ab8373017a) (w 0x2fc05b8290817f 0xa4022800d0112 0x11601987e8801b 0x183c0a986ed0321)) (q (w 0x107438485f90a46 0xc9c3258cfb1082 0x119423480a10bd2 0xc9c2114089864e) (w 0x10741da40b78052 0x2dc04484ed19f6 0x1fa2022c029008a 0xa4a044c32706f6))) (q (q (w 0x116014800d008a 0x20ac014832706f5 0xa41498045001a 0x192c0058db4808b) (w 0x34fa05fc3270fd2 0x36d406d80c39312 0x185c27640c7864e 0xa400680bf018e)) (q (w 0xdec41540bf808a 0xa40068327017e 0xa3c1ea800a817f 0x36d43f6817f19e2) (w 0x2e19387e90102 0x12e42b88d891095 0x5406d807d07de 0x2c18383270756))))) (q (q (q (q (w 0x2c04a88208017 0x2fc0228029001a 0x45c14783d48017 0x205c4178db500fa) (w 0xa4193882b15a2 0x2e00680450016 0xa2019c033106d 0x20e401980ff0526)) (q (w 0x2e006800b0fca 0xa4019c3270ec5 0xa4007800b001a 0x9ca005c00b001a) (w 0x291a006c3e109ba 0xcf41608689176a 0x36006857e808b 0xeac00a807d047e))) (q (q (w 0x206014800b0b3a 0x2045b280311621 0x2ba415b40318052 0x16c0ee8ae68103) (w 0x2d0c04086f100d2 0x166c23680410756 0x8fc55384f708c6 0xa40bf85a31652)) (q (w 0x10c20882dc8083 0x1a428f81dd008e 0x5fc67c86f1084e 0x545a1808109f2) (w 0xa45948aa70756 0x1046c8800b0982 0x1f427b858b0b46 0x8fc00583ab002a)))) (q (q (q (w 0x6a020c0290062 0x1744340839903ba 0x11b46648b2900c6 0x15fa00dc4630b36) (w 0x13cc00d8d9109ba 0x8fc553804116e6 0xeac00a84f700fa 0xc4014800b02fe)) (q (w 0x1a042e88bf88037 0x208459480670a8a 0x6c279823f154e 0xa200dc0290062) (w 0x2c00d804188ee 0x10e04480288037 0xc7a023c3731131 0x1b841a2810d0416))) (q (q (w 0x35940348185183a 0x24ec60a405b882e 0x192c0bf804700b6 0xeac00a8cfb049a) (w 0xc9c1f580a109e6 0x2c00d80290086 0xc9c050801b0186 0x10400d80b70052)) (w 0x1b8016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,120408737988662),(2,571994192244858543602694078609),(3,33),(4,123155973906577),(5,4543799555341866698371755464196127),(6,574474002033413862501585772558),(7,1121522763536187506),(8,12952879201),(9,4464630038075485388855),(10,1425454),(11,10323081993487243416266850616440034647508175306784),(12,136905372598477),(13,37222562533781193573615816906885038111),(14,1007731),(15,15100739608),(16,131953945624688),(17,14631313531),(18,648580475862655008),(19,8523413689381267292328),(20,136352328269855),(21,136903090692231),(22,716137765653635104),(23,1080944732324888602),(24,2687554254552537569476487783629736567145496607),(25,9187514478888448057454),(26,1013415479879073825),(27,119854485848119),(28,8892371089404088696938),(29,7600923316574919065647),(30,337598493987748801148380700523248606470175),(31,1080977172481302582),(34,1121528813870047346),(36,936862535705043083),(38,14698537099),(39,119859720405102),(40,5030631860632397765816288293806094),(41,864758206583922735),(42,1085494518017917042),(43,15101075601),(44,8855369496720516964464),(46,4538444042562338758678),(47,113809185431598),(48,1080969471873433664),(50,1121528813869211697),(54,1121498574011392110),(55,14630699118),(57,1121528813870399633),(58,136904298733713),(59,12214755382),(60,72541378640769807959719966),(61,337600155644457797560260334780218801733746),(63,1035941176207597622),(65,7822351843439678726283),(66,126456051916854),(67,105563720712225),(68,9187514478883951722554),(69,123709286490257),(70,123709756661874),(71,8523418195731351330930),(73,1035930177064779831),(76,1080964525748797552),(77,14315123814493770547232),(78,5608359700787852861464),(79,123707273224246),(80,8188248174),(81,102266796163182),(82,1080990366620835894),(83,12214255649),(85,106113476190238),(86,1080966173338550330),(87,131951865225244),(88,126456320417847),(89,9150670554528602513522),(90,40047679149443460331073470872878465089),(92,837756400029253662),(93,9150512902146922233934),(94,292766964819157017),(96,72846082603429824383352864),(98,127007485796494),(100,69823804943411338101547073),(101,8523413689378851078278),(102,9150422830154374823994),(103,136351656632426),(104,1085494517749375145),(106,127007485796367),(107,1040451924338860146),(108,614090802119094960408179769374),(109,67078128787503),(111,4888632705347529723532616846295082),(112,5755861568295969161248),(116,1121520564512931954),(119,9150670530332903456823),(121,16107708527),(124,927843785739452494),(126,120407060430962),(129,4868332964280432466043615241003039),(133,9150449851751064797216),(135,74962293133141122025971826),(137,986388382073413746),(140,132504573853757),(141,38386063027549779448983552044778651679),(147,1040448076048302222),(150,1013393482733314071),(153,549504031027224607),(155,67077927714871),(156,10671218767),(166,1121516716020621426),(179,67078330368055),(183,1121458983740506144),(192,14698569842),(193,1458299),(195,8523413689381267292294),(207,127008694198414),(212,126458938179703),(213,134152633868434),(220,136347428249630),(224,9150598470542459920441),(225,100059182383134),(227,126456723005504),(230,106115086336030),(232,9150593972991823822944),(233,14942313110800872046621),(234,15100747921),(241,2312459644815663473045342135771150),(244,16710975512),(245,98416089710726),(246,124804368777350),(251,16174653495),(254,134155586650226),(257,134154512908402),(260,7919788142),(265,1117025211222253623),(266,1121496920247615591),(267,15101280379),(269,1080950780175761438),(270,131951596789784),(276,132505043869831),(279,1121523313493368946),(286,842271545871089778),(287,1859699),(288,986400482003247251),(289,105565599522880),(293,116562125185070),(295,134705409581170),(300,35737886392352),(301,549505682912428097),(302,35738154893360),(306,113811735363694),(312,292187399361173012236890013718),(328,6510215200),(329,16712081522),(332,1116959785179602974),(348,1712316),(350,1117012566570066030),(352,16712114290),(354,136904633606246),(355,132499137585207),(360,136905372786895),(361,16443416690),(363,100617327632498),(364,124257364500594),(365,837769598330101906),(372,66196436765379142869442574),(373,6862837375895211745338),(374,14295646322),(379,9003060573691125588082),(385,132505044361392),(386,73751411801025943633633427),(388,14295916658),(389,851216067392167961),(395,8523413692131724148910),(396,1116998272919207993),(397,13893034107),(398,1785979),(402,14161174642),(403,16711630971),(413,8855446067259896234016),(415,16107872370),(416,16712081601),(425,69521278246026909078872118),(426,11946344558),(427,16711647346),(428,134704335839346),(446,12483739771),(449,120410818887794),(450,126451756982319),(451,292766415063326745),(452,554009278378598422),(467,8486520207831186456695),(476,35738154893344),(478,35738154827808),(483,114905475309600),(486,127003660345458),(493,7674777888649368551563),(498,680108418677530674),(500,8486430120990936580143),(503,72542411861104866728656910),(516,16712040562),(519,53331682918431),(525,10670751777),(528,4169256927072885145629),(530,136903090856075),(532,1085494517749325969),(536,932345736099323951),(537,986404329086156979),(551,495439944778072078),(552,549504033309073455),(553,136901680873582),(554,15168348274),(555,14698102898),(560,460557220482111602338044436512),(571,16711901298),(579,8338914685510407348327),(581,124259512238194),(590,1085494517279621265),(600,1121528809910419486),(609,1017933924792713330),(613,1116994970223296622),(614,545000433682014264),(630,64878568759355),(639,127558852821199),(642,72544072504985543616151666),(646,9150566950844035350592),(651,136904365719666),(656,864770300876505137),(661,12953493618),(667,4501537039220809932831),(668,9150404799259365212192),(676,134155586986098),(677,62128916733969),(678,544988886595018784),(684,136905036890226),(685,1884387),(686,136904768422002),(687,56221470790647125033336846),(698,124257364779122),(704,136354475909272),(711,7718420535),(714,123709085573234),(715,4353724365611158724633),(716,132506251927705),(724,131952066560054),(729,127558852665510),(731,1085497817022742734),(736,74960116142554318387806238),(739,67705675718117652861157423),(743,1121528812594897041),(745,6715263423305535111200),(760,292764765259038737),(761,292764765259030545),(771,1085482420772519966),(783,1017933924591100018),(788,136351656632435),(795,292764215570325529),(796,136904365981810),(797,1121528812595118194),(798,614090802119094960401670209566),(801,1013430325634801778),(808,14352107386729908715574),(811,292766415130460189),(812,102266796392571),(814,614090803078059888729798336544),(818,12483256435),(824,95668115726366),(828,8486511147300852449376),(833,9150296696378653859870),(836,16711524466),(837,74960263297668294092652576),(840,127008761307302),(843,127008760782983),(844,3947959048583220944910),(846,12147990642),(847,124807254859944),(850,1080990919330226329),(852,1103502319323422907),(861,67078129016879),(868,113811735601266),(880,1035908187906162790),(881,97311141593120),(884,12281446446),(885,14295728242),(888,1080944184179867760),(889,5866614115071276015648),(895,4464575972337149952047),(896,120410617782460),(897,65893541556477990894190639),(898,9150449851754554531870),(912,119857371635742),(916,1117019163639890030),(945,1035927978041565294),(946,8855365002463449587776),(952,539799889626532927418401292302),(963,837749804301860922),(972,67077592113207),(1015,14630740032),(1021,113257885909039),(1033,11677851755),(1038,1035941176207663182),(1041,1085434587788042295),(1048,9150512907648506642489),(1066,131956831371382),(1079,131956831797359),(1085,932357836364963985),(1087,1671321),(1093,8855148803293056737310),(1099,116562259992721),(1103,53331615809553),(1105,53332488495136),(1106,14631256187),(1107,16108011631),(1108,136354878374007),(1123,12214722614),(1127,294653608033182348305372545055),(1129,864771402066083904),(1132,127007553347786),(1143,1117005969500332110),(1144,9150593972441799458873),(1146,1116992773750186014),(1149,1008911880251703329),(1152,1116998272918937664),(1153,1117015865104982112),(1155,8080619762471717273746),(1160,123708950962329),(1163,62871780463815627174445190),(1166,131951999442974),(1167,1035941174596984862),(1168,113260301770782),(1169,8486340029205837258813),(1171,927847083804196911),(1175,16712040629),(1178,132505111175335),(1184,16107552879),(1185,123152752181295),(1186,123156980162656),(1189,1121528813870391501),(1191,8855419042361449373723),(1197,4058765613814977445902),(1200,436899196600541213),(1203,4353683833213707083801),(1204,1116998267818156087),(1205,136352394829930),(1206,114363102060679),(1210,4353724365610353369110),(1213,927828394320977935),(1218,1116994973847191595),(1220,62128917176352),(1221,932325396946477086),(1224,132505379938511),(1233,123709756661963),(1235,7600923336362504347663),(1236,517946396499173398),(1240,644075223075119146),(1248,4464643520833666670617),(1250,3947959051882494025745),(1256,8744306190573187645514),(1258,810742502202261534),(1259,544971293066715168),(1272,1035927980323299356),(1283,13826007151),(1284,4169459609948985540622),(1285,1035947773277429850),(1291,16107815023),(1295,1843404),(1303,16711950540),(1307,981871585487577118),(1312,6973675491067398676618),(1315,9187564043223227007144),(1319,120410617790668),(1324,122105197422654854925770786),(1328,14631428297),(1332,127007687565462),(1333,62871780463815627778539664),(1346,837769589873303595),(1348,16376529100),(1352,123708951240857),(1353,67078129041473),(1354,130306826453197),(1355,75264635322574957832544428),(1357,116562327077014),(1359,8744265651027836411951),(1362,864775251229229120),(1367,1044962122311000233),(1375,105563787100214),(1380,1117015865843179616),(1393,1040451374650351820),(1397,508950193568473105),(1400,1121523315976560841),(1410,510086307918688286936800813088),(1411,72846303964404896910131344),(1414,132506252337312),(1420,16376094877),(1422,481935193277063182),(1426,7637771781922016583734),(1432,14094033031),(1434,481935743771074586),(1443,1040448076048335047),(1450,16175079584),(1458,2040012),(1467,16712081645),(1469,16712081633),(1482,1035951071812313184),(1483,1121528813870244045),(1487,9150296712868308394014),(1496,15100780689),(1506,508942495779250208),(1507,8855364996965891448886),(1527,126454441304094),(1528,8855148803289835233310),(1530,98967590600810),(1533,8486430115490425069607),(1537,16174915772),(1538,132505379864764),(1541,15435948079),(1550,1035926881885814886),(1551,9150620988537844391975),(1555,4058639521273291726862),(1557,131953878491194),(1558,294663884419202946561789394975),(1561,13825335343),(1565,1040445877024596103),(1566,1121530463808970936),(1583,864758206584152111),(1592,126457662529583),(1593,1121528812259319953),(1596,7600923311625707454496),(1598,113813212414094),(1601,4464621008333423632416),(1604,131955220668463),(1607,3948040130970779901981),(1610,1116992773615968284),(1612,75264524664630714949877934),(1618,3947895998188370518033),(1622,132505379897520),(1625,508942496047685664),(1627,569500175105554534359414202398),(1635,1117019162029252638),(1643,1121528813870252205),(1644,126456051982451),(1653,1117012566570098778),(1655,102265185591326),(1659,102266796204086),(1661,126451824091242),(1663,1116994974384054330),(1664,126456320352314),(1671,1117024661198004336),(1683,126456320450662),(1684,8892371094902654230704),(1693,1117024664487215311),(1695,1080990362393010288),(1700,9150593983438795243670),(1701,127007821783182),(1714,16174653597),(1725,123157785567328),(1730,981871590654828571),(1732,2312459644815663563120083932143647),(1736,8080619720685040295950),(1740,1581102),(1748,1302574),(1750,1531950),(1754,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6c3f280310205 0x6c01483270cf2 0x6e005802908ee 0xa2018c23f00e5) (w 0xe9c050404180da 0x10600d80408087 0x2a023c64d08a5 0x16e014804108ee)) (q (w 0x1c8a031c39f0579 0x33ac20e8aeb00ae 0x33c32488ef1a1e 0x15e1cf804f0426) (w 0x1f54033cd891b31 0x15c3e687cb0f8a 0x15e2b3839f00c6 0x18e1cf86290411))) (q (q (w 0x1c8a034c39f0145 0x146420c864315d6 0x44c4778d0f0302 0x18c1cf80690426) (w 0x15c031800300ae 0x2a5a02bc4ef073e 0xb0407483570d12 0x2c744b54063873e)) (q (w 0x33ac1d0801500fa 0x343c564846d073e 0x15c1cf821311de 0x19a039c04f00c6) (w 0x1f343e780110ace 0x1cc1cf87c50f96 0x1dc01b806780ae 0x343a01bc39f00ce)))) (q (q (q (w 0x2b245048cff058e 0xe8400a807d01b6 0xf841e68057073e 0x163c01b818109ca) (w 0x3ac1e680bb01d6 0x142033c58f073e 0x44c67f82c70302 0xe8400a813300fa)) (q (w 0xdc2c78057073e 0x19d40088d7a80a3 0x3dc07e890680e7 0x5fc0c083cd0202) (w 0x1fc41c4832d0e5e 0x163c02b805100e6 0x3e2028c067006e 0x1461cf805111de))) (q (q (w 0x11dc01b4047808e 0x1da023c04700a2 0x11c0018047073e 0x32a01bc39f006e) (w 0x13a4093404783da 0xe7c2c7807680a3 0x118c1d0803c80af 0xf61cf853f0522)) (q (w 0x1ac3ea81e31b31 0x13b401e8ac9033e 0xdc2b380030f9a 0x19e1cf87c500ae) (w 0x103c32884790135 0x2e5c3e784ed0fae 0xc5b284ef0f9a 0x1f443e280670ca6))))) (q (q (q (q (w 0x15c01b8567073e 0x29a4026811a80cf 0x2340e880818302 0x15c01b839f0986) (w 0x33aa027c04f012b 0x261201ec39f007a 0x236420c85c30742 0xf45648a1f0902)) (q (w 0x84c69d8553019e 0x19c1cf804f0c92 0x33401b80950046 0xde1cf80950046) (w 0xde01b805700c5 0x11a01ec3a11025 0x42027c0f70202 0x15e1d080371026))) (q (q (w 0x272033c39f118d 0x215c16189c11522 0x1a4c34789450fd6 0xdc0338813002a) (w 0x123401c406780ae 0x204c0338941128a 0x281c1d08057006e 0x3cc01b4039806e)) (q (w 0xde00380390682 0x1d8a008c0111071 0x1cc01b88a7073e 0x156c1cf80428073) (w 0x10e0398037114e 0x18e428b832505b5 0xe7c29583531152 0xe400880370ab6)))) (q (q (q (w 0xdc45380930086 0xdc049403980e6 0x15e1a088a88087 0x441d088130142) (w 0x1cc01c8037073e 0x542f280428073 0x1f1401b87e90742 0x8a01cc039073e)) (q (w 0x156c01c801d0986 0x1a2011c39f006e 0x229c011839f0352 0x15c0344023806e) (w 0xdc1d080151816 0x33bc011c023073e 0x193403140378746 0xe601180b10372))) (q (q (w 0xe4050803d0021 0x8c1cf81cd006e 0xe64c4876e8023 0x14201ec0230531) (w 0xf141ab404389e6 0x18e193809280af 0x545f8897b0abd 0x9ac1d84067923a)) (q (w 0x1ce140801480d3 0x52049c26b10dd 0x25c00a40918122 0x25e1358916812b) (w 0x5204dc26b1281 0x9ac535409d90f6 0x2de1358b068163 0x5205dc26b030d)))))) (q (q (q (q (q (w 0x9ac1ed40bf955e 0x31e13583168187 0x9a065c26b1931 0x9ac338402784d6) (w 0x16602c8014819b 0x52068c0d10029 0x9ac0334005800a 0x154402b8682802b)) (q (w 0x4401b81370b2a 0xf201bc3a30046 0x15201ec39f06fa 0x8c00a405789ce) (w 0x1d41d18d99006e 0xf41a0803d0022 0x4401180aa8023 0xe7c01181cd0746))) (q (q (w 0x5663c88008023 0x1da2011c0110ff2 0x36a43b540379b52 0x19e32b8746807b) (w 0x1d639f83870eb5 0x2152055c665026d 0xcea069c6650c9a 0x18206ec05100be)) (q (w 0x38e332864d0022 0x440008da91239 0x872000c0ab01a6 0x14404a891d0b2e) (w 0x285c578864d0d4a 0x30ac1618001047e 0x606980e30156 0x256429828f0215)))) (q (q (q (w 0x4055c09b0141 0x3a2000c64d0cca 0xda069c001060e 0x4405683270052) (w 0xd5c185872e806f 0x33fc6d4876909ee 0x1f740008307006e 0xa3c34540378022)) (q (w 0x443ee87ed006e 0x38e0088068815b 0x32cc1b98a9f0ab1 0x38c04787e101cb) (w 0x2b4069855b09d2 0x443ee8001060e 0x2b63f280370fda 0xf74047c08f018d))) (q (q (w 0x13bc3f840c796ca 0x1fb400887dd1906 0x28a01bc0ad006e 0x1c01b40ad860e) (w 0x440148298806f 0xa40dc821a81cf 0x6e40558da90022 0x272078c0110052)) (q (w 0x276544867b0876 0x33bc00380951b51 0xa407882430cea 0x25601b83070022) (w 0x372078c765081d 0x1fe40788b6507b2 0x254069855b0022 0xe641cb8bf481bb))))) (q (q (q (q (w 0xc842ae83570b4a 0x114c2ea852104b2 0x156c1608011013a 0x16a04ec00101a6) (w 0x7a2078c011142e 0x17540578379017a 0xdc078809d08a6 0xbda04ec0dd012a)) (q (w 0x1cc02385b3064a 0xfc41258c7d0122 0x13a423b800b16ca 0x4406e809d0d26) (w 0x34c2ad80010582 0x152c3834073812a 0xfc427b80050e4e 0x2742002cda90ee6))) (q (q (w 0x143b78409146e 0x1cc48e877708ee 0x36a42a98307064e 0x25400080d30ab6) (w 0x253c0178058800b 0x1de427484771a96 0x4440080f11b52 0x156c0028da90ef2)) (q (w 0x1c000809501a6 0x440bf8068800b 0x1a2017c005060e 0x41838011018e) (w 0x1404a80d30ab6 0x1de4072876e80b3 0xda034c76b0ee6 0x1a404d83270de6)))) (q (q (q (w 0x254002802f00b2 0x1600380110002 0xbe00880290079 0xf6008824300c1) (w 0xf402cc4ef1201 0xf60088005060e 0x170404583790e8d 0xcfc0148da901b2)) (q (w 0xdc002803d0002 0x142778011060e 0x44014863c8003 0x142778001060e) (w 0x404d80ac800b 0x1c01b8005005a 0x90c62f802e8003 0x410980110ffe))) (q (q (w 0xb633280e6800b 0x1df4002823f0191 0x2fbc18380110052 0xb400880291242) (w 0x96c3be402d9b52 0x275423180d0805f 0x19c0fb869d0522 0x1c14677802f17de)) (q (w 0xa418387690ee6 0x400282130022 0xbe0038da9005a 0xa1460186eb1959) (w 0x1c142e0825906e6 0xb400280110052 0xb66d48001060e 0x1df4586892102cd))))))) (q (q (q (q (q (q (w 0xdf40168da9031e 0x440148307005e 0x33bc35d402d8002 0x84c00880290eee) (w 0x349a017c02d0002 0xaec01680050dfe 0x275c00240378306 0x12741208658807b)) (q (w 0xc1c00088a51806 0x118401780050dc6 0xdcc002832b005a 0x132c0738037007a) (w 0x16ca01bc0010426 0x2fd423185a1126a 0x7dc009869d0522 0x25a4070885712d2))) (q (q (w 0x178461989430fd6 0x400880371816 0x4e003802d000a 0x4183837d01dd) (w 0x24440de8074806f 0x178461987eb161a 0xbc0168005006e 0x18c002c0010026)) (q (w 0x1da4168805a8027 0x443ee80050002 0x32a016c0131b52 0x19412c402f96ee) (w 0x8fc2ae83210522 0xb4009859d005e 0xc1c00887dd0fca 0x441180050002)))) (q (q (q (w 0x7a2009c005064e 0x3a468089a901da 0x142ad82c50bba 0x36a4258402d860e) (w 0x1460581f7005a 0xca40f4402d8002 0x71c16285dd005a 0x4e00980050022)) (q (w 0x2fc5238b77125d 0x7dc183823f005e 0xa4c00080050b3a 0x4e00280010026) (w 0x4c0028b7b0001 0x36d43b34001800e 0x1600880290002 0x336429b40139b52))) (q (q (w 0x1f1c3e78767014a 0x4c19380010022 0x4c0078da91b6a 0xb602f85d2801f) (w 0x1da007cdb5001d 0xf66da80378002 0x1f3c3eb802d0085 0x36d40008013001e)) (q (w 0x3c6da80a6801f 0x13bc014400f8002 0x40e1800f0022 0x33dc3b1400f9b6a) (w 0xa40748001010a 0x40e1855b0022 0x1d9c1688028805b 0xb400780110002))))) (q (q (q (q (w 0x1dd2007cdb51b52 0x43b38cc70862 0xb60088029001e 0x43e985e50e51) (w 0xb41d6837d001e 0x30ec0618046805b 0xfc42a684631116 0x25c4b68504808f)) (q (w 0x287c4c584810162 0x1b240238773033e 0x1df4050864507e2 0x1ddc2f087670636) (w 0x17841328766808f 0xa4000800f0eee 0x35c05a405b8022 0x1df43b3805b0c8a))) (q (q (w 0xa4016876b008e 0x11e000800f0022 0x11a02dc6bb0eed 0x4140d54047800e) (w 0xc2416982ed14d2 0x3c02fc037011e 0x11c1d68047005a 0x1f5c2ed8033005b)) (q (w 0x3a019c00f0002 0x8543fe404781c6 0x24c01680470022 0x192c2284061801e) (w 0x26c22940638fd2 0x1fb2032c02d001e 0x3c016832700c6 0xdd41bb801680c7)))) (q (q (q (w 0x9343cb8841077a 0x34fc67d864b051e 0x3c04d800100ca 0x1b8200bc06100c6) (w 0xac026861f090e 0x5c2ad802d008e 0x145c15d870280c3 0xb400b855b001e)) (q (w 0x18603280610022 0x1094148808305d5 0x156c31c845509ba 0xac36487870fda) (w 0x20e2031c7e5005a 0x26c422d4025804a 0x934007829108c6 0x20c2e3800f004a))) (q (q (w 0xb5c0f584dd084a 0xac31c851708aa 0x18c2ad809b005a 0x1841478047002e) (w 0x10940414025801e 0x19631c845509ba 0x329404c871f0de2 0x184031802510a6)) (q (w 0xb4023802b001e 0xa42012c0170ab6 0xb5c0f580651116 0x5c01287730a2e) (w 0xb4023802b0ab6 0x1ac0ff895a802f 0x3c11f80430d22 0x443ff87dd005a)))))) (q (q (q (q (q (w 0x1340a688d2804b 0x1ac02140618056 0x9403087f703c6 0x400887dd0ffe) (w 0x3c04d8047005a 0xfba012c0170ace 0x1a4402881ff00d6 0x26c016823f15e2)) (q (w 0x14600b8025001e 0x144012816f0059 0x1860078025051e 0x5340f681eb03f9) (w 0x18e160802b009a 0x2d1a021c9b10085 0x19644b845f0092 0x1ac03283dd1511))) (q (q (w 0x32940f186f10e3e 0xb04031882f0132 0xb4023802b0002 0x214c3f68567001e) (w 0x5c012805100c2 0xa3c1268042804b 0x1da43b587790eee 0xb40088017004a)) (q (w 0xb200bc00f0136 0x5e003801709de 0xb40078c0b0111 0x3c6058452804b) (w 0x645b24043805a 0xb400b829108c6 0x248c16683048033 0x198c3708c1d06e6)))) (q (q (q (w 0x1242e783bd0cd2 0x1c6c14285fd18e6 0x329418184830b96 0x33ec3fe8b6509d2) (w 0x4401280430c96 0x5c00780470056 0x5c01682d1005a 0x156c22a863a804b)) (q (w 0xb4023806314c2 0x940228025002e 0x5e0168017008e 0x13bc00b80190ee5) (w 0xca00bc007005a 0x2afa00cc017075a 0xb2012c0010022 0xeb42ad801901d2))) (q (q (w 0x17c00b4019802e 0x5c1d6800f0032 0xc8408c83b88033 0x154c2ad80df187a) (w 0xc9c03b82c101d2 0x2a1400887c7005a 0x3c00087d50bc2 0x3e00b83ad0032)) (q (w 0x6604f84210e99 0x400b841b001d 0x1d9c01f8040801f 0x3c00080110f8e) (w 0x2a015cdb5002f 0x1f1c3b3803f0006 0xb600780010022 0x8a015c02b1b6a))))) (q (q (q (q (w 0xe43b94023801e 0x3224011801b0ef2 0x5c008800f0056 0xce0c082e8802f) (w 0x4400787710fe9 0x1d944d380330073 0x20043fa87f90ffe 0x3c50b80110036)) (q (w 0xb60158017005a 0x11b42a680690ef9 0x1dac3b787790ee6 0x4400b802b005a) (w 0x1ba43e34017801e 0x5a015c0010022 0xeb401b402d9b52 0x1f6a01bc0170067))) (q (q (w 0x401fcbc70a9a 0x5c01283ad001e 0x10e1d68016804b 0x3c00080e50f95) (w 0x940168023006e 0x5c00085a90086 0x5c02187ce802f 0x1c401c40178002)) (q (w 0x1dac3fa87110ffe 0x331a011c00f0022 0x972012c0110052 0x2ec45cf874706f2) (w 0x25ec34c402d83aa 0x1dbc1478777005a 0x3c3bc87690ed6 0x4c0088029002e)))) (q (q (q (w 0x1f1c00c87c4805b 0xb41d680010022 0xb42d480170026 0x1c00b84ef0002) (w 0x247c01280b88027 0x5e0088029001e 0x35944ea83c70851 0x1df400cc6450d3a)) (q (w 0x179c0508b550ee6 0x33bc007876f000a 0x440148013002e 0x179c00c80a0804b) (w 0x4c677800f0ede 0x1dcc00b80050efa 0x440148025039e 0x1dbc44f8772802f))) (q (q (w 0x44014800f0e0e 0x16645cf85f08033 0x1dac00980050032 0x4401480170e0e) (w 0xa4029876e802f 0x361200cc00f0022 0x9341b2812b08ae 0x1df400c86450eee)) (q (w 0x1da43b5874706f2 0x14008802919de 0xa002c007002e 0x4400d800b0082) (w 0x1fa005c00f0002 0x2c6da800f0002 0x13bc00240178056 0x3c1f44017802e)))))))) (q (q (q (q (q (q (q (w 0x192c14940198022 0xc9c0098019004b 0x5c638800b0ffa 0x2dec0088005001e) (w 0x114a00bc0050026 0x5c002800f123e 0x1400b8775004a 0x3401140178026)) (q (w 0xc4388846f047e 0x1fe43fa80130b3a 0x440078927134e 0x360028017007a) (w 0x3c008801b00d9 0x14007803d1866 0x36d4463400d801a 0x66015800b0002))) (q (q (w 0x30cc00580450f8d 0x4008800d0032 0x5c0028013001e 0x144a58a2e8017) (w 0x2e0058013002e 0x36258860719ad 0x2c00280170026 0x2e0198005800e)) (q (w 0x3c3e581390009 0x1c3200bc0a30002 0x25843a68009138a 0x1f346d487d5083a) (w 0x1f2c3e78017021e 0x400887c70f8a 0x4c0058005001e 0xee2004c005075a)))) (q (q (q (w 0x1d341bc8b550382 0x443e387c5013e 0x2400280130002 0x420d8005075a) (w 0xa4c0094001800a 0xe74000c0010016 0x2611e8000800b 0x2005c1550001)) (q (w 0xdb4000400f8296 0x4e1c580008023 0x200bc3a50001 0xea400040199b5a) (w 0x8e1b780008037 0x2012c3690001 0x1aa400040298aea 0xb634f80008057))) (q (q (w 0x2018c2d90001 0x8bc00040339632 0x60108000806f 0x293a010c7011535) (w 0x19fc3408359152a 0x2e005800f1482 0x3e00c8cd90709 0x6201cc6970175)) (q (w 0xf6326801d0156 0x3b439f80390189 0x30cc3ff896904e2 0xbc002858f0bc2) (w 0x8fc0078019007a 0x64326805b0c9a 0x62007c077003a 0x8cc013401d8ff6))))) (q (q (q (q (w 0x3a013c69109fe 0xdfc1dc400f802e 0x1c007402f8662 0xe64788bc4801f) (w 0x1f2a007c01b001d 0x201ec7350652 0x11dc18c4041978a 0x60c18e82bb0622)) (q (w 0x10e00780190266 0x10c48082930029 0x1f1c3b580ed001e 0x23ec3fc87310fea) (w 0x1ce431b87ce802b 0xa4c000828f01ca 0xa022c019001e 0xc741e682bb07ca))) (q (q (w 0x11418c80a10306 0x11e00780191866 0xa4c412805d04b5 0xf40768bc51042) (w 0x3c02387350f96 0x5447d80191866 0x30b401f8902808f 0x3c0008019008a)) (q (w 0x3c00c8001160a 0xa142db8602807f 0x1d146c8863708c6 0x1f400181130302) (w 0x64007829311de 0x4c37580548093 0x1246758c8f192a 0xa4c48180cf11de)))) (q (q (q (w 0x3c00c8c33007e 0xfe00a88fb008e 0x3ac6a4818100dd 0x156c22a8c330086) (w 0x11400c800f007e 0x1ba023c8fb002a 0x30cc00780470006 0xf44b340478032)) (q (w 0x11c39a87cb17f6 0x11e01f80150032 0x11c45480451039 0xfe01f801511f6) (w 0xc74011c02308ad 0x343be825b0306 0x10400c8c33001e 0xca447d800f0032))) (q (q (w 0xfc39380150ece 0x1064ba8726801b 0xc7421984771a91 0x156c01484550306) (w 0x10407580a1001e 0x30cc0068775040a 0xfc00a87670032 0x641498068801b)) (q (w 0x23ec00688f5001e 0x164021400d807e 0x343e387f5025a 0xa60968042802b) (w 0xa4001821701b5 0x2092014c00f0032 0x4149849f0182 0xf42f98bc50e2a)))))) (q (q (q (q (q (w 0x3400c800f0052 0x15c4544029802a 0x30b41b980010526 0xf60078019017a) (w 0x1f6c29c802f14b1 0x2cd41fe84ef03a6 0x1074098844f184e 0xc04f87cd0e9a)) (q (w 0xf43c187d10faa 0x64619800f00fa 0xbc27788ee805f 0x3400f80150052) (w 0x115a00ac00d006a 0x2840c182170016 0x2e00c8c33001e 0x5400584ef11e9))) (q (q (w 0x2e00d8017001a 0x19fa006c02506ad 0xbb200ac00f049e 0xdc1ab401f804a) (w 0x20418e4025801e 0x1dac3fc89010142 0x26c5e28029802e 0xc6400c80270002)) (q (w 0xbe007800b002e 0xc740508bc51201 0x9418c802f011a 0x6404d800b002e) (w 0x1ff2017c00f0002 0xd600b87c70f32 0x228c293803313e1 0xd42288b951416)))) (q (q (q (w 0xb042a484ef063a 0x400c809b002e 0xce007802f0ab6 0xc643fe84cd1009) (w 0xc645e280171152 0x64000802f0066 0xa2017c00f002e 0x5c01387ff0bc2)) (q (w 0xa600c800f0016 0x8a405080090305 0x9c2f980810e32 0x3c0268019002e) (w 0xdcc00a81828067 0xcc3be89d704b6 0xc1688019004e 0x3ac138800f002e))) (q (q (w 0x64001818114d2 0xae200ac00f002e 0x7e0078991003e 0x540dc80811205) (w 0x16040148ae30006 0xb4418c8019004e 0xbc00f800f002e 0x2a469440158016)) (q (w 0x15444d1842d016e 0x2364061845f002a 0x2c00c83f1003e 0x3c1494015805e) (w 0x1ec59880088053 0x2cc02681810916 0x115401889910052 0x3c01780150ab6))))) (q (q (q (q (w 0x20fa005c0870016 0x9c089808d0102 0x5600c800f002e 0xba2005c01b0015) (w 0x14005402980fa 0x9dc18682588017 0xc6278800a805f 0x62019c32b183d)) (q (w 0x3428b40298052 0x36012855b001e 0x2a94014804d0fe9 0x2c00783cd0302) (w 0x28440080190136 0x6404d87f91202 0x240268830804b 0xa3c080802904b2))) (q (q (w 0x6400083cd0302 0x6404d800b001e 0xe441d40018306 0x601280190002) (w 0x343c00a8c2d11dd 0x26c01280011526 0x3428640018032 0xba004c0190136)) (q (w 0x30b414788ef01aa 0x2432e8a931a1e 0x26c006800b0002 0x3c00140018032) (w 0x13c1928a688007 0x2364062804b164a 0x11fc386800b001e 0x1f5c2a68463178e)))) (q (q (q (w 0x43e387cf0fb6 0x3c0114001801a 0x1ffc2f083550013 0x10a401640158032) (w 0x13ac02a801f016e 0x1fbc01d802710fe 0x64005800f002a 0x56000800d1202)) (q (w 0xe0c101802b00a9 0x2600781810012 0xc7400e40238002 0xac405b401d8046) (w 0x15400f8d29005a 0x64013887f09d6 0x301200fc00f0016 0x1c8c00984eb093a))) (q (q (w 0x323c142828d0ec2 0x33ac32488ef119e 0x7c00e8903019e 0x4006800b0032) (w 0x15200ac023002a 0x323c3a6801309d6 0x3c005801f0f96 0x1f3c01187cd0faa)) (q (w 0x82000c001002a 0x2e07584570022 0xaec0078181062a 0x4600c87fd040a) (w 0x22a418a80330621 0x3c24582bb0032 0x11540c0800b0ab6 0x442ad800f0916))))))) (q (q (w 0x156c00784550916 0xc000800d1152 0x64605806e8007 0xc00680011152) (w 0x6400480788003 0x640c182bb196e 0x64066825b0ece 0x1c143b381b90ed6)) (q (w 0x1c8412d40038efa 0x1d9c0dc877d0006 0x3400080cd0ed6 0xc400380170032) (w 0x50036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h95 h97 h107 h108 h110 h114 h117 h126 h143
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u34 Z1811 34),(R Z2908 u119 119)⟩,⟨Z329,(R u95 Z1172 95),Z2039,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨(R u107 Z547 107),(R u82 Z1332 82),(R u108 Z2267 108),Z3868⟩,⟨(R u95 Z753 95),(R Z1522 u62 62),(R (R Z2642 u119 119) u123 123),Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),Z1874,Z2958⟩,⟨(R Z374 u136 136),Z1216,Z2058,(R u63 Z3272 63)⟩,⟨(R u108 Z606 108),Z1394,(R (R Z2328 u111 111) u125 125),Z3915⟩,⟨Z786,(R u127 (R u95 Z1588 95) 127),Z2680,Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4141,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u98 Z1944 98),(R u126 Z3010 126)⟩,⟨(R u1 Z426 1),Z1247,(R u107 Z2103 107),Z3496⟩,⟨Z648,Z1427,Z2444,Z3936⟩,⟨Z810,(R u95 Z1633 95),(R Z2724 u181 181),Z4031⟩⟩,⟨⟨Z288,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),(R (R Z3097 u44 44) u188 188)⟩,⟨Z491,Z1286,(R u108 (R u107 Z2205 107) 108),Z3756⟩,⟨Z671,(R (R Z1469 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u63 Z2821 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u98 Z1828 98),Z2912⟩,⟨Z333,Z1187,Z2043,(R u63 Z3234 63)⟩,⟨(R u107 Z556 107),Z1343,Z2276,Z3899⟩,⟨(R u95 Z764 95),(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),Z1893,(R (R Z2964 u123 123) u125 125)⟩,⟨Z387,Z1223,Z2064,Z3318⟩,⟨Z612,Z1400,Z2336,Z3921⟩,⟨Z790,(R u127 (R u95 Z1595 95) 127),Z2690,Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,Z1959,(R u63 Z3025 63)⟩,⟨(R u65 Z441 65),Z1259,Z2117,Z3602⟩,⟨Z653,Z1432,(R (R Z2458 u44 44) u176 176),Z3942⟩,⟨Z815,Z1646,(R Z2779 u62 62),Z4036⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1121 82),Z2016,(R u108 Z3117 108)⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R u108 (R u107 Z2252 107) 108),Z3800⟩,⟨Z700,(R u95 Z1474 95),Z2602,Z3965⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2859,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4095,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u98 Z1838 98),Z2928⟩,⟨Z342,Z1192,Z2047,(R u63 Z3239 63)⟩,⟨Z565,(R (R Z1364 u31 31) u155 155),(R Z2299 u173 173),Z3903⟩,⟨Z778,Z1540,Z2654,Z3998⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,(R u82 Z999 82),Z1905,(R Z2990 u62 62)⟩,⟨Z402,Z1227,(R Z2088 u43 43),Z3412⟩,⟨Z622,Z1407,(R Z2354 u62 62),Z3925⟩,⟨Z794,(R u95 Z1600 95),(R Z2696 u114 114),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1043,(R Z1983 u167 167),(R Z3042 u43 43)⟩,⟨(R u65 Z449 65),Z1268,(R u34 Z2137 34),Z3637⟩,⟨Z660,Z1439,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3946⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R u126 Z2799 126),Z4042⟩⟩,⟨⟨Z309,Z1136,Z2021,(R u63 Z3137 63)⟩,⟨Z529,(R u18 Z1306 18),(R u108 (R u107 Z2256 107) 108),Z3823⟩,⟨Z714,(R Z1498 u125 125),Z2614,Z3971⟩,⟨(R u82 Z901 82),(R u107 Z1789 107),(R Z2883 u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4105,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,Z1852,(R Z2938 u185 185)⟩,⟨Z347,Z1211,Z2054,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z594,(R u95 Z1373 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3909⟩,⟨Z782,(R u126 Z1546 126),Z2670,Z4006⟩⟩,⟨⟨⟨Z185,(R Z4136 u117 117),Z185,Z185⟩,(R u82 Z1009 82),(R u98 Z1932 98),(R u126 Z2997 126)⟩,⟨Z406,Z1231,Z2096,Z3489⟩,⟨Z633,Z1414,(R u63 Z2396 63),Z3931⟩,⟨Z804,(R (R Z1628 u31 31) u160 160),Z2713,Z4026⟩⟩,⟨⟨⟨Z275,Z4162,Z275,Z275⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R Z3093 u188 188)⟩,⟨Z460,Z1280,(R u108 (R u98 Z2157 98) 108),Z3661⟩,⟨Z667,Z1447,Z2512,Z3955⟩,⟨Z823,(R u98 Z1735 98),(R u63 Z2814 63),Z4047⟩⟩,⟨⟨Z317,(R (R Z1155 u31 31) u151 151),Z2028,(R u126 Z3221 126)⟩,⟨Z543,(R u82 Z1323 82),(R u108 Z2261 108),Z3850⟩,⟨(R Z721 u110 110),Z1503,Z2623,Z3977⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2901,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4076,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z330,(R Z1178 u119 119),Z2040,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨(R u107 Z548 107),(R u82 Z1334 82),(R u108 Z2268 108),Z3895⟩,⟨(R u95 Z756 95),(R Z1525 u62 62),(R Z2643 u119 119),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),Z1880,(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z378 u136 136),Z1217,Z2059,(R u63 Z3273 63)⟩,⟨(R u108 Z607 108),Z1395,Z2330,Z3916⟩,⟨Z787,(R u127 (R u95 Z1589 95) 127),Z2681,Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4143 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u98 Z1950 98),(R Z3015 u114 114)⟩,⟨(R Z429 u137 137),Z1248,(R u107 Z2106 107),Z3498⟩,⟨Z650,Z1428,Z2450,Z3937⟩,⟨Z812,(R u95 Z1634 95),(R Z2726 u181 181),Z4032⟩⟩,⟨⟨Z289,(R u82 Z1115 82),Z2011,(R u108 Z3111 108)⟩,⟨Z492,Z1288,(R u107 Z2211 107),Z3765⟩,⟨Z690,(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R u63 Z2823 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u98 Z1829 98),Z2919⟩,⟨Z335,Z1188,Z2044,(R u63 Z3235 63)⟩,⟨(R u107 Z557 107),Z1345,Z2281,Z3900⟩,⟨(R u95 Z767 95),(R u126 Z1536 126),Z2647,Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R (R Z1901 u97 97) u117 117),Z2965⟩,⟨Z391,Z1224,Z2070,Z3323⟩,⟨Z618,Z1401,Z2338,Z3922⟩,⟨Z791,(R u127 (R u95 Z1597 95) 127),Z2691,Z4017⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4153 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,Z1961,(R u63 Z3029 63)⟩,⟨(R u65 Z443 65),Z1260,(R u34 Z2122 34),Z3632⟩,⟨Z654,Z1433,(R Z2459 u176 176),Z3943⟩,⟨Z816,(R Z1658 u128 128),(R u126 Z2793 126),Z4038⟩⟩,⟨⟨Z300,Z1129,Z2018,(R (R Z3119 u123 123) u128 128)⟩,⟨Z512,(R u18 Z1299 18),(R u108 (R u107 Z2253 107) 108),Z3810⟩,⟨Z702,(R u95 Z1476 95),Z2603,Z3966⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2869,(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4097,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u108 (R u98 Z1839 98) 108),Z2932⟩,⟨Z344,Z1196,Z2051,(R u63 Z3241 63)⟩,⟨(R (R Z588 u44 44) u140 140),(R (R Z1366 u31 31) u155 155),(R Z2300 u173 173),Z3904⟩,⟨Z779,(R u126 Z1541 126),Z2655,Z3999⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R u82 Z1000 82),(R u34 Z1906 34),(R Z2991 u62 62)⟩,⟨Z403,Z1228,(R u107 Z2091 107),Z3417⟩,⟨Z628,Z1411,(R u63 Z2385 63),Z3926⟩,⟨Z795,Z1606,(R Z2697 u114 114),Z4022⟩⟩,⟨⟨⟨Z244,(R Z4158 u117 117),Z244,Z244⟩,(R Z1072 u117 117),(R Z1984 u167 167),Z3071⟩,⟨(R u65 Z450 65),Z1271,(R u108 (R u98 Z2145 98) 108),Z3639⟩,⟨Z663,Z1442,Z2488,Z3949⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),(R (R Z2802 u114 114) u117 117),Z4044⟩⟩,⟨⟨Z310,(R (R Z1151 u31 31) u151 151),Z2025,(R u63 Z3138 63)⟩,⟨Z539,(R u82 Z1316 82),(R u108 (R u107 Z2257 107) 108),Z3847⟩,⟨Z718,Z1500,(R Z2615 u179 179),Z3972⟩,⟨(R u82 Z902 82),(R u107 Z1790 107),(R Z2884 u184 184),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,Z1862,Z2946⟩,⟨Z349,Z1212,Z2055,(R u63 Z3269 63)⟩,⟨(R u108 Z595 108),(R u95 Z1379 95),(R (R Z2324 u110 110) u111 111),Z3912⟩,⟨Z783,Z1547,Z2671,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4137,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R u126 Z2998 126)⟩,⟨(R u1 Z414 1),Z1235,Z2097,Z3491⟩,⟨Z634,Z1423,(R u63 Z2398 63),Z3932⟩,⟨Z805,(R (R Z1629 u31 31) u160 160),Z2720,Z4028⟩⟩,⟨⟨⟨Z277,Z4163,Z277,Z277⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R (R Z3094 u44 44) u188 188)⟩,⟨Z472,Z1282,(R u108 (R u98 Z2158 98) 108),Z3697⟩,⟨Z668,Z1452,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z3956 u117 117)⟩,⟨Z824,(R u98 Z1736 98),(R u63 Z2815 63),Z4048⟩⟩,⟨⟨Z318,(R u95 Z1160 95),Z2029,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z544,(R u82 Z1325 82),(R u108 Z2262 108),Z3854⟩,⟨(R Z722 u110 110),Z1506,Z2624,Z3978⟩,⟨(R u82 Z910 82),Z1799,Z2904,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z331,Z1182,Z2041,(R u63 Z3232 63)⟩,⟨(R u107 Z551 107),Z1337,(R u108 Z2269 108),Z3896⟩,⟨(R u95 Z758 95),(R u126 Z1530 126),(R Z2644 u123 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),Z1882,(R (R Z2960 u123 123) u125 125)⟩,⟨Z382,Z1218,Z2060,(R u63 Z3274 63)⟩,⟨(R u108 Z610 108),Z1397,Z2331,Z3918⟩,⟨Z788,(R u127 (R u95 Z1592 95) 127),Z2682,Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4145,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1025,(R Z1955 u110 110),(R u63 Z3019 63)⟩,⟨(R u65 Z437 65),Z1251,Z2109,Z3500⟩,⟨Z651,Z1429,(R (R Z2456 u44 44) u176 176),Z3938⟩,⟨Z813,(R u95 Z1635 95),Z2753,Z4034⟩⟩,⟨⟨Z293,(R u82 Z1119 82),Z2013,Z3112⟩,⟨Z497,(R u18 Z1290 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3794⟩,⟨(R Z692 u142 142),(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2561 18) 34),Z3963⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1770 u43 43),(R u63 Z2824 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,(R u108 (R u98 Z1836 98) 108),Z2922⟩,⟨Z336,Z1190,Z2045,(R u63 Z3237 63)⟩,⟨(R u107 Z558 107),Z1350,Z2284,Z3901⟩,⟨(R Z772 u111 111),Z1538,Z2652,Z3993⟩⟩,⟨⟨⟨Z139,(R Z4128 u117 117),Z139,Z139⟩,(R u82 Z997 82),(R (R Z1903 u97 97) u117 117),Z2968⟩,⟨Z400,Z1225,Z2083,Z3325⟩,⟨Z619,Z1404,Z2342,Z3923⟩,⟨Z792,(R u127 (R u95 Z1598 95) 127),Z2692,Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,(R Z1979 u167 167),(R u63 Z3031 63)⟩,⟨(R u65 Z446 65),Z1264,(R u34 Z2125 34),Z3633⟩,⟨Z657,Z1437,(R (R Z2460 u44 44) u176 176),Z3944⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R u126 Z2794 126),Z4040⟩⟩,⟨⟨Z307,Z1132,Z2019,(R u63 Z3135 63)⟩,⟨Z518,(R u18 Z1303 18),(R u108 (R u107 Z2254 107) 108),Z3813⟩,⟨Z703,Z1479,Z2604,Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z1780 107),(R Z2880 u184 184),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,Z963,(R u108 (R u98 Z1840 98) 108),(R Z2933 u185 185)⟩,⟨Z345,Z1202,Z2052,(R u63 Z3242 63)⟩,⟨(R (R Z590 u44 44) u140 140),(R (R Z1367 u31 31) u155 155),(R Z2302 u173 173),Z3906⟩,⟨Z780,(R u126 Z1542 126),Z2656,Z4000⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R u126 Z2992 126)⟩,⟨Z404,Z1229,(R u107 Z2093 107),Z3418⟩,⟨Z630,Z1412,(R u63 Z2390 63),Z3928⟩,⟨Z796,Z1617,(R Z2699 u114 114),Z4024⟩⟩,⟨⟨⟨Z261,(R Z4159 u117 117),Z261,Z261⟩,(R Z1074 u117 117),Z1988,Z3080⟩,⟨(R u65 Z452 65),Z1274,(R u98 Z2151 98),Z3641⟩,⟨Z664,Z1444,Z2499,Z3951⟩,⟨Z821,(R u34 Z1714 34),(R u63 Z2808 63),(R Z4045 u117 117)⟩⟩,⟨⟨Z314,(R (R Z1153 u31 31) u151 151),Z2026,(R u63 Z3139 63)⟩,⟨Z541,(R u82 Z1319 82),(R u108 (R u107 Z2258 107) 108),Z3848⟩,⟨(R Z719 u110 110),Z1501,(R Z2616 u179 179),Z3975⟩,⟨(R u82 Z903 82),Z1791,Z2897,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z1866,Z2947⟩,⟨Z352,Z1214,Z2056,(R u63 Z3270 63)⟩,⟨Z599,(R u95 Z1384 95),(R (R (R Z2325 u110 110) u111 111) u125 125),(R Z3913 u117 117)⟩,⟨Z784,(R u127 (R u95 Z1583 95) 127),Z2678,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4138,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R u126 Z3003 126)⟩,⟨(R u1 Z423 1),Z1236,Z2100,Z3493⟩,⟨Z645,Z1424,(R u63 Z2402 63),Z3934⟩,⟨Z807,(R (R Z1630 u31 31) u160 160),(R Z2721 u181 181),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z282,Z4165,Z282,Z282⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R (R Z3095 u44 44) u188 188)⟩,⟨(R Z484 u2 2),Z1283,(R u108 (R u107 Z2198 107) 108),Z3703⟩,⟨Z669,Z1454,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3957⟩,⟨Z826,(R u98 Z1739 98),(R u63 Z2817 63),Z4050⟩⟩,⟨⟨Z320,Z1161,Z2030,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u107 Z545 107),(R u82 Z1329 82),(R u108 Z2265 108),Z3855⟩,⟨(R Z723 u110 110),Z1508,Z2636,Z3979⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R u108 (R u98 Z1827 98) 108),(R Z2911 u128 128)⟩,⟨Z332,Z1184,Z2042,(R u63 Z3233 63)⟩,⟨(R u107 Z554 107),Z1341,(R u108 Z2275 108),Z3897⟩,⟨(R u95 Z762 95),(R u126 Z1533 126),(R (R Z2645 u119 119) u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),Z1887,(R (R Z2961 u123 123) u125 125)⟩,⟨Z383,Z1222,Z2063,Z3317⟩,⟨(R u108 Z611 108),Z1399,Z2333,Z3919⟩,⟨Z789,(R u127 (R u95 Z1594 95) 127),Z2683,Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4147,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1027,Z1958,(R u63 Z3023 63)⟩,⟨(R u65 Z440 65),Z1254,(R Z2115 u97 97),Z3553⟩,⟨Z652,Z1430,(R (R Z2457 u44 44) u176 176),Z3940⟩,⟨Z814,(R u95 Z1640 95),(R Z2778 u62 62),Z4035⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1120 82),Z2014,(R u108 Z3113 108)⟩,⟨Z498,(R u18 Z1293 18),(R u108 (R u107 Z2250 107) 108),Z3799⟩,⟨(R Z694 u142 142),(R (R Z1473 u31 31) u157 157),Z2594,Z3964⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1777 107),(R u63 Z2826 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4093 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z953,(R u98 Z1837 98),Z2926⟩,⟨Z341,Z1191,Z2046,(R u63 Z3238 63)⟩,⟨Z559,(R (R Z1363 u31 31) u155 155),(R Z2297 u173 173),Z3902⟩,⟨Z777,(R u126 Z1539 126),Z2653,Z3994⟩⟩,⟨⟨⟨Z146,Z4129,Z146,Z146⟩,(R u82 Z998 82),(R (R Z1904 u97 97) u117 117),Z2969⟩,⟨Z401,Z1226,(R Z2086 u43 43),Z3328⟩,⟨Z621,Z1406,Z2344,Z3924⟩,⟨Z793,(R u127 (R u95 Z1599 95) 127),(R Z2694 u114 114),Z4019⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1039,(R Z1982 u167 167),(R u63 Z3036 63)⟩,⟨(R u65 Z447 65),Z1265,(R u34 Z2134 34),Z3635⟩,⟨Z659,Z1438,(R u108 Z2479 108),Z3945⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),Z2795,Z4041⟩⟩,⟨⟨Z308,Z1133,Z2020,(R u63 Z3136 63)⟩,⟨Z524,(R u18 Z1305 18),(R u108 (R u107 Z2255 107) 108),Z3817⟩,⟨Z705,(R u95 Z1485 95),Z2609,Z3969⟩,⟨(R u18 (R Z900 u2 2) 18),Z1782,(R Z2881 u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,Z964,(R u98 Z1841 98),(R Z2934 u185 185)⟩,⟨Z346,Z1210,Z2053,(R u63 Z3244 63)⟩,⟨Z593,(R u95 Z1372 95),Z2320,Z3908⟩,⟨Z781,(R u126 Z1545 126),Z2664,Z4005⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u82 Z1008 82),(R u34 Z1916 34),Z2995⟩,⟨Z405,Z1230,(R u107 Z2094 107),Z3488⟩,⟨Z632,Z1413,(R u63 Z2392 63),Z3930⟩,⟨Z797,Z1623,Z2708,Z4025⟩⟩,⟨⟨⟨Z262,(R Z4160 u117 117),Z262,Z262⟩,Z1076,Z1997,(R (R Z3092 u44 44) u188 188)⟩,⟨Z455,Z1277,(R u98 Z2152 98),Z3644⟩,⟨Z665,Z1446,Z2511,Z3952⟩,⟨Z822,(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z4046⟩⟩,⟨⟨Z315,(R (R Z1154 u31 31) u151 151),Z2027,(R u63 Z3140 63)⟩,⟨(R u107 Z542 107),(R u82 Z1322 82),(R u108 (R u107 Z2259 107) 108),Z3849⟩,⟨(R Z720 u110 110),Z1502,(R Z2620 u179 179),(R Z3976 u117 117)⟩,⟨(R u82 Z906 82),(R u107 Z1792 107),Z2898,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4109 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1868,Z2948⟩,⟨Z372,Z1215,Z2057,(R u63 Z3271 63)⟩,⟨Z605,(R Z1391 u123 123),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3914⟩,⟨Z785,(R u127 (R u95 Z1586 95) 127),Z2679,Z4009⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4139,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R u126 Z3004 126)⟩,⟨(R u1 Z424 1),Z1239,(R u107 Z2102 107),Z3495⟩,⟨Z646,Z1426,Z2435,(R Z3935 u117 117)⟩,⟨Z808,(R (R Z1631 u31 31) u160 160),(R Z2722 u181 181),Z4030⟩⟩,⟨⟨Z287,(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u44 44) u188 188)⟩,⟨Z486,Z1285,(R u108 (R u107 Z2200 107) 108),Z3745⟩,⟨Z670,Z1456,(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2820 63),Z4051⟩⟩,⟨⟨Z328,(R u95 Z1163 95),Z2031,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z546,(R u82 Z1331 82),(R u108 Z2266 108),Z3866⟩,⟨Z724,Z1512,(R (R Z2641 u119 119) u123 123),Z3981⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),(R Z4074 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
