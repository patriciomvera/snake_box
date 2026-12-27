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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458467762266) (lf 90119) (lf 90119)) (lf 30239724216359) (lf 13490512007) (lf 132506990543024)) (node (lf 87420906365067) (lf 26941189316623) (lf 62127843434573) (lf 974943)) (node (lf 100615582834823) (lf 7852171315) (lf 15101239449) (lf 126453501706256)) (node (lf 10805829787) (lf 12685107355) (lf 1044962122311188646) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 8486322024707295297670) (lf 15638077641) (lf 133605831098546)) (node (lf 7600842263877932630150) (lf 1450033) (lf 132505178595473) (lf 3178789)) (node (lf 10268876937) (lf 531455546046693414) (lf 14698561738) (lf 10201374744)) (node (lf 53328528793617) (lf 12685107381) (lf 128108608430249) (lf 133052584837166))) (node (node (lf 900812294115631238) (lf 32438747504683) (lf 14698504331) (lf 7986896951)) (node (lf 7674638256168252850312) (lf 132503030849705) (lf 14295916691) (lf 3260741)) (node (lf 120407060603027) (lf 66524816023605) (lf 1843297) (lf 131951865233436)) (node (lf 123705863954585) (lf 1532079) (lf 15168258218) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 4094042157) (lf 4058707078566841499718) (lf 8255135803)) (node (lf 99516339626131) (lf 63225610018867) (lf 1745045) (lf 3342709)) (node (lf 51129505521691) (lf 136901614182553) (lf 893029) (lf 133051511095326)) (node (lf 352291) (lf 12953460897) (lf 7449927727) (lf 14630469699)))) (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 15503777927) (lf 64329148424243)) (node (lf 96216999387271) (lf 495422350444281870) (lf 62127843434513) (lf 8658034785)) (node (lf 12282159251) (lf 7852236853) (lf 16711950489) (lf 85772107743256)) (node (lf 10671579279) (lf 12550758555) (lf 66528037642343) (lf 16643981347))) (node (node (lf 13355835527) (lf 7046897705) (lf 1663051) (lf 16712114419)) (node (lf 2951695242168969052172) (lf 62125695688745) (lf 132506252353737) (lf 3326245)) (node (lf 1269787) (lf 828762948696850582) (lf 120410617757850) (lf 136349643374616)) (node (lf 53328528777241) (lf 12953559221) (lf 1117024664621465800) (lf 12214362166))) (node (node (lf 2885787659) (lf 11745468587) (lf 7315529805) (lf 576527280676700264)) (node (lf 10403094675) (lf 106114751766673) (lf 16309248211) (lf 3342667)) (node (lf 120407194820755) (lf 101717107974297) (lf 576514084926357536) (lf 10940039198)) (node (lf 106113677893785) (lf 1433759) (lf 16175177933) (lf 131953878499386))) (node (node (lf 112711552868493) (lf 12684992683) (lf 4058707078016750108686) (lf 1999036)) (node (lf 954862087250813074) (lf 92487031319405306755432466) (lf 14161600663) (lf 83572547584016)) (node (lf 86322065875085) (lf 1531963) (lf 65427989127207) (lf 12215148598)) (node (lf 1400995) (lf 680003) (lf 62129856716849) (lf 16107044931)))) (node (node (node (node (lf 1335435) (lf 136354475212896) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 7047094345) (lf 4501537041969656250418)) (node (lf 113810124955787) (lf 11879702699) (lf 123709085573325) (lf 8657838145)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 67626206978123) (lf 95667712540696)) (node (lf 18144022470681) (lf 35738222026797) (lf 66528037642281) (lf 105564793733166))) (node (node (lf 7305658333200028598407) (lf 15637749927) (lf 13893214411) (lf 16712114389)) (node (lf 114908697059469) (lf 35737416605713) (lf 8855446076609906966728) (lf 3244331)) (node (lf 32437673615379) (lf 66524279136309) (lf 53332555767837) (lf 100066027552796)) (node (lf 35736342700049) (lf 12685058205) (lf 15906660555) (lf 12214640694))) (node (node (lf 10403045515) (lf 11745452171) (lf 15906480331) (lf 576527280542384184)) (node (lf 12013723795) (lf 132504104607913) (lf 1089990970819895442) (lf 3342691)) (node (lf 120409073868939) (lf 101717107875993) (lf 15101198496) (lf 105563719991326)) (node (lf 123708011454621) (lf 35737953509409) (lf 15906480301) (lf 113262583201856))) (node (node (lf 43431850270727) (lf 11879686285) (lf 113813078204559) (lf 1056891)) (node (lf 30238650327059) (lf 133603213631667) (lf 1745049) (lf 95667175669776)) (node (lf 103914386137229) (lf 67623924949035) (lf 4353927054535982366758) (lf 1335363)) (node (lf 1384611) (lf 1745097) (lf 4722875450107926216752) (lf 123159127523406)))) (node (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 1646791) (lf 133605898215603)) (node (lf 113811198697607) (lf 11745452199) (lf 132505178595529) (lf 3350935)) (node (lf 84122774184073) (lf 16443154581) (lf 4501428942933745877018) (lf 10201096216)) (node (lf 18144022437905) (lf 35738221912093) (lf 132506789404873) (lf 123156980039726))) (node (node (lf 110510650499207) (lf 15637881001) (lf 13758980235) (lf 8121147507)) (node (lf 6493974569610265067656) (lf 62126769446929) (lf 1728595) (lf 3350935)) (node (lf 87421711769747) (lf 31339772715033) (lf 6510338079) (lf 113260167282716)) (node (lf 88521357631641) (lf 1581239) (lf 15839543498) (lf 136351656640566))) (node (node (lf 13624369291) (lf 3288703019) (lf 15906480269) (lf 16712016057)) (node (lf 14161436819) (lf 8855301943827497320616) (lf 7852433429) (lf 3342701)) (node (lf 8043618172539944263818) (lf 136902151184565) (lf 16309346531) (lf 123155906297886)) (node (lf 123708011454609) (lf 576496490189815840) (lf 7584211047) (lf 131954281152576))) (node (node (lf 25840603750411) (lf 15906218125) (lf 114363102445710) (lf 1007735)) (node (lf 10268893331) (lf 8929061901273753084066) (lf 2040009) (lf 9664225296)) (node (lf 846764701413228684) (lf 549472143847800858) (lf 128108608413863) (lf 14631067738)) (node (lf 1482921) (lf 13893181639) (lf 132507057856689) (lf 133054732320846))))) (node (node (node (node (node (lf 155659) (lf 131956025983066) (lf 155659) (lf 155659)) (lf 30239724199943) (lf 15503843527) (lf 132506722107568)) (node (lf 96216999387275) (lf 61026184060967) (lf 53331750412361) (lf 909407)) (node (lf 10268893319) (lf 4094107701) (lf 16711852185) (lf 131951059927056)) (node (lf 10805829783) (lf 103916399648939) (lf 127558852591782) (lf 16107462768))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1908937) (lf 2007157)) (node (lf 7600842271574514024582) (lf 35737416622125) (lf 132506252353741) (lf 3227941)) (node (lf 12416393365) (lf 531455546046693398) (lf 120410617757850) (lf 126454038577176)) (node (lf 53330676293663) (lf 12685107373) (lf 136905372803273) (lf 136351119769646))) (node (node (lf 900812294652502150) (lf 32438747488267) (lf 981897982156300426) (lf 7986798647)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 133605361361107) (lf 3293509)) (node (lf 102814874558603) (lf 35737953443865) (lf 53332689952801) (lf 133051376877596)) (node (lf 123705863954577) (lf 1532063) (lf 1941613) (lf 123157785346106))) (node (node (lf 112709673787531) (lf 7315267629) (lf 3468348217263261270030) (lf 16443613373)) (node (lf 117108525670547) (lf 32439284424723) (lf 1728711) (lf 3252619)) (node (lf 51131384569877) (lf 9150449853405433594024) (lf 958565) (lf 136350046027806)) (node (lf 417827) (lf 869298094524989600) (lf 7449731119) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 1035941177416278150) (lf 65428660052019)) (node (lf 113809185431687) (lf 495422350444249102) (lf 62128917192781) (lf 8658034753)) (node (lf 10671546503) (lf 12416622771) (lf 16711753881) (lf 86871619387416)) (node (lf 10671546511) (lf 846779546229620890) (lf 62129454243913) (lf 16644333688))) (node (node (lf 11208417415) (lf 11879653543) (lf 12175202411205714526218) (lf 136905641320629)) (node (lf 2951695242168969052168) (lf 35737416622097) (lf 123709085524113) (lf 3162407)) (node (lf 32437673631771) (lf 1515577) (lf 53332555817045) (lf 86871887822876)) (node (lf 35736342732817) (lf 106115557073053) (lf 1080992019110232232) (lf 113261912113206))) (node (node (lf 2885804043) (lf 12550774955) (lf 7315628109) (lf 4722911483303528562744)) (node (lf 12013707411) (lf 132504104607917) (lf 14698569875) (lf 3318163)) (node (lf 120407194820747) (lf 136901614297269) (lf 4722803383716721328160) (lf 95668115193886)) (node (lf 123705863938201) (lf 864793395251757214) (lf 16175177901) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 11611234445) (lf 114912858300615) (lf 1933500)) (node (lf 954862087519273109) (lf 133602945179827) (lf 14094483606) (lf 85771570872336)) (node (lf 103914386186389) (lf 67624059232307) (lf 57731273252903) (lf 12482723875)) (node (lf 1466531) (lf 811075) (lf 70926084153393) (lf 16241279043)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 5436416009) (lf 134706483716307)) (node (lf 113811198697611) (lf 97318524510351) (lf 132505178595533) (lf 3162371)) (node (lf 1253401) (lf 16443187381) (lf 67626206978075) (lf 100065759117336)) (node (lf 18144022470673) (lf 35738222026781) (lf 108807751456828358694338600) (lf 11677491246))) (node (node (lf 13745036271623) (lf 12416589993) (lf 113813212455051) (lf 16712114357)) (node (lf 97316511015049) (lf 62126769446957) (lf 8265082710607389065360) (lf 3326251)) (node (lf 32437673615371) (lf 35737953558569) (lf 53332555702301) (lf 102265050841116)) (node (lf 53328528744465) (lf 12684992669) (lf 15906660523) (lf 126456051843126))) (node (node (lf 11476787339) (lf 12550758539) (lf 13758980237) (lf 16712114409)) (node (lf 14161207443) (lf 132503030800529) (lf 1744981) (lf 3228009)) (node (lf 6862900449933387776138) (lf 136901614297257) (lf 1859683) (lf 10603749406)) (node (lf 106113677861009) (lf 576496490458316848) (lf 16175177933) (lf 119859653066816))) (node (node (lf 25840603766799) (lf 15906250925) (lf 114363102478534) (lf 1056887)) (node (lf 30238650327047) (lf 133602945163411) (lf 1843401) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 67623924883483) (lf 4353927053985891008550) (lf 13825064995)) (node (lf 1417379) (lf 1745101) (lf 4722875450107926020144) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 8486322024707362447522) (lf 15638012103) (lf 134156727894226)) (node (lf 113811198828687) (lf 11745452175) (lf 114912858284177) (lf 3178773)) (node (lf 101715094462613) (lf 1499191) (lf 4501428942933745811482) (lf 113259898847256)) (node (lf 35736342749209) (lf 11658617006051033448476) (lf 132506789404841) (lf 11677769774))) (node (node (lf 92919001391241) (lf 15637749897) (lf 14698537163) (lf 8121147495)) (node (lf 7674566190327676371080) (lf 106114751783085) (lf 63228026200147) (lf 3178821)) (node (lf 87421711769739) (lf 66524279136297) (lf 6376087631) (lf 119857237147676)) (node (lf 88521357631633) (lf 1581231) (lf 15839543466) (lf 105565599039546))) (node (node (lf 13624500363) (lf 4094009387) (lf 1062963875027697804) (lf 136905574121656)) (node (lf 7748434236364146507923) (lf 8855234388183685070992) (lf 1745107) (lf 3244399)) (node (lf 8043618171440365453450) (lf 106115288604825) (lf 133056343859362) (lf 10604027934)) (node (lf 8265006124671624773784) (lf 12953559225) (lf 7584211023) (lf 133053792796736))) (node (node (lf 43432789794827) (lf 8707709976289488486540) (lf 113813011087502) (lf 1007727)) (node (lf 87421443301511) (lf 8929043885775664726162) (lf 1646745) (lf 113259361976336)) (node (lf 846763051944411276) (lf 549471593488007194) (lf 127008828350631) (lf 15033172003)) (node (lf 1482925) (lf 127007486189767) (lf 132507057660081) (lf 136353267253326))))) (node (node (node (node (node (lf 548875) (lf 133055537627226) (lf 548875) (lf 548875)) (lf 56628540203047) (lf 13893165191) (lf 1990771)) (node (lf 113809185431691) (lf 61026049810471) (lf 62128917192783) (lf 576527830432464990)) (node (lf 12282175639) (lf 7852204085) (lf 16711950537) (lf 133050571571216)) (node (lf 10805829775) (lf 103916399583387) (lf 127008761233574) (lf 16241279011))) (node (node (lf 10134610055) (lf 3825606697) (lf 1646729) (lf 13724904574675183108148)) (node (lf 1187857) (lf 62125695688749) (lf 123709085556881) (lf 3260709)) (node (lf 12416393353) (lf 531455546046595094) (lf 14698561690) (lf 131951596797976)) (node (lf 18143888220177) (lf 12685107357) (lf 136905372803241) (lf 102266795671606))) (node (node (lf 900812294652559497) (lf 10994466657705893576714) (lf 1679437) (lf 2039929)) (node (lf 1204243) (lf 132504104607919) (lf 120410819158163) (lf 3342661)) (node (lf 120407060603019) (lf 66524816023593) (lf 53332555735073) (lf 136349911810076)) (node (lf 123708011454623) (lf 1499311) (lf 1639370194458083372) (lf 12483076154))) (node (node (lf 95118293082253) (lf 7315365933) (lf 4058707078566841499662) (lf 1999084)) (node (lf 99516339658901) (lf 63225878470707) (lf 1728663) (lf 3187075)) (node (lf 3394471143134332141580) (lf 9150418326558640242840) (lf 1892455) (lf 11678277678)) (node (lf 811043) (lf 581699) (lf 13503521126143398363182) (lf 827459)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1646665) (lf 4501537042520553046066)) (node (lf 113810124972175) (lf 495421800352890894) (lf 62128917192777) (lf 8657969249)) (node (lf 12282224791) (lf 12685058227) (lf 1117015867118911640) (lf 10200834072)) (node (lf 720663361889681550) (lf 1548349) (lf 62129454243881) (lf 100067235512366))) (node (node (lf 13355901063) (lf 12416524455) (lf 12175256454401242972170) (lf 16443662549)) (node (lf 79724190736521) (lf 62126769446959) (lf 132505178546321) (lf 3211559)) (node (lf 50029859676187) (lf 35737953558581) (lf 53332555817037) (lf 10940022812)) (node (lf 53328528777233) (lf 12953559213) (lf 1117020816129196200) (lf 119858981978166))) (node (node (lf 10403029131) (lf 11611234443) (lf 7315496973) (lf 576527280676700216)) (node (lf 14161191059) (lf 132503030833297) (lf 16309182611) (lf 3162467)) (node (lf 120409073901723) (lf 106115288719513) (lf 576514084926259232) (lf 100066161770526)) (node (lf 106113677893777) (lf 1581121) (lf 1941709) (lf 136351925076026))) (node (node (lf 918828892453707914) (lf 15906218155) (lf 114912858300559) (lf 16376496316)) (node (lf 1237015) (lf 133603213615283) (lf 1843413) (lf 86871082516496)) (node (lf 103914386186381) (lf 67624059232299) (lf 4353927054535982596166) (lf 12483584058)) (node (lf 1859747) (lf 11953940565911115726914) (lf 62129454063665) (lf 16643981379)))) (node (node (node (node (lf 89070240874630) (lf 16241279077) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 7047028745) (lf 134706483716275)) (node (lf 96217938911367) (lf 11879702695) (lf 114912858316945) (lf 3187075)) (node (lf 252219172996694036) (lf 12685058197) (lf 67626072629275) (lf 102264782405656)) (node (lf 35736342749213) (lf 33539064438813) (lf 108807751488355205353373736) (lf 113261375242286))) (node (node (lf 84122371432583) (lf 11879653513) (lf 14698520779) (lf 16443416757)) (node (lf 97317584773263) (lf 35737416572945) (lf 8855378520966094717072) (lf 3162419)) (node (lf 50029859659787) (lf 35737953558553) (lf 6510338139) (lf 105563585773596)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 15906463915) (lf 131953610063926))) (node (node (lf 13624270987) (lf 6862972516324592599178) (lf 15906513101) (lf 136905641238713)) (node (lf 12013756563) (lf 132504104607889) (lf 7852433491) (lf 3342697)) (node (lf 8043492070650799079562) (lf 136901614297241) (lf 13060754226330580041762) (lf 113260301500446)) (node (lf 123705863905425) (lf 576496490458316832) (lf 16175177901) (lf 123158187999296))) (node (node (lf 43432789811215) (lf 12684992653) (lf 936862535504150670) (lf 1056879)) (node (lf 87421443301523) (lf 133603213598867) (lf 2040033) (lf 102264245534736)) (node (lf 720662262378037388) (lf 549472143847866410) (lf 128108608643271) (lf 13825761358)) (node (lf 1482915) (lf 14228750536) (lf 4722875450107657584688) (lf 126457662455886)))) (node (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 13490512009) (lf 134156727894194)) (node (lf 6420178585566483398790) (lf 11745419407) (lf 132506252353743) (lf 3277077)) (node (lf 101715094462601) (lf 65424767508531) (lf 4501428942383386017818) (lf 119856968712216)) (node (lf 53328528793625) (lf 106115557187741) (lf 136904835915977) (lf 126455514972206))) (node (node (lf 110511187435657) (lf 8560118009301034123400) (lf 120410416439435) (lf 8121147447)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 14698586323) (lf 3195205)) (node (lf 120407194837147) (lf 66524279136281) (lf 6376087583) (lf 123155772080156)) (node (lf 123705863954589) (lf 1581215) (lf 129757540335786) (lf 12482797626))) (node (node (lf 7453250302387237781643) (lf 3020251149) (lf 1695823) (lf 8255332443)) (node (lf 10182981059645553156114) (lf 1466419) (lf 16443416787) (lf 3285391)) (node (lf 8043618172539877081226) (lf 136902151184553) (lf 827491) (lf 126454441230366)) (node (lf 8265006124671624741008) (lf 12953559217) (lf 7584210991) (lf 136352327729216))) (node (node (lf 25840603750407) (lf 1433647) (lf 1712209) (lf 1007711)) (node (lf 100615985504407) (lf 8929061900174174208146) (lf 2039961) (lf 119856431841296)) (node (lf 846764701413179532) (lf 12685107379) (lf 127558852821190) (lf 15033720928)) (node (lf 98967590600866) (lf 113812943986823) (lf 132506990739664) (lf 123159932829786))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354072559706) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 67627817787443)) (node (lf 87420906365063) (lf 495422350444281894) (lf 53331750412305) (lf 8658034801)) (node (lf 10671546515) (lf 4094074901) (lf 15101141145) (lf 136349106503696)) (node (lf 10671579287) (lf 12550824107) (lf 1908841) (lf 16241680498))) (node (node (lf 11208351879) (lf 3288670217) (lf 15638012041) (lf 13724918087123332661300)) (node (lf 44533509398537) (lf 35737416622121) (lf 132505178579089) (lf 3309861)) (node (lf 6789122479188201341064) (lf 531454995955236886) (lf 14698496154) (lf 133051108442136)) (node (lf 35736342732825) (lf 106115557138589) (lf 132506789159081) (lf 105565330604086))) (node (node (lf 1138699) (lf 10994520700901422022666) (lf 6241787981) (lf 66528440295481)) (node (lf 3422724115) (lf 132503030849681) (lf 133604958691475) (lf 3162443)) (node (lf 120409073885339) (lf 66524816023577) (lf 576514084926357584) (lf 10603487262)) (node (lf 88521223381137) (lf 1499295) (lf 1974509) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 11879686315) (lf 4058707078566841466894) (lf 16376496316)) (node (lf 117108525703317) (lf 63225610002451) (lf 1630359) (lf 3219847)) (node (lf 103914654638235) (lf 9150449853405299277976) (lf 65427989127239) (lf 12214255651)) (node (lf 1368227) (lf 614467) (lf 62129856913489) (lf 15435874371)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 7047028807) (lf 4501537042520552914994)) (node (lf 113811198713999) (lf 97318524510375) (lf 62128917192721) (lf 8657969217)) (node (lf 12282159239) (lf 16443154611) (lf 1794139) (lf 10939990040)) (node (lf 1318945) (lf 35738222026805) (lf 66528037642313) (lf 102266258800686))) (node (node (lf 13356032135) (lf 11342766217) (lf 120410416455883) (lf 16443662517)) (node (lf 97316511015053) (lf 62125695688721) (lf 132506252353681) (lf 3162411)) (node (lf 50031738724379) (lf 31339772813337) (lf 53332555816989) (lf 95667980976156)) (node (lf 53330676293661) (lf 12953559197) (lf 1117024664621220008) (lf 123157516910646))) (node (node (lf 13624254603) (lf 12550791339) (lf 14027432139) (lf 576527280676601912)) (node (lf 10403111059) (lf 106114751733905) (lf 133605361344659) (lf 3228003)) (node (lf 120409073868947) (lf 136902151184567) (lf 15101206689) (lf 102265185058846)) (node (lf 123705863938193) (lf 35738222010417) (lf 1941677) (lf 12885450816))) (node (node (lf 1171471) (lf 12685025453) (lf 114912858267791) (lf 16376496316)) (node (lf 30238650343447) (lf 133602810945683) (lf 2040021) (lf 10939924496)) (node (lf 103914654638221) (lf 67624059232283) (lf 4353927054535982596134) (lf 12886237248)) (node (lf 10773348927599370633250) (lf 1679561) (lf 4722875450107926216784) (lf 119860592590926)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 14027399367) (lf 134706483585203)) (node (lf 113810124955783) (lf 11879702671) (lf 123709085573321) (lf 3326211)) (node (lf 252219172996694024) (lf 16443220149) (lf 4501428942933745877066) (lf 105563317338136)) (node (lf 53328528793629) (lf 35738221977629) (lf 136905372803303) (lf 119858445107246))) (node (node (lf 92918464454791) (lf 15637815465) (lf 120410282221707) (lf 1117027414004367540)) (node (lf 97316510998665) (lf 62126769446953) (lf 8855446076609772716176) (lf 3277117)) (node (lf 50031738740763) (lf 66524816023607) (lf 6510338127) (lf 10469531676)) (node (lf 53330676293649) (lf 1581243) (lf 15235375275) (lf 133053121708086))) (node (node (lf 11476885643) (lf 1417261) (lf 14027432077) (lf 16712114361)) (node (lf 14161240211) (lf 7084346957107568115856) (lf 7852499029) (lf 3244397)) (node (lf 8043618172539944263826) (lf 106115288703129) (lf 13060808269526108487714) (lf 119857371365406)) (node (lf 123708011454617) (lf 576496490458251296) (lf 132507057627309) (lf 126456722931776))) (node (node (lf 43433863553039) (lf 15906349229) (lf 114363102478478) (lf 1056863)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 1843353) (lf 105562780467216)) (node (lf 846764701413228692) (lf 549472143847866394) (lf 128108608643239) (lf 14630469667)) (node (lf 1417385) (lf 1630279) (lf 132507057856721) (lf 131955220676686)))) (node (node (node (node (lf 10134560903) (lf 133057014022256) (lf 10134560903) (lf 10134560903)) (lf 8486322021408760414342) (lf 1712329) (lf 134156727763122)) (node (lf 7600770206283894702214) (lf 792729753094504590) (lf 123709085573265) (lf 3293461)) (node (lf 101715094446217) (lf 65424767508519) (lf 120410684874907) (lf 123155503644696)) (node (lf 35736342749201) (lf 12953559227) (lf 136904835915945) (lf 131953073193006))) (node (node (lf 110512261177481) (lf 1400875) (lf 13893197963) (lf 7986896999)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 16309199059) (lf 3227973)) (node (lf 102814874558611) (lf 35737953542169) (lf 6375989279) (lf 126454307012636)) (node (lf 88521357598865) (lf 1532087) (lf 15839346858) (lf 113262180548666))) (node (node (lf 42333143965709) (lf 7315234859) (lf 61028331806795) (lf 8255332411)) (node (lf 86321931657363) (lf 32439284441139) (lf 2007253) (lf 3309941)) (node (lf 1286173) (lf 136902151184537) (lf 860261) (lf 131951999451166)) (node (lf 319523) (lf 12953559201) (lf 7449927759) (lf 13825065027))) (node (node (lf 43433863667727) (lf 61026184060971) (lf 53331750412365) (lf 974959)) (node (lf 10671562903) (lf 1482805) (lf 16711950549) (lf 123154966773776)) (node (lf 1302559) (lf 12685107371) (lf 127558852821158) (lf 15436374118)) (node (lf 1368103) (lf 15503794375) (lf 132506990739632) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209637f82af0f31 0x1e42413c5610b89 0x1bda414c2af0572 0x20a641486f1055a) (w 0x12142ed853708c1 0x17642ed87f49057 0x20be20f83f4905b 0x20c623d841708ed)) (q (w 0x1e72419c63b0ad9 0x1e7a41ac8190bba 0x20d641a85d90bc2 0xf6241bc0730511) (w 0x8142b948398556 0x202c2c488109077 0x20fe1c983d6907b 0x11da420c0530139))) (q (q (w 0x21160478843892a 0x1432423c2b907b1 0x15642be4849883e 0x213627d83f49097) (w 0x213e2c4863b0c91 0x1532428c34707b1 0x21560d188538a72 0x1c0242bc6610d09)) (q (w 0x1a1242cc819091e 0xcdc190485b8bb2 0x217e21d852090bb 0x192a430c2310b5d) (w 0x113c41748638c7a 0x1532432c479105f 0x126c1fa4867836e 0x1b8c36b4869892a)))) (q (q (q (w 0x21b62e286a310d7 0xfb42e2886b0d7d 0x1afe10282868b8b 0xf62435c47d0a99) (w 0x14bc3a0486f855a 0xe4c3a048719006 0x123c0d9854c90e7 0x21de434847290eb)) (q (w 0x1eca432c86508f5 0x207243cc63b0c7a 0x21e643c87b90c86 0x21ee40c820f0f69) (w 0x21f629a85390ead 0x21f43fe853d0eb1 0x68c0cf86fe90ff 0x7ac17a80149103))) (q (q (w 0x1ad637286b49107 0x15c2442c2ad050d 0x162432748878b12 0x222e24983f49113) (w 0xbda446c4170816 0x9b4333488f8616 0x171c2fe489184d2 0x22562e385be9127)) (q (w 0x20ba44bc3af02f1 0x14942a8889989b6 0x18a430f489b8a4e 0x227e2e385b8913b) (w 0x22861d783a50f75 0x228e1de83bb0e95 0x22963c6809b0f55 0x152a453c3af0ea1))))) (q (q (q (q (w 0x51400a48a98a72 0x22ae3b687c10282 0x50c3bcc7790029 0x22ae4558147027e) (w 0x52456c76f0029 0x1db400a48af8efa 0xfb434c86c48edb 0x100c23948b18d52)) (q (w 0x22d624885509167 0x22de283850107ea 0x213245cc43d0fa1 0x22dc3f7484d89e2) (w 0x1e5c04d87ee9177 0x1de404887ee917b 0x22bc04887f0917f 0x56400781569183))) (q (q (w 0x56624883f482af 0x52c00a48c38fa2 0x18f43d548c58292 0x1da400a48c78ff6) (w 0x1f5419b88108ed3 0x1aec1f648c98f5e 0x1d3431e87628d77 0x1d7c2ed87549197)) (q (w 0x7bc34c86a8919b 0x1aa621e85268d33 0x11ea467c0d30a49 0x24445648d189d2) (w 0x23562e985fc91a7 0x16fa469c8d30fa1 0x18e43ed48d7849e 0x18f440848d98fba)))) (q (q (q (w 0x21b40f748db8f5e 0x2376314861c90db 0x1d8a46fc5590b75 0x11e2470c7510d16) (w 0xfe423c48e38806 0x1a1c34787dc91cb 0x1a1c346881091cf 0x23ae2e9860091d3)) (q (w 0x23b63ea86890fb9 0x23b4348868b1021 0x1ebc34487b891db 0x23c6345879091df) (w 0x23ce3ca853f0e95 0x23d63ae85df0ea9 0x23de3e383930e7d 0x23e63a183930f95))) (q (q (w 0x1e4447dc5e30fa1 0x1d8c29e880691fb 0x1d8c29f87fa91ff 0x240e3b280149203) (w 0x1d223bac7750029 0x20723bec77d0a72 0x872482c80b0d12 0x8c4301421d83ce)) (q (w 0x10842d649078456 0x2082484c6010bfe 0x23a6474880d0d12 0x242e20f84230c05) (w 0x11ec20f844f096d 0x1642df44b788f2 0x9a413b85be921b 0x24462038478921f)))))) (q (q (q (q (q (w 0xd960fb81fb06c9 0xdda489c6771071 0x7ec1b1491585ca 0x8cc16b491783ee) (w 0x86e116821a9233 0x22f404689130df9 0x14dc29a87ef0fa6 0x1eb41028800917b)) (q (w 0x24760db89129237 0x5248fc40508f5 0x11e2490c10b020e 0x14ec3fe492388fa) (w 0x1b9434949258fe2 0x249e0f780070d42 0x102494c0ef0649 0x1a4c0034041884a))) (q (q (w 0x123c2f946938d2a 0x24ae19e864c8d2b 0xc92496c47d0be5 0x524457492f867a) (w 0x24ce19a83249263 0xf6249ac38d07a9 0xcdc39449378542 0xcdc3c84939866a)) (q (w 0x14dc3fc493b8f1a 0x14dc3d5493d901e 0x14dc3fd493f8f5e 0x14dc3f749419022) (w 0xc92492c9250a6a 0x12641fa4943840a 0x940678014928b 0x156e0f6855a928f)))) (q (q (q (w 0x252602b80590b81 0x17024a5c43b08f5 0xf624a6c05300aa 0xabc2fa494f866e) (w 0x25463418677091e 0x16ea48ec3371239 0x188c30649538b8e 0x14e43aa49558cce)) (q (w 0x14fc3ac49578a6e 0x10ec4abc9570fe2 0x188c332495990fe 0x25761c983d492b7) (w 0xb94190495f8cee 0x188c1c6866892c3 0x25962e3866492c7 0x1d424b3c2ad0be9))) (q (q (w 0xb943084969866e 0x25b62e185f292d7 0x14a24b7c2af0511 0x524b8c14f0996) (w 0x137c31b477d8efa 0x25d6102828a92e7 0xcf44bbc0ef0645 0x25ee172832292f3)) (q (w 0x25f63cc85390e95 0x14924bfc6230cd1 0xc5c3324981829e 0x1a0c2b949838cd6) (w 0x22bc29b8774930b 0x262616780b8930f 0x17f24c5c49908f1 0xe341eb498d8b32))))) (q (q (q (q (w 0x230429a88be931f 0x22fe492845d012e 0x2002460c3371225 0x1fd24c8c80b0a6a) (w 0x1b1a4c9c80b0a6e 0x26c48146c78dca 0x10ec2944995812e 0x266633b8846932f)) (q (w 0x1c0a4cdc39f0cd1 0xab44cec79f0556 0x20a44ce499f84fa 0x1a0433b8888933b) (w 0x35c0a588ac9343 0x149a4d1c5210a4e 0xcf43ee49a5918a 0x26a60768326934f))) (q (q (w 0xfe44d5c4ed07e9 0x5426589ad89d6 0x14f43e9843d085e 0x10f43e949af8ea2) (w 0x4243a888ad0a7a 0xf1c4d749b1821a 0x1d424d7c76f1362 0x26ce29f89b1878e)) (q (w 0x26be4d789b58fa2 0xfd24d8c5391361 0x13cc4d689b789b6 0x26c44d787d49373) (w 0x26cc23c87d0935f 0xbc27584db105e 0x26be4d780270056 0x26d4017802708f6)))) (q (q (q (w 0x26d626485289363 0x230a4ddc40308f5 0x11da4dec7d1092e 0x270629389bf80a2) (w 0x132c25e88ad137a 0x1f4c29089c38fa2 0x1d4429c853d0faa 0x26bc4d889b3078e)) (q (w 0x26c62c4864a935f 0x11744d9c4ed1379 0xac01784ea938b 0x271c4628528938f) (w 0x14e44e4c7d30ea2 0x1dbc4e287d50a6a 0x26e04d8476938b 0x1d4429e85210fa5))) (q (q (w 0x26bc3b782210136 0x11d24e5c9c51166 0x272c4e6c027005e 0x14ec4e449c5938a) (w 0x1dbc4e287d10a7e 0x27261fc8472938b 0x234e3e8809711a5 0x1f4c04d853d0ea1)) (q (w 0x22cc4e689c30442 0x26bc3b787d1137a 0x1eea04dc4ed138a 0xcf4293814d12c2) (w 0x13dc27a87170fba 0x26bc3d381ff0d02 0x13243ed853f0ea2 0x271404d853b0fa6))))))) (q (q (q (q (q (q (w 0x1f44017847a8137 0x1d4429b84cb11a6 0x1f5429a87d30a72 0x1d444d189c50136) (w 0x1f5429a85390fa6 0x10bc4d5409b8136 0x14f43ea87d31347 0x8841e487510a72)) (q (w 0x26bc3b7840307f2 0xfd24e1c02f0136 0x132c25e88ad086e 0xf2411083ff0a4a) (w 0x1f4c3b7802f118a 0x1f4429f853b0ea2 0x26be04d89af1386 0x1f424e1c4190815))) (q (q (w 0x14e429f87d51346 0x132c27581070ea2 0xfd24d1c9af0136 0x13ac26089c58862) (w 0x14f43e887511242 0x26bc4d187d30a76 0x1dbc04d8055002a 0x273627987d49397)) (q (w 0x14e43ea49cf8a6a 0x13ac08384f30ea2 0x272c4e787d30996 0x26c02a8015135e) (w 0x26cc23c49cb8ede 0x14d43e887d5139f 0x26bc4d187d30a76 0x268e3b780151396)))) (q (q (q (w 0x27324e8c41f08f1 0x27443e889cd8a6e 0x268e4e589af1346 0x125c3e985350fa9) (w 0x27343e88479087a 0x268c4e589af0136 0x14dc45c87d2939b 0x11744e748b98a6a)) (q (w 0x22e43ea89cb135e 0x26aa4e5c09b1346 0x273429d87d3086e 0x26c4d188b90faa) (w 0x268c4e587d09347 0x26c44c89c69347 0x9c4d784791346 0x10d41fa49af9346))) (q (q (w 0x26c4e384bd09e6 0x1f4c29b87d51346 0x26e4d787d10a76 0x16b24d1c3b50cd5) (w 0x26be2fe8601046e 0x1f4a4e5c4df07e9 0x10c421a87d10a76 0x13b427983f4939b)) (q (w 0x1f4429b87d5139f 0x14d44dc87d493a3 0x27344e8843b0fa6 0x273613783b49373) (w 0x15424e8c40509d5 0x14141fa49d3837a 0x275e0fb836693ab 0x17024ecc4cb0a49))))) (q (q (q (q (w 0x7dc2c182550ab6 0xc41e480450476 0x6340a588c5029a 0x26f4252853f0ea2) (w 0x26e404d876f0a9e 0x604293404587de 0x1f4429f87511372 0x26e402284750aa2)) (q (w 0x14fc23987d0808b 0x1142a881850ea2 0x12f44e789b909ee 0x624293409b8992) (w 0x26f429f87511372 0x13dc26480450136 0x11627584bd139e 0x1f443a888d308f5))) (q (q (w 0x13ac29b85390996 0x1164dc80450faa 0x234c26089bd08e5 0x26e429a87d508f6) (w 0x14f43a8853b0fa2 0x11627580450fa6 0x148204dc0d70a41 0x1143e984e31372)) (q (w 0x15440c28476918b 0x1d4429d87d11372 0x26f64d988c50a7a 0x23124edc0770511) (w 0x2692462c9bd0a76 0x1dbc29c8751080a 0x1f4429a87d31372 0x231402287d50a6e)))) (q (q (q (w 0x22e404888d0808b 0x14e43a8876f1242 0x1143ea85370fa2 0x248445c814b0a52) (w 0x1dbc3ea85390ea2 0x10bc23a48b9808a 0x13cc27689cf1186 0x251c06788ad005a)) (q (w 0x14fc29287d10ede 0x1143b789210ea2 0x16429048b99172 0x22e645c88c38a4a) (w 0x22e645c84e50089 0x17c22b8c5870ae1 0x10cc23a48c58b12 0x1f543e884e7139e))) (q (q (w 0x234c3b789210a6a 0x14f43a881070a76 0x26cc02288b90fa6 0x1f4c29a87d50a76) (w 0x19dc2fa40459172 0x125c0ac476f8d06 0x125e387801482b3 0xb7e16f82e3124d)) (q (w 0x1c3e3fd853b100d 0xfd20f8c1f10029 0x14ec3d544a98952 0x14ec38e48b98f5a) (w 0x22c40f748d18e36 0x249e20f85509163 0x19924a3c38d0cd5 0x81419349a589be)))))) (q (q (q (q (q (w 0x26e633b83d89367 0x1e6201fc03f07e9 0x15324dec7950a6e 0x16423d49dd891e) (w 0x149a4efc091031a 0x10ec23949e1886a 0x279620c84ea93c7 0x279e3c680730de5)) (q (w 0x198440f84c91005 0x132429049e98cbe 0x27b631e892a93d7 0x27be0ec84a50aa1) (w 0x186a4f8c6390d09 0x4ac1bc49f38ab2 0x19a413b866493eb 0x27e634583d493ef))) (q (q (w 0x17fa4fdc68f0d09 0x121423249fd85a2 0x107402149ff8bb6 0x165c301441d8046) (w 0x280e09b851a9403 0x2816283850107e9 0x193c15085870c05 0x2752503c34707b2)) (q (w 0x128c25449d589fe 0x2826243854c8953 0x282e1fa84bd0885 0x283637481930e11) (w 0x30c05f801d0085 0x283e20184ea803b 0x1a124dfc059137d 0x18ec3424a118bc6)))) (q (q (q (w 0x16e250ac79d1427 0x28662188a178b9a 0x17ba50dc08d08f1 0x121c2324a1d890a) (w 0x171c3cf4a1f80ea 0x2872511c6871443 0x14bc2a44a258b12 0x28a6241854c944f)) (q (w 0x28ae34285c71069 0x1c42516c22b0439 0x19845154a2f833a 0x28c62ef86849457) (w 0x1cba515ca2b0f1d 0x19a4519c52f074a 0x1b1636283ec946b 0x186a51bc035024d))) (q (q (w 0x28ee2ac8a398c5a 0x28ae3a5853d1455 0x28aa51ec84f0f3d 0x28ae1e3879d0c76) (w 0x20d4419c5891065 0xbc45154a3f8f3e 0x13bc3d184df0c3e 0x28ae51f879c85e3)) (q (w 0x28aa51fc8a30f21 0x28ae27583f70b8e 0x54088809108f5 0x13c451580d109ce) (w 0x186c2a9861f0eca 0xbc427787a30c5a 0x75c45b42f18f2e 0x29060d0854c9457))))) (q (q (q (q (w 0x2884512c5df1449 0x13bc3cc87a30b86 0x290e3ce83f3139e 0x220a522c8570f1d) (w 0x290c3ca4a4784a6 0x1a12178c52105e2 0x16c451c4a43906a 0x1e72178c2f11473)) (q (w 0xa42394a3d947a 0x11f42a34a4988ee 0x1014012847a9497 0x28943d14a4d93a2) (w 0x273c27787950f32 0x171c3cf83f3149a 0x28e4178879d0b86 0x27543cc42f19476))) (q (q (w 0x1e8c2e3879f0d1a 0xbc61f982f11446 0x288e378808d0e95 0xfd251cc4850be5) (w 0xbc61788a3b8b9a 0x2872527c1a30e95 0x12fc1fa4a1d8d1a 0x1b7a178c2f10b9a)) (q (w 0xfb431286c30d96 0x294e242854694a3 0x29562cf820f0afd 0x161252bc4070b09) (w 0x1c42430c57d10c2 0x1e3449d833d03ae 0x29660da854c9277 0x1d2a52dc6290cc9)))) (q (q (q (w 0x248407c8a2f945e 0x28fa490c765002a 0x296a52ec1a1036e 0x10d42904a5f85e2) (w 0xdea531c79714c3 0x6dc3784a65826e 0x29a652e86f094cf 0x1432535c2310b55)) (q (w 0xfb2536c4eb020a 0x256c42746c38d86 0x297c3d182f10d0e 0x1922427c79d0f3e) (w 0x29be2c4863b0d0e 0x28fa131c2630b89 0x1524538c19d036a 0x29d627e8a738e22))) (q (q (w 0x288e0d181b71445 0x26ba53bc493135d 0x1a245224a798946 0x26f433585df06fe) (w 0x12a43ca85bf0f32 0x26bc31d8493089e 0x1e741788a5b0f46 0x1192427c84f07ea)) (q (w 0x1d42334a7b80ea 0xfd44278a6294fb 0x298e0a88528909f 0x213a501c6611405) (w 0x18ec521484f8c5a 0x29fe17886649487 0x16c221484f909e 0x1992540c5bb0b72)))))))) (q (q (q (q (q (q (q (w 0x177c2b64a838c5a 0xe0c13482548adb 0x16e402d866b150b 0x213c46f85590c42) (w 0x17f23b2c76505e2 0xd1c4fc484f8b2e 0x28f651e87a2950f 0x1e8a544c33507b1)) (q (w 0xbf2545ca5b0d0e 0x79c10c42fd83d6 0x8860f382208433 0x95217dc1eb05f5) (w 0x79c10f425583d2 0xbe60f582f8843f 0x223a17bc1eb05ed 0xf344ce488f83d6))) (q (q (w 0x22fe45f887e933b 0x86a4cac0911329 0x7ac542421b83ce 0x9160f08244950b) (w 0x2152312c5630c49 0xf9c21648558d22 0x10ae1f3842a885b 0x164a123c1e1048d)) (q (w 0x157c2ca45938abe 0x189e2b186268b2b 0x822174c1e305d1 0x77c103420983be) (w 0x15560f28554840f 0x27b22abc1e50aad 0x1a3443a49ed8d12 0x277634689dc90eb)))) (q (q (q (w 0x152243ec8bd10f9 0x14dc2a648bd8d22 0x282629f8a08951b 0x17ba512c68d1449) (w 0x14d428c4a8f8bb2 0x29f629f8a7c9523 0x1532549c6891111 0x1a5c0034a958d16)) (q (w 0x1a5e35081ee800f 0x7ba350c6a303dd 0x1a9c0f746a38d4a 0x1a9635e83ec83df) (w 0x17921f6c6c107d9 0x1b9436645e58db6 0x1aae37286aa8d4f 0x1a92357c6e50d5d))) (q (q (w 0x1b8c36746a58dce 0x1b0637186d28d7b 0x1a8a350c6e30d41 0x1b741f646a38dba) (w 0x1a7e365869e87db 0x1aca361c6cb0d85 0x1ae400346b38d72 0x79e0f38014800f)) (q (w 0x520fac1f50029 0x7a400a41ed83da 0x7ae0f5801483d3 0x520f9c1f30029) (w 0x1d2400a46b98ee2 0x1b363bf80148d97 0x52367c7870029 0x1cb400a46d38f06))))) (q (q (q (q (w 0x1b763c580148db7 0x7f200ac6ef0029 0x440fe400d801a 0x4e00981fc8023) (w 0x155a0fec3eb0aa9 0x15740fe455587d6 0x15562ae855483fb 0x27fa2abc63d10b9)) (q (w 0x14f450146e38a6e 0x1b9e2ee88848dcb 0x25e2377c0571219 0x684504472d8c7a) (w 0x1dc631d8a928e93 0x1d941fa84dd0cc9 0x26bc51e477f85e2 0x184c2dc844f09ea))) (q (q (w 0x1d943bf82f10c46 0x13d44d7478394fe 0x1e0c545879f0946 0xbda3c1c77f05e2) (w 0x16140fd8787842e 0x7ac1c3840904aa 0x24ec431438781b2 0x16142c382170f1a)) (q (w 0x133427181e90afa 0x187431184f50f46 0x113c02d8551070e 0x16e43b288df136e) (w 0xe1e3c182f10ab2 0x18043d183e111e1 0xe1c545879f09ea 0x1d944db844f0aa2)))) (q (q (q (w 0x1e0c17885590b72 0x4400681ea870f 0x1e2e2e986648f07 0x26ba42ec4f50f45) (w 0x18a430d48638ba6 0x187426e8620910b 0x24361a383d491e3 0x154249dc48914f5)) (q (w 0x280e25289ff839e 0x1a12504c9370c01 0x344814a7b8c7a 0x56a53fc0110026) (w 0xe7c3354a8b8016 0x166c13782d69527 0x174c2fe86010cd6 0x4240878902952f))) (q (q (w 0x2a6e1c689f89533 0xee43c64a9d8cd6 0x2a8620484ea953f 0x1a12551c59711a9) (w 0x2a9e31c8aa58cba 0x2aa61ac835d14fd 0x1a12555c5c30bdd 0x13743344aad8bb6)) (q (w 0x2ac61d28668955f 0x19a24f8c9f10f45 0xd1c4444935926a 0x2ace2e38a809113) (w 0xf5455ac9630c99 0x2ae6556879e956f 0x147c4df8a491205 0x2af632f86849577)))))) (q (q (q (q (q (w 0x199255fc3af02ed 0x19745564ac18c62 0xc5c3354ac38c72 0x2b1e18b8636958b) (w 0x5f40bc80c901d1 0x2b2e01484ea9593 0x2b1e3328ac70cd5 0x21543a54acd88aa)) (q (w 0x129c53383d6959f 0x166c2ff85fd0542 0xebc1d9879114fe 0x1994335862f071a) (w 0x299e297872f0ba6 0x29fa568c1af1179 0x17f4300859b04de 0x18bc335854708fa))) (q (q (w 0x184c4b24ad38f16 0x28ce519866a95ab 0x29fa56bca530f3d 0x17f44b2859b0c5e) (w 0x16ec227824b135e 0x2b661788a810b72 0x17fc2fe82d30965 0x117c2a34adb8b36)) (q (w 0x1e8a22fc6850a2e 0x19744f845179586 0xecc56d8a7e93e3 0x19aa561c63507e6) (w 0x1cbc3c88adb875e 0x184256ec1970346 0x9bc3354adf8aa6 0x113c12a860115c3)))) (q (q (q (w 0x2b642dd85b90872 0x1e7c2ac82f11502 0x1e542ef85db0f3a 0x2b5e56b879895c7) (w 0x2b963ca85170f3d 0x2ab2573c2f10f41 0x2b745464ae98cc2 0x18f43c683c70e96)) (q (w 0x2b9c519878f15d2 0x1e7c2428ad715ca 0x2b5e3ca87a30f32 0x171c572c9a5158d) (w 0x1e72575c60515d3 0x1e8c342863b15a6 0x2b4e17889a507ea 0x1e3c56c8ad50ec9))) (q (q (w 0x1e845718ad30cc2 0x1e5c56b879915d6 0x19845338a1495a7 0x28cc4d2878f07ea) (w 0x2bac3d08ae315ce 0x1e8c3cc8ad715a6 0x16642be4a158f2e 0x183256ac3ff15a7)) (q (w 0x166450a4ad78aa6 0x15042a3847d0bfa 0x1e7c287845d0b8e 0x27c42ef879d0a2e) (w 0x19ac1f88ac295c7 0x1e742e38ac70cca 0x14bc39789f10bbe 0x181428b879f15c6))))) (q (q (q (q (w 0x15f228bc54108ba 0xfbc54049f187fe 0x2b8e2ac8ad49587 0x2b9e20d84170bf9) (w 0x2bb630084210bfd 0x1612577cae305e1 0x13344818409042e 0x16e454087650872)) (q (w 0xfd2578c55915c6 0x294c5104af38ba6 0x28c42ac879c9443 0x11743b283ef1502) (w 0x117c25c87a10a1e 0x2bc222fc5171442 0x1e7431e878d15de 0x1e7c22f87a30c76))) (q (q (w 0x143c28b87a114a6 0x15642dc445f88ba 0x193c18286249443 0x18b425f861a860b) (w 0xc16182864895df 0x1e7453385591565 0x1e7c3d0850f08ba 0x28c422f8517155a)) (q (w 0x2bc6317861c94cf 0x168453f8af585d6 0xffc2ac884b0b9e 0x1e84178879d0f42) (w 0x18f43c6863b0a2e 0x160a28bc7a314ce 0xec453f820f0b42 0x19ac3ce83ff0766)))) (q (q (q (w 0x143c2a08a1495ef 0x18f43c6851715ee 0x14bc3978a670c76 0x117e3d1845d08be) (w 0x145e0cb81af147d 0x28562648ae30ec9 0x28fe2e484350b71 0x1e743cf8a1515d1)) (q (w 0x117c3cb85df0bb6 0x299e1d38010942b 0x28ba571c4530175 0x2486490810b0206) (w 0x2a8250aca150d09 0x15643104a2f821e 0x164517890301aa 0x1e8426485210a4a))) (q (q (w 0x18f431c879d0f1a 0x1e5c3d18a150c76 0x112c131445f88be 0x98e2c485ef0bea) (w 0x1b5250ac2d507c5 0x108c42546d58d32 0x2bde3b28aa187fe 0x26d257cc26904a9)) (q (w 0x11042934afb828a 0x214a57fc15115fb 0x29ba580c485033a 0x21c0c64b038c46) (w 0x1cbc37880fb027a 0x29c40d781b70e22 0x228c3c8874b031e 0x149c02b85c0960b))))))) (q (q (q (q (q (q (w 0x15fa584c441160f 0x19aa585c5850836 0x12142a64b0d8702 0x2b62588c79f161f) (w 0x171c4b286131586 0x1e3c1e18ace9587 0x1e3c1db87910cbe 0x2ba43cf84850cbe)) (q (w 0x1d2a567c45f0f42 0x240c242810b10a6 0x224c06789210f3e 0x106420f842309d6) (w 0x224c3cf49218eca 0x1644904ad9890a 0x2b3c26485250a42 0x107c21188929243))) (q (q (w 0x2c4e3038322959f 0x12142a3852b04c5 0x1034567879d0f3e 0x1e4c3cd876515ee) (w 0x151a131c7a10f2e 0x1214330878f1466 0x98c561879f05e2 0x19743d087a30cf6)) (q (w 0x24843cb86610f1e 0x18723cdc45d08be 0x29fc57bc62f05da 0x212c54085a10b9e) (w 0x2c561f7855907fe 0x170c33286131501 0xfbc58a879d144a 0x98c561879f0f36)))) (q (q (q (w 0x1e3c33d87a308ba 0x1e5c32e87a10cc2 0x36a131c45f1242 0x12a42a8445f81be) (w 0x2b1a490c4ed0f37 0x2b0e1f98a258b9a 0x26aa58ac5d3158d 0x98c3cc8ac39586)) (q (w 0x2c5e131879909e6 0xe1a58cc5990ab5 0x1e6458b8b1b89e6 0x26741ec426384c6) (w 0x2c761e1878e962f 0x2c7e35086b10489 0x28c2590c4850a95 0x149a518c79d0c7e))) (q (q (w 0x9bc1da813d105e 0x17f42ff86310c66 0x171c4b285970cd6 0x1e343208ab90786) (w 0x98c3a588a3078e 0x2c8e3cb87a11462 0x15fc2be802f0431 0x2c8c32f8b1c964b)) (q (w 0x17f258ec7a10e96 0x16e2591c5c9094e 0x168c1fa4b278b92 0x13e427783f49653) (w 0x2cb602b82549657 0x17462dc85c10ba2 0xfd24f8c59d13e1 0x2cb2285c50b0a06))))) (q (q (q (q (w 0x243c3354b2d8712 0x2b744354b2f8b9e 0x2b762e385970bfa 0x2cbc2df86ef04a9) (w 0x10d44f085cd077e 0x2ab4320878d1656 0x98c3d08add0f3e 0x2cbc59685c095bb)) (q (w 0x1e8456e8a30965b 0x2b763cb8b1d0f32 0x132c58ec1410a49 0x2cce16e83289663) (w 0xd2e319834b0cb5 0x19aa50bc435142d 0x2cde2e78b358746 0x2ce631983a10cd1))) (q (q (w 0x2c32596cb2d0a4d 0x2cac586c9e10b9a 0x2b7432f878f04c6 0x98c27a87970f42) (w 0x2cee1d9866a95bb 0xfcc4d54b3d8b9e 0x15d42dc49ab87e2 0x2d062548892967f)) (q (w 0x2d0e1d883b314fd 0x1cbc5a18aab0cdd 0x1e7c2428a530a5e 0x161c32985970b3e) (w 0x98c33f879915ba 0x1bc45918b1094a7 0xf1c538874b0e92 0x1c4459586410f1a)))) (q (q (q (w 0x294c13187a109fa 0x2cf43974a538f32 0x165c55c4aab8a5e 0x98c3d08add0cba) (w 0x2b6623e8ad89573 0x13f43888a710a99 0x294c55c8ad904c6 0x2b7432e8a310f32)) (q (w 0x12a446a4a318f42 0x98c27a8a3091ab 0x294e26786209463 0x297a55cc5cd14b5) (w 0x98c5188a5f89f2 0x28c60da88bc84c7 0x14bc3348b430e5d 0x2b76228852095b3))) (q (q (w 0x2c462648b2b14b6 0x27c25a2c5d50ccd 0x2c9c41a49f18ab2 0x2d1e21888b30ab6) (w 0x19925a4c4db10bd 0x18fc3ce88b308a2 0x83c5978a7e9697 0x100c1a585830862)) (q (w 0x18fc320879d0f1a 0x9525a6cb2b0f42 0x29d43cc4b4f86fe 0x2d4e136825496a3) (w 0x2d5604580851205 0x199a5abc63107e9 0x137442f4b598b9e 0x2b0656083f496b7)))))) (q (q (q (q (q (w 0x29ca552c8351549 0x28941fa4a73909a 0x2d7655387a0944b 0x29ca5afc4dd12c9) (w 0x1e8c5ae8a4b168e 0x11da525c2630f2a 0x10fc2e0805380a6 0x1e64525879694e7)) (q (w 0x136c5124a4b96a2 0x2cb25a3c41f10be 0x2d1c21d88b30ab6 0x292c5a882630f2a) (w 0x2cb62ad889e9497 0x2aea593c431164d 0x10ec42f852701ae 0x2d1e217884c9577))) (q (q (w 0x2d461d683a914fd 0x2d7639783af0cd1 0x11da5b0cb510cd1 0x131c1fa4b638852) (w 0x101c1fd89030eca 0x293e527879096cb 0x28825b3c3b9078e 0x2bbc17883f50862)) (q (w 0x1e8a4f8c55913e2 0x293a53ac79914ea 0xf2a527c3b70786 0x2d760bf819716ba) (w 0x21825b4c43d13d5 0x15644258b6b8846 0x29d43228b6d8806 0x2dbe13187951496)))) (q (q (q (w 0x1d2c0cb8b1d0e5d 0x2dc65aa808d099e 0x20d42a48a4f1489 0x11da522c79d0c76) (w 0x1bc45b88b738876 0x15242a3847d091e 0x1e5c3cf82630f2a 0x1e6453a8b6f148a)) (q (w 0x10fc23b4a459496 0x210e218884296df 0x165c45984510bf9 0x10c42394b718926) (w 0x2516249894496eb 0xfd24e4c4991391 0x2dde2e38acf134a 0x16125bcc26f0ccd))) (q (q (w 0x131c23c8903004e 0x2c9c53983f516ca 0x2d964d787650ab2 0x27f25bdc30d05ed) (w 0x2bbc1fa4b7d8b36 0x2d962e38b6496ff 0x2d5426680f909d5 0x12845b24b8188f2)) (q (w 0x2e0e186866896cb 0x152452e8b650de1 0x2d9613187950c8a 0x288c3c882d51215) (w 0x1bc41fc849908f2 0x29d45b2854914ba 0x1e641318795148a 0x11c42914a459496))))) (q (q (q (q (w 0x101c23d452389d6 0x131626285249497 0x160a53ac21714ad 0x133c58e4b65842e) (w 0x85c2038582970b 0x19bc22a8b4a970f 0x2cac329859f1686 0x18fc3d1879d169a)) (q (w 0x13425a5c7a10c72 0x945078b4d89b6 0x22cc23c80551206 0x2a7c3c84b898806) (w 0x179c3278347067a 0x21343d187110d0a 0x11f445984311656 0x1cbc5a5879f0a9a))) (q (q (w 0x98c3ca8a450a5e 0x1e643cb87a10cba 0x2e2e1158582953f 0x19ac5a1859b0bfe) (w 0x137c3374b8d8b8e 0x1cbc5c68a9e971f 0x1e6452287970a5e 0x2a7e13187950806)) (q (w 0x2e3606b80cf141d 0x16e42dd843f04a9 0x2aae2e38aab1466 0x1e8454f855b154a) (w 0x1e5c297872f1696 0x98c3ca8a450f32 0x2dae5b5857c953f 0x2aea58ac3f31629)))) (q (q (q (w 0x1e54435c79910d6 0xfd254fca9f04c6 0x27c45b64b9188aa 0x98c3ca85591556) (w 0x2a7c3cc8797148a 0x18ec52f87a293e3 0x1e8c537879e94bf 0x28cc31186290b8e)) (q (w 0x1e64330878f146a 0x1e3e3ce8a9f148a 0x1d942d384991125 0x259433586131686) (w 0x14bc3978aab0b8e 0x20d452f86848ecb 0x1d944f8879d0f1e 0x1e645228a9f0f2e))) (q (q (w 0xc123c7c2630f2a 0x28f2182c6c30dbe 0x1e3a3cec6230c52 0x1e3e131879510d6) (w 0x21ae1318b890f29 0x142c4f8c35712e5 0x5f406780ad024e 0x1c442e680df02ee)) (q (w 0xebc0ce866b0cd2 0x288c04687910e96 0x98c3ca886b11c6 0x14bc397878f031e) (w 0x29a43cc8a450f2e 0x1c42056c7990f1e 0x2b424a8a71109a 0x98c3ca87990f1e))))))))) (q (q (q (q (q (q (q (q (w 0x21ae09c818c815b 0x1e643c780ad14d1 0x2d2c55287a0815b 0x1e643cb852f0e5e) (w 0x2b41318795148a 0x2ec11a8b42815b 0x1144229866b017e 0x11e41fc84f107ea)) (q (w 0x125442648e388ee 0x1c442018b811467 0x1e543cc878f14e2 0x126c3bf4a3584c6) (w 0x288c060477f892a 0xec2f987910542 0x19a456c85c3075e 0x29c4388879d0cca))) (q (q (w 0x63c3bf8a35106a 0x2914297872f0a8a 0x98c3ca87990f1e 0x1e3c0568a690f3e) (w 0x238a056c7990f2e 0x12845388711031e 0x1e5c297872f015a 0x1e3c1318795148a)) (q (w 0xd7c4f845458f32 0xebc16a866907c6 0x1e542a28a230f22 0x14bc397818f04c6) (w 0x29c43888a450f2e 0x1d943cc80ad0f1e 0x1e5c0568a5d0de2 0x29143c782630f2a)))) (q (q (q (w 0x2aec3ca40ad8f32 0x2d722a2c0ad04c6 0xfd45b388a316b6 0x1d9621e89028de3) (w 0x634582852701ea 0x1e441e581a3027a 0x151424a849b0de2 0x1c445278b67031e)) (q (w 0x2b4131879514e2 0x2afa2a2c7990f1e 0x2d543c8814101be 0x1c440c785451446) (w 0x1e64056878f14e2 0x145c39782630f2a 0x1e6453487990f1e 0xe9c0b940ad8f1e))) (q (q (w 0x145e27a80ac84c7 0x26ac51284f30159 0x2b458d8517015a 0x16943298b60815b) (w 0x151631986688a2f 0x17541688a7f16a2 0x1e4428b85fd0c06 0x1e7c34487a30d22)) (q (w 0x174c5ab46f18d1a 0x2d42397c66b0cd2 0x196a3bfc66b13fa 0x17541fa8aa909be) (w 0x107c28b877f0ba6 0x1a243d186910f22 0x1e64378868d0f3e 0x1bc62e686648a2f))))) (q (q (q (q (w 0x1a1c42e477f8ca6 0x1e3e05685170f3e 0x2b0a3cec4f50a2d 0x19a242ec423070e) (w 0x174c4e748e38c5e 0x217642e85fd1357 0x21724f8c62f0ccd 0x1e3c05685170f3a)) (q (w 0x217627684a88f3b 0x2b428b878f0f3a 0x145e24889d4815b 0x174c33286530bf9) (w 0x1e762a9856e8f1f 0x288e21182370b5d 0x218251ac5870be9 0x100c43c4a3d8ab2))) (q (q (w 0x293e09c8768948b 0x14a252ec23f0511 0x148a52fc43b099e 0xd1c3dc45238996) (w 0x29c6297854a94d3 0x11ea54fc5590b81 0x2a964e884050a3e 0x274420284db10c9)) (q (w 0x293e09d8a4e9553 0xf5a555c2b907ad 0x4cc0034abb855a 0xa9c34b41318262) (w 0x14bc56841338546 0xe3c19f83d4957f 0x2b6625388ea95a3 0x2c1615182a703dd)))) (q (q (q (w 0x1da2422c4311089 0x1ed258dc0130022 0x108c20f85db1126 0x1bcc0d089dc9687) (w 0x2294047874d1697 0x17743c687ab0d06 0x2b3c3da87ab08f2 0x22965a1841f0832)) (q (w 0x229645284f30f5d 0x259258dc00d1635 0x2d464498b438ca6 0x177c3d54b5595d2) (w 0xa5c2d8860096af 0xfd426f84db0c36 0x229423984790862 0x1e342ef87ab16aa))) (q (q (w 0x1e325aec7b30bc2 0x237c3d5828f0bc6 0xfd42e48b270c02 0x2d742ac858515de) (w 0x1eaa147c8a516aa 0x26925aac5db16ea 0x1ecc14e85850b62 0x11e42ee878d0bb2)) (q (w 0x1eac5aa83f508e6 0x229414787b50bb6 0xa761e4874c851f 0x129c37986750e92) (w 0x176c3da84a30f5e 0x2d562f1878d051e 0x137c2ed89650f69 0x2d564528b5507ea)))))) (q (q (q (q (q (w 0x1e9a5aec8550f4d 0x137c4b24b6190ce 0x22942498b6787ea 0x2db65aa87ab051e) (w 0x1ed42ee83c90f19 0x29043794b6d96da 0x15645774a418942 0x12545a587b49703)) (q (w 0x229434183f50926 0x1d345aa87ab051e 0xa3c0ac87af16da 0x2d725a5cb550f56) (w 0x1ed42ee878d0776 0x2d2c27687af08fa 0x29041478b6d0e9a 0x1d345a584ed0f5e))) (q (q (w 0x19d45aa87ab16da 0xa3e147847d0d06 0x1802520c09308f5 0x124c2e485bf0522) (w 0x17642f087b50f1a 0xa3c20184310f66 0x2d565bb87b49697 0xa3c20187b30bb2)) (q (w 0x26c2934b4b9696 0x2d764a383d68137 0x19a25b6c3b10cd1 0x2e4e1fa8b8989be) (w 0x2e5627f88d513a9 0x129c1628b610de5 0x172442785ff08fa 0x178c3c686830cea)))) (q (q (q (w 0x1ecc2cb8b950f5e 0x1eac2ed87b50bbe 0x219a5b0cb2b1696 0xb1c3d386f3090e) (w 0x8342bf42c5858a 0x1ed44528b6690cf 0x22965a587ab0bb6 0xb142ed88eb0f69)) (q (w 0x178c3c686830cea 0x17fa5b3c5db0f6a 0x2d9c22782c5167e 0x1e3445285c9051e) (w 0x1ecc2ed87b50bc6 0x1a0c5a587ab0bbe 0xa442ff42c58cea 0x22962dc85bf0aea))) (q (q (w 0x1ecc14888df15c9 0x178c3c68b610bbe 0x273a59fcb4b0f56 0x2cfc3008b61889e) (w 0x176c3da82c50f5e 0x1e344528b4b0f56 0x1ecc2ed87b50bc6 0xa3c5a587ab0bbe)) (q (w 0x1eac2ed87b50b8e 0x127c2a8428f9696 0x22963488684858b 0x2ec05f82350839) (w 0x5e4064817c967f 0x8ec213801c8193 0x9cc335401d8186 0x8c410f4b4b84de))))) (q (q (q (q (w 0x22c0428768843f 0x2e5621183f496cf 0x1aa5cbc26f0c01 0x9d60ba817704ea) (w 0x2e661ab835b1635 0x189618086df0c49 0xcd446484fd0e3d 0x124c4a8875e8dbf)) (q (w 0x1bb44be83f50b0e 0x26425e841f0b06 0x1df452680270116 0x22cc201847b00a2) (w 0x14e443f8957171a 0x25f620f8b9092a3 0x156c526c9e30b72 0x2e6e0d6872a9723))) (q (q (w 0x11d25cec4bd0a41 0x11e223ac4050116 0x29ca5cfc4050116 0xfe43be83f508aa) (w 0x25644ab85b9080a 0x132425e855b149a 0x255c4ac885f0996 0xc3c17d4a4d90fe)) (q (w 0x29362b28a4c9743 0x2e8e43f89590a41 0x149a5d2c2b90be9 0x1d743ac895912a2) (w 0x24224a8c87f149a 0x112526c1f7057e 0x15945c84ba793f2 0x21fc25e851f0992)))) (q (q (q (w 0x2e464ab8ba309c6 0x2e444058a350b05 0x264013808b104a 0x11cc028847d0efa) (w 0x1a0c33b851f10ca 0x132c4a8853912ae 0x2e8c271887f097a 0x21fc4ac85268efb)) (q (w 0x1a0e341828a904b 0x24a23bec77d1049 0x27244454825867a 0x20344ac888b88e6) (w 0x14e44ab84e30efa 0x21fc5d184bd12a2 0x21fe22784b28efb 0xc8a4a8c33507a9))) (q (q (w 0x42c4574957866a 0x272606881ea92b3 0x188430d830f05ed 0x2e4644c8478946b) (w 0x25425d1c9330089 0x270c27549518726 0x18825d5c4cb1753 0xb944078bad8992)) (q (w 0xc3c3104baf85ba 0x18825d8c4c90c36 0x2ec62648bb105ee 0x261a4abc68112ad) (w 0x24943be814b0292 0x2ed61e4877c9767 0x2ede08581070ef1 0x15f42c282310431))))))) (q (q (q (q (q (q (w 0x20141728adf1773 0x219445f8097099a 0x1a0450784b909b6 0x100c5da877d0cfa) (w 0x11ea5ddc7ad124a 0x2edc0c58bbd887e 0xf1c1e187c11776 0x2eee492877d0806)) (q (w 0xaac40184a10df9 0x6d45444bbf855a 0x113c5df884d0e3a 0x1c725e0c47b08f2) (w 0x247419a880709fa 0x23437e81b71226 0xef402286771782 0x1bf25e0c3c70f5a))) (q (q (w 0x11da48ec08d123a 0x2f0e44689af08a2 0xab443785430edd 0x24745e188030b12) (w 0x13c427e8807066e 0xfe42028677109a 0x16b411d80c08a87 0xaac5df86030dfa)) (q (w 0x222440189b90542 0xcd43408677100e 0x11dc2298b3e8b5b 0xf641558bbf0dfa) (w 0xcd443e85ad1656 0x19dc2a1871d036a 0xf1c3d683bd008a 0x6322d6cbc107f2)))) (q (q (q (w 0x16b43be487d8276 0x2ed43cb87fd124a 0x1c722d6cbbb1322 0xef43be4889836a) (w 0x2eee0d5883e923b 0x1a0a22fc4cd08bd 0x23437f82ab00de 0x2474022877d124a)) (q (w 0x2ed42d685350f32 0x13344b5880e8d07 0x2ee450785530972 0x1a0c102880b0806) (w 0x1e64492867d0d02 0x1f0c1e387af176a 0x2c2d685350786 0x1eba341c77d020e))) (q (q (w 0x19dc1e946df8dbe 0x9e40364bbf8726 0x180423b80bf08a2 0xaac40686ff0942) (w 0x1b7c5df82a1055a 0x1a0c0c681390e7a 0x1e64492800f020e 0xf1c48e8045176a)) (q (w 0x14d43be83c30f86 0x26fc45746838b5a 0x1bfc5dfc4a1173e 0x2f0e15682ab101a) (w 0x11e44df8405115d 0x2f1e26d89d0978b 0x1cf40d586df1371 0xfd45e388af0276))))) (q (q (q (q (w 0xf1c5df86ff0926 0x1e6448e80451786 0x6345e2841f176a 0x14d434188bf0efa) (w 0x1c7a5dfc9250b5a 0x1b7c27e89b9034e 0x4ec39e876f107a 0x11f448e80451786)) (q (w 0x1a0c45f818d178a 0x2ed43cc8565124a 0x2efc406877d078e 0x202a3b7c5ad0a6a) (w 0x22bc4ef876f0806 0x14d4492877d1552 0x1dbe34188bf0b5a 0x26e24ccc1b11331))) (q (q (w 0x26e619a82ab0362 0x1a0420189431321 0x3b45da8799124a 0x1dbc07f871f066a) (w 0xf1c3d7891d008a 0x24762d685350efa 0xaac40684a10dfd 0x24745de4943855a)) (q (w 0x22fc3b7810b115e 0x24942d685350d06 0x52c49845ad8efa 0x1f0c5dd873c8d07) (w 0x22fe21d85268edf 0x25c488491d8b5a 0x24c621d8a48924b 0x2ef63be85ad0d06)))) (q (q (q (w 0xfd25dfc67707ad 0x125424d8bc39692 0x250c5df81ab0dfe 0x1f0c39e8393177a) (w 0x16b43be814d027a 0x247648e8bb50f32 0x21c04089d9115d 0x26e449f4bbd8efa)) (q (w 0x2ef437f877d078e 0xf4a4dccbb50f32 0x1b7c27e8941156a 0xf1c1e686810cee) (w 0x2ef437f82ab0efa 0x26e438f8bb50f32 0x149a4dcc5ad123a 0x25ec49e4ab580aa))) (q (q (w 0xf0c3e186810992 0x3fc38f833501da 0x2ef63be83c7127e 0x2ef4294c4410a51) (w 0x6340858107130e 0x1df448e85ad1372 0x8143408984930f 0x154c5d78376930b)) (q (w 0xfdc2048993130a 0x2ed43cc867d09d6 0x245449e4985927e 0x1cf41c989850992) (w 0x4a409e8bb3030e 0xf0c49f87c3130e 0x16b43be867d078e 0x2d4c2dc467d923a)))))) (q (q (q (q (q (w 0xef43ea491d8b82 0x1df233ec77d0cfa 0x108c2c149858312 0x2cac49c8912930f) (w 0x6dc2938435109a 0x1e542d680870df6 0x1141e3893f176a 0x14dc3be8985077a)) (q (w 0x2ad43ba49938cfa 0x14dc4c285ad0996 0x16b429289930cfa 0x41c24b4985930a) (w 0x26e620185849327 0x2444ca89130029 0x244e3be8097011a 0x1b720c5c18b0ef9))) (q (q (w 0x244c19b899589fa 0x23400a867d036e 0x2d4e3be8091012e 0x2d4c5d7c3bd0089) (w 0x261404b80910ed2 0x24424b83c70efa 0x2d4e3be8985012e 0x2d4c291c1490a45)) (q (w 0x62c3be89850b5a 0x261429185ac96a7 0x244a0c5c18b0efa 0xef43b48045066a) (w 0x1df404b8091078e 0x2d4c0c580150366 0x2614048808d012e 0x125a0c5c67d0efa)))) (q (q (q (w 0x148e19a8337132a 0x1b6c29181af12bd 0x2502291c7690eda 0xcd419b871b09fa) (w 0x1efc39c81af12be 0x14dc2918aa5127e 0x4f41e183c70cfa 0x1142d6818d0296)) (q (w 0x148e3be818b077a 0x149a489c3f70ae5 0x2e8a4a0c43d0296 0x1da41028681077a) (w 0x79c0f685850d9a 0x61c29246819282 0x264c076868109d2 0x42c4a0810d01fe))) (q (q (w 0x61e08589411206 0x1492340c3ff07e9 0xb9449e89038992 0xf0c02287bf12ae) (w 0x2ecc49f871b077a 0x43407f810b030e 0x2ed43be852301da 0x61e33e85370b5a)) (q (w 0x61c0a488cf0319 0x61e2d6877d0316 0x17020c5c4031771 0xabc14345238876) (w 0x19f62a985728b5b 0x6060c381810ef9 0x1df249ec2af0de9 0x125a4a0c1870306))))) (q (q (q (q (w 0x14942658aa90d52 0x2d1c29349578e3a 0x2616357869692bf 0x15ba4cac2ad1511) (w 0x10f43b44aa58b0e 0x149455485270996 0x14d43d68183078e 0x6041e381870f5e)) (q (w 0x14d437e4b478efa 0x14d438e4b538dfe 0x63c5444ba38e3e 0x255e287895f12ae) (w 0x61c0c786771329 0x257e3be83bd008a 0x1dbe33b85350edd 0x1dbc3fe85431781))) (q (q (w 0x2e8c0dc81bf16a6 0x19dc156895712be 0xf0c5a38565030e 0x6044a083bd008a) (w 0x132c3b245438efa 0x2aa43cb85250a4e 0x25042a187990a6a 0x22fa2a1c181176a)) (q (w 0x14d43d647658302 0x2264507476f8f5e 0x100c4dd84791282 0x150e2a187651322) (w 0x100c4dd8b91141d 0x136c27188648ecb 0x203429a88029133 0x223421884769283)))) (q (q (q (w 0x2aa42a1894107ea 0x22644f284eb0eca 0x137c49c89348a87 0x19dc2a184f109de) (w 0xf1c3b78187031e 0x150e3be83bd008a 0x150a3b7c4030b05 0x60e3be81870306)) (q (w 0x6040c188990a49 0x1141e386de8303 0x19dc1ec877d077a 0xef40228187031e) (w 0x254439e41838efa 0x1bfc0df81bb0e3e 0x19dc3e181830556 0xf0c5da89bd031e))) (q (q (w 0xef402283c7127e 0x1ce20c1c77d030e 0x6fc0dd871b12a2 0x150e0c782ab0df6) (w 0xe4c38d81b90e71 0x150c1ec83d7066a 0x19dc0c185370f7e 0xf0c5da89bd031e)) (q (w 0xef402283c7127e 0x6060c0877d030e 0x270a0c1c14913b1 0x16122a1c4eb0052) (w 0xa2236fc0270052 0x29742df4899855a 0x24fe21185a8926b 0x244a4a0c4711239)))))))) (q (q (q (q (q (q (q (w 0x6140c04957840a 0x149a0c0c1870efa 0x11f45b14187827a 0x257e102880a8efb) (w 0x14924c5c3fd1315 0x2abc2924991899e 0x270e2cb857e937b 0x19a2557c2ab07ad)) (q (w 0x2d1e314861d06fa 0x2d1c4478b950cb5 0x18a430e861b01b2 0x223e31486f115de) (w 0x2d1e2dd84510b81 0x176c34784891749 0x1dc03f86ec96a7 0x1d5403986fa96c7))) (q (q (w 0x13d40c04b6396c6 0x2e5624485f49723 0x2c3a4afc95f0f5d 0x68437b4ba38d1a) (w 0x28725d2c7d50ea2 0x4ac3a04a1d8bb6 0x16ea5d9c7c90ebe 0x1fc3a84bb58b96)) (q (w 0x343674bbd8fa2 0x343b64bbf8022 0x1b2a5e0c0130022 0x2f16009800d0022) (w 0x3400880131159 0x2f2e2ac85849793 0x29325e6c5590afd 0x173c2dd4bcf8baa)))) (q (q (q (w 0x1fda5e9c24917a3 0x1f625eac487091e 0x289c3e04bd78ee2 0x1a40614bd98e66) (w 0x1f0c297873297b7 0x2f7e2e385fe97bb 0x2f862a8845702f9 0xfd25f1c4cd1751)) (q (w 0x18a43334be58982 0x30422b806c97cf 0x12ac1fa4be98172 0xafc5e244ab894a) (w 0x172c2df4beb8582 0x2fbe1248bb497db 0x29ae32d842314d5 0x11045f8c1450a4d))) (q (q (w 0x2fd62ee85f497e7 0x1b2a5fbc3f30965 0x23125fcc0850116 0x2f125fdc5e1055a) (w 0x156a5fec2cd05a6 0x19743ab46158c2a 0x1a441ec4bff8ec2 0x300e26f89449803)) (q (w 0x2b162e38ac512c9 0x2e5a602c5970bfd 0x17543354c078baa 0x30241378aec9813) (w 0x21fc5974c0b8baa 0x2eea607cc0b181b 0x12a4332863111c2 0xe8c3a782ab181e))))) (q (q (q (q (w 0x1d441d9872b0dda 0x23862ea866b075a 0x110c00581530a49 0x15dc14f8055013e) (w 0xe8c1348bb5121e 0x19ac13785ff0766 0x18c452684dd0946 0x23843a586650952)) (q (w 0x14ec553409f8baa 0x302c04f8c0c91c3 0x27c6018664813f 0x1640a9409f8baa) (w 0x1532487c5210a4a 0x1d640d78bb58d22 0x1d4404f84af0302 0x19ac1d983ad0e56))) (q (q (w 0x199a04fc5d508fa 0x28c2601c6330742 0x2caa518c5410302 0x128c3c74c0d8ba6) (w 0x171c333478f93aa 0x30466068664981f 0x2ed2609cb630511 0x12a45c88759036e)) (q (w 0x1bb43a8847d134a 0x224c5fe82d10bf6 0x29663488a58934b 0x1d445dac35d0cb5) (w 0x6043ac863114b2 0x142c4ea83f50e16 0x11f44d285ff0ba6 0x2d0c5e28893083e)))) (q (q (q (w 0x29663198664934b 0x18cc33483110cb5 0xfd24d2cb43134a 0x232c3424b43895a) (w 0x8e421185ae9197 0x283c3ae46598cb2 0x30563af88cd0bb2 0x14ec36582f31195)) (q (w 0x28843ab84390cc2 0x1d8c34385cd142e 0x2d1c3108a470e9e 0x16bc59248cb8ab2) (w 0x110a523c1f70492 0x100c3aa850f1196 0x232c29287569197 0x15fc2cd875f182a))) (q (q (w 0x15645e28255041a 0x9a433548cb80b6 0x35406888cb182b 0x16d400580d905de) (w 0x232c20486ca9197 0xe0c33548cb80b6 0x1b2a465c5b51196 0x232c3108409099a)) (q (w 0x2dfa465c55900b6 0x15644658b4707fe 0x28845c08a3a9197 0x237a465c3ff1196) (w 0x29545e285cf1122 0x18a4447861d05d6 0x232e46582eb8ab2 0x28ee2e4859907e9)))))) (q (q (q (q (q (w 0x9345dc8af51789 0x1614118800904a2 0x936465884b0ab2 0xbb4365821504a9) (w 0x18bc30d861d01b2 0x8c41368bc501b3 0x232c42585590b0a 0x7ec06c42ed849a)) (q (w 0x93446585590b0a 0x1e1e3c386ca81b3 0x1e1c00582f31771 0x133431047878b0a) (w 0x934124878714ab 0x8c406c8bc50496 0x232c42585590b0a 0x305e04f860096ff))) (q (q (w 0x1b7c05e85ad0dd9 0x177421084270d96 0x305c3af85af16fe 0x1d2c3c3861d0c52) (w 0x99c13582490496 0x93417680d9178a 0x161411881ff047e 0x366465884b0ab2)) (q (w 0x232c17585c716d5 0x3662ac80d90b76 0x9361f883f30969 0x9ae1d583a71789) (w 0x19ac026845900d5 0x2f12175c17702fa 0x1d82176c35d06b2 0x109e3ae842181b2)))) (q (q (q (w 0x1b222d6c63b0c72 0xf1c3a746b38d66 0x6dc3ac46c9877e 0x2db23c3c8810dda) (w 0x3940be48818c5e 0xb441658b1a9197 0x289e0cb8a2696ff 0xf7460bc5cd0cd5)) (q (w 0x1ed424287aa9833 0x306660c8b2a9837 0x16fa027c04f00d9 0x11543354c1d847e) (w 0x30863468bf4983f 0x308e379848f17e9 0x1ed4346878d0542 0x30965bf8b1b0592))) (q (q (w 0xa8461282cf1845 0x308e3c68b7f0f6a 0x237c3db86391579 0xa242f9823f0b86) (w 0x17744f386f3091e 0x2c6a55ec6870f1a 0x1eca612c2c9059e 0xa846118abd0b12)) (q (w 0x30945bf87b50d0e 0x20bc26986a4957b 0x170c10485bf0d5a 0x16442c4844d0032) (w 0x2a405585f30b1e 0x8fc2a8847d17ea 0x2af43d782890516 0xf8415087b10f52))))) (q (q (q (q (w 0x1e342ee83b70f4a 0x1ee45bf87b50d0e 0xef43a689e71832 0x2a661286f30776) (w 0x113c226c4550b7d 0x8fc2a88a050b1f 0x6643d787130512 0xf8415080a90342)) (q (w 0x2dfc3da878d0bba 0xeec1de874d13ce 0x562054cc250de6 0x1a962a8859189da) (w 0x1ab60c0853f0f56 0x278a4f3c12b06ed 0x18d45b64abd87f6 0x2b143da4b6d87ea))) (q (q (w 0x18e432f86850bba 0xf74334862f0f6e 0xedc3d283bb0f1a 0x1d3435680a90f72) (w 0xf842a888ef077a 0x10a460e4b7f9832 0xa2423285c3183b 0xfd2611c5e30be6)) (q (w 0x11543348c278c6a 0x1ed43438c229853 0x30643dc82a105aa 0x2dfc23e83e10d5a) (w 0x1d341dd878d00fe 0x17ec3354c19877a 0xf7460c8c2385b6 0x2a40fd81f90776)))) (q (q (q (w 0xf841de874d0d5a 0xf746114c1996fe 0x2a40fd81f90776 0xf841de874d0d5a) (w 0x30a43354c2396fe 0x2a41ee8c230936 0xf841de874d0d5a 0x2a660c87ab16fe)) (q (w 0x19ac33484551395 0x6bc1eb46ad883e 0x3ec3b44b7f8726 0x19c4d14c1981ea) (w 0x70c2a849a388b2 0x2a61dc80a89847 0x2e921a6c34d1731 0x2345fc47878f0e))) (q (q (w 0x3f607e8c189733 0x18923c1c0130f05 0x14e445246258c0e 0x2c863468b208a73) (w 0x2fea5cac5db1729 0x1a345564ba58d0e 0x24ee29f893a955b 0x15325fcc6891219)) (q (w 0x1a44d14bfb8d12 0x268e3458a0880d3 0x2c82503c68b140d 0x14d455f4b218a6e) (w 0x2e8e29b8ba2957f 0x2ab24cac68f1329 0x176c49d4aad8a6e 0x2fe60da8bf89277))))))) (q (q (q (q (q (q (w 0x2b2a60cc68f10dd 0x2c0a94acb804a 0x17644194c298012 0x2a2e0048a8a9067) (w 0x2a32615c44f0885 0x6a439a4c2d890a 0x15fc58585ae985f 0x16e402d82549863)) (q (w 0x99c12a4c338b76 0x30d646f8a2100b6 0x164a038c0710155 0x12243f840ab8daa) (w 0x16243b145938dfe 0x206c2c48822986f 0x4400986dc9873 0x33c0884c3b801a))) (q (q (w 0x30fe2d985fe987b 0x34008801303d9 0x310e00981e69883 0x311638284890ff1) (w 0x292a351c6a30d6d 0x51c29346b78132 0x298e2208a629497 0x1d62623cb950dd9)) (q (w 0x310250ec75f143a 0x2ed632d8bb506b2 0x125a4c9c10b1325 0x312600680110026) (w 0x29f434285671729 0x7a2625c4890cc2 0x1dd2626c013001a 0x313e0098011001a)))) (q (q (q (w 0x31463fa82050f55 0x314e32d86630bfd 0x169462ac6ad0c05 0x174c3354c5785a2) (w 0x168c3974c5987ea 0x17e432d45a398aa 0x4ac39d46678cce 0x199e33385a28e5f)) (q (w 0x254a62ac5971649 0x440068c5b83d2 0x18cc62ecc410026 0x168c1658c570cce) (w 0x199e1dd8a7e8b47 0x168c1d483ad18b9 0x315e039828a94ff 0x245262ec6290cb5))) (q (q (w 0x14bc37249158cbe 0x1cbe09b872e98bf 0x29fc16885a518a5 0x8144b045a38b46) (w 0x2efc1db8bc10c86 0xcac0f586cd11ba 0xd74620834f1636 0xd6400685a306b2)) (q (w 0xd7400885a306ba 0xd6400985a306b2 0x9f462a85a306ba 0xd641ae8c41069e) (w 0xd741ac86670b46 0x19545a2434f8b46 0xeb416585a30bfe 0x1fe21a7c5c7069e))))) (q (q (q (q (w 0x190c40d45a380ee 0x199e34486848cab 0x44009800d115d 0x4bc09b872a94ff) (w 0x14ec29e8754968b 0x6640ce86fe98a7 0x3186008801498ab 0x20725dfc013177d)) (q (w 0x180a631c7b9040a 0x14fc2344c658942 0x92e1258bd098cf 0x2f4619a819b07a9) (w 0xa2a634c07f0fe1 0x1a12635c5e300fe 0x20a43ec4c6d8bc2 0x1a2c4104829933e))) (q (q (w 0x8d416c499f8d1e 0x275a637c0bf0176 0x9cc05f49d783f6 0x12c123427984f2) (w 0x31c622085c08097 0x12e143804b0515 0x81a143c21514ad 0x23c5b9401b8036)) (q (w 0x295e04d81ec840f 0x61048001048d 0x1712104c08b1221 0x10ec04d444b8896) (w 0x21421e84768b8b 0x31ce150894e9223 0x172463ac4310b7d 0x31e621a85be98ef)))) (q (q (q (w 0x280c5024c7b8b92 0xc7618e837698fb 0x281263fc0f30d25 0x166c5ef4c818922) (w 0x253e345894e9907 0x19a2642c36b0645 0x305c1fa4c878c52 0x322e34783d89913)) (q (w 0x15425bfc69116fd 0x13543134c8d8d5a 0x189e355869689ab 0x3012647c1cb116d) (w 0xe4c4f34c918b8e 0x324e10a829e93cf 0x12aa64ac62312c9 0xf5264bc5510a02))) (q (q (w 0x6d449b431d863a 0x15cc20785949933 0x12bc2a845738ade 0x17e459245958386) (w 0xa0c33f89609937 0x327616a8c6492c3 0xb7a63fc0f118fd 0x90412182030402)) (q (w 0x183426a86108407 0x1a6435386e103fa 0x156444744d58d2e 0x327e2e3866a8dc3) (w 0xfd4650c62d0cd1 0x32961c68c869947 0x27fa653c5c70c01 0x1cc4b749ff895e)))))) (q (q (q (q (q (w 0x10ec583891c92df 0x99c13985be9953 0x180c2eb8b2884e7 0x129c5a145d78c02) (w 0x2fa2ebc5d71653 0x28fc5604b4380ca 0x32b61348c089957 0x2e92657c55915e9)) (q (w 0x32ce3358cb18b86 0x16662cc84ad0c05 0x19aa65ac4a71581 0x16245fa4cb78b9e) (w 0x169e2d383f49973 0xa2a529c2f314a5 0x75464b45698ad2 0x325e032817c83ab))) (q (q (w 0x1cc265dc33707a9 0x166c6324cbd866e 0xccc15a83d898cb 0xe6e351839a997f) (w 0x301206cc0d911e9 0x1fc2351c27704de 0x12143814cc18bc6 0x1fd25eacbd50df6)) (q (w 0x33162f18cc38bc2 0x330a663c59f0b05 0x180a661c6851422 0x169625085a505a6) (w 0x1ed2664c995103d 0x1f42665c7ab1746 0x29a43894ccd9746 0x269c38b4a699272)))) (q (q (q (w 0x4462649a79272 0x31d62e68c74989b 0x25d2667c9c50b71 0x96c14449758bc2) (w 0x3346199832d0736 0xd141a0839903dd 0x334e156886f07ae 0x335616682d30f05)) (q (w 0x28e266bc33710dd 0xaac4ed4cd9855a 0x336e23e8ca693b7 0x33762f185dd0fed) (w 0x337e38383370de5 0x33861eb83d50556 0x338e3e880770ded 0xe6a672c2d31905))) (q (q (w 0x14c4362439b84b6 0x32ec3b14ce78a66 0xa141bd4ce98e9a 0x9fc1eb4285864e) (w 0x1ce213fc67b06f2 0x20fc39d4ceb907e 0x33b611585fe907f 0x33be398863d0e89)) (q (w 0x30025a1c2cd1685 0xccc1cd4c018346 0x33441eb439b865a 0xa0e141832499a3) (w 0x5e2678c52f0e85 0xec05c4cf380ca 0x340098c6099eb 0x33de187878298c3))))) (q (q (q (q (w 0x33e6004800b02b9 0x9ea67dc5591069 0x4dc3d2427b871a 0x33fe033817499fb) (w 0x33ca680c65f0ff1 0x39c0ba4cf38766 0x341607281269a07 0x341e07283b102ed)) (q (w 0x34260d1869104fd 0x180a18fc31f18d5 0x18e43fc4d0b8b36 0xf941f38c669a1b) (w 0x335e3458cd69a1f 0x2c12632c2d318c9 0x1a3c55d4b0585fe 0x9fe33a827e9a23))) (q (q (w 0x155a689c03b024d 0x6dc3754557840a 0x19042134d15835e 0x88411e4d178c86) (w 0x32f665e87449a33 0x346e3d583370ff5 0x347658d83371875 0x4400680130db5)) (q (w 0xecc1d88bc09a3f 0x1d8c31d875c9a43 0x3400986d29a47 0x6bc39c4d258022) (w 0x204c3f488b09a4f 0x17346674d298f02 0x18ac32d4ccf87ea 0x34b631d8c6c9a57)))) (q (q (q (w 0x1cd2697c1970e69 0x197c3dd4d318a5e 0x34d61338c4c9a67 0x19043a64d37846e) (w 0x18fc3d94d398ec2 0x19543db4d3b8c82 0x65c39946559a76 0x34fe1d68c089a7b)) (q (w 0x1f1c3e489b10f99 0xeb41d48c409363 0x201c31e87ac9a83 0x35162cf8d409a87) (w 0x351e0cb81a10dd5 0x35261d683a91875 0xb6e0fc81fb05b5 0x2e6e6a38b9b0dd9))) (q (q (w 0x351e3df807f0e9d 0x1d8249ec93d0f91 0x345c3a64d4b8cbe 0x1d3c33087569a9b) (w 0x113c01e84b09a9f 0x1f326a8c0bf0172 0x1cf26a9c7a50c7a 0x284c3b14d558326)) (q (w 0x19843e54d578eba 0x67438b4d598cba 0x197c4024d5b8346 0x1c2a6aecd590f82) (w 0x1c526afc1a3036a 0x20826b0c71d0cc2 0x1c8a6b1c7b50c7a 0x1c9a6b2c7130c86)))))))))) (q (q (q (q (w 0x1e926b3c71d0cba 0x2f226b4c7ad0cc2 0x343bc4d6b8762 0x1a126b6c0130022) (w 0x65c3844d6f9ace 0x6a43954d71833a 0x2df26b8cd710e16 0x9b45104d738b8e)) (q (w 0xb546924d75953e 0x6cc3854d778592 0x6743744d798342 0xf8a6bccd790dda) (w 0x2efa6bdc1cd0592 0x10ec48e4d7d874e 0x36063c188dc9aff 0x123422384d70609))) (q (q (w 0x171c619430594de 0x16ae27c85aa888f 0x1f326bdc3ab1af5 0x14326c1c7c70c76) (w 0x43c0f64d8587e6 0x18ec40d4d878212 0xeac5334d898c72 0x362e31f882294cf)) (q (w 0x363638286390e0d 0x363e3fc84870e09 0x20726c8c40316d5 0x1a146c5cd891b16) (w 0x365631c88209b27 0x2062686cd0d0ff5 0x18fc3fc4d978c7e 0x94c2e04d998fea)))) (q (q (w 0x440068c429b37 0x2d661d68b589887 0x36763df86610fdd 0x14326cfc9e90f91) (w 0x29aa6d0c4eb0832 0x100c4324a6b8c52 0x2f765ee87c09b47 0x119a0e6c1cd02ed)) (w 0x15222b3cbf50ace 0x162431d8bfb060a 0x60b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,10847144907794660253719),(14,70427603630808318149271692),(31,954875282531164297),(32,92368641532038),(34,12885680192),(37,90069032106221259437998118),(39,918845935957803149),(41,936862535503929483),(52,7564029863616033464461),(56,24181431194046605044023303),(77,14698496147),(79,1085482420772519966),(84,12953460790),(85,2434149150677748454006948261855266),(86,11677712430),(100,846764701413171340),(108,1094487969752801310),(126,716156463526002742),(152,123615100291544634567647238),(153,117269494144196338226946082),(171,981886983952629915),(172,123709286916303),(192,1835103),(193,14698143891),(195,120410080534685),(197,8523413689381267292294),(230,7121289975503831335057),(234,15100747921),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(254,23757373539),(257,2028404386284037923464322595741730),(259,986402681496395921),(260,1040445877024596103),(268,819750800968704134),(269,1035929631336022183),(270,1035923583082487942),(271,1049465169229701254),(272,1035927981531652230),(290,1342097980676988938),(291,1342104577746755594),(293,15168135341),(294,1080981022584717456),(298,837765199746654346),(305,58337349238422802915295372),(309,7121294485151041167390),(313,13557440685),(314,61661120465599488792330378),(316,8744693534779314937998),(317,8707655931444491026493),(319,33550089841283958229434394),(321,35667407108047743165521942),(322,2474746159044643599298568625799190),(323,1040455772629491847),(327,12214722614),(334,100067302621214),(354,123708950970513),(365,1080963428250927248),(367,16616688732438838669006218255830958086),(372,11289920815357093109778),(373,6936750478822166659216),(374,9187347845151808798750),(376,1094505015002120238),(379,837769598330101906),(380,1089973376620331187),(381,1089971177462849682),(382,1089973376486105234),(386,21270102386405180730532719012604297248),(398,2596450522604940927565540666638362),(399,35968457975834282608156703),(421,136904768413877),(422,869296444452053046),(423,16712081601),(434,1116994424628682904),(451,1094498417932353582),(461,2028401911008532970001525452849180),(502,14794739153262386675778),(526,109412682498185),(528,127004197142558),(531,86869069840414),(533,1486230763086635018),(534,1486237360156401674),(547,1085491767493902508),(549,32946918352194336587268140),(550,114912724074666),(559,73448811289628777125167251),(570,936862535503716487),(587,684627416971264024),(596,132506252378321),(597,123709286916241),(603,8855446075509857976462),(610,120410818691219),(618,166077735870963834179451096224066775089186),(645,16711778457),(651,136904298864847),(657,124259512475818),(660,120410617364619),(668,4501537039220809932831),(673,1035943376841785487),(674,16711647413),(682,23757471843),(683,4464575972337149952047),(685,16242229475),(691,174244346422142457071446987995566961975310),(692,35969601890166022993207310),(694,4353900032388126859334),(696,8596714223584733085734),(697,7301964598591474088643648282755110),(711,14027432106),(712,15101206735),(713,8265069165717538734161),(714,132506251944081),(716,1085494517279621265),(721,8929151935873978343439),(722,1121528812259319953),(723,1085495617529675945),(725,1121528264248836264),(726,86869539741726),(738,14698537107),(744,8338851670303486361755),(747,9187564032777598115985),(754,14610325770565971460142),(778,134705611301043),(786,1819521877275213875),(787,10884029392041627942946),(810,133056343490679),(812,16108036281),(819,4501550554418611232862),(830,8375353294700218466342),(832,127007821758663),(833,8265127720761850642528),(841,14351864145614343323654),(842,38689795687284131097870353),(843,14315123789751604543522),(844,15089887040847405711394),(847,3318037),(848,14647165183078376472610),(849,1121528813870096557),(850,15101190304),(851,3187043),(852,120410416038027),(853,3186983),(854,1712316),(855,3186987),(857,2711851),(858,3186995),(859,1040445326933483655),(860,80273610948675),(861,14315123807345938333762),(862,3252579),(863,4058747597217511890986),(864,3252585),(865,14942313105852063088706),(866,15052993570294320398402),(867,3187019),(868,12281397278),(869,711649014735487006),(870,1035908187906162790),(871,1089951383434608754),(873,1080944184179867760),(874,13318999609771288756258),(877,702641815480746012),(878,1116972981198831736),(879,127008760782983),(880,136905507004598),(881,508960089509019662),(882,414381198463688735),(883,508942495175229478),(887,15838961803),(888,1999053),(903,1117012568180719711),(918,544965794837291033),(919,981870484633411611),(932,576514083919224849),(946,127007485771918),(948,819735405792378934),(950,837749804301860922),(951,127558852665510),(952,544997684231807032),(954,927821796849270862),(956,981864992377716826),(958,113808983597131),(959,16712016077),(961,98968060395688),(963,1008911880251637793),(965,16376537293),(967,16712081633),(973,132506252378272),(974,8375353294700285845542),(1042,4464643520832861364249),(1043,200118431744044),(1044,8855301942176215605295),(1045,508960089509019718),(1046,126457662546031),(1047,14228791499),(1048,113813011112078),(1049,544997684231815238),(1050,131956831797359),(1051,4058499894839557218321),(1052,4722659247634904252433),(1053,35667370426252419142180911),(1054,9150621011627119288416),(1055,539789009958162612968027979808),(1056,6420237140058287759494),(1057,113813211979918),(1058,113813212225681),(1059,4722875425365424341009),(1060,1117015867118985368),(1061,133606233923782),(1062,1671321),(1063,1121528814205984976),(1064,4722911454161906434073),(1065,576514083986341919),(1066,53331683188767),(1067,4722897968105123438651),(1068,8855473062466563088465),(1069,4722915986902954598494),(1070,16175079633),(1071,14698561743),(1072,9150666051479267770566),(1073,9150670554527931408584),(1074,116562125701262),(1075,1044962122311000233),(1076,116562259992721),(1077,5903674262249538740366),(1078,32946918275615548856664098),(1079,4722875425365424463904),(1080,8855419025868775497821),(1081,8855139778499468304443),(1082,508960090515251217),(1083,954876934013632657),(1084,136354878374007),(1085,8855198355534348337206),(1086,5903674262249538699403),(1087,8265082710607321956496),(1088,16308936861),(1089,1094477525801844870),(1090,136905506963666),(1091,36574359983911165934223398),(1092,8043465016613079097377),(1093,1085484072322023622),(1094,8892366588004559020166),(1095,136905506963638),(1096,16375980203),(1097,16175136976),(1098,16174891178),(1099,869282699550081164),(1100,4169459592354651783182),(1101,123709756276890),(1102,136905506832562),(1103,16175087818),(1104,103914385440826),(1105,12952387614),(1106,4501537039220810170433),(1107,851267201528234014),(1108,4722803382616404000799),(1109,707150362641645626),(1110,864771402066083904),(1111,1008886590141939808),(1112,2028448957264014187371642338213922),(1113,127007553347786),(1114,123708951339168),(1115,123708950970521),(1116,981897980679020598),(1117,8302016705859263610958),(1118,436900847075991584),(1119,14698537114),(1120,36573511217480752852893713),(1121,14698561675),(1122,38690090848701209583083568),(1123,1117005969500332110),(1124,9150593972441799458873),(1125,6936791011218813034636),(1126,1080977170870689822),(1127,120406859243667),(1128,981897978665754648),(1129,7084265876919165763648),(1130,1085495068646342861),(1131,129755929600175),(1132,1117025761380720704),(1133,1117015865104982112),(1134,136905506963634),(1135,133606502359210),(1136,4722911481653858361423),(1137,16308994229),(1138,114363102470286),(1139,136352327802993),(1140,136355549806721),(1141,132505111470256),(1142,136354475802753),(1143,1117015865105063990),(1144,133605831123122),(1145,927837191353917486),(1146,1035941174596984862),(1147,8486340029205837258813),(1148,8929061886975671803965),(1149,927847083804196911),(1150,927847088032440384),(1151,1117012564959494239),(1152,1117005967889727583),(1153,16309248154),(1154,1117019166458519654),(1155,132505111175335),(1156,9150670557827942449320),(1157,16174882992),(1158,4722911454162711740441),(1159,8080619762471717273746),(1160,986402681496150155),(1161,7342335626572483805222),(1162,517946946456313882),(1163,1116998273120780461),(1164,7084382987553988771984),(1165,8486484158686758821927),(1166,1017924578943811722),(1167,113813010628743),(1168,16175079584),(1169,113812742193233),(1170,1040445877024710791),(1171,15101141152),(1172,4353683833213707083801),(1173,4722911483303528161305),(1174,7711315545692685828144),(1175,4464643520832861315094),(1176,120410483581063),(1177,4353724365610353369110),(1178,8707772990391998341134),(1179,797207507151290400),(1180,1116976274834137143),(1181,508950193568473105),(1182,8855274904080005603375),(1183,136355549880550),(1184,68311946656591656231493770),(1185,67707557569739948162424879),(1186,132505379938511),(1187,1933373),(1188,15167873163),(1189,120410416398478),(1190,15167774859),(1191,544971292731113504),(1192,38688024570140332564652057),(1193,16175087786),(1194,71333559882538869542633522),(1195,60148413452881787332517935),(1196,8264857500385557954656),(1197,1933429),(1198,4722659249284775673885),(1199,8486511180284925698087),(1200,34760712756848120325087279),(1201,958525),(1202,1999089),(1203,38689795687281930933903407),(1204,7084261359569871495198),(1205,36876591447815424003498039),(1206,8744333213820420489264),(1207,4169459582458711498769),(1208,120410080764051),(1209,136355885498548),(1210,463901001410535438),(1211,4353683833214512390169),(1212,4464643520833666670617),(1213,4353949547791953354774),(1214,15906537681),(1215,1540213),(1216,120410617634963),(1217,1933493),(1218,11031603344631304355874),(1219,127007083511974),(1220,58336906516558436010918024),(1221,1085481323139809415),(1222,1085497268072218825),(1223,851250702679670816),(1224,133605360877715),(1225,716155913770188824),(1226,4169256924873861890073),(1227,120410617798810),(1228,4169392038360845066257),(1229,16376144059),(1230,1080959577744744497),(1231,136355549028417),(1232,544997684231790648),(1233,72846488431799445993488416),(1234,1121528809910419486),(1235,1116998270905163831),(1236,680108418610380838),(1237,16175177953),(1238,1013425378772484246),(1239,9150670557827942711496),(1240,5030631862444568640833098671931448),(1241,4353895502396998934550),(1242,133605361270938),(1243,14161641672),(1244,127008761307302),(1245,127007486197902),(1246,120410818969754),(1247,114363102093451),(1248,986402681496617099),(1249,1121528813870399654),(1250,116562125742280),(1251,14094229639),(1252,98416425255046),(1253,16443343048),(1254,7084401006900703273116),(1255,1843404),(1256,115462613680263),(1257,123709018071197),(1258,16711950540),(1259,1116998273120706712),(1260,14698102931),(1261,4058639516323945988113),(1262,508960090515308561),(1263,7637843847213575487627),(1264,14698520730),(1265,120410483581126),(1266,14094508182),(1267,4501298320399858393117),(1268,1080979917300957243),(1269,16309248202),(1270,544999333096251417),(1271,123708817023121),(1272,133606502006965),(1273,134156727935186),(1274,4501275802401184669725),(1275,1999021),(1276,544971293066723360),(1277,4501537040870950027329),(1278,1085497268139204777),(1279,132506251927697),(1280,1121528813870252208),(1281,123708816728209),(1282,15101165721),(1283,72845455022316501409726489),(1284,72846488431803294284185632),(1285,7785453852792479875210),(1286,5756068777307792465944),(1287,127007687565462),(1288,4722915986901679333423),(1289,4722915988552020713566),(1290,8892199941622528737425),(1291,15168397517),(1292,15168299213),(1293,936862535235395729),(1294,72543814029850894093901854),(1295,33249039131134402605867025),(1296,133606502359242),(1297,136355549880497),(1298,136355683926216),(1299,4722803383716653817885),(1300,4722803383715848855584),(1301,123708951240857),(1302,1035925232752582790),(1303,127007687368839),(1304,53332488495129),(1305,114912857890961),(1306,8966135548799832473746),(1307,55616491349509745386070151),(1308,38689795687284131098124336),(1309,1085497817962438868),(1310,9150679567226287751366),(1311,132506319544525),(1312,932356186829086859),(1313,594280738511653838610682929246),(1314,1117006520397512823),(1315,614090803558139179633424572587),(1316,114363102478471),(1317,120410080764061),(1318,9150670557827942441133),(1319,6715331001493094449206),(1320,289712427268365160154757873716),(1321,1094498968963309715),(1322,133605830836371),(1323,1022437525493465222),(1324,16712040629),(1325,16712098028),(1326,770176012641493006),(1327,1094495119867068563),(1328,14698561741),(1329,120410617634955),(1330,4501415413990170116127),(1331,869298643206905995),(1332,1116992773347090489),(1333,9187573055373639614631),(1334,74961665912330613857763511),(1335,66528239034471),(1336,38689205319406831364472861),(1337,124258774278283),(1338,1040455772629557383),(1339,74962293209726506625507528),(1340,74962293209726507833467080),(1341,4722915988552020639799),(1342,4058644027621698166801),(1343,1008905284121591904),(1344,1062973771504795852),(1345,16309387477),(1346,851278747542053002),(1347,544971293066526745),(1348,4722659247085215547417),(1349,981886983818403975),(1350,576514083986726944),(1351,4722875449008146145360),(1352,4501442453732627988506),(1353,15839273147),(1354,4464548966683982176288),(1355,72846303964404896910131344),(1356,824254399454986286),(1357,851246854389039136),(1358,1062916036875452448),(1359,133606166577322),(1360,16309346505),(1361,1121528813870252237),(1362,8596714223584733315110),(1363,4722911481653858386011),(1364,113809520967815),(1365,4722875425365692776465),(1366,549504033309335631),(1367,4722659249833927507985),(1368,16376094877),(1369,1085491769641648332),(1370,120406859178123),(1371,4722911483300105617440),(1372,16712097997),(1373,4722875425365692899360),(1374,1040451924406165705),(1375,53332421386269),(1376,136905037021384),(1377,136355684032712),(1378,1974453),(1379,136355684122836),(1380,64080005226082965445083276),(1381,14094033031),(1382,1117025762723635405),(1383,1974473),(1384,4722659249284574347289),(1385,1085494518957547718),(1386,132506655146185),(1387,8375371313497647243314),(1388,132504909906065),(1389,15839273117),(1390,130306826453197),(1391,8375371313497579864114),(1392,15839142061),(1393,62871706699349633019265160),(1394,16644980972),(1395,132506990485703),(1396,16644980977),(1397,16644972659),(1398,132506990485680),(1399,16309305557),(1400,133605830860978),(1401,132507057684680),(1402,133605830877365),(1403,133605830910133),(1404,851282595832750218),(1405,1094495119531548811),(1406,14698102923),(1407,14698373259),(1408,4722875442959153881113),(1409,134698295500903),(1410,122108185952827929656680482),(1411,124259512434827),(1412,15168397451),(1413,127008761258150),(1414,14698520763),(1415,4722875442960160907296),(1416,16712098011),(1417,37178822911735624655888406),(1418,136355684163789),(1419,72541969292404120854396960),(1420,1090003616613032137),(1421,819754099772031030),(1422,120410617389203),(1423,247603725590029681966163705866),(1424,508960090381475872),(1425,132506722082961),(1426,8560329705972183711912),(1427,132506319446221),(1428,132505379938449),(1429,2040012),(1430,133057082081482),(1431,1654957),(1432,14698127507),(1433,828762947891413043),(1434,15839223981),(1435,1532077),(1436,16711639221),(1437,15839109277),(1438,1417373),(1439,62871485144761566481203340),(1440,132506722246868),(1441,72845455256526777952116878),(1442,711654509138894875),(1443,15168282794),(1444,14698586319),(1445,1450157),(1446,133055538421906),(1447,851275998628765834),(1448,16712081616),(1449,508963937799643153),(1450,112162400763958),(1451,927841586246377526),(1452,16376144045),(1453,134704872988879),(1454,1062919885166084128),(1455,16174981331),(1456,15101206731),(1457,927828394320977935),(1458,1044962120432017543),(1459,7637771781922016583734),(1460,133605361311883),(1461,1117024664487215302),(1462,112163609288861),(1463,114363101986955),(1464,1121528813870244045),(1465,120410483581070),(1466,114363102503110),(1467,1974476),(1468,134156257730733),(1469,851282596369686674),(1470,1085497268072095913),(1471,436884901942657053),(1472,16309346517),(1473,16376045747),(1474,133605360902291),(1475,1044962121035997319),(1476,1745084),(1477,1044962120431968425),(1478,127007485812883),(1479,15839436988),(1480,2039903),(1481,13691846844),(1482,4722875446807444717585),(1483,1085497266528559277),(1484,932325396946477086),(1485,711654512695975969),(1486,14698586314),(1487,114363102011527),(1488,1103514961828012178),(1489,62128917176352),(1490,4464621031976145002543),(1491,7084094712090208960544),(1492,1035943376841785478),(1493,8486488675484553076870),(1494,133605831172274),(1495,10671087680),(1496,8966135553747634798738),(1497,8855274911783164182555),(1498,9187577554575019221164),(1499,981872140075745370),(1500,8523413684433464967302),(1501,4722659249284238778385),(1502,7600923336362504347663),(1503,1089970077414260850),(1504,837768498281513018),(1505,120410416447688),(1506,810742502202261534),(1507,117111881121927),(1508,864790096045736000),(1509,133606166544550),(1510,133606233923750),(1511,1117025214175502509),(1512,4722659249834464370713),(1513,15168037037),(1514,1080977169931051089),(1515,72542633271594241220935736),(1516,539798077934998545194948182048),(1517,62871706577759590912499848),(1518,8265123232005697019962),(1519,16175136944),(1520,8301958174457740894356),(1521,8966153560996902494342),(1522,116012168577171),(1523,136905507045564),(1524,435806883542358030672054009992),(1525,8892141388779454971934),(1526,132504708554922),(1527,132506319184045),(1528,120410080518283),(1529,14698127499),(1530,4722875446807511826479),(1531,8265100726655300206736),(1532,544988885588344857),(1533,544988887534665760),(1534,8892141388778314014750),(1535,1089990967195295774),(1536,436884901741330463),(1537,136905036882101),(1538,1121528814205984944),(1539,132505111339181),(1540,16174776493),(1541,16174882989),(1542,16712081645),(1543,16376537276),(1544,16712106225),(1545,62265509529859517418168362),(1546,15839109291),(1547,1679548),(1548,508942495779250208),(1549,8855364996965891448886),(1550,15838306347),(1551,14027432124),(1552,4169432588351288246319),(1553,123709018071185),(1554,7121262966551994310710),(1555,134703866249397),(1556,837756402579759239),(1557,981899631557959818),(1558,576522881220599840),(1559,7084252339176946802713),(1560,9150666051479267508390),(1561,1062973769357050028),(1562,8966180596340978229422),(1563,9150296691430516383774),(1564,9150675058121249792105),(1565,1116991675178483832),(1566,6715326496793754263686),(1567,1085495068780265643),(1568,124806650757288),(1569,98967590600871),(1570,8929151952371149840465),(1571,391232578466561740325857394718),(1572,810742502202212376),(1573,174243349440281055692843524432628765941777),(1574,98967590625448),(1575,927840490828922958),(1576,8486430115490425069607),(1577,113260301639771),(1578,1008885483583037465),(1579,4058499894839288782865),(1580,132505379864764),(1581,1085491764809252998),(1582,136905507012792),(1583,3579078218551633633309),(1584,810742502202146832),(1585,9150620988537844391975),(1586,1085494517682217105),(1587,4058639521273291726862),(1588,8265069139324829949967),(1589,355810761995763743),(1590,4722915986902283436079),(1591,4868293345967603203088656224075916),(1592,124259512172683),(1593,6530723929370300702752),(1594,13893214378),(1595,132505044361386),(1596,129757070598314),(1597,132505849667754),(1598,123705595469969),(1599,117570471175457090184601610),(1600,123709085573273),(1601,132506654736553),(1602,37178822659503259197562902),(1603,16712097980),(1604,14228717756),(1605,508942495779258400),(1606,15101034656),(1607,123708950945945),(1608,136905372786864),(1609,8523188491806907154567),(1610,1974389),(1611,6936754982421794029713),(1612,6530723916176161177625),(1613,596758736313779134917015617704),(1614,1085495067438227601),(1615,1974460),(1616,16309199036),(1617,133604354621628),(1618,16712097853),(1619,16174940336),(1620,1017933926202032302),(1621,9187564045975093469384),(1622,16174653611),(1623,133606166421685),(1624,8744301688622559010863),(1625,6936520769399022952495),(1626,9187564045973952462993),(1627,1540269),(1628,38690090848697359412887599),(1629,4722911454162711928864),(1630,9150404801458388541468),(1631,4722659247084745785361),(1632,1008919573678522415),(1633,69520835262927376313204783),(1634,126457662529583),(1635,1121523314097201318),(1636,599235518769451343822939488281),(1637,8855364996965891227680),(1638,7600923311625707454496),(1639,124259042713800),(1640,11693239775756890452264299753828982982585027362830),(1641,67128610235183164346564236150590144541),(1642,1085466478256726161),(1643,4464621008333423632416),(1644,316946806270231601955834699823),(1645,16174678097),(1646,131955220668463),(1647,9150404794861318774800),(1648,614073270923579871696223854624),(1649,7600923328665922953231),(1650,132506654679185),(1651,123314123386407213708361757),(1652,614073271440088705760091176990),(1653,510078449015259443174920552480),(1654,1085497268139008167),(1655,1116992773615968284),(1656,8928926755895965884507),(1657,779210707002671249),(1658,53198971783200660266270860),(1659,134702188298408),(1660,981886983952621703),(1661,1094506666081501295),(1662,6863008500583537827867),(1663,7563885732483294199953),(1664,1089984367776350267),(1665,7859033637662647066764),(1666,55617266144289887205113992),(1667,815239504021635225),(1668,274852007570827053783723532314),(1669,1085494517749383337),(1670,1117025762320244814),(1671,495439394216599566),(1672,508942496047685664),(1673,55616823422429918951276689),(1674,702640713217089569),(1675,86869404999710),(1676,4706088536082561923127191480107142),(1677,9150512902143969075257),(1678,74960116241692341310070841),(1679,810742502202245148),(1680,851282595429982266),(1681,1117019162029252638),(1682,1080962878159519856),(1683,7600761173241754034209),(1684,594245071879327059109264850984),(1685,1121529913448792245),(1686,4722915988551550877743),(1687,7084252339176946802719),(1688,7084252339178893434944),(1689,864793391291850816),(1690,98967926169768),(1691,128105185681579),(1692,1089971175985963038),(1693,126456051982451),(1694,6862891410292029530143),(1695,16174817453),(1696,124807523311784),(1697,1117012566570098778),(1698,9187528014429362331837),(1699,7600896314764337471503),(1700,1116998823144915064),(1701,1089957979497127966),(1702,100066162303006),(1703,981886983952359454),(1704,39881383643391349826185865690266845324),(1705,1116994974384054330),(1706,8264843959342521901073),(1707,614087778549924112649624993822),(1708,133053390217307),(1709,864774697848676383),(1710,133055538217083),(1711,711652310518341665),(1712,981886983549706264),(1713,1117024661198004336),(1714,1035927980054863896),(1715,1089990966792642584),(1716,981886985562972214),(1717,7084400999203316408384),(1718,981883686357368922),(1719,599228871079679774379773509656),(1720,711654513232846881),(1721,132506654875817),(1722,133606166577325),(1723,7121253957702868148336),(1724,711652313672720417),(1725,869295894763380881),(1726,73147133381172415805235314),(1727,8338914723447048618122),(1728,9187573047673702678696),(1729,1117019163908300858),(1730,1117015866649149592),(1731,124806851911818),(1732,133056342990967),(1733,136355684073591),(1734,1117025758159495184),(1735,8929151952371149709393),(1736,1117024664487215311),(1737,74962330076136975482339422),(1738,1117024656970113136),(1739,1080990362393010288),(1740,1089997567486255182),(1741,124258371461259),(1742,981897980947685454),(1743,1080979921528905840),(1744,9150593983438795243670),(1745,127007821783182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a6d2c4850e35 0x1f02533c1c914ce 0x7a42e04da7825a 0x1c1c34a88209b53) (w 0x36b60a589029b57 0x20a22d1c5a30e09 0x3fc4c9482984fa 0x35de1678d769327)) (q (w 0x28a2690c3a51a41 0x1a1c46245378a6e 0x2ae2af80aa918b 0x80a225c5610895) (w 0x178c66c420383c6 0x158629a8a268abf 0x20e24edc5e313b5 0x1a243264a27833e))) (q (q (w 0x78e0f182de9453 0x193a16fc53f1421 0x14d45384a118c76 0x29c63478cd28a6b) (w 0x14da625c5db1895 0x176446245378d12 0x157e347855e918b 0x14d22ebc2cd0bad)) (q (w 0xecc6044535832e 0x312e29d8c4a99a7 0x2b2a5fbc3f117ed 0x9b46264cd9969a) (w 0x19a458a8c2684db 0x36be331861c984f 0x1bd26d8c9730cd1 0x36d63828db38cbe)))) (q (q (q (w 0x1c9c6dbc65f0e29 0x1bd433086fc9b73 0x36f60cc86ea9b77 0x29fa506ca0d0e15) (w 0xe9c1f14dbf874e 0x28340c88dbc9b83 0x370e280879a9b7b 0x20026e2c0d30c41)) (q (w 0x1fda6e3c73f025e 0x20b641688190bbe 0x1d626e4c09b0d9d 0x35565cd86ff1aaa) (w 0x22c26e5c1910e79 0x11da2c5c58d0b16 0x273a149c5bf0526 0x22c6264858d94c2))) (q (q (w 0x373639381910e85 0x1d726e7c4a5139d 0x37463af876314de 0x374e3e386611001) (w 0x1bb26eac8571001 0x36f4506872b034a 0x1f242ec87c6941b 0x20342ec880a9b7b)) (q (w 0x352e6a5874e9baf 0x37665e0865f177d 0x203a6edc65f0f8d 0x1f226eec7c30cbe) (w 0x378640f8ddf8cbe 0x208c6f1c65f0f99 0x379e29788069bcb 0x37a65a2872f0ead))))) (q (q (q (q (w 0x20726f5c2cf07c5 0x28426f6c8210bb2 0x137c6d04a118b12 0x133417981090c3e) (w 0x37c61a38c189bdf 0x37ce45686d3092e 0x37d64568347092d 0x37de6ad8d5f0ea1)) (q (w 0x1bda6fcc22f0439 0x5bc05e41b38366 0xd1c514416f8182 0x1eec0da87149bf7) (w 0x37fe6c589fa9bfb 0x1c8a6b7c63b1add 0x135c3614e019be2 0x12345378a710a92))) (q (q (w 0x1fba26bc8530916 0xc12538c7f90cba 0x30641a387210e32 0xd1c3028d6e860b) (w 0x1f1a182cc19060a 0x3802182c3051baa 0x215a182c3050c76 0x1f5c3dd87d30c76)) (q (w 0xc140564d6f906a 0x2dbe0428b6e860b 0x2fd423e84851b3a 0xab44ee89fb1b76) (w 0x27ea6eac5890c76 0x33cc6374e018c76 0x2140e380611c07 0x12143fa847d10b2)))) (q (q (q (w 0x200455f873f0a9a 0xee46b783051baa 0xc161df80ad106a 0x1fd2680cd010f7d) (w 0x2bf41824e059746 0x125468183f4860b 0x1840428e030936 0x121465c875c8937)) (q (w 0x1e1c395849b0eaa 0x6bc0d183c71bee 0x15046b78d03855a 0x1c5a6b7c18f015a) (w 0xa8465c41b38366 0x1f4402a8d51090a 0x1cd4030849b0a4e 0x37dc3c38751032e))) (q (q (w 0x2b42a087d7078e 0x63c6818d6f031e 0x2b42a083b9060a 0x22fc6664305877e) (w 0x18ec3dd88570fa6 0x35ac0bb449b8772 0x5ca681c03b19e6 0xd4400980650766)) (q (w 0x37c68181270692 0x1d4407b81970e6a 0x63c1e38df70f0e 0xee43eb88ad0936) (w 0xc141df88350a82 0x1db4330877886a3 0x37c0e381268937 0x2f64330883e9a07)))))) (q (q (q (q (q (w 0x3dc1948df91a06 0x36ec6b0849b05e6 0x297c6dc483f9aba 0x1dd25eccdf50e36) (w 0xca26a8c0f7117e 0x35fa6b5c1eb03ce 0x297e52f8d6f8ab6 0x1efc32f89030ff1)) (q (w 0x2f646a88d6b14be 0xcac1a38485107e 0xab460c89dd17ea 0xee40568e010b12) (w 0x37bc179845e94bf 0x150442b8d890212 0x1cfa22fc8010f8e 0x117e400845f157e))) (q (q (w 0x117c29284cf1bfd 0x20044c8881a88bf 0x1b3422f86610cbe 0xefc41a8a5f0f8e) (w 0x1b2a22fc351060a 0xec40094a5f878e 0xec679817717b3 0x1cac07b8d0301be)) (q (w 0x297c1e38df70f0e 0x63c2a0864f0656 0xf1c3ae85890c76 0xd4422f81af0346) (w 0x1f42182c3b9060a 0x153423e848516de 0x1f4a1a8c9dd0dee 0x2c3c3e8885710be)))) (q (q (q (w 0x187a22fc63b01ae 0x117c4564a5f9606 0xd463eb87bb06a2 0x170c05f8b7918dd) (w 0x2b465c88c508fa 0x198452187d688bf 0x65c39a81450fa6 0xd443dd83c70ea2)) (q (w 0x34bc3a84b03906a 0x2de60a48141161f 0x22b45bc88570fa5 0x1eec31d83511606) (w 0x1fd21a8c8350fae 0x2a5423e8485137e 0xc141a888351c02 0x374a581c3b9077e))) (q (q (w 0x135c3844b799baa 0x1c8438687190e16 0x135e0828c19068e 0x2f265ccb730df5) (w 0xca2697ca2d1bf2 0x1fe42e085210c32 0x34bc23b87bf0cbe 0x11f424284d71972)) (q (w 0x30644ee8bf50656 0x13402c82ad0b12 0x2de40a2814b00ae 0xefc1a880511606) (w 0xc141dc8835015a 0x135c47b83d689af 0x2c0c5bc8145055a 0x20d405683bf06a2))))) (q (q (q (q (w 0x116a26bc3050772 0xfd403485cd0862 0x21644f2862d0c5e 0x15345d4861f08fa) (w 0x20d470089fb1b12 0x1b3406a80cf01ae 0xc141a888351c02 0x2c0e26b83b9077e)) (q (w 0x30641958347107d 0x20fe05682ad13ba 0x2de60678105092d 0x1efa52fca5f1add) (w 0x35406b8a5f19d6 0x5046b54a5f82a6 0x12145bc83c714be 0x30645fa832b068e))) (q (q (w 0x381252fc2ad0b12 0x297c36680d710be 0x135c581883f015a 0xee41df830506a2) (w 0x3744311845e89af 0x15041e387870eba 0x68c0c780ad055a 0xee41df835109ae)) (q (w 0x117e1828051009a 0x1cfa41fc1450e55 0x6bc50986cd0272 0x68c41a845f1aae) (w 0xefc182835109ae 0x20fc6a7445f8772 0x504395483f878e 0x20fc1e38d4f0d96)))) (q (q (q (w 0x135c0d781a308be 0xefc1dc830506a2 0x198457e8802860b 0xefc3e488351426) (w 0x20621a8c3051032 0x367c290445f9486 0x117c3e486611006 0xefc182835100b2)) (q (w 0x117e1a3883886a3 0x197c4018991103d 0x1b4c3e48a130cc2 0x14842d8866a89af) (w 0xca410e81f7076a 0x18bc1c989f90656 0x504310861f0e82 0x198432f8803103e))) (q (q (w 0x35406780d71426 0x20d41a886d309ae 0xefc3e483b90fb2 0x1d7a1a8c3051032) (w 0x1f641a881a3078e 0x31c2182c3b9060a 0x191c2fa435184a2 0x12fc30f44d787b2)) (q (w 0x20fe0e381728c8f 0x17a62a685e907b1 0x284e3dd86610fa5 0x1f4a521c65f0f7d) (w 0x17a43424a5f9a62 0x6bc0d1872a8bd3 0x1d52587cb0f1607 0x1d725bcc7d10346))))))) (q (q (q (q (q (q (w 0x49a638c7d70346 0x68c36540418082 0x68c5094cb9915a 0x1f24330880299d7) (w 0xc161e283049a5f 0x36aa698c85b1041 0x20dc11f85bf0b86 0x1fc2b34d518e0e)) (q (w 0x328a2b3c5d9090a 0x354404288311086 0x1fec6c585d9087e 0x1f741568d310ace) (w 0x208440e87a30772 0xab41e38763131e 0xee43ee88210f46 0x37c6f74567860a))) (q (q (w 0x36c4038abf0e8a 0x42417984cd1206 0x159c36e885b1b16 0x1f7440e88210a82) (w 0x159e1e283b9060a 0x1d8c372877d1151 0x162a372c8070f9a 0xf5c2fa8391071e)) (q (w 0xefc3e6458b8bb2 0xf143d1477d8cc2 0x1df457e88068f47 0x1df63be880690b7) (w 0x3792454cb210ff5 0x1b743be83bf1322 0x159e2b3830510b6 0x1441e386e51151)))) (q (q (q (w 0xc144108567077e 0x26fc23e858a8dcb 0x1f3440b87ed0f12 0x1fec242858a8efb) (w 0x1fb43c482ad0efa 0x14b43d187cd102e 0x207440386e50a56 0xee43ee8567077e)) (q (w 0x20822c5c3051042 0x1e8c3a283931576 0xefc3e6858b028a 0x159c1dc83050fba) (w 0x1b9663a884c8b17 0x9543428d8b1bde 0x20742ec8541167a 0x35c1e381571752))) (q (q (w 0x162c36e8821019e 0xf142b383bf060a 0x1df442f8ba88efb 0x162c36e80cf01ae) (w 0x27aa2c5c567060a 0x2aec3d1477d80b2 0x1d141c983b90fba 0x201c3be86dd0282)) (q (w 0xefc3e68de50cc2 0x1f7441085670b16 0x1d8a2b3c3b9060a 0x1f742b381a3078e) (w 0x14a182c3b9060a 0x10fc44f405380b6 0x364c2f085e30fea 0xf14182855b015a))))) (q (q (q (q (w 0x162e43183f48acf 0x2b46c18c6d0f8d 0x4dc4a38d088efb 0x1a142f087d70eba) (w 0x2b418285c7078e 0x1df61df877d0772 0x2b3c536888d0b15 0x18b459e84470c26)) (q (w 0x150429789650e7e 0xefc3be863b0a92 0x159e1e283050ace 0x111c3beccad12a5) (w 0xefc42dc55b0f47 0x7b462d48a9860a 0x13ec2e48a769323 0x4246f78ba9109a))) (q (q (w 0x15044548991099a 0x159e1e28567060a 0x2b253bcd2d1001 0x159e2b38a77078a) (w 0x242411882390651 0x284a53bc5c717be 0x28b453b4c5b917a 0x31b60828a2d8652)) (q (w 0xd1c2238d610c2a 0x25941ea83b30656 0x327c1c68c5b17ba 0x19841dc8a130a82) (w 0x159c1df8305078a 0x316e1df8d5c97bb 0x328e4a98269088d 0x358430a832b18d9)))) (q (q (q (w 0x328c5fc896507aa 0xee43e98c9f071a 0x2f741df8305078a 0x177c3df45678ace) (w 0xc3c5c146158f8e 0x2e0e1e288a8861f 0x1e8a2b3c5671206 0x35c3104bdd878a)) (q (w 0x11b42214c6d81aa 0x16402b8894995b 0x225618285671322 0x29dc1198b4b1881) (w 0x31b430f862f145a 0x225406a80cf01ae 0xf145c18567060a 0x6dc0da86e88acf))) (q (q (w 0x26466758d4e912b 0x28b61dc8c711a5a 0x28b253bc4a116dd 0x2b41df8567078e) (w 0x2e0e0d786da945b 0x22a651689031151 0x22a40a281411971 0xee451683c7161e)) (q (w 0x6b437b45678ace 0x159a0d6cd150e6a 0x128448848a9878a 0x1d5c29f87ee9223) (w 0x314e1e38a2d98a6 0x252c48e84070ab5 0x602675c0090876 0x37c43854d09939e)))))) (q (q (q (q (q (w 0x14fc3fb4d158ebe 0x14fc38d4d2d8ebe 0x29846844d318e16 0x10d42e84d518992) (w 0x35442ad8d0913c2 0xbf22e8c3c5077e 0x19640fc8329077e 0x9cc12a45af8b5e)) (q (w 0x35ae3008d578b7e 0x28ec25483bf078a 0x13cc68484350b5e 0x28bc2048583097a) (w 0x43c6a885d1042e 0x2e4400580090302 0x200429e875c8b5f 0x200c6f8871c8ba3))) (q (q (w 0xe1c0c78d150a7a 0xee41e288b5008a 0x13cc5c888ff07ea 0x2744268818109ee) (w 0x16bc5168bc70016 0x13444e84387821e 0x336245ac00b178e 0xf1c1c34a2f8016)) (q (w 0x200c29d87f6870f 0x33660c78df09477 0x273a68ac53b0df9 0x101424e8d6f96ea) (w 0x6042d783c7145a 0x19641944387870e 0x16be4dc86190b06 0x14fe365853f0ee9)))) (q (q (q (w 0x26e6365853d0ef1 0x3626401853d0ebd 0x1d2e3cb853d0e95 0x13b4273815908e5) (w 0x18b43234d938302 0x28b421f8d928c8f 0x4341c381091372 0x14f43854d939aa2)) (q (w 0x29bc47f4dab8e3a 0x133430f84f50c46 0x26b26e8c18105e6 0x37562488159097e) (w 0xee42a88cd90089 0x13dc47f8dab19b3 0x16fc04982f109ea 0x26e421f805308ee))) (q (q (w 0x174427983871ba2 0x35446c98dd51b12 0xbcc52a42f18302 0x364e1a383d294ab) (w 0x354462983c705e1 0xf146f98a9885e3 0x1b7408284970336 0xed254cc045070e)) (q (w 0xd9c33488b70396 0x2a641948973077e 0x79c36582f10772 0x7c40f981eb03ea) (w 0x13d41c3853f0302 0x10bc4d641f38302 0x424265809b1752 0x7ce0c0838703e6))))) (q (q (q (q (w 0xd9e2798be51359 0xf143a58cb1158d 0xbc447f83b9008a 0xd9c1f98d890ba2) (w 0x13d40c08a2d0212 0xe1c0c081f31372 0xd9e1e2891c83e7 0x1104178855b160d)) (q (w 0x56466c41f383e6 0x362427b84ed1b56 0x60451683c50e96 0x60427a81f311fe) (w 0xbc60a484c483e7 0x162a0f9c3c703e5 0xe1e27a84ed09e6 0x14fe0c084c5893a))) (q (q (w 0x149a3a5c1091755 0x7ca4d6c43702a2 0x7cc42e8181070e 0x10f44e041f38302) (w 0x6042018d6e870f 0x132c4c041f383e6 0x1141c68a869303 0x26e656e83b90cd6)) (q (w 0x63c1e28c1911e5 0x34c448083470aa2 0x1140f9818109ee 0x23ce0f98d2d0772) (w 0x23ca4e0c2ad0be1 0x23ce0c084f5078e 0x14ee3ca853b0f2d 0x2c523cacd150df5)))) (q (q (q (w 0x60447989cf09ea 0x1e5c26489b88f2f 0x63c27b89cf1a62 0x60427a89211202) (w 0x7cc1e38a2d11e6 0x273c22a8ae483e7 0x7cc0c0879789ea 0x13245b0852091e7)) (q (w 0x28b40f9818111e6 0x6042c881f291e7 0x1eb20f9c3c711e6 0x14f60f9874d0a7a) (w 0x26ba479c431139d 0x13cc47988b31356 0x13b42798a2491e7 0x112480c18109ea))) (q (q (w 0x63c30089a307c2 0x2a1e6a889009373 0x26e22e8c9a10ba1 0x273c29f88b308a2) (w 0x2e9a4d0c1810aa2 0x1144335838d07be 0xcf44e78a2d1166 0x13d447f84f71b56)) (q (w 0x6042a8818f0a7a 0x26846c485d1150e 0x13dc6d5833d145a 0x14f40c084f511fe) (w 0x1244684453d950e 0x6045438a2d0a7a 0x17460d586e88a7b 0x23fe0c089ab1345)))))))) (q (q (q (q (q (q (q (w 0x268627688b11449 0x266451d49a38302 0x7143ca804511fe 0x14f42a8818f0386) (w 0x60427b88d1067a 0x268c38781f31172 0x69c0d886ea91ff 0x26ae048818c9347)) (q (w 0x13b429e81851b45 0x155c40c41858302 0xf2429e45578f6a 0x61429f8b171373) (w 0x70c0e2804514d2 0x19dc2a884f7031e 0x23fc29e81f30302 0x14fe2e88708830b))) (q (q (w 0x174638181b10e49 0x79e0f381f11861 0x60229dc8c10a75 0x2bf20c2c18509e6) (w 0x9c403646778296 0x1e7a138c0bb0182 0x29a41ec45578aae 0x6165c881849183)) (q (w 0x14ea47fc5b108e5 0x63c0e280451372 0x60425789210f2a 0x7cc45c81850a7a) (w 0x373c3ca40458e1e 0xcf40c281811332 0x14f45d781f31172 0x1160228a3b0e1e)))) (q (q (q (w 0x60402284f711a1 0x1f22022c18109ea 0x22c402241f38786 0x6142c889010302) (w 0x268c29f40458302 0x1c540d387328303 0x14ee0228a7a830b 0x1e9a29ec0450d09)) (q (w 0x654375453f934e 0x18ec3fa4591833e 0x31543ac46858ff6 0x1fc2375cd790e3e) (w 0x68c3e9470f96f2 0x1f440db86fa8f2b 0x1142a548b98fe2 0x1e563ca87568a97))) (q (q (w 0x1d5e3ab81950e75 0x1cd438b81910ea1 0x24060cd870891a3 0x1522444c8890fa5) (w 0x68c5904549808a 0x268e321853c9333 0x225438f81b10dfd 0x26e63ca87fc912b)) (q (w 0x28b616982cd1ad9 0x28ee3e885df0fad 0x29ee3ee863b0fad 0x2a1e40c86430f69) (w 0x2062480c1951201 0x9542df4a998c76 0x2d861e387a695fb 0x200a5bcc3b911b5))))) (q (q (q (q (w 0x1d125c8c7ef090a 0x23de47b83930c76 0x1f6228cc0450a31 0x1d62473c8e7133e) (w 0x2c3c3ea873d032a 0x2a6654c8820933f 0x23da42bc04510ad 0x12143af48f786d2)) (q (w 0x1a443ec4b0f8eaa 0x6cc3ea4ba78d1a 0x1a1c3fb41b3912a 0x1a1c4014bab8ff6) (w 0x1a2461d4baf900e 0x1a1c3af4be594fe 0x1a1c40c4c538ec6 0x12243834c55903a))) (q (q (w 0x349c3e84cb18d0e 0x21ce43987d899b3 0x240438581a70e55 0x20a414448d191a2) (w 0x11450f490196c6 0xb341698bc0943f 0x331e1068cc69a13 0x85620482150b09)) (q (w 0x345620482110b05 0x1ed2661c0451985 0xa22693c819040a 0x5ca696c2ad1a8e) (w 0x1143334d318236 0x1cac0d586ec8ccf 0x35be66c87f09aa3 0x35e640881a30ec5)))) (q (q (q (w 0x36263d781a30e99 0x36026d5c2051251 0x360c4d84d819882 0x16462c88d509363) (w 0x354631e86411045 0x35443db86390f71 0x1536022854c9ba3 0x146a43ac04510e9)) (q (w 0x1142a3451b808a 0x1476022851c8a8f 0x119254ac0451529 0x1142334465808a) (w 0x118e022846288cf 0x11a2230c04508c1 0x11445e4469808a 0x277602289dc917b))) (q (q (w 0x2b2553c045154d 0x1145fd40ad808a 0x229602288a497f7 0x159a4fdc04513f5) (w 0x1144544567808a 0xc1602283049153 0x207a022c0450bd1 0x1d822f4c68d069e)) (q (w 0x13fc2544def877a 0x172c13986009be7 0x172e214846484e7 0xeec0564df58a42) (w 0x37fe21788b29bf3 0x22cc700c4951655 0x35442188b2a9c07 0x381e1e487609c0b)))))) (q (q (q (q (q (w 0x125440f88750e09 0x2cac407888b0e4e 0x354427a84ef09fa 0x195470288b30806) (w 0xc7c60c48758636 0x13f46a8431f855a 0x19e4339831c9c0b 0x38261e480ac863b)) (q (w 0x2aea705c3c10159 0x13d46a84e0d871a 0x180c22a8b2a9c1f 0x165c1508e11980a) (w 0x19cc18f881f07b2 0x1fe418d86551aa2 0x1c9c0cd833510ea 0xb1c708431f9c0a))) (q (q (w 0xc7c0568d510b2e 0xc7e18d86551a72 0x1c9c0cd867310a5 0x19cc1ec4e119c0a) (w 0xc7c616881e9c27 0x66c43a87f90ce6 0x383c4078e050e4e 0x384218fc31b1a72)) (q (w 0x383c407831f1b1e 0xc7e18d8d3910ea 0x203a707c34f1aa1 0x354433984f51602) (w 0x381439388750ff2 0xc7c3ed8e0f103e 0x1f6a18fc31b1a72 0x26543d048758776)))) (q (q (q (w 0x1c9c1de83c90fb6 0x34e618f8e051603 0x6d4707c4f5101d 0x38561de87da9c23) (w 0x1c9c6a88d391c22 0x2f7a69cc31f1c0a 0x3012708c673126e 0x165c7084e178ba6)) (q (w 0x381439381b5066a 0x34e440f83bd0fb6 0x354418d8655063e 0x2a8a32acd511c1e) (w 0x17544274d398946 0x38161e387609aa3 0x2aec707c3c50159 0x38661dc87da9c23))) (q (q (w 0x386e32a83c50f6d 0x1eda70ecc190f41 0x1c9a70fc655078e 0xf143d084f708be) (w 0x1f6c6c6819f1046 0x1edc33984f50772 0x117e70f87610caa 0x387c3b0819b07b1)) (q (w 0x117c0ea8727068e 0x1edc33983b90fb6 0x363627a88230caa 0x24840e788f907a9) (w 0xd1c6c682ad103e 0x1e840ea87270336 0x1d8422f83bf078a 0x208c1dc87db1c3e))))) (q (q (q (q (w 0x19543db867309ea 0xab4653881e88bf 0xee43ed83c50f42 0x1f6a6c6c6550f6e) (w 0x19543db83b9055a 0x388603f84669c3f 0x386632a8e190f6d 0x1532711c47d0a99)) (q (w 0x13942924e258ce6 0x19541df87b69c4f 0x12841508d8c9c53 0x386c3d082ab0e0a) (w 0x132c5074d8d9c32 0x117c712880e9c57 0x2efc3618b049c4b 0x174c1fa859b09a6))) (q (q (w 0x18042cc86030baa 0x38643c287eb102a 0x362c1508e1b0f42 0xa84606860089a7) (w 0x120c6c7847d09a6 0x203c71287f908fe 0x142c41144d388be 0x19cc5ae45998e4e)) (q (w 0x134c582c5c71c32 0x134c6c68b0489a7 0x8a611480aa89a7 0x2efc2f882230155) (w 0x19a433586330b86 0x387c33f86730f0a 0x208c2b28e1b0f42 0x203c712848d167a)))) (q (q (q (w 0xe34269881f08be 0x1f2c1c7839111f2 0x19cc55d8e191c52 0x1e84269881f1c32) (w 0xd1c70940ab9c36 0x100c5ba884d0e4e 0x153423e84850ff2 0x117c40786730156)) (q (w 0x134c40f8e1f1c32 0x305a055ce1b0f42 0x19cc1eb8b05871a 0x134c40f8e1f1c32) (w 0x362c5958e1b0f42 0x30b43fc40ab8156 0x2ac0d18e0489a7 0x1edc22f880f1c32))) (q (q (w 0x242c40f40ab8caa 0x10a41fa80af0dc6 0x61c17889e102ea 0xf0c055853d1aba) (w 0x1fe42f1806f0272 0x6341e487a1011a 0x1c1434880df0272 0x1c9c0d78743036e)) (q (w 0x68c3b0818f036a 0x21c04086ce85e3 0x195659480ba88bf 0x19a25aec0e702d2) (w 0xb4c0b68bbf0626 0x36360608b430176 0x36346c7c4a716ed 0x14f25aecb5d024e))))))) (q (q (q (q (q (q (w 0x381640f8d8d8bba 0x1b3c01a8d5d16ba 0x117c0c6813b027a 0xf0c1e487a105e2) (w 0x6dc38286910156 0x6d439381af0e86 0xbc60c781a30ec2 0x1a445aec0ab0a79)) (q (w 0x384e3d0881f0bba 0x38666ae8441030d 0x5d408c80e70ca9 0xf2470c8e130cab) (w 0x1b3c030813b0786 0xbc407a80fb08be 0x1d8439387430e0a 0x68c0da81af036e))) (q (q (w 0x26245df42f1831e 0x117e1d583a702da 0x2626055868d1b19 0x2efa709c2f11c29) (w 0x39405c8d7b059e 0x207a08cc1190236 0x46e3ed82d51312 0x2e401d811d14cd)) (q (w 0x357443a87a10236 0x1840288143028a 0x46e38287270fb6 0x5f208ec357177d) (w 0x231440d48758232 0x288c57285c30b06 0xb5440f850b1046 0x26263a180670542)))) (q (q (q (w 0xf8c08ec35b0239 0x117c43a80651312 0x94015801f005a 0x1f6c067811b0d9e) (w 0x46e3a187050e4e 0x47422fc3af07c5 0x7324c4c06510eb 0xb3c5df80e5074e)) (q (w 0x7363a180651312 0xe9c5df82cf19e9 0x73408c81730756 0x39413141198e86) (w 0x21d405782cf177e 0xeac6988d7a839b 0x46c08c81cd00ca 0x65c39387050e86))) (q (q (w 0x384c3b0819d0342 0x46617887db031e 0x46e03283ab02f1 0x3945df82cf08bd) (w 0x35f20e6c11b023a 0x73409381730076 0x2efa0e6c11b023a 0x47407281711bd6)) (q (w 0x2dc6e08bbe82e3 0x7340b881270076 0x1c143a1811b023a 0xef43b081a1032e) (w 0x46417887db031e 0xf8c05b81268237 0x5f20b8c16d02d2 0xeac6bd81cd8246))))) (q (q (q (q (w 0x344c5df426380ca 0x21d608e83a702d6 0xf8c16788cb177d 0x98c08e817110ea) (w 0x6840cb87050e86 0x46417887db031e 0xbc43ed8def0236 0x1c9c0ce8dee8233)) (q (w 0x46617887db0232 0x46e2a883af0d59 0x47608c880f031e 0x206a131c5e30a79) (w 0x119c0ff856b0b06 0xabc2d1828b172a 0xbc63fc85db0e0a 0x47608e8dcd1bdd))) (q (q (w 0x203c2b5c18f0aa1 0x140425448758232 0x47408c880f10ea 0x232e2ed853c90eb) (w 0x28124c4c0ab0ff2 0x15441268509159a 0x63c45b887503aa 0x47608e8119101e)) (q (w 0x93608c81d5101d 0x119c2c383f705e1 0x33743fc85a316a6 0x128c248868b103e) (w 0x11f42848a051046 0x1e8408c880f0aa2 0x67c3b0818f0792 0x4743ed824d0e0a)))) (q (q (q (w 0x1c9c0cd8e06849b 0xbc608e87db049a 0x1e841568595103d 0x203c0cd876105e2) (w 0x1c9c0d887050232 0xbc608e87db049a 0x17cc1c685c30cdd 0x1774411834707a6)) (q (w 0x12ac26f89d50d1e 0x16542a8881f08fa 0x280c0cd8761031e 0x6c43828119101e) (w 0x93439381a70e86 0xbc4704811d0fb6 0x934393819b0ec2 0x5d208ec11d0fb6))) (q (q (w 0x1f6a126c0610276 0x208c1c683af121a 0x140427f86690e4e 0x203a178c4df0ce2) (w 0x1fe417883d39746 0x14844b2843b103e 0xbc626d84df023a 0x137c1788ab11ab9)) (q (w 0x5dc0dd806a85e3 0x2fe441145a382f6 0x273c5958727101e 0x274c1e94875909a) (w 0x20bc3fc8b77103e 0x35740c3843b086a 0xf4e178811d0786 0xd1c511c671156d)))))) (q (q (q (q (q (w 0x1c9c411811d0156 0x299e5728451109a 0x19a43db86231255 0x299c3ed83af0772) (w 0x2b94228884d0e4e 0x24ae33880ab1046 0x19ac1d284351ab9 0x24ae4958b2b08a2)) (q (w 0x2ddc3938df1103d 0x33441ec4a67909a 0x11cc3db87f900fe 0xedc3ed82ad077e) (w 0x2ddc20f8419103e 0xf043d08c1707ea 0x19c408e8785102a 0x1d841d283690cf6))) (q (q (w 0xbc4495815f07a6 0x203c4f184d287a7 0xfd44e7881f083e 0xebc33585cd0b8e) (w 0x14842718671023a 0xbc449583d31aba 0x2cac53388228f0b 0x299c2e685be94cf)) (q (w 0x28a2533c7a104aa 0xd1c43a838d12fe 0x2cac393880f1046 0x21d6055884d139e) (w 0xec45df8cc71449 0xfbc50b855b182e 0x1f6c59e8a6710ea 0x357429084e30f0a)))) (q (q (q (w 0x474178892b07a6 0xefc5d0866885e3 0x50c1d282530716 0xf4e0078bf31aba) (w 0x109402142f185e2 0x12f450b83f4884b 0x27b439347858a42 0x25fe03f8c6690eb)) (q (w 0x17cc2e184291269 0x1532533c5db08ca 0x46455bc4850d1e 0x2e861788cf0959b) (w 0x1a3c055853d117a 0x2d2440248bd8bba 0x46456687f9117a 0x1c9c1c68d928233))) (q (q (w 0x13fc28086691046 0x1a3c1568119101e 0x259440f411989be 0x2fe208cc4df0232) (w 0x113c65644ff871a 0x2efc641855a917b 0x12841d083a31502 0x171c65384a70cd6)) (q (w 0xaac1568705103e 0x27ea566cd5d0542 0x173459549fb8bba 0x213c2498b7698cf) (w 0x2643674cad8b8e 0x107c20c89e299a3 0x25be2ee896e99e3 0x17a634485e91045))))) (q (q (q (q (w 0x1f6267ac06f08d1 0x10a428e4d1393ba 0x344e68986f69a63 0x35f608581071159) (w 0x162a256c4ad1969 0xfcc25188d50b36 0x169c5a048d587de 0x2d064d287628b4f)) (q (w 0x29fa65ac67514f9 0x1f526c9cbc90d22 0x2e9e5d3880d0d1e 0x25142fe86530f16) (w 0x13d45d384ef1656 0x13d45d38b2b0ba6 0x180414b8a969b83 0x162c1fa8da30ba6))) (q (q (w 0x239c24e84ed09e6 0x364a54bcdc111da 0x37063358983180e 0x2f226e6c2e50f91) (w 0x368a6f5cc3b0d16 0xfcc2e98601016a 0x154427a88e7139e 0x13144734def952e)) (q (w 0x3702262c4f51bde 0x2a5c5d385a5181a 0x2e9a262c4c511da 0x131454b84a1093e) (w 0x1f4434887f0898b 0x18a460845a5898a 0x2e9c5a888ec952f 0x338c34886fe96a3)))) (q (q (q (w 0x16962d284c500ee 0x17ec15086751269 0x2d4420f887f174e 0xb346c94935898a) (w 0x17ec52c893505a6 0x17ee5a88ba711da 0x24d65a88d8f174d 0x3036332865317bd)) (q (w 0x17ec49a84b308aa 0x107c5d388ed098a 0x13bc59445fb96a2 0x23b42fd85a51823) (w 0x30122d2cb51174e 0x17ee2ad85bf0522 0xafc1608a591b25 0x1192671cba711da))) (q (q (w 0x194c3c54d8f80de 0x12cc22a8ce30bfe 0x107c2d280ad126a 0x13144768ba716a2) (w 0x13122d2c85d098b 0x29a429f478b89da 0x21761c989148a7f 0x162a476c9cf0989)) (q (w 0x16943c7878b0aca 0x1f5a3c5c423098a 0x37aa49ac81d0d16 0x1e2c49a859b180e) (w 0x260c262878f0b4a 0x16962d285fd0cd6 0x16962d285d311d9 0x70c3c5c4ab0aa1))))))))) (q (q (q (q (q (q (q (q (w 0x23b61e387b48387 0x13142d284f511cd 0x16962e38caa898b 0x1472473c47d08c9) (w 0x131429e4935826e 0x16e42278a8096a3 0x32ae0cd8a88974f 0x912671cd1b0fa1)) (q (w 0x1802122c42b0d66 0xc4c1b1442b8942 0x2c40ba46b38cae 0xf642f6854c9a37) (w 0x37c0ba4d938c9e 0x7e40fd82d89b83 0x37be247854a9bd7 0x882695c3591a55))) (q (q (w 0xab46554e07804e 0x3856297851a9c27 0x28a26e1c1cb1b85 0xcdc4fc4e19867a) (w 0x387e1db84c49c37 0x1f4a35fc5e10d7d 0x562712c7db0cba 0x13142a64e299506)) (q (w 0x38560978e149c5b 0x1e9a717c3cd16a1 0x1312503c713140e 0xeec3cf4e31877a) (w 0x15440ec870300e6 0x131423e8e310ebe 0x203423e85509c67 0x29e05381169c6b)))) (q (q (q (w 0x1cb419282030512 0x1e7c3e4833d01de 0xee41dd83b70f6a 0x1cb63af88130fd2) (w 0x20823cfc4f31341 0x38cc33a86730e5a 0x76438181c5031e 0x203471a81d70e4a)) (q (w 0x6544ae41c5898a 0x4fc0a186d28e5b 0x42408786d292bb 0x1f3419b87ba9343) (w 0x13141ec87509c67 0x200c09b87c89c6b 0x1f6c66b88229c6f 0x356c3ea4e398f6e))) (q (q (w 0x25d603789749ab7 0x24260fb85d51211 0x2aa71dc6410a79 0xcdc3b84e3d8c7e) (w 0x1edc1dd88230fb6 0x2dcc6ae4771878a 0x127c720c53d1c7f 0x13141e0808f0156)) (q (w 0x1dc44074e438776 0x203a3b8c5d91c86 0x10ec24f8d5d008a 0x206c4dd840308f2) (w 0x2ac41183370ee2 0x1f6c262808f023a 0xf041e287b70776 0x100c70084788ee3))))) (q (q (q (q (w 0x38047204e43811e 0x1dc4721881b0bb2 0xeec262808f0156 0x16d414f47718782) (w 0x180c3008403043e 0x87e5cf847708f2 0x1dc440f84a1058e 0x2b23b8c08f078a)) (q (w 0x38e440f4e4184c6 0xf1c1e480ad023a 0x2a7271cc645077a 0xf1c3db8337023a) (w 0x38e42e383bd0fb6 0x2a746f98822953b 0x1c9c4a887429be7 0x4742a881c1037a))) (q (q (w 0xf0c3e583c70f6e 0x37cc1de87db098a 0x165c711889292a3 0x254440784c5023a) (w 0x25461de8a9d1046 0xf0c6f9c3c90f45 0x2c024a8c9510ab6 0xf1c3db85cd0a16)) (q (w 0x254440f8a9d1046 0x38343354a9d823a 0x254440f84c5153a 0x1f6c1e480ad023a) (w 0x9a42dd4951877a 0x13144c44a9d8cd6 0x13145ae4989879a 0x33425aec3cd1603)))) (q (q (q (w 0x100c04d89bb1482 0x17643d0881b0876 0x26264c48b5d0bba 0x208c520cc170a15) (w 0xcd419b838d0e4e 0xf143db83d907ae 0x131408e85dd0f42 0x26244028857079a)) (q (w 0xf3426287cb0156 0x4dc45f88049313 0x33464a887610252 0x2d742ed87710ff1) (w 0xab415c87a10e0a 0x23c10f47719312 0x87e25083c5058e 0x9fc4c4c38d193d))) (q (q (w 0x2ac09b853d16bb 0x1f2c4a88761023a 0x87c05683cd098a 0x224a711c771103e) (w 0x35fc4f1855b0aea 0x2446488821f0942 0x1dc440f8e23100a 0xcd419b85989aff)) (q (w 0x388e07687648b33 0xcdc2cc8b711045 0xf34262811d07b2 0x10fc12885c09c73) (w 0xa8461f829e84a3 0x156c2bd85751c72 0x203a2bdc3c50f6e 0x11e423e849d10aa)))))) (q (q (q (q (q (w 0x2f4261fc9510ec2 0xfd427887271312 0x30fc2bd8b2707f2 0xf3426283c50f6e) (w 0x25443b08771103e 0x15ec5ae80ac8af7 0x4740558cd10a7a 0x1dc440f83cd098a)) (q (w 0x26241eb457b8f96 0x131408e80ad0556 0x11b42df4b5d879a 0xa5c14d85c7194e) (w 0x35fc382857b16ba 0xf52236c771103e 0x113c64f838d0b32 0xa6c2e38ca70b7e))) (q (q (w 0xf34262811d052e 0xf6214bc3c50f6e 0x224c150844f0b32 0xf34262811d17be) (w 0xa7c63988228af7 0x156c2bd85770b2e 0x131408e89530b7e 0x171c1e287b7079a)) (q (w 0x156c2d28ba68af7 0x329c48585c7180a 0x169465d88228b4b 0x15ec1488c9f071a) (w 0x1edc1e684c5023a 0x390440f8297078a 0x1fe41e684c50156 0x323214bc77108da)))) (q (q (q (w 0x15ee1d7846d83a2 0x207c34384f51045 0x2ba61a78ae88ee3 0x178c055853d0ee2) (w 0xb7a3b8c3bb015a 0x2ac3b8880f0bd2 0xeec05689510ec2 0x1774574881e8ee3)) (q (w 0xeec05680ab0a7a 0xde2574c2970fb6 0xc8c19282031312 0x1fac1a78823067a) (w 0xeec05680ab102a 0x28ac393812b01de 0x25443b087710ff2 0x15ec3a183b90f6e))) (q (q (w 0x8fc63a89d48407 0x15440ec870512de 0x25443b083bb015a 0x207c34388230a2e) (w 0x1dc43fc8ae90406 0x80e3e582970fb6 0xeec05680ab1c09 0x1f6c101880f0bd2)) (q (w 0x25144594517852e 0x1d0c1d78c9e8fd7 0x11cc23e85350e87 0x100c4a887610bd2) (w 0x10a470a87428a6b 0x14f42f0881b0a6a 0x2ac2f487710ff2 0x1faa29ac3bb015a))))) (q (q (q (q (w 0x20143a1c43b1692 0x14f42f0881b0a6a 0x80c40785e90a2e 0xeec05687710ff2) (w 0x1f2c05582970fb6 0x25145ad89648407 0x292414d8840852f 0x16fc48882971c7e)) (q (w 0x171c6ae89510876 0x19ec14445178406 0x14d41b683d68a6b 0x2efa2f4c67100fe) (w 0x17a43d082bf1306 0x1f2c4a88761023a 0xa8428b87f90b8e 0x80c4498ca7046e))) (q (q (w 0x2efc58c8c268ee3 0xd3c69f83dd0f46 0x8dc3b887db0776 0x327a3b8cca71126) (w 0xf7435647eb87ba 0x121455e87f8902b 0xfd42f885f31872 0x170c5df86330c6a)) (q (w 0x19a43358c171696 0x205440f83dd0542 0x170c34a87048c6b 0x203c31a866b059e) (w 0x1fac40f88150aa2 0x19c415083e107ba 0xf861018d5d0cf6 0xd7431b8b5b09a5)))) (q (q (q (w 0x19ac18985cf177e 0x299a31ac3e30cd2 0x7c234ac07f090a 0x10ec1c380290136) (w 0x10b23f5c9e316e6 0x134a216c6c7008e 0xea41d68bbf0fd6 0x80c3388d5d023a)) (q (w 0x1374595863689a7 0x54a363c1f91186 0x1fae293809b05e2 0x20561018d5d12a2) (w 0x19a433d86c70b96 0x1fc6ae84d3182e 0xeec3d089511a96 0x21d22e5c4850406))) (q (q (w 0x1a54157870503a6 0x172c6ec86331046 0xee43db83e10c6a 0x19a4311811d1a96) (w 0x207c269866b0b9e 0x19c46ae83bb0f42 0x3722269c20312a2 0x2dcc21d83870052)) (q (w 0x357426987f913c6 0x4742a640298406 0xa423e82030ce2 0x76447385508053) (w 0x1fe403f893b0e0a 0x1542269c4290876 0x172e23e8c4503b2 0x76410c822f0171))))))) (q (q (q (q (q (q (w 0x161c1fb87050b06 0x299c2f78467055e 0x1e8422e807f0b96 0x26ec3fc44678776) (w 0x156c37785c308ce 0x54c4a48051009a 0x134c293809b1852 0x207c014880f0af6)) (q (w 0x25446a5867b0ce2 0x80c1dd87a11aba 0x3502014c3e10772 0x1e8c335855b16fa) (w 0xa61dd80290b8e 0x1bc03f829f0f41 0x2efc26e82691bea 0x19ac4b28ac5158e))) (q (q (w 0x16942ff8c830aee 0xf8623e87f90b8e 0xb0415f8ac51bb1 0x47415085e90f42) (w 0x80c4a88d4b0f96 0x145c3fc80290fb6 0x2fbc5628c4c88cf 0x320c1f089530f46)) (q (w 0x25446a5867b08ce 0x1dc428b82031aba 0xe3465d87b687c3 0x208c3d1866b078a) (w 0x1f6c338811d0b4a 0x156c28b85c70052 0x111a233c20307c2 0x254c23382670522)))) (q (q (q (w 0x1fe21f0c3e10ab6 0x1f2c3d085e91952 0x35744a88d4b023a 0xa8401487db0406) (w 0x19ec33885f288cf 0xcd4511882289a7 0x203c0ea872713aa 0x134c28bc485188a)) (q (w 0x1edc21d85c30ff2 0xa441e285c10b76 0x47405582a108ce 0xf8440f80290fb6) (w 0x119e1018d5d142e 0x1fe408e80ab0a2d 0x145e08e83d889a7 0x357450b86710b32))) (q (q (w 0x17a43d083c50f6e 0x80c6a580290fb6 0x16663e5811d12a2 0x137458e45a58ff2) (w 0x5bc01b803f03e2 0x260c33283b51bb2 0xa42dd829b0cd6 0x35741a88467142e)) (q (w 0x1faa01fc20317a6 0x35741a889510b6a 0x24ca01fc03f0406 0x2db45df416f81de) (w 0x71c060822f007a 0xa7c0ff816f0e4e 0x363c1e287b70156 0x13c41fa429f8cf6))))) (q (q (q (q (w 0x119403780bd007a 0x23e40278bd10e4e 0x1fe4233867b0ce2 0xfc2e0842917a6) (w 0x285c1e287b709a6 0x1c144a88d4b1aba 0xab43d082030572 0x1f6c1f0881f0b4a)) (q (w 0x1704214829f0052 0x1edc2698bd3007e 0xab438287a1078a 0x25446a585a50572) (w 0xf8440f80290fb6 0x119c1018d5d142e 0x107c258403f8ff2 0x2f4439381d5053f))) (q (q (w 0x352c338892b11f2 0x166415c8705142e 0xf8440f87f9007e 0x35744a880290fb6) (w 0xf2c1a888150406 0x357401489510636 0xab42f4403f8406 0x1edc1e287a106a3)) (q (w 0x4743e587f9007e 0x1f6c4a882031a96 0xfe1f0881f0052 0x1e12233c43b160d) (w 0x119c48e829b1062 0x357401f843b0b82 0x24c52b403f8406 0xfc2ad89bb0132)))) (q (q (q (w 0x24e1018d5d0876 0x19c429a836d1575 0x25b4377436d855a 0x33ac5b981ed08fa) (w 0x149c04d836d00de 0x10ec04987a1055a 0x1f2c33d8671023a 0xa43ed82031aba)) (q (w 0x24e01f83e1103e 0x1c9c0ea8c2d101d 0x1c1408e84d397a2 0x324c36744dd8572) (w 0x19ac5f981410b66 0x19c426e838d11f2 0x1edc01f855b1aba 0x1fe41a887a1078a))) (q (q (w 0x1f6c1f0881f0126 0x4744a88d4b0052 0x166615087cb0406 0xe3433585b10a4d) (w 0x137401f82031aba 0xf143db86710b32 0x24c3fc83510f42 0xa43ed83e1103e)) (q (w 0x80c08e89511a96 0x27646ae44dd8f96 0x1374041808903da 0xd443d082b90e0a) (w 0xf8440f80930ff2 0x25446a580290fb6 0xfc3e58203023a 0x50447c84d28b33)))))) (q (q (q (q (q (w 0x20c04481ed0b32 0x19c415c870509ba 0xf143db803f1aba 0x24c3fc83510f42) (w 0xa43ed83e1103e 0x80c08e89511a96 0x4741eb403f8f96 0x20c17888f88107)) (q (w 0x80c01487db0ce2 0x113c571403f807e 0x24e06788ce8107 0x1b8a014c3b70051) (w 0x25443b0420380fe 0x329c11b889285e3 0x134e6fd8db887c3 0x137605682ad0be5))) (q (q (w 0x19c442f8a390f7d 0x170c1508d5d0cf6 0x32222ccc5c70f92 0x12f429245a59712) (w 0x30a2f4cd5d0b97 0x1d242588db5006e 0xfcc33885410b32 0x377201bc7bf0b8e)) (q (w 0x10ec28f8037139e 0x352c6ac88ab07e6 0x2e746ae85e9027a 0x35742f4816702da) (w 0x2e8c3e440379a42 0xdc5608ae48a3f 0xfc32f85a507e6 0x8e40818126806f)))) (q (q (q (w 0x10242c18db90476 0x285c3d2855b17a2 0x352c12a83c50416 0x4f40b581670b7e) (w 0x17344f084351156 0x2284690803707ea 0x19c42d2838d0766 0xfc32f8d5d1ab2)) (q (w 0x59e1f7884c806f 0xfc456383ef1655 0x4f42d1420b806e 0x1ac0e384d28b33) (w 0x379433c817b02ee 0x379433c84d282f7 0x168e338885289a7 0x11f424289310f7d))) (q (q (w 0x68c0bd88ab0b46 0xfbc2cc8d4b1ab2 0x72c493417b9aba 0x108c2c187c68b33) (w 0x5c4016802b118a 0xbac0be82a11156 0x1eec0e483e302ee 0x35642cc8ddd02f6)) (q (w 0x171c3e485c3167a 0x198c311803f0cbe 0xc641898de50416 0x5c601b83f10c6e) (w 0x1eec1dc8e190f49 0xfc32f867909a6 0x5c46dc8de50c46 0x1eec15c885082f7))))) (q (q (q (q (w 0x73c0c781d11b6a 0x36e40bd8ddd124e 0xdc3388de502e2 0xfc32f85c70f92) (w 0x5c601b84f90416 0x59c01b417b8cd2 0x13e44868de485d7 0x22846dc819b0ce2)) (q (w 0xfc32f8037071a 0x5c60b8866905d6 0x2b2175c1bd124d 0xbac6ee83c90abe) (w 0x10ec3df817b1142 0x1f240b88d4b030e 0xdc10585c30b8e 0xde6ae803f0cbe))) (q (q (w 0x5c65df865d1ad9 0x152c0bdc51108c9 0x3892105c67b0ce2 0xedc6ae42eb876e) (w 0xf5c58283f489a7 0x4663388acd0232 0x2a4c4cd85cd1395 0x144408c8e248a23)) (q (w 0x288a08cc11d1aba 0x4746f845118cf2 0x141c6b385051046 0x1e82282cacf103e) (w 0x357428285998782 0x168e0e585508a0b 0x46671285050231 0x1416338807f14cd)))) (q (q (q (w 0x16646ae83b70231 0xf046ae41199aba 0x16962478a948b33 0x1d842f4c3c31ab9) (w 0x68c33885488c6b 0x203c31a88051742 0x4666ae82eb0232 0x5c2175c671131d)) (q (w 0x5c66ae83a10746 0x2b231ac3350641 0x14d603785990a6a 0x63c3ca88bb0ff9) (w 0x25dc22e8d671832 0x2b433c8bff0146 0x1eb42698e250b32 0x200a331c1190cba))) (q (q (w 0x3064401469597be 0x1b8e19a89768d8f 0xbee62d830f05f5 0x200c40383370cc5) (w 0x28c63a8b770a16 0x359c17d800b001e 0x166433c8bff0dc6 0x1eb416e84d31c4a)) (q (w 0xf0c08c865d18b6 0x19ec44c42fb9aba 0x8fc712806f015a 0x198e2cc84d305f6) (w 0x19743318c9f1005 0x357417d83830232 0x1bf40ea87fc85f7 0x67c3ca8d670707)))))))) (q (q (q (q (q (q (q (w 0x46432e86638336 0x1d865ff84d31c4a 0x57c1ec839b07ad 0x5543d687770ffe) (w 0x14d411f838b00a2 0x35741b48671077e 0xab417d81190cba 0x166405684d31c4a)) (q (w 0x19c43b08e0d0ec2 0x134c7128599015a 0xe6e02a88bc85f7 0x156c14482a11905) (w 0xe6c2df85b9047e 0x2b433d817107c2 0x19ac2e3806f0b32 0x197417d88030b8e))) (q (q (w 0x4fc0b942fb8232 0xefc19b87ac8737 0xc641cd87571412 0x5c46018c0f100e) (w 0xb4c0578a2d016a 0x19c42e3842b0942 0x389408c865d1aba 0x3c051809d09a6)) (q (w 0x2d62cc82fb0016 0x197405a886f1005 0x38942cc80ad0232 0x142a1cdc67109a6) (w 0x201c144823f18ea 0xe6c54483371ace 0x19ec33883bf0f5a 0x3c051806f1aba)))) (q (q (q (w 0x200c15682fb0016 0x389408c865d016a 0x2d62cc80ad09a6 0x1e546b388b70ff9) (w 0x28c05a818f0336 0x2ffc17d800b001e 0x38942cc81190cba 0x141c51240a389a6)) (q (w 0xf0c05140b58a02 0x19c443740a39aba 0x1e5464687fc85f7 0x2904403439b831e) (w 0xf644ca83371ace 0x38942cc80ad0ce2 0x200c2f484d30736 0x1eb415081190cba))) (q (q (w 0xe6e64f81190cba 0xe341d2875707ad 0x357433882a10736 0x19742698e250bd2) (w 0x315c37e439b8232 0xd861b0823d0076 0x140660185cd0a15 0x5ba283c4fd1acd)) (q (w 0x17a45ff85070cf2 0x2b410284d31c4a 0x46432e87ad0b32 0x81433c83248a0f) (w 0x389419b8599015a 0x46432e87ad09a6 0x67c3ca83828a6b 0x1dc633888388ec3))))) (q (q (q (q (w 0x1a562c385890d29 0x329c253842b1501 0x1dc437e86c70b8e 0x3bc6b38761066e) (w 0x156c28388070a6a 0x2ffc2cc80ad0aca 0x1eb42698e250bd2 0x141e1cd81190cba)) (q (w 0x121429ac47914e1 0x1e542a680a308fa 0x197426985e90ce2 0xbac33546c78232) (w 0x19ec33885f30b86 0x2b42698e25055a 0x28c29a42eb8b32 0x1bf40ea8d668147))) (q (q (w 0x28c2448a890a6b 0xab433882eb08fa 0x166405684d31c4a 0x197436387fd0f5a) (w 0x67c29a40a38232 0x38942f48bff0336 0x197436387fd09a6 0x19aa051c0a30232)) (q (w 0x200c2e38c8302e2 0x197428388010146 0x16e2051c39b0232 0x320c2ad8ba708d6) (w 0x171c653866b02e2 0x2aea0b8c0a30736 0x35741c683a50eae 0x200c2f48599015a)))) (q (q (q (w 0x134c712867102e2 0x201a175c1190cba 0x140c667446b9966 0x20042ad880308d6) (w 0x11ac2b883608a07 0x19ec281840b005e 0xab405183f70736 0x2b41028e131ace)) (q (w 0x17a45ff86790b32 0x389433881711006 0x200417587ad09a6 0x35b2175c1190cba) (w 0x19ec443446b8496 0x2b410280a307ee 0x5c440186790b32 0x140e08c865d0f5a))) (q (q (w 0x1404110836108d5 0x357433d841b07fa 0x359c2ad80a30736 0x140c40386711c26) (w 0x20041028c6b14e2 0x5c440182ad0f5a 0x134c71281190cba 0x17a45ff8599015a)) (q (w 0xbac280846a86c3 0x384c6b3855b1aba 0x17a45ff8599015a 0x389433881711006) (w 0x140c40387ad09a6 0xd8408c865d1002 0x5c417d880285d7 0x134c71281190cba)))))) (q (q (q (q (q (w 0x2ffa17dc599015a 0x134c71285e90cc6 0xe0a1b0c1190cba 0x19ec71084850912) (w 0x28c1fb85e917fe 0x166405681711006 0xd8417d83351ace 0x19743d684d31c4a)) (q (w 0x100c53841198232 0xefc05182eb0232 0x74c06140a39aba 0x1a3c0cf8aaa8233) (w 0x14f471e880a82e3 0x1d7c346875885d7 0xd86623875e85f7 0x1d641c1c19b1ab5))) (q (q (w 0x1f521cdcdf70e3e 0x14f21fec80d13f6 0x280c4ea446b8146 0x13e229804e89a7) (w 0x1d72280c1b51b49 0x164c406450380fe 0x1774406450797aa 0x15c633087fc8a6b)) (q (w 0x382a2c9c3c50f4d 0x1044114459980fe 0xf144e080ac8bd3 0x113c23c465d8b0e) (w 0x1a1c61d466388f6 0x37c43fd46c79a4a 0x5460a886ce8eaf 0x264202842f08f5)))) (q (q (q (w 0x5460a781508ec3 0x2b23bbc671155d 0xd40ed4785974a 0x262a05ec0bf017a) (w 0xd6c1f147958116 0x64c37b435b859e 0x16462c887350ea2 0xc7a3e5c8d103aa)) (q (w 0x44c1c1431f8c82 0x74e0e9835a8707 0x38821adc00b0e95 0x6ec126474b8bc6) (w 0x1fae3468dee849b 0x22a23ffc5e312fd 0x198449a48058d12 0x1dc60cf8770902b))) (q (q (w 0x23ca2b3c6890acd 0x1a3c4234831893a 0x21460f08b1e908f 0x2d2437c6431365) (w 0x67c3bb40b58a12 0x1dde343864e8a13 0x112347c68f1c21 0x16bc50740458d22)) (q (w 0x21d62ee8d2c8b5f 0x364a12fc25f104d 0x1a2c29e48878d16 0xf3426283d68d17) (w 0x2016322880487af 0x159a44cc6871421 0x67c42345678c8a 0x1e7e27a879e9143))))) (q (q (q (q (w 0x135a2d7c4030b5d 0x306470444d78cfe 0xe8c1d08c409153 0x22ee4b4874c9157) (w 0x7b245ec2d30019 0x240c27581490812 0x2daa467c4c91b5a 0x21a45cf48e78812)) (q (w 0x23e656c884c91e7 0x24360c586df1b45 0x1f320e2ccb10389 0x2ecc34387450256) (w 0x1a1c381491182fe 0xea4471492b8e0e 0x1d14343874091c7 0x25463978da69277))) (q (q (w 0x25a63e486870f99 0x2ad24c5c3b91c59 0x37f43e1498f80a2 0x35c46e5871e9337) (w 0x180469b85fc9367 0x27065a385c9174e 0x282638e80ef0f59 0x5740ab804d02f9)) (q (w 0x1c541a387cc9423 0x166c676857e9447 0x1fbc09b87be945b 0xbd43104a398eaa) (w 0x1440ae4a41899a 0x296c13b878294af 0x267a533c8dd190e 0x1f72538c18f02f2)))) (q (q (q (w 0x22ec3b14a939af2 0x2ad671987a49557 0x1ed43ec83371041 0x2ace4e08ab29577) (w 0x1f543eb8bd70fb9 0x2b365d18820957b 0x2b8e3fd8ad99022 0x1f1a437c0ef10dd)) (q (w 0x296a574c7a50c86 0x1bb213bcc8704ee 0x340a582c75f0572 0x2aac6454b0781f2) (w 0x31a43ac4b198ea2 0x1fdc3ab871a963b 0x2c661568b188eaf 0x170c2af4b1f8ebe))) (q (q (w 0x2d2e2a687f08abf 0x2d6e3af807f0fed 0x2072508ca1102ed 0x17025aec7fb0bbe) (w 0x26ba136c5b904da 0x5244564b6d89e6 0xf1c3c34b738296 0x1f642ec87d69713)) (q (w 0x1e9432f87b6973b 0x9a401b83b49743 0x16fc335898300ae 0x28c21a85cd13c2) (w 0x1f244cd8ba2974b 0x27545bb850b1bba 0x2f4e01f865f174a 0xda5eac34f0a3d))))))) (q (q (w 0x319c2df403787a6 0xf4e220852700ae 0x19ac57ccaf90b7d 0x2f525ebc4350b9a) (w 0x2f4c2858db90352 0xfc32f80370e66 0xf4e1e98bd697ab 0xf4c4ea8bd51bb9)) (q (w 0x2f4e0518bd30776 0xfd45d283bb07a5 0x2f4c6808b4919e2 0xeec5eb4bd38146) (w 0x16fc4f08ba500ae 0x15e05184350b9a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(3,15089733908562725388294),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,10847144907794660253719),(14,70427603630808318149271692),(20,16241926258),(27,133053390495867),(31,16241868914),(32,455612715245090992391564951686),(34,36876591438807673852067872),(37,90069032106221259437998118),(39,111611974221965),(41,114363102224523),(43,133054665801851),(52,7564029863616033464461),(56,24181431194046605044023303),(65,7564079388915934544008),(73,14698078355),(77,14698496147),(79,1085482420772519966),(81,16242131067),(83,24482814103226471862681617),(84,12953460790),(85,16241320050),(86,1425454),(90,16242188441),(94,37222603098597377640277616519279640711),(100,846764701413171340),(108,1094487969752801310),(126,716156463526002742),(140,62871263855890825760309384),(141,123708011446429),(142,16241279009),(152,123615100291544634567647238),(153,117269494144196338226946082),(168,8929210522808557289586),(171,981886983952629915),(172,123709286916303),(179,1646745),(183,4353724365610353418265),(184,508942496047554577),(189,37178527655730861717446670),(192,702645114417717281),(193,14698143891),(194,6862891440529069260833),(195,120410080534685),(197,8523413689381267292294),(214,864776900026572833),(217,1008911879848984609),(225,123709286506641),(226,74962255901851660701016143),(230,6936809025617322516620),(233,869298093518168209),(234,15100747921),(241,2028404386284037923462673126735878),(243,74962256293718157952106630),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,131952066560058),(250,99515601338502),(254,23757373539),(257,4169401053257889341471),(259,986402681496395921),(260,1040445877024596103),(261,37178048031371698632917006),(266,127008761045127),(268,819750800968704134),(269,1035929631336022183),(270,1035923583082487942),(271,132505044115601),(272,1035927981531652230),(276,297137347494716231541116469282),(290,23576857725379736531984394),(291,1342104577746755594),(293,15168135341),(294,716158662347989131),(296,124258706907275),(298,837765199746654346),(303,200118431744043),(305,576527830432210991),(309,7121294485151041167390),(310,124258371403944),(312,515044717463179285298995609736),(313,132505111445677),(314,61661120465599488792330378),(315,16712097965),(316,8744693534779314937998),(317,8707655931444491026493),(319,33550089841283958229434394),(321,35667407108047743165521942),(322,2474746159044643599298568625799190),(323,1040455772629491847),(327,12214722614),(329,8707800065326412341423),(331,132505849700559),(334,100067302621214),(335,1080987069898670284),(354,123708950970513),(365,1080963428250927248),(367,4722915986900672438303),(372,11289920815357093109778),(373,73148498597835664926818400),(374,9187347845151808798750),(376,16241279006),(379,837769598330101906),(380,1089973376620331187),(381,1080987066475487262),(382,1089973376486105234),(386,74962256289190918019350625),(391,1482931),(398,35967941480513217115717658),(399,133051511136311),(421,136904768413877),(422,869296444452053046),(423,16712081601),(424,304567404733485990960005644319),(429,1035948324644380819),(432,594258976740096120964541448222),(434,1116994424628682904),(435,1017924578943885450),(438,37178638210076920007360526),(449,1008911871862104089),(451,120410483581067),(461,1008911880251703329),(489,1121516717497335982),(491,35738154827808),(496,16174940329),(502,14794739153262386675778),(510,72543814182980978945556527),(526,109412682498185),(528,127004197142558),(530,92369178402950),(531,86869069840414),(533,1085497266461343889),(534,1751976677145673803),(547,1085491767493902508),(549,4021809089018348453932),(550,114912724074666),(559,869295894964732061),(560,495439944778072134),(561,360331405865566222),(562,495439944778072078),(563,124259512475787),(564,495439394686681102),(565,1089990965181988974),(566,123708011675805),(570,936862535503716487),(587,684627416971264024),(589,8043618165941666365563),(596,132506252378321),(597,123709286916241),(598,1121528814205804689),(603,8855446075509857976462),(610,1572993),(617,136904298438801),(618,166077735870963834179451096224066775089186),(619,316949224453934733192304394272),(622,52592996028686477025738817),(639,851246856536596505),(640,62265288029311899844223009),(641,8486213898727913283599),(642,37178638277641909601427487),(643,1080987069696835665),(644,4538191809096831983633),(645,16711778457),(648,554009278982586400),(651,8928800655104251723824),(652,549489738181656602),(653,549489738181591066),(654,549489187821797402),(655,8855274878242891710496),(657,124259512475818),(660,120410617364619),(666,1080987063321100335),(667,544988886527975456),(668,4501537039220809932831),(669,576527830633791543),(670,70376932425838),(671,1116998272919207993),(673,1035943376841785487),(674,16711647413),(675,70375254491216),(676,70375254491168),(677,576514084792041504),(678,70375254392864),(682,23757471843),(683,594280738807008908822534692914),(685,16242229475),(687,8744265651027836411951),(688,576514084724531229),(691,8486326528304707739745),(692,35969601890166022993207310),(693,15101198369),(694,4353900032388126859334),(696,1008926171553595451),(697,7301964598591474088643648282755110),(701,15101075613),(709,9150670554528199868616),(710,15101288658),(711,14027432106),(712,864778000343892001),(713,105564860842038),(714,132506251944081),(716,102809639051279),(721,123709018054809),(722,4464621025926280642577),(723,1085491219483164841),(725,1121528264248836264),(726,86869539741726),(727,73451099019189428606517398),(738,14698537107),(741,14698586266),(744,8855121781696299016225),(747,1121528812594897041),(754,14610325770565971460142),(756,297137347494756763937762803746),(765,75264561580639609352175791),(778,1035941176476033082),(786,1819521877275213875),(787,10884029392041627942946),(794,4353724365611158781977),(803,16309199026),(810,4888456902748644600041918776328332),(812,16108036281),(814,70426681077406009215778881),(817,113813212414094),(819,549505682912428129),(827,14698143883),(830,8375353294700218466342),(832,127007821758663),(833,8265127720761850642528),(834,1117019165250478158),(837,549505682912428097),(839,824220858578337824),(841,14351864145614343323654),(842,8043573116199282466906),(843,14315123789751604543522),(844,15089887040847405711394),(847,3318037),(848,14647165183078376472610),(849,1121528813870096557),(850,15101190304),(851,3187043),(852,120410416038027),(853,3186983),(854,1712316),(855,3186987),(857,1103487474238668968),(858,3186995),(859,1040445326933483655),(860,80273610948675),(861,14315123807345938333762),(862,3252579),(863,463901001410535466),(864,3252585),(865,14942313105852063088706),(866,15052993570294320398402),(867,9150666023438097121409),(868,12281397278),(869,711649014735487006),(870,1035908187906162790),(871,1089951383434608754),(873,1080944184179867760),(874,13318999609771288756258),(877,702641815480746012),(878,1116972981198831736),(879,127008760782983),(880,136905507004598),(881,4353724365611158724633),(882,13892927641),(883,508942495175229478),(885,1008893188151312417),(887,15838961803),(888,1999053),(903,8265069192108837552161),(918,4722659249284775665693),(919,981870484633411611),(929,132506655088847),(932,576514083919224849),(933,360331405596942367),(939,614090802635468642497459511328),(944,986402131606364295),(946,127007485771918),(948,819735405792378934),(950,837749804301860922),(951,127558852665510),(952,4538191806897808728081),(954,927821796849270862),(955,545000433682022456),(956,981864992377716826),(958,16175087789),(959,16712016077),(961,98968060395688),(962,6420011935335491362881),(963,1008911880251637793),(965,123709286514833),(967,16712081633),(970,1085481323139833991),(971,16242188497),(973,132506252378272),(974,8375353294700285845542),(975,1843419),(977,132506319274158),(997,1013415479879106593),(1013,508960090381090833),(1023,355825057190502431),(1026,1035928528602734689),(1034,409872651033993247),(1042,4464643520832861364249),(1043,200118431744044),(1044,1080969473349263407),(1045,508960089509019718),(1046,131956832059503),(1047,14228791499),(1048,136355616923855),(1049,544997684231815238),(1050,131956831797359),(1051,4058499894839557218321),(1052,4722659247634904252433),(1053,35667370426252419142180911),(1054,9150621011627119288416),(1055,56825306493165181198278796),(1056,6420237140058287759494),(1057,113813211979918),(1058,113813212225681),(1059,508942495779127313),(1060,1117015867118985368),(1061,133606233923782),(1062,1671321),(1063,1121528814205984976),(1064,30225064158939170161885194),(1065,576514083986341919),(1066,53331683188767),(1067,576525630872182843),(1068,8855473062466563088465),(1069,1090003616411369646),(1070,4243043903368260198426),(1071,14698561743),(1072,9150666051479267770566),(1073,9150670554527931408584),(1074,116562125701262),(1075,1044962122311000233),(1076,116562259992721),(1077,5903674262249538740366),(1078,32946918275615548856664098),(1079,3800277004654618075161),(1080,8855419025868775497821),(1081,8855301932278463569979),(1082,510087517065868823303194796074),(1083,954876934013632657),(1084,136354878374007),(1085,8855198355534348337206),(1086,5903674262249538699403),(1087,8265082710607321956496),(1088,16308936861),(1089,1094477525801844870),(1090,136905506963666),(1091,36574359983904016558391328),(1092,8043645190835213647905),(1093,1085484072322023622),(1094,8892366588004559020166),(1095,136905506963638),(1096,16375980203),(1097,16175136976),(1098,1008889889078911009),(1099,869282699550081164),(1100,66528037625912),(1101,123709756276890),(1102,136905506832562),(1103,16175087818),(1104,508942495779119121),(1105,12952387614),(1106,549504033108009025),(1107,851267201528234014),(1108,716134467521413152),(1109,124807254859944),(1110,864771402066083904),(1111,1008886590141939808),(1112,16309297371),(1113,127007553347786),(1114,1089990970483851399),(1115,123708950970521),(1116,8265069192107898028065),(1117,7084369466306188484638),(1118,8892141388779253538951),(1119,14698537114),(1120,74960116115567355575533600),(1121,14698561675),(1122,544997684567400496),(1123,1117005969500332110),(1124,9150593972441799458873),(1125,576527830432489551),(1126,1080977170870689822),(1127,8966158076146032566422),(1128,864778000343957537),(1129,7084265876919165763648),(1130,1117025213840203945),(1131,129755929600175),(1132,1117025761380720704),(1133,1117015865104982112),(1134,136905506963634),(1135,133606502359210),(1136,4722911481653858361423),(1137,16309035189),(1138,114363102470286),(1139,1117024664487215239),(1140,136355549806721),(1141,132505111470256),(1142,131952066560054),(1143,1117015865105063990),(1144,133605831123122),(1145,116562125267079),(1146,1035941174596984862),(1147,74961887021007882399752251),(1148,132502963560593),(1149,927847083804196911),(1150,927847088032440384),(1151,1067477920216899782),(1152,594273485620954057571888914474),(1153,16309248154),(1154,1117019166458519654),(1155,132505111175335),(1156,1117025214175510701),(1157,16174882992),(1158,8523413692131724148910),(1159,8080619762471717273746),(1160,74962256091017690671734811),(1161,7342335626572483805222),(1162,517946946456313882),(1163,1116998273120780461),(1164,7084382987553988771984),(1165,8486484158686758821927),(1166,1017924578943811722),(1167,113813010628743),(1168,16175079584),(1169,113812742193233),(1170,1040445877024710791),(1171,15101141152),(1172,4353683833213707083801),(1173,1117024658647949328),(1174,7711315545692685828144),(1175,4464643520832861315094),(1176,120410483581063),(1177,4353724365610353369110),(1178,4501415426636164587551),(1179,797207507151290400),(1180,1116976274834137143),(1181,1117024659453255708),(1182,8855274904080005603375),(1183,136355549880550),(1184,68311946656591656231493770),(1185,67707557569739948162424879),(1186,132505379938511),(1187,1933373),(1188,15167873163),(1189,120410416398478),(1190,15167774859),(1191,544971292731113504),(1192,8043618171432042995739),(1193,16175087786),(1194,71333559882538869542633522),(1195,60148413452881787332517935),(1196,8264857500385557954656),(1197,1933429),(1198,8855279414832968810608),(1199,8486511180284925698087),(1200,34760712756848120325087279),(1201,958525),(1202,1999089),(1203,38689795687281930933903407),(1204,1117024661466521658),(1205,36876591447815424003498039),(1206,8744333213820420489264),(1207,508932599234945041),(1208,120410080764051),(1209,136355885498548),(1210,644071375254192175),(1211,4353683833214512390169),(1212,4464643520833666670617),(1213,4353949547791953354774),(1214,15906537681),(1215,4058639521273291857951),(1216,14698373267),(1217,1933493),(1218,11031603344631304355874),(1219,127007083511974),(1220,1974333),(1221,100611824156704),(1222,1085497268072218825),(1223,14698012811),(1224,65893541556477994853998625),(1225,87421308977176),(1226,4169256924873861890073),(1227,120410617798810),(1228,4169401060405050613791),(1229,8265006138415116664865),(1230,1080959577744744497),(1231,1008911880251736097),(1232,1080964526017429616),(1233,576527829895536695),(1234,1121528809910419486),(1235,1116998270905163831),(1236,680108418610380838),(1237,7637672709877644050571),(1238,120410282090635),(1239,9150670557827942711496),(1240,614090803521065507914061922360),(1241,8264852999535111446559),(1242,133605361270938),(1243,14161641672),(1244,8265123235304366096417),(1245,127007486197902),(1246,120410818969754),(1247,114363102093451),(1248,8892348576904383144116),(1249,1121528813870399654),(1250,116562125742280),(1251,14094229639),(1252,98416425255046),(1253,16443343048),(1254,7084401006900703273116),(1255,1843404),(1256,115462613680263),(1257,123709018071197),(1258,16711950540),(1259,1116998273120706712),(1260,14698102931),(1261,355820107844632593),(1262,62128916791313),(1263,7637843847213575487627),(1264,14698520730),(1265,120410483581126),(1266,14094508182),(1267,4501298320399858393117),(1268,1080979917300957243),(1269,16309248202),(1270,544999333096251417),(1271,123708817023121),(1272,133606502006965),(1273,134156727935186),(1274,4501275802401184669725),(1275,1999021),(1276,544971293066723360),(1277,549504033309073455),(1278,1085497268139204777),(1279,132506251927697),(1280,1121528813870252208),(1281,123708816728209),(1282,15101165721),(1283,4888575755571549931324347991375904),(1284,8043600154838469697559),(1285,7785453852792479875210),(1286,711654513233231905),(1287,127007687565462),(1288,539798683504857145659517730962),(1289,981890284366291008),(1290,8892199941622528737425),(1291,15168397517),(1292,15168299213),(1293,936862535235395729),(1294,72543814029850894093901854),(1295,4058720588815631900689),(1296,133606502359242),(1297,9150422813657874776121),(1298,136355683926216),(1299,4722659247634904244241),(1300,545000433883291704),(1301,123708951240857),(1302,1085497268072366249),(1303,133055537864839),(1304,53332488495129),(1305,114912857890961),(1306,8966135548799832473746),(1307,55616491349509745386070151),(1308,8043708259925788049435),(1309,1035941176878686272),(1310,9150679567226287751366),(1311,132506319544525),(1312,133605830910099),(1313,927843786075037774),(1314,1117006520397512823),(1315,614090803558139179633424572587),(1316,114363102478471),(1317,120410080764061),(1318,9150670557827942441133),(1319,6715331001493094449206),(1320,289712427268365160154757873716),(1321,1094498968963309715),(1322,133605830877331),(1323,8043618172539877081231),(1324,16712040629),(1325,16712098028),(1326,770176012641493006),(1327,8043645193034236928064),(1328,14698561741),(1329,120410617634955),(1330,4501415413990170116127),(1331,1121529913046106280),(1332,1116992773347090489),(1333,9187573055373639614631),(1334,74961665912330613857763511),(1335,66528239034471),(1336,67706930294907139951525921),(1337,124258774278283),(1338,1040455772629557383),(1339,132505043869835),(1340,74962293209726507833467080),(1341,1117019164310954048),(1342,4058644027621698166801),(1343,1008905284121591904),(1344,1062973771504795852),(1345,16309387477),(1346,851278747542053002),(1347,1080990366620901488),(1348,4722659247085215547417),(1349,981886983818403975),(1350,576514083986726944),(1351,4722875449008146145360),(1352,4501442453732627988506),(1353,9150593972440189042721),(1354,544988886595018784),(1355,16712098033),(1356,1117024664419229808),(1357,851246854389039136),(1358,15839543469),(1359,133606166577322),(1360,16309346505),(1361,1121528813870252237),(1362,8596714223584733315110),(1363,576527280475324507),(1364,113809520967815),(1365,9150449851754554531870),(1366,549504033309335631),(1367,4722659249833927507985),(1368,16376094877),(1369,1085491769641648308),(1370,9150449853955188408377),(1371,508960089508945952),(1372,16712097997),(1373,9150666030035837517881),(1374,74962256289213461899509816),(1375,53332421386269),(1376,136905037021384),(1377,136355684032712),(1378,1974453),(1379,136355684122836),(1380,64080005226082965445083276),(1381,14094033031),(1382,9150665990447714394144),(1383,1974473),(1384,4722659249284574347289),(1385,1085494518957547718),(1386,132506655146185),(1387,8375371313497647243314),(1388,9150666047623862542368),(1389,15839273117),(1390,130306826453197),(1391,8375371313497579864114),(1392,15839142061),(1393,9150666047629634240544),(1394,16644980972),(1395,132506990485703),(1396,1035930181091385402),(1397,16644972659),(1398,132506990485680),(1399,16309305557),(1400,133605830860978),(1401,132507057684680),(1402,133605830877365),(1403,133605830910133),(1404,8707773033831969702026),(1405,1094495119531548811),(1406,8707773032181896937610),(1407,14698373259),(1408,1089976671128141934),(1409,711654509541597217),(1410,8855148803290908991518),(1411,6789108968389117878408),(1412,15168397451),(1413,127008761258150),(1414,14698520763),(1415,8855364983771751915550),(1416,16712098011),(1417,37178822911735624655888406),(1418,136355684163789),(1419,72541969292404120854396960),(1420,5030513005692654323699894425223198),(1421,819754099772031030),(1422,8265069173412978876431),(1423,5030631850959625915620378968064030),(1424,508960090381475872),(1425,132506722082961),(1426,8560329705972183711912),(1427,132506319446221),(1428,132505379938449),(1429,2040012),(1430,133057082081482),(1431,1654957),(1432,14698127507),(1433,828762947891413043),(1434,15839223981),(1435,1532077),(1436,16711639221),(1437,15839109277),(1438,1417373),(1439,62871485144761566481203340),(1440,1085462078800461854),(1441,72845455256526777952116878),(1442,711654509138894875),(1443,15168282794),(1444,14698586319),(1445,8265069156919230971936),(1446,133055538421906),(1447,851275998628765834),(1448,105561304514670),(1449,508963937799643153),(1450,112162400763958),(1451,927841586246377526),(1452,16376144045),(1453,8855364983772758269967),(1454,1117019165250486383),(1455,16174981331),(1456,105563787100214),(1457,927828394320977935),(1458,1044962120432017543),(1459,7637771781922016583734),(1460,133605361311883),(1461,1117024664487215302),(1462,9150670557827942850768),(1463,114363102011531),(1464,1121528813870244045),(1465,8080538682834816122944),(1466,114363102503110),(1467,1974476),(1468,1117015865843179616),(1469,851282596369686674),(1470,1085497268072095913),(1471,436884901942657053),(1472,16309346517),(1473,47153494035810483368894497),(1474,133605360902291),(1475,1044962121035997319),(1476,1008911881929359393),(1477,1044962120431968425),(1478,127007485812883),(1479,15839436988),(1480,8855419053355559501905),(1481,13691846844),(1482,4722875446807444717585),(1483,1085497266528559277),(1484,932325396946477086),(1485,711654512695975969),(1486,1080990367291924544),(1487,114363102011527),(1488,1089973376619864118),(1489,62128917176352),(1491,1062973771504820430),(1492,1035943376841785478),(1493,1117024662808698958),(1494,133605831172274),(1495,1117024663614005338),(1496,8966135553747634798738),(1497,8855274911783164182555),(1498,9187577554575019221164),(1499,981872140075745370),(1500,8523413684433464967302),(1501,4722659249284238778385),(1502,7600923336362504347663),(1503,1089970077414260850),(1504,837768498281513018),(1505,120410416447688),(1506,810742502202261534),(1507,117111881121927),(1508,864790096045736000),(1509,133606166544550),(1510,133606233923750),(1511,1117025214175502509),(1512,4722659249834464370713),(1513,136905439527035),(1516,851274898848587923),(1517,62871706577759590912499848),(1518,132506319274167),(1519,16175136944),(1520,8301958174457740894356),(1521,8966153560996902494342),(1522,9150593965844059193473),(1523,136905507045564),(1524,435806883542358030672054009992),(1525,8892141388779454971934),(1526,132504708554922),(1527,132506319184045),(1528,120410080518283),(1529,14698127499),(1530,4722875446807511826479),(1531,1008923428546789520),(1532,544988885588344857),(1533,66526963695648),(1534,8892141388778314014750),(1536,436884901741330463),(1538,1121528814205984944),(1539,132505111339181),(1540,16174776493),(1541,16174882989),(1542,136905372827824),(1543,16376537276),(1544,136905372606609),(1545,62265509529859517418168362),(1546,15839109291),(1547,1679548),(1548,508942495779250208),(1549,8855364996965891448886),(1550,15838306347),(1551,14027432124),(1552,4169432588351288246319),(1553,123709018071185),(1554,7121262966551994310710),(1555,9150675064174335721653),(1556,837756402579759239),(1557,981899631557959818),(1559,7084252339176946802713),(1560,9150666051479267508390),(1561,1062973769357050028),(1562,8966180596340978229422),(1563,9150296691430516383774),(1565,1116991675178483832),(1566,6715326496793754263686),(1568,124806650757288),(1569,98967590600871),(1572,810742502202212376),(1573,2596428234849489828522301130530833),(1574,98967590625448),(1575,927840490828922958),(1576,8486430115490425069607),(1577,1117024659587473438),(1578,1117024664419311718),(1579,4058499894839288782865),(1580,132505379864764),(1582,136905507012792),(1583,3579078218551633633309),(1584,810742502202146832),(1585,9150620988537844391975),(1586,1085494517682217105),(1587,2040045),(1589,355810761995763743),(1590,133605830647955),(1591,4868293345967603203088656224075916),(1592,8486367051903113371681),(1594,13893214378),(1595,132505044361386),(1596,129757070598314),(1597,132505849667754),(1598,123705595469969),(1599,117570471175457090184601610),(1600,123709085573273),(1601,132506654736553),(1602,37178822659503259197562902),(1603,16712097980),(1605,508942495779258400),(1606,15101034656),(1607,123708950945945),(1608,136905372786864),(1610,1974389),(1611,6936754982421794029713),(1612,6530723916176161177625),(1613,596758736313779134917015617704),(1614,1085495067438227601),(1615,1974460),(1616,16309199036),(1617,1085491767695327406),(1618,16712097853),(1619,16174940336),(1620,1017933926202032302),(1621,4722659247085215539225),(1622,136905372786895),(1623,133606166421685),(1626,4759620302422661128209),(1627,1540269),(1628,58034269170230913495998497),(1630,9150404801458388541468),(1631,4722659247084745785361),(1632,1008919573678522415),(1633,8486430085806564491311),(1634,126457662529583),(1635,1121523314097250473),(1636,599235518769451343822939488281),(1637,8855364996965891227680),(1638,7600923311625707454496),(1639,124259042713800),(1641,16174653597),(1642,1085466478256726161),(1643,4464621008333423632416),(1644,7600923335265207566369),(1645,16174678097),(1646,131955220668463),(1647,9150404794861318774800),(1648,614073270923579871696223854624),(1649,9150512907648506642489),(1650,132506654679185),(1651,123314123386407213708361757),(1652,614073271440088705760091176990),(1653,73148092692936738978513031),(1655,1116992773615968284),(1656,14698537161),(1657,779210707002671249),(1658,644075225155715142),(1659,134702188298408),(1660,981886983952621703),(1661,1094506666081501295),(1662,6863008500583537827867),(1663,7563885732483294199953),(1666,55617266144289887205113992),(1667,815239504021635225),(1668,8892168412026620747834),(1669,1085494517749383337),(1670,1117025762320244814),(1671,495439394216599566),(1672,508942496047685664),(1673,8855301925680387194912),(1674,127558852354183),(1675,86869404999710),(1676,4706088536082561923127191480107142),(1677,63172277740117775260721295),(1678,74960116241692341310070841),(1679,810742502202245148),(1681,1117019162029252638),(1682,1080962878159519856),(1683,8855473083357954695207),(1684,594245071879327059109264850984),(1685,1121529913448865973),(1687,1080983769819603056),(1688,914297800673083418),(1689,864793391291850816),(1690,98967926169768),(1692,1121528813870391501),(1693,126456051982451),(1694,6862891410292029530143),(1695,16174817453),(1696,124807523311784),(1697,1117012566570098778),(1698,9187528014429362331837),(1699,7600896314764337471503),(1700,1116998823144915064),(1701,1089973375009251358),(1702,100066162303006),(1703,981886983952359454),(1704,1121528813870252205),(1705,1116994974384054330),(1706,1008893188419747873),(1707,8707773032182098280586),(1711,711652310518341665),(1712,981886983549706264),(1713,1117024661198004336),(1714,1035927980054863896),(1716,981886985562972214),(1717,72846488431843984335552650),(1719,8265069192108703334433),(1720,711654513232846881),(1721,132506654875817),(1722,133606166577325),(1723,869293696008462448),(1725,869295894763380881),(1726,864778549764112448),(1728,1121529909959033000),(1729,1117019163908300858),(1730,1117015866649149592),(1731,124806851911818),(1732,8264961087019841667105),(1733,136355684073591),(1734,576527830432489519),(1736,1117024664487215311),(1738,1117024656970113136),(1739,1080990362393010288),(1740,1089997567486255182),(1741,124258371461259),(1742,981897980947685454),(1743,1080979921528905840),(1744,9150593983438795243670),(1745,127007821783182),(1748,1017924576259162246),(1749,35667111960142563678347289),(1750,133605360918667),(1751,1094505016747073714),(1752,136355683729588),(1753,837748703783444496),(1755,837753101829955608),(1756,1089973374606598168),(1757,981886983012835344),(1758,1080990366889271354),(1759,67706967192906584519057504),(1760,5903665253401217884300),(1761,132506251927705),(1762,1094498966211584147),(1763,8486484144393913065499),(1766,8855274888140710928435),(1767,15101206673),(1768,136355683680375),(1769,1035947773545898086),(1770,1094498418536603798),(1771,1080990369439408224),(1772,8929061900173704495227),(1773,1035930177131929702),(1774,1089994267609227360),(1775,1080966173405634672),(1776,1090003063702249584),(1777,1116994970424639603),(1779,9150566911255912357917),(1780,981871590654828571),(1781,1080969475833340078),(1782,1117024664419237999),(1784,4464621008332886638617),(1785,132506319274143),(1786,8080619720685040295950),(1788,1581102),(1791,1040451924406165709),(1792,136903225106577),(1793,1121523314701451409),(1795,1035927981531652239),(1796,1302574),(1797,1531950),(1799,1499182),(1803,1121528813870227632),(1805,544971293066715168),(1806,73146432067095200283426848),(1807,1532033),(1809,127007485706263),(1811,14698102935),(1812,1094504466924314831),(1813,1040451924338589843),(1814,105559626481696),(1815,67078129041473),(1816,1302657),(1818,7084261323835139424286),(1819,8855419042361449373723),(1821,576527830231138359),(1822,16241320039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e963dd865f0fb5 0x1bfa5eaccaf0dc1 0x6b439e87d50356 0x11062208afa835b) (w 0x266a57dc4850f91 0x284c6b081b50ae2 0x2f4c6338a5a97af 0xc3c4db861e97a7)) (q (w 0x23c41fa49b78c5e 0x2ffe4db87831882 0x2f4c3e68661100d 0x1dde2c487769807) (w 0x4400680130935 0x1c2c1a38762985b 0x30fe1dd839a9873 0x272a622ca03139d))) (q (q (w 0x131455749cb924e 0x316e7078c47879a 0x145e3ed84c50a2d 0x1f040968b450e65) (w 0xe4c347412d8e5e 0x2d161688d0a8e5f 0x1d2e2c183f70e95 0x1ca2634c3b916a1)) (q (w 0x31ce26287dd17a2 0x169e2e38a830b4d 0x32263d3819f0de5 0xbf406a80cb02e9) (w 0x32c667e87ac9927 0x2082659c2c11905 0x6543a042af855e 0x2c5f14cbb8ebe)))) (q (q (q (w 0x2a762e78a9c97c7 0x1cf43ea8bbb0f85 0x33b62ac8c6c99a3 0x13cc4858c991021) (w 0x13141c68ca118b2 0x28fc4e04c598fba 0x28c65188c2e9933 0x1c2438f81af0e2d)) (q (w 0x28c40da8a5e8e13 0x33f60d3873c9463 0x28c63848a310faa 0x33c65a48cf107e9) (w 0x179c29e860712ed 0x193c2c388930fb2 0x153423e84c513da 0x1c5c2a08383098a))) (q (q (w 0xe0e29f87a70fba 0x213427884311115 0x124c5ba45e78806 0x20ee2f0883a9117) (w 0x340665383e105ad 0x2b2a681c3c911f9 0x67c3af4d218992 0x1d32696c7d90e06)) (q (w 0x2a841fa4c899912 0x21fc2904b819702 0x63269bc41f0992 0x5e26acc08701f6) (w 0x3c03080e9062a 0x1c0c039875e81d3 0x356e41a8b50862b 0x199422a84511491))))) (q (q (q (q (w 0xc3c17e850b0c52 0x4041df83290016 0x198c28542fd86aa 0xbe17e802f004e) (w 0xbf61df8bd318d1 0x2f0a6aec597170d 0x101c5c3859d0cc6 0x7ec6494bc39a42)) (q (w 0x163c22b832904aa 0xfd432c84fd03ba 0x30a442f84bd09ea 0x22c04b8099004a) (w 0x252c45f83bf13c6 0x85c1dc80091786 0x2e1c6ae859d080e 0x361c2d788b483bb))) (q (q (w 0x77453a82170012 0xf1c1cd41dd9aba 0x296c5a645af8772 0x2924595842f08a2) (w 0x10be005810f13a2 0x10be21784931655 0x77421788591315 0x2cac2288a5a916b)) (q (w 0x38f44c5847d1492 0x9f441a82fd116a 0x2aa217ec1dd085e 0xa8413d48b5821e) (w 0x22d213dc3d907aa 0xbf617e88b58116 0x13d4202842f096d 0x8fc22644b7916a)))) (q (q (q (w 0x1d6441b8b750862 0x22d437f84b7012e 0x77441a84051656 0x13d417e880d055a) (w 0x7761e280ad085e 0x23cc37b848f0a99 0x1f643ea810f178e 0x13d41dc84c503ba)) (q (w 0xbc2d741dd885e 0x11d2017c4f503ba 0x22c42688690106 0x4045e3818f006a) (w 0xbf61dc8b8883bb 0xbf21a4c3491a09 0x344c3ea41dd83ba 0x11366908aa8885f))) (q (q (w 0x12de21d82971491 0xf1464f85c715f1 0x36ea2d7c009077e 0x127425082fd155e) (w 0x284c01784c5135e 0x171c1e280ad0772 0x340217ec4b7077e 0xbf224cc4990f2a)) (q (w 0x237c24c8c9f071a 0x28c00483b904aa 0x12dc1df85c7078a 0xe3446f82fc8933) (w 0xfd43168c0f1122 0x16bc21885c70146 0x12646058499096e 0x63c45b81dc85fb)))))) (q (q (q (q (q (w 0x2cbc21d87fc83bb 0x32044c587c30cc2 0x274224cc47d03ba 0x212426d84b7821e) (w 0x126471485af805e 0x5d41da44998b9e 0x2d24270806b19f2 0x153c4db83c70d5a)) (q (w 0xee424f81590922 0x1f0a035c41f0012 0x2e1c6e9454f8ae2 0x153a2b8c5870b12) (w 0x4040ee844d1316 0x11f424c806b0b5e 0xbf42b88d2e80d7 0x25c61441019806))) (q (q (w 0xdc0878aa9117e 0x3582035c06b0146 0x2b20eec19b03ba 0x19ec26283c512ce) (w 0xee450982fd1a5e 0x40603589310202 0x1ac49881dd1425 0x28146b041dd8772)) (q (w 0x2b46a781dd1be2 0xbf469783c5078e 0x24c41dc8a131806 0x7760358a490862) (w 0x153c2478b9f1b75 0xbf4697810103ba 0x1ae1df806b1262 0x28c21d809b03d1)))) (q (q (q (w 0x7fc373410180d6 0xfd44858b0b1a5e 0x284c6ba85590862 0x22da0eec3bf0772) (w 0xcac4eb8c19031e 0x24242a783291a5e 0x18b40ee8567043a 0x9540fb82671122)) (q (w 0x300c50983c5015a 0x1ac1dc82f30b8a 0x40411f83bf17a6 0x148a080c06b03d2) (w 0x17140eec49b03da 0x87603583bf0202 0x184c133c9e507e9 0x187a17ec5cd0c5a))) (q (q (w 0xbcc2df82fd099a 0xefc035810103ba 0x27e41a38d6085fb 0xfd4493818f140a) (w 0x19942a7838d0c5a 0x10c42d888050cd6 0x300c035855905fa 0xefc10e83b91426)) (q (w 0x2e044628dd285fb 0xf1405682ad1806 0x2d1c4a985c31a5e 0x87450982fd0b76) (w 0x8761df81010772 0x77410e85c50145 0x4061df806b0202 0xf142e184dd1bc1))))) (q (q (q (q (w 0xe1c377847d052e 0x13140eecba50a4e 0x10f41df867b0772 0x2da4080421d8202) (w 0x24b4539421d843a 0x170c2e38d2f055a 0x131412885b9015a 0xefc1dc8a130cf6)) (q (w 0xbf6080821d087e 0x300c4ce88c51a5d 0x14c2df85c31062 0x153c1e28dd516de) (w 0x300c5e9806b100a 0x40421f83b91426 0x28c17e85591ba6 0x2f32080c3bf043a))) (q (q (w 0x32bc616820f0cba 0xee4509867b098a 0x34bc2e785c30146 0x1e12107c3bf0b8e) (w 0x34bc1078dd3078a 0x284c60185c30b8e 0x16fa107c3bf0772 0x126a10ec43f00a6)) (q (w 0x2a0c0ac821d0212 0x40403588050a9e 0x83c05183bf1806 0x126c4e48dc485fb) (w 0xbf42ac8a21087e 0xefc03580a3041e 0x33c4cb420f8202 0x7b41b340d381a6)))) (q (q (q (w 0x34c21d83bf00d6 0x83a035c101041e 0x1ac0ee806b16d2 0x19ec1dc84c50876) (w 0x267a035c20f077e 0x14c02e40d38f96 0x2144df843300c6 0x1762f18b5080a7)) (q (w 0x1cea031c5d91345 0x35145da41018cc2 0x42c08386dc83bb 0x5240a68bb0841f) (w 0x358a0a6c903119e 0x19cc1ea899518b2 0x1f7418d86410156 0x52c29442fd8c7a))) (q (q (w 0x2ac264814d041e 0x18f418d88790c82 0x1d146228706829b 0x6d40d381b111b6) (w 0x632107c63d0636 0x21321b3c13b0102 0x1b741c3c0df19fe 0x113607f83671ab2)) (q (w 0x218416c861313ed 0x84405c80bb1652 0x2134275803100ce 0x1b74204803502ce) (w 0xf2422681890272 0x6dc383836709e2 0x13dc46d81af0e8a 0x83c39480ff10f2))))))) (q (q (q (q (q (q (w 0x63c31e83bd0fba 0x83e32080ab0636 0x33ba24cc08d0ec9 0x350c0c4844d157e) (w 0x13dc46d83bd0fba 0x113618d814d0c7a 0x33b42ac89490db9 0x21e432080ab1516)) (q (w 0xb6226ec63d0636 0x2ec59484551676 0xc403382110172 0x1b742048035109a) (w 0x63426e83670272 0xef41e483c3089a 0x53407f84f10c7a 0x239a018c31b10f2))) (q (q (w 0x1b742ac8b3d088e 0x2ac26e813b0272 0xc6c0a688790c82 0x53631e83c90786) (w 0x253448686df0141 0xc40a6818d0ab2 0x2ac27883c910f2 0xc618d80ff0c82)) (q (w 0x1c1c67782ab16fd 0x7040df81b911b6 0xf0c3e6831b0062 0xef43ee83c9015a) (w 0x13a451a40318c7a 0x14fc17e40a19772 0x2b410780310e52 0x18f418d83c9077a)))) (q (q (q (w 0x53631e87630063 0x2aa0dcc4f50a0d 0xc40e0c641152e 0x310c62089c2841f) (w 0xb6611f837a8557 0x63c49083bb1525 0xe3418e42fd8c7a 0xfd43ee85d30cd6)) (q (w 0x2ac17e8aef0776 0x350c09b8ad50c82 0x18f40e087630636 0x2df46a442fd841e) (w 0xf2c1fa85d30cd6 0x2ac17e8ad515de 0x70418d83690c82 0xfd2107c20f0c7a))) (q (q (w 0x31b429242fd8cc6 0xc6c10784c91762 0x83e1b486410156 0x83c32085590155) (w 0x18041498254841f 0x31dc21885c904e6 0x70443c431d8926 0x2dea0e0c20f0636)) (q (w 0x18a4442861d099a 0x190455c80aa841f 0xc6c43c844d9656 0x13340838a0e89bb) (w 0x368c04b809103da 0xd9e0dd83668a53 0x532107c20f190d 0xbf2226c17f089a))))) (q (q (q (q (w 0xeac00942fd8806 0x3442754567874e 0x34630d861f0aea 0x27e2019c03300e1) (w 0xf0401f40718a7e 0x16be4cb80a28ae3 0x387230dc9ef13a9 0xa43ed8347036a)) (q (w 0x188c1c68c0e8cbb 0x197440f8a2917f2 0x1f6c39380ab068e 0xe8c604465d8052) (w 0x1bbe1df803e8dbf 0x1cee1028c911035 0x1e16055892905e1 0x1e843c289370e75))) (q (q (w 0x1f6c19a81b5098a 0x1bbc3db88230052 0x1edc66487270cba 0x1c9c0da87a10dde) (w 0x2c0232ec0290fb6 0x1bbc3db473b8052 0x20e43ed86ef866a 0x1c140d887a1098a)) (q (w 0x1e1601487db0e4e 0x329a28bc0290a2d 0x203c25785170542 0x207a28bc7850cba) (w 0x4743d085171832 0x1c9c37780290fb6 0x2d428bc0290fb6 0x203c24285048cbb)))) (q (q (q (w 0xa43ed82ad0cba 0x132c2d745058f42 0x208c19b88868b5f 0x47440780ab17a6) (w 0x1edc01487db0cba 0x1bbe28287f900d6 0x252c45f840502a1 0x1bbc28287f90146)) (q (w 0x5442d786ce8e4f 0x1bbc393808b010a 0x14f405185050ff2 0x13143d080ab0bba) (w 0x179c3fc40ab8052 0x1e842f0881b0bc6 0x179c28b41518a2e 0x2ac0a8881e8a0b))) (q (q (w 0x2ac282881e82a3 0x1cec051843b165a 0x1416055881f02a2 0x329c4a982a114b9) (w 0x2ac40f81510ab6 0x1e8428287f900fe 0xfc1d08c268a0b 0x171c1668bbf131a)) (q (w 0x207c2828ca707c2 0x37d201fc6450156 0x2ca43fc807f16be 0x1e8401f847d0942) (w 0x1cec05180ab103e 0x2ce45df403f82a2 0x12b465383e1059a 0xfc4118bd30b8e)))))) (q (q (q (q (q (w 0x2ac40f81510e76 0x474716880e807f 0x2ae23e80290cba 0x171c6538ae11a01) (w 0x277440f80ab02a3 0x203c08e803f0e0a 0xa617880290cba 0xa201fc44910d9)) (q (w 0x17c12240298ae2 0xde428d825d0092 0x26423d404982ca 0x2e2a02fc43b080a) (w 0x12445ba4099846e 0xf342628bd08157 0x5961f78862823b 0x9161dc83c50f21))) (q (q (w 0x91212ec12f0e69 0x176c39242f18bba 0x181451244058e36 0x87414d8b4e8893) (w 0x17343358b2f0b7e 0x1c6c4e7843108ee 0xa6e276871b02b2 0x273c32486230de1)) (q (w 0x1ca42c486870c76 0x2db223dc72309ea 0x11ec39284a90b92 0x11ee27689cf09ea) (w 0xeec0c780710e2d 0xdfc12a8551078a 0xe345d38a9d0872 0x1e7c2ac85b911be)))) (q (q (q (w 0x13b451285cd0cd6 0x1ca414d845d08f6 0x1c627989cf09ea 0x15fa14dc85106f1) (w 0x16ea1bcc5fd0b62 0x9541bc85750bf2 0x107410c83c30182 0x11dc5a183c718ca)) (q (w 0x286c53b8209011a 0x1c8c38d82098942 0x17742f085e30e4a 0xa21bcc3c90e22) (w 0x3a4126441d9796 0x93427080e888f7 0xf0c5eb40e98276 0x13861e6871f1abe))) (q (q (w 0x296a282cc870051 0xa428082ad12da 0xc40e086410e4a 0x22943898d5f0d22) (w 0x357c1e383c90e22 0xde41e1899b08ba 0xf34384850f09c2 0x63c44a871f1abe)) (q (w 0x264c2198b2a8a03 0x359401887651376 0x10ce04683c70e26 0x198c28bc067167d) (w 0xfe450d451b892a 0xa22b8c86907ea 0x10cc29e457f911e 0x143c27085010e36))))) (q (q (q (q (w 0xf3438483790d22 0x63c44a871f1abe 0x132c043849686f3 0x10ce4c98525031a) (w 0x4f421985cb08f5 0x357c38483790e3a 0x1c7c0c783cd112a 0x1840a288968867)) (q (w 0x13ac00f8082828b 0x125c69084091656 0xc7c2648521170a 0x3594389863d0e52) (w 0x125e2d88ada863f 0xedc1dc8b851762 0x1c6c10187248997 0x19ac2da843b12a6))) (q (q (w 0x10a4265855b075e 0xeec38883bd0e16 0x27ac2ad891c8407 0x13865d680288997) (w 0xedc1dd82030995 0xd3c3924203828a 0x132e344868d0e52 0x2e046dc8d8d0e21)) (q (w 0x132c60b85c70e4a 0xc7c10183af0cd6 0x1c2c4d986eb028a 0x1c7c1dd83b7077a) (w 0x63c21987170772 0x1c1c03a87fa828b 0xc7e4ee86f28407 0x14063da868d0f5d)))) (q (q (q (w 0x1ee2265c4cb0e3d 0x13141dc87b50d0e 0x132e26584c48b5f 0xa22f3c0ef00e1) (w 0xea45f245f98c42 0x18022fec4c5075a 0x1a343e146218952 0x1a3453f465d8f92)) (q (w 0x226c5d746639a4a 0x4be4748129025e 0x20622a2c3a90a89 0x1d32344c80b0d1a) (w 0xea4363468d877a 0x1832348c4c5075a 0x19cc33885630aba 0xe5426a455d85ca))) (q (q (w 0x315c19e82ae872b 0x16bc49580ef064a 0x19cc1f181d9193e 0x16ba157c4c50cea) (w 0xcac1898c0f1252 0x13141d48673055e 0x38c464f8c528ac7 0x1bbe34387248d9f)) (q (w 0x1b3c2b18729193e 0x158e26283a909ea 0x1ca43438ac50e49 0x27bc4e7468789ea) (w 0x9f456282db0e0b 0x30ca16dc4c50ac6 0x25e426a4563876e 0x24441bd82410aba)))))))) (q (q (q (q (q (q (q (w 0x156401482e508da 0x25a41de8c3118a6 0x8041028c551c3e 0x2b142d786910d0e) (w 0xbfc16d81ff03be 0x13d426286730ce2 0x80465b86c68403 0x111a16dc4f50d22)) (q (w 0x9f42628c41076e 0x80426282db1a7e 0x2f2c2d08ac28403 0x8b415742db8b06) (w 0x13d410086cf03fe 0x2eac0e28cb4855f 0xb6c05283f70806 0x1b3c2628d730a82))) (q (q (w 0x29615784f50402 0x32320e2c6ef0e51 0x714052892b03b2 0x13d426282011ae6) (w 0x8dc5e68db0814b 0x13d405281f90456 0x36bc46f40a58402 0xddc01482dd0ab2)) (q (w 0x4bc4fa823f122a 0x19c41de83df18a6 0xe342d78e1f12d2 0x13d405283af1276) (w 0x29626282011ae6 0xa2c2aa85eb0add 0x78c34b807d0d4e 0x19d433982430482)))) (q (q (q (w 0x78a097c2e5040a 0x1afc03e8079054a 0x205c3c4812f051a 0xcf419388210fda) (w 0x19d43398325065e 0x3bc1db8969040a 0x16bc26283bd18a6 0x13d462a82010446)) (q (w 0xe7c42d412f814a 0x76646a8c9f0b4e 0x2940ec812f0389 0x9f426284f50402) (w 0x21bc17d40a589ee 0x131426583b90a02 0x2b5c592412f814a 0xa4172812f0d12))) (q (q (w 0x2d6431186530c52 0x9f433986710cc6 0x14041de83b70cba 0x29427e84c50772) (w 0x7162a284c4825f 0x19cc3388ad70ac5 0xedc32e82e504fa 0x13141dc80a50a02)) (q (w 0x188c314802918ce 0x7660e2812f03ee 0xb94100c89d0051 0x81426d832705ba) (w 0x167c2e6868907ea 0x76432d86650846 0x3bc0e2812f06ba 0x19cc280865d05f6))))) (q (q (q (q (w 0x13141db83bd0772 0x4be05284fd0996 0x7160c78a150dd5 0x4be262834f025d) (w 0x13146b985fd0cd5 0x29409788e90b8e 0x4bc64f88e883b3 0xe7c6514223814a)) (q (w 0x23a413e84c50446 0x27f2111c0a5025e 0x19d43398d41154a 0x241410288e90b8e) (w 0xee4052812f11de 0x7641118553098a 0x29409788e9193e 0x14f4052c4c51bf2))) (q (q (w 0x7665f18028825f 0x88e3a88b051c69 0x1c5a115c0a504c5 0x176c2fa42378866) (w 0x2944654263814a 0x1bb40cd86e8855f 0x6c40cf870a85b7 0x29416f42db85b6)) (q (w 0xbee0528e3a85bf 0x330a17fc8df0051 0x188c6074433814a 0x1316052853a88db) (w 0xa2264c4c90051 0x18ac01442ef85de 0x140631780288997 0xa229dc61d0051)))) (q (q (q (w 0x1564014453d8c3e 0x156630286368a8b 0xa22aec8830051 0x184c014459f8c32) (w 0xf6605283d88b43 0x1532268c60509a1 0x2942a4454d814a 0x16be31480288a93)) (q (w 0x19322f5c62d0051 0x29432745fd814a 0x186605286488c27 0x194230ec0a50c95) (w 0x12fc014461f814a 0x130e2618028897f 0xa2263c4c70051 0x133401444cf899e))) (q (q (w 0x185e30b8028899b 0x17ba2f9c0a50be5 0x2942f845ef814a 0x152e052854a8be3) (w 0xbe22a3c0a50a8d 0xbd401442f98c0a 0xbce179802885eb 0x17d21eac0a507a9)) (q (w 0x181446c45f5814a 0x18ae4da80288c53 0x25ca2adc6050ab5 0x294546462d8c0a) (w 0x18de05287488c5f 0x214a324ca5b0051 0x294547464b814a 0x193e54180288c9b)))))) (q (q (q (q (q (w 0xa2328c605158d 0x212c014465d95de 0x19c647880288cc7 0xa2339c0a5154d) (w 0x2c4401446759442 0x1a263028ae48d0f 0xa2348c6051629 0x29456846a7947a)) (q (w 0x1b3e5d880288d8f 0x2eea374c0a51511 0x29442b46ef814a 0x1c460528bf48e13) (w 0xa2393c0a51729 0x2374014473b9542 0x1e165f380288e93 0xa23c8caf10051))) (q (q (w 0x28d4014479598ba 0x1ede48180288f43 0x23823edcaf70051 0x29462547f9814a) (w 0x206e61a8028901f 0xa240fcaf50051 0x2a7c01446e18dc2 0x36606c80289047)) (q (w 0x1582418c0a519d1 0x29441c4561814a 0x212e0528cbe9073 0x289a428ccfb0051) (w 0x2944d84853814a 0x216e3028d8a90af 0x3432431c6051b31 0x27cc014486d8c0a)))) (q (q (q (w 0x220e458802890df 0xa2442ca6b0051 0x18146ee48879b5a 0xc160528304911f) (w 0xa2448ca550051 0x191c014489594a6 0x225e3028dd88c8f 0x28ba26bc0a509ad)) (q (w 0x3754014489d8c0a 0x22d63028d4a9163 0x1e5a45fc60519d5 0x31b401447978c0a) (w 0x233e3028dd09197 0xa2460c0a51181 0x18142fd48d993d6 0x23760528caa8bf7))) (q (q (w 0x3382396c0a50e59 0x2f3401448df814a 0x239e695802891c3 0xbae30280a505d5) (w 0x2d321b0c0a506c1 0x181405148e98c0a 0x2d630280b48147 0xa202bc60500ad)) (q (w 0x3604014427784ee 0x169e2d3802891df 0xa2471c8e30051 0x299c01448819102) (w 0x240e3028ba091e3 0xda482cca50051 0x29466840378c0a 0x110622080289223))))) (q (q (q (q (w 0xa2493ca410051 0x83c014492b97fe 0x24b66508028841f 0xa249bcced0051) (w 0x2e0401440d181a2 0x14a629480289277 0x2c5a031c0a500c5 0x284014494d814a)) (q (w 0x259e69b80288143 0x11aa13dc0a504f5 0xa2235c0a50c0a 0x2945a546059a42) (w 0x25a64f88028814b 0x1bda014cbd50051 0xcdc601496d99be 0x21cc3e449739ad2))) (q (q (w 0x263643c812e9317 0x4ba4d1cde71021 0x34ec09749b1905a 0x26de467812e936b) (w 0x5e24dfc1c1025d 0x179a4e1c0c902ba 0x17a42f841d783ae 0x18fc09745e98be6)) (q (w 0xde60da83788be3 0xd322f9cba30f55 0x4ba4e4c3af192e 0xf0c3a649d19206) (w 0x14bc2a449d7832e 0x27c6243854c93d7 0x17ca4f9cb0d0145 0x2b743da84e308e6)))) (q (q (q (w 0x19ac2e9845508a2 0x11ce59584f50f5e 0x27ec3d588b31a75 0x115422887b5156e) (w 0x34544da45f38ba6 0x2c6c2f986650ca6 0xedc3d384730746 0xa3c4c089ad0ed2)) (q (w 0x2ce427a87af015a 0x1eb21d1cb2b13e6 0x6a41e083a313d6 0x13f438984f50f5e) (w 0x2d9c23c43a38e62 0x123c3d586f30806 0x281a239c47d1746 0x1ed4348884d076e))) (q (q (w 0x26042a6847d08e6 0x1cc42a4852f0f5a 0x275c1d188cf0f72 0x27bc3d344738e62) (w 0x11e60d281a70de6 0xedc3d389f30d15 0xa3c23987af139e 0x11ce1d188cf0f72)) (q (w 0x37c43da84a302c9 0xe8c3dc83c1015a 0x13dc038847908e6 0x1e9a23cc731139e) (w 0x2d5223cc479076e 0x1ee442687131be2 0x333c3d545f38f4e 0xab42c48c21090a))))))) (q (q (q (q (q (q (w 0xfbc1f986910f6a 0xedc3d381af0be6 0x1ecc2ad84790f5e 0x2b41d187b908e6) (w 0x11221d1c7310782 0x11261f983ef09ea 0x233c4fd86910f69 0x163c4498cca88e7)) (q (w 0xed4134865318ea 0xf344c1866b0cca 0x1cc40d784730b9a 0x2b422487af1206) (w 0x317c3a644738746 0x10a421a83c90f5a 0x260c33583b5165e 0x17341e683a30f4a))) (q (q (w 0x11e639884490f5e 0x26da2f9c28f136d 0x11e4239469189ea 0xa3c59589b688e7) (w 0x11cc1d1890308f3 0x240c147869088e7 0xfbc6c246918746 0x2ddc4f18cca935b)) (q (w 0x1eb42a6847d0832 0x27be5bb8cca93af 0x26b44eb83f51692 0x44c2a4852f0f5a) (w 0x1cc434887af0352 0x27ac1e987ac93af 0x11cc3d383a30776 0x1cc434887af0352)))) (q (q (q (w 0x1a221d1c9d71656 0x213427e83d38b9a 0x1e9a1d1c3a30e26 0x1bca239c74d077a) (w 0x2a41f1469183aa 0x275e3cf80a28153 0x1c4a4f5c4f50be6 0x1ed45d1819d109a)) (q (w 0xf0c5bb87ab0e9a 0x28c0a389e119e2 0x27ac3d783a3006e 0x48609080ba93eb) (w 0x1ed22f9c9f50be5 0x153423e8ba30c02 0x12c24fcc9eb0f5e 0x113c1fa84ed16ee))) (q (q (w 0x1bca258c8d9083e 0x13dc03884a50332 0x25f433544a5939e 0x1cc438983af09e2) (w 0x36240cb819d0f4e 0x12963a684a50f5e 0x6ac348c6910f5d 0x64c348497d835e)) (q (w 0x25f43d3868d032e 0x2ec03080fc8d23 0x22643d9497d831a 0x194252811893fb) (w 0x27241a68c25023e 0x1e9c1d780a906ae 0x47e0ea818f1b12 0x21c5278dc10ed1))))) (q (q (q (q (w 0x632058c0b10102 0x1ab21a6c0b101fe 0x49a0b5c34d02d6 0xecc07e8b1b0466) (w 0x5ac0be824d0762 0x1ab20b5c0b10172 0x18407e818d02da 0x1aca058c0b102d6)) (q (w 0x3f409386690466 0x25f4030816902da 0x2c41de80c10176 0x3f6033884c8163) (w 0x21c52783870ed1 0x2c6a058c0b10102 0xec5278cf31a0e 0x63c08f80b1006a))) (q (q (w 0x2c434887308163 0x1ecc2c4864c8163 0x136c32785c310de 0x1ee423e83a309be) (w 0x186c2a881c30f6a 0x1e9c3a687af0b2a 0x1cc40d381910352 0x47e0588713031e)) (q (w 0x136c3da886f13f9 0x272c4f587b90a7e 0x280c26981c30b2a 0xef43d381b50f5e) (w 0x47c0588713031e 0x1ebc08d87a682d3 0x5a43a6819d0336 0x63c0588713023e)))) (q (q (q (w 0x28140918be08163 0xebc38987af0152 0x1d3464481990342 0xef405886f3031e) (w 0x46e6b4812e8153 0x6c43d784f70e25 0x1bcc05487a7036e 0x6ac23940a98162)) (q (w 0x1bcc05487310326 0xc441b140a98162 0x47e2ee812e8163 0xf520b4c32b07b1) (w 0xe341d787a70a7e 0x31f405484ab125a 0x73c2a889eb09a6 0x6460e886a482d7))) (q (q (w 0x69e3dc8d690d15 0xf040d4c8390f19 0x14fc0d386f30152 0x5ac3cf81910f4e) (w 0x69e4298e0a8323 0x1e9c3da82b91181 0x2ae05589ce8357 0x6461478191148a)) (q (w 0xf243da8c190f19 0x70e05481bd1242 0x1ed415084a311d5 0x70c3a688a107b2) (w 0x1bcc05487a70a7e 0x1a9a0e1c9cf02d6 0x27ac0e181d11242 0x6aa0e1c4f310f2)))))) (q (q (q (q (q (w 0x173433589c1075e 0x138c2a28a611102 0x2a443c89cf0386 0x27ac0c8816b0de6) (w 0x1c241e087a48323 0xedc38487a48357 0x93614e878c8387 0x6a214ec6230bf9)) (q (w 0x70c0d587a70a7e 0x64414780a90f5a 0x23620b5c16b0de6 0x27ac4414191886a) (w 0x177c097416b82d6 0xf520d5c7ab0353 0x13d40b541c39312 0x13d443c416b89ee))) (q (q (w 0x19a41be82f6869b 0x7046a942f7861e 0x19ac13489528383 0x17e42808a2d0f06) (w 0xc6c36f81c086c7 0x4bc239c64104ee 0x12a443f88d88947 0x2bb460389451652)) (q (w 0x1754327866b04de 0x12ae5e9812e894b 0x27dc13786530bfd 0x1872269c5d50cd6) (w 0x134c57544f38c46 0x8ac6b744a5894a 0x153c0db8dba89a7 0x193c594461b9426)))) (q (q (q (w 0x129c4268a308c9b 0xecc2ea81ad172e 0x63c2528921075a 0x1a2e2f0812e894f) (w 0x1f0a253c4a71811 0x1a463dd8733035e 0x128a352cae715a5 0x1ace25284a38146)) (q (w 0x2b2125c24b0f8d 0x1acc12585e117de 0x3034526424b8ab6 0x17542f080ad057e) (w 0x1cfc42e87d6857f 0x34fc66982bf1b8e 0x1294251824b094a 0x97612e87d28497))) (q (q (w 0x1eea15fc6a3193d 0x1fea251cab507aa 0x2452351cce30c3a 0x178c05683c91bd2) (w 0x30241c684a30d66 0x17542538d3f166a 0x1294669824b057e 0x237c05646b38636)) (q (w 0x24546f4825d0792 0x188c35986a30856 0x17fc2c384a313ee 0x302459a838d04de) (w 0x175418d824b057e 0x334c25384a508e6 0xcdc30e424b9a7e 0x1d144d1854a84bb))))) (q (q (q (q (w 0x297c2a542bf88fa 0x129423982bf04ba 0x161c69f8cd3094e 0x1754300847d0bfe) (w 0x204412e87d4857f 0x17542ff8587057e 0x92c13b8d3f08e6 0x17544ad85d515c2)) (q (w 0x19ac1378620857f 0x92c15f85d50c9e 0xc8c00d83208497 0xb3403280c28037) (w 0x11ce6a7812e857f 0x128e00486811771 0x203220cc419130d 0x177445144a7823e))) (q (q (w 0x18861e380a88bab 0x33f2351c10712b1 0x30bc3ea46b3836a 0x1d62359c2370d66) (w 0x337409747139ae2 0x23061e480ad10a7 0x1e6246fc641023d 0x203444783bb023e)) (q (w 0xee40548641032e 0x197c46f4799876e 0x1ccc3a08df911d7 0xedc1dc80a90f32) (w 0x24b608f80ac8f33 0x202c3eb81af0e7d 0x1b3c46587b692b3 0x2a421d89ee8d9f)))) (q (q (q (w 0x6444e787af11b2 0x193c35283f49197 0x1a962a28a3f0b8e 0x15324bec5c70c91) (w 0x33c4051498788fa 0x1ebc054847913de 0x311c3d3447993d6 0x1734335838d075e)) (q (w 0x27e23c6c78d0152 0x19ac1d88b1b05a6 0x12143da8cd30ba6 0xe8c4f587af0152) (w 0x10c423c45d388f2 0x27062e6845a9347 0x11f42e987ab1346 0xe8c3c686f300ce))) (q (q (w 0x1ebc054854d08f2 0xb1c70b43a393d6 0x1e361e083a28ba7 0x121c3da85d30de5) (w 0x368a2e9c7ab090a 0x123c3d586f3011e 0x11f455187b5090a 0x2a43848d3b0a9a)) (q (w 0xfcc4f587af051e 0x1e343d283a308f2 0x11f46ff85d2891f 0x2a423c83a30a9a) (w 0x1eb469d89eb0f5e 0x27d4147812f091e 0x195c31643a38be6 0xbe618682f888f3))))))))) (q (q (q (q (q (q (q (q (w 0x1ed2247c5db0f91 0x2e0c45645d38bb6 0x22bc0db88ac8be7 0xcd441c4657802a) (w 0x1f5438f87af0dfe 0x52c3b646f38366 0x1764097478d8292 0x272609b89149347)) (q (w 0x158a4e5c639025d 0x32e445745638776 0x27d61c98d1093df 0x1f624fbc06b0d15) (w 0xfcc13a49f98346 0x200c2ec880084eb 0x280e41a812e93fb 0x281e3a7819d0e29))) (q (q (w 0x28560f481ed0b81 0x1d4250dcd3b1405 0xf245dc4a219632 0x289e34586cc944b) (w 0x28a627384f110c9 0x4ba516ccdd1bf1 0x2c9c64c4a2f806e 0x1fe62f187f89463)) (q (w 0x109a3cdc3f30f35 0x1ea2213c0ad0bc2 0x13d43f14a35877e 0x18f465687ec947b) (w 0x37fc40a87e09483 0xfa41f3884d0926 0x29161e48752902b 0x29a524c7ff0f25)))) (q (q (q (w 0xeec3e788dd066a 0x1be403a819908c6 0x370c38c85e713fe 0xa6a053c3e707ca) (w 0x1cb41c982b1065a 0x19ec3e786ef1096 0x1ef40958d0f0776 0x1f9403a81930782)) (q (w 0x329a002c27d000a 0x1437c84af058e 0x12ca002c0a70e6e 0xa4414a858f0832) (w 0x171c602884f058e 0x29e4c48e1a80eb 0x17fc2c38c9504b9 0x29c3f6412b8b8e))) (q (q (w 0x11741dd87cf00ea 0xeec3e74075800a 0x143f180750346 0x1514593893a800b) (w 0x1d401b896a80eb 0x29041f483eb06d2 0x1ef20c9c0050fbe 0x64e0c9825d8782)) (q (w 0xe4c08e88150e31 0x64c39b83c10f7a 0x1600287df0f9e 0xfa41f5865f12d5) (w 0x161dd80048327 0xa461f483e71269 0xa6e1f383e50ffd 0xac6201888b16ed))))) (q (q (q (q (w 0xac414dc29b0fbd 0x1d4a002c0050f26 0xfa600282b18786 0xfa42a2824b1865) (w 0x171c00287530792 0x2ddc5b8868887d3 0x19040c944638b8e 0xf0c3de43e987d2)) (q (w 0x16002875307d2 0xa421f4c4c910bd 0x25144b344af8cc2 0x193c44982c70952) (w 0x19843f08bdf0b8e 0x190c09783c10f7a 0x1d4a2ffc0050fce 0x2d243f042918522))) (q (q (w 0x1f7c44989450522 0x161c2ff867b0bbe 0x1ef41e480050fce 0x12bc3f045ff8782) (w 0x1ef425787528ddf 0xfa42b687de8e5b 0xf042ff872d0fc2 0x190c1f583e50792)) (q (w 0x29122b6c0050fce 0x190c0c944af895e 0x974002856d0fce 0x17fe0c987bc8adb) (w 0x1e4a279c58709e5 0xfac1f2856d1076 0x1600287e70c86 0x15b61f583e51075)))) (q (q (q (w 0x1be43f181d50e31 0xf640cf81a30336 0xac400287e9055a 0x26520cfc7ed066e) (w 0x13f427a87190736 0x1f3c00287e90f26 0x15b62b687e68563 0x1f3c0cf83c30561)) (q (w 0x25fc3ef419f8f26 0x1c66108841c8563 0x1f8c23e8c230df1 0x20ac230875300ee) (w 0xf9c1f287ff08d2 0x67a03bc7df0bba 0x1dc3c9419f876e 0x1de22e80050fd2))) (q (q (w 0x24320cfc19f0bfd 0x18f43f684ef0a8a 0x1f7c18d84dd0c82 0x1974486446180ee) (w 0x67c2b684698a8a 0x1e4c03b87df08c2 0xfa437740778636 0x1dc1e0819f8f7a)) (q (w 0x15b61e0807688c3 0x118603b84611489 0x1186230856d0bfd 0x20cc4158a3d0fd9) (w 0x1f7c1f583e707ca 0x143f487e708c2 0x1dc32f825c87d7 0x198436787e088c3)))))) (q (q (q (q (q (w 0xc6c2a283c10f7a 0x11861f5846100ee 0x13344cb84af0fc1 0x94414386b9126e) (w 0xfac03b81930a8a 0x118409785db0fbe 0x1dc12e80050fd2 0xf041e4872c8327)) (q (w 0x30f4292425180ee 0x283c59584fd0ec2 0x97441587de84bb 0xc6c1f383e50792) (w 0x1f9c03b80050fd2 0x132431e87ed0c86 0x64c32082510fc2 0x18f427a87ec800b))) (q (q (w 0x160c980050fc6 0x1de00283c50f51 0x85c58585eb07e9 0x21bc53088c30d72) (w 0x143d48545112a 0xfd421a891c8327 0x1ae410b8b0b077e 0x143d48545112a)) (q (w 0x15140c984c31612 0x9461c983d68327 0x64a12ec0051469 0x64e00287a9078a) (w 0xf1c3a9819f0561 0x1ea41f383e5077e 0x1dc3c985e1000a 0x1e4a0c9c1930fce)))) (q (q (q (w 0xf1c3d4419f878a 0xf1c39642b1800a 0x1ea40c987e1077e 0x31a43d44193800a) (w 0x17840cf43eb800a 0x67e00287a90fce 0x64c32f825d0f79 0x1f9c31f819f025e)) (q (w 0xac4148419f8326 0x38ac4c786b88523 0x18e43f6802f1376 0x64c00287a907d6) (w 0xa443f0843b033e 0x64c272885e8327 0x1fa20c9c2910fc2 0x1f840c985dd0e86))) (q (q (w 0xa6c3de819f0522 0x64e12e82b10ea6 0x64e0c980770f25 0x1ac3ef80771491) (w 0xf9415887530326 0x1600287a907ce 0x1de20184ed10c9 0x1a9c0c9cac51885)) (q (w 0x85c370873b153a 0x107433182310a8a 0x9765a3893a833f 0x15145dc841d0532) (w 0x151412e419f833e 0x16c40f826c8523 0x198c11885450522 0x3052136c19f083a))))) (q (q (q (q (w 0xefc48e82550b6a 0x10740cf82130a8a 0x67e2a2825d04da 0x2e9a109c5cd1275) (w 0x138c0cf425d82b2 0xa661fd89c484db 0x161c210861f18e5 0xf240b585a30a7e)) (q (w 0x2a141da83c510ce 0x33dc1c6837f07be 0x260c2a885f90c46 0x1bc43358649153a) (w 0x97414c8a8104da 0x84c327867500b6 0x67e148819f0a8a 0x2109cb290c01))) (q (q (w 0xd1434b86ab0d5e 0x3444145825b0682 0x1dac15688751832 0xf5a000cd470f8a) (w 0x9a45f6425d928e 0x2b1423288970852 0x19ac641860108fa 0x1f242e3825d0542)) (q (w 0x290c6f18d470002 0x19ec0bf8bd31a66 0x1ac1dc831b0cbe 0x62b283c5015a) (w 0x9a633c8b130c39 0x2baa136c19d0a91 0x1a4460c429197a6 0x377c3cf8d330cbe)))) (q (q (q (w 0xef455a80ad0522 0x2f4c0bf86c90792 0x28c32f83c3006e 0x149c04d81528523) (w 0x32a44dd855a82a7 0x28c0568d470876 0x144214cc06f0cbe 0xf1469980d3156a)) (q (w 0x378c01b82990776 0xa66148865f17a6 0x14944f283811725 0x1d7461b875e8537) (w 0x15f43ab807f143a 0xe6c34485c30b62 0x1e7c4268b2b09c6 0x28c21d8bbd086a))) (q (q (w 0x282c20f84231126 0xedc1e080ad0536 0x10ec21a82990522 0xedc0ed429b8146) (w 0xac60378b6304e2 0x9c21c0c50318a1 0x9c6426884903b6 0xa6c2e083890a4d)) (q (w 0x9c21efc2990146 0x2cac25e850d0072 0x1024275884d139e 0xedc58683df0ab6) (w 0xa4448f8b631496 0xa6c05183c1015a 0x25c450a806f0532 0xe605182990536))))))) (q (q (q (q (q (q (w 0x1dd2148c9711429 0x10ec4c086cb0b32 0xa461e180a30522 0x197c05180930ed9) (w 0xac2049c0390522 0xb44a5801f053e 0x42c1e080ad00de 0x24c08180a3028e)) (q (w 0x2b1445e42918072 0xedc0ed80b90522 0xf040568b630f3e 0x40c037802d1296) (w 0x24c01c810b003e 0x2cdc051814700da 0x28c2e68c78803f 0x389c1c4801f00db))) (q (q (w 0x25e200fc0390146 0x1433c800705ce 0x14673826c83b7 0x9b43cf87c284db) (w 0x1ec1fa840d03b6 0x290c39985cb13c2 0x30a4481874f1b6e 0x378c3b587c5006e)) (q (w 0x40c4a5801f17a6 0x5c087810b005a 0x197c05180390126 0x2bfc14c401f80de) (w 0x14fa00fc0a3003e 0xfd2016c1671656 0xe62e685b30cba 0x8fc33d8b5b0519)))) (q (q (q (w 0x21da049cd2700f7 0xf34414809307f2 0x24e1f880a30cea 0x133427583f903b1) (w 0x1d7c04988dc83b7 0xedc3ec81db020e 0xefc2db85b30f6a 0x1cec12780ad124e)) (q (w 0x24e05181670e4a 0x94693886500f5 0x93c056810f0216 0x1004051873b07e2) (w 0x96129809303d2 0x1ec146806f1551 0x7a4012823f0cf6 0x93c0568d270126))) (q (q (w 0x9612980a30e76 0x9203dc0971551 0x19aa012c3bf0786 0x94051803906fe) (w 0xe621d862a804b 0x202a049c4a1173d 0x176c2ec87f1141e 0x28c4db41db901a)) (q (w 0x1bdc0cc8750849f 0x1faa0ccc2db0e2e 0x14ac528426d836e 0x14ea148c0050a5a) (w 0x7fc2a288e109e6 0x18f4191832505ba 0x151450b893a8533 0x8ec32c81268537))))) (q (q (q (q (w 0x30cc3c1818f10ce 0xd8c6978a471746 0x153c6ce82ef0196 0x249c44885f910de) (w 0x2d1c4d683ef099a 0x173433a84310c92 0x151449d829b033e 0x166c3be8192853f)) (q (w 0x102433186a7083a 0x16c324829f03d2 0xfbc2e68b470cea 0x328a02dc5451276) (w 0x1a9c2e3866b06fe 0x10745a382170afe 0x102410a873b1276 0x83462641938a8a))) (q (q (w 0x15e44498a471866 0x236c0ed812e841b 0xfbc3be8a46842b 0xa7e30c8ae2842f) (w 0xa7c6b18ba3118d 0x8e4093818f042a 0x85c626859b0476 0x188c10688e10b0e)) (q (w 0x13ac43782ef0196 0x133449388910bf2 0x10e432481e9135a 0x173433a844f0862) (w 0x24ec0cf83ef168e 0x8360c985450536 0x9f46ad421580b6 0x8ee43c83cd042f)))) (q (q (q (w 0x203214fc27d1405 0x13dc4268b75130e 0x1ed407787250806 0xac414183d88563) (w 0xf3455d87b51c5e 0x6ec4354283853e 0xb6e27e87248563 0x33d2173c7270de9)) (q (w 0x140443743638852 0xf965628ab287bf 0x11041a3898b07a9 0x66c5e98d2f1042) (w 0x26841df87d90ebe 0x41439283b9021a 0xf9e1df8dde821b 0x13fc336410d821a))) (q (q (w 0x197426f87250b62 0x203421a83f5109a 0x20844f288830a42 0xefc5e98d2f1b3e) (w 0xf9c08683b90fb2 0xb44948724821b 0x19e44f983f5109a 0xb63af810d0f6a)) (q (w 0x9c42e085a11561 0xedc1e18443139e 0x9c626484db0012 0x17345a385a10cc9) (w 0x2aec3b8870304e2 0x132410d8025110a 0x2aa426d802d0326 0xac01089c7004e)))))) (q (q (q (q (q (w 0xf0c3af81ff021a 0xedc3ec83c1015a 0x198c27485f88057 0x1b4a016c2150a8a) (w 0x86e051898115fe 0x88410c8231005a 0xae08683c10056 0x1522016c86916dd)) (q (w 0x1c0c0ea880d10e2 0x34c08e8c470e4a 0xe2c056838d074a 0x1f641e1875f0782) (w 0xe5c70d4231876e 0x1b0435085550ae6 0xa8c12386b10d7a 0x19ec145828d054e))) (q (q (w 0xb418a42718cf2 0x2064693827116b6 0x34c1e08823015a 0x8c44ae80590e82) (w 0x11c1e183b70fb2 0x12fc26486d3004a 0x1ed44098781099a 0x2d6a151c369021a)) (q (w 0x1dc41388703005a 0x34c1e080ad1a4e 0x2aec3ec895d0e82 0x191c10083b70462) (w 0xf0c1298a630ebe 0x1ed44098781008e 0x20641518369021a 0xe2c1cd8a9a808f)))) (q (q (q (w 0x279406780f9139e 0x1f641e18c7507ea 0x8041db88211576 0x1b4c08680250c8e) (w 0xa8c2fc8545008e 0x53c01c42318436 0x151402386d30462 0xe610d82a30bf2)) (q (w 0x349c49983b70fb1 0x3e41e08725015a 0x1b4c01c81d901da 0xa8c2fc8545008e) (w 0x4343da86790436 0x13842db862a8073 0xa8405e4047804a 0x16fc615845307ae))) (q (q (w 0x24284870303aa 0x1ed43ec811d0e4a 0x168456585cd0ebe 0x2d1c1d2866501a6) (w 0x1edc27883f50b9a 0x1f6408e872502ce 0xf0c1db838d0ebe 0xf0405680470716)) (q (w 0x11e01c810d0f6a 0x1c9205ec4090839 0x2b44268d2702de 0x5541d283c1182e) (w 0x4343da86790ebe 0x1f6401c800b0012 0xe405e83c3076e 0x244a023c0470056))))) (q (q (q (q (w 0x55640c86790cf6 0xce42b982590da9 0x2094635828d065e 0x13ac08187251252) (w 0x2b46938b5b02aa 0xf0c2a9875f0782 0x204c3c084c909c2 0x4343da86790cf6)) (q (w 0xac01c80bd1032 0x1ba2015c0470fee 0x267442687250ba2 0x191c1e088f318ea) (w 0x1f6408687b50072 0x18d43924039876e 0x11a46938c75109a 0x1f643da83c1015a))) (q (q (w 0x19e401c82dd076e 0xe6012810d0146 0x15142e6865d0945 0x2082023c3c105fe) (w 0x11c3ec857f0aae 0x26a45d440bd821a 0x2b469380bd0b3e 0x11c16e87b50cf2)) (q (w 0x43401582f503d6 0x9401c83c1076e 0x4342ab40258146 0x1414410802b05ba) (w 0xe41e083b70fb2 0xe4015837d0146 0x28c01281930146 0xae08e87d8804b)))) (q (q (q (w 0x4ba01cc38d073e 0xcf430940479ac6 0x380c2288648817b 0x1f643af88dd133a) (w 0x2cac0c583b70a52 0x1ed427e872509de 0xe342828d6282ab 0x1ed4392811d025e)) (q (w 0x11a0b3c75f0bc6 0xf0c2f1816709fa 0x11e3ec8025015a 0x2f4c0b3c6471b41) (w 0x35c06a80cf1bbe 0x365449b40d5829e 0x35606a812f1532 0x3540f5ca611655))) (q (q (w 0xe5448a40d581ae 0x25e41918339065e 0xf143da80ef05ca 0x1e0442f8cdd015a) (w 0x159433f867b1026 0x44c2a080d5126e 0x5243a087c90ebe 0x35c0a08129029e)) (q (w 0x86c2c6880c8437 0x262c08e421b81ae 0x279c3ec42318fb2 0x1d040a4875f0776) (w 0x1f241728ddf0282 0x24da138c7b5029e 0x262c3e48129122a 0xb6a151c141029e)))))))) (q (q (q (q (q (q (w 0x4ba10dcd950436 0x4a4000821b04fe 0x53c4c587c90ebe 0x5040a487d91976) (w 0x2b449b82a30f6a 0x13d427e80d48003 0x43409740d59532 0x3561e2883501aa)) (q (w 0x17020a0cddf025d 0x4a4416843b05b2 0x53c3e482e51bbe 0x4bc2ad80d50f6a) (w 0x354543814f1bbe 0x33c42f81d881ab 0x24dc06ac0d501ae 0x86e1e282708293))) (q (q (w 0x86c0568e2b19b9 0x33e0a480d5019e 0x1ed40a486410281 0x33e067814f0772) (w 0x41e28271126d 0x64ec80d5019e 0x3822067c2f30401 0xf0c3af40d599ba)) (q (w 0x526182880c8283 0x6320a7c19f1069 0x5320dfc1bf011a 0x85210dc17f09fa) (w 0xf2441a8271820e 0x62c25c8ade8547 0x19fc33d8835141e 0xf0c3e482e50792)))) (q (q (q (w 0x41c1e387b501aa 0x4ba151c00b0546 0x200c33082a3089a 0xa9e1e387b50002) (w 0x7ca16cc7091005 0xe464641f3854e 0x1f2201cc1f30ebe 0x440180390e12)) (q (w 0xa9e27a8d628073 0x25743e442f58636 0x154422b817505b2 0x37c000800b140a) (w 0xe617a80390e4a 0x53a16cc19f1059 0x401c82f58776 0x4741c68c8c85ff))) (q (q (w 0x1d7c39282ff0fb2 0xe416c88b703e6 0x137c29e40398002 0xbcc2a88159098e) (w 0x76217fc0390f6a 0x3c17f89a1033e 0xe601c87b50002 0x20841a383c51299)) (q (w 0x241462d42ff8e4a 0x1f640e5818f05fe 0xe40e7870303a2 0xc5614e866885ff) (w 0xe3448288211ac6 0xbfc3da8335023a 0x72c0e887250fb2 0xe60f9875f0072))))) (q (q (q (q (w 0x90c34981b90065 0x337448086971042 0xd0c1a383910fee 0x253462380770606) (w 0xf14056899d013a 0x204c3c080c50016 0x7cc3e483b90fb2 0x1400787030e4a)) (q (w 0x365c1e28a028067 0x401c80a30066 0xe405a8c45077e 0x1c9463e8d2c8067) (w 0x7cc3af80330336 0x1f22019c3b90fb2 0x25dc05682e511ae 0x124422a87f705be))) (q (q (w 0x20842a8833d105e 0x190427a89cf09da 0x1ed401c80010146 0x1d7c27b87250066) (w 0x25ec3e4409d83e6 0x69c38140c58c82 0x1f6419a80c5039e 0x179c04e872503a2)) (q (w 0xe401987b509ee 0x273a019c1f30ebe 0xedc69740398892 0xa9c17a812e813b) (w 0x67a04ec3b9013a 0x4ba0d3c0010072 0x1ed45438231004a 0xb640d381d90212)))) (q (q (q (w 0xe427b809d0e4a 0x40f9875f0066 0x1ed41e08230834f 0x2b20dcc14f078a) (w 0xcd419283c11a4e 0x4bc697806b0f6a 0x74627a8a988397 0x69c035868b1c1d)) (q (w 0x72a118c1d11032 0x8c43da85e70372 0x2743ec872503a2 0xe4000875f09ee) (w 0x67c0d381f30066 0xc12019c0390002 0xcc406800b042a 0x15dc3ca403981ee))) (q (q (w 0xd5419488850e92 0xe601c80f705e6 0x4240b384cd019d 0xe401982f3099a) (w 0x2761d781d28073 0xc243e48d2f06ed 0x14f414882dd0aba 0x184c2a686230822)) (q (w 0x204c007800b0bfa 0xe46b18821099a 0x44018033101a 0x960128d2e819f) (w 0x3de01985491019 0x7244e184591099 0xebc3358725076e 0x21c40678abb067a)))))) (q (q (q (q (q (w 0x7cc000800f01ee 0x20843da8033101a 0x19c064400f8072 0x1c9442681a10e06) (w 0x1d7c0cb8741033a 0x63c019880d03e6 0x2742b340cf801e 0x1c943818741019e)) (q (w 0x6740d081970fb2 0x7cc3af800f0346 0xaa007c033101a 0x1d04282838d075e) (w 0x1ed400782db0ac2 0x1d7c00088030072 0x3e019880d03e6 0xfb2003c005000d))) (q (q (w 0x14361402b800a 0xe600286ba8067 0x1a4a067c0050d89 0x1409840f7800a) (w 0x59e0028c7e8263 0x112a0d3c00503c5 0x2a1c5014005800a 0x7261e48a028373)) (q (w 0x47408a81630a91 0x4760d1833501de 0x1c940b1ca611099 0x1edc0a38741023a) (w 0x1ed440683b70fb2 0x1e7c0a084c9077e 0x5061e081b8823b 0x6e608e8025077e)))) (q (q (q (w 0x47401281930281 0x5546b14141877e 0x940c58851025e 0x6e40a083bf023a) (w 0xedc02340258782 0xf0401287f7023a 0xc4c23c4025877e 0x4760bf89b2808f)) (q (w 0x4b20a0c15f12a1 0xc6c0e0412d82fe 0x47608e871282ab 0xe0a0afc54106f1) (w 0x13dc0a441b9919e 0x216c097414989fa 0x119c2ad88d88383 0x1aa402889bb087a))) (q (q (w 0x17146d44051887a 0x26c02881ed00a2 0x74601a80828397 0x2d920f1c9490319) (w 0x11f431742318812 0x172410e831c8523 0x15a4388421d8926 0xb6631d812e854f)) (q (w 0x4ba16dccc516a1 0x31f439242dd9a66 0x34b40d1819b101a 0x66e3ec875f1976) (w 0xbd619a80ef0189 0x2a42062ce230189 0xba409a852d0c12 0x1ad407b802b0c4a))))) (q (q (q (q (w 0x37434d869d0d3e 0x105400c80c709b2 0xc040ce8117022a 0x25dc4f68613064a) (w 0x14ac694401981de 0x152413082270a5a 0xf54209830707b2 0x67408b81150c96)) (q (w 0xae1dc87d90ebe 0x37e2063c3c51069 0x10ec0e540dd8bc6 0xf2461f40f79262) (w 0x329a08ac1130a82 0x1d543af84a105aa 0x178c089839b0dd6 0xef408bc0ad0bba))) (q (q (w 0x4d62a0819d022a 0x1acc3ec82090fad 0x44c0c7813511fa 0x2b42f085dd036a) (w 0x15040ce8115022e 0x4d41de81b2826b 0x44c0ce8115022e 0x176c36941158a82)) (q (w 0x6843af41178eea 0x9ac64f41358e06 0xef43ae8d73077a 0x8261dd80ad0bc2) (w 0x2b42f08d730e01 0xe9c63042278776 0x326c40d42618756 0x98464f42ff8a8a)))) (q (q (q (w 0x4d410481a1044e 0xeec1de80ad0bba 0x4d41de8b9a826b 0x6862ee8e08826b) (w 0x68438142098fb2 0x4d43c38209036e 0xf243c341a18a82 0xf1c4a08a24844f)) (q (w 0x246430142618786 0x11bc238857504e6 0x165c058817684e7 0x86402082730b06) (w 0xfd448384188083 0x95463b8275128a 0x634130804103ee 0x5407a813901be))) (q (q (w 0x26ea0fbc3c3078e 0x17843808091087e 0x89c05685e30df6 0xc062a081350f0e) (w 0x17dc09389171865 0x16142be80210b2e 0x2494249884c8043 0x1bec380830103ee)) (q (w 0x89c05685e30bc2 0x1e1c08a8237031e 0x6842a08135035a 0x342c13a894483ef) (w 0x37c0c680410132 0xf2403d81ed0272 0x6b43c3818f13be 0x1ee3c38d031712)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956093378672),(2,490943492311810092),(3,1841990940500246534),(6,98967590600839),(7,1080944732324888602),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(12,1349355714405606949383286932245319886013956121),(13,727944410174870256057145737256),(14,70427603630808318149271692),(15,8255332367),(16,180358712983692454188864543016567615910707137388642439),(18,131953945624688),(20,136904701288562),(21,4868231438687481733277512120868886),(22,116562125267083),(23,136903090692231),(24,136350113128503),(25,1824012830304206920),(27,102265118482547),(28,1747451636638908488),(31,32946918298133546993516578),(32,99153251054270523061695676240542171287585987012880560119186841734),(34,36876591438807673852067872),(35,16443187315),(36,166073083025261907417159947313292580700177),(37,90069032106221259437998118),(39,111611974221965),(40,14698537099),(41,936862535705043083),(43,112712425103475),(45,127003660345458),(46,864758206583922735),(47,120410416210055),(49,67077793439799),(52,7564029863616033464461),(53,13893034107),(54,112711351361651),(56,15100739608),(58,132506654990450),(59,127008694198414),(61,2687554255051363166125789719543280766995136545),(65,7564079388915934544008),(73,132505043869831),(77,14698496147),(78,869287647352397969),(79,1085482420772519966),(80,4685796223563058870448514441199730),(81,14630740083),(82,1008919571598000160),(83,1085434035012296736),(84,12214255649),(85,15101190342),(86,1425454),(88,9150449855604658192552),(90,15100747891),(94,545000433077641241),(98,4868350295743324740861199970140215),(99,131956831871087),(100,846764701413171340),(103,1837523629186318408),(104,9003060573691125588082),(105,105563720744993),(106,131955221061743),(108,927828392308236318),(110,12952920143),(116,5903674262249672941707),(123,14698545359),(126,86321931624589),(128,981870488928608284),(134,131953677262960),(138,61029405171737),(139,8855364977177434046575),(140,62871263855890825760309384),(141,8043618185731533291574),(142,1008893188419813409),(143,67078129066031),(144,62870046267196970477142156),(149,8892123343590793945143),(150,981886983817388059),(151,8188248174),(152,15089702383366206349318),(153,117269494144196338226946082),(154,869273900369584161),(160,981886975428763675),(162,1008926723255050264),(164,8855473083910462685296),(166,136347428249630),(167,8855450585155188441199),(168,1085481872291905680),(169,8080583733674698309770),(170,1117025211222253623),(171,981886983952629915),(172,123709286916303),(175,684600475781701665),(177,14698561689),(178,1117025214175772877),(179,14351814606019314769930),(180,101709188038688),(181,123707273224246),(183,4353724365610353418265),(184,508942496047554577),(189,37178527655730861717446670),(192,702645114417717281),(193,14698143891),(194,6862891440529069260833),(195,120410080534685),(197,8523413689381267292294),(200,14698520690),(201,15503253618),(204,864778000075456545),(205,1080969474289303585),(207,127008694288498),(208,1080943082855997473),(211,247605841542286926641138581510),(212,67078128984143),(213,7600878280578645680182),(214,1008911880117420065),(217,1008911879848984609),(220,614076294640189571752417296415),(223,7637668203529170501777),(224,1117019159613300846),(225,132495513681952),(226,596754805902741702082668199969),(228,1080990365077422198),(229,120410416431238),(230,6936809025617322516620),(232,61964938354003734032400519),(233,869298093518168209),(234,15100747921),(235,8301904116411758010391),(236,1035941174060408946),(237,8855446077155903922272),(238,75264635322574957832544428),(241,8338648984678338510987),(243,74962256293718157952106630),(244,94018043199622),(245,16711901394),(246,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,131952066846832),(250,99515601338502),(251,648579375746523152),(254,23757373539),(256,136903291977842),(257,9150512881256066441231),(259,986402681496395921),(260,1080969474356404288),(261,37178048031371698632917006),(262,127003660337266),(263,1121520564512931954),(265,1085497266796888209),(266,15503376498),(267,8855473088856184504367),(268,819750800968704134),(269,87421443039287),(270,132505044361402),(271,132505044115601),(272,1035927981531652230),(273,72542633438249964670287902),(276,297137347494716231541116469282),(277,67078128787503),(280,127558852468871),(283,1008911879848075288),(285,74962256289190367457714223),(290,12281446446),(291,1342104577746755594),(293,16174653495),(294,100059182383134),(295,1117012566570066030),(296,292766414593589277),(298,837765199746654346),(302,129746734546976),(303,200118431744043),(304,571996610096389673823455232134),(305,508963937866866736),(307,116562327077014),(308,37178933583186820344504342),(309,7121294485151041167390),(310,508960090381361169),(312,127004264521842),(313,40047679171726381296491755551346262159),(315,16711524466),(316,8744693534779314937998),(317,71333006696401531641987104),(319,33550089841283958229434394),(321,337599989024353938238641815247747604021279),(322,2474746159044643599298568625799190),(323,1040455772629491847),(327,12214722614),(328,114905475309600),(329,8707800065326412341423),(331,132505849700559),(332,8522940760284646006806),(333,15503941746),(334,134698295541816),(335,1080990362594361391),(337,1080951331609247855),(339,294663885563072229661584252942),(341,9187564043223227007144),(343,67078129066063),(344,5866771763054372855950),(351,72845455256526777952116872),(354,123708950970513),(364,67078330368103),(365,8486430120990936580143),(366,7084387458714063192128),(367,549504031027224607),(371,56220363783337422774288432),(372,11289920815357093109778),(373,8486511147300852449376),(374,9187347845151808798750),(375,99517816004722),(376,100612898152512),(377,100617327632498),(378,594267438150850188057484976153),(379,134152633868434),(380,851282596369686643),(381,67077927714871),(382,1040448076048302222),(383,596756921264644585206809165938),(386,9150666050926625734753),(391,1482931),(394,103362214150200),(399,6715263423305535111200),(420,55315034689386229911437448),(421,136904768413877),(422,126458938179703),(423,16712081601),(424,304567404733485990960005644319),(429,1035948324644380819),(432,72541378996580568948670494),(433,914309346820218950),(434,1116994424628682904),(435,716158662482206859),(438,37178638210076920007360526),(448,569514684466311547505743290383),(451,5903665253401217884305),(461,1008911880251703329),(465,12214755382),(489,16644677747),(490,35738154893344),(491,35738154827808),(492,35737886392352),(495,127007687352434),(496,16174940329),(498,132506319536334),(500,14698537074),(510,72543814182980978945556527),(514,1080977170468036632),(524,15503794342),(526,127006881923186),(528,127004197142558),(530,92369178402950),(531,783713204232380446),(533,1085497266461343889),(534,1751976677145673803),(535,8855446067259896234016),(537,1035941172181123119),(544,120407060471922),(547,1085491767493902508),(550,10671284279),(559,869295894964732061),(561,132506654990451),(562,495439944778072078),(564,1040445325591298162),(565,119854687215726),(566,16174776437),(569,8043618172537393758238),(570,936862535503716487),(573,524934939556557586977948573835),(583,1080966172600033338),(587,124808194433181),(588,1040445324047597713),(589,8043618165941666365563),(594,16175030445),(595,8855446028775244693551),(596,132506252378321),(597,136901680873582),(598,1121528814205804689),(600,120410550681714),(603,115462613950599),(607,14295916658),(610,67078330368055),(612,14698569842),(613,136905640812658),(614,14161174642),(615,120410684416114),(616,981901281160478835),(617,554659404363812869481771163681),(618,166077735870963834179451096224066775089186),(619,36574396877382818128592928),(622,15436013623),(640,16443154546),(642,16711647346),(643,1080987069696835665),(645,16711778457),(651,515045021133498247701884706958),(652,549489738181656602),(653,62569475050789542951002254),(654,549489187821797402),(655,8855274878242891710496),(657,124259512475818),(660,8523418195731351330930),(666,1080987063321100335),(667,544988886527975456),(668,4501537039220809932831),(670,134154512908402),(671,1116998272919207993),(673,1035943376841785487),(674,15504007282),(675,6510313552),(676,6510313504),(677,53332488618016),(678,6510215200),(679,1008926175781675104),(682,23757471843),(684,1117027411990839411),(685,15436898419),(686,842271545871089778),(687,8744265651027836411951),(688,53332421107741),(689,129757540262060),(693,15101198369),(696,954876934147530897),(701,15101075613),(709,9150670554528199868616),(711,14027432106),(712,864778000343892001),(713,105564860842038),(714,132506251944081),(719,124808731189362),(720,134705409843314),(721,123709018054809),(722,4464621025926280642577),(723,1085491218946007154),(725,1121528264248836264),(726,86869539741726),(727,16712114290),(744,8855121781696299016225),(745,1080963973576777782),(746,106110456291358),(747,1121528812594897041),(754,14610325770565971460142),(755,1013393482733314071),(756,19940712121438404135620792215157440546),(757,16443416690),(759,508967238281003088),(760,67077927714919),(761,58034195383254618657792033),(762,508967238012370992),(765,75264524664628514315952243),(766,66528373276728),(770,120406120915058),(777,66528373178424),(778,1035941176476033082),(779,134704335839346),(780,66528373276776),(781,67707889543628763849252897),(784,10670751777),(787,10884029392041627942946),(788,1116998268691046464),(790,136355884990579),(795,53331615801361),(803,14295646322),(804,16712040562),(805,53331682918431),(806,1085497266595307634),(807,15839436914),(808,136355281272947),(810,4888456902748644600041918776328332),(811,67706930105748257946779681),(814,15168348274),(819,549505682912428129),(824,124259109585010),(825,66528171901019),(826,129757875880050),(827,14698143883),(830,8375353294700218466342),(832,127007821758663),(833,8265127720761850642528),(834,1117019165250478158),(835,16711901298),(837,67078128984111),(838,106115086336030),(839,824220858578337824),(840,8265006138415385100321),(842,8043573116199282466906),(843,14315123789751604543522),(844,15089887040847405711394),(848,14647165183078376472610),(849,1008893737839968352),(850,132506655088754),(851,9150666051477522923634),(854,1712316),(855,3186987),(857,1008911880117485601),(858,3186995),(859,1040445326933483655),(863,463901001410535466),(867,292766414929133593),(870,1035908187906162790),(871,1017933924792713330),(873,1080944184179867760),(877,702641815480746012),(878,1116972981198831736),(879,16174768301),(880,136904701296754),(881,4353724365611158724633),(882,13892927641),(883,508942495175229478),(885,1008893188151312417),(888,1999053),(889,67706930267882242980970543),(898,15101075601),(900,64878568759355),(903,8265069192108837552161),(904,508963937866612783),(908,1040440376916238450),(919,6752017273473676345373),(929,132506655088847),(933,70126220681052069856403487),(939,614090802635468642497459511328),(946,127007485771918),(948,819735405792378934),(950,837749804301860922),(951,127558852665510),(954,927821796849270862),(955,545000433682014264),(956,981864992377716826),(958,16175087789),(959,16712016077),(961,98968060395688),(962,136905036890226),(963,1008911880251637793),(965,123709286514833),(966,8080511661237051899962),(967,16712081633),(968,124256962101362),(970,136904768422002),(971,15101206643),(972,72543814187503270068756511),(973,132506252320928),(974,8375353294700285845542),(975,1843419),(976,8338874179505261527154),(977,132506319274158),(987,14698102898),(997,1013415479879106593),(1005,124257364779122),(1020,544998782937980975),(1026,1035928528602734689),(1031,279805582076014257052965920785),(1041,127007150391410),(1042,4464643520832861364249),(1043,200118431744044),(1044,1080969473349263407),(1046,131956832059503),(1047,14228791499),(1048,74960116142554318387806238),(1050,131956831797359),(1051,4058499894839557218321),(1052,292764765259038737),(1054,9150621011627119288416),(1055,56825306493165181198278796),(1056,6420237140058287759494),(1057,113813211979918),(1058,113813212225681),(1059,508942495779127313),(1062,1671321),(1063,1121528814205984976),(1065,1080977168454828079),(1066,53331683188767),(1067,74962256289192566078259256),(1068,8855473062466563088465),(1069,136354877857907),(1070,4243043903368260198426),(1071,14698561743),(1072,9150666051479267770566),(1073,1035941171979771982),(1076,116562259992721),(1078,1117005965272440910),(1081,8855301932278463569979),(1084,136354878374007),(1085,8855198355534348337206),(1086,5903674262249538699403),(1087,8265082710607321956496),(1088,12147990642),(1091,120407194689650),(1092,8043645190835213647905),(1094,8892366588004559020166),(1095,1008908579367706720),(1097,16175136976),(1100,66528037625912),(1101,123709756276890),(1102,119856365101171),(1103,16175087818),(1104,508942495779119121),(1105,12952387614),(1106,549504033108009025),(1107,851267201528234014),(1108,716134467521413152),(1109,124807254859944),(1110,864771402066083904),(1111,1008886590141939808),(1112,1013424829016227954),(1113,127007553347786),(1114,837756400364838942),(1116,8265069192107898028065),(1117,7084369466306188484638),(1119,66196326413712660802625651),(1120,1080977170937888886),(1122,544997684567400496),(1123,1117005969500332110),(1124,9150593972441799458873),(1125,120408737988662),(1126,1080977170870689822),(1127,136351656632435),(1128,864778000343957537),(1129,7084265876919165763648),(1130,1117025213840203945),(1132,14698496114),(1133,1117015865104982112),(1135,549502384041549871),(1136,127558852329586),(1137,12953493618),(1138,114363102470286),(1139,1121523863517569138),(1140,119860928594035),(1141,517976083514449967),(1142,131952066560054),(1143,1121495274805854322),(1144,1121520564110164082),(1145,116562125267079),(1146,1035941174596984862),(1147,74961887021007882399752251),(1148,132502963560593),(1149,927847083804196911),(1151,1067477920216899782),(1153,837769594504372278),(1154,16711041085),(1155,132505111175335),(1156,1117025214175510701),(1157,16174882992),(1158,8523413692131724148910),(1159,8080619762471717273746),(1160,67706930285898837292089361),(1162,517946946456313882),(1165,8486484158686758821927),(1166,1017924578943811722),(1168,16175079584),(1169,113812742193233),(1170,1040445877024710791),(1171,124257364500594),(1172,4353683833213707083801),(1173,918844286690459762),(1174,95665699864689),(1175,4464643520832861315094),(1179,127003996086386),(1180,1116976274834137143),(1181,15503818866),(1182,8855274904080005603375),(1183,136355549880550),(1185,67707557569739948162424879),(1186,132505379938511),(1187,1933373),(1190,8855220860884946976800),(1191,544971292731113504),(1193,16175087786),(1194,71333559882538869542633522),(1195,60148413452881787332517935),(1196,8486511185786510819361),(1197,1933429),(1199,8486511180284925698087),(1200,34760712756848120325087279),(1201,958525),(1202,1999089),(1203,8265127748253063970930),(1204,129754990026866),(1206,9150449851753615007760),(1207,508932599234945041),(1209,8043618185731868467257),(1210,644071375254192175),(1212,4464643520833666670617),(1213,4353949547791953354774),(1214,16712081522),(1217,1933493),(1218,11031603344631304355874),(1219,14026547232),(1222,1117019163639890030),(1224,65893541556477994853998625),(1225,87421308977176),(1226,4169256924873861890073),(1227,120410617798810),(1228,4169401060405050613791),(1229,8265006138415116664865),(1230,1080959577744744497),(1231,1008911880251736097),(1232,1080964526017429616),(1233,67078129066087),(1234,1121528809910419486),(1235,1116998270905163831),(1237,7637672709877644050571),(1238,136354475909272),(1239,9150670557827942711496),(1240,1080990368231538806),(1242,1035927978041565294),(1244,8265123235304366096417),(1245,127007486197902),(1246,120410818969754),(1247,1085434587788042295),(1248,114362968260748),(1249,539798683504857145659517665418),(1252,4243160997508596293663),(1253,67078330409070),(1254,7084401006900703273116),(1255,1843404),(1256,6863008515431039090742),(1257,123709018071197),(1258,16711950540),(1259,15100502131),(1261,355820107844632593),(1262,62128916791313),(1264,14698520730),(1265,120410483581126),(1266,14094508182),(1268,1080979917300957243),(1269,123707272880182),(1271,67706930159792552986853409),(1272,53331615809553),(1273,112712492212339),(1274,4169256927072885145629),(1275,932345736099323951),(1276,8855301908088200896543),(1277,549504033309073455),(1278,1080990369036755034),(1280,1121528813870252208),(1282,15101165721),(1283,6862900447730471485473),(1284,8043600154838469697559),(1286,711654513233231905),(1287,127007687565462),(1288,539798683504857145659517730962),(1289,981890284366291008),(1291,15168397517),(1292,15168299213),(1293,8855473083362116059251),(1295,4058720588815631900689),(1296,614076294640216592247314186270),(1297,9150422813657874776121),(1298,8523413684433464844422),(1299,69518621698681124779114543),(1300,113809722368142),(1301,123708951240857),(1302,131955221340271),(1303,837755850273480814),(1304,132506319429812),(1305,114912857890961),(1307,55616491349509745386070151),(1308,8043708259925788049435),(1309,1035941176878686272),(1311,132506319544525),(1313,927843786075037774),(1318,9150670557827942441133),(1323,8043618172539877081231),(1324,16712040629),(1326,770176012641493006),(1327,8043645193034236928064),(1328,14698561741),(1330,4501415413990170116127),(1332,1116992773347090489),(1334,74961665912330613857763511),(1335,66528239034471),(1336,67706930294907139951525921),(1339,132505043869835),(1340,74962293209726507833467080),(1341,1117019164310954048),(1342,4058644027621698166801),(1343,1008905284121591904),(1349,981886983818403975),(1353,9150593972440189042721),(1354,544988886595018784),(1356,1117024664419229808),(1358,1851565),(1361,1121528813870252237),(1364,113809520967815),(1365,9150449851754554531870),(1366,549504033309335631),(1370,9150449853955188408377),(1373,9150666030035837517881),(1374,74962256289213461899509816),(1376,136905037021384),(1378,1974453),(1380,64080005226082965445083276),(1381,14094033031),(1382,9150665990447714394144),(1383,1974473),(1388,9150666047623862542368),(1391,8375371313497579864114),(1396,1035930181091385402),(1397,16644972659),(1401,132507057684680),(1404,8707773033831969702026),(1405,8855274878243026100282),(1406,8707773032181896937610),(1409,711654509541597217),(1410,8855148803290908991518),(1411,6789108968389117878408),(1413,127008761258150),(1414,14698520763),(1415,8855364983771751915550),(1420,5030513005692654323699894425223198),(1422,8265069173412978876431),(1423,5030631850959625915620378968064030),(1424,508960090381475872),(1425,132506722082961),(1427,132506319446221),(1428,132505379938449),(1429,2040012),(1432,14698127507),(1433,828762947891413043),(1440,1085462078800461854),(1442,1085494517749522601),(1443,15168282794),(1444,14698586319),(1448,105561304514670),(1449,508963937799643153),(1451,927841586246377526),(1453,8855364983772758269967),(1454,1117019165250486383),(1456,105563787100214),(1457,927828394320977935),(1461,1117024664487215302),(1463,114363102011531),(1465,8080538682834816122944),(1466,114363102503110),(1467,1974476),(1468,1117015865843179616),(1476,1008911881929359393),(1478,127007485812883),(1479,15839436988),(1480,8855419053355559501905),(1484,932325396946477086),(1486,1080990367291924544),(1487,114363102011527),(1489,62128917176352),(1492,1035943376841785478),(1497,8855274911783164182555),(1499,981872140075745370),(1500,8523413684433464967302),(1502,7600923336362504347663),(1504,837768498281513018),(1506,810742502202261534),(1508,864790096045736000),(1511,1117025214175502509),(1513,16711630971),(1515,67707889543628764386123809),(1516,851274898848587923),(1517,62871706577759590912499848),(1518,132506319274167),(1519,16175136944),(1524,435806883542358030672054009992),(1525,8892141388779454971934),(1528,120410080518283),(1529,14698127499),(1531,1008923428546789520),(1533,66526963695648),(1534,8892141388778314014750),(1536,436884901741330463),(1537,119859250684024),(1543,16376537276),(1544,136905372606609),(1545,62265509529859517418168362),(1547,1679548),(1548,508942495779250208),(1549,8855364996965891448886),(1550,15838306347),(1551,14027432124),(1552,4169432588351288246319),(1556,837756402579759239),(1557,981899631557959818),(1558,8043618184635646017659),(1560,9150666051479267508390),(1564,9150296712868308394014),(1565,1116991675178483832),(1568,124806650757288),(1569,98967590600871),(1570,15100780689),(1571,292766964282294289),(1572,810742502202212376),(1574,98967590625448),(1575,927840490828922958),(1576,8486430115490425069607),(1579,4058499894839288782865),(1585,9150620988537844391975),(1589,355810761995763743),(1591,4868293345967603203088656224075916),(1592,8486367051903113371681),(1594,13893214378),(1595,132505044361386),(1597,132505849667754),(1601,132506654736553),(1602,37178822659503259197562902),(1605,508942495779258400),(1606,15101034656),(1607,123708950945945),(1614,1085495067438227601),(1615,1974460),(1617,1085491767695327406),(1619,16174940336),(1620,1017933926202032302),(1624,8043618185727237677083),(1625,132506654728361),(1630,9150404801458388541468),(1632,1008919573678522415),(1634,126457662529583),(1635,1121523314097250473),(1638,7600923311625707454496),(1639,124259042713800),(1641,16174653597),(1642,1085466478256726161),(1643,4464621008333423632416),(1644,7600923335265207566369),(1645,16174678097),(1646,131955220668463),(1649,9150512907648506642489),(1650,132506654679185),(1656,14698537164),(1663,7563885732483294199953),(1665,927847087025807424),(1668,8892168412026620747834),(1669,1085494517749383337),(1672,508942496047685664),(1675,86869404999710),(1676,4706088536082561923127191480107142),(1677,63172277740117775260721295),(1678,74960116241692341310070841),(1679,810742502202245148),(1681,1117019162029252638),(1682,1080962878159519856),(1683,8855473083357954695207),(1684,594245071879327059109264850984),(1687,1080983769819603056),(1688,914297800673083418),(1689,864793391291850816),(1690,98967926169768),(1692,1121528813870391501),(1693,126456051982451),(1694,6862891410292029530143),(1696,124807523311784),(1699,7600896314764337471503),(1702,100066162303006),(1703,981886983952359454),(1704,1121528813870252205),(1705,1116994974384054330),(1706,1008893188419747873),(1707,8707773032182098280586),(1708,5903674260600472608903),(1712,981886983549706264),(1713,1117024661198004336),(1716,981886985562972214),(1717,72846488431843984335552650),(1719,8265069192108703334433),(1720,711654513232846881),(1721,132506654875817),(1723,869293696008462448),(1725,869295894763380881),(1726,864778549764112448),(1729,1117019163908300858),(1731,124806851911818),(1736,1117024664487215311),(1738,1117024656970113136),(1739,1080990362393010288),(1741,124258371461259),(1742,981897980947685454),(1744,9150593983438795243670),(1749,35667111960142563678347289),(1753,837748703783444496),(1757,981886983012835344),(1758,1080990366889271354),(1759,67706967192906584519057504),(1760,5903665253401217884300),(1761,132506251927705),(1766,8855274888140710928435),(1767,15101206673),(1769,1035947773545898086),(1771,1080990369439408224),(1773,1035930177131929702),(1775,1080966173405634672),(1777,1116994970424639603),(1781,1080969475833340078),(1782,1117024664419237999),(1785,132506319274143),(1786,8080619720685040295950),(1788,1581102),(1792,136903225106577),(1793,1121523314701451409),(1795,1035927981531652239),(1796,1302574),(1797,1531950),(1799,1499182),(1805,544971293066715168),(1815,67078129041473),(1819,8855419042361449373723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc09382351a15 0x37c0c6804104e6 0x1e1c0d683c90272 0x21f2020c407031e) (w 0x101c02088ad11a6 0x340c22e8b8900f6 0x1060d68787031e 0x63203dc09103c5)) (q (w 0x1ec456813904c2 0x1ee0c783c9080e 0x82048cd030f0d 0x24941e1894501ce) (w 0x2e2403d8a250792 0x1e1c0c780410122 0x17840564021835a 0x82020c7d70792))) (q (q (w 0x7dc0db804101fe 0x4d411b87870342 0x2c1a010c1150a82 0x20fc30080b10166) (w 0x2c8c03385c90b2e 0x10642788b2907ea 0x342a020c21901be 0xac402082d31a36)) (q (w 0x1ce409c80df078e 0x3d41e480ad0bc6 0x1ee2f18e088083 0x19541b340918eea) (w 0x178c39c813b00c2 0x2040c783c9015a 0x8dc0c780410122 0x11c1888c0e8083)))) (q (q (q (w 0xbfc00680e5024e 0x11e01a82d3059a 0x11c05c816d193d 0x2b41e185e30e72) (w 0xd41e383c91ab2 0x6bc020808701f6 0x150408a82371a06 0x1e82020c18f0042)) (q (w 0x10406a40478a8a 0x234421884c8083 0x842a08115046e 0x27e43af40218082) (w 0x1eec0d1874e8083 0x1941d9817c8133 0x35611587748167 0x1ed2073c4851be9))) (q (q (w 0x18e433340f59b9a 0x1fbc2ed880281f7 0x4d61a383d8824f 0x620b6c2e512f1) (w 0x218c09741a18ac2 0x78e1698d0a8347 0x7de15e82bb0f0d 0x1d3a113c9150151)) (q (w 0x6743b142619a7a 0x272438a42738e52 0x131213ac38d073a 0xedc01b42bb822a) (w 0xee40548d710576 0x23642d886ce857b 0x19ac15d83b71a9e 0x2a40ce8273057a))))) (q (q (q (q (w 0x45409742738772 0x35c41d782728577 0x10940614273877a 0x1941648e01173e) (w 0x63c375835d05da 0xbfe26e812e857b 0xbbe17784cb0a79 0x74117876f05fd)) (q (w 0xbbc5e282cf0186 0x19c28d8b99099a 0x35ec17d8b2b092a 0x35c41db8bd3057a) (w 0xee4054818f0dd6 0x9cc0ce81150a82 0x1904517401d877a 0x161c388422f86d2))) (q (q (w 0x1d7c1508bc511ce 0xf8c0e28b0f05f6 0x4541dc80a904d6 0x228c1db8bd3003a) (w 0xbb40c785411ae2 0x761de8273033a 0x7416788a707c5 0x1bac6b883cd05da)) (q (w 0x63c13983bd0a82 0x13bc564401d833a 0x7ec1d5819d80ca 0x1bac6b8801d038b) (w 0x15040c78273077a 0xee447580a8803b 0xb3c1ae83e283f7 0xedc0fd871484d7)))) (q (q (q (w 0xd3c39283bb015a 0xaf61d3850484e7 0x9ce00e8d7104e6 0x9cc62483af04d5) (w 0x746b886eb031e 0x1bac0c781c50a82 0x35ea0e2cd710a82 0x1c8a135c3b906ca)) (q (w 0x9ce05685e108d2 0x740a283b71ac1 0x9cc38d42ed8a82 0x9ce09783b901ba) (w 0xbbe189830b0a79 0x714394863d04e5 0x7417683b90152 0x7ec6fc41c58776))) (q (q (w 0xbb61db8a0684e7 0x1c92139c2730389 0x1c2c13a8273193e 0x7141dc80a91ae2) (w 0x742a081450e3a 0x1c7a00ec3bd05da 0x22740c9414580e2 0x9ce32f812e838b)) (q (w 0x53409742758c82 0x128447f818a85db 0x202c049842b0806 0x17742f087f1101a) (w 0x153a049c0ad0bc6 0x8bc09782ef0992 0x29fc1d383e30126 0x1f0c1dc8b7904d6)))))) (q (q (q (q (q (w 0x35ec6df4093876e 0x67453f426b87c6 0x24c135835907b6 0x2a400e83bb031e) (w 0x63c22f40938772 0x1fc43b7880a833b 0xc92135c5e30bc2 0x8bc47082ef92be)) (q (w 0x1f0a135c26b0772 0xd745bc826b076e 0x6741958239045a 0x2a43ac80ef0126) (w 0xef400e81450772 0x24e62283bb015a 0x2de405683b905dd 0x1f0c1178193033b))) (q (q (w 0x1414056880d0bba 0xb5440685dd045e 0xb3c53f83a7015a 0x16aa116c7c30592) (w 0x20440fd88e70326 0x3bc406822d067a 0xedc3e18a7f0eb2 0xb5416782c9188a)) (q (w 0xef41dd80ad0126 0xee4054801d028a 0x239c01485aa845b 0x2a419e881103f6) (w 0x2b440681450772 0x8e600e87c30776 0x9ae10a84e90839 0x8bc15e819d07be)))) (q (q (q (w 0x1f0c11682190472 0x29fc07785dd076e 0xb246228759101a 0x2a404982d5059e) (w 0xef400e81450772 0x47200ec3bb015a 0x761de801d0e0a 0x74506857b0dd5)) (q (w 0x24e27b801d877a 0x4a04ec09d0039 0x2842059c0df0166 0xf8c1ab80b30246) (w 0x1940e640b3875e 0x1b3c316866880cb 0xd7c04e83b91882 0x63c1d783e306ae))) (q (q (w 0xf8c00e8065003a 0x72032c18f075e 0x19404e818f0166 0x2ce08b812e80cb) (w 0x28da032c3b700c9 0x2dc06441178206 0x1840be40b7960e 0x39408b80b703ea)) (q (w 0x23ac36740b786ae 0x31045e083b90152 0x23bc2628c3a823b 0x177408e849b03f6) (w 0x35dc008800d0026 0x741db80b71782 0x2740c783b90152 0x19416180ad0592))))) (q (q (q (q (w 0x65c53f4013875e 0x2f6a032cd1f178a 0xf8c42681250d5a 0x19400e818f0592) (w 0x74049801303a6 0x109a05bc3db013b 0xeb404e411d8776 0x22cc49f8d18824b)) (q (w 0x2c3c08c8b9f009e 0xec16783b908fa 0x4bc0c88d4e809f 0x47427e814d109a) (w 0x741db83b90152 0x24540b085468233 0x984395838d009e 0x2f141db83bb0eb2))) (q (q (w 0x49404e80130126 0x2a408c801d016e 0x35cc2ad404f8772 0x13f402740b7888e) (w 0xedc1dd8119016e 0x1e6400e8125178a 0x2da027c0930026 0x19402783bb076e)) (q (w 0x2741d680930026 0x8840048be8809f 0x2de2d4823d1c0e 0x4662e685450ac5) (w 0x13f427d884d016e 0xeec1dc80650076 0x63c00e8013009e 0x27404983dd07b6)))) (q (q (q (w 0x23e2027c09d075a 0x13e00e804f05aa 0xb54032c3a907c5 0x740278357031e) (w 0x1d7c0cb8740813b 0xd5c0c78064816f 0x2032032c01d009e 0x1e6447140b7816e)) (q (w 0x24c009809d009e 0x154c618875c824b 0x188c2e1860d118a 0x53417286690cd6) (w 0x5863b183b90152 0x19a410c8319022d 0xea427e88e302c2 0xa8416181250e9e))) (q (q (w 0x7e41dc818f00ca 0x2dc00e804f06ae 0x4e0498013013a 0x4c09288b511c5) (w 0x1d92009c3b7009e 0x1314054404f9452 0x2762ee8df880cb 0xebc05bcc171099)) (q (w 0x7404980131aaa 0x360c0974013877a 0x53430d8b50803b 0x4c45c85e30152) (w 0x1edc01b8b508127 0x6b40a685e30126 0xf0c27b80a91172 0x25c27e83c70312))))))) (q (q (q (q (q (q (w 0x2b40bf8013010e 0x23a427540938792 0x1c040db880a824b 0xc45a841618fae) (w 0x178c09e861b09fa 0x2b400988b9035a 0xf0c1e380a90792 0x42c0498aa9031a)) (q (w 0xbfc0544191831e 0x2e20cbc0ad198a 0x355a05cc0c108ae 0x2a2a060c00908aa) (w 0x30405d806711b2 0x20c05c819700ae 0xf0c1e383c9109a 0x13dc0c88035031a))) (q (q (w 0x63c08580931552 0x65e02b805a8323 0x67608582150321 0xb9448a89630c1d) (w 0x674092813d0d22 0x13ac01884b9032e 0x64420484fd109a 0x2a41e1812909ee)) (q (w 0x63c04983c7031a 0x24e085800b0026 0x4f435987970aa1 0x646009818f031a) (w 0x184c3ee81b10e0d 0x1c427a85870a7e 0x21c01381b30b06 0x4c05486410322)))) (q (q (q (w 0x42c20481250126 0x8520c8c3c70016 0x4ba0c8c1910216 0x331400981b313ae) (w 0x216c04a80ad012e 0x24c04381b309ea 0x154204ac1910026 0x30ac4e941979b9e)) (q (w 0x1cd20cec009027a 0x6740c086f7034a 0x24c00981b300e2 0x2448e8aa9031a) (w 0xf0c1e481910ab6 0x6060c7810b012a 0x49461585170885 0x6040cb86b3027a))) (q (q (w 0xf241e18aa9123a 0x63c2ad8095031a 0x42c00580090026 0x4ba04ac1910126) (w 0x4c359813d17ae 0x13740c681970126 0x33141e183c70152 0x2b408580871552)) (q (w 0x6060c8818f0792 0x6766dd81b11425 0xf0c0ce81911361 0x107c25a844f11b2) (w 0x42c458892100e2 0x4c04981b3012a 0x188204ac181031e 0x15440c8809509ba))))) (q (q (q (q (w 0x63c04981810366 0x74442640938026 0x23642b5839b0f0e 0x18140498013031e) (w 0x18e40a38a2e812b 0x178c04a84fd1526 0x22c3878089015a 0x267c42680670176)) (q (w 0x1e1c1cd8035031e 0x606049856b0026 0x4c04983a5133d 0x178c0c08179145e) (w 0x22404580ad0e1e 0x2a4c03386390176 0x2540c784fd109a 0xe6c3c38035133e))) (q (q (w 0x25600980930ad6 0x5e4119826f0019 0x31c440541798186 0x45c058817c8303) (w 0xb4c00680e50692 0x30c27e8103057e 0x2134033818f006a 0x24c27b8787133e)) (q (w 0x167c5a340b18026 0x5e4137832904aa 0x241df815d1386 0x30c6f580270016) (w 0x19c0c780bb0112 0x1f0a013c787133e 0x16c09740998132 0x18f44ba818101cb)))) (q (q (q (w 0x227405880270152 0x2a4c08180951596 0x178c06182a109fa 0x22c3878089015a) (w 0x19c0c780350176 0x4c3c3899f109a 0x662013c09309ee 0x2264688035988a)) (q (w 0x4c013808b8736 0x311446840278126 0x4c04440958736 0x1992058c4f70126) (w 0x9c1cd884d08aa 0x30e04980b10026 0x161c054863d0c31 0x40c10885810652))) (q (q (w 0x4c1cd84fd1526 0x153a08bc0930162 0x168408b41799322 0x60420484eb0c2e) (w 0x5740ba812314de 0x15641d988d9001a 0x63c0618623062e 0x40c4cf800b0012)) (q (w 0x115c41784fd1526 0x13c4594819b109a 0x9c05887870736 0x267c1d280130126) (w 0x307c00980930162 0x2c41cd8027109a 0x267a005c0130126 0x27ba006c0131662)))))) (q (q (q (q (q (w 0x267c005800d17e2 0x10dc42640278026 0xe6c005800d13de 0x13dc013c0270026) (w 0xd60138013006a 0x9c01a80130f95 0x2a442e86ce804f 0x2dcc3c681ed0db6)) (q (w 0x4a40a5813d078e 0x60c00580130a4a 0x1b6c42e80a8806b 0x4f41e38b730f1a) (w 0x2c00981290296 0x226c01a84c90306 0x3540564035831e 0x264c32083c9037e))) (q (q (w 0x1b3c0548015046e 0x7b41e381b7036a 0x2c00988af115a 0x5601380350306) (w 0x2a445c86410455 0x3fc1e387b706ce 0xf2405680510026 0x8bc08a8cc08127)) (q (w 0x1441e480ad046e 0x266c1e380a90f6e 0xd400980150126 0x17cc4574015804e) (w 0x6b407f818d0102 0x2c00980150d66 0x9c01a818f0306 0x4f42f98682802b)))) (q (q (q (w 0xd400a814b0127 0x2c00980270306 0x9e10d812e802b 0x35bc2f183c70152) (w 0x6b41e480ad011a 0x134a058c0130d66 0x13c41fa88430026 0xf1c05489e50436)) (q (w 0x6b41e480ad0162 0x35c00986b301fe 0x9a058c01502b6 0x2b46b780278bc6) (w 0x2a400986b30792 0x6b405883c7037e 0x2c600986b301fe 0x178466c849912b1))) (q (q (w 0x6b41e480ad0bc6 0x30e00986b301fe 0x31ba06ac86908ed 0xfd422d8279137e) (w 0x4ba01ec0bb007a 0xfd422a86490062 0x13c401ec03d083e 0xf2434880c305f6)) (q (w 0x13402c83c70152 0x6b40588081031a 0x63c00986b301fe 0x178c48a803c8187) (w 0xf2405680d51ade 0x16409483c70152 0x2c4040818d009a 0x63c35980ff035a))))) (q (q (q (q (w 0x30c3ea873d0726 0x1acc27880130d22 0x29dc351403d8026 0x1fc4405880d0932) (w 0x1362f185e10bba 0x16635182b1115d 0x16421f89bb05fd 0xf1c054800b011a)) (q (w 0xf41e480ad009a 0xd9c07f80e8809b 0xbe41384081831e 0x38c2a1817701b6) (w 0x164058c1390982 0x2c04086a3115e 0xf4026818f078e 0xfcc5958030809b))) (q (q (w 0x2edc0af8d7c80b3 0xac2040c01301fe 0x22240af88ad0162 0x4c0c7808109e2) (w 0xf41e380150016 0xaec11b40b1809a 0xd9c02cc0ff00b2 0xf1c05480130162)) (q (w 0x162058c04d007a 0x1341e380a90026 0x16634580ac809b 0xac41e486cd09ba) (w 0x134061c3670932 0x2a400580b1011a 0x30a026c03d078e 0x2341e380a90016)))) (q (q (q (w 0x21a402985708163 0x30e00a80b10102 0x2ec05f82350085 0x35609d847a8087) (w 0x2060c780ff0102 0x13ac1fb83631381 0x1f440c48175019a 0x57c0218115115a)) (q (w 0x4c0c78889046e 0x30c04083670016 0x19c1f78015009a 0x4e46e04043807a) (w 0x7b40f48b468207 0xd9c005818f0206 0x134040804300ce 0x2be2021c03d002a))) (q (q (w 0x2cc0c780c90792 0xf1c054800b0c82 0x16f2059c3670186 0xd9c00581ed03d2) (w 0x26b406582008193 0x32e08184cd02ea 0x115405980c90272 0x19c021844f1652)) (q (w 0x540268081031e 0x2b7c48e4043807a 0x12e4266864105ca 0x2a41fa83c913ca) (w 0xd9c00a8443078e 0x22b4426815e8167 0x2c00980b30ef2 0x30e1b380c3002a)))))))) (q (q (q (q (q (q (q (w 0x4c061884d1335 0xf400a804d0102 0x2cc3e140438086 0xd9c457804d0162) (w 0x20601e80430016 0x20403382fb0195 0x22bc3f881390bc6 0x2a400583670162)) (q (w 0x10c1e480ad078e 0x1a8a040c18f007a 0x10c04080ff01aa 0x10e01e818f009a) (w 0x2b2026c13b1355 0x2a445c83c9004e 0x10c00981b3078e 0xa843008828804f))) (q (q (w 0x2044ba84768103 0x116422b88b302c2 0x213432b810308a6 0x13405683c70152) (w 0x6cc07f80270792 0x4c0c7803d0086 0x56442940278016 0x13d40a685510f36)) (q (w 0x9c0bf818f07e6 0xf2405683c70152 0x1d3a013c027139e 0x34a01ec733032a) (w 0x10e62280270026 0x9c02184f70331 0x370426840438026 0x42026c3f308ae)))) (q (q (q (w 0x19ca008c3b30762 0x8540cd80818bb6 0x13c427e8b291526 0x26e43c3839b020a) (w 0x4c021870f002a 0x105c005840b004e 0x13406b84d08163 0x18f427e8a92809b)) (q (w 0x2032059c0130736 0x76a061c5db0082 0x4bc00985db0082 0x13c427384e31652) (w 0xe6c05880a90166 0x4c021870f0f0e 0xf441314041804e 0xc140a48899107a))) (q (q (w 0x13f4549800b0302 0x2182058c0130736 0x2a405886650b42 0x63c275804d098a) (w 0x2a4c27d899f08fa 0x13c43c38b2909fa 0x4c1cd884d08aa 0x1340828064809b)) (q (w 0x2a4c020870f002a 0x9c021839b09fa 0x1e1c59480c30026 0x10c1cd84f10e1e) (w 0x2ab2020c013004e 0x13f43ea804d8c52 0x19600980270736 0x1a9c2ed83051319))))) (q (q (q (q (w 0x2ca43ec87d500ca 0x1e1c005870f0082 0x10c1cd84fd09f6 0x19d2032c013004e) (w 0x1154032840b009a 0x13ec27e882f109a 0x1f643ea870f0736 0x10c02087871652)) (q (w 0x106009800b004e 0x9c00984f10735 0x1e1a020c0430082 0x9c009839b1466) (w 0x323c2c840438082 0x104021849f0332 0x1e1a020c0270026 0x4c0cc804389ee))) (q (q (w 0x19604780ac809b 0x2a4c0c0863b00b1 0x2c601384f70026 0xec0fb8bd91385) (w 0x2c404780bb017e 0x2c0c7805313de 0x13c41fa8067002a 0x267c020804d09f6)) (q (w 0x254013801309ee 0x1360138013009a 0x9c029c0130115 0x1c3c0d48180812b) (w 0x2ce07c81d88163 0x2a4c0c0863b0351 0x9c026870f0026 0x13604a84f70026)))) (q (q (q (w 0x9c27a84fd0735 0x89a026c04d0026 0x24dc3fc80ad078a 0x2644dc8a930e1e) (w 0x13f40948b8d071a 0x19c0ba817d09ee 0x4c0c784fb07ea 0x1342788027002a)) (q (w 0x9c009804301be 0x10e013801301a6 0x4605d803b0021 0x29c40be8a570241) (w 0x1043c3899f031e 0x10c4f78061002a 0x13dc3c3899f0016 0x270200ac013004e))) (q (q (w 0x1543c3899f00c2 0x13c427d83f50082 0x13dc005804313de 0x540088013004e) (w 0x267c3c389ef00c2 0x4c0c7804309ee 0x22c02080270016 0x672008c013004e)) (q (w 0x63c01a8071032e 0x5602980110026 0x1acc09e80370f6d 0x4c029801517ae) (w 0x221c04940158022 0x2c00981830f6e 0x2344218570804f 0xd9c0808690806b)))))) (q (q (q (q (q (w 0x186c01a80b30936 0x9c509854f035e 0x2c00984f100b6 0x9e00a80ff0022) (w 0x9c01b865f0d21 0x5427b80110026 0x5627b8014804f 0xdc32f803d1a65)) (q (w 0x3422089ee806b 0xd4069801502f2 0x2c0098011004e 0x50c1d28a70801b) (w 0x46009899f001a 0x444f7813f1b81 0xe6c006800b031e 0x1e1c07e8013133e))) (q (q (w 0x2e009839b133e 0x4c00581130111 0x4427b80708023 0x2e00683c30016) (w 0x126a006c4dd144d 0x460f680370d9e 0x19040fa81f111e1 0x4bc0f687690062)) (q (w 0x4e1e380110122 0x44009818b0019 0xf0c1e3876903da 0xf52006c3c9015a) (w 0x2c190868b06d6 0x25cc0974011840a 0x4f41e183c70022 0x21c0dd810b031a)))) (q (q (q (w 0xf2405685e1001a 0x4f41e183c70236 0x21c0dd810b031a 0xf2405685e1001a) (w 0x4450980588023 0x4f41e483bd0786 0x21c0dd810b031a 0x49410a4011801a)) (q (w 0x4e0858cc50812 0x63409e80ad025e 0x42c0438aa90376 0x374a00ac3c9001a) (w 0x4400a803700b6 0x42c0c6813d0786 0x4600680870376 0x2cac00ac5cd0c91))) (q (q (w 0xf1c43c8d3b004f 0x11341d181928063 0x341e380110062 0x2e8c4be87c88023) (w 0x1e940058d530c82 0x49407240318f7e 0x162a01ac10b0812 0x34244be8b291216)) (q (w 0x136c5d188810f92 0x2ea01dc00b09d6 0x19c04180b90182 0x21c0dd84bf07ea) (w 0x1e8201ec4010046 0xec1fb803d0cfa 0xc401a87c7040a 0x4f455480130f7e))))) (q (q (q (q (w 0x21c0dd810b031a 0xee05683c70f4a 0x8c48e80830885 0xd401d81250ab6) (w 0x4c00887c30062 0x42c554818d027a 0xf1c0dd800d010e 0x361e480ad0786)) (q (w 0x180c2118cff07e9 0x331451740119652 0xac404680ad03b2 0x2344604013820e) (w 0x133401b81070562 0x2bc0ba40238786 0x130406680230022 0x41c15881390376))) (q (q (w 0xc340b94023801a 0x99c008806719aa 0x175c16982aa8023 0x38c6d08b291402) (w 0x180a018c0df01c2 0x5d417c80af01a2 0x346c00884df02ee 0xf1c0dd803101b6)) (q (w 0x41c09c82b10786 0x5dc17c82148023 0x12ac6d0403181b6 0x337401880df01c6) (w 0xf1c00980230022 0x6ec1e480ad0786 0x41c158808d0272 0x11343d54013801a)))) (q (q (q (w 0x2e8c22687ae8047 0x2341e3800b0046 0x4c00681070562 0x13e4579884e8047) (w 0x130469d88cf1652 0x442a14031899a 0x4c01181f30062 0x3408382b1011a)) (q (w 0x6ec074400d878e 0x36006836701fe 0x2b2008c0a305f5 0x6e43a84013998e) (w 0x300c09740238faa 0xd62a283e48063 0x2f1201dcc191041 0x2d5c3d9403d958a))) (q (q (w 0x2aac022875e8083 0x77c14640438ea2 0x17643d9404d83c2 0x177c3d940538f6a) (w 0x14041d88c0e80ab 0x16e163821280b3 0x1b4200dc6270035 0x3102003c555000e)) (q (w 0x1f32030ccd31306 0x29c3d240838ce6 0x2265628c3a810f 0x1eaa046c0ed0429) (w 0x2463e887fb014e 0x24e09b894704fd 0x310204ac64b1021 0x29204cccd31102))))))) (q (q (q (q (q (q (w 0x2bac01a40a588fa 0x334c4408bc0815f 0x2e62a287a28167 0x2be0578aeb00e9) (w 0x1efc3e680810f91 0x8ac5d18d948177 0x24b205fc3c5015a 0x2fc3fb886d078a)) (q (w 0x203431c82ae817f 0x2fc060c7f11022 0x30e2428a94817f 0x2fe05180af017d) (w 0x233c3df82af0f91 0x233c15788208193 0x5f418c85588197 0x13c42e680670cda))) (q (q (w 0x18dc38181c7109a 0x2454392838d10e6 0x2bc09b87b505ea 0x2bc05180cb0102) (w 0x336671804480cf 0x32446780670fee 0x19e05780a3017e 0x1fc440685db0e11)) (q (w 0x28c05780c900ce 0x4ba033c0bf119e 0x2fc4678067024e 0x2ea033c0a3015e) (w 0x103c11440bf815e 0xf641c8838f16a6 0xae42448a7d02e2 0x3262ed87890e0e)))) (q (q (q (w 0x324622872f0e89 0x383a064c5651042 0x32431c80d18456 0x177470740c98146) (w 0x1fdc3fd867301a7 0x19c05780bf0192 0xbd405a8724817f 0x2bc03380bf0f6a)) (q (w 0x28c05f80cb0102 0x13dc38d4081815e 0x2043fd87ab02da 0x2bc05f88cf0176) (w 0x272c403406780ce 0x28c0578067024e 0x1f24069808280cf 0x20e0e78c8c8103))) (q (q (w 0x20605780810f81 0x2ee40889dd0e0d 0x15242f4852b0009 0x16156854d091a) (w 0x1d944dd843f1b0d 0x141c7868e817f 0x1bc14483d90482 0xf1405682ad017e)) (q (w 0x1e2440388111b22 0x159433f86391b2a 0x160408067015e 0x2084064c0d30e11) (w 0x21344208c748197 0xd1c392804f038a 0x3560bf83c5129a 0x147443484291165))))) (q (q (q (q (w 0x100c27584b909b6 0x21609b80851342 0x35404280bf1b21 0x34c23540858146) (w 0x19c05780cb010a 0x11aa040c0050102 0x20440180d3000a 0x100c0554005815e)) (q (w 0x1603380050103 0xf642f282b50d41 0xe3c04787030e12 0x245405680c50722) (w 0x204c71b82831576 0x15943da87c90f02 0x19c22e80a3015e 0x1f0a042c005119e))) (q (q (w 0x1c24055cab5008a 0x21400288cf0146 0x31617284d4817f 0xe3c062833307b1) (w 0x159415c83d70722 0x100c4918094818b 0x1ee40628707011e 0x177405688170f12)) (q (w 0x233c04280ab017e 0x2560518067000a 0x1bfa065c3370745 0x233c0658847008a) (w 0x34e0278a688197 0x1d941d180ed12f5 0x254065808f01a6 0x2fc2ee80ad0156)))) (q (q (q (w 0x233c03380a3010a 0xcdc0224095800a 0x201c40187fd0f5a 0x233c05180af012a) (w 0x233c0624095800a 0x1ee43e68789102e 0x2fe2f383228157 0x2ac38381d50a7e)) (q (w 0x233c3e687b905ca 0x1de04780768157 0x335c05688a10dea 0x21405587a5156a) (w 0x28c0338005012a 0x2ac19b89ea811f 0x13dc17280be8157 0x23c46780ab13d6))) (q (q (w 0x25400280a3010a 0x23e4508802810b 0x2b404780770df9 0x200c3d6833719ae) (w 0x1404a8085100e 0x1600580af00ce 0x19e05182af0fa1 0x2dd203bc2f10e11)) (q (w 0x2162a6884d08fa 0x1e9c0b687170806 0x1eec3e987d500ee 0x2c033808100ce) (w 0x143ee86290fb2 0x3b41064005815e 0x5fc39283470056 0x20344018d2f000a)))))) (q (q (q (q (q (w 0xae05788211ac6 0x358c01581050429 0x9aa015c005015e 0x234023832503fe) (w 0xac06887b51576 0x38dc0078d2f0fee 0x140cf8005015e 0x1f3406187c2801f)) (q (w 0x2e8c408402b8f7e 0x4140a240478ff6 0x2b460c8347042a 0x19e02380c3078a) (w 0x15240f7852b0065 0x3064245848d068a 0xe3c1e280ad152a 0x1dcc3f9868f0722))) (q (q (w 0xac02380670fe2 0x121432588da8057 0xae01588c711b6 0x201c3fe8b911529) (w 0x2662015c02b0067 0xf140568d4702f6 0x5fc3e1848501a2 0x176c38485db0056)) (q (w 0x3243df40478056 0xce019802b008e 0x2ad4023c08d0531 0x1c2400287cd0f4a) (w 0x3c019802b0bb6 0x332033c0af000a 0xac03387f11b3a 0x2bc002800f0066)))) (q (q (q (w 0x1eb419b80468057 0x2bc019802b100e 0x140cf800f000a 0x100c2a28b6a801f) (w 0xce00280af0057 0x2e8c3ea400f801e 0x143e8819f008f 0xcc057800f0fb2)) (q (w 0x11f45fd40058016 0x34246418bc0801f 0x192a019c4a5158a 0x1efc3e18067890a) (w 0x34203bcaeb0f92 0x2b3431c80770cbe 0x176c717408d95d6 0x23e467865f1042))) (q (q (w 0x4c436881fd0c21 0x2fcc25c86d3002e 0x5fc0948bb30a4a 0x600087810cbe) (w 0x5b41c680b70e49 0x3d43da8001122a 0x159404788cf000a 0x2bac04688cf055e)) (q (w 0x47a000c0770cbe 0xe3c00d40178cbe 0xf6470d82b3056e 0xf143d58ce305ca) (w 0x1fec4368017015a 0x43fb87f30ee6 0x30403b8aeb0aca 0x657580770cbe))))) (q (q (q (q (w 0x400bc29b0009 0xf1414b8d6a8003 0x6e028843b0b8e 0x22ca03bc001000a) (w 0x2044046c43b130e 0x1f22047c001000a 0x2340004095823e 0xf1405684a7000a)) (q (w 0x1ac03b808f0c72 0xa5c07b40778002 0x2ae0008005011f 0x24b4057c6b70395) (w 0x233c21d8de31042 0x3dc23e8a94816f 0x335c05780ac817f 0x2dc05f880d0f5e))) (q (q (w 0x421d80770156 0x24dc4cb4077800a 0x32a414381e9099e 0x14403b85451046) (w 0x600280010876 0x194203bc22b0fa1 0x1429084bd0b8e 0x91442680228157)) (q (w 0x18a4055843500ee 0x4002817f1a66 0x199a03bc0050d4a 0x1f543ee8d330c52) (w 0x1f4403b87d90bb6 0x1f5200bc0170002 0x40028017011a 0x1eaa000c0050f3e)))) (q (q (q (w 0x5e09780058ba6 0x1f0a000c00b0001 0x383a03bc7cd01f6 0x55446540ab9a8e) (w 0x2de08f8820815f 0xab44ce81d50e49 0xf143d240bf815a 0x30e2ad8bdc8183)) (q (w 0x6ac3d940c58002 0x1e8c060865f018a 0x306000885b0ab6 0x304062c0a70f99) (w 0xb040958b5c8193 0x197c5628c4d05f6 0x156c3d189530192 0x304125800110b6))) (q (q (w 0x156c5938b768183 0x254c11f8a648193 0x156c44f843b0146 0x406440cb85ca) (w 0x36f403b40c18182 0x1de05180c10002 0x28c064c0010381 0xdec11f86e4819b)) (q (w 0x28c39282e5026e 0x1144fe816d105a 0x28c1e28053066e 0x3346f68dd7106a) (w 0x304000885b00ee 0x1de6f1812e808b 0x19c3df40cd90b6 0x81a033c0c10f92))))))))) (q (q (q (q (q (q (q (q (w 0x16942f786f508fa 0x32a421d85b90b86 0x1f243e3858900ce 0x30402280cd0ab6) (w 0x442d82730002 0x336447812e80cf 0x19e000885b00ce 0x10ec41a805f0395)) (q (w 0x40228067105a 0x331470740458182 0x2bac6f6812e80bf 0x19e000885b1bc6) (w 0x23142fa8265007d 0x16241a08345079e 0x1c843868723007f 0x1ed2068c3470e4a))) (q (q (w 0x323c1e2872505ea 0x20b441a8dbd10e6 0x5b4063805281a7 0x2d439140d59b7a) (w 0x14a069c0d30bb2 0x3540698915078a 0x286467889fd026e 0x36f441a882d0ab6)) (q (w 0x442d80c10192 0xed2060c067008a 0x2b1464f89cd1212 0x197c51188568193) (w 0x1bd2069c6690c46 0xe3406981d516a6 0x28c02b8cf10f7e 0x376c6ef85890cbe)))) (q (q (q (w 0x75405f82e681a7 0x2ad45118347078a 0x377c2c480d307aa 0x15c67887bf0192) (w 0x28c32f80371bb6 0x11400080670182 0x469981c0808b 0x32c2c94067808a)) (q (w 0x227c3d1843b0fa6 0x42ad80671476 0x4ba033c0450f76 0x216c03380bf973a) (w 0x11600080451a66 0x215a033c8d50b4d 0x72060c6690c46 0xb64400401d8002))) (q (q (w 0x1e2a065c137100e 0x32c00e40d3839e 0x4a43db40cb8002 0x35e05388ca81ab) (w 0x32e02280d50195 0x36ec1f085eb1651 0x287c04c80df92ca 0x30b2070c7bf07ca)) (q (w 0xf2c125812b0582 0x38403587a501c7 0x164601867902fe 0x19c05940e1808a) (w 0x2ce02280e10f86 0x38603589990f7d 0x23cc01683870ed9 0x13c40e38b210f7e))))) (q (q (q (q (w 0x6413687151b76 0x4a407087a5156a 0x1dac3e281410cf2 0x144c28a80b31c6e) (w 0x32c601812d0f82 0x1ac5a987be8033 0xb455a83d8805b 0x162462286f50572)) (q (w 0x1f0c0008dd31806 0x14540598e370032 0x66065812d0f82 0x2b404c89db01bd) (w 0x1ac1e283e51472 0xb40718cb0805b 0x4b433c817f00b2 0xd44707402d9806))) (q (q (w 0x5fc0358a390167 0x1141b9802d1006 0x386c658402d8cc2 0x641b78c03005a) (w 0x43c40240198196 0x6402280d4805b 0x19ac2d08ca28033 0x2bf2065c5c712ca)) (q (w 0x18046dd8443059a 0x2423e848702ca 0x171c03588050416 0x12a4567858a81ab) (w 0x3543e180df8c9e 0x171c1e280ad1a8e 0x1efc3e087cd02fe 0xfc1eb40d580d6)))) (q (q (q (w 0x2b401fc2ad07b2 0x1f1406a87c9078a 0x3563e387cd0ed6 0x1e9470d838d0181) (w 0xfd2060c7cd01aa 0x302070c86911ca 0x35455a87cd010e 0x306000801d008a)) (q (w 0x26bc6238b290e0d 0x19ac56785eb071a 0xf1405685c712ca 0xab403f82a681ab) (w 0x383c3fd8821016e 0x1fec410881d090a 0x311447b8d1081c7 0x2dc156880f0e0e))) (q (q (w 0x383c3fd8821103a 0x2ea05bc0e31022 0x12dc25f882111e6 0x273a05dc541060a) (w 0x2b441b823f18ea 0x14f428080ea81cb 0x1334084864701b6 0x2dbc0ab86dd05e6)) (q (w 0x75424f8c45173e 0xab40bf80e50e0e 0x2ec40883c5015a 0x3544108807016e) (w 0x3040228001131a 0x2be4004888c816f 0xfd4254844f14da 0x19ac56785eb135e)))))) (q (q (q (q (q (w 0xf142e380cb12ca 0x2ee10e8b768013 0x202c39181d50e01 0x224c20d89ae81ab) (w 0x244c640db8b8e 0x202a074c0450002 0x34423e84850b46 0x344460c84d711ee)) (q (w 0x383c54c863b055a 0x4068c12f0d0a 0x263406080b701d2 0x34c423a40eb8002) (w 0x12e454a847d10b2 0x3d631d8805096e 0x202c072813501a9 0x2a6405682ad0c76))) (q (q (w 0x18ec40080f5078a 0x2dc0748001025e 0x44c680eb0032 0x24059810c8033) (w 0x184a004c06b1b3a 0x19e41ec82a10d2a 0x244b986611806 0x30400c80011ba6)) (q (w 0x32141ea4009808a 0x2b3c4d740198cf2 0x11f46fa40b38b8e 0x30603f80b78166) (w 0x2b409786850992 0x204200dc01b078a 0x6c3cf80d101c6 0x400e84c910be)))) (q (q (q (w 0x99a00dc009008a 0xe3421a85b1171e 0x232c3678e1b0a42 0x6c4c6401d8992) (w 0x304056401b8002 0x243a060c4c9078a 0x1bd407387c3188a 0x1624055817f16a6)) (q (w 0x13241ad80c10f92 0x1efc3e387cd02fe 0x12c405940ab80d6 0x32c29040d180d6) (w 0x329c10984a910fe 0x32e2e3864f1216 0x11400480d10035 0x298413340d18002))) (q (q (w 0x1fec3ab802d09e2 0x2b41a8836d163a 0x1324086879f078a 0x344055806b02fe) (w 0x24022801b0002 0x2426480b6805b 0x2b2055c001008a 0x2ac03f820300b6)) (q (w 0x117402285c70c9e 0x2de02280d68157 0x2aa068c9670165 0x2ae0168009016e) (w 0x1fec14b80db13c5 0x2ac000804501ae 0x2b62055c02d0012 0x147c3e140b78f3e))))) (q (q (q (q (w 0x1e7c00e80ed0032 0x6c05b88cb066e 0x2ac0228009005a 0x2ae1f487fa803b) (w 0x6407781630e35 0x232c1f483370f7e 0x6c00e80ab0992 0x260228009005a)) (q (w 0x36f43e683c5010d 0x43e385e1015a 0x25141f040198012 0x762f589648037) (w 0x2ec5ae402d928a 0x24c40040879bda 0xf1405685e10b8e 0x4ac1474093818e))) (q (q (w 0x19fc5628c410582 0x2ae1f28cc5015a 0x15619b805519c5 0x171c0568a4d0155) (w 0x14bc02440ab998a 0x6c68e40498726 0x12465e805909e2 0x23244b68cb10f5a)) (q (w 0x117433d853f066e 0x2ac10f8bcf04fa 0x11400480190126 0x10aa00dc1c30002) (w 0x6c1e54049858e 0x2400c809302fe 0x171c06f401b8002 0x6e02280010036)))) (q (q (q (w 0xcdc1ea838d0629 0x19fc049801b00a6 0x40048019010e 0x17c02a81c28033) (w 0x23c0008009010e 0xfa4416401b8032 0x6400080090036 0x28ec3844009808a)) (q (w 0x1eec53d87d30176 0x284c05f80090002 0x66000800914f6 0x643e880010181) (w 0xf2a00dc0450012 0x193c00d80d100b6 0x114000817f0b8e 0x2e8c3ec401b8032))) (q (q (w 0x243ea87d10036 0x2402283e91476 0x62004c0190002 0x2600580090f3e) (w 0x662e3864d07c1 0x17ec11f8c130159 0x12cc150887f0b1e 0xf944498bdf083e)) (q (w 0x242cb817f0b8e 0x171c25688928037 0x6c0048597008b 0x241c14a82d68037) (w 0x24ea02acd511402 0xa601485451462 0x15411984191255 0x1e546a88a011546))))))) (q (q (q (q (q (q (w 0x107c57940558b2e 0x16bc02a8bf70cca 0x196a02ac01b0012 0xa8415584cb02d2) (w 0x165c6a88a0103c6 0x304402a80090036 0xe8a00dc00900aa 0x14ac28c405585f6)) (q (w 0x8943058d2900b7 0x251c1ea83d706ee 0x120c12b85cf0d8e 0x1f24692872508fe) (w 0x245e98e370fee 0x1b5c12f405f9722 0x1bc41fa40878d42 0x2427786530b3a))) (q (q (w 0xcfc04385e88127 0xa241ec82410686 0x20340a28481055a 0x1f0c3bd88090fe2) (w 0x2ccc1bb4087963a 0x17342c1894709ce 0xfd402f887b06a6 0x15945e98e370f92)) (q (w 0x17e004834b0636 0x1a6406784bb00b5 0xd0c19f83d70722 0x1dcc51c871b1832) (w 0x123415687f30f7e 0x16e0bf84850916 0x2e4402d805f025d 0x2b4043800917a6)))) (q (q (q (w 0x1594322817f078a 0x13e427780930036 0x2f4c02a800909fa 0x173460e405b8012) (w 0x2cac23282ad0512 0x21543f8880d163a 0x17e0bf83c5015a 0x17c02acbd300a9)) (q (w 0x6e004801b00b6 0x1efa02dc2b707b1 0xccc02d405f95f6 0x2400d802680b7) (w 0x245e981a28037 0x25f42ad83e4810f 0x383a049c0090036 0x2f4c3e3863f012a))) (q (q (w 0x2ae5d18d96812b 0x2de5e98e0f0456 0x25405b88630e11 0x24e04980090036) (w 0x2f4c04985f11001 0x22049c0090036 0x24e0498095804e 0x2f4c097863f004d)) (q (w 0x24c00d880b0012 0x245e989b48127 0x4ba00dc0930036 0x6c013409395d2) (w 0x10d4595401b8012 0x224c23e8854816f 0x2caa060c0090b2e 0x1a422d40c78efe))))) (q (q (q (q (w 0x141c59585cd086a 0x6c42a834b08fa 0x30400480c70012 0x26e05b809a80d3) (w 0x30a05bc6870011 0x4bc03480ab00d2 0x1a4043800917a6 0x7c2034c01b016e)) (q (w 0x2444030809b17e6 0x171c11882a10dfe 0x165c3d18bdf008a 0x1a400d8009078a) (w 0x1b64222882680c3 0xd0c34c85e91656 0xa241ec8241067e 0xab42b2877b0c8a))) (q (q (w 0x1c7c1e280ad1012 0xf1405684fd163a 0x24030880d02fe 0x2f4c17580690f86) (w 0x2434380690012 0x15400440618036 0x12e40f5406980c2 0x12aa043c5530c22)) (q (w 0xee4127409b8c82 0x15c09740ab833e 0x2de1dc88cf139e 0x3061dc85450d9d) (w 0x2ae27a80ab016e 0x83c282827703b9 0x1a0205bc3b90b5e 0x19745dc8a9d0232)))) (q (q (q (w 0xee40c985450776 0x46a063c0110187 0x31c1d140cf8772 0x332061c3b90186) (w 0x36ca055c6410156 0xce02f84870066 0x10a401c842d02a5 0x152c23285330a62)) (q (w 0x2b46a385370066 0xbec01b87330776 0x2ac13a87c50f9a 0xce061850f02fe) (w 0xcc3208a43025d 0xa341b883268067 0x30c01980c08073 0x17e1088c428067))) (q (q (w 0x30a04dc09b0065 0xce04d80330d0e 0x232c01983b90745 0xce1dc80c30066) (w 0x234097879f111d 0x4632080110066 0xe8a04dc4ef05f9 0x11a2008c3b90022)) (q (w 0x4401983b90776 0xce2c78cf08023 0x1bfc056896f1019 0x23cc35b87430102) (w 0x1534019823f03d2 0x278c293847d171a 0x100c028843b1692 0x1efa019c011145a)))))) (q (q (q (q (q (w 0x350464f4051891e 0xeec01987a31ae6 0x2ae06e87be8067 0x20840b680850e49) (w 0xee4147809d0806 0x1f22042c0110cfe 0xac0088085013a 0xaa042c4630057)) (q (w 0xae1dd80850172 0x1efc33f867b0509 0x2160bf85e31472 0x2762a98d4112a9) (w 0x19ec2e38d7307ca 0x1efc1728cdd0cfe 0x2b42f187ab0066 0xeec01583b90022))) (q (q (w 0x37e401a8cdc8173 0xcc008802b0172 0x5b451587248057 0x20343da87c91042) (w 0x1774015867f0772 0xa3a05cc011015a 0x2743d140c18772 0x19fc33d85c71ae6)) (q (w 0x4405c80c105ca 0x92c5628bc0813b 0x2743e1849d168a 0xac00880b90182) (w 0x17740a7880c813b 0x4404e8075015a 0x1d61dd802b0066 0x1fc204ec011145a)))) (q (q (q (w 0xac00880b981ba 0x3743d540c180ea 0x30e03a80110772 0x37e404281d71241) (w 0x4406080c305ca 0x2ac04e80750066 0x2e2042c0750022 0xac03a8085033e)) (q (w 0x2dd2015c0110066 0x20342018b2b130e 0x441dd80ad0bba 0x4451680810056) (w 0x46005802b069e 0x26d2015c4c50f99 0xa940d340338772 0x4401940758552))) (q (q (w 0x1d603a86be8067 0x1a042c01105fd 0x210c070400783ca 0xee40088a1a813b) (w 0x4bc01388788157 0xeec41a83b90156 0x125c46c40ab8022 0x30a41f48ba88173)) (q (w 0x1edc36784c90172 0x3b4008817f0772 0x30e5c8854c8183 0x15bc1468243000d) (w 0x1cc04e8dba818f 0x13c406180c700de 0x300c504891b0b12 0x3046e98d2f0a9e))))) (q (q (q (q (w 0x197c33c80f101e6 0x2b441a80ab0cc2 0x1be1dc80110776 0x1ce6938ba318a1) (w 0xdc43fa87f300e9 0x1fc03e807916b6 0x5fc0398039064e 0x2b432f83e90cf2)) (q (w 0xb8c0034073906a 0xc9c2b7807d00f2 0x257c41e80078072 0x197c33c880b101a) (w 0x246c2c4800680eb 0x1cc6e98d2f1806 0x2b41dc806f00ea 0x19e400883bb106a))) (q (q (w 0x2ac3308bd30cbe 0x1c4658d68800f 0x2c1dc80ab0cbe 0x1be1a78878800f) (w 0x137409780bb1989 0x1c00883bb015a 0x1ecc2f089b480e7 0x1bc0674075815a)) (q (w 0x2b43d985e11196 0x1c1dd807300ea 0x30a2037c3b90022 0x1b3c2648ba90172) (w 0x440bf83b90f6e 0xf7434a407381da 0x171c03f866b018e 0x367448d80f301e2)))) (q (q (q (w 0x1cc6e98d691806 0x19e433d80110772 0x1ce05d865f0cc2 0x367448d807f0071) (w 0x198433c867b1ad2 0x35044b48c408073 0x1e8c06582d10596 0xee401c80758b8e)) (q (w 0x2b4039865f0022 0x2ec003806f0776 0x17840424007800e 0x443e383bb015a) (w 0x1be00383b90f4a 0x1ce1dc80110125 0x68203ec79d1951 0x1dac3e28715067a))) (q (q (w 0x286442640938f9a 0x24c04ec56f0aa6 0x19ec3e1807d0f82 0x1f1c056820517a6) (w 0x1f45d187be80fb 0x1f242c487c315d2 0xeec0378bd30f9a 0x1c3e383b90f4a)) (q (w 0x180a049c00b0022 0x1bd462b82a1001e 0x81403e8587193a 0x2ba43e383bb015a) (w 0x1f0c1dc87a50022 0x1bc5e987cd0cf6 0x1e8a03ec093000e 0x213205cc55b0776)))))))) (q (q (q (q (q (w 0x336c10540c398f6 0x8fc15080c30f82 0x8146a3828d0516 0x3bc38a83bb015a) (w 0x1e9400887c702fe 0x1bc33d87c30772 0x1c03e87bf0126 0x91c00182e88187)) (q (w 0x1a5c35786b5064e 0xa3412c83310676 0x8146a38c6b064a 0x30c05c83bb015a) (w 0x1f140bf807d0f7e 0x4457487c70ed6 0x1f3433d83b90f4a 0x24c003806f17a6))) (q (q (w 0x13dc2f340038016 0x1e1dc87a50006 0x814515892f0e29 0x2ba400183bb015a) (w 0x2f4c3e683b90f4a 0x36f403980070f8e 0x75438a40078022 0x8146358825127a)) (q (w 0x1c3df83bb015a 0x36f40398bd30f9a 0xee43e38ae90f4a 0x1c22003c0030022) (w 0x214465406f869a 0x2822019c3b90066 0xc1dc80c109ee 0x1f63cf800280e7)))) (q (q (q (w 0xc51580bd1ac1 0x16241dc8d690cf2 0x34bc0088dd31806 0x2b2049c0ab00fa) (w 0x441dc83bb0072 0x24c330865f00e6 0x1e00380ab00fa 0x37e201cc49d01ed)) (q (w 0x440198073998a 0xce00180070072 0x21201cc0bb000d 0x1ce01c801100e6) (w 0x1eb43d585df00dd 0xee403987b30f4a 0xe401980030022 0x1c00880b88067))) (q (q (w 0x35044b48c2c8023 0x171c12583e500ce 0xee401c807d1ad2 0xcc5e980070006) (w 0x22d41f440038022 0x353a003c3bd0006 0x1e0018007077a 0x13740a68641016d)) (q (w 0x17543af40118006 0x171c2b140338006 0x35cc6a0866a8073 0x4742e380390ab6) (w 0x4bc00180330496 0x1a341de80070022 0xe2003c0030772 0x8ac45140118496))))) (q (q (q (q (w 0x22d432080070eaa 0x183201cc003077a 0x442a98d4108da 0x1d52008c6411ae6) (w 0xc3af806f9746 0x1d2039c0030eb2 0x353403984730776 0xc1de80d90772)) (q (w 0xee434680070072 0x13e404d40078006 0x13743cf84728073 0xc3af875d0bb2) (w 0x2b3c53c8b7680e7 0x233426240758b8e 0x108445a87630102 0x7b40f3407d8006))) (q (q (w 0x24e12480ac810b 0x2b204dc27d1081 0x9f41e540ab8582 0x2e613e8834816f) (w 0x2ee205ec8450159 0x2fac05640c184fa 0x31e14980ac8187 0x32a2065c27d0f45)) (q (w 0x9f445f40cd84fa 0x35613e890c819f 0x28206bc27d02a1 0x9f423440a184fa) (w 0x36e65980ac81b3 0x1a024c0490159 0x1d403940078016 0x1f40034073800e)))) (q (q (q (w 0x108445a82e50022 0x1e001874f00e6 0xef40018d170956 0x1a008c3bd0066) (w 0x1a34008834f077a 0x199a001c3b90006 0x1ddc3af40078bb2 0x2aac3ae876309ba)) (q (w 0x4618d80030012 0x1d440248787014d 0x23d417d40338b8e 0x22d42ad80cb0066) (w 0x4400180090ec6 0x164061812a8067 0x1645fe82128093 0x1d443ac8b030f0e))) (q (q (w 0xcc053801d0b8e 0x243a887630022 0x33470440118006 0x137405f401d8ab6) (w 0x13740e440338006 0x4400e80a30022 0x137400182dc803b 0x1a444544059905a)) (q (w 0x1f1c3e48007006e 0xcdc26e80030f86 0x4426e827300b2 0x20b403b801d105a) (w 0x37ca003c4dd003a 0x1e00880070ab6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,1581242),(2,1080977172481302582),(3,9150621011632018317367),(4,136352328269855),(5,33),(6,123155973906577),(7,114907086069792),(8,9150621011632018669623),(9,1121523314097201198),(10,16711786610),(11,8855364996967569473590),(12,132502493732978),(13,4543799555341866698371755464196127),(15,8255332367),(16,8523260540600892268577),(17,614085966415816501892018495552),(18,131953945624688),(19,2039922),(20,136905372786802),(21,9150422797168220258359),(22,132505178595442),(23,136903090692231),(24,981886981402181742),(25,8855473085557649178679),(26,1085494518420717682),(27,102265118482547),(28,136904701501582),(29,74962255793730082587402272),(30,1085462079471861790),(31,2454451369739991136316931099082784),(32,1035941176207597622),(33,41210936123061255501018888722165530654),(34,136905372795025),(35,8265006098278043353120),(36,40046198382487714330751967698302124062),(37,90069032106221259437998118),(38,60476293931022),(39,127007485796494),(40,1080977172749738042),(41,1080990366620835894),(42,1121498574011392110),(43,112712425103475),(45,508942495712092192),(46,864758206583922735),(47,1040430481513177223),(48,4543769840549462106154272377012255),(49,67077793439799),(50,113809185431598),(51,1117025213839908978),(52,4543769840549461799909497715818527),(53,13893034107),(54,112711351361651),(55,7600770189238376595486),(56,15100739608),(61,10671218767),(64,15503990991),(65,123707675877521),(66,9150666051473898553478),(67,75264008079175526785114162),(68,1117025210283131000),(69,105563720712225),(70,1040451924338155552),(71,16175030479),(72,74962293074597625404702752),(73,11611234350),(74,105565599449119),(76,1085492316041617522),(77,6309498121124226056239),(78,62567556400228851063250982),(79,1085482420772519966),(80,4685796223563058766862973427138607),(81,14630740083),(82,1008921229321158688),(83,1085434035012296736),(84,12214255649),(85,132503030800430),(87,74962293133141122025971826),(88,569520125518096682053777932321),(89,136355616964816),(90,15100747891),(91,864793395251626031),(92,131956831281199),(93,16174932154),(94,113813211979822),(96,8523413684433464639535),(98,74962292984455805547241504),(99,8707800065326412341294),(100,9150670554526857511068),(101,132506319274031),(103,66196326413695068146655279),(104,614091105752691598391015243890),(105,123709286490257),(106,8523413692131724148783),(107,1085481872291659823),(108,1040445325590806575),(109,132506654679086),(141,8043618185731533291574),(143,67078129066031),(151,8188248174),(153,117269494144196338226946082),(166,136347428249630),(177,14698561689),(179,14351814606019314769930),(181,123707273224246),(183,4353724365610353418265),(192,8486511185786645037089),(194,6862891440529069260833),(195,120410080534685),(201,15503253618),(205,1080969474289303585),(207,127008694288498),(234,15100747921),(241,1085494517749325969),(249,131952066846832),(260,1080969474356404288),(261,37178048031371698632917006),(266,15503376498),(267,8855473088856184504367),(273,72542633438249964670287902),(285,74962256289190367457714223),(290,12281446446),(293,16174653495),(294,100059182383134),(296,292766414593589277),(302,129746734546976),(308,37178933583186820344504342),(312,127004264521842),(313,64878904459323),(317,71333006696401531641987104),(321,337599989024353938238641815247747604021279),(328,114905475309600),(334,134698295541816),(335,1080990362594361391),(337,1080951331609247855),(341,9187564043223227007144),(354,123708950970513),(365,8486430120990936580143),(367,549504031027224607),(374,1116959785179602974),(379,134152633868434),(381,67077927714871),(383,126452025376823),(391,1482931),(399,6715263423305535111200),(432,72541378996580568948670494),(448,569514684466311547505743290383),(461,1008911880251703329),(465,12214755382),(489,16644677747),(490,35738154893344),(492,35737886392352),(496,16174940329),(498,132506319536334),(500,14698537074),(510,72543814182980978945556527),(514,1080977170468036632),(528,127004197142558),(535,8855446067259896234016),(537,1035941172181123119),(561,132506654990451),(562,495439944778072078),(597,136901680873582),(607,14295916658),(612,14698569842),(622,15436013623),(645,16711778457),(657,124259512475818),(660,8523418195731351330930),(666,1080987063321100335),(668,4501537039220809932831),(671,1116998272919207993),(674,15504007282),(676,6510313504),(678,6510215200),(684,1117027411990839411),(685,15436898419),(686,842271545871089778),(687,8744265651027836411951),(711,14027432106),(714,132506251944081),(726,86869539741726),(727,16712114290),(744,8855121781696299016225),(756,19940712121438404135620792215157440546),(757,16443416690),(766,66528373276728),(778,1035941176476033082),(803,14295646322),(804,16712040562),(807,15839436914),(814,15168348274),(824,124259109585010),(827,14698143883),(837,67078128984111),(840,8265006138415385100321),(863,463901001410535466),(871,1017933924792713330),(873,1080944184179867760),(879,16174768301),(880,136904701296754),(881,4353724365611158724633),(883,508942495175229478),(888,1999053),(889,67706930267882242980970543),(900,64878568759355),(908,1040440376916238450),(933,70126220681052069856403487),(958,16175087789),(961,98968060395688),(962,136905036890226),(967,16712081633),(968,124256962101362),(975,1843419),(1005,124257364779122),(1044,1080969473349263407),(1046,131956832059503),(1048,74960116142554318387806238),(1052,292764765259038737),(1062,1671321),(1063,1121528814205984976),(1065,1080977168454828079),(1069,136354877857907),(1084,136354878374007),(1087,8265082710607321956496),(1088,12147990642),(1097,16175136976),(1100,66528037625912),(1102,119856365101171),(1106,549504033108009025),(1109,124807254859944),(1114,837756400364838942),(1117,7084369466306188484638),(1124,9150593972441799458873),(1125,120408737988662),(1126,1080977170870689822),(1135,549502384041549871),(1142,131952066560054),(1146,1035941174596984862),(1149,927847083804196911),(1153,837769594504372278),(1154,16711041085),(1157,16174882992),(1168,16175079584),(1171,124257364500594),(1172,4353683833213707083801),(1180,1116976274834137143),(1185,67707557569739948162424879),(1191,544971292731113504),(1193,16175087786),(1195,60148413452881787332517935),(1197,1933429),(1200,34760712756848120325087279),(1202,1999089),(1214,16712081522),(1217,1933493),(1218,11031603344631304355874),(1222,1117019163639890030),(1226,4169256924873861890073),(1233,67078129066087),(1234,1121528809910419486),(1235,1116998270905163831),(1246,120410818969754),(1256,6863008515431039090742),(1258,16711950540),(1264,14698520730),(1265,120410483581126),(1268,1080979917300957243),(1272,53331615809553),(1273,112712492212339),(1274,4169256927072885145629),(1275,932345736099323951),(1277,549504033309073455),(1282,15101165721),(1287,127007687565462),(1289,981890284366291008),(1291,15168397517),(1292,15168299213),(1296,614076294640216592247314186270),(1303,837755850273480814),(1311,132506319544525),(1324,16712040629),(1326,770176012641493006),(1327,8043645193034236928064),(1354,544988886595018784),(1358,1851565),(1365,9150449851754554531870),(1370,9150449853955188408377),(1374,74962256289213461899509816),(1376,136905037021384),(1378,1974453),(1383,1974473),(1410,8855148803290908991518),(1413,127008761258150),(1414,14698520763),(1420,5030513005692654323699894425223198),(1423,5030631850959625915620378968064030),(1428,132505379938449),(1429,2040012),(1440,1085462078800461854),(1443,15168282794),(1448,105561304514670),(1456,105563787100214),(1457,927828394320977935),(1466,114363102503110),(1467,1974476),(1486,1080990367291924544),(1489,62128917176352),(1502,7600923336362504347663),(1506,810742502202261534),(1508,864790096045736000),(1513,16711630971),(1519,16175136944),(1536,436884901741330463),(1537,119859250684024),(1543,16376537276),(1548,508942495779250208),(1549,8855364996965891448886),(1552,4169432588351288246319),(1564,9150296712868308394014),(1568,124806650757288),(1575,927840490828922958),(1585,9150620988537844391975),(1589,355810761995763743),(1594,13893214378),(1595,132505044361386),(1601,132506654736553),(1605,508942495779258400),(1615,1974460),(1634,126457662529583),(1638,7600923311625707454496),(1639,124259042713800),(1641,16174653597),(1643,4464621008333423632416),(1646,131955220668463),(1649,9150512907648506642489),(1650,132506654679185),(1672,508942496047685664),(1681,1117019162029252638),(1683,8855473083357954695207),(1687,1080983769819603056),(1689,864793391291850816),(1690,98967926169768),(1692,1121528813870391501),(1693,126456051982451),(1704,1121528813870252205),(1716,981886985562972214),(1741,124258371461259),(1749,35667111960142563678347289),(1761,132506251927705),(1782,1117024664419237999),(1793,1121523314701451409),(1796,1302574),(1797,1531950),(1799,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1eea00ece090021 0xc18d8ab51832 0x1663e4801d0016 0xc09783e91425) (w 0x1c26e8003173a 0x1d605c82fe80e7 0x1d466b83e91a5d 0x2c00e8073000e)) (q (w 0x61c128874480eb 0xab40978c030876 0x37b400e800b1042 0x137402c807300ea) (w 0x33343ec40598022 0x72039c0030faa 0x154c4ab40759832 0x27a4367810b09d6))) (q (q (w 0x1b4c69787c90636 0x206441684dd03e6 0x4403a8d2f0cee 0x1c039823b066e) (w 0x2c18d801d00b2 0x20845d187fa8023 0x16400888110016 0x161c00788928023)) (q (w 0x1f5c10285e10ade 0x34459480b2801f 0x1f7400787d480b3 0x32c2a984dd0006) (w 0x162007c011003a 0x4202cc5c70c9e 0xc2007c00f014e 0x1646014031811e)))) (q (q (q (w 0x20742f080310d16 0x7400384dd001e 0x1d7a003c00b0022 0x1d443ae80a700c6) (w 0x460018009001f 0x17ac0698b051915 0xe341c986690e56 0x32200ec75f07aa)) (q (w 0x4445a801d0092 0x1d443a7800709ba 0xc6c00180091556 0x26406440118016) (w 0x22d400e80cb00ce 0x1d443a78007001e 0x24008831b1556 0x2482007c00b0006))) (q (q (w 0x38240074011837a 0x165424e80d68063 0xc417f80b9198a 0x12600780070006) (w 0x18e001879f1425 0x253c156879f1a5d 0x1c024803100c6 0x4600880c88063)) (q (w 0x3c00380030062 0xdc5028184801f 0x3a018c0570cbe 0x37b417f400f8016) (w 0x1e7c6014037801e 0x440078007006e 0x24003800f0ec6 0x2f4c01940078006))))) (q (q (q (q (w 0x2864595400f800e 0x1a019c55b0023 0x20b201bc4dd0956 0x12600380338066) (w 0x15e003890507a9 0x15c19a850b0e45 0x142c3924063800e 0x18c2ec8057066a)) (q (w 0x1c01b8049002a 0x268c0cd400f801e 0x2f4c001800f0302 0xa7c70484dd000e) (w 0x3e26e800717a6 0x560038033006d 0x542d786f113a9 0x1802007c00f000e))) (q (q (w 0x17242498431018e 0xce05d800e802b 0x1a200ac01516ed 0xc3dd874f0c2a) (w 0xe343198c0e806f 0x242c1ba80ab1a6a 0x171c4a98ac1047e 0x2f4c01b82e5147e)) (q (w 0x3c2ad8033000e 0x2f4c26e80030162 0x156c1f28033000e 0x25f47048033001e) (w 0xcc2198007001e 0x1e3c0038bd309ba 0x1d3a003c007001e 0x3e00180011c12)))) (q (q (q (w 0x197c70480430eb1 0x40a6831b001e 0x1caa007c003000e 0x88c1c683930106) (w 0x22ec3a787511062 0xc000831b0ec6 0x2c0078e09000e 0x92c06d803c801f)) (q (w 0x3c00180070002 0x22d408f400f9c12 0x1f22019c14d0ebe 0x3c3e687bb19ae) (w 0x47c3ec40378006 0x3c0a6865f0006 0xdc00180070002 0xf644b082fa807b))) (q (q (w 0xdc00783370cbe 0x27ec4104043807a 0x40a6803d0086 0x197c0078003000e) (w 0x8240974037806e 0x3c019814d1a66 0xf600180070002 0x1f2434885dd145d)) (q (w 0xc0038001029a 0x14d2021c037001e 0x53402182730042 0x1c000800f0066) (w 0xaa010c0370006 0xae00787c90bba 0x63c05a82c50ba1 0xac13985dd19ba)))))) (q (q (q (q (q (w 0x3c0a680210062 0xdc00180070002 0x2b145e44021807a 0xc612583e10057) (w 0x1c0008d3305d9 0x118c47d40338006 0x1c010800f0066 0x9cc06240338006)) (q (w 0xc0038001029a 0x1fea01bc0330042 0x178c01980a708c6 0x1c0078021006e) (w 0x8604b80ce801f 0x1082007c00b001d 0x1c00180011c12 0x9c40504033801e))) (q (q (w 0xcc2a28193042a 0x1c00180010842 0x1f42000c00f0636 0x40018ba30022) (w 0x45e98086801f 0xc3dd82e50c82 0x2cac05e842e8067 0x190438485db0fa2)) (q (w 0x3c01987d30fb2 0x405b87bb0fb2 0x1012007c31b0006 0x14427e82e50dc6) (w 0xc00880690067 0x233201bc6410002 0xdc3a782730022 0xde000800f0c82)))) (q (q (q (w 0xf632084ab0001 0x10e59585cd1305 0x114c13d40498002 0x173c04985bf1656) (w 0x13f420240518002 0x4c201803280af 0xce3208001000e 0x14463a833500ad)) (q (w 0xcc62080931656 0x2dc000803d0092 0xdc007831b0006 0x100c46682728067) (w 0x2292009c6410026 0x24c5958c75119a 0x190402180131882 0x3c01b80330e9e))) (q (q (w 0x400380b717a6 0x2007c31b0006 0x1f54371871f09fa 0x19043e182e50006) (w 0xaaa007c00f0eb2 0x92c2e380db14b2 0xc6c00180b7001e 0x1b4a007c0070002)) (q (w 0x177466e82a30042 0x3c7048677007a 0x382400888528027 0x4007864117a6) (w 0x10bc0068a5e8043 0x1c52006c0030a92 0x43e4899509fa 0xb944ad860c8067))))) (q (q (q (q (w 0x2f4c59585cd0066 0x38242a980010c82 0x3c0098021001a 0x19045e9800307fa) (w 0x36000800f1c12 0x11f427e854d0de5 0x342cb8893008a 0xc6c001800f1c12)) (q (w 0x13d400580070002 0x170c2f4400d8002 0x1c3708000801f 0x2da000c00d0636) (w 0x157c3c240078006 0x352006cd11071a 0x343aa40138a52 0x863a887590ebe))) (q (q (w 0x240008e0f0e99 0xde70480338006 0x1d340298d3b0a71 0x400187a70f5e) (w 0x3824707803717a6 0xc7a01ec037004e 0x41d1404380ca 0xe2024ce0f008b)) (q (w 0xf43d787b50086 0xf67078001006e 0x401e8e0f0151 0x10e27a8008807b) (w 0x4126803d0006 0x274200ac0151c1e 0xfa46b4403d8002 0x443c803d16a2)))) (q (q (q (w 0xf600a80b90006 0x1d7c3a88d2313f5 0x541e380030012 0x1d7201ec03d00d6) (w 0x43a68d2313ee 0x1460018009002a 0x43d985e11319 0x23c6b44053802a)) (q (w 0xf1c01e80530002 0x118c210403d80a2 0x1ac2d689fb0ebe 0x1d4400080150e9a) (w 0xc004803d0ec6 0x283c08382f680a3 0x4c25f85eb0c8e 0xf400a8013808a))) (q (q (w 0xf602883c700a2 0xf2003c0070029 0xf4013855b0022 0x31d4701809a8023) (w 0x14659580390862 0x5401e8007005e 0xc5b040078022 0x4c003402f8002)) (q (w 0x1c1e380150022 0x5ac4fa8730800f 0x1e9c3d287b50023 0x1a2009c0010006) (w 0xc3d3874d000a 0x383c00ac0070002 0x14465801a807b 0x400187a70e9a))))))) (q (q (q (q (q (q (w 0xf47078005800e 0x14e0038072807b 0x1843af806f0eb1 0x1c01e8cdd00a6) (w 0x1d4200ac0150006 0x15e00a8003012a 0x12143b185891841 0x1d743af80070eaa)) (q (w 0x1d6421082ad0042 0x1402b80610ebe 0xc01e8cdd002a 0x9143d34005800e) (w 0x1200ac0010006 0xf1c02240219c12 0x1ee2022c005007b 0x1c0008c1b152a))) (q (q (w 0xbe002802f078e 0x1eaa02bc3c70009 0x1140038001001a 0x15c017802100a6) (w 0x16002800111da 0x400280570f5d 0x3600088ca800b 0x400180430e99)) (q (w 0x867048e0f000a 0x4e01080130009 0x1d443af88b513f5 0x84001800910b6) (w 0xd82017c00509ea 0xab400e8c3903aa 0x1d443aa875f0b12 0x243b1875d0e9e)))) (q (q (q (w 0x8400380050006 0x1c41684ab005e 0xc0048d22803b 0x8427a80048043) (w 0x4e00983c7003a 0x383c0038001002d 0x232a00bc03717a6 0x1ed44fd8d691206)) (q (w 0x5c00080030f4e 0xbe45a8420803b 0xf1c0018009025e 0x74003801719ba) (w 0x5c66e84ab0026 0x18e42104017800e 0x5c0098763003b 0x1e92009c0030012))) (q (q (w 0x400187a70022 0x1401b8013078e 0x13d4000801311da 0x262002c00b000a) (w 0x4bc45a80cb0032 0x1447a80211c1e 0x2400380010e9a 0xa440f140118006)) (q (w 0x18e44408cd3178a 0x24843ac87630027 0x1d5401985e3025e 0x14008802f000e) (w 0x4ba00bc0030012 0x1c3aa85e30026 0xcc3b18005005e 0x5c0e787590022))))) (q (q (q (q (w 0x1d62008c0030012 0x1c376875513e2 0x20e2009c0030012 0xcc0098dc31872) (w 0x443768751000a 0x1d52008c0030012 0x1c001800900ba 0x4406480048027)) (q (w 0x7400940118006 0xc004802f0ec6 0x2600580330022 0x18400d80691195) (w 0x4600380010006 0x4e00380010081 0x5600a80111c1e 0x5600a84f50011))) (q (q (w 0x5e001800705b5 0x5c00cc63f12f9 0x443eb8bd3000a 0x240038015198a) (w 0x24002878f0006 0x1c47a84aa8023 0x1d7400c80110012 0x4600280090022)) (q (w 0xa845958a5d0b1d 0x23ec2cb889317be 0x2ef400280070006 0x440248003000e) (w 0x18402a40158012 0x224a001c0070006 0x165c00185e3014a 0x440038049000a)))) (q (q (q (w 0x1401480150012 0x2752001c0110012 0x1400880091a72 0x27c6a840038006) (w 0x240088005134a 0xf4001c00b0006 0x46000811a8013 0x3600880090019)) (q (w 0xc1e388790026 0x1eac03d80028023 0x60068001000e 0x1c00080af0069) (w 0xf1c00280110012 0x25f400240018006 0xda4000c0010012 0x161db80008007))) (q (q (w 0x2003c3a10001 0x1574000400984a6 0x460a38000801b 0x2009c38b0001) (w 0x382c0004015877e 0x661e18000802f 0x200dc3890001 0xe14000401d86fe)) (q (w 0xa658680008043 0x2001c0030095 0x366c000402f8fb6 0xde45580008067) (w 0x201ec9270001 0x27cc00040418dbe 0x601280008087 0x34ec051829f002d)))))) (q (q (q (q (q (w 0x26f42ac8668804b 0x34ec14f4045803a 0x1140124049802e 0x11669d8216804b) (w 0x1b9c14486bf0701 0x47c141404b855a 0x24a4426871680a7 0x15600b87a7040a)) (q (w 0x1f5c02a884d0a7d 0x1140368d3b0ea2 0x15e0128017000a 0x1fea02eccd7002d) (w 0x148c02e8c6318d6 0x28c00b82ad0ab6 0x15c0128005008a 0x15c58c83a3002e))) (q (q (w 0x1c9202bc017000a 0x1863ec816f109a 0x15c3af87b51a4e 0x5c69d804500da) (w 0x960058025000a 0xe12d89850005 0x28c4f08b2b0049 0xcb419040258092)) (q (w 0x59c192404585c2 0x1dcc022894f0266 0x1fc5de8ce30fe6 0x74335405780f2) (w 0x156c01289530b8e 0x1260248ac5004b 0xc3c4c185b50025 0x1240518527000e)))) (q (q (q (w 0x6c4a94013804a 0x5c14f855b004b 0x148a024c0131a76 0x6e2ad80a30036) (w 0xcb41cc800f0b75 0x3444156823f00ba 0x1f5c39f804b1832 0x269a007c0171032)) (q (w 0xab402a804b909a 0x8141458b2b00c2 0x285c00f804d001e 0x4433d8d3b002e) (w 0x28c01280050036 0x3e2ad80130092 0x16c37380031a21 0x29c5a04003855a))) (q (q (w 0xc3af877d0023 0x4e3ad8747008a 0x1d42001c32d0005 0x178410280050026) (w 0x156c00b800f0eba 0x253a007c3a31a76 0x1f443fd80570502 0x42009c07f0c82)) (q (w 0x4600287510496 0x5c0028751163e 0xcd4285870a8037 0x28c00d80291832) (w 0x1d44008875f11be 0x242008c017000a 0x5c002864105be 0x7e64180888037))))) (q (q (q (q (w 0x29c00f82a104b9 0xaa00fc5c70496 0xc2012c0051906 0x16fc214846508fa) (w 0x941508289047e 0x6c33d801f0fa2 0x440078005002e 0x313a00dc5c70496)) (q (w 0x2d8c64f800719ca 0x3c00b801b00fe 0x163a003c24b0022 0x327c20f83f5003a) (w 0x1c42786650c62 0x5a003c00f0b8e 0xa74337401b90a6 0x17344f0806d0042))) (q (q (w 0x30640518725109a 0x7e320801701de 0x8619186070bf9 0x5c01d8641003e) (w 0x24e4021884c803f 0x1c320801b003e 0xf4c426401b8022 0x7e00280ef0e2e)) (q (w 0x7fc2c385ed0e95 0x96320832504d2 0x944d381d5008d 0x1f743ec80171052) (w 0x19040104025800a 0x8fc036804b05f6 0xbec00f80250512 0x1f4400b8cdd0022)))) (q (q (q (w 0x1400d87dd000e 0x440028013001e 0x10c5954013802e 0x5c0038cdd05f6) (w 0xa444e40078026 0x5c01c8b2b00a2 0x26a009c007001e 0x227463a8b75092a)) (q (w 0x1f54027884d011a 0x4c00280170046 0x1c00784030102 0x23244a183d88037) (w 0x7e20189e3011a 0x190400f80a300a5 0x5c23180810036 0x1c008800f000a))) (q (q (w 0x1e00a83a30026 0x1a007c43f0065 0x9c003c0190016 0x15141ff80c08023) (w 0x442009c007002e 0x6e2a28215007a 0x6c00fcc191579 0x4429f80070002)) (q (w 0x7a010c0170736 0x14fc00b80210326 0x1c000839b0022 0x16fc594887e803f) (w 0x17ac00e83e1159e 0x1044b2866b1882 0x171c02c83e5158a 0x64c00d4021800e)))))))) (q (q (q (q (w 0x4400f80070042 0x1c3cf819e8037 0x1e9c6d587d6803f 0x2c0388c190ea2) (w 0x14fc00d801f10f2 0x19aa00fc0170022 0x171c03383e5006e 0x1c3cf801f0002)) (q (w 0x6400a801b0022 0x1f5c44c87dc8037 0x1c00a801701b2 0x4008853f1832) (w 0x1c00d8015002e 0x2c2c02f80c0803f 0x19c454e8ccf07f6 0x5400b85450f22))) (q (q (w 0x101c38c4023800e 0x3c54e800d0f06 0x1c2a28023005e 0x1e1400e8c76801b) (w 0x3e00385c71656 0x1c007802d0165 0x6c00f800f801a 0x6e00280190116)) (q (w 0x6c00384c902c5 0x7e242820a803b 0x2141fa8009168d 0x64c01e865d0026) (w 0x2600880070a8a 0x2745de801f0fa1 0x81409785890036 0x1f4c00b80b90fae)))) (q (q (q (w 0x743d387d50fba 0x4e008800910f2 0x318c40880031801 0x5c15688170f12) (w 0x4400480b919ae 0x5a001c0170026 0x1ee43d88767007e 0x2e400980030f66)) (q (w 0x28840088009002e 0x2001c0170022 0x600a8003000e 0xe2e380070c91) (w 0x1e003800d0069 0x400380030041 0x6000800f003a 0x2c00084f70035))) (w 0x50032 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u53 := (R u117 Z2700 117)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4127,(R u1 Z8 1),(R u1 Z8 1)⟩,Z922,(R u107 Z1781 107),(R (R Z2909 u119 119) u128 128)⟩,⟨Z328,Z1135,Z2014,(R u63 Z3242 63)⟩,⟨Z546,(R u18 Z1297 18),(R u108 Z2262 108),Z3912⟩,⟨(R u95 Z753 95),(R u95 Z1476 95),(R Z2644 u123 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z349,Z1182,Z2047,Z3488⟩,⟨(R u108 Z606 108),(R (R Z1363 u31 31) u155 155),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3932⟩,⟨Z786,(R u126 Z1533 126),Z2683,Z4031⟩⟩,⟨⟨(R Z190 u66 66),Z1025,(R u117 Z1898 117),(R u63 Z3031 63)⟩,⟨Z404,Z1215,(R u107 Z2094 107),Z3637⟩,⟨Z651,Z1407,Z2435,Z3957⟩,⟨Z810,(R u127 (R u95 Z1594 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4055⟩⟩,⟨⟨Z275,(R u18 Z1087 18),(R Z1979 u167 167),(R u63 Z3140 63)⟩,⟨Z491,Z1239,(R u108 (R u98 Z2158 98) 108),Z3849⟩,⟨Z675,Z1440,(R u34 (R u18 Z2560 18) 34),Z3978⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1640 95),(R u63 Z2824 63),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,(R u107 Z1792 107),Z2922⟩,⟨Z332,(R (R Z1153 u31 31) u151 151),Z2021,(R u63 Z3270 63)⟩,⟨(R u107 Z554 107),(R u18 Z1306 18),(R u108 Z2268 108),Z3918⟩,⟨(R u95 Z764 95),(R u95 Z1487 95),Z2652,Z4013⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z985 18),Z1852,(R u126 Z2992 126)⟩,⟨(R Z377 u136 136),Z1189,Z2054,Z3496⟩,⟨Z618,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3938⟩,⟨Z790,(R u126 Z1539 126),(R Z2694 u114 114),Z4036⟩⟩,⟨⟨(R u1 Z200 1),(R u117 Z1053 117),(R u34 Z1917 34),(R (R Z3092 u44 44) u188 188)⟩,⟨(R u65 Z437 65),Z1222,(R u107 Z2102 107),Z3670⟩,⟨Z657,Z1423,(R (R Z2458 u44 44) u176 176),Z3962⟩,⟨Z815,(R u127 (R u95 Z1599 95) 127),(R u117 Z2782 117),Z4061⟩⟩,⟨⟨Z289,(R u82 Z1107 82),(R Z1984 u167 167),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨(R Z509 u66 66),Z1260,(R u107 Z2211 107),Z3895⟩,⟨Z702,Z1447,Z2603,Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),Z2869,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4139,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,(R u34 Z1811 34),(R Z2938 u185 185)⟩,⟨Z341,(R u95 Z1157 95),Z2039,(R u63 Z3274 63)⟩,⟨Z559,(R u82 Z1325 82),Z2284,Z3922⟩,⟨Z778,Z1502,Z2665,Z4019⟩⟩,⟨⟨Z139,(R u82 Z1000 82),(R u117 Z1881 117),(R u126 Z3003 126)⟩,⟨Z383,Z1196,Z2058,Z3521⟩,⟨Z630,Z1398,Z2342,Z3944⟩,⟨Z794,(R u126 Z1545 126),(R u117 Z2732 117),Z4042⟩⟩,⟨⟨(R u65 Z231 65),(R u117 Z1065 117),(R u98 Z1937 98),(R (R Z3097 u44 44) u188 188)⟩,⟨(R u65 Z446 65),Z1226,(R Z2115 u97 97),Z3774⟩,⟨Z664,Z1428,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3966⟩,⟨Z819,Z1623,(R u117 Z2789 117),Z4067⟩⟩,⟨⟨Z307,(R u82 Z1114 82),Z1997,(R u63 Z3232 63)⟩,⟨Z524,Z1274,(R u108 (R u107 Z2253 107) 108),Z3900⟩,⟨Z714,Z1465,(R Z2619 u179 179),Z3991⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R Z2881 u184 184),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,Z964,(R u108 (R u98 Z1827 98) 108),Z2958⟩,⟨Z345,(R u95 Z1166 95),Z2043,Z3328⟩,⟨Z593,(R u82 Z1334 82),(R Z2299 u173 173),Z3926⟩,⟨Z782,Z1514,Z2679,Z4025⟩⟩,⟨⟨Z174,(R u82 Z1011 82),(R u117 Z1888 117),(R u63 Z3019 63)⟩,⟨Z400,Z1202,Z2064,Z3613⟩,⟨Z645,Z1402,(R u63 Z2392 63),Z3949⟩,⟨Z804,(R u127 (R u95 Z1586 95) 127),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1077 18),(R u98 Z1950 98),(R u108 Z3117 108)⟩,⟨(R u65 Z452 65),Z1230,(R u34 Z2137 34),Z3817⟩,⟨Z668,Z1433,(R u117 Z2525 117),Z3972⟩,⟨Z823,(R (R Z1631 u31 31) u160 160),(R u63 Z2811 63),Z4075⟩⟩,⟨⟨Z314,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3237 63)⟩,⟨(R u107 Z542 107),Z1283,(R u108 (R u107 Z2257 107) 108),Z3904⟩,⟨(R Z721 u110 110),(R (R Z1471 u31 31) u157 157),Z2630,Z3998⟩,⟨(R u82 Z907 82),(R u107 Z1777 107),Z2898,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4129,(R u1 Z12 1),(R u1 Z12 1)⟩,Z934,(R u107 Z1789 107),(R (R Z2910 u119 119) u128 128)⟩,⟨Z329,Z1136,Z2016,(R u63 Z3244 63)⟩,⟨(R u107 Z547 107),(R u18 Z1299 18),(R u108 Z2265 108),Z3914⟩,⟨(R u95 Z756 95),Z1478,(R (R Z2645 u119 119) u123 123),Z4010⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u108 (R u98 Z1839 98) 108),Z2965⟩,⟨Z352,Z1184,Z2051,Z3491⟩,⟨(R u108 Z607 108),(R (R Z1364 u31 31) u155 155),(R (R Z2324 u110 110) u111 111),Z3934⟩,⟨Z787,(R u126 Z1535 126),Z2690,Z4032⟩⟩,⟨⟨(R Z191 u66 66),Z1037,(R Z1900 u97 97),(R u63 Z3036 63)⟩,⟨Z405,Z1216,Z2096,Z3639⟩,⟨Z652,Z1411,Z2444,Z3958⟩,⟨Z812,(R u127 (R u95 Z1595 95) 127),Z2753,Z4056⟩⟩,⟨⟨Z277,(R u18 Z1089 18),(R Z1980 u167 167),(R u126 Z3221 126)⟩,⟨Z492,Z1247,(R u108 (R u107 Z2198 107) 108),Z3854⟩,⟨Z690,Z1442,(R u34 (R u18 Z2561 18) 34),Z3979⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1658 u128 128),(R u63 Z2826 63),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,(R Z1795 u97 97),Z2928⟩,⟨Z333,(R (R Z1154 u31 31) u151 151),Z2025,(R u63 Z3271 63)⟩,⟨(R u107 Z556 107),(R u82 Z1316 82),(R u108 Z2269 108),Z3919⟩,⟨(R u95 Z767 95),(R Z1498 u125 125),Z2653,Z4014⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z997 82),(R Z1875 u53 53),Z2995⟩,⟨(R Z378 u136 136),Z1190,Z2055,Z3498⟩,⟨Z621,Z1394,Z2330,Z3940⟩,⟨Z791,Z1540,(R Z2696 u114 114),Z4038⟩⟩,⟨⟨(R u1 Z206 1),(R u117 Z1058 117),(R u34 Z1922 34),(R Z3093 u188 188)⟩,⟨(R u65 Z440 65),Z1223,(R u107 Z2103 107),Z3756⟩,⟨Z659,Z1424,(R Z2459 u176 176),Z3963⟩,⟨Z816,(R u95 Z1600 95),(R u117 Z2783 117),Z4062⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1108 82),Z1985,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨(R Z511 u66 66),Z1265,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3896⟩,⟨Z703,Z1454,Z2604,Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),Z2877,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u34 Z1812 34),Z2946⟩,⟨Z342,Z1158,Z2040,Z3317⟩,⟨Z565,(R u82 Z1329 82),Z2286,Z3923⟩,⟨Z779,Z1503,Z2671,Z4020⟩⟩,⟨⟨Z146,(R u82 Z1007 82),Z1882,(R u126 Z3004 126)⟩,⟨Z385,Z1197,Z2059,Z3525⟩,⟨Z632,Z1399,Z2344,Z3945⟩,⟨Z795,(R u126 Z1546 126),(R u117 Z2733 117),Z4044⟩⟩,⟨⟨(R u65 Z232 65),(R u117 Z1069 117),(R u98 Z1938 98),(R u108 Z3111 108)⟩,⟨(R u65 Z447 65),Z1227,Z2117,Z3795⟩,⟨Z665,Z1429,Z2488,Z3967⟩,⟨Z820,(R (R Z1628 u31 31) u160 160),(R u126 Z2793 126),Z4069⟩⟩,⟨⟨Z308,(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3233 63)⟩,⟨Z529,Z1277,(R u108 (R u107 Z2254 107) 108),Z3901⟩,⟨Z718,Z1467,(R Z2620 u179 179),Z3993⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R Z2883 u184 184),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z965,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z346,(R u95 Z1169 95),Z2044,Z3412⟩,⟨Z594,Z1341,(R Z2300 u173 173),Z3928⟩,⟨Z783,(R Z1525 u62 62),Z2680,Z4026⟩⟩,⟨⟨Z184,(R u82 Z1012 82),(R u117 Z1892 117),(R u63 Z3023 63)⟩,⟨Z401,Z1210,Z2070,Z3632⟩,⟨Z646,Z1403,(R u63 Z2396 63),Z3951⟩,⟨Z805,(R u127 (R u95 Z1588 95) 127),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4050⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1081 18),(R Z1955 u110 110),(R (R Z3119 u123 123) u128 128)⟩,⟨Z455,Z1231,(R u108 (R u98 Z2145 98) 108),Z3821⟩,⟨Z669,Z1437,(R (R Z2538 u97 97) u114 114),Z3973⟩,⟨Z826,(R u95 Z1633 95),(R u63 Z2814 63),Z4076⟩⟩,⟨⟨Z315,Z1126,(R (R Z2010 u111 111) u119 119),(R u63 Z3238 63)⟩,⟨Z543,Z1285,(R u108 (R u107 Z2258 107) 108),Z3906⟩,⟨(R Z722 u110 110),(R (R Z1473 u31 31) u157 157),Z2636,Z3999⟩,⟨(R u82 Z910 82),Z1778,Z2901,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4130,(R u1 Z14 1),(R u1 Z14 1)⟩,Z935,(R u107 Z1790 107),Z2912⟩,⟨Z330,Z1142,Z2019,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u107 Z548 107),(R u18 Z1303 18),(R u108 Z2266 108),Z3915⟩,⟨(R u95 Z758 95),Z1481,(R (R Z2646 u119 119) u123 123),Z4011⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z981 18),(R u108 (R u98 Z1840 98) 108),(R Z2990 u62 62)⟩,⟨Z353,Z1186,Z2052,Z3493⟩,⟨(R u108 Z611 108),(R (R Z1366 u31 31) u155 155),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3936⟩,⟨Z788,(R u126 Z1536 126),Z2691,Z4034⟩⟩,⟨⟨(R Z193 u66 66),(R Z1046 u53 53),Z1905,Z3071⟩,⟨Z406,Z1217,Z2097,Z3641⟩,⟨Z653,Z1412,Z2450,Z3959⟩,⟨Z813,(R u127 (R u95 Z1597 95) 127),(R (R Z2778 u53 53) u62 62),Z4057⟩⟩,⟨⟨Z287,(R u18 Z1094 18),(R Z1982 u167 167),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z497,Z1248,(R u108 (R u107 Z2200 107) 108),Z3866⟩,⟨(R Z695 u142 142),Z1444,Z2594,Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R Z2829 u53 53),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1799,(R Z2934 u185 185)⟩,⟨Z335,(R (R Z1155 u31 31) u151 151),Z2028,(R u63 Z3272 63)⟩,⟨(R u107 Z557 107),(R u82 Z1319 82),(R u108 Z2275 108),Z3920⟩,⟨(R Z772 u111 111),Z1500,Z2654,Z4017⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z998 82),(R Z1877 u53 53),(R u126 Z2997 126)⟩,⟨Z380,Z1191,Z2056,Z3500⟩,⟨Z622,Z1395,Z2331,Z3942⟩,⟨Z792,(R u126 Z1541 126),(R Z2697 u114 114),Z4040⟩⟩,⟨⟨(R u65 Z225 65),(R u117 Z1059 117),(R u34 Z1924 34),(R (R Z3094 u44 44) u188 188)⟩,⟨(R u65 Z441 65),Z1224,(R u107 Z2106 107),Z3765⟩,⟨Z660,Z1426,(R (R Z2460 u44 44) u176 176),Z3964⟩,⟨Z817,Z1606,(R u126 (R u117 Z2787 117) 126),Z4063⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1109 82),Z1988,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z512,Z1268,(R u108 (R u107 Z2250 107) 108),Z3897⟩,⟨Z705,Z1456,(R Z2615 u179 179),Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2878,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4147,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,(R u34 Z1815 34),Z2947⟩,⟨Z343,(R u95 Z1160 95),Z2041,Z3318⟩,⟨(R (R Z588 u44 44) u140 140),(R u82 Z1331 82),Z2296,Z3924⟩,⟨Z780,Z1508,Z2673,Z4022⟩⟩,⟨⟨Z172,(R u82 Z1008 82),(R u117 Z1886 117),(R u126 Z3010 126)⟩,⟨Z387,Z1199,Z2060,Z3553⟩,⟨Z633,Z1400,(R u63 Z2385 63),Z3946⟩,⟨Z796,Z1547,(R u117 Z2736 117),Z4046⟩⟩,⟨⟨(R u65 Z233 65),Z1070,(R u98 Z1943 98),Z3112⟩,⟨(R u65 Z449 65),Z1228,(R u34 Z2125 34),Z3800⟩,⟨Z666,Z1430,(R Z2511 u53 53),Z3969⟩,⟨Z821,(R (R Z1629 u31 31) u160 160),(R u126 Z2794 126),Z4070⟩⟩,⟨⟨Z309,(R u82 Z1119 82),(R Z2006 u111 111),(R u63 Z3234 63)⟩,⟨Z539,Z1280,(R u108 (R u107 Z2255 107) 108),Z3902⟩,⟨(R Z719 u110 110),(R (R Z1469 u31 31) u157 157),Z2623,Z3994⟩,⟨(R u82 Z903 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2884 u184 184),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,Z966,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z347,(R u95 Z1172 95),Z2045,Z3417⟩,⟨Z599,Z1345,(R Z2302 u173 173),Z3930⟩,⟨Z784,Z1529,Z2681,Z4028⟩⟩,⟨⟨Z185,Z1021,Z1893,(R u63 Z3025 63)⟩,⟨Z402,Z1211,(R u107 Z2091 107),Z3633⟩,⟨Z648,Z1404,(R u63 Z2398 63),Z3952⟩,⟨Z807,(R u127 (R u95 Z1589 95) 127),(R (R u117 Z2749 117) u119 119),Z4051⟩⟩,⟨⟨Z244,(R u18 Z1082 18),Z1958,(R u63 Z3136 63)⟩,⟨(R Z484 u2 2),Z1235,(R u98 Z2151 98),Z3823⟩,⟨Z670,Z1438,(R u34 (R u18 Z2551 18) 34),Z3975⟩,⟨Z828,(R u95 Z1634 95),(R u63 Z2815 63),Z4077⟩⟩,⟨⟨Z317,Z1129,Z2011,(R u63 Z3239 63)⟩,⟨Z544,Z1286,(R u108 (R u107 Z2259 107) 108),Z3908⟩,⟨(R Z723 u110 110),(R u95 Z1474 95),(R (R Z2641 u119 119) u123 123),Z4000⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1779,(R (R Z2906 u119 119) u128 128),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4131,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,Z1791,Z2919⟩,⟨Z331,(R (R Z1151 u31 31) u151 151),Z2020,(R u63 Z3269 63)⟩,⟨(R u107 Z551 107),(R u18 Z1305 18),(R u108 Z2267 108),Z3916⟩,⟨(R u95 Z762 95),(R u95 Z1484 95),Z2647,Z4012⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z982 18),(R u98 Z1841 98),(R Z2991 u62 62)⟩,⟨Z372,Z1187,Z2053,Z3495⟩,⟨Z612,(R (R Z1367 u31 31) u155 155),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3937⟩,⟨Z789,Z1538,Z2692,Z4035⟩⟩,⟨⟨Z194,(R Z1048 u53 53),(R u34 Z1916 34),Z3080⟩,⟨(R u1 Z414 1),Z1218,Z2100,Z3661⟩,⟨Z654,Z1413,(R (R Z2456 u44 44) u176 176),Z3961⟩,⟨Z814,(R u127 (R u95 Z1598 95) 127),(R u126 (R u117 Z2781 117) 126),Z4059⟩⟩,⟨⟨Z288,(R u82 Z1103 82),(R Z1983 u167 167),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z498,Z1251,(R u108 (R u107 Z2205 107) 108),Z3868⟩,⟨Z700,Z1446,Z2602,Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2865,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u34 Z1802 34),(R Z2935 u185 185)⟩,⟨Z336,Z1156,Z2031,(R u63 Z3273 63)⟩,⟨(R u107 Z558 107),(R u82 Z1323 82),Z2276,Z3921⟩,⟨Z777,Z1501,Z2664,Z4018⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z999 82),Z1880,(R u126 Z2998 126)⟩,⟨Z382,Z1192,Z2057,Z3517⟩,⟨Z628,Z1397,Z2333,Z3943⟩,⟨Z793,(R u126 Z1542 126),(R Z2699 u114 114),Z4041⟩⟩,⟨⟨(R u65 Z227 65),(R u117 Z1064 117),(R u98 Z1932 98),(R (R Z3096 u44 44) u188 188)⟩,⟨(R u65 Z443 65),Z1225,Z2109,Z3769⟩,⟨Z663,Z1427,(R u108 Z2479 108),Z3965⟩,⟨Z818,Z1617,(R u126 (R u117 Z2788 117) 126),Z4065⟩⟩,⟨⟨Z300,(R u82 Z1113 82),Z1991,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z518,Z1271,(R u108 (R u107 Z2252 107) 108),Z3899⟩,⟨Z711,Z1457,(R Z2616 u179 179),Z3988⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R Z2880 u184 184),Z4104⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z963,(R u98 Z1826 98),Z2948⟩,⟨Z344,(R u95 Z1163 95),Z2042,Z3327⟩,⟨(R (R Z590 u44 44) u140 140),(R u82 Z1332 82),(R Z2297 u173 173),Z3925⟩,⟨Z781,Z1512,Z2678,Z4024⟩⟩,⟨⟨Z173,(R u82 Z1009 82),Z1887,(R Z3015 u114 114)⟩,⟨Z391,Z1200,Z2063,Z3602⟩,⟨Z634,Z1401,(R u63 Z2390 63),Z3947⟩,⟨Z797,(R u127 (R u95 Z1583 95) 127),(R u117 Z2745 117),Z4047⟩⟩,⟨⟨(R u65 Z237 65),Z1076,(R u98 Z1944 98),(R u108 Z3113 108)⟩,⟨(R u65 Z450 65),Z1229,(R u34 Z2134 34),Z3813⟩,⟨Z667,Z1432,(R Z2513 u53 53),Z3971⟩,⟨Z822,(R (R Z1630 u31 31) u160 160),Z2795,Z4073⟩⟩,⟨⟨Z310,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨Z541,Z1282,(R u108 (R u107 Z2256 107) 108),Z3903⟩,⟨(R Z720 u110 110),(R (R Z1470 u31 31) u157 157),Z2624,Z3997⟩,⟨(R u82 Z906 82),Z1746,Z2897,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4162,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u108 (R u98 Z1836 98) 108),(R (R Z2961 u123 123) u125 125)⟩,⟨Z348,(R Z1178 u119 119),Z2046,Z3418⟩,⟨Z605,Z1350,Z2320,Z3931⟩,⟨Z785,(R u126 Z1530 126),Z2682,Z4030⟩⟩,⟨⟨Z186,Z1023,(R u117 Z1894 117),(R u63 Z3029 63)⟩,⟨Z403,Z1212,(R u107 Z2093 107),Z3635⟩,⟨Z650,Z1406,(R u63 Z2402 63),Z3955⟩,⟨Z808,(R u127 (R u95 Z1592 95) 127),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4053⟩⟩,⟨⟨Z262,(R u18 Z1083 18),Z1961,(R u63 Z3137 63)⟩,⟨Z486,Z1236,(R u108 (R u98 Z2157 98) 108),Z3848⟩,⟨Z671,Z1439,(R u34 (R u18 Z2557 18) 34),Z3977⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1635 95),(R u63 Z2823 63),Z4079⟩⟩,⟨⟨Z320,Z1133,Z2013,(R u63 Z3241 63)⟩,⟨(R u107 Z545 107),Z1288,(R u108 Z2261 108),Z3909⟩,⟨Z724,(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨Z917,(R u107 Z1780 107),(R (R Z2907 u119 119) u128 128),Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
