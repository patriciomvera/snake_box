import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 155655) (lf 1417385) (lf 1695823) (lf 3473695)) (node (lf 113809185431691) (lf 1360113478899384334) (lf 999920078253867162) (lf 3252619)) (node (lf 10330573015638421438472) (lf 12685058197) (lf 15638225063) (lf 113260301500446)) (node (lf 1288047087694561294) (lf 12953559217) (lf 134706483716275) (lf 138551351017536))) (node (node (lf 4764917767) (lf 11745419399) (lf 7584096273) (lf 3359035)) (node (lf 7600842271574514024582) (lf 62126769446959) (lf 68725987057693) (lf 105562780467216)) (node (lf 32437673631771) (lf 105565331554456) (lf 1630362445917470762) (lf 704547)) (node (lf 35736342749209) (lf 1679561) (lf 1103514964915290292) (lf 119860592590926))) (node (node (lf 1812062219) (lf 1400875) (lf 16443416787) (lf 3162443)) (node (lf 10403111059) (lf 106114751733905) (lf 139103053652125) (lf 13087473688)) (node (lf 102815008776331) (lf 35738222026805) (lf 132507057873101) (lf 131953073193006)) (node (lf 106113677910173) (lf 15638012103) (lf 139104664527069) (lf 123159932829786))) (node (node (lf 86321394720907) (lf 7315234859) (lf 66526426882073) (lf 3539297)) (node (lf 47830836387863) (lf 102816619585683) (lf 123709958095064) (lf 13087506460)) (node (lf 121506572230805) (lf 106115557138589) (lf 16040943823) (lf 123157785346106)) (node (lf 8265006124671624773784) (lf 8634004080183119200394) (lf 3326211) (lf 1876088)))) (node (node (node (lf 1335431) (lf 1876141) (lf 999912930287337614) (lf 3195173)) (node (lf 96217938927759) (lf 97318524477583) (lf 1810525) (lf 3187075)) (node (lf 10805780631) (lf 12282388647) (lf 130857454813382) (lf 15369224222)) (node (lf 122606352326799) (lf 614467) (lf 134156727894194) (lf 1597526))) (node (node (lf 13355835527) (lf 3288670247) (lf 50033618214931) (lf 3522875)) (node (lf 6493974569610265067656) (lf 106114751783085) (lf 123709890977949) (lf 119856431841296)) (node (lf 32437673615379) (lf 1531963) (lf 130307900334251) (lf 15033720928)) (node (lf 53330676293663) (lf 1876173) (lf 991287) (lf 131955220676686))) (node (node (lf 10403029131) (lf 96218878664843) (lf 16443482325) (lf 3277139)) (node (lf 14161240211) (lf 7084346957107568115856) (lf 15101321435) (lf 123155503644696)) (node (lf 120409073868939) (lf 68723570860085) (lf 139104396091597) (lf 13087719478)) (node (lf 106113677910161) (lf 1044953874296258696) (lf 139104597410012) (lf 14630715482))) (node (node (lf 918828891648401546) (lf 12684992683) (lf 123709622395033) (lf 3359083)) (node (lf 87421443301523) (lf 6863008549520194945170) (lf 1859683) (lf 123155772080156)) (node (lf 121506572181645) (lf 139101174472861) (lf 16040714415) (lf 12483231802)) (node (lf 417827) (lf 7315497035) (lf 3547567) (lf 16107110512)))) (node (node (node (lf 1597579) (lf 10846928731713944436742) (lf 6510207053) (lf 3309863)) (node (lf 113811198697611) (lf 1071953480082866318) (lf 53332555816989) (lf 3416479)) (node (lf 10268876937) (lf 12953510069) (lf 1908841) (lf 10604183582)) (node (lf 999887088878043278) (lf 1663171) (lf 68727597867123) (lf 1876035))) (node (node (lf 84122371432583) (lf 1384615) (lf 133605361344659) (lf 3440961)) (node (lf 792721505079378056) (lf 97318524493969) (lf 121510733389981) (lf 131951059927056)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 1071986469458690218) (lf 16107462768)) (node (lf 53328528777233) (lf 113812943986823) (lf 8121131113) (lf 15033172054))) (node (node (lf 11476787339) (lf 129204227498123) (lf 5973401623) (lf 3490139)) (node (lf 86321931657363) (lf 8855301943827363070096) (lf 14967070879) (lf 10201530392)) (node (lf 8043618171440365453450) (lf 106115557187757) (lf 8855504637150434525356) (lf 128655075131446)) (node (lf 106113677893785) (lf 50033081278475) (lf 1958111) (lf 131956428636256))) (node (node (lf 43432789811215) (lf 11879686285) (lf 1558296054712647706) (lf 3539307)) (node (lf 100615582834823) (lf 7852236853) (lf 1876069) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 132507124990184) (lf 12885606464)) (node (lf 1466531) (lf 7315496973) (lf 3178773) (lf 1466531)))) (node (node (node (lf 1105927) (lf 100616656707719) (lf 6510206993) (lf 3522863)) (node (lf 7600770206283894702214) (lf 35737416622125) (lf 68725987057749) (lf 86871082516496)) (node (lf 7969714099905612644488) (lf 12282306713) (lf 16175145129) (lf 12886237248)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 139104664576213) (lf 16241942642))) (node (node (lf 110512261243017) (lf 15637815465) (lf 7852466261) (lf 3547567)) (node (lf 5570453523) (lf 132503030849681) (lf 139103322218701) (lf 86871619387416)) (node (lf 102814874558603) (lf 103366643826842) (lf 68727060930667) (lf 16912769148)) (node (lf 53330676293657) (lf 729161) (lf 1711436585663037532) (lf 16107044950))) (node (node (lf 13624500363) (lf 6862972516324592599178) (lf 53332287348821) (lf 3408225)) (node (lf 954862087519248530) (lf 133602945179827) (lf 6510321753) (lf 10940022812)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 1974511) (lf 13087752250)) (node (lf 123708011454621) (lf 129207314800843) (lf 3195139) (lf 15705350250))) (node (node (lf 43433863667727) (lf 15906218125) (lf 122610379350171) (lf 3457393)) (node (lf 819742003734659206) (lf 16443154611) (lf 1876195) (lf 10940039198)) (node (lf 8117414157133615890572) (lf 175926223011888) (lf 132506990739632) (lf 128655746220096)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 3522845) (lf 10773348927599370633250))))) (node (node (node (node (lf 9518817198302440800262) (lf 1482921) (lf 5302214671) (lf 3490079)) (node (lf 87420906365063) (lf 1360112928808026126) (lf 999920078253801626) (lf 3424633)) (node (lf 10268893333) (lf 16443220149) (lf 15637995687) (lf 10603905054)) (node (lf 1288046537603203086) (lf 12953559201) (lf 134706483585203) (lf 13825065027))) (node (node (lf 9597689991) (lf 12282290311) (lf 1728595) (lf 3391803)) (node (lf 1187857) (lf 62125695688721) (lf 123709890978005) (lf 13087408144)) (node (lf 50029859676187) (lf 100067639099544) (lf 1630362445917274154) (lf 1335382)) (node (lf 53328528793625) (lf 1745097) (lf 1135041811574325428) (lf 123159127523406))) (node (node (lf 2885804043) (lf 58827831877675) (lf 14295916693) (lf 3359055)) (node (lf 12013723795) (lf 132504104607913) (lf 8265136760400524181660) (lf 113259898847256)) (node (lf 120407194820747) (lf 35738222026797) (lf 132507057873069) (lf 11677925422)) (node (lf 123705863954589) (lf 15638143177) (lf 139104664527037) (lf 14630559834))) (node (node (lf 95118293049483) (lf 4094042157) (lf 66526963769429) (lf 3162467)) (node (lf 47830836371475) (lf 133603213631667) (lf 123709958095008) (lf 113260167282716)) (node (lf 103914386186381) (lf 139101174472885) (lf 16040943791) (lf 15369453626)) (node (lf 8265006124671624773776) (lf 8634058123378647646346) (lf 3350935) (lf 16913309820)))) (node (node (node (lf 1597575) (lf 1876149) (lf 1071970524325265550) (lf 3309861)) (node (lf 113810124972175) (lf 96218744414351) (lf 53332555817045) (lf 3219847)) (node (lf 10268893321) (lf 12282388631) (lf 130857454813350) (lf 128653464518686)) (node (lf 122606218076311) (lf 680003) (lf 134156727763122) (lf 14630469699))) (node (node (lf 11208417415) (lf 3288670217) (lf 102158438002440724053245970) (lf 3350935)) (node (lf 720655664502898824) (lf 97318524526737) (lf 139103053766869) (lf 123154966773776)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 130307900137643) (lf 1876003)) (node (lf 35736342732825) (lf 1876181) (lf 942167) (lf 13825409102))) (node (node (lf 11476770955) (lf 129204361732267) (lf 14832803989) (lf 3359067)) (node (lf 14161436819) (lf 8855301943827497320616) (lf 15101321423) (lf 15369175064)) (node (lf 8043492070650799079562) (lf 68723570860061) (lf 139104396091565) (lf 12214517814)) (node (lf 123705863954577) (lf 1663051) (lf 139104597409980) (lf 138553095848026))) (node (node (lf 918828892453707914) (lf 11611234445) (lf 119311240331416) (lf 3391851)) (node (lf 100615582834835) (lf 1482805) (lf 13060808269526108487714) (lf 10469810204)) (node (lf 121508719730837) (lf 139100905971869) (lf 1974385) (lf 138550948364346)) (node (lf 811043) (lf 893005) (lf 3383707) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 100617059377319) (lf 6510207049) (lf 3359023)) (node (lf 96217938911367) (lf 1071953480082833550) (lf 51133398294557) (lf 3383707)) (node (lf 14563877013) (lf 12282405017) (lf 66528037642313) (lf 138549069316126)) (node (lf 999887088878010510) (lf 1728707) (lf 68727597867093) (lf 1876163))) (node (node (lf 110511187370119) (lf 15637749927) (lf 981901281160872082) (lf 3473729)) (node (lf 792721505079361672) (lf 132503030849705) (lf 139103053766813) (lf 9664659472)) (node (lf 102815008792731) (lf 103916399583387) (lf 1071986469458493610) (lf 16241680498)) (node (lf 53330676293661) (lf 13893165191) (lf 8121131097) (lf 827478))) (node (node (lf 13624270987) (lf 102816082649227) (lf 5839151175) (lf 3539291)) (node (lf 99516339658901) (lf 1466419) (lf 14966972575) (lf 138548666662936)) (node (lf 8043618172539877081226) (lf 106115557187741) (lf 9298226494919463764140) (lf 133053121708086)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 1949918) (lf 133055940280416))) (node (node (lf 43433863553039) (lf 15906250925) (lf 1558296054712582170) (lf 3309933)) (node (lf 100615985488019) (lf 1482931) (lf 827491) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 1085498367919587504) (lf 119859653066816)) (node (lf 1859747) (lf 14832738507) (lf 3375385) (lf 1859747)))) (node (node (node (lf 1543626759) (lf 12282306727) (lf 7583948817) (lf 3162419)) (node (lf 7600842263877932630150) (lf 35737416622121) (lf 53332555767837) (lf 10939924496)) (node (lf 1269787) (lf 12953493657) (lf 1080992018976014504) (lf 1597603)) (node (lf 35736342749213) (lf 1646787) (lf 139104664576181) (lf 983107))) (node (node (lf 900812294115631238) (lf 1384585) (lf 6241820693) (lf 3178821)) (node (lf 10403094675) (lf 106114751766673) (lf 123709890863261) (lf 10939990040)) (node (lf 120409073885339) (lf 103366643761306) (lf 110016382146554406048989228) (lf 105564793733166)) (node (lf 53330676293649) (lf 860233) (lf 1711436585663037500) (lf 16241279062))) (node (node (lf 7453250302387237781643) (lf 8633859947400709554314) (lf 53332287348809) (lf 3440993)) (node (lf 1237015) (lf 102816485367955) (lf 1585320401323098144) (lf 100066027552796)) (node (lf 103914654638235) (lf 103916399599773) (lf 16175194319) (lf 113262180548666)) (node (lf 123705863905425) (lf 129206509461643) (lf 3227907) (lf 16108003440))) (node (node (lf 81605370723237347941498886) (lf 1433647) (lf 121510733439179) (lf 3482023)) (node (lf 1253401) (lf 1548469) (lf 1908965) (lf 102265185058846)) (node (lf 1302559) (lf 175926223011872) (lf 1990771) (lf 131954281152576)) (node (lf 1384611) (lf 14832738445) (lf 3359007) (lf 1384611))))) (node (node (node (node (lf 1138823) (lf 1876137) (lf 1504245711217672206) (lf 3522847)) (node (lf 96216999387271) (lf 97318524510375) (lf 990912328639266970) (lf 3449251)) (node (lf 119307280507029) (lf 16443154581) (lf 16040878247) (lf 119857371365406)) (node (lf 122606352326811) (lf 12953460897) (lf 133605898215603) (lf 13826023502))) (node (node (lf 10134610055) (lf 6715398561535624495238) (lf 50033618231379) (lf 3473723)) (node (lf 79724190736521) (lf 35737416572945) (lf 123709890977997) (lf 113259361976336)) (node (lf 32437539397651) (lf 105565331456152) (lf 1630361895557480490) (lf 14630469667)) (node (lf 35736342749201) (lf 1876169) (lf 991347) (lf 13825253454))) (node (node (lf 5033287691) (lf 58827831894059) (lf 14832836821) (lf 3457359)) (node (lf 14161207443) (lf 132503030800529) (lf 9298167940976811344028) (lf 10201251864)) (node (lf 120409073901723) (lf 35738222026781) (lf 139104127639757) (lf 102266795671606)) (node (lf 88521357598865) (lf 14564270217) (lf 139104664395965) (lf 15369715802))) (node (node (lf 95118293082253) (lf 7315234829) (lf 66526963769369) (lf 3309923)) (node (lf 47830836371463) (lf 133602945163411) (lf 123709958062240) (lf 10469687324)) (node (lf 121506572230797) (lf 106115557073053) (lf 1958095) (lf 128655343566906)) (node (lf 8265006124671624741008) (lf 8634058124478159274122) (lf 3482023) (lf 131957099724906)))) (node (node (node (lf 1204363) (lf 1026919682631073954) (lf 1071978770998050958) (lf 3326245)) (node (lf 113811198713999) (lf 131403384971407) (lf 53332555817037) (lf 3375485)) (node (lf 14563877015) (lf 12282290327) (lf 130857454583974) (lf 131951999451166)) (node (lf 720663361889681550) (lf 811075) (lf 133605831098546) (lf 14631329882))) (node (node (lf 13356032135) (lf 7046832169) (lf 133605361361107) (lf 3375425)) (node (lf 792713258540826760) (lf 132503030849709) (lf 121510733455517) (lf 15369109520)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 131407411962027) (lf 1876131)) (node (lf 53328528777241) (lf 1026937276964864194) (lf 942135) (lf 138552290541646))) (node (node (lf 13624254603) (lf 102815948431499) (lf 16443416725) (lf 3391835)) (node (lf 7748434236364146507923) (lf 8855301943827497320592) (lf 15101321375) (lf 128653061865496)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 139104127393965) (lf 119858981978166)) (node (lf 123708011454623) (lf 50033081294923) (lf 139104597278908) (lf 15369764960))) (node (node (lf 1171471) (lf 15906218155) (lf 1794139) (lf 3457387)) (node (lf 87421443301511) (lf 4094074931) (lf 16309379299) (lf 15369207836)) (node (lf 121508719730829) (lf 139100905906333) (lf 1657386792527921200) (lf 13087801408)) (node (lf 1368227) (lf 630797) (lf 3244301) (lf 16241328242)))) (node (node (node (lf 1597587) (lf 96218610196615) (lf 5302198289) (lf 3408175)) (node (lf 113811198697607) (lf 1071952929991475342) (lf 51133398229021) (lf 83572547584016)) (node (lf 10805780617) (lf 12953510057) (lf 66528037642281) (lf 12215148598)) (node (lf 1318945) (lf 1859779) (lf 68727597867061) (lf 15705071722))) (node (node (lf 92919001391241) (lf 1450153) (lf 7852433491) (lf 3506497)) (node (lf 1812127763) (lf 106114751783057) (lf 139103322218709) (lf 138548129792016)) (node (lf 120407194837147) (lf 846779546229620890) (lf 1071985919098699946) (lf 983075)) (node (lf 35736342700049) (lf 927851487757353094) (lf 1693419988130267224) (lf 1876054))) (node (node (lf 11476885643) (lf 129205167055019) (lf 5839151127) (lf 3318163)) (node (lf 117108525703317) (lf 92487031301390908245950482) (lf 1008928926708908190) (lf 86871887822876)) (node (lf 1286173) (lf 139101174472891) (lf 9298240007367613317292) (lf 12214796342)) (node (lf 106113677893777) (lf 129206509478091) (lf 3162371) (lf 15033368672))) (node (node (lf 25840603750411) (lf 12684992653) (lf 1558295504352788506) (lf 3342701)) (node (lf 100615985488007) (lf 12685058227) (lf 893029) (lf 10469965852)) (node (lf 8117414157133615939724) (lf 1581121) (lf 132507124990128) (lf 123158187999296)) (node (lf 434217) (lf 15906480331) (lf 3424537) (lf 434217)))) (node (node (node (lf 2617368583) (lf 100617059360903) (lf 7584096329) (lf 3309875)) (node (lf 7600842271574581174410) (lf 62125695688745) (lf 68725987057741) (lf 95667175669776)) (node (lf 17044376608787) (lf 12953395353) (lf 1925227) (lf 13825064995)) (node (lf 53328528793629) (lf 1679555) (lf 139104664330421) (lf 1597560))) (node (node (lf 1006739467) (lf 1908905) (lf 14564368595) (lf 3293509)) (node (lf 12013707411) (lf 132504104607917) (lf 139103322218653) (lf 102264782405656)) (node (lf 102815008776339) (lf 102816283967642) (lf 110016824881924623227781164) (lf 11677646894)) (node (lf 88521357631641) (lf 598025) (lf 1711436585662906428) (lf 983126))) (node (node (lf 1155085) (lf 8633913990596238000266) (lf 66526963769431) (lf 3490145)) (node (lf 17044108140563) (lf 133603213615283) (lf 123710025212121) (lf 102265050841116)) (node (lf 121506840682651) (lf 139100906021037) (lf 16175194287) (lf 12482953274)) (node (lf 123708011454617) (lf 8634058124478226456770) (lf 3260675) (lf 16242221170))) (node (node (lf 87420906365067) (lf 1360113478899417126) (lf 121510733439131) (lf 3309941)) (node (lf 10330573015638421454868) (lf 1482901) (lf 1941733) (lf 105563719991326)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 7852679267) (lf 133053792796736)) (node (lf 1417379) (lf 15906480269) (lf 3408159) (lf 1417379))))) (node (node (node (node (lf 1204359) (lf 1482925) (lf 122609439662223) (lf 3178789)) (node (lf 113809185431687) (lf 97318524510351) (lf 999919527894007962) (lf 3539321)) (node (lf 88520954929289) (lf 1499191) (lf 15235342503) (lf 123155906297886)) (node (lf 122606352326807) (lf 106115489988768) (lf 134156727894226) (lf 704579))) (node (node (lf 11208351879) (lf 1384489) (lf 63228026216531) (lf 3506491)) (node (lf 97316511015053) (lf 62126769446929) (lf 139103322218715) (lf 9664380944)) (node (lf 50031738724379) (lf 105565197238424) (lf 130307900334283) (lf 14631067738)) (node (lf 53328528793617) (lf 1745101) (lf 991319) (lf 15369617486))) (node (node (lf 9597722763) (lf 102816082665643) (lf 16443449557) (lf 3490127)) (node (lf 12013756563) (lf 132504104607889) (lf 9298167940976811278492) (lf 119856968712216)) (node (lf 120409073868947) (lf 68723839311931) (lf 139104127639725) (lf 105565330604086)) (node (lf 123705863954585) (lf 15638012041) (lf 139104127525053) (lf 131956025983066))) (node (node (lf 112710479126669) (lf 11879686315) (lf 123709622493337) (lf 3342691)) (node (lf 47832447049751) (lf 133603213598867) (lf 123709823844512) (lf 119857237147676)) (node (lf 121508719763613) (lf 139101174472877) (lf 1958063) (lf 131953878499386)) (node (lf 319523) (lf 6241755211) (lf 3514795) (lf 15704457322)))) (node (node (node (lf 1335435) (lf 1368103) (lf 1071978770998018190) (lf 3211559)) (node (lf 96217938911371) (lf 1071953480082866342) (lf 68725987057755) (lf 3391869)) (node (lf 10805780629) (lf 100617260679318) (lf 130857051930790) (lf 133051511095326)) (node (lf 999887088878043286) (lf 1630403) (lf 2007157) (lf 15033983072))) (node (node (lf 7305658333200028598407) (lf 11879653543) (lf 133604958691475) (lf 3408193)) (node (lf 792721505079378060) (lf 106114751783081) (lf 139103053766861) (lf 128652524994576)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 1071986469458690250) (lf 15704809578)) (node (lf 35736342732817) (lf 13893181639) (lf 712759) (lf 14630469718))) (node (node (lf 10403045515) (lf 129205167038635) (lf 5973401683) (lf 3473755)) (node (lf 10182981059645553156114) (lf 8855301943827497287824) (lf 14967070927) (lf 131951596797976)) (node (lf 8043618172539944263818) (lf 106115557187765) (lf 9298240007368016167116) (lf 15369420854)) (node (lf 88521223381137) (lf 58829979639883) (lf 139104060407996) (lf 128657893703776))) (node (node (lf 25840603766799) (lf 12685025453) (lf 1558296054712647754) (lf 3506539)) (node (lf 100615985504407) (lf 7852171315) (lf 8929278099347788546210) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 132507057856689) (lf 113262583201856)) (node (lf 1400995) (lf 7315628109) (lf 3211535) (lf 16912449656)))) (node (node (node (lf 873787397950750854) (lf 11745435815) (lf 7584096335) (lf 3457327)) (node (lf 113811198828687) (lf 1450033) (lf 68725718605853) (lf 85771570872336)) (node (lf 14563877001) (lf 12953510041) (lf 16175145161) (lf 12483584058)) (node (lf 18144022470681) (lf 696397) (lf 112434528969722038816768052) (lf 16107724912))) (node (node (lf 110511187435657) (lf 11879653513) (lf 5704933397) (lf 3522881)) (node (lf 3422773267) (lf 132504104607919) (lf 123709890928797) (lf 85772107743256)) (node (lf 102814874558611) (lf 103366643826858) (lf 1941613) (lf 1335416)) (node (lf 53328528744465) (lf 1646665) (lf 2072701) (lf 15704342614))) (node (node (lf 13624369291) (lf 129204361715851) (lf 5839052823) (lf 3375457)) (node (lf 954862087250813074) (lf 102816619602099) (lf 1843297) (lf 10469269532)) (node (lf 85837127537679366701088780) (lf 103916399665309) (lf 16175194347) (lf 105565599039546)) (node (lf 123705863938193) (lf 129207314784459) (lf 3187075) (lf 138553498501216))) (node (node (lf 43432789794823) (lf 15906349229) (lf 122610379350227) (lf 3285391)) (node (lf 711652314142883974) (lf 12148170901) (lf 958565) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 132507124957360) (lf 15369502784)) (node (lf 434221) (lf 13758980237) (lf 3391773) (lf 434221)))) (node (node (node (lf 2617434119) (lf 12282355879) (lf 6510157841) (lf 3326259)) (node (lf 7600842271574581174406) (lf 35737416622097) (lf 53332555702301) (lf 102264245534736)) (node (lf 17044376608779) (lf 105565331554472) (lf 1630362445917470794) (lf 13825761358)) (node (lf 18144022437905) (lf 1745091) (lf 1135041812513980596) (lf 13825130574))) (node (node (lf 2885787659) (lf 15637749897) (lf 14832804051) (lf 3342661)) (node (lf 14161191059) (lf 132503030833297) (lf 139103053717661) (lf 105563317338136)) (node (lf 120407194820755) (lf 1548349) (lf 139104396091627) (lf 128654538260526)) (node (lf 88521357631633) (lf 14564270279) (lf 1711436585126035516) (lf 16912449622))) (node (node (lf 9887797121270329483274) (lf 1417261) (lf 53332287348761) (lf 3514795)) (node (lf 17044108140551) (lf 133602810945683) (lf 123710025212065) (lf 105563585773596)) (node (lf 86322065875085) (lf 139100906021021) (lf 1958123) (lf 119859250413626)) (node (lf 123708011454609) (lf 8043708269824413548682) (lf 3293443) (lf 983141))) (node (node (lf 96216999387275) (lf 1360113478899417102) (lf 122610245066907) (lf 3342709)) (node (lf 10330573015638421454856) (lf 2007221) (lf 2007269) (lf 13087522846)) (node (lf 1288047087694594062) (lf 175926222913568) (lf 64329148424243) (lf 12885884992)) (node (lf 1482915) (lf 1062970472097464460) (lf 3440927) (lf 1482915))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cee15182a70e75 0x1cec34e82a10d41 0x1cee20b87aa8d3b 0x1fce3f487f18faa) (w 0x18b43fac6930bf5 0x18b23fcc17d0fef 0x1fdc1be47fb8d26 0x1f4423286ce8ffb)) (q (w 0x4b40be47ff8fd2 0x1c443b481a91003 0x17a431b48038f92 0xdfc2f386348c6f) (w 0x46c19c48058c06 0x1a0e3428682900f 0x184a404c4ed0a11 0x1fd432b480b8d26))) (q (q (w 0x18863498620901b 0x7e431e86550c15 0x8c4187480f8732 0x204e3fd86129023) (w 0x20561c883950a5d 0x181240bc2330a35 0x95414a46058bd2 0x46c120833a9033)) (q (w 0x17ec309817f04fe 0x1084359481b8bd6 0x207e150837e903b 0x208630b867b0c01) (w 0x6a4411c12d02fd 0x1d0c2d3873c904b 0x169c2d78754904f 0x1ef42d4874a9053)))) (q (q (q (w 0x91413f482b9052 0x20be0e58192905b 0xb5430386890c35 0xd1c1bc461b83f2) (w 0x20ce17f85a29063 0xd262ca83490b75 0xa7614e85150ad9 0x201a41ac82102fd)) (q (w 0x18041bd817f067e 0x185c2f585e50c5a 0xbcc17446138c26 0x20e6310862c906f) (w 0x6a41a3837b0656 0x20f629f85709077 0x60241fc4c909c5 0x210e1be88418fee))) (q (q (w 0x1962422c46909c9 0x1d2a423c68f0d22 0x5a424c18f01de 0x23c425c7890e46) (w 0x17ae2f5868c909b 0x18d432ec65f0cb9 0x191633d8644909f 0x17ea323c65f0c8d)) (q (w 0x1a4431745eb8bd6 0x1a4c32545fb8d1e 0x189a429c65710a3 0x1a4431148558bce) (w 0x194242cc5fd10af 0x1c9c00b485590aa 0x214434647278f1a 0x1db438c80168f1b))))) (q (q (q (q (w 0x1ca43c780168e33 0x1d6438b80168e53 0x1e3e09781310e2f 0x216e25c84b50759) (w 0xd9c2e78273070d 0x217e10f828e90bb 0xa0430bc5e50c2d 0xdbc2e548618c66)) (q (w 0x53c006814c90c7 0x53e3968016829b 0x1722396c2d30659 0x1fba432c4fd09fe) (w 0x3e2433c7bf0b4e 0x1c5400b48698182 0x17a430c47158e92 0x21ae15483868c33))) (q (q (w 0x87c187486d86ce 0x12be25783ac90df 0x180a347c6910d1d 0x169c3ea45e78bce) (w 0x1c8c10646038f62 0x18ec1cc47238f6a 0x13f427f85ca90e3 0x1f8c39c820c90e7)) (q (w 0x1d742d387688e73 0x1c0c2d387108fc7 0x7e42f1860c90eb 0x5c02782948bc7) (w 0xcec19b80c70612 0x3a40c7460d848e 0x162243cc13d10ef 0x15419b487b89fe)))) (q (q (q (w 0x213c1be487d8672 0x1dfc2d2877c90ff 0x1ec42d587d29103 0x220e27685308fa7) (w 0x190a442c4cb0ba5 0x1a4432646438d26 0x22262138470910f 0x15d2445c6450c01)) (q (w 0x5ac06c488d8a92 0x1ed20b5c3010896 0xa52180c7e10b4e 0xd1437b488f843e) (w 0xe542874891868e 0x20140c04893871e 0x112c0b080d8912b 0x1c7c00b444b8176))) (q (q (w 0xbdc06c471f8f0a 0x13e427f858685ef 0x22661298290912f 0x19e244dc3c30aed) (w 0x125c3e045e58bca 0xf2233cc6e90fae 0x1a4c33443c98a2e 0x103e1d9840e8d27)) (q (w 0xd2c3e0c245065d 0xc9410183208faf 0xc9614f837e8643 0x19a244ec23d0aed) (w 0x227e1bd86698ff6 0x22861008207063d 0xdc2451c5fb06f5 0x13f42a948a585f6)))))) (q (q (q (q (q (w 0xbcc17d8338914f 0x22ae316837a9153 0x22b61bd88390659 0x15d2457c6890ba9) (w 0x91414148b1852e 0x22d629b85709167 0x204e13f881306f9 0x17562eb85d50005)) (q (w 0x18522ebc26704b9 0x188e31188b78d22 0x1d0a41cc839065d 0x18a23a1c769048a) (w 0x188434645e98bd2 0x15402b85348c53 0x14402985349173 0x1ea621087a89177))) (q (q (w 0x1a9a45ec53f0b91 0x12ac25748bf8842 0x230622385a0895f 0x1894461c67b0cd9) (w 0x9a41378290918b 0x23261178290918f 0xcba465c2450a45 0x19aa462c523118a)) (q (w 0x145c2b848cd8d22 0x19ae45b866a919f 0x190245bc4490b9d 0x15dc3bd46418d12) (w 0x1d0414f86b091a3 0x16fa3a0c27b0542 0x106c3bd48d38a72 0x235e2b4840c91ab)))) (q (q (q (w 0x235a46cc34b0dbd 0x106c3504097812e 0x9bc1b748d78ef6 0x2376169830e91b7) (w 0xeb246fc201064d 0x80416648e1887e 0x95c14a42cd859e 0x1b0435d8016859f)) (q (w 0x1b0617d83868d77 0xe6400188af0c75 0x171418185a2915f 0x7ee0fd801691c7) (w 0xc8e1c382350645 0xcf2472c07d0321 0x106c3dc48e785c6 0x23ae2f4832c91d3))) (q (q (w 0x23b63d781270dc9 0x23be03e81cb0321 0x131a43fc87f09b5 0xc3a262c4c5074e) (w 0x11242c344c785c6 0x13340e3887891e3 0xfee1fd80ac91e7 0x136a441c55f1105)) (q (w 0x23de0be88f5901a 0x120624383f30901 0x163247cc0e102f9 0x1a442fe48fb85c6) (w 0xcb442c817e91fb 0xcba47fc347034a 0x48447c890190b2 0x24161a6837a9207))))) (q (q (q (q (w 0x160e17c85830b41 0xce22a9c3f90aa5 0x23f43264907828a 0x4b423988010c9b) (w 0x24262e884e291fb 0x10962148425115d 0x10a623484670759 0x119e1e7812308e5)) (q (w 0x11bc336867b0c9d 0x5f2327c3cf0a4a 0x232414a466d8242 0x11c442984da8cf7) (w 0x242e0e281929193 0x642486c2e30b11 0x7140c6490f826a 0x142a489c07d1223))) (q (q (w 0x102a48ac21b0a32 0x18fc1cc440b8ba2 0x245e016850a8c7f 0x16fa48cc5610ba5) (w 0x76c27245fb8bf6 0x2476406817c9237 0x247e33086371209 0x138a490c34b0659)) (q (w 0x39c0be4923832a 0x198c344863a924b 0x157c2e9463b8732 0x1a2610d850a8cc7) (w 0x1424285802d0769 0x24a61d9850e924f 0x205e28488170a1d 0x24ae12083cb0a65)))) (q (q (q (w 0x11ca496c12d0661 0x18f41cc492f825a 0x163417c85a28733 0x654484463d8b0e) (w 0x24c62ab85d29213 0x192a328c65f0ca1 0x12ac2e4464b8ff6 0x197e48f84da8957)) (q (w 0x14c4297805907bd 0x247e25a85c88ff7 0x24ce271844509c9 0x64a49ac4cb09c1) (w 0x24de2e8818f009e 0xbda49cc07102fd 0x7b411240bd817a 0xbde1c98432844b))) (q (q (w 0x13ba219c4ff0b41 0xe3c1da44ef83e6 0x9660f78258876b 0x96a12ec1ef04b9) (w 0xe441ef425b83de 0x167e27f859e87bf 0x20ca174c1f105d1 0x13fc2d145a189fe)) (q (w 0xf8e1c883e28b47 0xf822a8c4fd0aa1 0xe441ee43e18722 0xf961c883e487bb) (w 0x155228dc4fb0a35 0x13f42a7455589fa 0x20ce0f888368a9f 0x230204bc4d3012d))))))) (q (q (q (q (q (q (w 0x7bc2eb483789fe 0x160e27f85828baf 0xf4a460c44911c5 0x13dc2cb43898712) (w 0xb560f482d487a7 0x14ea29ec4f50a79 0xe2c215453b89ea 0x79e0f382108857)) (q (w 0xf220f5c1eb09d5 0x13344774211875e 0xb3e04782ce8793 0x1092275c1e90c35) (w 0x7f4306438b8716 0x165e2ef8002884b 0xa2efc5e10005 0x176c00145d98bb2))) (q (q (w 0xe2ee80028bb7 0x7e22eec60703f1 0x182c0fc45e18c12 0x17de34885f683f3) (w 0x17e22fac6850be9 0x1a2c2ec45f98c72 0x178634585e08bb3 0xa2edc6810bb5)) (q (w 0x19542cb40038cee 0xe6632a83988b2f 0x177a303c62b0c3d 0x7b400b45df8c56) (w 0x7fe0ff801683db 0x5a0f9c1f3002d 0x7c400b41ef83de 0x7f60fe801683e3)))) (q (q (q (w 0x5a304c6f9002d 0x1cc400b460b8e66 0x186e36c80168c1b 0x5a30fc737002d) (w 0x1a6c00b462b8e5e 0x26004820c802f 0x832007c00f0419 0x1c6c10640138026)) (q (w 0x13cc1c681ea841b 0x53e3c9814e83d7 0x160a1c6c4f909dd 0x13fc46044ef8882) (w 0x7ce1ca81f28b07 0xb3a106c7930419 0x1bfc30442cf8ac6 0x182e3cc860a8c13))) (q (q (w 0x186a306c7970c19 0x1e7430f461b8dc2 0x18ae3ca862a8c3f 0x240a00bc6a3002d) (w 0x32c17b4639832e 0x19de09389208cab 0x7c2340c30b1065 0x23e2342c00f0012)) (q (w 0xd141bd468b825a 0x1a6e02a825a8d23 0xcf419c826904b5 0x1b6600680c90d47) (w 0x163237cc43f11e1 0x5fa220c5890882 0x174a37fc4051116 0x15942e9471b8ab2))))) (q (q (q (q (w 0x15dc13988a68e5f 0x193423a47318ae2 0x173413b85508e67 0x4cc19c4737923e) (w 0x39407185de8f27 0x3941c547998302 0x16fc3c684728717 0x222e1a58497024e)) (q (w 0x230607a80f303e5 0x203a471c365070d 0x119a28ac5150a26 0x31417b48ef892e) (w 0x12ec0eb84e291e3 0x247e028825a9207 0x2004490c7f51155 0x108c2c5493b868e))) (q (q (w 0x24840be493d85a6 0x25063268470927f 0x5ca322c6450809 0x9b42aa494381aa) (w 0x9c0f649458a6a 0x14ec1cc8672928f 0x252604181928a77 0xe1a4a5c19f11f1)) (q (w 0x24624a6c2bd06a2 0x125c23849198996 0xc0c2e7494f8246 0x254e1f9852e92a3) (w 0x21fa4aac5190ae1 0x13041d649578366 0x256e2e78959897e 0x16e24aec1b906f5)))) (q (q (q (w 0x145c284495f8a72 0x258e163838692c3 0x20224b2c3c10ae1 0x13b431e48098abe) (w 0x25a6276852e92cf 0x166c2c4496b8abe 0x25be0ea838692db 0xf5e2a083d70a5d)) (q (w 0x147a41ec5571079 0x136a1f3c3ef07ce 0x136a1f7c5bd108e 0x25ce1bd8971909e) (w 0x25d628783c10a15 0x1fea4abc34512ad 0x1fee276896907e6 0x1b624bbc1390675))) (q (q (w 0x93c2aa40cb8196 0x20f236cc5350a5e 0x25040be49798a2e 0x12c425683ac9283) (w 0x12c642385be895b 0x142c284802d0449 0x25ee2a08570908f 0xdea4bec63706fd)) (q (w 0xd1c1be497f868e 0x151c1ae85ce9303 0x2616170830e9307 0x261e1ab82d70671) (w 0x151c4c4c36d0b9d 0xb2613382c89317 0x16f24c6c34710fd 0x93c19b48a39146)))))) (q (q (q (q (q (w 0xf0c404498f85c6 0xb8c40343bf877e 0x18ee31d81ea900f 0x172a4c8c2e30671) (w 0x19542c449938a96 0x6fc0c846558b0e 0x9b412c408b8116 0x150c15f8574932b)) (q (w 0x5fc08f8798932f 0x266e09681829333 0x19f61cc867d07a5 0x19f2328c65108e5) (w 0x16fc2dc82f10872 0x16e6173833c85e3 0x4b4239864d0305 0x267e1698588933b))) (q (q (w 0x1432494c2231251 0x9624d0c2230766 0x133c39743db87b6 0x26961d385509347) (w 0xcba4d3c0f3031d 0x166c2e6485590aa 0x12c625884da9353 0x146a4d5c0ef0325)) (q (w 0x11c24d6c3c30472 0x13b440b49af824e 0x26ce11082929363 0x9fa4c6c48f1319) (w 0x128432f49b58482 0x26de27685348cbf 0x177a4dcc46512e5 0x17724ddc1290256)))) (q (q (q (w 0x26024dec2990536 0xeb241cc3471072 0x14f24dfc4bb096e 0x12444ab49c187d6) (w 0x270e1a0837a92af 0x271614c829b03f1 0x1c524e3c2f50679 0x1c563a78013001e)) (q (w 0xcea4e4c13b0675 0x124446449cb86ae 0x1c560048714939b 0x111e223843d0b0d) (w 0x111a4e7c0850525 0xab414849d189da 0x1036267840c93a7 0xa524eac2f50b99))) (q (q (w 0x142a2ebc2930bae 0x70c0c849d7842e 0x23c24ecc4cd0266 0x214c237443d887a) (w 0xfd41ef446f89b6 0x1c52429c5350a62 0xaec47147158e9e 0x238e17383388e9f)) (q (w 0x2ee0ba80bb02f1 0x23c64b484ed1289 0xcda4a2c217051d 0x1f5a4b4c33b018e) (w 0x48c0bf49db824e 0x1f5c31488d293bb 0x83c14046298696 0x30c01281f093bf))))) (q (q (q (q (w 0x278e156857493c3 0xba24f2c0c303e1 0x279e2c6858705f2 0x27a614a80550bad) (w 0x1d724f5c41b0d55 0x27b619f83470672 0x27be0f781ed0529 0x142428782330449)) (q (w 0xd140d7837c844b 0x103e2b2840e93e3 0x265629a89950a5d 0x14324f9c66b0a45) (w 0x50c0c849f58786 0x82427e88628287 0x17b402f486389fe 0xa428749f78bb6))) (q (q (w 0x3cc42549f9804e 0xebc4fa49fb81ea 0x15342e749f58aca 0x14c41fa85348a9b) (w 0x1cc03c869887eb 0x1c0403786a493fb 0x48437149fd93fa 0x136a4ffc75b0e02)) (q (w 0x150c2984a018942 0x105c3cf4a038aae 0x1bf2503c7b9140b 0x182a504c76f00f2) (w 0x182e3ee800f0012 0x282e15782a90011 0x1d8c00780090e2d 0x28360a2833c8e2f)))) (q (q (q (w 0x283e07680930325 0xa3a508c5670521 0x3c00481ef03da 0x105c3ed4a13841a) (w 0xa3c0278946942b 0x106434f49478522 0x1c5e0098716942f 0x284a4a3c969128d)) (q (w 0x251c19d4a138026 0x182250cc247128f 0x4c3848009001e 0x112421946098e12) (w 0x106c34c44498b96 0x3c00987188e13 0xc3a50dc7770012 0x278a50ec21d01e2))) (q (q (w 0x11042d04a1f8aba 0x24c38c4a218b12 0x28962ae828e9447 0x7ba511c08f1445) (w 0x157414982490126 0x1c62513c2ad144a 0xce2514c13d0282 0xba515c33d04d2)) (q (w 0x25d41da402f8766 0x28be276850e945b 0x2512518c2fb066d 0x11244c14a33846a) (w 0x2522224c35d0a8e 0x10fc17b4983838a 0x22de45b8432946b 0x175a51bc0c7061d)))))))) (q (q (q (q (q (q (q (w 0x1fa251cc2950496 0x14c251dc7ab0836 0x158c1258a3d8a8e 0x91c463833a947f) (w 0x28c61798a309483 0x1ea22cfc8b70b3d 0x124437b47a98832 0x71c0c946f7891e)) (q (w 0x156c2bb48b7899a 0x290e29f85728ab7 0x199e2f1866703d5 0x24c044808f002d) (w 0x1ac620b86b0948b 0xf86243848107c1 0x1aca240c56310a5 0x291e3d584878832))) (q (q (w 0x1bdc37384a10f95 0x644028833a8def 0x278419c4a498282 0x15424f0ca490322) (w 0x3a40c64a4987f2 0x9542404a4b827a 0x20662b188188903 0x1f42526c2550a69)) (q (w 0x1a9a3d1c7a313d6 0x27ae3cf87d18832 0x1ac63d486b10d49 0x1bdc33c47a38f46) (w 0x238c064858a8cf3 0x172c52485cc8f53 0x11f623e8a3491c7 0x26ca524c4c905ed)))) (q (q (q (w 0x8544e74a4f93f2 0x940158292842b 0x280a528c5d10057 0x9cc1474a538496) (w 0x97252ac5d104da 0x28cc52bc29300a2 0x8d4118820114b3 0x27261af89c894b7)) (q (w 0x254629f89511179 0x15d2467c559119d 0x106434c4a5d8ab2 0x298617d85cc94bf) (w 0x11ca531c3cf0e09 0xdac2e64a65879e 0x8f41e1851a94cf 0x79c0fa82d494d3))) (q (q (w 0x2dc2cb86110c3a 0x9fc195832f003a 0x18b4405862104fa 0xcba05bc24506f2) (w 0x202c310827f0082 0x9141bc80b70c5a 0x2de12285208083 0x7d628582390525)) (q (w 0x165e1da800705ed 0x18461ef80050769 0x2b230ec23d0a15 0x145c1d640ad852e) (w 0x102c2044a6b8a82 0x1da423086bc8813 0x29b613b85748817 0x29be22e84610d91))))) (q (q (q (q (w 0x29bc368845f0fa9 0x1ec423286c494e3 0x3cc51b89a694e7 0x29c453987bc946f) (w 0x223e2b3888e94e3 0x1c3253ac051051d 0x158c2e94a77882e 0xd941b0860894f3)) (q (w 0x29d653a829294f7 0x173c02483fd00d1 0x139253ec17302f2 0x23c44c4a7f8852) (w 0x13e410b8a129133 0xcec12989e49503 0x159c2e949e58672 0x2a16254883e9507))) (q (q (w 0x2a1e31f80750bbd 0x138a2cec59d0759 0xe541c64a898396 0x154e27e8552871b) (w 0x29ca1ebc55707ad 0x16642554a6f94de 0x22e269808a8957 0x1a12487c4d1121d)) (q (w 0x159c4a246858026 0x260e0768982928b 0x1122521c5571485 0x13f45354449840e) (w 0x18f644b863c94d7 0x25ea27bc4f70cf9 0x159c4d9467d8aae 0x274002809e912f)))) (q (q (q (w 0x14c402c83de813b 0x834342409f8a5e 0xb9e17387a88d0b 0x1fea3d4c55f11e1) (w 0x6e44dc47fb8abe 0x25ee2af89b091e3 0x162238bc7630e2d 0xed24d8c4410b46)) (q (w 0x245e40484ed122e 0x1ad21ecc3d90819 0x1b8a206c7ad0832 0x9724d9c6970832) (w 0x26e61478a7504da 0x222a539c3111425 0x13f404f4a8b879e 0x2a3e27c8a8d8752))) (q (q (w 0x2a4627d84fd0ae5 0x15d2549c9b90ae9 0x4bc4d34a958aba 0x3cc172830e952f) (w 0x2a6e29c85209533 0x146a54ec1ad0dbd 0x1eaa54fc50b12ea 0x13442e94aa18832)) (q (w 0x2a9637c86549547 0x962553c0ef031d 0x2aa6298852f00b2 0x25ac02c826704b1) (w 0x113406b4aab9106 0xf2402480aa81af 0x3d44f7444d80fa 0x2244174aad81e6)))))) (q (q (q (q (q (w 0x2abe25e85cc905f 0x2ac629883f50aa9 0x3c4f7c01313dd 0xaa4157820d1416) (w 0x3c009861e855f 0x2ace3f08a0b8012 0x1492287ca2d0a1d 0x152c2ba4a2d879e)) (q (w 0x2ade060814a956b 0x1aa55cc4c90905 0xd3c5094abb87fa 0x30419c4abd86a2) (w 0x2b0634d8338957f 0x52a561c5570ae9 0xce419b80cb049a 0x2b1e1718a20958b))) (q (q (w 0x2b161718ac50b15 0x264a564c54b0b9d 0xcda4c9c54b0b3e 0x4c0f94acb84da) (w 0x2b3627c8009001e 0x7b2567c2d70d09 0x125c3e44ad18026 0x15c0a54ad38dea)) (q (w 0x221202bc9690676 0xe7436c4ad58ad2 0x10221cec3950722 0x4742ef46d98a0e) (w 0xae4148411d823e 0xd6c5674ad78aba 0xa5256cc33d0676 0xb8c19b4adb810a)))) (q (q (q (w 0xcd609b833495bb 0x182256fc59f0b95 0x10ca570c2fb06ba 0x26964718adf134a) (w 0x14d21d8c3b10811 0x158c45d4ae38ac6 0x9cc56f48199032 0x86c28749a5934a)) (q (w 0x2b9e2b2888495cb 0x28ce5188a331599 0xde2574c1c309c9 0x4c35d486190c2) (w 0x1b2c00486cb001e 0x293e2e88a4e8d97 0x4c00780090c55 0x91c4b447d98fb2))) (q (q (w 0x4c00481ee95d7 0x2bbe56689b095db 0x2438f4af1862a 0x1c7e3d38013001e) (w 0x208c579c1210dcd 0x27cc4164af582fe 0x13f42b849f3848a 0x9144624af789f6)) (q (w 0x2bce0968af2918b 0x284a47ec3cf11f9 0x16943054af99522 0x4c004872895f7) (w 0x6b434a4afd801e 0x1240344aff8362 0x1b52580c17902e6 0x1b72581c127025a))))) (q (q (q (q (w 0x68c3554b058246 0x20844114b07833e 0x3c00b4b0984fe 0x1f363e68afc9617) (w 0x2c2257ec0130c15 0x540a94b0980de 0x7241c34b0d8022 0x28f61278a3c961f)) (q (w 0x2562588c025031d 0x1bc44a4b13919e 0x181c33f4b15853e 0xb5617782d507a6) (w 0xf4e2d685af0f75 0x181e3a0869d0ef5 0xb2a2fdc5fb1061 0x14e405b467f846a))) (q (q (w 0x12ec3c484288d3b 0xba258bc7b50dca 0x8dc1654b19801a 0xe1a11bc0af0156) (w 0xc2414742cb856a 0xe7c31e4b1b866e 0x162a1cfc3950726 0x14b412d4b1d85c6)) (q (w 0xaec1c3452d8ace 0x21160e38844963f 0x11ca46fc20711bd 0x15841ec485590aa) (w 0x15862d387ae87b3 0x1cb41874b21825a 0x1fd4310817d01b6 0x270c193862d0462)))) (q (q (q (w 0xc840d082eb0682 0x402190c37501f6 0x18fc2f883bd019e 0xcbc02185df0baa) (w 0x1fd431085f502fe 0x18c4248848d0916 0x6841bd88f10c5a 0x203a021c0df01ba)) (q (w 0x16d419383bb044e 0x122c2e6858f05fe 0x197426d8489091a 0xdd431886350d06) (w 0x15dc28987b8819f 0x144411681f90732 0x122c2e6858f0b6a 0x1e1c2e88489091a))) (q (q (w 0x40614b87210f66 0x26f42f782a500f5 0x1142ea85d90bba 0x5fc49780dd01be) (w 0x195c302885102fa 0x1160d084db0cc2 0xa4c2ea80750e79 0x37406f806d0bba)) (q (w 0x5f40bf82270462 0x1a1c17f8605064e 0x11424481010b9a 0x1efc067837f052e) (w 0x174419f83470686 0x10040d080fb06ea 0x11639087b30f0e 0x1141bd80430ff1))))))) (q (q (q (q (q (q (w 0x1ecc39087b10f5e 0x3ec53781a10f0e 0x2c84190817b09aa 0x2abc37240438b4e) (w 0x1161a383450f7e 0x295203dc5ad0e95 0xd0402040cf843e 0x2a7a07dc5a50b52)) (q (w 0x96413e8201041e 0x25ac44180590482 0x40613d84ed0abe 0x7e6096806f02fd) (w 0x212a116c2451611 0xc8650782a58262 0x63a1ddc2a50321 0x144e381813313c2))) (q (q (w 0x16a615582b10e45 0x16b624e84990c7d 0x199a2ecc58f133d 0x16462dd85910b2a) (w 0x9f413f801d03cd 0x165604489d8803b 0x18ea2eec2db0671 0x127424c857d083a)) (q (w 0x18bc34788d30b76 0x14522bec53906fa 0xd242b682430b26 0x179429083e70b76) (w 0x18bc31986930d1e 0xd1c41885fb0c5a 0x4dc42542438a72 0xf9e4ba83ac8693)))) (q (q (q (w 0x5f228ac12f10ed 0x2341ec452181b6 0x105c210879f0d4e 0x169427687ba87b3) (w 0x2240c845938f7a 0x17c64fc850e8bdf 0x1c0a2fdc4a10dc9 0x5fa318c7af025a)) (q (w 0x4c4472463b80f2 0x228c2d989728ccf 0x1a1e09585d48b67 0x15d2396c5410ae9) (w 0x484372474b94d6 0xacc1568722901f 0x21de2a189e29063 0x1ee2451c90314fd))) (q (q (w 0x228c37248e5882e 0x6940cd87b10d4e 0x1e243da81950352 0x1b924b9c1a10d8a) (w 0x6d40d786c50a2a 0x24c04786a71096 0x63228ac1950112 0xbda4cfc0e9025e)) (q (w 0x1ec24dec58d0882 0xc8437249d98832 0x3040da81af0d8a 0x14540ca81930322) (w 0x278628085768643 0x1c8a52ac41b0d4d 0xc743914a6b86ca 0x74418d838706ca))))) (q (q (q (q (w 0x29fe036829294df 0x29aa452c8c71149 0x106c3cf4a6b86c2 0x2c2626687b0955f) (w 0x15da590c0890d4d 0xad44b745178a2e 0x1e7c4ec86a692df 0xdac1b6872293b3)) (q (w 0x2c9621484e69647 0x119a231c4630c7d 0x147c3db4b278c9a 0x14dc27483cb0a4e) (w 0x2c8c4d487228a4f 0x162429385c89353 0x2ca62a587228a4f 0x212a475c8eb0cc1))) (q (q (w 0x3a44264b2b80a6 0xc82426c18f0322 0xeea190c1bb1612 0x212a1ddc99f141e) (w 0xeec426808f025e 0x296a1ddc1bd141e 0x213611e855d1486 0x134c3cf4a0f9652)) (q (w 0x2c261b387229487 0xa841a3857d0d39 0x1a761e788c48afb 0x22c4c1812f0549) (w 0x6ec37286c50d4e 0xa9626981b30372 0x15d444d83f90759 0x226e163855a87f3)))) (q (q (q (w 0x281a094c1290d0d 0x14fc56146878aca 0xa5c15087b91587 0x2c261b18b089653) (w 0x157c276859907cd 0x111622283f887cf 0x20e2410c82104fd 0x223c09482970482)) (q (w 0x143c4fc8019149e 0x87c3ae87210f0e 0x26ea094c5671056 0x1de0be818100ee) (w 0x642448b2b0909 0x90408d89bb111e 0xb942c2883b065a 0x1dc06d830f05a6))) (q (q (w 0x104c2d688710252 0x1ebc54184cf0f3e 0x87c247849d0932 0x18b43fa86210b66) (w 0x1ecc3c381a906f6 0x1d741a387b10e42 0x26aa00cc82b0f7a 0x16cc36281950a2a)) (q (w 0x2a8c3d7848f11e2 0x1d741a387b10ace 0x64381882b0f7a 0x224155829280ef) (w 0xc3c17986a70e46 0xc642d9821f0642 0x123c47886c501de 0x1dc2e884d10f5e)))))) (q (q (q (q (q (w 0xd1c3d880190e06 0x6641587bd0eba 0x1c6c3db857d0f71 0x1d743d987870cc6) (w 0x18b434980190e7a 0x1efc1a381a906f6 0xe2203bc7b10eba 0x841418405048a)) (q (w 0x4ac4dd8641003e 0x5fc0c085ad10e2 0x133c3cf80790826 0x123c24e84990f5e) (w 0x202c32180770b66 0x6a41bd862d0fea 0x1ec439087b30f0e 0x1cf43de875d068e))) (q (q (w 0x2152010c7bf0032 0x1c6c3dc4077879e 0x198c3db80410542 0xd1c18387210f0e) (w 0x1cf4415857b0eba 0x20c42541298032 0x1942190c18d1226 0xcb44ca86270796)) (q (w 0xb94190811b0262 0x1d742c98a2105a6 0x193a1c4c82b01de 0x288406684e90846) (w 0xc8424cc2e501a2 0x9141e788550236 0x1b9435383890f6e 0x16cc0ca81b30376)))) (q (q (q (w 0x123c47886c501de 0x134c268879f0f5e 0x8438181290ba2 0x1ec441580190e7a) (w 0x1ef43ae87bf068e 0x862d287ba8033 0x143a00cc7bd0032 0x13c425412989da)) (q (w 0x1eec2d287bc8643 0x99c13985328713 0x14ec122832a893b 0x10e427b81f705de) (w 0x1a3c2df85bd07d6 0x18b431783b90c42 0x123c1a3837d131a 0xb1415f872283ef))) (q (q (w 0xee615588be85df 0xfae0368241111d 0x1ee221cc065015d 0x643b844f78ab2) (w 0x1c8c2a589e28033 0x208c1f5832e8a77 0xbec2e543eb825a 0x21322c2c59b0afb)) (q (w 0xbfc2be46278566 0x14fc50f87230afb 0x1b1423b80428c83 0xbec189858b0b9a) (w 0x20ac3ae82ff05e6 0x1ef42e9853b08ef 0x283c2ba453b8c4e 0x1ef429d80208c87))))) (q (q (q (q (w 0x25a29dc7b90e06 0x12243cf87bb0a4e 0x197426d84190b4a 0x18b431a8a710d26) (w 0x1a9c17f82f30626 0xa5c15c883106fe 0x25e41587bd0f62 0x190c2c2821f1371)) (q (w 0x8441586270c82 0x1dc429d87bd012e 0x1c8a04bc7b90032 0x1ec411a84770772) (w 0x28121dcc0210ba6 0xee4293c70309a6 0x1c8a1dcc7b10ba6 0x1616189853b8632))) (q (q (w 0x11de3de84770041 0xc6436283d90085 0xa3c12584770e46 0xee43d8875d043e) (w 0x149c41585d30f7a 0x1c8a021c7b10ba6 0x134c155870308ee 0x1084541879f0d4e)) (q (w 0x212a1dcc7b1082e 0x16041878a1d01d6 0xe3446f82690b96 0xa3c4dc8a9f04ba) (w 0x20ac52d821f14ea 0x1dc40218a5b0772 0x1cf404b856b0032 0x1c8c13789928087)))) (q (q (q (w 0xee611e8688812f 0x13b41ecc2d912d9 0xcbc495847288ef 0xdf4316862110a2) (w 0x1ebc47686e5068a 0x1e243da84af12b2 0x1dc414b88cf0912 0x1d744a88ac30a7e)) (q (w 0x2aac56145278032 0x146441e46278a7e 0x2b0c13d8627012e 0x25e00c80430a4e) (w 0x1e7c44183db12d5 0x17942b684170a6e 0xf9a1edc27b0c66 0x173c2e683e78a8a))) (q (q (w 0xcfc1a286e512b2 0x25d428883db06fa 0x1ed4391821b0a16 0x13b4150875d0f12) (w 0x207a1edc82b08ee 0x90413e880b0c5a 0x151c54f8883041e 0xa8427683db0402)) (q (w 0x1ec404b80210f72 0x1ef402180190ee2 0x1e1c19f8040812f 0x1d7441583070e42) (w 0x149e4be867087b7 0xf6c2e58537016e 0x1d742cd83d909d2 0x2da1edc57b1056))))))))) (q (q (q (q (q (q (q (q (w 0xdf43168693116a 0x14941f4853c8c4f 0x185446683e9816e 0x178433a860f003a) (w 0x13a431383430bc6 0x89c28c821b0a16 0x1e1c07d83db0e46 0x16dc18387210f66)) (q (w 0x20ac3ae82450f7a 0x2c4c37240fb8ad6 0x10419f83450b9e 0x1e1c2bd80fb0a96) (w 0xc1c3c487210f6a 0x1ef4010875d1056 0xcbc09284ea81f7 0x230c1f441258656))) (q (q (w 0x1b9433a81250c4a 0xf641b585e309d2 0xc1c39087b305d6 0x1d7412285b71056) (w 0x152447041258af6 0x4942c585cb0b9a 0x227439182d90b36 0x15ac41587890f6a)) (q (w 0x16641d641258a2e 0x25642e785cd0a92 0x1ed419f83450dca 0x2ad409242eb8f12) (w 0x8428b875d05d6 0x3ec14b829b0532 0x10207dc7b70f7a 0xdfa092c2a10b4a)))) (q (q (q (w 0x7440582eb8c5a 0x7612285e10c1e 0x14941d783cb0811 0x2a7c2e784e912b2) (w 0x1e7c036820f0a6e 0x105c416827d053a 0x18cc40586930bca 0x74113837f0c5a)) (q (w 0xa8412287890f6a 0x1b941a08343067e 0x1ef43dc8125068a 0x1c843ae882b060e) (w 0x1edc07d87870f66 0x643d88771012e 0xc64591401d8086 0x8742d482928087))) (q (q (w 0x634098884b0626 0x25e0778089133e 0x14fc2e7897912b1 0x10c47287890f6a) (w 0xcc207dc79f1056 0x83c0c6811b11ba 0x914416827d00da 0x64c4c18320844f)) (q (w 0x3bc1838a971092 0x9f6467895a8327 0x89e30c85e9044d 0x148c29b827d11c9) (w 0xa763c487b50ce2 0x15244ac89430759 0xcbc13e85170236 0xa5c15083770f72))))) (q (q (q (q (w 0xf3c14e85e9044e 0x1ed407d87b7048a 0x10c077875d0f12 0xa943cf80970e7a) (w 0x1a9c0c984d10f5e 0x1b940dc86c50376 0x1c0c41581950366 0x1dc400e87b10352)) (q (w 0x156434340198032 0x24c200cc7b10032 0xfac3d7401d8992 0x1d7426684c90e06) (w 0x1fd431085d31056 0xd1c00c897f0c5a 0x1cf43b8875d0f7e 0x25e490817e8087))) (q (q (w 0x1ebc381812d00f2 0x246400e84cd0f3e 0x1d741a380190e36 0x16c42b6401d8ee2) (w 0x179408085370b76 0x18bc319880b0d1e 0x1ee415089810c5a 0x1dc43ae8347003a)) (q (w 0x1324318401d8f7a 0x22c402040fb899a 0xc1c39087870a6e 0x1dc43ae83471056) (w 0x1d7407d85d28203 0x164405b41938032 0xa6c14c88c30d1a 0xcbc41c86250c42)))) (q (q (q (w 0x4040c98245068e 0x743db81250f72 0x1c843d987870af6 0x1d741a3882b060e) (w 0x1efc02187bd0ee2 0x139200ec7bd0042 0x208a021c93307f2 0xbcc2d4410180f2)) (q (w 0x1cf410f8293061e 0x1b403c80db0d4e 0x1fd441188011272 0x1d743d7879f1056) (w 0x133438187711156 0x1324265875d01f6 0x26a20c9c5d30032 0x14fc2a5802114b6))) (q (q (w 0xac452a42278f7a 0x1ed44d483e71372 0x84415821f0f12 0x20ac11387b9019e) (w 0x11426587bd0f3e 0xd1437284bd0b9e 0x7400c87710eba 0x89e2e98193067e)) (q (w 0xf9a13ec3cf1195 0x9f43db8b2913be 0x17f430088cd0c2e 0x1e42d2817f0f76) (w 0x173c29b82270e7a 0xd1402286e5097a 0x1ed43de8193067e 0x3ec00e87710f12)))))) (q (q (q (q (q (w 0x132c3cf84cd0e06 0x642e984c90f5e 0x25e442d401d8eba 0x1cf409287b6808b) (w 0x1c843c385670abe 0x1d741a3882b060e 0x1dc400e85590f72 0x9f20c9c7bf0f7a)) (q (w 0x12f42e785370a4e 0x49419f83450dca 0x157c3db85650f3e 0x15643dc85670e7a) (w 0xc1c39087870f7a 0x7400c87711056 0x89e3ae87af0326 0x13da14ec5670039))) (q (q (w 0xa74152c73d0542 0x89e113801d0ee2 0x148a14ec5670549 0x202c349882d0806) (w 0x173c29b837f0c5a 0x15943cf8125067e 0x1ee42af87b7048a 0x1e1c2b3873d0ab2)) (q (w 0x20ac183875d0e42 0x6411384a7003a 0x4963b887bd0326 0x4920c9c1db09c5) (w 0x7600e8771053a 0x2ca092c8850031 0xa7615c8227822e 0x15042ba8aab0041)))) (q (q (q (w 0x188c19742a58f7a 0xa943db8245105a 0x19c14e873d00f2 0x6543c487b50852) (w 0x4943cf87bf068e 0x66c372875d01f6 0x69435381a10d8a 0x743b884cd0e06)) (q (w 0xbbc28b41258032 0x12dc25d83ad0626 0x1a9c362812509ce 0x66c0d281a10dca) (w 0x1ed42e984cd0e06 0x65400c882b0f12 0x1b12092c771003a 0xeb4152c1ab108a))) (q (q (w 0x12a425184a50dca 0x25cc49187030643 0xcc63c487b50992 0x1e243da80431245) (w 0x1cf2021c297032a 0x150414e87b70d3a 0x1e243da842900ce 0xcc43d781950eba)) (q (w 0x15d429b8771003a 0x145c1d6429d8032 0xa7427384b70976 0x68437286a70d8a) (w 0x1c0c3cf819b034a 0x10c26684cb01f6 0x1efc1a38125052e 0x6543ae87890f6a))))) (q (q (q (q (w 0x10e3b88019003a 0x12f442d82a50dc9 0x1ed44b989230e06 0x8e459140fb8f12) (w 0x15242b885cf0aea 0x1b1425e84e70852 0x1c0c0cd81a10dca 0x1ed402180fb099a)) (q (w 0x65400c87710f12 0x2c5c2724043803a 0x1e243da832081f7 0x16a2092c9730e06) (w 0x10a403382270626 0x20ac3c487b509ce 0x1a9c0cd86e5032a 0x1c0c0d086c5034a))) (q (q (w 0x7400c85d3099a 0x9bc0bc429d8ee2 0x19c113867f0226 0x1ed414e84e70852) (w 0x1b9402181950f12 0x1b140d286a70336 0x174c26687030342 0x44e3b8801d0032)) (q (w 0x13b427482430f6d 0x168c2d287bb0caa 0x1c843d987870f7a 0x1ee4264875d0f7e) (w 0x44c25b83130086 0x66c37281a10d8a 0x642e984cd0e06 0x10e415801d0ee2)))) (q (q (q (w 0xa5c05980650a75 0xeb401b83130086 0x1b1408984b70976 0x6940d086e50d4e) (w 0x174c26687030336 0x1dc441587890f6a 0x10e00e81950032 0x1c0c36284cd1089)) (q (w 0x216c372819b0356 0x1ed40218113097a 0x7400c87710f12 0x6400e89090087) (w 0x1ee415088608227 0x54451b820f0ab2 0x1cf407d8155068a 0x24dc45b806d0a2a))) (q (q (w 0xc1c3ae80ef1092 0x25cc38181951056 0x7402185d1024a 0x1eda07dc7710032) (w 0x1ee415082430b26 0x13a42b385590e7a 0x1ef42d287bb0c7a 0x2a5c25b87bf05ee)) (q (w 0x1b140d586e5097a 0x1e1c089812501f6 0x20ac3ae87210f66 0x25cc38181950032) (w 0x743b880430ba2 0xfc13289f68033 0x16fc06e80df07e2 0x1a3c3368159065e))))))) (q (q (q (q (q (q (w 0x196430285f90bd2 0x76090834b0cc2 0xc545358b1f0e45 0xfe41580190622) (w 0xc543918b09163d 0x10e41580190622 0x1fb207dc45d1541 0xb8c089c5a70b56)) (q (w 0x1fbc24787c8824b 0x90e24788f4844f 0x123c26d897d0cc1 0xa76129897684cb) (w 0x1eaa152c5a70f91 0x169c3bf43218b4e 0xd062d386b28663 0xc3a1bbc4190e3d))) (q (q (w 0x4c004800f03da 0x13521eccacf041a 0x87409d8295012a 0xd6c123842515b2) (w 0x2b64135817687b7 0x1fd40bf811b07d3 0xa7c037837f0c5a 0x2acc1ad83db104e)) (q (w 0x169c3f0879d0e22 0x1c621f5c1e3032a 0x2bac14e83db0016 0xfa21edc35b0eee) (w 0x90c3b943e986b6 0xfa408d813b02fe 0x11741ed882700de 0x1bf43c0877f1436)))) (q (q (q (w 0x6540f183eb0eee 0x3ee07d84da8487 0x198431b83250661 0xddc520882701f6) (w 0x6f426881850cf2 0x654121818909a6 0x20a41898319021e 0x9a41b9410f8682)) (q (w 0xcea121c339067a 0xfa613b83db84da 0x22ba1f5c8a90485 0x39407183ed007a) (w 0x46c0be817f02b2 0xc4c08982e30486 0x11643fa85f71052 0x197c316862f08b6))) (q (q (w 0x1c4448284a1069a 0x1cd43bf87ef0dea 0x7142d3879b0fbe 0xf60ca810f039e) (w 0x5fa087c21f0a1d 0xf430143ed8fee 0x27f426786a8807b 0x107c2d643f180de)) (q (w 0x115448e43f989b6 0x2502201c8c909b6 0x100e201844f08a2 0x1d4a22cc06f1085) (w 0x2b6a22dc5af0b56 0x25414a44a384aa 0x116614f8458894b 0x3ec26d845d0d65))))) (q (q (q (q (w 0x26cc250840c896f 0x48c47b440d896e 0x13de18b8828896f 0x133c3e4403d807a) (w 0x3ee26d80fb08ba 0x5760b3815d0671 0x574262847907d5 0xfae092882882cf)) (q (w 0xf627b803d02ce 0x6020b3c2210529 0x13de07084c580f2 0x145615882130525) (w 0x2bb2293c5ab0c15 0x52a29ec20d001e 0x14ca2b6c013001e 0x1744127854700ae))) (q (q (w 0x2ad22c8c4d3099e 0x48c2014593857e 0x3a2ddc4910b63 0x1f322f2c87d06ba) (w 0xc92305c35d06b2 0x18dc19246198c5a 0x1fa429f87e68c47 0x18be18c80088c4f)) (q (w 0x18c618c831307b1 0x1642319c35d1595 0x133c152459186ba 0x14a44de81128c7b) (w 0x173c09b826d04b6 0xd7c19c833710fa 0x16ec37a464182ba 0x190e26981950e22)))) (q (q (q (w 0x190a25bc491096d 0xfac31e86410b4e 0x180c2e8803d099e 0x86171802087d7) (w 0xcfc30989b5066d 0xa7c03780210b66 0x16ca31ec7bf091e 0x73c3728641869a)) (q (w 0x123c415863d0d4e 0x1ef43b881950f7e 0x18cc17f862e8c87 0x173c2e681371096) (w 0xb8c0ae833910fa 0x78c1af85a50f76 0x1c0c32187bd0f6a 0xfac3d884cf0f5e))) (q (q (w 0x57641584d3104e 0x5641be805d0159 0x2042fb862d067e 0x212c2fe87f510fa) (w 0x41c07880eb02fa 0x48c248819501b6 0x133c3d781cf0dca 0xa0a02ec4d30e06)) (q (w 0x130c1fd806d0c26 0x2b742cc824104ce 0x2b1408a820f0b9e 0x131c1ae86330b22) (w 0x1eec171805d0c62 0x20ac0ae81cf0b4a 0x1ebc38187bd0c86 0xfac3da87b10ee2)))))) (q (q (q (q (q (w 0x65426784d3104e 0x2b6560833680bb 0x41e2e784790671 0xf6a08ac7dd15f9) (w 0x1cc409415986ba 0x14ac12d4073853e 0x13bc0ac848500b2 0x4ec2e683390b9e)) (q (w 0x5764e484b306be 0x25c21edc4170fd1 0x2b7a1f5c37b0912 0xce434282e302b2) (w 0x130c432415990e6 0x5621fdc3a90756 0xc4c1ec848586ba 0x6140c383fb0632))) (q (q (w 0xf402e84d5037a 0xce2277c8290ba2 0x2b7408945f7824a 0xf6423c85cf04da) (w 0xfaa317c87302b2 0x2acc50d886508ba 0xcfc1ae860b07b2 0x42418c83130c5e)) (q (w 0xf40ca882909de 0x804242403d8ba2 0x1fac24787c68213 0x1ad424786a887d7) (w 0xf402e89d8890b 0x1bc41a687ea89df 0x190e027814a8c17 0x207c1bf88b10c15)))) (q (q (q (w 0x182e2e8862d06f6 0x193e342853d0679 0x164a328c81b0c59 0x2c9c4ee45938ba2) (w 0x14f42b6833c8ceb 0x1946328837e8d0f 0x136c08e841108c5 0x1fd432e817f0826)) (q (w 0x15d208ec62d0c6a 0x126c31f44638ba2 0x174455a449b893e 0x1a26209849a893f) (w 0x1efc1a684a10b65 0xcfc32845b38f7a 0x7c140469d80f2 0x210c316811d1016))) (q (q (w 0x47603c869d06fa 0x8629f80210159 0xa843dc829708c6 0xd6429d4719904e) (w 0x1ee42c987190a77 0x1e1c0ca811d0542 0x73c37287210f66 0x1c6641381c50e06)) (q (w 0x47c00f85df0935 0x5fc1408413016a 0x210c31687f51016 0x7e03c869d06fa) (w 0x14ec3de80210b9d 0x7c15087b90b26 0x1c0c2d987190912 0x13bc0e781c50dca))))) (q (q (q (q (w 0x1ec43b8879f0f7a 0x6543c387b30e42 0xf4413882b00ba 0x90410782828043) (w 0xb8c56e84c70c26 0x5fc403877c807b 0x17633086050b4a 0x1f2a05ac60513b9)) (q (w 0x100a08fc6e70c82 0x20a400c4281825a 0x14ee2d886dc89df 0x19744cc868909b5) (w 0x18d41bf45b18bce 0x184e24282808bbf 0xfc60bd806f07e2 0x2b22309c6130d51))) (q (q (w 0xa7c132464186da 0x843f1426588ba 0x18663fa86188d13 0xd1c3e586b51046) (w 0x26ec22e83f88d3b 0x1f0c392878b0f96 0x20940bf87c90d52 0x18b431a87f50cba)) (q (w 0x1a74421837d01ca 0xfc630983f1053e 0xa0408fc11f0f91 0x6541f881cf0dee) (w 0xfe622e895687e3 0x7e2309c5a71039 0x169c31686b30fea 0x8b4313465d86fa)))) (q (q (q (w 0x184c2e785a70d66 0xa04244865d067e 0xa7c1a04613854a 0x169c37a46138c26) (w 0xa0434ec4910cbb 0xfc430981cf054a 0x6441381950d12 0xfc630184cf0042)) (q (w 0xfc400c85a7148d 0xd1432e46898042 0x5fc090865c8d6b 0xdf61be862d0fea) (w 0xdf438cc0790641 0x48404b437d8d6a 0x1ad438c85a70dea 0x6543f18689039e))) (q (q (w 0xfc40108019104e 0x134c43a40978c06 0x255a344c09707e3 0x1b8c3d086a5053e) (w 0x11740de84d1038a 0x1c663d587010eb6 0x1c6437d81c5142d 0x1c640de8a5e8e7b)) (q (w 0xfe435447bb904e 0x134420c86b30d2e 0x1cf438c87bb03c6 0x209c00c80970d12) (w 0x71443a41e38042 0x78e04b81e307f3 0x78c14f83f90681 0x25c0108019104e)))))))) (q (q (q (q (q (q (q (w 0x8bc2b940978c06 0xfe6198801883c7 0x1d32010c021012e 0x1ce204bc7af01ce) (w 0x19441ad8ab304ca 0x6a415283190626 0x1942132c06f053e 0x6a413282a586be)) (q (w 0x209c037829f1056 0x1ef4152863c84cb 0xa7c03782650f5e 0x996413882b0352) (w 0x994152c3410d4d 0xc843cf4265899e 0x2772132c2650683 0x27722b9c5df0bce))) (q (q (w 0x20144cc45df8c32 0x3ee07d841f0936 0x1f0c392878b0dce 0x209c037829f0352) (w 0x107c2b9865c883f 0x188c330829f099e 0x107e0d4882700de 0x107c3d785df0dc9)) (q (w 0x133c0d4882700de 0x1aa42dd8696883f 0x6a4267841f0d4e 0x188c33080fa883f) (w 0x1a94371846d053e 0x1e0c38e87a513fa 0x99420f84d50f3e 0x3ee0d4882702f6)))) (q (q (q (w 0x99619b86330a79 0x107e1ca838f0a11 0x2aa21cc2bf0871 0x93419d449b80ca) (w 0x21c111802e8a13 0xd22017c03101e2 0xbc0f943498272 0x4e426782e3137a)) (q (w 0x126c318402f826e 0xd2401880f1010e 0xbe01781130f6a 0x2b3224dc1130711) (w 0x26c419c835b0632 0x5d22ddc98705c6 0x16ec08945df80ca 0x16ee01785bb0712))) (q (q (w 0x16ec1af831902b1 0x2ba017c02f130e 0x2b1c56e8acd04de 0x47e37b811e8b77) (w 0x6a408f84030711 0x1242dd43898dee 0x182a2ddc08100aa 0x1b42a7817f0fea)) (q (w 0xe9c1f184090e62 0x13b428385010b42 0x3ac4c280c9163a 0xc4c56385bb0296) (w 0x209c2e883890632 0x5ec267811b0352 0xfcc03686d88813 0x324261803d11f6))))) (q (q (q (q (w 0x52c2e780eb130a 0x2b142f286330b32 0x16440d4882705c6 0xfec189856d06ba) (w 0xf60bd8319099e 0xb840a58081015d 0x2b7c4d2863304f2 0x16441ae8593007a)) (q (w 0xfec18c83130ada 0xbc267817b0812 0xf601080fb1056 0x1c8c040c5a71565) (w 0x130e32e86e48813 0xb8c1c4811f0246 0x133c0d483130486 0x8407d882b005e))) (q (q (w 0x1a14343411f807a 0xc6418981090713 0xbc01e811f07f6 0x3ec0bd8021099e) (w 0x5ba017c3411056 0xf61ad833b04d6 0x20207dc35b0a11 0x17da08fc13b130e)) (q (w 0xd6c08f45078276 0x20ac3e883190a0e 0x5ec017840109aa 0x44608880b2823f) (w 0x2aca283c065007a 0xb8414b850715f6 0x6a419c865105c6 0x209c09d898700f2)))) (q (q (q (w 0x141c1ad80808a0f 0x20618c813b130e 0x19401e82670221 0x1ed418c872315b2) (w 0x20ac4c3811f0102 0x100426a80210276 0x2c2a040c17b005e 0x193a08fc0090026)) (q (w 0x1a12283c35906ba 0x24143f7450985f2 0x1fd431685a70dea 0x153e0d4811b02fe) (w 0x173c317830b04c9 0xc64189837b067e 0x1fd4316854f10ca 0x6a408d847902fe))) (q (q (w 0x90a23cc82700f2 0x20ac23c8313024a 0x5ec20084d50102 0x16c431a4125805e) (w 0x1cac3c886ed08ba 0x141c559837b09e2 0xc4c0ac8109067e 0x6a423c81250632)) (q (w 0x100426a882700f2 0x20ac040817b005e 0x6a400f811c8213 0x1a9c2c98584803f) (w 0x7c150829f0f72 0x1c8437287bd0b66 0x20ac08487870f66 0x6a4413802f0102)))))) (q (q (q (q (q (w 0xbe0338170803f 0x442040c36d0bbd 0x1940ba817104de 0x44624782808213) (w 0x153208ec0370165 0x8b2092c36d0982 0xdac0b94159853e 0x4443f7422d81a6)) (q (w 0x4463f185a70f92 0x200a22ec4cf0352 0x11e60d4817b100a 0x2092260c7430fcd) (w 0x18b43fa841d150e 0x11e407280e306fe 0x122c39a87df0f36 0x6a43e48281091a))) (q (q (w 0x262c3f340e5904e 0xc6418980411566 0x11e639a879b060e 0x86c01a89f50421) (w 0x152c2a48ab3075a 0x173c3f4859b0b32 0x11e419f80e50b9a 0x117430981130b56)) (q (w 0x12243ce87e1104e 0x6a414084910dea 0x2aca072c4cf0f92 0x156c28c82118626) (w 0xa843f485750a96 0x11742e880e5052e 0x643f185a7104e 0x2252072c01f09de)))) (q (q (q (w 0x2aca22ec0790352 0x2042e684798b36 0xcfc1a387ef0966 0x12240848ab289e3) (w 0x46c278887f0626 0x1144402831902fe 0x44c20c86b308ba 0x1eac03c81a906fa)) (q (w 0x152c23c4109904e 0xd1c25687ef0b9a 0x1e743f0833f0d6a 0xbc21bec2a10fd2) (w 0x114426c81810bd6 0x16b425842f18b56 0x24840bf812b0f32 0x842095c1a905e2))) (q (q (w 0xdf409587ef0a96 0x15d42bb85370a32 0x44c28b84110826 0x42414b82a10fd2) (w 0x1f7c39a87ab00f2 0x209c3f185d10f36 0x13bc07284d50b4e 0x5ec010801f0032)) (q (w 0x15d41f48ace803f 0x4261a2869681cb 0x2232089c4130b59 0x7c3ea412b8ba2) (w 0xbc62e889968423 0x7c3d885a70421 0x17442768ae4803f 0x133c26987048423))))) (q (q (q (q (w 0x1c0426887a086fb 0x17442f8437d86fa 0x104e2e8885287d3 0x11460d981bb0d2d) (w 0x172c2e685291549 0x4f411181fc88bb 0x131c19c887d015a 0x7ca23cc2e3073e)) (q (w 0x4f44de84ad8446 0xb8c263833910fa 0x21d4077849b09a2 0x263c31844b1803e) (w 0x20ac25887e289b3 0x13be2e8872c8963 0x13c607680830319 0x1c8a2a6cacd0825))) (q (q (w 0x3c2a6454f86ae 0x153626884d30a7a 0x3c00480130c35 0x2c40238aba8ab7) (w 0x1c5a2b6c5750166 0x7b22c2c36d06d6 0x90c111813d0282 0x126c171839f098e)) (q (w 0xc04318820706b6 0x18c2121c87501de 0x21d426880ef07f6 0x7c121835f06ba) (w 0x244a121c82b0962 0x90c3f144b18262 0x24009860c8487 0x9a45544591801e)))) (q (q (q (w 0x1bd22d0c5d10a62 0x122425f8855024e 0xb4c21780cc8b5b 0xcac041861f01aa) (w 0x17a40c689130dea 0x2314338811b024e 0x16b42e4853704fa 0x1eac1e782450b32)) (q (w 0x12fc37a40cd89a6 0xcae19f83450b9a 0x1f9c31387fb1179 0x166419587c9019a) (w 0x3bc28b812b075a 0x126c3ce87e90d66 0x134c268882b0602 0xa8414b85a70ba2))) (q (q (w 0x187a066c875053e 0x244c37a80830932 0x215408d8127031a 0x13443e48245079e) (w 0xcae07784d30f56 0x245416c85430a99 0x13bc2768a21013e 0xd1c247832b0fce)) (q (w 0x126c3e487e90d66 0x134441588670602 0xa5c2d385d109a6 0x64066829f0542) (w 0x7c41382430652 0x33600f88750042 0xc4c5058593090d 0xf6c26987ab0632))))))) (q (q (q (q (q (q (w 0x169c26987ab0602 0x90c19480191056 0x104c1788258885f 0x12c419587e709da) (w 0x6cc0dd86f50d66 0x134c194856b03ee 0xd1c07787df0f36 0xf6c26887c9091e)) (q (w 0x126c3d5842f10ce 0x8441384d31056 0xca400c85a70b56 0x7c43a80cd0486) (w 0x16042e5401f8c06 0x147c1208537066e 0x86274838d0a4a 0x336224835d09b1))) (q (q (w 0x1a820fbc5d11479 0x174420c8575057e 0x11b426a42438a96 0xcae1d0897a85e3) (w 0x12da217c2451259 0x169c3b84449833a 0x7c258c77f0933 0x105c121877a803f)) (q (w 0x12fe24884668487 0x14f226cc2431435 0x164e11c854384ce 0xce419e83510a79) (w 0x16c6090817e8b5b 0x1ea2d9c9931349 0xf4c3a9407b88b6 0x2d4329407b80f6)))) (q (q (q (w 0x26f205ac4bf033a 0x1a921e9c6850026 0x2aca22dc70103f2 0x41a25fc36706c6) (w 0x26f2083c87304ca 0x13441e942658d0a 0xbd4181858887a7 0x1bd44ed87c88b13)) (q (w 0x16ee3b487e70fde 0xea61d484fb0e61 0x2bba1e9cacd07a5 0x169c58445df8d0a) (w 0xea62e883a88bcb 0x7c2f3c3171055 0x17ae2768588803f 0x2aa22f8c19d0cd9))) (q (q (w 0x1744566854d09fa 0x104c546853c8a9b 0x126a2fbcacd0ba2 0x203c3ae460b89da) (w 0xe9427d89268c1b 0x81c2cd88e28c27 0x188e1a88b1e8c33 0x189e19c887d0295)) (q (w 0x1a7429dc2810a75 0x6a40d186be8c5f 0x18f61888ab28c6b 0x7541c382bb0582) (w 0x166c18a8ab28c9f 0x1fa42e785cd0a96 0x198426d84210912 0x1acc03781810c0a))))) (q (q (q (q (w 0xda407085a70c9e 0xb04188853c8ca3 0x10c1c38add0576 0x1c8a021c36903aa) (w 0x17342a5859b062a 0x108424487b90b9e 0x201c3ae42c189b6 0x1984302882302fe)) (q (w 0x10c353806f0582 0x126c18086510f5e 0x9ec00f8a7106d2 0x2b34132404389ae) (w 0x2439342658026 0x1b42160c013001e 0x194e36286518b4e 0x135c13d801f0086))) (q (q (w 0x1b2a021c875099e 0x69c0d186950576 0x8d418888750cbb 0x10c343c195070e) (w 0x135c13d801f06d2 0x1f2425b86f48087 0x1b9425b87ae8d13 0x12fa25bc6890b4e)) (q (w 0x38436844bf8bca 0x17c0ab45e58b4e 0x19242158397086e 0x1d42ed80030bda) (w 0x18142fc89dd00de 0x97c26d88c90cc2 0x37406f81230922 0x1ebc39087870e46)))) (q (q (q (w 0xc542f286c50dca 0x126c2bd84b70622 0x135c13d801f14e2 0xe43a84cf0086) (w 0x17e0d1819d0d6d 0x17c35c81ad0da9 0x7c021800300bf 0x1642001c4d704f6)) (q (w 0xaf455a40438fb6 0xe00184b081bb 0x169c3f187430c71 0x55e20b832081bf) (w 0x55c12fc5a70fd1 0xe5e306863a82af 0x374559442b8f3e 0xaf424f40dd8b4e))) (q (q (w 0x174406e8156886f 0x55e171849a81bb 0xc5406e4107820e 0x152c3dc40dd8622) (w 0x136c24484170b9e 0x18340bf87f50cae 0x1e7c3918079020e 0xc5453884bf01ba)) (q (w 0x9ec00f84d50622 0x11943d540dd89ae 0x41e3ff84170d86 0x7c02f80dd10e9) (w 0xfa06ec4d704f6 0xf6c35881d50b4e 0x152c204449f8682 0x12cc0ae85cf093e)))))) (q (q (q (q (q (w 0xda426b827b09aa 0x127e0ea8b1e82bb 0x12de34f81010d51 0xb0225fc49f0d61) (w 0x10dc35842c18f8a 0x16461b4849f086f 0x374188831502b9 0x174420b88d081bb)) (q (w 0x176e11a823d02bb 0x17430288230ead 0x119426d87730cc2 0x17343bf84890966) (w 0x176c26c82fb05fe 0x18d450486bf0ede 0x7c00180dd0dfa 0x1dc202ec4d704f6))) (q (q (w 0x166c44044b389ee 0x136626d84890b9a 0x1d5c3bc81210f81 0xcfc1ac877b12a2) (w 0x136c26c84170912 0x1fd432b85fd10ae 0x18d402e86df0966 0x135c13d801f0d7e)) (q (w 0xc06e86fd0ede 0x12cc232877e8967 0x7c00180dd0d7e 0x15b2259c4d704f6) (w 0x1a84162815d047e 0x174420b84190ef6 0x78412184b31436 0xc06e876f00ba)))) (q (q (q (w 0xe26b827b003e 0x17626985910811 0x10da06ec2bb161d 0x5761b380dd09a6) (w 0x1c8c1e980130a4d 0x135c02e83fb02ba 0x17618a831109a2 0x57636281b70d4d)) (q (w 0x1a5a08fc6ad023d 0x78657f86b7036e 0x90e36581ad0ab5 0xe001805d0961) (w 0x1764db826d12d5 0x10de304849f0d31 0x40425b849f0e2d 0x19843028419086e))) (q (q (w 0x127c39c44b388da 0x136c20c8485091e 0x1a9a259c4b308da 0x116e22d83f103f2) (w 0x195c26d848f0f7d 0x1c8c24f845b0fea 0xfc222dc4b30fc6 0x135c22d84d50222)) (q (w 0x11943f7445b88da 0x29c422d44b38da6 0xc4426b827b003e 0x11b426b84d488b7) (w 0x1b940fc801c896f 0x1b143df87210f0e 0x9ec00f83f10eba 0x181423684d70cf2))))) (q (q (q (w 0x19e426d84b70cc2 0x29c200ec46d09ae 0x7e626b827b003e 0x7426a853b07e1) (w 0x11b422d867903f2 0x127c35341f989ae 0x116e3cf84190e46 0x169c43a84f70da1)) (q (w 0x1aca25bc6610c0a 0x116c20c85a70c9e 0xc4422d83210622 0xfc408887ae88b7) (w 0x116e0fc845b099e 0x1c0a26cc4d714e1 0x1efa1cbc79f072e 0x133c3d745278bf6))) (q (q (w 0x136c3308605072e 0x27fc47c43978a4e 0x3842f8456d8d86 0x133c363875f0dce) (w 0x181425b837d0ada 0x7c26c83970cc2 0x1bd21bec4d704f6 0x169c250c8670942)) (w 0xdf42b6c4db096f 0x7e426c845b072e 0x7e626b827b003e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335056904625760763951),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,12886425686),(14,343041681859607898184349720130872374845472),(15,123160269013145),(16,896345061634804591300392607818),(21,1071953480082710663),(23,66498483964537087903039633),(30,6899861494274374975636),(31,837757502158413910),(32,18943669321190374361728577888852500514),(33,1080962878159519856),(34,76473450479740095162982594),(43,65893947393870761792094364),(46,1094505567106973869),(47,711654513232846881),(57,23878683284360327426474001),(59,264946977058585754074440089626),(61,1982646),(64,76472675437228434505547921),(69,932332544577454225),(75,981884780364947479),(78,927837191354318991),(79,71939794188743398680805580),(86,8633923006042299809964),(90,32342344752912628957028366),(91,13355929156955920621615),(93,8117414157133615882380),(94,116560246309013),(101,1053958323832209555),(102,626468692682862349921769693334),(103,1067475719515660461),(107,1103480874954039442),(110,869298093786652817),(111,460566286835309776560428654617),(114,4888650042854424037756719785640090),(125,842268248611438731),(128,86441553765684210439553055),(131,8855446074957014769753),(132,5756032705081943482384),(135,8781668105863512318086),(136,76170370253860638214586399),(137,123315045737123898500702274),(138,1089970077414260850),(142,7416383839136856023180),(143,810742502202146832),(146,139101979648157),(148,8966189605740598313094),(149,1139543211842838704),(161,8191340745017036750987),(166,981886983952629915),(167,125903880405126),(171,12550856883),(172,264946673867810079443064709137),(174,684626314707779617),(179,1071952929991278727),(181,121508719665298),(201,1013431976714248337),(240,702645114417979425),(241,8892402629997260775591),(243,1324087979945549830),(245,23757471843),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(250,8781668088820142489742),(251,9335110971469245931693),(252,343041682001659050882385369821048887173152),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,73450914515719344736247942),(266,8781442908838773792903),(274,8781668101465398689926),(275,1135026960918650973),(278,76472675473257231524511897),(283,594269253716565678909459382412),(289,564555065922452715532454731809),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(303,16107044951),(306,8966144560396730990760),(318,109411771653779054783848495),(320,29319845736439718850330655),(334,846779546028187787),(338,1179664),(343,71939498851661743459262606),(352,981883686357368922),(356,7084346957107501006992),(357,869298093920878737),(358,1080969475564880016),(359,1058442130840871051),(362,36272091640008663909163026),(371,1099011912359174291),(372,837769598330101906),(373,226503757791264),(375,1085466478122246230),(376,1008928925903208539),(379,119860996235410),(384,229),(400,13825138766),(401,7121289989249471611032),(402,1441187618040840209),(405,8966198612941329768646),(408,12885614656),(410,6936818042713054355603),(416,1687630),(420,842259452384034902),(443,7600869300870537027601),(446,58657297033407011514592746270269759520),(452,564566551271195428713596698780),(453,16617195862012035563948715911994859530),(454,16242262243),(459,343041681859607898184349715627272747474976),(460,14942313105852063088706),(462,9298240007917838819515),(463,16913424579),(468,1135039612953862367),(472,932356187030143111),(474,113263121064070),(476,130857051807913),(477,8191142586083542507606),(479,133606435135689),(484,1013397337668722827),(489,73450656261288018413158559),(491,1085496717980950733),(492,68915671624575129729958038),(493,131949449191503),(494,1053962173398221003),(495,981897982156300426),(496,70730351788228314701971594),(497,1053962173263995018),(498,1053962173398212746),(499,626471715551038917278355177638),(500,1017936125158015119),(501,9298239996914467348573),(502,1445673074652561422),(503,37783211944482009621430304),(504,14966972446),(506,1071985919098724522),(508,12886425664),(509,1139536614840287388),(513,29319845736439717038383130),(516,12081004712),(517,837753099548024890),(518,871585957584304634248542478368),(519,122059683381383),(521,71032730835103358228185226),(527,15973810371),(530,589318098538910365829125480582),(532,8412728726838417309849),(533,708163969013839074888773795871),(535,94904624852840169098043423),(537,134706416484532),(539,477901681319263231827064897552),(540,8892109854235006476430),(542,119861331779735),(544,133605831123122),(546,72846562308902719162171568),(547,133605831155925),(548,3579078226246335963158),(549,121508115734677),(550,8301755496530583838856),(552,702640713217089569),(556,19647258389713345988182033),(558,76473561196237182259921067),(561,132506990665904),(563,104576031414278396255133725),(567,29319845736440270149992480),(571,1139544312159592629),(572,5111768929708410907149577120637078),(574,121510196109458),(576,71032730812578761746538634),(578,9298140877039728304144),(579,79172891058255),(588,12885893184),(589,242),(590,1071985917487882413),(591,869298093786636433),(592,1134992876058189917),(593,71939757079054428111249543),(594,8781582520427289559175),(597,1139544312226996437),(598,1022417731935420554),(599,9335079443522806939842),(600,1572928),(601,1134990677303369817),(603,1134992874514653271),(607,72543150104734212604272737),(608,1053944579064004651),(609,1277980),(610,10551893420373096783894),(611,1094477526070509718),(620,10201342041),(629,282280554095039643588122443794),(631,1085496717779509424),(632,5903674260600472608903),(635,86441406191725022686732313),(643,9335079425928473149594),(644,1103507265045233832),(647,1071980969953902726),(649,549704017281778184386761113630),(650,8781474434036165386382),(651,132507124703408),(653,131957033337000),(656,1288112508703596570),(659,1134992874514653270),(662,1076485117055426698),(669,460560846300209164299276648479),(670,1026919682631098536),(673,1026919682966642856),(678,581899222941571783801013862559),(679,6973711527561804357718),(680,1080994218401956012),(681,1135037413930541228),(682,1135039063399170220),(685,8412526040113757782044),(688,14630723674),(694,106394769987715391078195232),(697,27505460689152772346716174),(702,16980476085),(705,16443482301),(706,9334903783892463099962),(708,133605830926517),(713,1049464069583937707),(714,8301877102517555536017),(715,8043735295270669844679),(718,76473598022154291630325941),(719,1103514965451964596),(720,71335294344913888814252206),(721,138554908508340),(724,810745251450986582),(726,68915893003518413156712602),(728,10551803340134145040398),(729,76473487368702649701900461),(732,1094477525197996179),(733,777502515631912647754544775215),(746,14351864145614343323654),(747,71939720181062681064751242),(748,133605830336563),(750,846779546430816403),(751,9298253513215471616168),(752,14499591230488700059682),(753,15089887040847405711394),(754,83568722436119),(755,1581209),(756,3547451),(757,133606434906293),(759,8191142586633432547473),(762,3449113),(763,581899224122280501407271682186),(769,1835104),(770,3547423),(771,8855301942176215605295),(772,810742502202261534),(773,1925347),(776,8043708269824413597895),(777,1071982620563849410),(779,3481903),(780,9335147007963584495797),(781,702641815480746012),(782,130857051693222),(783,80273610948728),(784,3383611),(785,869297544030847121),(787,65893393987040002270527634),(788,309519165923766777377276010522),(789,1053922586415644778),(791,56220806433130451476676639),(792,8412557571358731739286),(793,1139541010403442861),(795,3547457),(798,869295344940548216),(799,15052993570294320398402),(800,1139543211641249949),(801,8043492070650799079567),(802,1914073277308387342),(803,3514703),(805,2842945),(806,2842911),(808,10201260056),(809,1245208),(810,1099011914909565140),(814,477899263356943534823896784927),(815,4612122915974116802589),(817,1925342),(819,8191075032089131884683),(820,2974017),(821,2973999),(822,10551803340134145040406),(826,264946977058585738679398146062),(827,11585118278274758623261),(828,1135030266030686301),(829,1071952929991499918),(830,132506923630797),(831,1080969475564880044),(832,102266595106962),(833,3449209),(834,1026919683100868776),(835,58337607596423175899717665),(837,86441553801713006451875865),(839,3416445),(840,1441187618846146589),(841,3383659),(845,1053937981860438171),(849,8633918497494601515146),(856,131955220938849),(861,684627416971264024),(864,106115020226720),(869,810742502202212376),(892,133605831188693),(895,23879015370781403396653070),(900,711647913545687070),(906,819754099772031030),(909,1974494),(911,927840490828922958),(913,98967590600790),(916,1008886590141939808),(919,1818831),(921,1292583126337929242),(923,626471413208890032881827225804),(925,113257751650401),(928,1080943079768596527),(929,837765196256469035),(933,72846562340434513287987376),(935,869289846577012881),(966,3121499),(967,6862904954082770862138),(969,846779546229530781),(977,131956429406352),(980,9298253519816232632522),(998,1008905284121591904),(1001,16242180192),(1003,94905289007684416478355482),(1004,1053941280395296874),(1009,1523770),(1016,123159127720049),(1017,131956429406328),(1018,3383583),(1020,1445673074652561430),(1021,73450951463258936370118850),(1022,1292568831210160160),(1023,1080987066072694873),(1024,10551947470165694996502),(1025,708167595791306944670606041110),(1026,157784281055264),(1028,133606435258566),(1030,2892063),(1032,100617260703894),(1034,130857723322563),(1035,8855509137451392762054),(1036,8670987630975357599883),(1038,79172891189345),(1039,1441214007527989280),(1040,1292559484488859662),(1041,10551947470165694996494),(1042,86441775180659589822799886),(1043,1425454),(1044,1491031),(1045,182),(1046,11142315338119512449038),(1047,8302034728504513446033),(1049,102266796662930),(1050,1364608281359892494),(1051,134706416525492),(1054,139104396075240),(1055,123709823869088),(1056,1445673074652528654),(1057,19647258394216945615552526),(1059,8781695138456325701800),(1061,80273610948694),(1063,2892097),(1064,3383643),(1066,27808651491857247890653210),(1067,3416379),(1068,2580767),(1069,9335079445721964413122),(1070,1139531664957218976),(1071,1071957328440713386),(1072,2398346971951317434382),(1073,9335083931177300951196),(1074,16980418780),(1075,2064508),(1076,819742004003135622),(1077,869298093920985248),(1078,1139516820342284448),(1079,100617260753046),(1080,14315123807345938333762),(1081,16980418748),(1082,1294366),(1083,1085498367852011693),(1084,8191196629828960985235),(1085,133606032556210),(1089,133606502391978),(1090,15973753039),(1091,3416411),(1092,12765664863547799822362),(1093,4612172457219889520669),(1095,100617059385486),(1096,1134992872366907451),(1097,15973507238),(1098,2398292919958622093326),(1099,96768768458887),(1100,8781492448984833450123),(1101,1085495067438227601),(1102,132507124498601),(1103,199565723009056),(1104,12886393005),(1105,564568668182714883271296229521),(1106,76171108137183319652794510),(1107,1135037413930401964),(1108,12550840474),(1109,226503757889568),(1110,2398346977998832664602),(1113,11142315338119445266446),(1115,1013397337601654926),(1116,1071985919098314891),(1117,1071985919098216587),(1120,1022417731398590602),(1123,1071960626908471438),(1126,3416427),(1129,14020088508102268911676),(1130,1080969468987310097),(1131,1080969473349509184),(1132,7084252354570109820987),(1133,7084401006900703273116),(1135,12886319256),(1139,1094477526070542490),(1140,131947167342609),(1141,1589803657770450970),(1142,981870486445580315),(1143,104576695564619044209549341),(1144,4464548965583463874585),(1145,1013412731167121555),(1146,1292586425544015904),(1148,10551929440923711389721),(1149,1094498968359362743),(1150,264946977058585753522872246294),(1151,309504657042854804172140847118),(1152,1292566082363932698),(1153,1013431975707648145),(1154,1441220604597633053),(1155,986391685037965471),(1157,8191070525190499868814),(1158,1099011914909311159),(1159,986376289995956366),(1160,5866758253904959512718),(1161,5866758253904959512715),(1162,1085498367248097449),(1163,8966189605742343471304),(1164,15772426447),(1165,1013431976445812881),(1167,1053937981860438159),(1168,157784281153568),(1170,10551929453568162258970),(1172,1071980970021150855),(1175,12765561280205473407007),(1178,123709823844559),(1179,1076448282543308939),(1180,10551893412126692425745),(1181,37782289463144990367801366),(1182,134156726722611),(1183,2398346963154150572054),(1186,96768768688297),(1187,71938244450550581296488618),(1188,8191075032088662122631),(1189,10551929440373620023313),(1190,1085473625619144864),(1191,12765709898993713274909),(1192,1139543212648267957),(1193,8781713157805590683853),(1194,132507124990121),(1198,1441205211435073561),(1199,14020088509751939129436),(1200,1085498367248244934),(1201,1085473625686147217),(1202,1085498367919333575),(1203,9298253517066983866578),(1204,103366643761299),(1205,133606502392010),(1207,869298093920854161),(1209,999846400638591007),(1210,130857051955366),(1212,139104396075209),(1213,8966198612941329727686),(1215,1441220604597854240),(1216,11806479192865622065184),(1217,999886538719502471),(1218,842273746773524627),(1219,842273747780214938),(1220,1139540462862180509),(1221,1139539913106366621),(1223,8966176069101918019757),(1224,1094478076094898330),(1226,71939757254709658328088714),(1229,10551947470165627813902),(1230,27808651491856696255627278),(1231,5903674262249740066958),(1232,1071984268556034183),(1233,1794255),(1235,8191178615430451511443),(1237,8191178615430451503246),(1238,131957033476273),(1239,12765561280206010277917),(1240,1135040711928217778),(1243,1094505567106973866),(1246,1094498968896159890),(1247,8412728729037172129949),(1248,1639378441600868396),(1249,1441187618846318624),(1250,122105197422654854925770786),(1251,851283146058317978),(1253,842272647530389658),(1254,29319808829438021958082586),(1255,8781442908838572466311),(1256,133606435135701),(1257,8892402596458196713614),(1258,1139544860908757171),(1259,1071984269831037097),(1261,94905289007702009469853725),(1262,10551947455322220896270),(1264,1085498367315148967),(1266,58639839069350577686372486),(1267,8966135548799832473746),(1268,71939720181062681064857742),(1269,113259362132054),(1270,6567734513308464062525),(1271,39549157744366023161490262293113553030),(1272,11806208973588706598929),(1273,32644945066125572801159182),(1276,130857051480199),(1277,824246153117778006),(1278,927828394320977935),(1280,12987070831177165439005),(1281,1085496717980573866),(1283,131955220553814),(1284,7600923336362504347663),(1286,986391134678106271),(1288,96768768688270),(1289,71939498793112749145948328),(1290,131956764057679),(1292,71938244450550581296488621),(1293,864790096045736000),(1294,824256600088977543),(1296,138554774405298),(1297,7084337941660231131200),(1298,1085464278964977830),(1299,72844938756707060769087634),(1300,7084391984856363483200),(1301,102816283992218),(1302,13355924648408021327914),(1303,1094505567106941094),(1304,12550840490),(1305,8781672599017242329258),(1306,121510666330258),(1307,8191178618729053544595),(1308,71937949244090909535092874),(1309,131955220742161),(1311,1139539913509036205),(1312,8781492448434943377550),(1313,122606217510990),(1314,788217355763310608),(1316,1013432525933666450),(1317,6899802946929194852494),(1318,8781708649256550097071),(1320,1004399485672153223),(1321,1085496717980590253),(1323,589330187723269991831885406374),(1324,589330187723269991831885389990),(1325,1071985366658310313),(1326,16175169712),(1328,139104597278901),(1329,8043492043707663343646),(1330,12765628834750780792858),(1331,1139544860908757149),(1332,16108036313),(1333,869298643206905942),(1334,1085498364765012141),(1335,869291495643095126),(1336,15033630809),(1337,589328374592826512667405811880),(1338,1071953480082833547),(1339,1080950778497720350),(1340,15772401839),(1341,7121294485151041167390),(1342,626464157735231702525732356240),(1343,1071953480082833423),(1344,71939461899624601726845095),(1345,1818799),(1346,123709756276893),(1348,1013431976714297489),(1349,37782916841612276182507549),(1351,1071985919300157646),(1352,132507124932784),(1353,72846562335905072721289382),(1354,132506990280879),(1356,1094475325906346131),(1357,13356005721448725102634),(1358,7084252339176946802713),(1359,1080994767620604070),(1363,8191178615430451511449),(1364,71939794188743396533059756),(1366,589318098354388868700751118474),(1367,113257281667089),(1368,76171182144862937689718954),(1369,98967590600824),(1371,8043492070650799120522),(1372,1013430877135913114),(1373,1067447680156934282),(1374,589328374592853540312551121064),(1375,846779546229465235),(1378,332155970161831553097925803421914123976860),(1379,1135040711928275127),(1382,124806650757288),(1384,564559297457987292910505246854),(1385,981870489063325789),(1386,15101190319),(1387,1085463728873414798),(1388,68915671624569631903293594),(1390,1094478076094898346),(1392,9334903784442218922014),(1393,1058470170803429546),(1395,1843407),(1396,1013431976445862045),(1397,846779546028318867),(1400,76171292622636806326075564),(1401,981870484633411611),(1402,86446239585456102966550542),(1403,16175186149),(1404,72846562092705195218010280),(1406,8929251051358054056050),(1408,544755279439118145865691332752),(1409,711654509138894875),(1410,6862891406993494630427),(1411,1008885483583037465),(1414,981891933634019483),(1416,8191075032088930541703),(1418,2398288416358994722833),(1419,8302030247994227081244),(1420,837769598330101899),(1421,71938023085115898131243178),(1422,1099011913835569335),(1423,869298093786661009),(1424,788217355561517072),(1426,68917073743771113484451993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b40db84370da9 0x6541c3865d0d72 0x9ec00f831103f2 0x10841f541f989ae) (w 0x136c35884cf090a 0xe841f183b087d7 0x7e618a81f88763 0x3962e88a9101c9)) (q (w 0xaf41bb86ad07b1 0x4ec19c830b01ca 0xfac4f5840d09aa 0x10a072c31109ae) (w 0xe1c38f8417058e 0x149a1bbc1d5093e 0x136c0728377096e 0x135c13d801f09b2))) (q (q (w 0x1f22072c31103f2 0x123c43343778ac2 0x29c426d837707b3 0x9ec00f80e5099e) (w 0x55c19c40e589ae 0x1b0c070879e87c7 0x21d40bf817d00f2 0x9ec00f83e30236)) (q (w 0x394330860509ae 0x46c1f143eb83f2 0x257c3db440d82fe 0x226c20187bf0f72) (w 0x2b14263858f0a02 0x135c33c898f158e 0x46c0be80db0936 0x1bc152849f07c6)))) (q (q (q (w 0xfc41bb8409081a 0x1a3c18883eb099e 0x39433086590c0a 0x1a1c18a81f904f6) (w 0x39626b827b003e 0xdf426c856d072d 0xbc426b827b003e 0x19e41be84da83f3)) (q (w 0xbc626b82c106ca 0x72088c11114d5 0xbc408886790a76 0x102200ec3f114e2) (w 0x135c0fc811186ca 0x7e4267801c83f3 0x7626b827b003e 0x2b1c0fcc5a50229))) (q (q (w 0xd44178cacd1566 0x760728311003a 0x29ec1b281a30d95 0x7c00e805f06c2) (w 0x7607284d704f6 0x39626b810709b5 0x41e0d381b70d71 0x41c34c81a30d29)) (q (w 0x7618a801c820f 0xe1c0d1c2bd0811 0x7418881c10222 0x105c38f4111862a) (w 0x12fa0e0c043034f 0xc0424d83d306ca 0x74088831109a6 0xc042ef4111862a))))) (q (q (q (q (w 0x28844f0830e86c3 0xddc33b84c286fb 0x1f8c433837d05a6 0x17a42e88387030e) (w 0x29c424d84db0cc2 0x44433c827b003e 0x7426882bd09ae 0x1b944ed87b686fb)) (q (w 0x1744536837c872f 0x126c1888361057a 0xb8c0c2833886fb 0xd841be8351129a) (w 0x61600e849b0622 0x1f8c2dd85a7072d 0x2a7a1b0c37710ce 0xd8427689b10612))) (q (q (w 0x17a424d85d10622 0x44433c80e50cc2 0x61400e84d309a2 0x39626b827b003e) (w 0x263c2d6818b08f1 0xc4457884f906a2 0x126c07282e3158e 0x39618a801d04f6)) (q (w 0x44636181ad0dc5 0x16940c2c5df15f9 0x153455983a90317 0x1ac2184c27b057a) (w 0xe1c18481c101ba 0x2aca184c19509a6 0x17445488a6d0316 0x97c3dc418b8612)))) (q (q (q (w 0x1b3c0d686f084bf 0x7041b28111082e 0xc4418483810316 0x134c26b827b003e) (w 0xcea088c0e5003a 0x37413381e10266 0x6541c3831105e2 0x1b2c0d686ec81bb)) (q (w 0xd4c1a783510486 0x9ec00f811101ba 0xc54072801d09ae 0x1dfc0018499003b) (w 0x2992001c003003a 0xf6a00ec17f0c9a 0x1cbc19085a70e36 0x1cba06ec3750006))) (q (q (w 0x131a072c3750006 0x1c6c5034111804a 0xe1ba800301ba 0xa01fc1d5007d) (w 0x1a14578400381ca 0x7543a740dd8622 0x62e1888af081cb 0x2b420e0c1f91565)) (q (w 0x90e007820d0012 0x2bd436e81230ebd 0x18bc3e442f182fe 0x17f442b87d68613) (w 0x19b440086e68643 0xd8641a827e869f 0x1eda1bac6ed0ab5 0x1f40a1437d8b4e)))))) (q (q (q (q (q (w 0x50e07a894880fb 0xc541cf81fd01b9 0x4fc4d340dd829e 0x50c03e80dd027f) (w 0x9e455d40dd8392 0x72613d8606829f 0x26da1cbc5591229 0x4e407d43a98abe)) (q (w 0x1762af805c81f7 0x621f5c35f0b09 0x156428b403f807e 0x100e2668a8887e3) (w 0x1292206c1bd133d 0x6fc33344378ad2 0x1f6268807c88b7 0x2afa23cc55f122d))) (q (q (w 0x159c51944858186 0x127e25a87368933 0xf9a252c5671501 0x73c45143e789fe) (w 0x11660d28458896f 0x33225fc1a51629 0x147401040cd8412 0x1406266882e8043)) (q (w 0x127a251c5630945 0x2a44222449f8b32 0x14ee0d9865e888b 0x3d607a80f303dd) (w 0x27322a6c26d0a79 0xdf43f3455b824e 0x15b618a84088ac3 0x28ea2c2c0030c05)))) (q (q (q (w 0x16462d3871b15ce 0x1c6c5738aaf0f71 0x77c15285910b4b 0x129c32a45918b0a) (w 0x16ee070866c8b5b 0x1d722edc3930b0d 0xc3e9440b8816 0x17a620d83408bbf)) (q (w 0xaec12f82a515ce 0xc5400186030812 0xaee2c883870622 0xaec1c383110345) (w 0xe040d1c591062a 0xb8c1a8818a8bdb 0x16962d282a48317 0xddc47684970c51))) (q (q (w 0x4841b045f18dca 0x37443a8079032e 0x17c439785a50682 0x1b143db86e5048a) (w 0xd8643387e3062e 0x18a22d2c5e90549 0x1bd41bb8ad3024e 0x37439785a48bd3)) (q (w 0x1bd406f87110bd2 0xd842d386d10fce 0x219c3f1831704f6 0x484190842a86c3) (w 0x3743978875032e 0x1b143db86e50be2 0xc8643387e3062e 0x17a406f80dd0e21))))) (q (q (q (q (w 0x169c36887e70dea 0xd8415182a50642 0x219c204836504be 0xc13d86030fc6) (w 0xc5c18a86c1067e 0x68c2c885ed0316 0x2ac2001c6630936 0x1c6c00140dd84ee)) (q (w 0x4c0f6850e8007 0x2b341068009001e 0x1edc23086cc81bf 0x68e20d82a48317) (w 0xc5415d83670811 0x2192001c0030622 0xa8e27f83ab0b5a 0xe2e985590005))) (q (q (w 0xaee10f8567153d 0x158c12a839d128d 0x70618a81c08643 0xadc2ae86c115f1) (w 0x209a1b0c315104e 0xc2e9839d8ace 0xeae24784da8007 0x26ba1b2c36510d5)) (q (w 0x1884428832d127a 0x183c00081e68857 0x60f485e109d6 0x427984f5016d) (w 0xa0c13182ed0452 0x914416842f065e 0x180442b88cd0c2e 0xa3a000c12d0bfa)))) (q (q (q (w 0x408040b794ae 0xd9c58f41e780f2 0x8a6123853c83d3 0x1cea131c0650165) (w 0x6dc3504283811a 0xbb604486b0836f 0x10be51181bb1489 0x13ae3ab81b90d79)) (q (w 0x21e2279c1bf134d 0x22448541c5838a 0x4f4099861a89eb 0x6de0db86be8b23) (w 0xdea2d6c1cf02dd 0x130419745e1867e 0x17b60de8aa68bd3 0x2c022f8c2f913a9))) (q (q (w 0x3242c641e583ca 0x6e434a45f9818e 0x299438045fb8376 0x6c435046078e16) (w 0x4620d8c4510dbe 0x8d41144451817a 0x28c2114c293052a 0x94c19e460d84b6)) (q (w 0x426084869e8c1f 0x7c418780ef064d 0x7b60ff81fb03da 0x1a52084c10906f5) (w 0x6d434b41f1835e 0x7c435b41fb8356 0x18be138806a83e3 0xeb231ac5390a45))))))) (q (q (q (q (q (q (w 0x279a31cc7db0f2e 0x18ee1ca8393002a 0x362324c1410791 0x27a326c11905fa) (w 0x223c413464f8a7e 0x7c60fd81f08cb3 0x7ee35e81ab0db9 0x1fbc3f486290de9)) (q (w 0xfcc1ee46298fce 0x1e0429c8a8a87bb 0x1b7c3b987790ede 0x66c34b465d8ef6) (w 0x1c24386465f834a 0x19b609684708ccf 0x41c3648b070e0d 0x1f3c0d48778820f))) (q (q (w 0x19e60dd86ae8cef 0x1b9a33bc6770e15 0x2152343c6c70356 0x1bf2344c3cf1606) (w 0x1a5636f86bf032e 0x215234ec1a10d6d 0x1b32352c1270696 0x1a22357c7790372)) (q (w 0x19e43e74689848a 0x1b240da86aa8cf3 0x17642de45fb8bf6 0x75424345bd865a) (w 0x30e06186808bb3 0x1a06469878d14c9 0x9f234ec19b0d39 0x1abc3e746b18a72)))) (q (q (q (w 0x1ad61a288aa8d5f 0x87c35ec2b90525 0x17ec0db87748d7f 0x17ee2e0858a836f) (w 0x41e0ca82cb020d 0x10aa196cb030659 0x6ac36a442b824e 0x1a5634a869d0d72)) (q (w 0x1a7616e82470d09 0xce2361c5591139 0x273a34ec33b0d3a 0x4dc0f746c98442) (w 0x1b2e56e899100aa 0x4e609c813703e5 0x1de2367c9fd04fd 0x1392369c6df0cea))) (q (q (w 0x6bc34c46d98396 0x6a438846f18daa 0x1a4c01046f78faa 0x298c38540218cae) (w 0x264402a8adc8e13 0x197e32f86f08e2f 0x87c18782d31159 0x1c661e785228de3)) (q (w 0x209a38ec229104d 0xe542ed47218522 0x1a9624b86a48bb7 0x80411a85530af1) (w 0x1d9433a86dc8aa7 0x2c1233ac75f0eb6 0x602392c17d1002 0x15c571472780e2))))) (q (q (q (q (w 0x1840b8405784aa 0x1c415388428e57 0x1cc64df84e68e5b 0x27c236cc4cd0db1) (w 0x13921f6c12107da 0x15744e94737888a 0x1cf609d8ad88e73 0x3da3a7c8210301)) (q (w 0x63a3a9c005001a 0x154a0dfc133037e 0xb0e16184450aae 0x8f416185c70af1) (w 0x15e403288a68587 0x26fc1e283c30166 0x100c5748557097a 0x76c59243c39206))) (q (q (w 0x15e617f82288aa7 0xcf213ac2750165 0x11d219ec2e10182 0x19ec0074475910e) (w 0x13522e3c2531482 0x15a33dc13d028e 0x13242668481053a 0x1e438e40578996)) (q (w 0x19f2240c5d100da 0x9bc13a467d8a32 0x1c761e787e684eb 0x27ba1f9c3f307bd) (w 0x13da3b2c00f0012 0x155c40a477b8342 0x1c943af47838f2a 0xab450c434f869e)))) (q (q (q (w 0x45c398478b8aba 0x19603280b3006e 0x1fec25a85c10ca9 0x45e27684c90996) (w 0xd02398c1371379 0x85c007478d8996 0x14c40c88c70b12 0x13b41d4841300ae)) (q (w 0x95426484cb0ba2 0x2a7c1f481f480af 0xabc14941f58ba2 0x68447c42af8ba2) (w 0x1e5e276890c8f23 0x21723ccc45502f9 0x186a3d2c4bd03b2 0x2c008879508ce))) (q (q (w 0xc0c17a858a8c37 0x4562d5811485eb 0x184c181c72304ca 0x1c9a309cacd041a) (w 0x77434b86b701c2 0x209a0eec19503be 0xd4c4b746b7843e 0x6bc59087028f77)) (q (w 0x25cc28947c18336 0x2c2289c1950f12 0x17723e1c0850062 0xa743e1884b0692) (w 0x8f429e429d8572 0x1e244a3829d0f16 0xae42ae85770f6a 0x23cc0f7429d832a)))))) (q (q (q (q (q (w 0x1ec43818ad71132 0x1b940d9819b0f82 0x1e241658771053a 0x65415c87c30aba) (w 0x13341998190853b 0x1f043d8870315ae 0xcce0ca81b30336 0x229a2eec31d1579)) (q (w 0x2cc51283fd04aa 0xd7c39180350466 0x1dc419986e506ae 0x1ed414e82770bba) (w 0xae42bb8575032a 0x179c00c429d8aba 0x1654381429d853a 0x6ac0d087b10dca))) (q (q (w 0x227455e43338372 0x1ed4199877112c6 0x1b1415c855d032a 0x29b41b0429d853a) (w 0xa7400c882b12c6 0x65413d855d0572 0xcce2668002853b 0x6b40cb87b10e06)) (q (w 0xfc37283170d8a 0x165600c803f9056 0x133420182c309c9 0x6b40cb87b10e06) (w 0x1c8c372831d0d8a 0x188c4b186c106a6 0x16540ca8789058e 0x100c1e187368587)))) (q (q (q (w 0x1ec43728703099a 0x1e240dc81ab0342 0xb0c3b881950f6a 0xd4e26684b6858f) (w 0x260c22d81c51095 0x1ed43c48353003e 0x2cc0b28552838b 0xd24056803109de)) (q (w 0x1c8c45482fb05e6 0x7c0328577047a 0x71438189730ba2 0xa740ca87b50f12) (w 0x1b1416187710b2a 0x24dc4254065858e 0x13944c1810d088a 0x1c0c266840311e6))) (q (q (w 0x1b940d9819b0f62 0x16540ca878900ca 0xb1c36282c30ee2 0x260c324884a80cb) (w 0x1ec438184cd11e6 0x16540d9819b021b 0x1c8a163c2c30ee2 0x2bc01a80511396)) (q (w 0x4621a9c0610166 0x29c012817909ba 0x59445443c38062 0x2ac222c0670aa6) (w 0x34c1ab80310786 0xd24222816e8787 0x68436280d30786 0x1ed43c484cd0e06))))) (q (q (q (q (w 0xd5c1618771032a 0x144c2ca806505de 0xbbc1ab82c30ee2 0x1c0a032c59500ca) (w 0x6e40d486c5038a 0x165414e80650f62 0x1b12032c2c30ee2 0x19437281ab058e)) (q (w 0x1c8a032c2c30ee2 0xfc31183150622 0x1b1201fc82b032a 0x6ac0d9819b021a) (w 0x43601f87710032 0xf240df89fb1055 0x1b9401f8019099a 0x29408c41bf821a))) (q (q (w 0x20aa14ec9e502de 0xa741ab87230632 0xfc00c81950f12 0x10a214ec10d0dca) (w 0x282161c4dd005e 0x212c068803d053a 0x1b940ca81a10d8a 0x643b88703021a)) (q (w 0x12ec017429d807e 0x26fc2d4811c805f 0x1e240b7817106ae 0x279408c411d8f6a) (w 0x154c4df816d006e 0x1ed41618019023a 0x34401789730f12 0x1c0c0d086c51096)))) (q (q (q (w 0x1b9401f8771037e 0x154a0b8c195021a 0x34401787b50f12 0xdc2428118858f) (w 0x6416389bf02da 0x1b1442580d10586 0x65408686e50342 0x1c0c4b987890f6a)) (q (w 0x8dc01f8771037e 0xf4161829d02e2 0x1ed43c4884b01a2 0x4343728019032a) (w 0x1b144b984cb00ca 0x1dc40df87030342 0x19fc1a9416d807e 0x1b140328195023a))) (q (q (w 0x1b9407d80610342 0x6fc3818019021a 0x19fa08ec03f0ee2 0x34c39183530562) (w 0x6540b680fb023a 0x434372801900ca 0x6fc38181a10d8a 0x143207dc03f0ee2)) (q (w 0x194273811d935a 0x9c01489730ba2 0x1b1401880ab0166 0x1dc40df87030342) (w 0x5b607d8195007e 0x5ac19d82670cfd 0x2ac059808502da 0x1c00c8065032a)))))))) (q (q (q (q (q (q (q (w 0x68436280fb0062 0xfc3b881bf0e06 0x19c0b4855282d7 0x1b943da878902d6) (w 0x1c0c0d086c5021a 0x5a601f8771037e 0x9439182350161 0xf416181191152)) (q (w 0x1b1407d803102d2 0x6fc38189730342 0x640ca87b50f12 0x434372803f0ee2) (w 0x2141ad867e807b 0x19c05580b302f2 0x6543da87890aa6 0x684362803100ca))) (q (q (w 0xd243b881330e06 0x6408686e5007a 0x9405540fb807e 0x3ec58b81650232) (w 0x6843628031032a 0xd243b881330e06 0x6408686e5007a 0x9c08e40fb807e)) (q (w 0x2ac05984e70052 0xc407d815f02c2 0x25cc0d085d10d8a 0xf41a481330e06) (w 0x1dc400c8065032a 0xf608686e5007e 0x212c4f283570b8d 0x17440c6840d01da)))) (q (q (q (w 0x71409983bb0112 0x6e40d486c50e06 0x434372803d0f62 0x1e2401f80190ee2) (w 0x1dc201ec1950f6a 0x6ec0ae803f8bce 0x19601e86a70f62 0x1940ca8b1709c5)) (q (w 0x1940ca84e502aa 0x1c8c15e88e881db 0x1dc418d8a6f063a 0x132c381879f034a) (w 0xf435380ed099a 0x6bc01f40ed80ca 0xf435380ed0dca 0x1c0c199882a807f))) (q (q (w 0x6d43b88065033e 0xf4353803f0d8a 0xfe2a1833a807b 0x1d42032c35b0a9d) (w 0xed2076c7b70b5e 0x11fc17b40fb8052 0xce42c684410192 0xc82086c2dd0b12)) (q (w 0x47613b81f704e6 0x246a0aac4cd003d 0x5760c9885b08d2 0x10da0afc49108e5) (w 0x145c42d41618442 0x22a429f869a82cb 0x162a0b4c57d1462 0x80c16e869d08fa))))) (q (q (q (q (w 0xd5c509416b85ce 0x13b42de416d86b6 0x8d42a141718696 0x49c0af418d870e) (w 0x64e276841282bf 0x14c20cfc19b0d21 0x24bc36e41b58ac6 0x22820ddc6d50dce)) (q (w 0x6fe08c867f01d6 0x7163bf819b0de9 0x8de01e81f78b4e 0x2c6a14ec5d114e5) (w 0x1744154824706a2 0xb1e023806a8587 0x340a380cb07c1 0xbbe22181768197))) (q (q (w 0x190a190c83d0ecd 0xd7c3c94333818e 0xa9c3fe89388693 0xd4e0d2872c854f) (w 0x1b3a1ddc5631499 0x177c41343c38392 0x1f9400e87c6881b 0x7c07b44458e1a)) (q (w 0xb0c171840c81ef 0x11a6210811e881b 0x7020dac2550369 0x70620682d705c6) (w 0x2a420fcc90d03f1 0x1f8216bc5d1056e 0x13e427f820903f2 0xcda0fcc3150622)))) (q (q (q (w 0xb0c14e853d0702 0x209a14ec3150622 0x7e414e82c38b0a 0x60443a41c18382) (w 0x21bc43680db030e 0x144428585810812 0x1a0c15785b500da 0x198432d821f0c0a)) (q (w 0x61e2c785d109b6 0x654083886d07a5 0x167c18b8a71030e 0x172c2e784890afa) (w 0x284a083c873062a 0x28520c3c5d10702 0xd8c0c381f985ae 0xfec26787a706ce))) (q (q (w 0xda41b18315030e 0x10a083c10706ce 0x284c15b82b508d2 0x13f418a83110ba2) (w 0x41e08380cf020e 0x1fa414882831039 0xaa42e8854b04da 0x1a2c3e44187820e)) (q (w 0xa0e26984cf0e22 0x136c33086050e76 0x6540e087690fd2 0x1ef424486d110da) (w 0x61c2e78a71020e 0x61c231831706ce 0xc5431e41878552 0x2802083c187020e)))))) (q (q (q (q (q (w 0x1b4426c85bb101a 0x1344388819d0f7a 0x2aca0c3c3170f92 0x676188831506ca) (w 0x1eac0c386f50bb2 0xa0a0c3c7c9099e 0x1eac3de8a7111ea 0x74435986d10832)) (q (w 0x123c0ce819503aa 0x1fbc0e08769030e 0x15fc16a419d820e 0x156c1f780b9086a) (w 0x29c205cc34b091e 0x2e447541d1862e 0xd2c18381d11402 0x1da437a81270fde))) (q (q (w 0xc5c36840b98382 0x67437a80b9035a 0x7043b487ef030e 0x229416540b9820e) (w 0xc5c0f0805f0112 0xaea02fc1950ba2 0xc441b28361159a 0x209c0ca831500be)) (q (w 0x61e188856c80bf 0x824103821f055d 0x2e42d3875c833b 0xbb20d6c1c1104e) (w 0xe1c13b88c7152a 0x74626982a90ba2 0x6260e881890339 0xaa42e880cf0ae9)))) (q (q (q (w 0x1b341208a9a83a3 0xa3c27487ff0966 0x87c15d805d062e 0x24bc26d83cb08ca) (w 0x1fd444388cd0cae 0xc542e888230bfa 0x1b40e8849b0552 0x1c0c08380b9033a)) (q (w 0xf640c480b90b4e 0x9a442f405d820e 0x61c02e81ac8313 0x704413810700be) (w 0x2a6c2ba825e80bb 0x1efc3db83e909d2 0x33c1bb85d1099e 0x87c147824b0482))) (q (q (w 0x136c32b86930ba2 0x13641348387032a 0x87c18b819d051e 0x2e415485d10b4e) (w 0x133c1bb405f820e 0x169c29380e513d6 0x41c05c805d00be 0x1a9202fc60304f6)) (q (w 0x14c429782410796 0xc443e640b98ba2 0x69a083c05f062a 0x10c02e82c1099e) (w 0xc4418a827b06c2 0x284a021c10700be 0x1c7c0fc85d1070a 0x17418a82c1099e))))) (q (q (q (q (w 0xc44083805f04f6 0x126a021c2c30086 0x1e644a7405d8caa 0x1c4442887f50246) (w 0x1dfa02fc5a70c5a 0x17e2d3805f120a 0x41e096800102fd 0x131a0cec7f50a41)) (q (w 0x1b2c111832701e2 0x169c37a879d06b6 0x804103849b00be 0x6b640f8826834f) (w 0x169c2d781a70ea9 0x46c3fa88f8834f 0x1c4445486d10c5a 0x8a4189829706fe))) (q (q (w 0x13e42b3821f0526 0xbec29e41c18b4e 0xc6413241d18436 0x74426382fb0ea6) (w 0xb8c05686a311ce 0x1fe438841d18936 0x75626380db06f6 0x75410d82fb04c9)) (q (w 0x2b419f81d10236 0x169c03681c10c16 0x70627c849b05c6 0x169c37a82230271) (w 0x74624d85b7158e 0xa5c296802b04b5 0x1c5c56e84ed0272 0xcfc38886f5112a)))) (q (q (q (w 0x74426381d501b6 0x2b1c0e085a70236 0x1c420e8c49b0b6e 0x131c06d837b1082) (w 0x8c4454853c83ab 0x239c19f81d503c3 0x13e40e081d11322 0x126c0d38829158e)) (q (w 0x17c2db846d0b4e 0x160418741a78662 0x144fc8a388383 0x74610f85670a1e) (w 0x69e2d381a70ed1 0x7565098213016d 0x7e6001878d0085 0x1212088c0270221))) (q (q (w 0x21ea141c33d04d2 0x239c13481e1159a 0xa7617d823105c6 0x7bc0f9839311f5) (w 0xa0c29688fa8553 0xa0e006833d018a 0xb8c187829d1321 0xa7428285f8853b)) (q (w 0xa0e1718283061e 0xabe2e985650681 0x1b0a15bc8050f21 0x134407b42c38566) (w 0x153207bcab90906 0x10b42c542d589fa 0x66435042d78b32 0x66632f86df0dfa))))))) (q (q (q (q (q (q (w 0x4fa176c07d0c55 0x5042c8413f89a2 0xcf61278a02862f 0x16ea1b0c3a7093d) (w 0x4bc2794197832e 0xd9e2b386c886c7 0x275a017c1d7005d 0x13e415143818ace)) (q (w 0x47608e81b48547 0x5920dac20d0ec9 0x66c1f641658ab2 0x5a61038168841b) (w 0x2a4a1c2c0150c35 0x5042e343d38aba 0x47619e811c87b3 0xf621f4c5570c9d))) (q (q (w 0x1ff40bf43d9811e 0x2a12037c06f053e 0x524307429f83a6 0xfb614b8a7e8293) (w 0xa021c0430005 0x21d21f7c0430992 0x1b920e6c043039a 0x6544ee81d903ba)) (q (w 0x5c447d87e283bb 0x108c2b0849b09da 0x125c09188ef129e 0x221c34788670986) (w 0x1c40ee85fd10ae 0xfbc0fc8377054a 0x10c0e681df03b2 0x1254249839882e3)))) (q (q (q (w 0x147c13089c087f7 0x7420a83fa84c3 0xe0c2e743fb8246 0xc0b8804309be) (w 0xfbc18a82648707 0xc02184df10ca 0x126c0b883830a8e 0x98451643838622)) (q (w 0x199433988cd03d6 0x7741e783fb0bfa 0x1a9c3d986e50f6e 0x7e42d387870f5e) (w 0x77c0ec819507de 0x10c0b885b7039a 0x5c62b5857b0706 0x17f437f845308e9))) (q (q (w 0x1f9c09189dd079e 0x77637a87c90f7a 0x77c0f5c1a304bd 0x7341c181dd02e2) (w 0xfbc0ca804303b2 0xa920b8c49b03f2 0x7e40b881dd80e2 0x5c602181df039a)) (q (w 0x73608f80710c11 0xaf41c3827714b9 0x3a0c3c18702e2 0x126a0efc5f7151e) (w 0xd440c6826195ba 0x15b40b883110412 0x61c0f5418d8622 0xd9430941eb83f2))))) (q (q (q (q (w 0xfbc0fc84010622 0xaf60b883150ba2 0xaf4360818906e1 0x16dc2e882b50596) (w 0x6260b881eb031a 0x100418880e50c25 0xc542e883ef03f2 0xdf431440e583d6)) (q (w 0xc441d385a283d7 0x1a341e5842b0f52 0x2e429b85bf1116 0x125c34481eb09da) (w 0x1f8c2618af30696 0x13340fc887506ee 0xfbc2db81870086 0x3940c68189104e))) (q (q (w 0x17440ef40b98936 0xc540f4826481cb 0x10c151817107de 0xc44433825f0346) (w 0x126c0fc80b9030e 0x13ac3b040038006 0xee411881c08087 0x17c434240b98ba2)) (q (w 0x39428c838082e3 0x2c644d8418794a6 0x92c08e8a3f0326 0x13b40c380e50576) (w 0x61e2aa809e823b 0x15042ba85930ae1 0x22e419d418987ea 0x5e20c6c5d10826)))) (q (q (q (w 0x1260a9814d0092 0x53628c81e30a15 0x68e1c082391289 0x173a0e0c3e507fd) (w 0x1d6a0efc35d0c66 0x78e38087a1025a 0xc437801f064d 0x7ae125819283d3)) (q (w 0x17441fe83f70a5d 0x54e027815283f3 0x17442eb82490529 0xaf615683d28497) (w 0xb2e003800d0131 0x1dfa188c003064d 0x6241f443158dee 0xac42e882148313))) (q (q (w 0xd2e2e88954842b 0x8042e884a514b1 0xdc62cd87ee86cb 0xbfc17d82e70c4d) (w 0xd343b542e785ba 0x299a1bec8910dba 0x8842eb43818b36 0x12602481728707)) (q (w 0xe1e29782d50a69 0x641dcc0031055 0x1dd40d786aa8033 0x136a0d8c1b10dd2) (w 0xd1419641138226 0x96c56e432d8daa 0x132c0e043d38e2e 0x1c120e0c90300ce)))))) (q (q (q (q (q (w 0xcda15bc773056e 0xd6416e861908ba 0x2cc2a582c687cb 0xdda163c5750162) (w 0xbf408c43ef8992 0x9042fd853287ef 0xcbc16983cb0e1e 0x11cc21184270c0e)) (q (w 0x26bc0938345065a 0x122436a86fb0dfa 0x60a196c8510c42 0xf441e683b70716) (w 0x6ec42d866d1606 0x1bb437086e30dba 0x132c26686eb0dae 0x1fd425e84890992))) (q (q (w 0x45a1c5c01910a2 0x22243be43b78eda 0x48c2338779076e 0x132c36f87710ede) (w 0xede1f784bd0912 0x4a1e6c4bd0985 0xfdc3268271046a 0x1b406d80ab0162)) (q (w 0x48c0cd89dd02fa 0x12f424d82a3079a 0xfbc26e84df096a 0xede42883b70fea) (w 0xedc1e8c4cd10e9 0x99c56e88a0876f 0x8d41c4426784de 0x1036242862687f7)))) (q (q (q (w 0x19d440f8a190e7d 0x66c0cf801d088a 0x1b7220ac4b10986 0x46c0918b030676) (w 0x9ac3c68533082a 0x1ac0a782c704ea 0x174402380a707e6 0x122426484cb099a)) (q (w 0x1b426f84b9097a 0x22a4283803e80d7 0x46c0918b030dba 0xccc19b403f846a) (w 0x30c22840a78676 0x109c2c586f28187 0x14cc23885c10846 0xf3c2fe86ef110e))) (q (q (w 0x17444ce81830796 0xaac050426b8912 0x19341ba8007001a 0xf2c0dd40a187ee) (w 0x150c1ba80a7093a 0x1b74143826a814f 0x21a429f8339037e 0xc4c2be82f301f2)) (q (w 0x221c53286ef014e 0x40c01281830bfa 0xde419f80a101b6 0x174437286e30dbe) (w 0x8d414b806d0912 0xc4c415403f807e 0x29e0cd837e8143 0x2cc14b803f0962))))) (q (q (q (q (w 0x12f426484cb00d6 0x133426e84df096a 0xf441db862d07de 0x3e20ddc3a50736) (w 0x34007864d0626 0x8d4138862f000a 0x13340dd80ab0162 0x137c25c84b5097a)) (q (w 0x126a0ddc3a509ba 0x29c3b641bf8b16 0x1324265885b007e 0x137426f84b5097a) (w 0xedc31683ef099a 0xfe14b81bb07a2 0xfc37680a70eed 0xedc31684bd052e))) (q (q (w 0x743ca403f87a2 0x1db440a81230336 0x1ac3c6814f0dc2 0x1b401f80b3008e) (w 0x137c25e84890ba2 0xf441db862d07de 0x1f742d587b4807f 0x44035c85b0546)) (q (w 0xfc05580b10c5e 0x137c25c84bd0376 0x82457b82d0807f 0xfa416640b1840a) (w 0x743ac87950776 0x1e1400b8071041a 0x4400a83910eda 0x48c14b83950016)))) (q (q (q (w 0x1fd431680a6829f 0xa5c0ee8572814f 0x13341f784bd0332 0x1e3446b878d007e) (w 0x25e436941bb807e 0x132c350876f00e2 0x12f426681990912 0x29c0be41dd90b6)) (q (w 0xab40da83f701b6 0x15cc4fe88270566 0x48c0a781bb03ba 0x12e424484c90996) (w 0x6641f784dd09be 0x2c414b84bd099a 0xfda053c5d1007e 0x1c9c13383fb01b6))) (q (q (w 0x13243fa849b0716 0x6641f784dd09be 0x1c42e880b1099a 0x132c371803f0d2e) (w 0x29c36f82eb097a 0xa5c25e84cd0332 0x18b44f840a7807e 0x1bf436a86fb065a)) (q (w 0xbcc185831e836b 0x8d4570840d046a 0x19342a189688377 0x8d457081bb07ee) (w 0x29c3818699036a 0x13342e882970162 0x12d425e84c90996 0xfc1f784dd09be))))))))) (q (q (q (q (q (q (q (q (w 0x2f42258338814f 0x1ad2058c11907ee 0xc7a05ec6fb065a 0x1744149823110de) (w 0x1b4a081c2fd0206 0xf0c1bf82410a66 0x17442ba878d0392 0x27f425e81990912)) (q (w 0x6fa0dac4cd0996 0x185c31681b50b82 0x27f417886010fea 0x13340cc84c90996) (w 0x40c41341b5897a 0x2fc00683f3036a 0x132426582fd01b2 0x3661f784b5097a))) (q (q (w 0x1b6c3a386910e89 0x422081c30d0b5e 0x77446a4109897e 0x1db43bb86a10ede) (w 0xa4c4138109036b 0x1c943fa862d0206 0x30c06c811901b6 0x12d426585d10032)) (q (w 0x6641f784dd09be 0x29c25e84cd007e 0x132c0da40c387a2 0x5a411e838881b3) (w 0x1ab42ba85770a96 0x17441bf83250e82 0x1b6a081c8270332 0x39c08d849b053a)))) (q (q (q (w 0x6040bf86e501b6 0x40c31687f513ba 0x132c41389fd01b2 0x12f426681990992) (w 0xfdc0e6871e81b3 0x48c4ee817d01b6 0x66426587f5079a 0xa4412382930462)) (q (w 0x137c26e80d90ba2 0xf4406184cd097a 0x40e1f7803f014e 0x21cc0588ab703c1) (w 0xbec1bd8a1a8163 0x40c31680b1067e 0xa44118824704a6 0xf4406180d90526))) (q (q (w 0x12d426485d1014e 0x6641f784dd09be 0x29e25e84cd007e 0xa5c258889510e9) (w 0x264028830d051e 0x193406d802501f2 0x29c036809d0596 0x132c2e8803f0332)) (q (w 0x137426f84b5097a 0x2f437e403f899a 0x115423840518daa 0x13243fa8851069e) (w 0x133458180190912 0x1a4426140a7897a 0x29e25e80a70c5a 0x1c433a841b0641))))) (q (q (q (q (w 0x29c058c75b0d3e 0x12f424484c90996 0xcc4008885b078e 0x216c01b819900a2) (w 0x133425e84cb0ba2 0x4400c803f07de 0x2f625e831310c6 0x30e0918b030db9)) (q (w 0x126c2c5859b063d 0x3417b80bd1066 0xfc11d84b50992 0x1db43bb885a817b) (w 0x1bb4370885a81f3 0xe1c1c24103897a 0x216c42883950f0a 0x126c34882a30c5a))) (q (q (w 0x12f424484cb0ba2 0x42608184cd10ea 0x6d63b1875910b5 0x40c0da819b0211) (w 0x426266887501f2 0x66402880a70661 0x133426584bd0032 0x66402880b10ba2)) (q (w 0xc4c08483c7006e 0x8ec05e83f31056 0x122426484cb0ba2 0xfc1f784cd097a) (w 0x53c42d40a78032 0x132c2e88af70aee 0x21d425c84890992 0x40a058c103099a)))) (q (q (q (w 0xdc43a80f90336 0x1ed205ec4bd0332 0x82c10482a3022a 0xaa4086831e81f3) (w 0x52c283833b0936 0x216c1ca8011002a 0x132401a803101f2 0x133401f80a7097a)) (q (w 0x2c420d86388063 0x1e1401d8017047e 0x132c0058011002a 0xc403584b9096a) (w 0x133401f80bd07de 0x7fc0fe83888017 0x25a416480d88023 0xfbc1c4835d15d6))) (q (q (w 0xe40198011006e 0x29c005839b074a 0x133426484bd007e 0xbcc31340118142) (w 0x16cc06c401586b2 0x17442128add019a 0xcc01b839b07de 0xe4264838906ba)) (q (w 0x29c00583a5097a 0xc7c01f810b099a 0x3400a8389049a 0x29c25e84c90022) (w 0x2c01c83a5099a 0xee42668875007e 0x2bcc061875e8017 0x2c1dc83268023)))))) (q (q (q (q (q (w 0x1f8c47e87e6802b 0x642d383770bca 0x1224264878d002f 0xf4400583b90d2a) (w 0x131a018c4cd097a 0x2c7410d82f7018a 0x12d426480339056 0xe624d80150062)) (q (w 0xf4c2068213061d 0xe42e2882b05c6 0x12f426484cd0062 0xc624d80150402) (w 0x174408b821b1125 0x20ac01880150936 0xc62cd83e4802b 0x82c29f87830089))) (q (q (w 0x126a01cc51d002a 0x5426480390062 0xb740b580ac8063 0xd64018849b0b36) (w 0xc600a820b040e 0x122402880170681 0x1b1a00bc0190d2a 0x6434a8017056e)) (q (w 0x5c0088874802f 0x174430c8165052e 0x2c26683b90996 0xc42ed820b097a) (w 0xbec26480150b36 0x166c2ed8117002a 0x1da2005c49b002a 0x18b42d386f5033e)))) (q (q (q (w 0x4400c88f90fea 0xcc426686950992 0x194400c40118032 0x9dc44140118022) (w 0x126c2f5836f04d2 0x71408387e6802b 0xddc3f185a70b5e 0x20aa00bc0790032)) (q (w 0x209c1478031843e 0xdbc46d8269002e 0x13243c6857b0ba2 0x5617d80150936) (w 0x174403680790e41 0x1f8c3488330802f 0x169c3ce40398032 0x18b401c84c28077))) (q (q (w 0x7dc26482f10fea 0xac405740398032 0x1c41fe82a503b6 0x1b43c68079104e) (w 0x2c00a85cf0072 0x145431d403f8022 0x174401f82a50aa6 0x1e4413807110ca)) (q (w 0x2c01c806d0f1a 0x5a008c0110936 0x5e13282d504e6 0x17342cd80390022) (w 0x13243c680150b9e 0x21d424d800b10ca 0x85c0fa4011899a 0x562e884ed1552))))) (q (q (q (q (w 0x5ca008c3b90021 0xb041b585cd060a 0x1b40eb85150102 0x1c9c0c088270d52) (w 0xc3b981a10ef6 0x46c0f1812d0e9a 0x2c26484cb0ba2 0xe600884cd0032)) (q (w 0xfe1b582ff0b99 0xfc50d80030e29 0x1a8428a8826808b 0x14603687471412) (w 0x1ae00183690645 0x14402280171311 0x252c0ca806b0ede 0xe43c888f90306))) (q (q (w 0x132426585d101c2 0xe04266801910ca 0xf4400580110936 0xe040ec806a802f) (w 0x1d0c38c40398016 0x14dc4c580cf0fce 0x130427481a2808b 0x9741e785230a3e)) (q (w 0x2e41f387530fce 0x1e7402282650436 0x14dc415834106ee 0xe0443285cf0b9a) (w 0x18b42f080190b4e 0x6842fe87f5119a 0xf4426684cb002e 0x126c00880390662)))) (q (q (q (w 0x1b44264800b0032 0x642d780190b4e 0x35402440178fc6 0x173413280130866) (w 0x1e941b4831b063a 0x2c43284c9099a 0xe6008801703a6 0x1a408c80350025)) (q (w 0x5e400680c104f2 0xe9c06a804902e6 0x154a009c433106e 0x21940bc8a7d00ce) (w 0x4400b81d30016 0x5d45868b24808b 0x2194264812504f2 0x4400b81d3099a))) (q (q (w 0x20aa024c00b0b9e 0x74c27381050172 0x5c0e98a7d0b9a 0x12413280110016) (w 0x74c2e785cd0026 0x2c4328011002e 0x154a028c4cd0992 0x2ec0a940698076)) (q (w 0x1a41fe80ab02ea 0x1241328051006a 0x13242e785cd0026 0x133400c800b10ca) (w 0x4e008801703a6 0x8e411780fb0a19 0xe841fe80ab0166 0x17442e185db0aa6))))))) (q (q (q (q (q (q (w 0x74c00588650996 0x12600b80350022 0x704055805307fd 0x12401d855300ce) (w 0x6400588650992 0x5c01a801103a6 0x19f42a280148093 0x219402485530996)) (q (w 0x441b680170016 0x1d1200ac0190076 0x1d5c1a980e70632 0xd4c18c80968093) (w 0x69415340518ee6 0x144096833100cf 0x97c15280190092 0x1334264878d0cce))) (q (q (w 0x10a201cc039002e 0x2194273834b0a92 0x4400b81d30016 0x99401d80150072) (w 0x6400588650992 0x44009836d067e 0x2c3402240138936 0x81c1b5822d01a6)) (q (w 0x74c00584c9099a 0x460098011002e 0x5c429e83eb066d 0x4e19488650712) (w 0x5634a85530331 0x24fa00bc03b0f11 0xb8c091881101b6 0x21d4261882b06ee)))) (q (q (q (w 0x219400b80150962 0x4c1af833f0936 0xd54264800b06b2 0xd2a00ac4cd0022) (w 0xd6400980150a92 0x1334264800b0022 0x48c0ce862c802b 0xddc0cd837b0172)) (q (w 0xe643a84c31056 0x86c022c23d0a19 0xcfc01c849a8093 0x13241ac801306be) (w 0x2c2e484cd0022 0x14600883550962 0xe9c02885c30065 0x2c1ac80130936))) (q (q (w 0xce26680110992 0xcc2a887971055 0x4424d80150b86 0x5401c85c8802b) (w 0x4c1af833f0936 0x44264800b06b2 0x441aa84b1099a 0xb8c2068810802b)) (q (w 0x1334264882b0067 0xb8c39889908073 0x4c29480391056 0x4424d85cd0b36) (w 0x542e784cd0992 0x16040c640398016 0x132c01c8051866e 0x542e680110992))))) (q (q (q (q (w 0xaa01cc49b0016 0xf4c01986cb046a 0x5c41582e31022 0x17342cd80130072) (w 0x13342e8849b002a 0x4e008800b0992 0x44009815703bd 0x198c005c82b0016)) (q (w 0x52c07888b68023 0x44425e84a711be 0xa0c13682a90b9e 0x174c56e87171322) (w 0xc005835d0936 0x1c4423086b88027 0xae17f8a60802b 0x1dfc1a281210de1))) (q (q (w 0x36c37a87690006 0x1bd43b4812102fa 0x1d5449280188067 0x1bd43b481210066) (w 0x7c0cb86d08067 0x1e43d584cb0f7a 0x1da42d88033104e 0x5743ea40338dea)) (q (w 0x6bc0d986d10d66 0xe63f0879d0356 0x1a617280c110dd 0x2a7a035c4ed0bf1) (w 0x69403740818c3a 0x25e0d586e880df 0xfa2050c55f145d 0x29e2ab853f12a6)))) (q (q (q (w 0x2ae4e883bf0759 0x4d42688b11121d 0x2be2b289a0815b 0x24a2058c0030961) (w 0xe9c0f240b38aca 0x10fc22182e705f6 0x2b54269822905ee 0xabc1718b1d143a)) (q (w 0x2542b480030802 0x15e410e8437048e 0x2e610e80950ad2 0x1edc38587910d99) (w 0x2f600283b08177 0x12446f860d0621 0x174400280030766 0x1cbc061c4cb003e))) (q (q (w 0x13ec05c838c819b 0x1c06680af0166 0x28424d40b39346 0x2cc11183b30143) (w 0x1b440d087108167 0x103c05080c28173 0x2cc04382230766 0x2bc05e851a8187)) (q (w 0x87425185150d7a 0x21c4d180c30ad2 0x31414e40878166 0xb8c47d89bd0192) (w 0x2ce005815c815f 0x14c205ec2230101 0x2c27140c381ba 0x1f9c2608076818b)))))) (q (q (q (q (q (w 0xc1c41540778ed2 0x366427897e819b 0x27941ec8253138d 0x7cc04985d681bb) (w 0x3ee22f846e81f3 0x2a9a081c1cb0bdd 0xb644de4105838e 0x1ac45c8150820f)) (q (w 0x3343aa406b89da 0x42e1af8adc8213 0x1af2062c4bd0189 0xbcc43741158aba) (w 0x49610f8984822f 0xa3c19b826f0931 0x126a0a5c567043e 0x3ac46f414f9106))) (q (q (w 0x546001825d03fa 0xc9a0a9c4a71571 0x57600181511152 0x4a2000c0011335) (w 0x4bc0f741298abe 0x123443841658262 0x13fc28441718916 0x5e62c6849a82e7)) (q (w 0x15d20c1c3710935 0x21bc415418d85aa 0x20aa060c0c1018e 0x65e04880c7911e) (w 0x1ec0b085b90c3d 0x239c24d407b832e 0xa5203dc07b032f 0x58430f80910062)))) (q (q (q (w 0xc62b4807b0182 0x187a03dc04f018d 0x126c034c0690222 0x1ee415807b111e) (w 0x1ee03d81971055 0x3cc43740c184aa 0x23c049861f05c2 0x28ac31840c78212)) (q (w 0x3843aa86d105c2 0x39e3f080db01ce 0x1fd44c8862d0bc1 0x39c0c0849b1052) (w 0x51c26487bd062a 0x31c38883b90efe 0x10c424d40e780da 0x340a380e707c2))) (q (q (w 0x1fc30f40e78182 0x4440f7407f810a 0x1e7403d882904a6 0x39c079c7bd0936) (w 0x28c16580f281cf 0x16e424d40a3818e 0xb6c1ab833481e7 0xac415a8ab3038a)) (q (w 0x31c38882870556 0x3ac415410980fe 0x5d208cc0d10232 0xdc052816d137e) (w 0xbc2148119006a 0x71405c813701a2 0x1c443ce87e10efe 0x4240ca807f018e))))) (q (q (q (q (w 0xbe1dc807b051a 0xc5405a87bb0de9 0x1f9c036802f0faa 0x1eac06387110182) (w 0x28c35980e70f92 0x101422b87bc805f 0x19bc30286470302 0x143c2748a2d0ce2)) (q (w 0x1ec120828d0516 0x28c3598085005e 0x1eac07387c9079e 0x1c4406087e700da) (w 0x3ac0ae402f818e 0x20ac09280690092 0x126c2b480c10f3a 0x24404a861f0062))) (q (q (w 0x101c1574031805e 0xbe01784010062 0x1e7a018c23710e9 0x1eb43d086e300be) (w 0x209c35f86a6806b 0x1b403c80710f72 0x20ac3db801d0d02 0x48c02f834d092e)) (q (w 0xddc00585d110ce 0x132400580350962 0x7626180310996 0x1c0c382805f0e25) (w 0xc400e80358daa 0xd200ec00b0992 0xd600584c90062 0xc42d389210065)))) (q (q (q (w 0x2c258837d0032 0x132400e84ed015e 0x15bc5084033806a 0x95c45d8817013e) (w 0x19540ff83a3074e 0x2a3c08e82f905be 0x140c10b84ed0ba2 0xcac0c340358252)) (q (w 0xde27685d1151e 0x43419e851904c9 0xcc415404989da 0x17e32e87568067) (w 0xca034c5d110bd 0x144266835b06a2 0x14626484cb049e 0x1c626585d101bd))) (q (q (w 0x1ee00c80af1055 0x126a03fc2d90935 0x166c24d409585be 0x2962c3849a8147) (w 0x126a05ac2e50935 0x131c24d40c191f6 0x3461b0849a818f 0x126a06fc9670935)) (q (w 0x1be424d40e79012 0x436220849a8213 0x126a08cc4ab0935 0x25ec24d412392d6) (w 0x51e223849a824b 0x126a0aec7a90935 0x2b1c24d41619442 0x61e23c849a82db)))))))) (q (q (q (q (q (q (q (w 0x126a0ccc39f0935 0x11dc24d419b963a 0x67e4de849a833b 0x126a0d0c3a90935) (w 0x84424d41a38af6 0x6d62fc849a835f 0x126a0ddc6cb0935 0x64c24d41c18c76)) (q (w 0x15e02b849a8327 0x126a0b5c16b0935 0xaa424d41c585ea 0x72614e849a838f) (w 0x126a0e6c2830935 0x44424d41d985ae 0x76e0f5849a8223 0x126a08ec11d0935))) (q (q (w 0x42c24d41dd87a6 0x41e083849a8217 0x126a055c0ab0935 0x2bc24d406b80d6) (w 0x78654c849a815f 0x126a094c1290935 0xdc24d4035806a 0x126024849a806f)) (q (w 0x126a019c0330935 0x1ec24d405180a2 0xac4155800e80f7 0x17342a4859c801f) (w 0x194a0f1c20b0b9e 0x22414941e58372 0x7ae10b85670562 0x2a0a0a6c5590299)))) (q (q (q (w 0xe437a41f78016 0x6cc3b040398efe 0x25820ffc7570dba 0x49c3e4420592ca) (w 0x169c18a41278dea 0x82615f8262840f 0x1dd204bc1b9012d 0x25e3298097153a)) (q (w 0xeb205fc0bf02f1 0xf5c29f8119040a 0x10bc39441198c16 0x1e8a0bcc08f0126) (w 0x146c20f420583d6 0x143a105c5d10736 0x24c047828903e6 0x2442106c4d30ba2))) (q (q (w 0x24c0b342118112 0x59e11387d48127 0x84e54882c31425 0x1e0210ec3cf0f91) (w 0x20fa113c37d11b2 0x4b4399422d832a 0x73c39542319002 0x8de2f487e2839f)) (q (w 0x89e113837d0ead 0x28d211cc8030efd 0xc041d6423d88f6 0x93618084ae847f) (w 0x2206fc30101bd 0xc0409240098602 0x93e18084b6824b 0x612129c3010a79))))) (q (q (q (q (w 0xc0411441858602 0x95618084808453 0xf6212bc3010605 0xc0439e425d8602) (w 0x15e180805684c7 0x150a059c3010165 0xc040b542658602 0x75618081d482d7)) (q (w 0x622121c3010485 0xc0405541898602 0x37618080dc8157 0x1c2024c3010091) (w 0xc0400740718602 0x4661808118801f 0x99e3cd85a70f0d 0x6020b6c49902d9))) (q (q (w 0x18dc302837f07da 0x5cc02882e884d7 0x1244ca405185f2 0xe8c1d3812507be) (w 0x174c0cf805100ba 0x8cc305855f1232 0x284110822301ce 0x892003c005000e)) (q (w 0x1c2af860b14f2 0x182c01a819e80a3 0x1d2c01b40358382 0x3941428095021a) (w 0xd400681db0826 0x132c00580570382 0x182c2af822500a2 0x1c05080e70466)))) (q (q (q (w 0x6d405f8176806b 0x7bc0fc85a1016a 0xe441ef83f30a56 0xde05789950826) (w 0x146524823d05dd 0x5d40bb81d301ad 0x15c08485a280af 0x280c0618051014a)) (q (w 0xe1c121804d00b2 0xdc00688b9020e 0x1334265800b0066 0x39c119860b0abe) (w 0xd410f8003000e 0x1382003c6630142 0xbdc06f800b0b82 0xebc1ef805d001a))) (q (q (w 0x2ac0d0814f047e 0xe3c305855f07ea 0x24d43084035800e 0x157c1fa80ab0342) (w 0x4241d18007071e 0x8fa01ac60b006a 0xde1c783af07aa 0xe84026c59701bd)) (q (w 0x182c2af8037013e 0xde0918011000e 0x51c0848935013d 0x182c2af8037074e) (w 0x1241498994806f 0x144fc802d0ade 0x157c27083b5030e 0x57449a83a3000e)))))) (q (q (q (q (q (w 0xdc2958011074e 0x182c0a38109006a 0x440268006805b 0x3412c4049805a) (w 0x5cc423819f015e 0x15dc02e822f050a 0xe844ba83c102ba 0x44003860b0abe)) (q (w 0xd401b826d0a56 0x22140244007805a 0x62003c55f000e 0x46001800d9052) (w 0x67a016c5a70031 0x55c09d81370272 0x21d422c82a4806b 0x31c05480db0162))) (q (q (w 0x86411a823b104e 0xd4088800902da 0x56c0b1835706b6 0x4cc130810b067e) (w 0xde480817c806b 0x28b2024c1ab0d21 0x32451a404d8d26 0x28c03f81bf0056)) (q (w 0x15e053895080a3 0x1744156818d0e71 0x16c1ee817480bb 0x23c0de8131118e) (w 0x92403185d109aa 0xd6c12b405b803e 0xdea031c1bb06ae 0x198431b80b103ca)))) (q (q (q (w 0x23c1a387e2811f 0x44444b408f8162 0x130c46f81bb03ba 0xcfc1a6837f052e) (w 0x11b405783950006 0x198431b808f06f6 0x136a047c0b103ca 0x2c40f2808f14e2)) (q (w 0x21da047c48f09ae 0x132430140958ba2 0xd0400c85a7090e 0x15c0c4409f899e) (w 0x28610f81e080af 0x18fa051c2670731 0x99c2ea40a584ce 0x1061338040814f))) (q (q (w 0x5c2054c2670225 0xcfc1f140ab84ce 0x30e0a080dc817f 0x6201ac035032d) (w 0x1334082406580ca 0x376266810281af 0xd92019c4cd0065 0x157c03540df8406)) (q (w 0x39600181ec80d7 0x1da061c0050185 0x21d41bb8347025a 0xcc443387e30b4e) (w 0x4b403340e7810a 0x1f8c43a8377068e 0x2c412f8867054a 0x29a4273848901ce))))) (q (q (q (q (w 0x1334264800b0f1a 0xa42e8850d0032 0xc3c179832703a6 0x9401380330402) (w 0xaf404e40678006 0xc9c0e980670412 0xbcc01184cb099a 0x940138033061e)) (q (w 0x132400382010006 0x8c02282568047 0xa4012830f05e6 0x8e26485d1004e) (w 0x9600c80030661 0x14e4150807913e5 0x175c3f38827079e 0x219c2d3825f000e))) (q (q (w 0x64264800b0ba2 0x88c01180050f1a 0x13241bb87e3004a 0x2e2013c4cd10ea) (w 0xa600c84cd0b4e 0x1c01b85d70981 0x1401485a70bca 0x8c00c84c90ba2)) (q (w 0x1aca014c12d0446 0x74c413843900de 0x102401985a700ba 0x4b401483190626) (w 0x64001834707a2 0x9443380270046 0x13241bb87e30016 0x1c0438485248047)))) (q (q (q (w 0x1fd4349817d0176 0x139c0ca837f0c5a 0x46c0df816b087a 0xa5c17d898705fe) (w 0x13342e88a510452 0x4440ab80b10996 0x31c07880db000e 0x132405784e90446)) (q (w 0xcc01180350482 0x237c12d40258006 0x1c01a80f1004a 0xc11180c70066) (w 0x8e01184c9000a 0x16b2012c0850229 0x582007c00f01a6 0x225425840278c16))) (q (q (w 0xde20e80aa8053 0x84a022c2b90d65 0xacc08f405d8ba2 0x6fa02ec05d0572) (w 0x992033c2ff05e6 0x1be1498295046a 0x292042c0b90efd 0x2b4176409d8bc6)) (q (w 0x17440618154814b 0x2ae099845b1226 0x292c43c808902a9 0x4cc27880ab0c56) (w 0x8440aa40ab8f2a 0x28d40e240b9831e 0x1f6406981cf0b5a 0x1840aa81eb00b6))))))) (w 0x3a4052862b08b6 0x2dc08b0172 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459641489936854962546992660494),(1,1581239),(3,15772426458),(4,98967590600839),(5,16980386015),(6,1523894),(7,3813531289156718643737033710862475),(8,1581242),(9,1139534413333717165),(10,711652309981650974),(11,195),(12,1523798),(14,8634089659020661211292),(15,123160269013145),(16,106697038655912803757285450),(17,123710024900743),(18,1085463728604979335),(19,16913359026),(20,7083765914680848203790),(21,16980345013),(22,1523833),(23,102816082419832),(24,105563720744993),(25,123710024974492),(26,102816619511965),(27,14315182362938596630619),(28,9335052405977895600161),(29,1597527),(30,704545),(31,139102986346653),(32,2312459633631955943477452344778786),(33,8265006138415116664865),(34,1085464828720381968),(36,1441187618846122009),(38,15237492543926395592746),(40,1139530564774568091),(43,76473450493254742402875598),(45,38884462532648880422233967784688140394),(46,8892335045212699459600),(47,5111761502069282085085691826634816),(49,65893615347971636235313286),(50,103915124400214),(51,1720501),(52,1004403334030155946),(53,1058465771683020955),(55,1071955679106089102),(56,1013432523785863336),(57,23878683284360327426474001),(59,4746544413541805826861177466486810),(61,15168389206),(62,986376289995858059),(63,12282405043),(64,131957369094310),(66,864778000075259937),(67,113812004331655),(71,8633900468799152070747),(73,1071952929991417991),(74,1085496717779263661),(75,1008911880117485601),(78,247613398103517349159771635746),(79,122610244862096),(80,100617059295379),(81,1824012830304206920),(83,1751918947952836614),(84,1010265462141132823407404638240),(85,579412461571299214816447701098),(86,986376289995956359),(87,124259445203127),(88,1499200),(89,1139534413803233425),(90,12282388627),(91,71939720181063231424790694),(94,1080994767620726919),(95,102816619380797),(96,124258908332215),(98,139103321718941),(99,102816619479190),(101,70730351788226114403811475),(102,55),(103,1067475719515660461),(104,1139542662825386197),(107,1013410532143874201),(108,1589839392301080608),(110,1013406134097363089),(111,70730536273670254154342569),(114,7158160946752088260742),(118,15704965226),(121,102815746965651),(122,7158160953350030549130),(123,544759813427459538689281114246),(124,4827792910220886359014929140433034),(125,240188176272914189469111025689),(128,86441553765684210439553055),(131,1017933374835564690),(135,8781668105863512318086),(139,100617462079638),(140,9335137999664885489858),(142,71032620132114319019466920),(147,981870488727281691),(148,129206442049670),(149,1139543211842838704),(159,986388934446801043),(161,8191178615430451437703),(164,986391134678147211),(165,8375664083211715469482),(166,132506990690473),(167,15839617194),(168,579414578150822326337904132230),(169,1139534415481356442),(170,122607224742041),(171,12550856883),(172,264946673867810079443064709137),(175,12765583798203610259485),(178,7158106903557298151558),(179,1135030266030391389),(180,1139543209426722990),(181,9003006506854553919663),(188,67706930236360894014677025),(193,134702322122872),(194,1135006073687965810),(197,1053925883809448025),(201,8670974137220986126474),(203,102816619511962),(204,2064579),(205,134154512982199),(206,139103992996021),(209,115),(211,58034269075629479643529248),(214,1441247545854009376),(215,8670974130622372847750),(216,1008911880117420065),(219,1008911879848984609),(221,7158183480145871085702),(223,16376283314),(227,6899906536317224304774),(228,102816619380886),(230,131404190376083),(232,8338856165106819391661),(234,589330187723301519778324537516),(236,139102919499954),(238,8633923006042635354284),(239,1139531664554606765),(241,76473450412170705508991157),(243,2312459641490674747247342876098591),(244,67708073970533808045621398),(248,702645114417717281),(249,124804368777350),(250,8855455091505742864550),(251,16980385967),(253,6862891440529069260833),(254,873793445264703622),(255,8265006138415385100321),(258,8855446074958558863519),(259,1008911880251170849),(261,131956362207400),(262,8228045090226443534479),(266,1004398935513636999),(270,981850696645730379),(275,1135012671697158205),(276,8781492451183856763022),(278,123709823868961),(280,27506087995559712257204246),(283,94909310753740082540675098),(284,708167596012793995236951728150),(287,116561924391106),(289,98967590600871),(293,70730388533078430749868174),(294,1139532216458084546),(295,8302034738949739716753),(297,98967590625448),(298,67404514336538341555822607),(299,119858848432296),(302,8781492451183856705675),(303,1966192),(305,8080516178031825715357),(309,1072128011564514447571298803734),(318,109411771653779054783848495),(320,29319845736439718850330655),(335,123709756252313),(338,1179664),(343,1818702),(349,1080988167665213608),(353,16174669993),(357,927828394523099279),(359,1058442130840871051),(379,119860996235410),(388,539798077934962516397459243039),(395,842260551895662620),(408,12885614656),(416,1687630),(420,1139513522008613021),(433,8191178614880561422481),(435,96768768483463),(443,1785946),(449,71939720181062679454105735),(459,132506319249577),(462,1957934),(469,12987070831177367224352),(476,193),(484,1013397337668722827),(493,131949449191503),(497,103366643867802),(504,16174882992),(508,12886425664),(513,123709823377553),(516,12081004712),(517,102264782659642),(548,3579078226246335963158),(550,8301755496530583838856),(557,999886538987937931),(567,29319845736440270149992480),(592,1134992876058189917),(598,1022417731935420554),(600,1572928),(608,1053944579064004651),(609,1277980),(610,10551893420373096783894),(634,8191142586083274047633),(635,86441406191725022686732313),(640,1013406134097330321),(647,1071980969953902726),(669,563003285641371677),(702,16980476085),(705,16443482301),(721,138554908508340),(722,13825605745),(728,10551803340134145040398),(747,71939720181062681064751242),(753,15089887040847405711394),(754,83568722436119),(758,8191178614880561479833),(759,8191142586633432547473),(762,3449113),(769,1835104),(773,1925347),(783,80273610948728),(784,3383611),(789,1053922586415644778),(794,13356005721448724906026),(800,1139543211641249949),(802,1914073277308387342),(805,2842945),(808,10201260056),(809,1245208),(812,100616723611694),(817,1925342),(820,2974017),(821,2973999),(827,8634085138376321482785),(828,8634085111984552419361),(829,8265145761001031032979),(835,8043483061248158343201),(841,3383659),(849,8633918497494601515146),(855,8634085138375918829601),(856,896306371543924372040243961903),(859,12282290222),(861,684627416971264024),(865,16174678185),(876,123709554942097),(888,453138950417373309717425946650),(909,1974494),(910,1053908289609916491),(919,1818831),(935,14508844018487257410486286),(937,86871620378763),(967,6862904954082770862138),(1009,1523770),(1016,123159127720049),(1017,131956429406328),(1018,3383583),(1024,10551947470165694996502),(1032,100617260703894),(1039,1441214007527989280),(1041,10551947470165694996494),(1042,86441775180659589822799886),(1043,1425454),(1044,1491031),(1045,182),(1057,19647258394216945615552526),(1067,3416379),(1068,2580767),(1072,2398346971951317434382),(1075,2064508),(1079,100617260753046),(1082,1294366),(1095,100617059385486),(1097,15973507238),(1103,199565723009056),(1104,12886393005),(1108,12550840474),(1113,11142315338119445266446),(1120,1022417731398590602),(1135,12886319256),(1144,4464548965583463874585),(1151,309504657042854804172140847118),(1155,986391685037965471),(1159,986376289995956366),(1167,1053937981860438159),(1181,37782289463144990367801366),(1183,2398346963154150572054),(1198,1441205211435073561),(1216,11806479192865622065184),(1217,999886538719502471),(1219,842273747780214938),(1220,1139540462862180509),(1233,1794255),(1235,8191178615430451511443),(1237,8191178615430451503246),(1249,1441187618846318624),(1250,122105197422654854925770786),(1268,71939720181062681064857742),(1270,6567734513308464062525),(1286,986391134678106271),(1294,824256600088977543),(1299,72844938756707060769087634),(1300,7084391984856363483200),(1302,13355924648408021327914),(1306,121510666330258),(1307,8191178618729053544595),(1313,122606217510990),(1325,1071985366658310313),(1336,15033630809),(1338,1071953480082833547),(1339,1080950778497720350),(1345,1818799),(1363,8191178615430451511449),(1366,589318098354388868700751118474),(1369,98967590600824),(1382,124806650757288),(1385,981870489063325789),(1386,15101190319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x16c098812f0c55 0x17441c1815480b7 0x16c00289830106 0x19e40d986ef0156) (w 0x135c3bc86770d5e 0xc076405b832a 0xb1412b405b80b6 0xc0d34061857e)) (q (w 0x18b4026818a8107 0x90419f837b0c16 0xcc3b880350376 0x1e7c001802309d2) (w 0x1ef400c87af00f6 0x66426584c91056 0x8c2026ca710016 0x102c22780070e3a))) (q (q (w 0x132c3d584cd002a 0x22e53884c90f92 0x2c3f784cd0105 0xca426484610f92) (w 0x54070808b1052 0x29c4266804d08c2 0xc41440158ca6 0x29c42668085009b)) (q (w 0x20e00a803d08c2 0x20c00a86510079 0x20e1af81ba802b 0x7244088051064d) (w 0x20c372844901b6 0x21c305808f0f7e 0xc00a84d50e06 0x55c3d7807b0f12)))) (q (q (q (w 0xcfc01040518032 0x1b9424888f109b6 0x1edc3df83cf0692 0x1ef400a860b011e) (w 0x640ab80030ee2 0x1ec3d780511486 0xef4115809c8043 0x24fc07f837f0686)) (q (w 0x122c2fa862d1386 0xa042ff87f5091a 0x1f7c39a8239025a 0x169c1bb87e30962) (w 0x840708003002a 0x219c04186f480a3 0x169c1bb81a70892 0x2bc1ca83290006))) (q (q (w 0x21d40708051010e 0x146010801509aa 0x90c2a38251029d 0x140ce8129035e) (w 0x187c05a81e8800b 0x64c07a80bd035e 0x182c002819d00ae 0x163ce84d30ba2)) (q (w 0x2acc0338a35007d 0x174405088df14b6 0xef405140578006 0x136c20889c50876) (w 0x270c1bf80fd01fe 0x20e31685f30cae 0x13a42be814d064d 0x1a4c13e8a2d0a6e))))) (q (q (q (q (w 0x130420b87e90106 0xc00a8057104e 0x15e3f387350fbe 0x1260af864b0091) (w 0x1acc55980610d85 0x122420c803f0c82 0x115420b80fb0fd2 0xf3c02486f500ae)) (q (w 0xddc2d380050fce 0x12c43f184d30682 0x1601080510006 0x143f780d90755) (w 0x169c1bb87e30962 0x160108003002a 0x60c29b80610ae9 0x1a4c0cd87f30a3e))) (q (q (w 0x11bc32b86b30846 0x1bd424884db0832 0x23c1e788670692 0xddc1a0860b0fce) (w 0x134c00a85d10b4e 0x1405784e902ae 0x472002c02100a2 0x182c26980a1020e)) (q (w 0x134c30581f50586 0x4641ed4021843e 0x133c3d5879d0ba2 0x2dc20c8044807f) (w 0xc2e8821f11be 0x93417d81e2808b 0x1b0c1f8854b0812 0x1e43a782970aea)))) (q (q (q (w 0x174402288270982 0x133c3d5803f0f3a 0x1ef4268871101c2 0x12600284cf0fe6) (w 0x2540c2807f004d 0x2a2013c60b072e 0x18b432b89c30bc6 0x210c3fa82990536)) (q (w 0xd1c070807909ee 0x182c01381f480a3 0x1141ed4027843e 0x219c0288827004e) (w 0x68c00a87690092 0xc3bf87350fbe 0x134438884cf0f56 0x5aa013c7bd000a))) (q (q (w 0x8a417d802b05fe 0x1162e8802f043e 0x25740ef833f03b9 0x18b432b84db0912) (w 0x11441384f70fea 0x1eac001877f007e 0x1ef42688711099e 0x11fc033403f82ae)) (q (w 0xbc10f82291152 0x2fc4ae402f8ba2 0x195c26d84a10276 0x209c27b87f50c5a) (w 0x1c44013803f005e 0x543de877f0f56 0x1426884cf0006 0x97c015805c804f)))))) (q (q (q (q (q (w 0x136c20b84190912 0x36c46f826b0cc2 0x542e8821f10de 0xfc411f402b8006) (w 0x1e2401482970256 0x20440b481e88053 0x105c12f802901b6 0x764015882700f2)) (q (w 0x134438180030ee2 0x640ab84cf0f3e 0x9543fa81808053 0x1944ae821b0c5a) (w 0xf8c4f6898701b6 0x14ec372813b0392 0x1c0c00a802910ce 0x14267879f09a2))) (q (q (w 0x640ab80030ee2 0x1630180270b4e 0x1405881b90c05 0x132400340059056) (w 0x227c5164015800a 0x6ec2748241067e 0x1dc403d801d006a 0x1e7c3db80030046)) (q (w 0x20ac00c87890f5e 0x132c26684c9007a 0x1f2449d81a68007 0x38400587ef0992) (w 0x214266877f0e22 0x1400a8003099a 0x1400a8003009a 0x1400a80030b4e)))) (q (q (q (w 0xa8402040038ca6 0x1744011810e800b 0x90c28740158996 0xa004c5d10012) (w 0xc24301401d8626 0xa013c0190b4e 0x33c4c440298632 0xac18c84088057)) (q (w 0xddc140848902ce 0x7c00e85a70c06 0x9c3f180190006 0x81c00c4027801a) (w 0x460088875004e 0x2844498a2704ad 0x174410f801d0052 0x7c0088829004f))) (q (q (w 0x20a2014c0190006 0x1ba015c019003a 0x20407c8a75041a 0x1744010821f0142) (w 0x440158029001a 0x71a008c003003e 0x1bc0a580eb0122 0x2bc0ab8087018e)) (q (w 0xc2e8821f003a 0x7c00884d51056 0x9c41540218006 0x9e0108003003e) (w 0x3ca014c01d1055 0x91c04981fd027a 0x174412e820b04ae 0x7c0138029040a))))) (q (q (q (q (w 0x8426980110006 0x240e888a08023 0xc267801f0c16 0x2d443740098022) (w 0x1a4010c1fd02a2 0xae401281d514ea 0x962e8821f1126 0x29d403483670041)) (q (w 0x9415d8acd0556 0x862e8821f1126 0x27c00f8009001a 0x2601580110006) (w 0xac410a8129016d 0x7c2e88201042e 0x2400884cf0006 0x1aca004c011013e))) (q (q (w 0x963b4871111fe 0x71c060847f032d 0x19ec0e4402783e6 0x52450e802701d6) (w 0x133c001801f02ae 0xee4004882b0022 0xc18c80708013 0x92008c01d0012)) (q (w 0x169c1bb87e3025a 0x6400484cd0992 0x28d42d181bf05a6 0x9bc0b7817501aa) (w 0x264023804f14ea 0x44125806d0596 0x132c26685d110ce 0x1c001803303a6)))) (q (q (q (w 0x24011800b0992 0x21d400e80b1043e 0x37a008c009099a 0x4400fc0210562) (w 0x13240038015003a 0x1f9a006c00d0012 0xd041bb87e303ce 0x1c00c84cb0b4e)) (q (w 0xc1c0d180090992 0x133443a800d104e 0xee400c88290012 0xe5418c8062801b) (w 0x13240018023015e 0x34001c82b0012 0x361dc80090066 0x542648007003d))) (q (q (w 0x694152801d0012 0x1892008c00d0162 0x411b84570c8a 0x1f9c0968347079e) (w 0x169c1bb87e310ce 0x1324006803d0346 0x209c03c80090016 0x132400383f9060e)) (q (w 0xd0441580110012 0xcc00180090996 0x2426688750012 0x45c03740018772) (w 0x438d4003843e 0x24ec06d86f08013 0x198a005c12d068e 0x75c062400d8002))))))) (q (q (q (q (q (q (w 0x56000872e8023 0xa00ec00904bd 0x454140038ace 0x7401687f0803f) (w 0x2c0fb88668043 0x18b40d687e30042 0xa005c01d0fea 0x2004413806d01b6)) (q (w 0x1f8c00581011046 0x860ac88268017 0x20ac1bb800b0681 0x12c00787528017) (w 0xc14985d700aa 0x1084359808d111e 0xcfc2b2817b043e 0x18b41bd83450dea))) (q (q (w 0x1fd431681ad0fea 0x1d40538036801f 0x64413828101c6 0x36c036801b0006) (w 0x1f540078239104a 0x97c3f187df0e6a 0x340bd80090016 0x84359400f805a)) (q (w 0x1fbc37a801115aa 0x130200dc347068a 0xcbc03680db0006 0x1fd431088231002) (w 0x1f9c00d837b0c5a 0x1c3f1802d025a 0x20ac1bb800b001e 0x93c042400387f2)))) (q (q (q (w 0x169c30182a50f3a 0x6a40bd8031007a 0xcc40018001034a 0x174a001c003007a) (w 0x12a4116400b8002 0x16c442c8236801f 0x6e3b48121068a 0xa010c0090fe5)) (q (w 0x8601680211346 0x1792011c01f104d 0x6c3a786f5053e 0x169c03c82a10982) (w 0x209c00c834104be 0xc010800d003e 0xc200dc3f90012 0xc010801b001e))) (q (q (w 0x1f3a001c01502f6 0x40c7400f80b6 0x7e00081908037 0x28da010c001134d) (w 0x422d40258002 0xa60008142804f 0xd8a015c001154d 0x42f6402d8002)) (q (w 0xce00085ee805f 0xaba01bc0010195 0x427a403f8002 0x11600089aa8083) (w 0x26a000c0010071 0x224413403984f6 0x1261678826808f 0x209a025caad104d))))) (q (q (q (q (w 0x9ec48f404d8a02 0x15613d86a280a3 0xda019c033104d 0x9ec07b403784f6) (w 0x106020882680af 0x1da02dc27b03b9 0x374413405d84f6 0x18e0bc882680c3)) (q (w 0x6a032c9e9104d 0x6dc0d8812f01d2 0x18e023819500c6 0x10c0ff878f005d) (w 0x102017c82b0772 0x105c1a0404181de 0x10e301825f002a 0xa844c086690d61))) (q (q (w 0x1f401480e480d3 0xe2037c1cb027e 0x2b400d805700a6 0x70c2548135121e) (w 0xee400188748037 0xe61dc83f88007 0x219c1a280110985 0x1cd43f38069000a)) (q (w 0x641a083770b4e 0x20ac00a80cd00de 0xc01c81a30fc6 0x169400680430046) (w 0x1600b825f002a 0xcc32c8165012d 0x65401480630082 0xb401380e48023)))) (q (q (q (w 0x169c0008226802f 0x22cc30a8857065e 0x83c035800f048a 0x13c0728025027e) (w 0xac022811b00da 0xee40178011012e 0x6540148017007a 0x6002882b0006)) (q (w 0x11c025804900c9 0xe7402680610d6e 0x40378006801f 0x92003c82b0006) (w 0x3941508861041e 0x1b4027805f044e 0xee406b80450166 0x1bc0ca8029002e))) (q (q (w 0x20ac0018001001e 0x460038015000a 0x237c033821b0485 0x39401280210192) (w 0x34423583c5089a 0x17200cc0290db2 0xd04433812715a6 0x1a1c00c82270b4e)) (q (w 0x1c008803903f6 0x5c000806f001e 0x65400a83b90052 0x144158003007a) (w 0x400a85a48003 0xec01e400184be 0x600480050002 0x4ec000400386ae)))))) (q (q (q (q (q (w 0x1e0a28000800b 0x2007c1410001 0x4f400040118266 0x660ab8000802f) (w 0x2010c35b0001 0x31c00040258182 0xae5148000804f 0x2016c19b0001)) (q (w 0x154000402f862e 0xe60cb80008067 0x201dc2630001 0xdc000404187c6) (w 0x1160e48000806f 0x2023c9070001 0x4c0004049839a 0x12e02d80008027))) (q (q (w 0x2026c0af0001 0xd4000404f941a 0x1f9c31a87ee8003 0x1eac10e87e6806b) (w 0x841294035806a 0x1aea001c03b0006 0x3c017802b0356 0x46c0224021802e)) (q (w 0x8c262817f01b6 0xfc0118079007e 0xbe40f80228057 0xba01dc00914ed) (w 0xae01587f50c5a 0x169c042401d803a 0x12c4415801d007a 0x3d4022402f90ea)))) (q (q (q (w 0x14e00c8007009e 0x54a021c0090085 0x1c029804f00b2 0x90403940558032) (w 0x100c0078039054a 0xb401385831182 0x15402682f70a0a 0x34068804b067e)) (q (w 0xbc00580130092 0x8c415803f0962 0xbec1b9400b8086 0xdc1e482690036) (w 0x1c029804f008e 0x1e00680230032 0xcfc1e480730549 0xe402080330482))) (q (q (w 0x4e011803f0032 0x5c46084ad004d 0x1c0268013001e 0x12c4017800b001a) (w 0x142003c0431056 0xe4020801f04d2 0xa40f8400b8046 0x3400580110042)) (q (w 0x20ac0048007032a 0xee400a802f0962 0x20ac00e84b0800f 0x1c1c01d803e8017) (w 0xc64003400b8016 0x2c103803c8023 0x12c4015825e8017 0xc02040139056))))) (q (q (w 0x19ac13f4003800a 0x97c2d382a1006a 0x4412080030962 0xf401880c50002) (w 0x10040048013032a 0x8c03c800d0016 0x643a882b007e 0x3c00b822301c9)) (q (w 0x20ac0778027008a 0x61dc80070002 0xe4c0004003872a 0x3340128748800b) (w 0x280030002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h92 h95 h107 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z906 82),Z1958,Z3464⟩,⟨Z330,(R (R Z1154 u31 31) u55 55),(R Z2325 u125 125),Z3854⟩,⟨(R Z591 u28 28),(R u82 Z1331 82),(R u115 Z2624 115),Z3969⟩,⟨(R (R Z749 u31 31) u47 47),(R u92 Z1643 92),Z2947,Z4078⟩⟩,⟨⟨(R u1 Z103 1),(R u115 Z962 115),(R u40 Z2031 40),Z3589⟩,⟨Z352,Z1191,Z2345,Z3903⟩,⟨Z621,(R (R u92 Z1443 92) u124 124),(R (R Z2722 u55 55) u61 61),(R Z3995 u107 107)⟩,⟨Z783,(R u98 Z1735 98),(R Z3015 u124 124),Z4104⟩⟩,⟨⟨(R u1 Z205 1),Z1023,(R u98 Z2151 98),Z3661⟩,⟨(R u65 Z443 65),Z1225,Z2375,Z3927⟩,⟨Z658,Z1501,Z2782,Z4030⟩,⟨Z806,(R u98 Z1828 98),Z3220,Z4124⟩⟩,⟨⟨Z275,(R u18 Z1083 18),Z2233,Z3764⟩,⟨Z519,Z1273,(R (R Z2482 u104 104) u128 128),Z3948⟩,⟨Z704,Z1538,(R u127 Z2846 127),Z4056⟩,⟨Z826,Z1901,Z3327,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z912 82),(R Z2006 u104 104),Z3489⟩,⟨Z334,Z1161,Z2329,Z3866⟩,⟨(R u92 Z597 92),(R u92 Z1369 92),(R (R u115 Z2641 115) u123 123),Z3974⟩,⟨Z759,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z971 18),Z2077,Z3596⟩,⟨Z400,Z1210,Z2359,Z3908⟩,⟨Z630,Z1447,Z2733,Z4000⟩,⟨Z787,(R u98 Z1740 98),(R u63 (R u59 Z3025 59) 63),Z4110⟩⟩,⟨⟨(R u65 Z225 65),Z1052,(R u98 Z2160 98),Z3703⟩,⟨(R u65 Z450 65),Z1229,(R u127 Z2411 127),Z3931⟩,⟨Z664,Z1507,Z2793,Z4037⟩,⟨Z811,(R Z1850 u104 104),(R (R Z3224 u125 125) u128 128),(R Z4131 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1107 82),Z2267,Z3801⟩,⟨Z539,Z1282,Z2488,Z3952⟩,⟨Z715,Z1542,(R u127 Z2852 127),(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z3339,(R Z4163 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z941 u51 51),(R u40 Z2013 40),Z3505⟩,⟨Z342,(R Z1179 u95 95),Z2333,Z3875⟩,⟨(R u92 Z605 92),(R u92 Z1421 92),Z2647,(R Z3979 u124 124)⟩,⟨(R Z774 u95 95),(R u98 (R u65 Z1692 65) 98),Z2966,Z4088⟩⟩,⟨⟨Z172,(R u92 (R u82 Z998 82) 92),Z2109,Z3616⟩,⟨(R Z404 u104 104),Z1214,Z2364,Z3914⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),(R Z2748 u125 125),Z4010⟩,⟨Z792,Z1779,(R u59 Z3073 59),(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),Z1059,(R u59 Z2180 59),Z3739⟩,⟨Z486,Z1234,(R u127 Z2424 127),(R Z3938 u124 124)⟩,⟨Z669,Z1528,Z2802,Z4045⟩,⟨Z815,Z1867,(R u127 Z3260 127),Z4137⟩⟩,⟨⟨Z309,(R u82 Z1114 82),(R (R Z2299 u47 47) u61 61),Z3809⟩,⟨Z546,(R u18 Z1306 18),Z2541,Z3957⟩,⟨Z719,Z1551,(R (R Z2906 u104 104) u128 128),(R Z4068 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z3412,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨Z88,Z951,(R u40 Z2020 40),Z3543⟩,⟨Z348,Z1184,Z2341,Z3897⟩,⟨Z613,(R u92 Z1428 92),(R u115 Z2680 115),Z3988⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),Z2997,Z4098⟩⟩,⟨⟨Z187,(R u82 Z1009 82),(R u34 Z2131 34),Z3620⟩,⟨(R u1 Z426 1),Z1218,Z2369,Z3919⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),Z2755,Z4016⟩,⟨Z796,(R u40 (R u34 Z1810 34) 40),(R (R Z3198 u61 61) u64 64),(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1070,Z2224,Z3759⟩,⟨(R Z510 u66 66),Z1265,(R u40 Z2446 40),Z3942⟩,⟨Z695,Z1533,(R u127 (R u115 Z2837 115) 127),Z4052⟩,⟨Z819,Z1892,Z3319,Z4144⟩⟩,⟨⟨Z320,(R u82 Z1121 82),Z2306,Z3829⟩,⟨(R Z564 u107 107),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3962⟩,⟨Z723,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2911 u104 104) u128 128),Z4074⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3458,(R u18 (R Z900 u2 2) 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z907 82),(R u40 Z1962 40),Z3465⟩,⟨Z331,(R (R Z1155 u31 31) u55 55),(R Z2326 u125 125),Z3860⟩,⟨(R u92 Z594 92),(R u82 Z1332 82),(R u115 Z2630 115),(R Z3970 u107 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u92 Z1644 92),Z2948,Z4079⟩⟩,⟨⟨(R u65 Z115 65),(R u115 Z963 115),Z2064,Z3591⟩,⟨Z353,Z1192,Z2356,Z3905⟩,⟨Z622,(R (R u92 Z1444 92) u124 124),(R (R Z2724 u55 55) u61 61),(R Z3996 u107 107)⟩,⟨Z784,(R u98 Z1736 98),(R Z3017 u124 124),Z4105⟩⟩,⟨⟨(R u1 Z206 1),Z1032,(R u98 Z2152 98),Z3680⟩,⟨(R u65 Z446 65),Z1226,Z2377,Z3928⟩,⟨Z659,Z1502,Z2783,(R Z4032 u124 124)⟩,⟨Z807,(R u98 Z1839 98),Z3221,Z4125⟩⟩,⟨⟨Z281,(R u18 Z1087 18),Z2235,Z3765⟩,⟨Z525,Z1274,(R (R Z2485 u104 104) u128 128),Z3949⟩,⟨Z705,Z1539,(R u127 Z2847 127),Z4058⟩,⟨Z827,Z1903,Z3328,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z914 82),(R Z2007 u104 104),Z3495⟩,⟨Z335,Z1167,Z2330,Z3868⟩,⟨(R u92 Z599 92),(R u92 Z1370 92),(R (R u115 Z2642 115) u123 123),Z3976⟩,⟨Z763,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4083⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z982 18),Z2088,Z3613⟩,⟨(R Z401 u104 104),Z1211,Z2361,Z3909⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2736,Z4002⟩,⟨Z789,(R u98 Z1742 98),(R u63 (R u59 Z3030 59) 63),(R Z4112 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z1053,(R u98 Z2161 98),Z3733⟩,⟨(R u65 Z452 65),Z1230,(R u127 Z2416 127),Z3933⟩,⟨Z666,Z1510,Z2794,(R Z4039 u107 107)⟩,⟨Z812,Z1852,(R (R Z3225 u125 125) u128 128),Z4132⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1108 82),(R (R Z2273 u107 107) u124 124),Z3803⟩,⟨Z541,Z1288,(R Z2512 u51 51),Z3953⟩,⟨Z716,Z1545,Z2859,Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1917 34) 40),Z3341,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z948,(R u40 Z2016 40),Z3536⟩,⟨Z343,(R Z1180 u95 95),Z2336,Z3881⟩,⟨(R u92 Z607 92),(R u92 Z1423 92),Z2664,Z3980⟩,⟨(R Z775 u95 95),(R u98 (R u65 Z1694 65) 98),Z2977,Z4090⟩⟩,⟨⟨Z176,(R u82 Z1000 82),(R Z2112 u107 107),Z3617⟩,⟨(R Z405 u104 104),Z1215,Z2365,(R Z3916 u124 124)⟩,⟨Z647,Z1481,(R Z2750 u125 125),Z4012⟩,⟨Z793,(R u115 Z1791 115),(R u59 Z3074 59),(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),Z1063,(R u59 Z2184 59),Z3741⟩,⟨Z497,Z1235,(R u127 Z2428 127),Z3939⟩,⟨Z670,Z1529,Z2804,Z4047⟩,⟨Z816,Z1877,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4138⟩⟩,⟨⟨Z310,(R u82 Z1115 82),(R (R Z2300 u47 47) u61 61),Z3816⟩,⟨Z550,(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨Z720,Z1552,(R Z2907 u128 128),Z4069⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3432,(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u115 Z952 115),(R u40 Z2021 40),Z3553⟩,⟨Z349,Z1187,Z2342,Z3899⟩,⟨Z618,(R u92 Z1432 92),(R Z2699 u124 124),Z3992⟩,⟨Z780,(R u98 Z1730 98),Z2998,(R Z4099 u124 124)⟩⟩,⟨⟨(R Z190 u66 66),(R u92 (R u82 Z1010 82) 92),(R u34 Z2135 34),Z3632⟩,⟨(R u65 Z437 65),Z1222,Z2370,Z3921⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2776,Z4019⟩,⟨Z797,(R u40 (R u34 Z1811 34) 40),(R (R Z3199 u61 61) u64 64),(R Z4121 u107 107)⟩⟩,⟨⟨Z244,Z1072,Z2228,Z3760⟩,⟨Z512,Z1267,(R (R Z2458 u47 47) u64 64),Z3944⟩,⟨Z700,Z1534,(R u127 Z2840 127),Z4053⟩,⟨Z821,Z1894,Z3321,Z4146⟩⟩,⟨⟨Z323,Z1129,Z2307,Z3830⟩,⟨Z565,(R u92 (R u82 Z1325 82) 92),(R u98 (R u82 Z2583 82) 98),Z3965⟩,⟨Z724,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2912,Z4075⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),Z3460,(R u82 Z901 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z909 82),(R (R Z1984 u47 47) u55 55),Z3467⟩,⟨Z332,Z1156,(R Z2327 u125 125),Z3861⟩,⟨Z595,(R u82 Z1334 82),(R u115 Z2633 115),Z3971⟩,⟨Z754,(R u92 Z1649 92),Z2958,Z4080⟩⟩,⟨⟨(R u65 Z125 65),Z964,Z2065,Z3594⟩,⟨Z380,Z1199,Z2357,Z3906⟩,⟨Z624,(R (R u92 Z1445 92) u124 124),(R (R Z2726 u55 55) u61 61),Z3997⟩,⟨Z785,(R u98 Z1737 98),(R u63 (R u59 Z3019 59) 63),Z4106⟩⟩,⟨⟨(R u1 Z207 1),Z1038,(R u98 Z2154 98),Z3684⟩,⟨(R u65 Z447 65),Z1227,Z2378,(R Z3929 u107 107)⟩,⟨Z660,Z1503,Z2787,Z4034⟩,⟨Z808,(R u98 Z1840 98),Z3222,Z4126⟩⟩,⟨⟨Z287,(R u18 Z1095 18),Z2242,Z3773⟩,⟨Z530,Z1277,(R (R Z2486 u104 104) u128 128),(R Z3950 u107 107)⟩,⟨Z706,Z1540,(R u127 (R u115 Z2849 115) 127),Z4060⟩,⟨Z828,Z1904,Z3335,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 (R Z916 u66 66) 82),(R Z2008 u104 104),Z3496⟩,⟨Z336,Z1171,Z2331,Z3873⟩,⟨(R u92 Z601 92),(R u92 Z1375 92),(R (R u115 Z2645 115) u123 123),Z3977⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4084⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z983 18),Z2096,Z3614⟩,⟨(R Z402 u104 104),Z1212,Z2362,Z3911⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2739,Z4004⟩,⟨Z790,(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3031 59) 63),Z4113⟩⟩,⟨⟨(R u65 Z227 65),Z1057,(R u98 Z2163 98),Z3735⟩,⟨Z455,Z1232,(R u127 Z2418 127),Z3935⟩,⟨Z667,Z1516,Z2799,Z4040⟩,⟨Z813,Z1854,(R (R Z3226 u125 125) u128 128),Z4134⟩⟩,⟨⟨Z300,(R u82 Z1109 82),Z2276,Z3806⟩,⟨Z543,(R u18 Z1293 18),(R u115 Z2525 115),Z3954⟩,⟨Z717,Z1546,(R (R Z2881 u55 55) u64 64),Z4066⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1918 34) 40),Z3375,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z949,(R u40 Z2018 40),Z3538⟩,⟨Z345,(R Z1181 u95 95),Z2338,Z3895⟩,⟨(R u92 Z608 92),(R u92 Z1425 92),Z2665,Z3984⟩,⟨Z777,(R u98 (R u65 Z1695 65) 98),Z2978,Z4094⟩⟩,⟨⟨Z184,(R u92 (R u82 Z1007 82) 92),(R u34 Z2125 34),Z3618⟩,⟨(R u1 Z417 1),Z1216,Z2367,Z3917⟩,⟨Z648,(R Z1494 u95 95),(R Z2752 u125 125),(R Z4013 u124 124)⟩,⟨Z794,(R Z1794 u107 107),(R (R Z3097 u28 28) u64 64),(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1064,(R u59 Z2186 59),Z3756⟩,⟨Z498,Z1259,(R Z2430 u107 107),Z3940⟩,⟨Z671,Z1530,Z2805,(R Z4048 u124 124)⟩,⟨Z817,Z1881,Z3317,(R Z4139 u124 124)⟩⟩,⟨⟨Z314,(R u82 Z1119 82),(R (R Z2302 u47 47) u61 61),Z3817⟩,⟨Z555,(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),(R Z3959 u124 124)⟩,⟨Z721,Z1606,(R (R Z2909 u104 104) u128 128),Z4070⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),Z3434,(R u18 Z891 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z960,(R u40 Z2028 40),Z3560⟩,⟨Z350,Z1189,Z2343,Z3900⟩,⟨Z619,(R u92 Z1437 92),Z2700,Z3993⟩,⟨Z781,(R u98 Z1731 98),Z3010,(R Z4100 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R u92 (R u82 Z1011 82) 92),(R u98 Z2145 98),Z3639⟩,⟨(R u65 Z440 65),Z1223,Z2371,Z3924⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),Z2779,(R Z4023 u107 107)⟩,⟨Z804,(R u40 (R u34 Z1812 34) 40),(R (R Z3200 u61 61) u64 64),(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z247,Z1074,Z2229,Z3762⟩,⟨Z513,Z1268,Z2462,Z3945⟩,⟨Z701,Z1535,(R u127 Z2841 127),(R Z4054 u107 107)⟩,⟨Z822,Z1899,Z3323,Z4148⟩⟩,⟨⟨Z328,(R (R Z1151 u31 31) u55 55),Z2309,Z3848⟩,⟨(R Z588 u28 28),(R u92 (R u82 Z1328 82) 92),(R u98 (R u82 Z2586 82) 98),Z3966⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u59 Z2914 59),Z4076⟩,⟨(R u82 Z902 82),(R u98 Z1950 98),Z3462,(R u82 Z902 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z910 82),Z2002,Z3488⟩,⟨Z333,Z1158,(R Z2328 u125 125),Z3864⟩,⟨Z596,Z1341,(R u115 Z2636 115),Z3972⟩,⟨Z757,(R (R Z1656 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z970,Z2076,Z3595⟩,⟨Z382,Z1202,Z2358,(R Z3907 u107 107)⟩,⟨Z628,(R (R u92 Z1446 92) u124 124),Z2732,Z3998⟩,⟨Z786,(R u98 Z1739 98),(R u63 (R u59 Z3024 59) 63),Z4107⟩⟩,⟨⟨(R u65 Z221 65),Z1051,(R u98 Z2157 98),Z3686⟩,⟨(R u65 Z449 65),Z1228,Z2379,Z3930⟩,⟨Z663,Z1504,Z2788,Z4035⟩,⟨Z810,(R u98 Z1841 98),Z3223,Z4129⟩⟩,⟨⟨Z288,(R u82 Z1103 82),Z2262,Z3774⟩,⟨Z531,Z1280,(R (R Z2487 u104 104) u128 128),Z3951⟩,⟨Z713,Z1541,(R u127 (R u115 Z2850 115) 127),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3337,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z917,(R Z2009 u104 104),Z3500⟩,⟨Z340,(R Z1177 u95 95),Z2332,Z3874⟩,⟨(R u92 Z603 92),(R (R Z1393 u95 95) u123 123),(R (R u115 Z2646 115) u123 123),Z3978⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1689 65) 98),Z2965,Z4086⟩⟩,⟨⟨Z139,(R u82 Z997 82),Z2100,Z3615⟩,⟨(R Z403 u104 104),Z1213,Z2363,Z3913⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),(R Z2747 u125 125),Z4008⟩,⟨Z791,(R u115 Z1778 115),(R u63 (R u59 Z3037 59) 63),(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),Z1058,(R u59 Z2173 59),Z3738⟩,⟨(R Z484 u2 2),Z1233,(R u127 Z2422 127),Z3936⟩,⟨Z668,Z1527,Z2800,Z4043⟩,⟨Z814,Z1866,(R (R Z3227 u125 125) u128 128),Z4136⟩⟩,⟨⟨Z308,(R u82 Z1113 82),(R (R Z2297 u47 47) u61 61),Z3808⟩,⟨Z544,(R u18 Z1297 18),Z2539,Z3956⟩,⟨Z718,Z1547,Z2898,Z4067⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3384,(R Z4167 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u115 Z950 115),(R u40 Z2019 40),Z3540⟩,⟨Z346,Z1182,Z2339,Z3896⟩,⟨(R u92 Z611 92),(R u92 Z1426 92),(R u115 Z2679 115),Z3986⟩,⟨Z778,(R u34 Z1723 34),Z2989,Z4096⟩⟩,⟨⟨Z185,(R u82 Z1008 82),(R u34 Z2126 34),Z3619⟩,⟨(R u1 Z423 1),Z1217,Z2368,Z3918⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),Z2753,(R Z4014 u124 124)⟩,⟨Z795,Z1799,Z3177,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1065,(R u59 Z2190 59),Z3758⟩,⟨(R Z509 u66 66),Z1262,Z2435,Z3941⟩,⟨Z693,Z1532,(R u127 Z2834 127),Z4050⟩,⟨Z818,Z1886,Z3318,Z4140⟩⟩,⟨⟨Z318,(R u82 Z1120 82),Z2303,Z3823⟩,⟨(R Z560 u107 107),(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨Z722,Z1620,(R (R Z2910 u104 104) u128 128),Z4072⟩,⟨(R u18 Z894 18),(R u98 Z1938 98),Z3452,(R u18 Z894 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u115 Z961 115),(R u40 Z2029 40),Z3561⟩,⟨Z351,Z1190,Z2344,Z3902⟩,⟨Z620,(R (R u92 Z1442 92) u124 124),(R (R Z2721 u55 55) u61 61),Z3994⟩,⟨Z782,(R u98 Z1732 98),(R Z3013 u124 124),(R Z4103 u107 107)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1012 82),(R u98 Z2148 98),Z3641⟩,⟨(R u65 Z441 65),Z1224,Z2374,Z3925⟩,⟨Z657,Z1500,Z2781,Z4029⟩,⟨Z805,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),(R Z4123 u107 107)⟩⟩,⟨⟨(R Z270 u2 2),Z1076,Z2230,Z3763⟩,⟨Z517,Z1271,Z2465,Z3946⟩,⟨Z702,Z1536,(R u127 (R u115 Z2843 115) 127),Z4055⟩,⟨Z823,Z1900,Z3325,(R Z4149 u124 124)⟩⟩,⟨⟨Z329,(R (R Z1153 u31 31) u55 55),Z2315,Z3849⟩,⟨(R Z590 u28 28),(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2587 82) 98),Z3968⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2922,(R Z4077 u124 124)⟩,⟨(R u82 Z903 82),(R Z1955 u104 104),Z3463,(R u82 Z903 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
