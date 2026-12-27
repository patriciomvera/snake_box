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
private def s2088312 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603905054) (lf 155655) (lf 155655)) (lf 8265006124671624773776) (lf 1597507) (lf 139104396091597)) (node (node (lf 25840603750411) (lf 105565599039546) (lf 25840603750411) (lf 25840603750411)) (lf 129204227498123) (lf 15906611405) (lf 3187075)) (node (node (lf 47830433718279) (lf 131956025983066) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607917) (lf 1777753) (lf 3260741)) (node (lf 121506572230797) (lf 1482905) (lf 1794255) (lf 83572547584016))) (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 1876173) (lf 16175136944)) (node (node (lf 96217938911371) (lf 12885606464) (lf 96217938911371) (lf 96217938911371)) (lf 15906218155) (lf 7583948873) (lf 3522841)) (node (node (lf 819742003734659206) (lf 133056611369066) (lf 819742003734659206) (lf 819742003734659206)) (lf 102816619602099) (lf 1794139) (lf 3359063)) (node (lf 1288047087694561294) (lf 846779546229620890) (lf 8929278099347788546210) (lf 15369109520))) (node (node (node (lf 92918464454791) (lf 16241680498) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 13490512009) (lf 16443662549)) (node (node (lf 720655664502898824) (lf 15033983072) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524510375) (lf 133605361361107) (lf 3211559)) (node (lf 32437539397643) (lf 4094074901) (lf 53332555817037) (lf 3539297)) (node (lf 53328528793625) (lf 68723839311901) (lf 1974505) (lf 10201251864))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 129207314768011) (lf 2072701)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 14295916693) (lf 3391803)) (node (lf 120409073885339) (lf 1396146124410372118) (lf 121510733389981) (lf 3482023)) (node (lf 106113677910173) (lf 139100905971869) (lf 129207851638955) (lf 10469687324)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 352291) (lf 811075) (lf 9298240007368016167116)) (node (node (lf 43432789794823) (lf 12482953274) (lf 43432789794823) (lf 43432789794823)) (lf 129205167022219) (lf 5302214727) (lf 3293443)) (node (node (lf 30238650327047) (lf 15369764960) (lf 30238650327047) (lf 30238650327047)) (lf 132503030800529) (lf 53332287348761) (lf 3342663)) (node (lf 121508719730837) (lf 1384601) (lf 1843297) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 704547) (lf 11208302727) (lf 11208302727)) (lf 1876141) (lf 47834058006599) (lf 7718199347)) (node (node (lf 113811198828687) (lf 15369502784) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 7583948817) (lf 3359007)) (node (node (lf 10330573015638421454856) (lf 138554706460786) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 102816619585683) (lf 1558296054712647706) (lf 3391835)) (node (lf 10805829775) (lf 102816283967642) (lf 958565) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 102266258800686) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 1044953874296258696) (lf 16980549845)) (node (node (lf 792721505079361672) (lf 15705071722) (lf 792721505079361672) (lf 792721505079361672)) (lf 96768768688294) (lf 1744981) (lf 3359023)) (node (lf 32437673615371) (lf 12685058227) (lf 68725718605853) (lf 3178857)) (node (lf 18143888220177) (lf 106115557187741) (lf 1908905) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 630859) (lf 1711436585662906428)) (node (node (lf 46731190542357) (lf 14630469718) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 16443482325) (lf 3277117)) (node (lf 120409073901723) (lf 100617327796375) (lf 139103322218701) (lf 3252619)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 129207784521898) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 1859779) (lf 9298240007367613317292)) (node (node (lf 87420906365067) (lf 15369453626) (lf 87420906365067) (lf 87420906365067)) (lf 8633913991695749628042) (lf 113813078204559) (lf 3482023)) (node (node (lf 100615582834835) (lf 138553498501216) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 15101272277) (lf 3342667)) (node (lf 8117414157133615939732) (lf 33539064422427) (lf 1585320401323098144) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 13490512007) (lf 134156727894226)) (node (node (lf 7600842271574514024582) (lf 138551351017536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1433647) (lf 6510157841) (lf 3490079)) (node (lf 14563942553) (lf 6863008549520194945170) (lf 14832853147) (lf 3539291)) (node (lf 720663361889681550) (lf 35738222026781) (lf 2007269) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 3288670217) (lf 58829979639883) (lf 942135)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 96218677297294) (lf 5704933397) (lf 3522863)) (node (lf 50031738707979) (lf 2007221) (lf 105181121531399715324264476) (lf 3391851)) (node (lf 53328528777233) (lf 103916399599773) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 119858981978166) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 893005) (lf 139104664395965)) (node (node (lf 954862087250813074) (lf 15704342614) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849709) (lf 48934106587159) (lf 3440961)) (node (lf 8043618172539877081226) (lf 12953510057) (lf 139103053652125) (lf 3449251)) (node (lf 123705863938193) (lf 1441187618913386528) (lf 68726792478765) (lf 10940039198)))) (node (node (node (node (lf 873787397950750854) (lf 12482723875) (lf 873787397950750854) (lf 873787397950750854)) (lf 434217) (lf 1679561) (lf 132507057856689)) (node (node (lf 96216999387271) (lf 138550948364346) (lf 96216999387271) (lf 96216999387271)) (lf 90673421238059478307651596) (lf 6510207053) (lf 3244301)) (node (node (lf 100615985488019) (lf 16242221170) (lf 100615985488019) (lf 100615985488019)) (lf 32439284441139) (lf 123709622395033) (lf 3490127)) (node (lf 1302559) (lf 1414162721943142426) (lf 123709823844512) (lf 9664380944))) (node (node (node (lf 7305658333200028598407) (lf 15704809578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 729161) (lf 2007157)) (node (node (lf 79724190736521) (lf 1597526) (lf 79724190736521) (lf 79724190736521)) (lf 1360113478899417126) (lf 50033618231379) (lf 3260709)) (node (lf 17044376608779) (lf 8929061901273685835922) (lf 14698569883) (lf 3408225)) (node (lf 35736342749213) (lf 68723570860077) (lf 15570878630) (lf 105563317338136))) (node (node (node (lf 5033517067) (lf 11677769774) (lf 5033517067) (lf 5033517067)) (lf 11342766217) (lf 129206509478091) (lf 2007273)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 7852433429) (lf 3408183)) (node (lf 102814874558611) (lf 1499191) (lf 123709890977949) (lf 3244397)) (node (lf 53330676293657) (lf 139101174472885) (lf 1630362445917274154) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 96218878664843) (lf 7315496973) (lf 139104597278908)) (node (node (lf 47830433718291) (lf 123159932829786) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783057) (lf 47834326425623) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 1499305) (lf 9298154428528259072156) (lf 3391869)) (node (lf 123708011454617) (lf 175926222913568) (lf 132507057873069) (lf 105563719991326))))) (node (node (node (node (node (lf 548871) (lf 119857371365406) (lf 548871) (lf 548871)) (lf 8265006124671624741008) (lf 581699) (lf 139104396091565)) (node (node (lf 43432789794827) (lf 12482797626) (lf 43432789794827) (lf 43432789794827)) (lf 102816082649227) (lf 15906480269) (lf 3195139)) (node (node (lf 47832447000599) (lf 133055537627226) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 53332287348821) (lf 3293509)) (node (lf 121508719730843) (lf 12953395353) (lf 1794207) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 1876181) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 119859653066816) (lf 113811198697611) (lf 113811198697611)) (lf 12685025453) (lf 5302198289) (lf 3375389)) (node (node (lf 48929945346069) (lf 138554169589866) (lf 48929945346069) (lf 48929945346069)) (lf 133602945179827) (lf 51133398278171) (lf 3424599)) (node (lf 1288046537603203086) (lf 103366643826858) (lf 827491) (lf 128652524994576))) (node (node (node (lf 110510650499207) (lf 16912449571) (lf 110510650499207) (lf 110510650499207)) (lf 12282355879) (lf 15638143177) (lf 16443662517)) (node (node (lf 792713258540826760) (lf 1597541) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524510351) (lf 133604958691475) (lf 3309863)) (node (lf 50031738724379) (lf 7852236853) (lf 68725987057755) (lf 3162467)) (node (lf 35736342749201) (lf 95509714830349899516968988) (lf 16175145161) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 1384585) (lf 8043708269824413548682) (lf 68726792364093)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 14832836821) (lf 3473723)) (node (lf 102815008776339) (lf 12282388647) (lf 139103053766813) (lf 3539313)) (node (lf 88521357598865) (lf 139100905906333) (lf 129758144512202) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1630403) (lf 9298240007368016167084)) (node (node (lf 43433863536647) (lf 119859250413626) (lf 43433863536647) (lf 43433863536647)) (lf 6862972516324592599178) (lf 5302214671) (lf 3326211)) (node (node (lf 47830836371463) (lf 128657893703776) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607889) (lf 48934106505241) (lf 3162443)) (node (lf 121508719730829) (lf 864791196094234776) (lf 6510321753) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 1335382) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 47834057990151) (lf 134706483716275)) (node (node (lf 7600770206283894702214) (lf 128655746220096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906349229) (lf 7584096333) (lf 3408159)) (node (lf 10330573015638421438472) (lf 133603213631667) (lf 1558296054712582170) (lf 3440987)) (node (lf 10671579287) (lf 1548349) (lf 1876195) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 1663051) (lf 16980549813)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 792729753094504590) (lf 5973385299) (lf 3408175)) (node (lf 50029859659787) (lf 16443154611) (lf 68725987057749) (lf 3211625)) (node (lf 35736342732825) (lf 139101174472891) (lf 16175145161) (lf 128653061865496))) (node (node (node (lf 9887797121270329483274) (lf 13087719478) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 32438747504683) (lf 6241755211) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 15033172054) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 14832803989) (lf 3350935)) (node (lf 120409073868947) (lf 100617260679318) (lf 123709890863261) (lf 3277175)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 1941613) (lf 131951865233436)))) (node (node (node (node (lf 1597579) (lf 11678277678) (lf 1597579) (lf 1597579)) (lf 1466531) (lf 11953940565911115726914) (lf 1974385)) (node (node (lf 96216999387275) (lf 128655343566906) (lf 96216999387275) (lf 96216999387275)) (lf 1417261) (lf 13893197967) (lf 3514795)) (node (node (lf 87421443301511) (lf 16107044965) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497287824) (lf 123709622493337) (lf 3359055)) (node (lf 8117414157133615939724) (lf 1414163272303001642) (lf 15101305049) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 30239724199943) (lf 13893165191) (lf 134156727894194)) (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 7584096273) (lf 3522847)) (node (lf 14563877001) (lf 8929061901273753084066) (lf 121510733439179) (lf 3244381)) (node (lf 1318945) (lf 68723839311931) (lf 15638225063) (lf 95667712540696))) (node (node (node (lf 2885804043) (lf 11677646894) (lf 2885804043) (lf 2885804043)) (lf 7046766601) (lf 50033081278475) (lf 712759)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 7852466261) (lf 3162419)) (node (lf 87421711769747) (lf 12685058197) (lf 123709890978005) (lf 3457387)) (node (lf 53330676293661) (lf 139100906021037) (lf 59930564976683) (lf 86871887822876))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 58827026554891) (lf 630797) (lf 139104127525053)) (node (node (lf 954862087519248530) (lf 16107044950) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783081) (lf 5973401671) (lf 3473729)) (node (lf 1286173) (lf 12953510041) (lf 8265136760400524181660) (lf 3187075)) (node (lf 123708011454621) (lf 175926223011888) (lf 110016824868412175078228012) (lf 95668115193886)))) (node (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 1745097) (lf 16175169768)) (node (node (lf 113809185431687) (lf 12885450816) (lf 113809185431687) (lf 113809185431687)) (lf 11879686315) (lf 7583948877) (lf 3244303)) (node (node (lf 100615985488007) (lf 16912449637) (lf 100615985488007) (lf 100615985488007)) (lf 32439284424723) (lf 15101272217) (lf 3539279)) (node (lf 17044242358287) (lf 103916399648939) (lf 1859683) (lf 119856431841296))) (node (node (node (lf 1122313) (lf 16107044899) (lf 1122313) (lf 1122313)) (lf 11745435815) (lf 598025) (lf 68727329415221)) (node (node (lf 97316511015053) (lf 14630469699) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899417102) (lf 63228026216531) (lf 3309861)) (node (lf 32437673631771) (lf 1482805) (lf 990912328639266970) (lf 3473761)) (node (lf 53328528793629) (lf 68723570860061) (lf 15168225446) (lf 10201096216))) (node (node (node (lf 11476770955) (lf 15369355310) (lf 11476770955) (lf 11476770955)) (lf 15637749927) (lf 129207314784459) (lf 2007257)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 14564368595) (lf 3424567)) (node (lf 120407060603027) (lf 3691405351) (lf 139103053766869) (lf 3285391)) (node (lf 53330676293649) (lf 106115557073053) (lf 1630361895557480490) (lf 105563585773596))) (node (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 14832738507) (lf 139104060407996)) (node (node (lf 17044108140551) (lf 14630559834) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607919) (lf 5839151127) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 1499289) (lf 1843419) (lf 3416479)) (node (lf 123708011454609) (lf 12953559201) (lf 139104127639757) (lf 10603749406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155906297886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671490523280) (lf 614467) (lf 132507057627309)) (node (node (lf 43433863536651) (lf 13087752250) (lf 43433863536651) (lf 43433863536651)) (lf 129205167055019) (lf 1062970472097464460) (lf 3227907)) (node (node (lf 30238650327059) (lf 138553095848026) (lf 30238650327059) (lf 30238650327059)) (lf 106114751733905) (lf 48934106603545) (lf 3342661)) (node (lf 121508719763613) (lf 1581225) (lf 1695903) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 1876137) (lf 1026937276964864194) (lf 1990771)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 7584096335) (lf 3391773)) (node (node (lf 48930482233367) (lf 133057014022256) (lf 48930482233367) (lf 48930482233367)) (lf 102816485367955) (lf 50033349713947) (lf 3539287)) (node (lf 88521357615247) (lf 103366643826842) (lf 860261) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 11745419399) (lf 14564270217) (lf 139104664576213)) (node (node (lf 792721505079378060) (lf 1876163) (lf 792721505079378060) (lf 792721505079378060)) (lf 97318524477583) (lf 133605361344659) (lf 3309867)) (node (lf 32437673615379) (lf 7852171285) (lf 53332555816989) (lf 3309923)) (node (lf 53328528793617) (lf 106115557187765) (lf 16175145129) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 1908905) (lf 8634058123378647646346) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 16443449557) (lf 3506491)) (node (lf 120407194820755) (lf 12282388631) (lf 139103322218709) (lf 3277173)) (node (lf 106113677910161) (lf 7084401006900703232156) (lf 129758144512170) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 131951999451166) (lf 1597575) (lf 1597575)) (lf 811043) (lf 1663171) (lf 8855504637150434525356)) (node (node (lf 43433863667727) (lf 123157785346106) (lf 43433863667727) (lf 43433863667727)) (lf 8633859947400709554314) (lf 1504245711217672206) (lf 3350935)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 53332287332377) (lf 3244363)) (node (lf 6936696433977169445004) (lf 1531963) (lf 6510321697) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 12027628456416746422278) (lf 134706483585203)) (node (node (lf 7600842271574581174410) (lf 131954281152576) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15906218125) (lf 6510190609) (lf 3440927)) (node (lf 10805780629) (lf 133602945163411) (lf 1558295504352788506) (lf 3473755)) (node (lf 10671579279) (lf 35738222026805) (lf 1908965) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670247) (lf 50033081294923) (lf 9298262528114529304756)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 96768768688270) (lf 6241820755) (lf 3457327)) (node (lf 50031738740763) (lf 1548469) (lf 68725987057741) (lf 3342697)) (node (lf 53328528777241) (lf 103916399665309) (lf 16175145129) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 58827026571307) (lf 7315497035) (lf 139104664527069)) (node (node (lf 99516339658901) (lf 827478) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 16443416725) (lf 3375425)) (node (lf 120409073868939) (lf 12282405017) (lf 139103322218653) (lf 3309943)) (node (lf 123705863938201) (lf 1581121) (lf 68727060930667) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 1679555) (lf 7584194609)) (node (node (lf 113809185431691) (lf 131953878499386) (lf 113809185431691) (lf 113809185431691)) (lf 4094042157) (lf 13893165199) (lf 3547567)) (node (node (lf 100615985504407) (lf 16108003440) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 14564368537) (lf 3408207)) (node (lf 8117414155484147122316) (lf 1414163272303001626) (lf 15101304993) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 10846928731713944436742) (lf 927851487757353094) (lf 134156727763122)) (node (node (lf 2214731791) (lf 13826023502) (lf 2214731791) (lf 2214731791)) (lf 26941189316623) (lf 12396716463577138528272) (lf 3178789)) (node (lf 7969714099905612644488) (lf 8929043885775664726162) (lf 121510733439131) (lf 3318163)) (node (lf 18144022470681) (lf 33539064504349) (lf 15571108038) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 11879653543) (lf 99739700883462732043010058) (lf 205616325509174)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 5973385237) (lf 3309875)) (node (lf 87421711769739) (lf 16443220149) (lf 123709890977997) (lf 3506539)) (node (lf 35736342700049) (lf 139100906021021) (lf 1630362445917470794) (lf 95667980976156))) (node (node (node (lf 112711552966797) (lf 12214640694) (lf 112711552966797) (lf 112711552966797)) (lf 90068884478223274941366282) (lf 7315628109) (lf 139104597410012)) (node (node (lf 1237015) (lf 16241279062) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 5973401623) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 1581239) (lf 9298167940976811344028) (lf 3219847)) (node (lf 106113677861009) (lf 175926223011872) (lf 139104396091627) (lf 100066161770526)))) (node (node (node (node (lf 1006706695) (lf 12885426211) (lf 1006706695) (lf 1006706695)) (lf 1417379) (lf 1876169) (lf 132506990739632)) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (lf 12684992683) (lf 5302231057) (lf 3375385)) (node (node (lf 711652314142883974) (lf 16913309820) (lf 711652314142883974) (lf 711652314142883974)) (lf 63225878470707) (lf 14564270233) (lf 3211601)) (node (lf 1288047087694594070) (lf 103916399648923) (lf 13060808269526108487714) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 16107462768) (lf 40134926082057) (lf 40134926082057)) (lf 12282306727) (lf 14564270279) (lf 13724904574675183108148)) (node (node (lf 97317584773261) (lf 14631329882) (lf 97317584773261) (lf 97317584773261)) (lf 1360113478899384334) (lf 50033618214931) (lf 3326245)) (node (lf 50029859676187) (lf 4094074931) (lf 1810525) (lf 3490145)) (node (lf 18144022437905) (lf 68723839311925) (lf 1908841) (lf 13087473688))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 1450153) (lf 129207314800843) (lf 1908953)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 14832804051) (lf 3522871)) (node (lf 102814874558603) (lf 3691405335) (lf 121510733455517) (lf 3375473)) (node (lf 88521357631641) (lf 139101174472877) (lf 130307900334251) (lf 13087506460))) (node (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 102815948431499) (lf 15906480331) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 15369715802) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 5839052823) (lf 3195205)) (node (lf 121506840682651) (lf 12953493657) (lf 1843407) (lf 3539325)) (node (lf 8264866511433774596240) (lf 12953460897) (lf 139104127639725) (lf 13087522846))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 319523) (lf 680003) (lf 139104127393965)) (node (node (lf 25840603750407) (lf 113262180548666) (lf 25840603750407) (lf 25840603750407)) (lf 129204361715851) (lf 1695823) (lf 3260675)) (node (node (lf 47830836371475) (lf 15033213024) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607913) (lf 53332287348809) (lf 3211591)) (node (lf 121506572181645) (lf 1581209) (lf 123159933730974) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 13825761358) (lf 10134560903) (lf 10134560903)) (lf 1482925) (lf 1630279) (lf 7718330419)) (node (node (lf 113811198697607) (lf 12885729344) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 6510206993) (lf 3490077)) (node (node (lf 10330573015638421454868) (lf 138554572243056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 133603213615283) (lf 1558296054712647754) (lf 3359067)) (node (lf 10805829787) (lf 103366643761306) (lf 893029) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 12282290311) (lf 15638012041) (lf 139104664576181)) (node (node (lf 792721505079378056) (lf 15704342595) (lf 792721505079378056) (lf 792721505079378056)) (lf 96218744414351) (lf 981901281160872082) (lf 3375405)) (node (lf 50029859659795) (lf 1482931) (lf 68725718605909) (lf 3342691)) (node (lf 53330676293663) (lf 106115557187757) (lf 1908937) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 8634058124478159274122) (lf 1711436585663037500)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (lf 35737416572945) (lf 14564368533) (lf 3522875)) (node (lf 102815008776331) (lf 12282290327) (lf 123709890928797) (lf 3309941)) (node (lf 123708011454623) (lf 9298023808194401697964) (lf 129758144315562) (lf 15369207836)))) (node (node (node (node (lf 1204363) (lf 133051511095326) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 1728707) (lf 9298226494919463764140)) (node (node (lf 81605370651179753903570950) (lf 12483076154) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8633913990596238000266) (lf 13893198023) (lf 3449251)) (node (node (lf 87421443301523) (lf 133055940280416) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320616) (lf 53332287234073) (lf 3293515)) (node (lf 8117288054694580748428) (lf 33539064487963) (lf 6510288929) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 13893181639) (lf 133605898215603)) (node (node (lf 7600842271574581174406) (lf 133053792796736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8707709976289488486540) (lf 7584096329) (lf 3473695)) (node (lf 10268876937) (lf 133603213598867) (lf 14832853203) (lf 3490139)) (node (lf 10671546511) (lf 35738222026797) (lf 1941733) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 7046766631) (lf 58829979623499) (lf 942167)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 96768768655502) (lf 7852433491) (lf 3506479)) (node (lf 50031738707987) (lf 1482901) (lf 68725987057693) (lf 3359083)) (node (lf 35736342732817) (lf 139100906021045) (lf 15638012073) (lf 133051108442136))) (node (node (node (lf 95117487743115) (lf 12214517814) (lf 95117487743115) (lf 95117487743115)) (lf 32438747488267) (lf 761933) (lf 139104664527037)) (node (node (lf 117108525703317) (lf 1876054) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526737) (lf 5973401683) (lf 3408193)) (node (lf 8043492070650799079562) (lf 1499317) (lf 139103053717661) (lf 3342711)) (node (lf 106113677893777) (lf 35738221944865) (lf 62129722712141) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 12215148598) (lf 1597587) (lf 1597587)) (lf 368681) (lf 1745091) (lf 1657386792527921200)) (node (node (lf 87420906365063) (lf 133053390143546) (lf 87420906365063) (lf 87420906365063)) (lf 7315234829) (lf 113813011087502) (lf 3383707)) (node (node (lf 100615582834823) (lf 16241279077) (lf 100615582834823) (lf 100615582834823)) (lf 1466419) (lf 15101272265) (lf 3457359)) (node (lf 8117414157133615890572) (lf 1414163272302936090) (lf 15101272225) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 1646665) (lf 133605831098546)) (node (node (lf 3288473613) (lf 704579) (lf 3288473613) (lf 3288473613)) (lf 11142049619144025096206) (lf 1728595) (lf 3195173)) (node (lf 1269787) (lf 8929061900174174208146) (lf 14698569931) (lf 3375457)) (node (lf 18144022470673) (lf 68723570860085) (lf 15571108006) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 123156980039726) (lf 5033385995) (lf 5033385995)) (lf 1384615) (lf 99740291179273090748661770) (lf 16443580633)) (node (node (lf 10403094675) (lf 13825130574) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 6241820693) (lf 3359031)) (node (lf 102815008792731) (lf 16443154581) (lf 139103322218715) (lf 3539307)) (node (lf 53328528744465) (lf 106115557138589) (lf 1630362445917470762) (lf 100066027552796))) (node (node (node (lf 918828891648401546) (lf 15369420854) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816082665643) (lf 6241755149) (lf 139104597409980)) (node (node (lf 17044108140563) (lf 16912449622) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 5839151175) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 12282306713) (lf 9298167940976811278492) (lf 3375485)) (node (lf 123705863905425) (lf 1441187618913386528) (lf 132507057873101) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (lf 1482915) (lf 1745101) (lf 16175169712)) (node (node (lf 113811198713999) (lf 113262583201856) (lf 113811198713999) (lf 113811198713999)) (lf 11611234445) (lf 6510207049) (lf 3424537)) (node (node (lf 819738705199775878) (lf 131957099724906) (lf 819738705199775878) (lf 819738705199775878)) (lf 92487031301390908245950482) (lf 1008925627771322520) (lf 3162451)) (node (lf 1288047087694594062) (lf 102816351084699) (lf 16309379299) (lf 9664503824))) (node (node (node (lf 84122371432583) (lf 16241279011) (lf 84122371432583) (lf 84122371432583)) (lf 11342766215) (lf 15638012103) (lf 16980549875)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 32437539397651) (lf 7852171315) (lf 53332555817045) (lf 3514795)) (node (lf 35736342749209) (lf 68723839311917) (lf 1621353596925313064) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 11879653513) (lf 129206509461643) (lf 16376463576)) (node (node (lf 12013723795) (lf 15369617486) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 16443416787) (lf 3359035)) (node (lf 120407060603019) (lf 3691307031) (lf 139103053766861) (lf 3457393)) (node (lf 88521357631633) (lf 139101174472861) (lf 130307900137643) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 138550679928886) (lf 43433863553039) (lf 43433863553039)) (lf 129205167038635) (lf 13758980237) (lf 3162371)) (node (node (lf 47830836387863) (lf 128657491050586) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 12617969311018801217558) (lf 3227973)) (node (lf 121506572230805) (lf 1581237) (lf 1843359) (lf 3383707)) (node (lf 8265006124671624773784) (lf 106115489988768) (lf 130307900154029) (lf 113260301500446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae17082eb1095 0x24ac3c582df0f21 0x24b63bf86a89257 0x1dfc376492f8dda) (w 0x24ce0a6819c9263 0x1bd237bc6950ded 0x24d635883f90d26 0x16d249bc1370749)) (q (w 0x1dfc36449398b3e 0x24f649687369277 0x1aea36fc77f0dbd 0x104c10d87030e6a) (w 0x250649886c8927f 0x1d62359c6950d65 0x104c2f986ff0ed2 0x1d6614282d08be7))) (q (q (w 0x4dc4a1c269074d 0x1aa4364819f0576 0x4dc1d346a98d2e 0x251e16f83f8928b) (w 0x252636687610d5d 0x67a4a5c3b10fd5 0x9c415d494d829a 0x25463f987f7129f)) (q (w 0x254e0e381c30f39 0x2556109832f0031 0xc7c35a87730da5 0xecc1f946d38436) (w 0x2566014804c92af 0x67c4adc3ab126d 0x1a4437686af07ea 0x1b2636486cd0d2e)))) (q (q (q (w 0x25760e080fd0341 0x19da4afc3470661 0x1bb24b0c29d0542 0x17d430d49638dbe) (w 0x259e12185b692cb 0x6824b4c63f0c69 0x22624b5c3f7125e 0x22024b6c8b10792)) (q (w 0x25b64b683df07aa 0x25be3bc877b0e71 0x624b8c5cb0cbd 0x1cf24b9c8b91056) (w 0x25d637a873d8e7e 0x1c6238bc7610e2d 0x1a3c36d47198e7e 0x1de43bd86ee8d1f))) (q (q (w 0x56c0af80188db7 0x25e63bf872692ef 0x1a4c372497b8e6e 0x1b863bd86e092fb) (w 0x25f4397497f8d56 0x206c4bb888a92fb 0x20bc00c4977910a 0x5640ae882f917a)) (q (w 0x1dda4bbc97702c2 0x235400c498192f2 0x207c00c4983908a 0x230400c481f913a) (w 0x206c00c48339066 0x1594212481b910a 0xa9c1ff49858ad2 0xb224c3c3dd0cf6))))) (q (q (q (q (w 0x15f446b49898486 0x1b3634886cc9317 0x624c6c6f3057a 0x1b5a41bc425106e) (w 0xc5c1ca46d78efe 0x16bc2d88674931f 0x1c8e3b887229323 0x219a390c77f0e41)) (q (w 0x265645089938ca6 0x1fd44cbc6531001 0x21ac40b80189333 0x1b4634a86d0902f) (w 0x21fa4cdc2ed07fd 0x90c1b5499d8ca6 0x26862af8424933f 0x1ac23bcc77b0ef1))) (q (q (w 0x20ac11646938d26 0x1bec20946b191de 0x16bc2d886769057 0x2474422822c9347) (w 0x86c34686bc908b 0x1af602f82d08d1b 0xe8c07183630032 0x18ca4d2c277074e)) (q (w 0x26a62d589a78b62 0x26ae1d280650745 0x22ba4bac97507ed 0x26be45089ad8c9e) (w 0x1b624d8c64f121d 0x18fc31946d98dc2 0x26d62cf85e49367 0x1c4a4dbc98d07ed)))) (q (q (q (w 0x1dec39447138efe 0x26ee2cf86369373 0x197a4dec5c1124d 0x1c5c35749bf8c7e) (w 0x270e2e088f29383 0xf744e2c30107fd 0x13ac0c480f2938f 0x90c2dc418986a6)) (q (w 0x272e12182d09393 0x27361d983b10fdd 0x273e3f683b1112d 0x27463ea83c110c5) (w 0x274e20584110b75 0xe9a4eac9350341 0x6235ec2830d7a 0x624ebc813109e))) (q (q (w 0x23e2413c8b5104e 0x18c24ecc7e5027a 0xb324edc5ab0b62 0x181430d49dd8506) (w 0x2786221862093bf 0x16824f1c6910ebd 0x279600980670bce 0x1f94488854911f1)) (q (w 0xa7415585e693cf 0x1dfe3bf874e93d3 0xfe24f5c2dd07f1 0x18405f49ed931a) (w 0x99431049ef80b6 0x1d3e498874e93e3 0x97418649f387ea 0x27d636d83f4861b)))))) (q (q (q (q (q (w 0x183a4fbc4b311e5 0xd341d249f98b5e 0x1bb41fa49fb868e 0x27fe4b1839493fb) (w 0x1dcc33f4a0187ea 0x86c00286b51407 0x9b61368273140b 0x281e15d894107ed)) (q (w 0x19fe340867f0009 0xa3a340c6390ccd 0x1dec3654a098536 0x258e4b183969417) (w 0x1b9a506c3ab1285 0x153c33246958d2a 0x19403385e88dcf 0x18403185e8941f))) (q (q (w 0x284e25988e29423 0x1a463af86910de5 0x1e623afc5f50ce9 0x12cc3cc4a1593ee) (w 0x26862ad89a0942f 0xb3250cc7610ea5 0xb3250dc29d0546 0xc741ca4a1d84aa)) (q (w 0x288613885d8943f 0x19ea511c77b0ea1 0x170c30d4a258bd6 0x1d465058750944f) (w 0x1c7a505c2d30c41 0x1c2a38fc6fb0ee6 0x115437d870b8ee6 0xf2c33c4a298826)))) (q (q (q (w 0x28b6310880c9457 0x1e92517c6211159 0xb7c518c85f05ba 0x24ac5184a338562) (w 0x28d62f6866a9463 0x109251bc4a91159 0xeec3ed45558aaa 0x28ee25487909473)) (q (w 0xa8c1f24a3d915a 0x290628b8424947f 0x1092521c31706d5 0xd443264a4589ba) (w 0xd241f2464d8cbe 0x154e2a98554948f 0xc4618982210621 0xc4e3de87b10031))) (q (q (w 0x19aa2aac34d07fd 0x1bea34bc6970eee 0x1ec620980051406 0x280e18c831b1409) (w 0xea2524c59b0c65 0xf1c1d34a4b8656 0x23a40a187e0949b 0x19c41aa83ea949f)) (q (w 0x894024842494a3 0x295621e843494a7 0x15da4bac9750b21 0xdaa2bac575083e) (w 0x95c11645778656 0xea41b5834d04fe 0x18c252bc32b074a 0x155c33c44e989d2))))) (q (q (q (q (w 0x296e132865e94b3 0x2976423807b0f19 0x67452fc93d0b21 0x298e07f819c94c3) (w 0x1aaa532c32b0c6d 0x25fc0cf4a678ef6 0x113422987b094d3 0x114e1558674889b)) (q (w 0x19d41a682ab0459 0xf041fa4a6b94b6 0x183e240860e94db 0x1a5e29386970e4d) (w 0x132537c5ed0ba9 0x29c6131802b0882 0x1642539c5c10c41 0x299c3944a7589ea))) (q (q (w 0x53429589330e53 0x12f425c87b094cf 0x14642898424897b 0x14662888a408a27) (w 0x2906228813d0a55 0x188430d82a70c1d 0x1d4c3b0872c8c1f 0x11442ed85270ea7)) (q (w 0x6413c822c8ec3 0x67253bc2450476 0x940264a798276 0x14aa53dc0c9018a) (w 0x28741684a7d8a86 0x14a44bd8590943b 0x1a2c375871094ff 0x18ca388c00508ae)))) (q (q (q (w 0x129442b4a818656 0x2440f181b09507 0x2a1e252885e950b 0x2a2611e85c50b6d) (w 0x1f52545c6410c61 0x1c142094a8d87aa 0x2a3e01b85b68e0b 0x19aa548c59f1515)) (q (w 0x7641fa86db8db6 0x2a564248a938766 0x255254bc96f0cc9 0x3c1454a998512) (w 0x24f40ce4a9b8662 0x1d0437b8a6c927b 0x1b7637c86dc953b 0xeac1dd83a31091))) (q (q (w 0x8f454c8a9a953f 0x17242da85b7006e 0x18dc2f4834b045a 0x11f42ff859f0c62) (w 0x216c4098a91084a 0xdec3d94a9b909e 0x2a8e1d388489543 0x1bea552c10d0339)) (q (w 0x1bee20987430ee6 0x6cc0e383ff1095 0x16ec01a836a954f 0x172412b85b69553) (w 0x3c14585e89557 0x1094263847d0bfe 0x3840728a56955b 0x295e2cf84c7155a))))))) (q (q (q (q (q (q (w 0xcac4258a950f65 0x137c319837506f6 0x214c329884714ae 0x216c40985210a86) (w 0x167c54d85eb109e 0x172411e85b6952b 0x190c1918632955b 0x211c556822d155f)) (q (w 0x214c21286530bfe 0x213c42d88130982 0x19e2558c59f1536 0x109426d84dd14d6) (w 0x10d2535c5fb0c7e 0x17a42dd8463000e 0x184431982a106c6 0x211c52b841f09be))) (q (q (w 0x167c2be88530ca6 0x213c54d8a6b1562 0x211a52bc81310b6 0x2a8632985091542) (w 0x218c52b8a9510ad 0x204c558885514d6 0x204e54d884f10b6 0x104a37fc6ff0825)) (q (w 0x1d943ad87010956 0x295e33283430c7a 0x16d42db80370869 0x2a5621985ba94d7) (w 0x137c558c5c10cbd 0x204c2fb842509b6 0x204e54d884f10b6 0x179a54dc63f0ce9)))) (q (q (q (w 0xe62559c2690896 0xfc0604ab5829a 0x2ae60f8878a956f 0x2aee32183230c69) (w 0x14aa55ec37b0a3d 0x2ae42cc4abf829a 0x2b063ea8ab98952 0x104a561c53d0a92)) (q (w 0x166c31847038e06 0x4f45468848958b 0x1c7c2094a8d829a 0x1cbe39f872e8e3f) (w 0xfd4393c9310e4d 0x2a7654e85909263 0x17942f1806908c5 0x2b262b28674958f))) (q (q (w 0x2b2e0ab83c90749 0x29aa566c9850ce9 0x109422c86310cb2 0x178c42d884f1522) (w 0x186a548c8130b3e 0x1f40cf4acf8b82 0x256612c895895a3 0x92219bc213066d)) (q (w 0x103c2634249841e 0x168610a85a0898f 0xcd221ac40b0869 0x84414543358426) (w 0xa3e108828e8517 0x118a146c2110519 0x84c19c4463881a 0xcce10983328673))))) (q (q (q (q (w 0xa42198c2130661 0x103423242918422 0x18362d7860c88cb 0x1842233c40d08cd) (w 0x16bc30446118b5e 0x182e2d7860a8c13 0x28c24afc21312bd 0x8445044a3187da)) (q (w 0x29562058a549413 0x115a13ac20904e9 0x101422a4457880a 0x16fe2d285be88ab) (w 0xc7a31ec5a90c79 0x101c25f431f8416 0x81e1038234897f 0x167211ac4030859))) (q (q (w 0x82c369420d841a 0x16761088a76885b 0x2792369c4050e21 0x8241364711842a) (w 0x9b6202844c8413 0x2692226c4070979 0x1a2400244bd843a 0x1a2e34580048d13)) (q (w 0x12341c6830009 0x1a1c00246858d0a 0x1a1e35a821a800b 0x86a35ac6b70435) (w 0x1aec10d46b78d72 0xa6636382988437 0x104a35cc6fd0825 0x1dac32a44138e02)))) (q (q (q (w 0x1b1e3b686548d77 0x1a9232ac76f0ca9 0x1dc434f46a58ef6 0x1a9e39f86a68d3f) (w 0x1d0a350c6f90d41 0x1dcc35f46f98ee6 0x1a0e3ba86828d7f 0x1ae235ac7750d69)) (q (w 0x1da434246b98eea 0x1bf63b486fe8d0b 0x1ada002c75b0009 0x1d6c20946b78eb6) (w 0x1bfe39a870e8827 0x1c0a344c7350d11 0x1bac34547018e6a 0x83e10780188d17))) (q (q (w 0x6210fc21f0031 0x84400c4215842a 0x84e10980188423 0x6210ec21d0031) (w 0x20d400c46eb9042 0x1c3e3f880188e07 0x6239ac8410031 0x20e400c473f907a)) (q (w 0x663c480188e87 0x8b2005c00b0459 0x5411640118022 0x8b6411822c802b) (w 0x8362d184090419 0x8522d0c5ab0b41 0x100437542158822 0x1c0e46187028dd7)))))) (q (q (q (q (q (w 0x1c3a116c8c50459 0x234439a470f8ffa 0x1cfe466873e8e6b 0x623a1c8c90e85) (w 0x19438840198f2a 0x1d6e12383308e23 0x18ca3b4c0e7098d 0x107c26380e70cb2)) (q (w 0x15f42bd8a6b08c6 0x167c4da85e300d2 0x1dae42788131522 0x84a3b6c6e10729) (w 0xfd23b7c0110016 0x19414647718762 0xe9414e828c8ee7 0x3c07287758752))) (q (q (w 0x29043948a628ef7 0x1b523c4c7b3027a 0x1aaa3cac31f0d12 0x4f4552476d8eda) (w 0x13a626e84e88fe3 0x137e31984df0c6d 0x14f42b58a410fa9 0x15fc3f9857d10a2)) (q (w 0x67a410c57b10aa 0x27e2411c48d1382 0x20d630d8621054e 0x183241cc7290a59) (w 0x2b2441ec6790556 0x42c083868a9083 0x260429548c38342 0xeec2a481430cd6)))) (q (q (q (w 0x26963208ab0918b 0x29ba4f2c3db07fd 0x1f542cd8a410ea6 0x114429e856709d2) (w 0x7dc2a4878894ef 0x16643c587d50366 0x217c53b84a91572 0x214c427885b084a)) (q (w 0x15f4428857f0fe6 0x1dac42e857b10aa 0x29de2a48a408f13 0x216c21289a50f11) (w 0x12dc5624789909e 0x210255cc52d0baa 0x218c4c28645134a 0x213c42d84250f12))) (q (q (w 0x216c42785190ed6 0x1b6e36d83f68f13 0x9a4423832b153d 0x21242ec86530cd6) (w 0x25e44628a190eee 0x20843ea88418e5a 0x1144429853d0ad6 0x2902410c57d10a2)) (q (w 0x210622885491082 0x1e242f688211582 0x21442bf87f310a6 0x20863b5885d0afa) (w 0x183a54fc0e1098d 0x2b0642d860f8b82 0x2104562c5eb159d 0xa9c1864ac990a6))))) (q (q (q (q (w 0x7c42e08a730c36 0x166456487d503e6 0x1fcc410885f1582 0x21742be857f10a2) (w 0x29ba186c6610ed6 0x194c42348218b36 0x1d4e3a9852c9583 0x2b4e1d581370325)) (q (w 0x2b0642983751581 0x31456ac2d307ed 0xe943c583ab00e6 0x68409b807900fa) (w 0x3fc37b86b314c6 0x195c3194ad7837e 0x1d5c537859b14d6 0x214c427832b15ae))) (q (q (w 0x24b44fe4ad790a2 0x2b6e1d9893315b3 0x194c4238ad71092 0x3fc560884b037e) (w 0x21043ea851b0f66 0x214c42887f308a2 0x17b42be857f0b2e 0x1dac42e878910be)) (q (w 0x29a41cb4841861a 0x5400589d694d3 0x12dc31a4ac18022 0x2b7635981a095af) (w 0x17540de807d0eae 0x17ac2cd878b01fe 0x186c535830b0f66 0x213c2e08a730a36)))) (q (q (q (w 0x15f4428845110a6 0x21042bf87f3061a 0x298a56fc76b10ba 0x1bdc35983f715a6) (w 0x166c0df85d50eae 0xb4c3d985eb0906 0x29cc28d861b14d6 0x1f5456f884b0b82)) (q (w 0x21443f984511592 0x15fc2cb859310a6 0x213c18688410afa 0xc363b5885d0f12) (w 0x2ae2420cad90339 0xfd437689790efe 0x19be2f583ab0cde 0x292255cc13d14c5))) (q (q (w 0x288c1ca85d5062e 0x6d453186ab0dc2 0xf2c1ef88490faa 0x6fc3374a498756) (w 0x146c3d98a491096 0x214422888530b32 0x17ac3b5885d0afa 0x1fcc31f8679151a)) (q (w 0x1e242b48a9b0afe 0x212a524c30d10c6 0x29240d983fb0cde 0x18fc54d8679151a) (w 0x15fc42887f308a2 0xc3443185690afa 0xc363c4876b10ba 0x18842f582d30db5)))))))) (q (q (q (q (q (q (q (w 0x2152337c5c10c36 0x19a2186c30d0af6 0x114434b46db8ef2 0x193c42946978bda) (w 0x1ca4294476b90c2 0x292607781908f13 0x2b262f482a10c21 0x298a569c02f041d)) (q (w 0xd345604adf837a 0x296c33a86790bfa 0x672570c85b0c92 0x20f433a4ae3826e) (w 0x1524294483d8c92 0xd5433d4ae5827a 0x64c06b80f095cf 0x216c5604ae9832e))) (q (q (w 0x2bae0e989749583 0x149a25fc71f097d 0x15c4212471f88a2 0x2bbe33d8aed8ade) (w 0x12dc2f1844b0a4d 0x26d2578ca910b3e 0x7641fa4af384d2 0x2bde2f6866495eb)) (q (w 0xffa57cc4b70a51 0xf7c4254afb8616 0x2bfe1be8ac095fb 0x1882580c2d307f1) (w 0x250c4244b038616 0x2c162cf85e29287 0x213c21284c11521 0x7bc1ff4b0790b6)))) (q (q (q (w 0x1d36346874c9613 0x1642583c45b160d 0x1064308496f92de 0x2c142f488130542) (w 0x10c42dd4b0b8b3e 0x2c3e31c8632961b 0xcb44eb82471619 0x10fc2db4b0d8b3e)) (q (w 0x8841244b118b76 0x18d433883a49627 0x2c560b083a48ce3 0x2b1a58bc3b115d5) (w 0x2c662cf8b0508f6 0xe9a58dc44312c9 0x2c7e1448b1d82ba 0x2c86231800f098d))) (q (q (w 0x18423bdc0e70ef5 0x2c8e2f485e304fe 0x20d2592c27f074d 0x2ca620c8b278b86) (w 0x2c3a4b2c5c312c9 0x1e240ce4b0f8b36 0x15842ae84248f13 0x2cae2fa8ace8ac3)) (q (w 0x19d2596c0370491 0x2cb42da4b2f8c02 0xd1c19b4b2d8b6e 0x17dc30d4b3186d6) (w 0x2cd62e584249667 0x29aa59bc5c70b69 0xfe259cc5b5087a 0x14542124b3b8dee))))) (q (q (q (q (w 0x172c326451d8a3a 0xecc1fa464d8836 0x2cfe1d983f6967b 0x19ea5a0c6890d85) (w 0x19e25a1c5fd07a6 0xcd25a2c64b079e 0xe8c5a3c3a701c6 0x2d2e30a866a9693)) (q (w 0x2b045a6c25d0c41 0xe925a7c61b0bf2 0x19ea5a8c3cd0642 0x2b025a9c5fd07c6) (w 0x97430e4b5586f2 0x2a1a5abc5f50b9a 0xf8c5604a878b82 0xecc4ba4b5987c2))) (q (q (w 0x213c2cf8b3896b7 0x121c3b58b5d950e 0x27d64fa866896bf 0x2d86195827f0745) (w 0x27d41d583b31092 0x212c56087b303b2 0x2d8e1ba837906f6 0x167c5b2caab1659)) (q (w 0x197c31c864316c6 0x1dac2a18a8716c7 0x2c2a5afc86316be 0x2c1e2e085c7160e) (w 0x14dc4eb82810bd1 0xd8c5608637098a 0x131431b4b6786de 0x16dc1238b6696d3)))) (q (q (q (w 0x194c423859f155a 0x2d7c42a8b0710a6 0x2d72583c76b10ae 0x2c6454d4b5d890e) (w 0x197c42785c71026 0x215c243852116ba 0x268454d4b198c7e 0x216c427881316bb)) (q (w 0x10f4221893896bf 0x2dae2e3865e96cf 0x2c6442a8b5f16ce 0x2c1e3b58b070c7e) (w 0x2c6630283030c45 0x149a5afc3b30cdd 0x21244bc832b15ae 0x19bc2c883b30e6e))) (q (q (w 0xdec42587b303b2 0x196c2a1876b06ea 0x217c329884708a2 0x214c42e8501094a) (w 0x2db642b8b0710c6 0x151433c8b590fa9 0x180c30d4b598a7a 0xdbc56084a510be)) (q (w 0x194c4238a8706f2 0x2db642b8b6d10a6 0x1e2a5b7c2ab0cf1 0x2b0425388351632) (w 0x14ac195893696e3 0xeac1d989791092 0x7642c889f50e6e 0xdd43d9884b0a12)))))) (q (q (q (q (q (w 0x1dac32f863906f6 0x194c4238a870a86 0x2174228886310a6 0x18fc543865e926f) (w 0x215c3b58b6d126e 0x3f40ce4937960e 0xc2458c8ac096db 0xcac58a4b198f16)) (q (w 0xeac1d989d11092 0x1ecc42581d90cde 0x218c3b5837b06ea 0x194c42384a510be) (w 0x215c49b885510a6 0x7fc0d28aa293a3 0x28c406180c90762 0x180c15684450faa))) (q (q (w 0x19e433b89a10ac6 0xfe41fa82d30756 0x25842c887410dee 0x1ecc4258ac103b2) (w 0xdbc1bd837506f2 0x194c42389d10c7e 0x215c42d884f10a6 0x14043b5893710aa)) (q (w 0x111637d820c834b 0x129c41a8b190c41 0x170432988471576 0x2c1c4298a8310be) (w 0x2af237dc76b10ae 0x217c59486fb09b6 0x214c32988471506 0xdbc5aa46fb960e)))) (q (q (q (w 0xaac4298653108e 0x1bec31f8a9b0cf2 0x6963b581a50a7a 0x2dc237dc32b0749) (w 0x129442f837906de 0x214c3298847150e 0x26845b78a9a906b 0x211c1b785c71582)) (q (w 0x197c52d88530ca6 0x21540d288350c7e 0x216c4278b07126e 0x18d20d2c8570ed6) (w 0x2fa41ac643064e 0x180c33b493780e2 0x18c43b4863293a3 0x6942e3830c8ed3))) (q (q (w 0xa9c0614a838ed6 0x2b1c231806300ba 0x24e42cf8b0b0882 0x1112543c419109e) (w 0x1dfc2938a6f0972 0x1144332877712f2 0x2b04543885d0bda 0x2164329884706f2)) (q (w 0x10dc3128487109a 0x190c31c861310c6 0x2a0c42988550cbe 0x1dac0d2830d0a2e) (w 0x15ec254878b0936 0x2d3c5944445834a 0x2a0e2e5865f0c86 0xc3428b844510be))))) (q (q (q (q (w 0x2b0a222c1a50ed6 0x1dac0d2830d0a2e 0x1116222886310aa 0x2a0e18685171505) (w 0x2a0c42f857b0889 0x2daa222c1a50ed6 0x145c2228a838c7e 0x6963b581a5061a)) (q (w 0x1472186c0591451 0x116421244458c02 0x2a8e150828a950f 0x2b8255ec24d127d) (w 0x1c2c22b4ac389ba 0x17f433b470b9056 0x2b861bd8b64958f 0x68a41ec83d0849))) (q (q (w 0x106c2b94b07829a 0xb94174868c962b 0xba608681a085cb 0x2bc257ecafd0fa9) (w 0x2c3431b48139026 0x215429384b71522 0x2c2c225845d08be 0x2bc632988470b3e)) (q (w 0x2a44586c4c30849 0x213c219842f13ae 0x1d9c31e4b1990b6 0x295c3354b4f8e02) (w 0x2164578885d0bda 0x18940d28851109a 0x1cdc4bc886310be 0x211a42cc7390ef2)))) (q (q (q (w 0x130c4eb8653048e 0x16ec2e38a91084a 0x116422f8b191272 0x216c427859f1616) (w 0xd0c2698b4e93af 0x212a1a1c66b0cca 0x2c9c21244d38cde 0x295c4ef8ac094af)) (q (w 0x26941bc836f16c6 0x213c32988470b82 0xcc2427c86310b6 0x7841ff485b8692) (w 0x295e19783a893bf 0x2912548c7290345 0x17045704a4588f6 0x6944eb885095e3))) (q (q (w 0x250c2eb49d790a6 0x29fc2cd8137029a 0x216426484cf0ed2 0x19941d58639095e) (w 0x1ce43bf87790cd6 0x215442985910e6e 0x2a84431885f0bda 0x1fcc42989d710ba)) (q (w 0x69442885810b0a 0x213c5b388128993 0x133e2c8873712f2 0x213a409c59f15e1) (w 0x133e267884f8a02 0xea42cd82690bb5 0x4dc292832b14ca 0x13ec499819d1092))))))) (q (q (q (q (q (q (w 0x1dfc3a086b3096e 0x149632988470e6e 0xe941d583c909a5 0x5343ea88490656) (w 0x149453f8ae5026e 0x1cdc4bc8653108e 0x133c42e88630b22 0x160442a876b0992)) (q (w 0x214442985850fe6 0x214c4278857034a 0x132642b876b0992 0x2a9c18282ff15fd) (w 0x7143c581c10f66 0x212a267c1c71096 0x7040e387b3070e 0x16143f988570992))) (q (q (w 0x2b0a264c1a510a2 0x167c318876909b6 0x21442c0876b0c7e 0x2122269c4c9034a) (w 0x4dc546814d0df6 0x14943298a7f108e 0x134c42e8aa10b22 0x21542c287f310a6)) (q (w 0x1dac0d288510b02 0x133a269c8570992 0x134c0e381bb15fa 0x21442c287f30992) (w 0x2a52264c857034a 0x91c2dc44cf848e 0x91c21985b889a7 0x150c2c088548a4b)))) (q (q (q (w 0x2144264885710c6 0x52c345478b834a 0x1fce2178b368fab 0x2d62424c2550491) (w 0x194c31f884706f2 0x13243c5876b10a6 0x21442c0885510ae 0x25541d244c9834a)) (q (w 0x1e2e4be83968ed7 0x13240d2857d10a1 0x13263238678834b 0x213e21284810c35) (w 0x180433a86570c35 0x2156153867690a3 0x1c1242bc7791695 0x50c29448598956))) (q (q (w 0x217e12282ce90bb 0x1f5a4a1c4a710d9 0x150c2a2887f07aa 0x2a362a18b5a93af) (w 0x21b254ac283074d 0x54c40b4aa1894a 0x2b0e254887a954f 0x21ea57ec4a90f19)) (q (w 0x153c54e4aff8966 0x2c2e252887a953b 0x2c661e0854f12e9 0x1e32593c4a70f19) (w 0x25c5934b379286 0x2d5614283a89697 0x19aa5acc59f0bd1 0x9a41664b5b8776))))) (q (q (q (q (w 0x2dbe550887a96c7 0xaea553c155154d 0x5243454b719282 0xef41fa4b73828a) (w 0xecc4b18b3e96eb 0x2de604f82cc96ef 0x52e0a3814b0d11 0x159e2b585670849)) (q (w 0xfd25bdc545162d 0xb6410d4b7d875a 0xd241d44b7f85aa 0x5400888169703) (w 0xb144244b8390ee 0xf341d342c5805e 0x2e0e0058b829093 0x139627284db0c61))) (q (q (w 0xb3a5c2c3d5074d 0xa141d34b878132 0x2e2e2cf84e49713 0x131a5c6c2f10599) (w 0xd2433c4b8f89b6 0xb3c50482d09723 0x2cce59985189727 0x2a7a5cac23b0b6d)) (q (w 0x25ec2934a9f89b6 0xc9c1d1497b8b22 0x179423e8462972f 0x21dc5c14b998bd2) (w 0x279617f89e49707 0x2e0a5cdc32f0749 0x65a5cec3db07ae 0x29ea06bc19301ae)))) (q (q (q (w 0x2e7e0648267088e 0x2e8615182a70cf5 0x2e8e04d8095102d 0x2b26582859f1591) (w 0x2e9619386430c65 0xe8a5d3c23b0591 0x21ea5d4c3a701c6 0xe0c5c14afd95fa)) (q (w 0x67a5d6c37d1757 0x7443e94baf827a 0x2ece178861e9763 0x84a5dac96307ed) (w 0xd2c1984bb781be 0x1e725dcc6370c62 0x83c1684bbb8952 0x96c1244bbd8422))) (q (q (w 0x1f0a5dfc5b50b76 0x73c1fb4bc183b2 0x2a8c2f14bc38762 0x1d442ec4aa38bd2) (w 0x110e22185b88ea3 0xae25e2c2e10f1d 0xc42dd49419282 0x3c08f4bc7805e)) (q (w 0x17042db411f800e 0xc641db83929793 0x2f36303867a9797 0x17a41cd852f0cf1) (w 0x39c3b4895f0a6e 0x139431f86330c62 0x17f41e98676979f 0x257c1a385ad0ede)))))) (q (q (q (q (q (w 0x39c5e78a5b0cbe 0x18fc3198631081e 0x179423e85e8979f 0x2f4e254878e97a3) (w 0x2f5603f808d0f09 0x2f543ff807b0f2d 0x2f6616f89d497af 0x1e425edc3c10fc9)) (q (w 0x2f7645287f9038a 0x2f7e3ff84a51009 0x1f7a5f0c4a511d5 0x2f8e44387ff0276) (w 0x16425f2c65311d5 0x194c4e14be78a9e 0x160432e8b3897d3 0x1394318840f0ed2))) (q (q (w 0x2fb62fc85e497d7 0x21ec4e18aa51019 0x1bcc49689e30c2e 0x16f451883f90dda) (w 0x23a25f7c1b3132a 0x1e125f8c8710ca6 0x1acc3cc878114c6 0x2fc453e87310966)) (q (w 0x2fd64ce88f697e7 0x2f944394bf397e6 0x21ea5f9cbf317ef 0x2fbc1c38bf317d2) (w 0xa40cb80c30366 0x161416685bb02de 0x118c5e3857d0866 0xe9c09b80670426)))) (q (q (q (w 0x17ac2f4844b179e 0x179415382ad0556 0x138426084e917da 0x1dbc13f8bd1084a) (w 0x39c4af8a5b068e 0x197c2d6840f0c66 0x20325f4c63117d6 0x14dc3b44bdf97be)) (q (w 0x17a45f4841b0c62 0xd1c3b7895f04fe 0x2fac32f85ad14b6 0x18cc318840f01ce) (w 0x203425287fe97d3 0x2fbe25288d697d7 0x2343fc4bf391e6 0x2c39a4bf9913e))) (q (q (w 0x2a5fdc9190022 0x206a5fec2f305da 0x2ffe44880110016 0x2c108820f0591) (w 0x1cfa600c22d0022 0x129448a4c03894a 0x17c5694c0591be 0x2ffa569c2cd0592)) (q (w 0x59c1d34bff802a 0x30265d48ad2980f 0xe9a600c0151801 0x302e13b8c099812) (w 0x30363fe88091802 0x202400580110e1d 0x1e12607c809002a 0x5440f4c118952))))) (q (q (q (q (w 0x9dc141800b1827 0x12cc4524c159152 0x2c0088c12982f 0xbc45694c139152) (w 0x90408b836a9833 0x3076052881e9837 0x307260fc2a10c3d 0xa741d24c1d8142)) (q (w 0x10cc01c4c218752 0x309658884349847 0x16da613c59f0b75 0xd341d14c298b3e) (w 0x30b612e8ba69857 0x131a617c3d31691 0x19e431a8c3189ba 0xb4413d8b929867))) (q (q (w 0x2ece3018bb2986b 0x30de13d85fd0bc9 0x30e613b8a1b074d 0x284a615c3471855) (w 0x15143f74a13894e 0x58c4194c3b8a86 0x240261ec88d02ce 0x187261fc8d9094a)) (q (w 0x28400c4c418bea 0x1e92621c0a5013a 0x19643114c45894a 0x311e310887a8c47) (w 0x2412624c4a50f7d 0x30ee61d87e30a9e 0x1e9a625c4a711b1 0x313e4928c4d8966)))) (q (q (q (w 0x1832628c63f0ced 0x19dc1428c538902 0x16f42db4c558cf2 0x3166179822c98af) (w 0x316e0b1810f0361 0x2e6262ec4a70f89 0x18e456b4c5f850a 0x236c5dd890c98c3)) (q (w 0x318e25387989777 0x284e5098c450f2d 0x9640634bbb9776 0x106c2bc4c45859e) (w 0x30ec4f34c658832 0x30ee2cd8c5693cf 0x18d262bc59b0bad 0x202a633cb9b01ca))) (q (q (w 0x314c33c4c698bda 0x14d46184c538cee 0x31b62bd84c698d7 0x2e1a637cbc710bd) (w 0xcc16742398472 0xa846074c71805a 0x8841138c0c98e7 0x2fb2606c2ab054e)) (q (w 0xa9c1644c7584f6 0xdec3fa4c778542 0xa3a63cc8010ca6 0x30b463dc2cf00c2) (w 0x97412b822118fb 0x3206023813498ff 0x1d7e2fa8ae70ebd 0x19da573c5c10c39))))))))) (q (q (q (q (q (q (q (q (w 0x2d32641c64b079e 0xde44cc4b4d8b9a 0x321e17b8620990b 0x32263fa8651101d) (w 0x303a645c36f1331 0x1fd2646cc8b169a 0xd3433c4c8f8ca6 0x11444014c918c96)) (q (w 0x3256228852a9927 0xc7a64bc3e10cf1 0x1b0c36a82070432 0xe5c01080d10d12) (w 0x1b7c15c82bb0726 0x9c41f986ed1276 0xaec0288396863f 0x1bb4361c93b0dbe))) (q (q (w 0xc7e13883f3063e 0x175a361c2710d85 0x3c55146d584e2 0x303c11e823b0662) (w 0x18c431b86431532 0x2e3a64cc59f0ffa 0x323a64dc0e70b02 0x18cc3218c0f047a)) (q (w 0x167c5e88c991936 0x116458285ff1002 0x1ff44048b8b084a 0x18c464d8632993b) (w 0x195c64e85b69937 0x10bc219859f1936 0x326e5558c0e8caf 0x1da264ec59f0c86)))) (q (q (q (w 0x327e2cf841f0b02 0x2f3c1918aad181d 0x1c3c22f8c9f1592 0x32743198ab101ce) (w 0x195e219859f0cae 0x2c1438784591619 0x1ff432b82a10502 0x195e21784331012)) (q (w 0x117c21284c30e1d 0x1ff432b85e917a2 0x10bc219859f1012 0x2c362e485b68caf) (w 0x2c142ff8c99181e 0x190c2128bd108b2 0x1ff432b86310c82 0x10bc219859f1012))) (q (q (w 0x32661d581948caf 0xab415581950fa5 0x20442f58611118a 0x10d400484c6993b) (w 0x1c3a64fc42508b6 0x2c8659084c508c2 0x328623180070869 0x30c3c284a91459)) (q (w 0x17a41508c9a945b 0x10642188b21160a 0x190c32086570b3e 0x2c142e48c729937) (w 0x109464f8a6b17a2 0x167c40487fd1936 0x31ce32186410cae 0xdc11d8a990515))))) (q (q (q (q (w 0x1ff460785c90b6e 0xcb43874c9b8b3e 0x19642db8b2d006e 0x2f4464d822104f6) (w 0x190440487fd084a 0x326e2cf86370c86 0x2004387832d191d 0x31cc31b8c9b0862)) (q (w 0xc8c5f44c738b3e 0x328e2cf8c9b8c66 0x327c29b841f08c5 0x167c3188c351546) (w 0x327c1958be8993f 0x29ac2e48ca3181e 0x1c3c2188bc7006e 0x31cc318863301ce))) (q (q (w 0x195c2cf88090ffa 0x17f44b089b48863 0x18cc1918aad181e 0x31ce2cf863f179e) (w 0x2e3c32f85c70869 0x118400780070c62 0x167c21882810bd2 0xd8c5884c9f8cae)) (q (w 0x327c32084251947 0x2ab4607828117a2 0x10c440487fd0646 0x30346074c9f8b3e) (w 0x10942e38aab16ca 0xcc454c85e517a2 0x20243fe86410c86 0x10c400780070b3e)))) (q (q (q (w 0x167c64f8be9193e 0x95412c8a2c993f 0x1ffc150805b181e 0x17a45e88b20945b) (w 0x18dc21880070cae 0x2c862cf8c9f09be 0x2c1450886571459 0x303c2e485b700d2)) (q (w 0x190c2188b210502 0x10c62cf8c9f0c66 0xa045df8aaf181d 0x16ec12d8007050e) (w 0x195e21889390b3e 0xc9c38782450515 0xd44318863301ce 0x10c42cf85bb044e))) (q (q (w 0x196449c4a2d8cae 0x1d6c3874b218862 0x18ca64fc0e70eb7 0x9fc32b8c9f1642) (w 0x16ec12d8a2d181e 0x2c8621889390b3e 0x1d6c004832d177d 0x2c8431b475b8b76)) (q (w 0x9fc32b827b0eb6 0x16ec12d8a2d181e 0x195e21889390b3e 0x89c1218c0d0661) (w 0x10943208be8945b 0x2f4421889390b8e 0x1ff4404859f0cae 0x1d6c0338c9c9643)))))) (q (q (q (q (q (w 0x200c590832b0fee 0x18c451684c109c2 0x109432084e909be 0x1ff430882270b8e) (w 0x10c42dd89391012 0x17a42258bd10bca 0x1704639859f0cae 0x1092260c4311272)) (q (w 0x18c4320875b8b8e 0x24e440487fd01ce 0x167c32b8bd10862 0x137c3ad44c18982) (w 0x24e432b8bd10982 0x20243fe859f0862 0x130603381708863 0x195e57683e30cf9))) (q (q (w 0xcda3adc2ab0c3d 0xcde1a5862d01ce 0x235a516c4511245 0x1f2a590c7bf0a12) (w 0x243a606c90b0a12 0x1f32639c7cf0a12 0x1841644c9d894a 0x120c03b4c9f859e)) (q (w 0xe141bf8c0e80ef 0x329e218880e994b 0x30025b6c1b516d9 0x311a654c5ab0476) (w 0x147c32f4c47894a 0x10742d884230b5a 0xe9c1418bb69957 0xc1034bb7874a)))) (q (q (q (w 0x1d243a586bf0d72 0xe2d2824f0b7e 0x254c3c281db1009 0xc1c1808b828e93) (w 0xbfc1828b8292a7 0x32be046886c995b 0x32c60878113102d 0x32ce20c841f0a3d)) (q (w 0x2eb22d0c4110b41 0x1d245ee4bad86e6 0x29162078a448e93 0x1dba5eec1151961) (w 0x16ac388476f802a 0x193620e864c8e23 0x12fa55cc1b51571 0x16a45a744bf880e))) (q (q (w 0x1c2e202870a8b53 0x195a58cc1d31631 0x1c05746578452 0x1a423140ad815a) (w 0x1dba057c5e30bca 0xcbc633476f845a 0x30ce2c18c32969f 0x2ffa633c2a10c19)) (q (w 0xbf43104bff9122 0x27d61e089f49963 0x24e42cf8a8f0869 0x32d639e8590951f) (w 0x32de47384a70f51 0x32e63c184a70fbd 0xb2464f82a1051d 0x4c00b881e9977))))) (q (q (q (q (w 0x10842d780ae997b 0x187265fc5ab0843 0x28d2660c5ad0b5e 0xcb41b54cc38ef2) (w 0x331e60e8cc58232 0xcb460982790439 0x175a65eccbd0646 0x7343ed4cc98bda)) (q (w 0xb3414f80c49997 0x178c034828a999b 0x3a449f4ccf8bca 0x1d363a685be81d3) (w 0x1842276c4ed01e1 0x2ef249fc5e517a2 0x2ff40088bbd802a 0x2ff617682f3045a))) (q (q (w 0x23aa612cc250b75 0x11442964cd18c9e 0x335622885da99a7 0x5ba66bc6030c3d) (w 0x111c0264cd981ba 0xf1c1e28c00888f 0x337606e83a499b7 0x18723b9c7730749)) (q (w 0x180c33d461d8bba 0x338615083a299bf 0x2c00880150429 0x9a41d14ce38b56) (w 0x339e190876e99cb 0x5ba674c015041d 0x19e5d483a700ce 0x104420684151645)))) (q (q (q (w 0x2c8e17e82cc882b 0xea41d383d119cd 0x33b604c82d099d7 0xe8a035c06b02f5) (w 0x5641d0417b8656 0x33be25388048743 0x5ba678c3ab0745 0x17c50d4cf38ada)) (q (w 0x9041684cf58752 0x33d667a83a299ef 0x185a67cc2a3193d 0x28443ac4cfb8bd6) (w 0x24fc15385e499fb 0x340611e8c2499ff 0x31862948c610cd1 0x2002681c72f0eee))) (q (q (w 0x10c44054d058c9e 0x338a684c80f1a0f 0x338a685cc2b185a 0x338a686c38506fe) (w 0xe92687c36f06f2 0x17045b24d11879e 0x34562be84349a27 0xfca68bc7190919)) (q (w 0x541894d19931a 0x1f2400587c90022 0x347627e81a09a37 0x19e268fc77b0c69) (w 0x9dc5d4445388a6 0x5400582109a43 0x4400588269a47 0x1f8a413c8df002a))))))) (q (q (q (q (q (q (w 0x67c4a68d258276 0x9c43a8894e9a4f 0x34a62e08b2c8ea3 0x186e2d685af0c35) (w 0x34ae46d845111f1 0x2e0a692c14d1a49 0x2c39a83750ca2 0x1dbc4d98011002a)) (q (w 0xdfc3018ce30b5e 0xf2c1d14d2d870a 0xdd41588d289a5f 0x34c61bf838519c6) (w 0xbec660ccc11801 0xe141bf8d311582 0x43407e87c09583 0xc0431186769a63))) (q (q (w 0x188e6968ac107ba 0x21e236cc6d90731 0x20ca560c86504e2 0x20ce00880150016) (w 0x34b60e881cd0f01 0x34ce0a1814d0fa5 0x222269ac13d0fb1 0x34de3db87f701fe)) (q (w 0x34c43da80ff10dd 0x6f40e0879c9a63 0xaec4a4894c9a73 0x34f600880189a77) (w 0x2fea419c9091065 0x1ec69d4909802a 0x239432788d697f7 0x34fe046848c9a77)))) (q (q (q (w 0xffa6a0c13b16d9 0xb7c1fb4d4383ca 0x351e0df83f49a8b 0x2752308c4830c21) (w 0x19e26a4c2dd00f6 0x23dc47487e10ac6 0x194432988f49a97 0x16c42d6865e9a9b)) (q (w 0x28cc49588ac9a9f 0x28ce12e830e9257 0x144a6a8c5ed0da9 0x23bc3f0856b1172) (w 0x30412f830e9aa7 0xbe41ff425f818a 0x18d26abc1fb1aab 0xbfc1ff4d598656))) (q (q (w 0x1e2e3c5852a9ab7 0x31da6aec65110dd 0xa9c0624d5f8486 0x3143cc4d61855a) (w 0x64a05ac1b3016a 0x1ec0cf4d638a7a 0x2fea6b3c14d1acb 0x44c0d84bfb84e2)) (q (w 0x35ae03d88009ad3 0x1ac26b6c45d11ad 0x1c126b7c2ef05ea 0x23a26b8c54d0a96) (w 0x1d1a6b9c6690a86 0x841034d7585ca 0xe926bbc2b90576 0x12946b64325864a))))) (q (q (q (q (w 0x35e604f8a169adb 0x28a26bdc08d1001 0x150c2a6854b094a 0x33d61418cf49453) (w 0x28a26b6cd6d11d1 0x1bbc3bc8a35095e 0x5644b94a2987ee 0x2d603c80b49afb)) (q (w 0x1afe34386bf1aed 0x12946bfc58111ad 0x2f865f088d69b03 0x2bca6c1c59f1a99) (w 0x11d42f94af38bd6 0x17ce14382cc88eb 0x216242bc8570ddd 0x24c4ee485985ca))) (q (q (w 0x215e42b83f493bb 0x1f826c2cbc71849 0x5344004d878a9e 0xbf46314d8991d2) (w 0x2004046819e9b17 0x21bc6c186329b1b 0x52433f4d8f91e2 0x17de2fb861e9b23)) (q (w 0x167c586c23b1619 0x363c32186b11b27 0x21bc6a688f104f6 0x23cc4e186209b1f) (w 0x365e1c086b09b2b 0xbc459484db0a3e 0x23cc6ca8ab105ee 0x366e37b83f49b33)))) (q (q (q (w 0x27ce2f689f30bad 0x19842c481c71b32 0x16e26ccc5d104d2 0x282416080071a2a) (w 0x23cc4e18d951652 0x5342bd88e89413 0x1d5c34a83971a2b 0x23ac50485ed0bae)) (q (w 0x18cc31a859b1b32 0x200445083b30cc2 0x22246c785d104d2 0xbdc17886b09413) (w 0x36764798d951b33 0x175c1068d7512ad 0x1bdc34a877f1796 0x17b4333877d0eee))) (q (q (w 0x282431c86431b3a 0xecc437882911da 0x22246c782691142 0x28264378d4d0c4a) (w 0x12325e5c51b0b31 0x1c4c21383f5016a 0xa9c46b89390dee 0x171c3be8777055a)) (q (w 0x109433386b10fe6 0x18e432185eb0896 0x17942f484df1b26 0x23bc6c18be917a2) (w 0x22841d9886f1172 0x35344374d7591e2 0x23a26bacd751b1f 0x19bc2a18d9d8b02)))))) (q (q (q (q (q (w 0x150c1864d9f838e 0x27cc257854d0a96 0x367c4798a3514de 0x71c47688b7090e) (w 0x17046c58620861b 0x368625288f293e7 0x1a0431949f393e6 0xc34479859b0bda)) (q (w 0x1de44f988d71b3e 0xfd437686ef0efe 0x34c2186c8eb038e 0x24b455881a10a36) (w 0x1bb432181c300fa 0xbf44ab86b10f32 0x188416982f705e2 0x1d4c2ea4d9f8b82))) (q (q (w 0x15ec474814d08a2 0x18cc31a859b096e 0x11c21247538bda 0x1c42cc80c90ad6) (w 0xe243cc87e10d62 0x70c0dc82d30a36 0xfd44ab87c10366 0x199c3be86f71a8e)) (q (w 0x1d4c31c86410c86 0x235c6cf88f30bda 0x22e4477830d0afa 0x35d445088010766) (w 0x22244378a091a9a 0x1bbc66188f2861b 0x150c1fa87538cde 0x19bc4794a09838e)))) (q (q (q (w 0x54c0d84cc3894a 0x137c263410f821e 0x2c8c47941538c6e 0x35d62ed8a6f04d2) (w 0x255c51a82d31b29 0x1d5c3bf86f70eee 0x167c47884511aea 0x27408781530b36)) (q (w 0x74c3e087990fc2 0x330c0d981d903b6 0x150c2c288d70766 0x160c474857f11d6) (w 0x150c1d98cc29aeb 0xc346ba88a09b3f 0x129c475430d9112 0x23ac04e8c629aeb))) (q (q (w 0xc346a64da391ae 0x161446b430d90de 0x369e1c38d309b4b 0x14a439886b31266) (w 0x36a60a68637096e 0x7ac03c8bfd07fd 0x36ae698894d06fa 0x36b626584390b51)) (q (w 0x19a42c8831908d2 0x1cdc1ca8a7d0a52 0x24b437089b90ef2 0x340a6d7c5430d56) (w 0xd741ca86e50dbe 0x18942a18daf1266 0x12a43cc4d03829a 0xbec17c88f31b5f))))) (q (q (q (q (w 0x1de44dc8c609b63 0x36ce1ed86b098c3 0x1f840f983ff0aaa 0x36c45d38c610a92) (w 0x1aac370839704d2 0x1ac26dac57d11ae 0x155450d8db78706 0x1e640fc8d5705f2)) (q (w 0x25345688d3100f2 0x36d26abc14d1266 0x15f446b8d57029a 0x22dc4378d0311d6) (w 0x23bc6d589329a07 0xc6e18d83989aaf 0xd0c47884bf0ba6 0x11a421c8d830996))) (q (q (w 0x29f46d485290b22 0x189447688b70a86 0xffa2e9c86f029a 0x15f40f988d71b62) (w 0x26e437085d311d6 0x24b439b86ab0ef2 0xeac1dd87e11aae 0x174e40088e91a06)) (q (w 0x2d8a681c2f91429 0x2d8e0cf839700f2 0xdf41ff83db1b6d 0x8ec63e4d5783d6) (w 0xf5c1ed86b11b26 0xffc0f78c629b53 0x36c46d4cda91b57 0xc34444813b0fc2)))) (q (q (q (w 0x36de17d8da09b6b 0x235a6dccda70339 0x13642d44da99b52 0x5dc33484710872) (w 0x1f842a785910cd6 0x1cdc1ca83191b52 0x24b435286e10ef2 0x36d46db8db90d56)) (q (w 0x15ec2c088eb11ae 0x1894400886f116e 0xc66444830d0ba6 0x23ac46b8db11b55) (w 0x1f84186857b0b02 0xc6444483bb0756 0xc6618688890ba6 0x174e359869516c5))) (q (q (w 0xffc2aa83851b65 0x23ca6d5c1f31b53 0xd0c2f585ed159e 0x29f42c8844f0872) (w 0x113e47688b70a86 0xdf417982ed0d61 0x12cc4754d579aae 0x36ce1eb8db29b63)) (q (w 0xc6643783191a99 0x7043f08d570f81 0x25fc0d14db58376 0x1f026dbc39712ff) (w 0x1e6435881bd06fa 0x36e617982f905da 0x36da6ddc3870619 0xb24167826900f2)))))))) (q (q (q (q (q (q (q (w 0x1f846d982571a2a 0x36ec3e08d31036a 0xeac6da88eb1112 0xc344008db907fe) (w 0x36c218cc3190366 0x23cc17c87990afe 0x36c6186831905f6 0x16146d9c4a711ad)) (q (w 0x36f64758dbb8f32 0x15546dfc1e703ca 0x2742bf8dbc9b83 0x36a41f48a1b1b7b) (w 0x36fc1ff8dc10cc2 0xc361868db10632 0x36ca18cc57f11d5 0x170c3104db18b02))) (q (q (w 0x36ce1d98a008b87 0x15ec47589f31afd 0x1b7c1ca814d11d2 0xc5c16983f70dda) (w 0x22844f9c3b3061a 0x35fe0d988891002 0x5344748db111d5 0x36c618b87991b66)) (q (w 0x222418681ed03d2 0x9a41654db38366 0xd841c98079045e 0x24b436b86df0342) (w 0x1f046988d470dda 0x1b5e1d982cb90de 0x36cc3f0813b1401 0xc5c0d98d7f0dae)))) (q (q (q (w 0x200445083b3061a 0x15ec4754d7f9112 0x27ce4f988889b67 0x23cc134885716ed) (w 0x150c04f866f059a 0xecc4748587029a 0x368242bc8010b12 0x215c2c088d714e6)) (q (w 0xc3440085891b62 0x2284400888913e6 0x23a40a68a0090af 0x215c6d94a019002) (w 0xecc18683171402 0x159a42bc8891142 0x1c409a818f008e 0x1ac406f80e301b2))) (q (q (w 0x146c1a383890662 0x6e447587990fc2 0x23bc42b81c70386 0x2004450830d1172) (w 0x27cc36b48579afe 0x222442b87c1037e 0x2004450830d062e 0x23a46cf8da48daf)) (q (w 0xc6445088578b06 0x257a4f9c6d71112 0x1f043cc809d021e 0x74c0ec81db0fc2) (w 0x6cc36b88a1061a 0x1b5e36b831913e6 0x32c00f84390f61 0x19a4239804f09b2))))) (q (q (q (q (w 0x5dc0cf819d0b22 0x1a4c39e877702f2 0xe5437286df0d4e 0x7e1dd813b0a9e) (w 0x36a2065c2f91611 0x29ca353c2f903de 0x1e6425988f305f6 0x36d400f87e10d4e)) (q (w 0x20a4444830d062e 0x200436b88b711da 0x34543b6819c8d4f 0xbb41a386b093e7) (w 0x27ca500c3ff05e6 0x7cc6988a010756 0xc3418b88891aae 0x1a9c47588010dae))) (q (q (w 0xbb414e82cc83e7 0x7e4500834907d2 0x27cc0cf8d3100f2 0x1a9c47586d70cc2) (w 0x4ec1ca86e50d26 0x7cc3f083bb1002 0x7ce18683171112 0x6d40fcc3870f81)) (q (w 0x7cc6dc8dab0fc2 0x1b5c40086a711d6 0x235c6ba879883e7 0x6c42c28da28d4f) (w 0xcc406f80e30afe 0xc340f08a0107ae 0x1b5a4f9c1f30dae 0xb32584c1f31b7e)))) (q (q (q (w 0xfa4176829d1b7a 0x19845848a010692 0x27cc0f986d7061a 0xf841f186b083e7) (w 0xb3c24a85ba861b 0xc3417b89f687d3 0xbdc6cb46d791ee 0x19e24f9c9f705e2)) (q (w 0x2be431a49f78c7e 0x12a44c588ea9403 0x23cc57cc7990966 0x2c2618682f705ea) (w 0x19e42b689f311d5 0xbdc3cc86b10c8e 0x7cc47b82fd05e2 0x1ac417a8af896ef))) (q (q (w 0x19e433d8647054e 0xbbc17a8d9695f3 0x15b447589f30f32 0x2c245bb88f315f2) (w 0xc324f9c1f311ee 0x7cc47b8b098712 0x35d6289859896ef 0x7cc6bfc9f711ed)) (q (w 0x1aac4dc8a009b2f 0xb3403c894d1403 0x367e0a686b112c2 0x314433683810712) (w 0x365c29e856311d2 0x23dc44489f316ee 0xf924f9c80103e6 0x368e1518b77869a)))))) (q (q (q (q (q (w 0x13c25784d50f61 0x12ac4ba81050212 0x22dc4758a79033e 0x1bb4496882911da) (w 0x1a9409d817702f2 0x13e1d883f70dde 0x197a26ac9f31b45 0x368e4758b170a02)) (q (w 0x23a456887291481 0x368c2be8a5911ae 0x14f430c85f511e2 0x1ac432386790cee) (w 0xbf417882f70f32 0x9b2520c2d30276 0x2afc082810909a2 0x10dc4748a7910ba))) (q (q (w 0x26142ab817711ae 0x24b44bc86a50afa 0x14f437686ef009e 0x29044798af907ee) (w 0x23bc47682d309aa 0x23dc43788b91052 0x4ec45083b103e6 0x222440089f30fc2)) (q (w 0xaac1c083e4809f 0x9b60f988f70cea 0x13460f9863f11ed 0x18d426e852f0ae5) (w 0x18fc4fb86770902 0x15ce297863489ab 0xf941108d9f11d2 0x1344136853d069a)))) (q (q (q (w 0x9b644481f311ee 0x9b2268c2ab16ed 0x9b6027880113e6 0x2174520c63f15ad) (w 0x155c47485d30e62 0x135409d89f70a7a 0x1f841d8804f04da 0x7cc47b888913e6)) (q (w 0x1e62027c8011142 0x23dc18682f50dae 0x158c136c9f711d6 0x1bb4496893311d2) (w 0x135616988f707f2 0x15b44fb825d0619 0x2db226ac8f709aa 0x4ec1f886ed125a))) (q (q (w 0xb4c26a87e10762 0xb3a1f8c86f1002 0x24b40d0807904ae 0xeac18683f50dda) (w 0x135645081f311ee 0x23a40a68a011265 0x18fc33c853d0ac6 0x7cc47b888909aa)) (q (w 0x32a465d44d59a62 0x34c41f884d48daf 0x228402787c11002 0x351a26ac88903e6) (w 0x4ec5b6892d0dda 0x1f0426a87e10762 0x22844378889009e 0x11c063404f9002))))) (q (q (q (q (w 0x1ac226ac79903d2 0x21724f9c30d0992 0x11cc3d84a018a8a 0x2b5e2fa8ae694b3) (w 0x1ac257cc04f1b1d 0x367e1c48b778c06 0x19e26d1c3e10661 0x23dc6c7863f1612)) (q (w 0xaac5234b0983e6 0x363c31f8a9b0cf2 0x7cc57c88f71612 0x19f40f48076948f) (w 0x89c1a58191032a 0xccc00780e301b2 0xab403b43338672 0x3640c8819503d2))) (q (q (w 0xcdc5dc800f01c6 0xccc33c867b0c56 0xc7402788f480ef 0x13e4378889062e) (w 0x200469883f11a99 0x2004165886f0f82 0xb2c1d58d7e8597 0x7cc0278a471142)) (q (w 0xb2e4378d4d1112 0xcce26584690f61 0x1644082810900aa 0x24cc4a68abf0a52) (w 0x1b94349872f0e7a 0x10dc475814d072a 0x158c576856d11d2 0x20a447788ed116e)))) (q (q (q (w 0xcde29e88011172 0x228219cc13b13fd 0xcdc3f0833907ea 0xcca19bc80110de) (w 0x1644082810900a6 0x67c1cc8abf0a52 0x1b7c4bc873d033a 0x53437686f5125a)) (q (w 0xe644be8abe8667 0x42433f805300aa 0x5340ce819f020a 0x1a1c17384d480ab) (w 0x22dc0cf805500f2 0xb4c0a6882911da 0xb9c22884b480ab 0x86c172871d04ea))) (q (q (w 0x1c0438286b90d8a 0x164402c84cb08d2 0x1cdc1cc8abf0a52 0x1aac49686e11372) (w 0x53419983f900aa 0x15b4474843711d6 0xeb43f0856315da 0x22dc19b83af0762)) (q (w 0x22e441488ef11da 0x200445082b110de 0x132c55e40558a7a 0x14a41b08591075e) (w 0x351c5be83f908d2 0xccc4dc868f0e6e 0x299c35586ad125a 0x10dc475814d1266))))))) (q (q (q (q (q (q (w 0x158c576856d11d2 0x20a447788ed116e 0x350202cc53d1172 0x1f841d8813b0eda) (w 0x1543e08d3100b2 0x21bc444804f0596 0x200445081f311ee 0xbbc17a89f2809f)) (q (w 0x365c52d830c80ab 0x6fc3e0851b0c7e 0x23dc0dc87e10ada 0x13c0e388eb03e6) (w 0x21bc6a688011142 0x15fc13688f6809f 0xf841f186d680b3 0x26cc54d86791b06))) (q (q (w 0x7cc47b886f0c7e 0xc7447a80590213 0x7cc4378889062e 0x7cc02c426d809e) (w 0x1664378d4d009e 0x9a433c8ba70619 0x23dc44483930c7e 0x1b7c02c8d4d03e6)) (q (w 0x21bc13683f50dda 0x76c18c40599142 0x1e6402a8d4c84db 0x3d40d8405584da) (w 0x4246d1807684eb 0x9b43cc809d021e 0x228402c80550366 0x7cc47b804f10de)))) (q (q (q (w 0x1f040ec831880ab 0x2284027805900aa 0x353202ac86f1a9a 0x1541d5886f1b2e) (w 0x166273819680ab 0x21bc6a684d11535 0x15602a81f311ee 0x15403bc9f71a99)) (q (w 0x1560f988f710de 0x129c3cc82fd1b41 0x187c336865e8213 0x1ac2136c5cb13c2) (w 0x9b46d042cb8712 0x9b645c88ef15da 0x280447a83171481 0x1b7c4bc8a1f072a))) (q (q (w 0x293c1d881d313fa 0x23ac084826d0fc2 0x160c2bf88d711d2 0x228402780550b0a) (w 0x7cc47b886f1112 0x9946208c7e809f 0xe14358405596ee 0x9b61ec83dd0213)) (q (w 0xc6602781f311ee 0x7cc47b886f00ee 0xcce1ee86b080ef 0x23ac19bc6231a05) (w 0xeb60f78a168673 0x18fc46b896116f1 0x7f46ae88f5094a 0xdfc1c386b1075a))))) (q (q (q (q (w 0xce418c83ff070a 0x13c31188f311d6 0xffa18cc1f311ee 0xdfc35882ed0b2a) (w 0x23dc18c826d070a 0x1de03b804f03e6 0x9b419b8d43142d 0xc6631188f311d6)) (q (w 0xbb419bc37f0d61 0x9b40f3838507fe 0x23dc02780770632 0xd6c1c9404f83e6) (w 0x1a020f3c2b900ef 0x7ce4da8be90bd6 0x3652136c59f1a25 0x199a18cc2d305be))) (q (q (w 0x1b7c3bc81e715e6 0xecc37686ef1276 0x18e418c8d4d12ae 0x23dc6a68d8317d2) (w 0x79a19cc86f10a6 0x255a1d6c93b0dbe 0xc641d983ad0dda 0x222419c88f104e2)) (q (w 0x23dc027885310de 0x167c0f943399142 0x1384274819483e7 0x16c5dc8581098e) (w 0x2d64551800f00ca 0x6821d7c04f0b3e 0xe4c334835d0b1a 0x1b3c37087790d26)))) (q (q (q (w 0x7bc0c943f18d96 0x1e641ed80710ac2 0xb8435888e90fc2 0x172409b814d0276) (w 0x2c442db8db71386 0xaec15f822f06be 0x360c45c88ef07e2 0x3c2638bb887e3)) (q (w 0x109422c85811546 0xfc404688d70fe6 0x2fa431c86430c82 0x222445c88ef1b06) (w 0xce447b804f10a6 0x2c3c33343f190de 0xc2c6ca44d18daa 0x13442f684d591e6))) (q (q (w 0xd740d081c50f32 0x1de43498393062e 0x1b2c36786e11446 0x35446ca44d191ee) (w 0x1d1c50c820d09cf 0x36dc1c98b730dc6 0xb4c119835f06b6 0x22dc26882bb057e)) (q (w 0x134631288f71052 0x15863a286ff08a9 0x28d4106846b0a86 0x28643bb8d510bb2) (w 0x280c1c986e30dbe 0x36542f682d705b6 0x20a447688b705a6 0x150c2b0820c85af)))))) (q (q (q (q (w 0x19ac36a85d908ee 0xa663bb85f10532 0x185c19d84af0e99 0xbfc47986b10bda) (w 0x20a4476830b060a 0x354461d8616860b 0xa641828d950bda 0x8bc11886e31432)) (q (w 0x1d7431282b903ce 0x5346ce41e7875a 0x79c36586e1072e 0x1ec46b879905ae) (w 0x13440408087011a 0x13c42983f111e2 0x189419c888911ee 0x19642db41e790de))) (q (q (w 0x7e214cc2bf045e 0x7e6367869312ba 0x13c429886f0532 0x2a1a14ccbe90672) (w 0x23446b83af0fe6 0x360c5f486410532 0x13c42988b911de 0x5146c8429990de)) (q (w 0xb5c4bf839885af 0xd7c1ad82310d0e 0xd740d143af8466 0x17b430b435d871e) (w 0xebc0fc82be871f 0x214c41488ed116e 0x7e61db83b910de 0x280c16b86d906c1)))) (q (q (q (w 0xe1c16d8d310d0e 0x22dc15c82d31b2a 0xb6e437882911da 0x278c50c830509cd) (w 0xb5c10683990dc6 0x8c415a86870df2 0x20a447688b706b6 0xad603d8799010e)) (q (w 0x1d1c3448b730635 0x13546a8820d0e8a 0xb6c36586e11446 0x21c03d8799056a) (w 0xa6447881f90102 0xeec1dc83b70fc2 0x20a445b81e70756 0x23dc027885310de))) (q (q (w 0x79e31283391112 0x2f4421285c716c9 0x7e66c18be90c82 0x79c134827111e2) (w 0x21bc44488b911de 0x3534475804f10a6 0xafa0f3c80110de 0x36dc371835f0d9a)) (q (w 0xd741cc4299872e 0x1b2c36786e10d26 0xee41db83af057e 0x2344c542998532) (w 0x20a447688b70532 0xa664008d1510de 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,20771215915279992755492794126762762269),(39,102266796630102),(42,626470506403628659943610376278),(44,66498926925102680015872140),(51,65893947393870761792094364),(53,386605299826214757733571640212996262854666),(59,11584825526706524995623),(86,927837191354318991),(87,8707921672962785788108),(90,792710506002784271),(101,869298093920854161),(107,8117414157133615882380),(116,136125575894832257351907518491613175422997),(132,106114953085014),(135,5903674262249740066958),(143,100065759912075),(165,122407096840658888262115334),(169,1094498968896159890),(189,1094478076094898346),(196,121508719665298),(210,1425454),(243,9298167921732941496406),(249,114856919039455573838897212),(252,601709891897186269071490236471),(259,1324087979945549830),(260,2170465435547780508135207559380998),(262,23757471843),(263,873790146729820294),(264,873792345753075846),(265,873796743799586950),(266,124804368777350),(269,14905419600110310195234),(270,873793445264703622),(271,873797843311214726),(278,107214464712872),(282,1468216364308684806),(284,792729753027223687),(292,819750800968704134),(303,594269253716565678909459382412),(310,1094507216374251694),(314,720663361889615895),(325,837765199746654346),(326,1053937981860438154),(327,1053944578930204810),(328,1053944579064422538),(332,557128029632947713860654456874),(354,100067437764751),(357,98967590477910),(370,123616834470152191827386402),(372,10551929453568162258958),(390,1139514620849135702),(392,1080969475564880016),(393,684627416971264024),(396,47283362471983),(399,18943669321190374361728577888852500514),(402,846779546430816403),(408,837769598330101906),(409,9334921799941045420118),(410,1089971177462849682),(411,106114416181334),(412,1135012671697371222),(417,63140865383266934065693321275441217602),(455,13577366650333239771184),(464,6936818042713054355603),(470,124823804750241925240840234),(500,1017927327051800742),(521,14794739153262386675778),(522,1135039063264878779),(528,1058471821681836238),(534,282280554095039643588122443794),(536,133606434652190),(538,113263121064070),(545,119310502117542),(546,76473450488747293880631449),(547,1049431082355728518),(550,2028466291749516060052333485178886),(551,517287690769664243094370381709316471390234),(553,139104597278893),(554,12175256455500821782538),(555,12175328513094859710474),(561,981897982156300426),(562,1053962173263995018),(563,1053962173398212746),(570,2515288693821595332952751874785324),(606,58639839069354977142349958),(607,282280555275775397087943393298),(608,8043694749126906568850),(611,119860996235410),(612,1139544311153000629),(615,124258706972807),(617,127556637876359),(623,133605831123122),(626,133605831155925),(628,133605831188693),(630,1103480874954039442),(649,8412728726838417309849),(652,1026944424662892738),(654,1026940025743884441),(658,127557241856135),(681,8412728729038447247554),(682,106115020226720),(691,8412728729037172129949),(697,1099011914574028978),(698,1135030266232520860),(699,1094477526070509718),(718,68915929865478613935382674),(720,16242262243),(724,35365286459720864111280180),(735,197919140020264),(737,16174882992),(745,1072109273213833035960054702106),(761,1058442681200525451),(763,132506923409584),(772,1135039063399416012),(773,1135039063399415980),(774,1080994218401956012),(775,1135039612953854173),(776,1135039063398908045),(781,1974501),(782,8892389116999019921579),(785,16980517057),(798,1675403390463148084),(806,1135040163179331785),(810,224308023181366),(811,76473561164692741804105885),(823,8891893644063322636320),(824,76473524203656097062863002),(831,14351864145614343323654),(833,14499438098204019736582),(834,14647012050793696149510),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(840,3023169),(841,3514655),(842,3547451),(843,309519165923766794971811274812),(847,3449113),(848,3547417),(850,3416349),(851,123159127916630),(852,1022595298862544476828044877838),(856,98967590600790),(857,3547423),(858,14499591230488700059682),(859,14794739135668052885538),(860,14499591248083033849922),(861,219909976670262),(862,846779546028261515),(863,50180385215554181418736295569766285346),(865,124825538748690652589318155),(867,222108999925814),(868,91583030719768197303885838),(870,3481903),(872,3547439),(873,262466865186225991416331452422),(874,13355929156955920621615),(877,1878069771875614780),(878,3547447),(879,3383611),(880,3416379),(883,14020088509751603503133),(885,80273610948675),(891,3547457),(893,1094478076094898330),(894,14647165200672710262850),(896,14942313105852063088706),(897,80273610948709),(898,15052993570294320398402),(901,262473514573395310948597170186),(903,711649014735487006),(904,1090000867430719627),(905,3383631),(907,3481935),(908,3514703),(911,12765628834750780817487),(912,3383639),(913,3449175),(915,2842945),(916,2842911),(919,3514715),(922,1089951383434608754),(926,3514721),(927,1080944184179867760),(929,1053922586415644778),(932,1008911880251637793),(934,31737992437986521172475938),(935,2974017),(936,32644945066125572801159182),(937,794795288101094703869872013344),(940,1058448728514674830),(941,132503836164269),(943,1139543212648267957),(944,32342381650910976496230442),(948,1099011914909565140),(949,73449401725068866288173190),(951,1026919683100868776),(952,1441187618846146589),(953,70729097265498520043225259),(954,8633918497494601515146),(956,3416445),(957,1053958323832209555),(959,3383659),(964,27808651527870649867649046),(965,27808651491857247890653210),(970,2312358119223893354409706884513798),(984,2028448957264014187361744988487686),(1002,1012662457632960654842441908230),(1016,86441553801710807428620317),(1017,15168299209),(1033,1094507216374186137),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,13356465095208189386826),(1041,23879015370781403396653070),(1043,927840490828922958),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008905284121591904),(1050,133604757168309),(1051,64080595611984007657504902),(1052,1292583126337929242),(1054,626470204061682465020520759490),(1056,2398346963154150572054),(1058,1135006073687965820),(1060,842272647530389658),(1063,72846340947973834312057026),(1064,1139543211641610445),(1066,1139544858761240749),(1067,48059413452596384299966496),(1068,18777373921608059592012769921887248418),(1069,851282596369686674),(1070,12765561280206010277917),(1071,96768768458887),(1121,8296213655892576140887563882840074),(1122,4612172457219889520669),(1156,8929251051358054056050),(1173,8855301942176215605295),(1174,3383583),(1175,2629919),(1176,190769629986848),(1177,10551947470165694996502),(1178,157784281055264),(1179,53199119357155448965939336),(1180,133606435258566),(1181,3383599),(1182,1589788262728417302),(1183,9298240006267967209642),(1184,1445681871819456550),(1185,927841585306451985),(1186,103366643761179),(1187,1441214007527989280),(1188,2482463),(1189,8855139778499468304443),(1190,10551947470165694996494),(1191,11142315338119512449038),(1192,747772005199160331514836926478),(1193,8892199938323725557814),(1194,8965991420966902775942),(1196,109962371203209),(1197,102816283074587),(1198,10551974489564368805902),(1199,102266796662930),(1200,139104596893867),(1201,1445688469694529562),(1202,139104396075209),(1203,127558516924591),(1204,139104530088114),(1205,19647258394216945615552526),(1206,851266649557827642),(1207,1715924790516842528),(1208,134156593594569),(1209,80273610948694),(1210,29319845722916825407553568),(1211,707150362641645626),(1212,3383643),(1213,29319845736440270149992480),(1216,3121499),(1217,1134987379708313724),(1218,9335079445721964413122),(1219,1139531664957218976),(1220,100617126535338),(1221,15100198990),(1222,1445681871819423758),(1223,1414228693312036890),(1224,16980418780),(1225,105565330792512),(1226,12886392896),(1227,10603651102),(1228,12215107614),(1229,869298093920985248),(1230,138550679928919),(1231,100617260753046),(1232,9335079443522806939842),(1233,16980418748),(1234,133606837780693),(1235,133606032556210),(1236,16309330098),(1237,103366643826827),(1238,133053792575552),(1239,16241918016),(1240,133055940132951),(1241,139104530219186),(1242,133606502391978),(1243,19647258394225192422604814),(1244,3416411),(1245,133606435078322),(1246,138554102481008),(1247,139104530268376),(1248,2744607),(1249,15637282902),(1250,1085473625686253728),(1251,1139543209829310624),(1252,127556637876399),(1253,100617059385486),(1254,1134992872366907451),(1255,8929061886975671803965),(1256,1139544862318100653),(1257,1597606),(1258,2398292919958622093326),(1259,57128644878783260614418486),(1260,8265123215508995563547),(1261,16309330130),(1262,842269899086766219),(1263,869298093987979421),(1264,132505715417264),(1265,3481969),(1266,869289846577012881),(1267,1135030266030686301),(1268,129206173802669),(1269,1441187618040840209),(1270,2398292928205429145614),(1271,6494024117452704669832),(1272,16174678185),(1274,4612208486566060097565),(1275,139104530170044),(1276,1135037413930401964),(1277,12550840474),(1278,226503757889568),(1280,12765583798204147130397),(1282,2028404384168011861222355525255174),(1283,19647258394225192691040270),(1284,309517352166097985204310736927),(1285,16175136817),(1286,102814672461867),(1287,129207784136843),(1288,129207784038539),(1289,131955220938849),(1290,131951059804246),(1291,79172421296214),(1292,3481963),(1293,103915594293390),(1294,96218677321870),(1296,13355929156954310008879),(1297,3416427),(1298,139102986403949),(1299,16175169737),(1300,1393950400318465135298120220238428231199621130),(1301,1139544860908855483),(1302,9298212923638247186507),(1303,1044940678478299200),(1304,1080959577744744497),(1305,1080969475564880044),(1306,14020088508102268911676),(1307,1080969468987310097),(1308,7084252354570109820987),(1309,864770300876283968),(1310,1080969473349509184),(1311,7084401006900703273116),(1313,100616455241779),(1314,1026942225236975816),(1316,66498779238544706291056793),(1317,1094477526070542490),(1318,869297544030929050),(1319,981870486445580315),(1320,9039899997201130422428),(1321,7822338328240803946633),(1322,119310837670022),(1323,1094477525197996179),(1324,2028448956054866862694246794739718),(1325,16376332457),(1326,6715398548333900587023),(1327,1292586425544015904),(1328,29319845722898681519357974),(1329,10551929440923711389721),(1330,1094498968359362743),(1332,18136064199188913963876366),(1333,1044959372189958338),(1334,1441220604597633053),(1335,13356005721448725102666),(1336,13355909257),(1337,1974448),(1338,12986944727638752886807),(1339,104576695564619044209549341),(1340,10551803340134145040406),(1341,60452784991338113027678348),(1342,12765709902292852490266),(1343,29319845736440270149648410),(1344,1099011914909311159),(1345,139104530137289),(1346,5866758253904959512715),(1347,71032804572534009650282690),(1348,132506319249577),(1349,133605831123154),(1350,309514329630174497402702397472),(1351,1094503917638238408),(1352,1562766114872803342),(1353,37782916796576828725092377),(1354,846779546028163211),(1355,1589839395724034140),(1356,73450914385104509913620614),(1357,139104530301148),(1358,4612122915974116802589),(1359,119861331779735),(1360,927841586380546102),(1361,8670987639222433071242),(1362,10551929453568162258970),(1363,6715331001493094449206),(1364,1017914133046411399),(1365,1851561),(1366,15168102569),(1367,133605830877365),(1368,16376537304),(1369,129758143275051),(1370,11584965138294637936671),(1371,5903647234054167822471),(1372,10551947485558790660121),(1373,133604757135541),(1375,12765561280205473407007),(1376,8633913996085943459883),(1377,1080963971429089297),(1378,1974381),(1379,1139544861915447469),(1380,9298253519816232632522),(1381,869297544366383261),(1382,76473561164708137047490754),(1383,1974508),(1384,10551893412126692425745),(1385,7158129430352400441490),(1386,1441249191900184608),(1387,139104396075184),(1388,157784281153568),(1389,37782289463144990367801366),(1390,1950076232918024206),(1391,10551929440373620023313),(1392,127558516850841),(1393,1288114707726852118),(1394,12765709898993713274909),(1395,16175169712),(1396,544757697290793403921059741836),(1397,29319845722916825407553565),(1398,9335079443521531822237),(1399,76473265980758765432438941),(1400,132506319175833),(1402,1441205211435073561),(1403,14020088509751939129436),(1405,1085473625686147217),(1406,1080963975791370294),(1407,1080963972637048849),(1408,175933739245600),(1409,132506721984657),(1410,133606502392010),(1411,10551947470165627813902),(1413,1080963972637253686),(1414,15168037033),(1416,15168250022),(1417,819750801304248454),(1418,8265136760399987286172),(1419,29319845722916825340444701),(1420,4612122915974116933661),(1421,1139543212648243401),(1422,846779545692643467),(1423,1058449279075721355),(1424,927825092632322126),(1425,1085463728873414798),(1426,1058449279075852442),(1427,819734303528837174),(1428,138554640253129),(1429,16980517099),(1430,1044959370579132584),(1431,1139544862318362829),(1432,8929061901822569136274),(1433,72846451646456524242100418),(1434,8892380107599735521474),(1435,927841588460920886),(1436,1044959372928204994),(1437,238048629882912),(1438,1441220604597854240),(1439,11806479192865622065184),(1440,10883876259756947619846),(1441,1139539913106481325),(1442,139102986395829),(1443,73146948904729977818603690),(1444,8929070911221921120426),(1445,55011991501170037345607734),(1446,1974441),(1447,1099011912359174291),(1448,842273747780214938),(1449,1139539913106366621),(1450,1058448728716075162),(1451,139104396075177),(1452,133606435012778),(1453,14020088505352482938909),(1454,76473524271219989225734338),(1455,8891893644063322628128),(1456,8966176069101918019757),(1457,6369384770448288444354576615989274),(1459,133606435135689),(1460,1094498968963268755),(1461,16376332489),(1462,10551785325185745502233),(1463,1080977172481187894),(1464,1445681871819456526),(1465,123615100291544634567647238),(1466,1441220604597805088),(1469,29319808829428677921341469),(1470,1441187618846318624),(1471,122105197422654854925770786),(1472,851283146058317978),(1473,819754099772031030),(1474,1139513521471725722),(1475,792729752825897095),(1476,1058449279075868826),(1477,133606435135701),(1478,1085463729074946190),(1479,119861331779730),(1480,1139544860908757171),(1481,8633913992245169733770),(1482,127558516859049),(1483,1094478076094881962),(1484,8670987648019868237962),(1485,1094478076094660755),(1486,7121294492848293650486),(1487,8596975459854200217740),(1488,139102986313901),(1489,7637771781922016583734),(1490,133605830910133),(1491,96768768688297),(1492,103366643761299),(1493,7121262966551658831926),(1494,106114416058422),(1495,10551947455322220896270),(1496,5829873742162616893457),(1497,139104395583661),(1498,19647258443765338347929626),(1499,58639839069350577686372486),(1500,8966135548799832473746),(1501,131956429406352),(1502,4624869764775942602002249773301894),(1503,1017922379652120710),(1504,8043465016613079097377),(1505,11806208973588706598929),(1506,6862837375892594237487),(1507,15167774855),(1508,16175087782),(1509,123709823385753),(1510,1139531665762648237),(1511,1139544312159944886),(1512,129207784546474),(1513,837748703112060986),(1514,711647911263723535),(1515,927828394320977935),(1516,34154552692529633180172302),(1517,8264843975289668640829),(1518,716156463526002742),(1519,1080987069696950302),(1520,123159127662678),(1521,7600896314770914394139),(1522,15033172023),(1523,12987070831177165439005),(1524,1099011915513610422),(1525,1080977170870575134),(1526,1085496717980573866),(1527,113257281757270),(1528,14631223386),(1529,131955220553814),(1530,16912924796),(1531,15033876576),(1532,7600923336362504347663),(1533,264946673646399610962649014289),(1534,8412584591307564245134),(1535,837768498281513018),(1536,8412526042313250930856),(1537,8855094756801476567119),(1538,131956764950625),(1539,846779545692659851),(1540,7158183480145401471146),(1541,7158183480145401471149),(1542,8634085116382599127127),(1543,810742502202261534),(1544,711647913545687070),(1545,864790096045736000),(1546,58035339234529919429312576),(1547,1008911877231083537),(1548,72844938756707061037490322),(1549,824256600088977543),(1550,7084337941660231131200),(1551,132502963724459),(1552,102816283992218),(1553,7637699726526800527495),(1554,124258639724678),(1555,133606434980006),(1556,133606435258534),(1557,12550840490),(1558,11745444009),(1559,76473487157030168680571050),(1560,121510666330258),(1561,76473561196211341052076178),(1562,6862977020473640075402),(1563,1139539913509036205),(1564,842269349196808334),(1566,8264857502583775559738),(1567,1080983771161567322),(1569,788217355763310608),(1570,6494042136800023158926),(1571,8560109002096946831414),(1572,927825093706129432),(1573,981897974974726161),(1574,1089950282312196193),(1575,1090003060883603553),(1576,139104530301116),(1577,9335151511563211866284),(1578,626471413208682846405227020459),(1579,1630427866926506026),(1580,7195099482442733838508),(1581,6899802946929194852494),(1582,1008889884716498961),(1583,71032730812578761746538634),(1584,1032515441575152628765896966170),(1585,79171347464271),(1586,1135028616763613340),(1587,1080994218401956011),(1588,8633787863964255625246),(1589,121510196109458),(1590,123709286932626),(1591,124256626532487),(1592,96768768532615),(1593,8929233021562488823895),(1594,1085496717980590253),(1595,130303873360038),(1596,10604453918),(1597,70729023428980979902275750),(1598,70729023428980979902259366),(1599,128655344132265),(1600,65289410570967669760229521),(1601,139104060137653),(1602,11342692382),(1603,132506721837225),(1604,133053122068510),(1605,12147998750),(1606,132502695165982),(1607,100066162040862),(1608,16980345013),(1609,8043492043707663343646),(1610,12765628834750780792858),(1611,1139544860908757149),(1612,8117274542246028476477),(1613,1099011915513610421),(1614,1080947479962837016),(1615,96768768655499),(1616,8043708269824413597895),(1617,124258304319667),(1618,106114416099358),(1619,129203220398110),(1620,8375632554165831827623),(1621,15369765016),(1622,7121262966551994310710),(1623,7600878243190485016591),(1624,132506721837201),(1625,123159866613912),(1626,1932097572630626336),(1627,1135020365459718241),(1628,927827294809759772),(1629,8744810635517526139046),(1630,4929100957977402469016370397888576),(1631,129207985979598),(1632,8892141388229699272872),(1633,309514329667058986047850905632),(1634,1094475325906346131),(1635,601696894284332867983982583872),(1636,13356005721448725102634),(1637,7084252339176946802713),(1638,6494042138999046414478),(1639,8707921672960638042284),(1640,15033327712),(1641,12765628834200420999194),(1642,13355924648408021327914),(1643,139104395591853),(1644,8043492070650799120522),(1645,68915893012529460567990440),(1646,846779546229465235),(1647,1139543211641372845),(1648,1067456478330634413),(1649,124806650757288),(1650,103366643826731),(1651,8412557571359201657000),(1652,564559297457987292910505246854),(1653,68915671624569631903293594),(1654,788223404419457159),(1655,1008893183251431441),(1656,102816283967549),(1657,626465670110198494160244326538),(1658,842270998598623371),(1659,824254950485901447),(1660,851276548451647627),(1661,1657454962584387632),(1662,8670987630975357599883),(1663,9298240006267967250602),(1664,1017926777765699718),(1666,10604142622),(1667,133601266843678),(1668,86869069873182),(1669,1022419931495760042),(1670,15235293356),(1671,15235211436),(1672,1139513522210095258),(1673,132506319241390),(1674,1013357199118032923),(1675,1932087675817869326),(1676,2398346971951317434382),(1677,810742502202212376),(1678,10551929462364255281166),(1679,73753441168057331587858579),(1680,846779546028318867),(1681,68915929865476964667949194),(1682,981870484633411611),(1683,86446239585456102966550542),(1684,1085491767225467048),(1685,8265123242997524987979),(1686,684626314707345437),(1687,1139516821147631786),(1688,100065758928919),(1689,711654509138894875),(1690,6862891406993494630427),(1691,837756402310529047),(1692,1008885483583037465),(1693,16242032718),(1694,564555065922452710034360025104),(1695,12322780866295170981919),(1697,869298093987979409),(1698,11806425149670160719904),(1699,1441187618913247257),(1700,2398288416358994722833),(1701,9002857852875968266268),(1702,1982519),(1703,1876184),(1705,8302030247994227081244),(1706,869298093920878737),(1707,869290945887281238),(1708,1099011913835569335),(1709,869298093786661009),(1710,12214755414),(1711,130304410247341),(1712,1067448230181216398),(1713,6936696433977169379421),(1714,10551749296938616569873),(1715,86441553675605619815735313),(1716,5903674260600472584327),(1717,711616023278788623),(1718,8670884007496762736726),(1719,810745251450986582),(1720,123315045737123898500644930),(1721,114855996206819640567578684),(1722,68917073743771113484451993),(1723,91284746309640615218200616),(1724,7637740255073209688150),(1725,711616025426518031),(1726,6899789433930282745942),(1728,120404107337814),(1729,15772442679),(1730,124258639724687),(1731,702630267856855126),(1732,981871585957208091),(1733,8892127876875826151503),(1734,86444025660926280027340826),(1737,133606434791593),(1738,11812077654),(1740,1085466478122491990),(1741,238048629981216),(1742,13892272214),(1743,9335137999111438147670),(1744,131947905597519),(1746,10671013966),(1747,106115086147607),(1748,869291495844454486),(1750,35365286482242710807265332),(1751,79172421206095),(1757,87420838879318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088312,get4 s2088312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc45c88ef03f1 0xa64134827111e2 0x13c0f388f710a6 0x79e4378d4d1112) (w 0xc40f080350361 0x16ec2c28a4f086a 0x4dc2cf85831622 0xc1c180833683f3)) (q (w 0x150c51a88f31b52 0x293a14cc8e9149e 0x6c20f0c1e10b06 0x38415acda9058a) (w 0x137c2c184c7149e 0x21bc0fc8d830c6e 0xb4c1d642c5826e 0x293c14c8da90eee))) (q (q (w 0x21bc0f088f10b06 0x293c06f82b48533 0x2fa42c1834b0662 0x22240fc8d83058a) (w 0x4dc437833903ce 0xc0417f8a1483f3 0xffc1bf83850d62 0x9c414c82b58756)) (q (w 0x22240f081f911e2 0xce40f3804f10a6 0x36ea0fcc8f711d6 0x150c33441e583ca) (w 0x160c31c8d728533 0xb164378d8317d2 0xc1c1808d0d1659 0x17ac47989c315ce)))) (q (q (q (w 0x23a216bc66b146a 0x23c416b85430b06 0xe5c36f8777058a 0x23a44bc8a7c858b) (w 0x17a42c187770896 0x9c44788d8303e6 0x21bc42982c504d2 0x22240fc81e5056a)) (q (w 0xce40f388f7009e 0x1e413a41e591d6 0x21bc0f28d4c83e7 0xfca0f2c1e70afe) (w 0x10920f3c3ad0dda 0x2b9c4f084db0c02 0xb4c16f88f31562 0x360c478827103ce))) (q (q (w 0x23bc18b89b30c6a 0x2f3a0fcc63f1172 0xae213ac86f1b06 0xe4c37186cd0632) (w 0x7e413a88f104e2 0x11143e042b590de 0x23cc57a8ab115ce 0x1b7c16982df0dda)) (q (w 0x23c4138839303ce 0x23bc31f81f904ea 0x214c43788891172 0x353447581e5009e) (w 0x167c5e741e790de 0x79e0f388a083f3 0x1b540ec8cb50ea9 0x140428e88f10f82))))) (q (q (q (q (w 0x1da432f859b0b3e 0x2bb42b885630b8e 0x27dc2f5853d0ade 0x22e4477863f18a2) (w 0xeac6a682c591d6 0x22840f383b10fc2 0x13c429886f1112 0x7840d841e783ca)) (q (w 0x4dc07a819b1002 0xf6419941e180f2 0xb6e1ee8d0c85af 0x140415f80b50b21) (w 0x1d5432f86d10e7a 0xa9c15685c70eae 0x17ac30684250daa 0x314429e848109ba))) (q (q (w 0x18d42cd82db0cf2 0x188c45c88ef1366 0x2d647882710c7e 0xb6c36a85eb18a1) (w 0x39c4af42db8b36 0x1b8c50c82db0c62 0x9c431f83170726 0x22240f281f911e2)) (q (w 0x1da180c04f10a6 0x2d416d87570d2a 0x23c413883011366 0x23ac0f3886f03f2) (w 0x2224027885303ca 0x1a2203bc86f1a9a 0xcc2180c0870102 0x26cc318822701ce)))) (q (q (q (w 0x191433c43058c1a 0x120416d8304860f 0x18fc62889f711e2 0x13c429888903f2) (w 0x79431180770756 0x369c40042db83ce 0xb4c17087991a86 0x2d20f0c1e10576)) (q (w 0x2d66a6831706b6 0xe640f086dd06c1 0x9c434a88eb016a 0x1d5c368827511e2) (w 0x23cc4378d4d05b6 0x1dc1d581e50c46 0x2224027885303ce 0x50409f868883c3))) (q (q (w 0x86c35b86e90786 0x5344ef8800827f 0x4fc1da87e11a96 0xe640f082330462) (w 0x1a5414982a7016a 0x12043ab82710c1a 0x31444fb82db11e2 0x188c6a682750c7e)) (q (w 0x222441488ed116e 0x1984027885310de 0x79c1f688eb03ca 0x200203bc0770756) (w 0x15b43f040b59a62 0x4fe1d583b113ee 0x4fc437835b0569 0x367c2e58acc8283)))))) (q (q (q (q (q (w 0x23bc28d83810cbe 0x1f04479863f1172 0x1bb41f98d4705be 0x4fc0a083950dbe) (w 0x353440088a11a2a 0x13c429886f1112 0x1dc2bf807703ca 0x261428c8b6a809f)) (q (w 0x1ac462889f70c0e 0x23bc1bf838505ae 0x1dc0f2863f1172 0x13e4378d4d009e) (w 0x318203bc9490575 0x2dca09fc543029a 0x2260ce81a10112 0x6c4542809712e5))) (q (q (w 0x7862cf8c248283 0x1b7c0a6898f027d 0x36b209fc6ed0dde 0x19a43358b7508da) (w 0x1df455f85290b22 0xb4c2e987310e82 0x150c0a6813f167e 0xecc45b858111d2)) (q (w 0x71c312888911ee 0xbf430f41e591d6 0x23cc25385eb0f32 0x1bbc3bc84a50cd6) (w 0xdbc1bc86b083cf 0x1ac419d85a88463 0x18842f585cd0cce 0x8ce45b849f0c3e)))) (q (q (q (w 0x64c07d81e90f81 0x1c4155808916e6 0x8cc30f8d710f32 0x23b445b849f094e) (w 0x152c2a6853d1052 0x2d8c09b854f0fc2 0x1b7c49686251b16 0x79c37787790dda)) (q (w 0x3652044cda11112 0x2cfc16981e78c26 0xecc0f288d70112 0x222447581c711ee) (w 0x20040f288d71b42 0x150c5af408991d6 0xa6c15385e683cb 0x1b0c51485d88467))) (q (q (w 0x1bb43bf82710bda 0x9d61d982df07ee 0x23a409f8319167d 0x222447b83b30b02) (w 0x214c4758801038e 0x1435d413f8112 0x67c15e81450046 0x1bb4137892d1276)) (q (w 0x161fb8a0712d6 0x187c31086051669 0x22dc16980048047 0x4fc46b808d1052) (w 0x20040e3808910a6 0x23ac47b83b30c4a 0x79c444804f06b2 0x23ac09f88d71b42))))) (q (q (q (q (w 0x160c0f288e8800b 0x1444488f711d6 0xc2418186b08113 0x5161bd87c0827f) (w 0x23ac04481e583b2 0x12946d24089809e 0x23cc00288eb03cf 0xbc411840058112)) (q (w 0x184c4298d95009e 0xad61778a168113 0x8c413d898911d6 0x224479804f10a6) (w 0x1e413489ca85af 0xc1603880c485b7 0x18ec2de82e50c2d 0x199c25789670e0a))) (q (q (w 0x1de44f1854d0a96 0x1f0437786f31526 0x23b445b837b07ea 0x13c44483b31052) (w 0x168442988eb11ea 0xb5c47885ed000a 0x1604488f311ee 0x1f840c9853d16bd)) (q (w 0x1ec0cf81370276 0xa8c15287990406 0x13c1bd82310606 0x1bb44968801000a) (w 0x23dc1d982d307ee 0x365447988a11112 0x33c25586d28113 0x12941ca80870102)))) (q (q (q (w 0x5344a68933157e 0x25e436f892d0a86 0xecc16f83f70dda 0xb5e6c088e8819f) (w 0x23dc41485d1019e 0x22447580051112 0x1e62044c8011142 0xb4c181894f00f6)) (q (w 0xfd43768d951276 0x23dc1d9804f0462 0x1447888f31112 0x200404488f104ea) (w 0x23ac44488ed116e 0x16450800511ee 0x222447b885711d5 0x13c0f288a1000a))) (q (q (w 0xe5a002c8eb1142 0x5344a6808985b6 0x366402a861e819f 0x14479804f06de) (w 0x7960f3880080ab 0x2fba0f3cd6f142d 0x9ec2f389cb0926 0x23ac02782310bfa)) (q (w 0x2f1c6bc8c2485b7 0x32ec14e8c510b42 0x90c0f382cf0592 0xb6c027836f0462) (w 0x14475885300aa 0xe5c559852a80ab 0xfdc37686df12f2 0x23a452787e10762))))))) (q (q (q (q (q (q (w 0x22e447789a115da 0x1bb44a341e78a7a 0x24ec37683f885b7 0x1684312865485cb) (w 0x8406885b70d16 0xae41cb8393045e 0x1bb449d86df0d86 0xc6613883f7140e)) (q (w 0x2b9c30189f10d61 0x20a445b831905a6 0x17041b783591112 0x2b3a18dc8f1009e) (w 0x2ab435883338c06 0xec43f082c50b42 0xdbc595831b0756 0x26d218dc04f1112))) (q (q (w 0x13c11885fd053a 0xce6118804e866f 0x293c09d85831001 0x35b219dc7e11112) (w 0xcec1ca86291402 0xce41f189e90fc2 0x1b7c4bc833711ea 0x22241d583f70dda)) (q (w 0xc6c47982df11d6 0xcde00280551142 0x16143858abf1001 0x23a468c82b900a6) (w 0x16e46c0850d045e 0x235c1bd842f0f82 0x24ec4bc84a50956 0x23b41fb89750dda)))) (q (q (q (w 0x174416f804f1112 0x14aa19dc5c7086e 0xae413783910e16 0x143421785b9045e) (w 0x1294255859111ae 0x1bd449d89790e7a 0xdec1fc87c10dda 0xb7c027888911da)) (q (w 0x158c47485c7086e 0x79c19d83b10fc2 0xce42fe867b0a7a 0x23ac44485d1066e) (w 0x1418d88f305be 0x11520f3c0551142 0x17bc25287e10286 0x189c30b830d0bb6))) (q (q (w 0xc6436385bd0b92 0x34434486850e1a 0xae41cb83930042 0x1b7c3bf86c313c6) (w 0x281c37686f31276 0x20a445b83ab07ee 0x9c416f804f06b2 0x1152137c88911e2)) (q (w 0x189c04785db029a 0x1a14363869b0e1a 0x17bc25284b30d12 0xe4c30b802101a2) (w 0x1b0c4f182b9072e 0x16f449d86df0efe 0x281c18c86ed0de6 0x23e13882df07ee))))) (q (q (q (q (w 0x16dc11782e50571 0xc6618d88f305be 0x23bc18c85c715dd 0x2cec3b143199172) (w 0x16f419dc617066f 0xb9415c822f0b6e 0xb142d083190bd6 0x9bc04783b10fc2)) (q (w 0xb7c0f388f104e2 0x22dc02a831b11e6 0x13c1ac88891052 0x15600288a111d6) (w 0xb3a047c3770619 0x25cc1b682411ade 0x27408781b102aa 0x259457641e7822a))) (q (q (w 0x22e447785f50cf6 0x235c027808f1b42 0x4dc521839884df 0xae403c822f0362) (w 0x2bba162c271129e 0x1a54162430d944e 0xc346d042c58da2 0x23bc3ab85d90bd6)) (q (w 0x292421243199172 0x170c09b860115da 0xfbc4798397061a 0x1a5416282d305be) (w 0x23c413884510632 0x222445c88ef04de 0x79c429808f022a 0x160c474858511ae)))) (q (q (q (w 0x7643e081db0f32 0x13c0d981d30fc2 0x15447581c71002 0x23a202ac0051142) (w 0x15fc2bd8801019e 0x67a047c04f1112 0x15ec6c440cf95b2 0x1b7c04741e78afe)) (q (w 0x15459e86ed125a 0x228444488f70766 0x9be046894c811f 0x8c4186c5f9159d) (w 0x363446b4319809e 0x24b42bf857d03ce 0x23cc16f8b3f0dda 0x15445088890632))) (q (q (w 0x23e047885311ee 0x67a18cc54918c1 0x222449686df0112 0x1bb459e4089809e) (w 0xc6e44483b30112 0x214c138808d14d1 0x79c40088d70636 0xecc02a857f0afa)) (q (w 0x23c4450888911ee 0x180c118408f811e 0xd6e2288a208637 0x79c450808913f9) (w 0x222402a857f1002 0x19ec6af83388113 0xeac1d887e10ada 0x228402788890112)))))) (q (q (q (q (q (w 0x23ca044c055011e 0x22845678339928e 0x2340cf892d0dda 0x15fc400857d11ae) (w 0x214c444805503ce 0xc6c19c435d8112 0x67c49686ed06ba 0x235c0448853011a)) (q (w 0x15fc2be81e71002 0x154450804f1112 0x122c2ec4089811e 0x20040df8144811f) (w 0x22445080550afe 0x1c40cb4055809e 0x5160e787e08113 0x22bc43082dd12e9))) (q (q (w 0xf341e88b8283cf 0xce650682ba8637 0xd7643885811285 0x16441b0cb3b0e81) (w 0x9dc67343918a86 0x8bc15b439599d6 0xeb61418b1c856f 0x2c008820f06d5)) (q (w 0xebe673822d002a 0xfaa1dac29f0329 0xede1d283a9053a 0xaac1dcc2a1074d) (w 0xfae497819e8787 0xe9a1aec35d0f19 0x13ec49e43b5876a 0x1e221f7ca7f0b22)))) (q (q (q (w 0xfc61f784ef09ea 0x4dc0b08bf10a86 0x11561c48b82888b 0x14841ae446d87a2) (w 0xed45c1435d8ca6 0xe041c4812d08da 0x6cc32987f5088a 0x25aa096c99d03ba)) (q (w 0xdec09643b580f6 0x11162cf8bd0825b 0x21f2236c4a51249 0x27c223bc6530c9e) (w 0x13c4572448b8612 0x1bb44968979033a 0x1f5c4388a9d14da 0x20c52c44d18ca6))) (q (q (w 0x6740cf8179020e 0x1bb4377892d0d4a 0x29b400d85070a06 0x21b42a783c1153a) (w 0x205443487d7102e 0x5b40b5865310ea 0x20e09b84d10b02 0x2672268cae7124d)) (q (w 0x30e40d240838106 0x33b226ac079011a 0x18e436d44e7850a 0x18b43178be889e3) (w 0xd1409c806a8a97 0x1bf42d4819d0d32 0x19a4238864f09ea 0x24b435287790cd6))))) (q (q (q (q (w 0x141c28186ed0dde 0xf0454e8a6d0526 0x21a43eb8b830a9e 0xe041c4865310ea) (w 0x6cc0cc82010166 0x160c3f1406b825a 0x78c59b412d8fa6 0x1ac32987f50b0a)) (q (w 0xaac1518ae680d7 0x1ae035899c8273 0x2492238c64f0fd9 0x193c494454d8cde) (w 0x172e18180228ac3 0xdec4c9837b00d5 0x174605382d080d7 0x21ca1dac2dd0769))) (q (q (w 0x1ae03585d38ca6 0x1aa2f7c32b1361 0x153c65b406b86f6 0x170443d45f19972) (w 0x181632789248bf3 0x189e47284a70f4d 0x1aa314c13d14c1 0x29d40d0406b870e)) (q (w 0xaec36686af0e76 0x17242dc462f85ba 0x1916329878c8c77 0x19560ee85830ae9) (w 0x19b60c2817d0749 0x9dc0d28a5d0c5d 0x9a4329878d1706 0x264c0c2817d074e)))) (q (q (q (w 0x195429e81b30402 0x6161c4838100d6 0x1bb449684f50341 0x21b45368a9d09aa) (w 0x194c43387d71706 0x1604298899d09ab 0x6cc0c281e90aea 0x323c1c4838100d6)) (q (w 0xe1c1bd806b0caa 0x194c2f78872830b 0x26c232ac1850bdf 0xe941138a510c6a) (w 0x15d42978531076e 0x1ac0c286550cda 0x17bc1fd83a48cab 0x19540f585750a62))) (q (q (w 0x312a035c06b030a 0x194c43d41858a86 0x6160c2859083d7 0x1d0437b89eb1329) (w 0x2c820c2c1a5030a 0x26743228185094e 0xe2c12b825d059e 0x16140d481b3068e)) (q (w 0x61603582030b06 0x9dc1fdc2ef0599 0x17be32987b48aeb 0x11da32accaf0fe9) (w 0x10cc061806d12aa 0x19f62dc89d3092a 0x21ec698808d17b1 0x194c4ca87f510da)))))))) (q (q (q (q (q (q (q (w 0xcbc40b46818c42 0x327c04c865308ee 0x19f434081a5059e 0x98c12b825d04ca) (w 0x6140ef83470716 0x1eb20c2c06b0366 0x3002081cd310206 0x69443c85751b26)) (q (w 0x21ec3bc82df146a 0x2c64337873905a6 0xc9c28483c10b22 0x21dc3da887f0fae) (w 0x6cc329899508ee 0x160c4f381a9040a 0x6160c2806b03fe 0x15d4102c3790edd))) (q (q (w 0x19f66558321013e 0x6841808b7f07f1 0x1d0437b86b316ea 0xfbc07f8591028e) (w 0x1614481880f0a86 0x245c41f88cf0b02 0x2c0453946818c9e 0xcac37684a5124a)) (q (w 0x1a3e04681a08d0b 0xce40f3469981fe 0x1e9c2a182dd00fe 0x160c0d381df1206) (w 0x24b449d8699101e 0x69434088e50d0a 0x193c49489af0366 0x19f410141e78656)))) (q (q (q (w 0xde41ca43398b0a 0xce4655858702c2 0xb3c12e83948673 0x90c19c81a9034e) (w 0x193c63987cf03ce 0x1ac65581850656 0xc8461c820483cf 0xb7c2a643399956)) (q (w 0x24a43f68b190782 0x193c4d781a518e6 0x160c0d389e70672 0x6cc0f381ff0352) (w 0x6160c2832b00d6 0x6a617a8237059d 0x79e11680111a45 0x5f45a289f70669))) (q (q (w 0x2b8a11bc3d502b2 0x258437683a7125a 0x1dbc43d894707a6 0x1fd431f83891562) (w 0x194c4ca847709ea 0x6cc28083811a9e 0xce60358585034a 0x1dba1cac63f0ed1)) (q (w 0x353c1c0854d8712 0x1a0629e89f68cfb 0x1cdc3278591115e 0x1e4403d82e9125a) (w 0x1a160d983d503d2 0x1f6c3f8854514bd 0x1fe443388a30d0a 0x14f431746858366))))) (q (q (q (q (w 0x27dc3c68a5d04d2 0xf540f48237074e 0xfba11bc1a50366 0xfbe3eb8545027a) (w 0x11dc5f887f5046e 0x6cc19c86850ca6 0x1ac2c281a50b02 0xe240f342378ba6)) (q (w 0x268c5a2867b0542 0xce61ea866d0746 0x18fc4d98a5b19c5 0x54008816e8c5f) (w 0x178c2068a868cdb 0xf4c4b083a28d0b 0xe0423b863f0c5e 0xfbc3fa469b8a02))) (q (q (w 0x1a6c3298bf110e6 0x16040d982370672 0x179a11bc06b0b0a 0x160413f85fd00ce) (w 0xc0c66b43398b0a 0x1a6e09e83f087df 0x1ab64d583d30021 0x20ca11bc37b046d)) (q (w 0x2cb2361c3d3079e 0x18ac6a646c584aa 0x23cc0988af11562 0x1b5e1bd886f0966) (w 0x1e6236cc6ed13d5 0x1b4a36bc1e90dae 0x21c040810508e6 0x2ebc0ce8a7d02f2)))) (q (q (q (w 0x24b44bc86a51412 0x20a41fa86ed0dde 0xf0409e88eb0a8a 0xdec43744738fc2) (w 0x6cc47b84730da7 0x23a44508801090e 0x185a36dc5850b02 0xb7c4a386918d22)) (q (w 0x17ac47985bd0dbb 0x18fc6288ab10cbe 0x4c433e83d31a9a 0x1b6c1bd81b310de) (w 0x23ac45081a50dae 0x1b3415b46d7846e 0x67c21986af0b72 0x4dc0ac82690422))) (q (q (w 0xeac1d283a31356 0x12cc47989c30cde 0x7a43cc82dd00f6 0x161440088b90366) (w 0x11cc2c088e90a86 0x228447584870366 0x1614400858111d2 0x8dc0d288f70da6)) (q (w 0x31446a642b78dae 0x1ac41e983a30542 0xdec43783810712 0x8de11b86d7056e) (w 0xce215bc3d319c1 0x1514314433987a6 0x1b2636482be8c53 0xe9a369c3ab13ed)))))) (q (q (q (q (q (w 0xf4c15084530a62 0x1b5c098867c8daf 0xa845a346db8c7e 0xa345d446e3844e) (w 0x314c3258335001e 0x39c29d46e98dc6 0x19cc306833508fa 0x1ba41e983cf073a)) (q (w 0x342058bbe81cf 0x180c33e851d073b 0x1b6c2d080e70c02 0x22d2073c5af00d6) (w 0x3400980171806 0x17d42fd867d0a3a 0x161c2d780e70bfa 0x104428e40e780d6))) (q (q (w 0x157c33e89db0c62 0x314454d83d30a5e 0x161c07384770c7e 0x18ba073c23700d6) (w 0x14e468881318262 0x11f615b863f0c6a 0x11da2afc7730745 0x8dc035858708fa)) (q (w 0x15cc54d447d81ce 0x246448445738c7e 0x11f42b984768bf7 0x8dc035858701ce) (w 0x11f61e98b2481cf 0xee2073c0e70ba5 0xc9c2a643b987a6 0xe0419a462f8b5e)))) (q (q (q (w 0xee41d3828d001e 0x16bc1e7854c866b 0xcd42fa8a128ce7 0xee431783b90ce6) (w 0xa6c30f8a12866b 0x11521dcc3d3074e 0xee464186738ca6 0x4c423b4335866a)) (q (w 0xcd41d28d1107a6 0x78c0d3806b046e 0x8a035c5d301ce 0xe9c4e8829b0c92) (w 0xf4c66f40e787a6 0x39c19ac5310263 0x118623085e68773 0x1a9a035c37b00d5))) (q (q (w 0x187a33ec06b046e 0x8c47946a7827e 0xd7c15e46db85be 0x1a9a374c6ed1276) (w 0x129409b88f30786 0x29b4376892d033e 0x23dc40087e1011a 0x1a9e11388a111ae)) (q (w 0x1be63f583c1124d 0x240237fc05f02dd 0x1a9a385c7eb027a 0x29b239dc1a50366) (w 0x1cec47543eb87d6 0x8dc33e81e903c6 0x79c1d4473b80d6 0xe0416547478ede))))) (q (q (q (q (w 0x1cee035873b0edb 0x1ac2354c6a90dd9 0x22e41c083890772 0x235c2c38da111de) (w 0x79c33683a88773 0x23ac0f183b88cdb 0x1aa635483f88ee7 0x8dc39d87730cf9)) (q (w 0x4341da406b80d6 0x1e6c48282378766 0x223233ec88b10e2 0x2444439879d046e) (w 0x1cee0a683f0846f 0x26723b9c65310c9 0x1fc63b9873b0a86 0x6940d9867d046e))) (q (q (w 0x2fc233ec58100d6 0x2fec43c48538b02 0x11dc3c681f905ba 0x69442987730ca6) (w 0x19f40d9885780aa 0x154647806b00aa 0x2fc233ec58500d6 0x1f5a484c7730e76)) (q (w 0x1cec2a2893d8ca6 0x174c2c0877317e2 0x7a4647894380aa 0x1540d985850cfa) (w 0xd742c3467d80d6 0x8de02a8199046e 0x1542e98653166d 0x255e1ae85d29293)))) (q (q (q (w 0x2526035867d1291 0x1f5c046813b07d5 0x194c43687f510fe 0x29cc48f43eb8ee6) (w 0x7e456b892492bf 0xe5c327827112be 0x1bb41fb82d305be 0x67c355892d0dc2)) (q (w 0x1f5c04683b10276 0x1dcc329886d0fea 0x7a40d281b307d6 0x15433e894903c6) (w 0xfe2035c99500d6 0xfbc64641e38dea 0x1ae1bd806a87d7 0x33a1f7c92d0db1))) (q (q (w 0x11443d140cf8276 0xfdc15983968cfb 0xe9a159c6f50dca 0x71c1f746d987a2) (w 0x23a408688709293 0x1ac40868b8292bf 0xe041c486a907a2 0xb7403d89490342)) (q (w 0x19143cc4949838e 0x25261bd81a51292 0x257e0e3895f1a91 0x1f5c0f18693175d) (w 0x1ec4af8653038e 0x16044a481a505ba 0xfbc5d746458c8a 0x1e6447487e100f6))))))) (q (q (q (q (q (q (w 0x71c0d285810c8a 0x4346a443ef9292 0x71c46b879710da 0x4361bd81a507de) (w 0xfbe1d182b703cd 0x268c1f786e30edd 0x104420585b487df 0x1cc2ff825e8c8b)) (q (w 0x1fcc32084250d0a 0x17fe20a859f17d2 0xfba371cd6118a5 0xc121f7c67b13ee) (w 0x29cc43d43058606 0x8d422684fe9293 0x1cdc25784ab0e42 0x20aa390c5430b22))) (q (q (w 0x1c8428385030956 0x51c33f868b0e12 0x205443a854307e2 0x694040808710d2) (w 0x31440fc86e28e13 0x1c2443f83d50c7e 0x194c42981c70c26 0x157a371c07908ee)) (q (w 0x1c861e68709864e 0x34a41828ce30b3e 0x27dc43f43058916 0x257e29e854313ae) (w 0x66c18286e310f5 0x11dc4af83f100f2 0x1b8e0e388530ca6 0x1ae438e89470969)))) (q (q (q (w 0x140c277852708d2 0x1bb439b85910a0e 0x684355892d1372 0xa3452b44b5838e) (w 0x167c1e180951746 0x122c6948acf060a 0x1d0437b894710f6 0x4dc37184b514ea)) (q (w 0x21d4434895f07e2 0x694429865308ee 0x2fa25ac0b3038e 0x9f414d8211007e) (w 0xf4403883a71736 0x1b8e45c83810d62 0x67416dc92d05b5 0x113c2ff88f08e3b))) (q (q (w 0x160447488ef0cc2 0x171c224444f860a 0x27dc2b88aed0a3a 0x1cf422788f707aa) (w 0x1bbc37a89790ef2 0xfc21989470dda 0x4dc0ae815912e6 0xc1447983890dc6)) (q (w 0x69403c8d4d0ca2 0x21bc45c88ef038e 0x113e1c0813e860b 0x9b409f83030e41) (w 0x3462136c8f31b2a 0x6841af86a90756 0x353413682df05b6 0x69425a886f060a))))) (q (q (q (q (w 0x1bdc4a3426d838e 0x12d62c88741060b 0x2fc43eb895f0d35 0x16040e3865308ee) (w 0x15c6035810d04da 0x17fe1c08a5b0d61 0x17fc1e98d6118a1 0x1f842a284b50a02)) (q (w 0x36522ffc63f11d2 0x2eba227c8f3089e 0x113c2ff807905b6 0x1f8423988f71a9a) (w 0x9b42b888e910de 0x4340e381a500d6 0x194c436410d8b02 0x43416dc8d704db))) (q (q (w 0x113e13e83a6821b 0x308a086c37b0219 0xfc08b809b048e 0x15c60ae8d7c88e7) (w 0x5ba2ffc0710325 0x31234dc0070012 0x251c37c47218546 0x9fc2f2495f87ea)) (q (w 0x1dbc33649658786 0xe9c14f818c8cdb 0xd74631497d87a2 0x113e1e8844e86bb) (w 0x434243835d0b0d 0x194c40b435d8332 0x25f422780eb12ff 0x4c00b897e9327)))) (q (q (q (w 0x27c4479499d801a 0x8c0f549b185be 0x1aa4077829b05be 0x8a41e8897d074e) (w 0x194c5c141eb838e 0x23400681eb13af 0x7ac4c989d683d7 0x3bc14d86da83d7)) (q (w 0xf444be83a70d52 0x7ac47788b90d62 0x2340e389fb0712 0x161c0358161034a) (w 0x7ae0cc810d090e 0x7aa36dc12f0191 0x2d141f741eb86f6 0x2c00a8d3c87df))) (q (q (w 0x275e4b484769327 0x1d1e1e783d30e8d 0xfd41d583ef0105 0x14c40cf892d0dda) (w 0x1352041c1c7026e 0x1d1c43f43ef838e 0x1bb449682e910ee 0xba60e383ab07ea)) (q (w 0xb4c16f86531291 0x20c1f782e90d52 0x2340e383810712 0x4342438587034a) (w 0x1db2041c1eb0332 0xd7404183b90d4e 0x43424381c70332 0x1dba041c1eb034a)))))) (q (q (q (q (q (w 0xdec041410d8696 0x1c00481708107 0x54008817083d7 0x71c3f8885282e3) (w 0x20c02a81990b0e 0xba42c0826c85d3 0x34a2174c08300aa 0x1a041f8435d99c6)) (q (w 0x1541f1847717e2 0xee62c08137038e 0x16bc4c881830ced 0xe240b841838b62) (w 0xe041dc85810332 0xcc44eb41718306 0x3bc07584c70307 0x89c1f18071031a))) (q (q (w 0x1cc0c740ef8b02 0xfbe1c086728773 0x15442b817101de 0xf8c2ff40ef838e) (w 0xba4077826c82e3 0x3be041805500d6 0xfc1fc82d30191 0xba603881c7043a)) (q (w 0x2c2a26ac00d12fd 0xecc5ff45318ca6 0xe041c483f5108a 0x24b4376806b05d2) (w 0x13540468137033e 0x71c11b815f02b6 0x3bc0cc84870b0e 0x57e0d2808300aa)))) (q (q (q (w 0x1b6a174c65310ed 0x1c40c9818f0546 0x15742e5853089ab 0x664243858709aa) (w 0x10441ce42e985d2 0x57c17483ee873b 0x6940e3806b046e 0x154077839d090e)) (q (w 0x14e40c1415f8106 0x19ca0c1c38102b6 0x255c1c0818302e2 0x121c2c3815f0ac6) (w 0x1540cc806b01de 0x150c39d40ef8106 0x60e02380c882bf 0x8de07683e10321))) (q (q (w 0x250a077c37b01dd 0xba604180ef038e 0x194c3eb83b1019d 0xba4136808d0ee6) (w 0x20c02a81c7034a 0x2fa041c37b01de 0x15c22b40bf80da 0xfe437489d4819f)) (q (w 0xba6573892481df 0x2fda1cec49f1ae1 0x174a041c37b0106 0x115e47583ef86f6) (w 0x200a26ac59f1a01 0x2362298c5810b0a 0x157629887ff0b06 0x20c5f885831331))))) (q (q (q (q (w 0x172e04189988ac7 0x17fe0ab83890dc5 0x74c1e0875307ed 0x23c46a685ff0fc2) (w 0x44c4b946738a86 0x1a060ab8b1f0282 0x360c37784f117d1 0x74c1e083f71a9a)) (q (w 0x1e6433986810fc2 0x150c32988d700fe 0x1fe03c8c5b0b0a 0x1fe03f865311ed) (w 0xe045ee827d0a99 0x55c1d283a70362 0xfdc393852689e3 0x74c58c83c109de))) (q (q (w 0x21dc22884f10fae 0x21fc2a1858510da 0x2c7c5ee81b08a9b 0x204c585467382ae) (w 0x21b42a6887908ee 0x1e42c2807f10de 0x15363b9805480ff 0x158c03581a500fe)) (q (w 0x17fc631407f8b96 0x330a2ffc58511ae 0x17fc3f081d30782 0x150c3298d4d11ae) (w 0x12cc4e145ff8b0a 0xbc01887990b72 0x22e45cd89550282 0xe9c03086531a9a)))) (q (q (q (w 0x17fc0d681af074a 0x6be43b84f08283 0x2c640f184f31a2d 0x21b40d787d703a6) (w 0xf0450341af8b0a 0x2d643eb826903a6 0x112c22888790ce6 0x16144368477035e)) (q (w 0x2e6c5a58816835f 0x6b41d3806108ee 0x504437886d035e 0x1ac0d285cb0b0a) (w 0x15345fa807f0ac6 0x30cc6b0862e80ff 0x50662d863f18a2 0x6be3fa858310e1))) (q (q (w 0x78e0e981db0f05 0x18bc4e881411425 0x16140358c5b1866 0x18ba035cc510c7e) (w 0x1ac0d683a50786 0x265c6a6806b98a2 0x1ac23b41418106 0x20c0a087f510de)) (q (w 0x852035c07f0a9a 0xdec035407f848e 0x21ec32988f280d7 0xb4c53982df0283) (w 0xe92035c06b034a 0xdec03541ad864e 0xf441e68c0e80d7 0x23842f688e289e3))))))))) (q (q (q (q (q (q (q (q (w 0x17fe1e686b08ac7 0x2fcc317c65316dd 0x1f5c1e684548ce7 0xf3409f46818272) (w 0x194c53987e10f32 0x19bc0e981db0d02 0x150c3398bf50756 0x16140358bf117ea)) (q (w 0x172e2a685cb0b06 0xf4c22a86530595 0x1ac2e5854d079e 0xf8c1f08bfe80d7) (w 0x11c623887e088ab 0x1cfa035c37b00d5 0x1536008800b002a 0xd722e5c1d30fbd))) (q (q (w 0x333a1aec3810712 0x21ea337c5e5053a 0x4e44e8467386f6 0xdec23b863f06ba) (w 0x16143298aa086bb 0x1a9e25288e48d03 0xd74339837b0d01 0xe045c1435d8ca6)) (q (w 0x29cc18183090ce7 0x194c5af81db0f1a 0x6bc43685431616 0xd741bd865317ea) (w 0xe3402a80830b0a 0x1ae0418c7900d6 0x115a041c1510d11 0x53c041406b80d6)))) (q (q (q (w 0x6be24c844c8107 0x1132035c06b1329 0x2140458499093e 0x1e421aec48d0a4e) (w 0x1136253861f0606 0x14f429d44578c06 0x193c450449f8896 0x1a060dd87da8a77)) (q (w 0x18a2344c2711569 0xdec03546a98376 0x129422b88ac80d7 0x260433244579826) (w 0x1b8e14d81e68db7 0x3572374c13b033d 0x353443e447788ee 0x540a9447788ee))) (q (q (w 0x359c3d147278ede 0x338a3a3c8931016 0x1e0a3a9c3dd07b2 0x54a3b6c1bb038a) (w 0x160c39347f18ede 0xd241aa86329027 0x1ae1c3806a8693 0x214e44a8271123d)) (q (w 0x1e12409cce31025 0x1fda3b6c76d1762 0x225242bc887011a 0x10840f34943978a) (w 0x1ac2210cce31732 0x6dc3f249578ca6 0x1d1e3a388fe836f 0x22b24bfc3c71ab5))))) (q (q (q (q (w 0x1ee24cbc7cd03b2 0x1eb24ebc1c70382 0x304a4edc1c703b2 0x2a6c33c82ab07c2) (w 0x25b437d49e18c7e 0xfc439d81371102 0x14f41bc89e087e3 0x1f6c33089af07e2)) (q (w 0x228407f85090c52 0x228c3fc87b913ae 0x16042c482b100d6 0x1f0432787ce87e3) (w 0x5467187f092db 0x44005882e8fe3 0xbfc68d49e1802a 0x27a60e281c10f02))) (q (q (w 0x27ce0e081bb0f55 0x27cc3d681cd0fa5 0x153648a854c93e7 0x15321f8c37507e1) (w 0x23f44f04915894a 0x27f62528a2e93c3 0x115a4ffc25d04ca 0xdd444f89ff06de)) (q (w 0x192c33c43f187e2 0x27fe4ff889e9403 0x34ba17fc2ff1a85 0x75c3cc4a0383ce) (w 0x1e844c94a098f82 0x1eac0eb87829327 0xf7417f4a0d9a5a 0x161422b889e942b)))) (q (q (q (w 0x115e1f8837506de 0xfc41ba858513fd 0xa8458243f188ae 0x361c47b445796b2) (w 0x1efc5f18a6293ff 0x287e34c87aa942f 0x28863e8850911ed 0x289e3cc8d651001)) (q (w 0x5da514c61f17d5 0x75c3d641238246 0x7043c041c5838a 0x1f7a0e2c1c50f0a) (w 0xe9a517c7bf039a 0x14244504a4182ae 0x291e1538a729487 0x227c25288ad089a))) (q (q (w 0x298c450444d8b02 0x150c2c887410d66 0x22c422688a3029a 0x1fe44eb88810f72) (w 0x290c2c482b100d6 0x1624158806b0f72 0x290e1b78c12889b 0x11361f88375089a)) (q (w 0x22aa524c3751485 0x293e225845108ae 0x293c29384f706b9 0x26bc39b871312f2) (w 0x150c453881d0b22 0xc0c5cf89fc86bb 0x1e4403884a5115a 0x6cc0e681d70fb6)))))) (q (q (q (q (q (w 0x227c2848a4906ba 0x160c2c288a3000a 0xdd43dc88b1089a 0x1624158806b07e2) (w 0x1f6c0b08b50800b 0x11362a1854f1146 0x227c2848a5f0d31 0x275c3dc85811142)) (q (w 0x1624158806b0ff2 0x1acc5718b5093fb 0x164431487410fb6 0x228c450850901fe) (w 0x1ee4458844d13fa 0xfc41ba87f913ae 0x11362c482b100d6 0xe9c0c2829f0325))) (q (q (w 0xf440b088a1074a 0x150c2a788a30fb6 0x292645885890a7a 0xe94527c13714c5) (w 0x1f6c19586b307a2 0x164431489ad0e82 0x18a6451850901fe 0x26b60cf87291929)) (q (w 0x29244fe86291141 0x1fe44eb844d1826 0x1624158806b0f72 0x113600283f106ea) (w 0x3c2314c15716a1 0x13ae0c6819309d6 0xe9414f8329030a 0x16240ab83d1074e)))) (q (q (q (w 0xd7444f4185844e 0x22c42c188a30b0a 0x228452187b90a12 0x1624158806b089a) (w 0x1f6c0e683f106ea 0x11344508a43030a 0xfc41ba87b9000a 0xde42c482b100d6)) (q (w 0x6163598698800b 0x15da1aec76f1365 0x53448243f1805a 0x7bc4f2444d9132) (w 0x12124f2c7e103df 0x2c67444858c16 0x314a4fec011045a 0xf74563485590aa))) (q (q (w 0x1f6409e888a9493 0x346a528c19f1a4e 0x34144074a598646 0x29e449987e294bf) (w 0x1f3428488f294c3 0x29a651a890094cf 0x222253ecc0d11e1 0x1f82444c7b70a12)) (q (w 0x182a543c7ab0a12 0xf6c4e2460b9ac2 0xd9c4e9821c938b 0x99c2234aa18232) (w 0x111e156861084cf 0x40a308c2b11255 0x574227410386b2 0x11561ea8454889f))))) (q (q (q (q (w 0x3372087c1dd021d 0x27a44eb41dd81be 0x16962d2874c9257 0x11d23a6c32f1a3d) (w 0x8a407344758b4e 0xed60e183b481cf 0x2a824f4c1c31a91 0x6ec00f4aa18236)) (q (w 0x8e1148022803f 0x8a559c59f0c61 0x74c54e40238606 0x181630288f2953b) (w 0x2ad608d81190421 0x79a17fc3c705fd 0x1dbc5014abd8542 0x2afe14d828c9407))) (q (q (w 0x1da2563c5ed1215 0x3fc53c4acd8aae 0x2b5e207863094f3 0x9c442982e10f45) (w 0x20340da87ea95c7 0x2bc6155893e95df 0x4400a820f1849 0x338c579c22d0016)) (q (w 0x108c566899095eb 0xca410944238b62 0xa1420a8c08959b 0x203453c87ea882b) (w 0x6dc4024af98f9a 0x33020dbc76d0f3a 0xdc40d282fb0aaa 0x23cc57c889486e3)))) (q (q (q (w 0x2be62a185908edb 0x1f321edc3db1335 0x6d43f2499b95de 0x1b04000820695df) (w 0x610586b5085a 0x42d185a70da9 0xafc14a833d049a 0x9c44a78689072e)) (q (w 0x1abc3708a230d9a 0x23ca000c14d0d56 0x254440542078c9e 0x16bc3b786328417) (w 0x936524867719c6 0x1ffa19ecc7b0591 0x3494401442d942e 0x413745a39a66))) (q (q (w 0x9dc0f3426f811a 0x17ce04985f28b4f 0x18ce4eb89db0ff1 0x31c061806d03fd) (w 0x1ad60eb87908d13 0x1b0660e81db1885 0x1b8644081d90f6d 0x25462a1896f0531)) (q (w 0xe9c1d283290421 0x25064a083f692df 0x1fe235ac6b50f71 0x71c3e946818d02) (w 0x25ba340c68103a6 0x334c44f4a1787aa 0xfd2524c8ab1146 0x7fc0624b018756))))))) (q (q (q (q (q (q (w 0x2c2e1968b689613 0x25ba587c0931645 0xd2c5c84a95952a 0x38c0728636963b) (w 0x76c0ec8780963f 0x1f6c0e887909647 0x6fc3df41e383c6 0xb4412e85a6964b)) (q (w 0xa0c1d445a7859e 0x251c16f898c9657 0x2cd616f8616931b 0x199a05ac1030169) (w 0x1f32081c26919e2 0x28d259bc7a503aa 0x170459c4b478782 0x4d41a780f29697))) (q (q (w 0x2d8e1d9878a81e7 0x248c4738c951209 0x23fe53488fe96cb 0x1ca4534c14d0a51) (w 0x7c45e94b699266 0x2dde65b891096d7 0x7143e28d391009 0x2de62528926838b)) (q (w 0x1f6c3dc81b50ff1 0x2e460df87aa96ff 0x2e8e0a183bb0f15 0x2f044514bb188a2) (w 0x2f1625289969783 0x2ac25e7c1bf1139 0x7543ce4bd38c86 0x3252591cb230f8a)))) (q (q (q (w 0x325236dc5ed0db6 0x20324c0ca351302 0x6e45c84bef98d2 0x2b1e563890c9723) (w 0xd6a38fc71f1015 0x11445374bf78bda 0x50c1d8878a97f7 0x242c3f28d2b04e2)) (q (w 0x1f940dc88048287 0x1c7a601c681114a 0xbf4167471f94d2 0x2c52611c24314d3) (w 0xb7c1f94b158832 0x2c8c35a88a487e7 0x1d8613887608d6b 0x1c7e38f814d1521))) (q (q (w 0x227a0a1c1431149 0x252c45645cb8b96 0x1eb40e587d29297 0x2db2548cb7f1722) (w 0x2b943ff4b7f827a 0x9dc3b74b918fbe 0xeb43b54c33864e 0xe9c61983a48ed7)) (q (w 0x2e1e1228b869867 0x84261dc9550ee9 0x5ec37d806502b2 0x312e0ac82149883) (w 0x239c47085630bad 0x18ee11d863a91c3 0x25540ac82110745 0x312a3b5c3ad0ed6))))) (q (q (q (q (w 0x2fec4064c4b82ba 0x2442631c8111016 0x113c0084ac7958e 0x1f3407e868e98d3) (w 0x1acc252887b101a 0xeac60440fd8e82 0x275263dc3f505a6 0xfe2646c07d05d6)) (q (w 0x172c46d4c7b98f6 0x21cc0e387f48b97 0x32be3598756991f 0x30a649cc931015) (w 0x338c1ae4cb580be 0x1bec032817a86bb 0x30b461583ae996f 0x33060168cf6875f))) (q (q (w 0x69235eccf90d79 0x104456b4cc38b4e 0x18fc300842515af 0x1fd2667c9911536) (w 0x2e8a05acd31016a 0x190c3934ba38a92 0x9743f84cdd8ed2 0xc4012844899bf)) (q (w 0xe141bf8c00804b 0x6744998d349803 0x33a66b5879899c3 0x2d62676c07d0341) (w 0x19c2f44cf1850a 0x143c3824067850a 0xd441c547058a1a 0x29ac18685a099ef)))) (q (q (q (w 0x19341a885fb0afa 0x21f44688ab106f2 0x2d2a186c5c11a9a 0xc3459985a10afa) (w 0xc362e088d11232 0xdbc1bc83330bf5 0xc366a6887d061a 0x2534199c92f1679)) (q (w 0x23407f89d49667 0xdec3e74cf985be 0x353443e8cf91a03 0x15f4472830d124a) (w 0x1662681c8f5101e 0x6fc6804d0d8ace 0x353443e8d031a03 0x9ec2d04d03901e))) (q (q (w 0xbbc5c382c9184a 0x35341b7887c9a23 0x345e1bc85fa9a2b 0x353443e82431a22) (w 0x323407f87ce9a23 0x345468887a706f6 0x24946a6887d11ea 0x15f4472880f061a)) (q (w 0x21f46808d03034a 0x22ba186c80f1a9a 0x34066a6887d06ea 0x22ba186c57f061a) (w 0x353443e837505be 0x17ec14f80c2915f 0x13bc25f4d0394e2 0xdec63944bf8996)))))) (q (q (q (q (q (w 0x132e1868d4d10fa 0x346604980a30c4d 0x16ec2d085e1092d 0x347e04986268bc3) (w 0x21f41b7809f1a21 0x30d46268d119a9a 0x243c1bc836f0bf6 0x353443e8363061a)) (q (w 0xdbc2fd8bb3124a 0x31366a6887d06f2 0xbac1648c1f1249 0x34444ea87a705a6) (w 0x2a8461a880f00f2 0xdbc2fd836b01ea 0xdec3e781d906f2 0xc344878d4d10fa))) (q (q (w 0x90c43e4aa19a02 0x31366268aa11a9a 0x1cd449285d10d4d 0xe9c69083631832) (w 0x313413b83d30746 0xde41b785fb11a2 0xc344878d4d10fa 0xc3468f890e8d4f)) (q (w 0x17ec17786269833 0x353443e837906de 0xb32626c30d121e 0xdbc2fd82791832) (w 0x31346a6887d06f2 0x28c4e54c198d4e 0x1a9c13c8c19189b 0x21f41bc836f0bf6)))) (q (q (q (w 0xbbc62746a79a9a 0x272a60cc2cd05e2 0xde41b785fb04f2 0x243c68c8d4d10fa) (w 0x3dc3454c4f861a 0x68407f88f48d17 0xdec3e781d9101e 0xc344878d4d10fa)) (q (w 0x1bb449680791a02 0x346405486269a33 0x2a6186890f1a22 0xb221d0c3290741) (w 0x9dc1d08735005e 0xb4c3f688970756 0xfe45368b3d07ea 0xde41b785fb0152))) (q (q (w 0x21f41bd87cf03b2 0x3404186890f1a9a 0x2a662786a71252 0xde41b78c190bf5) (w 0x353443e830d121e 0x90c55040a98152 0x1bb436f8393062e 0x9dc44b83b3167a)) (q (w 0x24a462780a904d2 0xde41b785fb0d4e 0x21f41bd87cf03b2 0x3404186890f1a9a) (w 0xe860b08cea8153 0x1ec03bc0770341 0xa6c68a85fa8d4f 0x2af41744aa184ba))))) (q (q (q (q (w 0x1bb41b78379128e 0x246403c81a1125a 0x21846808d4d10fa 0x2b9a174c0f50152) (w 0x168260cc919157a 0x306454485c50c3a 0x2a846a6887d1a2a 0x1b3415d88af124a)) (q (w 0x2a443081a10d5e 0x47230ec26901ea 0xc34003800f00d6 0xde468146cd8152) (w 0xd4108811106de 0x353443e88d10bc2 0x2343d388e50d9a 0x203c174861d00f6))) (q (q (w 0xba655080a910c2 0x16842ee8ae708d9 0xc3448788e5184a 0x2a84174811b0b0a) (w 0x21f41b38d4d10fa 0x3c08e42e99a9a 0x4543e7446d800e 0x21f40e381d9101e)) (q (w 0x3404186890f1a9a 0x2392174c2e90bbb 0xc3448784a50b0a 0x340460389ce8bc3) (w 0x1784407461d8756 0x1b361b784ea8bc3 0x14f40c783531a2d 0x1b341d5813912ea)))) (q (q (q (w 0x243c0aa81df00da 0x31cc6a6887d1a02 0x240a366c30d11ea 0x18744ba85450b06) (w 0x1774680890f0fda 0x46408d873505d2 0x45418688f518e6 0xba66a6887d101e)) (q (w 0xc3448785850c4d 0x1cd42ee82e90d9a 0x249408a81190236 0x353443e880f0bc2) (w 0x178449285c11416 0xc241b785fa85d3 0x21f42e086210606 0xd8468045e19a9a))) (q (q (w 0x2a443085dd115e 0x133406987b08c3b 0x1a0c0a3890281a7 0x233c11a87070b02) (w 0x1c9211ac8e5107e 0x34c11a84ff1676 0x6740d080870102 0x340441f88cf122e)) (q (w 0x218407a84a5115e 0x12ac25785910152 0x177417484cb0c3a 0x340449a830d121e) (w 0x2a443088af0bba 0x34e47a85e1124a 0x8d626b80cd0f61 0xba406989e90f4d)))))))) (q (q (q (q (q (q (w 0x2a443080f51a02 0xba633d892881a7 0x23d2266c5811205 0x192455844cb8996) (w 0x17865238ace8bbb 0x21f41bc836f0bf6 0x135c3d8461d9a9a 0x4a409580f90202)) (q (w 0x14c47a837b0f9e 0x94c12782bd0572 0x21f441f88cf122e 0x12ac25788af1a9a) (w 0x1cf42c886f10d3e 0x187449289470dea 0x243c68080a910c2 0x14fc26640f9861a))) (q (q (w 0x4062df874b0d72 0x12bc467891701f2 0x164425288e50956 0x24944a386f50e7a) (w 0x340405488610c3a 0xba207cc30d121e 0x14f41d585eb0cc6 0x4ac07c86168257)) (q (w 0x251c37a873d0b22 0x2a443088af1a02 0x1874492830d121e 0x21844578d01066e) (w 0xb9430e89250152 0x2a443088af1a02 0x185a07cc61d124a 0x1174481412b944a)))) (q (q (q (w 0x198423a85e70a7e 0x93e2f58921119e 0x2a34481845d0bcd 0x243c2f5824f1252) (w 0x24944578d01061a 0x9c449082690c3a 0x17ea127c0a910c2 0x24a43f6836f16a6)) (q (w 0x16044818a8d16f6 0x93c30b85a50496 0x21f441f82711242 0x21844578d011a9a) (w 0x129447284af0152 0x1874492830d121e 0x843ca42538a7a 0x2504503805101a2))) (q (q (w 0x233c12983970726 0x243c4ba8d4d107e 0x1bb436f88af061a 0x34046a286f313c6) (w 0x2a4430861d124a 0x3440108b4084a7 0x25045038d7700a2 0x185a010c3970726)) (q (w 0x864010824f0202 0x20fc467891704a6 0x239425584af1a9a 0xc344878975094a) (w 0x1bb436f893b115e 0x34046a286f313c6 0x2a4430861d124a 0x85c135802080a3))))) (q (q (q (q (w 0x353441f88cf00a2 0x1bb436f893b115e 0x18744928d011a8a 0x4aa010c0a910c2) (w 0x14fc494800307a6 0x160467389030a86 0x2504117836b06f2 0x34c186890f1232)) (q (w 0x1bcc4f1853d115e 0x18744928d011a8a 0x353443e80a910c2 0x1fb409b8b848007) (w 0x203c4818ab914c6 0x16142c088f50f9e 0x146054830d00d6 0x14449485430999))) (q (q (w 0x8444b800304d2 0x35144ba86ed125a 0x12bc25588e501f2 0x3404186890f094a) (w 0x218430e8925115e 0x672001c4cb0152 0x8607b8127019a 0xc0ec806b0f9d)) (q (w 0xc344878d010152 0x1460c080c08007 0x2e32054c49b0e01 0x5540c740cd8142) (w 0x23441140d180da 0x3e60fb8d7481a7 0x28ea080c2410eb1 0xaa4064412b85de)))) (q (q (q (w 0x7de049857482ab 0x84e2e880a30425 0xeda10bc9b90a59 0x28d210cc8350ce2) (w 0x2874008424f8756 0x296a129c2831872 0x16ea135c5010c72 0x1445242e58486)) (q (w 0x58c0b58586800b 0x317c1d6806685d3 0x19e2be857b0afe 0x330a186c2471551) (w 0x55219bc079011a 0x2d1435841558546 0x11ec231445d80aa 0x440058bbc88eb))) (q (q (w 0x13366158b488997 0x27da26bc5c10c89 0x6fc34c45a587aa 0x17ee3228a6a8b7f) (w 0x2d5c2d0461d8b82 0x17362e689bf1556 0x189e0a688391299 0x192c2e685e1104d)) (q (w 0x1fcc41b46499562 0x54008800b0c02 0x19242f08acf19c6 0x19142e685b10c96) (w 0x5655885dd0b82 0x17365308ce11115 0x31ea2eec2f11815 0x4cc6864601850a)))))) (q (q (q (q (q (w 0x4ce03880c9008e 0x286c1a4823b0021 0x2e64033806319fa 0x15ec2be859f16b2) (w 0xc744364067850a 0xd262be8d3a863b 0x15f446b837504d9 0xeac4fb88e68c93)) (q (w 0x1efa325c3f5167a 0x2a94531886d06f6 0x239c2b687de8cc7 0xfd459e864b0762) (w 0x192e331892d0dda 0x9b21fdc27b07f5 0x6fc331c7bf06f6 0x235c324889f0c96))) (q (q (w 0x15fc3ff8887029a 0xd242bd857d11b2 0x192e5fe82ce8c93 0x2e3a338c1bf14c5) (w 0x356403a83d101ae 0x194c3ef886d1a1e 0x236439286b31572 0x2e3a06bc65b11ae)) (q (w 0x109c6ac89c90e9a 0x235c32984ff10da 0x356413646838a02 0x3fc06b8683096e) (w 0x196c59c87bf151e 0x164c28d85170a32 0x237c45a857b0b2e 0x15fc2be87ff11ae)))) (q (q (q (w 0x19c206bc3490c92 0x1bdc35983f512b6 0x40c4704683837e 0x239c2b187570efa) (w 0x227c1ba886c8207 0x1ffc46b86830ca6 0x167c31581030afe 0x26fc32f86390b36)) (q (w 0x15f4324834901ae 0x40e2be88d70cc6 0x198e2be865311ad 0x54c07289650ef5) (w 0x21b4195896714ca 0x40c55588270cc6 0xd2406b865f0c86 0x35e324857b0afa))) (q (q (w 0x209c081c3d31799 0x171c2e48985107a 0x19242be88df116a 0x167c540434981ae) (w 0x193c329800310da 0x1964324857d11ae 0xd24473466381ae 0x1ae62be82da8693)) (q (w 0x2e4447083d119c9 0x1cc43ab83490cc2 0xcac2cd84b70d06 0x193c0018a811ab2) (w 0xdec413889f0f7e 0x198c35c836f06ea 0x192406b82650cb2 0x15f446c88d70ffe))))) (q (q (q (q (w 0x14a206bc57f0af6 0xe9433d81370a7a 0x14b21a4c3d3056e 0x22c422881b91262) (w 0xf1c40889230fde 0x198e1d583d307a2 0x4dc1a48a2d0a59 0x314449143499842)) (q (w 0xd243968a1919aa 0x198c1d182690542 0x308409b80d70afe 0x31421a4c59b0656) (w 0x672331c3d3056e 0x1bb4496868389f6 0x1fbc45881b907ea 0x1ae61d583d1078e))) (q (q (w 0x1c640d184f90919 0x1d5c3aa808d0d66 0x9a413b8cd510c6 0x308409b86b90746) (w 0x204447b892308a2 0x198c2cd80d70afe 0x24121a4c32b0692 0x13e6195857b0cc6)) (q (w 0x13e41a48b1f02a5 0xd262bd832b1842 0x2f5430889ed1479 0xdd40628a91034a) (w 0xa6c14f80b106f6 0x19ec5d48d210b2a 0x35c2bf83d3056e 0x56400780090afa)))) (q (w 0x308406e836b045e 0x198e0fd897e89f3 0x13e42b0c56111ed 0xadc679867a89f3) (w 0x13e42b083d30d5a 0xd24114857f0af6 0x4f99842 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,1982578),(2,1008911881928704047),(5,1026919682631073927),(8,1026919682631073931),(10,139104395919438),(12,657604719695413264),(15,2535548817783202240660741470543901),(16,86448526675461624815624211),(17,1085484071449370769),(18,1044953874295808135),(39,12483739734),(40,66799055198962212339302536),(42,12886425686),(44,66498926925102680015872140),(51,8966176091094700744879),(53,15033811097),(59,14508844018487257410486286),(63,1022417731935420554),(65,122407096840672632358789126),(68,66497856833787026402869393),(71,13355929156954645413903),(84,122407908650548009825271874),(86,927837191354318991),(87,8707921672962785788108),(90,100066162573335),(95,53198639728292136364368008),(101,869298093920854161),(102,8892118868581959327883),(103,12175328513094859710491),(104,66496823753066854013345931),(105,23879015370789649801011226),(107,16107970638),(115,9335137975472408076442),(116,136125575894832257351907518491613175422997),(119,19647073926784454924427278),(121,534854175943384603354314457224),(124,68917073743771113484394641),(126,7160284856319851290378725927280672),(128,8670811988390866698375),(129,1139531665762640045),(132,106114953085014),(134,1103507265045233832),(135,716158662683549838),(143,100065759912075),(145,5760432135305116150217077826986007),(149,58034970277129343696756800),(150,85767947010076),(152,1139543211641364653),(153,4624946521289655562217845637193873),(156,16174784685),(159,1085466478122246230),(160,16107618416),(161,318541518243955762372604826296927750938671),(162,702608825232138257),(165,122407096840658888262115334),(169,1094498968896159890),(170,851275448067432584),(175,37782510941182860168790047),(184,76472675437228434505547921),(189,1094478076094898346),(193,7416383839136856023180),(194,130869430062562644857184281),(196,121508719665298),(210,1425454),(212,824254950418817166),(214,1094478076094881946),(215,16617317566374386972359879544117739526),(219,1008893188419747873),(226,1008893188151312417),(238,103366643605651),(240,1094503915893080198),(241,864776900026572833),(242,62128917233694),(243,1026919682631098536),(245,981886983952621703),(247,106114483200145),(249,720663361888641039),(251,842269349196734603),(252,139104530292918),(258,1026921332435476652),(259,16107069552),(260,2170465435547780508135207559380998),(261,747786512751789650465547075598),(262,23757471843),(263,873790146729820294),(264,873792345753075846),(265,512565815771121345115649622159),(266,124804368777350),(267,1878051077896093722),(268,601705659992725826765627555994),(269,14905419600110310195234),(270,873793445264703622),(271,873797843311214726),(278,107214464712872),(280,12282331222),(281,129206173704365),(282,16617236399593237087901235419493253126),(283,76472675473257231524511897),(284,792729753027223687),(292,819750800968704134),(294,626471413319574983329378107560),(295,14020376745075893166172),(297,68915671611061580860604555),(303,594269253716565678909459382412),(307,128103306305670),(309,11342356569),(310,113261912186958),(311,2312459641490674747247342876098591),(314,20771479611373918284407259527203119136),(325,837765199746654346),(326,1053937981860438154),(327,1053944578930204810),(328,1053944579064422538),(332,14020088509750865256508),(345,1059696320886729280101571313679),(346,6530935627143311007830),(347,1139541010403442861),(354,8782736492798451267549151449448495),(357,98967590477910),(363,62128917266518),(365,13825917006),(370,124258102993071),(372,1008919578779279507),(383,869297544030838929),(384,122406174417886809864421391),(386,1950120765420855328),(387,1139544311153205436),(390,124257096319111),(392,1080969475564880016),(393,684627416971264024),(396,1032515441575152628214060523546),(397,6973711533059362496566),(398,7600878276727670267955),(399,18943669321190374361728577888852500514),(402,846779546430816403),(408,837769598330101906),(409,1292601816894627872),(410,9335137989216303423643),(411,68915671611056628024205327),(412,9335110961021469434012),(413,4169450606597081792544),(414,8633913992795529773222),(417,63140865383266934065693321275441217602),(420,601711403275961330580304797820),(429,109411771653779054783848495),(430,9335147001362890719400),(432,194068164771872),(440,8892199938872944361518),(455,13577366650333239771184),(456,37782510941183410327388192),(458,1139544311555899604),(462,123315045737123898500702274),(464,68916852234211894783967389),(470,846779546028187787),(471,68915671624572380950904982),(474,2398346971400487747601),(475,76169411027718040785748122),(476,66498483964537087903039633),(481,130304678666394),(493,869290946961080477),(500,1017927327051800742),(501,1139543207480270878),(503,123155570753623),(504,8965959893569615552647),(505,1441214007528095791),(509,1058442131310518414),(521,14794739153262386675778),(522,76171182131326297667141807),(528,71032435610616092207415434),(529,1139544311757291745),(534,5801279234161443803774831741747232),(536,133606434652190),(538,113263121064070),(545,119310502117542),(546,133606435037354),(547,138554573168781),(550,9298140900131283918875),(551,102815948316811),(553,139104597278893),(554,1139514620849135674),(555,133606435012781),(558,9335043398779714994262),(560,1062978719373934731),(561,981897982156300426),(562,1053962173263995018),(563,1053962173398212746),(566,86871620378763),(568,16241623068),(569,932345738448478343),(570,995415378242396298),(571,1982646),(574,1139539910891774106),(578,623994323983075667427231891596),(581,16174620817),(591,986403777450582091),(602,34155733486843122430631968),(606,58639839069354977142349958),(607,34458075608697675058839570),(608,8043694749126906568850),(611,119860996235410),(612,1139544311153000629),(613,68915929865478614002499726),(614,1089974476467519658),(615,124258706972807),(616,1135036860281618544),(617,127556637876359),(618,8966176078997254119558),(619,1974467),(623,133605831123122),(626,133605831155925),(627,8670811983992216232071),(628,133605831188693),(629,465519862336850895076083253388),(630,1103480874954039442),(632,6973711525362110013470),(636,39881586514524272390800599862503342204),(649,8412728726838417309849),(652,1026944424662892738),(654,1026940025743884441),(658,127557241856135),(664,13892272158),(669,12885844032),(677,1094503916228755635),(678,1080962878159519856),(681,8412728729038447247554),(682,106115020226720),(686,6040436766),(687,8633923006042299809964),(689,8855491110951476633678),(691,8412728729037172129949),(696,842259452384034902),(697,1139544312226996402),(698,842269349196734606),(699,1094477526070509718),(718,68915929865478613935382674),(720,16242262243),(721,981871590654828571),(722,1139544311152992413),(723,8412557569709665730702),(724,35365286459720864111280180),(735,86441406191734919298015257),(737,16174882992),(741,8265069192108703334433),(742,86446239720617418101612566),(744,932341341542989959),(745,123157516910679),(750,8892204445222357557421),(752,1974445),(759,100065759387672),(760,9298086840444423774301),(761,1058442681200550027),(763,132506923409584),(764,128105319366710),(765,127558517113032),(767,6973711527561804357718),(768,96722736412686121257410592),(770,16242311280),(772,1135039063399416012),(773,76171182140358783877128334),(774,1080994218401956012),(775,1135039612953854173),(776,1080969473349263407),(781,1974501),(782,132506319438024),(785,16980517057),(787,27506087995559712257204238),(788,842273747780231325),(791,1080977172481187927),(793,864778000075071521),(797,13288988841),(798,1675403390463148084),(802,1900739),(804,15101018190),(805,8412584591307429953678),(806,1135040163179331785),(810,7600878300365559554063),(811,76473561164692741804105885),(817,1013416031581216913),(822,564566551271195428713596698780),(823,8707921672960839467182),(824,10551929459065653248025),(825,819749701456961590),(830,8633724794875492786192),(831,14351864145614343323654),(832,864778000343506977),(833,10551929468961325047834),(834,71335294353922738880110792),(835,14315123789751604543522),(836,4543735173391625679787588941078664),(837,1012654900665982928595003195398),(838,15089887040847405711394),(839,10551893420373096783894),(840,1445717610041507888),(841,3514655),(842,3547451),(843,309519165923766794971811274812),(844,86441406191725022686732313),(845,981871590655615111),(847,3449113),(848,3547417),(850,3416349),(851,14508844018487257410486289),(852,3579078226246335963158),(856,98967590600790),(857,3547423),(858,1008911879848984609),(859,14794739135668052885538),(861,219909976670262),(862,842269349196906635),(863,50180385215554181418736295569766285346),(864,58034896418080613427060769),(865,9335061411529963667552),(866,8560307163784455504039),(867,222108999925814),(868,3793251322183626716508730083762190),(872,3547439),(873,139104530169917),(874,13355929156955920621615),(875,9335151509912937783469),(876,842268249483878554),(877,309520072839559989372977274906),(878,4169450606597081784352),(879,3383611),(880,7084387477404552478753),(881,1026919682966642856),(883,14020088509751603503133),(884,10551803340134145040398),(885,80273610948675),(891,3547457),(892,9298239962829606625341),(893,1094478076094898330),(894,14647165200672710262850),(895,8043492070650799079567),(896,14942313105852063088706),(897,80273610948709),(898,123314123386405014953541657),(900,73450877464594764864536748),(901,8855419025868774957083),(903,711649014735487006),(904,1090000867430719627),(905,3383631),(907,3481935),(908,3514703),(910,34154552692529633180205078),(911,38883123725234639562891388470669000718),(912,6973648470568407777420),(913,3449175),(915,73450656274819708553101480),(916,2842911),(919,3514715),(925,29319845736439718850330655),(926,3514721),(927,1080944184179867760),(929,1053922586415644778),(931,5801348568476083368658189708288032),(932,1008911880251637793),(934,9003105611335123452051),(935,2974017),(936,32644945066125572801159182),(937,1139535513248047272),(940,1058448728514674830),(941,132503836164269),(943,1139543212648267957),(944,264948790484262719457119920175),(948,1099011914909565140),(949,73449401725068867697614982),(950,708174244883314844925967597600),(951,1026919683100868776),(952,1441187618846146589),(953,102266795909178),(954,8633918497494601515146),(956,3416445),(959,3383659),(964,27808651527870649867649046),(965,27808651491857247890653210),(1002,1012662457632960654842441908230),(1016,8966144560396730990760),(1017,15168299209),(1033,8966144539505473159327),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,13356465095208189386826),(1041,23879015370781403396653070),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008905284121591904),(1050,133604757168309),(1052,1292583126337929242),(1054,626470204061682465020520759490),(1056,2398346963154150572054),(1058,1135006073687965820),(1060,842272647530389658),(1063,72846340947973834312057026),(1064,1139543211641610445),(1065,8855491099955487432747),(1066,9335151511563211866289),(1067,7600896314764337471503),(1068,18777373921608059592012769921887248418),(1069,851282596369686674),(1070,12765561280206010277917),(1071,96768768458887),(1092,837753100084912186),(1121,8296213655892576140887563882840074),(1122,4612172457219889520669),(1151,940906974040123966614305194044),(1156,539798078894089622690147336223),(1162,8855247897882786537551),(1173,54408192786748712834834463),(1174,3383583),(1175,2629919),(1176,190769629986848),(1177,10551947470165694996502),(1178,157784281055264),(1179,53199119357155448965939336),(1180,133606435258566),(1181,3383599),(1182,100066027823132),(1183,9298240006267967209642),(1184,19647258394225192691089440),(1185,8855274904080005603375),(1186,103366643761179),(1187,1441214007527989280),(1188,100067370205238),(1189,8855301932278463569979),(1190,10551947470165694996494),(1191,11142315338119512449038),(1192,37783211944481459865616416),(1193,8892199938323725557814),(1194,8965991420966902775942),(1195,98967590600759),(1196,109962371203209),(1198,10551974489564368805902),(1199,96723363809133160428855328),(1200,139104596893867),(1201,1445688469694529562),(1202,1058470169796780186),(1203,127558516924591),(1204,139104530088114),(1205,19647258394216945615552526),(1206,16241590296),(1207,58639839069354975732777094),(1208,134156593594569),(1209,80273610948694),(1210,29319845722916825407553568),(1211,707150362641645626),(1212,3383643),(1213,29319845736440270149992480),(1214,6899861494274374975636),(1215,869297544030847121),(1216,309519165923766794971609792538),(1217,1134987379708313724),(1218,9335079445721964413122),(1219,1139531664957218976),(1220,100617126535338),(1221,15100198990),(1222,4169256920475211399182),(1223,1414228693312036890),(1224,16980418780),(1225,810742502202146832),(1226,12886392896),(1227,8855301930079440609313),(1228,12215107614),(1229,8855148809893817745441),(1230,13087719511),(1231,100617260753046),(1232,9335079443522806939842),(1233,16980418748),(1234,133606837780693),(1235,133606032556210),(1236,16309330098),(1237,103366643826827),(1238,264946977058585738679398121486),(1239,16241918016),(1240,6494015069566150254639),(1241,139104530219186),(1242,133606502391978),(1243,19647258394225192422604814),(1244,3416411),(1245,133606435078322),(1246,138554102481008),(1247,139104530268376),(1248,2744607),(1249,15637282902),(1250,1085473624679514269),(1251,1139543209829310624),(1252,127556637876399),(1253,100617059385486),(1254,1134992872366907451),(1256,1139544862318100653),(1257,1597606),(1258,2398292919958622093326),(1259,864774697848676383),(1260,8265123215508995563547),(1261,711652310518341665),(1262,842269899086766219),(1263,869298093987979421),(1264,981883686357368922),(1265,3481969),(1266,869289845569798172),(1267,1135030266030686301),(1268,292759816382890001),(1269,1441187618040840209),(1271,6494024117452704669832),(1272,16174678185),(1273,711654513232846881),(1274,4612208486566060097565),(1275,139104530170044),(1276,1135037413930401964),(1277,12550840474),(1278,1026919682631073959),(1279,1134992874514653270),(1280,139102986404021),(1281,76472970675220451356410024),(1282,2028404384168011861222355525255174),(1284,684626314707779617),(1285,16175136817),(1286,702645114417979425),(1287,129207784136843),(1288,129207784038539),(1289,131955220938849),(1290,1139516820207952017),(1291,626456299680560257235109888134),(1292,3481963),(1293,103915594293390),(1294,96218677321870),(1295,5801155429879026014529627728633884),(1296,1134990677303369817),(1297,3416427),(1299,86444025922138906705526810),(1300,8707791041081773924382),(1301,1139544860908855483),(1302,9298212923638247186507),(1303,7600761203479598972961),(1304,1080959577744744497),(1305,1080969475564880044),(1307,1080969468987310097),(1308,7084252354570109820987),(1311,7084401006900703273116),(1312,846779545692659869),(1313,864791745313177664),(1314,1026942225236975816),(1316,856725237389638869256136818714),(1317,1094477526070542490),(1318,869297544030929050),(1319,10552235715935009497113),(1320,86446239720617418101612558),(1321,7822338328240803946633),(1322,119310837670022),(1323,1094477525197996179),(1324,73448995856158602634133528),(1325,16376332457),(1326,6715398548333900587023),(1327,16241639454),(1329,10551929440923711389721),(1330,1094498968359362743),(1331,1080947480969617497),(1332,1085463728604979342),(1334,1441220604597633053),(1335,13356005721448725102666),(1336,13355909257),(1337,1974448),(1338,12986944727638752886807),(1339,104576695564619044209549341),(1340,86441406101644783734988825),(1341,60452784991338113027678348),(1342,1053965468308422745),(1343,29319845736440270149648410),(1344,1099011914909311159),(1345,139104530137289),(1346,5866758253904959512715),(1347,702645111263797276),(1348,132506319249577),(1349,133605831123154),(1351,1094503917638238408),(1352,864778000343957537),(1353,37782916796576828725092377),(1354,58639839069354977142194310),(1355,1589839395724034140),(1356,73450914385104509913620614),(1357,139104530301148),(1358,563003285641371677),(1359,119861331779735),(1361,8670987639222433071242),(1362,10551929453568162258970),(1363,6715331001493094449206),(1365,1851561),(1366,15168102569),(1367,133605830877365),(1368,16376537304),(1369,134156727967954),(1370,7158160953350030549130),(1371,5903647234054167822471),(1372,10551947485558790660121),(1373,133604757135541),(1374,1067478468093370536),(1375,1053939631262097546),(1376,8633913996085943459883),(1377,1080963971429089297),(1378,1974381),(1379,9298240005718076661856),(1380,9298253519816232632522),(1381,869297544366383261),(1382,7158178974346951868550),(1383,1974508),(1384,10551893412126692425745),(1385,7158129430352400441490),(1386,1441249191900184608),(1387,16376553667),(1388,157784281153568),(1389,37782289463144990367801366),(1390,1950076232918024206),(1391,10551929440373620023313),(1392,127558516850841),(1393,594281947880267333963476230187),(1394,12765709898993713274909),(1395,16175169712),(1396,544757697290793403921059741836),(1397,29319845722916825407553565),(1398,9335079443521531822237),(1399,8264843959342521901081),(1400,76171182140359338062487722),(1401,8412733224389119934632),(1402,1026933976819138728),(1403,14020088509751939129436),(1404,12987070831177367224352),(1405,1085473625686147217),(1406,1080963975791370294),(1407,1080963972637048849),(1408,175934544551968),(1409,132506721984657),(1410,133606502392010),(1411,10551947470165627813902),(1412,4543735173391625697805835942609036),(1413,1094498968963309715),(1414,15168037033),(1415,1085463728873414795),(1416,15168250022),(1417,819750801304248454),(1418,1008927827197239452),(1419,29319845722916825340444701),(1420,4612122915974116933661),(1421,1139543212648243401),(1422,139102986346675),(1423,133605830647955),(1424,927825092632322126),(1425,1008889889078911009),(1426,7600743148397011410975),(1427,819734303528837174),(1428,138554640253129),(1429,842270998598467723),(1430,1044959370579132584),(1431,1139544862318362829),(1432,8929061901822569136274),(1433,37782289463144990367801358),(1434,13577312604388730609711),(1435,8855121781696299016225),(1436,1044959372928204994),(1437,238048629882912),(1438,1441220604597854240),(1439,11806479192865622065184),(1441,1139539913106481325),(1442,139102986395829),(1443,114852565058373786924490781),(1445,1085491769574539458),(1446,1974441),(1447,1099011912359174291),(1448,842273747780214938),(1450,1058448728716075162),(1452,133606435012778),(1453,14020088505352482938909),(1454,76473524271219989225734338),(1455,8891893644063322628128),(1456,8966176069101918019757),(1457,309512818472836928721450778650),(1458,856730678146176996341057290266),(1459,133606435135689),(1460,27808651527885493341773846),(1461,68008940267284170283802682),(1462,10551785325185745502233),(1463,1080977172481187894),(1464,1445681871819456526),(1465,123615100291544634567647238),(1466,1441220604597805088),(1467,1135030265225281660),(1468,1135039055814991951),(1470,1441187618846318624),(1471,10551947467966604615705),(1472,851283146058317978),(1473,819754099772031030),(1475,96768768483463),(1476,1058449279075868826),(1477,133606435135701),(1479,119861331779730),(1481,8633913992245169733770),(1482,127558516859049),(1483,1094478076094881962),(1484,8670987648019868237962),(1485,1094478076094660755),(1486,7121294492848293650486),(1487,8596975459854200217740),(1488,139102986313901),(1489,4612095886679368613917),(1490,133605830910133),(1491,96768768688297),(1492,103366643761299),(1493,7121262966551658831926),(1494,106114416058422),(1495,10551947455322220896270),(1496,309517351981630540618521722909),(1497,139104395583661),(1498,19647258443765338347929626),(1499,58639839069350577686372486),(1500,8966135548799832473746),(1501,131956429406352),(1503,1017922379652120710),(1504,8043645190835213647905),(1505,11806208973588706598929),(1506,8855301930078433828897),(1507,15167774855),(1508,16175087782),(1509,123709823385753),(1511,878307482668359705),(1512,129207784546474),(1513,133606837780661),(1515,927828394320977935),(1516,34154552692529633180172302),(1517,8264843975289668640829),(1518,716156463526002742),(1519,1080987069696950302),(1520,123159127662678),(1521,7600896314770914394139),(1522,15033172023),(1523,12987070831177165439005),(1524,1099011915513610422),(1525,1080977170870575134),(1526,1085496717980573866),(1527,8855491084563197567006),(1528,14631223386),(1529,131955220553814),(1530,16912924796),(1531,896306371543924372040243961903),(1532,7600923336362504347663),(1533,109412398870107956041179215),(1535,837768498281513018),(1536,1026926829725147308),(1537,1008911880251736097),(1538,131956764950625),(1540,7158183480145401471146),(1541,7158183480145401471149),(1542,8634085116382599127127),(1543,810742502202261534),(1544,711647913545687070),(1545,864790096045736000),(1546,58035339234529919429312576),(1547,1008911877231083537),(1549,824256600088977543),(1550,7084337941660231131200),(1551,132502963724459),(1552,102816283992218),(1553,1085468127255470222),(1554,124258639724678),(1555,133606434980006),(1556,133606435258534),(1557,12550840490),(1558,11745444009),(1559,76473487157030168680571050),(1560,121510666330258),(1561,73450656103665879947215002),(1562,6862977020473640075402),(1563,1139539913509036205),(1565,601709588411321238805166506118),(1566,8264857502583775559738),(1567,1080983771161567322),(1568,73449401725068868234485894),(1569,788217355763310608),(1570,6494042136800023158926),(1571,8560109002096946831414),(1572,927825093706129432),(1573,1022419930287661190),(1574,932345739925078155),(1576,139104530301116),(1577,9335151511563211866284),(1578,626471413208682846405227020459),(1579,1630427866926506026),(1580,7195099482442733838508),(1581,6899802946929194852494),(1582,1008889884716498961),(1584,1032515441575152628765896966170),(1585,7342856270845887489854323978526750),(1586,1135028616763613340),(1587,1080994218401956011),(1588,8412557569709195894923),(1589,121510196109458),(1590,123709286932626),(1591,124256626532487),(1592,96768768532615),(1594,1085496717980590253),(1595,130303873360038),(1596,10604453918),(1597,96721223748140282277273632),(1598,70729023428980979902259366),(1599,128655344132265),(1600,65289410570967669760229521),(1601,139104060137653),(1602,11342692382),(1603,132506721837225),(1604,133053122068510),(1605,12147998750),(1606,34155069282428490340286481),(1607,8264961087019841667105),(1608,16980345013),(1609,8634058098081557733406),(1610,12765628834750780792858),(1611,1139544860908757149),(1612,8117274542246028476477),(1613,1099011915513610421),(1614,1080947479962837016),(1615,96768768655499),(1616,8043708269824413597895),(1617,124258304319667),(1618,106114416099358),(1619,129203220398110),(1620,8375632554165831827623),(1621,15369765016),(1622,7121262966551994310710),(1623,2973983),(1624,132506721837201),(1625,123159866613912),(1626,6493952051611993989256),(1627,1094478076094898315),(1628,927827294809759772),(1629,8744810635517526139046),(1630,4929100957977402469016370397888576),(1631,129207985979598),(1632,824254950485975175),(1634,1094475325906346131),(1635,601696894284332867983982583872),(1636,13356005721448725102634),(1637,7084252339176946802713),(1638,6494042138999046414478),(1639,9335147008512400982216),(1640,15033327712),(1641,12765628834200420999194),(1642,13355924648408021327914),(1643,139104395591853),(1644,8043492070650799120522),(1645,68915893012529460567990440),(1646,73450656274819710700585128),(1647,8966144560396731031724),(1649,124806650757288),(1651,8412557571359201657000),(1652,711647911733485583),(1653,68915671624569631903293594),(1654,10551893412126692392977),(1655,1008893183251431441),(1656,1094503915624816815),(1658,842270998598623371),(1659,1103487474037227672),(1660,279800745929950883774311161881),(1661,1657454962584387632),(1663,9298240006267967250602),(1666,10604142622),(1667,133601266843678),(1668,86869069873182),(1669,1022419931495760042),(1671,15235211436),(1673,132506319241390),(1677,810742502202212376),(1678,10551929462364255281166),(1680,846779546028318867),(1682,981870484633411611),(1685,8265123242997524987979),(1688,100065758928919),(1689,711654509138894875),(1691,837756402310529047),(1692,1008885483583037465),(1695,12322780866295170981919),(1697,869298093987979409),(1698,11806425149670160719904),(1702,1982519),(1703,1876184),(1705,8302030247994227081244),(1706,869298093920878737),(1707,869290945887281238),(1708,1099011913835569335),(1713,6936696433977169379421),(1716,5903674260600472584327),(1719,810745251450986582),(1720,123315045737123898500644930),(1725,711616025426518031),(1728,120404107337814),(1729,15772442679),(1730,124258639724687),(1734,86444025660926280027340826),(1737,133606434791593),(1738,11812077654),(1740,1085466478122491990),(1741,238048629981216),(1742,13892272214),(1744,131947905597519),(1751,79172421206095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193c45c8ca31309 0x13e42d082290006 0x88411386610692 0x8a4303883c8693) (w 0x234227cc3d30cf6 0x13e627c88b90c9e 0x33b22b0c08d0345 0x32a303c7ab01fe)) (q (w 0x178447940cb8792 0x27ac30081a48d5b 0xf340a288a08c03 0xfc0634145878a) (w 0x15c419246b98132 0xbf41d686b912e6 0x177413281e6864b 0x23bc45c8c09064a))) (q (q (w 0xc960d982fd0c42 0x23ac35cc57f1001 0x1c1e0e981b90d9b 0x228419287258fc2) (w 0x336a192c1b31aaa 0xa144fc47358706 0x96c06482c90906 0xf341ea86b1008a)) (q (w 0x1cd445087070fc2 0x6cc47783250556 0xc9617e86210c3e 0xc9402a8373009d) (w 0x7640df86cc864b 0x2bec4f88cda86e7 0x6cc47783731142 0xc9619287c105fa)))) (q (q (q (w 0x13c57d875b06e1 0xac417e832500aa 0xdd402743258366 0x1b3230fc05506e3) (w 0xe0c3e081cd036a 0x15541e486b10fc2 0x6cc185897f15f6 0xdcc45045558c3e)) (q (w 0x15fc03543738aaa 0x3240c080f88d9b 0x15c42af803f0bee 0x1ac44fd834d068e) (w 0x1ac099862104ca 0xc940d988ef1172 0x1c941b987c10c3e 0x22821b9c5551142))) (q (q (w 0x1c1e2aa85f78e0e 0x11403088490d61 0x18603680c9018a 0xb40cb85930269) (w 0x27ea05dc03f0176 0x1c9603980f90302 0xf3401f80bb0182 0x1c940c640bb81da)) (q (w 0x1f0407680bb0ae2 0x22e42bf8801037e 0x155445081b311de 0x187c1b9813f079a) (w 0x1f0436688008177 0x2ec47581d9038e 0x2ee2aa88a1064a 0x2ee05d87070fc1))))) (q (q (q (q (w 0xdc44bf837f0211 0xdc62fb83258366 0x2edc0c680b90269 0x2e41e682ca8173) (w 0xc9402a81b31172 0x144a05cc3710fc2 0x2c2165c5930772 0x25cc075897d0172)) (q (w 0x1f840d981bf0f82 0x154450880106e2 0x15ac1dc40b9864a 0x159c6b7818286e7) (w 0x22e40c6818f079a 0x2edc09a418391de 0x3e42b3818b008e 0x23bc16580550306))) (q (q (w 0x25cc07583731172 0x15fc40081bf0f82 0xdc43f083251142 0x22e407c418f8366) (w 0xee6075837311de 0x62c02381dd0269 0xb2c02a83b90ace 0x6fc3e0897301d6)) (q (w 0x23bc0d983710fc2 0x22842bf88011172 0x2e40c7825f064a 0x25cc075897d0596) (w 0x1540d988ef1172 0x15f405d83710fc2 0x15fc40081bf0f82 0x18205cc3251142)))) (q (q (q (w 0x2ec0d981831466 0x113c03681bf0f82 0x200402a83710fc2 0x60e19288a10afe) (w 0x1ac403082f51465 0x2e4227818301da 0x1f8402a80bb0366 0x20040df87c106e2)) (q (w 0x18619288a10afe 0x20040df8bcb0f81 0x6cc19288a10afe 0xe9c14d8a328173) (w 0x32404c80b90312 0x15405d81b30182 0x1f04030803f0012 0x22842bf8801037e))) (q (q (w 0x61c07c40b9864a 0x23bc45c80b900e6 0x6fc3e083710fc2 0xc94450857f1002) (w 0x1ac412e80c68173 0xb2c09a89fb005a 0x18401f80b912fa 0x15fc40081bf0f82)) (q (w 0x1540d988ef1172 0xdc43f083251142 0x2641e88a3280c3 0x1cc06080c9032e) (w 0x6cc47788b901f2 0x6fc3e0803f0176 0x15c445081571002 0x1541b887e100c2)))))) (q (q (q (q (q (w 0xb406040b9864a 0x2e46a98181026a 0x6fc3e0803f0366 0x15c445081571002) (w 0x1541b887e100c2 0x5fc5e540b9864a 0x20040df87c10172 0x1540d9806102ae)) (q (w 0xdc43f083251142 0x2edc1e6825280c3 0x6c4087811312e6 0x20043668157013a) (w 0x23ac0ec81c70f82 0x22841b887e100c2 0x23bc45c832500aa 0x355c03540558366))) (q (q (w 0x74450488a10fc2 0x1543cc88eb03b6 0x2e61c187c080c3 0x6f43f08a411001) (w 0xdfc3e086e30392 0x1543cc88ef070e 0xffc12e8375009e 0x72405c40bb8366)) (q (w 0x5141e387e10d62 0xdd402780bb0792 0x1ae205cc0550f32 0x18405c88a10386) (w 0x17fa02ac0550f32 0x34844b9406187a2 0x194c43c40b98126 0xd7c4db40bb91e2)))) (q (q (q (w 0x1e6467482dd076a 0x4e41a686b10916 0x200447980550756 0x20d4072821e81f3) (w 0x23dc1e98c50828b 0xcec0bfc5eb0bda 0x296c32f86b10b7a 0x234077418180aa)) (q (w 0x3e40d6813e81df 0x353430985c10c42 0x88c113830e81f3 0x28cc14d86d8827f) (w 0x332405d4183809e 0xe9c628827f17ea 0x1a220c3c3d10786 0x16e4219895504c6))) (q (q (w 0x62619386b10b92 0x2fd457c826b0531 0x13c1d583d500c2 0x8bc0c4406180aa) (w 0xe9413482b9030e 0x23cc0c18061074e 0x1f843a2820d01f2 0x6745bf81370296)) (q (w 0x24ec3bf87790e7a 0x1bd403c8087125a 0x27543cc86ed0dde 0x2d45f889e907f2) (w 0x23ac03585810f82 0x66407788d70afa 0x15445b88b91052 0x13c4378d4d0ca2))))) (q (q (q (q (w 0x794077c2b107da 0x2d341c540f991d6 0x1ac07c88f30307 0x35341d283270afe) (w 0xac41f6804f10de 0x60a07cc0ef1002 0x235c25288f3069a 0xfb4475806b0b0a)) (q (w 0x15fc07788010562 0x1ae20c3c0ef1002 0x20d40c1418981de 0x1bb44bc8529096e) (w 0x235c25283f911e6 0x23ac2a2806b0b0a 0x5a43f08bf10312 0x61c07c813702ae))) (q (q (w 0x13c15880ef1002 0xfb44378d4d00aa 0x3e659d873081df 0x14ac478844b19e1) (w 0x2e943584183992a 0x61e2cf8d9312ca 0x20d40c4cd9914e5 0x235c2288527096e)) (q (w 0x4dc0c388f0831f 0x15407c8183031e 0x16943f0418391ae 0x14f42a1854511ee) (w 0x61c0c18da0830f 0x160c2c28bf111ae 0x353402780ef034a 0x10cc108418390de)))) (q (q (q (w 0xe9c5cd863b0506 0x12542d3418f9866 0x694477823b0c76 0x2b4a0d6c04f01de) (w 0x1ac413b8d21056a 0x14a425b8835035a 0x3bc0d2818f026e 0x22e4477886f1a9a)) (q (w 0x3e602a80f9009e 0x14a40ce8105097d 0x1f8425784ab027a 0x25e43bc873d00c2) (w 0x1bb437786f5125a 0x3e41d583f712ea 0x15447685210b0e 0x60c400886f0ca2))) (q (q (w 0x18647582d711d6 0x16442808bd30311 0x184479836100aa 0x6944378d4d00aa) (w 0x1e62030c8eb01de 0x200402a8ad11962 0x2d3422e40f98b82 0xf3461941058262)) (q (w 0x18844778d9905ee 0x3e409b810513fe 0x17041fc86ed125a 0x14f40c183ed00aa) (w 0x61c474858111ae 0x3bc0d288eb00c2 0x36844378d4d009e 0x61c474858111ae))))))) (q (q (q (q (q (q (w 0x353402788eb00c2 0x320c358406190de 0x17ac2f6817f11ee 0x2cec3b1861701f3) (w 0x1542de85c91386 0x151c33241059a9a 0x26fc380863917ea 0x2e9459c87450302)) (q (w 0x128424d859b041a 0x22e447680f90baa 0x235c2288651116e 0x4142bd8bf10afa) (w 0x18447780670176 0x21bc07781a51a9a 0x5fe3be8757009e 0xd340c0cb4f171d))) (q (q (w 0x366441a864317a6 0xcdc24641838c42 0x88c11d863b084e 0x235c228871b02fe) (w 0x60c4798bf10afa 0x23bc03380bb020a 0x1842bd857f1002 0x21bc6a680ef034a)) (q (w 0x1541fc86f7009e 0xf1c1768c0880c3 0xc421a40ef84ee 0x22e40778108820b) (w 0x150c54b8af882ff 0x1841c288a08307 0x6262f08da0830f 0x160446b857b11d6)))) (q (q (q (w 0x2fd46578bfa835b 0x2d44fb88f30d1e 0x161c28d85930bc2 0x21bc6a68055090e) (w 0x1e620e4cbf10332 0x1aa43f084b303de 0x1ac2f080b511e6 0x72446b857d11d6)) (q (w 0x6640d28b2d0b36 0x6b45f88501078e 0xdfc0bf81870d62 0x6b602780611142) (w 0x23cc51180f90bad 0x1b8c0ce8ae70d56 0xe8c09b82690542 0x2cb42cd862b1842))) (q (q (w 0x6b432f8387016a 0x6640c386b1078e 0xdfc0bf88ef00aa 0x21bc6a680611142) (w 0xbfc0844187809e 0x23ac46b84a70f32 0x2004027857f0b0a 0x184450837f030e)) (q (w 0xf141e386b08213 0x6b61bf817e830f 0x1546d782ff1b19 0x9a404782ba8393) (w 0x3e40e48137074e 0x6b41bf86b1034a 0x2794674408f830e 0x20043e0895d16fe))))) (q (q (q (q (w 0x23ac5f8858500d6 0x23c46b857d0b02 0x6b40d2837f0d62 0x1d7436886b30efe) (w 0x270c07c86170ec6 0x353408485bd0b92 0x184450804f10de 0x9fc2228424811f)) (q (w 0x22e459686b10b8e 0x22845d2817f11de 0x2fa4320804f00c2 0x353404788f10b3e) (w 0x184450838510de 0xe144d888a080c3 0x23e03081a505a6 0x1d5c40080b515b9))) (q (q (w 0x17b43cc85d7013a 0x2fd44f888f305d6 0xc452a89bf0712 0x9a41678079092a) (w 0x18ec45080bb0b36 0x364c5868ba71952 0x8842e4808f02fe 0x21bc6a680550446)) (q (w 0x23e03082d3009e 0x87a084ccf70cbd 0xc9c1a68b4f1356 0x260446b417f8c86) (w 0x2ec5f8809f0a92 0x26d45fa813702d6 0x25cc4aa87e1076e 0xeac1e882ab07a6)))) (q (q (q (w 0x9dc2ba80b90126 0x1e645c3817f0d62 0x18416988b905d6 0x353404781ad1142) (w 0x177205cc04f10de 0x2e4479417f8272 0x2e603082d314e6 0x6b63a6827f1751)) (q (w 0x9f40378cb51499 0x2fd20e4c26712e6 0x185425587790686 0xe9c355850f12c2) (w 0x5bc2a28b7f0d52 0x7240038d8117e2 0x22dc4768659035a 0x61c4378d4d0ca2))) (q (q (w 0x7bc3f08801011e 0xb4c1c380b50f82 0x25fc0fd88eb05fe 0x22841708799009e) (w 0x2e40d2806105be 0x1aa46ce88d6830f 0x1acc5b641ad894a 0x1b9c610877d026e)) (q (w 0x197c5fa86390c56 0x360c05d80f9137e 0x1f040478187165a 0x7ec47581ad0a02) (w 0x1f841c380b512fe 0x228417f880103de 0x184170879905be 0x21bc6a680b9034a)))))) (q (q (q (q (q (w 0xb4c3588d95009e 0x157a030c08f00c2 0x360c1938227069a 0x353405c8061174a) (w 0x2dc2027c86f009e 0x18616f8947011a 0x23e2c2857f17c1 0x2e606b857f1af5)) (q (w 0xa6c1538c510999 0x61e12285d081f3 0xc9c6198c6b0c69 0x131a0d6cb4f0446) (w 0x72626e853501ca 0xaf415f8ae31285 0xffc12e86e283cb 0x1f5c0e687b483f7))) (q (q (w 0xa541a08a04843f 0x840938251003a 0x860d0812907f2 0x2e62128c0b513a9) (w 0x6e43b8425f8b3e 0x30b4151854c84d7 0x90c14ac34d0592 0x17c54a42998506)) (q (w 0xa6400388cd05a2 0x272a14cc2430506 0x9dc2bb85a1178e 0x1cfc19083790a9a) (w 0xad612182990652 0x4dc300892f15a1 0x2e243d28b37101a 0x1d6427380a5052a)))) (q (q (q (w 0x9dc2e888e3056a 0x22b41bd83790a9a 0xca4190873f06ea 0xdac14c8243119a) (w 0x841fa42998486 0xb4404983148043 0x153215ac283193e 0xe8a15cc36f06f2)) (q (w 0xd9415c8277052a 0x225214ac29906ce 0x229214cc901029a 0xbdc5d342b993ae) (w 0x117c14385e8857b 0xb2e2708194857f 0x1d6216bc1e91901 0xb7614282cd04aa))) (q (q (w 0x142192c0e30dfd 0x17423a405182fa 0x17f45a182af0bce 0x15f4035433b84fe) (w 0xd7e3718ae68683 0x13e20fac1f50191 0xae21b0cb430262 0x18cc3e28805037e)) (q (w 0x2684576816e86cf 0xa1b8cb4308fa 0x14243c043838c9e 0x20445f78616876b) (w 0xa7c14643b9901a 0x15a408143d58186 0x24345638b348207 0x299c486445d914a))))) (q (q (q (q (w 0x16840038c248937 0x12fe0ec8c488943 0x133638584a513b1 0x139e49382df1161) (w 0x13e634789c11a7d 0x302287cbdb1149 0x1dbc634806f03fe 0x15f403582670b92)) (q (w 0xb7c1c74513800e 0xe3e3e687cb0fa2 0x32ac1ba83210a25 0x2eba289c57d00d6) (w 0x297c23888e919d2 0x14d6376892d0706 0x184413283f918d2 0x7141ba81a5000a))) (q (q (w 0x15f40358cab0b02 0x151c04a85128a8f 0x16da289c3210656 0xa8c15383a70e22) (w 0x1bc062454784fa 0x184429a83f88aab 0x14d62be8c030b02 0x151c29a80950aa9)) (q (w 0x31a40d281ff000a 0xdd41bc83630ede 0xcac0358cab0a26 0x313204ac57d0642) (w 0xb4204ac0950506 0x7fe14180a306c6 0xc84289c5e10edd 0x7fc0358cab06f2)))) (q (q (q (w 0x144a04ac57d012a 0x7fe19083790c36 0xad2289c2430d79 0xebc112837506c6) (w 0xad61b282830a26 0x343c3b785ad0b6d 0xebe1b1832106f2 0xee640682df0771)) (q (w 0x144e548895f135d 0x9f40b683c308c1 0xcdc266819e84fb 0x2e45d743c397be) (w 0xf0c2388a5f11d2 0x24b413e838311ae 0x69425085130dda 0xd8c1bd83751522))) (q (q (w 0xad41d78229089e 0xc84195809503fe 0xe0c04786ac812b 0x812047c32b012a) (w 0xdec65540b98642 0x7fc04780b883ff 0x1da2047c0950afe 0x25627486310a5e)) (q (w 0x2e624d84a51641 0x3c0ae806d09d5 0x4f43418ae4840b 0x2fba13ec979125a) (w 0x1de4335827d0862 0x15241c186ed0dde 0xebe330895e856b 0x5141bc8abd06bd)))))))) (q (q (q (q (q (q (q (w 0x1bec0bd8cb70d36 0x1f9c1d583b30fb2 0x282c1fb435f89ae 0xd7e1d785c106be) (w 0xcac37d834d076d 0x24b453185cd026e 0x1f4c07f835f0dda 0x2a443eb87ab0fb6)) (q (w 0x198429083830ca6 0xad4562866a86bf 0x9f43bc87f90782 0xad62a486ed0dde) (w 0x112c5408ba31101 0x26d4582859f04d2 0x3fc01e8128875f 0x2ac41bd85010f72))) (q (q (w 0xebc45585ed115a 0x18f42d487650d6e 0x13641a285eb0c72 0x19ac334829708f2) (w 0x20742a4817902ee 0xf609e88a71136 0x18e44558af71159 0x1b8c31a859f15ce)) (q (w 0x39458f8379157a 0x32dc34d816f028a 0x2204195817b0df6 0x1ddc01e83ab0776) (w 0x1fe413e869d0d46 0x29b443388a9113a 0x194c0b98549056a 0xf6290864f0706)))) (q (q (q (w 0x17ac2f68acf1159 0x13742608194828b 0x2acc3b484e10986 0x1fcc522416f8b3e) (w 0x39406d8bf9032a 0x148425b84c70c4e 0x5ce22587f91152 0x1cbc0ce84fb0a59)) (q (w 0xe64372869302ef 0x19040b98637062e 0x694440814d02de 0x9ec13f829f053a) (w 0x2ab4557872702e7 0x2c142cf82690896 0x17ac0a288ab136a 0xf43ed85210706))) (q (q (w 0x1fe4454865310ce 0x1fe41348172828b 0x22a439384570896 0x219c2cf8aaf155a) (w 0x5ce1c185210ca6 0x227c21380d30349 0x171c3f9893912ce 0x2204320814d084a)) (q (w 0xab41558b6102de 0x112c0b985e517a2 0x2ab4557872708ae 0x219c29083830b3e) (w 0x1fe444e88a90ca6 0x1d54359817681a7 0x227a0b9c5d90eae 0x193c13781778afa))))) (q (q (q (q (w 0x11440bb41798ca6 0x22ac4e5826902e6 0x12320b9c65310ce 0x227c524845109ee) (w 0x1abc4dc87170afa 0x5cc03c819f0d56 0x57c45281791096 0x5ce4558521029a)) (q (w 0x1fc460a83d102f5 0x5de454837906de 0x5641348c5702a5 0xe0c19586fb02f6) (w 0x157c1e68c1282f3 0x1acc52787b884fb 0x1bec0bc875706f6 0x5dc1bc827d07a2))) (q (q (w 0x22ac0b988810656 0x219c3fc814501a6 0x14841c186530fb6 0x67440640d3807a) (w 0x51637b86b3128e 0x3354225849711c5 0x5ec13485db1992 0x15dc01a802d0b36)) (q (w 0xcac0a98215048e 0x32dc37d81590a42 0x1c7440541738706 0x5143ab8173123e) (w 0x854123857701ea 0x1b8c0a981a515ce 0x4dc0ac8277157a 0x2d8437d8cb702f6)))) (q (q (q (w 0x884113852107a2 0x5161c1832b0452 0x5ce4cf8cf519b1 0x5cc0d2837b06bd) (w 0x19842908145076e 0xcac11380d3007a 0x2be443941458706 0x5e62f0887a82e7)) (q (w 0x14541c5427d8966 0x8841138023134a 0x17b438680ce852f 0xd0c37e85270a52) (w 0x12ac257850309de 0x1d043be8591094a 0x21d4434864f0e62 0x692067c5430ca6))) (q (q (w 0x4dc61982b5928e 0x33c37b86b3033a 0x9f43c6829710f6 0x1fd411482210706) (w 0xf43eb83d110d6 0x194c0a2887301a6 0x69416c8b3a84fb 0x19fc6198b750d0e)) (q (w 0x1d0402b81370dee 0x13ec53a897b14fe 0x9f408384f50216 0xe0c06988730a86) (w 0x1fd414982290442 0xf4443a881510d2 0xf432981450fae 0x42e57e80d680af)))))) (q (q (q (q (q (w 0x8740858071156d 0x7b4435815d02b2 0x15f4436415d80f2 0x30cc0d2808d043b) (w 0x8a4110819f02ba 0x34c41c185e107a2 0x6920aec6530fea 0x57409b8c33060a)) (q (w 0xf4411482210d66 0x194c1c185e110f6 0x114422b80ba82bb 0x123213ec3830896) (w 0x35c13e852d0336 0x13ec0ae871b0e62 0x194c2f087f509fa 0x6942ba878c82bb))) (q (q (w 0x87403c808d00fa 0x21e413e88208337 0xb4412f886d178e 0x1dac1d682450afa) (w 0x288c5ec81a504ee 0x5740cd81a10d56 0xf4402b85e110f6 0x5143fa87d710d6)) (q (w 0x34c01e85210ca6 0x2c3439340578706 0x34742464145974a 0x1d5c3aa86b30e32) (w 0x19c43c845117f6 0x21dc1c1857d10da 0x93c0c7415d8ca6 0x129439c886d0ef2)))) (q (q (q (w 0x6840cf8a75026e 0x21cc2a180cf0d66 0x21ac43b838302ba 0x6045e9415d8ca6) (w 0x2e0c18d8643106a 0x21ec2fc862105ee 0x166c2cf887902ba 0x21dc2908383028a)) (q (w 0xe04128415d8ca6 0x170431082d319be 0xe0c43b87f50a42 0x35c43941818ca6) (w 0x1d5c0678bfb031f 0x60443d82df1676 0xe0c2cd859f10f2 0x2d45ec41818ca6))) (q (q (w 0x66e32987f50712 0x1fc40cd8d1310f5 0x5740d28181174a 0x21dc3fa83830a42) (w 0x122c52e415d8ca6 0x1daa0c0c5c9190e 0x1bdc21983f70756 0x332403e875710da)) (q (w 0xb4c17a82690f1a 0x166c16782d110f2 0x51411d82dd0c76 0x1e443588770706) (w 0x516329818110f6 0x8240a581070339 0xef41df86bf0436 0x1bdc36886b307ee))))) (q (q (q (q (w 0x41c067818e820f 0x21a41c18c2910f2 0x21ec16f8875102a 0x7c4063414b8ca6) (w 0x21a408380cf10e6 0xb7c3298875102a 0x111c2408c98819f 0x25040ac80db084a)) (q (w 0x84431b84df0d0a 0x2a643f982690512 0x33c05d859f127e 0x8bc12a823f04b2) (w 0x21c16f886d0296 0x5140d28a5d011a 0x92c2e4818110f6 0x21dc1c186610a42))) (q (q (w 0x33e03c865310d6 0x41e5d2859f0e11 0x21ec1fc874f1991 0x9a442f8bd305a6) (w 0x1dac5a783a3171e 0x166c2cf8879020e 0x190c1938ba5106a 0x1e40678b830636)) (q (w 0x1fd43eb886b02ba 0x33e1c185210ca6 0x137c2d8837919b9 0x41e687832b1502) (w 0x51612b89fb03cd 0xe0c02b8107019d 0x15e069803d0a42 0x68401080530bad)))) (q (q (q (w 0x1bdc35986a10efe 0x22242c887410e6e 0x223c44188190a86 0x2dac2cc40218f6e) (w 0x8444685670c92 0x170432e88950bda 0x14e44888850b8e 0x13aa067c62b06d5)) (q (w 0xcb43c7815503d6 0xdac6468a71086a 0x19242be85970b72 0x197c28b851900ea) (w 0x17b4010888d019e 0x14c1138891110a 0x2194687837b1a6e 0x167c44985210ca6))) (q (q (w 0x1f643fb859b0706 0x14e0698057007a 0x6840d280791869 0x1d637b86b3128e) (w 0x1d43ab8bfb0c91 0x14c010846d111a 0x34dc2f088950bda 0x166c3fb80d306f6)) (q (w 0x2194687859f1126 0x14e1c180570ca6 0x8442b857d1119 0x178444a85ed131a) (w 0x1fdc069837b1a6e 0x343c2cf88930b36 0x90c0d2822f0706 0x15c329886500a6))))))) (q (q (q (q (q (q (w 0x14e24386488043 0x2ffa03ac5e11129 0x33e544836f0bc2 0x259c0d282df0721) (w 0x194c43280cf112a 0x41c5708888820f 0x21944b38053111a 0xdec3db40538ca6)) (q (w 0x1fdc432888719f2 0x22544b381a500a6 0x14e3298865019e 0x5ba083c6dd1129) (w 0xa7c14e84250c82 0x224c22b85e508b2 0x224444285eb0bda 0x125414d82d08297))) (q (q (w 0x69412185bb07d2 0x33c44a814b020e 0x17245ff85c70b7a 0x194c432836f00a6) (w 0x30d2083c3830a42 0x90c6128007178e 0x34fc22584568297 0x17b438d84fd1126)) (q (w 0x215c36e8b3b17b2 0x221c0a581a505be 0x16f42e48bff020e 0x33c44a836f00a6) (w 0x21943ec87f70042 0xf41c1865300ae 0x9dc600402181a6 0x18fc42a4053859a)))) (q (q (q (w 0xdc01a857680af 0x34e01783f0819f 0x269a083cb250ffd 0xa740a2815d99c6) (w 0xd3412b832b1496 0x1f4c18c8810828b 0x1bbc496819f1006 0xc64355416f8dda)) (q (w 0x1f6c45188b1033e 0x5be0b783f50ff2 0x84410a840f14c9 0x63e0bd81dd0303) (w 0xcac1b581450df5 0x66e17b89f0828b 0x319c3068227185d 0x8262d78abc83bb))) (q (q (w 0x247a0aec15d03cd 0x18fc318421b8daa 0x8fe13f8bec843b 0x332125c1b514f1) (w 0x77c06840cd84f2 0x93e0f8837281a3 0x108a0c7ccb7031d 0x15245d842518b56)) (q (w 0x5fe26b817e84b3 0x1db213ec6451671 0x8b426542899336 0xa4e02a8a26845b) (w 0x182207cc2a301f1 0x59c12941dd83ba 0x50e0a188f884a7 0x4ca14bc22906e1))))) (q (q (q (q (w 0x70c64642dd8452 0xc1626b8b4a85ef 0x3332050c0a104a5 0x66438f425385de) (w 0x7a60f482dc8637 0xb761e983cf19c5 0x31421a1c16d1655 0xb7421286790902)) (q (w 0xd1631f85c90b8e 0x1fda1afc2dd0cf1 0x13dc10b43718ea2 0x132210bc6ab1046) (w 0x286c1ff437387b2 0x268c501439185da 0x32fc00843998796 0x4dc6b143ad8842))) (q (q (w 0xe0a1d7c52d0a4e 0xbb462c43bd98a2 0xf0e370888c877f 0xf3e4f98aef0f89) (w 0x2e521eccb1d0edd 0xfc663a83ad0b8a 0x10865088cff0599 0x108e5cc8a0f074d)) (q (w 0x10c6408844d16c9 0x248c482826f1131 0xc42223c8e71022 0xadc33d43118182) (w 0x534443444f87a6 0x334a230c7ff11b2 0x9ec12f4479829a 0x120c23f85e28917)))) (q (q (q (w 0x10862108b9888ff 0x12865c9827905a1 0x226449184510c4d 0x12ce4738811120a) (w 0x2aa233c06308cd 0x2412260c009001e 0x1ac0e244c3945a 0x2a6c155876e8993)) (q (w 0x1322265c9b313ee 0x13260d981ef07b6 0x13364fb82ab1535 0x8e226cc2ef0be5) (w 0x4dc0a244dd85ea 0x150c47344fb81ea 0x8846548c7c89fb 0x34e4676879c8a27))) (q (q (w 0x1f641e088988a2b 0x191c64b4529939a 0x13f627e88d88a8f 0x17a2109c21305a1) (w 0x213a2aac5e30412 0xb7c0d2456989c6 0x16a65e285908b4b 0x1f9445281cf0f39)) (q (w 0x190c64d41cf83c6 0x394071896883c7 0xe761ce85908b5f 0x303a2e6ca590f9d) (w 0x32222eac2ef05ea 0x1dac0ac800f12de 0x1ff40d98d551522 0x10406345d98012)))))) (q (q (q (q (q (w 0x2a44102870f0132 0xe240d985d91aaa 0xe1460742058baa 0x13c22eec3c5078e) (w 0x13c62ee8a91190a 0x1c3a102c2230409 0x13c45c389dd0bb2 0x176627885d88bbb)) (q (w 0x175419083271911 0x343c4cc43218bba 0x297c619816102a6 0x177417785d90642) (w 0x81627882051012 0x13c41028d551521 0xc8663c82058366 0x13c604c803f126d))) (q (q (w 0x1fe43e98a9114d9 0x12e405487448bab 0x11445fd8527041a 0x1dfc2ea85591006) (w 0x1df43bb86f712f2 0x197c408863915ee 0x10dc1bd85c7137e 0x14f431288070ff6)) (q (w 0x862054c3751a0e 0x1fdc25b81370656 0xf0446286971302 0x20443e984510bda) (w 0x154c4c285671006 0x1fe429e87fd1012 0x145c054421986ea 0x266406b8d070432)))) (q (q (q (w 0x303a054c80d1002 0x2a41b785e106f2 0x2ae210cc99914be 0xa9c1de44378e52) (w 0x32544c543bd8546 0x14ac22585e711e2 0x1541fc86ed12f2 0x4dc02783751142)) (q (w 0xef430f88e9074e 0x155c29e829b05a6 0xef65d082a70546 0x12e6329837b0fad) (w 0x23ba2a9c6350705 0x34cc3ec45578c9e 0xe0c30f4559827a 0x34942ac888a8bab))) (q (q (w 0x17661c287f08ab3 0x17841de833b0691 0xe0c02786b107a6 0xcee2bd857d0baa) (w 0x2345d78a1f0fc1 0xe0c1bc804e8693 0xe5219dc33b077b 0x164c54145dd8822)) (q (w 0x15ec2b285dd130a 0xcee19d825184a2 0x11da2b2c63f14b5 0x946128833b06de) (w 0x133419dc34d06b9 0x26542eec37913ee 0x94426683e48bc7 0x9444fb834d0baa))))) (q (q (q (q (w 0x17744cc43e58baa 0x15fc128899114be 0x264428c85648bcf 0x114c2ec45f384a2) (w 0xdcc4c8857b0c7e 0x9b21b9c25107ca 0xe0a1f2c61f0afa 0x6421b9c61f06e6)) (q (w 0x27841f0867906ae 0x1e40f881a902e2 0x33b40d081a50f36 0xdd445181bf0b7e) (w 0x4dc230814d10e2 0x187c128857b0afa 0x6921abc3730afe 0x219c5fc87910352))) (q (q (w 0x19e43f883df00f2 0x18fc2a3899108a6 0xd5c33881a315be 0x187c2bd857d01fe) (w 0x9441b985d50afe 0xf7c4fb41a38bce 0x2c044fb41a984a2 0x68c0df892d0dda)) (q (w 0xdcc0d485e30bce 0x68e12889910baa 0x1ed41bc84cd06b9 0x9442a389910346) (w 0x187c32983730baa 0x21942ee83828347 0x187c12889910ca6 0x4142dc41a38346)))) (q (q (q (w 0x304064826104aa 0x1e32082c4190906 0x2f2a0d4c8670386 0xdcc0d181ed04a2) (w 0xd5e2b2835c8347 0xf640f384550745 0x79e1c689910cda 0x79c4c883570779)) (q (w 0x15ec12881a3168a 0x194c57e43578afe 0x2b5c2f9810506e7 0x2d3402780d70706) (w 0x196c1bc82630cea 0xd5c2cb82510afa 0x15ec2bf8b4503ce 0x108a082c1a304a2))) (q (q (w 0xd820f3c3a30c56 0x68c082844f0656 0x27dc0ee426384a2 0x19ec5a181310206) (w 0x68c082825107a6 0x98c2d08ca28207 0x2d0c22781030656 0x40e12881a3020a)) (q (w 0x227a082c2a50621 0xa7c0bd4107820e 0x189432641a38552 0xe9c19381fa83bb) (w 0x353c19d41fb874a 0x267a131c9f70aca 0x2c7a154c32d01ba 0x258c13543118b3e))))))))) (q (q (q (q (q (q (q (q (w 0x15bc183433b8762 0x1f140e987b8860f 0x72c3f243578f56 0x8d621d823486c3) (w 0x2e5a131c4cd04c5 0x6a43fa43bd878a 0x2e2c5b384248353 0x8e611c895487b3)) (q (w 0x1b407883530325 0x15f460b40f1801e 0x14942e088ad06a7 0xf861ba879106ea) (w 0x1aa45c981770fb5 0x229445181a50a12 0x3fc2be8581000a 0xf8404d84730f72))) (q (q (w 0x10cc61385850ff2 0x207c45089af048e 0x16141b3417786ea 0x53429643e186ea) (w 0x40605381008847 0x1f2a21dc4db0269 0x113e478880b0ce2 0x133a1eacabf07a9)) (q (w 0x16143a444558b42 0x15dc22a446186ea 0x2afc60f4455848e 0x308466c83d10746) (w 0xd941b7800b0b4e 0x1c22a802d0066 0x7fc1bc85810b0a 0x9dc18a40338afa)))) (q (q (q (w 0x29c12085d1059e 0xf440cb431586ea 0x131c0e484e119b2 0xcac0d185771842) (w 0x19642d08d0f1ab2 0x80c1238525099e 0xde4019831500d6 0x1604003800906ea)) (q (w 0xa4a019c57d0b0a 0x33ac49681370706 0x9fc1fc85350dda 0xde42e08d0f1462) (w 0x149461384cf0b5a 0x5dc1ba82470866 0x11842c280070012 0x15f40198101034a))) (q (q (w 0xf82080c4730067 0x9fc1ea41978afa 0x308466c83d10746 0x1c1b5811b004e) (w 0x1c140a387d48527 0x150c57c844b0a56 0x1f0447b84970956 0x22dc41488e911d6)) (q (w 0xe0c4bc873d11da 0x251c37686f514be 0xcac2d082970c0a 0x343c2be82930b0a) (w 0x149426785c70b82 0x340cb82470866 0x1c00481770036 0x404019809b0b02))))) (q (q (q (q (w 0x343c267401b834a 0xcc04d801b0aea 0x30d40ff800a8037 0x29c12080070036) (w 0x29c12082cf04ba 0x19c43e6403386de 0x1492053c80d0532 0x1b4c15941018b82)) (q (w 0x1cec34980010a7a 0x24340d280a706ce 0xdd41ac803306f6 0x193c003800902ee) (w 0x10cc613891f112a 0x240430f8383048e 0x40400d82990332 0xd9c0af41478afa))) (q (q (w 0x249c2be837b121a 0x187c1ba8199028e 0x404480801b112a 0x51c2c2880c828f) (w 0xec01c41478202 0x3fc28483650252 0xe3c22e83b90c6a 0x11ec20f84cd098e)) (q (w 0x16f41ba849708ca 0x91c613801b0c3e 0x149432c85850866 0x1bc434f84cf1a1e) (w 0x5dc4a386f313c6 0xcc0d280070012 0x4042c0837b07c2 0x1d1c1388d368073)))) (q (q (q (w 0x26c15d820b0342 0x24b449d803900f2 0xb7c2c289470dda 0x1c00481770036) (w 0x6942198247184e 0x16041bd83e10066 0xe0c2be8581028e 0x298a019c01b0c3e)) (q (w 0xe63e88811089a 0x202a01dc3b3063d 0x138421d409b86e2 0x39407081448203) (w 0x51e1958a6502a6 0x22a440481b90fcd 0x65e65c87e482ef 0x2e020ffcaf10bc9))) (q (q (w 0x82e5db80a10506 0x9064fe8ce31791 0x1ea210dc77f0435 0x2cf41fc892705d6) (w 0x1d0c13a881e8527 0x260c39f87030dd6 0x8540528b9284eb 0xa661918152852f)) (q (w 0x1052159c73507fd 0xbae14281ff19fe 0x1a9a18ac57b00d5 0x124c2f442e185c2) (w 0x1a2c3824365859a 0xe3e03e8b3286e3 0x304a1dcc2a31a15 0xdd415e82f11856)))))) (q (q (q (q (q (w 0xe8a15ec2430592 0xee612182c90772 0x22a412e812b19cd 0x2274109889f0592) (w 0xaf445682430652 0x207a095c375050a 0xee406e8cc1141e 0xa14095899f16aa)) (q (w 0xdb4236412b86ea 0x267c1ba82331826 0x18c61682430592 0x272c60e881f1396) (w 0x12ec313406386ea 0x6f42c080031146 0x112c3c880ab136a 0x1e411982ef054e))) (q (q (w 0x1ee452187f9001e 0x18c08c81111142 0x90c4e582c9185a 0x267c1ba812b1102) (w 0x3844dd89ae80c7 0x267c0318287103e 0x309c4d7406386ea 0xdd44cf8063006a)) (q (w 0xdd44d740358486 0x31bc1328cbc80c7 0x38612183750592 0x1b8c60982a71369) (w 0x167c19180e104c2 0x90c1ba88a91852 0xdd44258063006a 0x3861ba8352806b)))) (q (q (q (w 0xdbc1bc85e10481 0x22a407088ad0257 0xdd466340e186ea 0xdd4454812a8427) (w 0x1e44070889f146e 0xbd452140e186ea 0x3841ba884b05de 0x6cc0c68a908257)) (q (w 0x175c3ab86b30342 0x314445688b10bda 0x82414e829f15ce 0x9a4455836f1a1e) (w 0xaa410987f900f2 0x35408880f5006a 0xcb4612859b133e 0xb2464f8063103e))) (q (q (w 0x2e1c12182cf013e 0xdd442580e10256 0x4583403586f2 0x18e2f5835a8003) (w 0x1884063802904cd 0x2740d982fd14d2 0xa63e289db1646 0x1f3206acc270005)) (q (w 0x161401480e1897e 0x17ba014c7c513b6 0x1f144ed87c10236 0x84e32987c08257) (w 0xb7c2ed82c50ead 0x1f2c3e6845104e2 0x16ec61385c10b36 0x84c3da8b310b72))))) (q (q (q (q (w 0x1ecc2c287bf1782 0x55c1e180090052 0x25c0d9812b0362 0x160c1f683571646) (w 0x1f42109c7c513b6 0x97c02b87cb0076 0xb4c181829b0546 0xdac1bc85cd126e)) (q (w 0xe0c32786530f6a 0x160c2c287bb0f5e 0xac0d989db0f82 0x1c01487b30426) (w 0x4ac0d881570786 0xd5c59180970366 0xae3e289db07da 0x1f0401582470bdd))) (q (q (w 0x204c2f080e08057 0x1f242cf84d5155e 0x194c3da83830b0a 0x1f144ed87c10056) (w 0x25e2a18b628077 0xeac50c80630ced 0x114464a878b0e5a 0x151c409406384e2)) (q (w 0xde4031853d099a 0x9c404b87d10c7e 0x1ecc1ab87c90786 0x194c3da83830052) (w 0xec3e584510f82 0x160c5e085850f7e 0x18e1f687c513b6 0xde43148c691875)))) (q (q (q (w 0x1ed401d806302ae 0x1ef43e483830ca6 0xac01487c106ae 0xee1f687c513b6) (w 0xcac1bc8c211025 0x1f043e485ef0c52 0x1f041ab8383026e 0xec1f687c513b6)) (q (w 0x14fc2a0882a80c7 0x1cdc2e085a8812f 0x24e4244852712f2 0x1ecc3df87610f96) (w 0x83404b81af084e 0x10ac041867f0e8a 0x1f1c3dd87af0852 0x5440a787bf0f82))) (q (q (w 0xc2440940838c4a 0x1ed455d85e114e6 0x12dc25f87cd0ca6 0x276c2c287c10f92) (w 0x12340f984fe812f 0x1cb439587170e46 0xda408f40e18a4e 0x3c04881530362)) (q (w 0x1f2c0f0859f1546 0x2463df844b08a2 0x20c04b858d01c1 0x25b404887bf0f82) (w 0x16141f68bc1026e 0x163c0d989db0b06 0x2c8c01d80630786 0xfb43e2802b0052))))))) (q (q (q (q (q (q (w 0xae1c28d1a8053 0x6cc1c2892b07fd 0x7bc1bf8d1a8077 0x3bc6004063870a) (w 0x21b2041c3cb1346 0x28aa048c78d00fa 0x20a04bc1c90c5a 0x20e1ba804f133a)) (q (w 0xe641de864718a9 0x20c17d82f305da 0xdd402783830796 0x3861ba84768107) (w 0x200c48082e10f35 0x4ae31f8960823f 0xf2c1ba80f907fd 0x5460d38a4c81f3))) (q (q (w 0x1a6c192804d0185 0x314415683fd162a 0x27dc0a8817d03fa 0x3e40818a4d0442) (w 0x3841c3812b0746 0x3f416d404d8796 0xd1432f85010b22 0x268c026855b0b02)) (q (w 0x20c0d28ad70a7a 0x25c10e863f02a2 0x6cc526862313ee 0xe1c09583a301f2) (w 0x174c1ba83cb01c2 0x1361ba804f0206 0xdd431f81f918a5 0x136311804d0796)))) (q (q (q (w 0x194c560408381c2 0x16c40864097809e 0x3e631b800281c3 0x16da02bc0570005) (w 0x25a400140fd8d8a 0x4ae52b8002821b 0x5460d980a91795 0x5440dc84b900a9)) (q (w 0x9020a8cc031522 0xe240bec5e117a6 0x300c54881770a36 0x5441bd899482ef) (w 0x22c20a8ca9102ee 0x15ec08188a3007a 0xbd460941779142 0x160028034834f))) (q (q (w 0x5440bb81af932a 0xf446b41778fb6 0x7ce47388d90fbe 0x23cc0d28c230f31) (w 0x260403c808d00fa 0x152402788f1135a 0x7f609e803d0782 0x272c167836f0dc5)) (q (w 0x2340d283790486 0x85c5d7420d80f2 0x2fd426188f7041a 0x15ec09e81fd123a) (w 0x13ec0d041fd8206 0x1bb4496819f14a2 0x2fc4482820d14da 0x7cc0bb81fd11fa))))) (q (q (q (q (w 0x5442be857b0206 0x189c27b882283fb 0x11443eb85a3041a 0x1fbc3f486530042) (w 0x7f43f387e10fc6 0x15ec2be815103e6 0xf440841fd8206 0x84e3e988011006)) (q (w 0x40c2bd815103fa 0x15ec0a8821283fb 0x8340cf42138206 0x32fc0a881f315b2) (w 0x40c0bb85290afa 0x7f42cf81470ab2 0x10820f9c2130af6 0x17143f841fd84f6))) (q (q (w 0x84e2cf8ba5047e 0x2fd45f8803d0fad 0x40c0f9804f0ca6 0x9f201ec1510af6) (w 0x264413184cb0b92 0xe2a0f9c63f012a 0x19dc1538c0b00d6 0x1342088ce305ba)) (q (w 0x69c3a4404d8206 0x277411c41a7870e 0xe1c3a48c13113a 0xae20d3c327034e) (w 0x66419381a70056 0xae41ed83ce8057 0x3ba0d3c1990366 0x85e11482b3077e)))) (q (q (q (w 0x7dc17784f112a9 0x85c3a48681113a 0x16240d9802b034e 0x7040e38199064e) (w 0xf3c1e4803a8057 0x71c015806b0572 0xae19385890332 0x1ac19585ef00a9)) (q (w 0x24f402a403b8b12 0xf240fd41a78656 0x32ac0d981a702ae 0xec0e6858900d6) (w 0xee195802b1332 0x6ba0d3c0290f71 0xec0fbc1a703b2 0x204a01dc58900d6))) (q (q (w 0x207c3c884dd0aea 0x28436081d903ae 0x7ee2c48367034e 0x192c1c8838513f9) (w 0x81610281c4842f 0x310c05281d70625 0x7ec10b82050142 0x2962c481b31956)) (q (w 0x25520fdc3870d81 0x227405081571ad2 0x76c0fd88a9039e 0x2941c385890166) (w 0x6cc193832f0056 0xbbc17e891483f7 0xb3450e85cb039e 0x44c0d8839f02ae)))))) (q (q (q (q (q (w 0x30120e7c1b30b12 0x25540508283161e 0x16141958327133a 0x1e840508018840b) (w 0x7ec36081cf040a 0x2941c380550b0a 0xc9c01d832f0056 0x6419087488033)) (q (w 0xac01d80a5070e 0x662c4832f064e 0x1d2419081c7035d 0x27c45dd402b8b12) (w 0x30840ae82c3013a 0x6cc1748a5718b6 0x9142d3403b8b0a 0xec0a986c1042a))) (q (q (w 0x162401585830142 0xe1c1c080191352 0x27cc06581c48057 0xbe4029403b8b12) (w 0xec5658a0d013a 0xf344f8815c8077 0x265c1d283a905fa 0x12940ab809d0aea)) (q (w 0x75c44f87db0f22 0x69c2c281d9039a 0x1624015803b06ce 0x7da015c0191352) (w 0x204a01dc58900d6 0x157c1e28053870a 0x26a45658a0d05fe 0x157a050c58900d6)))) (q (q (q (w 0x2844f983c90992 0x64015806b0076 0x70465240198b12 0x27cc0e284c900c6) (w 0x27145dd402b8b12 0xdfc1c2881303de 0xac2c281b31956 0x219201dc58900d6)) (q (w 0x2fd404b87d704b2 0x28bc32980bb17e2 0xac2c285830076 0x640d2805506ea) (w 0x1ac0fb858900d6 0x16240fb403b8b12 0xdfc1ed805280c7 0xac2c48cab0366))) (q (q (w 0xac329821e8057 0xec02a806306ea 0x14e17e8a728057 0x21b4031c4a510f6) (w 0x194c647878d0b0a 0xe1c0d781db00aa 0xdec2c4803b0056 0x27c2c3402b8056)) (q (w 0xbbc116403b80d6 0x29c45640a185ea 0xf441e3803c814b 0x9fc0f380cb8afe) (w 0xbda0e2c57b0afa 0x247c45581cf81fe 0x79e40587cb0f46 0x2ba20fbc57d15e9))))) (q (q (q (q (w 0x1e920fdc2a50546 0x6fc3c04205871e 0x70c3d642178f0a 0x13a0eac21703aa) (w 0xe5a10bc61f028e 0x26d4001421d8766 0x78e2cf81e2843f 0xa116c6430005)) (q (w 0x18d400142338c62 0x8fe2cf80028473 0x1682122c9550005 0x18ac00142598c4a) (w 0x99e31f800284bf 0xa13ec4c50005 0x190400142878656 0xaa619780028537))) (q (q (w 0xa159c32d0005 0x15dc00142b994ca 0xb0e55d8002857b 0xa162c9a50005) (w 0x13a400142db9272 0xbb626f800285c3 0xa179cb050005 0x139400142f78ed2)) (q (w 0xbfe3128b3085f7 0xa190cbe90005 0x2a3c00143239592 0x5ee0bd8002864b) (w 0xa193cc510005 0x20d400143299ab2 0xcb65dc80028657 0xa197cb5d0005)))) (q (q (q (w 0x27dc001434596c2 0xd5e557800286a7 0xa0a9c1530005 0x7e4001436998c2) (w 0xdae5ac800283f3 0xa1c1cd930005 0x1894238438f8ae6 0xe5e22b80028723)) (q (w 0xa1ccc8130005 0x93400143a59616 0xea658f8002849b 0xa1dfc76b0005) (w 0x310400143c5996e 0xf266198002878f 0xa1e5c54b0005 0x1fc400143e19496))) (q (q (w 0xe561ca800287fb 0xa20accdd0005 0x26fc001442195ae 0x10a66678002884f) (w 0xa215cba50005 0x1114001406780ce 0x6b60d680028867 0xa21dc6fb0005)) (q (w 0xc640014095812a 0x5760ae80028633 0xa0c0c1810005 0x63c0014145828a) (w 0x5be0b78002831f 0xa069c0d30005 0x33c00144459352 0x11565458002819f)))))))) (q (q (q (q (q (q (w 0xa054c0a90005 0x16bc0014457899a 0x1186245800288bb 0xa1aec35d0005) (w 0x159400144658a8e 0x68e0d1800288db 0xa183c3070005 0xa6400143bd877a)) (q (w 0xc4618880028533 0xa1ecc3d90005 0x51c001426384c6 0x11c66628002828f) (w 0xa0f0c1e10005 0x544001417d82fa 0x5de0bb800282a3 0xa109c2130005))) (q (q (w 0x7cc001403d807a 0x136026800283e7 0xa00cc0190005 0x32c001402b8056) (w 0x7160e280028197 0xa10bc2170005 0x2f5c0f2400383c6 0x90c668847083c7)) (q (w 0x11ce257885883cb 0x20cc014c1d90051 0x2245d644779826 0x193c027408987be) (w 0xe145ce8d4288f7 0x7040ec87f510ce 0x12942c2886c8907 0xf7c57d848990f6)))) (q (q (q (w 0x1fd4433878d0fae 0x7040ec81d7039a 0x40c439448b8366 0x122e3da848b0927) (w 0x21ca24bca151759 0x125c3c681d104a2 0x74c24941d18916 0x6ee0dd849284a3)) (q (w 0x219c0dd81d10fe9 0x271c57f41d184a2 0x6cc0ed8867175a 0x1f5c2b688730916) (w 0x1b45ee44b983a2 0x27402880c10362 0x2bb4023856d00d6 0x7d2028c87710d6))) (q (q (w 0x2eb465680c180e2 0x144647886706fa 0x15b425c878d008e 0x122c0e887d715da) (w 0x1460d9886b10ee 0x2eb4656812f0181 0x323c433837d0112 0x22608180510366)) (q (w 0x30612e8265188d 0x2a9c0b882371705 0x2f72097c03f008a 0x8dc0d880a1017e) (w 0x24dc5c140bf813a 0x137464888770142 0x1ac04e80bf154e 0x1440d98089025e))))) (q (q (q (q (w 0x1fd2044c8770206 0x9440dd8867092e 0x124a044c0890fae 0x2243da87d7039a) (w 0x350c5008cac817f 0x15fc439412f87be 0x144097886703b2 0x2fe05f80890f6a)) (q (w 0x2fc3fa81c10925 0x2eb2044c0890f6a 0x21cc0eb87b5130e 0x1e3402881b30206) (w 0x76c24940518112 0x2243c6805110ce 0x2261c387b480a3 0x15fc43987d7039a))) (q (q (w 0x1f5c0da8088817f 0x1fd2044c0bf0fea 0x74c43981b90afe 0x2263eb808910ce) (w 0x2e0a05fc37d1959 0x216c11c83550e42 0xdf41ed8baa825f 0x15f4647886702e3)) (q (w 0x2240d985850682 0x2240d981708363 0x634327812e82e3 0x344036820b1862) (w 0x21dc5538817150a 0x13c2c181b310d6 0x76c3c6809d021e 0x5c44338c8f10e6)))) (q (q (q (w 0x34604480ed00d6 0x196c1a38b8f0aa5 0x34401f8113026a 0x13c2c181b301da) (w 0x76c3c6809d021e 0x5c44338c8f10e6 0xb3201fc08900d6 0xfc05082cf0b3a)) (q (w 0x274087886b10ee 0x323c43981db0f1a 0x224035817110ce 0xbd44f78816807f) (w 0xfc02284dd143a 0x323c3c6809d021e 0x1ac0b8886703b6 0xfe04481b310e6))) (q (q (w 0xdf45c189c51585 0x2240d9878d0352 0xfc2bf81b110da 0x26ac05840458712) (w 0x1d44012825f10ca 0x11440828b2d0cbe 0x21e402385c70bda 0x193c2cc821f0ace)) (q (w 0xa8c15386e30a36 0x21dc309813f061e 0x14443f81b310d6 0x13c2bd887110da) (w 0x11405f82d30712 0x6c442386550112 0x31b2012c03f0afe 0xc0c339404781ca)))))) (q (q (q (w 0x1141c4802510f6 0x941778672804b 0x2e0a012c0450712 0x11401283810266) (w 0x21ac43b803f0712 0x2e0a012c0890366 0x219c3c681ef070a 0x15fc3fa81bf037a)) (q (w 0xfe01287b50112 0x75c3c68cad0905 0xfc43981d910ce 0xfe04480250f6a) (w 0x277a022c4b70465 0x70443387f507ae 0x943da808903b2 0xc2c2444051807e))) (q (q (w 0x144433878d0fea 0x21cc0ec81d70382 0x1462bf80250f6a 0x1fd40df837f10cd) (w 0xfc01287b500a2 0xe240f48b82804b 0xf6c084403f90d6 0xefa044cb8300a3)) (q (w 0xe0c0648c7f0316 0x2e1c01f80890092 0x21ac0f885990ace 0x171c32f822d10ee) (w 0x21ac0f885990ace 0x4990ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459641489936854962546992660494),(1,15772065906),(2,123158188712000),(5,1026919682631073927),(8,1026919682631073931),(10,139104395919438),(12,1053945124793098273),(13,113812004331655),(15,2535548817783202240660741470543901),(16,58034269075629479643529248),(17,1085484071449370769),(18,12214255649),(20,1008889885924794401),(21,1135035756609019937),(25,13893034119),(26,12281446446),(28,5801393134317497642352485331558432),(29,8265123216612333330575),(30,1013415479879106674),(31,557128030444834175723842445366),(34,134155586125907),(35,123709286932635),(36,4564077005931215964262717356654646),(38,626471412729062994140707750002),(39,1491030),(40,4706053873156740754741049762750616),(41,16174669969),(42,704545),(43,9335133493863080403058),(44,66498926925102680015872140),(48,34155069282436737415774239),(49,6715403052486169845814),(51,8670996659066138648690),(53,15033811097),(58,102266192134202),(59,14508844018487257410486286),(63,1022417731935420554),(65,16980123835),(71,1135009922716950667),(72,7600878292668978028559),(74,134155587002482),(75,1053944579600277547),(77,4746544408705659745456456798027790),(82,5801363423756776280258862247706711),(83,5801363423756554793225886947270721),(84,8855450586803382140958),(86,927837191354318991),(87,8707921672962785788108),(90,100066162573335),(92,8855446074957014769753),(93,15704965226),(96,819748047424184374),(101,1013413832557961330),(102,1085463729074856075),(103,896319142465953906),(105,842273745229897842),(106,129205905178738),(107,16107970638),(112,134702188298408),(115,9335137975472408076442),(116,136125575894832257351907518491613175422997),(119,873804443132747949),(120,4462655047742850250367179798225035),(121,534854175943384603354314457224),(124,124258908258418),(126,1044959370579157166),(128,7859263322892843270280),(129,2072801),(130,594269253827255157698803646600),(131,7600923336368410181665),(132,8560262133286075433112),(133,1080987617842036790),(134,139102315233394),(143,4868318094491412269968084883996694),(145,5760432135305116150217077826986007),(149,842266599142613106),(150,85767947010076),(152,1139543211641364653),(156,16174784685),(160,16107618416),(161,38884462676264131148999612585073926191),(162,842273745968218226),(163,1017933375104016498),(165,8338856165106819391661),(168,864778000343646241),(169,1017933374499733618),(170,851275448067432584),(174,6641629601838587510898),(175,37782510941182860168790047),(183,343040851213854508442050322181546129440782),(185,871577494217983975580150186016),(187,864778000343646272),(188,100067168878646),(189,846779546565165170),(190,1085492869018746994),(191,132503701938349),(192,56524034345510701504708722),(193,37783211994024354503131168),(194,130869430062562644857184281),(195,113811198918791),(196,95114266067023),(199,6936818045460558168178),(203,1008919576698814492),(205,16174669993),(209,842273747243212914),(210,1425454),(211,1008911879848075288),(214,604183656097291268139783676018),(215,15033958464),(219,1008893188419747873),(226,9039963065737721258098),(228,14832787611),(231,34155364493402206418182161),(234,711652313672458273),(238,1135039611745673331),(240,1058459173270896754),(241,6125881982251422794334598297149478),(242,8264965599971626868832),(243,4868357718849055656971801014755407),(245,981886983952621703),(247,106114483200145),(249,1139534964364574834),(251,1026944422179602600),(252,139103992987762),(253,544757696995631995089851752600),(254,623994324019996184319509258413),(255,9298240006267967348906),(258,39879760850049265129612780078056603679),(259,16107069552),(260,130304208887976),(262,1026921325656268815),(263,873790146729820294),(264,873792345753075846),(265,72846451650960123399463026),(266,124804368777350),(267,124259444605014),(268,123709890478110),(269,1022611016632481673851699683375),(270,11585118263981107396634),(271,129758144053362),(278,16443154546),(280,12282331222),(281,134155586912370),(282,16617236399591422518548664261655207942),(284,134154512908402),(287,15772442738),(288,1085492866602860712),(290,7158178972145177116786),(292,819750800968704134),(293,10551929455767118389273),(294,626471413024237924216359682162),(295,8301958157414907936913),(297,788225053284245646),(300,15705333875),(303,134705409581170),(305,139102986633330),(307,16980549746),(309,1441187618846138397),(310,113261912186958),(311,2312459641490674747247342876098591),(314,343044507442738779007729504566237886537760),(318,120410684416114),(323,102816619585650),(324,86447051377357769156001904),(325,837765199746654346),(326,1053937981860438154),(327,1053944578930204810),(328,1053944579064422538),(329,96723363809126563359186976),(330,1080966727188471920),(331,579424551788798115483334361226),(332,8338910206652945940594),(333,16443416690),(340,102816350888050),(345,100617327632498),(346,1441247545854009376),(347,1139541010403442861),(348,1017928977057505394),(350,842273746773524594),(351,1058470171138973835),(353,115461003321458),(354,132505648406642),(357,66498779342142890883367052),(363,65289410557456870878118033),(365,129208187142258),(366,1139535512979595432),(368,124259646742642),(370,124258102993071),(372,1008919578779279507),(373,9298240006267967332527),(374,124259109585010),(377,129758144315506),(379,1099002568523808882),(381,124259378307186),(383,6863013045421294633075),(384,122406174417886809864421391),(386,132506319528142),(387,1139527816330846322),(390,124257096319111),(392,129203019341938),(393,684627416971264024),(394,14698266777),(396,1032495794575179479080858001434),(397,4746311655727807407251948566659086),(398,7600878276727670267955),(399,18943669321190374361728577888852500514),(400,1099007516862759026),(401,9298240006266491060338),(402,1058473469606953074),(403,139104060145778),(404,1098993770350174322),(405,115461271756914),(406,8338874179505261527154),(407,76473265980769211195605106),(408,837769598330101906),(409,1292601816894627872),(410,9335137989216303423643),(411,68915671611056628024205327),(412,9335110961021469434012),(413,2398342465052081365018),(414,8633913992795529773222),(417,986391134678147211),(418,8670816494190054449266),(420,708148856186422557187770679327),(425,139102986403954),(427,124257096343666),(429,109411771653779054783848495),(430,9335079420979664191602),(431,9335151504415446753448),(432,8264843959344669401113),(434,8670987641970541060266),(435,1008911880251703329),(436,1032495794575179479632694444058),(437,129206173646962),(440,136129065463146919049809389030130734678022),(441,1080963975791435855),(449,129204361699442),(455,1139540462795112562),(456,10469924892),(458,1139534965170143346),(459,129206173671538),(460,8412526040113757806706),(462,8276094665860160089353458796740640),(464,68916852234211894783967389),(466,1017933924591100018),(468,124255217016946),(470,8670951612624034693288),(471,856711332602670283501880361034),(474,5608458770086332391440),(475,76169411027718040785748122),(476,8375664083211715469482),(478,869297544567799922),(479,58639839069350577887559794),(481,8265006138415116664865),(482,846779546564911218),(483,58639839069354975934070898),(484,68915708536074926610923634),(485,1058461923124076658),(487,8264852999535111446559),(490,70728580684588718048231560),(492,8670996654669233143922),(493,869290946961080477),(496,842273747041992818),(498,123707541864526),(500,1017927327051800742),(501,1139543207480270878),(503,123155570753623),(504,72846451619429427644367023),(505,1441214007528095791),(509,1058442131310518414),(510,8412697181297912905842),(521,14794739153262386675778),(522,68917110628256458218995826),(528,16376160370),(529,12765556771658043711519),(531,139103791939698),(532,9335137989767737180274),(533,124257364779122),(534,5801279234161443803774831741747232),(536,7018337715373481954060030612308060),(537,129206374973554),(538,113263121064070),(539,12802450262551355957273),(541,846779546565034098),(545,119310502117542),(546,15369388146),(547,343043510197258061073494111458073199894560),(550,9298140900131283918875),(551,86446829890324793183969306),(553,139104597278893),(554,124259109847154),(555,139102986281074),(558,139098623991922),(560,71032435610613343495209074),(561,981897982156300426),(562,1139531664151781490),(563,1053962173398212751),(566,139102717812850),(568,824250001945419890),(569,2292159902540046309893472935878690),(570,995415378242396298),(571,67706930258886040453578785),(572,104576031409769848825667615),(573,1491059),(574,1139539910891774106),(575,129207784546445),(578,623994323983075667427231891596),(589,1080987066072694873),(591,986403777450582091),(592,8633913992245639692430),(601,41875428490876228158385511650449162254),(602,34155733486843122430631968),(606,58639839069354977142349958),(608,927828394523099279),(609,9298212975317508284491),(611,119860996235410),(612,8265010634868321919009),(616,1135036860281618544),(617,127556637876359),(619,1974467),(620,1058442131310518411),(622,96218610016391),(627,9298239982621621100591),(629,465519862336850895076083253388),(630,1103480874954039442),(636,23879015370789649801011222),(638,9298140911124588765262),(647,8265006121920630620221),(649,70730536107033769406750889),(650,708169407630230618701450911766),(652,1026944424662892738),(654,1026940025743884441),(660,1135009371148263485),(664,13892272158),(669,12885844032),(678,1080962878159519856),(682,1058470170803470504),(683,1876083),(686,6040436766),(688,10551893420373029634070),(689,8855491110951476633678),(691,8412728729037172129949),(692,72846340947973834647601346),(696,842259452384034902),(698,842269349196734606),(718,68915929865478613935382674),(722,95665095450673),(723,8412557569709665730702),(724,871582330290318916059782643791),(737,16174882992),(745,123157516910679),(752,1974445),(759,100065759387672),(760,9298086840444423774301),(765,127558517113032),(771,5801155429879026014521381324292113),(773,76171182140358783877128334),(775,1135039612953854173),(782,132506319438024),(783,1523798),(785,16980517057),(787,27506087995559712257204238),(791,1080977172481187927),(797,13288988841),(798,1675403390463148084),(810,7600878300365559554063),(811,76473561164692741804105885),(817,1013416031581216913),(823,8707921672960839467182),(830,8633724794875492786192),(831,14351864145614343323654),(838,15089887040847405711394),(840,1445717610041507888),(841,3514655),(842,3547451),(844,86441406191725022686732313),(845,981871590655615111),(847,3449113),(850,3416349),(852,3579078226246335963158),(856,98967590600790),(857,3547423),(858,1008911879848984609),(861,219909976670262),(862,842269349196906635),(865,9335061411529963667552),(867,222108999925814),(868,3793251322183626716508730083762190),(872,3547439),(874,13355929156955920621615),(875,9335151509912937783469),(877,309520072839559989372977274906),(879,3383611),(881,1026919682966642856),(884,10551803340134145040398),(885,80273610948675),(891,3547457),(892,9298239962829606625341),(894,14647165200672710262850),(896,14942313105852063088706),(903,711649014735487006),(905,3383631),(907,3481935),(908,3514703),(919,3514715),(925,29319845736439718850330655),(926,3514721),(927,1080944184179867760),(929,1053922586415644778),(932,1008911880251637793),(937,1139535513248047272),(940,1058448728514674830),(943,1139543212648267957),(944,264948790484262719457119920175),(952,1441187618846146589),(953,102266795909178),(954,8633918497494601515146),(956,3416445),(959,3383659),(964,27808651527870649867649046),(1017,15168299209),(1037,837749804301860922),(1041,23879015370781403396653070),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008905284121591904),(1052,1292583126337929242),(1054,626470204061682465020520759490),(1056,2398346963154150572054),(1058,1135006073687965820),(1064,1139543211641610445),(1065,8855491099955487432747),(1070,12765561280206010277917),(1092,837753100084912186),(1121,8296213655892576140887563882840074),(1151,940906974040123966614305194044),(1156,539798078894089622690147336223),(1174,3383583),(1176,190769629986848),(1177,10551947470165694996502),(1178,157784281055264),(1181,3383599),(1186,103366643761179),(1187,1441214007527989280),(1188,100067370205238),(1189,8855301932278463569979),(1190,10551947470165694996494),(1191,11142315338119512449038),(1192,37783211944481459865616416),(1193,8892199938323725557814),(1195,98967590600759),(1196,109962371203209),(1200,139104596893867),(1205,19647258394216945615552526),(1208,134156593594569),(1211,707150362641645626),(1212,3383643),(1213,29319845736440270149992480),(1216,309519165923766794971609792538),(1217,1134987379708313724),(1220,100617126535338),(1223,1414228693312036890),(1225,810742502202146832),(1227,8855301930079440609313),(1228,12215107614),(1231,100617260753046),(1232,9335079443522806939842),(1244,3416411),(1246,138554102481008),(1252,127556637876399),(1253,100617059385486),(1256,1139544862318100653),(1257,1597606),(1258,2398292919958622093326),(1265,3481969),(1267,1135030266030686301),(1272,16174678185),(1273,711654513232846881),(1274,4612208486566060097565),(1277,12550840474),(1278,1026919682631073959),(1279,1134992874514653270),(1287,129207784136843),(1289,131955220938849),(1291,626456299680560257235109888134),(1293,103915594293390),(1296,1134990677303369817),(1297,3416427),(1300,8707791041081773924382),(1304,1080959577744744497),(1308,7084252354570109820987),(1311,7084401006900703273116),(1321,7822338328240803946633),(1322,119310837670022),(1325,16376332457),(1326,6715398548333900587023),(1329,10551929440923711389721),(1335,13356005721448725102666),(1337,1974448),(1339,104576695564619044209549341),(1341,60452784991338113027678348),(1342,1053965468308422745),(1347,702645111263797276),(1352,864778000343957537),(1353,37782916796576828725092377),(1358,563003285641371677),(1359,119861331779735),(1361,8670987639222433071242),(1362,10551929453568162258970),(1365,1851561),(1370,7158160953350030549130),(1375,1053939631262097546),(1382,7158178974346951868550),(1383,1974508),(1386,1441249191900184608),(1389,37782289463144990367801366),(1395,16175169712),(1397,29319845722916825407553565),(1398,9335079443521531822237),(1401,8412733224389119934632),(1403,14020088509751939129436),(1409,132506721984657),(1412,4543735173391625697805835942609036),(1414,15168037033),(1416,15168250022),(1417,819750801304248454),(1418,1008927827197239452),(1419,29319845722916825340444701),(1420,4612122915974116933661),(1421,1139543212648243401),(1424,927825092632322126),(1427,819734303528837174),(1428,138554640253129),(1430,1044959370579132584),(1431,1139544862318362829),(1433,37782289463144990367801358),(1437,238048629882912),(1438,1441220604597854240),(1439,11806479192865622065184),(1443,114852565058373786924490781),(1446,1974441),(1448,842273747780214938),(1453,14020088505352482938909),(1455,8891893644063322628128),(1460,27808651527885493341773846),(1463,1080977172481187894),(1465,123615100291544634567647238),(1467,1135030265225281660),(1468,1135039055814991951),(1470,1441187618846318624),(1473,819754099772031030),(1475,96768768483463),(1479,119861331779730),(1481,8633913992245169733770),(1482,127558516859049),(1484,8670987648019868237962),(1487,8596975459854200217740),(1491,96768768688297),(1497,139104395583661),(1498,19647258443765338347929626),(1501,131956429406352),(1503,1017922379652120710),(1504,8043645190835213647905),(1505,11806208973588706598929),(1507,15167774855),(1511,878307482668359705),(1512,129207784546474),(1515,927828394320977935),(1521,7600896314770914394139),(1522,15033172023),(1523,12987070831177165439005),(1525,1080977170870575134),(1526,1085496717980573866),(1527,8855491084563197567006),(1528,14631223386),(1529,131955220553814),(1530,16912924796),(1531,896306371543924372040243961903),(1533,109412398870107956041179215),(1542,8634085116382599127127),(1543,810742502202261534),(1544,711647913545687070),(1549,824256600088977543),(1552,102816283992218),(1554,124258639724678),(1560,121510666330258),(1562,6862977020473640075402),(1563,1139539913509036205),(1566,8264857502583775559738),(1567,1080983771161567322),(1569,788217355763310608),(1570,6494042136800023158926),(1572,927825093706129432),(1573,1022419930287661190),(1582,1008889884716498961),(1585,7342856270845887489854323978526750),(1586,1135028616763613340),(1588,8412557569709195894923),(1590,123709286932626),(1592,96768768532615),(1595,130303873360038),(1597,96721223748140282277273632),(1605,12147998750),(1608,16980345013),(1609,8634058098081557733406),(1614,1080947479962837016),(1616,8043708269824413597895),(1617,124258304319667),(1619,129203220398110),(1622,7121262966551994310710),(1625,123159866613912),(1628,927827294809759772),(1629,8744810635517526139046),(1637,7084252339176946802713),(1640,15033327712),(1642,13355924648408021327914),(1643,139104395591853),(1649,124806650757288),(1653,68915671624569631903293594),(1654,10551893412126692392977),(1655,1008893183251431441),(1661,1657454962584387632),(1663,9298240006267967250602),(1666,10604142622),(1668,86869069873182),(1671,15235211436),(1677,810742502202212376),(1680,846779546028318867),(1685,8265123242997524987979),(1691,837756402310529047),(1695,12322780866295170981919),(1698,11806425149670160719904),(1720,123315045737123898500644930),(1730,124258639724687),(1741,238048629981216),(1744,131947905597519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe04044c5c70211 0xbe417a82ef1706 0x21dc2cc85670092 0x82024c1f110d6) (w 0x2fec3ab86f7167e 0x21ec001859b10f2 0xbf44338b83082a 0xb4c17c82f505de)) (q (w 0x21c4027802510ee 0x2fe52a863a8143 0x1cc0508a7b170e 0x146c28b85190a22) (w 0x7c443588770092 0x15ec2be886d0afe 0x1212024c10310fe 0x8844f8832508ce))) (q (q (w 0x1cc53d8b9f018a 0x146c28b85190b26 0x15ec2be810303e2 0xeac1ff88668143) (w 0x1de43768669128e 0x1ed434c86ab125a 0x197c31c822d007e 0x21ec29e804f0b8e)) (q (w 0x2842cc85670b86 0x40c43f8049108e 0x15fc3fa857d10da 0x21dc43581f1004a) (w 0x21e41378020807f 0x3f4116823f195a 0x16642b385c70cbe 0x1fd4012886b10ee)))) (q (q (q (w 0x211c2be803f10da 0x21c4081887f0092 0x13c0f8857f0af6 0x841de8cac8143) (w 0x10cc43c809704de 0x146405a807704d2 0xfc16980a10a36 0x21dc02488470caa)) (q (w 0x15fc3fa802510d6 0x21c4027857d10da 0x193c081887f0af6 0x126085803f809e) (w 0xecc53986ed15a9 0x10a4676887f125a 0x145c28880b50ace 0x9443588770a36))) (q (q (w 0x21b43fa803f0f1a 0x42201fc57f08f6 0x25e2e0862104ba 0xfc04b838902f9) (w 0x11ec432887710ce 0xdfc4a9403f8092 0xfc04bc5c10c42 0x2cb201fc57d0092)) (q (w 0x25c01040a185d6 0xe34012810310fe 0x15ec438857f009e 0xbaa024c049007e) (w 0x193c02a4097847e 0x39621e844281a3 0x2292076c1d906c1 0x3b60d380ed1996))))) (q (q (q (q (w 0x3e207ec9f31009 0xb7c34840db81b6 0x2c6c4b841099a8a 0x42e2fa832f04ce) (w 0x43e20e85ad0bf5 0x962089c37508f5 0x9745558ba7050a 0x4ce32787c0825f)) (q (w 0x1e72087c5ab021d 0x29cc5dd4135876a 0xa1412c8d84827f 0x9020b8c2c9059e) (w 0x2e605c85e106de 0x235c0c4823108f5 0x6262c2857f11d6 0xde41b78d0f15e5))) (q (q (w 0x193c0c4410f821e 0x187418281dc8313 0x14a451c88b08353 0x8ac11489568363) (w 0xd8c2db41b5844a 0x6d443b85ad0b56 0x20e20dac557088a 0x22020dcc933029a)) (q (w 0x21920d8c1b10a52 0x30c20ddc8710372 0x6d421241c18a66 0x7460da89a0839b) (w 0x14620ebc1b50b39 0x6d430741db836a 0x460da801083bb 0x20f2005c1b50015)))) (q (q (q (w 0x6d428e41e9836a 0x82e0da8aec83eb 0xe62112c1b519d5 0x6d42d34229836a) (w 0x8de0da83c88457 0x159a128c1b518d1 0x6d419b4265836a 0xbae0da83fc84df)) (q (w 0xe8217cc1b50829 0x6d40334305836a 0xcbe0da86e280cf 0x27f20d6c1b50359) (w 0x6d41ae4337836a 0xd760da85688683 0x9021b0c1b507b1 0x6d41094241836a))) (q (q (w 0x7de0da81f68427 0x5f2106c1b50419 0x6d4085417d836a 0x2e60da80b88217) (w 0x1e40d980c50d69 0x1bdc368894f07f2 0x1b54486875705be 0x6941538603055a)) (q (w 0xdd44e48d0f114a 0x166c21e865310e6 0x7d44758395039a 0x99c460865f09c6) (w 0xc9c24085eb1216 0x4240d241b586a6 0x22940768cbb0762 0x17ac446837506f6)))))) (q (q (q (q (q (w 0xb842d985d30fca 0x15c10581cd11d6 0x16f42e085c7121a 0x120444688c1036a) (w 0x4a2084c353064e 0x49e2378127046a 0x22da0daccef0ab9 0x1014211420b8ca6)) (q (w 0x129445f4235880e 0x25e0fc8096854f 0x17841b783790481 0xdf62c088b2855b) (w 0x232c1be857b054d 0x5a60b4814486fb 0xc543dd80ff09f1 0x22cc2028403109a))) (q (q (w 0xbc453943158b02 0x22dc2c08315021e 0x160c3fd81c706fa 0x82c43483751136) (w 0x21a2178c57b117e 0x1eea156c20b055a 0x82c434850906f6 0xdf617d82f6862b)) (q (w 0xe6615682a71195 0x8341d0c57f0ff5 0x1c64252848d117e 0x8fc4638a6f0eaa) (w 0x21a420484050806 0xed615688cb0416 0xed446981030731 0xbc41058869028e)))) (q (q (q (w 0xde429e835e876b 0x1014133831512f6 0x51c45b88bb080e 0x16143fd81c705e2) (w 0x21a41ba889b1166 0xed406b88bf0416 0x844694315855a 0x22fc3fd81c7062a)) (q (w 0xed445980d70b0a 0x22ec1ba889b116e 0x21a41c682ad05e2 0x124461a43158416) (w 0xd5c2aa82bf05d6 0x90c11f838305ca 0xc5424a8b92857f 0x272c13c801086bf))) (q (q (w 0xde41b7835f0146 0x82c434824305ca 0x272c13c8d0e8023 0xb9610588690146) (w 0x1fec31381c30f25 0x2e4c2388079013e 0xafc00882e50dd6 0x226c20384050486)) (q (w 0x220c17888bb06ea 0x82c4348033062a 0x8d42c287fa8023 0x9c42ed87550e5e) (w 0xc544418409080a 0xbb204fc2f11176 0x116437581cd0566 0x1fcc1bc855508be))))) (q (q (q (q (w 0x27c463823f06ae 0x10040198011109a 0x46459820b10d2 0x272c46982690439) (w 0x5341ba889b0206 0x129445f87310d2a 0x34fc42682ad1196 0x22ec11a872d0e2e)) (q (w 0x4418a888305e2 0x82c43484050806 0x232c1538010813f 0x27c3fd857f055a) (w 0x26e411a83a0813f 0x27c03c848d0e2a 0x22ec20284030022 0xe6418a888305e2))) (q (q (w 0x193c45b40118022 0x71419840118022 0xc840a9834b01c2 0x2416d825b047e) (w 0x54a04fc0d5048e 0x70e11f832d0796 0x3c23080030759 0x2efc2be80670386)) (q (w 0x35416d825b047e 0x36c0ca4067813e 0x11fc33782b30752 0x118c23a85df0422) (w 0x51c5518b99081a 0x31b40e082ca81b7 0x6540f684ec8383 0x171c13241938326)))) (q (q (q (w 0x7fc0e082330326 0xcdc02e806917da 0x3c50782990aaa 0x40c01e80db0026) (w 0x96c11f857f0afa 0x90c1ba809f05b6 0x83a02ec0d500ce 0x19e20b82ed0566)) (q (w 0x2f44034cca30399 0x5f4050409f847e 0x27c19681031556 0x118c0078153098e) (w 0xdac0e6842f087e 0x102c11f8bd106c2 0x15f4650409f80ba 0x106c02e8bd106d6))) (q (q (w 0x73204fc23f013e 0x286205842f08b2 0x7061aa829d07cd 0x8fc17b86590649) (w 0x28405784190387 0x286179805d047e 0x28420f857d015d 0xb3c55140a1847e)) (q (w 0x2f1c01b86190426 0x17421a8325000e 0x107c191857d0836 0x27c05085df0206) (w 0x70e0e181c5847e 0x54c0a3800f0515 0x95416080e1165a 0x10fc191862105ee))))))) (q (q (q (q (q (q (w 0x17411f84191622 0x28415085df0206 0x70a02ec1c5013e 0x2c4a02ec05d0afa) (w 0x27e148828d028e 0x13aa050caab0491 0xf40c9859506f6 0x2841ba81470382)) (q (w 0x54c1a581d70afe 0x4c007806500b6 0xa4202dc2f7000e 0x2cb2032c1470486) (w 0xbdc14682210cb2 0x8da0c9c05d00ca 0xe7c1cd81930476 0x1940a984c7065a))) (q (q (w 0x5720c9c05d00b6 0xea421582a91842 0x70632c85fa82bb 0x6362ca818d0af1) (w 0x16d422080c306e5 0x2b3c06b81c10b8e 0x57414782a1053e 0x27c11d82c1058e)) (q (w 0x16c03281930012 0xbdc10b805d0afa 0xacc04481cc80b7 0x53436d4065802e) (w 0x20bc38787431036 0xcb4123873f1306 0xa9426082cc813f 0x15fc075818d05ae)))) (q (q (q (w 0x5c0e685930afa 0x7342e380510ad6 0x5c06f82b30492 0x38406b809f0012) (w 0x17407c8aab03ba 0x165429e857f0c72 0x1461d3856b0b26 0x15f42bd8c650381)) (q (w 0x194c01f40c3812a 0x10c457b80a4807f 0x1b3c4dc87790d26 0x31c0f181e70d96) (w 0xbe42da8441020a 0xdec0d280b10b8e 0xfc1ba8243047a 0x30c1328b2901ae))) (q (q (w 0x3094117805b0256 0x131c0238009001e 0x15f4170853d081e 0x18e42bf82170b2a) (w 0xfe2bd805d012a 0x19450d82d70155 0xf6c2b5826500a2 0x309405080c300b6)) (q (w 0xea406c80df0566 0x15ec0048017001e 0x7dc2ca857d0afe 0x2aac04a80f90696) (w 0x11e2c982e1007e 0xe9c02d8b110381 0x7dc065857d0af6 0x3094132869a80a3))))) (q (q (q (q (w 0x15f40e0405b9622 0xdc1224065812a 0x31942e382510b6a 0x15fc2bd805b00ca) (w 0x2aac04a834b0afa 0x233436d88d4806f 0x4dc01b88bd1192 0x18e429e832d00a2)) (q (w 0x2aac04a80f90696 0xb8401f81dd01ae 0xde023857b00ba 0x994009809f13a5) (w 0xdd40a38ca3007a 0x77406b8047006e 0x17431c803f01f2 0x14f42bd857f012a))) (q (q (w 0xfe2528178806f 0x21b41bf83851706 0xdd430f865310e6 0xc3a023c57b0b02) (w 0x2a028ca7b0546 0x312c0a9405b86f2 0x16c143816102b2 0x1960bd83cd07a2)) (q (w 0xb4c04fc935033d 0xa143ac82c900f2 0x28612182b1006a 0x200a052c37917e1) (w 0x2f040df88f90afe 0x92061c8a30f86 0x3661ba80cb8ca6 0x6f43fc40df80aa)))) (q (q (q (w 0x3860ea87b90f22 0x25640208a550b71 0x76c03980c9173e 0x1ef42be80eb8a2e) (w 0xc403680b0820b 0x173c22480c70192 0xa6c2b5826514a6 0x414036ca5b0b32)) (q (w 0x15fc01e857d0f7a 0x15f42bf806c818f 0x6fc44e80eb00db 0x3842be803d0366) (w 0x3c412740eb8afe 0x31402080b100be 0x14440ed80730192 0x3ac3fe806d0b26))) (q (q (w 0xf4070825d018e 0x37c0d9857f0afa 0x194c1bc88728083 0x1540d7802900bf) (w 0x3112020c0df0082 0xd9c35a82f5013a 0x2f3c3de406d8366 0x137405f40738ffa)) (q (w 0x1b42bf857d01c2 0x144a04ec04101be 0x62c1c18b0d077e 0x15ac26e8a530192) (w 0x166412e80e100e6 0x88c0d9857f007a 0x2740368a5b0536 0x1061c480df0082)))))) (q (q (q (q (q (w 0xde402786530091 0x1b61c2857f007a 0x147c2718b4d03d1 0x10842368cb301ca) (w 0xe24036825704ce 0x2c617d8394813b 0x32cc21083610139 0x1b41c4846d04ce)) (q (w 0x1b46598360813b 0x2fe32d84210712 0x17b42c28a930041 0x21ec3da854316de) (w 0x194c5fa80bb10e6 0x29405f89f1035e 0x13c03683890082 0x2fe12e8385013a))) (q (q (w 0x13c329817317e9 0x2fe1bc80be818b 0x2fd2063c23f1555 0x2ea04ec09d06f2) (w 0x194c43d85ed018e 0x296c31c85090306 0x2d3402785ef009e 0x1041c480bf06f2)) (q (w 0x13c2e980a5013a 0x11ca020c06d06f2 0x72c3b8409d8022 0x22c042867e814b) (w 0x86c39b40858022 0xe542d4859b047e 0xc9c183853d0bd6 0x252c493864f06a6)))) (q (q (q (w 0x14841f688f30766 0x55c010408b8756 0xa8419386f9124e 0x51c0bd823f051a) (w 0x194c43d83c50876 0x148447983ed0c9e 0x22c05fc8950756 0xfb44cb849b0562)) (q (w 0x1fa045c589121a 0x10ec0a382bd02b2 0x16a063c117078a 0x5f45b7405b86de) (w 0x161402785010ca6 0x32623d85830082 0xc1f881fd0451 0x1042c281f9047e))) (q (q (w 0x15fc2e940df8b06 0x3242e940eb809e 0xbaa064c04f0afe 0x3c61e383cd07a2) (w 0x16445f785850171 0x1bd43bc873d0cd6 0x1cec5af8b3d0dde 0x150c29080410766)) (q (w 0xdd42c481af0056 0x162405c85908057 0x1401483f4820b 0x1d0437b858906ea) (w 0x129403a82ea82a7 0x114429384b70586 0x842c28041110e 0x187c0a983b31126))))) (q (q (q (q (w 0x1401485430a42 0x1cdc4bc858906ea 0x6944a380be80eb 0xe346878a7304ee) (w 0xeac0bd83f905a6 0x1d41fa8521028e 0x1401487410dee 0x104a03ac58906ea)) (q (w 0x23b435d87c10a1a 0xac01040bf8022 0x10e41ac8661017e 0x126c25580b90b0a) (w 0x1404290804102fa 0x1401480750b22 0xa62a1858906ea 0x30841d5813706d1))) (q (q (w 0x187a015c287068a 0x2eea03ac57b07de 0x21b205fc57b0b02 0x54e3598aa506f6) (w 0xcfc1bd831d0c79 0x1d9c1dd8669003e 0x162c00a870116ee 0x209446e85010a06)) (q (w 0x443cb84b1095a 0x5442881f482b3 0x2f9c2c888e70a7a 0x2eec45a87df02b2) (w 0x2f8c0a987410efa 0x1604290855d110e 0x15ec2c181b70c3e 0x2cbc0fa415380ea)))) (q (q (q (w 0x193c13382630842 0x2fc2c0853d0be2 0x264a0acc61f00ea 0x5761c483811766) (w 0x19a419f864f0c79 0x5745bb83bb003e 0x1e1c3cf87010ece 0x129c24c878f0f0a)) (q (w 0x164428385031972 0x16043be80bf02b2 0x1ac2c181b70c3e 0x440a980750af6) (w 0x2a941bd8090803f 0x1e3c3c2813b0dd2 0x187c2c08cb9094e 0x1d42bd8583036e))) (q (q (w 0x7c03ac6b302a6 0x7c03a8740803f 0x1d6303812c803f 0x1f467686e91a6d) (w 0x1484216807519de 0x7c0db861f0b02 0x174a03ac5830af6 0x3a40ba407d86ea)) (q (w 0x2df405b82e305ce 0x1aac35283b11786 0x246008892d0dda 0x4ec048807d1149) (w 0x12744188907111a 0x317430f84a70946 0x6dc00f8075036a 0x1f629085830af6)))))))) (q (q (q (q (q (q (q (w 0x239c0488623113d 0x284c5f384ad0962 0x2374412888717c6 0x1f446d8b210f7e) (w 0x15ec2c181b70b02 0x1d44968737003e 0x1d62bd8581032e 0x1e441d88ad5027d)) (q (w 0x1cdc2c885f10c46 0x92c4968bbb0dda 0x1e043c787850f06 0x7c03a879d026a) (w 0x15ec2c18581036e 0x3244120401f8c3e 0x1d62f08a730612 0xfdc458407d8a7a))) (q (q (w 0x29cc58182d30362 0x1203ec07d137a 0x1f443d837504d6 0x1bb4252801f0af6) (w 0x24b439b8be70b22 0x204203ec61f0ca6 0x160c2c08beb07d6 0x225403a88988123)) (q (w 0x2f9c29e809100fa 0x7c49687370b22 0x14c0d24075894a 0x14e30f87f70d32) (w 0xb4c1858aeb0ff1 0x1de45ad85eb1452 0x153c5f383bb0e72 0xa24029824b0122)))) (q (q (q (w 0x187c2c1858100ea 0x6c2029c4a5003e 0x25ac32787e90216 0x694046807704e2) (w 0xb4c18582fd0fb6 0x1f743f580ff14e6 0x1484029812d0fb2 0x14e252801f0c3e)) (q (w 0x1f4429e875f0f95 0x2c6458b8bb504e2 0x1ee40d28d1b0762 0xc2c17e83090606) (w 0x1f3409d8a7305a6 0x14c3db87ab0f5a 0x7e00f8583094a 0xcea029c08f1599))) (q (q (w 0x203409b831110a6 0x22b40b587eb112a 0x81c0d2815b02ca 0x1de2bd890c80eb) (w 0x50203ec3750281 0x37403e8075133e 0xbbc055407581c6 0x214c0d289cb1312)) (q (w 0x1f6007800904d2 0x1df42ed849f0cd1 0x153403e8d9b0eae 0x249c1d9858106f2) (w 0x18e4133822d123e 0x22b411c859b047e 0x1d41ba82b3074a 0x81c0a0827d112a))))) (q (q (q (q (w 0xa543ba407d8332 0x9f407c823f0282 0x5c0048207048a 0x2032007c075001e) (w 0x3e007807d0b06 0x22b440681c700ed 0x50400783750b06 0x1d61068b32801f)) (q (w 0x1bf203bc0111185 0x44415407d8022 0x2460088b72811f 0x35c2055c011063d) (w 0x4418040b78022 0x376008839c817f 0x49a071c01106e1 0x1941f040118022))) (q (q (w 0x3a62b8861e80cb 0xf2085c199079d 0xdd4002403d8afe 0x3f608580fc800b) (w 0x37a085c22703f5 0x178408740df8312 0x2fd42528927024f 0x15ec488858111ce)) (q (w 0x130c2268822825b 0x4ee1bc8844826b 0x10ec1e38161018d 0xdb41bb8845053a) (w 0x6fc0a887d100ca 0xdd4458819911aa 0xa0c55a899e818f 0x1e40b7413f8772)))) (q (q (q (w 0x2fc36341419436 0x24b453180f7013e 0x2b9c37687d109ce 0x210c1fa884106f6) (w 0x4dc1ba88b106b2 0xf4415582a3076e 0x6941ba8287044e 0xd3409d40bf8756)) (q (w 0x18426840bf817e 0x22c40c7803311ce 0xcbc13481a506ea 0xdbc1bc817b0412) (w 0x3c458440f7817e 0x1ea42c080330afa 0x1e4046807b11ce 0x3dc15e822f0d92))) (q (q (w 0xde4422832f0346 0x5ec134836f06f6 0xa1c46a81a5017e 0x1ee0cc83751162) (w 0x4dc42080f5133d 0x9dc1d183e10756 0xa1c1b78379108a 0x1ee03d83751162)) (q (w 0x58c0d5807f0579 0x1fc0a340bf82ce 0xaf40a2816702c6 0xeda03fc07b1022) (w 0x63c4c183d102ce 0xa1c1ba81190236 0x3dc0b4807e81ef 0x20441b78379108a)))))) (q (q (q (q (q (w 0x764488407b80f6 0x51408a87d10afe 0x31c40883751162 0x15fc488407f80f6) (w 0x1fc0ab87ef03a6 0x22c403d80c71022 0x182c157407b86ea 0x33417784d900de)) (q (w 0x814480406f84f2 0x1fe4938895101a 0x33543ab86f70525 0x200c0e7879a818f) (w 0x8444c40cd8f86 0x25343c240c7818e 0x1bb4254892d0f1e 0x9a416482d307f2))) (q (q (w 0xd403f80cd018e 0x7c405681e70562 0x35c13285990366 0x170432e837b0b8e) (w 0x15fc006859b0b72 0x187c081857b0afa 0xbfc01e803100f2 0xdd4004802d005e)) (q (w 0x7c40aa84ea815b 0x2b42dd40c780e2 0x15ec02e802f0062 0x24016802f05fe) (w 0x324c5f7809a805b 0x34dc3ab835a805f 0x275459d85ed019a 0xdd451881e700fe)))) (q (q (q (w 0xc60d2808d0c3e 0x1c4021805109d5 0x89c00481f1018e 0x2f5c018802e8013) (w 0x240708a31088e 0xd6402e85e101ae 0x15fc0f5857d0206 0x1041ba803d06f6)) (q (w 0x6942bd861f0c9e 0x260168007186a 0x24016c36f03ed 0x15ec3278041048e) (w 0xde401640098c3e 0x193c02e88aa805b 0x15843558a2317ee 0xb42f08035115a))) (q (q (w 0x228c3dc814d01fe 0x22c4440889f0ff2 0xdd430f837b0012 0x15f42bf857b0206) (w 0x1941ea80e08013 0xf402e8027022e 0x193c01082bd01a6 0x241c6857f000e)) (q (w 0x228408188b1048e 0xac41ba857b1146 0x8941c8402f806a 0x27c1348137027a) (w 0x178447982df00c2 0x23a4046837900b6 0x193c682805511ae 0x242be857f0af6))))) (q (q (q (q (w 0x251404f4031805e 0x16c197826f0546 0x15446b812f06de 0x5c4169864f1a0a) (w 0x15fc01881a5048e 0xc601780090afa 0x113c3ff8c930bb5 0x1bb4496877f033a)) (q (w 0x2a7c2cc81b307f2 0xd4409b8239035a 0x8ac169834d16a2 0xbc2be857f18e2) (w 0x3d402e80d3050e 0x166c12382bd022e 0x194134857b028e 0xdd4018803d0012))) (q (q (w 0x275401088008087 0x2f5c51880e1023e 0x69455f83d514e6 0x9c08b82690086) (w 0xf402e806501ea 0xc403d82bd01a6 0x1c1ba8247005e 0x15f42bf857b0206)) (q (w 0x112003c009071a 0x7400840098c72 0x9e2f08bea8023 0x19dc4c483d3147d) (w 0x31dc1ba89610cae 0x11a4071402f8486 0x4f42c8852b033a 0x1bb44bc892d0a8a)))) (q (q (q (w 0x8e2018c6f50e7a 0xcba021c351068e 0x11616782d104ba 0x146254867d0919) (w 0x99a030c36f009d 0x1963e28a210266 0x346a03fc4a50935 0x26e52d8c9108a6)) (q (w 0x1943e28a5b0171 0x1cec3d685850a02 0x14f43e08375034e 0x1f1451080650136) (w 0x1eb204fc7b70a02 0x26c29e873b0192 0x14043e28a2100ca 0x27e3e0809f0f6e))) (q (q (w 0x1d4c1ff824d00ad 0x6cc0d3837f0c46 0x15e04d809514b6 0x2b61b7820902f5) (w 0x1344fd81c90655 0x25416e8677015a 0x15c04f87c2815b 0x296c04d8133015a)) (q (w 0x1f1451080650a02 0x27e2e381d080af 0x19432f809b00ae 0x1f143de85011442) (w 0x57c1ba802080af 0x1f042f787c10f5a 0x19602b87c50f86 0xdd43dc8b5f00fd))))))) (q (q (q (q (q (q (w 0x15c3e287c30a86 0x32403285850f7e 0x91c189405780ca 0x58c0d58167057a) (w 0xdbc14382eb1842 0x222403281330082 0x19406487c500ae 0x1961ba85ee80af)) (q (w 0x15e3e08057034e 0x16043e283790171 0x15e3e085ef00ae 0x1fe195853913f5) (w 0x22e430f84bd009d 0x11f407483388137 0x94450b40c78c3e 0x6741c88137019b))) (q (q (w 0x204043892d0062 0x22e44a389d50dda 0x341447488ed1052 0xf4c04d81a505be) (w 0x1ac41ba88a10c3e 0x6242c3803300c2 0x20415d4031809e 0x24ec25580e304e6)) (q (w 0xc407d89470dda 0xb7c68288ed1052 0x187c1e9809b034a 0x5424d83751142) (w 0xcc0638a7d090e 0x1ac40c48587009e 0x15c284850100c2 0x13c07480cc8063)))) (q (q (q (w 0x2882040c8b90c3e 0x48c0ce40318062 0x1bb4377892d0d4a 0x3a454383c107ea) (w 0xcc0298c21026e 0x187c0c485871a0a 0x13c1ba88a11172 0x142447485430cc2)) (q (w 0x184358803100ae 0x39a018c0570a12 0x160405c4087866a 0x142402783790062) (w 0xc60688cd100ae 0x115c05cc2670159 0x187c1bc836f0d62 0x1bbc1fa40c7809e))) (q (q (w 0x3c454383c10632 0x22e402a85870066 0x308409b83751142 0xa1c1bc836f0d62) (w 0x31c510861f009e 0x2fc02b850911d2 0xdbc3588c21028e 0x187c027828706f2)) (q (w 0x27d205fc0570a12 0xca454389ff0c72 0x288405f853902c2 0x22843588c21018e) (w 0xdd41b7828706f2 0x142402a804f0c3e 0x244205fc03100ae 0x1bb429e8263167a))))) (q (q (q (q (w 0x534277892d0f12 0x23e428080ff1266 0x1d840d240c7911a 0x8fc2e38c0d005e) (w 0x2fc47588c109de 0x14f4280842706de 0x115c13380950b36 0x223447c802f8062)) (q (w 0x31c402858511b6 0x2294020836f1066 0x15c01888eb06ea 0x24c442e40cd817e) (w 0xecc47c87e513ce 0xe5c53e40d39222 0x94a071c44b1a56 0x2145dd81a503be))) (q (q (w 0x53c03c808f02fa 0x149c296848d08de 0x1bb4389897901c6 0x13cc27780d3167a) (w 0x141428589071062 0x161446d888d11f2 0xdbc41980c7100a 0xdd445280410a02)) (q (w 0x244402b803111d6 0x23ac2e980bf019a 0xadc1934085817e 0x91c15e408f8d86) (w 0x84063cc3d0356 0xdd41c688f911d6 0x20cc04789111842 0x104042828706de)))) (q (q (q (w 0x98a042c0bf0062 0x2142e9408f8172 0x109a042c0bf11d6 0x128204fc263013e) (w 0x6941fd80b98486 0x68434c851500f2 0x4b459e86ed125a 0xdbc4528833013e)) (q (w 0x2304018850106ea 0x201407f858111b6 0x23ac02b80850b06 0x21cc1bc80bf111a) (w 0x2102066c0bf17ca 0x308409b81610a1e 0x20141ba8287114a 0x20cc2e9812d0b06))) (q (q (w 0x160c40280ff011e 0x1fc05f88eb00ae 0x14040428031019a 0x15e05f88eb00be) (w 0x52c1fd806f052d 0x79462182431436 0x19ba02fc0b30b0a 0x1bb44bc83af0556)) (q (w 0x8fc2f0890d07e6 0xb14011406f834a 0x303405582df0936 0xecc02f81a500de) (w 0x13bc017891101c6 0x6cc47588c11062 0x1c44528359111a 0x10423b80ed0d6a)))))) (q (q (q (q (q (w 0xc4280836f11f2 0xdd41b3858511b6 0x23ac06580bf00ae 0x3082017c0bf00ae) (w 0xd9c076847702ae 0x32c1ba836f050e 0x23ac0188041005e 0x20ca017c057017e)) (q (w 0x3f41bf83850992 0x15c017858306ce 0x2942a8402f817e 0x1bb403e8733167a) (w 0x24cc5b4892d08d6 0x692018c0ff0372 0x1bb4050892d0692 0x23cc4c083f511e2))) (q (q (w 0xf042a4861f0bc2 0x3a41ba88a10fc2 0x1ac402bcc21026e 0x200447b837900a6) (w 0x22e403088e911ae 0x15f42bf81030c3e 0x193c01780070af6 0xf2030c0d108f6)) (q (w 0xdd403ec00701e2 0x15ec027861f1172 0x4d45b48020810b 0x83402e84f309de) (w 0x1b4042857f0206 0x18429e83750af6 0x14448f40a1805e 0x26e438b802108f2)))) (q (q (q (w 0x13bc35586af026a 0x5f402e81a109e6 0x15fc0818501041a 0xdd42bd806d010a) (w 0x1404050859903e2 0x1840178375007a 0x227c277803080a3 0x162402888dd110e)) (q (w 0x3fc282850b0afa 0x1840368375010a 0xccc0d04031805e 0x236444588a3041a) (w 0x40c1ba8031120a 0x1b404280ff0afa 0xc601780610af6 0x13bc05d84510375))) (q (q (w 0x1b4042805d0ca6 0xc41f28bf10af6 0x15ec036808501fe 0x3042018c02f00c2) (w 0x2034054859903e2 0xf42be87ff02fa 0x2664036857f06ea 0x1842bf85010062)) (q (w 0x312c6104031805e 0xa1c0a3803d05d6 0x1b41ba800706de 0x198c17540a18af6) (w 0x21b40be837f06e6 0x40c3298bf50042 0x1b4042857d0afe 0x296050838d0af6))))) (q (q (q (q (w 0xc4050857b17e2 0xc6030802f0a02 0x194c27a80510f69 0x1eb42bd87c30f82) (w 0x15f401887bf0afe 0xc43e180a5005e 0x184017857b0a02 0x174106831a8063)) (q (w 0x30c440857b09de 0x15f42bf8375020e 0x6cc2cc853d00aa 0xbc2bd81250a02) (w 0x32c01881bf00c2 0x166410c803100aa 0x15fc28080310366 0x2840654051805e))) (q (q (w 0xc402a806100a2 0xc6c3db4051805e 0x94050805d041a 0x18432984ef09ea) (w 0x6cc2cc853d00aa 0x15ec3e185010062 0x1443df857f0f5a 0x692012c02f0afa)) (q (w 0x372017c741030a 0x1bb439b8b7d0d1a 0x25ac49682d505b2 0xecc07f808d0d32) (w 0xc9420d82f68063 0x1462c18585047e 0xe42030c3ab1081 0x43c54e827f060a)))) (q (q (q (w 0x16041bc861f004a 0x193c2bd88eb009e 0x9640d48da0811b 0x2c541ae408d811a) (w 0xdbc35880810262 0x22e430f80150b82 0x5602783790206 0x12d2050c231009d)) (q (w 0x23cc3f081a50a8a 0xcc00a80810136 0x944748587090e 0x13c1bc82270332) (w 0x187c1e9810311d6 0x16040438bf2802b 0x187c08188eb002a 0x20632780a11172))) (q (q (w 0x235c003805300ad 0x187c02781990b0e 0x15e47488f71172 0x3a4043ca9d0fc1) (w 0xcc47580531842 0x187c02780250afa 0x23aa029c8f71172 0x235c02b857b011a)) (q (w 0x28404088f700a6 0x1f8202bc64f0a76 0x161c354803301e2 0x23a41bc808511d6) (w 0x187c0278199004a 0x16c08e40819172 0x14e413e86d7028a 0xa1c133810d071e))))))))) (q (q (q (q (q (q (q (w 0x21a02dc04f0c3e 0x1ec0508c2102c2 0x2042bd88eb00b6 0x187c1438199004a) (w 0x540294081809e 0xde404281990b0e 0x1ea00ac04f0462 0x5402d8161010e)) (q (w 0x5141bc808511d6 0x187c450808101ea 0x15c0cc8025009e 0xb3415a80a6802b) (w 0xeac169807913a2 0x1acc1fa83f90342 0x14e4b081990dee 0x8fc084814d00c1))) (q (q (w 0x1d042c888f9111a 0x115c29e809500a6 0x352029c02504ce 0x117c24781cd00ce) (w 0xe5c3f9840d08b2 0xfe202dc033047e 0x2df42f08927013a 0x24b439d86ed0a7e)) (q (w 0x210c48d80391132 0x4a201cc1990052 0x17840d088ff0022 0x52449687790d3e) (w 0x210437686ef0de2 0x222c48283b3167a 0x9401c882d11f6 0x2442008c05b01fe)))) (q (q (q (w 0x4447c888d15b6 0x161c1b782eb00a6 0x5407f8199035e 0x4d2008c05706f2) (w 0xe60cc84b309ee 0x14e0cc8b330041 0x1bb40298b3d1115 0x14e07f81a1125a)) (q (w 0xd44408bf71159 0xe402988a31156 0x8340d086ab1446 0x17401685e101ae) (w 0x15c00881030afa 0x2e3a008c01501fe 0xb6047810d08ba 0x279c010859111f1))) (q (q (w 0x24b439b802d00f6 0x3c4610813714c6 0x161c1b7803305d6 0xde400a8199004a) (w 0x51c2088287071a 0x104403e80570022 0x15c1bc8011028e 0xce1b783408023)) (q (w 0x4341b180e5013d 0xcc22b852f03a2 0xce133842106f2 0x1a201cc581021d) (w 0x116c29b80f908aa 0xc2029c23f072e 0x129444a883b1226 0x24c04c82148063))))) (q (q (q (q (w 0x3c121814b0942 0x284c01884a5034a 0x74094400f8b02 0x24b434f809100ee) (w 0x1bb437880b70292 0x2cf42578a931082 0x221c47185630766 0x178400788dd104a)) (q (w 0x3fc02b802500a6 0x692007c581002a 0x135c0a5855504ea 0x4c00b840d110a) (w 0x16040078411001a 0x692006c227025a 0x68434c80790172 0xecc1fa86ed125a))) (q (q (w 0x230446d888d00a6 0x5407f8057001a 0xe4096857b0b02 0xcc2bd81af06f2) (w 0x134a006c01100ae 0xca410a80cf0cb2 0x5ac29c816d01f2 0x3414380391842)) (q (w 0x2192006c0570022 0x119429e80ad0e76 0x3e116804110e2 0x460cc815f0041) (w 0x445fa800f0715 0x9443986a90fae 0x3e020865310e2 0x2522009c0490079)))) (q (q (q (w 0x6442528203017a 0xd3c29c852f032a 0x9400f8043069a 0x160443688730332) (w 0x3fc3298013001e 0x1fc0068057002a 0x343298013001e 0x5e02b801501fe)) (q (w 0x7632980c110e5 0x745c1803f10e5 0x3fc007858110da 0x194c00b80570026) (w 0x115a006c00d002a 0xa8c1d1400f8a7a 0x9dc35e82c9048a 0x5e2f08240802b))) (q (q (w 0x7600681891a09 0x2fdc2cd814b0349 0x1bb43bf8c630063 0x841c683b307ea) (w 0x1ffc3fc88011332 0x303c2f0880d1022 0x200c2c381031916 0x1040068ca71a12)) (q (w 0xb447b4033803a 0xa1c11f8c210052 0x23a410b88eb021e 0xb6020804f0c3e) (w 0x324425b853d12f5 0x10a029c0250086 0x2fd42a1897b096e 0x21cc436845100a6)))))) (q (q (q (q (q (w 0xc01286530176 0x15fc1b7802d0007 0xdbc5f8801d0066 0x6944a3808a8087) (w 0xeac16989d11312 0x1d0437b83f507f2 0x115c4b0853d0b22 0x2542029c02504ce)) (q (w 0x8cc25286390116 0x2de42a1897b096e 0x52c2f0844b034a 0x9411f8397028e) (w 0x17845bc4057803a 0x8a402980570052 0x6bc00e80410086 0x692029c0330afe))) (q (q (w 0xf8c15181431312 0x2b411f888d0212 0x115c0f989610a7a 0x19a202bc04104ce) (w 0x2ba004c5270012 0x14420f85bd19f6 0xc32028c23f05ee 0xa041c980db062e)) (q (w 0x199c2f5821f04d2 0x244f380510c72 0x1b7c4bc877913c6 0xfd437686ef0de6) (w 0x69448683b305be 0x52c2f0844b111a 0x244411f8397028e 0xc45fd40518afe)))) (q (q (q (w 0xecc1fa86ed0efe 0x31c6104031911a 0x2434018838d050e 0x2444028890b0bc2) (w 0x10c114805300ae 0x15fc0d7801d0082 0xad447140318066 0xeac16989d11312)) (q (w 0x1d0437b83f507f2 0x115c4b0853d0b22 0x14646d802504ce 0x112c44383b30011) (w 0xe5c01589790ef2 0xa439b8739047e 0x14427e88e7020a 0x10c114803111b6))) (q (q (w 0x15fc0d7801d0082 0xfc436402b8066 0x194c01588730063 0x10c114857f005a) (w 0xae019801d0082 0xac47c85e1187d 0xcc2bf80430452 0xe2015c01d0082)) (q (w 0x160c2bd8805004e 0x3401585831332 0x25e43bc8008804f 0x26242d2880c8013) (w 0x1bdc1fc82d319ae 0x258429e85910e82 0xa4408826708ae 0x26646538805004a))))) (q (q (q (q (w 0x15f40208c8b05d6 0x1fe400e85810a62 0x3600680270b0a 0x43c065401d81a2) (w 0x9e1b3857d00aa 0xd445580011101 0x1540df80ff041a 0x42c53d400186b2)) (q (w 0x1c42cc85170a22 0x3c400080a88053 0x22402e8041000e 0x1784014859304ca) (w 0x1cc2be8107004e 0x6cc1b38a9101c2 0x74020800d0186 0xb1427180588003))) (q (q (w 0x8e03880230272 0x2637680090ddd 0x1b7c291898f01f1 0x1bc3768009096e) (w 0xf0c0d283b307e6 0xe5c0a3814b0896 0x24440388005047e 0x2434061836f00ae)) (q (w 0x161408788c10046 0x15fc0d986b501da 0x55c12887748013 0xae1438147027e) (w 0xecc0d282df0155 0x242c01583c300be 0x2444011890d0012 0x76441888c100ae)))) (q (q (q (w 0xd64002836f021e 0x1ad42c280410366 0x32c006857f01da 0x3402a801d0002) (w 0x15ec2c183668003 0x2662000c00d0002 0xf7429e81091212 0x13c04181f908ae)) (q (w 0x1aa43eb400586ea 0x2602789990ca6 0x3bc3598a5d0341 0x57c435874110ca) (w 0x26643298bf5018a 0x22006c375009e 0x2fc41ba800d03de 0x1041bf82eb000a))) (q (q (w 0xdd402780b50c9e 0x13c2e980250002 0x2002c00106ea 0x20c02340098226) (w 0xbc5f3400d8002 0x9400f87d701de 0xdd4436886b009e 0x2e0c0f785810002)) (q (w 0xdfc253878d070a 0x13c4cc865310da 0x4b42c0800106ea 0x13c2e98005001a) (w 0x2e0a002c00106ea 0x194c00188730062 0x16141ba804f17e2 0x42c181890082))))))) (q (q (q (q (q (q (w 0x10dc53b4003800a 0x2ec024886d0fae 0x26645f8865317ea 0x15f4081805d009e) (w 0x2400083750afe 0x13c06580030af6 0x4cc000c00106ea 0x161b785ee8007)) (q (w 0x10400087c1002e 0x178411440098006 0x400287c0801b 0x2b439d87b6800b) (w 0x1f0413384570a7a 0x43e181a70f8a 0x1f4200bc0030082 0x1f143e080170022))) (q (q (w 0x346c00087c3034e 0xc02087ad000a 0x161462440058002 0x1f1400487cd000a) (w 0x160409340058002 0x1efc3e28c9d000a 0x17bc00080050b02 0x1f0403280010f82)) (q (w 0x1d43da40058002 0x1f0c3e086530042 0x15fc3d681030fa2 0x142bd857d0f7e) (w 0x2bda004c0010f72 0x197c3bf86390eee 0x1f342cd85c717f6 0x14f42c9803704ca)))) (q (q (q (w 0x38401380290bc2 0x1743e580090366 0x1f443e1857f0f7a 0xf42be87bf0206) (w 0x15ec000800300da 0x43e08065000a 0x11ec001c37b0003 0x260cd8bba800b)) (q (w 0x9ec61b8cff06c9 0x2c19b8c248023 0x5e1b680008017 0xfa200ec3810001) (w 0xbac11d8b9504c2 0x46002823f0022 0xbaa00fc7730c3d 0x14020801d0bc2))) (q (q (w 0x1cec007887e8047 0x2fc4002865302be 0x187c00e82eb0ba6 0x14001801f0082) (w 0x128412180ca801f 0x8c00e801105d6 0xec2c3861f00d6 0x10400780010e92)) (q (w 0xc4cc400f800a 0x3e0008387001e 0x104007801d0019 0x18bc30f400d800a) (w 0x1614006800106f6 0x41bd85d3001e 0x28c0c0400d8c3e 0xaf402283b90222))))) (q (q (q (q (w 0x5c0a382870036 0x3e00280010486 0x23c133804d0161 0x502008c0050082) (w 0x30841d181370756 0x140a8865f04be 0x1bdc63d401784ee 0x5c28085910e82)) (q (w 0x54420880150b66 0xbac13b818702ee 0x279c00285870082 0x1ac1bd801d0022) (w 0x115200ac00d0002 0x409080f30202 0xea40954017800a 0x196c1be401b800a))) (q (q (w 0x6c100804b002e 0x1402082eb04ee 0x5e006800100d6 0x1fcc00b803b0ae9) (w 0xbac13b8187002a 0x1ac1bd8587003a 0x140208001001a 0x21ec3bc8b46802b)) (q (w 0x2ec5fa87390fae 0x642c88653035e 0xbac008817f13ce 0x5406480df003a) (w 0xdec02780050082 0x56000800d00d6 0x61c4bb80211305 0x161c01180970032)))) (q (q (q (w 0x44128804f071a 0x348411b827706f6 0xbac000806b07a2 0x1040068015003a) (w 0xf4411b8157000a 0x10400a801d05d6 0x34000806b000a 0x1ac00785d28023)) (q (w 0x44475800d0002 0xdec075400d8b0e 0x36008800d0002 0x34007c3870001) (w 0x2e671800a801b 0x403582ef14e5 0x13740f0833c8023 0x14110823b05ea))) (q (q (w 0x342c0800100d6 0x2c2f08bba802b 0x5e0068581003a 0x4400685810c5d) (w 0x2c001861f002e 0x174c0068581003a 0x22001c61f0006 0x40358003002a)) (q (w 0xf82001c00d0b02 0x8540c082b90a72 0xba40a24009800a 0xd0c60d80090222) (w 0x40358005050e 0x2c9a004c00d0b02 0xc004804f0ca6 0x1ac32980628017)))))) (q (q (q (w 0x2c004804f0002 0x342c0826d0006 0x174c0018009009e 0xe0018009009e) (w 0xdec004c6530025 0xc00080050c3e 0x24027400b801e 0x10441bb80f08013)) (q (w 0x15ec0008007028e 0x2c00480050006 0x1e0028003007a 0x45f8851b0149) (w 0x2c001857b000a 0x1a000c00706ea 0x805501b2 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h40 h59 h92 h95 h107 h115 h119 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088312 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3970 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z827,Z1659,Z2793⟩,⟨⟨Z314,Z4050,Z314,Z314⟩,Z1059,(R u98 Z1948 98),Z3318⟩,⟨⟨Z521,Z4129,Z521,Z521⟩,Z1223,Z2223,Z3637⟩,⟨Z706,(R u124 (R u92 Z1436 92) 124),(R u127 (R u111 Z2422 111) 127),Z3895⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),(R u98 Z1740 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z340,(R Z4068 u107 107),Z340,Z340⟩,(R u82 Z1109 82),(R u40 Z2017 40),Z3439⟩,⟨⟨(R Z564 u107 107),Z4159,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1262,Z2276,Z3716⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1494 u95 95),Z2539,Z3911⟩⟩,⟨⟨⟨Z173,Z4012,Z173,Z173⟩,Z960,(R u98 Z1829 98),(R u124 Z2994 124)⟩,⟨⟨(R Z401 u104 104),Z4086,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1156,Z2096,Z3500⟩,⟨Z626,(R u18 Z1305 18),Z2331,Z3764⟩,⟨Z784,Z1516,(R u124 (R u115 Z2678 115) 124),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),Z1898,Z3177⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,(R u98 Z2152 98),Z3591⟩,⟨Z654,(R (R Z1362 u28 28) u31 31),Z2364,Z3830⟩,⟨Z806,Z1545,Z2745,(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),Z2800⟩,⟨⟨Z318,(R Z4054 u107 107),Z318,Z318⟩,Z1069,(R u40 Z1959 40),Z3325⟩,⟨⟨Z529,Z4134,Z529,Z529⟩,Z1227,Z2230,Z3651⟩,⟨Z716,(R u124 (R u92 Z1440 92) 124),Z2435,Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3995 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z912 82),Z1751,(R u59 Z2928 59)⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,(R u82 Z1119 82),(R u40 Z2021 40),Z3460⟩,⟨⟨(R Z590 u28 28),Z4166,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1273,(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨(R u111 Z759 111),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3917⟩⟩,⟨⟨⟨Z186,Z4018,Z186,Z186⟩,Z964,(R Z1850 u104 104),(R u124 Z3003 124)⟩,⟨⟨(R Z405 u104 104),Z4094,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3536⟩,⟨Z632,(R u82 Z1319 82),Z2339,Z3793⟩,⟨Z788,Z1529,(R u124 (R u115 Z2682 115) 124),Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,(R u40 (R u34 Z1906 34) 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z472,(R Z4114 u107 107),Z472,Z472⟩,Z1200,(R u98 Z2160 98),Z3602⟩,⟨Z660,Z1381,Z2369,Z3854⟩,⟨Z814,Z1551,(R (R Z2752 u119 119) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3980,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),Z2805⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,Z1075,Z1997,Z3335⟩,⟨⟨Z541,Z4140,Z541,Z541⟩,Z1232,(R u124 Z2261 124),Z3670⟩,⟨Z720,Z1455,(R (R Z2458 u47 47) u64 64),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,Z922,(R u115 Z1782 115),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z352,Z4078,Z352,Z352⟩,Z1129,(R u40 Z2029 40),Z3465⟩,⟨(R u92 Z610 92),Z1282,(R u111 Z2306 111),Z3741⟩,⟨(R Z771 u95 95),Z1503,(R u98 (R u82 Z2587 82) 98),Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z982 18),Z1866,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2126 34),Z3543⟩,⟨Z638,(R u92 (R u82 Z1329 82) 92),Z2355,Z3803⟩,⟨Z792,Z1534,Z2700,Z3939⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,Z1038,(R u40 (R u34 Z1917 34) 40),Z3222⟩,⟨⟨(R Z509 u66 66),(R Z4119 u107 107),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1212,Z2174,Z3616⟩,⟨Z670,(R u92 Z1425 92),Z2375,Z3861⟩,⟨Z818,(R (R Z1627 u28 28) u31 31),Z2762,Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3985,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z891 18),(R u98 Z1735 98),Z2898⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,Z1100,(R u40 Z2013 40),Z3375⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,Z1236,Z2267,Z3686⟩,⟨Z724,(R (R Z1473 u31 31) u61 61),(R (R Z2487 u104 104) u128 128),(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,Z949,(R u40 (R u34 Z1810 34) 40),Z2965⟩,⟨⟨Z380,(R Z4082 u107 107),Z380,Z380⟩,(R (R Z1151 u31 31) u55 55),Z2065,Z3493⟩,⟨Z620,Z1287,(R u111 Z2315 111),Z3759⟩,⟨Z780,Z1509,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3925⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z999 82),Z1881,(R u124 (R u92 Z3112 92) 124)⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,(R u34 Z2137 34),Z3574⟩,⟨Z650,Z1341,Z2359,Z3813⟩,⟨Z796,Z1539,(R (R Z2724 u55 55) u61 61),Z3945⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,Z1052,(R u34 Z1924 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,Z1216,Z2185,Z3620⟩,⟨Z695,(R u124 (R u92 Z1429 92) 124),Z2380,Z3874⟩,⟨Z822,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2783,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3971,(R u1 Z11 1),(R u1 Z11 1)⟩,Z828,(R u34 (R u1 Z1663 1) 34),Z2794⟩,⟨⟨Z315,Z4051,Z315,Z315⟩,Z1063,(R u98 Z1950 98),Z3319⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,Z1224,Z2224,Z3639⟩,⟨Z707,(R u92 Z1437 92),(R u127 (R u111 Z2424 111) 127),Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),(R u98 Z1742 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z342,Z4069,Z342,Z342⟩,(R u82 Z1113 82),(R u40 Z2018 40),Z3451⟩,⟨⟨Z569,Z4161,Z569,Z569⟩,Z1265,Z2283,Z3719⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3913⟩⟩,⟨⟨⟨Z174,Z4015,Z174,Z174⟩,(R u115 Z961 115),(R u98 Z1839 98),(R u124 Z2995 124)⟩,⟨⟨(R Z402 u104 104),Z4089,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1158,Z2100,Z3505⟩,⟨Z628,(R u18 Z1306 18),Z2332,Z3765⟩,⟨Z785,Z1526,(R u115 Z2679 115),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u92 (R u82 Z1010 82) 92),Z1900,Z3197⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1196,(R u98 Z2154 98),Z3594⟩,⟨Z656,(R u92 Z1369 92),Z2365,Z3832⟩,⟨Z808,Z1546,(R (R Z2747 u119 119) u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),Z2801⟩,⟨⟨Z319,Z4055,Z319,Z319⟩,Z1070,(R u40 Z1962 40),Z3327⟩,⟨⟨Z530,Z4136,Z530,Z530⟩,Z1228,Z2232,Z3661⟩,⟨Z717,(R u92 Z1441 92),(R u40 Z2446 40),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),Z1764,Z2947⟩,⟨⟨Z348,Z4074,Z348,Z348⟩,(R u82 Z1120 82),(R u40 Z2025 40),Z3462⟩,⟨(R Z591 u28 28),Z1274,(R (R Z2300 u47 47) u61 61),Z3737⟩,⟨(R u111 Z763 111),Z1500,(R u98 (R u82 Z2577 82) 98),Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,Z1852,(R u124 Z3004 124)⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1178 u119 119),(R u34 Z2119 34),Z3538⟩,⟨Z633,(R u82 Z1323 82),Z2341,Z3794⟩,⟨Z789,Z1530,(R u124 Z2690 124),Z3935⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4037,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1025,(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z486,(R Z4115 u107 107),Z486,Z486⟩,Z1202,(R u98 Z2161 98),Z3613⟩,⟨Z663,(R (R Z1393 u95 95) u123 123),Z2370,Z3855⟩,⟨Z815,Z1552,Z2753,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2859⟩,⟨⟨Z329,Z4060,Z329,Z329⟩,Z1076,(R u111 Z1999 111),Z3337⟩,⟨⟨Z543,Z4145,Z543,Z543⟩,Z1233,Z2262,Z3680⟩,⟨Z721,(R (R Z1469 u31 31) u61 61),(R u111 Z2462 111),Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,Z934,(R u115 Z1791 115),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,Z4079,Z353,Z353⟩,Z1132,(R u40 Z2031 40),Z3467⟩,⟨(R u92 Z611 92),Z1283,Z2307,Z3745⟩,⟨Z777,Z1504,(R u115 Z2624 115),Z3922⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4023 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z986 18),Z1867,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,(R u34 Z2131 34),Z3553⟩,⟨Z645,(R u82 Z1331 82),Z2356,Z3806⟩,⟨Z793,Z1535,Z2710,Z3940⟩⟩,⟨⟨⟨Z288,Z4041,Z288,Z288⟩,Z1039,(R u40 (R u34 Z1918 34) 40),Z3223⟩,⟨⟨(R Z510 u66 66),(R Z4120 u107 107),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1213,(R u59 Z2178 59),Z3617⟩,⟨Z671,(R u92 Z1426 92),Z2377,Z3866⟩,⟨Z819,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2778,Z3963⟩⟩⟩,⟨⟨⟨⟨Z88,Z3986,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z333,Z4065,Z333,Z333⟩,(R u82 Z1103 82),(R u40 Z2014 40),Z3385⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,Z1247,(R u124 Z2268 124),Z3688⟩,⟨Z735,Z1478,Z2488,Z3908⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,(R u115 Z950 115),(R u40 (R u34 Z1812 34) 40),Z2972⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3495⟩,⟨Z621,Z1288,(R Z2327 u125 125),Z3761⟩,⟨Z781,Z1510,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1000 82),Z1886,(R u124 (R u92 Z3113 92) 124)⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1189,(R u98 Z2145 98),Z3575⟩,⟨Z651,(R u59 Z1356 59),Z2361,Z3823⟩,⟨Z797,Z1540,(R (R Z2726 u55 55) u61 61),Z3946⟩⟩,⟨⟨⟨Z308,Z4046,Z308,Z308⟩,Z1053,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z517,Z4125,Z517,Z517⟩,Z1217,(R u59 Z2186 59),Z3632⟩,⟨Z697,(R u124 (R u92 Z1430 92) 124),(R u127 (R u111 Z2411 111) 127),Z3875⟩,⟨Z823,(R u92 Z1644 92),Z2787,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3972,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z829,(R u34 (R u1 Z1666 1) 34),Z2795⟩,⟨⟨Z316,Z4052,Z316,Z316⟩,Z1064,(R Z1955 u104 104),Z3321⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,Z1225,Z2227,Z3641⟩,⟨Z713,(R u124 (R u92 Z1438 92) 124),(R u127 (R u111 Z2428 111) 127),Z3897⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z909 82),(R u98 (R Z1745 u66 66) 98),Z2912⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,(R u82 Z1114 82),(R u40 Z2019 40),Z3452⟩,⟨⟨Z572,Z4162,Z572,Z572⟩,Z1267,Z2294,Z3724⟩,⟨Z752,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3914⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u115 Z962 115),(R u98 Z1840 98),Z2997⟩,⟨⟨(R Z403 u104 104),Z4090,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1161,Z2109,Z3524⟩,⟨Z630,(R u18 Z1308 18),Z2333,Z3773⟩,⟨Z786,Z1527,(R u115 Z2680 115),Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u92 (R u82 Z1011 82) 92),Z1903,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,(R u98 Z2157 98),Z3595⟩,⟨Z657,(R u92 Z1370 92),Z2367,Z3847⟩,⟨Z811,Z1547,(R (R Z2748 u119 119) u125 125),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3977,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),Z2802⟩,⟨⟨Z320,Z4056,Z320,Z320⟩,Z1072,(R (R Z1984 u47 47) u55 55),Z3328⟩,⟨⟨Z531,Z4137,Z531,Z531⟩,Z1229,Z2236,Z3665⟩,⟨Z718,Z1447,(R u40 Z2450 40),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1769 u51 51),Z2948⟩,⟨⟨Z350,Z4075,Z350,Z350⟩,(R u82 Z1121 82),(R u40 Z2026 40),Z3463⟩,⟨(R u92 Z603 92),Z1277,(R (R Z2302 u47 47) u61 61),Z3738⟩,⟨(R u111 Z765 111),Z1501,(R u98 (R u82 Z2583 82) 98),Z3919⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z971 18),Z1854,Z3016⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3540⟩,⟨Z634,(R u92 (R u82 Z1325 82) 92),Z2343,Z3800⟩,⟨Z790,Z1532,(R u124 Z2691 124),Z3936⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,Z1027,(R u34 Z1911 34),Z3220⟩,⟨⟨Z497,(R Z4116 u107 107),Z497,Z497⟩,Z1210,(R u98 Z2163 98),Z3614⟩,⟨Z664,(R u92 Z1423 92),Z2371,Z3856⟩,⟨Z816,Z1606,Z2755,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1731 98),(R u40 Z2875 40)⟩,⟨⟨Z330,Z4061,Z330,Z330⟩,(R u18 Z1087 18),(R u111 Z2002 111),Z3339⟩,⟨⟨Z544,Z4146,Z544,Z544⟩,Z1234,(R u124 Z2265 124),Z3682⟩,⟨Z722,(R (R Z1470 u31 31) u61 61),(R u111 Z2465 111),Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z941 u51 51),(R Z1794 u107 107),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u40 Z362 40),Z4080,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1135,(R u40 Z2034 40),Z3488⟩,⟨Z613,Z1285,Z2309,Z3756⟩,⟨Z778,Z1506,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z997 82),Z1874,(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1184,(R u34 Z2132 34),Z3560⟩,⟨Z646,(R u82 Z1332 82),Z2357,Z3808⟩,⟨Z794,Z1536,(R (R Z2721 u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,Z1046,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z512,(R Z4121 u107 107),Z512,Z512⟩,Z1214,(R u59 Z2180 59),Z3618⟩,⟨Z692,(R u124 (R u92 Z1427 92) 124),Z2378,Z3868⟩,⟨Z820,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2781,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3987,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z902 82),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,(R u82 Z1107 82),(R u40 Z2015 40),Z3432⟩,⟨⟨(R Z560 u107 107),Z4152,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1248,(R u124 Z2269 124),Z3690⟩,⟨(R (R Z747 u31 31) u47 47),Z1479,(R Z2512 u51 51),Z3909⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u115 Z952 115),(R u98 Z1827 98),(R Z2989 u60 60)⟩,⟨⟨Z393,Z4084,Z393,Z393⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3496⟩,⟨Z622,(R u18 Z1293 18),Z2329,Z3762⟩,⟨Z782,Z1513,Z2647,Z3927⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u92 (R u82 Z1007 82) 92),Z1892,(R u124 (R u92 Z3117 92) 124)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u98 Z2148 98),Z3579⟩,⟨Z652,(R u59 Z1357 59),Z2362,Z3826⟩,⟨Z804,Z1541,Z2733,Z3948⟩⟩,⟨⟨⟨Z309,Z4047,Z309,Z309⟩,Z1057,(R u98 Z1937 98),(R Z3229 u128 128)⟩,⟨⟨Z518,Z4126,Z518,Z518⟩,Z1218,(R u59 Z2190 59),Z3633⟩,⟨Z701,(R u92 Z1432 92),(R u127 (R u111 Z2416 111) 127),Z3879⟩,⟨Z825,(R u92 Z1649 92),Z2788,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2799⟩,⟨⟨Z317,Z4053,Z317,Z317⟩,Z1065,Z1958,Z3323⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,Z1226,Z2228,Z3644⟩,⟨Z715,(R u124 (R u92 Z1439 92) 124),(R u111 (R Z2430 u107 107) 111),Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z910 82),Z1746,(R u59 Z2927 59)⟩,⟨⟨Z345,Z4071,Z345,Z345⟩,(R u82 Z1115 82),(R u40 Z2020 40),Z3456⟩,⟨⟨(R Z588 u28 28),Z4164,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1268,(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨(R u111 Z754 111),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3915⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R u115 Z963 115),(R u98 Z1841 98),Z2998⟩,⟨⟨(R Z404 u104 104),Z4093,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1167,(R Z2112 u107 107),Z3527⟩,⟨Z631,(R u92 (R u82 Z1316 82) 92),Z2335,Z3774⟩,⟨Z787,Z1528,(R u124 (R u115 Z2681 115) 124),Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),Z1904,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4113,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1199,(R u98 Z2158 98),Z3596⟩,⟨Z658,(R u92 Z1375 92),Z2368,Z3848⟩,⟨Z813,Z1548,(R (R Z2750 u119 119) u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),Z2804⟩,⟨⟨Z322,Z4057,Z322,Z322⟩,Z1074,(R u111 Z1995 111),Z3333⟩,⟨⟨Z539,Z4138,Z539,Z539⟩,Z1230,Z2241,Z3668⟩,⟨Z719,Z1453,(R u40 Z2453 40),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u115 Z1778 115),Z2958⟩,⟨⟨Z351,Z4076,Z351,Z351⟩,Z1126,(R u40 Z2028 40),Z3464⟩,⟨(R u92 Z605 92),Z1280,(R u111 Z2303 111),Z3739⟩,⟨(R u111 Z768 111),Z1502,(R u98 (R u82 Z2586 82) 98),Z3920⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z974 18),Z1860,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3542⟩,⟨Z637,(R u92 (R u82 Z1328 82) 92),Z2345,Z3801⟩,⟨Z791,Z1533,(R u124 Z2693 124),Z3937⟩⟩,⟨⟨⟨Z276,(R Z4039 u107 107),Z276,Z276⟩,Z1037,(R u40 (R u34 Z1916 34) 40),Z3221⟩,⟨⟨Z498,(R Z4117 u107 107),Z498,Z498⟩,Z1211,(R u59 Z2173 59),Z3615⟩,⟨Z666,(R u124 (R u92 Z1424 92) 124),Z2374,Z3857⟩,⟨Z817,Z1620,Z2756,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z890 18),(R u98 Z1732 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,(R u18 Z1095 18),(R (R Z2007 u104 104) u119 119),Z3341⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1235,(R u124 Z2266 124),Z3684⟩,⟨Z723,(R (R Z1471 u31 31) u61 61),(R u111 Z2468 111),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z948,Z1799,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u40 Z369 40),(R Z4081 u107 107),(R u40 Z369 40),(R u40 Z369 40)⟩,(R Z1150 u31 31),Z2064,Z3489⟩,⟨Z618,Z1286,(R u111 Z2313 111),Z3758⟩,⟨Z779,Z1507,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4025,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u92 (R u82 Z998 82) 92),Z1875,(R u124 Z3111 124)⟩,⟨⟨(R u65 Z437 65),(R Z4103 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1186,(R u34 Z2135 34),Z3572⟩,⟨Z647,(R u82 Z1334 82),Z2358,Z3809⟩,⟨Z795,Z1538,(R (R Z2722 u55 55) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4043,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1051,(R u34 Z1923 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z513,(R Z4123 u107 107),Z513,Z513⟩,Z1215,(R u59 Z2184 59),Z3619⟩,⟨Z694,(R u92 Z1428 92),Z2379,Z3873⟩,⟨Z821,(R (R Z1630 u31 31) u64 64),Z2782,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3988,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z903 82),(R u98 Z1739 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z336,Z4067,Z336,Z336⟩,(R u82 Z1108 82),(R u40 Z2016 40),Z3434⟩,⟨⟨(R Z562 u107 107),Z4158,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1259,(R Z2271 u107 107),Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1490,(R u115 Z2525 115),Z3910⟩⟩,⟨⟨⟨Z172,Z4011,Z172,Z172⟩,(R u115 Z953 115),(R u98 Z1828 98),(R u124 Z2992 124)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3498⟩,⟨Z624,(R u18 Z1297 18),Z2330,Z3763⟩,⟨Z783,Z1515,(R (R Z2671 u51 51) u60 60),Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1008 82),Z1894,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,(R u98 Z2151 98),Z3589⟩,⟨Z653,(R u59 Z1361 59),Z2363,Z3829⟩,⟨Z805,Z1542,Z2736,Z3949⟩⟩,⟨⟨⟨Z310,Z4049,Z310,Z310⟩,Z1058,(R u98 Z1938 98),Z3317⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1222,(R Z2192 u47 47),Z3635⟩,⟨Z704,(R u124 (R u92 Z1433 92) 124),(R u127 (R u111 Z2418 111) 127),Z3881⟩,⟨Z826,(R (R Z1656 u95 95) u128 128),Z2789,Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
