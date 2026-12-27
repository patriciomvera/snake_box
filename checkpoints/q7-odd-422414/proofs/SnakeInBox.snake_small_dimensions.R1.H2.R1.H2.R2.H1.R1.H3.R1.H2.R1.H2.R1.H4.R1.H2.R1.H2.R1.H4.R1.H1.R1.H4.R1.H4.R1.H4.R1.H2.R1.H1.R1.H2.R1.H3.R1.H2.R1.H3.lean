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
private def s2574829 : Store4 := (node (node (node (node (node (lf 155655) (lf 1414163272303001642) (lf 3260709) (lf 138553095848026)) (node (lf 47830836387863) (lf 1876181) (lf 3482023) (lf 47830836387863)) (node (lf 18144022437905) (lf 1008925627771322520) (lf 138548935098396) (lf 18144022437905)) (node (lf 94569476931722) (lf 127558517047462) (lf 12214730806) (lf 94569476931722))) (node (node (lf 10134610055) (lf 68723839311925) (lf 3391803) (lf 138554706460786)) (node (lf 32437673631771) (lf 15906480331) (lf 86871082516496) (lf 32437673631771)) (node (lf 88521357631641) (lf 68725718605901) (lf 133051511095326) (lf 88521357631641)) (node (lf 1360112928808026126) (lf 7718330451) (lf 13087801408) (lf 1360112928808026126))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 3293509) (lf 112710479126669)) (node (lf 120409073885339) (lf 7584096273) (lf 85772107743256) (lf 120409073885339)) (node (lf 7084274890716363292816) (lf 139103322218709) (lf 1335402) (lf 7084274890716363292816)) (node (lf 133603213631667) (lf 712759) (lf 15033983072) (lf 133603213631667))) (node (node (lf 792713258540826760) (lf 581699) (lf 3514795) (lf 792713258540826760)) (node (lf 17044242358287) (lf 5839151175) (lf 86871887822876) (lf 17044242358287)) (node (lf 1482925) (lf 15101264032) (lf 1876014) (lf 1482925)) (node (lf 12282388631) (lf 3293443) (lf 868430) (lf 12282388631)))) (node (node (node (lf 1204359) (lf 103366643826858) (lf 3211559) (lf 133055940280416)) (node (lf 87421443301523) (lf 1646665) (lf 3252619) (lf 87421443301523)) (node (lf 53328528793617) (lf 1558296054712582170) (lf 102265185058846) (lf 53328528793617)) (node (lf 11879686315) (lf 1908905) (lf 12482797626) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 106115557187765) (lf 3277117) (lf 900812294652502150)) (node (lf 50031738724379) (lf 1504245711217672206) (lf 102264245534736) (lf 50031738724379)) (node (lf 88521357598865) (lf 68725987057693) (lf 12886237248) (lf 88521357598865)) (node (lf 35737416622097) (lf 134156727763122) (lf 123158187999296) (lf 35737416622097))) (node (node (lf 43433863553039) (lf 9298023808194401632412) (lf 3408207) (lf 43433863553039)) (node (lf 120407194820747) (lf 133605361344659) (lf 100065759117336) (lf 120407194820747)) (node (lf 352291) (lf 139103322218653) (lf 16912449571) (lf 352291)) (node (lf 4094074931) (lf 1711436585663037532) (lf 868419) (lf 4094074931))) (node (node (lf 3422773267) (lf 1663171) (lf 3342691) (lf 3422773267)) (node (lf 1288046537603203086) (lf 53332287348821) (lf 102265050841116) (lf 1288046537603203086)) (node (lf 1368103) (lf 1876069) (lf 16912449582) (lf 1368103)) (node (lf 12953510041) (lf 3514795) (lf 14630469718) (lf 12953510041)))) (node (node (node (lf 1335435) (lf 1548349) (lf 3457327) (lf 1876080)) (node (lf 100615985488019) (lf 58829979639883) (lf 3219847) (lf 100615985488019)) (node (lf 53328528777241) (lf 120960977617098) (lf 10603839518) (lf 53328528777241)) (node (lf 12685025453) (lf 1630361895557480490) (lf 119859250413626) (lf 12685025453))) (node (node (lf 5033385995) (lf 103916399665309) (lf 3440961) (lf 5033385995)) (node (lf 87421711769747) (lf 7583948873) (lf 9664315408) (lf 87421711769747)) (node (lf 123705863954577) (lf 123709890977997) (lf 639011) (lf 123705863954577)) (node (lf 106114751766673) (lf 13724904574675183108148) (lf 133053792796736) (lf 106114751766673))) (node (node (lf 43433863536647) (lf 175926223011888) (lf 3391835) (lf 43433863536647)) (node (lf 6862900449933387776138) (lf 7852499029) (lf 10201186328) (lf 6862900449933387776138)) (node (lf 1400995) (lf 9298167940976408625308) (lf 12885426222) (lf 1400995)) (node (lf 12685058227) (lf 139104664395965) (lf 16241942642) (lf 12685058227))) (node (node (lf 14161207443) (lf 630851) (lf 3359083) (lf 14161207443)) (node (lf 87971601793174) (lf 53332287234073) (lf 10469621788) (lf 87971601793174)) (node (lf 12282290311) (lf 958565) (lf 13087719478) (lf 12282290311)) (node (lf 1499289) (lf 3359007) (lf 868438) (lf 1499289)))) (node (node (node (lf 873787397950750854) (lf 33539064504349) (lf 3309875) (lf 16241279082)) (node (lf 10330573015638421454868) (lf 112163810721930) (lf 3539325) (lf 10330573015638421454868)) (node (lf 35736342700049) (lf 1810525) (lf 10604027934) (lf 35736342700049)) (node (lf 15906218125) (lf 130307430383788) (lf 12483166266) (lf 15906218125))) (node (node (lf 13624270987) (lf 139100906021021) (lf 3547567) (lf 13624270987)) (node (lf 102814874558611) (lf 7584096333) (lf 9664544784) (lf 102814874558611)) (node (lf 123705863938193) (lf 121510733455517) (lf 15033172003) (lf 123705863938193)) (node (lf 92487031301390908245950482) (lf 16980549845) (lf 704579) (lf 92487031301390908245950482))) (node (node (lf 79174434898054) (lf 12953559201) (lf 3244381) (lf 79174434898054)) (node (lf 103914654638235) (lf 14832836821) (lf 10201415704) (lf 103914654638235)) (node (lf 10773348927599370633250) (lf 123709890961569) (lf 704558) (lf 10773348927599370633250)) (node (lf 3691405351) (lf 139104060407996) (lf 14630469710) (lf 3691405351))) (node (node (lf 29139004497941) (lf 1745097) (lf 3539307) (lf 29139004497941)) (node (lf 1318945) (lf 15101272265) (lf 15369207836) (lf 1318945)) (node (lf 1450153) (lf 2007269) (lf 123157516910646) (lf 1450153)) (node (lf 1581209) (lf 3490079) (lf 123159932829786) (lf 1581209))))) (node (node (node (node (lf 548871) (lf 1414163272303001626) (lf 3309861) (lf 15369764960)) (node (lf 47832447000599) (lf 1026937276964864194) (lf 3539313) (lf 47832447000599)) (node (lf 35736342749209) (lf 1794139) (lf 10940039198) (lf 35736342749209)) (node (lf 1417261) (lf 1908841) (lf 133053121708086) (lf 1417261))) (node (node (lf 11208351879) (lf 68723839311917) (lf 3473723) (lf 11208351879)) (node (lf 50029859676187) (lf 15906611405) (lf 10939924496) (lf 50029859676187)) (node (lf 88521357631633) (lf 68725718605853) (lf 138549069316126) (lf 88521357631633)) (node (lf 1450033) (lf 134706483585203) (lf 12885540928) (lf 1450033))) (node (node (lf 1171471) (lf 139100905906333) (lf 3342661) (lf 1171471)) (node (lf 102815008776339) (lf 1728595) (lf 86871619387416) (lf 102815008776339)) (node (lf 8264866511433774596240) (lf 123709890928797) (lf 917539) (lf 8264866511433774596240)) (node (lf 133603213598867) (lf 205616325509174) (lf 1876035) (lf 133603213598867))) (node (node (lf 792721505079378060) (lf 614467) (lf 3539297) (lf 792721505079378060)) (node (lf 1288047087694594070) (lf 5839151127) (lf 10940022812) (lf 1288047087694594070)) (node (lf 1876141) (lf 123709823844512) (lf 868398) (lf 1876141)) (node (lf 100617260679318) (lf 3326211) (lf 917582) (lf 100617260679318)))) (node (node (node (lf 1335431) (lf 103366643826842) (lf 3309863) (lf 138553498501216)) (node (lf 87421443301511) (lf 860233) (lf 3309943) (lf 87421443301511)) (node (lf 53330676293663) (lf 1558295504352788506) (lf 105563719991326) (lf 53330676293663)) (node (lf 12684992683) (lf 1630362445917470794) (lf 13087752250) (lf 12684992683))) (node (node (lf 900812294652559497) (lf 106115557187757) (lf 3350935) (lf 900812294652559497)) (node (lf 32437673615379) (lf 6510207053) (lf 105562780467216) (lf 32437673615379)) (node (lf 106113677910169) (lf 68725718556701) (lf 1597475) (lf 106113677910169)) (node (lf 62126769446959) (lf 133605831098546) (lf 15369502784) (lf 62126769446959))) (node (node (lf 25840603750411) (lf 9298010295745849426076) (lf 3457359) (lf 25840603750411)) (node (lf 120409073901723) (lf 981901281160872082) (lf 102264782405656) (lf 120409073901723)) (node (lf 417827) (lf 139103053717661) (lf 16912769148) (lf 417827)) (node (lf 7852171315) (lf 1711436585663037500) (lf 1597546) (lf 7852171315))) (node (node (lf 5570453523) (lf 1728707) (lf 3178857) (lf 5570453523)) (node (lf 88521357615255) (lf 53332287348809) (lf 105563585773596) (lf 88521357615255)) (node (lf 30239724216359) (lf 827491) (lf 102266795671606) (lf 30239724216359)) (node (lf 1581239) (lf 3547567) (lf 15033172054) (lf 1581239)))) (node (node (node (lf 1597579) (lf 35738222026805) (lf 3506479) (lf 16242221170)) (node (lf 100615985488007) (lf 99739700883462732043010058) (lf 3375485) (lf 100615985488007)) (node (lf 35736342732817) (lf 120960977617050) (lf 10603905054) (lf 35736342732817)) (node (lf 15906250925) (lf 1941613) (lf 123157785346106) (lf 15906250925))) (node (node (lf 11476770955) (lf 139100906021045) (lf 3473729) (lf 11476770955)) (node (lf 87421711769739) (lf 7584096335) (lf 9664380944) (lf 87421711769739)) (node (lf 123708011454623) (lf 139103322218715) (lf 1335374) (lf 123708011454623)) (node (lf 106114751733905) (lf 16980549875) (lf 138551351017536) (lf 106114751733905))) (node (node (lf 43433863667727) (lf 175926223011872) (lf 3473755) (lf 43433863667727)) (node (lf 8043492070650799079562) (lf 14564368595) (lf 10201251864) (lf 8043492070650799079562)) (node (lf 1466531) (lf 1843297) (lf 548910) (lf 1466531)) (node (lf 1548469) (lf 139104597410012) (lf 16912449603) (lf 1548469))) (node (node (lf 12013756563) (lf 696387) (lf 3391851) (lf 12013756563)) (node (lf 87971601793166) (lf 15101272277) (lf 10469687324) (lf 87971601793166)) (node (lf 3288670247) (lf 1876195) (lf 12214452278) (lf 3288670247)) (node (lf 1581237) (lf 3408159) (lf 917590) (lf 1581237)))) (node (node (node (lf 2617368583) (lf 68723570860085) (lf 3326259) (lf 16912449642)) (node (lf 1269787) (lf 1679437) (lf 3383707) (lf 1269787)) (node (lf 53328528744465) (lf 68725987057755) (lf 15369224222) (lf 53328528744465)) (node (lf 1360113478899417126) (lf 1657386792527921200) (lf 133053390143546) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 139101174472885) (lf 3178821) (lf 11476885643)) (node (lf 120407060603027) (lf 7583932433) (lf 9664593936) (lf 120407060603027)) (node (lf 123708011454621) (lf 139103053766861) (lf 15033720928) (lf 123708011454621)) (node (lf 102816619602099) (lf 16980549813) (lf 1597526) (lf 102816619602099))) (node (node (lf 86871016292486) (lf 12953460897) (lf 3318163) (lf 86871016292486)) (node (lf 121506840682651) (lf 16443482325) (lf 10201464856) (lf 121506840682651)) (node (lf 1417385) (lf 15101296856) (lf 14630469678) (lf 1417385)) (node (lf 3691405335) (lf 1139544861982818492) (lf 15033172046) (lf 3691405335))) (node (node (lf 1237015) (lf 1876169) (lf 3285391) (lf 1237015)) (node (lf 18144022470681) (lf 123709622395033) (lf 10469851164) (lf 18144022470681)) (node (lf 1908905) (lf 1908963) (lf 12214640694) (lf 1908905)) (node (lf 864791196094234776) (lf 3522847) (lf 14630600794) (lf 864791196094234776))))) (node (node (node (node (lf 9518817198302440800262) (lf 1414163272302936090) (lf 3326245) (lf 15033253984)) (node (lf 47830836371463) (lf 1630279) (lf 3309941) (lf 47830836371463)) (node (lf 53328528793625) (lf 1558296054712647754) (lf 10603577374) (lf 53328528793625)) (node (lf 4094042157) (lf 1621353596925313064) (lf 138550679928886) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 68723839311901) (lf 3506491) (lf 7305658333200028598407)) (node (lf 32437539397651) (lf 14832738445) (lf 9664053264) (lf 32437539397651)) (node (lf 106113677910173) (lf 68725987057749) (lf 12214255651) (lf 106113677910173)) (node (lf 35737416622125) (lf 134156727894226) (lf 12885606464) (lf 35737416622125))) (node (node (lf 25840603766799) (lf 7084401006900703232156) (lf 3162443) (lf 25840603766799)) (node (lf 120407194820755) (lf 50033618231379) (lf 10939990040) (lf 120407194820755)) (node (lf 8265006124671490523280) (lf 139103322218701) (lf 1335408) (lf 8265006124671490523280)) (node (lf 6863008549520194945170) (lf 16376463576) (lf 1597541) (lf 6863008549520194945170))) (node (node (lf 792721505079361672) (lf 680003) (lf 3162467) (lf 792721505079361672)) (node (lf 1288047087694594062) (lf 12617969311018801217558) (lf 10469359644) (lf 1288047087694594062)) (node (lf 1876149) (lf 1859683) (lf 917550) (lf 1876149)) (node (lf 12282405017) (lf 3350935) (lf 16241279054) (lf 12282405017)))) (node (node (node (lf 1597575) (lf 103366643761306) (lf 3359023) (lf 1876074)) (node (lf 100615985504407) (lf 14564270217) (lf 3449251) (lf 100615985504407)) (node (lf 18143888220177) (lf 121510733439131) (lf 10603749406) (lf 18143888220177)) (node (lf 11611234445) (lf 1630362445917470762) (lf 12482887738) (lf 11611234445))) (node (node (lf 1812062219) (lf 106115557187741) (lf 3375425) (lf 1812062219)) (node (lf 32437673615371) (lf 7583948877) (lf 9664225296) (lf 32437673615371)) (node (lf 123705863954585) (lf 105180088500219139439820828) (lf 1335363) (lf 123705863954585)) (node (lf 62125695688721) (lf 2007157) (lf 12885770304) (lf 62125695688721))) (node (node (lf 43433863536651) (lf 9298023808193998979228) (lf 3424599) (lf 43433863536651)) (node (lf 120409073868947) (lf 1089987672217763986) (lf 105563317338136) (lf 120409073868947)) (node (lf 811043) (lf 139103053652125) (lf 12214255662) (lf 811043)) (node (lf 7852236853) (lf 1711436585662906428) (lf 917571) (lf 7852236853))) (node (node (lf 10403111059) (lf 1859779) (lf 3211625) (lf 10403111059)) (node (lf 88521357615247) (lf 53332287348761) (lf 10469531676) (lf 88521357615247)) (node (lf 30239724199943) (lf 860261) (lf 105565330604086) (lf 30239724199943)) (node (lf 12282306713) (lf 3383707) (lf 827478) (lf 12282306713)))) (node (node (node (lf 1335443) (lf 35738222026781) (lf 3522863) (lf 16913309820)) (node (lf 711652314142883974) (lf 99740291179273090748661770) (lf 3391869) (lf 711652314142883974)) (node (lf 53328528777233) (lf 120960977551514) (lf 119857371365406) (lf 53328528777233)) (node (lf 12684992653) (lf 68727060930667) (lf 15369453626) (lf 12684992653))) (node (node (lf 10403045515) (lf 103916399599773) (lf 3506497) (lf 10403045515)) (node (lf 102815008792731) (lf 6510206993) (lf 123154966773776) (lf 102815008792731)) (node (lf 88521223381137) (lf 123709890977949) (lf 704547) (lf 88521223381137)) (node (lf 105564995944616) (lf 16443662517) (lf 639043) (lf 105564995944616))) (node (node (lf 87420906365067) (lf 1441187618913386528) (lf 3490139) (lf 87420906365067)) (node (lf 8043618171440365453450) (lf 14832804051) (lf 119856968712216) (lf 8043618171440365453450)) (node (lf 1859747) (lf 6510321753) (lf 1597486) (lf 1859747)) (node (lf 2007221) (lf 139104597409980) (lf 16913031292) (lf 2007221))) (node (node (lf 14161240211) (lf 11953940565911115726914) (lf 3457387) (lf 14161240211)) (node (lf 87971601760398) (lf 123709622493337) (lf 119857237147676) (lf 87971601760398)) (node (lf 7046766631) (lf 1908965) (lf 12214517814) (lf 7046766631)) (node (lf 12953395353) (lf 3440927) (lf 16241279062) (lf 12953395353)))) (node (node (node (lf 9597689991) (lf 68723570860077) (lf 3522871) (lf 16241279088)) (node (lf 17044376608787) (lf 761933) (lf 83572547584016) (lf 17044376608787)) (node (lf 53330676293657) (lf 53332555816989) (lf 10604068894) (lf 53330676293657)) (node (lf 1360113478899417102) (lf 1990771) (lf 138550948364346) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 106115557073053) (lf 3195205) (lf 13624369291)) (node (lf 102814874558603) (lf 7584096329) (lf 133050571571216) (lf 102814874558603)) (node (lf 123705863905425) (lf 121510733389981) (lf 1335397) (lf 123705863905425)) (node (lf 133603213615283) (lf 942167) (lf 14630469699) (lf 133603213615283))) (node (node (lf 2214731791) (lf 106115489988768) (lf 3375457) (lf 2214731791)) (node (lf 121508719763613) (lf 5973401683) (lf 133051108442136) (lf 121508719763613)) (node (lf 1482921) (lf 123709823844512) (lf 15033172014) (lf 1482921)) (node (lf 3691307031) (lf 3162371) (lf 827470) (lf 3691307031))) (node (node (lf 17044108140563) (lf 1745101) (lf 3375473) (lf 17044108140563)) (node (lf 35736342749213) (lf 15101272217) (lf 10469900316) (lf 35736342749213)) (node (lf 1400875) (lf 1859783) (lf 15369420854) (lf 1400875)) (node (lf 1531963) (lf 3178789) (lf 14630649946) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 3162407) (lf 15033303136)) (node (lf 47832447049751) (lf 47834058006599) (lf 3342709) (lf 47832447049751)) (node (lf 35736342749201) (lf 1558296054712647706) (lf 100066161770526) (lf 35736342749201)) (node (lf 7315267629) (lf 1908937) (lf 105565599039546) (lf 7315267629))) (node (node (lf 84122371432583) (lf 95509714830349899516968988) (lf 3522875) (lf 84122371432583)) (node (lf 32437539397643) (lf 5302214671) (lf 100065222246416) (lf 32437539397643)) (node (lf 123705863954589) (lf 68725987057741) (lf 12215148598) (lf 123705863954589)) (node (lf 35737416622121) (lf 134156727894194) (lf 119859653066816) (lf 35737416622121))) (node (node (lf 43432789811215) (lf 9298023808194401697948) (lf 3244363) (lf 43432789811215)) (node (lf 102815008776331) (lf 133605361361107) (lf 10200924184) (lf 102815008776331)) (node (lf 319523) (lf 123709890863261) (lf 16241680498) (lf 319523)) (node (lf 8929043885775664726162) (lf 2072701) (lf 1876163) (lf 8929043885775664726162))) (node (node (lf 3422740499) (lf 811075) (lf 3309923) (lf 3422740499)) (node (lf 1288047087694561294) (lf 1777753) (lf 100066027552796) (lf 1288047087694561294)) (node (lf 1026919682631073954) (lf 13060808269526108487714) (lf 16241279022) (lf 1026919682631073954)) (node (lf 1499317) (lf 3482023) (lf 16912449614) (lf 1499317)))) (node (node (node (lf 1204363) (lf 102816283967642) (lf 3408175) (lf 917605)) (node (lf 100615582834823) (lf 1663051) (lf 3187075) (lf 100615582834823)) (node (lf 35736342732825) (lf 120410684874907) (lf 13087522846) (lf 35736342732825)) (node (lf 15906218155) (lf 1630362445917274154) (lf 12482953274) (lf 15906218155))) (node (node (lf 2885902347) (lf 139101174472891) (lf 3408193) (lf 2885902347)) (node (lf 50031738740763) (lf 6510207049) (lf 13087408144) (lf 50031738740763)) (node (lf 106113677910161) (lf 123709890978005) (lf 1597603) (lf 106113677910161)) (node (lf 62126769446929) (lf 68727329415253) (lf 12885819456) (lf 62126769446929))) (node (node (lf 25840603750407) (lf 1581121) (lf 3359067) (lf 25840603750407)) (node (lf 120409073868939) (lf 7852466261) (lf 13087473688) (lf 120409073868939)) (node (lf 1368227) (lf 8265136760400524181660) (lf 12482723886) (lf 1368227)) (node (lf 1482931) (lf 1711436585126035516) (lf 1597552) (lf 1482931))) (node (node (lf 12013723795) (lf 598083) (lf 3342697) (lf 12013723795)) (node (lf 720663361889681550) (lf 53332287332377) (lf 13087506460) (lf 720663361889681550)) (node (lf 10846928731713944436742) (lf 893029) (lf 12214362166) (lf 10846928731713944436742)) (node (lf 1499305) (lf 3424537) (lf 1876054) (lf 1499305)))) (node (node (node (lf 1597587) (lf 68723839311931) (lf 3162419) (lf 917610)) (node (lf 819738705199775878) (lf 120410282221707) (lf 3416479) (lf 819738705199775878)) (node (lf 53330676293661) (lf 120410617757850) (lf 123155906297886) (lf 53330676293661)) (node (lf 15906349229) (lf 139104127393965) (lf 12483117114) (lf 15906349229))) (node (node (lf 11476787339) (lf 139100906021037) (lf 3522881) (lf 11476787339)) (node (lf 120407194837147) (lf 7583948817) (lf 15369109520) (lf 120407194837147)) (node (lf 123705863938201) (lf 139103053766869) (lf 1335382) (lf 123705863938201)) (node (lf 1466419) (lf 139104664576181) (lf 1597518) (lf 1466419))) (node (node (lf 87420906365063) (lf 175926222913568) (lf 3539291) (lf 87420906365063)) (node (lf 1286173) (lf 16443416787) (lf 123155503644696) (lf 1286173)) (node (lf 434217) (lf 1585320401323098144) (lf 639022) (lf 434217)) (node (lf 1499191) (lf 139104597278908) (lf 704590) (lf 1499191))) (node (node (lf 14161436819) (lf 1679561) (lf 3506539) (lf 14161436819)) (node (lf 87421510402190) (lf 14564368537) (lf 123155772080156) (lf 87421510402190)) (node (lf 1384615) (lf 1941733) (lf 119858981978166) (lf 1384615)) (node (lf 1581225) (lf 3473695) (lf 16912449622) (lf 1581225)))) (node (node (node (lf 10134560903) (lf 68723570860061) (lf 3359035) (lf 16912449648)) (node (lf 17044376608779) (lf 14832738507) (lf 85771570872336) (lf 17044376608779)) (node (lf 53330676293649) (lf 68725718605909) (lf 10604118046) (lf 53330676293649)) (node (lf 1360113478899384334) (lf 7852679219) (lf 12885450816) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 139101174472877) (lf 3227973) (lf 13624500363)) (node (lf 120407060603019) (lf 7583899665) (lf 138548129792016) (lf 120407060603019)) (node (lf 123708011454609) (lf 139103053766813) (lf 1876131) (lf 123708011454609)) (node (lf 102816619585683) (lf 942135) (lf 15033172035) (lf 102816619585683))) (node (node (lf 6493974569610265067656) (lf 1597507) (lf 3490145) (lf 6493974569610265067656)) (node (lf 1302559) (lf 5973401623) (lf 138548666662936) (lf 1302559)) (node (lf 1876137) (lf 15101296800) (lf 827438) (lf 1876137)) (node (lf 1396146124410372118) (lf 3187075) (lf 1876046) (lf 1396146124410372118))) (node (node (lf 30238650343447) (lf 1876173) (lf 3457393) (lf 30238650343447)) (node (lf 53328528793629) (lf 14564270233) (lf 133051376877596) (lf 53328528793629)) (node (lf 58827831894059) (lf 1859751) (lf 12214681654) (lf 58827831894059)) (node (lf 33539064487963) (lf 3195173) (lf 133055537627226) (lf 33539064487963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be0d681af0aa1 0x6bc25281ab0955 0xfc624d83f0835f 0x126c2164623885a) (w 0x189e31182548c4b 0x10da314c0af01c5 0xfa421a443787d6 0x1032315c3f904ae)) (q (w 0xfc422e462d8936 0x107e24d841e8c5f 0x11f2206c6250819 0xfac1fd46318936) (w 0x18ce0d5825687f7 0x18d62fe831d09f9 0x18de208848107ed 0x39231cc21509f9))) (q (q (w 0x18f6085863b815e 0x142431fc17f0339 0x70c00c46418a0a 0x123c20b464382a6) (w 0x105e0ac81b907fa 0x39a322c21704a1 0x712323c10500fe 0x63c1ea4649839e)) (q (w 0x107c216464b8316 0x193e09980f48c9b 0x9d422c8489087d 0xecc1d4432d865a) (w 0x95431180e688b3 0x194e17d83608ca3 0x1956078808d0ae9 0x195e2dd85370031)))) (q (q (q (w 0x10d422fc46108bd 0x112e240844a8cb3 0x196e24a8497085d 0x117432ec49b089d) (w 0x10961f484248cbf 0xfcc210c4970841 0x109621284548cc3 0x62331c65d0925)) (q (w 0x62332c54b0baa 0x62294c5a10a52 0xa0a29dc53b0b82 0x10421a0c3450682) (w 0x10cc0cf841187ce 0x4c00b80d08ccf 0xa0c29f801881a3 0x9a413583108a7f))) (q (q (w 0x19ae0db82028cd3 0x19b61bb837907a5 0x15b2226c48d0899 0x144a337c5a50782) (w 0x62338c5070782 0x1052293c5710a4e 0xf042c2441587d6 0xcee19d82828ce7)) (q (w 0xfe224ac4970929 0x14dc0b343e987d2 0x10ec13a43f98bde 0xddc1bc83d48a6f) (w 0x18542a581668ceb 0x5641f284048a97 0x101604480f087cb 0xde41d346778186))))) (q (q (q (q (w 0x95233dc3730cf3 0xecc1d346598cb2 0x19fe33382548cfb 0xf12340c49708a1) (w 0x112c1fb46838766 0x85c10a85008d0b 0x13fc10a859a8d0f 0x139411285688d13)) (q (w 0x1a3631580e68d17 0x14ce2db85330031 0x1a3e0cf863701cd 0x11c2348c3e708fd) (w 0x5fc102449b8936 0x6a412b4693843e 0xe6c31884708d2b 0x18942384631871a))) (q (q (w 0x189632d825288e3 0x92a34bc49b0925 0x74c105424b83a6 0x10b41294699839e) (w 0x1a760bf81a08d37 0x1a7e0ce840d04a9 0xf761ef83dd0009 0x94a1efc497081d)) (q (w 0x193410246a18c9a 0xfae1f584268c9b 0x10ca160c2c10bc5 0xcea1f3c47f07ce) (w 0x120423a433b866e 0x11d60bf838e884f 0x11ca23fc49708e5 0x9ac18b43df87be)))) (q (q (q (w 0x123c222447384d2 0x10ee13a82930876 0x192222c13301e1 0x8bc1eb428d851a) (w 0x15940d484ba8903 0xe541e746a38356 0x1a9e19882828d4b 0x12aa354c21f09d5)) (q (w 0x1ab62d786ab856e 0xa0a357c12706bd 0x5fc2c346b185f2 0x1ad619786a68d67) (w 0x131626784c50031 0xf3a35bc1d304b9 0x3ca1f6c3ed0926 0x1b432746b980aa))) (q (q (w 0x70410746bb81e6 0x1afe115820c8d7b 0x1b062f480a909e5 0x1b0e02a813101e5) (w 0x78a32cc65906ad 0xb6c1d246c58382 0x1b2609686768d8f 0xf12365c33307ad)) (q (w 0xa7c189417b82f6 0x204071429f862e 0x1b3e0e083aa8d9b 0x39224bc49707e5) (w 0x4fc1af46d18cc2 0x1b3433082048da7 0xf414c46d58142 0x94a01ec3130622)))))) (q (q (q (q (q (w 0x32c1054313844a 0xc141f6844e8daf 0x113e1ca838a87db 0xa0a228c49708a1) (w 0x1ac217ac2fb05ea 0x28c18442f385e6 0x28407144978522 0x18c00e80288d63)) (q (w 0x197c1ab401d80ca 0x7041d3465f860e 0x1b6e05b80f28db3 0x159236ec2110419) (w 0x8e427246df8566 0x110e22182748473 0x38a370c13d06c1 0x10dc189462f8c5e))) (q (q (w 0x107621c841c8dc7 0x153a21cc21f0405 0x1b96108821f0412 0x1292373c0f906bd) (w 0x10fc13a46e9856e 0x1bae1d983d2887f 0x1292376c0af040d 0x1bbe15b835f0272)) (q (w 0x9d2378c1f10601 0x8e42a744418882 0x115211cc0af0146 0xd407a445588c2) (w 0x4fc252446181e2 0x9ac16546f38aa2 0x71e0a981c68597 0xb320c0c1510301)))) (q (q (q (w 0x54c0e242cd84d6 0xe661bb8398838b 0x1922134c2690531 0x98c14a429982a6) (w 0xa4e1318292852b 0xec21c2c36d0709 0x52c0dc43b186e2 0x5be0a3816e8373)) (q (w 0x105a0a6c14d06cd 0xf8400243678296 0x161f1800487c3 0x5621f1c3fd02b1) (w 0x10040ac43fd87fe 0x566201815887ff 0xf0a13ac43d04e9 0x12341f743c38916))) (q (q (w 0x1006247846487df 0xff2201c48f080d 0x124413a43fd8922 0x101e244843e84eb) (w 0xf821ffc47b07fd 0x116c22043e188b6 0x106e215841a882f 0x62002c42b0009)) (q (w 0x55400c414f829e 0x5460a8801882ab 0x620a9c1530031 0x14f400c442b8a5a) (w 0x10fe2818018887b 0x62220c5470031 0x138c00c445b8a8a 0x11ee2a0801888cb))))) (q (q (q (q (w 0x59a00cc4a30031 0x440b3400b8016 0x5600a81668023 0x5320b3c52f02cd) (w 0x5520a6c36b04ce 0x97c215415584da 0x10f62e2843c8857 0x10fa0b3c5c702cd)) (q (w 0x1744220443f8a1e 0x116e2e7845a8883 0x11ea232c4ef08c9 0x12bc00c447b8b96) (w 0x122607d86d48033 0x10e2245c0770595 0x2c0a944398152 0xc641af448d8022))) (q (q (w 0x124610a8252891f 0x602251c03b0301 0x83c257c20b0316 0x140e007807509c7) (w 0x4e425280470aad 0x20407386b109ca 0xb54363452d81f2 0xe9c16b83aa8a5f)) (q (w 0xaa434280e485af 0x14bc1bd83c48a7b 0xd6a16dc2d905b6 0xb6c2b0855505e6) (w 0xb6e2aa85610506 0xe622a0c4510615 0x113a2a2c3d7032e 0x88c1f245478d2e)))) (q (q (q (w 0xf3c33183088447 0x155610f83230152 0x1586049809102a9 0x1ba22e2c323092d) (w 0x1a161b086498262 0xf3c02382250de5 0x19741fd849301ca 0x1414051849708ae)) (q (w 0xd8407c83950d0a 0x15941a384e50632 0x155c2b182db06b6 0x15340e086e4808f) (w 0xe3c1e083cf02fa 0x155421384930a9e 0xc8c24b84530cba 0xd9422744978522))) (q (q (w 0x13941a386ee8d0b 0xe542ac84970d2f 0xd7a24bc5630aca 0x1532363c3470272) (w 0x60236ac1c10782 0x83c11586e5806e 0x1a12374c0f30416 0xb2c22983ab084e)) (q (w 0x1ba404d80c30612 0x153c19183030daa 0x15642b183950aaa 0xf3c37184988d0b) (w 0x1a142a88225021e 0x9f41ac82fd098e 0xd7c2b183950646 0x19242b2804705b6))))))) (q (q (q (q (q (q (w 0x14142b182910aca 0xb6c34b82db092e 0x1a6a023c5570aca 0x1b44102449787e2) (w 0x1a1616183a88c93 0x8e434bc49701c5 0x154407c82110102 0x129415b85568473)) (q (w 0x8e428286d18262 0xd7c17e84c704b2 0xecc1eb856506b6 0x11c2b483450ab2) (w 0xadc2b2404785b6 0x8e636984a50aae 0x139410b80c10a9d 0x8e2272c31304a6))) (q (q (w 0x10b427242398662 0xc5404d86cd07e2 0xf2c1d683a489cb 0x4e4227868b06ca) (w 0xfcc252847f092a 0xa7c04d86cd056e 0x1b562b4839501f2 0x12be0e084af0d79)) (q (w 0xf2c20082d10a6d 0x5341438217079e 0x1254226844f05ca 0x14b41f983f508fe) (w 0xe5414d85530abe 0x12bc2a742878102 0x1b54161830f050e 0x139414782970aae)))) (q (q (q (w 0xf042a686d10a0a 0x15a42b1839d0aca 0xd6c173835f01f2 0xd6c17e84c70662) (w 0x8e619882390aa2 0xa1e07c84970d99 0x141406581e70489 0x15441e0854d050e)) (q (w 0x26c17e84c704b2 0xd7c1ad821101b2 0xa841cb83d7062a 0x156411c86eb0766) (w 0xb6c023855b0662 0xe5414883ec808f 0x159c1de855881b3 0x96622883068473))) (q (q (w 0xf4a143c05701e9 0x26c18a42a18a8a 0xc8c18342db851e 0xd3414142e58146) (w 0xe541e4430f8696 0xfd61d683a687db 0x832200c1710d89 0xf44105444d845e)) (q (w 0x1d416643d18752 0x1dc28142cd862a 0xfd61b283f488a3 0xa0a12cc25901c5) (w 0x95a19cc33d0672 0xbdc141433d886e 0xb3418842f785fe 0xbfe10b8254859b))))) (q (q (q (q (w 0x8241068073038d 0xc4631283cc838f 0x1572257c3870789 0x70410544c78dbe) (w 0xed40de83a889cb 0xe9424583a68a07 0x131c1c380468917 0x1a2c18845058472)) (q (w 0x3e409c813f0aa2 0x15a415b84a506c2 0xbe428283c5075a 0x159411c84c7008e) (w 0xc4418c835a8623 0x131c11c804705f2 0xc441d984ae8623 0x8e4263804705f2))) (q (q (w 0x8e619c8314808f 0xec213cc279069d 0xb3c188c417090a 0x7361e783c9039a) (w 0xe2a092c12504b9 0x24407842938526 0xd3e2128204859f 0xd02023c0470aad)) (q (w 0x10961b0835f05f2 0xc1a242c19307a9 0xacc2b944a58152 0x141615b84a6898f) (w 0x14b62c082b30af1 0x160229bc2b70ae5 0x10340ce44c7898e 0x2ac05680048a8b)))) (q (q (q (w 0x153e11082528a9b 0x154610b864d05fd 0xd0e1a383430505 0x83a109c21304a5) (w 0x149a0e8c20d03a2 0x2c2be80150022 0xb4e16982ca8aaf 0x3ca2adc2d90d4d)) (q (w 0x157e05a855d824e 0x158e06380c30a4d 0x8222abc57d0aad 0x16022b2c20d00e6) (w 0x28c07245698a0a 0x1bc01081528c4b 0x1a2e326825482a7 0xe3a353c2b70969))) (q (q (w 0x32407943df87be 0x1036206819a8da3 0x1b56003800f012d 0x1b6236fc39707b1) (w 0xadc25446e38766 0x168a374c58d0953 0x1bce2d486ef8566 0x1bd602480530941)) (q (w 0x1bd428880450961 0x1bde0d5868c8deb 0x16ba37cc22509ed 0xacc28b46f38de6) (w 0x17aa37ec5110df7 0x14b42b946ff8566 0x144405084f08a5b 0x28427e47018b1a)))))) (q (q (q (q (q (w 0xd5a381c5990a3e 0xf042f447058652 0x19cc2fb47078aee 0x1bf637e851e8ce7) (w 0x175a384c2b30a21 0x1c362f9870b8566 0x1c3e2d180530a15 0x1442388c0cb041d)) (q (w 0x4421f4713856e 0x146c00a851b0016 0x1c5e15b84a08e2b 0x168a38cc0150a51) (w 0x1c6238dc4ab056e 0x1c662d5800b0022 0x1c7606180c70a51 0xa1a38fc1d30411))) (q (q (w 0xb5416547218252 0x1c9603981e28e47 0xb020e7c1cf0e3d 0x4b407a42b5856a) (w 0x176415985fc8583 0x1c9e234814c8e3f 0x12ea377c6ef0b5d 0xa7c13447298566)) (q (w 0x32c1064269862e 0x3cc01b820c853f 0x54c105472b818e 0xecc1ea415381e6) (w 0x54e39581528e5b 0x1a12395c2a30731 0x1a9c3034685875a 0x1ca425846a78bb6)))) (q (q (q (w 0xe3215ac6a7056a 0xe5428e46a786ca 0xf5439583d68e53 0x1cbe09f83608e57) (w 0xf561dd823307a9 0xc22398c2910a29 0x9041eb47338522 0x5bc0ab81b88483)) (q (w 0x1a41f0840b0832 0x67410082050036 0x10b4316841f0336 0x81200dc17f04a2) (w 0x18b420f819d005a 0x94400d842d005b 0x5fc016401b82fe 0x55e0bf838c805b))) (q (q (w 0x91e12381610491 0x9260488725059d 0x175a205c2910c35 0xd8220cc4d105da) (w 0xc0b7472585ea 0x11ac236840304ea 0xe1b68175070a 0x6ce0d881b30aad)) (q (w 0x1c9213ac33506bd 0x14c2b94403868e 0x11b6098835e88d7 0xc0613b827d0601) (w 0x1c82246c0150919 0x19a401e45578116 0xc461b88310807b 0xd5a1b8c1670919))))) (q (q (q (q (w 0xa442aa448d88be 0x1cd605882ce8e43 0x13aa1c6c3950719 0x23407847378222) (w 0x1cee14883908e73 0x1cf617286630799 0x82a39fc06d0415 0xadc2f244a38946)) (q (w 0x55225ec61d097a 0xdcc0058011002a 0x6ee0dd83708e83 0x443a1c015029d) (w 0x1c4c250474582ce 0x27c04e80048e27 0x27e0e08208813b 0x1a1618386850799))) (q (q (w 0x1d023a3c3bd0a25 0x1d023a4c1f703e6 0x9423a5c1e703de 0x11441d4474d8cce) (w 0x54005815088a3 0x4400585328e9f 0x13d2299c5df002a 0xf7c31f45df8142)) (q (w 0x2bc2ef43df82fe 0x21c03f84d28bbf 0x15ac0bf857e810f 0x54005853a8ea3) (w 0x2bc27047538022 0x28c27447558152 0x132404085748eaf 0x18dc31d4087810e)))) (q (q (q (w 0x4400c4759833a 0x1d4e30187528033 0x175a147c28f071d 0x1d762f2875b877a) (w 0x9723afc0530551 0x84078412f825e 0x1d8e0d582548ec3 0x176a1c2c1750709)) (q (w 0x14c347476580a6 0xec420d84868d1f 0xf5a0dcc1cb0372 0x17dc2f484f3067e) (w 0xefc1e085f48763 0x121e17e83608837 0xdd41e24767825a 0x6bc2d7437586f2))) (q (q (w 0xe540ab41af8d46 0xd1c2dd82f48d47 0x1cf217ac5ef09e6 0x97239ec2250646) (w 0x4b432947698362 0xc261a78308825b 0x12ca1a7c3bf0ae9 0x17607c805d00c6)) (q (w 0x105a1dfc13301e5 0x8841114653864a 0x3cc05986568443 0x54e0a980f08447) (w 0x1dae19383250885 0x10ea329c3270ca5 0xc6c19383250566 0x10bc24a86a5057a)))))))) (q (q (q (q (q (q (q (w 0x10c02e443b84aa 0x1016058840480bb 0x3923b6c0af0a25 0x1ae23b7c51300a6) (w 0xb6c1c840b38166 0xb6e20f849b040a 0x94a056c0ad07b9 0xbf41b143dd886e)) (q (w 0x13cc363872486c7 0x41c07e85eb0966 0x16ec2f780f90216 0x1b0235cc10309a6) (w 0x3ba360c09b0aba 0xb2a044c0890162 0x21a077c3ab05ae 0xadc259472583f2))) (q (q (w 0x1a123b9c5f30ee3 0xfe2342c4950d02 0x4ec1af423d847a 0x1dd605084f3066a) (w 0x97435b81f70479 0x1984074423d8276 0x17a235bc2050cc3 0x175a3bac0af0eea)) (q (w 0x7e42694777856e 0x1dee1d983d68ef3 0xfe23bec1f707f1 0x764100477f847e) (w 0x17ca3c1c19b0f03 0x107c3c147858356 0x10b432247838c5a 0x1e14322c2170f06)))) (q (q (q (w 0x15d42c785f102fe 0x1e1e2d285f70ab2 0xf2a3c4c17f0be1 0x17ca1fac15707ea) (w 0x8040db83f5072a 0x103c210847f092a 0x1a8c2f943f58bee 0x108c2348427029a)) (q (w 0x76435b82010a9a 0xfd40d0816d03ba 0xe742fb85350b72 0x11a602985d687eb) (w 0x163c2ac85f107ea 0x191c3bc43f58aea 0x2b22a6c41307d2 0x198410340ab8156))) (q (q (w 0x7640b583e30156 0x3a2055c16d03ba 0x682056c1ff03b6 0x17b42dc80ab0a9a) (w 0x8742ba85590a6a 0x15641fa84690436 0x1e243c3858f0bee 0x106c2f585590b1e)) (q (w 0x682074c5130aea 0x1adc21181dd0822 0x2b410341db840a 0x103c209842107d2) (w 0x87410d80ab0342 0x17b42dc846903b6 0x144c3ba85750a6a 0x3a42fb85590f12))))) (q (q (q (q (w 0x17ca055c58f0f0e 0x1c342f540ad8d4a 0x76e179836081d3 0x76a0ffc35f0662) (w 0x7c02f421b868e 0x6b404b81950966 0x17cc32786bb0496 0x10c11e825d03f2)) (q (w 0x4cc0cd81a10346 0x3a43c385f102fe 0x17e2ac858f0156 0x124c04bc48f0159) (w 0x125404b40ad883e 0x8040ec805f081e 0x5fc09985f7015a 0x3a43c385750be2))) (q (q (w 0x17e2ac858f0156 0x13cc04bc21b06bd 0x17bc02f821f015b 0x4cc2c785f70b76) (w 0x17e05580e90f0e 0x1e143c1842d04a1 0x15d4055c5f102fe 0x15d4055858e8437)) (q (w 0x11da055c5a50ab2 0x134c0ab811d091a 0xd9417382f70be2 0xcfc1c3848b078a) (w 0xc641a5830f069a 0xecc396877b0726 0x106c2f585bb0bde 0x2ac10a84f30422)))) (q (q (q (w 0x15642ba858f0b4a 0x3dc28940ab80be 0x10c04d807b01c2 0x87611d877e81c3) (w 0xd5a11dc23f0e91 0x117c17381a100ba 0x11e423b83c5082a 0x55c0c98199070e)) (q (w 0xb541c983990506 0xf5c39683190546 0x19f41d483650476 0x5fc1d985bb0bde) (w 0xe4c396405d8be2 0x8ee1b2823b02ae 0x8ec1d280770531 0x6dc1008423084e))) (q (q (w 0x17c2f8817f0766 0x1e0211ec5590b1e 0x17411d847907d6 0x17c40bf823d0cfa) (w 0x17c2f580ab0aea 0x15d420d858f0ab2 0x13c02583e0847b 0x58403b81c48097)) (q (w 0x8ec1cc867d074a 0x1cb43bd85f10546 0x8442ac858f0766 0x13e055805f047a) (w 0x12cc09787250a25 0x3840ce81a3035a 0x6dc0ec805c81c3 0x10740ef405d8836)))))) (q (q (q (q (q (w 0x17ac02e820701c2 0x10542f8817f07d6 0x15d420d804f08f2 0x8f4108805f0be6) (w 0x3862c785590156 0x89c05380a507c1 0x2960ac83ff0852 0xec405781250a25)) (q (w 0x5ac052821909e6 0x17410380e102da 0xe641f581830326 0x17c4151847902fe) (w 0xecc396877b009e 0x14d42f685b90836 0xf1c2ac85750b1e 0x2ac12785eb00be))) (q (q (w 0x144a027c23d0422 0xd24279405d810e 0x29610882150ef6 0x163c20d85a50436) (w 0x13c02f85590aea 0x13cc0938096814f 0x2ae2dd85ef042a 0xe5c1a082f3095d)) (q (w 0x8741fc872d0ef6 0x16ec2f781f303ee 0x29c027805f0766 0x17e09f8424809f) (w 0x13e2ba804f0835 0x1a12053c6370339 0x2bc335831b015e 0xb421d838e81c3)))) (q (q (q (w 0x10b424d817f072a 0xb610b81ab04aa 0x802035c06b0371 0x10b4319412582fe) (w 0x5b61dd872a82d7 0x60e1cd833d0905 0x1a120e2c0530c75 0xa3c16641d98646)) (q (w 0x1b2c1ec83b90726 0xa4423a41df8666 0x3cc09884b2840f 0x1a7c04d80430092) (w 0x154210cc2170aa2 0x175c3c482190eda 0x17a42f985590356 0x16942c785f701d2))) (q (q (w 0x12cc09881fe8433 0x19c1cf81b883ff 0x144c05086b10406 0xd7c19684b30262) (w 0xb4414e828b056e 0x1a941e5839b0632 0xfc420f84950d22 0xbfc216842f0866)) (q (w 0x13c0eb85ed0b72 0x175c181821706a6 0x3a410c85f1072a 0x17cc2fb858f0b4a) (w 0x19c0d5855880cf 0x812033c5f30b4a 0x14c20f85130d82 0x95434f842d0086))))) (q (q (q (q (w 0x144c02987588373 0x5fc2eb81b90156 0x16942c785590be2 0x1562055c5e901d2) (w 0x2ac2d281b98f0a 0x866153838e8157 0x144a10dc13d06bd 0x17bc029804903fe)) (q (w 0x11fc0ef41ff8b76 0x1a7c2078211014a 0x5fc2eb81ff0c7e 0x16942c785590be2) (w 0x6e4055806701d2 0x4b426940678b4a 0xcc42798283021e 0xd82052c335065e))) (q (q (w 0x17bc05240ab85ea 0x29635c85130b76 0x19a096c11309e5 0x1d320dcc0e90dce) (w 0x9240b485f30356 0x2ac06b821501aa 0x118416080430ab2 0x75c2c7808d0caa)) (q (w 0x1ae428980f9009e 0x16940748067014a 0x134c08780ac814b 0x16ec2f781b9014a) (w 0x19c2d280f901d2 0x83c0c5824c80cf 0x18dc0d040a58416 0xb8c31740ab81ce)))) (q (q (q (w 0x962056c65f06ae 0x2b605682dd05be 0x160a06ac0450ca1 0x3520dcc3c1077a) (w 0xf042bc40d58352 0x7fe1e0858083bf 0x130a105c46b0a0d 0x39a041c0870106)) (q (w 0x89e040821d80a6 0x8ee0b380110e9d 0xe6a11ec3b30915 0x10dc34a424b87ce) (w 0xa3e251820884b3 0x1260d480490d3d 0x67a14ec19100c1 0xa9e216862d03ba))) (q (q (w 0xb3627e82250c3d 0x189217ac03501a5 0x2bc056430f87f6 0x176405484f0815b) (w 0x5ae1f8816a865b 0x10dc319432f81c6 0x15ca198c35708c6 0x3ba1a3c5d70782)) (q (w 0x24069434b82aa 0x18cc1664009800e 0x5400c42cd84a6 0xc414a40198016) (w 0x95c153868c8063 0x5240a381a0852b 0xd36157876a854f 0xd4e13082630a79))))))) (q (q (q (q (q (q (w 0x5521c7c2b30b31 0xf042f9439782e2 0x178a1cfc5810733 0x131a1d8c5e1072a) (w 0xeee38683b98782 0x44005801508c9 0xe3e1c7858c87b3 0x44005801508b5)) (q (w 0xf8e1de85a487c3 0x1bb207fc0ff09d5 0x62411d43e782fe 0xfd605080e487d7) (w 0x160a0dcc1b9069d 0x115a0dcc1b90836 0x54077430f861e 0x5fc30b401586e2))) (q (q (w 0xc3c2e2434f8b32 0xffe15b84be861f 0x1da220ec3c107f1 0x108407044238456) (w 0x136c08e85ae81c3 0x42c08284cc8853 0x42c08e84c2820b 0xf8630883e08867)) (q (w 0x12ca097c1b1025d 0x620d8c4d30236 0x1c043664019896e 0xca427e443b89a2) (w 0x44427e43298c3e 0x2d4106446189b6 0x179c1d883ce88cb 0x11d604d86cc88d3)))) (q (q (q (w 0x1b12246c3710cf9 0x2bc30044a38042 0x2c3a144af8b3a 0x1caa008c01102ce) (w 0x18a427a4167890a 0x13e41ec44858d62 0x136c17685f287b3 0x12de02a86d085db)) (q (w 0xb3a143c093050d 0x75c04144bf818a 0x22609080888107 0x1cfa059c1230165) (w 0x70c228406f80de 0x35608380d48387 0x54211cc4730471 0x4ba228c0930122))) (q (q (w 0x6240c0412f8456 0x15363bb85f2898f 0x12ca2a8c3330915 0x9ac1d2454d8a9a) (w 0xd84146801c8b1f 0xa042a8866c803b 0xc6c1ab428d86f2 0x178415b84b88aa3)) (q (w 0x1024000816e8973 0x60a583fd06ce 0x41b5836f02ad 0x6840c281c902e6) (w 0x5fc31f83e7040a 0xfdc210847f0822 0x17ca0a5c0af07e6 0x190428e416f877a))))) (q (q (q (q (w 0x6161a4835e82e7 0x14520d0c43b0a21 0x7120e4c7550bbe 0x142a1b3c0530296) (w 0x12aa1b5c1050866 0x48c167411b8236 0xff6094867687cf 0x1332204c40d04a9)) (q (w 0x3fc285411b8236 0x45c08584e081ff 0x48439c40ff81fe 0x1cc03a83aa8243) (w 0x47c08e849c8757 0x146c08585aa881b 0x171621a82528877 0xc5209dc13b0309))) (q (q (w 0x199a0c2c297019e 0xe6a2efc6330356 0x20c02e45ed8356 0x20e089849c80bb) (w 0xf613e82c70079 0x9f60878119093d 0x1a92041c0830981 0x57c0fd449f844a)) (q (w 0x1a4c2b541fb82ca 0x17da312c57f09ce 0x13cc2f885f3093e 0x18de06386c28c5f) (w 0x13a2041c27d0105 0x81213ec4cb021e 0xadc24e46418d42 0x16cc1ca87208c8f)))) (q (q (q (w 0x13ac2d385ad0b46 0x1c5c28f464f8b5e 0x19160bf86448cab 0x136626c810f09f5) (w 0x13ac26680fb0a15 0x197e08184c081f7 0x1682214c2b30851 0x46425a46618206)) (q (w 0x14ea206c40d09ae 0xfc40e244b5823a 0x1cca333c047085a 0xfca331c6a50cc6) (w 0x1ca428f466b81c2 0x197e07e865e8cdb 0x113a103c395040d 0x85402446858522))) (q (q (w 0x2a410a83088d23 0x13dc07e85168d27 0x9e207fc0ff0b52 0x6ac128427984ee) (w 0x1a561c3834084a3 0x46e206811b0b51 0x138231cc6390b5d 0x3ec32f84c3021e)) (q (w 0x196e32d876281f7 0x542321c64309c5 0x27c272803b0172 0x1a8605c81548cbf) (w 0x1a82262c0b30989 0x196c35246a1817a 0x136c03f821c8cb7 0xfec15985810a3e)))))) (q (q (q (q (q (w 0x1bd40ce407f88c6 0x1ac609883608d47 0x14721f7c3ef0861 0x1d0424644318e62) (w 0x139401d809e891b 0x188e31187628077 0x141a2c7c26d0b1d 0x9202ec08700ba)) (q (w 0xed400a40258056 0x2a418440158916 0xc2606884728057 0xed607186290ead) (w 0xbbe17782f10885 0xbc61f8842d05fd 0x14c314c0810d19 0x7c426e468d8356))) (q (q (w 0x106c2c1868d0d6f 0x17d429085e50c3a 0x17d408186b68beb 0x11c290841b0b06) (w 0x17d60f585b08a43 0x1486290841b0b06 0x1ade29086b10979 0x89412481690cfd)) (q (w 0x6ac310810f0882 0x109427f804300aa 0xa1c36380f50ace 0x7ac2d884bd0262) (w 0x1adc17e82f309ba 0x106c2c185d10c26 0x18622d8c5210c3a 0x10b420f820502fe)))) (q (q (q (w 0x166c34485670ec6 0x13fc04d80c7021e 0x110430e80b30d86 0x23426e80930122) (w 0x12f4290841b0b06 0x106c2c185f50b62 0x29e05380e6840b 0x3c04a4441808a)) (q (w 0xacc2f244bd800e 0x81630e82050c12 0x26631983ef0131 0xd7a1f7c2ad082d) (w 0x8943b144038806 0x4ae09580f089bb 0x83a27fc0cb0629 0x292036c1bf00da))) (q (q (w 0x1aaa0dfc50307a2 0x73c0e343d180ae 0x73e0818226838f 0x140e05785410c75) (w 0xed624283b50b21 0x1b7a242c1030d99 0x3f42784521846e 0x1506108823504a6)) (q (w 0x17a2171c2e301c5 0x17422b3c5ff077a 0x16922c1c5bb077a 0x4b61148231025a) (w 0x13a0f4c1e9009d 0x166e033859183d6 0x155c05983fd0cad 0x155c31b865687fb))))) (q (q (q (q (w 0x16c62f585130d92 0x164421181f30ef9 0x16c4269459181f2 0x19c087811701fa) (w 0x1ac22d8c5910b4a 0x17bc2dd86c705e6 0x144a2e8c5b109e6 0x16442d285d10d72)) (q (w 0x134c1fe85128ba3 0x17442f5811d0216 0x19c2d285b109e6 0x22411140678b22) (w 0x13cc084851301f2 0x17ac0d884b3022a 0x8b4106408980ce 0xd401b8121009e))) (q (q (w 0x144c20280890cae 0x169408a84f30212 0x17ac0d884b3023e 0x7a201ac0f900ce) (w 0xd4045812b016a 0x4242d284f30a26 0x17ac08f81150362 0x134a01ac0670966)) (q (w 0x1194289408983ea 0xfac086810109e6 0x17bc0fc81f309a6 0x7ac02780670966) (w 0x22e07c825d02f2 0x13cc1fc810d0111 0x22c116812d0456 0x19c25981eb009e)))) (q (q (q (w 0x134c20184f28113 0x2242d281190226 0x3e403384b3006a 0x15fa01ac5ef0b76) (w 0x1cb2033c5f10782 0xe4c1ca85f7046e 0xfe41c181830113 0x22e01a817b078a)) (q (w 0x6d2084c0530529 0x175a085c15d02c2 0x4262ba80350212 0x175c0a981310ee5) (w 0x144c074804f0b76 0xc6431741158212 0x4c404b835f084a 0x17bc2dd82b70966))) (q (q (w 0x125407485d70be6 0xd41088255085e 0x22a090c1090a26 0xd1439582f302c2) (w 0x17bc2dd877b0766 0xc8c32d408b8be6 0x22c339812b844a 0x106c01a85f300ce)) (q (w 0x1c1c05a84f30aea 0x13c09081150196 0x19e07481090a26 0x2242fb83d507f1) (w 0x11a044c393072a 0xa141c0406780ce 0x112c1c582a906ca 0xfcc1fb816908fe))))))))) (q (q (q (q (q (q (q (q (w 0xbf402e821d0d1e 0x1692045c2b30bd6 0x42603380e983ee 0xbe42ad86d30ee1) (w 0x16ec2f982b30bd6 0x175c03385a50bde 0x14c148808a822b 0x1c1c2f980890bae)) (q (w 0x13c0238035022a 0x15d420d810901be 0xacc1ad85ea8117 0xfcc24a83c90632) (w 0x17cc04485d7043a 0x19cc1d6805d006a 0x22c34183c503f2 0x169402380df0212))) (q (q (w 0x13c2ba841b00ce 0xfe409787708117 0x144c2f985d70212 0x169402781f30116) (w 0x8ac1fc408b80ce 0x4bc3b741098452 0x67208ac0350ee2 0x26c106817d0432)) (q (w 0xfe40238089022a 0x126c2eb810903e6 0x120c23e841507f6 0xe242f980890736) (w 0x15d420d808b0706 0x17c403385a5009e 0x17cc0d580e880cf 0x17aa044c067008e)))) (q (q (q (w 0x12cc211813f0e16 0x13c0d581ad0b4a 0xfe42f9804700ce 0x74c14740678112) (w 0x106c03381bd02c2 0x1512027c575009e 0x19e0d5863300a6 0x71a044c2fb0dc1)) (q (w 0x22e0c481930e5a 0x100a074c16102d9 0x1d41654109826e 0x110a08ac2d5061a) (w 0x1242090c2e905d6 0x8dc1f0412d81fa 0xc8c27d41538466 0x4142d4416d8c36))) (q (q (w 0x5e60d5819a820b 0x98c133838b0b91 0x1ce03982f48307 0x1a8a0c4c3bd0cad) (w 0x40c082419b835e 0x4161b584d70a2e 0x6020d8c3bd0409 0x14820dac061031a)) (q (w 0xbb430341bd868a 0x187c0d585b2838f 0x7d637c85a883d3 0x6c210cc43b0c05) (w 0x88e1b985ef0916 0xfc405182e305c9 0xf3c33680a38cba 0xc8c216842f092a))))) (q (q (q (q (w 0x8ae1e382cc8453 0x70427281d30149 0xfc436683b50136 0x1384040822b085a) (w 0x3ec27384c109d6 0xf1c18181b10782 0x142c11282288457 0x16ba114c42d0146)) (q (w 0xf3c116c5ad072a 0xfb42d742858646 0x1d41d483ad0b5a 0x704272803b01a6) (w 0xa14108821f0b0e 0x15b428580a30926 0x35c19182290626 0x28e18181b10782))) (q (q (w 0x87e02383670b45 0x52e057814b01c9 0x16b41de83c1043d 0x5f435380ee843f) (w 0x704272809f0172 0x8c438c42298362 0x11d42664285851e 0x8a423c81f107f6)) (q (w 0x7bc142823509ca 0x16b410f85870382 0x13ac2b6850b045a 0x28c18181b10782) (w 0x18cc071851e843f 0x178a114c43707f6 0x27c0be838d0e76 0xc0c0e080ef06ca)))) (q (q (q (w 0x8b60d884e50172 0x8b430b832f0a39 0x1b1403d822908f2 0x3bc023815502e2) (w 0x139401d809b0172 0x6c40e08303046a 0x11c0f8822a8453 0x8a610f80a30452)) (q (w 0xc1c1ca84470061 0xb740e68407060a 0xacc15c82bd05d2 0x115c231849906ae) (w 0xf042bd856f077a 0x18cc02340318636 0x16040188437039b 0xf041148579043e))) (q (q (w 0x8b623580468457 0x21c09b8571012d 0xa161e0850702c6 0xa1411686f7008d) (w 0x141c273822b0b02 0x87c05183c10452 0x1bdc09b80868453 0xcf40188579012e)) (q (w 0x15f428385810356 0xc602383c10ae2 0x139c01883c10459 0x52018c3c10a0e) (w 0x1b6416b837903de 0x8ea00ac74b0382 0xc2043c1770d32 0xc0c0d88229002a)))))) (q (q (q (q (q (w 0x132a00ac21f0146 0x15ac2c6868d03e2 0xf042cc80470a12 0x59a00ac21f002a) (w 0x8c25140318766 0x1b40c5806e8047 0x21c3a086788147 0x5dc0e086bd0316)) (q (w 0x9ac367408783a6 0x27c037815102aa 0x1b4051818080df 0x21c272406d801e) (w 0xeaa043c1c103c6 0x1b40f1808706fe 0xdfc0f1406d8382 0x1cf428840a38382))) (q (q (w 0x17642d185e709e2 0x2f406380cf046e 0x10040a787450076 0x5dc043806d03d6) (w 0x1b3c161826b03c6 0xe9c0ea8379075a 0x1502051c1c10146 0x3f407183f1085a)) (q (w 0x26c2d184f10a22 0x8dc0e08235014a 0x2f603d81eb02c2 0x31c06580930695) (w 0x8dc11a80a5017a 0x1b40e081eb02c2 0x2f40f78532817b 0x121205ec0a303a6)))) (q (q (q (w 0x175c0d581030c56 0x178c2d1851109a2 0x1bc0478093008e 0x2f4272803b0136) (w 0xe92051c1eb0146 0x2c41f340bd8766 0x1be01d806e8163 0x22a071c3730519)) (q (w 0x189c072408b8322 0x1d02022c0450352 0x1cb209bc2370466 0x4dc14183d70546) (w 0x53e1d98389070e 0x13da09bc13707ad 0xf7c28441518152 0x5de04084d482cf))) (q (q (w 0x60610b866b0c79 0x186c30083670b39 0x140a0c8c5e70a46 0x18042ce861b0522) (w 0x18020d4c5e70a46 0x65c37541d58816 0x1d9428b41978ef6 0x147c02985e2843f)) (q (w 0x13a4112859c8453 0xedc120422b8d0e 0x8ee0918286845b 0xd5a120c42906ad) (w 0x5f439d4285869a 0x138407d8312851b 0xfbc23342958a16 0x1a14182814d058a))))) (q (q (q (q (w 0xa5419a85150522 0x124c21b865d0936 0x148c1d683ed0932 0x7c41c38683078a) (w 0xe7428c850d0512 0xa560f5851d0632 0xb0c04d81c1037d 0x155406c86630a12)) (q (w 0x13841488395044a 0xd041a185150a46 0xc64287851b0d6a 0xa5206cc1eb0a16) (w 0x144428e80d905f2 0x36628f85130ce2 0x6fe1e081f109cd 0x184c14ac3bd0bdd))) (q (q (w 0xd02071c34101c6 0xae61a484f909de 0x166a0bdc3b302f5 0x74c24642c3877a) (w 0x13c410a85a28597 0xb5e0bf85e085ab 0xbca0d9c1b3094d 0x6f40b1835b0b06)) (q (w 0xe84146820c837b 0x126c39983050136 0x18cc148842d0cba 0x16942f985f10ab2) (w 0xc6411b81b1006a 0x8140de81eb0eba 0x6f60de83330ace 0x6f404f818f0e59)))) (q (q (q (w 0x63404f418f846e 0x85424b418d832a 0x5ec1ba82ca832b 0x1934096417b8ef6) (w 0x45c266412d842a 0x13da0dec4c109ae 0xd0c357428d821e 0x22604486b48597)) (q (w 0x1b6a0bdc19702f5 0xc2a16ec0b70ec2 0x131c0da40af815e 0x17bc36c81b0836b) (w 0x14720d8c37306f2 0x1c4043416782ce 0x70436780ef00ea 0x146c07e84f880e3))) (q (q (w 0xf0402740758b56 0x14a2172c1d705c7 0x10f4215847b005a 0x1a0a175c66508b6) (w 0xd72176c17b0d2a 0xf0426942f58692 0xa1c39a84c485f7 0xc1417d84c8860b)) (q (w 0x93c0de843301f2 0x8120dec40d09ae 0xe8c24040e181c2 0x7ac0dc4115822a) (w 0xbee1d9864a8373 0x4c33a835905d9 0x8bc2b2813b01a6 0x34e0dc82fb0d7e))))))) (q (q (q (q (q (q (w 0x7ac045c08b04b9 0x8bc3bd413b845e 0x6e409d80d3060b 0x34e0dc83050666) (w 0x7ac06981330115 0xdfc012408b845e 0x3ac13c815506fa 0x4bc14f80c701da)) (q (w 0x1afc06d856502b6 0xa60148060804b 0x96c13c800900e6 0x36c0a1872d0332) (w 0x1dec08a80bd004a 0x4ec04586bf02b6 0x6e40fc82fb0412 0x1fc1a34009845e))) (q (q (w 0x53c1e282e706ae 0xc6433a8009066e 0xecc01280470b1e 0x1afc3bd8115017a) (w 0x82409d80f90116 0x8bc0dc81f905f6 0x13c04581df03d6 0xecc395400983d6)) (q (w 0x260dc8009045e 0x761b082fd0039 0x1102012c0310409 0x812018c1ad0202) (w 0xadc0d9406188b2 0x7ac1e085810ae6 0x1ce0f981eb009e 0x1fe07c80d906c5)))) (q (q (q (w 0x1fc07e81bf0069 0x19ba03fc0ff01f6 0x1fe07d807f03e2 0x161a045c1bd0999) (w 0x40c24e40d38c9e 0x41c26140db8942 0x81206dc0db0232 0xb1c10240eb8766)) (q (w 0x3f6164820481db 0x81207fc1c10409 0x1bac10241078d9e 0x4663628204822b) (w 0x81209dc52f0409 0x1b8c10241438916 0x55633e8204829f 0x81204fc09f0409))) (q (q (w 0x70c102415b8e5a 0x6ce3bd8204835b 0x812077c0ef0409 0xec102403d807a) (w 0x6e632f82048077 0x8120dec6430409 0x8f410241bf8d7a 0x2f605e82048383)) (q (w 0x8120e1c6830409 0x28c10241df89ca 0x7660ec82048147 0x812043c0870409) (w 0x1b4102406f80de 0x8e011820480db 0x812117c67b0409 0x65c10240d981b2))))) (q (q (q (q (w 0x8f62468204832f 0x812116c22d0409 0x604102418d831a 0x5ee0bd82048303) (w 0x812038c0710409 0x1fc102425b85da 0x226044821a80ff 0x13a102c6390b31)) (q (w 0x49c13a421b877a 0x4440fc84c884eb 0x1b9c088c57909ce 0x1cc0fb801c84f3) (w 0x44413c80f9054a 0x3e42b8857d03b6 0x121c264401d8222 0x74253810d00e7))) (q (q (w 0x7607c84e70222 0x15e407c810f00e5 0x139c00e856d022e 0x15402b8526803b) (w 0x15c42be809680e7 0x76296801d01f2 0x15c42be8139012d 0x129c29b85808223)) (q (w 0xae41ed41118222 0x5460a885f883b7 0xd213cc3bd0069 0x474146429f8782) (w 0xa3439b85a8851b 0x44c1ec428d8116 0x168a089c7190032 0x15435542a587a2)))) (q (q (q (w 0xa962d182a50a52 0x92e3b181ab0495 0x176a15cc1eb0435 0x4a415a42c78832) (w 0x8ac35485b28253 0xbb6059853e8593 0x185217dc4b70a7d 0x84410b821503b6)) (q (w 0x76e1bb837904f6 0x88e14083790445 0xdd2182c1ab0c21 0x10720fdc1fb05fa) (w 0xc1e0af816502c6 0xc3618381b10af9 0x6dc02381250c19 0x76c12a842d083e))) (q (q (w 0xa5411787190b2a 0x57c186816502c6 0x6dc1828046836f 0x58c0b2815f0e32) (w 0xbea0edc6e7036f 0x1d408984bf050e 0x58c0af827b02ca 0x88c2e3828104fe)) (q (w 0x76a03ac1b701f2 0x88c0fd8075066a 0x91419f814280eb 0xdcc0b283d30cea) (w 0xddc140816306f2 0xc1c2be4113852a 0x1cd414382ec8287 0x8642be84f90032)))))) (q (q (q (q (q (w 0x191407c8117023e 0x183402381ab005a 0x9ec2ca81130a96 0x170c1b4828104fe) (w 0x5940af87190b8e 0x184403a860302c6 0x50a00cc1430362 0x19a200cc01903d6)) (q (w 0x161a03ac0d1066a 0xa0a068c2c90456 0x6419d41138032 0x50e00c82f2823f) (w 0xce2005c0190015 0x64212415f8032 0x59600c82f682c7 0x6ea0d8c01906e1))) (q (q (w 0x6404b41b78032 0x6ee00c8238812f 0x4220edc0190d69 0x6400841098032) (w 0x7ee00c823c8023 0x96a10cc0190595 0x6402f42238032 0x6600c808880bf)) (q (w 0x10c07c80630235 0x10dc20a863f04ae 0x55c30384790356 0x16a402381930332) (w 0xf042bc81eb0e96 0x5942f581c106ca 0x3ac2e083c505b2 0x56c15183930c0a)))) (q (q (q (w 0xdec09d40898366 0x170404483870226 0x6cc0ad82a30b26 0x4ee11082528113) (w 0x11342cf86dd0ec5 0xe440be817f0b12 0x113c07285d30136 0x18b423f83e9085a)) (q (w 0x99c131840f0826 0x8dc0f781b082af 0x15bc106820f03a2 0x1b74328416583ba) (w 0x596226859f02ca 0x16d20c9c3c10b71 0x67c0b2809b06a6 0x6740be863f0b12))) (q (q (w 0x774001416582ae 0xfec23e80e70736 0xe5422784790936 0x55c0cf81650ba6) (w 0x9bc138826704c6 0x98c057415784e6 0xacc2df40af84ca 0x2a42ae84ec82cb)) (q (w 0x14c0ab41998136 0x32c060850d00fe 0x151c24f415789c6 0xcd42e984ed0b9a) (w 0x99c13183190666 0x64c2b781eb0b3e 0x6140ab419d8b92 0x6ac2e480a301fe))))) (q (q (q (q (w 0x64c2b781eb0b3e 0x4542e941578aa6 0xc3188393072a 0xe4423c841502f2) (w 0x6ac0ab858902fe 0x9bc138826704c6 0x15bc0f5859f04e6 0x17342e485530326)) (q (w 0x97c0ce835b0286 0x4562e685b502ca 0x17320abc0cb010d 0x26c0ef418582ca) (w 0x1154128830b0422 0x113c23c8477086e 0x1d2c0c2818f0ba6 0x98c2e480710aa6))) (q (q (w 0x7ac2cf826504ce 0x28c2e681150b7a 0x174a0cec1930ade 0x60c227839302b6) (w 0x173413382630b92 0x112c3af855282b7 0x4542de80af08a6 0x9842da819d0b12)) (q (w 0x5942da418384c6 0x6642de41658b9a 0x14340ce8589022a 0x56a0ccc1650306) (w 0x4c40b18097048e 0x114c21382b7095a 0x14340b281990616 0x99412f82630306)))) (q (q (q (w 0x6740c9856f03d6 0x17342da81150b7a 0x1b0c15b84ac82b7 0x3c439a80930856) (w 0x2a4276809b024e 0x2bc28682650616 0x10c15484490d02 0x9842e685b502b6)) (q (w 0x162408a85bd04c6 0x6140c9856f033a 0xef42dc40a98b6a 0x18a426b40a98152) (w 0x145c12781f1020a 0x8ec0598528815f 0x7bc00540f18162 0x2e435080ee822b))) (q (q (w 0x8d408a80ff0182 0x392077c09f0462 0x15c07b415b8c56 0x12ac080850a82cb) (w 0x133a06dc0db099a 0xe5a080c50f0cc2 0x77c03881190172 0x45201dc08f0076)) (q (w 0xd3c096408f83ce 0x13f42cc851f0136 0x2ec06285af019a 0x7ac1cf40b9808e) (w 0x3f413440b98172 0x2e60b780b9001e 0x2ee30381c70481 0x31609181270569)))))))) (q (q (q (q (q (q (q (w 0xd5a066c1f1073d 0x181c0e3863508c2 0x1604062873481fb 0xd3c02440c58732) (w 0x8142f184bb008e 0x7ac2d7810f03fa 0x33406284db09fa 0x18b434e8616822b)) (q (w 0x10c0b48253085a 0x4c407a8249008e 0x171422f80fd022a 0x2442d78205021e) (w 0x7f406684db03d6 0xe7c05c80c509fa 0x2441de80868087 0x17cc02185990186))) (q (q (w 0x12021c5f303fe 0x2a420340058152 0x31605484168173 0xc42066c0a90885) (w 0x2a400d40f58152 0x276054809c8037 0xb208ac0a90ca5 0x2a4025402d8152)) (q (w 0x48e05482ee8097 0xa12090c0a90241 0x3bc0df40a98152 0x4b60f5829881df) (w 0x165a078c1eb01e1 0x161c2cc859d0cb6 0x148c26e84e082d3 0x12bc29e41838a16)))) (q (q (q (w 0x7bc2a5418583aa 0x6e4060803a8327 0x7b42a5818b03be 0x1fc26f80ef03ca) (w 0x16cc06f85d50206 0x12c1e1403b83d6 0xfc4366807d02b6 0x7c421684df03d2)) (q (w 0x75c2a482530d2e 0x29404d81eb0b66 0x7ac07f8161046a 0x64a025c211008e) (w 0x187a025c04b03a6 0x7ac2d985e700ce 0x12c04f817d008e 0x30c1cb80708097))) (q (q (w 0x148c08c8087018e 0x31c05240678096 0x24c0378665046a 0x1f607f81eb0122) (w 0x152c03e815700cd 0x12c29181e703de 0x157c08e860a8097 0xdc04680a509be)) (q (w 0x83c043869908a2 0x7ac2d980ff0baa 0xde025803b0a46 0x24c26f82c10c15) (w 0x199408781170046 0x2d406380c30a02 0x12c01d8523006e 0x194201bc1eb0b66))))) (q (q (q (q (w 0x73c265403b80f6 0x59a025c58d0a12 0x80a033c4310cda 0x16b2017c201005e) (w 0x1d4239407d8d66 0x19a419f830880eb 0x19440c383ce81df 0x10b42a7822102b2)) (q (w 0x39c1f9849507e2 0x45e14b81ba8207 0x20c255810d09d5 0x55e15285ae821b) (w 0x5ec0e18387023d 0x84c1f280a882b3 0x6940d3842d08ba 0x14c113865107e2))) (q (q (w 0x13da0adc2170102 0xb840c24161867e 0x56a0b3c0df0352 0xacc2cc85430c1e) (w 0x616175804682b7 0x9720c3c1ab0035 0x166a012c23f004a 0xf042cd41938772)) (q (w 0xdb41b7839a8333 0x2a609180a8833b 0xd5409080c50205 0x150a062c2df05d2) (w 0x1a4a081c14702f2 0xccc0b04121863a 0x5860ca80e48247 0x182c10b866704a5)))) (q (q (q (w 0x5e62c985db0bf2 0x65c11681ef03f5 0x2b418c8635032b 0x8b40fd419f8b36) (w 0xc6418e819709e2 0x67c159859b015a 0x2b60f7871f071e 0x17e4303816b0389)) (q (w 0x11c05685930bb6 0x64c0cc8578815b 0x602056c0ad02d7 0x37c30f80470452) (w 0x94c070842e8303 0x60415985e7042e 0x2b40bc871f071e 0x58427e40ad8586))) (q (q (w 0x37c19f80e18e06 0x37c0af80e082c3 0x38606f80e082bf 0x56408f803d0de1) (w 0xa841598160823f 0x11c029811f04ee 0xacc0af411f81d6 0x16c05f811682bf)) (q (w 0x4d40328063004e 0xabc062815b09b6 0x12ec0d181a70082 0x38410b80490d3e) (w 0x150c307861f069e 0xa6c023805301be 0x57c01e81130566 0x47c2cd804700a6)))))) (q (q (q (q (q (w 0x9e056838f0586 0x118c15580c506ad 0x85c34f81a707ba 0x150c307861f069e) (w 0x1a6a01ec2b300a6 0x454233814d05b6 0x185c30f834f042e 0xacc01e83190c1e)) (q (w 0x47c0138289008e 0x2b41c782c30b36 0x5c0778184804f 0x1962006c00d0026) (w 0x4e18c833f05aa 0x4c0cb81e70a65 0x7bc17380470356 0xbc149401382b2))) (q (q (w 0x119c22381cb029a 0xc9408a80b901ea 0x11a41e582bd064e 0x10bc20f849b092a) (w 0x85c1d88253085a 0x17742f180130bce 0xb0c00680270bc2 0x2b418180df071e)) (q (w 0x87c0d580ae801b 0x37c303859b008e 0xf04296400d801a 0x9e006816a802f) (w 0x15ac2bf8367008d 0xb0c0cc85770ae6 0x284312402f83d6 0x82c1fa83f30842)))) (q (q (q (w 0xf62b584e701be 0x1d4402e80310991 0x17c17e84a70b02 0x44401e85850446) (w 0x1d4023859b0782 0xb0c01780df03d6 0xc62a8871e805f 0x7ac172802f0a59)) (q (w 0x160028726805f 0x1cbc36982f903b5 0x10614f801c807b 0x4b2017c1eb005e) (w 0x16e0aa80bd00ee 0x9602d80250e91 0xb9402dc1eb0a59 0x13ec21c85fa80bf))) (q (q (w 0x7ac17140638c36 0xf601e850480cb 0x15da03ac1eb0ae2 0xe542b980750e42) (w 0x15fc15c80250b0a 0x141c27381330b02 0x17c172856b0222 0x1bcc012c1eb005e)) (q (w 0xbd413c807e805f 0x42403f405f81f2 0x36c36380fa80eb 0x1de02f82fd0286) (w 0x1dc02f82fd0201 0x1de09c809680bf 0x1bba03fc127012d 0x52408140a1804a))))) (q (q (q (q (w 0x136c08784fc815b 0x39c31d8176815f 0x2fe1fa84c08173 0x13da03ec02500f9) (w 0x31608d853b0166 0x5ea06fc3dd08c5 0xa070c2d30e46 0xc8418f84090516)) (q (w 0xe54352817f0496 0x6ac28084f509f6 0xf34162806a81df 0x17ec031816d094a) (w 0x3600686fc80c7 0x942b680270a0d 0x34017402785ca 0x1632006c025004e))) (q (q (w 0xb54345402785ae 0x942c6832d004e 0xb40ca85e6805f 0x16342ee85e1005e) (w 0x15407b406b8356 0xc64163833080ab 0x179c009806b03e2 0x17742db85e1005a)) (q (w 0x28416180250b1a 0x4e15983bb008e 0x1902016c0c900a9 0x59411d809b0c72) (w 0x16bc1a7802d08b6 0x16040218599004a 0x11c00682e50026 0x2cc22d402d856a)))) (q (q (q (w 0xa4409084fd0476 0xb42fe8617069e 0x166401285af056a 0x4c2c085e30086) (w 0xb6023800d05ca 0xa8418c80df0175 0x16bc07581590602 0x173c04685e3004a)) (q (w 0xb942c0802d0586 0x1c1202ac013001a 0x13f402a861f01be 0x166401285af0c72) (w 0x34016808d038e 0x15600982e50b02 0x1542fe82910241 0xd3c15a80b309fa))) (q (q (w 0xb4049845b0c2e 0x166402185e3008e 0x9400985810b5e 0x6ca006c00d05ca) (w 0x85c10a860b0246 0x14e4302801b0422 0x1a2c12181508027 0x7bc10881d30ea6)) (q (w 0x15e401285a90112 0x164c302817f05ca 0xbfc2388206805b 0xb430540438356) (w 0x4c2fc86050086 0xb942ed85930586 0x16a430380470356 0x1c6a006c025001a))))))) (q (q (q (q (q (q (w 0xe402c4013804a 0x2dc36d82dd062a 0x1022016c127066a 0x5fc0d58187028e) (w 0x85431183f48073 0x444283820b09ce 0xb94012856d0ad6 0x14740e285fa8087)) (q (w 0x1a2c216817f07e2 0x13aa02ac1ab0ec6 0x142c266807d0912 0x2fa035c0250b0e) (w 0xd6a03ec22700a6 0x684025807d01b2 0x1ac3b1842d07e2 0x166c012822301a2))) (q (q (w 0x22600680470586 0x9410881b301a1 0xb6c0348004811b 0x1440bf81250d16) (w 0x1f40b9851d009a 0x107c0d0804b015a 0x1d8c21683f10c5a 0x76c046806b0356)) (q (w 0x1dc00c808905f2 0xb0c00680470b36 0xcd40f88140800b 0x10c012836106b6) (w 0x136002800d008e 0x134425880810881 0x1462548027804e 0xffa034c2270c8d)))) (q (q (q (w 0x94c17f82110366 0x14403483f1085a 0x76c3898069804e 0x4c02682f905fa) (w 0x166c0128005035e 0x1600680470586 0x16b2026c13d090d 0x142c38785a70296)) (q (w 0x1ae17280250b0e 0x9406880e30119 0x12c0e4805480fb 0x1f43b1842d07e2) (w 0x13404482f9005e 0x1ac0d5859b00ee 0x11c161800d000a 0x14417880b88097))) (q (q (w 0x1442026c6f50356 0x6440f8804d00ce 0x6ac2cd82e50446 0x34021800500d6) (w 0x11c02586f50586 0x13407181668087 0xbf4389802700d2 0x12c37a804305f2)) (q (w 0x166c002806b0356 0x1600680470586 0x192425d80770e05 0xd3c30f82170092) (w 0x16bc00682c30446 0x147c2f18599004a 0x9e00280470452 0x1dc00082050249))))) (q (q (q (q (w 0x66c10981a5034e 0x104421680a70156 0xfc41a786170842 0x2040e783f307ee) (w 0xbf42cd84db077a 0x16bc30782e5001a 0x147c2f18599004a 0x9c00280470452)) (q (w 0xbe40ed846c8003 0x1ac400040058d62 0x18c30d4027801a 0x125405680ef030e) (w 0x10bc316841f0cba 0x5a40698763085a 0x11b403e831901c6 0x1401382f90b36))) (q (q (w 0xb940128077008e 0x9e1618001001a 0x4c37480390971 0xb9411180d10087) (w 0x4006804704ea 0x12e01380250586 0x12c17c807d0085 0x341728275008e)) (q (w 0x10e01382c30002 0x129c27387510d21 0x15b42b581110ae6 0x2025c2e5004a) (w 0x166a026c00d00fe 0xffc0c380ef00c6 0x197424a80ad0dd2 0x10b4217862d083e)))) (q (q (q (w 0x134068802f0ec6 0x6bc17282230026 0xb0c0218047004a 0x7ea017c00d004e) (w 0x65c0d981ef03a6 0x85c0c3404d81c6 0x163429885e10bce 0x18c077405185ca)) (q (w 0x2b437483ff030e 0x18b420f865d092a 0x3443b1842d085e 0x4c02680510432) (w 0x12c01782f90b36 0xb0c0138043008e 0x400682e5004a 0xa44247802a8027))) (q (q (w 0x17f430b804702fe 0x1dc002820509fa 0x342cc80250262 0x9e00080130bc6) (w 0xd3c024807f0409 0x178c01384bb008e 0x9400080130b5e 0x85c2ea4001801a)) (q (w 0x172c1de8039017a 0x162c2e780470b36 0x4136826b0b42 0x3ea000c2e5004a) (w 0x412006c097090e 0x400e802503e2 0x3e4012800d05ca 0x474062400d8002)))))) (q (q (q (q (q (w 0xa3406b80b101e2 0x3e414381f10116 0x4c0f8811a8027 0x4e172801d004a) (w 0x1362013c0af0b5d 0x10b431680ad0036 0x34c13e81ab04a2 0x11c0b180d104f2)) (q (w 0x1404b81f1004e 0xb9400e80f9004a 0x9e000800d0026 0x3e400680970025) (w 0x434266402b8002 0x9c243802b0106 0x3e4012800d0026 0x85c00d400d8002))) (q (q (w 0xef405e85d50b96 0x9ac13680470356 0xb942c585cf0a56 0x401285a1006a) (w 0xaac0544001801a 0xa1c05984b4801b 0x4e07c811b0116 0x200dc1fd0001)) (q (w 0x33c00040258466 0xae0608000804f 0x2017c0cb0001 0x2d40004035818e) (w 0x10e06180008073 0x2024c2090001 0x3fc000404b841e 0x14611a8000809b)))) (q (q (q (w 0x202ac6770001 0x4640004063820e 0x1a62b1800080cf 0x2035c55f0001) (w 0x1c74000407d829e 0x2060db800080ff 0x2041c09f0001 0x4bc0004089835a)) (q (w 0x23621180008117 0x204bc0a50001 0x6f4000409f89c6 0x2960df80008143) (w 0x2054c4ff0001 0x6c00a40ab851e 0x6e0518000802b 0x2043c0870001))) (q (q (w 0x1b5c000406f80de 0x1b603680008147 0x2011c0230001 0x4dc00040ad831e) (w 0x2c60c68000815f 0x2038c0710001 0x1c4400040098012 0x2d60a980008167)) (q (w 0xa32000c0370001 0x1dc06d40138026 0x54383403781f6 0x1bfa03bc04f0ce6) (w 0x2de0b7875b077a 0x6ac029803b03c5 0x9438c85330022 0x2b404080ab0422))))) (q (q (w 0x7ac1f1401183d6 0x8841e5403b8436 0x5d4001846f075e 0x17b415882ad070a) (w 0x17dc29a83950bbe 0x120c24c819d0be2 0xec0d583bd067a 0x7bc00881d700a6)) (q (w 0x1d6c023821b016e 0x2d407483e08007 0xc0b7403b815a 0x1c5401280e88007) (w 0x25815a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138550747037810),(1,7717781535),(2,1013430325702025361),(4,2072769),(5,98967590600839),(6,1010265462141132823406800273433),(8,626465668708020739830689562655),(9,554655172791416352246323486753),(10,7084261361771176714272),(11,15033876567),(12,1013430325701976209),(13,12281856078),(14,12214255649),(17,100614911615090),(18,9335065911829781004318),(19,14698111115),(20,495229214649005789277230039174),(21,14698127515),(22,1013430323353198736),(23,14698143899),(24,12987489681336278122528),(26,10671579275),(27,8301908637060728815649),(28,10671595675),(29,1139534413065158768),(30,557139213525251020042451673142),(32,1490977),(33,10671579283),(34,19647258389713345988214801),(35,46),(36,12617924778),(37,11946770586),(38,12282388594),(39,1491030),(40,12684992669),(42,87971601784979),(45,15033966646),(46,100066162573335),(47,1139534413669056545),(48,139102315233394),(49,124258908299378),(50,1581111),(51,100616455241842),(52,819742553758810166),(53,123705729720462),(54,12282126450),(55,846777345394131058),(56,124259445170290),(57,6715330995445109481526),(58,68009235554801490525569057),(59,9298140903433712156704),(62,139103389016178),(63,864778550032515136),(65,103366375325810),(67,100615649935474),(68,16375767154),(69,106114483216529),(70,106114483224721),(71,12282331271),(75,9298023803246062305434),(76,279801047644815880327637680148),(78,15089589791726120427526),(79,11946639498),(80,873782999367336050),(81,120409141166239),(82,100616723710066),(83,14508844018487257410486286),(84,120960977551519),(87,1139544861378838696),(88,100616924930162),(89,120408470012063),(91,1835123),(93,106393737132207088109060175),(102,1837523629186318408),(106,2398346971400487747601),(108,1013431422797365278),(112,1139530566653329522),(113,1139534415615557826),(117,16980549746),(118,120410819158130),(122,4317051569790144544820),(126,12987516754065292984432),(130,1008911880251703329),(133,12886384817),(136,123707273224246),(148,123156108140697),(149,309519165923762277076183547933),(157,1012731670813146649328397598752),(161,123709622419650),(171,864778549428609088),(193,6490995052982603582574829605486622),(196,80273610948723),(217,139102986403954),(218,770195260403957896),(227,123155503775833),(230,175929444278304),(236,1032495794575179479080858001434),(250,8265006121920630620221),(261,819741997224288271),(269,1491059),(270,10551893420373096783894),(273,1139534415279964274),(293,34156139369243294849949728),(300,1950094375933706257),(308,120410617364618),(316,942113),(323,824246703410520199),(326,1008911880117485601),(334,6973648462321869226120),(339,166029410197518),(346,1835152),(358,11807051200046479826976),(359,824246703410593939),(369,1490999),(370,55),(391,309517351944682983435171766286),(404,1134992875521319005),(479,1013416029702013070),(504,3383583),(520,3481903),(543,711649014735487006),(546,1013416029702013078),(552,7158160953350030549130),(559,3514721),(566,123709823377553),(586,3416445),(591,114852565058373786924490781),(606,86871620378763),(622,96718677764131256539545629),(642,819734304602578998),(660,864771402066083904),(678,1179734),(683,87421443252359),(688,1022417731398590602),(692,100065222451254),(805,139104596893867),(808,19647258394216945615552526),(810,86871082917918),(813,309519165923766780676683456544),(822,86869808095262),(823,12886392896),(824,12215107614),(825,16912924796),(853,864770300876283968),(854,105562780590144),(865,1013397337668722827),(874,100065759912075),(882,11544125583),(889,15033958464),(893,1008893185533534238),(900,86869002690590),(906,810742502202261534),(924,824246703410593945),(931,10604142622),(933,15235211436),(945,11806425149670160719904),(947,15100797081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x122001c0030e8d 0x1944053821102fa 0x4ea024c07b03c2 0x10b422e800d034e) (w 0xc5c01f804a801b 0x9e4001404b84d2 0x1ce400981568007 0x4e07c80f3059e)) (q (w 0x3da02bc05701e5 0x153202cc13100b2 0x6243618081877a 0x162053c003016e) (w 0x29c00782cf0122 0x3e05b80030436 0x3c040813100ad 0x622007c003016e))) (q (q (w 0x2dc098821b050e 0xc0078043006a 0x7dc00540038102 0x21a005c1f30116) (w 0x874072807b0136 0x14c001801b008e 0x3e001801b008e 0x13a021c319015d)) (q (w 0x8443b14017802e 0x50c1a281b30b02 0x15e00180470446 0x15c33984dd0b01) (w 0x39c27383f1085a 0x19bc1e0820b0222 0x5c023804f00ba 0x2ea02bc6710082)))) (q (q (q (w 0x1f407581ef0086 0x117437981cd0036 0x15c00783f1085a 0x147a021c1050006) (w 0x15c00d80598df6 0x21a021c0430006 0x3419480490056 0x181c30780bb0062)) (q (w 0x10c00084db038e 0x1bcc0e682a708ba 0xfdc20883f1085a 0xc00d8053001e) (w 0x1640238057020a 0x3600180570036 0x3c1f8842d0399 0x4602f80108063))) (q (q (w 0x2542948027010d 0xa740da80828087 0x23c03380b1003e 0x10c003802302e2) (w 0x6c00a85a70d5a 0x44000806d0b4a 0x11c006850b03de 0xdc2d7800300ae)) (q (w 0x12f404f4011801a 0x7e001804d010e 0x542fe802b0599 0x17cc0f7803b0002) (w 0xfc42168003008e 0x3401b800f0062 0x3e02b8011003e 0x3d417380790131))))) (q (q (q (q (w 0xcac1ad83cb00f6 0xa2c156849500ce 0x10bc0b8865b0496 0x13840c1843f044a) (w 0x5428a802b004e 0x94000866d01b2 0x6c023851f03de 0xdc001806d0a3a)) (q (w 0x4402b801f001a 0x3600785130986 0xbe4071846d0d55 0xc2d785a30446) (w 0x2cc2288086801f 0x46001804d005e 0x1d2c070864b0165 0x1f407580610112))) (q (q (w 0x25a00ac003009a 0x13401780a303a6 0x79c03f8096803f 0x1c41bf80670126) (w 0x3c0ab806b003e 0x1bcc001806d009a 0x15a2007c00d0cde 0x5c1718573000a)) (q (w 0x11b42824005801a 0xc11182f901c6 0x4ac2c2401f8b02 0x139c2c08577003e) (w 0x742b9857f0222 0x14023800f05c6 0xa2002c00d002e 0x93413b815d0216)))) (q (q (q (w 0x3740a2801506a2 0x12c05480f301da 0x62c01f86e50066 0x4405980a3000e) (w 0x14026800d005e 0x5400640078006 0x7d40ec4015800a 0x3f415984f70bf2)) (q (w 0xb34217843508be 0x11c043809b0072 0xc000801b009a 0x3c0028007002a) (w 0x1d2c0384001801a 0x158401a80a50316 0x1c4000809300de 0x1c0018005001a))) (q (q (w 0xa3401c80128003 0x6002800d0002 0x62c01681d30499 0x4405980a30d86) (w 0x1e001804d005e 0x1d2c01a8051012d 0x24c037856103a6 0x1c4026837f00ce)) (q (w 0x340018015000e 0x24000c001000a 0x1e0328000800b 0x7dc0f9808d0e29) (w 0x1c2428b8655027e 0x2600085110a3e 0x139c187803d0aed 0x160415985790222)))))) (q (q (q (w 0x82c2b985850afe 0x140f58009000e 0x282002c001008e 0x11141df86d50042) (w 0x1e00081eb0006 0x26172805b0001 0x1c034800b0a09 0x1417285810ae6)) (q (w 0x104004800103d6 0x7c4000c00103d6 0x88a003c017000b 0x1c000800305fa) (w 0xaec16880cc8013 0x127c04e83cb057e 0x1142c08085072a 0x964112849901aa))) (q (q (w 0x15fc25384e70b0a 0xf04292857b0222 0x11c00c804f0cde 0x1dc00380010012) (w 0xc03a86710012 0x1600280070002 0xf04034807301e5 0xad400080550aae)) (q (w 0x40948005009e 0x1d9c0004007800a 0x40f88005000e 0x9b4000c00103f2) (w 0x1e1358000800b 0xb942b8800300c5 0x380050002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1469 u31 31) u61 61),Z3493,Z4132⟩,⟨Z519,(R u98 Z1742 98),Z3830,Z519⟩,⟨Z782,(R Z2271 u107 107),Z3960,Z782⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R u115 Z2644 115) u123 123),(R Z4046 u120 120),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1513,Z3591,Z4166⟩,⟨Z621,(R u98 Z1937 98),Z3897,Z621⟩,⟨Z804,Z2337,Z3978,Z804⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2926 59),Z4066,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1545,Z3639,Z288⟩,⟨Z654,(R u40 Z2031 40),Z3918,Z654⟩,⟨Z824,Z2367,(R Z4008 u117 117),Z824⟩,⟨Z1274,(R u63 (R u59 Z3037 59) 63),Z4086,Z1274⟩⟩,⟨⟨(R Z402 u104 104),(R u34 (R u1 Z1663 1) 34),Z3763,(R Z402 u104 104)⟩,⟨Z735,(R u59 Z2184 59),Z3940,Z735⟩,⟨(R u82 Z910 82),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4027 u87 87),(R u82 Z910 82)⟩,⟨(R u92 Z1370 92),Z3325,(R (R Z4109 u103 103) u117 117),(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u95 95) u125 125),Z3500,Z4138⟩,⟨Z539,Z1799,Z3854,Z539⟩,⟨Z786,(R (R Z2300 u47 47) u61 61),Z3965,Z786⟩,⟨(R u82 Z1103 82),(R u124 (R u115 Z2682 115) 124),Z4051,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1527,Z3602,(R Z191 u66 66)⟩,⟨Z628,(R (R Z1984 u47 47) u55 55),Z3902,Z628⟩,⟨Z808,Z2345,Z3988,Z808⟩,⟨Z1190,(R (R Z2961 u123 123) u125 125),Z4070,Z1190⟩⟩,⟨⟨Z310,Z1550,Z3682,Z310⟩,⟨Z659,Z2109,Z3923,Z659⟩,⟨(R u18 (R u1 Z836 1) 18),Z2371,Z4015,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1293 18),(R (R Z3198 u61 61) u64 64),(R Z4093 u117 117),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u65 Z1692 65) 98),Z3774,(R u1 Z423 1)⟩,⟨(R (R Z750 u31 31) u47 47),Z2224,Z3945,(R (R Z750 u31 31) u47 47)⟩,⟨Z917,Z2541,(R Z4033 u87 87),Z917⟩,⟨(R u92 Z1426 92),Z3337,(R Z4114 u107 107),(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,Z3540,(R Z4146 u120 120)⟩,⟨Z550,Z1866,Z3868,Z550⟩,⟨Z790,(R (R Z2323 u111 111) u125 125),(R Z3969 u103 103),Z790⟩,⟨(R u82 Z1113 82),(R (R Z2726 u55 55) u61 61),Z4055,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1532,Z3616,(R u1 Z212 1)⟩,⟨Z645,(R u40 Z2017 40),(R Z3906 u103 103),Z645⟩,⟨Z812,Z2357,(R Z3993 u103 103),Z812⟩,⟨Z1222,(R Z2989 u60 60),Z4076,Z1222⟩⟩,⟨⟨Z319,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3735,Z319⟩,⟨Z665,(R u34 Z2134 34),(R Z3928 u103 103),Z665⟩,⟨(R u82 (R u65 Z862 65) 82),Z2381,(R Z4019 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1319 82),Z3222,Z4098,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1715 34),Z3801,(R u65 Z447 65)⟩,⟨(R (R Z773 u95 95) u111 111),Z2241,(R Z3949 u103 103),(R (R Z773 u95 95) u111 111)⟩,⟨(R u115 Z963 115),(R u34 (R u18 Z2561 18) 34),Z4037,(R u115 Z963 115)⟩,⟨(R u124 (R u92 Z1430 92) 124),Z3460,(R (R Z4119 u107 107) u117 117),(R u124 (R u92 Z1430 92) 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1506,Z3560,(R Z4159 u117 117)⟩,⟨(R Z588 u28 28),(R (R Z1901 u103 103) u117 117),Z3879,(R Z588 u28 28)⟩,⟨Z794,Z2329,Z3973,Z794⟩,⟨(R u82 Z1121 82),(R (R Z2802 u117 117) u120 120),(R Z4061 u120 120),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1536,Z3620,(R u65 Z233 65)⟩,⟨Z650,(R u40 Z2025 40),(R Z3913 u117 117),Z650⟩,⟨Z818,Z2362,Z3999,Z818⟩,⟨Z1259,(R u124 Z3003 124),(R Z4081 u107 107),Z1259⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u92 Z1644 92),Z3745,(R (R Z349 u87 87) u103 103)⟩,⟨Z700,(R u98 Z2154 98),(R Z3935 u117 117),Z700⟩,⟨(R u18 (R Z900 u2 2) 18),Z2474,(R (R Z4023 u87 87) u107 107),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u59 Z1356 59),(R (R Z3227 u125 125) u128 128),(R Z4104 u103 103),(R u59 Z1356 59)⟩⟩,⟨⟨Z471,(R u98 Z1736 98),Z3809,Z471⟩,⟨Z777,(R u124 Z2266 124),Z3954,Z777⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 (R u82 Z2587 82) 98),Z4041,(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u124 (R u92 Z1439 92) 124),Z3465,Z4124,(R u124 (R u92 Z1439 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1470 u31 31) u61 61),Z3495,Z4134⟩,⟨Z522,(R u98 (R Z1745 u66 66) 98),Z3832,Z522⟩,⟨Z783,Z2276,Z3962,Z783⟩,⟨Z1076,Z2647,Z4047,Z1076⟩⟩,⟨⟨(R u65 Z126 65),Z1515,Z3594,(R u65 Z126 65)⟩,⟨Z622,(R u98 Z1948 98),Z3899,Z622⟩,⟨Z805,Z2339,Z3980,Z805⟩,⟨Z1182,Z2948,(R Z4067 u103 103),Z1182⟩⟩,⟨⟨Z300,Z1546,Z3641,Z300⟩,⟨Z656,Z2064,Z3919,Z656⟩,⟨Z825,Z2368,(R Z4009 u120 120),Z825⟩,⟨Z1280,(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4088,Z1280⟩⟩,⟨⟨(R Z403 u104 104),(R u34 (R u1 Z1666 1) 34),Z3764,(R Z403 u104 104)⟩,⟨(R (R Z747 u31 31) u47 47),(R u59 Z2186 59),Z3942,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z912 82),(R (R Z2487 u104 104) u128 128),(R (R Z4029 u87 87) u117 117),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3327,(R (R Z4110 u103 103) u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1496 u95 95) u125 125),Z3505,Z4140⟩,⟨Z543,(R u40 (R u34 Z1811 34) 40),Z3856,Z543⟩,⟨Z787,(R (R Z2302 u47 47) u61 61),Z3966,Z787⟩,⟨(R u82 Z1107 82),(R (R Z2721 u55 55) u61 61),Z4052,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1528,Z3613,(R Z193 u66 66)⟩,⟨Z630,(R u40 Z2013 40),Z3903,Z630⟩,⟨Z809,Z2348,Z3990,Z809⟩,⟨Z1191,(R (R Z2964 u123 123) u125 125),Z4072,Z1191⟩⟩,⟨⟨Z314,Z1551,Z3684,Z314⟩,⟨Z660,(R Z2112 u107 107),Z3924,Z660⟩,⟨(R u18 (R u1 Z838 1) 18),Z2374,Z4016,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1297 18),(R (R Z3199 u61 61) u64 64),(R Z4094 u117 117),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),Z3793,(R u1 Z426 1)⟩,⟨Z751,Z2228,Z3946,Z751⟩,⟨Z922,(R u34 (R u18 Z2551 18) 34),Z4034,Z922⟩,⟨(R u124 (R u92 Z1427 92) 124),Z3339,(R Z4115 u107 107),(R u124 (R u92 Z1427 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1501,Z3542,Z4148⟩,⟨Z555,Z1874,Z3873,Z555⟩,⟨Z791,(R (R Z2325 u111 111) u125 125),(R Z3970 u107 107),Z791⟩,⟨(R u82 Z1115 82),Z2753,Z4056,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1533,Z3617,(R u65 Z226 65)⟩,⟨Z646,(R u40 Z2019 40),(R Z3907 u107 107),Z646⟩,⟨Z813,Z2358,(R Z3994 u103 103),Z813⟩,⟨Z1225,(R u124 Z2992 124),Z4078,Z1225⟩⟩,⟨⟨Z320,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3738,Z320⟩,⟨Z666,(R u98 Z2145 98),(R Z3929 u107 107),Z666⟩,⟨(R u82 (R u65 Z864 65) 82),Z2435,(R Z4020 u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z3224 u125 125) u128 128),Z4101,(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1716 34),Z3803,(R u65 Z449 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R u124 Z2261 124),(R Z3950 u107 107),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z971 18),(R u98 (R u82 Z2577 82) 98),(R Z4038 u103 103),(R u18 Z971 18)⟩,⟨(R u124 (R u92 Z1433 92) 124),Z3462,(R (R Z4120 u107 107) u120 120),(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1507,Z3561,(R Z4161 u117 117)⟩,⟨Z618,Z1905,Z3881,Z618⟩,⟨Z795,Z2332,Z3974,Z795⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2881 u55 55) u64 64),Z4062,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1539,Z3632,(R u65 Z237 65)⟩,⟨Z651,(R u40 Z2027 40),(R Z3914 u120 120),Z651⟩,⟨Z819,Z2363,Z4000,Z819⟩,⟨Z1262,(R u124 Z3004 124),(R Z4082 u107 107),Z1262⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R u92 Z1649 92),Z3756,(R (R Z352 u87 87) u103 103)⟩,⟨Z701,(R u98 Z2160 98),(R Z3936 u120 120),Z701⟩,⟨(R u82 Z906 82),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4024 u87 87),(R u82 Z906 82)⟩,⟨(R u59 Z1357 59),(R Z3229 u128 128),(R Z4105 u103 103),(R u59 Z1357 59)⟩⟩,⟨⟨Z512,(R u98 Z1737 98),Z3823,Z512⟩,⟨Z778,Z2267,(R Z3956 u117 117),Z778⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u119 (R u115 Z2621 115) 119),Z4042,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1441 92),Z3467,(R Z4128 u117 117),(R u92 Z1441 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u31 31) u61 61),Z3496,(R Z4136 u117 117)⟩,⟨Z530,Z1746,Z3848,Z530⟩,⟨Z784,(R (R Z2297 u47 47) u61 61),(R Z3963 u87 87),Z784⟩,⟨(R u18 Z1087 18),(R (R Z2671 u51 51) u60 60),Z4049,(R u18 Z1087 18)⟩⟩,⟨⟨Z139,Z1516,Z3595,Z139⟩,⟨Z624,(R u98 Z1949 98),(R Z3900 u87 87),Z624⟩,⟨Z806,Z2341,Z3983,Z806⟩,⟨Z1184,(R (R Z2959 u123 123) u125 125),(R Z4068 u107 107),Z1184⟩⟩,⟨⟨Z308,Z1547,Z3661,Z308⟩,⟨Z657,Z2065,Z3921,Z657⟩,⟨Z829,Z2369,(R Z4010 u120 120),Z829⟩,⟨Z1282,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4089,Z1282⟩⟩,⟨⟨(R Z405 u104 104),(R u34 (R u1 Z1668 1) 34),Z3765,(R Z405 u104 104)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z2192 u47 47),(R Z3943 u87 87),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z914 82),Z2488,(R (R Z4030 u87 87) u120 120),(R u82 Z914 82)⟩,⟨(R u92 Z1423 92),Z3328,(R Z4111 u103 103),(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1497 u95 95) u125 125),Z3536,(R Z4144 u117 117)⟩,⟨Z544,(R u98 Z1840 98),Z3861,Z544⟩,⟨Z788,Z2309,Z3967,Z788⟩,⟨(R u82 Z1108 82),(R (R Z2722 u55 55) u61 61),(R Z4053 u103 103),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1529,Z3614,(R u1 Z205 1)⟩,⟨Z632,(R u40 Z2014 40),Z3904,Z632⟩,⟨Z810,Z2351,Z3991,Z810⟩,⟨Z1192,Z2965,(R Z4074 u117 117),Z1192⟩⟩,⟨⟨Z316,Z1552,Z3719,Z316⟩,⟨Z663,(R Z2114 u107 107),Z3925,Z663⟩,⟨(R u18 (R u1 Z840 1) 18),Z2375,(R Z4017 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1306 18),(R (R Z3200 u61 61) u64 64),(R Z4095 u120 120),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),Z3794,(R u65 Z443 65)⟩,⟨Z752,Z2230,Z3947,Z752⟩,⟨Z934,(R u34 (R u18 Z2557 18) 34),Z4035,Z934⟩,⟨(R u92 Z1428 92),Z3341,(R Z4116 u107 107),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1503,Z3543,Z4152⟩,⟨(R Z560 u107 107),Z1875,Z3874,(R Z560 u107 107)⟩,⟨Z792,(R (R Z2326 u111 111) u125 125),Z3971,Z792⟩,⟨(R u82 Z1119 82),Z2755,Z4058,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1534,Z3618,(R u65 Z231 65)⟩,⟨Z647,(R u40 Z2020 40),Z3909,Z647⟩,⟨Z814,Z2359,(R Z3995 u107 107),Z814⟩,⟨(R (R Z1230 u87 87) u120 120),(R u124 Z2995 124),(R Z4079 u103 103),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z328,(R (R Z1630 u31 31) u64 64),Z3739,Z328⟩,⟨Z669,(R u98 Z2148 98),Z3930,Z669⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2446 40),(R Z4021 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z3225 u125 125) u128 128),Z4102,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),Z3806,(R u65 Z450 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z2262,Z3951,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z974 18),(R u98 (R u82 Z2583 82) 98),(R Z4039 u107 107),(R u18 Z974 18)⟩,⟨(R u92 Z1437 92),Z3463,(R Z4121 u107 107),(R u92 Z1437 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1509,Z3579,(R Z4162 u120 120)⟩,⟨Z619,(R u40 (R u34 Z1916 34) 40),Z3895,Z619⟩,⟨Z796,Z2333,(R Z3976 u117 117),Z796⟩,⟨(R (R Z1153 u31 31) u55 55),Z2912,Z4064,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1540,Z3633,(R u65 Z238 65)⟩,⟨Z652,(R u40 Z2028 40),Z3915,Z652⟩,⟨Z821,Z2364,Z4003,Z821⟩,⟨Z1268,(R u63 (R u59 Z3030 59) 63),Z4083,Z1268⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z1656 u95 95) u128 128),Z3758,(R u40 Z362 40)⟩,⟨Z713,(R u59 Z2173 59),Z3937,Z713⟩,⟨(R u82 Z907 82),(R (R Z2484 u111 111) u128 128),(R Z4025 u87 87),(R u82 Z907 82)⟩,⟨(R u59 Z1361 59),Z3317,(R Z4106 u103 103),(R u59 Z1361 59)⟩⟩,⟨⟨Z513,(R u98 Z1739 98),Z3826,Z513⟩,⟨Z780,(R u124 Z2268 124),(R Z3957 u120 120),Z780⟩,⟨Z1023,(R u119 (R u115 Z2632 115) 119),Z4043,Z1023⟩,⟨Z1447,Z3488,(R Z4129 u120 120),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),Z3498,(R Z4137 u120 120)⟩,⟨Z531,Z1751,Z3849,Z531⟩,⟨Z785,(R (R Z2299 u47 47) u61 61),Z3964,Z785⟩,⟨(R u18 Z1089 18),(R u124 (R u115 Z2681 115) 124),Z4050,(R u18 Z1089 18)⟩⟩,⟨⟨Z172,Z1526,Z3596,Z172⟩,⟨Z626,(R u40 Z1962 40),Z3901,Z626⟩,⟨Z807,Z2343,Z3984,Z807⟩,⟨Z1187,(R (R Z2960 u123 123) u125 125),Z4069,Z1187⟩⟩,⟨⟨Z309,Z1549,Z3665,Z309⟩,⟨Z658,Z2096,(R Z3922 u87 87),Z658⟩,⟨(R u18 (R u1 Z833 1) 18),Z2370,Z4012,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1285,Z3177,Z4090,Z1285⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),Z3773,(R u1 Z420 1)⟩,⟨(R (R Z749 u31 31) u47 47),Z2223,Z3944,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2512 u51 51),(R Z4031 u87 87),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z3335,(R Z4113 u103 103),(R u124 (R u92 Z1424 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1499 u95 95) u125 125),Z3538,(R Z4145 u120 120)⟩,⟨Z546,Z1852,Z3866,Z546⟩,⟨Z789,Z2320,Z3968,Z789⟩,⟨(R u82 Z1109 82),(R (R Z2724 u55 55) u61 61),(R Z4054 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1530,Z3615,(R u1 Z211 1)⟩,⟨Z634,(R u40 Z2016 40),Z3905,Z634⟩,⟨Z811,Z2356,Z3992,Z811⟩,⟨Z1202,Z2971,(R Z4075 u120 120),Z1202⟩⟩,⟨⟨Z317,Z1606,Z3733,Z317⟩,⟨Z664,(R u34 Z2131 34),Z3927,Z664⟩,⟨(R u82 (R u65 Z859 65) 82),Z2377,(R Z4018 u87 87),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z3201 u61 61) u64 64),(R Z4096 u120 120),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1714 34),Z3800,(R u65 Z446 65)⟩,⟨(R Z771 u95 95),Z2236,Z3948,(R Z771 u95 95)⟩,⟨(R Z941 u51 51),(R u34 (R u18 Z2560 18) 34),Z4036,(R Z941 u51 51)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z3434,(R Z4117 u107 107),(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1504,Z3553,(R (R Z4158 u117 117) u120 120)⟩,⟨(R Z562 u107 107),Z1887,Z3875,(R Z562 u107 107)⟩,⟨Z793,(R (R Z2328 u111 111) u125 125),Z3972,Z793⟩,⟨(R u82 Z1120 82),Z2799,(R Z4060 u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1535,Z3619,(R u65 Z232 65)⟩,⟨Z648,(R u40 Z2021 40),Z3911,Z648⟩,⟨Z816,Z2361,(R Z3996 u107 107),Z816⟩,⟨Z1235,Z2998,(R Z4080 u103 103),Z1235⟩⟩,⟨⟨Z331,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3741,Z331⟩,⟨Z671,(R u98 Z2151 98),Z3931,Z671⟩,⟨(R u18 Z891 18),(R (R Z2458 u47 47) u64 64),(R (R Z4022 u87 87) u103 103),(R u18 Z891 18)⟩,⟨Z1341,(R (R Z3226 u125 125) u128 128),(R (R Z4103 u103 103) u107 107),Z1341⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1735 98),Z3808,(R u65 Z452 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u124 Z2265 124),Z3952,(R (R Z776 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 (R u82 Z2586 82) 98),Z4040,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z3464,(R Z4123 u107 107),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1510,Z3589,(R Z4164 u120 120)⟩,⟨Z620,(R u98 Z1936 98),Z3896,Z620⟩,⟨Z797,Z2335,(R Z3977 u120 120),Z797⟩,⟨(R (R Z1154 u31 31) u55 55),(R u59 Z2916 59),Z4065,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1541,Z3635,(R u65 Z239 65)⟩,⟨Z653,(R u40 Z2030 40),Z3917,Z653⟩,⟨Z823,Z2365,Z4004,Z823⟩,⟨Z1273,(R u63 (R u59 Z3031 59) 63),Z4085,Z1273⟩⟩,⟨⟨Z400,Z1659,Z3762,Z400⟩,⟨Z724,(R u59 Z2180 59),Z3939,Z724⟩,⟨(R u82 Z909 82),(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z4026 u87 87),(R u82 Z909 82)⟩,⟨(R (R Z1362 u28 28) u31 31),Z3318,(R Z4107 u103 103),(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨Z518,(R u98 Z1740 98),Z3829,Z518⟩,⟨Z781,(R u124 Z2269 124),Z3958,Z781⟩,⟨Z1038,(R u119 (R u115 Z2633 115) 119),(R Z4045 u117 117),Z1038⟩,⟨Z1453,Z3489,Z4130,Z1453⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
