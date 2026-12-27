import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2571763 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 14362124374) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15906218155) (lf 133605361361107) (lf 3522841)) (node (lf 5570256915) (lf 7852204085) (lf 1558296054712647706) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 127008828350631) (lf 105563317338136)) (node (lf 123705863905425) (lf 729161) (lf 134156727894226) (lf 11677769774))) (node (node (node (lf 1400973) (lf 138553095848026) (lf 1400973) (lf 1400973)) (lf 96768768688294) (lf 16443416787) (lf 3309863)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 68725718605853) (lf 3285391)) (node (lf 1302559) (lf 106115557138589) (lf 7181459531) (lf 105563585773596)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 139104664576181) (lf 12214730806))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 106114751783085) (lf 118761685926086) (lf 3391803)) (node (lf 119307280507029) (lf 66524279136297) (lf 139103053717661) (lf 3187075)) (node (lf 18144022437905) (lf 12953559225) (lf 139104127639725) (lf 10603749406)) (node (lf 11342766217) (lf 1695823) (lf 1711436585663037532) (lf 136351925076026))) (node (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 103971162662587912732344344) (lf 3211591)) (node (lf 50029859676187) (lf 106115288703129) (lf 133056343867619) (lf 113259361976336)) (node (lf 88521357631641) (lf 1745101) (lf 7584194665) (lf 14362001443)) (node (lf 129205167038635) (lf 6510206993) (lf 3162371) (lf 15435874371)))) (node (node (node (node (lf 2617368583) (lf 14362214486) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 133055538430163) (lf 3359007)) (node (lf 117108525703317) (lf 12148170901) (lf 120960977617098) (lf 3408225)) (node (lf 103914386186381) (lf 68723570860061) (lf 127558852591782) (lf 123155503644696)) (node (lf 352291) (lf 15638012103) (lf 2007157) (lf 11677859886))) (node (node (node (lf 1663119) (lf 15033303136) (lf 1663119) (lf 1663119)) (lf 1450033) (lf 16443482325) (lf 3326251)) (node (lf 118209782161559) (lf 101717107859607) (lf 123709890978005) (lf 3506547)) (node (lf 88521357615255) (lf 139100905971869) (lf 129758144512170) (lf 123155772080156)) (node (lf 127005875364007) (lf 1679437) (lf 9298262528114529304756) (lf 105565599039546))) (node (node (node (lf 25840603750407) (lf 128658296356966) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783057) (lf 1777753) (lf 3350935)) (node (lf 101715094446217) (lf 66524816023593) (lf 9298154428528259072156) (lf 3416479)) (node (lf 53328528793617) (lf 12953526449) (lf 1135037413527748780) (lf 123155906297886)) (node (lf 15637815465) (lf 647183) (lf 16980549869) (lf 119859653066816))) (node (node (lf 6493974569610265067656) (lf 133602945179827) (lf 123709622509769) (lf 3342667)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 893029) (lf 15369109520)) (node (lf 88521357598865) (lf 98531217785703672605851654) (lf 7584161841) (lf 917539)) (node (lf 15772016811) (lf 7584096329) (lf 3260675) (lf 117661569302606)))) (node (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 3288719403) (lf 7852433491) (lf 3522847)) (node (lf 17044108140563) (lf 16443187381) (lf 120410617757850) (lf 3539297)) (node (lf 121506572181645) (lf 106115557187765) (lf 66528037642281) (lf 133051108442136)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 68727329415221) (lf 102266795671606))) (node (node (node (lf 909820593553129612) (lf 15435874405) (lf 909820593553129612) (lf 909820593553129612)) (lf 62126769446959) (lf 1761367) (lf 3359031)) (node (lf 117659959230615) (lf 101167352037526) (lf 121510733455517) (lf 3342709)) (node (lf 87971601793166) (lf 9298010295745849426076) (lf 1941613) (lf 10469900316)) (node (lf 1384489) (lf 893005) (lf 1693419988130267224) (lf 119859250413626))) (node (node (node (lf 13892722831) (lf 15704391786) (lf 13892722831) (lf 13892722831)) (lf 864788446912544912) (lf 66526963769431) (lf 3506497)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 15101305049) (lf 3383707)) (node (lf 53328528777241) (lf 614467) (lf 925743) (lf 10604118046)) (node (lf 1400875) (lf 13893189830) (lf 1139544861982818492) (lf 126456722931776))) (node (node (lf 792721505079378056) (lf 133053122248883) (lf 136903762043033) (lf 3408215)) (node (lf 120407194837147) (lf 103916399648923) (lf 1941733) (lf 133050571571216)) (node (lf 123705863954577) (lf 127008023109831) (lf 64329148555315) (lf 100067235512366)) (node (lf 4094009387) (lf 1728595) (lf 3449251) (lf 126457662455886)))) (node (node (node (node (lf 109962438246537) (lf 128657491050586) (lf 109962438246537) (lf 109962438246537)) (lf 3154468879) (lf 6241820693) (lf 3309861)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 68725987057755) (lf 3342691)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1117020815994978472) (lf 10469269532)) (node (lf 1482925) (lf 129206509478091) (lf 112434676557187076642734132) (lf 117659958689846))) (node (node (node (lf 11611119757) (lf 917605) (lf 11611119757) (lf 11611119757)) (lf 35737416572945) (lf 1540279456911376406) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 123709890928797) (lf 3424633)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 68727060930605) (lf 95668115193886)) (node (lf 7046766601) (lf 15906480331) (lf 16712114409) (lf 126456320278586))) (node (node (node (lf 11745353871) (lf 16241279088) (lf 11745353871) (lf 11745353871)) (lf 32439284441139) (lf 66526963769429) (lf 3227973)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 106993846205060452603936802) (lf 95667175669776)) (node (lf 35736342700049) (lf 696393) (lf 843855) (lf 12214255651)) (node (lf 102816082665643) (lf 113813011087502) (lf 2040033) (lf 136352327729216))) (node (node (lf 3422724115) (lf 3825639475) (lf 136903761928345) (lf 3342681)) (node (lf 12550660251) (lf 102816283967642) (lf 6913024071) (lf 86871619387416)) (node (lf 106113677893777) (lf 598087) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 7315365933) (lf 63227757748243) (lf 3244303) (lf 136353267253326))))) (node (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 133605361377491) (lf 3391773)) (node (lf 1220629) (lf 7852236853) (lf 1558296054712582170) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 127558852821190) (lf 113259898847256)) (node (lf 8265006124671624773776) (lf 860233) (lf 134156727894194) (lf 15369355310))) (node (node (node (lf 1663117) (lf 15369764960) (lf 1663117) (lf 1663117)) (lf 96768768688270) (lf 14295916693) (lf 3326247)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 68725987057749) (lf 3359091)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 130307900137643) (lf 113260167282716)) (node (lf 100617059377319) (lf 14698537163) (lf 134706483601589) (lf 133053121708086))) (node (node (node (lf 17043571204103) (lf 16644874360) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 118761685926038) (lf 3440955)) (node (lf 88520954929289) (lf 66524279136281) (lf 139103053652125) (lf 3219847)) (node (lf 35736342749209) (lf 106115557105825) (lf 130307900154029) (lf 113260301500446)) (node (lf 15637749927) (lf 647243) (lf 1711436585663037500) (lf 138550948364346))) (node (node (node (lf 97316511015053) (lf 138555109113976) (lf 97316511015053) (lf 97316511015053)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 3293511)) (node (lf 50031738724379) (lf 106115288604825) (lf 133056612303075) (lf 117657408552976)) (node (lf 88521357631633) (lf 125358554317000) (lf 925805) (lf 14630469667)) (node (lf 15772000427) (lf 7583948817) (lf 3187075) (lf 15704342595)))) (node (node (node (node (lf 4764852231) (lf 133055269191766) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 133055538446547) (lf 3408159)) (node (lf 116560313385109) (lf 16443154611) (lf 990912328639266970) (lf 3440993)) (node (lf 121508719730843) (lf 68723839311925) (lf 127008761233574) (lf 126454038577176)) (node (lf 417827) (lf 13490512009) (lf 68727597867123) (lf 133052584837166))) (node (node (node (lf 1400987) (lf 133055940280416) (lf 1400987) (lf 1400987)) (lf 35737416622125) (lf 14832803989) (lf 3211569)) (node (lf 118209782210711) (lf 100617327796375) (lf 123709890977997) (lf 3539315)) (node (lf 88521357615247) (lf 139100905906333) (lf 1062978719843958954) (lf 15369207836)) (node (lf 100067236446375) (lf 630859) (lf 9298276040562678857908) (lf 12482797626))) (node (node (node (lf 9961593105863934074886) (lf 15435956326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766673) (lf 53332287348821) (lf 3375425)) (node (lf 119307280490633) (lf 66524816023577) (lf 1843297) (lf 3441021)) (node (lf 53330676293663) (lf 12953526433) (lf 925803) (lf 15369224222)) (node (lf 15637881001) (lf 5302214727) (lf 16980484317) (lf 123158187999296))) (node (node (lf 720655664502898824) (lf 133603213615283) (lf 136904298930391) (lf 3244369)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 958565) (lf 126453501706256)) (node (lf 106113677910169) (lf 118211393167559) (lf 925745) (lf 16241279011)) (node (lf 15772115115) (lf 6510157841) (lf 3293443) (lf 119860592590926)))) (node (node (node (node (lf 92919001391241) (lf 14630559834) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 6241853525) (lf 3178789)) (node (lf 30238650343447) (lf 12685058197) (lf 1810525) (lf 3162467)) (node (lf 121508719730837) (lf 106115557187757) (lf 136904835915977) (lf 136349643374616)) (node (lf 1417385) (lf 1663051) (lf 68727597867061) (lf 105565330604086))) (node (node (node (lf 10537279629) (lf 15436914790) (lf 10537279629) (lf 10537279629)) (lf 62125695688721) (lf 48934106587159) (lf 3408183)) (node (lf 117659959279767) (lf 100617260679318) (lf 121510733389981) (lf 3252619)) (node (lf 87971601760398) (lf 9298023808193998979228) (lf 68727060930667) (lf 133051376877596)) (node (lf 3825541159) (lf 630797) (lf 1693419988130267192) (lf 123157785346106))) (node (node (node (lf 96217938927759) (lf 133056611369066) (lf 96217938927759) (lf 96217938927759)) (lf 864788446912512144) (lf 53332287348761) (lf 3522881)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 15101304993) (lf 83572547584016)) (node (lf 35736342732817) (lf 680003) (lf 876647) (lf 133051511095326)) (node (lf 32438747504683) (lf 113813011087502) (lf 2072825) (lf 128655746220096))) (node (node (lf 792721505079361672) (lf 133053390684339) (lf 123709622493337) (lf 3424599)) (node (lf 12550643867) (lf 103366643826858) (lf 2007269) (lf 136349106503696)) (node (lf 88521223381137) (lf 117661570236615) (lf 64329148424243) (lf 102266258800686)) (node (lf 7315234859) (lf 63227757764691) (lf 3514795) (lf 128656685744206)))) (node (node (node (node (lf 109962438312073) (lf 14630649946) (lf 109962438312073) (lf 109962438312073)) (lf 3154436111) (lf 7852433429) (lf 3326245)) (node (lf 47830836371475) (lf 1499191) (lf 53332555816989) (lf 3244397)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1925227) (lf 95667980976156)) (node (lf 125356406571176) (lf 13893214411) (lf 136905641320661) (lf 119858981978166))) (node (node (node (lf 13758603405) (lf 1876080) (lf 13758603405) (lf 13758603405)) (lf 62126769446953) (lf 1540278906820018198) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 139103322218701) (lf 3449251)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 68726792233005) (lf 100066161770526)) (node (lf 89464347826477860678582280) (lf 15906611405) (lf 16712016057) (lf 128655343566906))) (node (node (node (lf 13892837519) (lf 16643981424) (lf 13892837519) (lf 13892837519)) (lf 63225610018867) (lf 66526963769417) (lf 3260741)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 843823) (lf 12482723875)) (node (lf 11745468587) (lf 6510207053) (lf 2040001) (lf 138551351017536))) (node (node (lf 1812127763) (lf 7852171315) (lf 1794139) (lf 3359067)) (node (lf 14698143899) (lf 1548349) (lf 128108608643271) (lf 95667712540696)) (node (lf 123705863938193) (lf 5973286983) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 3178773) (lf 138552290541646))))) (node (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 119861130461395) (lf 3490077)) (node (lf 10182981059645553156114) (lf 12416622771) (lf 1558295504352788506) (lf 3318163)) (node (lf 86322065875085) (lf 68723570860085) (lf 127558852821158) (lf 117657945423896)) (node (lf 8265006124671490523280) (lf 598025) (lf 134156727763122) (lf 126455514972206))) (node (node (node (lf 1269903) (lf 126458870415456) (lf 1269903) (lf 1269903)) (lf 96768768655502) (lf 14832836821) (lf 3408169)) (node (lf 100615985504407) (lf 101717107957927) (lf 68725987057741) (lf 3391859)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 129207851638955) (lf 117658213859356)) (node (lf 127005338443943) (lf 15772278987) (lf 9298276040563618513108) (lf 136351656640566))) (node (node (node (lf 25840603766799) (lf 16912449637) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783081) (lf 118761685827734) (lf 3506491)) (node (lf 101715094462601) (lf 35737953542169) (lf 9298167940976811344076) (lf 3375485)) (node (lf 53328528793625) (lf 12953559201) (lf 1135037413930598604) (lf 117658348077086)) (node (lf 12416589993) (lf 647239) (lf 1711436585662906428) (lf 113262583201856))) (node (node (lf 97316511015049) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3342663)) (node (lf 32437673615379) (lf 136902151184537) (lf 827491) (lf 119856431841296)) (node (lf 106113677910173) (lf 1630279) (lf 7584194609) (lf 15435874339)) (node (lf 12550791339) (lf 7584096333) (lf 3195139) (lf 917571)))) (node (node (node (node (lf 2617434119) (lf 136353804124246) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 1744981) (lf 3440927)) (node (lf 116560313417877) (lf 12685090997) (lf 120960977617050) (lf 3490145)) (node (lf 103914654638221) (lf 68723839311917) (lf 1908841) (lf 128653061865496)) (node (lf 811043) (lf 15638143177) (lf 66528306159701) (lf 136351119769646))) (node (node (node (lf 1663131) (lf 136354475212896) (lf 1663131) (lf 1663131)) (lf 35737416622121) (lf 16443416725) (lf 3277107)) (node (lf 100066162573463) (lf 101167352135846) (lf 139103322218715) (lf 3277173)) (node (lf 720663361889681550) (lf 9298023808194401697948) (lf 129758144315562) (lf 126454307012636)) (node (lf 126455515512999) (lf 6241755211) (lf 2039929) (lf 113262180548666))) (node (node (node (lf 10671497359) (lf 133056342933606) (lf 10671497359) (lf 10671497359)) (lf 106114751733905) (lf 66526426882133) (lf 3408193)) (node (lf 119309428007061) (lf 94298575369917379513745432) (lf 6510321753) (lf 3506557)) (node (lf 18143888220177) (lf 869298094524989600) (lf 925799) (lf 126454441230366)) (node (lf 15637749897) (lf 5302214671) (lf 16980484285) (lf 12885729344))) (node (node (lf 792713258540826760) (lf 133603213631667) (lf 123709622509721) (lf 3277139)) (node (lf 10671595675) (lf 1414163272302936090) (lf 1876195) (lf 128652524994576)) (node (lf 123705863954585) (lf 127007486189767) (lf 62129722695729) (lf 16643981347)) (node (lf 1417261) (lf 7584096273) (lf 3326211) (lf 123159127523406)))) (node (node (node (node (lf 110511187435657) (lf 15369715802) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 7852466261) (lf 3195173)) (node (lf 47830836387863) (lf 16443220149) (lf 53332555817045) (lf 3260771)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 136904835915945) (lf 138548666662936)) (node (lf 1482921) (lf 12175328513094859710530) (lf 112434528969722038816768052) (lf 12214362166))) (node (node (node (lf 11611021453) (lf 15704342629) (lf 11611021453) (lf 11611021453)) (lf 35737416605713) (lf 1540279456911474758) (lf 3424567)) (node (lf 1253401) (lf 1515577) (lf 139103053766813) (lf 3375481)) (node (lf 87421510402190) (lf 1581121) (lf 68726792478765) (lf 136349911810076)) (node (lf 3825606697) (lf 7315496973) (lf 1693419988130136120) (lf 12483076154))) (node (node (node (lf 113810124972175) (lf 136355146301546) (lf 113810124972175) (lf 113810124972175)) (lf 864788446778294416) (lf 66526426882121) (lf 3547567)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 123709823844512) (lf 85771570872336)) (node (lf 53328528777233) (lf 811075) (lf 876623) (lf 136350046027806)) (node (lf 58827831894059) (lf 13893189774) (lf 2072801) (lf 12885819456))) (node (node (lf 1543675923) (lf 133053390700723) (lf 136903762026649) (lf 3490135)) (node (lf 14698127515) (lf 103366643826842) (lf 1892455) (lf 138548129792016)) (node (lf 106113677893785) (lf 126457663258823) (lf 1666395641519816786) (lf 105564793733166)) (node (lf 3288702989) (lf 63228026200147) (lf 3547567) (lf 13825343566)))) (node (node (node (node (lf 1171597) (lf 133055537627226) (lf 1171597) (lf 1171597)) (lf 97318524477583) (lf 14564368595) (lf 3162407)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 68725718605909) (lf 3309933)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 7315742795) (lf 100066027552796)) (node (lf 1368103) (lf 129207314784459) (lf 136905641320629) (lf 123157516910646))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 119311441649815) (lf 3277113)) (node (lf 84122774184073) (lf 35737953558553) (lf 123709890863261) (lf 3506553)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 11879653543) (lf 15906480269) (lf 1121530463204868280) (lf 12483166266))) (node (node (node (lf 13892968591) (lf 16912449648) (lf 13892968591) (lf 13892968591)) (lf 63225878454323) (lf 53332287234073) (lf 3293509)) (node (lf 1269787) (lf 136901614297257) (lf 133606435250403) (lf 102264245534736)) (node (lf 53330676293657) (lf 1679561) (lf 647215) (lf 12885426211)) (node (lf 129204361732267) (lf 6510207049) (lf 1843393) (lf 13825065027))) (node (node (lf 5570224147) (lf 4094107701) (lf 51133398278171) (lf 3391835)) (node (lf 14698373275) (lf 35738222026805) (lf 128108608643239) (lf 100065759117336)) (node (lf 123708011454621) (lf 7047028807) (lf 134706483716275) (lf 119858445107246)) (node (lf 12684992683) (lf 120410953392339) (lf 3375385) (lf 119861129461846))))) (node (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 133055269994707) (lf 3522845)) (node (lf 99516339658901) (lf 12685058227) (lf 121510733439179) (lf 3375457)) (node (lf 103914386186389) (lf 68723570860077) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 319523) (lf 14564270279) (lf 133605831098546) (lf 128654538260526))) (node (node (node (lf 1400975) (lf 128657893703776) (lf 1400975) (lf 1400975)) (lf 96218677297294) (lf 16443449557) (lf 3244331)) (node (lf 118208171548823) (lf 101717107957911) (lf 68725987057693) (lf 3424627)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 129758144512202) (lf 119857237147676)) (node (lf 127005875314855) (lf 15772377291) (lf 9150688575524852891828) (lf 138550679928886))) (node (node (node (lf 43432789811215) (lf 16913309820) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 118211594469526) (lf 3522875)) (node (lf 119307280507017) (lf 66524816023605) (lf 8265136760400524181660) (lf 3391869)) (node (lf 35736342749201) (lf 106115288670369) (lf 1135037413930598572) (lf 119857371365406)) (node (lf 11879653513) (lf 5302181903) (lf 1711436585126035516) (lf 117660629778496))) (node (node (lf 97316510998665) (lf 102816619602099) (lf 119311441764505) (lf 3162443)) (node (lf 50029859659795) (lf 1531963) (lf 860261) (lf 123154966773776)) (node (lf 123705863954589) (lf 56630687948871) (lf 925801) (lf 15704342563)) (node (lf 129205167055019) (lf 6510190609) (lf 3227907) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 6241820755) (lf 3490079)) (node (lf 1237015) (lf 12416622741) (lf 120960977551514) (lf 3514795)) (node (lf 103914386137229) (lf 68723839311901) (lf 66528037642313) (lf 10201464856)) (node (lf 368681) (lf 14564270217) (lf 68727329415253) (lf 138550143057966))) (node (node (node (lf 1663147) (lf 138553498501216) (lf 1663147) (lf 1663147)) (lf 35737416622097) (lf 9003002018649834406036) (lf 3309875)) (node (lf 117658348617879) (lf 101167352135830) (lf 123709890977949) (lf 3309941)) (node (lf 87971601793174) (lf 9298023808194401632412) (lf 129207784521898) (lf 128653330300956)) (node (lf 126456052383911) (lf 761933) (lf 66528305946681) (lf 117660227125306))) (node (node (node (lf 11745239183) (lf 138553901154406) (lf 11745239183) (lf 11745239183)) (lf 797232803100295312) (lf 53332287348809) (lf 3440961)) (node (lf 119309428007049) (lf 94300641436780481642561560) (lf 1585320401323098144) (lf 3539325)) (node (lf 35736342732825) (lf 581699) (lf 925775) (lf 128653464518686)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 139104664527037) (lf 15369502784))) (node (node (lf 792721505079378060) (lf 102266796671155) (lf 119311441666201) (lf 3359063)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 1908965) (lf 9664593936)) (node (lf 106113677910161) (lf 127008023060679) (lf 1990771) (lf 16912449571)) (node (lf 3288703019) (lf 12396716463577138528272) (lf 3350935) (lf 13825253454)))) (node (node (node (node (lf 110512261243017) (lf 126458467762266) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 5973385237) (lf 3227941)) (node (lf 47832447000599) (lf 16443154581) (lf 53332555817037) (lf 3309923)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1049465172316979368) (lf 86871887822876)) (node (lf 1876137) (lf 120410416455883) (lf 112434676543674628493180980) (lf 113261912113206))) (node (node (node (lf 13758505101) (lf 15705350250) (lf 13758505101) (lf 13758505101)) (lf 62126769446957) (lf 1540279456911474710) (lf 3506487)) (node (lf 48930482233367) (lf 35737953558581) (lf 139103322218709) (lf 3408249)) (node (lf 1318945) (lf 35738222010417) (lf 68727060930637) (lf 138548935098396)) (node (lf 7046897705) (lf 14832738507) (lf 1693419987324829752) (lf 15369453626))) (node (node (node (lf 113811198713999) (lf 138554169589866) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 66526426882073) (lf 3178821)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 1859683) (lf 86871082516496)) (node (lf 53330676293661) (lf 630857) (lf 876591) (lf 138549069316126)) (node (lf 10994736874783114616866) (lf 13893157006) (lf 2072769) (lf 133053792796736))) (node (node (lf 1812111379) (lf 1482805) (lf 123709622395033) (lf 3539287)) (node (lf 120409073885339) (lf 103366643761306) (lf 7047274535) (lf 85772107743256)) (node (lf 123705863938201) (lf 126458200129735) (lf 1666395641519816754) (lf 11677491246)) (node (lf 7315267629) (lf 63228026216531) (lf 3383707) (lf 133054732320846)))) (node (node (node (node (lf 1269901) (lf 136354072559706) (lf 1269901) (lf 1269901)) (lf 96218744414351) (lf 14832804051) (lf 3211559)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 68725718605901) (lf 3244399)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 59930564976683) (lf 102265050841116)) (node (lf 30239724199943) (lf 14698520779) (lf 139104664576213) (lf 128655075131446))) (node (node (node (lf 112710479126669) (lf 16242221170) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3359035)) (node (lf 101715094462613) (lf 66524816023607) (lf 139103322218653) (lf 3539321)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 139104127639757) (lf 105563719991326)) (node (lf 12416524455) (lf 1062970472097464460) (lf 2072701) (lf 133053390143546))) (node (node (node (lf 113811198828687) (lf 136355683172466) (lf 113811198828687) (lf 113811198828687)) (lf 63225878470707) (lf 66526963769369) (lf 3342661)) (node (lf 32437673631771) (lf 136901614297241) (lf 128658297356515) (lf 105562780467216)) (node (lf 53330676293649) (lf 1745097) (lf 13503521123394619293742) (lf 13825064995)) (node (lf 12550774955) (lf 7584096335) (lf 138555109933248) (lf 14362001475))) (node (node (lf 3422773267) (lf 3825639445) (lf 1558296054712647754) (lf 3440987)) (node (lf 981886983952629915) (lf 35738222026797) (lf 128108608413863) (lf 102264782405656)) (node (lf 106113677861009) (lf 4899528713) (lf 133605898215603) (lf 123156980039726)) (node (lf 11611234445) (lf 133605092925651) (lf 3490073) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd2432c4030881 0x1b7a119c233047a 0x8ce11986d90462 0x216c41683df0ff1) (w 0x15342a787f090cf 0x212c2a8878490d3 0x15342ad878890d7 0x1b44304486b90d6)) (q (w 0x48c437c64b10db 0x21ce01383d490e3 0x1b4432548758a5a 0x20a422f870e90ef) (w 0x3a4091487990b6 0x21f602b83d490f7 0x1942329c5f50ca5 0x21fe307833f0be6))) (q (q (w 0x193c35cc6bb0d71 0x220e07487b29103 0x2092442c4dd0a05 0xe941e848878a9a) (w 0x222e23783629113 0x1ee2446c6bb0d15 0x1a1a447c81701d2 0x15343a8489190da)) (q (w 0x225636886b49127 0x1baa31fc6d10c7d 0x1b5a375c84b07da 0x22663a8889787da) (w 0x64432e86850c31 0xcfa44ec35b1137 0x21d244fc5b51102 0xdac1b183990b92)))) (q (q (q (w 0x221c414487589e6 0x167c43a8888910f 0x22262a8877a90eb 0x140c0e1819b03ba) (w 0x2286279836d0a16 0x2284451c54d1009 0xd8c29488090b42 0x149c279859f0732)) (q (w 0x18c2450c5c910ea 0xe842444895912a 0x228426e88a2914b 0xf4243ac8751012) (w 0xdc41e848a186ca 0x22a60e18518914f 0xd8a455c02907ad 0xfb437648ad8736))) (q (q (w 0x22ae45583d0915f 0xb409848b186e2 0x22d601283d49167 0x22e61d188b7891e) (w 0x184245dc39907a9 0x79c11346118bea 0x22fe1f686f2917b 0x1cc2460c26d05e5)) (q (w 0xf62461c81b0936 0x28443d48c586ca 0x1cc2464c14b118f 0xd941eb48cb8602) (w 0x1ce40f3873c919b 0x1ee42a687bc919f 0x234e02088cc91a3 0x23563ea854d0fa1))))) (q (q (q (q (w 0x235e2a585531095 0x52c46cc0e90249 0x23760e582ac91b7 0x237e0a581470dcd) (w 0x4d2470c1710265 0xafc14e48e38156 0x239e181833891cb 0x170a148c2910b55)) (q (w 0x14b2474c593060a 0x49a475c2230052 0x9ba476c1450126 0x18fc32548ef850a) (w 0xc0c19d82e911e3 0x6a428248f38296 0xcf4437812691eb 0x1b1c364868891ef))) (q (q (w 0x23ee053813291f3 0x4c247ec0a7025d 0x1643b848ff80be 0x240e2fb86c49203) (w 0x1944346c68f0d19 0x17c62f88634920b 0x240c30446358542 0x1b1c364864c8c13)) (q (w 0x19ea484c33d120f 0x2436343890b8da2 0x1902487c5f30c89 0x244630586418d92) (w 0x1b12487c90f0d01 0x12dc1b149139216 0x119c44544bb8976 0x1fb402f877e9117)))) (q (q (q (w 0x18c63688630922b 0x192a48bc8810b69 0x246e15089198c62 0x18da48ec25705d5) (w 0x183c150891f8be6 0x248e35d86729243 0x249e21c89258c1a 0x1832494c6d10cdd)) (q (w 0xafc406492b8be2 0xaca496c7c70f32 0x11443d2492f8352 0x1a1a498c79d0f32) (w 0x1b1a499c4391252 0x17cc30746c78d92 0x183e43b866e8be7 0x1e743e582bf1059))) (q (q (w 0x18ec36186148cdf 0x16c09848778322 0x24de2ea87a6926b 0x66a49cc05f0445) (w 0x195c1ad493b9006 0x211e423819a927b 0x24fe3a8854f0e85 0x1f544a0c54f0f89)) (q (w 0x6442f7861a9287 0xd6c13f889a8bdf 0x186e02e822684ff 0x123a44dc025044d) (w 0x16409849458746 0xbd401582f2928f 0x252e482833c9293 0x4d24a6c1e70441)))))) (q (q (q (q (q (w 0x79c296494f80b2 0x254e02f813492a3 0xa8c17586410c65 0x255e26e852892ab) (w 0x19c44acc6c90cf9 0xf5a4aec48112b7 0x1741eb495f86e2 0x10ac089808c92c3)) (q (w 0x152c3a749638526 0x6a411349658ea2 0xf541bb802f12cf 0x1d0a4b4c05d07ae) (w 0x1d3a4b5c74d0ab2 0x1cda4b6c7430aaa 0x1e3a4b7c3030602 0x1f124b8c71b061e))) (q (q (w 0x49a4b9c7750aba 0xa24046497590fe 0x13b4279858092ef 0x1740f2822292f3) (w 0x7742a1852a92f7 0x1534428452b8732 0x99c179497d8aa6 0x155c3c4497f8622)) (q (w 0x152c3c3498190a2 0x138a4c0c9810aa2 0x209a4c1c02d0a5a 0x20424c2c77f0aae) (w 0x261e394882f0942 0x26260fe82070a59 0x262e18481d505d9 0x190c353c6bb0d4d)))) (q (q (q (w 0x263636886a28d77 0x584097498f8c96 0x241c19d4991814e 0x265618789938b8a) (w 0x265e35286c90c65 0xbd2351c9030d45 0x1ada481c285051a 0x23c417546b78d8e)) (q (w 0x1b042f049998676 0x64400086131337 0x267e2c685b4933b 0x1d524d0c45f0b69) (w 0x1b2435249a38b16 0x269617d85c28d4b 0x1d5a1c7c38f0031 0x178400049a39346))) (q (q (w 0xe8c1ea45e18bc6 0x269e2c585788bc7 0x225615088950b6d 0x26a615e82bf0e25) (w 0x191a4d5c8f105d9 0xb0c4d045f58bea 0x138627684e08c8f 0x14ba4d0c63f0d89)) (q (w 0xf524d6c02b005a 0xa429749af8742 0xfb437049b1804e 0x26d61f687f49367) (w 0x1d424dbc1e70445 0xafc39f49b987da 0x26f612f857a9377 0x1fd24dfc3ed0dc5))))) (q (q (q (q (w 0xf424e0c7ed1366 0x80c11149c386d6 0x6f411149c583fa 0x272612f82ea938f) (w 0x1fea333c6c10ccd 0x143428349cb8b16 0x1e2411786ee8a0f 0x27361068231045f)) (q (w 0xa82117c233045d 0x14cc2e349cf833a 0x274e16187d893a3 0x11a44eac36b0889) (w 0x2766201849093af 0x276e0d681bf055d 0xd8a4eec37107b1 0xc2439049df8956))) (q (q (w 0x88c015813093c3 0x2796212836293c7 0x1b7a4f3c05f07a9 0x66412a49e987c6) (w 0x118c234836293d7 0x27be20f836293db 0x9424efc4a913bd 0x4c2128c2530326)) (q (w 0xb41ea425389a6 0x7a411349f184a6 0x27d60df81ac93e7 0x171a4edc9db0565) (w 0x195a2fbc5f70d8a 0x266e1ad80011336 0x27de01c83230229 0xaca4fcc04d0261)))) (q (q (q (w 0x9b417c49fb84da 0x27fe18982f693fb 0xdca26fc4ed09bd 0x252c2674a01870e) (w 0x280e21485809297 0x88a502c3a107a1 0x22442674a078492 0x12441db848c9413)) (q (w 0x283604a81229417 0x182a507c50109c1 0x11ac2214a118d92 0x1234016848888d7) (w 0xa7c49581269427 0x285e187833a942b 0x19ea48bc9170675 0x6a2fbc47f0bee))) (q (q (w 0x284433e4a198716 0x3a4241887b1423 0x11dc23983629437 0xa2c14a82f288ef) (w 0x287e06f8122943b 0x120a510c371088d 0x271c1134a238932 0x17742ea8332938f)) (q (w 0x22d601688b4944b 0x2436240890d099d 0xe542f686490cd1 0x5a40994a278002) (w 0x28ae1f686d89453 0x1462516c26d0b05 0x247c33a4a2f8b36 0x28c6495829e923f))))))) (q (q (q (q (q (q (w 0x19ce339888d099d 0x10dc446c925024d 0x249e49381229467 0xcc0184a358142) (w 0x28e60f589fc946f 0x1e2232fc65f06b5 0xbda3c2c7850a9a 0x241c2e34a3b916a)) (q (w 0x28fe02883d4947b 0x1dfa520c37707a1 0x1a3c33a4a438bb2 0x29161ef87788ceb) (w 0x135231cc6550c71 0xc241754a478302 0x141415581aa9493 0x1522525c4dd145e))) (q (q (w 0xd842218a4b0326 0x167c2c384270f06 0x292e43584dd0b02 0x14bc28183a506e5) (w 0x64c1008a2f149b 0xd84525854909ba 0x13742c0859f0f06 0xdd42204a2f90d6)) (q (w 0xf540288a2a9497 0x293e0d682ac9457 0x14140d381eb04dd 0xa2c0cd85ab0a2a) (w 0x13742c085870a5e 0xee429f854310d6 0x28be3c18a2f06c6 0x1bea528c0a10245)))) (q (q (q (w 0x1b0432b4a538302 0x17da32bc35b0d26 0x1a143574a558726 0xd6c2cb865d0d5f) (w 0x29660e282b094af 0x291252dc2d70559 0x141252ec3b9114e 0x298628a8a5f834e)) (q (w 0x298e2ce82690b05 0x1012532c02b091d 0x1e0c52ec36314ba 0x198a533ca2f0f0a) (w 0x3c1b485950d5e 0x10dc1ef83e90506 0x1b1433885c1086a 0x19ec33e86d10d92))) (q (q (w 0x14bc1c9847f0bee 0xffc2a4877b0402 0x12645338361081a 0x1e0c3c0877708f6) (w 0x28bc1f885310ade 0x1e243c284dd09ea 0x14ba331c5bf0b5a 0xee41dd867d94ca)) (q (w 0x1374357c40106c6 0x1e3c3c286630efa 0x290c3c18a2f0ba6 0x196632c835a8cc7) (w 0x1e0c23d8a5d0f09 0xf941ad4a5d945e 0x165435686a10cb6 0x1b4436285c10506))))) (q (q (q (q (w 0xe4c23f85f70cf6 0x1dec100844f0a5e 0xd8420683ff0a92 0x1e043bb849914ba) (w 0x13741f885310ade 0x198c2d687890f0a 0x1e0c51785d30f1e 0x1abc3be42839486)) (q (w 0x28bc3c18283081b 0x2932141c78509ba 0x16560c982010a32 0x140a2fbca2b0f11) (w 0xe942fb466386e6 0x142a2fbc789148a 0x1de233dc5031152 0x1b461b886af8a9e))) (q (q (w 0x28ba14ac29505e9 0x19ec368847b080a 0x1e143c4878309ba 0x17542a448a98506) (w 0x1b4445483610b2a 0x137433d85f70efe 0xa0c3c287890f06 0x13745178783081a)) (q (w 0x21cc29742838f0a 0x13742cac3a5081b 0x1e1607482ee8da3 0xd6a28bc1c30a2d) (w 0xa2c2d5465d8cba 0xcea439c5810b0e 0x1a02454c2cb029e 0x3f424846818d1e)))) (q (q (q (w 0x28be050829e9457 0x149a217c089085d 0x29162948a43805e 0xf62526c8810675) (w 0x13745214a5d8a4a 0xa0c4358a4392ae 0x299e1b8844094cb 0x4ca534c9a10b89)) (q (w 0x29b60978a6b804a 0x169a2d2c4f30b49 0x13cc2d445a789e6 0xa4627982908b53) (w 0x14622d5c4f30b55 0x13c42a4451989de 0x151627885448a93 0x8ba2a3c4f10a8d))) (q (q (w 0x6240eb422f866a 0x165e275859683af 0x16621cac3510729 0x62c132459989d6) (w 0x98e0c5826284cb 0xfea29ec4e90a79 0x61c0d043fb86a6 0x6861a78368830f)) (q (w 0x136a1b4c18d09b1 0x1644f9418d831a 0x136e02d89f089b3 0x24f8c351144d) (w 0x17b400045eb8bd6 0x17962f280008bdb 0x22f3c5e70001 0x184c0c840018bd2)))))) (q (q (q (q (q (w 0x184e30a81908bd3 0x64230ac6170321 0x18940dd41918c32 0xd6e32d835a8377) (w 0x180a2afc69f0abd 0x1a3c2ff46038d92 0x181634786048bff 0x181a300c6550c01)) (q (w 0x1b0434946078caa 0x1866360861c8c2f 0x184a2f2c6c30bc9 0x1acc2f346138d86) (w 0x185635986148bcf 0x1a5230ec6b30cb1 0x1a8400046258d42 0xd6e350835a8003))) (q (q (w 0x19722f5c6850bd5 0x192431146558d0a 0x18a632486288c47 0xda22f6c6490bd9) (w 0xd540c6436986aa 0xda62728368831b 0x138a0c6c4e50319 0xac4c144e389da)) (q (w 0x115422686548c93 0x19660718a48889b 0x283232dc2a711dd 0x59c37d873901d2) (w 0xcea32ec13702ee 0xb2c50b46858602 0x1a4e165833e8d1f 0x18ba34aca110249)))) (q (q (q (w 0x384528462f8bd6 0x1a8620f8a028d3f 0x1ace2c184210b0d 0x17ba360ca110909) (w 0xe4c1ea46c3861a 0x8cc4b8833c8d93 0x280e53289809307 0x38c2e389130905)) (q (w 0xcf2513c3090942 0xa4c0454a49947a 0x29be08b82938236 0x16da538c5ed0d31) (w 0x1612440c33f1102 0x6742844a7387e2 0x120253ac3650a1a 0x256c21b4a779226))) (q (q (w 0xfdc22b80950902 0x29ee2b085b294f3 0x4bc1b2808f0875 0x38426b87390cf6) (w 0xfdc240857501ba 0x299c3574a7d8f06 0x242c4c68a7d0ef6 0x25c42e286c51252)) (q (w 0x124c2ee84d30eea 0x1e2c3c6858b0e36 0x10943c4878f1406 0x12a43be84b9083e) (w 0x21ac3c18363096e 0x29dc2e244b78bb2 0xf5a53bc30901c6 0xcfa53ec02906ee))))) (q (q (q (q (w 0xb2c04a84370c1e 0x1dd437d873908ae 0x5f40bb81670466 0x29e2307c13702f6) (w 0x60439c86fb01c2 0x14c42934a7982e2 0x15d42e0839309ae 0x242c4c686c708fe)) (q (w 0x135253fc64b0c9a 0x8cc19e4a81896e 0x25c42508a7914fe 0x2a0409b860f0e36) (w 0x17543ba878f0b16 0x1e2c3c683f70bba 0x171253cc7891406 0x162c250830f1212))) (q (q (w 0x29fe10085489213 0x2a0e2938a818a5e 0x1bea357c6af0f11 0x1b3c0c086530d1e) (w 0xc3c48485c50466 0x4dc2c587750942 0x2a16458886a8d1f 0x260453c877b0d5e)) (q (w 0x29e604b84368d5f 0xabc159867b13e9 0xd9412b84d70ee2 0x15e42ba808f012e) (w 0x24a44c68437086a 0xb2c2c585b50d6a 0x17742ea87750f1e 0x11cc37d84490f1a)))) (q (q (q (w 0x1abc231877b07ee 0x280c3c5878306c6 0x14f432a869c88e7 0xda2357c1f90d3b) (w 0x13e42ba49f594e2 0x29c62a7878889f3 0x22d424783a11301 0x12dc5388779150f)) (q (w 0x2832239c4730efa 0x5b447d44b78282 0x29de2508a76941b 0x14de29c85371139) (w 0x11ca44ec3a11505 0x128424044738bb2 0x1a4c37d4a8381c2 0x5f40bb87750466))) (q (q (w 0x19fa349c17b026e 0x127432a4a898d4e 0x29c221449d8d2e 0x130426183629517) (w 0x130e1f8847e8983 0x14f2546c4090881 0xdbc281453d8d36 0x2a3e26e88728d37)) (q (w 0x1602548c4dd0a4d 0x160a2cfc59f07fe 0xe9c2474a938b42 0x123a54bc0f5152b) (w 0x66a54cc1310052 0x23e42674a9b8642 0xd7c5324a9d8b8a 0x2a52532c783151e)))))))) (q (q (q (q (q (q (q (w 0x18840c34a9f81fa 0x8041ae85488c43 0x1374548852f0506 0x2a861d3867c8507) (w 0x2a8e28583890a09 0xbe417b828704e1 0x1dc4161829e954b 0xbda553c25704da)) (q (w 0x239a554c1eb01e6 0x16ca555c23b0592 0xe4c2614aad8ada 0x1dd2261c28314ca) (w 0x25c445449839306 0xbec2e248a98e36 0x1dd40a9898294cb 0x294a4c1c6d90e36))) (q (q (w 0x1a4c3ba89831152 0xa0c2438a8e9153 0x78417b42838f06 0x11b426a49838626) (w 0x2abe26b857494a7 0x2ac61af836f1519 0xd8a559c26d1291 0x29fa55ac4b30962)) (q (w 0x29fe293852f0776 0x189e30a862703ad 0x9ca55bc1ab0a09 0x2ae615982b1050a) (w 0x1a6a55dc5130a05 0x11d41b1469b8a26 0x101c244447988f2 0x2afe181833a957b)))) (q (q (q (w 0xbca560c3030679 0xd842394ac384e2 0x7841794ac586be 0xee42444ac784da) (w 0x195c0c644898776 0x1a6e26e869a8caf 0x2b260c686170bd1 0xdc4565c39907a1)) (q (w 0x11fc1c988a0959b 0x2286494890b086a 0x227453f83611579 0x2b461b88502959f) (w 0x229a569c0550261 0x2b344c04ad5872e 0x19941ab81a0959b 0x3c03d85ed13e2))) (q (q (w 0x10dc21a847f0902 0x8fc309862a801f 0x24f4333839480f7 0xd5e2298a78847f) (w 0x2602315c2b50b79 0x3b409845f78bee 0x17de2fb877e8ccb 0x123a333c3a1159d)) (q (w 0x15842e0477f956a 0x3a53cc58b0b62 0xdb41e8400f87ee 0x22de1d088b6959f) (w 0x229a47cc8f90b89 0x162c2e24ad78746 0x2b6e1af84c695b3 0x2b7611b823b0bdd))))) (q (q (q (q (w 0x159c2e086b70b61 0x49a56fc58b0ac6 0xfdc4504ae18142 0x27961db89e49143) (w 0x2992571c3a507a9 0x22cc1ec4a658b12 0x2b9e1b588aa95cb 0x1de2574c28704dd)) (q (w 0x22aa575ca711156 0xedc4f74aed86da 0x24a4485800e93df 0x1612007c4cf0d0e) (w 0x21aa532c2f514ca 0x171a261c90b0986 0x95c2c14aef8ac6 0x2a9c43d877295e3))) (q (q (w 0x22c43bd4aa7812a 0x140c1c6867a95e7 0x2bde33a86a895eb 0x6aa55dc36d1575) (w 0xfdc21b4af9837a 0x2bf61fb843495f7 0xe1c23983991301 0x29c43bc83d707aa)) (q (w 0x162c48b4aff8bee 0x13540288afe922f 0x17dc538877902f6 0xf441b28afc95ff) (w 0xf5c1b6886a9603 0x1de40288a710ef2 0x2bfc25e847314e2 0xc8408a4aff8bee)))) (q (q (q (w 0x11fc4ad843a9607 0x1de456689ec960b 0x2b362fb878314e2 0x19ec1e8839909c5) (w 0x143c24e4b0786ba 0x152c2d88a7906d2 0x1a9436386b50aea 0xd9457e86711252)) (q (w 0x162c2b783a9160e 0x227a1d4c3f709ea 0x11dc37d81590596 0x21ac566877b0752) (w 0x1de43bb87810892 0x17743ba878314e2 0x17643c6858b0f12 0xdb457543a98bee))) (q (q (w 0x12f4239849d90d6 0x29c43bc83a909aa 0x17743ba822f0db2 0x280a1d4c77d0bee) (w 0x1de41d4878b093a 0xea63c78aff14e2 0x16d4435845715e5 0xb2c53887790b16)) (q (w 0x17743ba85d90f1a 0x11f4532449d8bee 0x2a9c1f8877301ba 0x1dec307865d096e) (w 0x12743c58a0315ce 0x21b431886c70d72 0x1bec325864d0c9e 0x59c0bb86930e72)))))) (q (q (q (q (q (w 0x1de43be83a9026e 0x2bfc36c878f14e2 0x17dc2ec878d0f12 0xea42578a868753) (w 0xea653887790bee 0x1dea24ec90f05d9 0x1de42248acd1142 0x29fa307c86b14e2)) (q (w 0x1dec1db83f7155e 0x183c26a88b10992 0x2604362898d10d6 0x1df4250868f0b8a) (w 0x1c6c5388779158a 0x17743ba89710f12 0x17643c6858b0752 0x1382307c78f0bee))) (q (q (w 0xf4453f847306da 0x260445b83a10956 0x1de42fb856f0c1e 0xa0c435447394e2) (w 0x21ac44289808507 0x1e2c501838d070e 0x130c3c344ab88e6 0x193436385c70a66)) (q (w 0x128426a88a90c96 0x1e3c562877d0992 0x1e2c501835d0e36 0x17643c6878908e6) (w 0x17dc2ee877512e2 0x22da1d4c4ab0752 0xea42ec8ac50506 0x1de4239878b0bee)))) (q (q (q (w 0x1102141c98114e2 0x95c15643a986d6 0x17dc2ea828288e7 0x12ae0498a148507) (w 0x130e25381551539 0x4ca2fbc0a50265 0x38c240460f80aa 0x19c626e867a8cbb)) (q (w 0x17242d581990a91 0x1a3e1f6879c8b93 0x1e82349c3ed0db5 0x1c6e3cb86d98a9e) (w 0x240402d855d0f2d 0x1e7c2a587a08ee7 0x1e5c3bec3a50ef3 0x7a429647818db2))) (q (q (w 0x1e5c3c083d48f07 0xbda3b9c7730db2 0xf7c3d0478183ca 0x105c13f47878f2e) (w 0x4040da81f50766 0x13433241f58206 0x1e841ef879c84ff 0x1e3616587a4882f)) (q (w 0x1dc23c7c1e705f1 0x14ba3b8c7a10aa2 0x924112489f89ba 0x22a618485c69143) (w 0x22de17681d10445 0x240628785110a6d 0x1e724b8ca3d1581 0x1a4c3d04a038bba))))) (q (q (q (q (w 0x1741ea46938f3a 0x29c62ab879e94cb 0x29e618d83170335 0x171254ec0e50bd9) (w 0xc2c19d8aa78502 0x8ac11685e8955f 0xc0c4d58ac0958b 0x12f425c8362959b)) (q (w 0xbf4162833a95d7 0x8ac1168190858b 0x8b61cc887c8457 0xbdc579c28705f1) (w 0x2be610e8af895ff 0x1602583c49b1219 0xbda584c427083a 0x13745844b0b83ce))) (q (q (w 0x2c3602e83d89613 0x89a587c41d0809 0x2992588c9c7035e 0x283a3b8c7710efa) (w 0x126456f477d8ade 0x23e62c588f89627 0x245a58ac1a50a09 0x1dc438d49178606)) (q (w 0x2c5e02f83d68ee3 0x256e242895b0869 0x1ac03781c71431 0x2a4426e8a809633) (w 0x2c6e0d282209503 0x1c5a58ec36d06c5 0x26844e84b1f82aa 0x1d224c5c3091316)))) (q (q (q (w 0x22524dcc6d71372 0x140c285850d033a 0x26ae4d5833c912b 0x274610182870665) (w 0x9ba48dc91b067d 0x2c862c385810516 0xdd2591c02b044d 0x2c962238443070e)) (q (w 0x161a593c3e30dcd 0xa2c2c34b298806 0x161a595c4030b02 0x2cae2018b2b04de) (w 0xac2596c1e51549 0xbc5884b2f8352 0x2cc61eb83d506e2 0x2b9248dc2bd1235))) (q (q (w 0x70c0d54ae580b6 0xcf2281c5030a16 0x352599c30102a6 0xc441384b358846) (w 0x152259bc2f705f2 0xdc42854b398776 0x2cf607d81309677 0xaba59fc3a10a5d)) (q (w 0x6b40ca81bf04e6 0x129c4c541ad9572 0x2d0612f85789317 0x2d0e1c985310a59) (w 0x20ca5a2c25f0539 0x20ce27684ef15a2 0xa72568c43d07ad 0xc25a3c64b0c62))))))) (q (q (q (q (q (q (w 0x15225a4c2010412 0xdbc2224b4b840e 0x101c20f848e969b 0x29fc33e4b4f9456) (w 0x1ade35b85c28cfb 0xba2203c41f080d 0x14ba5a8c259060a 0x1f125a9c5290772)) (q (w 0x1f525aac7cb07be 0x28421b4b5787be 0x2d6e01f807296b3 0x1b7a5aacb550fa9) (w 0x2d763e5873f0292 0x1d0c5afc3df0e91 0x105e20b879696c3 0x1ef43a880df0e61))) (q (q (w 0x2d9625384ce96c7 0x28525b0cb610ea1 0xf7c3a14b678142 0xf7c3f44b698ea2) (w 0x14a45a582f696d7 0x20fc0cd4b4b96a6 0x914120819a96db 0x1ede3db819a96df)) (q (w 0x88a5b8c68d0d51 0x2dd617b8b73804a 0x2dde3a5819b03b2 0x16ca5bcc74b0335) (w 0x1f3c0cd46b78d6e 0x160c359829096f7 0x2df63518ad88523 0x162c53b4b7f8aee)))) (q (q (q (w 0x2e0e55183729703 0x14125c2c4dd0a15 0xa341794b8789ba 0x7140df82209713) (w 0x2b0e18e8ac2837f 0x14a25c5c41f0809 0x2e3e0ee8b8d8a82 0x2e460ec89c505ed)) (q (w 0x26d25c4c2851711 0x126c39b49b587c2 0xfb43d94b938932 0x4ca5cac7bd0dba) (w 0xfb436e4b9782da 0x1fac1ef881a9733 0x2e762ee87b29737 0x21425cfc3df0ddd))) (q (q (w 0x129c4104ba187da 0x1fda5c9cb930e4e 0x22fc42d49cb9396 0x19ce3398afa917f) (w 0x1c25d1c3e10e05 0x16245394ba58026 0x2c9e593882894e7 0x2e7c3704ba78fda)) (q (w 0x2e7e5d389b5936a 0x2e9e1ae835f0991 0x1e9a4c3cb93130d 0x2b42214ba98bae) (w 0x79402782229757 0x64c0cc8b76975b 0xbd25d7c207040a 0x540694bb18056))))) (q (q (q (q (w 0x2ed624c87469767 0x2ede1c683871109 0x14ba5dcc1a704dd 0x14542824bbb874a) (w 0x2efe2a88750977b 0x824103811d0e2d 0x1d5c2988549144e 0x2f0628c8ab6823b)) (q (w 0x10125e1c55d0e71 0xbdc1374bc5874e 0x173c5bc81a7005a 0x161c439828b0a82) (w 0xdbc5518bc50b02 0xbc294874b06be 0x9b455b45cf89ba 0x146408e873d175e))) (q (q (w 0x1acc350852916f2 0x13743a58b5306c6 0x4740c98548823b 0x167c2c085a3085a) (w 0x1d1c016837307fe 0x2d4c2e78363074e 0x1d2c1c9802f0a52 0x2f0a08ec6d109ba)) (q (w 0x474297874303d2 0x2d7a08ec4dd0da2 0x9ba2d1c7430bb2 0x168c3a845cf8562) (w 0x2a0208ec11d0da2 0x16742d0851906ba 0x140c5bc82690b06 0x70c01781e903c6)))) (q (q (q (w 0x47444284dd0a16 0x14bc1d2893e823b 0xcba08ec4dd023a 0x2c120f1c32d0332) (w 0x115c384432d87ee 0x114c416432f88a2 0x1c12197c32f0e26 0xcbc40687ff08be)) (q (w 0x168635185c2865f 0x168e22083891495 0x1a8e41384530e19 0x1d42368c0270441) (w 0x9cc156471387be 0xc8c1908b78960b 0x2cc602e8b3096bf 0x892475c1e911d5))) (q (q (w 0x4743a946d18da2 0x2bec57b857a975f 0x70c1124bc387ee 0x3e44714bc58392) (w 0x2e865d086ec978f 0x13b426f81a50335 0x19a631486689793 0x237c36b815f0e91)) (q (w 0x2f2e04380da91bf 0x20c12b85890531 0x1b1c08082eb0b8a 0x20e18486030c82) (w 0x2d7228bc4ef0a2d 0x13b432448df91be 0x21ce4bc88728c93 0x14da11fc351047d)))))) (q (q (q (q (q (w 0x139c480435189d2 0x179c2fc804a8a6f 0x20bc09f87369203 0x1acc2d5858292f3) (w 0x2d76249848c8b57 0xa625e6c3731109 0x13c452241e383c6 0xdd42224bcf89da)) (q (w 0x2f4601783d486eb 0x2dca5e9c1510e41 0x2a8c28c4bd58056 0x18ec1664aa38a0a) (w 0x17743a442cd8c26 0x88c0ff806e8c27 0x18ee02c89e283ff 0x225a4f1c05707ad))) (q (q (w 0x294097489782f2 0x2f6602988e097af 0x15225edc30915b1 0x66a5eec52916a6) (w 0x2e0c28548439086 0x204457d87fe9707 0x203a5f0c82b17bf 0x20a25f1c80b0b16)) (q (w 0x244c2e24be58bba 0xe4400d49139506 0xc4c188819a97cf 0x2fae188894897d3) (w 0x137a5f6c0a9055d 0x15d25f7c5ab034e 0x12f44f64bf187ee 0x1bc41f187f697e7)))) (q (q (q (w 0x2fd6276819a87c7 0x21625fbc2670335 0x20725fcc85d0b16 0xbda5fdc7330942) (w 0x79c5ba4bfd805a 0x300628083d297ff 0x28aa601c02515c5 0xc6c5fb4a2b874e)) (q (w 0x259a602c2f905ee 0xd942834c07804a 0x2bde57b85788a0f 0x16a613682670b51) (w 0x14a2604c2030441 0xab2605cbdd040a 0xfc45ae4c0d8352 0x303e0138bd096bb))) (q (q (w 0xabc15881a717ed 0x304e0d38b829823 0x29ce2408a730b89 0x2c6a47cc8f9099d) (w 0x233c39c8c15848a 0x305e3a889650aa2 0x305c60cc54d0e99 0xc445bc82e70ea2)) (q (w 0x4743a74c178626 0x79c60a4c1b8ea6 0x307e12f829e983b 0x2fd22d0c5a10aed) (w 0x2fd25c4cb89037e 0xbd2610c2d505ba 0xa545164c238632 0x309641b819a852b))))) (q (q (q (q (w 0xb6c16b8bf50b55 0x156c2ab8848984f 0x3a406f87269853 0x28404987049857) (w 0x5540a886d28e0b 0x30be070871e985b 0x1c1437e80950f31 0x5040a286e68e0b)) (q (w 0x208e411819a9863 0xe361c4838d10c9 0x219427d83a30b45 0xe341b189e50d42) (w 0x100c2468a0b13b2 0x100e05082a0871b 0x2e322d1c26b1525 0x2b1c61341e183c2))) (q (q (w 0x2e22505c34105a2 0x8c419e4ac79812 0xaf40a1833a971b 0x17bc29c85c29813) (w 0x6342c186990b12 0x75c174418d89ae 0xef61de8548984f 0x1312213c4270b49)) (q (w 0x30ce08c8115007e 0x17125a0c3f71681 0x1b1c175857908fa 0x309a23ec6410d4a) (w 0x159411b85c31342 0x1f5261ac3030a96 0x1f4a119c9cd0466 0x239a4e6c85711ce)))) (q (q (q (w 0x77c4604a3d947a 0x128448948c18626 0x12742414913861e 0x3a40228124893b) (w 0x162c2c98ac8986f 0x2b2625186548b27 0x1b0a29dc53b0b8d 0x14c33246c38616)) (q (w 0x1d1437187251873 0x4dc0a5815f02ae 0x30f62a688089877 0x116422d858b0cad) (w 0x2dd222dc5b70b66 0x14a45ee8c0b040e 0x3bc4fc465783ce 0x128c32f49f98e4a))) (q (q (w 0xb242d94c3f894a 0x9742b085390bde 0x1b1c23e86b90b86 0x162c181864d0c9e) (w 0x2c140ca8aa284bb 0x239c15a892d0352 0x15bc33387fd04ba 0x201426b87611002)) (q (w 0x1a6440385bf066a 0x17644068c3d06d2 0x20242a787e90f5e 0x309c2c48af084bb) (w 0x18fc2b085390b66 0x11f632786b90c96 0xba40f681d117b9 0xb2423e4af1984e))))))))) (q (q (q (q (q (q (q (q (w 0x162413b85c3031a 0x2bc412b85830b56 0x192c326863f0d8e 0x63618185bf09ae) (w 0x7b423ec1e917b9 0x2aac1638c418bde 0x135c3b0880111ce 0xda434c88070b7e)) (q (w 0x17644068809187a 0x9740c6880a9887 0x18a440387611002 0x202461e83690d32) (w 0x310c10685d9101a 0x63640488890f5e 0x222212ec3a70a5d 0x135c0c68c438cae))) (q (q (w 0x63640488070b7e 0x9b42d581eb1439 0x12643fe4a1d945a 0x15bc2b886670b8a) (w 0x24ea2b8c5bf09ae 0xd8c282852b034a 0x160c35985b90b3a 0x2aec12b85711016)) (q (w 0x15443f4877b15e2 0x135c40188090a9e 0x18a440385bf100a 0x14ae61e83690d32) (w 0x177a2b8c4a51591 0x193431f86c70a56 0x1ffc2df83350c96 0x1544404452b8606)))) (q (q (q (w 0x30ec2dcc77b0b3b 0x6343ff852b1582 0x135c32b418d8f5e 0x16e40c688070b7e) (w 0x16e61f48570831b 0x55c3a289f90dc5 0x200e09b814b02be 0x23a22dcc5b90b8d)) (q (w 0x2b742c982c7155a 0x202440682370476 0x1d84400852b0bb2 0x63461e83690d32) (w 0x193c35c864d0d8e 0x195c118877a8a57 0x14ac4fcc7af1012 0x63440385bf09ae))) (q (q (w 0xa0413c8c348a57 0x2b743bd8c3b0676 0x17643ff88090462 0xc0c31487611002) (w 0x95c46e879884f3 0x6945788b510a0a 0x77435f893b0bea 0x15b429485b303a2)) (q (w 0x16fc40284d70a62 0xda434c8629100e 0x9dc404877b187a 0x2bc412c87988503) (w 0x1b3c28685f511ea 0xb1c14088e90d6e 0x2aac11b8add0b26 0x135c3b088011012))))) (q (q (q (q (w 0x18a440385bf100a 0x14ac13c880d0606 0x30f41b48699031a 0x6a436842798ef6) (w 0x9e411888088503 0x16fc26b89f9031a 0x2c120c6c18d100e 0x152c40442318ade)) (q (w 0x11820c6c18d04f3 0x72414040b7816e 0x118647a81a91546 0x174c61e880509ae) (w 0x309c0c781868a1b 0x307c12f8b45001a 0x2eea0c7c63f0c62 0x160c12b82e903a2))) (q (q (w 0x1fa40c7880b10ea 0x83440484d70a9e 0xcd4286892d0f32 0x201c0c6880f0ba6) (w 0xda434c86290c46 0xcfc325863f187a 0x174c19a850d125a 0x203c2ea87ff1876)) (q (w 0x2d142cb418f831a 0x16dc2d9819d08b2 0x17bc0d885111546 0x1ae40c782ff05fa) (w 0xcfc325864f0c62 0x201426b87611002 0x1ffc61d880d1012 0x143449687990baa)))) (q (q (q (w 0x63440785d3066a 0xda431286ad0d32 0x340c3418f987a 0x18c4472829f0a57) (w 0xbf412c833b0c96 0x188c0c7823b15ba 0x1d8440083690d32 0x8344068809187a)) (q (w 0x1e642ea87ff1876 0x174c19a850d125a 0x20242a5818d101e 0x63e40488890f5e) (w 0x14bc29485cd17f9 0x63440784d703ce 0x20240c788071112 0x116a0c6c8090a96))) (q (q (w 0x2f14551418f87ca 0x116e2ed82598a0a 0x135c61e88051362 0x16ac0cc847c8a1b) (w 0x2d1414e880b04ae 0x14340ce81a90f32 0x152c40386310bb6 0x20242eb85510ef6)) (q (w 0x30f4402818d0f8e 0xae4620447d89ae 0x14340d487990582 0xda43bd869908fa) (w 0x20042a58551100e 0x30f440284d70ec2 0x175c2ed880d1012 0x63a23ec18d0f8e)))))) (q (q (q (q (q (w 0x20043ef854b0ace 0x203440485dd0ffe 0x1f1c2eb880f0bb6 0x63e23e86b5031a) (w 0x116c286c057137d 0x1ffc61e880509ae 0x1fa42a8877b0bba 0x16e222dc8090a9e)) (q (w 0x17ba2c9c3070a72 0x1dea2cbc2c10572 0x20142a8845b0352 0x165c3cc8809187a) (w 0xda434b86990b26 0x30f43b088010fbe 0x175c40785dd0ffe 0x1f1c2ed880d1012))) (q (q (w 0x63c23e86c5031a 0x201a0c7c8090a96 0x20242eb84d71886 0x63c3d7818d0f8e) (w 0x152c403418d84f2 0x153c2ca87e8831f 0x26ba13cc54b100e 0x23c091445b8082)) (q (w 0x3740788ab90e8a 0x1ff439283a1091e 0x171c2498499094e 0x2b0432686c70ac6) (w 0x1fa443687af0606 0x17445e447d8a9e 0x6a461d847c8b27 0x170a23ec54d100a)))) (q (q (q (w 0x193c36386b914f6 0xad42dcc3390c9a 0x2f8c2bb8257055a 0x11f43ff85d9101a) (w 0x26340c6880f0606 0x202c2a688050352 0x7a430d447d8f5e 0x259c29283d48c47)) (q (w 0xfb4371862980ae 0x164c23e85d50ffe 0x20143f484dd0352 0x11f6403854d0a9e) (w 0x170c2d9840f0a6d 0x11f623e877a8a6f 0x124c24c88a50ff9 0x2b0432686c70b8e))) (q (q (w 0x17643ff8c3b0ac6 0x15dc1f88be3101a 0x634181825f0af6 0x203c405854f0fd2) (w 0x1fa428688bc8d5b 0x15c371450d8a9e 0x143450783ed07ae 0x201426e854f0fd2)) (q (w 0x16e235bc2790a9a 0x15dc12b82f305f6 0x1764406892d17c6 0x1ebc0f386b70ffe) (w 0x1f1c0c6880f0d5a 0x13744058799131a 0x16e613c854d100a 0x16341f283e91335))))) (q (q (q (q (w 0x15ec2bb800d00fa 0x1f7c12f8c1f168a 0x18c40c687611002 0x20342ea87ff131a) (w 0xc6449d400d8ba6 0x239412b82f3063a 0x79c286819d034a 0x2034496800d0f5e)) (q (w 0x16e42ea85d30ffe 0x153440284dd1016 0x1e643bd88070c62 0x363e3827908fa) (w 0x1b1c35c85370b89 0xbec19c864d0c9e 0x15dc12b825b05e6 0x1f7c4058be30aea))) (q (q (w 0x1f6407818d0ec2 0x362a585510019 0x1fa40c6c1a90c45 0x15442a788050ef6) (w 0x176412dc92d0a9a 0x3432587c711ce 0x30ec44443e9901e 0x1f1c56083e90ffe)) (q (w 0xfa6407800d0c96 0xc3c17b80f30e49 0x79c401833d05f6 0x164a23ec5510ef6) (w 0x2dc14f450d8352 0x170412b86790826 0x143c31c82f30bde 0xc2c18685110ac2)))) (q (q (q (w 0x16cc2da86ab05f6 0x24b403e8339067e 0x20345f1850d0f32 0x79c23e87ff0bb2) (w 0x20143bd87e909ba 0x20042a685510a9e 0x192c13c87c70ec2 0x203c00686c50d6a)) (q (w 0x1f640383e90f5e 0x1dec61d825b067d 0x3432587c70aa2 0x1f42e985d50ffe) (w 0x144571400d900e 0x362a5800c80fb 0x3205bc50114b9 0x14c098400d8ad6))) (q (q (w 0x9e6116889c84b7 0x88a185c619030d 0x11f64d883e983d2 0x9244df450d831e) (w 0x17743ff850d0a1f 0x2dc111450d801a 0x1ffc5b580571142 0x2de006850d0bba)) (q (w 0x7a4286c05d0445 0x1ffc05b89be8a23 0x2de0c7800d0bba 0x2da0c7cb710aed) (w 0x342ee87ff0a1e 0x198a006c8891146 0x302c23e40b78a32 0x36006880888fb))))))) (q (q (q (q (q (q (w 0x11ca287c0f30f01 0x2992239c1a9056a 0x6945de45378746 0x14f630a853c8b1b) (w 0x10122c9c05f135d 0x120a2dcc5870d66 0x29ca28fc5c70a3e 0x2552331c6c712b2)) (q (w 0x196233cc19d011e 0x27c2f046ad8bea 0x1afe00a8aea8d6f 0x1d400383811335) (w 0x133c2e283b30836 0x40c08081250246 0x18142f9868d0d8a 0x129c17586450c7e))) (q (q (w 0x34203ac30901be 0x1972080c0d5071e 0x10442cc438f8936 0x104634c83688767) (w 0x1666325863f1391 0x1782206c3a10819 0x26435b46e381ca 0x130e18484c28d6f)) (q (w 0x15ea3b0c61706d1 0x1ac41b485770766 0x17a42f786170767 0xece34c83b28d63) (w 0x1d123bdc17f0699 0x3a433147998e0a 0xa4415746638932 0x3a448e86628f8f)))) (q (q (q (w 0x7ec102852c8cc7 0x200e047887a8fff 0x201602081d112cd 0x2a4a406c1cb14bd) (w 0xa34156487584d2 0x68c5824287850e 0x227601487fe9113 0x228624c8a09186d)) (q (w 0x235c424c97d1091 0x1c7615f871c9147 0x15e2132c62f04c9 0xec42e3457987ee) (w 0x8ae15b822b0caa 0xd3e1a783530875 0x84c317c2250505 0x84e1148041033a))) (q (q (w 0x62e0c5807f04c9 0x25943a8811d1831 0x2845188a50823b 0x229602e89c684cb) (w 0x14b246ec4990b89 0xf7c42c45438a86 0x24761ef885091d3 0x1fd2496c54b1035)) (q (w 0x1d4a49dc5550a96 0x26fe3a8811d15be 0x1bc21c8c3910031 0x1fc24fcc7f707c2) (w 0x216a3f8c55d0ab6 0x28b626783ed08a2 0x19ca518c5150a11 0x90c1114a5d8932))))) (q (q (q (q (w 0x21741ef87fa94bf 0x26a43c686fc94e7 0x26a44e987008f1b 0x1c1404b86f893a7) (w 0x15543864a7b8862 0x126c5044a938e06 0x19840d0469f8d3e 0x2ab64928ae09557)) (q (w 0x157455dc5510fe9 0x1bcc15f86da9593 0x2d461ef885a95e3 0x206a5b5c3a70a59) (w 0x1b925b8c85d0932 0x1d5a5ddc6f50932 0xc3c42e4bb5976a 0x38440d4bbd8e62))) (q (q (w 0x84419e4be38e62 0x21b4320864b05da 0x306c3a642118c16 0x2c160d38b04984f) (w 0x236410b82191599 0x30d618180e90422 0x139e27584e70b61 0x1ff63fe80a10f35)) (q (w 0x17042e283b10d5d 0xcfc48c84028b83 0x85431a46af8296 0xf408d46358c1a) (w 0xcc028806a986f 0x30f600980689877 0x308e0cd8bf71845 0x66a620c0c900e5)))) (q (q (q (w 0x13744c0428b8516 0x126442e4c4390d6 0x311e0748790988b 0xfba624c03f022d) (w 0xde424b861d0cd6 0x10dc21c84cf081e 0x248c34384e7069e 0x21ec306886d0d72)) (q (w 0x9a45f643ef88a2 0xf7461f461d85a6 0x55c0af86d48cd7 0xafc22885b69897) (w 0xc6c18b8b78989b 0x1c7638e8734989f 0x31463cb82bf0ff1 0x15ea629c1570e45))) (q (q (w 0x206262ac25f07ee 0xa8262bc8570932 0x1fda62cc19d011e 0x3ac2f54c5b87be) (w 0x21de43b82ce81d7 0x1e1262ec13f0e41 0x126c39041d583aa 0x7ee0fd819a8f0b)) (q (w 0x1b5262fc13f0e3d 0x1d5a630c13f0292 0x30c0e7497992f2 0x6540cc824e8187) (w 0x318458f86d6839f 0x3186278819a963f 0x1a7a631c13b0e51 0x524450469f827e)))))) (q (q (q (q (q (w 0x1c3c0ae87d49143 0x52c0a2870098cb 0x52c0ae86f898cf 0x225e44b875098d3) (w 0x31ae0a2813f0ded 0x31ac37c81510e2d 0x31b641d819a98d7 0x31be381845f0ff1)) (q (w 0x66a638c87907be 0x1ba40cd4815902a 0x1bdc0ad86d498e7 0x8045484c2d985a) (w 0x129c3984c75913e 0xfb45b84c7790ba 0x114c4074b719776 0x92c636480f8e2a))) (q (q (w 0x5240ad86f89777 0x1b5c0a286d298f3 0xa945514c7998f2 0x1c3c0a88730854b) (w 0x1264504887a98f7 0x31f605782ae9413 0xd3263fc5db1085 0x320e0bc8c818496)) (q (w 0x1cc2642c32116d9 0x8345434c878aa2 0x10e2543cac90926 0x1a1c4948c89919a) (w 0x2540938041099e 0x2a1c26786910c22 0x1d52645cbbf1592 0x322c0a285db137e)))) (q (q (q (w 0x154442e49bf950e 0x20524dfc9bf150f 0x1faa645c3230642 0x29cc2ae87ad1412) (w 0x2542298145137e 0x1ef445083ee9413 0x154442e885b1036 0x5144df8a090782)) (q (w 0x175c2ed809508a6 0x2bec492887a87df 0x282626e8a1c937f 0x9b45048a0b149d) (w 0xfbc10685db1302 0x13b45fb8c7c9417 0x293e07e8982943b 0x293c5fa4a1d943a))) (q (q (w 0x26043338a1d05a2 0x10c405a820d1592 0x21621f7ca0b07de 0x287642e881b14ba) (w 0x51450583ef0aa2 0x2562eb809508a6 0xfbe0d380af0561 0x123c248857f14fd)) (q (w 0x10c41f7886a9417 0x25416b80b5041a 0xfbe1918c82812b 0x2a12527cb71099d) (w 0x254564800d041a 0x29761068980812b 0x11437280e90db9 0x296a542c1270246))))) (q (q (q (q (w 0x2fd252dc19517de 0x2a6a460c5ab1182 0x3d42454a9b8646 0x19ec56b8ab08917) (w 0x13d41b8883315ea 0x20ce1d0867c8cf7 0x2ec256bc1951609 0x25fe133897f0622)) (q (w 0x260e4c18bf51695 0x111257ac20d10d5 0x7ac2974b0586e2 0x5e60bc811896e3) (w 0x2efa152c2a50521 0x156c3a64095812a 0x2fbe21e8a009763 0x1c3a63ec5570e19))) (q (q (w 0x323604a8c838aa2 0x323e0ba8a9b0699 0x16541ae861d016d 0x13c426e85490336) (w 0x26d4125877a816f 0x2dc1038c75074a 0x1ba230ec4dd148a 0x2602374c19b07da)) (q (w 0x32342ed820d0c3a 0x81c102834c8ef7 0x2de26e8a45016e 0x304e26e85951825) (w 0x2972648c3310699 0x69c15880a91826 0x29123bdcc8d0ef6 0xc841918bf518c2)))) (q (q (q (w 0x22841d0881a98c3 0x83412786ef0ffe 0x206c03189ae9143 0x324e2498499023e) (w 0x16d418381b70599 0x1b1c35c8ad90b62 0x324c26786890d16 0x22845dd8277010e)) (q (w 0x20e442d885917f2 0x2b2442e87bd0ed2 0x2b5c630834d0aa2 0x1dec2ed8c8302ea) (w 0x6de14d8335012a 0x21c01988b50229 0x154456486ef1776 0x31841a681b70292))) (q (q (w 0x1dec6418ad702ea 0xc2447c41b7812a 0x1cc409f82cd894e 0x21743de885b10b2) (w 0x176c3bd81b70aa2 0xac20dbc20d1302 0x1a2e0d38c130152 0x216a05bc5db016e)) (q (w 0x34228877b8aa2 0x23e62ed877a9143 0x2fb406a808704e5 0x114447c4c138152) (w 0x5d405b8c13001a 0x1a2c30e40b78892 0x35a30ecc8d0bb6 0xdbc13980190512)))))))) (q (q (q (q (q (q (q (w 0x340548bed088a 0x323422488bf08a2 0x176c30e8ad7036e 0x354211897681af) (w 0x22840548bed0886 0x2dc2ed80d702fe 0x29740db8449191a 0x93464840b795ea)) (q (w 0x2efa06bc1950326 0xb6464140b7816e 0x2de2eb8095016e 0x6de50f887b0e4d) (w 0x282452d8beb1181 0x3cc4ff461d84da 0x724282468b83be 0x2aa44c048a1834e))) (q (q (w 0x260a460c20d062a 0x2b240f5897f116a 0x25de05b820d1302 0x287454f84071455) (w 0x3422885511302 0x65c608808f0152 0x83430e89770326 0xb6447c85ad016e)) (q (w 0x1cac0cd461d991a 0xc540ba834c91f3 0x187630e8af492ef 0x321a4c1c3131901) (w 0x2dc30e813f1182 0x230644c861d8bae 0xd34126897f16f1 0xb640bf8983182e)))) (q (q (q (w 0x2dc30e86f91182 0x114c4044095812a 0x1a8c40340b78e1e 0x1a8e07689348c3b) (w 0x1c9637b84530e49 0x1da442c800f1035 0x16742ae85510fca 0x230602d89b48b3b)) (q (w 0x2540b280ed0262 0x66c0168c74926b 0x29144d884f111c6 0xabc1588269034e) (w 0x1ab24bfc4dd0156 0x16e440d869104ae 0x1bbc41984a7145a 0x2b2442e87bd0e62))) (q (q (w 0x13744bf800d0aa2 0x24d461685db012a 0x20ce02d8ae28d5b 0x297410686ad10d5) (w 0x1964487865c8d5b 0x93c44e81308cbb 0x594630834d01da 0x2b5c04a820d1302)) (q (w 0x130c377424f8d5a 0x21743de873117f2 0x176c261c8bf0aa2 0x11141b889b4917f) (w 0x22fc224832f0156 0x25435685db0996 0x93e106886b049e 0x16e2356c16f04fd))))) (q (q (q (q (w 0x4cc09882ab01f6 0x13744bf8aa3009a 0x24d60268b3c917f 0x1ab406b88bf14b9) (w 0x176c127809502de 0x22ce02688b281af 0x35e10680d710d5 0x1ab604a86ad049d)) (q (w 0x167245fc55118f5 0x261c19788bf0aae 0x16760b789350996 0x22fe02680ab0265) (w 0x176c45f855b0b39 0x2540b786ad01ae 0x29453640d7849e 0x25406b816b049f))) (q (q (w 0x167602d895e81af 0xa92356c34b01ad 0xb5c16d820d1886 0x4ba152caf501ae) (w 0x2ac53648bf81da 0x4c402d8ac892ff 0x130c4ffc0ed1307 0x254265897f065e)) (q (w 0xa9406b82db05b2 0x15445dd42a58d5a 0x134098801f00de 0xb4416b82a502de) (w 0x2f9a06bc0d7012a 0x8241de42a5839a 0x8ce10682328413 0x29ea16bc4ef0719)))) (q (q (q (w 0x9345dd42d98536 0x58e0b1827e85b7 0x1a7213fc2670529 0x13a429e429589d2) (w 0x1d609f8074871b 0x4ba1dec3031479 0xd1417a44c381f2 0xd2c13682af0252)) (q (w 0xabe1d18b4e8253 0xabc1b28933149d 0x23c1558b830a16 0x9c09a42af89c6) (w 0xbd417b81eb055e 0x5bc09b800d068a 0x4a42ed816b065e 0x21ac265809501ae))) (q (q (w 0x25406b80f9041a 0x4a407c89828253 0x238a094c0d7012a 0x2f1a09ac16f1182) (w 0x35c04a81350256 0x2ac06b84c30252 0x1b5204ac0950252 0x66a06bc6e50936)) (q (w 0x38c58341298402 0x2562eb80948257 0xba209ac5511051 0x25409a420183e6) (w 0x38c39b40958bba 0x1ec4250871e855f 0xc4c1888b6c865f 0xd2e1908822868b)))))) (q (q (q (q (q (w 0x1f7a261c3210699 0x81c5ee434f869e 0x201c22b870c89d3 0x14f60d1894c8a17) (w 0x1eca34ec1a91545 0x1fd2356c7af08a2 0x1ebe434884b0ab2 0x212e42985531099)) (q (w 0x2c7c3738c630e91 0x230602e8ae290d3 0x24ce45188e38f5e 0x133a457c057115d) (w 0x4e4394494d8932 0x22260ca888892ff 0x1fb24c1c0df05d5 0x12845ed4a1d8a9e))) (q (q (w 0x28b660c87509457 0x216c40484511051 0x1ab635687c0947b 0xd3204ac0950505) (w 0x7a46054a4f849a 0x13842eb80951146 0x9a43748c6c94b7 0x1ba612282490482)) (q (w 0xab410e8ae30f5d 0x2544518a5b0dd2 0x228c28887ae843b 0x87610e86e9812a) (w 0x215252dc04f07d1 0x8744434a7b8a96 0x188c5cf421d8bba 0x9a427182490bba)))) (q (q (q (w 0xab414084ed16de 0x87404a81a908c2 0x8741a486e8843b 0x188c1a482808c47) (w 0x216a04ac21d012a 0x152c413421d94f6 0x319c634873e8c47 0x2a7e0ad86de8dd3)) (q (w 0x436038810d00d9 0x28e426f827f0b55 0x1f8c1a8427f84da 0x14c51443518ece) (w 0x28a607a877e89bf 0x28e617b831d1845 0x28e651c81df1845 0x1cfa54fca9f0e01))) (q (q (w 0x7a412e4b0798ba 0x24ce499886a84bb 0x256a59ec1730229 0x23361ea8393119a) (w 0x22062b585671101 0x1c5a3c2c7850f91 0x2c1e58381570296 0x2eee3e2814b0e85)) (q (w 0x2f1e3e8814b0e99 0x286a45bc5f5116d 0x5845eb46c98d92 0xd7c20e83749437) (w 0x1ce21bacb250812 0x1d3a20ec74d0ab6 0x114400647398aa6 0x1fc63f88282964b))))) (q (q (q (q (w 0x11f23dcc55b0f71 0x1b0446c447d83d2 0x1f462ad87d097af 0x1fda5edc3a30fe5) (w 0x8a45b94be79182 0x1ce639c874c97d7 0x2fb60af815d0da5 0x1b7a605c6a10989)) (q (w 0x3046625872102aa 0x2d3a609c1e505f1 0xee455e4b4f81fa 0x16c2f14abd86c2) (w 0x20364068ad69833 0x272256bc6bb1391 0xe8c5a74c2381ba 0x272435d857a969f))) (q (q (w 0xb6616c87988d77 0x1a8443989ef14fd 0xd4629983508f33 0x137a625c1530da5) (w 0x56436a4c5d814e 0x312c37b4c61829e 0x1bbc0ac870e9897 0xc3c2c5899298c7)) (q (w 0x2a5607d8a9498eb 0x232640c9b10261 0x23606980d9051e 0x312a069c35513e9) (w 0x274c3c949f598c2 0xabe157882093a7 0x312e49d854f10a1 0x1b560a3813d0da9)))) (q (q (q (w 0x2844630c0e90901 0x30c43a44a1190f6 0x1aa618cc790e12 0x2eec3f64c79854a) (w 0x209c0a587d29777 0x321e0a587c89907 0x1fb43e2815f0dc1 0x32460af86ec991b)) (q (w 0x1c4e5ab814b0e25 0x1d3a5abcc870e8d 0x4f43934c879906 0x4e439f4c938e8e) (w 0x1bda09cc7210e02 0x9340394c958286 0xf7c3d94c978026 0xeec35084c89933))) (q (q (w 0x21c264dca4309ba 0x1312604cc090126 0x209a64ec35d06be 0x5643734c919922) (w 0x1f4a5f6cbed0e12 0x204264fc7c50aaa 0xeec6054b5796ae 0x1fca605ca4309ba)) (q (w 0x2042650c93b1896 0xfc452a4b9b9736 0x14c4350887314fe 0x124c3d78a4309ba) (w 0x21ce3e283030d43 0x1a842a783030fa9 0x1eba350cca110e6 0x177435048739816))))))) (q (q (q (q (q (q (w 0x1faa350cca110e6 0x1a84439c81b0a9e 0x302c2788aea8d43 0x3284521869b1936) (w 0x198a34dc7af0d42 0x1a8630586638c82 0x295642e854f0ff5 0x153c42e469b8d36)) (q (w 0x325609e8c949947 0x14b4652c1e90505 0x65c2778ab6994f 0x4f43a4419789da) (w 0x13b658387cb0e52 0x290a490c9210245 0x167c2634b078b96 0x167e52184dd0776))) (q (q (w 0x1eba56dc35d15b5 0x1a6e34d8ca1160e 0x2a7e5f68a9f0f95 0x2c1e26e836f0a05) (w 0x1f52629cc530f89 0x287441448cb9196 0x1be40a78716943b 0x1eba09cc139192a)) (q (w 0x1d0a64dcca11936 0x2472541c7231506 0x32643de4ca98aaa 0x6945184c998f5a) (w 0x2acc0858c129463 0x153c3de4ab384da 0x1a6e34d8cab8f5a 0x292a656c55d0505)))) (q (q (q (w 0x251a525c41f084a 0xbec5ba40ef81de 0x36a657c33b0452 0x2acc2bf8bab002e) (w 0x2d2c17c8bf51712 0x42c18b81130636 0xd8c26980ef0a1e 0x12e425e8bcf13da)) (q (w 0x5e65081e71936 0x3be1dd83b712a1 0x302c0778a4b0989 0x1a6c6508017193a) (w 0x65c5838798802f 0x5c65087af09ba 0x2824079827e802f 0x1a6c6508c9b002e))) (q (q (w 0x3bc3f840178bb2 0x292c262869b01df 0x5c64e8ca11816 0x452085c5d5002f) (w 0x17542cf4113817e 0x54c36b4197802e 0x32bc19f427f8e2e 0x12e662987ec8637)) (q (w 0x131639881571051 0x2b6c52580ef098d 0x1a6c65081970216 0x42e2aa885081df) (w 0x65e416814b0ea9 0xa0c09a8ca91575 0x290c25f831f0a1e 0x3bc34d80170b96))))) (q (q (q (q (w 0x5bc59340178f5e 0x5bc4e0816f136a 0x9fe36a827e81df 0x215225fc9cb0ff1) (w 0x1962263c7f90aaa 0x2ac22cfca2b1342 0x2b6234dcaeb17e6 0x49236ac2eb1342)) (q (w 0x120c34186110792 0x95c4cc47998786 0x6a459782b3056a 0x1fc62ec882a8567) (w 0x1cea4a8c2230505 0x255216cc70505b2 0x249421d47058612 0x182c4ac8480924b))) (q (q (w 0x1fac1fb8a829333 0x30ba3f4c7e90ff6 0x14ba4d0c12310f6 0x45a4dac1e717fa) (w 0x12bc34d49c18066 0x272e14082828d37 0x282619e8b8d0452 0x8845c181dd09c5)) (q (w 0x21bc0924a2b8486 0x1bc2521c0df1666 0x37c0924a4b847a 0x2ace0e288889507) (w 0x266a1e9c3d30fed 0x266a207c40f0102 0x1bc203bc41900ee 0x57c3a9873302c6)))) (q (q (q (w 0x27e220cc14b02ae 0x4dc0b1866500b6 0x262c41988529337 0x175c43083df0fee) (w 0x216403782490f16 0x37407c801f0f7e 0x554378804d0262 0x1f5c09b899b0e66)) (q (w 0x281c3eb498b8832 0x9345b6499b8de2 0x2fc043806907de 0x154442c49f9817a) (w 0xac4cd8a078f16 0xb845b6499b804a 0x2c1e1eb8c5a95b7 0x2db256dc2e315b5))) (q (q (w 0x2b6c1a68321174a 0xe1c5834b33807a 0x2f2c0bc842506c6 0x21645b680870642) (w 0x2b6c599824d00ce 0x1ccc41f803d007e 0x2db41268c3c82f3 0x27e408a83230642)) (q (w 0x1ca0bcc73302f2 0xc845b68013003a 0x2c0a00ecadb069a 0x18c1268b6d010e) (w 0x44c1f7401d803a 0x5e400e803d0646 0x1c4437887331336 0x1d4c0a28149027e)))))) (q (q (q (q (q (w 0x10643eb81371316 0x18e6208114803b 0x92c01e832307de 0x21c64b8b6c8227) (w 0x4c64241798226 0x2b6c0bc80d1022a 0x293c5b641798226 0x2b6c043810f084b)) (q (w 0x19c2618b6c9317 0x5e44c580d10026 0x1bc4399811315b6 0x4bc3a98149027e) (w 0x7420c87d7026e 0xd3403380d08227 0x316a033c109020a 0x47c03289e507aa))) (q (q (w 0x545b68321069a 0x20fc06880d50026 0x1092032cadb10b2 0x19c0328107010e) (w 0x15443c5406595b6 0x1bc082c05700cf 0xf442c83df0fee 0x1bc439980650496)) (q (w 0x1f5c09b8149027e 0x196089801d0832 0x44c0328a6b0ea5 0x4ca032c01d026e) (w 0x56c3a986f1009a 0x740328711028a 0x1774415401d826e 0x20aa084c01d00cb)))) (q (q (q (w 0x136c1f141138baa 0x1bc40a3875310b2 0x4243eb801d1056 0x153c26d87f682f3) (w 0x213220cc01d1056 0x2bac1eb836d0a9a 0x41400e882b107e 0x10643a9813d0e66)) (q (w 0x4160bc81090fae 0x4140bcc54f0fed 0xe640bc410590b2 0x11dc42c854b10a6) (w 0x11da1dfc3bf107e 0x74415883f006e 0x4dc26a8477077e 0x74415883f020a))) (q (q (w 0x10661ea8178877f 0x13403580c70265 0x6f428484e0884b 0x1cc2a38bdd0392) (w 0x21c065820716da 0x9c08b811b1402 0x1064104802500a2 0x10943a9813d0e66)) (q (w 0x11dc1df82090772 0x1f5c09b84d508da 0x41442c85d50212 0x7600e882b107e) (w 0x1ca0bcc05702f1 0xfc1dcc1170196 0x19a1dfc4d508ee 0x4dc098885900b2))))) (q (q (q (q (w 0x7437881470ea6 0x1ccc07681090fae 0x1bc40a381530ea6 0x7608487d7003a) (w 0x1bc40a781630e65 0x1c440a1875302b2 0x7608487d7003a 0x100a033c16b025d)) (q (w 0x27a2084c60d0be2 0x22741134419809e 0x7941558bf70442 0x271c5c8819a884b) (w 0x247c21c44c383ca 0x151e1fb848489b7 0x1ef23c5cad71681 0x25c3c9489d84be))) (q (q (w 0x7cc176498b8e02 0x1e344e941f983f2 0x23d647a82828f1b 0x28e24cdc0e917ad) (w 0xfdc24049d381f2 0x1efc19687b093d3 0x6dc4d087b0865b 0x24c0a1891a836f)) (q (w 0x27e60a18c089343 0x1f1218dc1e70635 0x19a40eb4a3998a2 0x12140f883ad072a) (w 0x1a0417782eb18c2 0x15ec35586a90bea 0x13743d741d781d2 0x77452f41f19942)))) (q (q (q (w 0x19a618d8282872b 0x1ca527c4bd1891 0x21fc09241118222 0x297e18a82f690ff) (w 0x764189824116e9 0xf5c1cb8b1c94d7 0x126c2414ad787aa 0x2be657c83d695b7)) (q (w 0x120a312c6250c59 0x2d0228ec5c70a3a 0x2845ac8c1f0b5e 0x1a9c49186830c72) (w 0x197a316c3f70cfe 0x2b6a33fc44b089e 0xb644ba4adb81c6 0xfac49e42d98f1a))) (q (q (w 0xe1c4f243e787ce 0x24ca1c3c3d507ae 0x279615883eb8352 0x8840df820318d9) (w 0x7941f5828d851a 0x943c049e593ca 0xfac0f289e5044e 0x2562ed809487d7)) (q (w 0x1b424f2c0f91825 0x31b41f582a9038a 0x89c02782549607 0x2c760f28b078da2) (w 0xb440ca83eb0552 0x21c419d42d19606 0x76414682f29607 0xfac15482a705a2)))))))))) (q (q (q (q (q (w 0x21c419e41d9855a 0x8a418887d5027a 0x20ec4e28b730336 0x1cc406e875105f6) (w 0x7640d180f3004a 0xfac04789e505f2 0x1d440a388f683b3 0x2dbc02c86ef0faa)) (q (w 0x884020804f0452 0x76413382ab044e 0xfac047883b05f6 0xbdc155889a83b3) (w 0x7941f581d905e6 0xefc35f807083b3 0xaa6181849c851b 0x135457580151875))) (q (q (w 0xb460438a4f08ee 0xa34123824318da 0x1bbc387873100ae 0x4dc0a38143027a) (w 0x23fc3a887d51076 0xefe2a68816851b 0x2e9a168c2d10335 0xbe40f143eb8746)) (q (w 0xaac59880b283c7 0x1f220f1c0d503c6 0x27343dd449d9926 0x11fc34186530a96) (w 0x34082849d07ee 0xb4c1428b310b0a 0x89c0f182b51206 0x10ac0cd802f074a)))) (q (q (q (w 0x277c4f783630852 0x124c1db838707d6 0x15c43e83930baa 0x41614682d111fe) (w 0x11da146c54b0e5d 0x41426a82d18736 0x11dc26a410590fa 0x1f0415f87a8870f)) (q (w 0x41645a81048d7f 0x2482168c2d110f9 0xcb6050832d1856 0x1e7c3c885330779) (w 0xcb43d089370f26 0x2cc4006858512ca 0xad448182d3050a 0xd8c214842b03c6))) (q (q (w 0x67400a8aeb13de 0x303c011822700d6 0xf5c1b283930baa 0xedc24988b5020a) (w 0xb440cd887d09aa 0x15c12182290492 0x41602b8ae3048e 0x135425783eb13bd)) (q (w 0x78e2ea839708ee 0x21f40f188b30209 0x4141d28980820b 0x4f439a4105947e) (w 0x7457041e38fb2 0x1ef2168c7a30ea6 0x1f2a169c81b01d2 0x1e3c141432d98ce))))) (q (q (q (q (w 0x10e448f8c1e872f 0x307c48c8abe876f 0xfae02b895e877b 0x10ae050895f1015) (w 0x14ce1d281e90a5d 0x2a5a40bc54b10a5 0x5cc5d94871896a 0x240e02f82d09137)) (q (w 0x79c11181bd1179 0x1ce0bf8072926f 0x2736050892515c1 0x15224f2c05d0f5d) (w 0x16f429685a906c2 0x28c428a84e317de 0x9b40c989e50b1a 0x17401481e5054e))) (q (q (w 0x1b441018b1c93cb 0x944f282ab0f02 0x2bdc21b49e5812a 0x20940a2870a93df) (w 0x50c1964a3f8e9a 0xcb637487090e92 0x612374c0b71051 0xd601c80350bb6)) (q (w 0x61403689d105ed 0x61607c82a50262 0x77c07c84ef1809 0xa9404a8184854b) (w 0x66c0ef85d9006a 0x141453084ef13a6 0x99c02d81311146 0x138c07c80a50556)))) (w 0x1acca104da 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(6,1753174),(7,1282437145588709876344517400990511179273355296),(11,1094496220117393614),(14,16241279009),(26,75264266189510909841629335),(49,3813551096499689358700880822673548),(50,133053859905632),(51,869282149592932502),(57,7121235930108675588232),(58,2535548817783202240660741470543901),(59,2028471240184721324206693776793606),(61,2271877479334687806636249575604240),(62,15772278929),(65,69289822828910869351608530264234631194),(70,65289816399338940839149704),(74,1581239),(91,963853890657984601),(97,574459795310133834048288792727),(105,3911169165216524156934),(107,8043483056850581823504),(117,122407096840672632358789126),(119,1008919579181981855),(128,55616786528941771532173456),(130,68917073685209472639901841),(132,10588822942266880737311),(133,15704391759),(134,6973661979718022447240),(136,66799645508284469707153544),(137,139104462192736),(142,16308748318),(148,1067478468093370536),(149,29319808829438023770046493),(154,15033172015),(156,864778000343957537),(177,10671595665),(188,8929012341334403334257),(195,10847144907794660253702),(197,34456821090472030252523526),(198,1058472919918108847),(199,1589834447854518322),(200,14905419600110310195234),(203,9150593953745940783137),(208,12027736546106405347334),(214,8929260061856581927062),(219,86446239720617418101612566),(221,125732122414916735919767560),(223,101716571013289),(231,99517682008208),(234,94904624852840169098043423),(235,19109802617489906538005272892369387551),(236,102816619552880),(240,1139539913509134509),(241,9150449837458353037343),(248,16309313742),(250,25942769225122153478127861994331950864809295323162),(252,1414190210337841178),(253,1026919682966642856),(255,6494042138999046414478),(256,11585046203638290464813),(260,16913375373),(264,86742825904327641916506138),(265,3288653839),(270,16644915320),(277,284361177655804617240669902433188085618758873109618722),(278,1058459725644292241),(279,95667175825457),(280,6863017558368784269427),(281,105562780344367),(287,32040223946947669793529928),(295,100616052662425),(296,105564995960976),(297,1013431422864801934),(300,9150625516330419536014),(301,788217906391629969),(302,129207784661167),(305,11289668611578937106450),(306,26296202859679909463449626),(316,76170997623370207697690769),(319,711654512695713825),(320,127005875372207),(321,1425454),(323,103916131229862),(325,1103507265045233832),(326,128653330358300),(328,9298276039463032791218),(329,544757696257672149703024877708),(330,277331515939597768003812868140),(340,309512818472836928721450778650),(343,9298140883638609731611),(345,4685689757393953241241532473016346),(354,11806208973589042167833),(358,309521584070576445756839034909),(360,86447125146319662665621518),(361,981886980864598043),(363,1094502817254269082),(364,337595668729131504088866364965738403586062),(365,869293696008462448),(389,14352026281799475060742),(397,96722736381154319414001696),(406,1008911880251703329),(407,8043618171438351753274),(418,8929093430319905046642),(421,67706967192906584519057504),(423,188030850195478),(424,579393721486876025016562384936),(427,12618009843415447429145),(429,14794739153262386675778),(436,194620672491619),(442,8929260079450915717270),(451,8412728728487684472985),(454,277331515939561726010775109666),(455,12765583798204147130397),(456,128104380104841),(458,1058442131310518414),(459,1058448728715903022),(468,972895731106570441),(473,8276139231400080858977336694308914),(475,284752808613717738307371589654),(476,4462667431979057076604786407776396),(478,309519768837001462063827255318),(479,126458467852378),(489,8929133967661333364814),(497,1089984369185931377),(499,14315123814493300736017),(500,129204428857486),(501,1040449725315539089),(503,869295894763380881),(509,12470512453668838203410),(513,11437373169657520111647),(515,133055739773139),(518,129207784661199),(519,2028471242300489109524074929020934),(520,224307486441571),(523,123159128227894),(524,7084337932861922992192),(526,126455515430942),(530,581900734135753303782763856023),(531,1135043461982863577),(533,599232802117798418224710410263),(535,73752592536779443454320793),(550,122408203798455938494070850),(557,129207314800655),(560,1117019716348993711),(565,1121520016703504534),(569,1040432130981044275),(571,1026944424662892697),(572,1121521666105114777),(574,138554237534383),(580,130306826453197),(581,990912328639266973),(590,8043645194137707954209),(597,16926990841650492131713038),(603,10551929440373620023313),(604,8265069192108703334433),(605,1139536065151606984),(607,9298276038911934242894),(608,1139536064882999453),(609,8412557569709665632398),(610,1008892085954682913),(611,136355147006072),(620,129204361674911),(621,1400667868462891030),(623,788217356233130129),(624,16242229475),(625,16242262243),(627,206716307021912),(628,9298226495469085237418),(630,1008911880251736097),(636,13651113095330674655303),(641,1040455772025569454),(643,1040455769877454919),(645,8634040080387332194393),(646,113811266068650),(647,103366643802269),(648,129206509240495),(651,128108541313191),(652,136355079848104),(654,940939006552453628518105317402),(655,7708172341677700124820318760296474),(661,10847144907794660253719),(665,129207784562863),(667,14698537135),(669,14020088496555383291949),(670,8670811988390934077609),(673,1058458625931321514),(674,138554371817676),(675,12765664862997775466522),(676,138554371571884),(687,14610325767817192390702),(696,122408351372412926619615298),(700,13651113095329869389874),(710,1121523315976298665),(713,1058466322848276639),(714,15772434639),(715,123617129618052973334986786),(716,11843327642267988451354),(718,127008023109791),(719,37783396492986988307562525),(720,37783212025555599678210098),(721,1139544311555645621),(722,1135043461982863572),(723,1117027414004367540),(724,9298262511619103187123),(725,9298276039463032750258),(732,1094498968896454834),(736,63140865388219903370051416335550316610),(740,1117027413668823244),(743,6863017556719449718934),(752,1751936541212688390),(753,14698537102),(754,1769950939722170374),(755,1787965338231652358),(756,14315123789751604543522),(757,1823994135250616326),(758,1842008533760098310),(759,15089887040847405711394),(760,3449143),(761,3514655),(762,3547451),(763,824246703410585742),(767,3514649),(768,3547417),(769,3416349),(770,3514653),(771,3547421),(772,3121439),(775,932333094467453073),(776,3547423),(777,106113476067358),(778,14647165183078376472610),(779,3187043),(780,3186983),(781,113811198918822),(782,8634085150470546735193),(784,14905428604010761609222),(785,128657893761120),(786,2908467),(787,262473513392659557448776220706),(788,71032915320552444975767697),(789,1121530463204868153),(790,859166961513258265664530341919),(791,96768164479022),(792,3383607),(794,10588683330128273858582),(796,3547447),(797,96768768606367),(799,3383611),(800,3416379),(803,13872496542762679066649),(804,133056746512539),(809,3547457),(810,14942313105852063088706),(811,1135036313881764015),(812,11585118278274758623261),(813,102266997989527),(814,37782326473739374294351901),(815,15052993570294320398402),(817,1032515439619671655611281924127),(818,87971601817742),(819,76171255918323485374070991),(820,96722736381093845670412320),(821,123315045737123898500702274),(823,9150593972441799458873),(824,74962366992199753001402566),(825,284755528881373903497283764246),(826,3514711),(828,50478224155869445255217178),(829,9150675058678522634447),(830,1135036313882026186),(831,123314123386405015691821122),(832,3514715),(834,11806208973589243494429),(837,106115422855325),(838,3514721),(839,1008906379672862737),(841,123157517303862),(842,1562766664964194318),(845,73148535509391543813988509),(846,9150625516330956480680),(847,29319808829440772280672285),(848,710651029405472784137509625887),(849,113810192195741),(850,3416435),(851,3449203),(854,9150593984536695742522),(855,240186664156269352916145717279),(856,4125806661722910743014263376384913609589063714),(857,133605831123122),(859,14351864157160289329175),(860,3449209),(861,284755830743754298146871984154),(863,9150449853946866901047),(864,1292583126337929242),(865,123617277192009961460531234),(867,3416445),(868,512550096525354522710328467478),(872,11812593830),(874,309521584070553912365539541018),(876,12214460470),(881,117570471193471488694116358),(884,1008923974476628057),(885,126453501706337),(898,309502843506551433487194472470),(905,864777996383936545),(909,13825916982),(910,9150404801458388541468),(914,7895909108658951888924),(924,128658296782878),(944,213862125977699),(952,1490998),(953,12215115830),(956,15704965174),(957,16643981359),(958,124807925784691),(959,8412701696994047139994),(960,103366643802266),(961,129758144315567),(962,8043645193034236928064),(963,113261912268854),(965,287236849089221411937397956634),(966,1116998272919207993),(967,1058448728716075162),(972,3394610780561505247258),(983,1884366),(987,837768498281513018),(988,126456319918127),(995,76171477315281164491440278),(1000,126456722620463),(1012,7018337710537631101633530939990094),(1016,136905438937184),(1022,8043744286519219970071),(1023,129206173704365),(1025,10552217703737335218207),(1026,1040432130980929551),(1030,8929264587446643253417),(1031,9298122867041077305433),(1034,981883686357368922),(1035,133056611369073),(1041,1008905284121591904),(1049,15772278943),(1057,1116991675178483832),(1059,1135006073687965820),(1060,15705358442),(1061,133056612319346),(1074,1094495120471548102),(1075,136354475917432),(1076,1008893188419747873),(1077,1884334),(1078,3383583),(1079,2629919),(1080,139103993290909),(1081,14631419994),(1082,1139544311555612853),(1083,2434136759790973803798492227059736),(1084,1117015863091658841),(1085,10551947470165694996502),(1086,113813010899089),(1087,19647110820264355939172366),(1088,4464621020978478514208),(1089,8264979067335235330075),(1090,1094503917638443206),(1091,15436873824),(1092,8929061902373466005673),(1093,1026940026482163865),(1094,1544752266454679566),(1095,8486484160886587252763),(1096,2892063),(1097,10604044318),(1098,571996609764109550677930729494),(1099,7121168378863849054238),(1100,86871083065374),(1101,65289410557456870878118033),(1102,837732760126152755),(1103,1094503917571096746),(1104,1040455771018895529),(1105,1917158),(1106,113811198918825),(1107,127008023109834),(1108,14020088505352482938909),(1109,1695942),(1110,1026937277166215368),(1111,70729798187710879930073185),(1112,15503909071),(1113,111611168940177),(1114,1695899),(1115,130872714015405558066536474),(1116,14765744335),(1117,129206509478030),(1118,1058448728514674830),(1119,87971601817750),(1120,15772278959),(1121,981870488190722141),(1122,113813010628679),(1123,86441553801713007995387935),(1124,708131022280062442320593084447),(1125,864776897878794299),(1126,62567150450249943745183770),(1127,8670739917045080899614),(1128,15436562490),(1129,13892116495),(1130,15436611648),(1131,1884267),(1132,10551947470165694996494),(1133,86441775180659589822799886),(1134,14020088509750865256508),(1135,1008911880251637793),(1136,1013397337400287374),(1137,15772467375),(1138,11437526296992653131814),(1139,11806479192865622130736),(1140,133048558166095),(1141,129758144102575),(1142,10551974489564368805902),(1143,102266998014131),(1144,2629947),(1145,309514328670813196232205615135),(1146,1044962122311065646),(1147,19647258394216945615552526),(1148,810742502202245148),(1149,968361891486441614),(1150,968361891486449817),(1151,932341340871843994),(1152,193138595101796551330933891078),(1153,5801368372192018433410412634103822),(1154,2892097),(1155,3121473),(1156,309521584070549411513952895005),(1157,3383643),(1158,29319845736440270149648410),(1159,2842939),(1160,2580767),(1161,37783211917454912755327005),(1162,8264857495984155508782),(1163,309521584070535900715809177632),(1164,2629943),(1165,19647073926779507122053142),(1166,128649974784079),(1167,2810167),(1168,16926990787607296603275286),(1169,3449175),(1170,1292580927314640918),(1171,26599578080260235488083990),(1172,3383639),(1173,2547999),(1174,14630608986),(1175,1040432131183337622),(1176,9150593984536427307062),(1177,230),(1178,120407261962385),(1179,1058448728514699406),(1180,932341891634380959),(1181,1687659),(1182,14315123807345938333762),(1183,13825720350),(1184,113262583488576),(1185,13825998912),(1186,120960977592474),(1187,96218006151322),(1188,12617998514),(1189,29319845722916825407553568),(1190,12987070831177367224352),(1191,96217939001494),(1192,96768432914478),(1193,932341340804694166),(1194,18136064257745605194104854),(1195,1094504467595583658),(1196,3416411),(1197,27506309415048039130251290),(1198,1544785255830536218),(1199,127008023109774),(1200,13893157039),(1201,14832607381),(1202,15704768542),(1203,1040432130981970062),(1204,963884133134033071),(1205,126457662914590),(1206,128656686170142),(1207,1134992872366907451),(1208,309517654212968340240143351840),(1209,113262583988288),(1210,19647110820264355939139598),(1211,7121285486749087408281),(1212,9298167906338033598497),(1213,113812004274351),(1214,1917031),(1215,8264843959342521901081),(1216,1917102),(1217,11584825526706189361181),(1218,128657894260832),(1219,1135030266030686301),(1220,129206173802669),(1221,7084369463005371957271),(1222,3383667),(1223,3039553),(1224,968361341596418201),(1225,37783211921949166198521888),(1226,37783211921949165929889821),(1227,3039543),(1228,1292583676697788442),(1229,27506087995559712257204238),(1230,247607957051759260403119570950),(1231,13872496542212319518776),(1232,2398324453952576544793),(1233,9298275992726473170974),(1234,1711471770639171692),(1235,13651153631026661179442),(1236,1116976274834137143),(1237,19647258443765338347929626),(1238,15772434587),(1239,129207314800782),(1240,15772434575),(1241,927820695659618382),(1242,1058470169864003759),(1243,1058448728581857422),(1244,123155906691102),(1245,7084261359569871495198),(1246,13651108582383788974135),(1247,284753715345052498618726211606),(1248,8117288054694580748433),(1249,118211393175753),(1250,103915594293390),(1251,96218677321870),(1252,11585073225236054728730),(1253,127005875372078),(1254,26297162157928485549760526),(1255,1396207697464320022),(1256,9298023808193931911324),(1258,972895730905194646),(1259,1013428127551529110),(1260,1094495120404332698),(1261,1035928531555958934),(1262,1040449725315760270),(1263,1026944424931451080),(1264,7084252354570109820987),(1265,113812742463633),(1266,623997042332009209932501147791),(1267,113813010899103),(1268,12765664863547799822362),(1269,864790646137094288),(1270,1026944424662982860),(1271,35063091916325800731099158),(1272,32039412254177977467813894),(1273,129204361674894),(1274,702645114417717281),(1275,7121222423158889595028),(1276,2398346975798534291481),(1277,1094477526070509718),(1278,1094477526070542490),(1279,87971601817647),(1280,119311374598343),(1281,106115086680118),(1282,129207314800838),(1283,16241770610),(1284,96722588789153246367678496),(1285,76171292811807783361339546),(1286,1013428124329910414),(1287,133056142303399),(1288,27808651527885493341773846),(1289,14765744338),(1290,16926990841650492131688462),(1291,11806479192865420607517),(1292,109412682498185),(1293,824246153520562329),(1294,15034073184),(1295,10551803340134145040406),(1296,1040449725517127830),(1297,12765709902292852490266),(1298,1013413832088191132),(1299,4612172457219889520669),(1300,1026941125121343645),(1301,599232802376341099175820443793),(1302,15436333086),(1303,11437373169657520209951),(1304,1121523314097250473),(1305,26599578134303431016497166),(1306,26599578080272879938953242),(1307,7453250304037310570638),(1308,9150512907648506642489),(1309,113812071473322),(1310,1117015867252408409),(1311,8486511167094544711713),(1312,1035945575932575944),(1313,160950038533970314825782403086),(1314,15839617250),(1315,1013430876934185105),(1316,37782916774043986845630496),(1317,8928872712701510950961),(1318,1697892797673570336),(1320,10551929453568162258970),(1321,1013430876867133593),(1322,16913121404),(1323,2515308503280075497729613917339700),(1324,824256049930616982),(1325,129204428857489),(1326,1916975),(1327,869297543829495962),(1328,1121523315976364201),(1329,1121529913046130869),(1330,13893189807),(1331,1040450275608510671),(1332,1418702609883824188),(1333,106115422871725),(1334,10738720918),(1335,66498742218954119836795020),(1336,128655074705455),(1337,138552290541665),(1338,127000640020519),(1339,4612208486017445355549),(1340,1026924631440031901),(1341,136355146301553),(1342,1035945575932584136),(1343,1135036313882042570),(1344,9298253517067185127626),(1345,10551803340134145040398),(1346,708167595791243854139286085654),(1347,16912449583),(1348,3039579),(1349,972895731106177177),(1350,8929206035155875692742),(1351,623996742166823858302160109778),(1352,1094504467595583690),(1353,128656686120984),(1354,129207382007967),(1355,129207382007965),(1356,990912325283471514),(1357,1026926830597505181),(1358,123615100291544634567647238),(1359,1008911879848984609),(1360,129207784669403),(1361,1117019716348870822),(1362,1089973926376063130),(1363,14020088496554242416693),(1364,129205234262173),(1365,14462706763836066160646),(1366,12654858277971051143182),(1367,114859759342597481028821024),(1368,8929264583050610270409),(1369,8929061901823307538601),(1370,1026942225773822109),(1371,8560329705972183711912),(1372,1089973376687325334),(1373,13825065007),(1374,8929291605748087439565),(1375,11806479192865622130720),(1376,11806479192865622065184),(1377,76473487157030168680571050),(1378,117269494144196338226946082),(1379,68613513974664914764382374),(1380,1687599),(1381,129206509478086),(1382,37781330205425513064038426),(1383,127007486197961),(1384,977399330532155534),(1385,932333094467485841),(1386,1040451924875927757),(1387,8523422703179605336206),(1388,14020088512500852293692),(1389,12765583798203610259485),(1390,123616834470152191827386402),(1391,4612231017211802386520),(1392,10551929453568162258958),(1393,15772278926),(1394,113812742340767),(1395,14430101705),(1396,103916332564659),(1397,1026944424931295389),(1398,15503843529),(1399,1711436585461579836),(1400,9150404794861318774800),(1401,851283146058317978),(1402,1884207),(1404,932353986732105895),(1405,12618090910408166268950),(1406,12618090910408166268998),(1407,102816485294234),(1408,103370795438887662946811991),(1409,19647258430245742634549270),(1410,1040450275608486038),(1411,7084337948808667529382),(1412,1094503917571219669),(1413,1058449279075868826),(1414,113813011087535),(1415,119861331804371),(1416,1035927981598785678),(1417,37783396492999085485940824),(1418,1044962122311000233),(1419,113812742463647),(1420,7342524800849396482188),(1421,1040428282691272873),(1423,711654512695975969),(1424,1094498968359354550),(1425,96218408771726),(1426,117655865139289),(1427,123154966773839),(1428,1094498968963571890),(1429,8966135553749580988598),(1430,1089973926376104090),(1431,1040432681274695830),(1432,118211393011887),(1434,65289853522526062886723734),(1435,8929093429220057890970),(1436,138554371711148),(1437,1040455773166624934),(1438,56825306493165181198278796),(1439,1058470171944542378),(1440,111829918476942290041921591),(1441,129204025663563),(1442,11437499272096421175334),(1443,1445686270402904102),(1444,1067464173972308110),(1445,9298217483319410770074),(1446,1040450275608436886),(1447,1089991520709894331),(1448,136347495702607),(1449,129207784546474),(1450,123159128309824),(1451,8265123235304366096417),(1452,12617969311018801094687),(1453,7563957791726800871560),(1454,120406858768467),(1455,7121294485151041167390),(1456,123159128031262),(1457,837756402579406875),(1458,12987070831177165439005),(1459,26296202859679909463449614),(1460,113260301656094),(1461,129758144454826),(1463,1026926829993599151),(1464,129207784521915),(1465,96768768688283),(1466,846779546095444138),(1467,465521978694990563564387024926),(1468,810742502202261534),(1469,864790096045736000),(1470,13688047119174080364604),(1471,309521584107551004197323767858),(1472,37783396492986989851140125),(1473,1040455773099507878),(1474,1094503917571063974),(1475,1094503917638443174),(1476,8375664084311025746090),(1477,121510666354899),(1478,11806425149670160719904),(1479,1139539913509036205),(1480,842269349196808334),(1481,1135026963334570077),(1482,123157785739322),(1483,1013397337601654926),(1484,837748703112208442),(1485,123159933730906),(1486,106115355115578),(1487,15034073232),(1488,128652524994657),(1489,927825092631789585),(1491,1135028616763613340),(1492,106115086909494),(1494,102816149790865),(1495,1058472916629209118),(1496,126454440779806),(1498,9298140884736309698590),(1499,1094503917571219657),(1500,8523233530552564129959),(1501,8265069192108837552161),(1502,1134992875521056829),(1503,10603585566),(1504,74961924229792541808378024),(1505,34760233285634986286137366),(1506,128104850071694),(1507,8486367051903113371681),(1508,8634098642579275219111),(1510,73450914556265487358607560),(1511,1925349),(1512,13892935822),(1513,7084252339176946802713),(1514,11812593819),(1516,1013406134097330321),(1517,1053962722951905358),(1519,846818694760842776950768074774),(1520,846824135148410040490903928854),(1521,981870488190181403),(1522,12952928352),(1523,1090000314184908878),(1524,1026926830597660840),(1525,96218677207089),(1526,1008889889078911009),(1527,119310837670039),(1528,13651113095330339184727),(1529,8412728729038313152669),(1530,124806650757288),(1531,8412557571359201657000),(1532,1135040155125457008),(1533,8929206002164486258781),(1534,111613048217770),(1535,1058449279075877039),(1536,8523418192982236782734),(1537,15772278939),(1538,68915671624569631903293594),(1539,1040432130981970075),(1542,1040432681274720431),(1543,1695915),(1544,864776900026572833),(1546,1040437628540108969),(1547,869298644481982494),(1548,14698537119),(1549,1040418382992457758),(1550,8671010152272834715817),(1551,11437499272096421175318),(1552,1121521114201645228),(1553,11585253399457786454071),(1554,1053941280395296874),(1555,711631420401696798),(1556,15705358383),(1558,702645114417979425),(1560,1008893188151312417),(1561,41875225666782005104206695762565955729),(1562,37782289463144991374442527),(1563,66497856833787026402918545),(1564,788217906391654545),(1565,932333094333194376),(1567,123315045737123898500644930),(1568,55919313131750608111542412),(1569,16309313710),(1570,1134968685258842203),(1571,6863008500583537827867),(1573,15705161807),(1574,113643491624268673533354039),(1575,6973711525362110013470),(1578,111829881506892948957519927),(1579,9298212975316300472413),(1580,1396207703839670327),(1582,968370137823649937),(1583,6862891410292029530143),(1584,12765561280206010277919),(1585,684626315714240545),(1586,864774698855833633),(1588,711652310518341665),(1589,711654513232846881),(1591,9150512885652569923662),(1592,9150593980136367595609),(1593,810742502202146832),(1594,309521584070553915114117136413),(1595,1134992875521319005),(1596,8596903397861645992076),(1597,702645112270495777),(1598,128653061382168),(1599,869293695673106552),(1600,1058470167984726170),(1601,8634085138372831223839),(1603,8634085138376321482785),(1604,12618505269611430862870),(1605,8043649714780571410522),(1606,8265069192107898028065),(1607,68915892990005414580166809),(1608,8634085111984552419361),(1610,702645109115854879),(1611,7121204408760111603852),(1612,123159128260666),(1614,1135030266232520905),(1615,128656686448704),(1616,1917134),(1617,16912449615),(1618,15771983918),(1619,129758144315438),(1621,13825949754),(1622,1425487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571763,get4 s2571763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b220c2c5510505 0x13640c287891066 0xcf201ac2ab006a 0x1d220efc7d5177a) (w 0x279411342a5976a 0x1e262e982ab03ca 0x22406085a90b79 0x11942de45a9854e)) (q (w 0x16a4057808b085a 0x22e01a82a704ce 0x1e24216cac90505 0x322d4cc0f08cb) (w 0x81c17b49d386e2 0x14541ec819b004a 0x14b45b884e109f6 0x13bc2d48981074a))) (q (q (w 0x1e24232826704da 0x16a60f58a3a89df 0xeec12880c3022d 0x66c2a480510116) (w 0xbc44c480310666 0x14241b880af0b52 0x2dc4278820909c2 0x9b40f583a50a5a)) (q (w 0x119415582a704ce 0xd42ed87890ba6 0xd63c4898109de 0x206a045c9ad1695) (w 0x6a45c140c38ce6 0x99e04b84388413 0x23fa153cc0f13f9 0xcce0b7824917aa)))) (q (q (q (w 0x2372232c16f0c1d 0x145a277cc610ae6 0xd415844ff89fe 0xac62ab8282806b) (w 0xa0a153c8b5054d 0xa0a28bc1a91576 0x192c5c6833d17d6 0x1d0c09e812310da)) (q (w 0x37407980f90e46 0x2543e2826d05f2 0x145c3d745a9811e 0x16a40f58ca08a2f) (w 0x145c4fd894905f6 0x9b6153826d0fea 0x133a153c1991585 0xd4156451788a2))) (q (q (w 0x4a62788128806b 0xab612682e30699 0x1c8439f813b0dbd 0xf04625413b84fe) (w 0x5fe0bf82ac89e3 0x412156c3bb1579 0x29f452041058302 0x6260c486268303)) (q (w 0x103a2d4c13d1485 0x3e4261440f86a6 0x8ae19b822a8987 0x7fa261c0590985) (w 0xfb402541ff8486 0x176c42a404b87be 0x2d94313c4510c1f 0xc7418c8bf48f13))))) (q (q (q (q (w 0x23764dd873a863b 0x10e24c4c9050a2d 0x18444948ae111a6 0x2392469c6910d0e) (w 0x84c20149bb9232 0x279607187288427 0x1d544fdc3f7134d 0xe2427f4a3b8e8e)) (q (w 0x13fe32d85848713 0x196e635897f0e11 0xc6a4bfc0e10f31 0x290615f88e51232) (w 0x236a34ac6950901 0x47a350c3030d42 0x2c6a07fc0ff003e 0x1eb246dcb150392))) (q (q (w 0x1d0e3a187eb01d2 0x13b2521c1bd14b1 0x1f62527c1370236 0x23743aa4197832e) (w 0x1afe35f879094b3 0x1e843ea82bf10b5 0x2aee15f8abe94fb 0x1fea4fcc30313f1)) (q (w 0xc3c3e14abd8932 0x462561c96f0e3e 0x2af43f540ff81fe 0x123c20384908fd7) (w 0x25c61818970880f 0x14ba1d5c3ab047d 0x28a2094c5270252 0x5cc50c4a298746)))) (q (q (q (w 0xbba036c06f00da 0xfdc12f8485121e 0xa8c48f843a9433 0x2af62eb885c923f) (w 0x217457bc54d109d 0x2c765fd8860962b 0x1ca43e581530dcd 0x7a45834b339822)) (q (w 0x19ae33584ce960f 0x2d2e17481ef0311 0x2de20fac38103e9 0x25b25b6c243048e) (w 0x305c0bf4b7180ae 0x2e965b68bac971b 0x1d24196831518d5 0x15c58d896a9757))) (q (q (w 0xb9c10689b7119e 0x233c0d28738919f 0x25ae627831716da 0x233c4b58b710449) (w 0x4e418b8c4f16da 0x2e9218bcbab0bba 0x2aa44b248cf832a 0x31ac3094317862e)) (q (w 0x2dda18bc3170272 0x2de2309c34d05c2 0x2e3430983110626 0x8c03746138492) (w 0x2dc643e805712d7 0x24fa5bbc137127e 0x1d2c2768b77020a 0xc5e09b83170c26)))))) (q (q (q (q (q (w 0xc5c4678c4f0a1d 0x1c5c09c8a168a1f 0x1cfc37c82cb0e7e 0xda431282628597) (w 0x11fc2ba807f0a42 0xfdc51d8b810902 0x24fa03fc7550e8e 0x1fc3a280a9160a)) (q (w 0x242c14d84f5058e 0x1d5456c86c5131a 0x98e04a873f061e 0x16cc19c85690ea1) (w 0x1fc23687448ad3 0xb2c2b482c704c6 0x194c485898d0d72 0x2b6436786c50d96))) (q (q (w 0xc3c14d84f51346 0x1d5c38b80950e7e 0x4743a9407f8eaa 0x2bac2ec807f04c7) (w 0x124c3a589df0976 0xb1e48789c880ff 0xa0a165c25f0b3d 0x1cf413f8551062e)) (q (w 0x1cfc52c82cb132a 0x17642ee87551346 0x277c3a384930ea2 0x2bac38b84bb0eae) (w 0x1d4c03f873b0e96 0xd3203fca2d023a 0x152c3dd431785c2 0x9417b44bb8f7a)))) (q (q (q (w 0x167e4cc81228ad3 0x184e39183010f89 0x18963e481470dc9 0x1cc2467cc470f35) (w 0x30d2487c751027a 0x7d426749958296 0x192c343833d0676 0xc04305886d0c06)) (q (w 0x28ee4ec80169333 0x2dde1ff84670885 0x1bdc38481570e01 0x2e360a787289703) (w 0x2e963ce82650e91 0x1da5d5c05f1621 0x29a41764bad870a 0x2ece2b78aa494d3))) (q (q (w 0x1d420e6c1cd0721 0xe463ea86ef028e 0x2f2e1fb862d18c1 0xdc45eac3a51619) (w 0x2f762c58b4097af 0x2c265848bb706c5 0x1f4a149c0330525 0x15443ea4bb78aae)) (q (w 0x2316462843a97d7 0x20022ddc5bb0069 0x1394409883d17e2 0x27ec37a44eb89d6) (w 0x1d1a400c6e50de6 0x1143a846258c4a 0x21bc43d49fb8dde 0xe943c14bf1957e))))) (q (q (q (q (w 0x1d2c09e872a8f07 0x303c018474b8f9e 0x14445a839b006e 0x1bc01183d48063) (w 0x13b409b8051020a 0x2543a5813b0272 0x2fee2a787308737 0x4dc3918b710309)) (q (w 0x3254395827f020a 0x1c8c38b833509da 0x1cbc2a5873084ff 0x27ae0ca89ea8e57) (w 0x153c391805d0309 0x2dc62a7872307aa 0x1c8c5b883a50519 0x1cb2146c7310a9e))) (q (q (w 0x1044e64b718ab6 0x72c5514c0986ca 0x84c57041cb8a0a 0x194c3088639067e) (w 0x84c33b8b588427 0x10cc4c689a68a0b 0x170a219c3bd0c96 0x1c8a2b6c3390ada)) (q (w 0x274c1eb4bfb97f6 0x13a6274852893a7 0x2c82096c04d0259 0x2afa605c503087e) (w 0x7945794905920a 0x19a261c7810986 0x8f43e94067814e 0x2be459d47818dda)))) (q (q (q (w 0x17c4af4af386e2 0x2cee0b2866495f3 0x96a27fc4ff0b79 0x9a42dc417182e2) (w 0x48c02186e29823 0x292c3eb46e3824e 0x29220bec17d02f6 0xc3c3a98531027a)) (q (w 0x1ccc58e80f90c92 0xbdc43080f301fa 0x153c1e94a4983ce 0x9401689f3141e) (w 0x216460e834505ee 0xd1632b84e103ce 0x1e8c2e98a4110bd 0x89c4b38a49033a))) (q (q (w 0xbcc2b4822904ae 0x1d4c09e81e716ea 0x1e8a1e9c7330fae 0x23c020892f0856) (w 0x1fdc4368123024a 0x1f5c19e854f0c96 0x26dc0bc86f09483 0xbc45208229047a)) (q (w 0x1d4c09e83d305f6 0x3e439980dd0fae 0x3c44c8417981e6 0xbc60b983b881e3) (w 0x251a1dcc1691269 0x26460b083d381da 0x130a525c8e90fed 0x2dd650380f9107e))))))) (q (q (q (q (q (q (w 0x1f5c020822911ed 0x109404a89370a7a 0x2c2c3c78aa505f6 0x281c0f2808f107e) (w 0x2c344bf87f6884b 0x22f43998a0f0936 0x3f401280f3103a 0x281c21289ad005a)) (q (w 0x126e5ba8753003a 0x212c4b38af30165 0x143402e84e3140e 0x2dd424d8a0703ca) (w 0x10943a9449b9496 0x1096503883f0986 0x13842ee817910b1 0x745038425135a))) (q (q (w 0x21620bcc49b1056 0x5e4212c8530a96 0x126e16182a082f3 0x2a0c21583c90fed) (w 0x1e8c32285f3143e 0x8940e881a905da 0xc2409b8a070446 0x7a4425453d81be)) (q (w 0x1d4c29e8a070446 0x14f63df88610e66 0x1e3e426854d10b1 0xbac12b8a4110b1) (w 0xcd419e864b0c7e 0x8a406f8309140e 0x20c4d78b1c9097 0x1fdc2158a1f0c16)))) (q (q (q (w 0x21642a5854f10a6 0x2dbc1a383430f46 0x1e3c42587d7012a 0x4dc503883f0a7a) (w 0x1ccc3a980df10c2 0x17450340838f7e 0x1fdc2a788588687 0x20e0418343068f)) (q (w 0x26bc40e8563144d 0x281c02f83d50726 0x2184399854b10a6 0x20e04187bf10b2) (w 0xd1a133c45704cd 0x4943a940838106 0xd0e503804100be 0x176426a84770f19))) (q (q (w 0x213411684931412 0x153442986f10b8e 0x20fc2a5823d0aca 0x21643eb833b140e) (w 0x1c048899c8857 0x49409182c5046a 0x5ec3a987110de2 0x1dac041816702ee)) (q (w 0x246173883d0fce 0x6d4048842b068d 0x17cc32586c50676 0xc0c17686450c7e) (w 0x16fc2ee87d7159a 0x281c0e881e70f7e 0xb16142892e8123 0x281c18d8abf0f7d))))) (q (q (q (q (w 0x240a173c2bf003a 0x2f9a18dca070082 0xd1e503842511d2 0x3222109c2130ced) (w 0xf9a215c60d1246 0x115e181894b0946 0x6f60e481bd0a11 0x281c2a78bd70fed)) (q (w 0x216440b88591016 0xf8e5ec83e288ef 0x1fc2089c3470225 0xd1c03244a3868e) (w 0x3a443684b680cb 0x1bc438887530c96 0x5ec0bb81671582 0x20ac00e808302fa))) (q (q (w 0x20e43087bf068e 0x1fdc503805d135d 0x1d4a0bdc8590a9e 0x281c06e80e911fe) (w 0x21b41a1822682fb 0x740d48a090c96 0x316409944b7940e 0x231c1a18753044e)) (q (w 0xafc325886d0c62 0x24425b87a305ce 0x5ec40e808302fa 0x1f5c181854f0fee) (w 0x20ac00e886100ca 0x1efc23b8a07068e 0x175442c84a310be 0xb4200ec3471056)))) (q (q (q (w 0x281c020831b07c6 0x1960bc83471056 0x9542018bd90ea5 0x22f449b89c5033a) (w 0x21b43188065136e 0x217c17382bf0c96 0xd1c41587a30bb2 0x21840bc885908ee)) (q (w 0x281c08983450fae 0x80c5c44065803a 0x6a45638b2e8107 0x195c0f3817900ca) (w 0x196503801d0226 0x1945ff82291491 0x44c1a286570fae 0x762128a07003a))) (q (q (w 0x23fa032c05f1705 0x743c74091916a 0x303404182f2803b 0x1f12041c1a90442) (w 0x6a445e861b0832 0x44e04a81e70faa 0x88404a87ff04a9 0x13c60681bf0352)) (q (w 0x5e60f489670052 0x2c1a0bdc3f703ad 0x2acc139817d8332 0x1dd408981790352) (w 0x2543ba8281012a 0x2dec10289568227 0x9a414081c903f6 0x6a404a87cf170e)))))) (q (q (q (q (q (w 0x2543ba811302f2 0xbc1ea8c9e8227 0x9e04a8113004e 0x1f4c02e85550f89) (w 0x1dd4013811312ce 0x152c3ea4027812a 0x5e62a587d28227 0x6fe2a8802711a9)) (q (w 0x816381854f0e1d 0x1c2c1418bd70e05 0x15342a8854f0e1a 0x1c32168c70f0a96) (w 0x15742ab870300fa 0x72173c3d30df6 0xd0e1b2831b970a 0x24f2154c4990551))) (q (q (w 0x2e021a2c495092e 0x1c24634833505ce 0xba2173c13717da 0x83e12f8b45041e) (w 0x14221a3cb290039 0x175c38a43e39632 0xf8c0ce89550612 0x25437e801d04be)) (q (w 0x1bec2978c7c87c7 0x13842ac87030666 0x37445983e30e16 0x1bfc099808f0056) (w 0x4c400f8c7901f2 0x2c4437d43e3809a 0xac04a870b0ab6 0x227c54944198262)))) (q (q (q (w 0x22cc1f1841913ba 0x31ac02681310056 0xb9c38081370dee 0x198c00e43e38e12) (w 0x1bcc0a4882c8833 0x25c3d044258eaa 0x35c26744778e1e 0x25c5f040d787da)) (q (w 0x230c06144a38e12 0x32061c82908ee 0x13cc145447787ee 0x12de2c3801c8517) (w 0x20b2279c0fb128d 0x1cd40f1813f0bba 0x210c101850c83c7 0x22d44528aff05ee))) (q (q (w 0x14be2a7885a8a13 0x79c284853d8ff2 0x175443144c7898e 0x131e02e84c68aab) (w 0x25aa089c1130fa5 0x4ec02b887d020a 0xa0c3e281370e96 0x13b409c85510a9e)) (q (w 0x176427645878faa 0xa3409e85868cc7 0x147208ec11d0de3 0x1c0228ec9590d8e) (w 0x9a45b642e785ce 0x1cf237bcc0d0502 0x1bee39f875711ce 0x1b5e36b81430da5))))) (q (q (q (q (w 0x1b5c0ac81470df1 0x3a418182ea82b3 0x97c15b8b4a8daf 0x13c51b46f9836a) (w 0xe8c55a848a8dfb 0x1c262ee8b9e8917 0x9ca388c9570039 0x9a400e42738ade)) (q (w 0x9ae135801c84d3 0x722c1c5830039 0x161400e45818b02 0x137626e801c8b0b) (w 0x169a2d2c56f0b49 0x15bc27145a78ade 0x15f62be801c89c7 0x9c22bfc57f0039))) (q (q (w 0x15bc20442718ade 0xffe1ff801c8813 0x102a200c4010039 0x15bc13a440b8ade) (w 0x166e2cd801c84eb 0x72324c56f0c91 0x15bc270473393b2 0x1d2e547801c89c3)) (q (w 0x723a9c56f1519 0x1acc00e476b910a 0x1dd6548801c8d67 0x723c7c56f1561) (w 0x19c400e47a390ca 0x199e2b786668ce3 0x2ae23dfcb2b0039 0x2a0400e47cf8ade)))) (q (q (q (w 0x1f9e2b78b368faf 0x723f8c56f1659 0x16ac00e42918522 0x1fde5e6801c8b57) (w 0x72405c56f17f1 0xb5c00e48179642 0x168e2d1801c85af 0x7240eca630039)) (q (w 0x16e400e482b90ea 0x20f644f801c8b73 0x723e3c7c70039 0x15bc33d483f9886) (w 0x210e505801c8cf7 0x6b2425c56f1111 0x15bc15641ad8ade 0xdd62b78374855b))) (q (q (w 0x2d3a406c56f1019 0x5c00e484d8ade 0x12fe2b784be802f 0x2aca429c9fd0039) (w 0x15bc51548598ade 0x21865c3801c90bf 0x109a136c26d0039 0x15bc15344278ade)) (q (w 0x101e2b78406854f 0x72432ca3b0039 0x304400e46a18d42 0x2216584801c90eb) (w 0x72275c56f09d5 0x13fc00e48899816 0x227e5bb801c89ff 0x128a34dc56f0d35)))))))) (q (q (q (q (q (q (q (w 0x47400e44a38ade 0x15be37b801c823b 0x1b7a00ec1f10039 0x232c3de41f195e2) (w 0x1ea40ea87d28def 0x20a20eac7c90e7e 0x5941e948a58a9e 0x240e15f8c7491d3)) (q (w 0x1284184851f05d9 0x90c0cd42ed81c6 0x16744a1451f848e 0x255626e847c925f) (w 0x255e02c81e91621 0x1a424b5c0ed129d 0x252c2678229116e 0x192c3188c1e916f))) (q (q (w 0x2044228881e933b 0x24b64968818938b 0x2766397813f0e9d 0x1aa4fec7730e75) (w 0xfc1c340cb8196 0x170a00ac01515d6 0xe4c3eb43878aca 0x281e32b8ab68acb)) (q (w 0x1432505c4dd0cad 0x2794408450d83b6 0x283e071881e93cb 0x289e15f8a4d0b65) (w 0xa72507ca0f0e69 0x66a14ec29f0a56 0x2e32295c2e105c6 0x2f4c3e5415d82ba)))) (q (q (q (w 0x1d220aec2e702ba 0x1641f44a2b98d6 0x2bea0d5c1950356 0x20424aec3f712ba) (w 0x13b251bc727027e 0x66a51dc5d50bae 0xa241384a41978a 0x30a138c2f50232)) (q (w 0x265c62a40b7816e 0x2df45ee40c3968a 0x1ef4095873085eb 0x292e163838e9493) (w 0x19d434684cf0945 0xd5e1fb83568947 0xcea032c06504b1 0x92452d4259857e))) (q (q (w 0x2b0c4f087da949b 0x298e25089e893c3 0x160a4c4c98904b1 0x11b45454a8184ae) (w 0xafc22888809517 0x2f3c2a58836951b 0x14446f48379076 0x107602e841c9077)) (q (w 0xac460d84070815 0x10744538029004a 0x102a20ec05d0052 0x2a3e1e0826d109a) (w 0x1ce620e8ae30e71 0x1014548c35f12d1 0x2a4c1588c1a9527 0xf5239cc7390816))))) (q (q (q (q (w 0x1ce639c83a3083a 0x1ce421f841d07ad 0x2b9c45683d0883b 0x174c42e4739906e) (w 0x3a436048ad8606 0x2a4e1d28c288d83 0x45a360c6c110f5 0x2232552c023005a)) (q (w 0xfc41ea843b0082 0x223600683a306ca 0x12bc1c58c3b11bd 0x223409b839b1452) (w 0x23c45c8837012a 0x2236455843f083a 0x6da45cc1731381 0x48c06e88b904da))) (q (q (w 0xf0413649c18782 0x259c1588c829563 0x2a9445c802b107a 0x18444e08137023a) (w 0x14404a843b0cee 0xd942118b0f148e 0xd7c1bb800d07e2 0x22e65c5840b080a)) (q (w 0x324e0c14b0fa9 0x2ace32286750876 0x9a55ac54b0dd9 0x1f5c55a8147176e) (w 0x4741c88aa50baa 0x259a552c095026e 0xa0c0bb81170042 0x2a140db80dd0082)))) (q (q (q (w 0x2a944928123024e 0x2e2c1f88a8f001a 0x101421183610816 0x6de4b4818482ef) (w 0xa0c51e89fb1465 0xd7c1f88969036e 0x6de006809511be 0x192c0ea822f0679)) (q (w 0xe4105886d05f6 0x66c12b8545150a 0x165414182510306 0x303c06d88750b72) (w 0x73427d851512d2 0x6dc16f85d30b7a 0x2acc0bb88df1562 0x108c21083771172))) (q (q (w 0x1014205835f06c2 0xfc4047888d161e 0x2bc1b2841d012a 0x5de41b88ab087e) (w 0x2b0c3d441838166 0xefc40d41b793c2 0x7562e48582839b 0x82e3a381450e0d)) (q (w 0x60e0c1843f1155 0x17c54885e30809 0x2602117c1830156 0x8be11781831066) (w 0xa0a128c4871715 0x10fc58b88b11526 0xdde11780b10306 0xd942808a81123d)))))) (q (q (q (q (q (w 0x89c3b988ab033a 0xbc02d842107e2 0x3404781811302 0x10141af840b045e) (w 0xe940c18377014e 0x60c02d83d50746 0x60e02d8b3a8303 0x323a117cbd11621)) (q (w 0x92436880690382 0x76c295802102ea 0x299c1174069906e 0x60404a805d15a2) (w 0x8be0c083a88383 0x21aa1bbc1810881 0x2cc0c08a670382 0x119c39c43a9812a))) (q (q (w 0x2b405983a9087a 0xec03543a9812a 0x11b40ba8b9f004a 0x2e7a1dfc8371116) (w 0x934039440b88da 0xc8c0cd840b00e7 0xec1df81150642 0x2cc06080c71116)) (q (w 0xea404a80ad02ea 0x4c38440c1906e 0x25405683a9018f 0x102e41b8a9a877f) (w 0x9d425a85a50531 0x107604a87e70f46 0x10742eb85dd1939 0xe2c01185db10ca)))) (q (q (q (w 0x46408a801906be 0x840cd803302ea 0xefc20581150072 0x2b40ba80b3018a) (w 0x20dc06083a9012a 0x36c4fb852a8033 0x25405681750032 0x10b200cc8370182)) (q (w 0x8e0ba834d0482 0x66c062c17f0e11 0x21c05f83a90046 0x20dc04a80ad0032) (w 0x2fe1d487088047 0x8c205810f00e6 0x2540568019017a 0x14ac06380da8033))) (q (q (w 0x5d4191840b020e 0x10a42d24023906e 0x3fc00b82750532 0x92c1a480bd0336) (w 0x940ba806f00d6 0x3cc01180c5003e 0xea4060801901ea 0x176c04a80b3015a)) (q (w 0x6605f88370bae 0x222a011c83706c5 0x20dc4f64073906e 0x2fe41b874a817b) (w 0x11e2060c8370335 0x20dc33840c5906e 0x36e41b84c0818f 0x30120cdc83717ed))))) (q (q (q (q (w 0x20dc5f44363906e 0xefe41b877e8753 0x2fca20ec83713bd 0x20dc5754421906e) (w 0x10f641b8a788853 0x7ea082c8370209 0x20dc51441fb906e 0x11e641b8ad68883)) (q (w 0x130a243c8371109 0x20dc34d44c1906e 0x122e41b848a8987 0x5227dc8370a3d) (w 0x20dc2954015906e 0x147e41b8a408a2b 0x126a295c0870229 0x152c414449b812e))) (q (q (w 0x2eb405d4545904e 0x309a2c1c3af0172 0x169614182b10ab6 0x1ad42b6c56d0b65) (w 0x297c4c682fb0e7e 0x135c07985751616 0x162c2df81e70cae 0x1d442a8828312ca)) (q (w 0xe1a2dec6cb0c9e 0x16fc39f86fb0606 0x177439e86cb0c9e 0x1d442c583f70b7a) (w 0xe1c5eb8744870f 0x11ec25082a50e2e 0x1d344b2893f0b7e 0x1d442a882830a9a)))) (q (q (q (w 0x199c28089f2870f 0xe8402e83d913ba 0x24fc2df83870e8e 0xa0c2a6874d12ca) (w 0x2d7a1c3c7510aa2 0x2ca280c34d1636 0x2de404381010382 0x140412282490482)) (q (w 0xd3a0e0c09502ea 0x26f21a7c7df0142 0x1dda1a9c35306aa 0x1f821aac7e50aa2) (w 0x302280c7e50a9a 0x79c2d181e111b6 0x1d020f0c4dd1416 0x137429941e7869e))) (q (q (w 0x153c3ee8355069f 0x1f942a587e30a02 0x22f21a9c6a906a6 0x17429983a51802) (w 0x1f8c3ee83530f56 0x14043f2854b0a9e 0x279c0f3435386aa 0x140402e83a513ba)) (q (w 0x1f8c1a9867506aa 0x1f720f3c7e50a96 0x79e3f281e70a9e 0x260a1a9c4dd08c1) (w 0x6343f045018602 0x153c2a687e30fba 0x79c3ca87e50a96 0x175423e41e786aa))))))) (q (q (q (q (q (q (w 0x2fa1aac4dd0a06 0x15042ec80c706be 0x13742c084b70516 0x1c4418d876b0386) (w 0xd7c2ec80c68517 0x144c15581d4818f 0x31c2028023088a 0x1c445a984870516)) (q (w 0xd543b5831b09ba 0x7561ae87d6818f 0x4a440e882b0a32 0x70c26e80c7005e) (w 0x31e1aa831b0ed6 0x10142ea85d9017d 0x13745a9802306de 0xe943fb41c3818e))) (q (q (w 0xa2e2a481930a32 0x2d4c41e871107fe 0x176426e81c306be 0xaac503881686ab) (w 0x64c2218aa30a32 0x20f438885490516 0x1acc1af8b53090e 0xd542ec84dd0386)) (q (w 0xbc3ba41c38baa 0xd843eb402f8386 0x70c01785230baa 0x6541348ab68517) (w 0x2ee4094435589ba 0xd5626e886106aa 0x14640e581950b9d 0x72e26e83550712)))) (q (q (q (w 0x16ac3e381951781 0x10fc23e81eb0396 0x13742ec80bf06e6 0xbc29185d5018e) (w 0x752063c28b0386 0x70c01785230baa 0x70e26e8594805f 0x2532017c02f018e)) (q (w 0x174c53e40c79122 0x1fb451088248397 0x756414854f0a9a 0x1c0436f81410e7d) (w 0x19ec592414182b2 0x138c4518ca115be 0x125c24a8a5682b3 0x121c5a6428b83ce))) (q (q (w 0x2aec3de43558046 0x21743ea87a110b6 0xd541ff844286e7 0x16542164355890e) (w 0x13741aa8b5303d2 0x18c420189d286ab 0x86c10b833f0c96 0x2b2c03943898082)) (q (w 0x1c3c0068b0506e2 0x1e8404780930142 0x49c31a897487ff 0x8344c0838907fe) (w 0x2bd419a8a7d0f42 0x1d3403a872c8713 0x209442788310eca 0x24ac09143ff83ce))))) (q (q (q (q (w 0x52c28244b7853e 0x22e0f5808a8a07 0x2ef409286090b8d 0x141642e8751121e) (w 0x40c55783b50719 0x180c5de87690a0a 0x285c0da860b0d8e 0x192c0ef873110ba)) (q (w 0xcd43a8812510da 0x192c0ef850503ee 0x1d4419a812510da 0x79c37183e6836b) (w 0x7de405885a83bf 0xe364d78c091409 0xef21f3c5d91051 0x141615e80930286))) (q (q (w 0x10e2289c5d510b9 0x2841e283c9155a 0x148e4ce8684878b 0x15064c0802f10d5) (w 0x2af22c0c3f70cb9 0xf0c56d45a38612 0xf0e4e486450d02 0xf544af83991145)) (q (w 0xf0c2d186f687ab 0x1ef440d873101c6 0x9644378ae08787 0x1c400a806e8b47) (w 0xbc6504015820a 0xb4c4fc45bd8f5e 0x25f40c345c98f7a 0x173e3528b40830f)))) (q (q (q (w 0x1ef4169825f096d 0x182628e860a8c07 0x1e8453e80a11605 0x9ec14546358faa) (w 0x1a1c2da84cf129a 0x183443683790d72 0x195e5288a3504ca 0x20e43ea8a7d0296)) (q (w 0xa2a333c85b0f42 0x133c4a6827b0706 0x1ae434385b50b6e 0x48c25b860d10da) (w 0x11360f3844c8517 0x22f3c1e70bcd 0x79c2f5400183ce 0x17b60f385ec8bd7))) (q (q (w 0x19521adc1e706b5 0x79c49e465583ce 0x197e0f3865e8ce3 0x17922f0c1e70bc1) (w 0x79c00745e583ce 0x1a160f38a9c801f 0x15c214ac1e70529 0x79c61f457183ce)) (q (w 0x1d60f380748d37 0x8aa35bc1e70d6d 0x79c2e0422b83ce 0x62e0f3818a8b83) (w 0x1da075c1e701d5 0x79c33f407783ce 0x1b2e0f389008cff 0x19aa0fac1e703e9)))))) (q (q (q (q (q (w 0x79c4cc466b83ce 0x1b8e0f386e28df7 0xd1222bc1e708ad 0x79c2c1434583ce) (w 0x260441f852683cf 0x3e607c84c08b07 0x7863d781e11941 0x1cc2260c8b11941)) (q (w 0x2540df471182a6 0x28ac090865a837f 0xe6e090839a8cb7 0x128a396c13f12fd) (w 0x942f144318862 0xc041088a828947 0x16945b887b901be 0x846141811d0fa2))) (q (q (w 0x276a39cc1bf0fa9 0x1744c087d71086 0x12440bb84b50bc6 0xd7460c83a3091e) (w 0x174567821082ef 0xf0413680950082 0x30641d181770bc6 0x25a41dd858282ef)) (q (w 0x100439981770046 0x128c1d1848f0922 0x1cc42d486ee82ef 0x1544108c7d50f7a) (w 0x1741418233177e 0x254020805100b6 0x25442c82548b07 0x160e2c185e28b53)))) (q (q (q (w 0x122e1d189c30915 0x5dc24581810359 0x3d40bb83a3080e 0x5dc1d18406835b) (w 0x6b4453858301ea 0x6b61d185830a6e 0x5dc42688a710d5 0xe8c53281ad0746)) (q (w 0x2844928a5082ef 0x122e29b886a835b 0x123c2c1caed0839 0x2b3c22047418746) (w 0xe8c245874110d2 0x11062f1805b00a2 0x273404682d90f25 0x8cc1f883650716))) (q (q (w 0x177424888ab1762 0x2cc2ec84d109a6 0xa0c0bb83a3001a 0x110402880410a6e) (w 0x160c254841d095e 0x270c2f1805b128a 0x2361d18945083a 0xa0c27085951851)) (q (w 0x229c1d187330a6e 0x273453842338746 0x14dc14183d106ca 0x3422085e30082) (w 0x12441f8823302ee 0x155c3a742d98746 0x16c29b828305b2 0xe3434942d98bc6))))) (q (q (q (q (w 0xfc416c85a5001a 0x23411984070922 0x178c028805b0882 0x128c1d181770a6e) (w 0x2362eb885680b7 0x267c13085e10ce1 0x10a426a4177853e 0x1744b384e08467)) (q (w 0xa7a130c1e90a66 0xb6615f85b50ae6 0xb601689e714a9 0xbbc17e82ff0311) (w 0x49430586411392 0x7a411042ef84be 0x12cc54b438b834a 0x11c10888710a92))) (q (q (w 0x16c1d387f50a5a 0x11e37787510326 0xb4c1778041044d 0x9cc60687a1008e) (w 0x83428d88390f7a 0x6c40ca87d503d2 0xe440e282290ea2 0x72443084d9048e)) (q (w 0x2eca023c1a50716 0x11c45e81d9004a 0x6941c581c910c2 0x166419e404783d2) (w 0x1ffc37e82548327 0x24c30141b183d2 0x9944e941c9857a 0x76616987bd04be)))) (q (q (q (w 0xa6c53e88ad0f79 0x2643654211866a 0x17cc0928123000e 0x1da410889c90c8a) (w 0x8341e082d30f7a 0x1304451406180c2 0x97c1698265001a 0x11ac0ea42118f7a)) (q (w 0x12141d983f10552 0x97c2ac83cd0bda 0x2640478125000e 0x1843fa40078246) (w 0x7bc11a86ef000e 0x1a9c340881b0ed2 0x294400682590c86 0xadc19a829b14fa))) (q (q (w 0xa0c31f864b0676 0x19142f98125042e 0xb4c3de81931392 0x1c35b85e8800f) (w 0x48c19d82bb056e 0x191431f85f30c96 0x1ef43b488391392 0xa6c0e5400785a6)) (q (w 0x1c181885d066a 0x171a030c7bd0a36 0x133a0e5c30703f2 0x24a4346843716ba) (w 0x1da0eac64b0ca2 0x133c1c28003092e 0x17fc34680bb0172 0x12ac14f84b70c6e))))))))) (q (q (q (q (q (q (q (q (w 0x79a03bc093028a 0x48c47684cf0006 0x17fc2f9868d0176 0x17ea001c093028a) (w 0x1e420d80850bc2 0x51405d80b9000a 0x5dc0c5407984f6 0x133c00484970706)) (q (w 0x21b4348812311da 0x9ec03c85fd0c02 0x18dc32385b70542 0x24c03b80030d7a) (w 0x30c203bc45f028a 0x1e61f4805914b6 0x462042c4dd0521 0x1ae4249838701da))) (q (q (w 0x162c323828d15be 0x293437a40b988be 0x2e40d5875482ef 0x6540d7808502ee) (w 0xa3c15a85d7012a 0x15441418341050a 0x2e635186e0810b 0x30b405c854f0ddd)) (q (w 0x2e60ad80b5026e 0xa3405c81371871 0x23043e240b982a2 0x89402b893e82ef) (w 0x2143a8418b8492 0x2d7c1a685db12ca 0x15c0d281ff0182 0x28fa042c249127e)))) (q (q (q (w 0x1dc40c580851126 0xcb4618865b012a 0x2d426581370172 0x2160a2815b02a2) (w 0x311205ccbbf0505 0x27fc14141518bae 0x154405a813718f6 0x51404280b90506)) (q (w 0x2e609b86a2810b 0x2e433280590859 0x153c370415b826e 0x56c49f81490dde) (w 0x1bbc0a487508317 0xb8400c8100835f 0x4066188137010e 0xa0c0c582410a19))) (q (q (w 0x79e0ad81af0aa2 0x1442080c10118e5 0x1bb40f38101048a 0x152c0c584cb0292) (w 0x56c0d785510506 0x7060f481c08203 0x1d340e083490a21 0x1534141810112ca)) (q (w 0x30c40c581af0aa2 0x1b82080c4cb02b6 0x15442a782830122 0x40458f81370dde) (w 0x62c0aa828c8317 0x5dc3e941018202 0x15442a5854f0506 0x264446f41778faa))))) (q (q (q (q (w 0x2e446f418b9666 0x157437080b99666 0x214173818b0506 0x25ca0c5c4cb0202) (w 0x1a8c64f41af9322 0x70441981ae8383 0x237c599818b02be 0x132c09b810105ce)) (q (w 0x153c25c415f810a 0x137440b418b898a 0xa0c1e9818a835f 0x132c09b81771592) (w 0xa0c45989e68317 0x79e03e815e8383 0x27043a8418b8316 0x79c3898bba83df))) (q (q (w 0x1cf20f3c18b0996 0xa8a0fcc7a90296 0x7a45b541ff811e 0x2d242e58b38846b) (w 0x8d41d380fb00b2 0x153c0fb4241952a 0x22743d041f7897e 0x3a43cc87c484e7)) (q (w 0x24c25b427b8606 0x126465187ea8127 0xb0c049428590e6 0xa3e1628b2e8127) (w 0x1ea049c25f0125 0x23c412c407b87c2 0x1adc1a242919392 0x12643b7884507ba)))) (q (q (q (w 0x1f2407487a88543 0xb1662f873c8553 0x1c32173c2490309 0xa0c124854b00f2) (w 0x2142658c310aa2 0x30b203cc0850e1e 0x2e8a177c4cb07c6 0xbbc0b186d30306)) (q (w 0x2c9a03cc08500f2 0x1e40c187ed02c6 0x20a4173806e8307 0x1ca40a686e7026e) (w 0x1512177c07905a2 0xbba1a0c24914b6 0x4dc0268131003e 0x60c394814d0dce))) (q (q (w 0x29ba098c07905a2 0xa320c1c4630842 0x177409842ef8596 0x17741a08c308263) (w 0xa0a098c13100f2 0x1e603c8131026a 0x4c61a683ef0695 0x252203cc5dd00f1)) (q (w 0xc8401981150512 0xd5421f831a8693 0xe0e26e8ab68697 0x3644b1810f05e1) (w 0xb8c00c80d1020e 0x1e4126817f0026 0x32403840d9826e 0x211a038c34d01fe)))))) (q (q (q (q (q (w 0xd3408d82e1007a 0xc841918846820f 0xe2e012807085e3 0x3642eb82f1020e) (w 0x46a083c13700f2 0x20541c5c03d0716 0xe36645834d05c2 0xb8441183230715)) (q (w 0x41c1c684990262 0x36409b80790bba 0x46a083c0f50926 0x124c09b81070066) (w 0x102a083c0d90816 0x14541a6413181b2 0xe2e03c81370262 0xe2c01e80f500c5))) (q (q (w 0x4dc098834d00f2 0x30cc012806c80c7 0x107c01180db007e 0x3fc22184451136) (w 0x1cc0678b5a80db 0x30dc5fa406d80da 0x175c03885ab004a 0x32422184090222)) (q (w 0xb940368089019a 0x2541a682e111de 0x4dc03c85dd0032 0x31fa036c06301b2) (w 0x1c6074825f0daa 0x2fd403885db0b55 0x322c57482f10f6e 0xc9c190832316be)))) (q (q (q (w 0x41c031806d05f6 0x18e06c80950ee2 0x25dc170868b0181 0x18e06c807900c6) (w 0xd22036c24b0181 0x36409b806d01e6 0x22d400b406d80c6 0x9d4213829880e3)) (q (w 0x11bc07a80db00e2 0x35408a811f08e2 0xb8404380190066 0x154416d4071812a) (w 0x1e403680710113 0x18c1248283026e 0x1b4190808880db 0x18e03182490506))) (q (q (w 0x23e45bc813f1045 0x1c602b839480db 0x152c14187ed104e 0x22641485510a9e) (w 0x18c0bf806d027e 0xa32064c5dd00f2 0xa0a064c0c900c6 0x25942a8807180e2)) (q (w 0x1b40648751127e 0x1774031807902fe 0x1d544d18b7e8193 0x135c294874e819b) (w 0x176c3a880cd0a96 0xb14253826304be 0xc4c0fe820712f2 0xbec04a8771064a))))) (q (q (q (q (w 0x1c5c2ee87490192 0x175c19840cf80c6 0x33c0648063182e 0x209460e8184819f) (w 0x20a42a588270a9a 0x175c198828d027e 0x18c06480cf00da 0x4fc146406d8bba)) (q (w 0x1b404480cf00c6 0x4fc398406d8bba 0xa0a044c8290ea2 0x24fc3a384d704f2) (w 0x97c17780cd0aa2 0x129c2a5874f0eaa 0x1d2439e82630612 0xa3404480950ee2))) (q (q (w 0x17742eb89790bb6 0x154404440c980c6 0x3341a08282819b 0x177414680c9027e) (w 0xb9c04440c980c6 0xb840648311069a 0x1e409b806300da 0xdbc01140638bba)) (q (w 0x1bd40a4875680db 0xe7c1df4089905e 0x18c08081348193 0x2cc45cf40cf8bba) (w 0xa0c04a85dd00c6 0x9447d4063819e 0x1e40318067026e 0x120454489a680c7)))) (q (q (q (w 0x1b7c0a6872080cf 0x15745dd407993ea 0x2f1c41240cf8506 0x41e0fc87b281b3) (w 0x89411381c503f5 0x4564528bba8223 0x18c5dd871300c6 0x4dc529413180b6)) (q (w 0x284a0a4c131095e 0xcc08b82930846 0x12bc07a81490282 0x4c60988063026e) (w 0x16c146813d127d 0x4c603181310b0e 0x4dc47e893513e9 0x53449a86de8293))) (q (q (w 0x52439088fd05a2 0x2a620a4c13700c6 0x4dc07d8149095e 0x4dc49a8a9e8293) (w 0x4c40a4806301e2 0x2ccc053812c81e3 0x4dc03180f102ba 0x4c407d81310292)) (q (w 0x1542ae84b881e3 0x29c59984df0506 0x4dc099806302ba 0x156031815d014e) (w 0x71c00d412d82c6 0x22fa00dc06b00de 0x18c54f80a7026e 0xb4202ac055025a))))))) (q (q (q (q (q (q (w 0x107c545807980f2 0x13540ad80630992 0x4b609b85d5017a 0x11b4076803b0305) (w 0xee09b84bd09aa 0x4ba03cc06300f1 0x1e40538a0d004a 0xec0964079826e)) (q (w 0xee02a80f100f2 0x6a03cc0a711c1 0x13541298ba7003e 0xdc00d401f809a) (w 0x58c00f8469017a 0x4dc02685d500f2 0x7e07880550076 0xde60d81470dd9))) (q (q (w 0xee19583290181 0x327a02ac1ef1051 0x6cc43b407983ce 0x4c611789d6825b) (w 0x11b40a4c4d50852 0x4dc0a088df0276 0x10a4378414d80c6 0x4dc26a813100fe)) (q (w 0xa0a098c01f00c6 0x1f4643415b80ae 0x4c406c814d0aa6 0x8a06cc063003e) (w 0x53423784670062 0x52206cc01f01b2 0xcb409c8031017a 0x18c09b814d01b2)))) (q (q (q (w 0xa4c08b40d9803e 0x36606c87ae822f 0x177a037c02500dd 0x1bc403f413180c6) (w 0x135400b878f0986 0x7c0788063026e 0x45200bc0d91162 0x18c00b80d91162)) (q (w 0x25b203fc14b003e 0x22c403f874903ce 0x18c00f801701b2 0x1fc03c87ca80ff) (w 0x3644588063002e 0x47c01280ca80f3 0x237c2768137149e 0x11bc06d813080ff))) (q (q (w 0x18c236847109da 0x237c276803300fe 0x18c00f807908da 0x20ec02780ce80ff) (w 0x7c03c846d11be 0xec09840cb80c6 0x1fc065806b0026 0x11c427688df0066)) (q (w 0x18c09b807908da 0x9408b403b803e 0x11a4210803f0036 0x50400b80bd08c6) (w 0x7c01d832d0272 0x296200bc063026e 0x1cba00dc1f1028e 0x321c648815702c6))))) (q (q (q (q (w 0x2ca00fc4cb0fa6 0x325c612403b809a 0x4dc00f83230642 0x5c01d810c80c7) (w 0xc84612824d012a 0x43c068801f0646 0x3094171801300c6 0x7c09b83210646)) (q (w 0xee1eb87f28027 0x18e1a682491301 0x4dc01e8c2505c2 0xf600f801302fe) (w 0x7c009813700c5 0x4dc0378b3c80c7 0xb84612824b007a 0x7c009817f00c6))) (q (q (w 0xb84612824b1882 0x4c0bf813700c6 0x1fca009c03d003e 0x214386403d923a) (w 0x2602009cba10026 0x21441ef87f30666 0x7c4ec81550dda 0x3282009c0130e5e)) (q (w 0x7e5d089810666 0x18e02f81810265 0x257a035c627100d 0x21444c08ca1115e) (w 0x234c4a6406f9092 0x206400985d710ae 0x1e7c03788070142 0x1e600f874f012a)))) (q (q (q (w 0x1e203fc5d718ad 0xf403788070c4e 0x145c182812c80f3 0x1a1c4e481cb0546) (w 0x21b432086c70be2 0x2944132860b0c1a 0xd6a042c25f0142 0x21dc31e83070a76)) (q (w 0x9f455340bd859e 0x6cc225844f017a 0x307c1518517099e 0x21b436385f10d0e) (w 0x2f612f860b0c1a 0xfcc2c7844b13dd 0xf240ef86ca8197 0x18e4151821b0012))) (q (q (w 0x242f540cf8d9e 0xc1c31c81910546 0xb0415c8ad90d22 0x2b84067860f0a2e) (w 0x2d404280e5017a 0x175c42b80cb066a 0x201c05087bb04be 0x1e7c00f874f00de)) (q (w 0x1d9c41a8013012a 0x1a3428b860e810b 0x4c0428a2f0c6e 0x2543cf87bb04be) (w 0x1bc403801f0e9e 0xf5c1b283b6810b 0x2c20740b5899a 0xedc5ac80bd86f2)))))) (q (q (q (q (q (w 0x19d41328b670142 0x189c12f8a2f0c6e 0x1eec00988350ece 0x7c3a780950f3e) (w 0x214252806f100e 0x1aa065c5d710ae 0xf1c01d406b80de 0x1834491843906ca)) (q (w 0x187c0c340cf8082 0x6cc10d80090bca 0x10e2068c6370546 0x34433a8b59017a) (w 0x1ac0678a5101ca 0x1bc40380a10026 0x20d43b3801f0e9e 0x2543cf87bb04be))) (q (q (w 0x175c42b8085094a 0xde421c40bd8196 0x346252869b0cfe 0x28400886270871) (w 0x2543cf806f100e 0x17ba06cc01f0e9e 0x1a144e48307060a 0xa8c0d980d101b2)) (q (w 0x183432085f11246 0x32c05e8ae10c16 0x97c2eb8857010a 0x4c41a87670f76) (w 0x1e7c03788070142 0x21600f874f012a 0x215413884930a2d 0x5d42ed831501ee)))) (q (q (q (w 0x1bc40380950026 0x1cba05ec079010a 0x21b434380bd0f12 0x1e7c403801314a2) (w 0x215c00f874f012a 0xa8a05ec06f0bae 0x21b43188ae10012 0x56442840cb8142)) (q (w 0x183c2eb88570b5a 0x5d418a827081b3 0x36424984a70e5e 0x175c42b80bd01ba) (w 0x46a042c095010a 0xc5407b82f70042 0x9141a6402182ea 0xe461240bd85c6))) (q (q (w 0x123a01cc175017a 0x2f6141855d17b6 0x46408d80870072 0x124c253872f02ea) (w 0x124c05e403980f2 0x2f2457485aa810f 0x21c12285db0da2 0xe41918321184a)) (q (w 0x129c3978021012a 0x16fc03c80850926 0x1e4253872f01ea 0xd9c01d4021811a) (w 0xf3c0d0403986ca 0x179433080410072 0x433683fb06b2 0x10e4570800b0ece))))) (q (q (q (q (w 0x18445288081010a 0x10dc03c847b0d22 0x4c26786871252 0x2543cf80a10042) (w 0x1bc403801f0e9e 0x603788070c4e 0x1d3a00fc05b0079 0x13dc185402191da)) (q (w 0xe1400281b9068a 0x2ec24d85170b6e 0x180431c86870d6a 0x25c13386771252) (w 0x3a432b40058586 0xc03b8637183e 0xd9458b874f0d3e 0x1d9c30782c3000a))) (q (q (w 0x20641068013106a 0x1c344038097003e 0x1fcc04a879f0002 0x7c03f4003923a) (w 0x10402f8020800b 0x438680950f3e 0xf5c1b888a28003 0x133c34886110002)) (q (w 0x1fcc0018013000a 0xa7a000c06b123a 0x44c040038c72 0x1612f82a28003) (w 0xa0a00fca6b0505 0x24dc14140219722 0x1b041e581ac8073 0x207c3fc83f701d2)))) (q (q (q (w 0xf651882828077 0x2532035c6550d2d 0x1ae4273406f920a 0x21ec074860d0516) (w 0x1e60ce834280ef 0x162c00784f915f9 0x2634494849907ee 0x10da03fc94d0d0e)) (q (w 0x1ae42f8892305b2 0xfdc24c8a108103 0x21e1048282810b 0x1be2046c8831021) (w 0x1a1205dcc1f066e 0x2b040c9864b0196 0x2f6181825f15ba 0x36651e845114f5))) (q (q (w 0x167a078c80d0d39 0xfdc0748841068a 0x2714228844f0142 0x206a07bc00d1262) (w 0x2ec560410d951a 0x2ee32986390bea 0x1d42002c0a10009 0x1cfc3aa8a591102)) (q (w 0x45e1f686ca821f 0x1eea08cc0a1137d 0x20643cf87d31192 0x4b62f28aaa8237) (w 0xee050803b0f81 0x2cba098c3030f15 0x106430541418222 0x152c42b41498606)))))))) (q (q (q (q (q (q (q (w 0xfb40f8414d90ba 0x55e050871a82ab 0x2102084c10915c1 0xa3c0a0415989ce) (w 0xc0414841418352 0x218c18189c882eb 0xaca0bfc7d90f4a 0x2a43e74183811e)) (q (w 0x2fc423986d68153 0x61e43d860b0c82 0x97c15f82a1096d 0x3a43cc84990f4e) (w 0x71618182908373 0x3a40dc882f0f3a 0xc0c0c181868373 0xcbc481418381d2))) (q (q (w 0x2841aa800c830f 0x2cc06a41c7811e 0x356458800c8167 0x1fe43cb8abb0ff5) (w 0x31ba0e5c7c50f5a 0x194c19e40a98152 0x248c58041df8d56 0x23644cd860d0726)) (q (w 0xafc5d241f987ee 0x7f6498845104be 0xa0a103c4510231 0x274a0c1cc350306) (w 0x236446382098082 0x1e940bf86450be6 0xdc44b0417f81d2 0x7a60f48966845f)))) (q (q (q (w 0x10b407884e3009e 0x108c07f404f973e 0x3fe0b984430812 0x174408f82970b4d) (w 0x1cc233853f007e 0xf84377817301fe 0x23c00687990926 0x99438782fb1196)) (q (w 0x72414882110c06 0x4843d08a7d04e6 0x6e41ef852f01d2 0x3fc4d9403f8a5e) (w 0x1124047878f01b6 0xbec309800d0ff6 0x71444084b70e06 0x97c0498291151a))) (q (q (w 0x1fd43fc87971472 0x32640748121007e 0xfe5cd8a1d009e 0x13e0c1854f0a25) (w 0x60c049c5d50ff5 0x13e01f8cab009e 0x3a43d081c50a25 0x153c01f804f1956)) (q (w 0x71404940db8a5e 0x3a406d87f90f2e 0xfe01f804f1956 0x21ca027c5d51041) (w 0x22c4356403f807e 0x12ec0c682828127 0x8c206dc7bd0aa2 0x259a07fc28113d6))))) (q (q (q (q (w 0x3c402b84e30a4a 0x22c423b411f90fa 0x36e06d803e82e7 0x5020dcc05703d1) (w 0x192c020886d1006 0x716074833f10fe 0x152c141818d10a9 0x138a0e4c85b0aa2)) (q (w 0x7e2122c0f104c2 0x22c40fcc00d147a 0x1bbc1228283008a 0x256416481ba808b) (w 0x256c0c8837f06fa 0x19c417f82fd0a8e 0x26ac4f885eb0bc2 0x12424a84970136))) (q (q (w 0x26fc10b82190436 0x28f40fc83f7001e 0xac4028895f001a 0x20e4022811f0506) (w 0xf0427a88290ed2 0x114406a404581d2 0x1b9c0ddc8810137 0x3fa0e2c1c5047a)) (q (w 0x6e40d481c5056a 0x154414180f109c6 0x36c01f81c9008a 0x8940ee85a8808b) (w 0x18a40d4805d12ce 0x1544496828301e2 0x11601f80451036 0xa0a07fc1830a25)))) (q (q (q (w 0x3fc0dcc551048a 0x3fe01f804501b6 0x158460682b50b65 0x1ae42bb85c304ae) (w 0x1934327898d0d8e 0xc0c2c58ac10c96 0x135c3728821047a 0xa0c078811f0baa)) (q (w 0x3fc40f881b0aa2 0x11601f80db008a 0x21fc2af82390c29 0x15c020851b0dde) (w 0x76410882ff05fa 0x216c53e82910506 0x1da441c82d30712 0xf0427a87a10f7a))) (q (q (w 0x220206dc045007e 0x3fe04987c10d7e 0x1aac30886b710f5 0x47e12f85e90d62) (w 0xaec132820910fd 0x64c17f82fd023e 0x97c07484f5047a 0x75c3b080f6823f)) (q (w 0x20b400683f70232 0x257c07bc7a504be 0x16fc08f86f300ae 0x21043b687a502fe) (w 0xa0c2a583c109ea 0x11406d80ff0aa2 0x55433741c5807e 0x72654680d482ab)))))) (q (q (q (q (q (w 0x1a3a0ecc6db0dce 0x21ec4af800d0142 0x21fc325804110da 0x5540ec823d067e) (w 0x23320aac0ff01d2 0x257c006893107ee 0x22020ecc0e9057e 0x7644af800d03fa)) (q (w 0x3a40e2815500ae 0x36c2a8828301fe 0x556022803f0242 0x206c40881c90f35) (w 0x11401f8155103e 0x1f042ea817e82ab 0x4422a812c82ff 0x100c5ac80e70876))) (q (q (w 0x341fb8a510142 0x21b431889291162 0x13d411e833f0c96 0x10ea096c75b0782) (w 0x341fb80a10426 0x15c1eb895f06ca 0x1544141812d0dba 0x36c0bf87910d7e)) (q (w 0x36e01f804502aa 0x4b60bf82bf0ee1 0x343b8825f04c9 0x36c074812d1162) (w 0x36e0aa8045007e 0x22c431887fd183d 0x206c11e833f0c96 0xef4027412d8f36)))) (q (q (q (w 0x1b9402b895f0ffa 0xafc2a88283025a 0x1ec440f881b0f36 0xfc022815501b6) (w 0x217c0238b06807f 0x1dc456482830352 0x202c08583030f16 0xe4442d85d510ba)) (q (w 0x1fd43de82d31036 0x52c00681211052 0x2eea022c03f002e 0xfc09080478a9e) (w 0x153c3d6404f808a 0x1b1415a856c81b7 0x263460686530d6a 0x15d418182570d56))) (q (q (w 0x135c25f87fb03ae 0xa0c3fc80f10baa 0x36c2a8854f1276 0xfc00b800d07ee) (w 0x42e439804f008a 0x175425f81310ff5 0x3406d80e90a9e 0x42c3b88873002e)) (q (w 0x11601f8045009e 0x152c141818d190d 0x52c41481210aa2 0x19d402b88c4809f) (w 0x121431b82830726 0x2843168c1f0aa2 0xfdc02787710cde 0x2d5c46f808d1052))))) (q (q (q (q (w 0x340908107032e 0x11401f80170296 0x1c3c0288014809f 0x6e409b839100a3) (w 0x1140a181210736 0x243a046c03f009e 0x14609b839100a2 0x36e00a80570309)) (q (w 0x2002085c6dd0dfe 0x6c2ea8c1f132e 0x1dc412f8017001a 0x11241b682328037) (w 0x6c02b88cd07ae 0x42c07485510506 0x1dc4050805104fe 0x4dc09083f7011a))) (q (q (w 0x50c09e8147001a 0x1141e0803f002e 0x36c383401b809e 0x6c40d849d0c4a) (w 0x4dc0a18045009e 0x173a00dc121007e 0x231c132860b0b5e 0x22c401fc00d0232)) (q (w 0x25040df879304be 0x1163d482a90f92 0x237a027c01b0e71 0x165c34c405190fa) (w 0x75c31c8369145e 0x1e2c2a586ab060e 0x17543ed858b17ba 0x151c141839300a2)))) (q (q (q (w 0x1dc412f862d0aa2 0xfdc4a083c1009e 0x1f540228017001a 0x1f2415487a90fb2) (w 0x48400d875d0f9a 0x74230401b89ea 0x13e2ae80458506 0x248451e819d0695)) (q (w 0x32840e381af00ee 0x20a402787a114fa 0x216c40d87bd0fea 0x6c2de801b05a6) (w 0x1460a08282809f 0x13a046c5510089 0x67418d40db8a9e 0xd5440b8921087e))) (q (q (w 0x34650801d038e 0x1fb43cb8a39151a 0x48406d87430ff2 0x13e00d804f011a) (w 0x13a06dc08f0281 0x249a027c01b0b7a 0x28f41b2805d01b6 0xb4c1178961001a)) (q (w 0x61206dc1c31302 0xd94493410b86a6 0xad4597808f12c2 0x3441380d91102) (w 0x29ec4c0822f0a96 0x36c08584bb01d2 0x12ea06dc04f0036 0x4b600d80db005e))))))) (q (q (q (q (w 0x4b40c185d50299 0x36e00d80db005e 0x6c496810b1035 0x3fc3de40db81b6) (w 0xbc06d804f01ff 0xd5451e410b8036 0x205c0e3818100ee 0x216c41487a114fa)) (q (w 0x137401780db009e 0x19fa085c10b0036 0x14cc141412d8bde 0x13c08581318aa2) (w 0x7c2085c01b09ba 0x21ec21583ed00ae 0x5564988880828f 0x199a0bfc10b0975))) (q (q (w 0x20a4458800d147a 0x3a406d804f0036 0xafc3bc418d82fe 0x6e65468622832f) (w 0x22c4006819702aa 0x36c027818d14f6 0xc0c28941558216 0x1744af800d0c6a)) (q (w 0x36c02783890506 0x6360aa817f01d2 0xa0c2a583eb0f01 0x65c020855110fe) (w 0x215a0dfc0e912be 0x2842a58bf10baa 0x6fc00681970ef2 0x5fc0aa818d14f6)))) (q (q (w 0x42e06d804f0216 0x20420aaca8d0019 0x207c40d802f0392 0x36c085879b125a) (w 0x250c027c01b009e 0x42e027873881b7 0x1144141814700ed 0x1f2c458800d0aa2)) (w 0x1f2400d802f038e 0x36c3ea87d90f52 0x5e4027810b0f26 0x27c04f0faa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128655813328993),(1,1950089428668399638),(2,93695994163116321102151711),(3,36225235698085299616916780016313040927),(6,1753174),(7,156547503123621811077211596800599508926496),(9,128649974784033),(10,68009715026031669142495374),(11,1761313),(12,106113476567191),(13,74961924193759347010854943),(14,15235399794),(15,106115422855214),(16,842268248410013742),(17,14228750536),(19,127005874454574),(22,1135003324036374652),(23,1058472921126355058),(24,13893214353),(26,1121499123901980838),(27,579425759681460421805465935905),(28,1058448728111824942),(29,41210489944713503788095732364421103647),(30,1121523314097201198),(31,35559303343562255727295358687598862362),(34,9150625505335839703086),(35,8265069192108837838881),(37,9961750759890451816454),(39,74961924193759347010175007),(40,1040432129304018990),(42,1008911880251375649),(45,1794255),(48,39050494402023955194540573574253772831),(49,950373332574011551),(50,74961924229800237919944863),(51,309521584070553929409513275418),(52,58337127927033514234617998),(53,1598832848935682120),(54,1040449725651321031),(55,309514329630174497402702463008),(56,1058459723496562734),(57,119311441690777),(58,309515236545769524621889232925),(60,1058472913676066855),(61,18611220422133433212678941164939051042),(62,15772278929),(63,170161290366645055612344402610657182367776),(64,1042382087327481035551121268758),(65,69823841746828046554751146),(66,2535585955985303265378411156332566),(67,8523413693231168675886),(68,9298167906337228292129),(69,138554237534395),(70,9150625505335839703153),(72,113811198836895),(73,74961924220789191112073274),(74,1581239),(77,1040445321497026649),(84,41210429097484695157603912787048472654),(89,534854781291855223646099546260),(90,34396654777853945666835569495631126550),(91,304929226564932314730192919290513839546400),(92,1008920128870547489),(93,589389831027239135962893374267281216110614),(94,37361029557394780168056576227783341733437218488351),(95,76171477279255118197964914),(96,12081004712),(97,284755831075917288663650066470),(98,136903761952921),(99,10588994101595125514272),(100,986401031759044762),(101,124824800856404757194203143),(102,1008893188418953249),(103,86749061111006084206870543),(104,1010262439826583786834803482646),(105,3911169165216524156934),(106,15503843414),(107,871575679870109442291643645984),(108,74962034901257475687391319),(117,14942272559708702466054),(119,1008919579181981855),(120,74961924229784845294100595),(123,1520403213154090190200662103460105121498206622403526918175),(124,12550791327),(127,41210753660610542191288864793415860256),(128,106112536551457),(130,1013423727491358865),(131,8265006138415519318049),(132,26296202859673312393682958),(134,539778430713542864487787716640),(135,74960485185573312805470238),(136,833264898855452814),(137,15705047104),(138,8265069192108837699617),(139,279803768207520856659143548934),(140,284753715345052498620269723679),(141,47524647472957889377966116950988480543),(142,864778000343646241),(143,11601353006101201503134279967886823547722038141069315061047313),(148,1058470170803470504),(149,29319808829438023770046493),(150,2028481147634597968364542093492258),(152,129207784562801),(154,15033172015),(156,864778000343957537),(157,864778000343892001),(160,1040432130981806222),(164,710615365687965782955581202463),(166,16913350780),(168,869256307243982939),(170,64681995970408587127611424),(171,927841584635174935),(172,206724829847640),(173,113809185431598),(174,1008911880117485601),(175,9664471073),(177,10671595665),(184,1013406134097363089),(185,1040445321094324307),(186,299616248522718419313334919194),(187,1572928),(188,128655746277440),(189,19109802617489906722472713629464903711),(190,8670834505289492136102),(192,14161666199),(193,571983611118188938019704406047),(194,1425521),(195,296757131670325759187838689644500419346461),(196,32040223802814887383883816),(197,1058451476219437089),(199,1589834447854518322),(200,14905419600110310195234),(201,284745856294081232413839851546),(205,842273747646120104),(208,12027736546106405347334),(213,8670789469293285531807),(214,26297162157928485549760538),(215,8671010161618616500338),(216,581892876302366225632966451354),(218,41873886874213373051508871978371203086),(219,1135012671697158205),(220,579423642696077408315296374816),(221,571990864525631769989467275296),(222,127006882013353),(224,932333094467412014),(225,129208120107122),(227,8671010108833265868823),(229,6490995069909336106780441988153376),(230,15436824666),(231,99517682008208),(234,794823699591872109683300106262),(235,19109802617489906538005272892369387551),(239,1670871199909281824),(240,113262248452210),(241,1116978477548183583),(243,129205501960225),(244,1058472918307430542),(247,864777997390716961),(250,386577386038335460941741772061737450971162),(251,1135043459364593779),(253,98967926169768),(255,1396198901304148006),(256,11585046203638290464813),(258,13825671192),(259,2454456317570696583682623694700575),(261,8043492068447883051041),(263,6369444173129812637842476311650351),(270,16644915320),(277,4237311745521495003114192187113910479922520098),(278,1058459725644292241),(280,6863017558368784269427),(282,129758144454831),(287,32040223946947669793529928),(288,129207314538655),(295,100616052662425),(296,121510397894859),(300,11806461178467179749408),(301,788217906391629969),(302,129207784661167),(305,10604134430),(306,26296202859679909463449626),(307,12618117929805699014681),(308,100617462112370),(309,102816485367922),(310,102816619053134),(313,837769593967476787),(317,4178651785109656167086524450734111),(321,1425454),(322,1135026966690013277),(323,103916131229862),(326,1277980),(328,299616248522722925113529073690),(330,33853944816845430664527916),(334,767611684168065468537604784168),(338,9298167939323516395550),(339,9334894774494520754291),(342,1067473522573025395),(343,9298140883638609731611),(344,1425515),(345,4685689757393953241241532473016346),(355,12802558334100885135386),(357,37783396492986988307603485),(358,309521584070576445756839034909),(361,981886980864598043),(363,1049459124130234482),(374,940939013525403961419945697309),(375,47152719195987748139262007),(378,2535600816705977789725482202652727),(395,7121289988699447361689),(398,1139535512979595432),(418,14315123814493904920648),(419,1017933926738837618),(423,1058472919918043250),(424,579393721486876025016562384936),(425,9150643533478245032050),(426,1058472920454709362),(427,103367400765086945107173401),(433,6899906535768945041562),(436,194620672491619),(441,792357796619728951528634843168),(442,8486484176836486152307),(443,972895730905170071),(449,71032952232041246404968562),(451,1039917390181825225978125156382),(452,614080828111832955135581224991),(455,12765583798204147130397),(456,864777999538323489),(458,1058442131310518414),(459,1058448728715903022),(468,106115557187752),(469,3911160149773885464648),(476,120407194804369),(478,309519768837001462063827255318),(479,986399382491603098),(481,539798077934940006646331072567),(482,3247018813574862864415),(489,96218006151325),(490,118211393200270),(499,16711024736),(511,623991301299312499258460430386),(512,120410819158130),(513,11437373169657520111647),(515,986405979695562867),(516,119860996235379),(518,129207784661199),(520,224307486441571),(523,123159128227894),(524,1032479775902164654429017956383),(530,9150593953747551846433),(533,10589363421503380185110),(534,1687726),(535,73752592536779443454320793),(536,71284395073505132211378290059744043040),(537,3579439765654531617179110517549393493321203744),(542,103916399558813),(550,14942407690241203429452),(555,64470093344386203849759068954793607185),(557,129207314800655),(562,932351236409311377),(572,1040451924674601102),(574,138554237534383),(579,1058472920589369458),(580,130306826453197),(589,11437526309087280939033),(605,15704997946),(607,9298276019114752237646),(608,15705366743),(610,1008892085954682913),(611,1116995523670302840),(620,129204361674911),(621,1400667868462891030),(622,129208120270962),(623,788217356233130129),(624,15436898419),(625,15705333875),(628,1135036313881780394),(629,1666451723256750181),(630,1008911880251736097),(631,517286689366230118061172669833153459150879),(632,1917007),(633,120408268603551),(637,98967926202513),(639,616567892599378012461369319538),(640,11584848044704326213661),(641,240186967199498094905066446879),(642,37783174906860529969782809),(643,1040455769877454919),(644,9150517408498885935224),(645,8634040080387332194393),(647,6899870500373311791134),(652,136355079848104),(654,126035128862779262621941786),(655,1049437680969285774),(657,284745856257174233466464870422),(661,56826191963904516446953612),(663,16643981391),(670,16644685944),(672,123709689282674),(673,1058458625931321514),(674,15705309280),(676,138554371571884),(682,136354542354552),(690,9298217486069330231371),(692,103366643761295),(695,571983915489844507729067917342),(696,14942425704640249831496),(700,13651113095329869389874),(702,134705409581170),(703,124808731189362),(704,309519769833269774274917711901),(706,134154512908402),(710,1121523315976298665),(713,1058466322848276639),(715,123617129618052973334986786),(717,136905641074802),(718,127008023109791),(719,27808651527870649867649046),(720,37783212025555599678210098),(721,299607786041985620508739362830),(732,1017933376915914866),(733,1121524412870746278),(734,123709689544818),(736,7707625169460437423101979533148232),(740,539798076791228337436114542617),(752,213857293451270),(754,216056316706822),(755,218255339962374),(756,14315123789751604543522),(757,222653386473478),(758,224852409729030),(760,3449143),(762,3547451),(763,824246703410585742),(770,3514653),(771,3547421),(772,86745039725303814443991066),(776,3547423),(777,7600923335263932358715),(779,3187043),(780,3186983),(781,113811198918822),(782,8634085150470546735193),(784,14905428604010761609222),(789,1121530463204868153),(790,859166961513258265664530341919),(791,96768164479022),(792,3383607),(794,5030513005690957106148773049131034),(796,3547447),(797,96768768606367),(799,3383611),(800,3416379),(804,129757607059571),(809,3547457),(810,1824012830304206920),(812,11585118278274758623261),(814,37782326473739374294351901),(815,1837523629186318408),(817,1121501870935998497),(820,96722736381093845670412320),(821,1010265462141132823407404638240),(825,284755528881373903497283764246),(826,3514711),(828,50478224155869445255217178),(829,9150625516333104226419),(830,1135036313882026186),(832,3514715),(834,15089702383366206349318),(838,3514721),(841,123157517303862),(842,27808651527870649867649038),(845,15053106169082507141192),(846,9150625516330956480680),(848,309519467786282299260091490318),(849,113810192195741),(850,3416435),(851,3449203),(854,9150593984536695742522),(855,240186664156269352916145717279),(857,124259109585010),(860,3449209),(861,284755830743754298146871984154),(864,27506087995559712257204246),(865,123617277192009961460531234),(867,3416445),(868,512550096525354522710328467478),(872,11812593830),(875,94905288935630121780789279),(876,12214460470),(881,963203790936997240536834424849),(884,1008923974476628057),(885,126453501706337),(891,864793393506418749),(893,47688082829932397421023843468236267546),(898,309502843506551433487194472470),(900,13826007184),(904,702623118883299345),(909,13825916982),(910,9150404801458388541468),(914,7895909108658951888924),(917,15704752156),(918,3579082731498452017181),(924,12886401088),(937,8043753311868605218931),(952,1490998),(953,12215115830),(956,15704965174),(957,16643981359),(958,124807925784691),(960,8633940996796946661425),(961,129758144356527),(962,8043645193034236928064),(963,113261912268854),(966,1116998272919207993),(972,3394610780561505247258),(983,1884366),(991,8338914727845095194738),(999,837770147146154099),(1012,7018337710537631101633530939990094),(1016,842273197621723251),(1022,8043744286519219970071),(1023,129206173704365),(1026,1040432130980929551),(1029,1134973634403524720),(1031,9298122867041077305433),(1038,1121520564311597170),(1049,15772278943),(1055,15235137650),(1061,6863017558368448749683),(1065,842273747041992818),(1072,1058473471284396146),(1075,136354475917432),(1076,1008893188419747873),(1077,1884334),(1078,3383583),(1080,139103993290909),(1081,14631419994),(1084,1117015863091658841),(1085,10551947470165694996502),(1088,4464621020978478514208),(1091,15436873824),(1092,571996610391591634844800704626),(1095,8486484160886587252763),(1098,571996609764109550677930729494),(1099,7121168378863849054238),(1100,86871083065374),(1103,968391028141899890),(1104,1040455771018895529),(1105,1917158),(1106,15033172047),(1107,127008023109834),(1108,14020088505352482938909),(1112,15503909071),(1114,1695899),(1115,29079742750146929419105613692732178458),(1117,129206509478030),(1118,1058448728514674830),(1120,15772278959),(1121,981870488190722141),(1123,86441553801713007995387935),(1125,864776897878794299),(1127,8043618185727237677083),(1128,15436562490),(1130,15436611648),(1131,1884267),(1134,7084369466306188484638),(1135,1008911880251637793),(1137,15772467375),(1138,11437526296992653131814),(1139,11806479192865622130736),(1140,106114617434269),(1141,129758144102575),(1143,102266998014131),(1144,2629947),(1145,309514328670813196232205615135),(1146,1044962122311065646),(1147,19647258394216945615552526),(1151,932341340871843994),(1155,3121473),(1156,309521584070549411513952895005),(1157,3383643),(1158,29319845736440270149648410),(1160,2580767),(1161,37783211917454912755327005),(1162,8264857495984155508782),(1163,309521584070535900715809177632),(1164,2629943),(1165,19647073926779507122053142),(1167,26297162157928486757777430),(1169,3449175),(1172,3383639),(1174,15705260122),(1175,1040449724308774976),(1176,9150593984536427307062),(1177,230),(1180,932341891634380959),(1181,1687659),(1183,13825720350),(1185,13825998912),(1187,96218006151322),(1189,29319845722916825407553568),(1190,12987070831177367224352),(1191,96217939001494),(1192,96768432914478),(1193,932341340804694166),(1194,1135036314217209970),(1195,1058472368484507807),(1196,3416411),(1198,34760011924706101771321366),(1199,127008023109774),(1202,15704768542),(1203,1040432130981970062),(1205,96217939026070),(1207,1134992872366907451),(1208,37782916774043986778521632),(1212,9298167906338033598497),(1213,113812004274351),(1216,1917102),(1218,128657894260832),(1219,1135030266030686301),(1220,299610809352780439751368302624),(1221,7084369463005371957271),(1222,3383667),(1223,3039553),(1224,96217939026073),(1225,37783211921949166198521888),(1226,37782510941170765541007391),(1232,2398324453952576544793),(1233,9298275992726473170974),(1234,1711471770639171692),(1236,1116976274834137143),(1238,15772434587),(1239,129207314800782),(1240,15772434575),(1242,1058470169864003759),(1243,1058448728581857422),(1244,123155906691102),(1245,11843354666614263267366),(1250,9150593986729276547159),(1251,96218677321870),(1252,11585073225236054728730),(1253,127005875372078),(1254,26297162157928485549760526),(1255,1396207697464320022),(1256,9298023808193931911324),(1258,972895730905194646),(1265,113812742463633),(1266,8265123215508995792923),(1267,113813010899103),(1268,12765664863547799822362),(1269,105565264421008),(1274,702645114417717281),(1277,711647913478316047),(1278,12214255646),(1280,119311374598343),(1281,106115086680118),(1284,96722588789153246367678496),(1287,9150566931048664883227),(1288,27808651527885493341773846),(1290,16926990841650492131688462),(1292,284753715308100463677694885914),(1293,824246153520562329),(1294,15034073184),(1295,10551803340134145040406),(1297,12765709902292852490266),(1298,1013413832088191132),(1299,36574286156377732552253472),(1302,15436333086),(1303,11437373169657520209951),(1305,26599578134303431016497166),(1307,8265123215508592926751),(1308,9150512907648506642489),(1309,139098825392161),(1310,1117015867252408409),(1313,100617193595030),(1314,15839617250),(1315,1013430876934185105),(1316,460560846853634004508767567904),(1317,2332717292293651395036583345496090),(1318,129205569708177),(1320,10551929453568162258970),(1322,16913121404),(1324,9150449851754554531870),(1326,1916975),(1328,1121523315976364201),(1329,104576695600647841765367834),(1332,37783211921946417352228890),(1334,10738720918),(1337,138552290541665),(1338,127000640020519),(1339,4612208486017445355549),(1341,136355146301553),(1342,1116998272918880313),(1343,1135036313882042570),(1347,16912449583),(1350,36574175444400187866800160),(1355,129207382007965),(1359,1008911879848984609),(1360,129207784669403),(1364,129205234262173),(1373,96718677800160054364004384),(1375,11806479192865622130720),(1376,11806479192865622065184),(1378,117269494144196338226946082),(1380,1687599),(1385,932333094467485841),(1386,1040451924875927757),(1389,12765583798203610259485),(1391,4612231017211802386520),(1392,10551929453568162258958),(1394,113812742340767),(1396,103916332564659),(1399,1711436585461579836),(1402,1884207),(1403,138553901154417),(1404,1040449725315539103),(1405,12618090910408166268950),(1407,102816485294234),(1409,19647258430245742634549270),(1413,1058449279075868826),(1415,119861331804371),(1417,37783396492999085485940824),(1418,16913318012),(1423,711654512695975969),(1425,96218408771726),(1433,1008911880117420065),(1434,65289853522526062886723734),(1436,138554371711148),(1439,1058470171944542378),(1440,111829918476942290041921591),(1441,129204025663563),(1443,1445686270402904102),(1448,136347495702607),(1450,123159128309824),(1456,123159128031262),(1457,837756402579406875),(1458,12987070831177165439005),(1459,26296202859679909463449614),(1460,113260301656094),(1465,96768768688283),(1473,1040455773099507878),(1476,8375664084311025746090),(1479,1139539913509036205),(1481,1135026963334570077),(1482,123157785739322),(1483,1013397337601654926),(1484,837748703112208442),(1486,106115355115578),(1487,15034073232),(1492,106115086909494),(1493,8486434619096563007647),(1495,1058472916629209118),(1498,9298140884736309698590),(1501,8265069192108837552161),(1503,10603585566),(1505,34760233285634986286137366),(1509,299616249518986732075724759071),(1514,129206509420719),(1515,1058472920455176367),(1518,916113412467674390415538610231),(1519,846818694760842776950768074774),(1521,981870488190181403),(1522,12952928352),(1525,12885426223),(1527,119310837670039),(1530,124806650757288),(1533,13825703964),(1534,111613048217770),(1535,1058449279075877039),(1536,8523418192982236782734),(1537,15772278939),(1539,1040432130981970075),(1542,1040432681274720431),(1543,1695915),(1546,1040437628540108969),(1549,1040418382992457758),(1551,11437499272096421175318),(1552,1121521114201645228),(1553,11585253399457786454071),(1562,37782289463144991374442527),(1574,113643491624268673533354039),(1578,111829881506892948957519927),(1582,968370137823649937),(1585,684626315714240545),(1586,864774698855833633),(1592,9150593980136367595609),(1595,1134992875521319005),(1600,1058470167984726170),(1603,8634085138376321482785),(1605,8043649714780571410522),(1606,8265069192107898028065),(1612,123159128260666),(1616,1917134),(1618,15771983918),(1619,129758144315438),(1621,13825949754),(1622,1425487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571763 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c090802f0229 0x2bc143852a80ef 0x50427d802b0066 0xce0d4822512ce) (w 0x13c00d80771941 0xce02b803280ef 0x2be414854b190d 0xbc26e81311051)) (q (w 0x13c03b814b0036 0x52c09080ae81b7 0x5402b8540815f 0x47409b83910e1e) (w 0x52085c1430242 0x150401b870d00ae 0x36c057810b0a96 0x47409b814300ee))) (q (q (w 0x5600d8121009e 0x6c01781e70f95 0x1f540bc804f002a 0x6a43e74015802a) (w 0x1a5c1ee85708037 0x12341f8857b06d2 0xa52017c51b0926 0x25c420a81f307ba)) (q (w 0xf6c017894b0b8a 0x18fc4c686c705d2 0x64c325864d01ba 0xc0c12f851b1582) (w 0x4844388b62805f 0x232a027c015006f 0x192c19e807790e2 0x1f3c047812310da)))) (q (q (q (w 0x13c2ae82830352 0x272a027c0151932 0xf7c02782290aba 0xdc03b8290809f) (w 0xf7c29780150f42 0x3201bcc99009e 0x13e3fc84510152 0xad4118884b02f9)) (q (w 0x1fd40d4804f1102 0x21c4391404f8ff2 0x1de12f863f0a02 0x15ec1f880f50919) (w 0xda414e86330d4a 0x17a425a86170c32 0x8dc11d82fd0c26 0x1dc325833f04b2))) (q (q (w 0x13c3cb8a3904be 0x1d7c3fc8ac90506 0x13d401b87f50fde 0x177c64c80150a36) (w 0x13e0788282806f 0x32b201bc0371439 0x140a03bc03706a6 0x1e8453e81af07e2)) (q (w 0x13743df800d08a2 0x1dc5a883df002a 0x2a5a03bc8a5006e 0x26b416b40a98926) (w 0xd541a382ab10c2 0x2343fa40af89ba 0x552046c03700ee 0x1fd404687970f7e))))) (q (q (q (q (w 0x137403b87f90fda 0x1ef201bc015006e 0x28404040778aa2 0x5402d80368103) (w 0xde00a805b16aa 0x6d442e880514d1 0x1574141854f03ee 0x23614680df0242)) (q (w 0x1fec50489070b89 0x6dc04687f5097e 0x5424984af095a 0x10b40158c06811b) (w 0x146c655808d091e 0x541d38015006e 0x37c148871a811b 0x12bc256828d036e))) (q (q (w 0xa4436c40db802a 0x2a5c14681b701be 0x15842e140f1802a 0x193418186c7144e) (w 0x1e5c0e584bf0ff6 0x36c2ea80f10fea 0x23429e80371956 0x29fc12880be811b)) (q (w 0x2a8406dc4dd0952 0x5401b80af0baa 0x6ba057c08d09ba 0x2d8c31a40f18802) (w 0x2a5c09081b70a9e 0x1efc00685d501b6 0x5404680af09ba 0x1e421d40db806e)))) (q (q (q (w 0x192c31889290806 0x36c3cb8a390396 0x3c42ea80bf07e2 0x2bc3df800d02ae) (w 0x5401b808d09ba 0x16c4a1801500b6 0x52c4524037802a 0x16c01b81211776)) (q (w 0x9741414079802a 0xa342578a96811b 0x5401b813d00f2 0xde00a805b1286) (w 0xacc37d808f143d 0x1e618180df094e 0xf7432f84590cd5 0x188400240af87b6))) (q (q (w 0x192c31880cb0bd6 0x4b2065c25f067a 0x1b3c2e383b10a6a 0x16c01b8ca081b7) (w 0x15c23c4015802a 0x29f415f8a7a81e3 0x12ec06f872a8217 0x1eba06fc1b71606)) (q (w 0x13bc36b411580b6 0x193431f890b0d8e 0x24ca08ec3030c96 0xe042e04123802a) (w 0x3740ea412d899e 0x50e46082828283 0x51e03989d50045 0x1b220a0c1411605)))))) (q (q (q (q (q (w 0x2d0c2e341558932 0x278c14141578906 0x5f62e9812282f3 0x5fe15d823b067d) (w 0xa0a0c6c1e90505 0xe9c094407980f2 0x4a626e8a61103a 0x212a064c0f50191)) (q (w 0x152c3b3419785ba 0x45e0728116836b 0x1b20dfc0950f0d 0x1b6221844507fa) (w 0x18820e2c5dd1021 0xde400883af0caa 0x56421c84cf07e6 0x25450140119466))) (q (q (w 0x140d9801082b3 0x1ae42f889230d0e 0x2b8450a860d10da 0xa8a002c25f0142) (w 0x26004800b09b6 0x1ae42eb84bf0b61 0x45c528860d0ace 0x241e2875f0fea)) (q (w 0x28412f84f5000a 0x16c56484cb10ce 0x2c228853c8017 0x2e006805b037e) (w 0x1eb43c886ad0789 0x16c04a84cb0016 0x177450e400b801a 0x2e02d800b0023)))) (q (q (q (w 0x3284564801d0119 0x2b7c054828c837f 0x32843fa87fb059a 0x132c43381bf0bae) (w 0xda40c740a980b6 0x17b4057c699015e 0x153c3b4883910ba 0x13d404c809f0152)) (q (w 0x97c2eb81f71276 0x219c0df80950e36 0x170a04cc05b0996 0x190436383070402) (w 0x49c50a860b0b2e 0x20e442e80af0792 0x264054854f0ed2 0x24ec26584f510ce))) (q (q (w 0x1c6c12f85d703ee 0x26602d81bf012a 0x64036835d0191 0x1fec04fc075051a) (w 0x175c09087ef0ebe 0x112404a871b04be 0x20e404f885c8153 0x1124054854f0ed2)) (q (w 0x2c2eb825f0132 0x16c38d8121037e 0x4402d8cab012a 0x1fc5d4400b80b6) (w 0x1de4498879b0a36 0x132c04a87590f4a 0x206c103885a8133 0x10ac08b8a50813f))))) (q (q (q (q (w 0x46402080090ec6 0x97c05083c1000a 0x271422880f6800b 0x27c2a58551000a) (w 0x132c04a800d0132 0x2c27a88b10782 0x175c58987c2800b 0x1ec404987bd0013)) (q (w 0x132c00580050f82 0x288c1b08564800b 0x1a1c1f8890b017e 0x1e9c24c894d121a) (w 0x24c43cd88cf0bae 0x132c00580950ef2 0x29444d8842a8133 0x20fc2a882d3147a))) (q (q (w 0x28426582831302 0x31c463409f801a 0x132c496814d01b2 0x26404f85d7069e) (w 0x22c4002800b001a 0x1ef426e81308133 0x1600280990976 0x1fea04cc0950e35)) (q (w 0xa143cc87f515be 0x3a426588670bae 0x27e005800510e6 0xbba01dc4510075) (w 0x19c1f884430032 0xa143cc87f90ff6 0x112401d800d0bae 0x484074825f013e)))) (q (q (q (w 0x2c00288730132 0x11f200cc0051956 0x2b241418ca1003a 0x1600280190bae) (w 0x66141855117ca 0xa0c2a885411051 0x19ec12f803e8077 0x138c25d821d01d2)) (q (w 0x104c035403f925a 0xdec2728369075a 0x6b40eb86c11422 0x71407483f70232) (w 0x19e12f83c10142 0x13d40338bd70019 0xfc28d8019041a 0x2e74005800502b2))) (q (q (w 0xd3c2a2400b800a 0x1774002800b0032 0x2c00280108017 0x2e2de8a1c800b) (w 0x20a2002c5db0009 0x206c5e585dd02a2 0x16c2a887bd10b6 0x5c00680950ee2)) (q (w 0x462ed8283000a 0x2f0a00cc4a10cb9 0x36431684850a42 0x87407483f70026) (w 0x34050892d0a8a 0x2543b8825f002e 0x3046458316807f 0x15c1ca8225034a))))))) (q (q (q (q (q (q (w 0x2044080820b0492 0xe4c50c4067826e 0x88c2a481d10a4e 0x92402b822d072a) (w 0x2543b88017001a 0x19d45ef406b8bae 0x2f7424f86a9089a 0x10940af80891796)) (q (w 0x28409085d700d6 0xfdc0eb84e501d2 0xf04106803f0a36 0x1dc412f8017001a) (w 0x75c1b48697012a 0x13d4090806707ee 0x8341e08017001a 0x146c04a877104be))) (q (q (w 0xbbc4bc406b807e 0x1ac51b81e30bae 0x1ae04a87710242 0x24c3de80090f65) (w 0x28da004c7c10f62 0x135c0bd812100ce 0x97c01f806b0a36 0x1dc400b800d0012)) (q (w 0x8341e08095000a 0x17742ed805b0022 0x402008cac90013 0x1450e8ca1149a) (w 0x177400882830012 0xac400989848013 0x4e00988268023 0x9bc47782890165)))) (q (q (q (w 0x1c3c01884870b72 0xec2a881450202 0x254141883f1302 0x1400b81370242) (w 0x1a411140318012 0x1cac02b82490e1e 0x4fc0a281010a96 0x175c4aa85450026)) (q (w 0x24002805b0062 0x40452682828013 0x2450e8ca11592 0x209a002c5dd000a) (w 0x17e402540018002 0x1445140098bce 0xc400288e28063 0x51a002c00510d6))) (q (q (w 0x8c1b5807306ee 0x28c0698c548047 0x23fc0158baa8063 0x114406a874c8057) (w 0x1d5c1528adf0a9a 0x175c13187550ea2 0x16c00287490bb6 0xfe4ab886a8077)) (q (w 0x1a8c146404b812a 0x21743de885b0596 0xdc457240579036 0x1a24184851c80cf) (w 0x13643be8bd480d3 0x18e03181af08fa 0x2ba423281cf0699 0x16e40c088ef04de))))) (q (q (q (q (w 0x15c03384dd035e 0x12c03182830aa2 0x176c01d805b012a 0x2444c040578bae) (w 0x2544fe803b00ae 0x145b0403b800a 0x19e4d68c8080af 0xa0a035c2410505)) (q (w 0xe9c203407389e6 0x1c14016408981f6 0x23c0ce828d01ba 0x29b426c88e9128e) (w 0x32ac564825f0506 0x1401d85d716d2 0x4b2016c03b143a 0xec5b0409388b2))) (q (q (w 0x27e01d8ca08133 0x1404c402d805a 0xec00e80668133 0x27f404f802d0132) (w 0x1d2200ec005012a 0x5cc32e402d912e 0x1d5c5da802d0e2e 0x1d1c2a6874d0bae)) (q (w 0x1d243a8825f00b6 0xb600e80050e7a 0x114c40785810e0d 0x3a01dcb930e4a) (w 0x62204cc7270e32 0x307c15185910366 0x25c17485c50a72 0x208438383091152)))) (q (q (q (w 0x38c4f4409f84be 0x242c2758099013e 0x18dc32286a90d9a 0xec06b84310d0e) (w 0x97c375895f001a 0x1534141805f1732 0xee5c983c10aa2 0x22a41da845d047d)) (q (w 0x1b140818adb16ca 0x18fc30286810d1a 0x38c32c83f50c8a 0x217440d83090cba) (w 0x20e4139870f0e62 0x175c5c9803b0f7a 0x146c1e0809500b6 0xb40b2816f02d6))) (q (q (w 0x164c0c2403b803a 0x24544af40999052 0xfdc4438551001a 0x175c41789870cba) (w 0x1ca412f80991022 0x59401d87b31052 0xb61e0801d005a 0xee016800512c9)) (q (w 0x3204cc9e70505 0x17c02d895f016e 0x2544c088d70a96 0x5940b5802d0002) (w 0xb42a2801d0076 0x740778057005b 0x20cc5cf402d805a 0x74002826302de)))))) (q (q (q (q (q (w 0xd3c141403b805a 0x38c03484ce80af 0x24b443c872b029a 0x5ac0b285d71726) (w 0x328413184bb00b6 0xb400e80050a96 0x15142ed803b0002 0xd5c410401d8076)) (q (w 0x99c386402d8e2a 0x924141403b90aa 0x27e0d1828280d3 0xa0a054c1dd0505) (w 0x89c14140af8442 0x2de0f282828167 0xa0a05fc1a90505 0x14c141405980b2))) (q (q (w 0x31e10f828280a7 0xa0a02ec05d0505 0x694141405f80be 0x34e12382828193) (w 0xa0a06ac2430505 0x25ec14140d783b6 0x3be26c828281b3 0xa0a07bc9c70505)) (q (w 0x1fc41414101845a 0x45e5b982828207 0xa0a090c8bd0505 0x254c141412d8da2) (w 0x51631d82828263 0xa0a0a3c9670505 0x2e24141415191d6 0x59634e828282b3)))) (q (q (q (w 0xa0a0b5c94f0505 0x1634141416f88fa 0x61612d828282e7 0xa0a0c4c9b50505) (w 0x24e4141418f9616 0x69647f82828347 0xa0a0d4cb8f0505 0x317414141ad97fe)) (q (w 0x7164db82828367 0xa0a0e4cc0d0505 0x143c14141cb89be 0x75630d8282839f) (w 0x22220ebc7830505 0x3e414141d9841a 0x76e1e9828281f3 0xa0a0b8c1710505))) (q (q (w 0x131c14140838106 0x78e284828283bb 0xa0a0f2c56f0505 0x2644141406580ca) (w 0x7c628f828283d3 0xa0a0f9c8b70505 0x2f5414141f995f2 0x8064ab828283fb)) (q (w 0xa0a103c96b0505 0x78414142099646 0x446088828283c3 0xa0a105cc150505) (w 0x8341c14211846a 0x6c60d882828427 0x4210cc5930505 0x6c1414011841a))))) (q (q (q (q (w 0x65e0cb82828037 0xa0a048c0910505 0x18c141402b8056 0x3c6078828280c7) (w 0x32019c0330505 0x14516420d802e 0x8864d18b40843f 0x512025c04b043d)) (q (w 0xac5cf814580d2 0x87c00e8137012a 0xae02580010aae 0xa942a58adf1835) (w 0x1d5c2288b6900b6 0x143a487510eaa 0x176c015801d041a 0x2240df404b8bae))) (q (q (w 0x12c00e8001002e 0x6fe02d893b00b6 0x60424c895d035d 0x28f442e80dd011e) (w 0x154456984651036 0x6fc106801702be 0x7409b85d700c6 0x25401585db0096)) (q (w 0x2540008063026a 0x12c015801d026e 0x5140af40018bae 0x7409b85570057) (w 0x146c2a280010096 0x315426e40018002 0x2b24015406389ae 0x4025801d026e)))) (q (q (q (w 0x27f2000c001143a 0x60008095000a 0x247a002ca750935 0x674496836507ee) (w 0x1774000401d811e 0x40918a2c8003 0x12e07581908057 0x1a8a075c00111a9)) (q (w 0x45aa414582c2 0x23c06e813082bf 0x6fe14d82008323 0x8a015caf50056) (w 0x6441484023913e 0xafc39b896f0a46 0x87e0b680728323 0xaa111c29b007d))) (q (q (w 0x116c44742258ba6 0xefa113c26516ce 0xdac0e680dd0742 0x18fc22286d71392) (w 0x1c2c325808f08e2 0x141455f83bd001a 0xffc42782270606 0x235412f82250056)) (q (w 0x89e51687af0002 0x23cc00381d1167d 0x89c2a6885d0606 0x97c27082250a36) (w 0x446a888711a2 0x64a113ca2d0f5e 0x1534447822d8ad6 0x2bdc00088d50606)))))))) (q (q (q (q (q (q (q (w 0x28b4113805b00c2 0x89400088d50f5e 0x158c4b8406191a2 0x213c24c82278ad6) (w 0x308c098422f8a9a 0xef4325808f0c7e 0x182118c303157e 0x18657a829b0402)) (q (w 0x221c46a814b1459 0x176411180610002 0x15ac56040618056 0x8a100c86d0c96) (w 0x2944047800d07aa 0x104305870f02aa 0x3a435084190b92 0xc0c08a81cd045e))) (q (q (w 0x221c3d78263162a 0x18411288d101d6 0x154461a881a8047 0xac2ec802280c3) (w 0x1c3c15e806e8047 0x6fc011406f8dd2 0x4dc039402395ea 0x52c01f8a2c80e7)) (q (w 0xa6c000888711aa 0x8e01585d90046 0xae3e580850f91 0xfe46389110dad) (w 0xae39f80a10055 0x19dc15e80970005 0x292a001c02d0e2a 0x5140db8737055e)))) (q (q (q (w 0x20bc41083f70006 0xe12f80010fb6 0x1c044c584530ce5 0x1f0a016c721028a) (w 0x25c1de40038006 0x24645174085857a 0x3fc3d440eb8676 0x114408740ff8002)) (q (w 0x864087c7550e92 0x4561d088a7001a 0x5143c6898b0169 0x1f24228800f0f0a) (w 0xa6c3ae87d90f96 0x207a05ac05f0782 0x2c4103410d821a 0x6de14d8155828a))) (q (q (w 0x8b2086c10d1021 0x28f439a8a0f0602 0x2a3439a409b8136 0xfdc04d8a490256) (w 0x5d204dc00d021a 0x26c416872913ca 0x43c05a81b70137 0x45427a851b001a)) (q (w 0xa6c011803701fe 0x2d601188b10002 0x4011803716c1 0x4560b18b9e81ff) (w 0xa42095cc711439 0xf0c3fa417581c6 0x2e7c0d9812b1102 0x287408a853d057e))))) (q (q (q (q (w 0x2d407f806b16aa 0x22408740ff8002 0x8c01b829b001a 0x45408741b78002) (w 0x401b80b5001a 0x2922087c29b0046 0x287429e8451151a 0x6dc08683f7021e)) (q (w 0x405a800d16aa 0xdc49f40b581fe 0x3fe01188b10002 0x2952086c16703b5) (w 0xa34439853d0596 0x1ac2ea8cab021a 0x2d401188b101fe 0x8844c78aba81ff))) (q (q (w 0x16c3a385d50eae 0x1cfc49f8755001a 0x401180370e7a 0x1a8a087c0ff016a) (w 0x175405a411582ce 0x59c0c387c282cf 0x32ac08a871f00b6 0x1ea43e0810f016a)) (q (w 0x5b438141678002 0x3740478097025e 0x184c39182910a46 0x17540c84097857e) (w 0x4be11885550462 0x153c46581750e61 0x4bc29e8873012e 0x644314097821a)))) (q (q (q (w 0xfdc0a285d50e3a 0x26a415f881f0a7a 0x97c0bb8089012e 0x2d4000810f02ce) (w 0x25e14d80ff001a 0x8a417488f10671 0x2d6059862f03a2 0xdc04b81e70e91)) (q (w 0xe1a07fc0010046 0x88418182f50d4e 0x1d1c2ea87550eae 0x1d5446e820d00b6) (w 0x3fc49f873f0536 0x401180370e7a 0x62c50e40ff812e 0x3fc0488001021f))) (q (q (w 0x32aa097c097026e 0x25c09b80ff0122 0x87c0a7820482cf 0x5d609b8091051a) (w 0x7dc52a8a770519 0x5d443983f70baa 0x4bc0b3817703b6 0x4dc00080ff0122)) (q (w 0x245a048c097041a 0x1dc04840978866 0x45f5809081ff 0x2efc2ce8ac8825f) (w 0x2440008023006e 0x31340ce850682cf 0x1ae4472843500c6 0x193c3188929131a)))))) (q (q (q (q (q (w 0x85406141758c96 0xbf4562861706d2 0xfdc0ba8259067e 0xafc12f84f50a36) (w 0x30c044881a8187 0x20a40b3800d147a 0x2efc2a887691072 0x401180370122)) (q (w 0x2443bd812f01fe 0x30e4588ac88113 0x175442e809706e5 0xafc2a880c3001a) (w 0x401180910536 0x4bc04480ff04be 0x5da044c0910ef6 0x62c09a40978002))) (q (q (w 0xdc0488bbf0187 0x4be04480010046 0x18e42fa820f11cd 0x10320b3c3030ca6) (w 0x15e42bb881b09ae 0x217440581670d56 0x97c2a88ac90baa 0x24415f812f01fe)) (q (w 0x1dec04b8089041a 0x1aac01840898122 0xc61de8167013a 0x246051819f0545) (w 0x9540b581690161 0x3040d589ad00ce 0x13740d480650192 0x22c4095889480cb)))) (q (q (q (w 0x29c3c6808f09ba 0xdc5d781af087e 0x2241aa829b0002 0x194458853d0046) (w 0x401b8baf0baa 0xde044829b0046 0x19626e81d906a9 0xd7c0ca85190425)) (q (w 0x6bc2dc840504de 0x19426e8ac9081a 0x8c044803700cf 0x13740b740378536) (w 0x8c044829b00ce 0x8ac19e4037806e 0x12a033c64b0d8a 0x24417482eb03a6))) (q (q (w 0x2cd2025c6310c7e 0x137435981af11de 0x2462e980368113 0x291204bc3b9173d) (w 0x28e048809d8a92 0x244051839d0cf9 0x2c602d8ac88147 0x3fe04885490422)) (q (w 0x250c12f83030d75 0x123c06e8a551956 0x12241dd8ad507e2 0x8c0008211055a) (w 0xe7405184d70122 0xcf2051c0b101fe 0xf942b5865f0d86 0x5fc007844f0896))))) (q (q (q (q (w 0x62c08340b18932 0x11fc34186530162 0x1f0c3d8849907ee 0x1ed43d487bd0f66) (w 0x13d428d80010eb6 0x1f6a058c0910046 0x5ec410402b8056 0x15ac06540ff8eae)) (q (w 0xaec355857b07f2 0x1d8c3fe80eb0176 0x3440d88130e8e 0x32e181825f0536) (w 0x18c3a8856b03bd 0x13d428d80cb007e 0xc0c26b825f001a 0x3428d802b01fe))) (q (q (w 0x8fa031c4d704be 0x113c22583c107ca 0x2442a481d6820f 0x1c074822c8257) (w 0x250c49f828504f6 0x44398a1d14aa 0x1e0488c990a36 0x23c053891b0409)) (q (w 0x5440b5819d0452 0x29e522864901de 0x6410281e90519 0x341fb812f810a) (w 0x250c439825f014e 0x464c800714aa 0x4ac04885490146 0x52c0c5893e814f)))) (q (q (q (w 0x4ac0538a1d1286 0x229c01140a78002 0x32c05e84108257 0x206c40988210ec6) (w 0x47c37a40cb801a 0xfc3b7884510ba 0x5cc06082770196 0x4ac00680630056)) (q (w 0x13d428d80011372 0xf0401b85ad0046 0x4045ca825f0732 0x18e04880a3014e) (w 0x29c03183990131 0x29c00081010172 0xcec0ce8b4680c7 0x14c10282bd016a))) (q (q (w 0x29541818b9f0366 0x295204cc25f125e 0x2d5443983f7025e 0x1c12f8099001a) (w 0x24401180011932 0x2660008942800f 0x26450e814b127d 0x18c0038099821e)) (q (w 0x1d42031c0a30002 0x1f5442e881b186a 0x24400080770aa2 0xaec0258066814f) (w 0x112c018844f056e 0x1264181825f001e 0xc42ce800c8063 0x20e43ea885d1036))))))) (q (q (q (q (q (q (w 0x29c03b85510ed2 0x13d428d8001026a 0xc61e080910046 0x4025c55100a9) (w 0xc600080310186 0x28c03180559592 0x28e458802280c7 0xac1fb80190059)) (q (w 0x97c24c80a3001a 0x1ea43e587db0f92 0x16c048829b0002 0x3c08380b08057) (w 0x1ec424c88b1001a 0x1ed43de87b30f86 0x8c27a851b0eb6 0xb602d83c10122))) (q (q (w 0x185c2cf844f0689 0xda407481190142 0x208407f875707ee 0x32a053c25f108a) (w 0x97c01f80eb056e 0x2262058c303001a 0x13d405380b100e2 0x146c015800d00c6)) (q (w 0x16c05183c1005a 0x1d22038c0230122 0x146c038882f0162 0x16c048802309ea) (w 0x1c6051802d0056 0x37431881ff0261 0x67456081930c96 0x68c05983030452)))) (q (q (q (w 0x34038805f0006 0xac016825f0146 0x18c04880a900b6 0xae0008bea8007) (w 0xe001805b0061 0x16241de84fd0c55 0x1b42d0808f025a 0x135c3ff85430a62)) (q (w 0x11c404683a70422 0x1ac49f8505040a 0x2d54181825f0152 0xc64c8a731592) (w 0x8c01b809100c6 0x344577402d8002 0x2ec05e86770d9e 0x2842a787ef0ebe))) (q (q (w 0x97c18180eb056e 0x1fd403d802e80d7 0xaec03587691072 0x97c28d80eb056e) (w 0x25c49f402f8606 0x2140f68205005e 0x2874539802d001a 0xc27a8c9916aa)) (q (w 0x4011809100c6 0x1a016c0031592 0xe001802d00aa 0x24fa003c05b02bd) (w 0x2874564814b00e6 0x1e02d8003000e 0x50a016c15b12a1 0x262003c0070062))))) (q (q (q (q (w 0x176400380030002 0x8c02b8003806e 0x15a003c7bd0aa2 0xae01180030056) (w 0x15c0158061150d 0xdc2e9805b000e 0x8c001851b1836 0xc26e808c800f)) (q (w 0x52443d402b8046 0xac005887314aa 0xdc2e9800116aa 0x306c0038cab038e) (w 0x2b2401180030a36 0x5843984007800e 0x2c3c12b80190112 0x16e41f88181080a))) (q (q (w 0x217440d806f035e 0x4d403b8beb0aa2 0x402d805700ca 0x8c01b84dd0ba6) (w 0x1e00380030536 0xdc26e85d302dd 0x2e56480030046 0x1e01b85d9000e)) (q (w 0x10140cc83610139 0x16c0d785b904de 0x5c00584dd0ba6 0xdc14d80230006) (w 0x17640914003800e 0x2e00188a2800f 0x6600180010225 0x12ec02d81550135)))) (q (q (q (w 0x19ec000801512ca 0x2c0018ca109c6 0x5600c85d50536 0x1bdc1c780e3058d) (w 0xc25d80010e56 0x562e980148047 0xae000817d12c9 0x82402d801d15c9)) (q (w 0xac02f81a50266 0x83465084bb04be 0x560018015026e 0x24b200ec001000d) (w 0x3401f802b80b6 0x328400589650982 0x12ec12f8015029a 0xbe00080030226))) (q (q (w 0x1cac018c4a7044d 0x152c413870d028a 0xde6508231057a 0x51449683f70045) (w 0xdc414870f00b6 0x8c4260800d057a 0x54650814d005e 0x2c25d80010226)) (q (w 0x8c408585d90006 0x53425d8113005e 0xc14d80011942 0x5140f74023802a) (w 0x152c41484c518ca 0xbe0898ca10026 0x4017800712c9 0x37433c8208800f)))))) (q (q (q (q (q (w 0x1c02f81a50266 0x12ec089830304be 0x8c09b8ca1029a 0x29740018001002a) (w 0x273c10440158006 0xc25d4023811e 0xafc0dd8826806f 0x64650821d0a96)) (q (w 0x262201fc00b0006 0x340aa86f71186 0xa6c650805b03f2 0x216c41487d50006) (w 0x297400081230ea2 0xfe0058003007e 0xc01f854b0025 0x1d4452e81da8027))) (q (q (w 0x4dc00987d5098a 0x40918003007e 0x10ba01fc5d30027 0x166c25884750802) (w 0xc0a6405581e2 0x10c0044061807e 0x15443686ed15c2 0x2c0c06f864b01ca)) (q (w 0x32841818001157e 0x34050803f036a 0x2c030854b0982 0x5401b80130032) (w 0x95c03a40098006 0x166c200828d0b0a 0x1560ad847900aa 0x1a6c436868514a1)))) (q (q (q (w 0x23dc4b8864b0086 0x1543c086ed1582 0x112c00482bb06a2 0x32841818001089e) (w 0x340508835036a 0x2c030854b0982 0x5401b80130032 0x50455f40438006)) (q (w 0x33c37140638606 0x1e0437688f708ae 0x15641a830300aa 0x15402182b70011) (w 0x2840da8ca10002 0x1842a584c1001a 0xdc00980190016 0x46a004c003002a))) (q (q (w 0xc14d80010402 0xaf403140138a96 0x4c004861d0e1a 0x152c260800d0142) (w 0xdc00c800b00c2 0x55439540098006 0x13040048c1b0062 0xdc00a829b0a96)) (q (w 0x3284030800b0032 0x16c65040098006 0x231c24c86088027 0x34009892d05a6) (w 0x184181800b1162 0x21446508019006e 0x36a009c0030012 0xadc15d81f50c0e))))) (q (q (q (q (w 0x14743268abf1582 0x1cc463b80e303e6 0x5641c87690606 0x24b400a814500dd) (w 0x17c0fc800d00b6 0x2442880130ea2 0xfc01b80611942 0x151400580190006)) (q (w 0xbc0018a5d0006 0x1754004c0030002 0x2e5c01181a48027 0x16da00ac05f02da) (w 0x142c386803b000a 0xbb40154005801a 0x4543958015000a 0x24a448586c70d72))) (q (q (w 0x193432786310c7e 0x17c55d895f0c96 0x2594650814d043a 0x4091800b0216) (w 0x6400480370536 0x242ec80030026 0x1cba002c00314ba 0x12005c6ed02a6)) (q (w 0x2a003c003000e 0x32842a581150382 0x1409b80090006 0x1c42004c019000e) (w 0x2e09b86ef03b6 0x2400581c11941 0x1409b80030032 0xe0018a5d000e)))) (q (q (q (w 0x13c3bc40058ee6 0x24cc001814309c6 0x226415a81e4800f 0x1d5439f87490376) (w 0x24cc003873b0ea2 0x1e00180010246 0x303c0a34009800a 0x1c02f80090017)) (q (w 0x56c34940079266 0x1e2e980068013 0x26ba009c1431145 0x2b02004c7790012) (w 0x1e9c24c856b023a 0x1cec004879b000e 0x1e4c3c887a10f3a 0x2a003c0030002))) (q (q (w 0x1e009800700ba 0x1c02f800b000a 0x15c3bc40078026 0x2c0018013000e) (w 0x2ca003c05d0026 0x13b2004c05f181e 0x5c09b88df0066 0x2e00080030ee2)) (q (w 0x2c02c82090349 0x4dc3b88013017e 0x74003c003000e 0x2592005c00313fa) (w 0x17640a180010246 0x2c05f8009000e 0x262a880078026 0x2e00081230ea2))))))))) (q (q (q (q (q (q (q (w 0x4e00180090f41 0x1ce200ac077000d 0x2a009c0130002 0x3b450d400b9066) (w 0x2c52e8006802f 0x206a00cc5d30017 0x24414885d132a 0x4c02d8019000e)) (q (w 0x17640038bbf002a 0x1c52e88330016 0x40918b60800f 0x2e2e98009800e) (w 0x4e00380030e35 0x63200ac00702bd 0x6c04781270082 0xc0c504864b10da))) (q (q (w 0x1c3d78cab127e 0x3d41d381b08033 0x20e403c8bfb1396 0x60c43980190ed2) (w 0x32ac49f8a1d0f5e 0x4c0cb801514aa 0x2c00380010012 0x1c00184168013)) (q (w 0x60c09488728027 0x2954655893f0f5e 0x2400985df002a 0x2b2400380010016) (w 0x260038ca1000e 0x2e00380030f0d 0x4e05580fb02d5 0xdd200ac0a50395)))) (q (q (q (w 0x2ac3e780bf0026 0x1c3d74013800e 0x21c07784e28033 0x2c0098019017e) (w 0x1c50e8009000e 0x142009c0071592 0x2ac00c801b80b2 0x2a00ec0090016)) (q (w 0x1c0098933008a 0x13fc500803c8047 0x15fc2be81fb03e2 0x35c61081c904d2) (w 0x2e0c02c812d028e 0x8c00c80bf0036 0x24003801d0016 0x28740038ac90026))) (q (q (w 0x1c49f4009800e 0x3282005c0010246 0x2c00280bf01de 0x242ec8019000e) (w 0x572002c0071592 0x4dc00a818501da 0x2c00380011592 0x2600180050ee2)) (q (w 0x5c405f80530411 0x2c00380091592 0x2600187710032 0x1c000854f1919) (w 0x6a009c009000a 0x9c08689f5014a 0x6400480131592 0x143b880070016))))) (q (q (q (q (w 0x53c38740098006 0x58c02687310bee 0x93c631400b826e 0x243ea87510016) (w 0x1dc409b80010246 0xf9a004c003000a 0x1c004804703de 0x242ec8001000a)) (q (w 0x93c0b1815c800f 0x5c54f400b826e 0x1dc4000800b1666 0x2400385d90006) (w 0x4fc0e74001800a 0x2001c001163e 0x9ac00040058206 0x261888000800f))) (q (q (w 0x2005c3190001 0x3f4000401383d6 0x5e0798000802b 0x200cc3150001) (w 0xbdc000401b85e6 0x8e18f8000803b 0x2015c2f90001 0x364000402f816e)) (q (w 0xce55480008063 0x201bc1210001 0x66c00040218042 0xf61b180008077) (w 0x201fcbfd0001 0x56400040438752 0x11e4298000808b 0x2026c1890001)))) (q (q (q (w 0xe5c000404f831e 0x14e21e800080a3 0x202ac1ad0001 0x19a400040398072) (w 0x7e00f800080af 0x202cc26d0001 0x714000405f863a 0xd601a800080c3)) (q (w 0x2031c2a70001 0x15a40004065839e 0x1b607c800080d7 0x2037c5bb0001) (w 0x2bfc00040718106 0x1d60ee800080e7 0x203bc1e30001 0x78400040798116))) (q (q (w 0x1ee07b80c08003 0xd2010c0730042 0x1cfa039c2dd013e 0x184419e879314a2) (w 0x5c43440838ca6 0x30416a8034810b 0x21e03980d7018e 0xea02bc2bf00ad)) (q (w 0xaa01dc0d301aa 0x8f4484402b805e 0x1e4c3d3879b0db6 0x80c01880008113) (w 0xc6002802f003a 0x30406481d50001 0x1401580070062 0x10a003c933005e)))))) (q (q (q (q (q (w 0x12844c9402b8416 0x1d1c3ab89a30e2e 0x422018c73f14b2 0x6e451e4043857e) (w 0x294430681130102 0x19ec2ea800d0ef2 0x2564531408189c6 0x2944305814d125a)) (q (w 0xa344b287790117 0x17740018544811b 0x9403d4003851a 0xbc00380630016) (w 0x24cc1b881fc8017 0x7543be83d880c7 0xfe026806b007e 0x177a005c02f0016))) (q (q (w 0x27ac512404d8056 0x2cc057815b0406 0x1f6c53187c880f7 0x22430585a312b2) (w 0xf5c020815b024a 0xc431a807b0efa 0x18c006804d0056 0xbec00584e9051a)) (q (w 0x1dc00a8017007e 0xbc00380dd1266 0x13600a80068017 0x15a01cc0250071) (w 0x1c6c29e89431376 0x95c01b819d00af 0x175c02f801b00d6 0xbc0058039135a)))) (q (q (q (w 0x245fa405f800e 0x9644a14009803e 0x494436864b0ee2 0x18e059804100ea) (w 0x1d4c223846d0159 0x19242a483610812 0x18c3be81170406 0x2401880dd0bbe)) (q (w 0x5c00589ad0072 0x13417d8007005e 0x10c4a1408980be 0x3402080750e36) (w 0x1a0c2a787e88087 0x10c03082290106 0x3431a8063033a 0xbec00480310112))) (q (q (w 0x5c02689ad01ba 0x1c017800b0072 0x1a4384403180be 0x95c01b819d00ae) (w 0xc402a801b00d6 0x2592005c00b005e 0x2c03b85d70102 0x24cc00380dd005e)) (q (w 0x19ec0068017011a 0x138c00380dd1266 0x2c650804d0016 0x6e45a80068017) (w 0x4ec03d877d02f1 0xfc0b7802b09da 0xae49980171476 0xbc01580170005))))) (q (q (q (q (w 0xb2001c0070016 0x13b409c813b020a 0xbc0038003002e 0x177404240038016) (w 0x114004834d00d2 0x175c105801f02de 0x250a004c1371266 0x4ec032828d027a)) (q (w 0xbc0038009002e 0xc65080030016 0xc00d80008007 0x59445089ca8007) (w 0x4dc47b893e800f 0x17342ef8b3909aa 0x23c5f78029194e 0x80c5fa8a43037a))) (q (q (w 0x104013801d05f6 0x2bc01d89eb0452 0x329403881d5012a 0x2fc00384e3006e) (w 0xdc01289330006 0xc00380bf09c6 0x13c402c40099266 0xc003800909ba)) (q (w 0x38404540039266 0x25943bc892d0e56 0x266018004800f 0x32005c0170009) (w 0x5400588b1000e 0x24cc00185d30012 0x1b1c0ab4007800a 0xcf4325864d1216)))) (q (q (q (w 0x1cb418787f50ad6 0x2d844398a55143a 0xa344c380dd16aa 0x32842e985db0bb2) (w 0x140038015002e 0x198a003c02f0006 0xc00385db002e 0x1740004005800a)) (q (w 0x22d4002802f0042 0x2742000c0050002 0x254028804f007a 0x138c03788f4800b) (w 0x174c03980af000a 0xb540888087008e 0x24cc00180bf006a 0xb5408880250002))) (q (q (w 0x405f8003006a 0x2532000c06d1266 0x182c36384990126 0x2001c86d0d0e) (w 0x2b240004005977e 0x262a88388800f 0x2005c5d702ed 0x142e980070012)) (q (w 0x2a1c00040098016 0x112c1d5847e8017 0x27341bd83e70932 0x16c40d83f715f6) (w 0x182c30689591246 0x22c400680a115c2 0x154441c87d50712 0x2c1e080010a36))))))) (q (q (q (q (w 0x19a00ac00114ba 0x684186843b1252 0xadc227844b0bd2 0x1264357800f0576) (w 0x17842f288290cc2 0x402480e70bb2 0xfdc05087691072 0x291c41440179036)) (q (w 0x5c2cf84930932 0x28402d881b07ee 0x1c3c4af80c5001a 0x27ec4d083891176) (w 0x154410d82170faa 0xf0427a80010a36 0x1c00a80410016 0x452e89330012))) (q (q (w 0x206c0018be4802b 0x22c40068ae100b6 0x154441c885b1016 0x2c000851b0bb6) (w 0x1fa001c00114ba 0x20a44af800d147a 0x216c02d881b0bba 0x146c2ed85510ed2)) (q (w 0x10400583c10002 0x2400380150006 0x140008a5d1266 0x69c01a40038ee2) (w 0x22c4003400985ba 0x2f8c02980328017 0x126440483f70d2a 0x1764414805b1036)))) (q (q (q (w 0x1e2006c5d310ba 0x10401a83a51802 0x3c374800d05be 0x20a402d881b0932) (w 0x217400585d91012 0x1c1e08a5d0ed2 0x42a885570ab6 0x2bd400180090ba6)) (q (w 0x2c57a40098002 0x8c019400b8002 0x28f42ef800f1186 0x20243b480951052) (w 0x1b144d2400d9036 0x15d4398898d0066 0x14b426b89130a62 0x4c03c885d1016))) (q (q (w 0xfdc00685d5074a 0x2c404805b1036 0x25452e87d510b6 0x2400180070782) (w 0x42a885570ab6 0x12c0004003800a 0xcc00840058006 0x400280cd0032)) (q (w 0x1f41c840058006 0xc000855114ba 0xe00285dd000e 0x29740018833000d) (w 0x452e81c30002 0x933000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h40 h55 h59 h61 h67 h69 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571763 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4116,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1109 82),Z2096,Z3439⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z694,Z1503,Z2636,Z3925⟩,⟨Z821,(R u40 (R u34 Z1810 34) 40),(R (R Z2959 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4132,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3505⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),Z2339,Z3823⟩,⟨Z724,Z1538,(R u55 Z2712 55),Z3946⟩,⟨Z940,Z1892,Z2998,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1210,(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z595,Z1403,Z2374,Z3866⟩,⟨Z782,(R u128 Z1645 128),Z2788,Z3967⟩,⟨(R u82 Z999 82),Z1958,(R (R Z3198 u61 61) u64 64),Z4063⟩⟩,⟨⟨⟨Z353,Z4166,Z353,Z353⟩,Z1251,Z2245,Z3644⟩,⟨Z622,Z1432,(R (R Z2538 u81 81) u97 97),Z3906⟩,⟨Z804,(R u98 Z1739 98),(R u55 Z2860 55),Z3995⟩,⟨Z1058,(R u40 Z2020 40),Z3317,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4120 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R (R Z2115 u73 73) u97 97),Z3460⟩,⟨Z498,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3759⟩,⟨Z705,Z1510,(R (R Z2645 u119 119) u123 123),Z3931⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2965,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4137 u120 120),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1182,(R u98 Z2160 98),Z3525⟩,⟨Z548,Z1375,Z2356,Z3840⟩,⟨Z751,Z1545,(R (R Z2748 u119 119) u125 125),Z3952⟩,⟨Z961,Z1905,Z3016,Z4050⟩⟩,⟨⟨⟨Z317,Z4153,Z317,Z317⟩,Z1216,Z2223,Z3613⟩,⟨Z605,Z1412,Z2380,Z3875⟩,⟨Z786,(R u128 Z1650 128),(R Z2805 u120 120),Z3972⟩,⟨(R u82 Z1009 82),(R u55 (R u40 Z1968 40) 55),(R u128 Z3214 128),Z4069⟩⟩,⟨⟨Z400,Z1265,Z2254,Z3670⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z808,Z1769,(R u55 Z2866 55),(R Z4009 u120 120)⟩,⟨(R u69 Z1065 69),(R u40 Z2028 40),Z3323,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u55 Z1133 55),(R u34 Z2125 34),Z3467⟩,⟨Z513,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨Z715,Z1527,Z2665,Z3937⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2972,Z4034⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4141,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1191,Z2170,Z3572⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1392 u95 95) u123 123),Z2362,Z3849⟩,⟨(R (R Z774 u95 95) u111 111),Z1551,Z2753,(R Z3957 u120 120)⟩,⟨Z970,(R u40 (R u34 Z1917 34) 40),(R (R Z3092 u59 59) u64 64),Z4055⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4158 u120 120),(R u69 Z330 69),(R u69 Z330 69)⟩,(R Z1232 u120 120),Z2229,Z3618⟩,⟨Z612,Z1421,(R u128 Z2473 128),Z3881⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2815 55) 63),(R Z3977 u120 120)⟩,⟨Z1023,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3228 u125 125),Z4073⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1285 u73 73) u81 81),Z2259,Z3718⟩,⟨Z648,Z1479,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z812,Z1789,Z2921,Z4017⟩,⟨(R u18 Z1081 18),Z2064,Z3333,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4128,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u55 Z1145 55),(R u34 Z2135 34),Z3495⟩,⟨Z524,Z1337,Z2332,Z3774⟩,⟨Z720,Z1533,(R Z2699 u120 120),Z3941⟩,⟨(R u82 Z910 82),Z1881,Z2991,Z4039⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4145 u120 120),(R u69 Z281 69),(R u69 Z281 69)⟩,Z1199,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨Z588,Z1398,Z2368,Z3860⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),Z2768,Z3963⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),(R u128 Z3108 128),Z4059⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4162 u120 120),(R u69 Z340 69),(R u69 Z340 69)⟩,Z1236,Z2235,Z3635⟩,⟨Z616,Z1426,Z2511,Z3900⟩,⟨Z794,(R u34 Z1720 34),(R u63 (R u55 Z2823 55) 63),Z3983⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z4077⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1290 18),Z2269,Z3732⟩,⟨(R u69 Z658 69),(R (R Z1499 u95 95) u125 125),(R u55 Z2606 55),Z3919⟩,⟨Z817,(R u40 (R u34 Z1800 34) 40),(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R u18 Z1094 18),Z2080,Z3385,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z2102,Z3452⟩,⟨Z459,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z695,Z1504,(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z827,(R u40 (R u34 Z1811 34) 40),(R (R Z2960 u123 123) u125 125),Z4027⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4134,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3506⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),Z2341,Z3833⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2736,Z3949⟩,⟨Z948,(R u69 Z1893 69),Z3001,Z4047⟩⟩,⟨⟨⟨Z305,Z4150,Z305,Z305⟩,Z1211,(R (R Z2219 u111 111) u123 123),Z3593⟩,⟨Z596,Z1404,Z2375,Z3868⟩,⟨Z783,Z1646,Z2789,Z3969⟩,⟨(R u82 Z1000 82),(R u55 (R u40 Z1961 40) 55),(R (R Z3199 u61 61) u64 64),Z4064⟩⟩,⟨⟨⟨Z382,Z4167,Z382,Z382⟩,Z1256,Z2250,Z3649⟩,⟨Z628,Z1437,(R (R Z2539 u81 81) u97 97),Z3907⟩,⟨Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 (R u40 Z2862 40) 55),Z3997⟩,⟨(R u69 Z1059 69),(R u40 Z2021 40),Z3318,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4121,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,(R (R Z2116 u73 73) u97 97),Z3462⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1323 82),(R Z2324 u111 111),Z3760⟩,⟨Z707,Z1513,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2966,Z4031⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4138,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1184,(R u98 Z2161 98),Z3546⟩,⟨Z557,Z1381,Z2357,Z3841⟩,⟨Z752,Z1546,(R Z2749 u119 119),Z3954⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 (R u34 Z1906 34) 40),Z3017,Z4051⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4154 u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1222,Z2224,Z3614⟩,⟨Z606,Z1413,Z2435,Z3876⟩,⟨Z787,(R u128 Z1651 128),(R u63 (R u55 Z2808 55) 63),Z3974⟩,⟨(R u82 Z1011 82),(R u55 Z1970 55),(R u128 Z3217 128),Z4070⟩⟩,⟨⟨(R Z401 u104 104),Z1268,Z2255,Z3691⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z809,Z1777,(R u55 (R u40 Z2869 40) 55),Z4011⟩,⟨(R u69 Z1069 69),(R u40 Z2029 40),Z3325,Z4104⟩⟩⟩,⟨⟨⟨⟨Z184,Z4125,Z184,Z184⟩,Z1135,(R u34 Z2128 34),Z3488⟩,⟨Z518,(R u82 Z1331 82),Z2329,Z3765⟩,⟨Z716,Z1528,Z2681,Z3938⟩,⟨(R u82 Z906 82),Z1852,Z2978,Z4035⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4142,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1192,Z2174,Z3574⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1393 u95 95) u123 123),Z2364,Z3854⟩,⟨(R (R Z775 u95 95) u111 111),Z1552,Z2755,Z3958⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1918 34) 40),(R (R Z3093 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨Z334,Z4159,Z334,Z334⟩,(R Z1233 u120 120),Z2230,Z3619⟩,⟨Z613,Z1423,(R u128 Z2477 128),Z3895⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2817 55) 63),Z3978⟩,⟨Z1025,(R (R Z2006 u104 104) u111 111),(R u128 (R u127 Z3291 127) 128),Z4074⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1286 u73 73) u81 81),Z2262,Z3719⟩,⟨(R u69 Z652 69),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z814,(R (R Z1794 u67 67) u97 97),Z2922,Z4018⟩,⟨(R u18 Z1083 18),Z2067,Z3337,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4129 u120 120),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u55 Z1148 55),(R u34 Z2137 34),Z3496⟩,⟨Z525,Z1341,Z2333,Z3813⟩,⟨Z721,Z1534,Z2700,Z3943⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1882 69),Z2994,Z4040⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4146 u120 120),(R u69 Z282 69),(R u69 Z282 69)⟩,Z1200,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨Z590,Z1399,Z2369,Z3861⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2773,Z3964⟩,⟨Z995,(R u98 Z1948 98),(R u128 Z3115 128),Z4060⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4163 u120 120),(R u69 Z341 69),(R u69 Z341 69)⟩,Z1239,Z2240,Z3637⟩,⟨Z617,Z1427,Z2513,Z3901⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2824 55) 63),Z3985⟩,⟨(R u69 Z1052 69),(R u40 Z2013 40),(R u128 (R u127 Z3297 127) 128),Z4078⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1297 18),Z2276,Z3733⟩,⟨(R u69 Z659 69),Z1500,Z2623,Z3922⟩,⟨Z818,(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨(R u82 Z1103 82),Z2089,Z3412,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),(R (R Z2112 u73 73) u97 97),Z3456⟩,⟨(R Z484 u2 2),(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z702,Z1507,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z829,(R u40 (R u34 Z1812 34) 40),(R (R Z2961 u123 123) u125 125),Z4028⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4135,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3509⟩,⟨Z544,Z1369,Z2343,Z3835⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,Z2745,Z3950⟩,⟨Z950,(R u69 Z1894 69),Z3012,Z4048⟩⟩,⟨⟨⟨Z308,Z4151,Z308,Z308⟩,Z1213,(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨Z599,Z1406,Z2376,Z3873⟩,⟨Z784,(R u128 Z1648 128),(R Z2800 u120 120),Z3970⟩,⟨(R u82 Z1007 82),(R u55 (R u40 Z1964 40) 55),(R (R Z3200 u61 61) u64 64),Z4067⟩⟩,⟨⟨Z385,Z1260,Z2252,Z3651⟩,⟨Z630,Z1439,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨Z806,Z1746,(R u55 Z2863 55),Z4005⟩,⟨(R u69 Z1063 69),(R u40 Z2025 40),Z3319,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2117,Z3463⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z711,Z1515,Z2647,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2968,Z4032⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4139,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1187,(R u98 Z2163 98),Z3559⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),Z2358,Z3847⟩,⟨(R Z772 u111 111),Z1549,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1910 34),Z3071,Z4053⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4155,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1225,Z2226,Z3615⟩,⟨Z607,Z1415,(R u40 Z2446 40),Z3878⟩,⟨Z788,(R Z1653 u95 95),(R u63 (R u55 Z2811 55) 63),Z3975⟩,⟨(R u82 Z1012 82),(R u55 Z1974 55),(R u128 Z3218 128),Z4071⟩⟩,⟨⟨(R Z402 u104 104),Z1274,Z2256,Z3703⟩,⟨(R u69 Z646 69),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z810,Z1778,Z2872,Z4013⟩,⟨Z1076,(R u40 Z2031 40),Z3327,Z4105⟩⟩⟩,⟨⟨⟨⟨Z185,Z4126,Z185,Z185⟩,(R u55 Z1136 55),(R u34 Z2131 34),Z3489⟩,⟨Z519,(R u82 Z1332 82),Z2330,Z3771⟩,⟨Z718,Z1529,Z2682,Z3939⟩,⟨(R u82 Z907 82),(R Z1875 u5 5),Z2989,Z4036⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4143,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1196,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z565,Z1394,Z2365,Z3858⟩,⟨(R (R Z776 u95 95) u111 111),Z1606,Z2762,Z3959⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64),Z4057⟩⟩,⟨⟨⟨Z335,Z4160,Z335,Z335⟩,(R Z1234 u120 120),Z2231,Z3620⟩,⟨Z614,Z1424,(R (R Z2483 u104 104) u111 111),Z3896⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2820 55) 63),Z3979⟩,⟨Z1038,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),(R Z4075 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1287 u73 73) u81 81),Z2265,Z3722⟩,⟨(R u69 Z653 69),(R (R Z1496 u95 95) u125 125),Z2594,Z3917⟩,⟨Z815,(R (R Z1795 u67 67) u97 97),(R (R Z2933 u59 59) u61 61),Z4019⟩,⟨(R u18 Z1088 18),Z2070,Z3339,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4130,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1161,(R u98 Z2145 98),Z3498⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),Z2335,Z3816⟩,⟨Z722,Z1535,(R u55 Z2703 55),Z3944⟩,⟨Z917,Z1886,Z2995,Z4041⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1202,Z2205,Z3585⟩,⟨Z593,Z1400,Z2370,Z3863⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2776,Z3965⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R Z3121 u123 123),(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4164 u120 120),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1242,Z2241,Z3639⟩,⟨Z618,Z1429,Z2525,Z3902⟩,⟨Z796,(R u98 Z1735 98),(R u63 (R u55 Z2826 55) 63),Z3987⟩,⟨Z1053,(R u40 Z2016 40),(R u128 (R u127 Z3300 127) 128),Z4079⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1299 18),Z2283,Z3735⟩,⟨(R u69 Z664 69),Z1501,Z2624,Z3923⟩,⟨Z819,(R u34 Z1802 34),Z2947,Z4024⟩,⟨(R u82 Z1107 82),Z2091,Z3432,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),(R (R Z2114 u73 73) u97 97),Z3458⟩,⟨Z497,(R u82 Z1319 82),Z2307,Z3758⟩,⟨Z703,Z1509,(R Z2643 u119 119),Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4029⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4136,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3521⟩,⟨Z545,Z1370,Z2345,Z3837⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z952,(R u69 Z1898 69),Z3015,Z4049⟩⟩,⟨⟨⟨Z309,Z4152,Z309,Z309⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z600,Z1407,Z2377,Z3874⟩,⟨Z785,Z1649,(R Z2801 u120 120),Z3971⟩,⟨(R u82 Z1008 82),(R u40 Z1965 40),(R (R Z3201 u61 61) u64 64),Z4068⟩⟩,⟨⟨Z391,Z1262,Z2253,Z3661⟩,⟨Z631,Z1447,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z807,Z1763,(R u55 (R u40 Z2865 40) 55),Z4007⟩,⟨Z1064,(R u40 Z2026 40),Z3321,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R u34 Z2122 34),Z3465⟩,⟨Z512,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨Z714,Z1516,Z2664,(R Z3936 u120 120)⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z2971,Z4033⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4140,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1190,Z2166,Z3560⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1390 u95 95) u123 123),Z2359,Z3848⟩,⟨(R (R Z773 u95 95) u111 111),Z1550,(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 (R u34 Z1916 34) 40),Z3087,Z4054⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4157,(R u69 Z329 69),(R u69 Z329 69)⟩,(R Z1231 u120 120),Z2228,Z3616⟩,⟨Z611,Z1420,(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2814 55) 63),Z3976⟩,⟨Z1021,(R u55 Z1977 55),Z3221,Z4072⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1282 u73 73) u81 81),Z2258,Z3716⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),(R Z3914 u120 120)⟩,⟨Z811,Z1780,Z2912,Z4015⟩,⟨(R u18 Z1077 18),(R u40 Z2034 40),Z3328,Z4106⟩⟩⟩,⟨⟨⟨⟨Z187,Z4127,Z187,Z187⟩,(R u55 Z1139 55),(R u34 Z2132 34),Z3491⟩,⟨Z522,(R u82 Z1334 82),Z2331,Z3773⟩,⟨Z719,Z1532,(R Z2696 u120 120),Z3940⟩,⟨(R u82 Z909 82),Z1880,Z2990,Z4038⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4144,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1197,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z572,Z1395,Z2367,Z3859⟩,⟨Z777,Z1617,Z2767,Z3960⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨Z336,Z4161,Z336,Z336⟩,Z1235,Z2233,Z3632⟩,⟨Z615,Z1425,Z2488,Z3897⟩,⟨Z793,(R u34 Z1719 34),(R u63 (R u55 Z2821 55) 63),Z3980⟩,⟨(R Z1046 u5 5),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),Z4076⟩⟩,⟨⟨(R u1 Z411 1),Z1288,Z2267,Z3724⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R u55 Z2601 55),Z3918⟩,⟨Z816,(R (R Z1796 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R u18 Z1089 18),Z2076,Z3341,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4131,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1167,(R u98 Z2148 98),Z3500⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),Z2337,Z3821⟩,⟨Z723,Z1536,Z2710,Z3945⟩,⟨Z934,(R u69 Z1887 69),Z2997,Z4045⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1205,Z2211,Z3589⟩,⟨Z594,Z1401,Z2371,Z3864⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),Z2787,Z3966⟩,⟨(R u82 Z998 82),(R Z1955 u104 104),Z3177,Z4062⟩⟩,⟨⟨⟨Z346,Z4165,Z346,Z346⟩,Z1248,Z2242,Z3641⟩,⟨Z621,Z1430,(R (R Z2537 u81 81) u97 97),Z3903⟩,⟨Z797,(R u98 Z1736 98),(R u55 Z2829 55),Z3993⟩,⟨(R u69 Z1057 69),(R u40 Z2019 40),(R u128 (R Z3316 u120 120) 128),Z4081⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3737⟩,⟨(R Z667 u73 73),Z1502,Z2630,Z3924⟩,⟨Z820,(R u34 Z1803 34),Z2958,Z4025⟩,⟨(R u82 Z1108 82),Z2093,Z3437,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
