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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1450033) (lf 119311374647496) (lf 3309941)) (node (lf 117108525703317) (lf 66524279136297) (lf 127008761233574) (lf 128653330300956)) (node (lf 121508719763613) (lf 127007486189767) (lf 1693419988130267224) (lf 12482797626)) (node (lf 100617059377319) (lf 1728595) (lf 3440955) (lf 16241279072))) (node (node (lf 1663117) (lf 63225610018867) (lf 68725987057755) (lf 3383707)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 130307900137643) (lf 126454441230366)) (node (lf 87971601793166) (lf 13490512009) (lf 3326211) (lf 786496)) (node (lf 15637749927) (lf 133055538446547) (lf 3162439) (lf 15436054630))) (node (node (lf 43433863553039) (lf 4094074931) (lf 1859683) (lf 133050571571216)) (node (lf 119307280490633) (lf 68723570860061) (lf 843855) (lf 983075)) (node (lf 53328528777233) (lf 14698537163) (lf 3490077) (lf 1015875)) (node (lf 129205167055019) (lf 16443482325) (lf 3539291) (lf 129205167055019))) (node (node (lf 792713258540826760) (lf 30239992635415) (lf 1892455) (lf 128653061865496)) (node (lf 102815008792731) (lf 680003) (lf 134156727894194) (lf 11677958190)) (node (lf 368675) (lf 1695823) (lf 3326251) (lf 128657222615126)) (node (lf 1433647) (lf 118211594469526) (lf 3228009) (lf 1433647)))) (node (node (node (lf 2617368583) (lf 35737416605713) (lf 1558296054712647706) (lf 3408249)) (node (lf 17044108140551) (lf 35737953443865) (lf 13282128667113555558440) (lf 10603487262)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 68727329235005) (lf 12483035194)) (node (lf 100067236446375) (lf 63227757748243) (lf 3375425) (lf 15436914790))) (node (node (lf 1400987) (lf 92484965266054652776169490) (lf 68725987057741) (lf 95667175669776)) (node (lf 100066162573463) (lf 846779546229620890) (lf 129758144315562) (lf 10604216350)) (node (lf 18144022470681) (lf 1044953874296258696) (lf 3547567) (lf 15704342592)) (node (lf 1400875) (lf 7852433491) (lf 3162451) (lf 16241328242))) (node (node (lf 10671497359) (lf 4094074901) (lf 133606435250403) (lf 86871619387416)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 1941737) (lf 11677466670)) (node (lf 53330676293657) (lf 1679437) (lf 3490079) (lf 13825253454)) (node (lf 7315234859) (lf 48934106587159) (lf 3408225) (lf 7315234859))) (node (node (lf 1543675923) (lf 1396146124410372118) (lf 7047274535) (lf 86871887822876)) (node (lf 120409073885339) (lf 1679561) (lf 68727597867123) (lf 113261912113206)) (node (lf 1417385) (lf 5302214727) (lf 3277107) (lf 14630518874)) (node (lf 3288719399) (lf 53332287348809) (lf 3309933) (lf 3288719399)))) (node (node (node (lf 22541666230281) (lf 11879702701) (lf 121510733373595) (lf 3539321)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 1925227) (lf 10603724830)) (node (lf 17044242358287) (lf 5973286983) (lf 1711436585126035516) (lf 128655343566906)) (node (lf 3288670247) (lf 102158438020455122562727954) (lf 3522881) (lf 16242221170))) (node (node (lf 10537279629) (lf 133602945179827) (lf 121510733389981) (lf 9664225296)) (node (lf 1253401) (lf 102816283967642) (lf 68726792233005) (lf 524323)) (node (lf 35736342749209) (lf 12175328513094859710530) (lf 3326229) (lf 13825065027)) (node (lf 10994736881380184383522) (lf 6241820693) (lf 3408215) (lf 10994736881380184383522))) (node (node (lf 113810124972175) (lf 12148170901) (lf 827491) (lf 10201071640)) (node (lf 32437673631771) (lf 35738222010417) (lf 1990771) (lf 119858445107246)) (node (lf 88521357598865) (lf 893005) (lf 3227941) (lf 133054732320846)) (node (lf 7315234829) (lf 1540279456911376406) (lf 3539297) (lf 7315234829))) (node (node (lf 3422740499) (lf 101167352135830) (lf 128108608643271) (lf 10469507100)) (node (lf 14698373275) (lf 1876173) (lf 68727597867093) (lf 12214640694)) (node (lf 1876141) (lf 13893189774) (lf 3408183) (lf 128657491050586)) (node (lf 3154436111) (lf 66526426882073) (lf 3285391) (lf 3154436111)))) (node (node (node (lf 109962438312073) (lf 11879686289) (lf 120410617757850) (lf 3391869)) (node (lf 30238650327047) (lf 1531963) (lf 59930564976683) (lf 119857371365406)) (node (lf 1288046537603203086) (lf 7047159881) (lf 3227907) (lf 548928)) (node (lf 7046897705) (lf 133605361377491) (lf 3227973) (lf 1876092))) (node (node (lf 1171471) (lf 133053122248883) (lf 121510263619740) (lf 9664462864)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 1067481769849749676) (lf 786467)) (node (lf 53330676293663) (lf 129207314784459) (lf 3522841) (lf 15435874371)) (node (lf 12550774955) (lf 16443416787) (lf 3359067) (lf 12550774955))) (node (node (lf 13892968591) (lf 12685058197) (lf 1876195) (lf 119856968712216)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 1666395641519685682) (lf 126455514972206)) (node (lf 319523) (lf 14832738507) (lf 3211559) (lf 14362083414)) (node (lf 12685025453) (lf 118211661586583) (lf 3342691) (lf 12685025453))) (node (node (lf 5570453523) (lf 35737953558581) (lf 127558852821190) (lf 119857237147676)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 134706483601589) (lf 133053121708086)) (node (lf 30239724216359) (lf 6510207049) (lf 3211577) (lf 827488)) (node (lf 96768768688294) (lf 66526963769369) (lf 3391859) (lf 96768768688294))))) (node (node (node (node (lf 1006706695) (lf 35737416622125) (lf 119311240331416) (lf 3342709)) (node (lf 116560313417877) (lf 66524279136281) (lf 1908841) (lf 133051376877596)) (node (lf 121508719730837) (lf 127008023060679) (lf 1693419988130267192) (lf 113262180548666)) (node (lf 127005338443943) (lf 63227757764691) (lf 3506491) (lf 983136))) (node (node (lf 1269903) (lf 63225878454323) (lf 53332555816989) (lf 83572547584016)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 129207851638955) (lf 128653464518686)) (node (lf 87971601760398) (lf 15638143177) (lf 3350935) (lf 827456)) (node (lf 12416589993) (lf 1744981) (lf 3342663) (lf 133056611369066))) (node (node (lf 25840603750407) (lf 7852171315) (lf 106993846205060452603936802) (lf 9664659472)) (node (lf 119309428007049) (lf 68723839311925) (lf 843823) (lf 1015843)) (node (lf 53330676293661) (lf 15772278987) (lf 3359007) (lf 117661569302606)) (node (lf 15772016811) (lf 14832803989) (lf 3244381) (lf 15772016811))) (node (node (lf 792721505079378060) (lf 1396146674501828646) (lf 7047274595) (lf 133051108442136)) (node (lf 120407194837147) (lf 811075) (lf 134156727763122) (lf 102266795671606)) (node (lf 368681) (lf 647243) (lf 3359023) (lf 133055269191766)) (node (lf 26941189349415) (lf 1777753) (lf 3309929) (lf 26941189349415)))) (node (node (node (lf 2617434119) (lf 35737416572945) (lf 1558296054712582170) (lf 3424633)) (node (lf 30238650343447) (lf 66524816023593) (lf 15638257865) (lf 95668115193886)) (node (lf 8117414157133615939724) (lf 126458200129735) (lf 1711436585663037532) (lf 12483076154)) (node (lf 126455515512999) (lf 63228026183699) (lf 3408193) (lf 15704342629))) (node (node (lf 1663131) (lf 92487031301390908245950482) (lf 68725987057693) (lf 100065222246416)) (node (lf 117658348617879) (lf 103366643826858) (lf 129207784521898) (lf 11677319203)) (node (lf 18144022470673) (lf 1663051) (lf 3383707) (lf 16241279040)) (node (lf 32438747504683) (lf 6241853525) (lf 3277139) (lf 16241361010))) (node (node (lf 11745239183) (lf 7852236853) (lf 128658297356515) (lf 95667712540696)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 1941681) (lf 11677491246)) (node (lf 53330676293649) (lf 630859) (lf 3522847) (lf 15369617486)) (node (lf 4094042157) (lf 1540279456911474758) (lf 3440993) (lf 4094042157))) (node (node (lf 1812111379) (lf 101717107957911) (lf 6913024071) (lf 95667980976156)) (node (lf 12550660251) (lf 1745097) (lf 66528306159701) (lf 117659958689846)) (node (lf 1482921) (lf 5302214671) (lf 3309875) (lf 14630559834)) (node (lf 3288719375) (lf 66526963769431) (lf 3342701) (lf 3288719375)))) (node (node (node (lf 92919001391241) (lf 97318524493969) (lf 120960977617098) (lf 3187075)) (node (lf 30238650327059) (lf 101717107974297) (lf 7315742819) (lf 10603749406)) (node (lf 1288047087694594070) (lf 729161) (lf 3162371) (lf 133053390143546)) (node (lf 3825606697) (lf 120410953392339) (lf 3547567) (lf 983141))) (node (node (lf 13758603405) (lf 133603213615283) (lf 121510666338508) (lf 113259361976336)) (node (lf 31338296188951) (lf 1548349) (lf 13429720636300764741676) (lf 13825064995)) (node (lf 53328528793625) (lf 120410416455883) (lf 3375385) (lf 14362001475)) (node (lf 102816082665643) (lf 7852433429) (lf 3424599) (lf 102816082665643))) (node (node (lf 113811198713999) (lf 16443154611) (lf 860261) (lf 10201096216)) (node (lf 50029859676187) (lf 35738222010401) (lf 64329148424243) (lf 11677728814)) (node (lf 88521223381137) (lf 630797) (lf 3260709) (lf 13825409102)) (node (lf 11879686315) (lf 1540278906820018198) (lf 3162467) (lf 11879686315))) (node (node (lf 5570224147) (lf 101167352037526) (lf 128108608643239) (lf 10469531676)) (node (lf 1286173) (lf 1876181) (lf 68727597867061) (lf 15369420854)) (node (lf 1876149) (lf 13893157006) (lf 3424567) (lf 133055537627226)) (node (lf 11142049619144025096206) (lf 66526963769429) (lf 3309935) (lf 11142049619144025096206)))) (node (node (node (lf 1171597) (lf 11879653521) (lf 1810525) (lf 3416479)) (node (lf 47830836371463) (lf 33539064487963) (lf 7181459531) (lf 10603986974)) (node (lf 88521357615255) (lf 7047028745) (lf 3260675) (lf 13825065024)) (node (lf 11879653543) (lf 119861130461395) (lf 3260741) (lf 128658296356966))) (node (node (lf 17043571204103) (lf 133053390684339) (lf 6510321753) (lf 15369109520)) (node (lf 84628054252200188107194376) (lf 68723839311931) (lf 876647) (lf 15435874339)) (node (lf 35736342732825) (lf 14698520779) (lf 3244315) (lf 15704342595)) (node (lf 129205167038635) (lf 14295916693) (lf 3391835) (lf 129205167038635))) (node (node (lf 113811198828687) (lf 16443220149) (lf 1908965) (lf 10201333784)) (node (lf 50031738740763) (lf 1441187618644951072) (lf 1666395090623021106) (lf 128654538260526)) (node (lf 352291) (lf 15906480331) (lf 3309863) (lf 14362124374)) (node (lf 15906250925) (lf 118761685926086) (lf 3359079) (lf 15906250925))) (node (node (lf 1220629) (lf 35737953558569) (lf 127558852821158) (lf 10469769244)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 134705476960436) (lf 12214796342)) (node (lf 56628540153895) (lf 6510206993) (lf 3277113) (lf 1876064)) (node (lf 96768768688270) (lf 66526426767385) (lf 3424627) (lf 96768768688270))))) (node (node (node (node (lf 2617319431) (lf 35737416622121) (lf 1794139) (lf 3252619)) (node (lf 1237015) (lf 35737953542169) (lf 66527500755017) (lf 10469965852)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 1693419988130136120) (lf 117660227125306)) (node (lf 127005875314855) (lf 63228026200147) (lf 3522875) (lf 1015904))) (node (node (lf 1400975) (lf 63225878470707) (lf 68725718605853) (lf 85771570872336)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 129758144512202) (lf 133051511095326)) (node (lf 87421510402190) (lf 14564270217) (lf 3449251) (lf 1876032)) (node (lf 15637881001) (lf 5973385299) (lf 3162443) (lf 15704457322))) (node (node (lf 43432789794823) (lf 4094107701) (lf 106994141352965631956762658) (lf 9664692240)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 647215) (lf 100067235512366)) (node (lf 35736342700049) (lf 15772377291) (lf 3408159) (lf 119860592590926)) (node (lf 15772115115) (lf 16443416725) (lf 3318163) (lf 15772115115))) (node (node (lf 792721505079378056) (lf 1396146674501828630) (lf 57731273482279) (lf 10201530392)) (node (lf 12550643867) (lf 630857) (lf 133605831098546) (lf 12214337590)) (node (lf 434217) (lf 647239) (lf 3211569) (lf 14362280022)) (node (lf 3288719403) (lf 53332287348821) (lf 3342697) (lf 3288719403)))) (node (node (node (lf 4764917767) (lf 11215841098488869093392) (lf 1558295504352788506) (lf 3449251)) (node (lf 47830836387863) (lf 66524816023577) (lf 15638257833) (lf 100066161770526)) (node (lf 8117414155484147122316) (lf 126458200178887) (lf 1711436585663037500) (lf 15369453626)) (node (lf 126456052383911) (lf 102157552558725185994768402) (lf 3440961) (lf 15705350250))) (node (node (lf 1663147) (lf 92487031319405306755432466) (lf 105180088500219139439820828) (lf 102264245534736)) (node (lf 117659959230615) (lf 103366643826842) (lf 1941613) (lf 12214255651)) (node (lf 35736342749213) (lf 50033081294923) (lf 3178773) (lf 983104)) (node (lf 58827831894059) (lf 7852466261) (lf 3342675) (lf 1015928))) (node (node (lf 13892722831) (lf 12416622771) (lf 133056343867619) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 103916332548268) (lf 1908913) (lf 113261375242286)) (node (lf 88521357631641) (lf 7315497035) (lf 3178789) (lf 126457662455886)) (node (lf 7315267629) (lf 12617969311018801217558) (lf 3490145) (lf 7315267629))) (node (node (lf 3422724115) (lf 100617327796375) (lf 6913024039) (lf 100066027552796)) (node (lf 14698143899) (lf 1876169) (lf 66528306159669) (lf 119858981978166)) (node (lf 1876137) (lf 5302181903) (lf 3326259) (lf 15369715802)) (node (lf 3154468903) (lf 53332287348761) (lf 3211631) (lf 3154468903)))) (node (node (node (lf 110511187435657) (lf 11879702697) (lf 120960977617050) (lf 3219847)) (node (lf 47830836371475) (lf 101717107875993) (lf 7315742795) (lf 113260301500446)) (node (lf 1288047087694594062) (lf 860233) (lf 3187075) (lf 12483231802)) (node (lf 3288670217) (lf 133605092925651) (lf 3178821) (lf 1876088))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 121510666338460) (lf 117657408552976)) (node (lf 48932092846103) (lf 35738222026805) (lf 15906726093) (lf 14362001443)) (node (lf 35736342749201) (lf 129206509478091) (lf 3424537) (lf 14630469699)) (node (lf 11745468587) (lf 14564368595) (lf 3490135) (lf 11745468587))) (node (node (lf 11745353871) (lf 12685090997) (lf 893029) (lf 113259898847256)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1666395641519816786) (lf 11677769774)) (node (lf 88521290514576) (lf 7315628109) (lf 3309861) (lf 13825441870)) (node (lf 12684992683) (lf 119311441748167) (lf 3228003) (lf 12684992683))) (node (node (lf 3422773267) (lf 100617260679318) (lf 128108608413863) (lf 113260167282716)) (node (lf 33537319477275) (lf 125358554317000) (lf 112434528969722038816768052) (lf 126456051843126)) (node (lf 125356406571176) (lf 113813011087502) (lf 3506487) (lf 14630715482)) (node (lf 97318524510351) (lf 66526426865689) (lf 3342703) (lf 97318524510351)))) (node (node (node (lf 1269901) (lf 1466419) (lf 53332555817045) (lf 3441021)) (node (lf 47832447049751) (lf 33539064422427) (lf 7181459499) (lf 10604027934)) (node (lf 720663361889681550) (lf 14564270279) (lf 3285391) (lf 14362001472)) (node (lf 12416524455) (lf 133055269994707) (lf 3293509) (lf 133056342933606))) (node (node (lf 25840603766799) (lf 1482805) (lf 6510288929) (lf 126453501706256)) (node (lf 84122774184073) (lf 68723570860085) (lf 876623) (lf 15704342563)) (node (lf 53328528777241) (lf 15772262603) (lf 3375389) (lf 16241279043)) (node (lf 15772000427) (lf 14832836821) (lf 3440987) (lf 15772000427))) (node (node (lf 1187857) (lf 1499191) (lf 1941733) (lf 15369175064)) (node (lf 10404369013426366930962) (lf 581699) (lf 133605898215603) (lf 133052584837166)) (node (lf 417827) (lf 15906611405) (lf 3244331) (lf 15369683030)) (node (lf 15906349229) (lf 118761685926038) (lf 3178857) (lf 15906349229))) (node (node (lf 10182981059645553156114) (lf 35737953558553) (lf 1044962122311188646) (lf 15369207836)) (node (lf 103914654638221) (lf 98531217785703672605851654) (lf 66528306077785) (lf 12214829110)) (node (lf 30239724199943) (lf 6510190609) (lf 3359035) (lf 15435874400)) (node (lf 96768768655502) (lf 119311441764505) (lf 3506547) (lf 96768768655502))))) (node (node (node (node (lf 1543626759) (lf 35737416622097) (lf 1558296054712647754) (lf 3375481)) (node (lf 17044108140563) (lf 66524816023605) (lf 66527500754985) (lf 10469998620)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 1693419987324829752) (lf 119859250413626)) (node (lf 127005875364007) (lf 63228026216531) (lf 3350935) (lf 15435874405))) (node (node (lf 1663119) (lf 63225610002451) (lf 68725987057749) (lf 86871082516496)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 129758144512170) (lf 10604183582)) (node (lf 1318945) (lf 15638012041) (lf 3514795) (lf 15435874368)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 3342667) (lf 15704490090))) (node (node (lf 43433863667727) (lf 7852204085) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 1648375744579616814) (lf 102266258800686)) (node (lf 53328528744465) (lf 1053962173398221003) (lf 3440927) (lf 13825212494)) (node (lf 3288703019) (lf 1761367) (lf 3375457) (lf 3288703019))) (node (node (lf 792721505079361672) (lf 1396146674501730326) (lf 7047274567) (lf 10201563160)) (node (lf 14698127515) (lf 11953940565911115726914) (lf 2007157) (lf 12214362166)) (node (lf 10773348927599370633250) (lf 647183) (lf 3162419) (lf 14362312790)) (node (lf 26941189316623) (lf 66526426882133) (lf 3244397) (lf 26941189316623)))) (node (node (node (lf 4765048839) (lf 97318524526737) (lf 121510733439179) (lf 3506553)) (node (lf 30238247673863) (lf 94298575369917379513745432) (lf 1049465172316979368) (lf 102265185058846)) (node (lf 1302559) (lf 598087) (lf 1711436585662906428) (lf 126456320278586)) (node (lf 1384489) (lf 102158438002440724053245970) (lf 3506497) (lf 16241279077))) (node (node (lf 909820593553129612) (lf 102816619602099) (lf 121510733455517) (lf 9664200720)) (node (lf 117659959279767) (lf 103366643761306) (lf 68726792478765) (lf 12482723875)) (node (lf 53328528793629) (lf 58829979639883) (lf 3277077) (lf 1015872)) (node (lf 10994736874783114616866) (lf 7852499029) (lf 3359063) (lf 10994736874783114616866))) (node (node (lf 96217938927759) (lf 12685058227) (lf 133056612303075) (lf 102264782405656)) (node (lf 1269787) (lf 103915929829532) (lf 15839592624) (lf 117659421818926)) (node (lf 88521357631633) (lf 761933) (lf 3195173) (lf 128656685744206)) (node (lf 7315365933) (lf 1540279456911474710) (lf 3514795) (lf 7315365933))) (node (node (lf 1812127763) (lf 101167352135846) (lf 13208337187768711561254) (lf 102265050841116)) (node (lf 120409073901723) (lf 1745101) (lf 68727329415221) (lf 12214599734)) (node (lf 1482925) (lf 13893189830) (lf 3359031) (lf 126458467762266)) (node (lf 3154468879) (lf 66526426882121) (lf 3244399) (lf 3154468879)))) (node (node (node (lf 109962438246537) (lf 11879702673) (lf 120960977551514) (lf 3375485)) (node (lf 47832446984211) (lf 101717040857256) (lf 7315742763) (lf 117658348077086)) (node (lf 1288047087694561294) (lf 598025) (lf 3195139) (lf 12483264570)) (node (lf 7046832169) (lf 133605361361107) (lf 3195205) (lf 1015909))) (node (node (lf 112710479126669) (lf 102266796671155) (lf 121510666272924) (lf 119856431841296)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 15906726061) (lf 14630469667)) (node (lf 53328528793617) (lf 13893214411) (lf 3490073) (lf 786499)) (node (lf 129204361732267) (lf 14832804051) (lf 3539287) (lf 129204361732267))) (node (node (lf 13892837519) (lf 16443187381) (lf 958565) (lf 117657945423896)) (node (lf 32437673615379) (lf 1441187618913452064) (lf 1666395641519816754) (lf 15369355310)) (node (lf 88521156264080) (lf 7315496973) (lf 3326245) (lf 119861129461846)) (node (lf 15906218155) (lf 119311441649815) (lf 3309923) (lf 15906218155))) (node (node (lf 5570256915) (lf 1515577) (lf 127008828350631) (lf 117658213859356)) (node (lf 51131384569877) (lf 1630279) (lf 112434676543674628493180980) (lf 128655075131446)) (node (lf 1368103) (lf 6510207053) (lf 3522871) (lf 14630748250)) (node (lf 97318524477583) (lf 66526963769417) (lf 3359091) (lf 97318524477583)))) (node (node (node (lf 1400973) (lf 32439284441139) (lf 53332555817037) (lf 3539325)) (node (lf 47832446984199) (lf 32439015923739) (lf 130307900334283) (lf 15369224222)) (node (lf 87971601793174) (lf 15638012103) (lf 3293443) (lf 14630469696)) (node (lf 11342766217) (lf 133055538430163) (lf 3342661) (lf 15436021862))) (node (node (lf 43432789811215) (lf 3825639475) (lf 1585320401323098144) (lf 128652524994576)) (node (lf 119307280507017) (lf 68723570860077) (lf 876591) (lf 16241279011)) (node (lf 35736342732817) (lf 129207314800843) (lf 3391773) (lf 983107)) (node (lf 12550791339) (lf 16443449557) (lf 3490139) (lf 12550791339))) (node (node (lf 720655664502898824) (lf 31339772796951) (lf 2007269) (lf 126454038577176)) (node (lf 10671595675) (lf 614467) (lf 134156727894226) (lf 11677925422)) (node (lf 811043) (lf 1062970472097464460) (lf 3309867) (lf 126458199326806)) (node (lf 8707709976289488486540) (lf 118761685827734) (lf 3211625) (lf 8707709976289488486540))) (node (node (lf 99516339658901) (lf 66524816023607) (lf 127558852591782) (lf 126454307012636)) (node (lf 121506840682637) (lf 118211393167559) (lf 66528305946681) (lf 12482773050)) (node (lf 88859811084653856798556166) (lf 6510157841) (lf 3391803) (lf 15704342624)) (node (lf 96218677297294) (lf 119311441666201) (lf 3539315) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a2edc6210bb5 0x1ec62c487af8c42 0x941b847b38226 0xcd43dbc4a90f6b) (w 0x1eee1fc865e8f73 0xb623dec6210b11 0x36c08947bf8f62 0x164629485908f83)) (q (w 0x1eee3cf87bb0ef9 0x152416d85270b1d 0x1f16306860a8f87 0x112423c47c78b1a) (w 0x1f2e1ff82f48f93 0x172a2b1c6210ac5 0x182e30587cd8c1a 0x181a3e7c7af0b8d))) (q (q (w 0xe41b847d18c42 0x1f5631085c68fa7 0x15522bec6210af9 0xb9c0b3859d0b8a) (w 0x14143e382da8faf 0x1f463e8856e8fb3 0xdba3edc33f0825 0x9dc13847dd85ee)) (q (w 0x1f86182836e8fbf 0xdca3f1c3990825 0xcdc17a47e5804e 0x1f963f2836e8fcf) (w 0xac09047e9860a 0x1fb601183708fd7 0x1fc61a087ef882e 0xdc23f9c3430f6d)))) (q (q (q (w 0x14a42a547f5866a 0x1fde0d484a68a97 0x1f023fcc1c103fd 0xbdc1b947fb813a) (w 0x1ffe06d81148ffb 0x61423f81a504dd 0x4e409a8638834b 0x153430985669003)) (q (w 0x4922b3c1670456 0x9fc1314803814e 0xc7c23a848e900b 0x201e15d82d4891f) (w 0x12a2404c25709f5 0x12dc405c1fb004e 0x45a406c1b70422 0x8da407c1330116))) (q (q (w 0x15f42c44811849a 0xaec16b82a11027 0x18142cc48158272 0x10b621682e70b86) (w 0x45a2e1c18708f5 0x172240bc2d90f62 0x48a40cc6190c36 0x28c08f481b8146)) (q (w 0x1baa40ec68b0d9e 0x207e08f80a10146 0x484051805b0e85 0x16c0904821823e) (w 0x209602a86c49047 0x185a413c0550dc1 0x173c2e648298a56 0x15ca416c58f1057))))) (q (q (q (q (w 0x15ce13385258a4a 0x20be30c861b0b15 0x18842dc483185b2 0x160a41ac5c71067) (w 0x186c2bf48378a4e 0x16fa41cc5450aff 0xff43e54837906e 0x20ee02b87468f97)) (q (w 0x99a41ec6210add 0x1f1c282483f8fa2 0x210e41e85889083 0x874151484584ce) (w 0x21262938574908f 0x16ca425c54904ce 0x213e2a3884d8c1a 0x18842d7485187a2))) (q (q (w 0x151a42ac60710a7 0x9fc3b248578a4a 0x9d242cc71d0dd6 0xfac37d485b830e) (w 0x171a42ec6ef0dd6 0x186c30c485f90a6 0x149e293854890c3 0x1bbc390827f0f05)) (q (w 0x218e02b81208a93 0x15a2432c05b03f5 0x14762a9822d0a3a 0xb9a433c75d02e9) (w 0x1e640ba48698b2a 0x21b6261848890d7 0x148e0b385230aad 0x105a2abc05903fd)))) (q (q (q (w 0x154090486f8682 0x116422f84e090e3 0xab401482aa90e7 0x21de41682d890eb) (w 0x49243cc1c103f1 0x21f6075887b80aa 0x12a243fc0570e35 0x16c09248818382)) (q (w 0xa8c2bf85709107 0x1124253488584d2 0x222630d85ba910f 0x1124272488b8b62) (w 0x223e1828372911b 0x20a448c05906e5 0x20e12c83c30206 0x11fa081c33706e1))) (q (q (w 0x61c0ff43c3830e 0xc2c44ac02d1127 0x225e02c837306e2 0x226635084c10d29) (w 0x226e3ce83870edd 0x227634a84bd0d45 0x227e15d82b90d0d 0x228634182b90e25)) (q (w 0x1b82451c1bf03fd 0x1e9a452c66b058e 0x1c6a453c681058e 0x22ae36488a9898a) (w 0x1d7a456c7c3022d 0x137a457c7430982 0x7ea458c45908be 0x22d602c88b3837e)))))) (q (q (q (q (q (w 0x22de36783eb0dbd 0x1b4c45cc4bf0efd 0x1e1421287689177 0x77425448bd8cf6) (w 0x81c16d48bf83aa 0x17ee30685fa9183 0x18842fb48c38b02 0x47a463c589118b)) (q (w 0x232e05188c9829a 0xb5a080c101059d 0xb1c466c50f105e 0x234630d8570919f) (w 0x20a42fb48d38bf2 0x141a414c50f0bef 0x117425c48d58c0e 0x93412a82ac91af))) (q (q (w 0xb5c40982a291b3 0x2376309851291b7 0x237e0b380010a9a 0x1412470c4830a05) (w 0xfe428244eb89d6 0x239627486a691c7 0x5a2fcc61b0bf1 0x9fc3944325864a)) (q (w 0x239435448e78f4a 0x1454289800091cb 0x14561a083708a27 0x141a474c4e909b1) (w 0x10e23e8c2670fa2 0x9fc33248eb876e 0x204c15248ed84fa 0x1c540d686de91df)))) (q (q (q (w 0x1b1413f86c891e3 0x14a6294858491e7 0x238a2c2c33f0949 0x116422648e38506) (w 0x23d62be8616889b 0x23de014802b0955 0x12aa47cc33f06e1 0xb6a47dc025004e)) (q (w 0x182c28348fd84fe 0x5dc0d481fe91ff 0x240e0e081fa9203 0x136a482c27f0d21) (w 0xbfc1b74907844a 0x7540ec81fa9213 0x24360cd81fa9217 0x16a2487c2250545))) (q (q (w 0x24462ca85a98c26 0x1d522d2c6130b49 0xcfc20c491389d2 0x245e241847c922b) (w 0x1cb248cc17704cd 0xbfc1ef491b8506 0x247e1cc8418923b 0x62e0c5819d04e1)) (q (w 0x140a490c2c10ce1 0xef417a483f907e 0x249602d83709247 0x16ea493c33305e9) (w 0xedc17a48d191a2 0x24ae30d85b09253 0xdc2414c82909b1 0x70c0ff492d8056))))) (q (q (q (q (w 0x14ac30b8510925f 0x446e85948a57 0x96c27d459585ce 0x24c6024812091bb) (w 0xac2499c23504e9 0x35433b4935846a 0x116422549378eae 0x21de43b843e8897)) (q (w 0x10d621a82ef086d 0x137a21bc0570245 0xe5c20a89398782 0x24f619f836e9277) (w 0x1f5a28ec51d02cd 0xa2c1d9835703a2 0x3ec2878511050e 0x14f430b82d701f2))) (q (q (w 0x1f3c21f41d18b12 0x105229ec11306af 0x139249fc41906b2 0x11dc2264941846a) (w 0x251630d85449287 0x4d415188390229 0x234413249478576 0x23461c382250812)) (q (w 0x104a196c32d0b29 0x252e20a89498056 0x25361328857022d 0xb5a4a7c2c705ad) (w 0xd7425c48419082 0x101c29585b88973 0x25164a285ba8a57 0x254606d840b0f82)))) (q (q (q (w 0xcbe19780d30815 0xb4e21f82d30a09 0x254e129825b0555 0xf824aac0d10225) (w 0x10842054957860a 0x243648681fe92b3 0x10fa3f6c02b0fd9 0x17f24adc409106a)) (q (w 0x25762df84d50b9e 0xcc429085870b4d 0x8d436345a78002 0x25860a8812292bf) (w 0x544496c92d0241 0x8d4270496380a2 0x13e425b817492cb 0x212642485b492cf))) (q (q (w 0x9924b4c2b3055d 0x1f3421f496b90ae 0x213c08b47cd8b66 0x44a4b7c3cf12db) (w 0x19aa428c09d10a2 0x24d24b8c68b01be 0x123423d4973838a 0x10843704975830a)) (q (w 0x25e6018805e92ef 0x171c4bdc977087d 0x1b1c3e085430c42 0x167c17345438d16) (w 0x49c064864a8b3f 0x10fc1e882770166 0x18242e485b10a0a 0x108428586190c36))))))) (q (q (q (q (q (q (w 0x139c1df83c50dc2 0x186449583d08167 0x1084059850b010a 0xac2059c4e70dc2) (w 0x71411a83c58fda 0x1a2c09985429257 0x24ae49586d30a87 0x192c49583f90da5)) (q (w 0xf7404280a5014e 0x256a495c6df077e 0x161c2d6838f12ee 0x22404380010a42) (w 0xff432585430266 0xe8c35586cb07ba 0x1b1c34580db078e 0x2942a1864a92fb))) (q (q (w 0xdc22a1c97d010a 0x150e2a1897d80ae 0xf744bfc0a50c95 0x1b4c2a183e307f2) (w 0x1b7c49584e3046a 0x11a4133454389a2 0x18242b888f30a06 0x108428586190c36)) (q (w 0x139c36c86c5095a 0xf7436986e1010a 0x1f542b7492b877e 0x4cc2b7c265087e) (w 0x15c09247d58116 0x20bc288498181d6 0xaec0a482d71307 0x1a2c4c086c70d92)))) (q (q (q (w 0x12b437084210faa 0xdd23eac283043a 0x1f541eb80a900ae 0x1b141f183fd0c96) (w 0x15ba054c92b09c6 0x1b1436488f30272 0xdc21ebc6e10842 0xf5c345456f809a)) (q (w 0xf74042897d043a 0x4e43e9894c87af 0x1a2c36286c911e6 0xf5c1fc864b0146) (w 0x87405483dd010a 0x150c36f892b09c6 0x142a054c6d30da2 0xc2c1b743d79032))) (q (q (w 0x1b62054c0a90a87 0x49c08f47d38982 0x16d62e785b48fab 0x2a4495c4c10d99) (w 0x23d428840a98db2 0x3c436382c10546 0x39c33580cf043a 0x106c1e086e109c6)) (q (w 0x12b405484190826 0xf6c1a183088153 0x26061a186cc92fb 0x142a4c2c6d90982) (w 0x261405449878c2e 0x17442c8894e8153 0x15de2c98576930b 0x20124c4c2c10545))))) (q (q (q (q (w 0x1b124c5c50708d2 0x11ec0bb818504d2 0x15c425b8175091a 0x108428586190c36) (w 0x1b4c04284ad0dae 0xefc27c84e707ba 0x137c37084e5043a 0x259a30cc0a90892)) (q (w 0x22dc059416982d2 0x123423c82f70da6 0x1864367816902ea 0x13e436b84ad0da2) (w 0x2a422484df0dbe 0x2cc4a4893a8167 0x2a422484df0782 0x2ce18483da8153))) (q (q (w 0x5a631480510d15 0x2a430cc4b505e9 0x94c27d40a98dae 0x11244a4c4df09ca) (w 0x3d4084866a92cf 0x102409382b3019e 0x185c2de897b0a22 0x16cc310860d0b8e)) (q (w 0x1b3417d83cb0b5e 0xedc36788b70a86 0xbd421083950776 0x12b436b84b50dc2) (w 0x1b4c36c80a90702 0xf2c17d898081eb 0x16ec30d85b1116e 0x1b3c3708421080e)))) (q (q (q (w 0xcac1ad82f5072a 0x2a41c086d701ea 0x44a07ac6d30db2 0xe5c30c4109813a) (w 0x1b5c05480f50da2 0x16742e2860081eb 0xf3a2d7c2e709ee 0xb9a2ddc5cb109a)) (q (w 0xc1c23c45998b32 0x96e12d82ac8c33 0xd0c310c7b50955 0x12024bdc4490f6b) (w 0x5d411883070312 0x25ec2248619091a 0xbd41ca83b909c2 0x2a436b84b7096a))) (q (q (w 0x150a054c0f50892 0x18342de84070656 0x139c28740f58b66 0x260606d840a8b67) (w 0x5a22cec59d05cd 0x1ee20b4c1390296 0x1ee636b82f50152 0x4e40a189711039)) (q (w 0x1b6240ec3c7024e 0x1ee449549719256 0x244417347b98db2 0x2cc4be87b69223) (w 0x16fe2e785be9257 0x16e24bec0f10831 0x27413245b98f7a 0x1b341a185428f7b)))))) (q (q (q (q (q (w 0x26164c2843e931b 0x12924c6c7d31319 0x2646253898f805a 0x1b2436288f31315) (w 0x264e054892a9317 0xb5c4c582bb12bd 0x173c2c7860f0aea 0xa340a4843f0b9a)) (q (w 0xf8c3e5864b0d92 0x1b5c271821d1326 0x1b6436f87b905de 0x17364c686d30842) (w 0x1b24479828d12fd 0x17341df892a92bf 0x1b844c687b90152 0x24ae3e382d68b9b))) (q (q (w 0x1304366833f0a85 0x25fe2e686d10db2 0x25c43ed83bd1325 0x1ee42e686d112fe) (w 0x221c224898e8b9b 0x173605485cd0f73 0x143a4b8c30507b5 0xa34420497f91ea)) (q (w 0x263601f81149317 0x123a00cc19f0031 0x117c404448f88b6 0x13ee22f84fa9013) (w 0x6ba46ec3c111b9 0x114c24441af82b6 0x13de22b84f68913 0x6c2198c2df0661)))) (q (q (q (w 0x115c27a41b182b6 0x8b60ae822c89eb 0x8a2115c15d0455 0x1154259422982ba) (w 0xe4617083908967 0xe3a1c6c2e10719 0x5640bf438f85c2 0xbf616e82fc82ff)) (q (w 0x110a222c15f0889 0x57c223444382be 0x111e229886c82bf 0x159a436c055125d) (w 0xb7c2d3456782ba 0xcb616f832c8b4f 0x228fc51f0001 0x145c00045218a42))) (q (q (w 0x146628c80008a2f 0x59a000c51b0001 0x153c0b3451b8a9a 0x153e2a881668a9b) (w 0x59a2a8c55302cd 0x165c17341678aaa 0xb9e2cd82e68aa7 0x131a2aac5ef098d)) (q (w 0x17cc26345978bda 0x131e2fa84c68b37 0x14d229fc61b0a7d 0x173c29b45358c1a) (w 0x15062e785408a6f 0x174a29cc5930a71 0x184c2d045938c26 0x145e30a85168b43))))) (q (q (q (q (w 0x154a2a6c6150a99 0x18142ea45538c2a 0x174e30285e08b9f 0x153a28cc6050a31) (w 0x18142cc454f8c0a 0x62f880008b33 0xb9a2a8c5f10aa1 0x171428f42e78be2)) (q (w 0x16762e2859c8a3f 0x1582298c5870a61 0x161c2b645618b0e 0x14862c385208adb) (w 0x110a222c2e30889 0xb8c0af444385c6 0x1116228844482bf 0x57a221c4510885))) (q (q (w 0x1164227415f88a2 0x123e0d0848e889f 0x16722c3c45f11b9 0x26221f3c3ef07ce) (w 0x9ac40845c581aa 0x175647a850c84d7 0x1f5a2f0c2b905ad 0x4522f6c485090e)) (q (w 0x147c2b545ef928a 0x17c625d86d88ad7 0x13922f9c3b71271 0x1a2a2fac4e10772) (w 0x25142064605822a 0x26c04a85208c1b 0xb142914613822e 0x186e19583708c2b)))) (q (q (q (w 0x138a408c5210bb1 0x5dc23f48dd8702 0x1f7a497c2f70906 0xe2c19647df843a) (w 0xdca196c4090816 0x143a49cc0270616 0x13a421282c71062 0x262604883ce9063)) (q (w 0x17a24c7c59d0bc5 0x73c4c9c4b30b3a 0x265e2ef8488932b 0x204422149998a9a) (w 0x11ae23584d49023 0x10524cdc33f082d 0xd342d3499d8056 0x267e10e84d6869b))) (q (q (w 0xf724d0c8610a19 0x17ec2de49a38702 0x25764ae8406934b 0x21da4d3c6d702e9) (w 0x24441c749a98286 0x21341b283ca871f 0xd8c20349ab8b7a 0x66424449ab9356)) (q (w 0x26be1c389aa935b 0x136a4d8c0a307b9 0x52416b49b38882 0x207640e864a936b) (w 0x12ca4dbc39f07b5 0x26e6285850f039e 0xcb608a80070659 0x11e24ddc5e70965)))))))) (q (q (q (q (q (q (q (w 0x143a4dec3030916 0x1b2437084e905a6 0x36c19687c085a7 0xb2c14a89a6865b) (w 0x8a41568271047a 0x19ac29080990d8a 0x34c04286c7043a 0x45c19684d7019e)) (q (w 0x152c41988c5022a 0x1a2c4dc861f0c2e 0x25741c0838b1362 0x179c2b485d70886) (w 0x1664173859d0b3e 0x10f41b1836706ee 0x12f435586cb0daa 0x1b8427484c107c6))) (q (q (w 0xfdc1f983f90c96 0x2072114c6df116e 0x110c26b432d8292 0x148c13885d9043a) (w 0x66413b88f312be 0x140428281cf0586 0x21843e2850b0a1e 0x171c2e485cb118a)) (q (w 0x1b84274832d087e 0x8a44d786cf0d92 0x1aac36a84c1097a 0x26f2114c9770dbe) (w 0x1f4c054843d8892 0x207625e86db0dba 0x1b64224833d0949 0x17341ca82f50982)))) (q (q (q (w 0x1b6c36e833d8dae 0x1f4a4aec81d097a 0x1b6c4ae895f887a 0x8a445b86dd097a) (w 0x269e25e86da92bb 0xcf2196c32d0d91 0x257c11486dd103a 0xcf64d382290dba)) (q (w 0x2a417589670fa5 0xe0411486dd0dae 0x257419e86cf1356 0x112436c433d934e) (w 0x269c36e89910982 0x10fa114c229067a 0x1124252432d865a 0x8a64bb8228867b))) (q (q (w 0xb9a40ec30308fd 0x1cc1c8495d86f2 0x1f224afc3cb07a2 0x105a4bbc0a90916) (w 0x26be07389ab868a 0x257a4dfc4bd0db6 0x24461b283791222 0x1b5c17a83970b99)) (q (w 0x26fe4df866a9383 0x270e20d86e10856 0x26b628089ad0a09 0x1b422efc5530bbe) (w 0xe324e1c2291386 0x271626b84d500f2 0x271e1cc843d0b99 0x272625a83390949))))) (q (q (q (q (w 0x26e24a5c3991295 0x177c2f3860910c2 0x179a2ccc4e90b32 0x174e4dc89ad0ba6) (w 0x16c442988610c0e 0xddc2cc83830796 0x12f4260836506f2 0x1b2c36a86e109d2)) (q (w 0xe0e4e186cf0dbe 0x13042ef88551221 0x17922ccc37706f2 0x73c12281990a46) (w 0x143c2808505135a 0x214c43086070a16 0x259c1c083cb0b62 0xd9426085990746))) (q (q (w 0x50c4df424586f2 0x21342e5843f0d92 0xddc12284f11222 0x1aac36586d50dae) (w 0x1b6c37086cf0dbe 0xe0c36e89c3097a 0x8a436884c10db2 0xcf419c89c0848b)) (q (w 0x16663e489770916 0x7c012805f0c51 0xc8421f837b024e 0x12ac42680a90b96) (w 0xe0420783cb067a 0x17cc4b382f70892 0x1b6c2248599048a 0x1b5c26084bd0db2)))) (q (q (q (w 0xe0c36e89c30d9e 0x174a122c2290da2 0x17242e588610f8a 0xde41bb832d09d2) (w 0x12f436d89c70dba 0x1b8436884c10db2 0x39c21c432d8dbe 0x270c1964383923e)) (q (w 0x10fa122c229048a 0x1666287832d9032 0x174e16b882d087d 0x110c4dc85f71389) (w 0x21a42eb85e90b52 0x1b5424883770b3a 0xfcc1f583f70d96 0x1b744d3846109d2))) (q (q (w 0xbac1c145df8fa6 0xe642e6834505d2 0x270c2ef894b134e 0x91411486d1116e) (w 0xf3a114c6e10dbe 0x4c0d34245810a 0x120418f847a834f 0x16ee2dd843e8707)) (q (w 0x8e22efc2b91351 0xac411cc2af049e 0x17a601682ae8bcf 0x18a60e280e5055d) (w 0x211a114c2290da5 0x1b5620a84e3019e 0xf2a3e9c2fb0795 0x8d443a48558702)))))) (q (q (q (q (q (w 0x252e11a826e9223 0x25de218842f05e9 0x269e2a7855d035d 0x8ea4d6c18908f5) (w 0x26e613a8273049a 0xe261c4809507a5 0xb5a4dfc4b50949 0xaec16c49c18576)) (q (w 0x15662ac817e9387 0x3324e3c3811361 0xaec43b49cb8026 0x1f4e1c387d2939b) (w 0xab24e7c08b0225 0xe6c26f49d1846a 0x57c2c9851a93a7 0x275e19a836e93ab))) (q (q (w 0x4823eec32b0fb9 0x101a4ecc051029e 0x214c41983cb0fba 0x276e18284788fbb) (w 0x169c2d182e505f9 0x1024006806f0a42 0xb961e783cb080e 0x106406780ed0c09)) (q (w 0xbdc01c83cb0702 0x15922d1c36f06e2 0xdd2106c20d0a9a 0x16941984565809a) (w 0xfb44c4460590d2 0x277606f81209313 0x50c09c866b0d16 0x278609389df82d2)))) (q (q (q (w 0x1f824f1c977082d 0x3417e49e58686 0xb92006c3cf0796 0x1fa436642e5870e) (w 0xbfc4db42fd8452 0xc041b749b785d6 0x27a619f87e093cf 0x1ed24dfc335137d)) (q (w 0x1b3417e89eb889a 0x185c16942fd8452 0x1f74169c5c70c0e 0x27b611486cd070e) (w 0x143a3f7c33f0fdd 0x22942cc48199032 0x1b8427486c902d2 0xdc418087ef12ee))) (q (q (w 0x27b4368833f06de 0x8a436686dd0dae 0xbf445b89eb0d9e 0x1b7c36982290d9a) (w 0x1fbe1a087e085fb 0x10fa4f5c4e90a1d 0x27842d1460b8c16 0x1b243d788530682)) (q (w 0x1b4411486cd05a6 0x1fa436788b713da 0x1b7c36982290d9a 0xbf436d85f10dba) (w 0xbf604e811685a7 0x159a4f0c3870fb9 0x180427a4567847e 0xe41b949ed8b3a))))) (q (q (q (q (w 0x27c61ac892293df 0x27ce27388f30a09 0x92e12583ad13d9 0x142a4fac34306e1) (w 0x1eda125c5110496 0x5a421f40a98152 0x1f7417b85c706e6 0x1b2436780f50796)) (q (w 0xbd41ca85cc81eb 0x12ec36d41698dae 0xba417784008f6f 0x145c0c8855885df) (w 0x23cc04f880505b6 0x1aac36589330d8a 0x145e3648085043a 0x80428884ad099d))) (q (q (w 0x156636389c30576 0x1aae09389df0d91 0xaec28884970541 0x27de17f87e493bf) (w 0x27dc054833502d1 0x1b343f486d90f6e 0x3d436840a98452 0x22dc4bd8543067e)) (q (w 0x8a436685cd0702 0x5a64ef86c681eb 0x173611487e50d99 0x1ede271827513e5) (w 0x1edc10e851702d1 0x1b120b4c6c9010a 0x277c40286c71282 0x5dc23b84e5043a)))) (q (q (q (w 0xf4403986c902d2 0x11842e682f70796 0x15dc2c886e10db6 0x171c42985d10a52) (w 0x172c3e285c910c2 0x249c2d14073887e 0xe043ee86d1072e 0x171c2a5885300e6)) (q (w 0x1b3436b843f0ba2 0x8a436686ab0452 0x17c407a88b70d9e 0xdd2039c0f50db6) (w 0x24d436240f58656 0x45c3ff809d0d8e 0x5a402b868a82d3 0xe0406789490946))) (q (q (w 0xcfc36887dd0816 0xdcc1b780390656 0x20cc11486cd0dae 0x138c404827082d3) (w 0x18a44524517846a 0x145c47982d70566 0x2141c085590d92 0xbdc18f83d10796)) (q (w 0x214c17586e102d2 0xc043f241698d92 0x5a436d84bb0db2 0x17242c8854b10c2) (w 0x1b3c21f85d10b8e 0x1b340548073116e 0xb4c36986ab0452 0x1ce36f82290d9a))))))) (q (q (q (q (q (q (w 0xb92054c3591251 0x10fc2e388531066 0xb4e10e84da82d3 0x10ac33580e710dd) (w 0x1b4c37084210da2 0x8a436680730836 0x8a61da839e80e7 0x622172c5a10019)) (q (w 0x13428a45178336 0x168e1c383ce8ab3 0x21022e6c3870795 0xbdc2e645f189d2) (w 0x222c1e946ab86de 0x20dc15246c7880e 0x1b6e10e826e8daf 0x142a370c08b1299))) (q (q (w 0x28409147b7865a 0x20de02881228fbb 0x1bf2452c37b0dd1 0xabc15988770842) (w 0x12a426581fa91e7 0x1b1437b81c3124f 0xdd437484c5097a 0x214c1e786eb07b2)) (q (w 0xe0420d843f0b8e 0x24a60428419082e 0x250637b84bd0dd1 0x4924efc3450682) (w 0x24a64ef80ed1252 0x15c4efc4c50dd1 0xaec3714825904a 0x1084015887711e6)))) (q (q (q (w 0x80426586fd0952 0x1b1437b81c303f6 0x27324f9c4c5097a 0x1b8c37e89cd8842) (w 0xb40fd820111e6 0x27e60e184a891e7 0x27cc37488f306e1 0x21da479c9290dda)) (q (w 0x7ec21182b90402 0x3ac014866d0dc6 0x24a437688f301be 0x12fc4fa86f691e7) (w 0x27cc37488f30d8a 0x23ce41289290dda 0x1022494c1bf055d 0xfe4419864d138e))) (q (q (w 0x1bf437d885d03a2 0x108c47983e30626 0x19b437186ed0572 0x33c06f80eb01da) (w 0x271e37886ad0dce 0x1a344f9c04913b9 0x50c09c862b0cda 0x1bb24fdc1270296)) (q (w 0x27f620d8421082e 0x26124ffc37b0ddd 0x10ac43b49858856 0xa3437d4a01858e) (w 0x2816051864c9407 0xac2452c8a50c55 0x177c3724a078382 0x21741fc8a048bbf))))) (q (q (q (q (w 0x108c2ef8a058df6 0x3b437680df0cda 0x12aa2efc0eb0dc6 0x177c3774a098892) (w 0x7600e80628bbf 0x72505c2c10a21 0x209408d85df0402 0x6a40fd401d8c56)) (q (w 0x271c37245df854a 0x48c09389c78dde 0x270a00ec825003a 0x4fc37249839306) (w 0x744e380df0cda 0x271e0e282b0803b 0x49c0928a0511e5 0x1b94412801d0242))) (q (q (w 0x12fc362401d8dde 0x18a415786f7037e 0xaec33686e301ca 0x18aa412c2b3058e) (w 0xdc2479c2070ade 0x15f40e84a0580b2 0x133a0e8c0d1054a 0x64174832711ae)) (q (w 0x1b8c0e8866d02a6 0x6d40e1806300c2 0x1bec0d4801f037e 0x12c10b81fb03fa) (w 0x1ba41bd83790c56 0x1bc435686e7140a 0x20944fd801d0d1a 0xfe414685d28033)))) (q (q (q (w 0x6426286c480c3 0x130c37a41d193fa 0x21dc42e87e1064f 0x1b140e886e911e6) (w 0x20944fd89fd0032 0x174e25f86f683a3 0xfcc3eb48f38686 0x171c16b843f050e)) (q (w 0x23cc4ef47d78b12 0xdec10b862a91e7 0x9c0fd83410dd2 0xb240ba49fd805a) (w 0x1b8c1578a0d8596 0x256406980db0cda 0x162441989fd0dda 0x7fc100819b05b2))) (q (q (w 0xb447986c503f6 0x1bcc0e8832b004e 0x20944fd801d0d1a 0x19b407386ec83a3) (w 0x1f5a479c42b0842 0x1bec16c8203040a 0xde408a87af0b12 0xdc43748377008e)) (q (w 0xac47980190d8a 0x20940e880cf0046 0x27ec37886ad0dce 0x148200cc01d0d1a) (w 0xb0c16b41d181ae 0x91c28746c5850e 0x146a123c2c305ae 0x270a3ebc203040a)))))) (q (q (q (q (q (w 0x147a412c2bb11de 0xa1416b48f381b2 0x8140b34285856a 0x93c15849fd8406) (w 0x5d2508c2af141f 0x13a426a4a138de6 0x27fe4ff862a942b 0x256a28bc1f70a2d)) (q (w 0x33c1524a178846 0xed426f4a19882a 0x6437e43bf877e 0xaba00cc6ef0dca) (w 0x11241df4a1b8382 0xdd602c8374877f 0x2876486818d03fd 0x143250fc4d11285))) (q (q (w 0x13a440c4a21892e 0x288e0c1847a9033 0xdca512c2bb0be1 0x214c46a4a2780b6) (w 0x10fc41a840691ab 0x103444583ca906b 0x28ae0d0818c9453 0x452516c18303f1)) (q (w 0x5dc0ff4a2f81a6 0xbd41de84149463 0x120c0bb87d09467 0xb3a51ac4790902) (w 0x28e60ec8a37849e 0x28ee0ff826d0561 0x8da422c84505b5 0x28f627284df04a6)))) (q (q (q (w 0xc2251fc02903fd 0x29061f083dd063a 0xe6426f825309c9 0x290c11b84e49487) (w 0x6fc2f34a438732 0x28ce49f8a32948b 0x2872523c18704e5 0xdcc1b88305005a)) (q (w 0x211613e88449493 0x11e424081a10311 0xae409f82d88313 0x40e08182f49497) (w 0x120221cc35d0871 0x3b40904a4d860a 0x29461828188949f 0x1362461c8c309b1))) (q (q (w 0x8941314a53844a 0x116c4ed878894ab 0xf541b94a5788b2 0x40e17f810287ab) (w 0xf7a07fc0ff005d 0x98a18fc323063e 0x23a252cc589107a 0xc0c5194a5b843a)) (q (w 0xf7a519c3e107ba 0xf8c1ef4a5d8606 0x298610389c294bf 0x25f41ce83b7082d) (w 0xe761db839c94c7 0x299610f82bd0541 0x12aa533c4e90eed 0x189a534c4a706b6))))) (q (q (q (q (w 0x18ca020c041008e 0x1060208695007a 0xf3a4ffc9ff0dd1 0xdc0334a6b813a) (w 0x1a4409b862e806f 0x34433a41378e42 0x10fa536c7030d2a 0x12dc2534a6f8856)) (q (w 0x29ce28f855e94e3 0x256a53ac79102e9 0x8c0fd4a7787d6 0x29ee1bd862c94f3) (w 0x3ac1574a7d8e06 0x2a0653c82ae94ff 0x5d2541c69f02e9 0x17d44044a858e4a))) (q (q (w 0x17dc4f5480989c2 0x1c841bd871a950f 0x182c2824a898c5e 0x2a2e1bd862e8c17) (w 0x1202546c383060d 0x112423d4a8f8892 0x2a2e545871a9523 0x7e2549c2550555)) (q (w 0x29da54ac1a3033a 0xedc1cd4a77870e 0x1c241bd8702952f 0x242c1574a998c5a) (w 0x9345494a9b8366 0x108421186869527 0x2a7e0758708953b 0x2a8634283f90c8d)))) (q (q (q (w 0x2a8e3ba83f90cb1 0x2a9638484230cdd 0x55a553c4e90c15 0x3bc1574aa9821a) (w 0x2ab61bd863e9557 0x1dda557c37b0c85 0x2a7654e86790856 0x1d42558c37b0e89)) (q (w 0x941574ab39226 0x168a55ac0eb0242 0x9c48f47cd8f9a 0x2ae60098064956f) (w 0x18d246ec4e711b9 0x2a7445e4abb86f6 0x296652c82d4917b 0x105a55ec1b714e1))) (q (q (w 0x940fe4abf81ce 0x6760d1819d152a 0x1052560c5f505e9 0x108434c4ac381d2) (w 0xc8c18e87c8958b 0x2b1e262868a8647 0xe6a564c93b05e9 0xbac1818949068a)) (q (w 0x2a0a565c4490d3e 0x2b1a566c44914e2 0x2b34246847b0306 0xc1c1ca84df09f2) (w 0xb45348acb05ea 0x25ec34a84490d3e 0x1a540e18ac69597 0x11244bd8acb0956))))))))) (q (q (q (q (q (q (q (q (w 0x12d424582f4958f 0x62454182310bea 0xb40e181bd067a 0x112424081a10d3e) (w 0x1f220decac70f92 0x6f42538ac70992 0xe1c36341bd8892 0x1b4e45b86d28993)) (q (w 0x22de1f583f10cb5 0x22dc33283ed0f05 0x1d641fc86568ccb 0x2b2e3328765158f) (w 0x1e022fbc5f70a19 0x7e2566c66307da 0x8ec1374acf804a 0x2b461958a048477))) (q (q (w 0x202a524c0591491 0x2b3c0fe480b8386 0x2b4e0de86a4959f 0x22ca094c129139d) (w 0x52c34d48b380aa 0x1ba2400c8010c4e 0x117425c49cf808e 0x4de40081368973)) (q (w 0x2522400c8b7158d 0xb841c748b79162 0x252622b89ec871f 0x2802302c2df0c09) (w 0x114c2f649ed8286 0x1860a480608bdb 0x13ee2fa84fb09c1 0x1f22500c41b0829)))) (q (q (q (w 0x11d45154ac7860e 0x2b561bd864488eb 0xdec33a4ad78eaa 0xdec31e4ad98c4a) (w 0x1d5417d87a095b7 0x2b7e127827095bb 0xdc2570c30907bd 0x4f43384ae3805a)) (q (w 0x2b9e0148a7895cb 0xa3e2a68579051d 0xdca2a6c4dd0899 0x28408f457980a6) (w 0x2bae16089ea95d3 0x1202576c79502e9 0x13a43b34a8d951a 0x10843974aef8ec6))) (q (q (w 0x6de0db81f895e3 0xdca1adc35b11ad 0x9c2247c1fd091e 0x61422548d7814a) (w 0x2bce11a894b09f6 0x1e6257ac38709a9 0x5d43ca879109d2 0x2be622c817495ef)) (q (w 0x2a0257dc22f02e9 0xe6426f4afd8382 0x2c061a2897c95ff 0xaa2581c21703f5) (w 0x1a6a154c2c9045e 0xc744914b0586f6 0xaaa18ec3dd07c2 0x245a491c21d0566))))) (q (q (q (q (w 0x8c485491785ee 0x394154490b8562 0x242e48582aa8553 0x2802583c18704dd) (w 0x945714a018702 0x9cc0c28afa9613 0x23742874b0b84e2 0x206421f48dd8812)) (q (w 0x1a940de86a29033 0xfc404887d0961b 0x89413247d18506 0x17de2fb84d6961f) (w 0x2a4e5498a9515f1 0x247a12dc25b12c9 0x27aa54ac029005a 0xa9a588c2d9105e))) (q (q (w 0x104c06783811186 0x1e340ba48c3882e 0x2c563a581749627 0x2c5e26184bf0f35) (w 0x151a58cc0d10cf1 0x36c58c4b1b8bf6 0x5dc0d481f89633 0x2740458656963b)) (q (w 0x35406d8668963f 0x2c8e069866e9643 0x2c7c326808d0dd5 0x2c963bd8174963f) (w 0x1052593c78902e9 0x2ca61cc893f063a 0xac2595c09d04cd 0x3c40e284ab0a9a)))) (q (q (q (w 0xce4254454d92fa 0x9f409882d6965b 0x2cc626584a6965f 0x22b2599c1af0541) (w 0x294a59ac207007a 0x17ac2594a53870e 0x7241aa81af0ac2 0x185c150850f03da)) (q (w 0x17dc2ff88c50a52 0x180a259c2bb09ae 0x90c11584f50ada 0x131425f874e89eb) (w 0x17ae11a84e28ac3 0x102a2fbc04f1605 0xd8418646038dae 0x133a186c14d1042))) (q (q (w 0x7ec1b8848f0942 0x1384577448f80a6 0x22ba250c21d09ce 0x11841058635091e) (w 0x2752410c2010e3a 0x1c124eac4e909e6 0x1d9c15982bb15fa 0xdf42ce4b378e3a)) (q (w 0xfcc466828702ce 0x1b1259cc14b07ee 0x264c0b3850d105e 0x275459c84290b3a) (w 0x123c31a814b0412 0x1ad43ad8733115e 0x80459b871d0ece 0x1d641fb83f30ec2)))))) (q (q (q (q (q (w 0x7344ea4b398eca 0x2ce259dc50f0a22 0x130c36784611042 0x109c2ce4b398ec2) (w 0x21840b38b3b167b 0x1824143837d06fe 0x8244ea85011082 0x118c24786350296)) (q (w 0x1ad43ad8733115e 0x1d9c3ac876508c2 0x20841008b370e3a 0x20863b084c30d9e) (w 0x20824dac28d1369 0x296437548219672 0x2bbc270821d0462 0x1f14236850309ce))) (q (q (w 0xa2c0ba82d50b1a 0x11043ae818f090e 0x12c42884b398eca 0x57c2eb859d0852) (w 0xfdc1f984e913aa 0x2cee19f875682bf 0x2cfe2568421094a 0x57c5a0c50d0a1e)) (q (w 0x52c16c858b10c2 0x1d6c399848f0c6a 0x1d9c3ac87650d6a 0x11043b08b370e3a) (w 0x118459b8b39115e 0x110455e88210e3a 0xc3434b4b398ec2 0x1d5c49b84211302)))) (q (q (q (w 0x33c41988f906e6 0x270c4128589115e 0x1294382814b0656 0x6a40fa81c10c6a) (w 0x2ce459882170996 0x1d8423084411596 0x208438e87670eb2 0x24de19f8abe861b)) (q (w 0x21dc20d84210eae 0x19dc24786350296 0x1d9c3ac871d13da 0x22ba247c8af166e) (w 0x52c4e68757067e 0x70431a84a50e0a 0x123c59882170996 0x1d842308441061a))) (q (q (w 0x208438e87670eb2 0x20f40388266861b 0xb5452c8589045a 0x87411e84fa891f) (w 0x1852410ca59091e 0x130c36746158586 0x1f1c16a430d861a 0x2cc454047c78a0e)) (q (w 0xacc15d87050382 0x2d0e02789dc9673 0x50c34b86350cee 0x2d1609381390296) (w 0x2d1e273896515dd 0x49c09c8ab50d2d 0x1c1416a82db0566 0x38449842d5900e))))) (q (q (q (q (w 0x12ec1864ab58cee 0x2cee4ac8b3a861b 0x2d2621484270b3d 0x2cf25a5c3450955) (w 0x13c42ce4b3d8852 0x2cf4288850f06a2 0x1d6c399855506f2 0x14325a6c2bb0eb2)) (q (w 0x2cfe27489eb167e 0x1bac0c7823110cd 0x6ac53888050a46 0x87415081a903da) (w 0x1d6c27384f309c2 0x1d8c5a082bb0d6a 0x2d342628743167e 0x20f42be88610eca))) (q (q (w 0x1d8422085890b16 0x110c2e785d90bae 0x6ae15d8759061a 0x2d3628684ad1321) (w 0x9fc40fc0df103d 0x195c34b86770eca 0x49c0a481390286 0x1d640d582d51386)) (q (w 0x13a44104b4f8e0a 0x1434375885915de 0x1d942568177030e 0x7042538b3103f2) (w 0x15b43b0875f0882 0xa6418684430bb2 0x120c3e34821969e 0x5dc0bc847b02be)))) (q (q (q (w 0x2d1c3758859091e 0x1ad43ad873309e6 0x17642b6875f0882 0xa643ac830d0886) (w 0x1d9441086cf169e 0x1d0c3b28b3f1682 0x1d643b08441098a 0x162c43088210d9e)) (q (w 0xbd40bb838282bf 0x1bac42c8397091e 0x139c2798b4709be 0xc343af84410eba) (w 0x123e3b287630532 0x2cf42ce83510a15 0x1ccc28283f307ee 0x1f1e3b287590eb6))) (q (q (w 0x1bac10e81791009 0x139c5778b4709c2 0x175c3b2828b0f8e 0x162c4308589107a) (w 0x2ce4367858d0f8a 0x148c3b08b4f0882 0x110c2ec875b058a 0x57c16186b5061a)) (q (w 0x1a5c55a863482bf 0x49c09c814b0286 0xb1c31486768f8f 0x1f1c16c82b31043) (w 0x1d645a7815f156b 0xde459e415f8ec2 0x129c25685550a22 0x1d6c39986cf0382))))))) (q (q (q (q (q (q (w 0x173c2eb87610882 0x12222aac30d0886 0xa1c420850307ee 0x81410187d713aa) (w 0x177435a875b0aaa 0x218418684430b26 0x1d942c687c50b16 0x1c140af87590f8e)) (q (w 0x1f5c36741ab8356 0x1d6c0d58b370586 0x110c2c987610d6a 0x6ae0af8201061a) (w 0x21642aac187159d 0x1d645a285cf85ae 0xaec100875f0d9e 0x1776186815f0356))) (q (q (w 0x87c2bb81e91009 0x19dc5a6881f0c3e 0x4e40a186570d2e 0x1b140938759136a) (w 0x81410187d713aa 0x1d6c15d87650bba 0x164c3b084410d6a 0x6ac0af830d0886)) (q (w 0xb5c0c38858843f 0x1b3c0e08b3703f2 0x1d943e386c50fae 0x6ac10f87050eb2) (w 0x1d843af86b50eb6 0x80418684430b26 0x134411d415f82be 0xc342aa875e8357)))) (q (q (q (w 0x1a5c40f8676843f 0xa84250850c8bbb 0xaec220849d0926 0x1d942c588610afa) (w 0x123a250c15f0b12 0x3a420b856d0666 0x11143ab86770bb2 0x13a420d84210856)) (q (w 0x124c3a1850d0a22 0x21841868759097a 0x1c140af87650b16 0x22d436743338942) (w 0x123e25e84bf0e86 0x1c140af83330402 0x3a456443338942 0x5dc3ab83490706))) (q (q (w 0xfdc40284070b3a 0x10fc10e83810bae 0x138426f84450dd6 0x13a42788b470a12) (w 0x1d6c39984e715de 0xc343af84410eba 0xd263e382c70cee 0x10843ab80e910dd)) (q (w 0x1d0c1a4850b0836 0x1d6425e849b0926 0x162c4308833107a 0x16243b2858f1056) (w 0x19dc250870502be 0x1772199c333058e 0x9fc09381390286 0xb5a1a4c8071386))))) (q (q (q (q (w 0x1b3c5a2821f10b2 0x13cc22285930fae 0xc3435a875b09d2 0x216210fc2010eca) (w 0x2d1416b8277160e 0x57c249850c888b 0x26d432b8349043e 0x1c1415d87590eca)) (q (w 0x874222421f8666 0x12fc24e86cf0542 0x1d6410f861f0a52 0xc343af87050576) (w 0x1b3a10fc33302be 0x21642aa8349897e 0x1f1c16c82d70402 0x57c186875f0eb2))) (q (q (w 0x1552222c21f0666 0x1104249c5c3099a 0x21641a4830d0ebe 0x57c199875905aa) (w 0xcce2468a22861b 0x8041a481bf1501 0x87c22282b3061a 0x2c0bf415f82be)) (q (w 0x87e2ee865682ff 0x87a0afc15f0ecd 0x49c09c81430292 0x57e0af871c843f) (w 0xe3a186c1bf1215 0x3a44cd438f80ee 0x126e01c88f8888b 0x135224ec16b046d)))) (q (q (q (w 0x1643fc44a18702 0x155e0e185568adb 0x10ac3ab84450ced 0x2cea222c41b0842) (w 0xcac25182af019e 0x177604282748947 0x8d416c82b310e9 0x1ad60c385568caf)) (q (w 0x21622b6c1870ad9 0x195e38e82db0cae 0x48240fc04d13e9 0x70c0fd490b809e) (w 0x7ea4eac8fb1337 0x2b260e18a2380b2 0x1f6c2d5895d0e85 0x10a42138757071a))) (q (q (w 0xe0403c841b0842 0x2bbc26a84d70a1e 0x57c3ad87330ec6 0xe363b287670eb2) (w 0x25764c884cb13a9 0x1a5c10e85dd102d 0x6a401c805b0542 0x15f415d81f903fa)) (q (w 0x2d143b389c30b12 0x141a2eec71d0eb2 0x9bc13b82931002 0x85410888670462) (w 0x16343e287650bba 0x1d645a287671386 0x12b440545dd8e3a 0x202c0fb83729017)))))) (q (q (q (q (q (w 0x17740bb846f05ee 0x22bc3af85db02be 0x21841c6895d0892 0x270c2c488c50b16) (w 0x1d645a287670576 0x13f4287446f8e3a 0x23e43ab89cd0842 0x11bc2ab880b03ee)) (q (w 0x257422488af0eca 0x23142c58861071a 0x1d9c15d89c30b12 0x11be38e8759168a) (w 0x133a27ec2150319 0x11bc2ab84fd1456 0x257422488af095a 0x23142c58861071a))) (q (q (w 0x1d9c15d89c30b12 0x11be38e8759168a 0x10ac3ab89370ced 0x11bc288841b0842) (w 0xe344ae8449115e 0x16242c588c510c2 0x2d143b382bb1386 0x101a237c71d0eb2)) (q (w 0xcfc3ab8959071e 0x12b41a884a90656 0xe3e3b387590eb6 0x2cdc25184cb1101) (w 0xfdc1c785110566 0x22bc222843f07e6 0x1d645a287650ece 0x15321c7c1c10e3a)))) (q (q (q (w 0x20ac1c744a3868a 0x162c2c7883310c2 0x2d1422486570b12 0x11bc382871d0eb2) (w 0x2cc44ea438f89a2 0x1c140e0838f09fb 0x267c155438f88de 0x23342c482b3118a)) (q (w 0x11142b6885905aa 0x1c743ac8b4502be 0x2bbc23787050382 0x11343b387630eca) (w 0x248c1c6454d871e 0x20f44628861100a 0x216416a85890b16 0x1d940bb81870dd6))) (q (q (w 0x1c140e0871d0eb2 0xb563b3838f08de 0xb540fc82171575 0x1d64226854d0e86) (w 0xe3c23787050382 0x15364d0858a85ab 0x2ce425382d9095a 0x7041c78aef05aa)) (q (w 0x1d645a2846f0e0a 0xb563b2871d0ece 0x1b3c22484c30ebd 0x13143a1438f85aa) (w 0x11bc1c787b488df 0xe321c7c2d50d9e 0x16242c588c510c2 0x1c7415d89c3071b))))) (q (q (q (q (w 0x12cc52c446f8ece 0x11bc10f827f044a 0x1c743ac815f0576 0x1d8c3b28aef0922) (w 0x2ad210fc767071e 0x1c743b385ff0b22 0x714155446f8eb2 0xacc23784d7043a)) (q (w 0x13143a184451622 0x2bbc10f87050f8e 0xb54367838f0ec6 0x1c743b3875902be) (w 0x12ec3af421f8eca 0xe3e10f82d58ec2 0xdca222c02d1409 0x2b02237c1ff08ee))) (q (q (w 0x29641808337043a 0x1bac42c8479140a 0x224c2378177099a 0x111402c81ff03f6) (w 0x1d9c38e82bb0eba 0x2092259c705071e 0xe0424b8415019e 0x108426a850d0eae)) (q (w 0x2c4446288610836 0x1d8c57785890b16 0x1d0c5a284b31386 0xaec25f84bd0d9e) (w 0x1c743ac815f0e0a 0x1d9c10f87610eca 0x6fc02c846e8967 0x219c11982b088df)))) (q (q (q (w 0x22d40df82110fda 0x12f43a1846f0666 0xe3c259821f0ec2 0xe3e10f87610692) (w 0x135c10e81bf0789 0x2bbc3b184b302be 0x24a21c7c38f0eca 0xb1c33b846f81ca)) (q (w 0x17fc2c882d90566 0x12cc3e38767071e 0x1b6a1c7c7590e3a 0x1d0a259c18704ee) (w 0x87c3b0838f097a 0x87e10f87610692 0xd261008ac90ec1 0xe3e10084451445))) (q (q (w 0x12f43b0844912b9 0x87c1c78743115e 0x1c7415d838c871f 0x155445744458ece) (w 0xb5c42c83490aaf 0x87c1008761088a 0x1d645a287670576 0x28643ab44458e3a)) (q (w 0xe0420d8421092e 0x218426a850f0a1a 0x16242c5857d118a 0x1c7415d875902be) (w 0x1d9457787630ece 0x111425d875f0b9e 0x1d9c15d821f0402 0xe3c38e8759168a)))))))) (q (q (q (q (q (q (q (w 0x25ec3a1415f8e0a 0x130c26287610ebe 0x1d0a222c6cf097e 0x13143b0856d903e) (w 0x1b3c1038635097e 0x57e38e821f02be 0x87a1c7c38f0889 0x87c10085570692)) (q (w 0x1d841c682d710b2 0x1d640af87c7071e 0x15b431a43498e3a 0xd243678207098a) (w 0xd2638e8761043e 0x57c15988210ecd 0x123c38e87610692 0x57e10f820102be))) (q (q (w 0x26ea10fc3411409 0x12d459643498a9e 0xe3e02d88f8871b 0x111627285f50735) (w 0x123e28884990815 0x1266430888911b9 0x144a2a7c1771009 0xc4c2ca45578132)) (q (w 0xd4c1d98069000e 0x454089843f0a1e 0x20ac30b80fb01f2 0x160c2be85410a4e) (w 0xb04068842b0546 0x32419280c4800f 0x96612a825901f7 0x243a192c945065d)))) (q (q (q (w 0x243a1a9c5890afa 0xcfc31045418afe 0xa040bc82628adb 0x173e06b851282f3) (w 0x110a2abc0930aad 0x135a2edc51b0b26 0x175c0b3844309da 0x1886021851e8bbb)) (q (w 0x126231acb1f0d2d 0x9c224cc42101b6 0x112454646579012 0x36c42384988db7) (w 0x74c0ed84a88933 0xa8403a85668dd7 0xd40314567854a 0x93c12a826e8eb3))) (q (q (w 0x1d76042827284df 0x1a1a3afc0270dd5 0x1d423b2c68309d2 0x19b23e3c7a3097a) (w 0x15ac116482184fe 0x1eb42108774845b 0xb5c28485048ad7 0x81c47e45098c0e)) (q (w 0x146429d80dc90b3 0x16741a8851081bb 0xf4a29dc27913fa 0x1ca457c2dd05c2) (w 0xe40bb81e703fa 0x1d411641e78402 0x25ac084407582ba 0x164486415d813a))))) (q (q (q (q (w 0x2376210850e845b 0x19d247ec03d102d 0x11243d34923858e 0x24de26084bd0f42) (w 0x6f644e81bd1131 0xb3a4a2c1770ff1 0x81c47e496b845e 0x25ee262874691fb)) (q (w 0x1d444cfc37b0c81 0x1314261874c9343 0x186426087889377 0x1164176845b0e96) (w 0x14f6069853c8c33 0x275621f84211561 0x1a3250cc4210f99 0x280c32649cf939e))) (q (q (w 0x246c3284a0391da 0x244324491b91da 0x198252cc3c7163e 0x108c0b44ab1897a) (w 0x1e8c340873b0d7a 0x14f6211853c956b 0x18aa55dc8b10f21 0x12a2560c64304fe)) (q (w 0x1f4c36c4ac9868a 0x1b3636886cd0dba 0x1b6632284210c6d 0x28ba3e9cac50d51) (w 0x152c5174325864a 0xa940f282d8945f 0x15143d7857f0b12 0x2bbe58686a0958b)))) (q (q (q (w 0x2c463a280d50ce9 0x1ffc0f581ef1049 0x2cb615d80db158a 0x2cde22b84530a01) (w 0x1bb259cc21d11ad 0x26523abc757013a 0x2656285850f06a2 0x1d6259dc8431655)) (q (w 0x2cec16d47598432 0x15ca59fc1391677 0xaba2b9c54703d2 0x13402f4b418372) (w 0x4c02f4b458062 0x1dc41f58ab4968f 0x9402f4ab58f4a 0x94e1298174969b))) (q (q (w 0x41a5a7c02b06bd 0x312217c42f0102 0x23c43d240c580fe 0x272e14a89ca91e3) (w 0x2d46149823111ad 0x77a5a9c3791691 0x77e01a81bb096e 0x17a5a7cb4f0215)) (q (w 0x52c3124b55817a 0xfac2834b578286 0xb2458a4b5984fe 0x20843424b5b8cea) (w 0x1ba413f87529043 0x284c13f8aec96bb 0x2d7e04080c89427 0x136a5b0c1430ce9)))))) (q (q (q (q (q (w 0x1dc25b1c225070e 0xe225b2c7a70842 0x107c30285a705f2 0xe1c204840d083a) (w 0xe26097867085f3 0xcba2d3c4230ce1 0x74c0ba432f8846 0x4bc51785c083a7)) (q (w 0xed4200432f865e 0x28be55a87608803 0x2ad609c81330ca1 0x192609c81490c91) (w 0x2d9e32a83f90ea5 0x1c525b4c76d02e9 0xfe43114b6b87f2 0x10fc5b3837b0c86))) (q (q (w 0x28240eb833c96db 0x199c1fc87ac96df 0x2dae5b5864e96e3 0x1d525b9c42b0d09) (w 0x2b5a5bac6750856 0x2dc25bbc43f0842 0x1eb25b8cb6d0842 0x2dc45bb4b7396e6)) (q (w 0x28be25f8a2e96e3 0x1f0211dc26f0475 0xf421abc42106ae 0xd5c3a24b798ffa) (w 0x10840b443578e06 0x1e8435d87390f3a 0x2a8c4ea4b7b8ede 0x2db45b886d90eee)))) (q (q (q (w 0x2db61ac802e93ab 0xd5e3aa8b6706ad 0x2df638b80db0eed 0xf431b80db0c59) (w 0x18a5bfc1170226 0xc141ef4b818062 0x2e160e284aa9707 0x1a82552caa50e0d)) (q (w 0x34c3834b878986 0x6660cc828e9713 0xa3e21582c11031 0x25564aa87c10cf1) (w 0x10625c5c67d02e9 0x218a475c41711d6 0x15c4fa486381be 0x293e0248a4e971b))) (q (q (w 0x223a3f5c0490fd5 0x22c45944b8f80ae 0x47a458c39901da 0x13145174b9181be) (w 0x296612e8a58945f 0x96a4f9c14f13e5 0x5ac12c425b845e 0x77e10c81de84b3)) (q (w 0x264a56fc25515bd 0x11541a4499388aa 0x23f609a88fc8693 0x1a59ac1351669) (w 0x5ac5794007825e 0x137e22484de95e7 0x14f20efc2cb03bd 0x50c4c2453d825e))))) (q (q (q (q (w 0x75e0eb8174930b 0x28ba50bc0d5142d 0x14a41514a2f8986 0x22bc3994b938b82) (w 0x21e60c08878972b 0x1c1638283eb0e11 0x2e5e3d384bb0f41 0x2e663d184bb0f39)) (q (w 0x2e6e3be84c10e8d 0x18f25cec4c10ea9 0x27d25cfc03f0982 0xfac3b34ba180b2) (w 0x108421f47678f0a 0x1c4425d870e9747 0x19fc25d8680974b 0x1dbc25d8770974f))) (q (q (w 0x2eae210876e9753 0xb045d6c0d10545 0x268e1f189a2975f 0x1d32575c42515d5) (w 0x2e743d04bb1897a 0x2bb41f58b24973b 0x1c1438a4b2590ce 0x2ece21187748e0b)) (q (w 0x2ada5dac181159d 0x2ade54a81fb14f2 0x19a4cdc04b1335 0x19243484bb7806a) (w 0x51c3174bb9956a 0x112c12d84fa828f 0x24ca5ddc23512e6 0x48a0c5c2350316)))) (q (q (q (w 0x13c4b0493380aa 0x2ef61e8815e92c3 0xcb6210832d11b9 0x2e025dfc0e713c5) (w 0x15451d4b818096 0x2f0602481249477 0x19a25e1c0a502bd 0x16ea5e2c0eb01ca)) (q (w 0x106420b83810836 0x51e0a386508b77 0x2f1e0938ae91262 0xf8c1f583dd02bd) (w 0x28409e86509793 0x49c06f81230ce2 0xe243484bcb8046 0x37c05086468713))) (q (q (w 0x10241d48604979b 0x70c5a543a98816 0xcac3fe8a289697 0x169c38f47fd86e2) (w 0x50c09c86688b4f 0x4e434a43898712 0x4e43504a298e36 0x14a42ef4bcf8e4e)) (q (w 0x2f4600a805e8bbf 0xf741ef83950205 0x186e30d89508207 0x2ef24a8c0551005) (w 0x171c1b9885305ee 0x2140508acb087e 0x1b325dec057024a 0x1b4c367843f10be))))))) (q (q (q (q (q (q (w 0x55a366cbbd145e 0x21f443885f70142 0x2a7436646cf837e 0x28da366c6cf1776) (w 0x71415882af14e2 0x1b365dd844d0d9a 0x1ca367c14d15d1 0x28ec43e46d3962e)) (q (w 0x1d4243ec6d3037e 0x168c44d8a2f85f6 0x57c42983cf07a2 0x4944ea80850b8e) (w 0x113443e88fb0f6a 0x1b343678acb13e6 0x8445b4487d9776 0x154459890d0552))) (q (q (w 0x130c368489b837e 0x1b3443e876f1136 0x1a2c5d086a28d9b 0x1a5435084c30976) (w 0x1b3636686a10982 0xe7c17583b515c1 0x15c0c583b59482 0x62e4018951014e)) (q (w 0x1a2e35084c30d15 0x13f443ec4bb0d45 0x1134350868b037e 0x21f227ec6cd0316) (w 0x62c35084fd12e6 0x29c44b5418b8d9a 0x13f60e282b1055e 0x1b3639384bb0e51)))) (q (q (q (w 0x108c0698a7705a9 0x113427e8b99174e 0x12ec3a6489b9776 0xcac1b483750e9e) (w 0x20cc2e6840705ee 0xe1c21f85c710a6 0x25ac2108b9692d7 0xb565cc82d507d6)) (q (w 0x18a4b5cbbb0da6 0x26ec0394a3782a6 0x11740ba890d1477 0x23ec3da8a710552) (w 0x226c4b581c5094e 0x226e5dd844d0316 0x2ea43da84c10e89 0x2eec226889b0ede))) (q (q (w 0x2904568840a9137 0x171c04283811066 0x108c21f853d12b6 0x20c43d3453d81a6) (w 0x13043a788b50402 0x554063495b8976 0xe7c58180170776 0xf7402c822d136e)) (q (w 0x1eec25e80a50e9a 0xf8c366895b0f36 0x6fc5cc8ba70a7a 0x62c08784fd0da6) (w 0x2c0a063c44d1136 0x8440ba418b8096 0x1d3c45a822d09fb 0x6fc25d84c10f1a))))) (q (q (q (q (w 0x8b41088b268a7b 0x1e6c25e874d116a 0x1b4c0df82a90a7a 0x7ec51d40c7818e) (w 0x23ec25583431662 0x2eec22680c7038a 0xaa6261876e818f 0xd0c3a2453d818e)) (q (w 0x6fc5d484c10956 0x1dbc226853d0da2 0x25cc5d4453d818e 0x2a9a063c0c70a7a) (w 0x14f65cb8b990842 0x1e72368c4c30f41 0x226e2d183d1145e 0x130c26287b50e99))) (q (q (w 0x256e3698073089a 0x198429ec28d0a79 0x12ec29e865e92d7 0x14f636680a512d6) (w 0x7ec10089cd172d 0x14f41da80591612 0x31c5d2895b05aa 0xa4c0ba453d8d9a)) (q (w 0x7ec00b82110196 0xeec0c08b090316 0x27dc5e489b9073e 0x1d3c052801780b2) (w 0x12ec260878d0cc2 0x1d324b5c3f907c6 0x1eec25e80a5002e 0xf8c4b587890f36)))) (q (q (q (w 0x256c06382d50a7a 0x1acc06d82f8802f 0xb5626087030ea2 0x26c16a8adb16f5) (w 0x226c042887b1132 0x214c41987c5166e 0x2e845bb85c70b96 0xb56248815f07d6)) (q (w 0xd5c2a58b9f022d 0xbe65bb88990ba2 0xbe43dd84c116cd 0x2e841da8085014a) (w 0x70c0c582d512a2 0x5e063895b002e 0x159c0ad8497134d 0x1b1459b828b039a))) (q (q (w 0x21843e282d70a22 0x273415d85910a52 0x1b342e885c90b96 0xb565cb8421087e) (w 0xb5217cc25d07d6 0x12ec33042d583c2 0x16408143578f76 0x12f43c4874d0207)) (q (w 0x40c3a7453d8976 0x14f43cd878d0982 0xfe41f18357014a 0x2e9417c815f05aa) (w 0x1b4c0f084d104ba 0x1c3a081c017018e 0xbe603982d58986 0x80c0f282050acd)))))) (q (q (q (q (q (w 0x14a415d89c305ae 0x17443c387270b22 0x14f6210843f0986 0x1a8444dc0571005) (w 0x1314393874d165a 0x14f41f5815f0986 0xbe403984d104ba 0x1ca17cc0c7002e)) (q (w 0x29f217cc2f90da2 0x14f65d081c30316 0xaec100880b0a21 0x1c6c405c421139a) (w 0x202c3d0495b8eaa 0x21844ad84c10e4e 0x2ed2405cb770b92 0x130432a495b842a))) (q (q (w 0x57c5a887bb12d7 0x14f440583eb07f2 0x2be45d081c30316 0xbe44ad880d12ba) (w 0x5e06380170206 0x1ffa063c0390ff9 0x2e843a241038c1a 0x1cc3b78ba90982)) (q (w 0x6040fc42a98552 0x5c1544181842a 0xaa62618072802f 0xbe6555802d14c5) (w 0x2c9a29ec4c30f39 0x183654d8b130976 0x1ff65cc8819172d 0x106c5cc84e91051)))) (q (q (q (w 0x9c20c84170702 0xac410e822f0c1a 0xacc5cb895b037e 0x128c00b86d31252) (w 0x130c393460d802e 0x13142b6874c9017 0x20a6039844d0986 0x1b4a4b9c2bb1031)) (q (w 0x1062414c0171052 0x106c3db49b7868a 0x1ede2528417095a 0x28be226895d0d99) (w 0x12ec26083410e9d 0x12f41a0874c94ef 0x106c20b8a770f36 0x2e5c5d282bb0ffa))) (q (q (w 0x1c3c26087028ffb 0x13a41a287b694ef 0x2a9e5d087508f6f 0x11343db879d0982) (w 0x1d523dbca2f0ffa 0x1edc3d084c11742 0x1d3a3dbca2f0ffa 0x1ff625d84c1140a)) (q (w 0x5c30687b71051 0x12f4502874c8f6f 0x235a568c7fd0f36 0x162414988c514b6) (w 0x84417689c302ea 0xd040fd83090402 0x2b444ad8027005a 0x2945e483df0702))))) (q (q (q (q (w 0x2e945cc8b9706ae 0xfac1fc815f1696 0x20a451787b707c6 0xbb6306844d002e) (w 0x18360398345162d 0x8c442982450cad 0x8444e181750b12 0x112c3668b970402)) (q (w 0xd140fd8a770c32 0x256c013802d0682 0x57c1f5860d02be 0x105c1c083991776) (w 0x91600b82ed082a 0x207c43b82070c79 0xcfc48f815f07d6 0x1c3c3d0874d0576))) (q (q (w 0x130c2628b170e4e 0x9145dd841b00e6 0x270a306c01705da 0x29dc3668b970402) (w 0xb41a0834503f6 0x10fc2e88591004e 0x5c20c841b1776 0x57c05283568c33)) (q (w 0xfac1fc89b71792 0x1e6a1abc0170c32 0x195e3fe86199762 0xa4c28882bb0ca1) (w 0x13742548271095a 0x20344ae81c315f2 0x6f456e808d0cae 0xf2c17b837514ee)))) (q (q (w 0x172443d885310c2 0x16ec21f80850b8e 0x103c0af895b07d6 0x18341ab83810732) (w 0xbb4122841b1776 0x13043a74017802e 0x1fb4122c6190976 0xd5e43e86a085db)) (w 0x249a176c2ed002d 0x103e01580230052 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,2535548817783202240660741470543901),(6,846849518089030855946956030024),(11,8486326517308718850080),(12,1490998),(14,12215115830),(27,7563957791726800871560),(32,927828394320977935),(48,4464548965583463874585),(57,1425454),(58,34456821090472030252523526),(65,14832607381),(84,1026942225236975816),(89,8486475169637500305608),(98,55617266144289887205113992),(99,62565268868843076396990479),(110,222849156487367541195838472198),(122,113812742193227),(125,55616786528941771532173456),(127,66800604784014498437742734),(128,995399433578709153),(129,225329872859625162811017216014),(132,10551929453568162258970),(148,10551785325185745502233),(155,10604380193),(163,684626314707599393),(174,26296202859679909463449626),(175,1753174),(179,14905419600110310195234),(180,1282437145588709876344517400990511179273355296),(188,11437526291494759424041),(191,10847144907794660253719),(192,100617059385513),(196,1040455772025569454),(197,11745443985),(204,2129900615736198756450881027457048),(206,12416573609),(210,1040440377856114857),(211,70124486732194071539032209),(213,6863017558368784269427),(215,1342130966160048171),(216,1342130966965354539),(219,1058442681200779430),(222,133604488495134),(232,123615100291544634567647238),(233,1026919682966642856),(235,1067478468093370536),(239,1058448728380383377),(243,3288653839),(262,247603725700719154157431570448),(271,14698537135),(276,133055538471123),(277,11289920813158069854226),(278,113811198918825),(284,8929066404873313271962),(285,8929075414271926919334),(290,15705358542),(291,114859759342597481028821024),(293,517249969341432039186687935647780430217282),(297,1103507265045233832),(300,6973684499365963677840),(301,8966135536155247419546),(309,102266997989527),(311,103916131229862),(322,11806208973589042167833),(327,309521584070576445756839034909),(340,1425511),(361,1666430276136091730),(362,126456319918127),(370,963220717485135060304172531784),(371,14794739153262386675778),(374,8634112155023800279072),(375,14564376781),(380,73148092724463036754288794),(382,10551929453568162258958),(390,102816284008621),(398,8412710711340798935190),(399,128107534688406),(401,1094503917571219657),(402,264946977058585738679398146062),(403,126456051449903),(406,37783211944481459865616416),(407,32342344752912628957028366),(408,1486246156383649867),(409,127008761045161),(414,1094504467595583690),(420,32947139636544433371283490),(422,32947139645564276338475014),(425,11843327642267988451354),(427,128658296782878),(429,130307833028780),(442,113813011087535),(449,127008761258150),(452,86871888371745),(454,129207314784426),(455,1058466322848276639),(456,12470512453668838203410),(462,133055739773139),(468,57491484122094753617131021208209915930),(474,8929260079450915717270),(479,1094503917571219669),(481,1044962120432017583),(482,113812004290730),(490,977399330801049742),(491,1589839395724034140),(499,122408203798455938494070850),(512,119311374639304),(519,15772016795),(534,2028478672963555933725056765018140),(535,66196547657538609962229900),(538,14832844956),(539,113810192195734),(540,130306960687260),(542,1094503917571203273),(545,194620672491619),(546,1094498968896454834),(547,1621353595046060072),(549,15705358563),(550,16242229475),(551,16242262243),(565,13651113095330674655303),(567,103366643802269),(570,128106460790951),(580,1621353597059530792),(583,7708172341677700124820318760296474),(585,127008761110703),(588,8458542304514273450104985848602655),(589,129207314800655),(590,102266796662953),(592,1666447868389384290),(593,129208053096635),(601,1040432130981044275),(604,130307833176236),(611,1837526928929177646),(612,34760011924705551143452694),(623,1099011915513651410),(629,13872496542212319518776),(634,36272091640008663909163026),(635,13724936101522781667380),(637,133605830852786),(638,1026919682966675624),(644,8357145076113027251948350610014240),(649,1751936541212688390),(650,14698537102),(651,100067437764751),(652,1787965338231652358),(653,14315123789751604543522),(654,2312442300355490579888528234397714),(655,1823994135250616326),(656,1842008533760098310),(657,15089887040847405711394),(658,3449143),(659,3514655),(660,3547451),(661,37782916774058281973399612),(664,3350805),(666,3449113),(667,3514649),(668,3547417),(669,284361177655804617240669902433188085618758873109618722),(670,133056342933551),(671,3416349),(672,15385102504420222361626),(673,1035945575932575944),(676,12214599737),(677,3547423),(678,1445724207648178236),(679,11437733493362508881970),(680,14794739135668052885538),(681,14499591248083033849922),(682,127005875372207),(683,14351864157160289329175),(684,14698537105),(688,15705161775),(689,3383599),(690,113813011087505),(691,52174511276858908223245567086349860904),(693,119854821285981),(694,129207784661199),(695,13893189777),(697,10588683330128273858582),(699,3547447),(700,113812742463633),(702,3383611),(703,3416379),(706,1062978719844098255),(707,16443482301),(712,3547457),(713,3187043),(714,247613398103517356855681761286),(715,1765469334891249710),(716,37783211944482009621430304),(717,1819512530419695662),(718,14942313105852063088706),(719,15052993570294320398402),(720,3187015),(721,12618090910408166268950),(722,3187019),(723,981870487184056384),(724,3187027),(727,2515308503280075497729613917339700),(729,1711502556964552764),(730,3514711),(732,2842945),(733,542278793642921171429886263318),(735,3514715),(737,1044962122311065775),(738,11585118278274758623261),(742,12618090910408166268998),(743,117570471193471488694116358),(745,128655074705455),(746,1418702609883955260),(749,262474119626695491017844785186),(750,549957784193497929607120731413282958934050),(751,130872714015405558066536474),(752,11806208973589243494429),(755,1089973926376063130),(756,111613048217754),(757,1099011913835569335),(758,2454431560583041301546289728946210),(759,1562766664964194318),(760,309521584070535900715876286496),(761,133605831188693),(762,133605831123122),(763,96218677239953),(764,3416435),(765,3449203),(769,27808651491857247890653210),(770,32040223946947669793529928),(773,36574286124867380446691360),(777,1012721393541574235948188950542),(778,123617277192009961460531234),(781,512550096525354522710328467478),(784,122406174417886809864421391),(788,129205234262173),(794,7896026205551489368087),(804,711652310518341665),(818,10201276503),(837,126455515430942),(853,103370795438887662946811991),(858,1058472919918108847),(866,11806479223652350337056),(867,27808651550416138681237526),(870,15705358400),(871,824246153520562329),(872,15436054575),(873,15705358510),(874,777500098112323837167787278395),(875,1562782060006162458),(876,981863890114289680),(877,8966176092743230144678),(880,16926990841650492131713038),(885,129206173704365),(898,117660227149882),(939,8043744286519219970071),(940,779210707002597518),(942,101167352037399),(943,129204495949967),(946,1089956879851757596),(947,117656066662489),(983,3383583),(984,2629919),(985,1445673074652561430),(986,15772434639),(988,133606502392039),(989,126454038577241),(990,11437373169657520209951),(991,1292568831210160160),(992,10551947470165694996502),(993,1292568830941724704),(994,3449209),(995,133056612122738),(996,1094503917638443206),(997,1026940026482163865),(998,284755528881373903497283764246),(999,2892063),(1000,4464580488031405129753),(1001,981871586695684126),(1002,87421510402081),(1003,117269494144196338226946082),(1004,36574286084320138245832736),(1005,1058466873409683663),(1006,824246703410585742),(1007,100615380738099),(1008,127008023109834),(1009,1094495670428688586),(1010,1695942),(1011,1026937277166215368),(1012,15503909071),(1013,111611168940177),(1014,1695899),(1015,127008291610831),(1016,14765744335),(1017,15839617231),(1018,129206509478030),(1019,129758144512043),(1020,1058448728514674830),(1021,86441553801713007995387935),(1023,10551947470165694996494),(1024,117657945710681),(1025,968374535870169230),(1026,11437526296992653131814),(1027,11806479192865622130736),(1028,133605830893746),(1029,15435563055),(1031,10551974489564368805902),(1032,32040297801471359153487878),(1033,2629947),(1034,309514328670813196232205615135),(1035,19647258394216945615552526),(1036,309521584070576447957808676896),(1037,968361891486441614),(1038,1044962121573015718),(1039,15772278929),(1040,819740898450939932),(1041,932341340871843994),(1042,37781330205425513064038426),(1043,87420771991598),(1045,3514721),(1046,2892097),(1047,3121473),(1048,309521584070549411513952895005),(1049,3383643),(1050,29319845736440270149992480),(1051,932333094467453073),(1052,2580767),(1053,87420771762254),(1054,3383607),(1055,36574286156372784414244886),(1056,36574286084320138514333728),(1057,2629943),(1058,19647073926779507122053142),(1059,1414228693312036890),(1060,2810167),(1061,1292563883072208918),(1062,3449175),(1063,2810143),(1064,26599578080272879938953242),(1065,3383639),(1066,1540347076943732806),(1067,2547999),(1068,96718529974000387191210001),(1069,1040432131183337622),(1070,117659958714422),(1071,2892119),(1072,3416445),(1073,113810192195741),(1074,932341891634380959),(1075,963869287847886934),(1076,14315123807345938333762),(1077,98967590600828),(1078,129204361674911),(1079,120960977592474),(1080,96218006151322),(1081,16309330098),(1082,12617998514),(1083,29319845722916825407553568),(1084,8670811988390934077609),(1085,96217939001494),(1087,87420771614784),(1088,1062978718233223343),(1089,932341340804694166),(1090,18136064257745605194104854),(1091,1094504467595583658),(1092,3416411),(1093,2842967),(1094,1094503917571162290),(1095,127008023109774),(1096,13893157039),(1097,1040432130981970062),(1098,1040443126635159694),(1099,963884133134033071),(1100,126457662914590),(1101,968387731620356250),(1102,128656686170142),(1103,85766269542459),(1104,8929061886975671803965),(1105,102816082608270),(1106,927841588460920886),(1107,1053928081825734717),(1108,13824950319),(1109,13825851456),(1110,19647110820264355939139598),(1111,188022327369750),(1112,1094495120403980438),(1113,102816149790879),(1114,113812004274351),(1115,133605831114962),(1116,15704260655),(1117,15704899680),(1118,14631010397),(1119,129206173802669),(1120,11806208971939372072977),(1121,544759813427198308464242081834),(1122,3383667),(1123,3039553),(1124,716158662750707862),(1125,968361341596418201),(1126,37783211921949166198521888),(1127,37783211921949165929889821),(1128,2332704912893443004169322554933270),(1129,3039543),(1130,1544801199621603384),(1131,968375087236792473),(1132,102816753819802),(1133,19647258443769736931311642),(1134,14020088509750865256508),(1135,247607957051759260403119570950),(1136,1693481561117065272),(1137,13872496542762679066649),(1138,86869271273502),(1139,128649974456375),(1140,13651153631026661179442),(1141,986400482137440410),(1142,83567246254135),(1143,1445688469694529562),(1144,1053944579064004651),(1145,122407096840658888262115334),(1146,3121467),(1147,15772434587),(1148,129207314800782),(1149,15772434575),(1150,2398346971400487747601),(1151,1589837195895308344),(1152,96216797241383),(1153,1058448728581857422),(1154,711635265403674654),(1155,13651108582383788974135),(1156,118211393175753),(1157,788217906391629969),(1158,96218677321870),(1159,11585073225236054728730),(1160,133603280773303),(1161,927808051544481870),(1162,1058466323049865370),(1163,1040455769877454919),(1164,1396207697464320022),(1165,10201014327),(1166,972895730905194646),(1167,1094495120404332698),(1168,702630265642000443),(1169,7600761188634916823101),(1170,113813010899103),(1172,103366643802266),(1173,1697892797673570336),(1174,113810192195726),(1175,127000640020519),(1176,87971601793169),(1177,96218006151318),(1178,1094477526070542490),(1179,133605897502799),(1180,1035945575932584136),(1181,1094498968963555482),(1182,129207314800838),(1183,120410617782426),(1184,128656686366774),(1185,133056142303399),(1186,1058448728514478119),(1187,309504657042854804172140847118),(1188,297140974714950986839901093940),(1189,1094477526137757862),(1190,16926990841650492131688462),(1191,11806479192865420607517),(1192,968374536943952026),(1193,134702725243050),(1194,86446239585456102966550550),(1195,1040449725517127830),(1196,12765709902292852490266),(1197,12282355881),(1198,15772434607),(1199,846853145309220565352855535686),(1200,788217356233130129),(1201,113810125037713),(1202,1099011914909311159),(1203,8966176092744169717970),(1204,102815746965565),(1205,113259899052056),(1206,1544752266454679566),(1207,26599578134303431016497166),(1208,1040450275608510671),(1209,2535600816706162261670369016897568),(1210,127008761110697),(1211,1026942225773822109),(1212,720662261774008456),(1213,13825212463),(1214,120410617757883),(1215,1418702609883824188),(1216,12765561280205473407007),(1217,309517654212968340240143351840),(1218,4612122915974116999197),(1219,1855551773738893404),(1220,12618009843415447429145),(1221,36574286084320138514137113),(1222,10551893412126692425745),(1223,13318999627365622546498),(1224,15839617250),(1225,32947139672586426409041964),(1226,7707625169460216035147098670825538),(1227,1765468785135386664),(1228,259998239548003133278107533346),(1229,129204428857489),(1230,120960977617099),(1231,1089950282312065103),(1232,1089984369185931361),(1233,118207567044691),(1234,3039579),(1235,262473513392659557448776220706),(1236,29319845722916825407553565),(1237,129207382007962),(1238,8560329705972183711912),(1239,129207382007965),(1240,972895731106177177),(1241,1666456664415027250),(1242,11806461196059701379097),(1244,1089973376687325334),(1245,15436726319),(1246,127008761372873),(1247,129207784562893),(1248,11806479192865622130720),(1249,11806479192865622065184),(1250,916177787583101432530488442964),(1251,129205167079578),(1252,129207784661197),(1253,65288746528717261354746001),(1254,309514329630174497402702397472),(1255,7600878300365559554063),(1256,1094478076094898330),(1257,9003105606939157643476),(1258,106393515834328600525152288),(1259,129206509478086),(1260,932332544577454225),(1261,1044962122311327951),(1262,87971601817742),(1263,113261911916591),(1264,124829228345221518832894039),(1265,8412701696994047139994),(1266,129208120172751),(1267,127007486197961),(1268,1058472920723677391),(1269,14020088512500852293692),(1270,4612122915974116933661),(1271,13893156879),(1272,1026942225639629000),(1273,10671595665),(1274,15772278926),(1275,14430101705),(1276,129758144315567),(1277,819708462857895969),(1278,122105197422654854925770786),(1279,113261912653878),(1280,120406858768467),(1281,100065759207481),(1282,13893189807),(1283,1058448728716075162),(1284,1094503917571096746),(1285,14020088505352482938909),(1286,1026924631440031901),(1287,851283146058317978),(1288,102816485294234),(1289,6715425585332478287929),(1290,13651153631026661310546),(1291,29319808829438023770046493),(1292,309519770017737215563647942678),(1293,1058449279075868826),(1294,1035927981598785678),(1295,124807925784691),(1296,14020088509751536091179),(1297,113811266068650),(1298,309521584070535900715809177632),(1299,113812742463647),(1300,927828391167115297),(1301,128108541165735),(1302,1040428282691272873),(1304,96218677100583),(1305,69823878784448976383066262),(1306,571996609764109550677930729494),(1307,6493961063209630810252),(1308,103915862761628),(1309,15436726446),(1310,1094498968359354550),(1311,96218408771726),(1312,1035946125889749142),(1313,8966135553749580988598),(1314,1089973926376104090),(1315,1040432681274695830),(1316,118211393011887),(1317,11806208973588706598929),(1318,1040455773166624934),(1319,120407261962385),(1320,8523413693780991590574),(1321,111829918476942290041921591),(1322,11437499272096421175334),(1323,125908511481958),(1324,711652309847171095),(1326,1040450275608436886),(1327,118210788769881),(1328,96718677547955175890878481),(1329,8929210537655118815386),(1330,11585118260682304167978),(1331,981851247072927834),(1332,129207784546474),(1333,12617969311018801094687),(1334,7600896314770914394139),(1335,12987070831177165439005),(1336,129207784284330),(1337,1346612574749343750),(1338,1089970077414260850),(1339,126457663143994),(1340,96768768688283),(1341,837748702038319162),(1342,927843787484176442),(1343,103366643761311),(1344,846779546095444138),(1345,810742502202261534),(1346,98967590600768),(1347,13688047119174080364604),(1348,13825605696),(1349,113259362132032),(1350,1040455773099507878),(1351,1094503917571063974),(1352,1094503917638443174),(1353,8375664084311025746090),(1354,133605361377451),(1355,121510666354899),(1356,113262181089338),(1357,842269349196808334),(1358,119857237205085),(1359,87421577068602),(1360,702645111263797276),(1361,981868288160776281),(1362,981886983817895994),(1363,1090000314184908878),(1364,544750442739634438176733528204),(1365,986391685037899935),(1366,1053921484756230223),(1367,79172891058255),(1368,128653061644312),(1369,1089984367642452046),(1370,83569393541151),(1371,1094495120404119727),(1372,6494015110253986848910),(1373,15369650290),(1374,129207784300717),(1375,120960977551517),(1376,819734301381173264),(1377,990912328639144093),(1378,86742825904327641916506138),(1379,73450914556265487358607560),(1380,129758144454826),(1381,14362542169),(1382,1089954680358510679),(1383,11812593830),(1385,1058472916629209118),(1386,79173159493711),(1387,113259362353249),(1388,927827294809759772),(1391,103916131229846),(1393,13892935822),(1394,702614872478982169),(1395,11812593819),(1396,824246703410593945),(1397,114852565094406981922807837),(1398,98967590600824),(1399,711631420401696798),(1400,53332555817024),(1401,8966171564952333508777),(1402,13651113095330339184727),(1403,1089970077414260853),(1404,124806650757288),(1405,8412557571359201657000),(1406,1058449279075877039),(1407,1099011914909573335),(1408,129207314825403),(1409,96218677125262),(1410,86866720440337),(1411,1040432681274720431),(1412,1695915),(1413,69823878640316744065187990),(1414,1040418382992457758),(1415,11437499272096421175318),(1416,8043708243427744768027),(1417,1053941280395296874),(1418,927840490828922958),(1419,15705358383),(1420,981870484633411611),(1421,3039519),(1422,96768767647783),(1423,963870386016215063),(1424,711654509138894875),(1425,6862891406993494630427),(1426,963869287847886937),(1427,1035926881885814886),(1428,8966144560948835467414),(1429,11437373169657520111647),(1430,37782289463144991374442527),(1431,11806208974138932191257),(1432,129207784317098),(1433,777516413555760094553181634604),(1434,2398328957001978265617),(1436,968375087236587571),(1437,215421213946507966182341214239),(1438,122408351372412926619615298),(1439,240186664156269352916145717279),(1440,103366643785882),(1441,788217906391654545),(1442,932333094333194376),(1443,6235720156976579199116),(1444,123315045737123898500644930),(1445,129207784661167),(1446,770203506942509192),(1447,71334740847996841953042572),(1448,1094492919233421465),(1449,123315045737123898500702274),(1450,48362678168397189192204428),(1451,702640713217089569),(1452,113643491624268673533354039),(1453,62266653421680964301078556),(1454,927841584031473721),(1455,65289853400915678606860438),(1456,7600761173241754034209),(1457,111829881506892948957519927),(1458,1053962166686457949),(1459,927825092632322126),(1460,981883686357368922),(1461,837753100084912186),(1462,8154384211972057055372),(1463,1094503917571096749),(1464,106393072869272050417229856),(1465,85769960824925),(1466,927827291655610446),(1468,12618505269611430862870),(1470,981886981669904411),(1471,708167595791243854139286085654),(1472,792729752423342225),(1473,1040450275608486038),(1474,129207784521915),(1475,126454440779806),(1476,8043618117555973234715),(1477,810742502202245148),(1478,15772278943),(1479,127008023109791),(1480,87971601817750),(1481,1562782060006227994),(1482,188030850195478),(1483,15705358460),(1484,133056612319346),(1485,15436726368),(1486,15436726396),(1488,15772278959),(1489,12987070831177367224352),(1490,128658297012282),(1491,128658296766492),(1492,128658297274458),(1493,8486484127351483146333),(1494,11584825526706189361181),(1495,11585118260681968443421),(1497,981850695974756381),(1498,100617126535337),(1499,6494033124652764766344),(1500,86871619936289),(1503,1026941125121343645),(1504,87421510402193),(1505,100615582834774),(1506,102814739316764),(1507,6752224487987353223201),(1508,945838393240854617),(1509,6752224488537109037089),(1510,6752224488540732620824),(1511,1035914782559707169),(1512,7416311777693990502540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc01189f51375 0xbb420782ed002e 0x5243114017802e 0x28449882ed8296) (w 0x49c08f8127178e 0x18662618bce8c1b 0x188e00b80730c1a 0x48c0a181491799)) (q (w 0x195e09380231796 0xe22311c623002e 0x186403947b781ca 0x10ca30cc0170c46) (w 0x49c5c045f38be6 0x4dc311c2170712 0x5c30686190ffb 0x19c40a0862e8c1b))) (q (q (w 0x54185414196ae 0x4dc10b8ae6901b 0x186400b860d0cae 0x1a7c09c8724802f) (w 0x186610b8b808c1b 0x5c3cf84c30dbd 0x1d4c5d087a48caf 0x1e7c32b84c10976)) (q (w 0x944014657802e 0x1e9217cc2f91556 0xaec24c46df8976 0x1f7c15147258afe) (w 0x1f7e2c7858305ae 0x298a414c1bf0561 0x3b4437487d81e2 0x249e02b851490df)))) (q (q (q (w 0x26de19d80f1082d 0x243a517c8c709a9 0xd0443e4a5b819e 0x18d652c863490fb) (w 0x28724d5c0ed1355 0x112451e4a59837e 0xb8c4084a638166 0x246e48d86e49023)) (q (w 0x1912555c0db0811 0xaec0304ad1807e 0x1ca43d2866115b7 0x28a43a34add8efe) (w 0x1dfc09c87289453 0x2cde09c871e95c3 0x1dd438f8adb0cb1 0x52c3194adb8ed2))) (q (q (w 0x18fa5abc7470e36 0x2cdc34c4b778296 0x2dee57086a2966f 0x2e0639481490cc1) (w 0x1eca51ac2831469 0x10ca597cb2f0116 0x2e425cfc2e905d6 0x2eee0a68bb18146)) (q (w 0xaec3a980610caa 0x10d420d87470e36 0x2dde5bb877e977b 0x10d40a68bb10869) (w 0x2f1c25e8adc978f 0x1ca56ecbbd0836 0x51431c4bbd8ac2 0x2ec4176c2ed0cb6))))) (q (q (q (q (w 0x12f43944bb1824e 0xd743dc83089797 0xf741ef83b70866 0x2e6a184cb9f014e) (w 0xd7441587b916e2 0xedc4e084330b1e 0x2b6c1848a631406 0x2e7c14c841b178e)) (q (w 0x2b6e56e843513e6 0x10d456d89f31761 0x2dc6260872695b7 0xedc219835d0f72) (w 0x2b6c38d830914c6 0x2b6e5cf829915ba 0x129256ec4bd0ea9 0x2a4219835d126e))) (q (q (w 0x1e9c1848a63076e 0x1e645cf829915ba 0x1c6a054cadb0eaa 0x12f43a243099796) (w 0x162c4e047998ee2 0x1d1c5ae8725126f 0x1c942a2898c94c7 0x36c25e877f0c7e)) (q (w 0x159e2948566931b 0x24da56dcb370ed1 0x1bdc3d2872504fe 0x155453184bd0efe) (w 0x24de2b08073048a 0x1ee4224835d0be5 0x14a442384e28be7 0x10cc30f83b70782)))) (q (q (q (w 0x106c256835d0a22 0x211e5b8871a8f73 0x298e3a284c10edd 0x1b5e06d86d71555) (w 0x26342c587250e8d 0x24dc10082171386 0x2b82392c56100e6 0xc243928a29097a)) (q (w 0xd642544725837a 0x1b5c21987b90352 0x211c1c083b70576 0x36c39285f30166) (w 0x2a45cf841b037a 0x1dc42f9876e8153 0x2a43a284bd0982 0x1d5425e87a68153))) (q (q (w 0x17cc26087a08daf 0x2a43dcc7550dae 0xa040bd82668153 0x12662bf8498926f) (w 0x1c924c6c61711b9 0x100c2f984351776 0x1e640548b9f077a 0x70c03944038be6)) (q (w 0xd744dd84a90e4b 0xef4219824506b2 0x12a2054c4030152 0x2a43dc44038352) (w 0x1ee65c0877e8153 0x1c8433d812d0d35 0x12f43bf43898712 0x85c0fe4add8e8e)))))) (q (q (q (q (q (w 0x212e4258112966f 0x51e17681470e41 0x1e325b0cb610e35 0x1d525b8c74b097a) (w 0x12f438849239246 0x6cc0ba4b818e06 0x2a45c041b38466 0xabc0d982ac9763)) (q (w 0x6cc1658b5a8367 0x6ce079848d01ca 0x12e458a8215099d 0x6cc23782c90596) (w 0x2ab20d9cb71086a 0x2ec456e81b3097a 0x60e0c18ace8367 0x2d6c556c4bd1625))) (q (q (w 0xb2c16480f30306 0x2ec40d9821708de 0x232a0c1cbbd086a 0x60c12241b381c2) (w 0x60c2f98a768307 0x131403940a98152 0xedc1de80b2886b 0x8041598a808167)) (q (w 0xd6444043bd85ae 0x10cc0548a3b06ba 0x2e7c0c185f30166 0x19c419287288153) (w 0x60e1de82da8167 0x1a9a192cb610e8d 0x1a521dec7830272 0x1d4a219c71b115a)))) (q (q (q (w 0x12f43d245f39566 0x23d42e248818ea6 0x23d44f54a3b95d6 0xd9c08a48f58546) (w 0x102c2e0854b1567 0x87446d4aeb86c6 0x61c523827504ee 0x2c4e0fd807291b7)) (q (w 0x18d658f86350d19 0x180a442c2c11109 0x213c1e94b1f81aa 0x15144448408909f) (w 0x28ae51581f896b7 0x2c8e08987c11645 0x41a5b8c03f022d 0x1ec44e04b9f8062))) (q (q (w 0xe44564bb18ffe 0x4525e3c2011126 0x2f2e0688a4b0f62 0x4525e6c34b080d) (w 0x1dc2ca4bd381a2 0x14543b94077874e 0xec40358594874f 0x2f5e14687a897ab)) (q (w 0xb6c5ecc28b0f51 0x2f7621087aa97b7 0x6142468295034d 0x2dc0358112834f) (w 0x27cc320406b810e 0x50c0a586a50d06 0x1d42043c72b0272 0x3ac4e34bdf898a))))) (q (q (q (q (w 0x2f8606d8772938f 0x29d2043c0870f01 0x27943b14be38526 0x2f96210840693cb) (w 0x7fa5f3c5a30e3d 0x9b457d81f90ebe 0x5c390426d837e 0x5c396475f8e5a)) (q (w 0x243454d817497d3 0x22242034beb837e 0x61c2404bed8b62 0x28e651c81fa8903) (w 0xba5f7c84f0231 0xd043f68b0900b2 0x194404886e497e3 0x73c0e482a497e7))) (q (q (w 0x246e501891a97eb 0x1022081c0db0205 0x20e41524a03870e 0x2554591870697ef) (w 0x2c8e0988b2e92ab 0x1c6a0c1c1c10305 0x60c0394b2f96ba 0x1f0e3e1811497f3)) (q (w 0x4525fdcbd105e9 0x90428e4bfd808e 0x2ffe211840a8483 0x153a4ccc1971331) (w 0x145c1b9454f843a 0x144424a840a9803 0x2c3c27f8a528817 0x17042bb809d14d6)))) (q (q (q (w 0xe1c2de85fb109a 0xa9425684029807 0x167a201c2c11416 0x2ffa602c3e507d2) (w 0x92446f4bff81aa 0x2dc0ca80030396 0x45c05c82db00d6 0xdf41bf8868832b)) (q (w 0x92609685e08397 0xb5a0cac19505ad 0xaec30147b38f66 0x17341c38bec8c07) (w 0x1e9c212868091bf 0x1c5413f86fe97db 0x1a9404382fc980f 0x2ad43904c098df2))) (q (q (w 0x302e5038072956b 0x2922606c3550691 0x71411c4c0f814e 0x77425c49c7938e) (w 0x218451082a08973 0x8545164a218afe 0xf444248b0e9823 0x270260ac0911827)) (q (w 0xe4260bcb0f1086 0xe961e883d3074a 0xf4260cc33913c5 0x223c3b14c1b86da) (w 0x307e13f87a8983b 0x12aa60ec09d1839 0x1fe2610c3430386 0x66e0e081fb0336))))))) (q (q (q (q (q (q (w 0x2da253fc1c514fd 0x9c25b4c2950526 0xbf2611c293045e 0x7e2612c09d109e) (w 0x606117818109fa 0x1a6c098c1311569 0x237255acbb90cb6 0x1c72417c2d9105e)) (q (w 0x6fc0c0471d97ce 0x228e02b88a297cf 0x1dea613c7d30d35 0xc140af460d8c1a) (w 0x3c407288bc9853 0x30b60e084a69857 0x2a32617c2350889 0x2441e84a8d830e))) (q (q (w 0x24d2619c3ed1863 0x286438b4c359612 0x2ed65da81749433 0x2aae55584d311b9) (w 0x8d427d80f104b5 0x2d8401685ba84b7 0xfac61182c9010a 0x24d43a987470e86)) (q (w 0x2bca5b0c0f113a2 0x7545b08af9052a 0x3c4224893513a2 0x96c3a98747002e) (w 0x19d4165891083ab 0x9dc14a898515f2 0x12fc039425b8e36 0x96c4a5818713a3)))) (q (q (q (w 0x8d427d84490e9e 0x1d4c3a183eb0eaa 0x27443a74af38e8e 0x30bc4a58449030e) (w 0x75400b8af30526 0x21520eac7530e8e 0x214c2f5885585ee 0x2c542c484e7034a)) (q (w 0xb2c16489b51082 0x8d400b89110566 0xa344c286750292 0x1d0c1f581d50caa) (w 0x1c6c3aa87530e8e 0x1d141cc8ac2834b 0xacc030841b0842 0xa344c286751222))) (q (q (w 0x297a0eac71b07f2 0x13ec13a825b08ee 0x19545a888d7014a 0x1d4c0d2801703aa) (w 0x69611a87470eaa 0x6960d287ed1869 0x75a0eac3eb087d 0x2c409841d788ba)) (q (w 0x8d60dd8a708263 0x150a0d3c21b034d 0x56c4d3425b9272 0x17ae0968bca8a87) (w 0xbe246bc4531331 0xb8403b42f981d6 0x24e60758bea80ef 0x2d5230cc1530c31))))) (q (q (q (q (w 0x115c1d4494b82a6 0x14ee168853a8753 0x45249cc0551271 0x1efe01e82070f7e) (w 0x182a464c0e31191 0x3c4414499987d6 0x2416482868c9053 0x20124d3c82d03a9)) (q (w 0x79c5954a5f9086 0x2bce141860a94e3 0x1aa25aacb191711 0x91c2a84ad195a2) (w 0x169c0594b61840a 0x2ce38f87210e36 0x2e8a2d3c0d315d5 0x17bc20448ff91fe))) (q (q (w 0x1d1406d87028bdf 0x8fc03a4b898d2a 0x49c0858388847f 0xef61de872c9797) (w 0x1b8a5f5c9050d4d 0x9fc4e04c07980e 0x30d62108754985f 0x1c5a61bc18d03f9)) (q (w 0x30e644f866f058e 0x43600d80230219 0x13f261acc350e89 0x13043cf44fd842a) (w 0xe7420c4c3b8ea6 0xaec4c1439d882e 0x30f61a586049307 0x12aa0e7c1cf0691)))) (q (q (q (w 0x2efa0ebc4a503ae 0x21241e94bbf8682 0x8943d5484984d2 0x30fe15282a70576) (w 0x1c4c38481690e0d 0x1a82620c6af0e02 0x18e2621c6f5013a 0x50433d8721027e)) (q (w 0x50604e815e827f 0x1f8a622c85f0795 0x2d4c21f4c47868a 0xa840e3854296a7) (w 0x10b61aa842c9893 0x19ba51dc2251475 0x2c6438380d31642 0x2c865ad81129633))) (q (q (w 0x2d6e33a82b90e35 0xf42625c02706bd 0x31362a3884d06ca 0x313e3c1814b0c85) (w 0x92615c88ef0491 0x23be1ca83fd07b9 0x191c32d81430ca1 0x1bbc0ae869a98a3)) (q (w 0x315626584a898a7 0x16c50e4c57867e 0xe44a286fe98b3 0x203c3e08267128b) (w 0x1cba62dc54b0aee 0xfe462d85d11746 0x22c098891b0e5a 0x37262dc6510dca)))))) (q (q (q (q (q (w 0x1ac1338b0f0012 0x14e42bb880f0226 0x29bc28286110a96 0x1ac438c872f09d2) (w 0x1ae045813107f2 0x203c1338b0f1289 0x2516045854b0aee 0x316c4a285d100d5)) (q (w 0x194448d86e50e5a 0x238c274872e80d7 0xc5c5ea49458c22 0x2dc133800914df) (w 0x15dc40781130172 0xd3c4a2854b0a72 0x1ac438c8723087e 0x2516045813107f2))) (q (q (w 0x15dc40781f104cd 0x1cc4a285d10a96 0x1cb4328808b00d6 0x1f2a035c91b0dca) (w 0x25165c1830513ae 0x17da4bfc97f0549 0x179a2fbc90b0052 0x131443f49d789a2)) (q (w 0x21fe401805500e6 0xaa262dc461108d 0x23ea62dcc5b00b2 0x316e62d87270892) (w 0x1c9c1548059108d 0xc141a1837498bb 0x294e2748a5298bf 0xc8e1df832305e9)))) (q (q (q (w 0x10321dfcb3700e5 0x12fc3944c6181b6 0x319614981d298c7 0x319e3bf84bb0ef9) (w 0x136c26b838714cd 0x1e3c57a875a94cf 0x1d6e22b84510ed6 0x2c9a57ac3eb0795)) (q (w 0x1ec43e04c698986 0x2cb43b74c6b9382 0xa4c0624c6d8d42 0x2006400898a818b) (w 0x29624c5c34313f1 0xd7426749f980b2 0x31be3f6867494b3 0x2a72638cae700e5))) (q (q (w 0x206a639c41b082e 0x52409f8c510092 0x1a0240dc1270712 0x1f8c0af4c759412) (w 0x284449c4c778d06 0x1f7263cc1bf01d6 0x52409f86470092 0x1f7633d81270712)) (q (w 0x31ee15989111871 0x224c63ec9d10d01 0xac01480231412 0x31fe342867b002e) (w 0xd1433a84bd0d01 0x31fc20b8c818682 0x320e33d841b153a 0xdbc642c4bd0ce9))))) (q (q (q (q (w 0x1a0442983cb05ee 0xfac0ea833d0b8e 0x23ac33b838106ba 0x320420b891f0832) (w 0x1a1433d801718fe 0x281433a435d9906 0x31fe25f84bd0cd6 0x2e2c1188b510889)) (q (w 0x1a042248b6f12ea 0x5c030864718fe 0x19c463d86850cf6 0xb3a1aec35d1906) (w 0x2f9c43a830d04de 0x15bc312426f830e 0x19c426288fd0cea 0x2844008646861b))) (q (q (w 0x2141868669014e 0x19c415982cf15be 0x1cc342835d0eca 0x185c615850a859f) (w 0x12a446282af095a 0x110422784d7038a 0x21d410e8afb12ea 0x1d943418687059e)) (q (w 0x19ec00b826f06ba 0x12a2137c67d0d0a 0x31fc34042cf896e 0x9be13781b9059e) (w 0x1f7c33a852717f9 0xc3431280850ab2 0x19a444980730f7e 0x31cc07680cf0046)))) (q (q (q (w 0x1a1433d8017153a 0x19c41378c390cde 0xf7c4a189b8861b 0x1a040af84ab014a) (w 0x31fc1f183eb1542 0x19ec342830d1032 0x30e41ae86830d0e 0xa82186c67104de)) (q (w 0x9dc294815f1672 0x233430f83eb1542 0xa4639850f1032 0x19bc61c830d0352) (w 0xd74341876504de 0x19c4343867b0d0a 0x1a041a1867484df 0x224c03984bf098a))) (q (q (w 0x5c137802d004e 0x30e2137c6850cf6 0x31da186c2b3055e 0x19bc334890f0212) (w 0x31cc06780f101da 0x16243d7857d1902 0x9bc410866d05ae 0x19ec54e841b0ce2)) (q (w 0x30ac2f488ea86bb 0xd741598c39136e 0x19c433d841b153a 0x6fc0e28c7c86bb) (w 0x31ba2b7c6711872 0x3c45e2867915d6 0x30e42b782af019e 0x15be1ae86710566)))))))) (q (q (q (q (q (q (q (w 0x131433f87e90ce9 0x70c34045e98986 0x2b6425e804b1606 0x17a43358a490cea) (w 0x163c41581d502be 0x9bc410856f05ae 0x19ec1ae86850ce2 0x12fc63a867e84df)) (q (w 0x19bc46886830986 0x33c0148bc5010a 0x48c33c88bd00e6 0x19b441085f70242) (w 0x1fac0248a4f0cee 0x4e409f881b0fba 0x19c413781270712 0xe4612426f8cf6))) (q (q (w 0x133423d435d85ee 0x19d4260867e899b 0x67c00b818c8adf 0xb6c53882fc833f) (w 0x18442c8854b0aee 0x214c2c885088bd3 0x231447445098b6e 0x305c2c483c90c4b)) (q (w 0x19a661483728c8f 0x28f457f8587055d 0x4722c3c399082a 0xf6451e411d8092) (w 0x20b44e0466b8312 0x24e40df8a0e8cef 0x33c3ea47659252 0xc146008a4c8fab)))) (q (q (q (w 0x86401a8a368fbb 0x1f7e02d888e806b 0x11123f5c3ed1069 0x112447b481b8462) (w 0x21d61fc88fe9043 0x9a2468c8651101 0x49c04282d91086 0x7fc411888302ee)) (q (w 0x16c44048439102 0x1bec449879e91ff 0x1e9447f88430976 0x1cb446886a70402) (w 0x33c47881a90d4e 0xa7638a829d053e 0x45c089803b0b9d 0x11f624f847c9087))) (q (q (w 0x232a24fc4bf0f45 0x15645ef48cb81c6 0x2b344f248d18dba 0x2ec034807c91e3) (w 0x235c18d84f10172 0x21d4282852f129e 0x1ea41238b61051a 0x1e3c35f82030f56)) (q (w 0x164423087730dba 0x172443085d10a72 0x52421f85cb0f8a 0x2f5c16d431b8e56) (w 0x10fc2e885910636 0x1dcc5ee872b0292 0x1ea218dc6dd0a7a 0x198c18d852f87f2))))) (q (q (q (q (w 0x2f5c395431b91a2 0xebc4c784468a7b 0x10fc3d485050a0e 0x16342c787c51056) (w 0xdfc478853d1182 0x5243c7873d06fa 0xc6c320872b0cc6 0x130c3ce84bf0f46)) (q (w 0x13da223c7510dba 0x14c4300807d130a 0x1a4282859f0b3a 0x2e405d87a90762) (w 0xdf41bf88f1087e 0x440b2878f0e7a 0x20ac2c685350f8a 0x1e74460849f0b1e))) (q (q (w 0x52432087510986 0xc6c4cf84470512 0x4639586dd0cc6 0x1a6180847d06dd) (w 0x1d8a008c0110f01 0xfac3d440bb9706 0x1e8c40f87508513 0xc6e36e84bf098a)) (q (w 0x1b721d8c8d70a05 0x278c4754447893e 0x1134238894300d2 0xe3425584a90fda) (w 0x23e419f893d004a 0xc6c3c087911342 0x25a443b4069888e 0x1eac21089cd1882)))) (q (q (q (w 0x1f84012876307d6 0x1244103878106e2 0x1ea426287510ee6 0x1a4261879d088e) (w 0x1cac043831b0c82 0x25143b1438d8dba 0x205c43b808507d6 0x81c00887810f22)) (q (w 0x130c3ce8447007a 0xc6c32084c50ea2 0x4636e872b010e 0x1d4422383430719) (w 0x1a0c07286dd098a 0x2cb43898011058e 0x1dcc3c087ab0842 0x1cac04380690f52))) (q (q (w 0x2e343a840118dba 0x127c00886a5098a 0x37c43840118dba 0x4418dc14d00d3) (w 0x440c589a0871b 0x3ac3c88764888f 0x80440b44718022 0x66c43c872b0072)) (q (w 0x281c2f382b304da 0x6fc04287911436 0x169c3a8426d8022 0x1a0c4a1842306ea) (w 0x8c07287730ff2 0x9b447b802b01e2 0x11c435280870022 0x224c3ee80ae84db)))))) (q (q (q (q (q (w 0x16422780111732 0x9b400881bf1446 0x440df844708e2 0xdd616c872a84db) (w 0x1e02223c2171341 0xa0c133426d84da 0x127e60f86f888fb 0x29d227bcb4b0021)) (q (w 0x4422783330422 0x2ebc41c8bd28a63 0x179e1b387508a7b 0x1a0c3d5842b0f01) (w 0xdd610083748c03 0x30c236ec8f90ee5 0x1c453943f187e2 0xa941518bf5035e))) (q (q (w 0x16c08a86a48f47 0x127a41cc0110072 0x16243ce82d70aaa 0x804152857d0982) (w 0x1cac00888250576 0x3074089449f8ea2 0x7c5f848759072 0x12541a4401f8022)) (q (w 0x91c288834b039a 0xb5c0c989590842 0x91c00f8772848f 0x162430b883903f6) (w 0x160c2be85270b7e 0x209415d8201054a 0x1afc3c0849f0e56 0x1d8a00fc7ab0022)))) (q (q (q (w 0xa545f142478122 0x28b41278a748693 0x93e00881c1140e 0x313424fc367022d) (w 0x1be41a48a46904b 0x214046809d0cc6 0x9fc59f48398022 0x234600f871290f3)) (q (w 0x1eaa478c24d10b5 0x270438948ff8576 0x24a604380110306 0x9fc37c8555002d) (w 0x24a6008872b1252 0x11d60fe847506e5 0xd84223c4470021 0x1cac45082d89273))) (q (q (w 0x1dcc5ff85c10b22 0x44492832b067e 0x3cc14c8201010e 0x18044d44943888e) (w 0x1cac3b188a10512 0x2e6402d88930fba 0x3cc4a1844f0f8e 0x180614c82010022)) (q (w 0x1f7439582471089 0x7fc44981770df2 0x113c3e38b9900b6 0x91e10080870022) (w 0x1eac4e185b912b1 0xcfc3b9872b010e 0x80400889250656 0x1a0c1c68663048e))))) (q (q (q (q (w 0x21c00f81a90c02 0x27343d54247888e 0xa243958201010e 0x33c4418c0f0ec6) (w 0x442388713048e 0x1f1c02d83a70f8e 0x24e455342478022 0x42123c011048e)) (q (w 0x1540fd438d95ce 0x91c00881c30022 0x219402d8ae2874f 0x4412383a70f8e) (w 0xe9e58487c6848f 0xe9c3e38a230021 0x1dcc47c85e6874f 0xe4481871301b6))) (q (q (w 0x21c00881091812 0x1be41d382470d4a 0x2dc44cd8640888f 0x1d4412386a5010e) (w 0x11c61d3801118be 0x7ec48181a911a1 0x21c00880390222 0x26ba2dcc2470d4a)) (q (w 0x36c341877312ee 0x281a300c79101a2 0x1c4c11cc1c10472 0xc0c2dc81150c02) (w 0x44238808507be 0xe9c12386a5010e 0x133a238c4470ec6 0x29a40ee847388e6)))) (q (q (q (w 0x2bf40e0824f03f2 0x1dca127c3a70022 0x34406d86831832 0x1f2c1ff824f0e26) (w 0x1e4408a880f0cc6 0xe9c12386a5010e 0x11c422387630df2 0x23e45f08874849f)) (q (w 0x240c38985e7010e 0x1a94008824f0072 0x93e37c83a7048e 0xe9c3d589290f51) (w 0x155412787af0b12 0x5c3d4424f8022 0x13dc3b94447849e 0x1a94043827f1762))) (q (q (w 0x1c4c37c87ab048e 0x7a238c7a90072 0x23e40d4877301b6 0x1a94043801103f6) (w 0x13043a883a7048e 0x1caa0fdc24f0f3a 0x113438981fb08e2 0x8e422383a7049e)) (q (w 0xe341d38011088e 0x8e61b2885083f7 0x93e341846f0e25 0x10ec3d589ed1386) (w 0xdd415982010e56 0xe360fd8011010e 0x8040438bdb0e55 0x13fc28543a783f6))))))) (q (q (q (q (q (q (w 0x1eac3c7873d0496 0xe3421f83a7039e 0xdd416d837f06fa 0x1ebc43085890b8e) (w 0x21c35f81150a8a 0x124410082470d4a 0x8f410b86410e56 0x44108821514ea)) (q (w 0xb1c12741cf83f6 0xdd415987ab1386 0x443958201010e 0x67c148424b83f6) (w 0x155c3fc84610196 0x1c4c263807f0af6 0x185434185510a36 0x1afc16382c50576))) (q (q (w 0x440f0878f0e7a 0x8f424882470d4a 0x32e331808504ee 0x93e00882c908dd) (w 0x10ac07c807b0191 0x91c043868302aa 0x1ee0fd8011042e 0x1c41d584ff09e9)) (q (w 0xa8c288850d04be 0x1ec12787130f46 0x78439e86bf0196 0x85453a872b0922) (w 0x9dc1f1803b0422 0x162c430853f0afa 0x44c05a8663010a 0xfc12585890f5e)))) (q (q (q (w 0x7ec00882170c82 0x1a9404381cf0072 0x1cac5ec87ab048e 0x1c447f82a280f7) (w 0x7c0d7855d0a32 0x440f0873d0d7e 0x21c3d781130afa 0xaaa05ac2470d4a)) (q (w 0x554064825904a2 0x91c00881c1049e 0x118412e8a1c8197 0x14842b484c70456) (w 0xadc15180710002 0x1c4c00f80b50352 0x78439e86bf0196 0x85453a823d0922))) (q (q (w 0xfc01d80390422 0xf8c10b8641039e 0x1ebc08980850afa 0x1cac03d82db0b12) (w 0x21c0fd82010022 0x198a000c2470d4a 0x72a000c0010a5e 0x1be43d4855707e6)) (q (w 0x429786630692 0xb6c2c487af0226 0x1e3c39e86bf00f6 0x8443958201010e) (w 0x7ec00882170c82 0x1b72000c2470d4a 0x92a00fc0871746 0x1d4400f85d10b22))))) (q (q (q (q (w 0xe401f80010f56 0x4410b8641039e 0x60fd82470d4a 0x36c3b9833f0dd5) (w 0x440ec8a1b0e26 0x33c0fd82470d4a 0x7d462b401f8002 0x1a9406d877311f2)) (q (w 0x7ec0088001048e 0x7045078a1a8077 0x85453a803b0e26 0x406781fb0022) (w 0x24e40fd4001803e 0x2912000c0010ea2 0x14c400888d9148e 0x9b400081fb1732))) (q (q (w 0xf8c14480ba803f 0xee0008b990f8e 0x1c644781f71499 0x400880590f8d) (w 0x151c4268b7880f7 0x44c067801e816b 0x1d8c41c807b016a 0x44136803b00e2)) (q (w 0x113c12386a5010e 0x2e64298816f0f8e 0x72a00fc00103f6 0xee15d8877084e) (w 0x1afc05a88430f56 0x804043878f0e7a 0x85c320872b0f8e 0xa2400f87130022)))) (q (q (q (w 0x7ec298816f1072 0x45cc82470d4a 0xe447f881680f7 0x1a94043883900f6) (w 0x14c40b78201048e 0x7ec000872b1732 0x1d8a00fc01f0e26 0x1f1c5cc801f00e2)) (q (w 0x440fd8001089e 0x3ac43f40018f02 0x61c62a81f88023 0x1b240e18893004e) (w 0xb41b88308803f 0x1c6a038c01f004a 0x224c3948059097a 0x7e3648071003e))) (q (q (w 0x2c1c2aa823109f9 0x41cc86d480e3 0x295458e82a080f7 0x8942bb8529010f) (w 0x195440f8660816b 0x1a432584c5097e 0x32e54780008177 0x21a207cc4210c05)) (q (w 0x31420b7c41d083e 0xbb432d86490176 0x78c15040bb824e 0x197a0e7c22514aa) (w 0x126400041e392d6 0x18ac01f86e883eb 0x190c01f875283ef 0x8ae22f825283f7)))))) (q (q (q (q (q (w 0x2f4a07ac2f701e9 0xf4068812b17ee 0x8f627280008257 0x288a123c0ed10e1) (w 0x28441578aed03b2 0x30ec116c7ed045a 0x22042398c2c8497 0xabc0ec81dd03f2)) (q (w 0x28441258aed045a 0x3044125422d8382 0x220401181c1045a 0x2f2421f422d80b2) (w 0x214c60d82fc8497 0x2742e885c70a96 0x2224430840a849f 0x1d14596870284a3))) (q (q (w 0x1942129c4c50eaa 0xaec15140bb8176 0x13e426f425981b6 0x9e4624425f92ce) (w 0x6da136c193044a 0x221c00041b78422 0x17cc61a860a8513 0xbb61cc80008523)) (q (w 0x2118c2310001 0x138400042338466 0xdd627180008693 0x113a1c6c4490001) (w 0x1374000439989a2 0xe7e268839e874f 0x21cac3950001 0x13441d04397872e)))) (q (q (q (w 0x102e48f80008743 0x2223c4d10899 0x22dc00044499276 0x113e4b38000889b) (w 0x221ec43d0001 0x17d4000446f8f92 0xcf619e800088e3 0x2239c6d50001)) (q (w 0x290c000449993a6 0x137626889b8898f 0x2270c4d11489 0x13ec00044e39012) (w 0x13d6563800089cb 0x2bda27bcaff0001 0x259400044f989a2 0x13fe51e800089f7))) (q (q (w 0x228cca950001 0x1114000452f9652 0x14c65048000888b 0x20dec1bd0001) (w 0x137c000453f96de 0x8ee268823a89bf 0x21dac4d10769 0x134417c4551956e)) (q (w 0x1576268887c85f3 0x2054c0a90001 0x244400045698fc6 0x16e626885f28af7) (w 0x22f3c9350001 0x2a4400045f3911a 0x180626889c68beb 0x8a20d2c1a50001))))) (q (q (q (q (w 0x21cc000422989a2 0xe76268839c8c07 0x30fa315cc470001 0x206c000464189a2) (w 0x192e45880008c93 0x2191c3230001 0x316c00046639042 0x1a96268875a8d07)) (q (w 0x2335c66b0001 0x161c00046bf91de 0x1c603880008b0f 0x2364c6db0001) (w 0x1344148400184be 0xa465d9878284bf 0x1346322837b0f09 0x13841768abb0ec9))) (q (q (w 0x257236ac0eb12a2 0x1540cd8a9b15f2 0xd1a36dc1bf1422 0x287422c82f10fba) (w 0x1b6c36a8c791166 0xabc07e802f12a2 0x6fc02a80eb10e2 0xabc15880551472)) (q (w 0xa9207ec0eb037e 0x35421282c1091e 0x84c107817485e3 0x84e3ef8308841f) (w 0x1c7c3388a3b0e59 0x1bfc43d80ed01be 0xedc21c434781fa 0xd1420b84190952)))) (q (q (q (w 0x1cbc33885c50e3e 0xede0e180fd0dfe 0x3fe1a280ff082d 0x1c841bd8c5f0e35) (w 0x46c1db89f30c5e 0x33c44286708237 0x15fc08d887100d2 0xd1c04282690ae2)) (q (w 0x3f437f872f044a 0x257208dc86d02ee 0x46e109811b071a 0x84e02a81c31439) (w 0x9ba1a3c0df10f5 0x28c628813b8276 0x49c499812700d2 0x8042ef85d0876f))) (q (q (w 0x2c3a21cc877087e 0x1dd2247c589107a 0xa822efc76907d6 0x217c2e645d58baa) (w 0x1b5621183eb03aa 0x13a44f5842d0a19 0x14340e68522885b 0x7660ec82cc8db7)) (q (w 0xb3637789fb0dc9 0xdd212ac255052d 0x246c0ca4297843a 0x246c4e041958dca) (w 0x260a36ec2cd0dca 0xd6c26746eb895a 0xd6e029837108ea 0x1c2223acc4f0e59))))))))) (q (q (q (q (q (q (q (q (w 0x1be637f866f0286 0x1c4e30885071101 0x1dd20dac1b51445 0x24ac28140d581aa) (w 0x2cbc3a9871b0e57 0x1cae13f872a8e7b 0x98a06ac0d50d09 0x2eda0bfc26502fe)) (q (w 0x2b9439042198432 0x131a09dc0bb0276 0x14642c3475181e2 0x26742b445878ea2) (w 0x139c14b475185da 0x1b8c16085990546 0x10c433686fd059a 0x1a340898085063a))) (q (q (w 0x152c17680cf003a 0x1bbc21f85d10a52 0x106c1f182cd0de6 0x1b7437e42978ea2) (w 0x1b8c14b893f0f96 0x10fc2e8859105da 0xf8c16686f30dde 0x193214bc7510836)) (q (w 0x14bc3e58085032a 0x1ab4378841106b2 0x14e42a585910dce 0x1bcc377843f0ba2) (w 0x1d4420d83e3059a 0xa5c4be801d0d1a 0x1fb4205419585da 0x112c3f68914852f)))) (q (q (q (w 0x6542c382ed12e2 0xa8e26086f4832b 0x6543748587071a 0xb0425e86f68583) (w 0x16520cac1950dd2 0x1bf2160c0950136 0xde41a782c1084e 0x1b9c35686f103aa)) (q (w 0xb060ca815f059a 0x113424182eb09e9 0xe0426f84e70a02 0x172c42987c50796) (w 0x1bec42e82c10b8e 0xd840ca815f071a 0x622160c6ef0546 0x11c426f822b157a))) (q (q (w 0x272424582f5072e 0xe34065846f0342 0xb0417b82fb0dea 0x6860ca815f0de6) (w 0x9a41338225180d 0x29544698b628583 0xc765438a5285f7 0x1382043c225010d)) (q (w 0xd4c525435981d6 0x2b741f588808823 0x11be1c38988889b 0x2c522c3c56b0f05) (w 0xb5a2cac215155a 0x61c451464d84fe 0x13a4470435986b2 0x2fb42128c848cdb))))) (q (q (q (q (w 0x12f449144258dae 0x248439746dd914e 0x269c32647519872 0x1e3461680728eb7) (w 0x117422c84bb0986 0x1dce10e83488ec7 0x16123c0c83d14a9 0x31a22c2c45d08b2)) (q (w 0x116c22c8073135a 0x1e3e0b8817302da 0x1d8c17b84790f11 0x11642ba85b50796) (w 0x232432e479188b6 0x1ef404280910d3e 0x261433e879104ca 0x1dec5428a13164a))) (q (q (w 0x2aec1c08603043a 0x5cc0b884f710ce 0x117c27d86f302da 0x27443c6479188b2) (w 0x1e342c2874a8f3b 0x161603989d1098a 0x1e8e2e18763164d 0x5b422d84590b0a)) (q (w 0x14123d4c17302e2 0x2c943068a830bd2 0x1d2c4ed835910ce 0x1e343b184bd0f12) (w 0x117422d8459185a 0x1e4427c87950de6 0x5cc5428a1310d6 0x16140b887a902da)))) (q (q (q (w 0x2a0c0bb8b2a8b0b 0xd6441e847b10ce 0x16542c4878913b6 0x18ec0a582db0ec6) (w 0x2a1422d8201042e 0x1dec0b8817302da 0x133c22e8459185a 0x974509845d08b6)) (q (w 0x5c40b9816d150a 0xd643d186f286b3 0x5c40b6845b08b2 0x2c9446f435982e6) (w 0x75c52b832b10ce 0x2744262878d0e96 0x5cc3c4847905ee 0x116c0b8816d08b2))) (q (q (w 0x130c039877b0842 0x5b443585850eda 0xd64039817302e2 0x1d2c4ed89f886b3) (w 0x1e3c616878d097a 0x16141ac84fb0932 0x116c179845f08b2 0x53441142f388ba)) (q (w 0x36c33e865d0d3e 0x3e458f8061019e 0xcac19f876d0842 0x1d2c25381d70352) (w 0x116425d84c10f1a 0x2a1415d877b08ba 0x1c340b8817302da 0x5c40b6886b05e6)))))) (q (q (q (q (q (w 0x3e6154879502e6 0x116422e89910f39 0x5cc11b86028553 0x1e343fb82a086b3) (w 0x29542b88a210afe 0x284c1ac84f9044a 0x5dc15485c30de6 0x116407c878908f6)) (q (w 0x1c3415d845d08b6 0x5b44358a8505e6 0x4da07cc17302e2 0x164345416d809a) (w 0x2c341ce83a082e3 0x1f84013802313a2 0x5c602c802702e2 0x5ce0b889f506ad))) (q (q (w 0xe6c154c2eb112d 0xbcc4e88b0c85e7 0xf3a0b9c1730742 0x5c41b842f391aa) (w 0xdca0b9c1730682 0x5c60b983d902e2 0x3e44fb87e706dd 0xd661a18b1682e7)) (q (w 0x1166010802b020d 0xdc41e9803912d9 0x57c1a082f70702 0xc845a2813688b7) (w 0x116c0938389177e 0xf640b8808501f2 0x54c5cf43218fca 0x116c0d2895488b7)))) (q (q (q (w 0x11761b08113019e 0x2b8222fc3610349 0xa4298889313a2 0x49c1c4845908b6) (w 0xf4c2db854b08ba 0xe0417b83bb009a 0xe6c175830b02be 0x2dfa1e9ca970742)) (q (w 0x11760af8073109e 0x7f44ad8c6500e1 0x117402c8893030e 0x3e409b82f70702) (w 0xbac18583d308be 0x214190839b0742 0x1f941ec80ab02e2 0x1d9c3d64171815e))) (q (q (w 0x1d4461c86fe8617 0xf4e1f588348643 0x116609384590711 0x159419b802117f5) (w 0x1f92026c0f9009a 0x57a0b8c17107b2 0xe6a19bc171014e 0xf32154c2a90a2a)) (q (w 0x214c1b982f71596 0x117602b83810b12 0x48401083bb1551 0x1fb41b8839b152e) (w 0xb641598057124e 0x1740a5820708ba 0x22f44ec86d88043 0xf3442985c7087e))))) (q (q (q (q (w 0x48417b81270cca 0x21449387ed06e6 0x15c19b80a10702 0xaa403943bb82e2) (w 0xcdc05080850042 0xeec0b880a700ae 0x1c7c57887ea8043 0xdc41c0832b0682)) (q (w 0x17401081470ca2 0x5c405080570776 0x225c45d4021866e 0xd041a1839b05d6) (w 0xdc40b88021014e 0xd840b880211076 0x1fa41ac80728043 0x2b40b883d9144e))) (q (q (w 0x1dcc42442a98042 0x1f940bb82f708ee 0xee41c081ff003a 0xf4a19bc02d00ae) (w 0x1dc434087a50846 0x96c19b88bb13a2 0xe040428121029a 0xe84010815f0656)) (q (w 0xac02b839b05d6 0xd0c0b882a90146 0x5c402b83710682 0x96e02b892c8043) (w 0x86010812702e2 0x2db4085417187b6 0x13a418540338066 0xbd2154c5030a0e)))) (q (q (q (w 0x3e43e542f581f2 0xe8607c844e866f 0x25da0bac0f902e9 0x3e451943b981f2) (w 0xf3607c89f08777 0x2c2a1e9c0f915f5 0x3e429743db81f2 0x117607c89e2889f)) (q (w 0x74a22fc0f91419 0x3e45da41d381f2 0x60607c818088f3 0x13f2253c0f9177d) (w 0x3e419144f981f2 0x13ee07c87648647 0x1c2000c0f90001 0x3e4107407181f2))) (q (q (w 0x83e12684e281f3 0x2e223ec09108f9 0x13f61a780b714de 0x1cc4e884c315dd) (w 0xb841718a148a5f 0x161625e87308acb 0x274427c81bf1459 0x13e40da45958466)) (q (w 0x180e3f487328bd3 0x16540ba85e913a1 0x16122cac5850466 0x16544e881bf078a) (w 0x14141f58602878b 0x13a42b288c50c0e 0x1cfc39b874104fe 0x1cda2cac5850e32))))))) (q (q (q (q (q (q (w 0xb7404e86c70842 0xf122f4c2e105be 0xfac39f43c58b2a 0x19cc39b8735142e) (w 0x194c093814d01da 0x21404888830246 0x274402d870105c2 0x1cd22cac585078a)) (q (w 0xb7c067840d01da 0x1784339460d85c2 0x1c6439f814d04fe 0x274441181270e02) (w 0x183444180ad0b0a 0x16dc2d885911112 0x274412e8595115e 0x16561e38585078a))) (q (q (w 0x4e4084829b05ad 0xa6e38c87bd0e6e 0x15dc14d827f0e7d 0x22bc2db85910a96) (w 0x1654349829b813a 0x180c1e287010e32 0x117c57e43c58b0a 0x2af4199822a88bf)) (q (w 0xbb41c684df0be6 0x60c4e087008457 0x8ac5f287348307 0x162441988c50aca) (w 0x1cfc3a0827f0306 0x1cec17082df0e32 0x1c62115c737078a 0x30bc39f43338272)))) (q (q (q (w 0x240c38087410e32 0xfc2c88631042e 0x22bc61285b70072 0xccc1158733013a) (w 0x1cec17082dd0e6e 0xa6c3994333878a 0x1cc414dc7190fd2 0x304422f45858666)) (q (w 0x1cec2c287010382 0x8ac399445f878a 0xb744818039184a 0x8ae1e2873b05c2) (w 0x4b4115829b0e01 0x1cc438c845f0ce6 0x231c0c1412d8666 0x1d04144827f0aca))) (q (q (w 0x1cec0e084cb0e7e 0x85c3188135078a 0x1c02096c12d0e32 0x241a096c12d0b0a) (w 0x2e52115c2e105c6 0x36c04e840d1116 0x15b43f487350e66 0x1cec1c682e105be)) (q (w 0x1314398429b878a 0x4b4365829b0667 0xb8416f8c608537 0x46404e860288bf) (w 0x152c11282a703de 0x131439885ff0a52 0xa6c115812d0d96 0x19cc4f383b88233))))) (q (q (q (q (w 0x46406780d1082e 0x1cc422f8735067e 0x8ac2fe85bf098a 0x1b2c1e2873b0536) (w 0x4bc39b4119825a 0x1ccc1dc8c250ce6 0xe41b787e10602 0xb7419f88f9082e)) (q (w 0x8ae1e2873b05c2 0x13dc17a83c10c55 0xa6e1c6843d1392 0x131439880f10455) (w 0x464380812d0d96 0x1cd42f487408233 0x1b2c19986030232 0x153c1a44119825a))) (q (q (w 0x141424184e70bea 0x214c2bb860716b2 0x9fc1f583cb0b6e 0xb7438c873f0e6e) (w 0xf1439d838d05c2 0x1fa4398412d8e66 0x3f436584c50457 0x3f608c8693025a)) (q (w 0x6a461787d50549 0xa2405185910a52 0x101c25686530b82 0xaec210852b00c2) (w 0x1c6439f87370e82 0x46434982e105be 0x1cec1c684c70e6a 0x3f4380825d078a)))) (q (q (q (w 0xedc0c140fd825a 0x1fa439884c50d96 0x181c28283eb0e66 0x13a42ff88c50b22) (w 0x1cdc3a0827f0aca 0x1a4c07e87190e7e 0x3f61e2873b0232 0x13043658ba10e61)) (q (w 0xb7c5f241198986 0x24241dc412d85c2 0xede176833f0fb6 0x1ce408c84bb0e75) (w 0x294207ec0fd0233 0xb7457a43c1871a 0xe3461042dd85c2 0x10f64e8873a878b))) (q (q (w 0x1cea14bc341052d 0x130425e87390a62 0x12f439d402b8056 0x1464015840b068a) (w 0x192a015c2970e62 0x62c3184297814e 0x105c21e802d06f6 0x1cdc43780ed0e62)) (q (w 0x28446444f79356 0x50c0a486730ca6 0x14ae07e86e70e32 0x153e16e885f03a9) (w 0x13dc20d852b0e7e 0x13de01587330e6e 0xfac38c85090e81 0x1b9a295c2dd0a9e)))))) (q (q (q (q (q (w 0x1c42b2c0fd002e 0x1ccc09c852b04ee 0x1cdc27b86930056 0x161607e86e70e32) (w 0x1b2c26287f10e61 0x1ccc2a7841b0b0a 0x13dc34981390056 0xae39f87370e32)) (q (w 0x25d4271823102e9 0x1b2c1c68071157a 0x1b9c25e84c50e76 0xb72118c73101fa) (w 0x1d0439b812d1116 0x1ccc39f802b0e6a 0x1cfa015c2310fd2 0xae39b802b0aca))) (q (q (w 0x1cec365818710d9 0x130425e84c50e72 0x1ce2118c0fd0dce 0x1cec25d89d11126) (w 0x1cc402b8b8d1612 0x8c607e86e70462 0x1cfa0a7c14f1215 0x2eb216ec73305ba)) (q (w 0x223c16e44f78572 0x40c2de8039109a 0x4e417082df08be 0x1cdc38c82310d26) (w 0x279c22e42df8232 0x45433980cf08bf 0x16dc2a5849b17a6 0x1cd419f89e905ba)))) (q (q (q (w 0x8c4349813905be 0x1c0408c87370e32 0x126e1a2845c85bf 0x157216fc2df0665) (w 0x1cc419f802b0fc2 0xb7e16f8119098a 0xb72199c7e90231 0xccc3a0812d1116)) (q (w 0xb7c39a84c50e62 0x4b60f0843d0e6e 0x9dc2fc82d3160d 0x1ccc16e852b0b62) (w 0x12f43988a4d0e7e 0xb8417184910732 0x8c434981390056 0x1b2c0c387370e32))) (q (q (w 0x3f43738119025a 0x85c5b8863085a7 0x4e45238555010a 0x1b9c38c82310d26) (w 0xb7e08c873701fa 0xb7c13b81830e81 0x1c6411886930272 0x1cec09686cb0e6e)) (q (w 0x16d416e822b05a6 0x17fc2fe85910a96 0xb84171821d09b6 0xae08c87370056) (w 0x9dc0e18bc7159d 0xac42d8b07010a 0x1c6411886930272 0x3f437381870e6e))))) (q (q (q (q (w 0x1cec08c812d0d96 0xe6c1d0402b85a6 0xcd417a40fd85d6 0xe343da41198602) (w 0x141427688d6825b 0x28440ba41838a0e 0x66e0e0819b1536 0x2caa0e0c33f0815)) (q (w 0x15dc0848269047e 0x2e8a115c02b0a96 0x16ba118c42107ae 0x8fe015841f083a) (w 0x2302169c38d09c9 0xc8c52e4145828a 0xe541ee42dd85ea 0xcf216ec32305ba))) (q (q (w 0xb74534802d096a 0x15cc456402d871a 0x215c08942dd822e 0xc7c40e42df84ca) (w 0xac42181ca85c3 0xbae3e781d485c7 0xee218fc5e50911 0x24f2199c067002a)) (q (w 0x178219ac8f906ba 0x9f40a2433d891e 0x19343d882fc828b 0xe56128854486bb) (w 0x10fc5d18243047d 0xc3c3e285c70a0a 0x21440ae85470f5e 0xc5411f41098212)))) (q (q (q (w 0x141c21f8ba30486 0x1ebc3e285c70a0a 0x57608982df0a8e 0x147a1cdc02b07cd) (w 0xac29043d78056 0x10f6015861287cf 0x1672173c02b05cd 0xac434448f8056)) (q (w 0x13b6015859e89cb 0x144a28fc02b0aa5 0xac4a445138056 0x14ae01588f28a43) (w 0x7420b4c02b02d1 0xac2f641d18056 0x154e01589928a9f 0x2d222b2c02b1679))) (q (q (w 0xac00345738056 0x16160158620800f 0x173a2abc02b0aad 0xac29d45958056) (w 0x37601580dc8a77 0x1d22cec02b1329 0xac5ea40758056 0x16be0158c048b3f)) (q (w 0x2d4a0e5c02b0395 0xac42145b18056 0xee015803a8b6b 0x10b20b7c02b02dd) (w 0xac27e442d8056 0x13ee07584fa8057 0x171c05b80f7087d 0x4a42a387af0a6a)))))))) (q (q (q (q (q (q (q (w 0x4e413e808b1646 0x4a64fc807281ef 0x2c6227ec0f316a9 0x3ac3db4535821e) (w 0x4be09785a68b7b 0x145217cc2f90af5 0x81c2f5457b8046 0x274438886810c7e)) (q (w 0x4aa2d3c0730a5e 0x1a4437f8671035a 0xc842d3862f0e52 0x6942988301094e) (w 0x2c242ac892706c2 0x164039803906de 0x190a095c34106e2 0x6b61038639002e))) (q (q (w 0x2c5c3d086eb0951 0x6940d682d50986 0x1d7c0398b0906c2 0xdc402c812b02da) (w 0x105c20d89270ab2 0x1c42095c57b0682 0x6b61a08a0513a2 0x129e1a08a0513a1)) (q (w 0xec14f83c909b5 0x110c0bb877f03e6 0x10f42ca85d909ba 0x1e2c35e815f0136) (w 0x23f404282070f7e 0x23142b187af0576 0x1ca409a8a610b12 0x255c1c981728077)))) (q (q (q (w 0x23f4042803b060a 0xdc401c80570d46 0x129c3d387290576 0x4ac502807308c2) (w 0x18fa01dc1ad0682 0x28142ac803b13a2 0x4ac3f7855d0682 0x4d63f6839c8077)) (q (w 0x145401d80590da5 0x111c3f781348077 0x4ac1a0803b0f6a 0x4ae21588cc8077) (w 0x1ca43888c2f0f49 0x5b209ac7a70dee 0x2c5a0b9c51500ae 0x87c03984470f6a))) (q (q (w 0xd043f083410816 0xbdc61285d2835b 0xe410f807306de 0xec0af81730a2a) (w 0xd0420c8381035a 0x156625f86a2894f 0x15c10f8073094e 0x31140ea44a78a2a)) (q (w 0xcd417b86fb10ba 0x129c297815f06de 0x10641c084170836 0x15c0b981ad073a) (w 0xd0401d821f0a2a 0x157419a86ee8abb 0xe741c084a70a5e 0x5cc0d6815f0832))))) (q (q (q (q (w 0xec1a0851500ae 0x9a201dc57b043e 0xbb420a4057844e 0x89c28984e482e7) (w 0x1fca0d6c26509d6 0x134c132421f896a 0xc82113c27f0a0a 0x2e5a19ac0eb01be)) (q (w 0xa402a8893081e 0xcd420886448683 0x198c10082170e5e 0x1c5c067821315ce) (w 0x1bf406f868701d6 0x1fb436b43358682 0x14c59b4335866a 0xe40ff4341830e))) (q (q (w 0xd4e1a982d88823 0x129e15f8bf50a21 0x20ac1e78a01087d 0x134e2c4858f10a6) (w 0xc5c001841f0b3d 0x20ac05c80b7087e 0x99416f85750a6e 0x13ae04581330dc2)) (q (w 0x203c21f80030055 0x149c41580b90226 0xe04581330a6e 0xecc03e85130a59) (w 0x2e405b800500da 0x1d2002c2430266 0x2420f8315035a 0x1744089880f087e)))) (q (q (q (w 0x1429985390f5e 0x238c28382670486 0x13ac001860f0aea 0xe1fc81330116) (w 0x2d0a002c0b1028d 0x4f41378005024e 0x1ee2002c0b1156a 0x52405888ab103e)) (q (w 0x2c40a3800513a2 0x260938862800b 0xae09f831b026d 0x18cc09f8009026d) (w 0x2ec0158073098a 0xc6c4554009800a 0x1b643183088057 0x52c0368b8d0055))) (q (q (w 0x2ec09b813f0012 0x22aa004c005024e 0x27cc33a402b8bee 0x49c2fb8073098a) (w 0x49c004802b0286 0x1b61c684fe8057 0xac03ec81f0011 0x13143fe80728057)) (q (w 0x1f6015807d1452 0x2c637f81390d1d 0x2de35481390e5d 0x4da05dcaf903ad) (w 0x8540938bb91572 0x4cc02581368267 0x4f60e18ac88267 0x2eaa0d6c46509ad)))))) (q (q (q (q (q (w 0x75e61a8b9d0982 0xa9a10ac8f1148d 0x1932121c8051202 0x5ba1d9c90f1026) (w 0x1b0c3cb83790aae 0x2c74153416f8842 0x11962ba8583100a 0x1c545b58af30c9d)) (q (w 0xd9c2ab811689d7 0x1456293837709ca 0x163c30783b105b5 0x168427243b18a2a) (w 0x1c7c06d86fe8a2b 0x95c12683748a5b 0xa6454f8930849b 0x32e1ec80ca84af))) (q (q (w 0x5e60bc85db09ad 0x23a2299c30305e9 0x2d5a29cc409134a 0x8a41f0455d898a) (w 0x1314514422987be 0x2f3c3be457b80e6 0x2c605887088b3f 0x7f40ff81a303a5)) (q (w 0x7f655f838883a7 0x2e6c24583030651 0x7fe09b8ab5002a 0x130c2cf848b1039) (w 0x17c03380730a2e 0xe2401881270c46 0x97409b8ab5002a 0x8640ba41ff83fe)))) (q (q (q (w 0xb3405280c51396 0x10c419b812703fe 0x4dc55a83b9002a 0x7f61c481fd0076) (w 0xbd205bc0b70f09 0x1fc0ec41ff97a2 0x866018845b0216 0x9c19d842f03fd)) (q (w 0xe2455a81270062 0xe240fe80e7026e 0x49c527814683fb 0x4720ffc1fd1196) (w 0x7fc09d813f0146 0x7f407681fd024e 0x7f62628324823b 0x4fc4b0807300a2))) (q (q (w 0x49c091813b0146 0x27cc0ffc13b0146 0x28c0938b90864b 0x7fe0ff8325028e) (w 0x1ca192c07d0611 0x207c5bd432980a6 0x7fc2cf81370976 0x28a4260859e8677)) (q (w 0x86219dc33b03fe 0xc4033805f0046 0x11042528b7a8433 0x181c46284d7097a) (w 0xf8c26784830a02 0x291c1668225042e 0x2dc27487e11452 0x2dea217c435077a))))) (q (q (q (q (w 0x1ca218c4bd096a 0x13140d4818b8316 0x4dc1de84e912fe 0x106c51480b1016e) (w 0xcec08e87e90152 0xaec56d80db03fe 0x7fc08e80b70162 0x1a6c03e889c8a2f)) (q (w 0x7fc19d87e90a2e 0xc96192872080fb 0x1f619d87e900fa 0xe7c10c80bd07b9) (w 0x18c10b84348433 0x8621cfc1070046 0x474093839f0102 0xc419d87e91452))) (q (q (w 0x1f40ff81370712 0x86610b8072823b 0x14c41cfcb7b097e 0x1164011802900c6) (w 0xc419d8127020e 0x1f40ff81370712 0x3e421a4107823a 0x28a409380bd00ce)) (q (w 0x4dc018833b0fd2 0x7fc1c4810700fe 0x19c0d180cc817b 0x312c03140cd8026) (w 0x3340ba81d903ba 0x2f41ef830305ea 0x4dc018833b024e 0x41c040807f00fa)))) (q (q (q (w 0x2d3a05ec1ff0712 0x540ba82f503b6 0x8c02f80630026 0x1fc04080bd1796) (w 0x4dc018807d020e 0x8e0ff81270712 0x4dc0b6804b0af5 0xb41cf407d83fe)) (q (w 0x11641af40bd826e 0x33609b83890062 0x10c406683cd085d 0x2fc06080c3017a) (w 0x223c02f80631452 0x2c417a803100fa 0xff41ff8389026e 0xcec0ff81270046))) (q (q (w 0x25e2011c1ff156a 0x102c1dc8015004e 0x2ad409380e902e6 0x17e01181370712) (w 0x5d4009821b00cd 0x2a45e582cb0592 0x2ad4093802f02da 0xc401180e500be)) (q (w 0x412017c1370712 0x5d2031c07f0592 0x18c0dc8025168e 0xe2407281370062) (w 0x19e0938023156a 0x20402682ff05e9 0x42c08280330152 0x9c5a381750596))))))) (q (q (q (q (w 0xc40318067005e 0x8c093805f01ca 0xbe09b8389156a 0x8c16580e51681) (w 0x86c01b40338712 0x5d40098127066e 0xe2409b8ab50066 0x3944eb802e806f)) (q (w 0x272a017c0230712 0xcc0ba802f014a 0xdc0938ab5026e 0x2ad41c480e500c6) (w 0x4c5a681270046 0x49c072806302ea 0x4dc1c48ab50046 0xe2409b80310066))) (q (q (w 0x95c2de811e8027 0x49c09d813f0146 0x51a017c0230026 0xbc0d9803393e6) (w 0xf82009c0230026 0x1a02011c3df07aa 0x2dec5bb814313e6 0xbdc609402f8e52)) (q (w 0xf4201bc43b06e6 0x10a42b985af061e 0x17e2bb8264809b 0x1414031c4e90f4d) (w 0x1892033c58d0f8a 0xab41c08607043a 0x13a40748ac30a0a 0x1e9c5b288a7026a)))) (q (q (w 0x974033864d0566 0x19e394802f0836 0x1ca03ec21100e5 0x2c6c52940819536) (w 0x168c3ba40bd8ff6 0x1c840358690817f 0x3061b28c1480d7 0x1ca061c6771745)) (q (w 0x11ac2e640cd8336 0x10841c384e902d2 0x2e8c2e388c510a6 0x213411383ce81f3) (w 0x1c1a082c7c50a4a 0x94c45541079432 0xe044b7410b80e6 0x4d65468072823b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920119418994),(1,164713282907300581937537245383196120678425),(2,6509830169),(3,309515236545769524621889232925),(4,9664471073),(6,846849518089030855946956030024),(8,968376736504078400),(9,1761313),(11,126456119107681),(12,1490998),(14,12215115830),(15,127005874454574),(16,14161666199),(17,968387732626915470),(21,129203287367713),(22,1058472920454709362),(23,128649974784033),(25,87421711745057),(26,779209057466720398),(27,34396654777853945666835569495631126550),(29,1794255),(32,927828394320977935),(38,1010262439826583786834803482646),(43,11437499269896189689875),(47,1950089428668399638),(48,4464548965583463874585),(49,1053908841110855786),(51,4746383463504526401794694638403639),(52,96218006151325),(53,8670789456647290773568),(54,8671010161618616500338),(56,1040432681274695794),(57,1425454),(58,4206118886174890352646),(59,247616118444883924500303011846),(61,777500097263769103972054827067),(62,11879686190),(64,842268248410013742),(65,14832607381),(67,6369444191570174390306302847287351),(84,995415378846400626),(88,102265185058849),(89,579421832443488121039536513038),(90,1072109273214080734491128037431),(91,10604216353),(93,1058456975187476648),(94,2535600816705940878207542775513119),(95,103371200897962114911232022),(96,284752808613758270704017924121),(97,309514329630174497402702463008),(98,55315034689386229911437448),(99,62565268868843076396990479),(101,71032915266511447329529970),(102,1058448727105191982),(106,981870488727281691),(110,27202970916779489044348934),(122,113808983547975),(123,240186966387719739778397323289),(124,170161290366645055612344402610657182367776),(125,55616786528941771532173456),(126,8671010166018542215282),(127,71032472341964206673969294),(128,995399433578709153),(129,27506087995559712257204238),(130,1042382087327481035551121268758),(131,4422025842050874692518251537367062),(132,1349350269887736214376939605601358411091664922),(133,8043708259926861414431),(134,990895282651824271),(140,8671010162719537586375),(141,8523364132191635767351),(142,63774084003459423694667790),(148,1035941726299537454),(149,309520072249075010235386822685),(150,129208120107122),(151,3579082731498452017181),(152,2214846489),(153,788222854126379041),(154,8523413693231168675886),(155,10604380193),(157,10470228001),(158,129758144454831),(159,10470162465),(160,117651435413527),(162,11806208971389616201745),(163,10201727009),(167,788217356501598353),(174,1349350269887736214376938461898709597021224982),(175,1753174),(179,14905419600110310195234),(180,156547503123621811077211596800599508926496),(183,29319882629923467954479127),(184,972895730905170071),(185,990912328974418034),(186,12081004712),(188,276895188119542529707702894009510433681369394770706466),(191,767611684168065468537604784168),(192,6899906540717217235110),(193,62476170258210127769589112657001414690),(196,1040455772025569454),(197,11409694766),(202,986406528108871734),(204,2129900615736198756450881027457048),(206,12416573609),(207,1035919732711039073),(208,581898013867880926772034002967),(210,102816619053134),(211,1040432130579177617),(213,6863017558368784269427),(214,111829918476949987696984103),(215,1342130966160048171),(216,1342130966965354539),(218,113811266068653),(219,129204361732262),(222,113260301795358),(224,8670956121173276180594),(229,1747451637511389201),(231,6369444173129812637842476311650351),(232,15089702383366206349318),(233,833264898855452814),(234,12987052816778924843040),(235,1035947774887862365),(239,1058448728380383377),(241,126457662865432),(243,3288653839),(250,1032479775902164654429017956383),(251,7600878292668978028559),(253,927820696128839695),(254,113260167028769),(262,247603725700719154157431570448),(263,124257230561394),(265,1058472368484507807),(266,1040432131384664214),(268,11879456814),(271,15772278989),(276,981902929555538035),(277,71946777681972486200700469567958466566),(278,102816082419832),(280,37783211994024354503131168),(281,102816485367922),(282,129207784399021),(284,26599578120805276585287706),(285,6973707030560253460595),(286,124258908258418),(287,2515308503280075556285756197109812),(288,2312442301262406305528384630046738),(289,52178486814857015110190098567072727066),(290,15705358542),(291,120408268603551),(292,19647221536763092773609498),(293,106393220434204796455190560),(294,115461137539186),(295,106690950599804599530684447),(296,126035128862779262621941786),(298,103916265455784),(300,94905288935630121780789279),(301,13892845727),(303,4422075361466498960470792552775712),(309,102266997989527),(310,427413762655321143917864083924467887513646),(311,1277980),(322,11806208973589042167833),(324,1062978720179241074),(327,309521584070576445756839034909),(328,119854821253149),(331,986406528176349298),(333,1058472920723677298),(334,8633913962000344662043),(337,126456051654710),(340,13872915380278011953208),(352,93698614028647538784256022),(358,12214255649),(359,129206173671594),(361,1058472918106128498),(362,126456319918127),(366,160949132097927575430135726094),(367,16926990841650492131721238),(368,1040449724912812182),(369,47521929330456864863798118352574136337),(370,963220717485135060304172531784),(371,1805998431794724936),(373,10588976087196683132960),(374,120410953375858),(375,14564376781),(376,940939013525403961419945697309),(377,36573843362474465589395478),(378,14228750536),(380,986391685038006431),(381,284755831075917288663650066470),(382,10551929453568162258958),(388,15705161792),(389,14362312793),(390,765697708895248445),(397,96217939026073),(398,2535600816705977789725482202652727),(399,1837526379173314600),(400,12483526717),(401,1058472920589369458),(402,13824950305),(403,126456051449903),(404,113809185431598),(406,37783211944481459865616416),(407,32342344752912628957028366),(408,1486246156383649867),(409,547235692546736558660801142924),(410,96217939009660),(411,119311441690777),(414,284745856257174233466464870422),(416,1040445325658415249),(419,96217939026070),(420,134155586650226),(422,32947139645564276338475014),(425,284745856294081232413839851546),(427,128658296782878),(428,126457730392111),(429,70729798219254223424815249),(430,299607786041985620508739362830),(442,134154512908402),(449,127008761258150),(452,10604478497),(454,129208120270962),(455,1058466322848276639),(456,12470512453668838203410),(458,86745039725303814443991066),(459,120410819158130),(460,15705333875),(461,14942407690241203429452),(462,986405979695562867),(464,1058472920253874290),(466,846853145309220564801958363154),(467,124808731189362),(468,7018003432872599576237763172302874),(472,6076945634119865726726204709801239073073213589839704366514207),(473,299616248522722925113529073690),(474,8486484176836486152307),(475,8670956121173276205170),(476,121510733349021),(477,8523382168583801094294),(478,10604183585),(479,91269197053998),(480,71032915266509249380204658),(481,1044962120432017583),(482,1058472919918043250),(489,842273747646120104),(491,222653386473478),(493,8523238036351483216022),(499,224852409729030),(504,12618117929805699014681),(512,119311374639304),(513,7708093146764150929878369727389722),(517,986406529451376754),(519,15772016795),(520,96218677297167),(530,1053955572972101723),(534,517249969361716922252418954640481151582236),(537,510079051633395754579089604622),(538,1425487),(539,113810192195734),(540,29079742750146929419105613692732178458),(542,123623216985037856403873806),(545,194620672491619),(546,1017933376915914866),(547,15436898419),(548,1017933926604423282),(549,15705358563),(550,128656685604951),(551,986406526230118514),(557,8117274542246364086417),(558,986399382491603098),(559,8523382164185217736858),(562,8681307118151712408278467210526746),(567,103367400765086945107173401),(568,124259109585010),(569,777500097263769101223275757627),(570,9664659489),(572,824257699667894444),(574,11437526309087280939033),(576,1040455772025577647),(580,1621353597059530792),(583,1824012830304206920),(585,127008761110703),(588,9003029041347177382002),(589,1058466322378367130),(590,102266796662953),(591,1288072926284996630),(592,1666447868389384290),(593,129208053096635),(595,114859537981668596111482906),(601,1040432130981044275),(604,130307833176253),(611,8338914727845095194738),(612,34760011924705551143452694),(614,127008761061542),(616,9664692303),(617,794823699591872109683300106262),(622,837770147146154099),(623,1099007517198532722),(624,842273197621723251),(625,124257230536818),(626,1747451636638908488),(629,460559638075388343017011601440),(630,1837523629186318408),(634,71032952232058840738758770),(635,11584848044704326213661),(636,12081045679),(637,12550791327),(638,981886975428763675),(639,1017928976990388338),(644,849264650346164774728439889952),(649,213857293451270),(650,1472732059369308232),(652,120410953048178),(653,14315123789751604543522),(654,2312442300355490579888528234397714),(655,1769969634775760968),(656,36272091640008665385730100),(657,15089887040847405711394),(658,3449143),(659,3514655),(660,3547451),(661,14942272545964605792262),(662,981886977643372571),(663,95668115750942),(664,1058472919582457970),(665,1040449725651321031),(666,981886983817388059),(667,3514649),(668,309521584070553929409513275418),(669,4237311745521495003114192187113910479922520098),(670,37781108803955435071840270),(671,1058472919582482546),(672,15385102504420222361626),(673,32040223802814887383883816),(676,12214599737),(677,3547423),(678,1445724207648178236),(679,299613227610234533879222730786),(680,986406527706718322),(681,4021867635813772754988),(682,127005875372207),(683,1751930493898842135),(684,128653464035358),(686,113259361722401),(688,15705161775),(689,3383599),(690,14942425704640249831496),(691,71946777714159531832689697108019986472),(692,990912328974811250),(693,119854821285981),(694,129207784661199),(695,126457662898204),(697,15053106169082507141192),(699,3547447),(700,113812742463633),(702,3383611),(703,3416379),(706,14942074387581001416719),(707,14630715485),(712,3547457),(713,3187043),(714,14351832620417824284678),(715,1765469334891249710),(716,37783211944482009621430304),(717,1819512530419695662),(718,940872213068874027727917318216),(719,126454441230369),(720,3187015),(722,3187019),(724,3187027),(727,15052993577442018517068),(728,1010265462141132823407404638240),(729,1711502556964552764),(730,963203790936997240536834424849),(732,113257550340174),(733,542278793642921171429886263318),(735,3514715),(737,1044962122311065775),(738,11585118278274758623261),(745,128655074705455),(746,37783211994004011390222378),(750,549957784193497929607120731413282958934050),(751,119852807954519),(755,842273747041992818),(759,27808651527870649867649038),(760,309521584070535900715876286496),(762,1058473471284396146),(763,96218006151313),(764,3416435),(765,3449203),(768,8670811987840037240947),(770,32040223946947669793529928),(773,36574286124867380446691360),(778,123617277192009961460531234),(780,96217804775569),(781,512550096525354522710328467478),(788,129205234262173),(794,963870386419859479),(800,94904919883651758474739738),(803,3579439765654531617179110517549393493321203744),(804,8338910223695510675570),(805,986406526565662834),(806,11806461178467179749408),(811,15436537953),(817,129208119681138),(820,127007485706326),(821,571996610391591634844800704626),(822,13873000950870357991480),(833,129202213765184),(850,1666451723256750181),(853,103370795438887662946811991),(858,1058472919918108847),(863,968391028141899890),(866,11806479223652350337056),(867,27808651550416138681237526),(868,8671010163818981802098),(870,15705358400),(871,824246153520562329),(872,15436054575),(874,299616249703454172813558284317),(875,15705161852),(877,67964488909673283996701188193312374818),(878,1053955572971872317),(879,15704457319),(892,102265050841121),(898,117660227149882),(905,15939040835254534996024),(910,103371201321300479883870230),(914,15771983918),(917,36574286156377732552253472),(926,62266394847470969388761120),(939,8043744286519219970071),(940,779210707002597518),(941,299610809352780439751368302624),(942,101167352037399),(947,117656066662489),(960,15237528551280588808230),(972,128657491869786),(983,3383583),(985,19647258430245742634549270),(986,15772434639),(989,126454038577241),(990,11437373169657520209951),(991,19647258389713345988214801),(992,10551947470165694996502),(993,19647110820264355939172366),(994,3449209),(998,284755528881373903497283764246),(1000,4464580488031405129753),(1001,981871586695684126),(1003,117269494144196338226946082),(1004,36574286084320138245832736),(1007,1040449725315539103),(1010,1695942),(1012,15503909071),(1014,1695899),(1018,129206509478030),(1021,86441553801713007995387935),(1023,10551947470165694996494),(1024,529884280459922632698105167897),(1025,968374535870169230),(1026,11437526296992653131814),(1027,11806479192865622130736),(1029,15435563055),(1030,8486466153638326837385),(1032,3911169165216524156934),(1034,309514328670813196232205615135),(1035,19647258394216945615552526),(1036,309521584070576447957808676896),(1039,15772278929),(1041,932341340871843994),(1042,3247018813573319352342),(1043,87420771991598),(1044,120409074057391),(1045,3514721),(1046,2892097),(1047,309520072249192106574746091552),(1048,309521584070549411513952895005),(1049,3383643),(1050,29319845736440270149992480),(1051,932333094467453073),(1054,3383607),(1055,36574286156372784414244886),(1056,36574286084320138514333728),(1058,19647073926779507122053142),(1059,15436726336),(1061,16926990787607296603275286),(1062,3449175),(1064,26599578080272879938953242),(1065,3383639),(1066,1540347084392824919),(1068,96718529974000387191210001),(1070,117659958714422),(1072,3416445),(1073,113810192195741),(1078,129204361674911),(1083,29319845722916825407553568),(1084,299610809168213914324107051039),(1085,96217939001494),(1088,15705161848),(1089,932341340804694166),(1092,3416411),(1095,127008023109774),(1096,13893157039),(1097,1040432130981970062),(1098,1040443126635159694),(1099,963884133134033071),(1100,126457662914590),(1101,968387731620356250),(1102,128656686170142),(1103,85766269542459),(1106,927841588460920886),(1108,13824950319),(1110,19647110820264355939139598),(1114,113812004274351),(1116,15704260655),(1117,15704899680),(1118,14631010397),(1119,129206173802669),(1121,544759813427198308464242081834),(1122,3383667),(1124,986375740105891990),(1126,37783211921949166198521888),(1127,37783211921949165929889821),(1129,3039543),(1131,31738066224962816346259490),(1132,102816753819802),(1133,4685689757393953241241532473016346),(1134,14020088509750865256508),(1135,34760011924706101771714630),(1138,86869271273502),(1139,128649974456375),(1140,13651153631026661179442),(1141,986400482137440410),(1142,83567246254135),(1146,309521584070553912365539541018),(1147,15772434587),(1148,129207314800782),(1149,15772434575),(1150,2398346971400487747601),(1154,819742001720664094),(1156,118211393175753),(1158,96218677321870),(1159,11585073225236054728730),(1161,927808051544481870),(1162,1058466323049865370),(1163,1040455769877454919),(1164,1396207697464320022),(1165,12215058489),(1166,972895730905194646),(1169,927827290380312637),(1170,113813010899103),(1171,14698537119),(1175,127000640020519),(1179,11437526317883373985814),(1184,128656686366774),(1187,309504657042854804172140847118),(1189,47455983803686217311174796),(1190,16926990841650492131688462),(1193,134702725243050),(1194,86446239720617418101612566),(1196,12765709902292852490266),(1197,12282355881),(1198,15772434607),(1199,846853145309220565352855535686),(1201,113810125037713),(1209,2535600816706162261670369016897568),(1210,127008761110697),(1213,13825212463),(1215,37783211921946417352228890),(1216,12765561280205473407007),(1217,37782916774043986778521632),(1218,4612122915974116999197),(1219,1855551773738893404),(1221,129758144356527),(1222,15200680130468276559932),(1224,15839617250),(1227,1765468785135386664),(1228,36574286124867380379582496),(1229,129204428857489),(1233,118207567044691),(1237,129207382007967),(1238,8560329705972183711912),(1239,129207382007965),(1240,972895731106177177),(1241,1666456664415027250),(1242,11806461196059701379097),(1245,15436726319),(1246,127008761372873),(1247,129207784562893),(1248,11806479192865622130720),(1249,11806479192865622065184),(1250,916177787583101432530488442964),(1252,129207784661197),(1254,309514329630174497402702397472),(1255,7600878300365559554063),(1256,1425515),(1258,106393515834328600525152288),(1259,842273197286178931),(1260,932332544577454225),(1262,87971601817742),(1263,113261911916591),(1264,124829228345221518832894039),(1268,1058472920723677391),(1269,14020088512500852293692),(1270,4612122915974116933661),(1271,13893156879),(1273,10671595665),(1274,15772278926),(1278,122105197422654854925770786),(1279,113261912653878),(1281,12765664863547799822362),(1285,14020088505352482938909),(1288,102816485294234),(1294,1035927981598785678),(1295,124807925784691),(1296,126035128903319903525101618),(1298,309521584070535900715809177632),(1299,113812742463647),(1300,113260301500449),(1301,8597218666330316988586),(1303,1445719259778662482),(1304,96218677100583),(1306,571996609764109550677863374870),(1311,96218408771726),(1312,1035946125889749142),(1315,1040432681274695830),(1316,118211393011887),(1318,1040455773166624934),(1320,8523413693780991590574),(1321,916113412467674390415538610231),(1322,11437499272096421175334),(1324,127558181560496),(1325,11585253399457786454071),(1327,11843354666614263267366),(1328,96718677547955175890878481),(1329,126458468614234),(1330,11585118260682304167978),(1331,111833681639768119432634418),(1333,12617969311018801094687),(1334,7600896314770914394139),(1339,126457663143994),(1340,96768768688283),(1341,837748702038319162),(1342,927843787484176442),(1343,129205234262175),(1344,846779546095444138),(1348,13825605696),(1349,113259362132032),(1353,8375664084311025746090),(1356,113262181089338),(1361,981868288160776281),(1362,981886983817895994),(1365,517286689366230118061172669833153459150879),(1367,79172891058255),(1368,128653061644312),(1369,1288072926284996634),(1370,10604445729),(1374,129207784300717),(1376,819734301381173264),(1378,86742825904327641916506138),(1381,14362542169),(1383,11812593830),(1384,711647914283884559),(1385,1058472916629209118),(1386,79173159493711),(1387,113259362353249),(1389,119857371365409),(1390,15705161824),(1396,824246703410593945),(1397,3394610780561505247258),(1408,129207314825403),(1410,86866720440337),(1411,1040432681274720431),(1412,1695915),(1415,11437499272096421175318),(1416,8043708243427744768027),(1417,96768432914478),(1418,927840490828922958),(1419,15705358383),(1424,27808651527870649867649046),(1429,11437373169657520111647),(1430,37782289463144991374442527),(1431,113261912113209),(1432,129207784317098),(1433,777516413555760094553181634604),(1434,2398328957001978265617),(1435,96218408689806),(1437,215421213946507966182341214239),(1439,240186664156269352916145717279),(1445,129207784661167),(1452,113643491624268673533354039),(1453,927827290380279867),(1454,927841584031473721),(1455,65289853400915678606860438),(1457,111829881506892948957519927),(1458,1053962166686457949),(1459,927825092632322126),(1460,8043613682685285965914),(1461,837753100084912186),(1465,85769960824925),(1466,927827291655610446),(1469,128653464518689),(1470,981886981669904411),(1472,128656686399546),(1474,129207784521915),(1475,126454440779806),(1476,8043708259925788049435),(1478,15772278943),(1479,127008023109791),(1481,1562782060006227994),(1483,15705358460),(1485,15436726368),(1486,15436726396),(1488,15772278959),(1489,12987070831177367224352),(1490,128658297012282),(1491,128658296766492),(1492,128658297274458),(1496,309512515282083774287235506190),(1501,118208171581593),(1502,15705161902),(1504,87421510402193),(1505,100615582834774),(1510,1558296054712647757),(1511,1035914782559707169),(1524,126456118911040),(1525,100066161795102),(1527,26297162157915291007500302),(1529,819738700904136727),(1532,96722736381093845670412320),(1537,859166961513258265664530341919),(1539,102266795671609),(1541,1058448728715903022),(1542,32947139713105627036581922),(1544,127005338452137),(1547,309519768837001462063827255318),(1553,842273747780182166),(1554,26297162157928485549760526),(1555,119857371389982),(1557,12550627421),(1559,96718677800160054364004384),(1561,12618009843414642122777),(1562,981897974974750798),(1563,8486322025807343845518),(1565,15436726392),(1566,3911160149773885464648),(1569,8486322015906839584791),(1577,450657930411919904025178538010),(1580,8486434619096563007647),(1582,15436210240),(1585,15703998511),(1587,15705358432),(1589,309512515282083774287235506198),(1590,4665493998454194643506903682244640),(1592,11812429870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e4af85a909c9 0x9b2083c1070e11 0x2094381416d85a2 0x41a0cdc09d0e0a) (w 0x41405f41078e0a 0x2fe426871d109a 0x3e419682bb0d61 0x1e7a0d1c3eb09d2)) (q (w 0x12ec37b41b38dbe 0xd5c621809d0373 0x74e0e98a4683b3 0x1c1c38282310e2d) (w 0xbac3fd41db8e12 0x42210dc42103ff 0x3c03b422784fe 0xf445358267061e))) (q (q (w 0x16242848429107a 0xaec617875b0f66 0x55407d400f84fe 0x1a9c4a3864281f7) (w 0x1acc00741558e2a 0x2e0404e88250e92 0x113418488811282 0x54c19941bd837a)) (q (w 0x2740d086e88463 0x3e1f5800e8343 0x74e0c3821503a5 0xe34016826b09c5) (w 0x1c42408383060e 0x243a10ac38d030e 0x1cb437d87ad0576 0x95e04288da84a7)))) (q (q (q (w 0x266a135c53512aa 0x1c4453d826d842e 0x161c57542ad8e12 0xbae05284dc8593) (w 0x15fc63584b304b1 0x1342183c7c10a8a 0xab400f830704da 0x9b625e84c500e6)) (q (w 0x61c136808509b9 0x2baa136c4c500e6 0x9b4187cadd16ca 0x12f41b082ad01b6) (w 0xec2136c4c500e6 0xb0c16283f707e6 0x13a421088cd0c16 0x1c543718c070e2e))) (q (q (w 0x1c2438586af0dfe 0x5bc16f42ad88c2 0x108437e822504fe 0xeca0b7c0db15d6) (w 0x1e1437783338576 0x2baa0b7c0db02de 0x1c84397833b8842 0x36c164816f06bf)) (q (w 0x15520b7c26d055a 0xda45f7426d842e 0x274601840d06d6 0xe1c06d826d059a) (w 0x57c09b80b1077a 0x1cc087816f0026 0x95c183416f898a 0x1b5c12bc0db0576))))) (q (q (q (q (w 0x1cc00f82151702 0x66e0cd815e855b 0x12c22d80311295 0x2a4016837b0c5a) (w 0x14d4001864f0336 0x1084575812f019e 0x1c443718c070e2e 0x1c2438586af0e2a)) (q (w 0x5bc1568073097a 0x1bf2018c361098a 0x13fa025c6ef0676 0x1d9c0bb802d0196) (w 0x1e141c6815d1096 0xb40af40a98f2e 0x2a2097c085013a 0x9fc06d812f18d6))) (q (q (w 0x12f41b0830e8153 0x574054835e82bb 0xc406d82c90096 0xd84262816f055a) (w 0x100405780c88063 0x5d4000807f041e 0x2af407e84f5091a 0x49c55a8b7b071a)) (q (w 0x4dc13683890026 0xd84087816f0062 0xc62628073097a 0x1964551828d0be1) (w 0x104440b404b8eea 0x291c10080850386 0x5760c38b690aaa 0x218421680f304d5)))) (q (q (q (w 0x162c1fd83f50f5e 0xa344e088410b12 0xaec0ae86590096 0x61c0db877709d2) (w 0x3ce3ba87070ed6 0x13f40e885730859 0xecc18c83ab10c2 0x2104466858b0132)) (q (w 0x30bc60b82bb0e56 0x1bb413f877709d2 0x1c1c3b586b701e6 0x43c56d415d8eea) (w 0x5dc065806c82df 0x20f40af8267005a 0x9fc0978589001e 0x85415d86ed0c9a))) (q (q (w 0x5bc0ae87690eee 0x1c1c38f87990eea 0x1cc01886b70ed6 0x57a018c361098a) (w 0x30bc3aa40cb8fd2 0x1c6c38187530dd2 0x6de1758b6682bb 0x151c195884d0d55)) (q (w 0x40e1c387ff0206 0xfac112827f18a5 0x31c08141c390ba 0x36c08781c3018f) (w 0xecc3744103870e 0x1d5408582bb04ae 0x1c6c3818b890ea6 0x10840b4410b821e)))))) (q (q (q (q (q (w 0x57c35787090e0a 0x70e23084910fd2 0x57c210849511bd 0x1c2438281db05ee) (w 0x27440c38481149a 0x13a40e183990e22 0xc408587150e2e 0x2cb412b80728387)) (q (w 0x83e39687ad03b7 0xe1c06d83eb018d 0x1c840ed8784818f 0x31e3f4815f018e) (w 0x9ae39481db0f4d 0x42c0e180c7041d 0x27408340c78062 0x42c37187e902be))) (q (q (w 0x19a2083c0c70062 0x149c3ff87fb0072 0x36c37d82530b06 0x1b9405e872e8387) (w 0x70c3f4815f0206 0xc408580c7020e 0x1dfc1f58850817b 0x1d52063c7a50dee)) (q (w 0x1d1a081c71b03b6 0x4bc3a78251186a 0x2cbc0ae8c6b0b16 0x1d5415d81030dd2) (w 0x43c38d87031712 0x2ea081c0bd0062 0xe341a186490a7e 0x2ee1c689750fd2)))) (q (q (q (w 0x1c44182889113a1 0x41e05e81030176 0x164416d8201159d 0x1c145d1410b830e) (w 0x42c2e8812f8e12 0x274438b807104ee 0x2ec37f8711020e 0x40a083c0bd0206)) (q (w 0x5944cb41c38fd2 0x107c1bf823f0a3e 0x1414283843f083a 0x1e5c3d6830b0f0a) (w 0x42c32285d10c22 0x1c400f827704ae 0x59623081e10682 0x70c0b289d104d5))) (q (q (w 0x2f408180bb020e 0x2d640cb851c820f 0x1f1416282db0f7a 0x36427985910aee) (w 0x26642e885cb0eb6 0x1c1409784210212 0x1abc385815f0e12 0x1b8c60381098e2a)) (q (w 0x41c05e86ff0e2e 0x1eb405486fc82cb 0x1e1411386fc8153 0x15220edc7970616) (w 0x161c0ed8bb112b2 0x1ffc2a288891302 0xdcc1b780390656 0x76c3d6420f81b6))))) (q (q (q (q (w 0x161c1ca87fa83b7 0x1722113c0db0df6 0x1bbc2108ba304a2 0x31aa11fc0db10ba) (w 0x89c11f827f013a 0xbdc06381db0576 0x1c82063c0db041e 0x1b94397872d0436)) (q (w 0x57c063c0c703b7 0x70c1e28165020e 0x2a2107c0bd0206 0x59406381db165a) (w 0x83c03981c302be 0x2a60838103017a 0x2f607983990925 0x6ac03f810d13e9))) (q (q (w 0x287c3da40c78476 0x19e402587e5018e 0x1da440c841b051e 0x57c2ef85f104ee) (w 0x1c1c15d87750fd2 0x12c4e887708097 0x2242025c777017a 0xe4400640bd860a)) (q (w 0xb8c2d085a9012a 0xdf41bf842709ca 0x1adc3b485df03aa 0x2f40af87750ed6) (w 0x16dc2e885890f5e 0x18dc13b810b05ae 0xaec230834100e2 0x1d1402587070eee)))) (q (q (q (w 0x12c05d877113a2 0x2a438f80310e8a 0x1d5c00787688097 0x1bb43bb87e902be) (w 0x1c1c38f87750096 0x2a435b876b0e8a 0x43c514400f8062 0xd0440f88ba8097)) (q (w 0x12c08781370272 0x66204ac00f0062 0x14a42828501094e 0x170430386170446) (w 0xfac50189e10a72 0xe1c09887210842 0x1c8c358801302be 0x1bfc396872f09d2))) (q (q (w 0x9740b780950a5a 0x2a600780310096 0x2a404a80bb18c5 0x43c09b834100e6) (w 0x256018800f0096 0x14c10b875906b5 0x49c40f88bb0153 0x12c04a81390712)) (q (w 0x3c08781370062 0xbc05489d08177 0xe2405d8721103e 0x49c09b804b012a) (w 0x3e0878031001e 0x1ca018c7e90e09 0xfac06540958d6a 0x31e1d181188177))))))) (q (q (q (q (q (q (w 0x16ba065c1d300e5 0x8c44d740f38a46 0xce419b401b8036 0x1fc00a80c908ba) (w 0x1cc1368a7c802b 0x1fe3818709098a 0x32615d8367102d 0x61c56784cb0279)) (q (w 0x175c00583d68207 0x135414f844303e6 0x41e20a838109b2 0x231443089eb0836) (w 0x162c06780d70ac6 0x29843df88fd0b12 0x81c2dc87550576 0x10435987530c66))) (q (q (w 0x43c0818073098a 0x1fc007849108c2 0x41a081c26d0083 0x45440b80cf01ae) (w 0x23142b187af0922 0x2712083c2d90b12 0x16b4026810b8886 0xa9408881d10bb2)) (q (w 0x109c083804303de 0x2314430850f0836 0x16242c5857d10a6 0xaec248840505b2) (w 0x143c3628c0c809b 0x1ebc43085890a1a 0x5406241078a8a 0x6c0af8035162a)))) (q (q (q (w 0xf5c0d381530136 0x26d44fe82770caa 0x1d2403986c51382 0x21410082bb0d66) (w 0x143c1118c0c802b 0x15f443082a10a1a 0x29b400a85890b16 0x45408b80cf01ae)) (q (w 0x80c0f581e5020e 0x1d5415d804d040a 0x1acc3a987470b72 0x40c03984c50e92) (w 0x1184087807f0082 0x178a00ac00f0922 0xf5a00dc4890aca 0x175c08540358132))) (q (q (w 0x123c0b085ab087a 0x11542a982e709da 0x14341bb8379084e 0x1ebc462886113d6) (w 0x13a44e185890b16 0x322020cad70576 0x7dc56883330222 0x1060878aaf0082)) (q (w 0x305c2cd80d70069 0x1ba459787550666 0x1043598753006b 0x106007840508c2) (w 0x146c29385570b69 0x8240b682790b06 0xf5c2af407f8416 0x264081c1af018b))))) (q (q (q (q (w 0x1fc60b8815021b 0x894104815501ae 0x1bec32181fb0f5a 0x1fe08787930d82) (w 0x156c2ee88d302fd 0x4661dc89ae8223 0x442098c0151149 0xc640ad81c70aca)) (q (w 0x17c44668453032e 0x89413f872b102a 0x2b5415d84e90262 0x2a64020807f08c2) (w 0xd2098c491002a 0x10403f81310d66 0x2a6400a849108c2 0xc64430842c806b))) (q (q (w 0x1cac020c58b0756 0x30bc29e85f1119a 0xfc15d84e9044a 0x18e43c286ef0a92) (w 0xfe3bc87830e8e 0x13203fc4c50ea5 0x18cc2dc8755040e 0xd426287490d66)) (q (w 0x10142308a99007e 0x42a01ac015001e 0x123c27285d70b52 0x14141bb837907e6) (w 0x16341e388c50f8a 0x118416d819b0b12 0x1c0c385800f080a 0xfe38a84e90e12)))) (q (q (q (w 0x1abc20282c701b9 0x65c00d404d8e2e 0x17c4466872b07ee 0x134559401b89d2) (w 0x20fc2a380930132 0x65c0c885030f8a 0x1abc385805d041a 0x131438b82c50586)) (q (w 0x1c5c274803f0036 0x1c543718c070e12 0x1244230870b0e06 0xfe01a8015001e) (w 0x110c2eb83790ac9 0x106c20a838109b6 0xde42a9404d8922 0x143c4c183ad0392))) (q (q (w 0xa841bb804d10ee 0x33c2be88c510c2 0x270c1a985890b16 0x37615d82250922) (w 0x185c0e6804d0a21 0x16042be820d0bf6 0x12440c9816d04f2 0x13606782bb044a)) (q (w 0x205460b81c70219 0x89424880d7009a 0x149c559404d81ba 0x1e4c02682530b06) (w 0x131437d87ad0d82 0xb8408c404d8ea6 0x5dc042815f0d0e 0x201458787bd09ee)))))) (q (q (q (q (q (w 0xb6c2c4883d0afa 0x126a085c27f044a 0x253404283df0606 0x60c15483e306ce) (w 0x295441e860706f2 0xad410681970322 0x89402e8461056e 0x33c3cb86c304fe)) (q (w 0x442086c0d10d0e 0x2c0c881c707ae 0x15f44028b0f0542 0x4343268589107a) (w 0x894248846101ae 0x4363cb86c304fe 0x15c42bf81030c81 0x264106819114aa))) (q (q (w 0xb7c15b82b50126 0x1e5c085810d0766 0x89402e84910d86 0xf9c2b9410384fe) (w 0x2641fb84530217 0x1cac46680d702b6 0xccc40a8c170be2 0x40c086c2bb09d2)) (q (w 0x131400c822504fe 0xd402e803f009a 0x66230800f002a 0x23a41fb842900ed) (w 0x23142f888cd0132 0x89415d8333182e 0x2cbc2dc87550b12 0x1d24359815d0dd2)))) (q (q (q (w 0x174230804d0032 0x3c00a8035007e 0x233406880408033 0xccc61785f10e56) (w 0x1bbc2a482bb09d2 0x643bc87830f0a 0x3c2028015007e 0xfac0db815e802b)) (q (w 0x85421a40198ea6 0xd40cd86e2806b 0xfe00a800f0536 0x112404d811d0741) (w 0x1061c680cf0b2a 0x1b6a01ac0150069 0x64c13c85af0a42 0x21842c482d706ee))) (q (q (w 0x1361f285450f5e 0x1762d688530749 0x324412804d093d 0x1b0437d87ad0576) (w 0x2092026c3790f26 0xd40d0804d07d6 0x54007829b02be 0x74402e4035807e)) (q (w 0x1624022836d01ae 0x684617835d0f66 0x1cc10a86ef0a92 0x1e140af82bb098a) (w 0x5400784050536 0xd43c186b9007e 0x19d420d89ae806b 0x45201fc9ed10ee))))) (q (q (q (q (w 0x7ac3eb8041158a 0xfac15d8287007e 0x1d2435987530eaa 0xd3c28a800c807f) (w 0x141c0ea8381062a 0x214c3e2882b09be 0x16342c784e709e2 0x11844e088410b12)) (q (w 0x1ca006c3eb0576 0x2cbc01f804d842a 0xa6c3aa815f001a 0x1d4c3818749001e) (w 0xec00a80350e8e 0x15dc160400d801e 0x135c04281770bfe 0xc0c22083df08fe))) (q (q (w 0xee424583ff137a 0x1cbc27480070ce2 0x1b9411287230d62 0x26bc33840158dfe) (w 0x3c00a872f000e 0x89439687230d62 0x8e2003c6ff0dca 0xfac04e85bb019e)) (q (w 0x1b94035800702be 0x3c08788a9003e 0x3438d87210e5a 0x2142003c00f068a) (w 0xd941b384e50082 0x93c0ea8377084e 0x22a400f86e506f2 0xa6c397815f07d6)))) (q (q (q (w 0x1c8c358800f000e 0x1c6c390872d0dfe 0x1e007803b001a 0x10d2006c39700d9) (w 0x43c514813704da 0xd541cd4015800e 0x143428281c70222 0x201c0cb89eb0542)) (q (w 0x2dc15482bb09d2 0x15fc43085890c0e 0x1ef42628571107a 0x541668549044a) (w 0x57c24884611452 0x1ae400983bd0162 0x1c08781390ef2 0x1ca00ac00f0076))) (q (q (w 0xe3426280359696 0x1c087800f1452 0xc94007803b002a 0x1e007803b000e) (w 0xde421381cd0aa5 0x270c4f5850d06ee 0x1844304859110c2 0x198200ac4e90576)) (q (w 0xa341f58a471786 0x54281850104ee 0xe642e18483097a 0x874510401589d2) (w 0x140413b8609160e 0x543a78019144a 0x120c36b82bb09d2 0x22041cc85c3030e)))))))) (q (q (q (q (q (q (q (w 0x562b080731702 0x663c586bd0215 0x89413f810d0dad 0x2b745c080151282) (w 0x28a200ac0071102 0x5401fcb7b097a 0x16c200ac007021e 0xddc1bc84ed07e6)) (q (w 0x1c00a83088083 0xd4425780f2802b 0x5202ec61f0a22 0x220200ac00f0076) (w 0x1ae007803b000e 0x2b3a064c0071701 0x67412681750422 0x15840398071030e))) (q (q (w 0x5400782ed000e 0x40e136807281e7 0x11ca085c98504dd 0x120c20d83c310aa) (w 0x214c415871303aa 0x163c2c884e70afa 0xaec4e088410b12 0x1cc03882770dae)) (q (w 0x1c00783eb0ac2 0x3cc0af80c9002a 0xfc0038add00d6 0x45a079c007021e) (w 0xd9c0e8810d8132 0x26404983e68223 0x1af402081110f66 0xaec13f84bd0f16)))) (q (q (q (w 0x163c41585890f5e 0x125c1244041985e 0x19d45368b751416 0x28c41334111821e) (w 0x113c0428519004e 0x1d3c08880e70816 0x162c41e88610082 0x9fc36b8c2f0b12)) (q (w 0x6f436b4041832a 0x43c064804102be 0x1ac00a8007001e 0x2b740038bbd01e6) (w 0x1c087803f000e 0xc2200ac00f0076 0x3c01d8015000e 0x149c1008464801f))) (q (q (w 0x150a00ac7ff0f86 0x15f440282a702f6 0x6e437a403f907a 0x36c13f80148083) (w 0x20f42be8242802b 0x5c151815c80d7 0x233430f827f0b22 0xaec61d84e913d6)) (q (w 0x2e6a064ca77173a 0x9fc00d40e7802e 0x13043c386f501ba 0x20f4402401b8576) (w 0x1cf42c4822508d2 0x6c0ae874d0dd2 0xaec06481d701ce 0x2e7461d8b9b09d2))))) (q (q (q (q (w 0x96200dc00f14ee 0x15f441988611556 0x37615d85890b16 0x2374189834b0751) (w 0x20ac30b89811746 0x94c2c1857d0b7e 0x1dd42b580db0cae 0x1eb415d8361001e)) (q (w 0x3ce248803b0e2a 0x182c1fb83f30b39 0xdf410641118842 0x1f1428184870a9e) (w 0xfcc26181110c3a 0x1672088c4210c16 0x44416d858b10c2 0xb0c16283f307ee))) (q (q (w 0x5c60388cd0c16 0x13a4357870b0842 0xec38341118e1e 0x3c38b81110233) (w 0x44600d80f30922 0x149400a81e71009 0x12ac0d486410b02 0x6442a14015844a)) (q (w 0x15dc29488050c82 0xecc15b82b5044a 0x26041958014823b 0x1cc248811d0b82) (w 0xb6c01f8588802b 0x14c61b403f84fe 0x59c0c7820b0c8a 0x153c28383f7091e)))) (q (q (q (w 0x54308841f083a 0xadc01f8201023a 0x89413f83b3056a 0x130c03980170dfa) (w 0x1e845be87970d86 0x124400784470eee 0x56088801b01e6 0x71c362828b0a85)) (q (w 0x25fc06e88cd0de2 0x36c210882f0666 0x1e0201fc2bb09d2 0x30bc395858908d2) (w 0x13a43b786ed04fe 0x2cb401f40dd8576 0x3c00a801701ba 0x44400d80f30922))) (q (q (w 0x6a00ac01b0076 0x1df426180731742 0x2e5c00ac015001e 0x540d9401b801e) (w 0x288400c403f801e 0x162c06b83190132 0x1cac5128c17119a 0x89413f8c2f0666)) (q (w 0xfc27480170082 0x545d2801b0576 0x3c00a8c67001e 0x662a682d6802b) (w 0x57a00dc0150e5d 0x242437282f7184a 0xe422e8be906de 0x23e419f86710702)))))) (q (q (q (q (q (w 0x33c29680d1122a 0x3c36688470dfe 0x2641a6403f802a 0x185c08989590a16) (w 0x17f4462854b0b7e 0x150a068c4210bfe 0xa9c28180d78502 0x15142a3857f0f8a)) (q (w 0xa9c0d48a1c81bb 0x1084285861f0a52 0x10fc189859c81e7 0x295406b82a68223) (w 0xaf42e885770a52 0x108411288f5057e 0xd44189855281af 0xe407980d7087e))) (q (q (w 0x11b423180dd022a 0xe2c1c280d109ae 0x23d429c82bd057e 0x108400b86e5044a) (w 0x13a437f87230d62 0x130c03984c10976 0x15f44c340d18e4e 0x89446182a70836)) (q (w 0x6a425680170dca 0x1c7c19f84ab094a 0x1bfc223803f01a2 0x211c396801b09d2) (w 0x1c8400780150d9a 0x5ec4024015802a 0x2dac07b80028037 0x1c54357870b0c9e)))) (q (q (q (w 0xfe3fa82f48007 0xfa068c02305fe 0x904132403f8d7e 0x6c28d40d7926e) (w 0x35c04c855700ea 0x1154286401b81b2 0x5c384407588ae 0x45c01c89f481bb)) (q (w 0xb1400d40f38a4e 0x163c2ba82d70d8a 0x29dc0798ba48037 0x13941c08bcc81e7) (w 0xfcc042855707ba 0x2e8c07983e307ee 0x1abc38587090842 0x16fc38a80dd0dc6))) (q (q (w 0x6c415812f1056 0x1b8c357870b0e0e 0xec38a870f01ba 0x149406b401b94ee) (w 0x2c842a382c500f2 0x1e608987b305be 0x171c20489a31745 0x10842a287af1112)) (q (w 0x45401c80d081af 0x1e404286bf01ae 0x1abc38580030842 0x1b8c08487090e2a) (w 0x1c3c06e8c070036 0x1c5c38a8a77174a 0x29dc08c800f002a 0xa8c5974003801e))))) (q (q (q (q (w 0x2e845cb401b84fe 0x1e842618073173a 0x33c2694079801e 0x7d42c5815c81a3) (w 0x30ec00a82bb002e 0xc53180db15d6 0x2e6c03c800f03ae 0xbfc01f40d7801e)) (q (w 0x36e5d08072807f 0x130c63640dd8986 0xcdc48e82f481e7 0x43c07980da81ef) (w 0x35c007800300f2 0x30bc0fa858a81af 0x2ea463380170082 0x5400780d70366))) (q (q (w 0x35e00180790576 0x16ca084c03b1875 0x8740b983750836 0xbb43d98265019e) (w 0x4740428a40823b 0x20f415d82ed032a 0x27042c588610b12 0x34606887b2823b)) (q (w 0x4740af81a107d6 0x2e6c073801b1382 0x1e406b81090576 0xec00780150006) (w 0x764068401b81ae 0x30bc13f815f07d6 0x319c00b8041098e 0x43c084801b0896)))) (q (q (q (w 0xc03c82bb001e 0x1cbc001c01501ae 0x1e6210861a8037 0x22c011803f0ca1) (w 0x8e62e8079010a 0x1b9401181ff02bd 0x1bfc2108847002e 0x1cb400d87210e3e)) (q (w 0x1b3400a8003001e 0x23e200dc00f0006 0x5400788470d06 0xc366801b0006) (w 0x20342bc4003801e 0x1cc10b805300ca 0x2ad409b84c31736 0x49c007810f0b3e))) (q (q (w 0x5600181390026 0x2cdc032819f0e41 0x4dc0398053042e 0x1cb439388470986) (w 0x3c0018127002a 0x1140864003821e 0x5621d859c801f 0x14ca00dc55100e5)) (q (w 0xcdc1ee83df0726 0x1ddc27487748047 0xbbc191403f89ae 0x86010806c808b) (w 0x14e4e8802f1175 0xbd2017c02f0efd 0x361c6800d1392 0xbfc19b817101ed))))))) (q (q (q (q (q (q (w 0x20445b1406585ea 0x4bc38b406d813e 0xa462c40798e0e 0xfac07c40299046) (w 0x35e123807281a3 0x3de07683450739 0x442084c3eb051d 0x2d8c01f410d87e6)) (q (w 0x26cc47b403f844a 0xd1420984170702 0x4463f487ba821f 0x30208ec92500e5) (w 0x11bc3bb40c18506 0x3043aa412f8cce 0x2b2a060c6670f5a 0x6b428141118222))) (q (q (w 0x4c611284e914aa 0x1ca09ec1f900e5 0x61c0394153837e 0x15602a807282ab) (w 0x1ca027c04f00e5 0x16c039405980b2 0x56e45a807280b7 0x1ca0b0c89700e5)) (q (w 0x2434039416590da 0x5b60f089ac82cf 0x1ca0b7ca4900e5 0x13840394171944e) (w 0x5ee0f0818882e7 0x1ca0c1c1e114a1 0x29e403941879502 0x63e44180728313)))) (q (q (q (w 0x1ca0c8c89300e5 0x21ec03941939526 0x6662078072832b 0x1ca0cdc95b00e5) (w 0x1864039419d92ba 0x6864cd8072833f 0x1ca0d5ca2b00e5 0x304403941ad9046)) (q (w 0x6de4148072835f 0x1ca0dcc47900e5 0x60403941bd960e 0x6fe27c80728303) (w 0x19aa0e1c98b00e5 0x17dc03941c783c2 0x73627d80728393 0x1ca034c06900e5))) (q (q (w 0x2d403941d1845a 0x1c60388072816b 0x1ca0e9c31b00e5 0x10e40394087810e) (w 0x7663ef807283af 0x1ca0dac1b500e5 0x84c039411b8236 0x79e1a3807283b7)) (q (w 0x14ba0f7ca3f00e5 0x7841e041f583c2 0x53e0a7807283ef 0x1ca0fcc33500e5) (w 0xe3c03941338266 0x14e0f0805283f7 0x1ca0f0c89500e5 0x2f403940298052))))) (q (q (q (q (w 0x2a60548072817b 0x57a035c06b00e5 0x184428240138026 0x942984073816a) (w 0xe3205ac34501ee 0x11f20ffc44116c6 0x6b2105c3f1125e 0x12b42ea41ad83f2)) (q (w 0xcfc25584a50352 0x233418e801283f3 0x1aa415d8699184e 0x144425681c2841b) (w 0x2704079858b10c2 0x3ce34882bb17d6 0x4cc194818d077d 0x309c07981370986))) (q (q (w 0x1aa4350869b0076 0x97444c80030d1e 0x53443140f38006 0x214067818e8267) (w 0x1ae587806b031b 0x3cc0e1c25d03b5 0x19635f8064841f 0x37642380dd0e4d)) (q (w 0x227c19e818d0765 0x22f20c6c27f0d0e 0x227c108c75b0076 0x7e446e876e8427) (w 0x111c11284e90262 0x33c20d84028263 0xedc0e085690cfe 0x28c03241c1867e)))) (q (q (q (w 0x7043b78ba30f76 0x1dba0e0c15f043e 0x7041f5803b0186 0x1f1441584c30262) (w 0x20f42be88c510c2 0x16242c5858d0b1e 0x1b4416a8c2f0576 0x37413f80f3041e)) (q (w 0x3744dd820e81bb 0xebc429814281bb 0x19343ad88410b12 0x130c0ed413184fe) (w 0x3cc12e80dd0efa 0x1441ac837081bb 0x3740ed80091376 0x70a028c25d01e6))) (q (q (w 0x3cc028877d0986 0x1e7c261820e80a3 0x114426b405180a2 0x296c0c740dd88ae) (w 0x305c2c480850afa 0x53a079c2bb1382 0x1be40a5862d01be 0x17a0a1c7090dfe)) (q (w 0x199c2db827d0122 0xfb43e6405f825e 0x19c4099865117e6 0x52e0a881c8825f) (w 0x79a0e0c9270d21 0x8320e1c133015a 0x1aa20e4c6a711ca 0x1a9c48280bb144a)))))) (q (q (q (q (q (w 0x1c348868f04ba 0x106c08741db80a2 0xaec2c488cd118a 0x1aa447281c9185e) (w 0x1a4412e86a7120a 0xaec039410f844a 0xfac10c86a911ca 0x1a6c0878013026e)) (q (w 0x1a4412e86a7120a 0x5fc0b18b3280e7 0x43e1eb855b0abe 0x14400380730d1d) (w 0x1c1c01d870280e7 0x2eec275842106f6 0x5fe38489f30c5a 0x38c381814f14f5))) (q (q (w 0x266421087070076 0x1c54384817f02be 0x19ba0a7c25d180e 0x13a40a783210256) (w 0x1c5437f8c070e2e 0x1c7a095c25d0e12 0x13a44cc842101ee 0x53e08d872f02be)) (q (w 0x9740a781d31235 0x4240af414f8e5a 0x53c338811b0e5e 0x4ac028872d0e42) (w 0x1c9407f414f80e6 0x3fe071882701ae 0x3fc60b808503cd 0x76456b40ff84fe)))) (q (q (q (w 0x163c41589d482ff 0x5fc61780f303f3 0x3fe0e9827f01fe 0x23141aa807711d1) (w 0x6446683fb011e 0xccc5128c170b12 0x1e1461784e90576 0x3fc32d86b90ef2)) (q (w 0x9fc11289f303a6 0x3040fd805e811f 0x8941f58a2503a6 0x191c512405f84fe) (w 0x57c02f8785185e 0x17e13f8225011e 0x564005806f021d 0x20f42be8a55161e))) (q (q (w 0xc8432683b30b12 0x1184248827f00be 0x1cc095822500a2 0x864557400b829e) (w 0x162441e857d010e 0x17e07989c10ea6 0x23b2037c7ad0576 0x147a037c06f03a6)) (q (w 0x165c08e8171018e 0xdf41bd837f0ea6 0x17c476814b0c86 0x1bc34282b90f5a) (w 0x53c00587930f06 0x14423084910256 0xac390400b80e6 0x1be093806880bf))))) (q (q (q (q (w 0x21e09f814b0275 0x2e039800b00de 0x7fc5ac8177122d 0x23143e288050796) (w 0x16242c6883d10a6 0x110c0f482fa80df 0xb6c15a87d70b26 0x12441c3806f0c9a)) (q (w 0x1be13f822508c2 0x15dc29481cf100d 0x15b2039c2bb0b22 0x23140bc408f8882) (w 0xafc2e885c70aee 0x13a41968ba3057a 0x12444f4872f0e3e 0x89439186b108c2))) (q (q (w 0xcfc071845e8183 0xa3c38f8671018f 0x3040af872f0346 0x1c8426288a90176) (w 0x1cb437f800b0922 0x30602880070d22 0x13a430584210231 0x1c2438180310e2e)) (q (w 0x1a5207fc715180e 0x144003869b03b6 0xa840f68804821f 0x162415d883d0afa) (w 0x131412e815d0eaa 0x1bc06387768233 0x1b0c3cb830b0426 0x23a2037c15f0f0a)))) (q (q (q (w 0x305c03983c90bfe 0x1fa40af806f144a 0x894028827f0232 0x1be00584c5021e) (w 0x31e26287e90ea5 0x1cc04b85ff00d9 0x12c44c1406d982e 0x164c24785230fae)) (q (w 0x270a04bc5d70bb2 0x23142c886170a76 0x25c221803f0bfe 0xfa4036827b04f2) (w 0x1dd42c3816907ca 0x1eb4063815f0076 0x1b043c987830ea6 0x124412e80ff00de))) (q (q (w 0x1314060805108c2 0x106c466403f8016 0x2c4015870880db 0x17e02f869080df) (w 0x25e0e4803b1451 0x294c26b808f0ed1 0x1e1427480730bfe 0x9fc04b802b0e8e)) (q (w 0x17c26282250026 0x1c01f800b00de 0xac3c1400b80a2 0x144003800b0d4e) (w 0x71c016400b807e 0xbdc0bd403f871a 0x67202fc08507a2 0x8dc169406f871a))))))))) (q (q (q (q (q (q (q (q (w 0x34245816d02d6 0x5b2006c06f071a 0x120c1a48073893a 0xe344cc850709ce) (w 0x5345af408f87d6 0x11c410e85c50ce2 0xbd4180817a812f 0x246c02f80970183)) (q (w 0x214c3e2808f04ee 0x17442e385cb0a52 0xfac4df84211746 0x1c84454872f0e3e) (w 0x1140af838d0dfe 0x1c569806f007e 0x1f140474045801a 0x1c1c03c84210b96))) (q (q (w 0xfc0af87090e2e 0x1ca02fc00d00de 0xfc0af8b590906 0x1441c6847104ba) (w 0x7a413140738016 0x18442c8857705b6 0xe34238821d00e6 0x9fc028800b00de)) (q (w 0x1e64df80c080e7 0x12642738999186a 0xfc0af838d00e6 0x97403784c5001a) (w 0x3613f80510016 0x15f415081ed04c5 0x11c42c4821d107a 0x1e1403c82bb185e)))) (q (q (q (w 0x9fc02f800d0e8e 0x1bc1c684c5008a 0x3612e80510016 0x342628b8d0ea5) (w 0x2c0038ad300de 0x120c2fa400d80a2 0x8421b403f82ee 0x49c01584c50e8e)) (q (w 0x340038ad300de 0x1e12e80510016 0x2392005c1430161 0x24640f7400d8006) (w 0x1540918121010a 0x7bc0c74021824e 0x3d441a402b80b6 0x1c1c55283870daa))) (q (q (w 0x223c337815f0076 0x16c00587090266 0x14615b88d6808b 0x9fc112883d00d5) (w 0x2e4c501405f80b6 0xa443ba80d50572 0x1ae099803b0d0a 0x6cc1ab827f01e5)) (q (w 0x2c5c3668b970006 0x1be0038245174a 0x245e7814b0cbd 0x319c36684bb0292) (w 0x1c037802f00a6 0x23b40a58474805f 0x4c2010c02104fe 0xfac2148467090a))))) (q (q (q (q (w 0x131c0af875b16b2 0x319c017844b080a 0x218403a858d0f8a 0xa40938c2f0b16) (w 0x91458b800306ae 0x2e9415d81b304ba 0x1be0038b970d9a 0x2d940ea816f02bd)) (q (w 0x20ac633879b00de 0xa40938c2f0b1e 0x91458b800306ae 0x2e943668b9704ba) (w 0x5c2037c0070366 0xc54098807385ee 0x1d6c5ac83eb0852 0x112c20284c702be))) (q (q (w 0x16343e28c67005e 0x30bc2c5886100ea 0xc1ab8029024e 0x6cc12e8245162e) (w 0x2e5c3668ba50576 0x5345d3402f800e 0x2ea45d182f10222 0x20ac03784bb005e)) (q (w 0x163c2be883310c2 0x319c61785890b16 0x6cc1ab8029024e 0x1b345cb825d0006) (w 0x1c1228ba5162e 0xbe30a831e8053 0x1c7c0af8421025d 0x2ec0e0811b051e)))) (q (q (q (w 0x1cb43488721097e 0x1bfc39483090e5e 0xc014800704ba 0x142403983f080df) (w 0x13a4305815f0c9e 0x12fc01881d9008a 0x1c5460387090d1e 0x9743888b810e2e)) (q (w 0x1bc00380030052 0x199c0488036808b 0x57c09985c703aa 0x63402d827f00be) (w 0x1b5c3d686a903b2 0x19b423d40378f0a 0x243c1508177053a 0x20f42be87c514aa))) (q (q (w 0xa44e085890b1a 0x89400383990006 0x764440405f8576 0x97402f8beb04fe) (w 0x17e00380030052 0x641aa83ef00ed 0x13a44f58a2511d2 0xa8406e8159053a)) (q (w 0x23144308a55121e 0x162c04f883d0afa 0x1c4e08c170b12 0x6615d82250006) (w 0x9fc476806b1101 0x17c0af801917d6 0xa4003825d006e 0x114112806f0006)))))) (q (q (q (q (q (w 0x239c05d8a248033 0x158445c87a70f4a 0x1bc0228019097e 0x194200cc029000e) (w 0x1c8400280090296 0x6b405b40058d22 0x1c02981270dae 0xe24054889c8013)) (q (w 0xde0298127026e 0x4842b880cf0a81 0xaec01b802100aa 0x14c00580050012) (w 0x1c12e8019024e 0x70c33840198006 0x14a4419886105e2 0x2e8c2e885c70b92))) (q (q (w 0x2ec0e0811b0e3e 0x1cbc39686910e42 0x97437f87290612 0x1160018029000e) (w 0x1c5c081d90051 0xc44c2866f0386 0x1c5c60387090d1e 0xa4003825d1702)) (q (w 0x842018c0450006 0x1b5c3c281d30642 0xc5c028405f800e 0x162405c864d050a) (w 0x21142ba883d0a6e 0x24413f847d0fa2 0x5dc056802a80a3 0x57c02f866700a2)))) (q (q (q (w 0x1eb435480bb03b2 0x97436187850dae 0xc0148461000e 0xdca015c031008a) (w 0xc5409882f700b2 0x1fa421f815f069e 0x30c3e2882b0a0e 0x270405d858d0b1e)) (q (w 0x1a9c34e869b113a 0xa4003825d17d6 0xac15d80190006 0xcc2028c0450062) (w 0x1694203849506c6 0xd444d884e50702 0x14441f183f307ee 0x192c3cc84211746))) (q (q (w 0x17e15d80750146 0x22041fc8ab116cd 0x139c20d807a80d7 0x30c420843f0f32) (w 0x2184415805f00d6 0x162c2c7857d1066 0x220413f8c2f0b12 0x17e15d81d915ba)) (q (w 0xdf4290849714c9 0x190c5b988cd0a22 0xfac1f283e90f4a 0x21842c4857d0576) (w 0x1be08589c10b16 0x164429182091385 0x17615d805d0b5e 0x1740eb803b01a9))))) (q (q (q (q (w 0x1e4c3608b7306fa 0x9e413d88e71582 0x4cc0a5806f04fe 0x17602d82bb04ba) (w 0x21432c80ed031d 0x5c417b83d11866 0x2704061858910a6 0x57c02e891b1596)) (q (w 0x114018802b00be 0x97400380290032 0xec3b4405d80a2 0x1dfc099867b05e2) (w 0x196c105850680df 0x21843e2806f1596 0x20f42be88531066 0x27042c4858b0b1a))) (q (q (w 0x57c02e85490f06 0xc4015805100be 0x1c0148019008a 0xd94172405d84ba) (w 0xe0418a83cb09ca 0x139c2be871308e6 0x109c214879908ae 0x16242c8841b0a12)) (q (w 0x30bc3ad80c31082 0x2b74440844d04fe 0x14402f815f00ba 0x114018802b0576) (w 0xa400c8461000e 0x30c01d87708033 0x1e9c3d288e70176 0x158445c87290e22)))) (q (q (q (w 0xa40038019097e 0x27740c5813e8033 0x15fc06782a50352 0x8402a85710242) (w 0xdc00580050576 0x6409380530012 0x16001800704ba 0x2c240c84007803a)) (q (w 0x2e0da81b88013 0x7400280030d19 0x195c6334019800a 0xa600c80db0043) (w 0x2a015c0170d35 0x2e0cd817500fa 0xc600c80950051 0xe64526838302c1))) (q (q (w 0x6401481550062 0x32c14980aa8063 0x2f403880590016 0x2e01480190062) (w 0xa4005805b0011 0xc5c380098032 0x5c3be4007800e 0x24261800b8f3e)) (q (w 0x1f4c4b94007800e 0x5e56989e90d52 0x3e4014c03b0d31 0x2ec00b815f0d52) (w 0x124456983610d36 0x1a9c34786890d22 0x242ac8003000e 0x27844c640178006))))))) (q (q (q (q (q (q (w 0x1aa43e9800d0576 0x1a6c01d80bb0d32 0x4c348868f0d4e 0xc0038ad3002e) (w 0x3600180090ab2 0x37c3674013971a 0xc66318008802f 0x1e9a01bc4bf0f49)) (q (w 0x2ec3888b6512e6 0x1c009803b0062 0x2401b8009097e 0x4c00488b90026) (w 0x8140f285668063 0x273406185d10406 0x2d943d3843f0576 0x143c587110ee2))) (q (q (w 0x12fc00480bb18c6 0xc400380130012 0x2445c80370076 0x28441b40078026) (w 0x218c093813f0276 0x3400382cd024e 0x3b40ca4007800a 0x13740aa83b5014e)) (q (w 0x32a004c007014e 0x3b45e0400d80aa 0x1a3401586a68027 0x1a32015c0050006) (w 0x131400280030206 0xc01580070d2a 0x1c58286948057 0xe001802b0c4e)))) (q (q (q (w 0x2e6a015c4c50d29 0xc645e88470192 0x1c12282190341 0x1c00289fe806f) (w 0x2e74084856e808b 0x57c53b8c3b1736 0x28400380091192 0x2840f34051808a)) (q (w 0x11400380510062 0xaec27488008063 0x1e0c3c2865b00a3 0x78a02cc7090e42) (w 0x29dc61d8b9d00a2 0x1140048007108e 0xc600180370062 0xc601880071375))) (q (q (w 0x13c1df81550039 0xa01bc0050006 0x4d2027c15502ca 0x11402783990012) (w 0xc40018007006e 0xc600388a88013 0xde00384c50e05 0x2840a880ed023d)) (q (w 0x1d541478b67008b 0xc01b8007098a 0x4a01bc0090032 0xdc03f4013814e) (w 0x1c137801300b2 0x6402289f30012 0x1c54540138006 0x27ac20d89aa806f))))) (q (q (q (q (w 0xaec530858b10c2 0x1c0c3a987550c66 0x1c01b8561098a 0x25ec00480130006) (w 0x20ba009c009000e 0x30d45ad897f03ca 0x16e43aa87451622 0x1c01884c50e06)) (q (w 0xc4f980130012 0xc6004800712f6 0x18cc15d8207105d 0x1c0c2dc87550e8a) (w 0x2400388a9098a 0x244bd80310026 0x1a40014009800e 0x21c0014013824e))) (q (q (w 0xc600480138026 0xb3400180170065 0x7f2002c0050012 0x140048031000e) (w 0x640738c3a800b 0x27cc0014009800e 0x7842dd8adc802f 0x134006808500aa)) (q (w 0x1b3c565815f000e 0x2400c829701c6 0x25ea018c003000a 0xd1409280850b76) (w 0x2b2c0af8007016a 0x6414b80e30d9e 0xc400180050012 0xc601880070ac2)))) (q (q (q (w 0x34050815701ad 0x23aa019c0030206 0xe344e488f7068a 0x158400480050062) (w 0x240188033000e 0x1ac06140318032 0x2b7436b8b810142 0x13400682770f32)) (q (w 0x140038071003e 0xc400180190012 0x12dc3248174801b 0x25d447d89911006) (w 0xc002838d0cc6 0x1c018800d0ac2 0x1572001c0190012 0xc0098007002e))) (q (q (w 0xc003801303fa 0xa002c2990007 0x5cc00140078252 0x3611780028013) (w 0xa009c2330005 0x71400140178376 0x7e07880028033 0xa018c0e90005)) (q (w 0x3ac001403381de 0x1160728002806f 0xa026c0e10005 0xabc001404f8556) (w 0x156158800280a3 0xa02cc0050361 0xb2c001405b82a6 0x17e0ad800280bb)))))) (q (q (q (q (q (w 0xa034c9530005 0x61c001406b8c52 0x1c6040800280df 0xa039c8d90005) (w 0x2c04001407587a6 0x1e6251800280ef 0xa03dc3db0005 0x77c001407f8326)) (q (w 0x21e5c280028103 0xa047c5e70005 0x2fe400140919816 0x25e3008002812b) (w 0xa04fca7f0005 0x6dc00140a1834a 0x2ae0c080028153 0xa056c9d70005))) (q (q (w 0x8d400140b19856 0x2de6118002816b 0xa05cc1cd0005 0x284400140118022) (w 0x2f60e880028177 0xa060c2f90005 0x141154003819a 0x1c40b38174800b)) (q (w 0x9fc46740718176 0x2e9c36684e90856 0x319c02081b3172e 0x1e402d80ad0062) (w 0x105c25c84ce8063 0x1bc58981ab004e 0x2a400981bf0312 0xc602d80790062)))) (q (q (q (w 0x2ad41c4819f026d 0x111c01a40318062 0x8400f8725011e 0x23dc00440318062) (w 0x33c01c8002806b 0xd2001c113022e 0x6640484035888e 0xc042824b074e)) (q (w 0x16242c787af1056 0x1084423827f012a 0xd45318c3b033a 0x13043744003973a) (w 0x1c44c80030dea 0xe0038b9b0062 0x1c94001818b026d 0xc00382448007))) (q (q (w 0x1e223819c8007 0x1c940038199011d 0x2e400180210006 0x140078b2e8007) (w 0x1e04e85771656 0x1e6436b842513d5 0xc24326858b10c2 0x18d456582f2801f)) (q (w 0x296407d84831236 0x57c05783810106 0x6c20c841711d6 0x297c326401b84aa) (w 0x1bb419786ee8043 0x2cc01086f70dd2 0x17c013801b113a 0xe2413781770316))))) (q (q (q (q (w 0x77402e813d0512 0x6fc10e8039017a 0x15403882b302ea 0x16c0d780510176) (w 0x7c004c0030012 0x860cc80088037 0x22018cc710011 0x1b7400740358fda)) (q (w 0x1144a083091102 0x2401080350036 0x4dc10c8188801f 0x3e02d8009001e) (w 0x62200dc0450711 0x86001838d1662 0x162441984090f31 0x2a40588a8905b2))) (q (q (w 0x13c1ba82b30702 0x1f40ba801300d2 0x33c01882010432 0x3c0018021035e) (w 0x6c01a800900b6 0x1fc26640098012 0x4f4055807d037a 0xc004815500b6)) (q (w 0x9e413140038172 0xc6401740098442 0x175c295876e801f 0x135c1c08443122a) (w 0x162413088c511d2 0x7a416d88ad0f86 0x1aec4dd849102fa 0x6e13f84e90986)))) (q (q (q (w 0x1934281800f0a09 0x3e13f85890c0e 0x108428d82c51199 0x45c004877d0aae) (w 0x26ec00d803b0ede 0x3c41e87af04fe 0x1aec3c387a109d2 0x18f2004c0030986)) (q (w 0xbe01e8021903e 0x167c018c4c30005 0x158c00d81f2806b 0x6e13f82db0b12) (w 0xc4dd802f0d41 0x2640628058805f 0x45c00d81630126 0x16243d7802f0012))) (q (q (w 0x1aec248800305b6 0x1c9c3cf827f0d42 0x7ac004401b8f42 0x1a84001801b040a) (w 0x15a004c79f0e4e 0x130c004401b8126 0x2c5c00183270006 0x2e8a004c0350006)) (q (w 0x15144308421021a 0xb6a017c7af0b8e 0x111c47b4035832e 0x13a400740098012) (w 0xc0048b16801f 0xd1400c84a88013 0x11645480028083 0x10cc3d78205001d)))))))) (q (q (q (q (q (w 0x13e3598749022e 0x162400780350a05 0x3e2a387af0f8a 0x117420b892300d9) (w 0x1d5401182e90672 0xe0451782da806b 0xf8c16183dd13fa 0x1d1c210825f119a)) (q (w 0x1d1429585d70886 0x12442308003006a 0x16e43aa86b30e92 0x50408a80cf0ea6) (w 0x22c04c8655001e 0x16e43a9804f010a 0x1d24359875516ba 0x11840018045098a))) (q (q (w 0x3e001802b0012 0x175c1ee84430941 0x14142c2808507c6 0x23143e2801b04ce) (w 0xb6c2c4858d107a 0x1244230871b165e 0x6e02387530d66 0x57c38d8b2f1675)) (q (w 0x16e40f881eb0036 0xc0078009008e 0xa007c0030056 0x3e007801b8ac2) (w 0x10841f28c3d080d 0x24447800e808f 0x1fa4007404f8072 0x4143d640578012)))) (q (q (q (w 0xb7202cc72f0616 0xc4402387210a92 0x1642ef8387184a 0x15142fc86a51112) (w 0xbf42a3809d017e 0xc02b803b02be 0x11e007849106c2 0x16601c88f9001d)) (q (w 0x1cbc3c288790f59 0x1c84068872c80b7 0x1dd202fc6b10e3e 0x1b1a034c76910f2) (w 0xdc41b9832b05ee 0x9fc59d406d8072 0x1a41c3806d0b0e 0x2741b0805b00be))) (q (q (w 0x7ac027815f00b2 0x1244001804703e2 0x239c16e4047801e 0x2cfa027c4bf0e52) (w 0x7ac45c872911ce 0x27402784bf03e2 0xe640c1804f82be 0x2400780470006)) (q (w 0x16601d800e808f 0xd8434d80d10d4d 0x12443548689001e 0x16434c80570d2e) (w 0xc0238559008e 0x3c4ef8002801f 0x1bb406886fa808f 0x1bf435686ef0076))))) (q (q (q (q (w 0x12443f4815f06c2 0x2400780470ba6 0x1ac49140098006 0x5c0ba400f8566) (w 0x9d402a8073030a 0xe041dd404784e2 0x15e023821d11d2 0x2d202cc4c50005)) (q (w 0xf7c03d827308ee 0x166446683e304ee 0x5202dc4ef0586 0xb4428283f707e6) (w 0x151c08388610f8a 0x7ac08b40158a8a 0x1a61018205002a 0x15c28280a516cd))) (q (q (w 0x16242c688c50f8a 0x1b63a9871b05b6 0x29401184b50081 0x1c6c036828d0caa) (w 0x8e3aa87531226 0x10613782b300d5 0xfac26989ed05b2 0x1d4c38d80230e86)) (q (w 0x104417406d8eaa 0x1b43a280d30083 0x1d542488069019e 0x1acc38d87531226) (w 0x1b2037c0030e92 0x44c0178745003e 0x1d24001806900de 0x1d4c489871b0d66)))) (q (q (w 0x2424880590eaa 0x141401a8b66805f 0x2045ba40358ea6 0x9dc168807b13d6) (w 0x23143038617006a 0x1d543a9891300ae 0x1c6c00182070c66 0xc345ba8818806b)) (w 0x2dc58a80170102 0x2341f58655034e 0x5e04287550e36 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472920119418994),(1,46),(2,8782565635006296249892509514383366),(3,71950266551091522515278437149908926495),(4,100066162270240),(5,15436537958),(6,12282405043),(7,1058459167364751421),(8,118209782210624),(9,12148170866),(10,26217079580913920805081075579454346465324164202528),(11,175868979730769071760969403174039435602431102073167895),(12,1925291),(13,1917134),(14,12215115830),(15,1794203),(16,1058472370161631248),(17,2620652018126360779034154408995500899401334816),(20,113810057412638),(21,113260301246494),(22,1058472920454709362),(23,4766938247421801794562587772575766),(24,103),(25,14698143899),(26,21468381332491147501847792919782496528296069963808),(27,1302683),(29,1794255),(31,1058472913676345383),(32,4766675776930391741734177992867868),(34,1687616),(35,8671010146774672425110),(37,113254932422687),(38,10671595675),(39,8634040027056051585055),(40,12617859226),(41,15703859233),(42,11946770586),(44,79),(45,2620652017461097605367564355815922853195718688),(46,12684992669),(47,539779640303517323365416697888),(48,4464548965583463874585),(49,1053908841110855786),(50,7933032308978427805810),(51,4746383463504526401794694638403639),(53,15772123293),(58,100617327837352),(59,15772377298),(60,15772467419),(61,1040432681274671254),(64,129204227383441),(67,15772434634),(75,1058445978661765235),(79,15772123295),(80,12281856078),(86,100066967896179),(90,15772434605),(96,120409141207199),(104,20771641890459601515178759533948583968),(123,1058466323317907571),(126,8671010166018542215282),(128,995399433578709153),(136,113809654857817),(150,129208120107122),(155,10604380193),(162,11806208971389616201745),(163,10201727009),(175,1753174),(180,156547503123621811077211596800599508926496),(186,12081004712),(189,1040455772025569327),(193,8523413693780991590447),(229,1747451637511389201),(234,12987052816778924843040),(250,86869069389854),(251,71032915266509249379713071),(252,97024340732315224421179424),(254,113260167028769),(271,15772278989),(276,981902929555538035),(286,124258908258418),(301,13892845727),(311,1277980),(324,1062978720179241074),(359,129206173671594),(366,160949132097927575430135726094),(374,120410953375858),(403,126456051449903),(454,129208120270962),(460,15705333875),(546,1017933376915914866),(547,15436898419),(612,34760011924705551143452694),(623,1099007517198532722),(634,71032952232058840738758770),(649,213857293451270),(661,14942272545964605792262),(677,3547423),(684,128653464035358),(688,15705161775),(699,3547447),(707,14630715485),(712,3547457),(745,128655074705455),(759,27808651527870649867649038),(762,1058473471284396146),(770,32040223946947669793529928),(794,963870386419859479),(811,15436537953),(868,8671010163818981802098),(942,101167352037399),(986,15772434639),(1004,36574286084320138245832736),(1010,1695942),(1012,15503909071),(1014,1695899),(1025,968374535870169230),(1029,15435563055),(1039,15772278929),(1045,3514721),(1046,2892097),(1048,309521584070549411513952895005),(1058,19647073926779507122053142),(1065,3383639),(1068,96718529974000387191210001),(1072,3416445),(1101,968387731620356250),(1108,13824950319),(1116,15704260655),(1119,129206173802669),(1139,128649974456375),(1149,15772434575),(1161,927808051544481870),(1165,12215058489),(1201,113810125037713),(1213,13825212463),(1218,4612122915974116999197),(1228,36574286124867380379582496),(1237,129207382007967),(1245,15436726319),(1255,7600878300365559554063),(1260,932332544577454225),(1263,113261911916591),(1270,4612122915974116933661),(1271,13893156879),(1274,15772278926),(1278,122105197422654854925770786),(1306,571996609764109550677863374870),(1331,111833681639768119432634418),(1370,10604445729),(1385,1058472916629209118),(1396,824246703410593945),(1419,15705358383),(1434,2398328957001978265617),(1458,1053962166686457949),(1475,126454440779806),(1478,15772278943),(1479,127008023109791),(1489,12987070831177367224352),(1561,12618009843414642122777),(1562,981897974974750798),(1585,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ec0ba82950ca9 0x9bc29580810112 0x1d1402d80d313fa 0x11c01a800d186a) (w 0x1d24067801702be 0x2143aa87530d66 0x1c6c00182070c66 0x5c0f58114802f)) (q (w 0xc1018205002a 0x244c38d86b30e92 0x5624887550ea6 0x1aa00bc01f0045) (w 0x9bc13b807b00ba 0x1d0c1f589ed0fb2 0x1d4c489871b002e 0x20c4020401f8eaa))) (q (q (w 0x21400a801f0e8a 0x1d4c489871b005e 0x158400480590eaa 0x26ec02c87470006) (w 0xac00140158006 0x7e3f48015802a 0x5400f84470f69 0x7c3f48b16803f)) (q (w 0x132200fc003002a 0x36430285130136 0xf42f7837d0396 0x207c3f2864305ee) (w 0x5a41c383e507d2 0x1e4c3c185870eea 0x12fc26183610d82 0x7c01d815f0006)))) (q (q (q (w 0x17c3974023802a 0x45c13b875c805f 0x17fc2c8854b05ae 0xe410e82b314ce) (w 0x1fb44fa805500a2 0x1ed43f2844108ee 0xec011802f0032 0xc25f836102be)) (q (w 0x2c00a8009003e 0x2600480030986 0xec3b880d11171 0x1e9435e87610f4e) (w 0x12fc00f80090017 0x2600a83610006 0x1fa434b80d10051 0xd8435386a90d36))) (q (q (w 0x5424880090d12 0x15640048003170e 0x12a004c0030012 0x560048003098a) (w 0x14a00fc9bb0005 0x4dc0018023903e 0xaa00ac009002a 0x4dc00a80030046)) (q (w 0x5604b80098012 0xd144d588bf0201 0x47c023800d0182 0xb5a006c079014e) (w 0x1d413b829503f2 0x11dc15982cf04e6 0x23ec00c809f004e 0x4402382290092))))) (q (q (q (q (w 0x2432b80a71006 0x2400680f68023 0x8e5c68008801b 0x18cc10380170021) (w 0xc04b88030092 0x4600480370012 0x5e00180150ac1 0x343aa80d10e89)) (q (w 0x1d4c35984bf002e 0x15843a380110e86 0xc26288a91376 0x19d42118168801b) (w 0x34019804d0e8a 0x1d4c008874307d6 0x26ec2b086b30e8e 0x12fc26180091152))) (q (q (w 0x2c5a006c003098a 0xc00a83990306 0x18c4cc4011801a 0x239c3d283eb00ce) (w 0x57c00a88b90dee 0x4600184bf0022 0x226c00580230019 0x131425f80090022)) (q (w 0x22005c00d0006 0x51a005c00b006e 0x2b2006cae90092 0x2c0938121004a) (w 0x49c090800d0012 0x7f2006c0090016 0x24001800d009a 0x49c12d400d8016)))) (q (q (q (w 0x24005800d0023 0x1c4e781168013 0xbdc1e885b70a96 0x2b4c364817b02ee) (w 0x57c0048003071a 0x2e26280a0800f 0x181c133803f0a0d 0x30cc2db88530aee)) (q (w 0xfb41c68a3505ee 0x561768076801b 0x1d4c61a800f00c1 0x5400184c50caa) (w 0x1584001897b0012 0x21a007c003008a 0x56004838d068a 0x5d424680fd09e9))) (q (q (w 0x2d400a84450026 0x26ec009c009071a 0x3e00d8003001e 0x4b200ac015003d) (w 0x318c00140178012 0x7ac0f888448047 0x7dc011402585ba 0x241b080a10006)) (q (w 0x343904027801e 0x9c0af84bf0e52 0x22c396891b0006 0x3c1b080a10dca) (w 0x202c34886510012 0x22c16e400d8006 0xc1433086f713de 0x241b080a103ee)))))) (q (q (q (q (q (w 0x1bda013c003097e 0x4b425f8661004a 0x246c00180270c6a 0x3400783610142) (w 0x2400181f50012 0x197c0458024804f 0x246c00184c30dea 0xd840508027001a)) (q (w 0xa006c009001e 0x34012c00903ea 0xec5b2400d956a 0x5142c7882b087e) (w 0x1a0402689d90c7e 0x1e9c08888b9130a 0x5c25f87290cc2 0xc230801d1236))) (q (q (w 0x2400783610142 0x2e340064027801a 0xc0138b17001e 0x36007800d0022) (w 0x52003c3eb000d 0xc4393400f8076 0x1d5461a850a8023 0x15c443084c50e8e)) (q (w 0x12342fa817704d2 0x139c0ba821d095a 0x137c000823d0512 0x2140bd83d90032) (w 0xe3405a8003005a 0x1c3a940018012 0x57c04e84c50e8e 0x277c00780030002)))) (q (q (q (w 0x241c687b50006 0x82003c01f0003 0x130c3cf827f166a 0x87c03240158006) (w 0x240068015010a 0x40018011064e 0x7c40024007800e 0x2e8c16e85d10086)) (q (w 0x1dbc3d0827f07d6 0x274018879f0efa 0x4419380090006 0xc000800702be) (w 0xc0058025001e 0x207c45440018012 0x1600081370006 0xc262881f0e8d))) (q (q (w 0x40028139026e 0x6004800303ea 0x13c3f480030ac2 0xc2e980010006) (w 0x40018b170002 0xc004800b004a 0x6000800300a6 0x5c00980a30059)) (q (w 0x16000800d0012 0x8a003c82d10b1 0x2e3c00d400f800a 0x364b1800c8023) (w 0x2d9431f800703a9 0xec25f88b90f4a 0x440af801b001a 0xc00e8005001e))))) (q (w 0x1402940078002 0x7c002c003000e 0x1c5c68000800f 0x2c0028003162e) (w 0x90006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1182,(R (R Z2270 u112 112) u124 124),Z3848⟩,⟨Z498,Z1403,(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z713,Z1778,(R (R Z3092 u59 59) u64 64),Z4051⟩,⟨Z948,Z2064,Z3593,(R Z4138 u112 112)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1239,Z2332,Z3881⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),Z2736,Z3975⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),Z3327,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1000 82),(R (R Z2116 u73 73) u97 97),Z3642,(R Z4157 u126 126)⟩⟩,⟨⟨Z310,(R u18 Z1293 18),Z2488,Z3915⟩,⟨Z606,Z1510,(R u63 (R u55 Z2823 55) 63),(R Z4013 u124 124)⟩,⟨Z792,(R u69 Z1893 69),Z3456,(R Z4101 u126 126)⟩,⟨Z1064,(R u98 Z2160 98),Z3741,Z1064⟩⟩,⟨⟨(R Z402 u104 104),Z1355,Z2594,Z3935⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4033 u126 126)⟩,⟨(R u18 Z886 18),Z1958,Z3525,Z4119⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3795,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1196,(R (R Z2299 u47 47) u61 61),Z3859⟩,⟨Z517,Z1411,(R Z2670 u56 56),Z3961⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),Z3196,(R Z4056 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),Z2080,Z3614,Z4142⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1256,Z2343,Z3900⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),(R Z3980 u126 126)⟩,⟨Z778,(R Z1850 u104 104),Z3339,(R Z4074 u96 96)⟩,⟨Z1023,(R u34 Z2125 34),Z3697,(R Z4165 u124 124)⟩⟩,⟨⟨(R u69 Z328 69),(R u18 Z1305 18),Z2525,Z3919⟩,⟨Z614,Z1532,(R u128 (R u120 Z2896 120) 128),(R Z4019 u96 96)⟩,⟨Z796,Z1905,Z3465,Z4106⟩,⟨(R u18 Z1083 18),Z2174,Z3759,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),(R u55 Z2601 55),Z3940⟩,⟨Z654,(R u98 Z1735 98),Z2966,Z4038⟩,⟨(R u82 Z906 82),(R u55 Z1970 55),Z3559,(R Z4124 u112 112)⟩,⟨(R u55 Z1136 55),Z2228,Z3816,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨Z158,(R u120 Z1212 120),Z2311,Z3864⟩,⟨Z522,Z1418,Z2700,(R Z3966 u96 96)⟩,⟨Z735,(R u34 Z1801 34),(R (R Z3201 u61 61) u64 64),Z4060⟩,⟨(R u18 Z971 18),Z2089,Z3619,Z4148⟩⟩,⟨⟨(R u69 Z275 69),Z1265,Z2364,Z3904⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2773,(R Z3987 u96 96)⟩,⟨Z783,(R Z1875 u5 5),Z3420,Z4079⟩,⟨(R Z1048 u5 5),(R u34 Z2135 34),Z3718,(R Z1048 u5 5)⟩⟩,⟨⟨Z335,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),(R Z3925 u96 96)⟩,⟨Z621,Z1617,Z2912,Z4024⟩,⟨Z808,(R u40 (R u34 Z1917 34) 40),Z3491,Z4111⟩,⟨(R u18 Z1095 18),(R (R Z2195 u47 47) u59 59),Z3764,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2623,(R Z3946 u96 96)⟩,⟨(R u69 Z664 69),(R u98 Z1740 98),Z2977,Z4042⟩,⟨(R u82 Z912 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3574,Z4128⟩,⟨(R u55 Z1148 55),Z2233,Z3823,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u120 Z1224 120),(R (R Z2328 u111 111) u125 125),Z3874⟩,⟨Z529,Z1447,Z2710,Z3971⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),Z3321,(R Z4065 u96 96)⟩,⟨(R u18 Z985 18),Z2102,Z3635,(R Z4152 u126 126)⟩⟩,⟨⟨Z300,(R (R Z1285 u73 73) u81 81),(R (R Z2381 u112 112) u126 126),(R Z3909 u112 112)⟩,⟨Z590,Z1503,(R Z2804 u126 126),(R Z3999 u112 112)⟩,⟨Z787,Z1886,Z3439,Z4091⟩,⟨(R u69 Z1057 69),(R u98 Z2151 98),Z3733,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z631,(R (R Z1630 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z4028⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3500,(R Z4115 u112 112)⟩,⟨(R u82 Z1113 82),Z2211,Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1395,(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨Z694,Z1754,Z3001,Z4047⟩,⟨Z922,(R u40 Z2016 40),Z3582,(R Z4133 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,Z3835,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1184,(R (R Z2275 u112 112) u124 124),Z3849⟩,⟨(R (R Z510 u66 66) u73 73),Z1404,Z2647,Z3958⟩,⟨Z716,Z1780,(R (R Z3093 u59 59) u64 64),Z4053⟩,⟨Z950,Z2067,Z3595,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1242,Z2333,Z3895⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),Z2745,Z3976⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),Z3328,(R Z4071 u96 96)⟩,⟨(R u82 Z1007 82),Z2117,Z3651,Z4159⟩⟩,⟨⟨Z317,(R u18 Z1297 18),Z2511,(R Z3916 u124 124)⟩,⟨Z611,Z1513,(R u63 (R u55 Z2824 55) 63),(R Z4015 u126 126)⟩,⟨Z793,(R u69 Z1894 69),Z3460,Z4103⟩,⟨(R u69 Z1065 69),(R u98 Z2161 98),Z3745,(R u69 Z1065 69)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1363 u31 31) u59 59),(R u55 Z2595 55),Z3937⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨(R u18 Z890 18),(R u55 (R u40 Z1961 40) 55),Z3536,Z4121⟩,⟨Z1130,Z2223,Z3799,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1199,(R (R Z2300 u47 47) u61 61),Z3860⟩,⟨Z518,Z1412,(R u120 Z2679 120),Z3963⟩,⟨Z721,(R (R Z1796 u67 67) u97 97),(R (R Z3198 u61 61) u64 64),Z4057⟩,⟨(R (R Z966 u67 67) u81 81),Z2083,Z3615,Z4143⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1259,Z2345,Z3901⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨Z779,Z1852,Z3341,(R Z4076 u96 96)⟩,⟨Z1025,(R u34 Z2128 34),Z3703,(R Z4166 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),(R u18 Z1306 18),(R (R Z2537 u81 81) u97 97),Z3922⟩,⟨Z615,Z1534,(R u128 (R u120 Z2900 120) 128),Z4020⟩,⟨Z797,(R u40 (R u34 Z1906 34) 40),Z3467,Z4107⟩,⟨(R u18 Z1087 18),(R (R Z2191 u47 47) u59 59),Z3760,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1370,(R u55 Z2606 55),Z3943⟩,⟨(R u69 Z658 69),(R u98 Z1736 98),Z2968,Z4039⟩,⟨(R u82 Z907 82),(R u55 Z1974 55),Z3560,Z4125⟩,⟨(R u55 Z1139 55),Z2229,Z3817,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨Z184,Z1214,(R (R Z2323 u111 111) u125 125),Z3866⟩,⟨Z524,Z1423,(R u55 Z2701 55),Z3967⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1810 34) 40),Z3317,Z4062⟩,⟨(R u18 Z981 18),Z2091,Z3620,(R Z4149 u124 124)⟩⟩,⟨⟨(R u69 Z282 69),Z1268,(R (R Z2376 u112 112) u126 126),Z3906⟩,⟨Z571,Z1500,(R Z2776 u56 56),Z3993⟩,⟨Z784,Z1880,Z3432,Z4081⟩,⟨Z1051,(R u34 Z2137 34),Z3719,Z1051⟩⟩,⟨⟨Z336,(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨Z622,Z1618,Z2922,(R Z4025 u112 112)⟩,⟨Z814,(R u40 (R u34 Z1918 34) 40),Z3493,(R Z4112 u124 124)⟩,⟨(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3765,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2624,Z3947⟩,⟨Z671,(R u98 Z1742 98),Z2978,Z4043⟩,⟨(R u82 Z914 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3575,Z4130⟩,⟨(R Z1150 u31 31),Z2235,Z3824,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u120 Z1227 120),Z2329,Z3875⟩,⟨Z530,Z1453,(R u55 Z2712 55),(R Z3972 u112 112)⟩,⟨Z751,(R u34 Z1815 34),Z3323,(R Z4067 u96 96)⟩,⟨(R u82 Z997 82),(R (R Z2112 u73 73) u97 97),Z3637,Z4153⟩⟩,⟨⟨Z305,(R (R Z1286 u73 73) u81 81),(R u40 Z2446 40),Z3911⟩,⟨Z591,Z1504,(R u63 (R u55 Z2817 55) 63),Z4005⟩,⟨Z789,(R u69 Z1887 69),Z3445,Z4093⟩,⟨Z1058,(R u98 Z2152 98),Z3735,Z1058⟩⟩,⟨⟨Z346,(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),(R Z3931 u112 112)⟩,⟨Z634,(R (R Z1631 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4029⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3505,Z4116⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3784,(R u82 Z1115 82)⟩⟩,⟨⟨Z459,Z1399,(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z695,Z1763,(R (R Z3017 u124 124) u126 126),(R Z4048 u124 124)⟩,⟨Z926,(R u40 Z2020 40),Z3585,(R Z4134 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2243,Z3837,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1187,Z2276,Z3854⟩,⟨Z512,Z1406,Z2655,(R Z3959 u124 124)⟩,⟨Z718,Z1789,(R (R Z3094 u59 59) u64 64),Z4054⟩,⟨Z952,Z2070,Z3596,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1248,Z2339,Z3896⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),Z3333,(R Z4072 u96 96)⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3661,(R Z4160 u124 124)⟩⟩,⟨⟨Z318,(R u18 Z1299 18),Z2512,(R Z3917 u126 126)⟩,⟨Z612,Z1515,(R u63 (R u55 Z2826 55) 63),Z4017⟩,⟨Z794,(R u69 Z1898 69),Z3462,Z4104⟩,⟨(R u69 Z1069 69),(R u98 Z2163 98),Z3756,(R u69 Z1069 69)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1364 u31 31) u59 59),Z2598,(R Z3938 u124 124)⟩,⟨(R u69 Z652 69),(R u34 Z1719 34),(R (R Z2964 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨(R u18 Z891 18),(R u55 (R u40 Z1964 40) 55),Z3546,(R Z4122 u124 124)⟩,⟨(R u55 Z1133 55),Z2224,Z3800,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1205 u56 56),(R (R Z2302 u47 47) u61 61),Z3861⟩,⟨Z519,Z1413,(R u120 Z2680 120),Z3964⟩,⟨Z722,(R (R Z1798 u67 67) u97 97),(R (R Z3199 u61 61) u64 64),Z4058⟩,⟨(R (R Z967 u67 67) u81 81),Z2086,Z3616,Z4144⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1260,Z2351,Z3902⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1496 u95 95) u125 125),Z2753,Z3983⟩,⟨Z780,Z1854,Z3412,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1038,(R u34 Z2131 34),Z3706,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1316 82),(R (R Z2538 u81 81) u97 97),Z3923⟩,⟨Z616,(R (R Z1548 u96 96) u126 126),(R u128 (R u120 Z2903 120) 128),Z4022⟩,⟨Z804,(R u34 Z1911 34),Z3488,Z4108⟩,⟨(R u18 Z1089 18),(R Z2192 u47 47),Z3762,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1381,(R u55 Z2607 55),Z3944⟩,⟨(R u69 Z659 69),(R u98 Z1737 98),Z2969,Z4040⟩,⟨(R u82 Z909 82),(R u55 Z1977 55),Z3561,Z4126⟩,⟨(R u55 Z1142 55),Z2230,Z3820,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨Z185,(R u120 Z1215 120),(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z525,Z1428,(R u55 Z2703 55),Z3969⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1811 34) 40),Z3318,(R Z4063 u124 124)⟩,⟨(R u18 Z982 18),Z2093,Z3632,(R Z4150 u124 124)⟩⟩,⟨⟨Z287,Z1274,(R (R Z2378 u112 112) u126 126),Z3907⟩,⟨Z575,Z1501,(R u120 Z2782 120),Z3995⟩,⟨Z785,Z1881,Z3434,Z4083⟩,⟨(R u69 Z1052 69),(R u98 Z2145 98),Z3722,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z340 69),(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z628,(R (R Z1628 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1922 34),Z3495,(R Z4113 u126 126)⟩,⟨(R u82 Z1107 82),Z2198,Z3769,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2630,Z3949⟩,⟨Z674,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4044⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2010 u111 111) u119 119),Z3578,(R Z4131 u124 124)⟩,⟨Z1158,Z2239,Z3825,Z1158⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1235,Z2330,Z3876⟩,⟨Z531,Z1455,(R u55 Z2713 55),Z3973⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),Z3324,(R Z4068 u96 96)⟩,⟨(R u82 Z998 82),(R (R Z2114 u73 73) u97 97),Z3639,Z4155⟩⟩,⟨⟨Z308,Z1288,(R u40 Z2453 40),Z3912⟩,⟨Z593,Z1507,(R u63 (R u55 Z2820 55) 63),Z4007⟩,⟨Z790,(R u69 Z1888 69),Z3451,Z4097⟩,⟨(R u69 Z1059 69),(R u98 Z2154 98),Z3737,(R u69 Z1059 69)⟩⟩,⟨⟨Z353,Z1341,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R Z643 u5 5),(R u34 (R u1 Z1663 1) 34),Z2958,Z4031⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3521,Z4117⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3793,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z484 u2 2),Z1400,(R Z2643 u119 119),Z3954⟩,⟨Z711,Z1769,Z3085,(R Z4049 u126 126)⟩,⟨Z934,(R u40 Z2026 40),Z3589,(R Z4135 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2253,Z3840,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1190,(R (R Z2297 u47 47) u61 61),Z3858⟩,⟨Z513,Z1407,Z2656,(R Z3960 u126 126)⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),Z4055⟩,⟨Z961,Z2076,Z3613,Z4141⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1251,Z2341,Z3897⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨Z777,(R u98 Z1841 98),Z3337,(R Z4073 u96 96)⟩,⟨Z1021,(R u34 Z2122 34),Z3670,(R Z4161 u126 126)⟩⟩,⟨⟨Z320,(R u18 Z1303 18),Z2513,Z3918⟩,⟨Z613,Z1516,(R (R u55 Z2829 55) u56 56),Z4018⟩,⟨Z795,(R Z1899 u97 97),Z3463,(R Z4105 u112 112)⟩,⟨(R u18 Z1077 18),Z2170,Z3758,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1366 u31 31) u59 59),(R u55 Z2600 55),(R Z3939 u126 126)⟩,⟨(R u69 Z653 69),(R u34 (R Z1729 u2 2) 34),Z2965,Z4036⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 (R u40 Z1968 40) 55),Z3553,(R Z4123 u126 126)⟩,⟨Z1135,Z2226,Z3813,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1211,Z2307,Z3863⟩,⟨Z520,Z1415,(R Z2697 u124 124),Z3965⟩,⟨Z724,(R u40 (R u34 Z1800 34) 40),(R (R Z3200 u61 61) u64 64),Z4059⟩,⟨Z970,Z2088,Z3618,Z4147⟩⟩,⟨⟨(R u69 Z244 69),Z1262,Z2362,(R Z3903 u96 96)⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1497 u95 95) u125 125),Z2762,Z3985⟩,⟨Z781,Z1866,Z3417,(R (R Z4078 u96 96) u126 126)⟩,⟨(R Z1046 u5 5),(R u34 Z2134 34),Z3716,(R Z1046 u5 5)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),(R (R Z2539 u81 81) u97 97),Z3924⟩,⟨Z618,(R (R Z1552 u96 96) u126 126),(R u120 (R (R Z2908 u104 104) u119 119) 120),Z4023⟩,⟨Z805,(R u40 (R u34 Z1916 34) 40),Z3489,Z4109⟩,⟨(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),Z3763,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R Z2618 u59 59),Z3945⟩,⟨Z660,(R u98 Z1739 98),Z2972,(R Z4041 u112 112)⟩,⟨(R u82 Z910 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3572,Z4127⟩,⟨(R u55 Z1145 55),Z2231,Z3821,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u120 Z1218 120),(R (R Z2326 u111 111) u125 125),Z3873⟩,⟨Z528,(R (R Z1442 u96 96) u124 124),(R u55 Z2704 55),Z3970⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1812 34) 40),Z3319,(R Z4064 u126 126)⟩,⟨(R u18 Z983 18),Z2096,Z3633,(R Z4151 u126 126)⟩⟩,⟨⟨Z288,(R (R Z1282 u73 73) u81 81),(R (R Z2379 u112 112) u126 126),Z3908⟩,⟨Z588,Z1502,(R u120 Z2783 120),Z3997⟩,⟨Z786,(R u69 Z1882 69),Z3437,(R Z4085 u112 112)⟩,⟨Z1053,(R u98 Z2148 98),Z3724,Z1053⟩⟩,⟨⟨(R u69 Z341 69),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z630,(R (R Z1629 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1924 34),Z3496,Z4114⟩,⟨(R u82 Z1109 82),Z2205,Z3773,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1394,Z2636,Z3950⟩,⟨Z690,Z1746,Z2990,Z4045⟩,⟨Z917,(R u40 Z2013 40),Z3579,(R Z4132 u126 126)⟩,⟨Z1161,Z2240,Z3833,Z1161⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1236,Z2331,Z3879⟩,⟨Z532,Z1464,Z2732,Z3974⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),Z3325,(R Z4069 u96 96)⟩,⟨(R u82 Z999 82),(R (R Z2115 u73 73) u97 97),Z3641,(R Z4156 u124 124)⟩⟩,⟨⟨Z309,(R u18 Z1290 18),(R (R Z2458 u47 47) u64 64),Z3913⟩,⟨Z600,Z1509,(R u63 (R u55 Z2821 55) 63),Z4011⟩,⟨Z791,Z1892,Z3452,(R Z4099 u124 124)⟩,⟨(R u69 Z1063 69),(R u98 Z2157 98),Z3739,(R u69 Z1063 69)⟩⟩,⟨⟨(R Z401 u104 104),Z1344,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨(R u69 Z646 69),(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1955 u104 104),Z3524,Z4118⟩,⟨Z1126,(R (R Z2221 u111 111) u123 123),Z3794,Z1126⟩⟩,⟨⟨Z497,Z1401,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z712,Z1777,Z3087,(R Z4050 u96 96)⟩,⟨Z940,(R u40 Z2029 40),Z3591,(R Z4136 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2258,Z3841,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
