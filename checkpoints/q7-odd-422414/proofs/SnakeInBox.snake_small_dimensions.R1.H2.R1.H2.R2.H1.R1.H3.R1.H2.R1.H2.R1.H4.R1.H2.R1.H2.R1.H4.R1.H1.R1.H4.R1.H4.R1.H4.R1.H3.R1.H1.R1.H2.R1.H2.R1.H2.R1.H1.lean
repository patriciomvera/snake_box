import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (lf 155655) (lf 837765199746654370) (lf 63228026216531) (lf 3359007)) (node (lf 96217938911367) (lf 7852204085) (lf 8265118743802991411352) (lf 3440993)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 2007269) (lf 100066161770526)) (node (lf 15100747921) (lf 13490512007) (lf 136905641074869) (lf 868419))) (node (node (lf 2617368583) (lf 3288719375) (lf 7852433491) (lf 3309875)) (node (lf 14161191059) (lf 1396146674501730326) (lf 120410617757850) (lf 3424633)) (node (lf 102815008792731) (lf 106115557187757) (lf 7315742763) (lf 14631067738)) (node (lf 1859747) (lf 15638077641) (lf 1693419988130136120) (lf 14630600794))) (node (node (lf 900812294115631238) (lf 91882494582086001678942224) (lf 1540279456911474710) (lf 3350935)) (node (lf 1237015) (lf 66524816023605) (lf 139103053766869) (lf 9664512016)) (node (lf 8043618172539877081226) (lf 9298010295745849426076) (lf 843823) (lf 131953073193006)) (node (lf 56628540137479) (lf 14027432139) (lf 139104664527037) (lf 16644874360))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 123709622509781) (lf 3342667)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 193520556769360) (lf 131951596797976)) (node (lf 87421577519247) (lf 1663171) (lf 1666395641519816786) (lf 12483117114)) (node (lf 11879653543) (lf 53331750395921) (lf 3514795) (lf 11879653543)))) (node (node (node (lf 1335431) (lf 4094009387) (lf 120410953392339) (lf 3522847)) (node (lf 44533509398543) (lf 16443154611) (lf 1558296054712647754) (lf 3162467)) (node (lf 32437673631771) (lf 35738222026781) (lf 6913024071) (lf 123155906297886)) (node (lf 1008893188419813520) (lf 5436416071) (lf 9298262528114529304756) (lf 16241942642))) (node (node (lf 4765048839) (lf 97318524510351) (lf 7852433429) (lf 3506487)) (node (lf 12013756563) (lf 12416639143) (lf 68725987057755) (lf 3187075)) (node (lf 120407060603019) (lf 139100906021045) (lf 7181262891) (lf 868387)) (node (lf 1482915) (lf 8560262142083443769480) (lf 16712114393) (lf 15033221216))) (node (node (lf 2885804043) (lf 132503030849705) (lf 118211661586583) (lf 3506497)) (node (lf 30238650327059) (lf 106115288719541) (lf 139103053766813) (lf 10200834072)) (node (lf 10478164998020038606860) (lf 175926223011896) (lf 7583965233) (lf 123157516910646)) (node (lf 100617059360903) (lf 14832771277) (lf 139104597409980) (lf 16107044966))) (node (node (lf 1171471) (lf 102816619602099) (lf 136904298930391) (lf 3408215)) (node (lf 118208171532423) (lf 1414163272303001642) (lf 123709823844560) (lf 10940022812)) (node (lf 12953313437) (lf 11953940565911115726914) (lf 16443662515) (lf 12885737536)) (node (lf 12416589993) (lf 16174948557) (lf 3178773) (lf 12416589993)))) (node (node (node (lf 1597579) (lf 15906218155) (lf 120410819158163) (lf 3260709)) (node (lf 1812111379) (lf 12685058197) (lf 121510733439179) (lf 3359091)) (node (lf 50031738724379) (lf 68723570860061) (lf 66527500755017) (lf 131951999451166)) (node (lf 1008911880117485712) (lf 7047159881) (lf 2039991) (lf 15369683030))) (node (node (lf 10134610055) (lf 792729753094504590) (lf 14295916693) (lf 3309881)) (node (lf 1220629) (lf 828762948696850582) (lf 53332555767837) (lf 3416479)) (node (lf 102815008776331) (lf 106115557138589) (lf 139104396091565) (lf 16644333688)) (node (lf 1482925) (lf 14698520779) (lf 136905641238745) (lf 138553498501216))) (node (node (lf 5033517067) (lf 132504104607913) (lf 1777753) (lf 3195205)) (node (lf 47832447049751) (lf 106115288719513) (lf 139103053717661) (lf 105563317338136)) (node (lf 1302559) (lf 12953559225) (lf 132506789224625) (lf 131953610063926)) (node (lf 1384489) (lf 14027415695) (lf 3162371) (lf 16107044970))) (node (node (lf 9961448974183116652550) (lf 133603213598867) (lf 136903762043033) (lf 3359067)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 1089996469384528034) (lf 119857237147676)) (node (lf 12953313425) (lf 1745097) (lf 66528306159701) (lf 138551351017536)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 3375385) (lf 8560118009301034123400)))) (node (node (node (lf 1105927) (lf 1433647) (lf 8929188018558074372242) (lf 3309863)) (node (lf 3422773267) (lf 1499191) (lf 120960977617098) (lf 3342709)) (node (lf 50029859659787) (lf 68723839311901) (lf 136905372803241) (lf 12483584058)) (node (lf 811043) (lf 14564270279) (lf 136355683942582) (lf 136353804124246))) (node (node (lf 13355901063) (lf 1450033) (lf 16443416725) (lf 3440955)) (node (lf 117108257235091) (lf 35737953558553) (lf 123709890978005) (lf 83572547584016)) (node (lf 120409073868939) (lf 139101174472861) (lf 925799) (lf 123156980039726)) (node (lf 1368103) (lf 6241787981) (lf 1711436585663037500) (lf 1876074))) (node (node (lf 13624270987) (lf 8855301943827363070096) (lf 53332287348761) (lf 3211591)) (node (lf 118207768879251) (lf 106115288604825) (lf 1843297) (lf 123155503644696)) (node (lf 157232243326990) (lf 614467) (lf 132506990543024) (lf 13087752250)) (node (lf 3825606697) (lf 13960298638) (lf 3293443) (lf 133057014022256))) (node (node (lf 11745239183) (lf 4094074931) (lf 136904298930377) (lf 3539291)) (node (lf 48932092846103) (lf 103366643826858) (lf 958565) (lf 131951865233436)) (node (lf 15100780697) (lf 1026937276964864194) (lf 139104664576181) (lf 15033983072)) (node (lf 90068884478223274941366282) (lf 8855446076609772716176) (lf 3391773) (lf 90068884478223274941366282))))) (node (node (node (node (lf 9518817198302440800262) (lf 783720904639398026) (lf 63227757748243) (lf 3408159)) (node (lf 10671480967) (lf 12416622771) (lf 9150593986187843240088) (lf 3490145)) (node (lf 1269787) (lf 1548349) (lf 7047274567) (lf 102265185058846)) (node (lf 15101075609) (lf 14430036103) (lf 139104664330421) (lf 1597546))) (node (node (lf 4764852231) (lf 3154468903) (lf 7852466261) (lf 3359031)) (node (lf 10403111059) (lf 1396146124410372118) (lf 1810525) (lf 3449251)) (node (lf 102814874558611) (lf 106115557187741) (lf 59930565173323) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 13872496542763149099064) (lf 131956025983066))) (node (node (lf 1138699) (lf 106114751783085) (lf 1540279456911376406) (lf 3375425)) (node (lf 30238650343447) (lf 66524816023593) (lf 121510733455517) (lf 9664544784)) (node (lf 1286173) (lf 9298023808193998979228) (lf 1974385) (lf 105565330604086)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 139104664395965) (lf 16912449637))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 136903762043093) (lf 3162451)) (node (lf 100615985488019) (lf 9150418326558640242840) (lf 15101305049) (lf 136349643374616)) (node (lf 87421510402190) (lf 1728707) (lf 1666395641519816754) (lf 138550948364346)) (node (lf 12416524455) (lf 53331750363153) (lf 3547567) (lf 12416524455)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 133605092925651) (lf 3178789)) (node (lf 14026940559) (lf 12685090997) (lf 1558296054712647706) (lf 3211625)) (node (lf 50029859676187) (lf 68723839311931) (lf 6913024039) (lf 15369224222)) (node (lf 1008911880251736216) (lf 5973352521) (lf 9298276040562678857908) (lf 16644595832))) (node (node (lf 9597689991) (lf 97318524477583) (lf 14564368595) (lf 3522871)) (node (lf 14161240211) (lf 100617327796375) (lf 53332555816989) (lf 3219847)) (node (lf 120409073885339) (lf 103916399599773) (lf 1941613) (lf 1335402)) (node (lf 1417385) (lf 1663051) (lf 16712114361) (lf 15033253984))) (node (node (lf 5033287691) (lf 132504104607919) (lf 14430134423) (lf 3522881)) (node (lf 47830836371475) (lf 101717107974297) (lf 139103322218709) (lf 10939990040)) (node (lf 10478164998020038557708) (lf 175926223011888) (lf 132507057856721) (lf 15369420854)) (node (lf 783718705347707014) (lf 15906513101) (lf 139104597278908) (lf 16241279078))) (node (node (lf 17043571204107) (lf 102816485367955) (lf 123709622509721) (lf 3424599)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 63229100089443) (lf 102265050841116)) (node (lf 15100797085) (lf 1679555) (lf 1099011914909499570) (lf 12885770304)) (node (lf 15637815465) (lf 15101206729) (lf 3277077) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 120410953375891) (lf 3309861)) (node (lf 3422724115) (lf 16443220149) (lf 121510733439131) (lf 3391859)) (node (lf 32437673615379) (lf 35738221977629) (lf 66527500509225) (lf 136350046027806)) (node (lf 319523) (lf 7047028745) (lf 1990871) (lf 14362132566))) (node (node (lf 11208351879) (lf 96768768688270) (lf 14832836821) (lf 3326265)) (node (lf 10182981059645284720658) (lf 1515577) (lf 68725987057741) (lf 3441021)) (node (lf 120407194820747) (lf 139101174472885) (lf 1080994217999302828) (lf 16912769148)) (node (lf 1876141) (lf 14698504331) (lf 1121530463204868280) (lf 835685))) (node (node (lf 13624254603) (lf 132503030800529) (lf 53332287348821) (lf 3260741)) (node (lf 84022336846697872777953286) (lf 106115288703129) (lf 139103053652125) (lf 10201096216)) (node (lf 1288046537603203086) (lf 12953559217) (lf 132506990739664) (lf 136351656640566)) (node (lf 3288670247) (lf 13624729743) (lf 3187075) (lf 16241279082))) (node (node (lf 96216999387271) (lf 6863008549520194945170) (lf 136904298930389) (lf 3391835)) (node (lf 7896026205551489900678) (lf 103916399583387) (lf 827491) (lf 123155772080156)) (node (lf 15100797073) (lf 1745101) (lf 112434676543674628493180980) (lf 14362001475)) (node (lf 1400875) (lf 16174948497) (lf 3424537) (lf 1400875)))) (node (node (node (lf 1006706695) (lf 3288719403) (lf 8929206034056095482002) (lf 3244331)) (node (lf 5570256915) (lf 31339772698647) (lf 990912328639266970) (lf 3252619)) (node (lf 50031738740763) (lf 68723570745373) (lf 132506789159081) (lf 12886237248)) (node (lf 1368227) (lf 15638012103) (lf 2039929) (lf 138552827412566))) (node (node (lf 13356032135) (lf 35737416605713) (lf 9003002018649834406036) (lf 3506491)) (node (lf 99516339626131) (lf 66524816023607) (lf 123709890977997) (lf 86871082516496)) (node (lf 6862900449933387776138) (lf 139100905971869) (lf 925743) (lf 15369355310)) (node (lf 30239724216359) (lf 7315529805) (lf 1711436585662906428) (lf 16107044965))) (node (node (lf 11476885643) (lf 1466419) (lf 66526426882073) (lf 3293511)) (node (lf 87421443301511) (lf 136902151184553) (lf 1585320401323098192) (lf 10201374744)) (node (lf 10671579287) (lf 680003) (lf 132506722107568) (lf 117660227125306)) (node (lf 7046832169) (lf 13960265870) (lf 3326211) (lf 136355548954736))) (node (node (lf 96217938911371) (lf 7852171315) (lf 123709622395033) (lf 3318163)) (node (lf 10330573028832560988180) (lf 103366643826842) (lf 1876195) (lf 138548935098396)) (node (lf 12953297041) (lf 1630279) (lf 134706483601589) (lf 1876163)) (node (lf 102816082665643) (lf 1728595) (lf 3440925) (lf 102816082665643))))) (node (node (node (node (lf 1138823) (lf 837764100167843978) (lf 102157552558725185994768402) (lf 3440927)) (node (lf 11745222791) (lf 12685058227) (lf 9150593986187843141784) (lf 3514795)) (node (lf 17044376608787) (lf 35738222026805) (lf 7047274535) (lf 13087522846)) (node (lf 15101075601) (lf 963880284776317062) (lf 9298276040563618513076) (lf 16107724912))) (node (node (lf 2617434119) (lf 3154468879) (lf 7852499029) (lf 3408183)) (node (lf 12013723795) (lf 101717107957927) (lf 53332555817045) (lf 3506553)) (node (lf 120407060603027) (lf 139101174472891) (lf 59930564976683) (lf 835619)) (node (lf 1384611) (lf 15638143177) (lf 1693419987324829752) (lf 138553095848026))) (node (node (lf 1006739467) (lf 132503030849709) (lf 1540278906820018198) (lf 3408193)) (node (lf 47830836387863) (lf 66524816023577) (lf 139103053766861) (lf 136349106503696)) (node (lf 10478164980977407000588) (lf 1581121) (lf 7584161873) (lf 13087719478)) (node (lf 100617059377319) (lf 15906480331) (lf 139104127525053) (lf 16913309820))) (node (node (lf 918828891648401546) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3277139)) (node (lf 118208171532435) (lf 1531963) (lf 15101305041) (lf 138548666662936)) (node (lf 10671595673) (lf 1859779) (lf 1666395090623021106) (lf 13087801408)) (node (lf 11342766217) (lf 62128917192721) (lf 3383707) (lf 11342766217)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 118211795902611) (lf 3195173)) (node (lf 1204243) (lf 12416622741) (lf 1558296054712582170) (lf 3309929)) (node (lf 50029725442067) (lf 33539064504349) (lf 1908841) (lf 10604036126)) (node (lf 1008911880251736208) (lf 7047094345) (lf 2040051) (lf 16913031292))) (node (node (lf 11208302727) (lf 96218744414351) (lf 14832804051) (lf 3178809)) (node (lf 14161436819) (lf 12282388647) (lf 68725718605853) (lf 3375485)) (node (lf 102815008776339) (lf 139100906021037) (lf 68726792478765) (lf 16107044899)) (node (lf 1482921) (lf 58829979607051) (lf 16712016089) (lf 131956428636256))) (node (node (lf 2885902347) (lf 132503030849681) (lf 14430036119) (lf 3547567)) (node (lf 30238650327047) (lf 136901614297269) (lf 139103322218701) (lf 100065759117336)) (node (lf 14832607389) (lf 175926222979120) (lf 132507057856689) (lf 12214648886)) (node (lf 819747502366670982) (lf 15906611405) (lf 139104060407996) (lf 16643981414))) (node (node (lf 17043571204103) (lf 133603213615283) (lf 136903762043081) (lf 3490135)) (node (lf 7895918115861830975622) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 105563585773596)) (node (lf 12953313433) (lf 1745091) (lf 2007157) (lf 131954281152576)) (node (lf 15637881001) (lf 16174948553) (lf 3326229) (lf 15637881001)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 133605361344659) (lf 3326245)) (node (lf 1812127763) (lf 16443154581) (lf 121510733373595) (lf 3506547)) (node (lf 50029859659795) (lf 68723839311925) (lf 108807456308923179341512744) (lf 11678277678)) (node (lf 352291) (lf 99135754527527676485877768) (lf 1990839) (lf 14362165334))) (node (node (lf 13355835527) (lf 96768768655502) (lf 16443482325) (lf 3359035)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 53332555702301) (lf 3539325)) (node (lf 120409073901723) (lf 106115557073053) (lf 1135037413527748780) (lf 100067235512366)) (node (lf 1876149) (lf 981896882577490058) (lf 2072701) (lf 1876070))) (node (node (lf 10403045515) (lf 132504104607889) (lf 53332287348809) (lf 3293509)) (node (lf 87421443301523) (lf 136902151184565) (lf 8265136760400524181660) (lf 13087473688)) (node (lf 157232243359766) (lf 106115490054320) (lf 132506990739632) (lf 138550679928886)) (node (lf 3825541159) (lf 13960298694) (lf 3227907) (lf 16643981418))) (node (node (lf 9731956871) (lf 8929043885775664726162) (lf 123709622493337) (lf 3440987)) (node (lf 7896026205551422750854) (lf 102816351084699) (lf 860261) (lf 10469818396)) (node (lf 15101075615) (lf 1876173) (lf 139104933028083) (lf 14362894422)) (node (lf 58827831877675) (lf 132506252353741) (lf 3490073) (lf 58827831877675)))) (node (node (node (lf 2617319431) (lf 26941189316623) (lf 1744981) (lf 3211569)) (node (lf 5570453523) (lf 1396146674501828646) (lf 120960977617050) (lf 3375481)) (node (lf 87421711769747) (lf 95509714816837451367415836) (lf 1117020815994978472) (lf 1597603)) (node (lf 1400995) (lf 13490512009) (lf 1693419988130267224) (lf 123159932829786))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 1761367) (lf 3522875)) (node (lf 117110136283283) (lf 66524279136297) (lf 139103322218715) (lf 100065222246416)) (node (lf 8043492070650799079562) (lf 139100905906333) (lf 876647) (lf 11677777966)) (node (lf 56628540153895) (lf 5436448781) (lf 1711436585126035516) (lf 16108003440))) (node (node (lf 13624369291) (lf 63225610018867) (lf 66526963769417) (lf 3342663)) (node (lf 118208171548823) (lf 136902151184537) (lf 193520556802136) (lf 10201382936)) (node (lf 10671579279) (lf 811075) (lf 1990771) (lf 119859250413626)) (node (lf 7046897705) (lf 13557612686) (lf 3350935) (lf 138554572243056))) (node (node (lf 10671480971) (lf 4094107701) (lf 136904298930329) (lf 3375457)) (node (lf 10330573028832560988168) (lf 103366643761306) (lf 1908965) (lf 10603487262)) (node (lf 15101075613) (lf 12027736542807803314182) (lf 139104933028053) (lf 835651)) (node (lf 96218878664843) (lf 63227757764691) (lf 3490077) (lf 96218878664843))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 102158438020455122562727954) (lf 3490079)) (node (lf 11745353871) (lf 12148170901) (lf 1794139) (lf 3539297)) (node (lf 17044376608779) (lf 35738222026797) (lf 57731273252903) (lf 117658348077086)) (node (lf 864778000343957648) (lf 1646665) (lf 9150688575524852891828) (lf 16241279043))) (node (node (lf 4764917767) (lf 97318524510375) (lf 6241820693) (lf 3424567)) (node (lf 14161207443) (lf 12416639155) (lf 53332555817037) (lf 3539321)) (node (lf 102814874558603) (lf 103916399665309) (lf 7181459499) (lf 1335398)) (node (lf 1417379) (lf 15638012041) (lf 16712114409) (lf 15369764960))) (node (node (lf 1812062219) (lf 106114751783081) (lf 14564384967) (lf 3440961)) (node (lf 47832447000599) (lf 94300641436780481642561560) (lf 121510733389981) (lf 86871619387416)) (node (lf 10478164998020038606868) (lf 35738222010417) (lf 7584161841) (lf 117659958689846)) (node (lf 96218610196615) (lf 13758980237) (lf 139104597410012) (lf 868454))) (node (node (lf 918828892453707914) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3359063)) (node (lf 100615985488007) (lf 33539064487979) (lf 15101272273) (lf 86871887822876)) (node (lf 10671595665) (lf 630857) (lf 16443662547) (lf 15369502784)) (node (lf 15637749927) (lf 15101206733) (lf 3244303) (lf 15637749927)))) (node (node (node (lf 1335435) (lf 12684992683) (lf 133605361361107) (lf 3227941)) (node (lf 1543675923) (lf 16443187381) (lf 1558295504352788506) (lf 3285391)) (node (lf 50029725442059) (lf 33539064438813) (lf 66528037642343) (lf 10604068894)) (node (lf 1008911880251703440) (lf 5436416009) (lf 2040023) (lf 123159664394326))) (node (node (lf 13355786375) (lf 96768768688294) (lf 16443416787) (lf 3211577)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 68725987057749) (lf 3391869)) (node (lf 120407194820755) (lf 139100906021021) (lf 139104396091597) (lf 16241680498)) (node (lf 1876137) (lf 12175328511995280900106) (lf 16712016057) (lf 136354475212896))) (node (node (lf 5033385995) (lf 132504104607917) (lf 972895731106496662) (lf 3178821)) (node (lf 47830836371463) (lf 106115288719529) (lf 139103322218653) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 106115557171377) (lf 132507057660081) (lf 12214681654)) (node (lf 819750800901554310) (lf 14027415751) (lf 1139544861982818492) (lf 16912449638))) (node (node (lf 25840603766799) (lf 102816619585683) (lf 119311441666201) (lf 3539287)) (node (lf 7896026205551489900690) (lf 1414162721943142426) (lf 125359560868002) (lf 13087506460)) (node (lf 15100797081) (lf 1679561) (lf 68727597867123) (lf 136352327729216)) (node (lf 15637749897) (lf 16175079633) (lf 3277079) (lf 15637749897)))) (node (node (node (lf 873787397950750854) (lf 15906349229) (lf 8043744303020015894674) (lf 3162407)) (node (lf 5570224147) (lf 9002857885867424759956) (lf 120410684874907) (lf 3309941)) (node (lf 32437673615371) (lf 35738221912093) (lf 136905372803273) (lf 12215148598)) (node (lf 417827) (lf 14027399367) (lf 1761463) (lf 131955757547606))) (node (node (lf 11208417415) (lf 96218677297294) (lf 14832803989) (lf 3391803)) (node (lf 86321931657363) (lf 35737953558569) (lf 68725987057693) (lf 3383707)) (node (lf 120409073868947) (lf 139101174472877) (lf 925803) (lf 13087653934)) (node (lf 1026919682631073954) (lf 5436448843) (lf 1711436585663037532) (lf 868453))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 66526963769431) (lf 3342661)) (node (lf 100615582834835) (lf 136901614280857) (lf 9298167940976408625308) (lf 117657945423896)) (node (lf 157232243359758) (lf 581699) (lf 1085497268139327664) (lf 105565599039546)) (node (lf 7046766631) (lf 114362766901390) (lf 3260675) (lf 16912449642))) (node (node (lf 10671497359) (lf 1482805) (lf 136903762026649) (lf 3490139)) (node (lf 1253401) (lf 846779546229620890) (lf 893029) (lf 10469851164)) (node (lf 12953297049) (lf 1876181) (lf 139104664576213) (lf 14631329882)) (node (lf 58827831861259) (lf 132506252353737) (lf 3522841) (lf 58827831861259)))) (node (node (node (lf 1543626759) (lf 3288719399) (lf 6241820755) (lf 3162419)) (node (lf 10403094675) (lf 1396146674501828630) (lf 120960977551514) (lf 3408249)) (node (lf 87421711769739) (lf 106115557187765) (lf 7315742795) (lf 14362632278)) (node (lf 1466531) (lf 14564335817) (lf 1693419988130267192) (lf 14630568026))) (node (node (lf 900803498022609030) (lf 62126769446929) (lf 1540279456911474758) (lf 3277117)) (node (lf 117108525703317) (lf 66524279136281) (lf 123709890977949) (lf 123154966773776)) (node (lf 8043618171440365453450) (lf 7084401006900703232156) (lf 876591) (lf 11677810734)) (node (lf 56628540203047) (lf 7315496973) (lf 139104664527069) (lf 16643981413))) (node (node (lf 13624500363) (lf 63225878454323) (lf 66526963769369) (lf 3424585)) (node (lf 100615582834823) (lf 136901614182553) (lf 193520556802128) (lf 10201415704)) (node (lf 10671546511) (lf 1630403) (lf 64329148424243) (lf 12483084346)) (node (lf 7046766601) (lf 1712209) (lf 3449251) (lf 138555109113976))) (node (node (lf 11745222795) (lf 3825639445) (lf 136903761928345) (lf 3408225)) (node (lf 12416393367) (lf 846779546229620890) (lf 1941733) (lf 10940039198)) (node (lf 12953264273) (lf 14430052551) (lf 139104933028021) (lf 1597542)) (node (lf 102816082649227) (lf 63228026200147) (lf 3522845) (lf 102816082649227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf623f0c39f06f1 0xe5c1ec47e387be 0x14ec39e47e587ba 0x15043a047e78f92) (w 0x18023a0c7e70a72 0x1fa632187e78d6e 0x117c36e47eb82aa 0x1fbe3f4834a8fdb)) (q (w 0xbea3f8c11b02a9 0x178c32547f38146 0x1ea23fac34d0c97 0x19223f6c7cd0fda) (w 0x1fde303834d0bc2 0x191c3fcc6a30d41 0x1ff629c87a88ff7 0x1a023ffc46f06f1))) (q (q (w 0x1a8635088018d46 0x1c32401c5a109c2 0x143c2ce48058a72 0x201e3f3867c8a1f) (w 0x1382404c6b70d39 0x1adc31a480b900e 0x1aea406c67d0c6b 0x55235dc71107ca)) (q (w 0x1ff43d6480b9016 0x202640486228ffb 0xf6c407c3c10fc1 0x204e33e84e09023) (w 0x1f6c40ac5390f99 0x18262f18608902f 0x20663d185390f3d 0x1be240dc0d10fe1)))) (q (q (q (w 0xf94270481d8612 0x1db429c8768903f 0x14dc29e87c89043 0x208e08d81568f93) (w 0x5a408c81107b9 0x187a412c19f04e2 0x994305861f8d52 0x3ac0b142658346)) (q (w 0x20a615d829c904f 0x562415c39b0a39 0x8442e4482d8186 0x18d4321482f841e) (w 0x562419c2e91063 0xb4c0db48358c0a 0x1abc358867e906f 0x1dd438f80169073))) (q (q (w 0x20ee2f286ac8eeb 0x1924341c6850d05 0x189a41fc4df107b 0x20ec30045df8bbe) (w 0x20ee40384de8c03 0x210635786b10c89 0x4a400b48438696 0x1adc3384845824a)) (q (w 0x18da423c67d0ce3 0x212630186378d62 0x1d6438c88450eb9 0x1ddc3908016908b) (w 0x4ac09181270e43 0x19c43564777908a 0x20fe41f834a908b 0x1e36399878d002d))))) (q (q (q (q (w 0x1c6e3b2871b002d 0x1c8e3918779002d 0x1c663ac8719002d 0x1d6625d83eb06f1) (w 0x1d9626684cb06f1 0x127a3bcc2d9106d 0x1ffa41bc4c50762 0x20f41a547ff88ca)) (q (w 0x213603e87229097 0x4ea427c3e706f1 0x1262428c011002a 0x188a429c36106c6) (w 0x1fec2d046238d6e 0x215e311864290ab 0xa8442cc5e10c51 0x14042e3485b8c0e))) (q (q (w 0x1a8c335485d89fe 0x110c430c60510bf 0x199e35b866690c7 0x5a432c5df0c09) (w 0xde238bc7450e2e 0x199c33e4867898a 0x21ae35886ae90d3 0x18322f0c5e10c0d)) (q (w 0x181e0d1862f0d56 0xc943e287330ef1 0x21c119462f8642 0x1e4438f81b690db) (w 0x1e4632783688e3f 0x21be0ce819f05f1 0x21c627f85010b91 0x6da3bcc86f0ef2)))) (q (q (q (w 0xb643bc87c50e66 0x150428a473385a6 0x177430a453b8a76 0x29c24e45dd8346) (w 0xd5410682f88c2b 0xc9417d47c58642 0x21ce03d816290df 0x21c0b148758262)) (q (w 0x21e6125835490ef 0xbac312c6370c49 0x1ac4339487b8546 0x122a334c66910fb) (w 0xfbc3ee487f8802 0x220e29785589103 0x189e31386a31069 0x1e1241ac35f0709))) (q (q (w 0x1262442c77f0a72 0xe141ed48878766 0x10043cf488980fe 0xc2437d488b8f96) (w 0xc2437a488d8616 0xc643eb488f8ebe 0x1fdc0ac48918dee 0x1c5439b80169127)) (q (w 0x22560ff82328e2b 0x14720e5c19b0395 0x225e2ac85550742 0x226629e85390fa1) (w 0x226e0e282470469 0x1d7c38681090de9 0xc7c13482f8913b 0xe7c1d2855a913f)))))) (q (q (q (q (q (w 0x1ce429f87aa9143 0x1ec4256879c8e73 0x6c417146f38de6 0x1adc348479d8356) (w 0x15541e585348d6f 0x228e0d781ed0ab6 0x113a420c8410691 0x12841d883d30ffe)) (q (w 0x1692452c41301b2 0xf7c1ed48a78d3a 0x22ae27f85349153 0x22b63c985930f95) (w 0x22be141828b05f5 0x1682458c6a90ba1 0x117c2d045718ae2 0x1a4e35886929167))) (q (q (w 0x17962f286910ac5 0x1a463e6858f0f25 0xa45ac6430695 0x20d22e8c5d30ba2) (w 0x174e1ee83d9072e 0x58a45bc03907b5 0x169230ac12f0c2a 0x812404c2a11012)) (q (w 0x53426b48b9841a 0x8dc45c82349177 0x22f618183489173 0x22fe0cd819d046d) (w 0xaec37148b99172 0x20c417648c18572 0x9441a083549187 0x12721a0c1ab035a)))) (q (q (q (w 0xfb41bc48c5826a 0x178e2f1863c918f 0xd3231ec2bf1165 0x7cc11b48b38576) (w 0xc0c2e548c98372 0x189414e48cb8ada 0x13c62ca84f08c4b 0x1264433c4c110cd)) (q (w 0x233e09b849c919b 0x234610782130465 0x732469c1e10465 0x8cc11b81e1006e) (w 0x22e402d823691ab 0x236613082ea91af 0xd5246dc42f0831 0xfb41ed42cf859e))) (q (q (w 0x237e2a7853291bb 0x1732470c2390ab5 0xd8c25048e3886a 0x1aa433148e586c2) (w 0x239e2b685a08cc7 0x13a23acc4b90eb1 0xc942e548e987de 0x23b62be85ca91d7)) (q (w 0x23be1ce839b03e1 0x58a3b7c2bf0edd 0x58a478c083006e 0x12ec1bc48f3892e) (w 0x1bb618886ec8977 0xf6247ac43306f1 0xdfc1ea48f7810e 0x23ee1e1849c91f3))))) (q (q (q (q (w 0x147247ec1b104b1 0x23fe2a9855903d6 0x2406230846706f1 0xde223cc47906f1) (w 0x12e425d49038732 0x213e1f5884e8977 0xf52482c08707b9 0x1b2c00b490787de)) (q (w 0x22c432746cb8daa 0x162a327c3690006 0x5a2c5c5c30526 0xfdc1bc41a5834a) (w 0x22c6477838487ef 0x1372277c4fb09dd 0x1bc35e484b9096 0x218422046bd8e6a))) (q (q (w 0x201e40384dc91df 0x23ec250490982aa 0x242e062815491f7 0x55a486c6b10c05) (w 0x243e18582eb1092 0xd22313c627053d 0x21541a449118632 0x14d61e6853490ab)) (q (w 0x1552489c13505f5 0x21a4270491584a2 0x19ca48cc443122f 0x11d41bc4673921a) (w 0x14342ad447588f6 0x24362d2847b8472 0x11e248dc2c5069a 0xfd41fb447388e6)))) (q (q (q (w 0x154c10a853487eb 0xa4c17c43f78ab6 0x4240aa44798512 0x31422c8862923b) (w 0x12a4246491f9216 0x234e46982369243 0x248e02e805507b1 0x2496245884709b9)) (q (w 0xebc2ed86410cc1 0x216433643af8006 0x216612d829e8cc3 0x554493c865053d) (w 0x19ac40084dc9253 0x200643081588cd7 0x218c0aa492b8882 0x19fc26e486381a2))) (q (q (w 0xda2357c6af0d62 0x1f40b146578cae 0x24be0348158925b 0x3c2336c6850cd9) (w 0xfbc3a0493182de 0x1a1c32589109267 0x18ae326862a9223 0x24d61ec803507a9)) (q (w 0x24d2488c91109b9 0x24d41c2493787de 0x211c26f438587aa 0x24e60688154908f) (w 0x24ee1e683cb09d1 0x15cc32a867b0d2d 0xf7c409469786d2 0x24f608d848c9027))))))) (q (q (q (q (q (q (w 0xd2232ac65506d1 0x1a1433b493f858a 0x250609c84a08cef 0x171a4a1c0d1053d) (w 0x1fec1a449458982 0x25261818354928f 0x13824a5c32305f5 0x684277494d87be)) (q (w 0x73e0cd81ce89df 0x161a20bc363082d 0x14042c445878a02 0x9d60cf82748b13) (w 0x812100c19d0401 0x6741014205833a 0x10661b184188407 0x73220dc3630835))) (q (q (w 0x13f441541cd8336 0x161628085849057 0xed2139c19f04e5 0x13fc29943b586c2) (w 0x203e1b0880e8a67 0x236a28ec4fd0a39 0x68427848db86c6 0x13c621a858a8343)) (q (w 0x14520fcc19503f1 0x13e42b9451589ea 0x99e0cb82668ae7 0x1012203c35b080d) (w 0x64c0e1440586b6 0xdf61ab837c8387 0x14ea0ccc19909d9 0x13fc46f44ed89ea)))) (q (q (q (w 0x162e31787328a77 0x992317c8bf11a9 0xd7c4584265832e 0xd661ac83ae8e67) (w 0x22921d7c0111111 0x1764001488991ca 0x176e2ed80028bb3 0xa2eac5d50005)) (q (w 0x182c0d140038bae 0x182e30681a28baf 0x68a306c60f0345 0x184c0d1460f8c22) (w 0x184632883688347 0xe521b4c65306d1 0x1ac42fc43958cbe 0x17ce35185f28bf3))) (q (q (w 0x17d21cac6a30729 0x1a142fe45f58d0a 0x17de32685f68bfb 0x1a222ffc64d0bfd) (w 0x1aa430b46138d52 0x182e355860a8c2f 0x1752308c6ab0c21 0x1a6c30645d58d36)) (q (w 0xe34780028c1b 0xda2307c68f0c1d 0x19ec32d43698d1e 0x176633d85d88c9b) (w 0x17b2328c67b0ca9 0x190431945ed8c82 0x176e32085da8c67 0x5a0cdc19b002d))))) (q (q (q (q (w 0x67400b41a98352 0x67e0cf8016833b 0x5a0d3c1a7002d 0x1c9c00b46418dfe) (w 0x195639780168ca7 0x5a32dc6e9002d 0x1cac00b465f8e62 0x2600481b6802f)) (q (w 0x6da007c00f036d 0x1c740db40138026 0x13cc1ae8198836f 0xd761b284ee8333) (w 0x682279c1e71055 0x140427841a186ca 0x6de3bd81b689e3 0x190229dc3cb0a75))) (q (q (w 0x1dfc32946418e0a 0x19563c486548ca7 0x197a32dc6ef0cb5 0x1e0c00b465f8f16) (w 0x19ee1928778802f 0x156a1d7c005075d 0x22ac10a81ab0a3a 0x67a344c8ff0d0b)) (q (w 0xd22347c00f0012 0xf342ac469b8612 0x1aa602d82028d47 0x55a355c64b0695) (w 0x176431046b18ce6 0x1ba61d883848c43 0x1bbe39f853d0e79 0x24e237fc7f90b49)))) (q (q (q (w 0x14bc47f471d8216 0xf5402c83b48e4f 0x854455472b87b6 0x1232397c5530ab6) (w 0x12b408885bd108a 0x18042de47318622 0x1cf602b82028c03 0x1de61a687fb0b49)) (q (w 0x15642a982390a1a 0x4c00487148ef7 0x1c09f4715801e 0x211603481569057) (w 0x1aaa452c10b1215 0x14ac2ac86790472 0x22fe19285cc9163 0x1c5246ac2b31291))) (q (q (w 0x237e39d82d505b6 0x16da4a4c6730915 0x21ac24485610a46 0x1441a83da8a47) (w 0x25461da894f80b2 0x1fa41a44953870a 0xc6442185ba92ab 0x172a421c56f095a)) (q (w 0xcc0cd4957865e 0xd2446585a092b3 0x19bc333864b0d3a 0x182c34585149197) (w 0x1fe4321891a8d17 0x171a4adc6050fce 0xa4c2c3495d8afa 0x1c524afc5c70b9a)))))) (q (q (q (q (q (w 0x77428a47158e76 0x1344269837883bb 0x1cee1d5848889a7 0x258608586b10919) (w 0x258e1cd83970aa5 0x25962ac83a10aa9 0x10fc2218097080d 0x16740ee85a0812f)) (q (w 0x1abe35785ba83bb 0x20f61a4883d09b9 0xbf24b3c6190385 0xc244254969864a) (w 0x25b625b84dc92d7 0xc0417e828504e9 0x25c641d815492df 0x10624b9c12705f9))) (q (q (w 0x257a4bac49f0156 0x130c1bc495f8a5e 0x186c0fc44c3898e 0x8e441f41f98c1a) (w 0x186e29785c68c1b 0x118e236846306f1 0x11b623f847706f1 0x1f8248bc9170881)) (q (w 0x12623f0c4330792 0xc2c1a4497592ea 0x25e6092849c92ef 0x172a4bdc30b0695) (w 0x25fe2bf897d8652 0xbe417e80a904e9 0xa4e14985889303 0x156a2c4c33d0b99)))) (q (q (q (w 0x21042dd498387be 0x261610b85ca9083 0x12624c3c0c302a9 0xde24c4c3cd078a) (w 0x14c42e4498b8792 0x263e1908354931b 0x26461ea83990709 0xdf24c9c7e10b8d)) (q (w 0x176c1ac865d06ce 0x122c013804f012a 0x13e220843f0912 0x1872028c05105dd) (w 0xde204ac2410c16 0xdf2120c86712ba 0xd9e220843f004e 0xf62027c401009d))) (q (q (w 0x151c1a6460b80ae 0x20e42dd45478b4a 0x20e62b785ba8c3b 0x1352350c6a109b9) (w 0x3440ac495d86e2 0x23d61e188f4932b 0x231a4cbc3c50aa5 0x145c39748c787d2)) (q (w 0x23e24ccc37907da 0x1fd434348f987da 0x266e0f4855a8feb 0x1cba342c3c50d09) (w 0x1a1447f4997932e 0x26761d583dc8d0b 0x13a4cfc2710601 0x137433e86670ce2))))) (q (q (q (q (w 0x1ac6358848a809f 0x1382473c2b311cd 0xdec45449a188ae 0x268e208849c9153) (w 0x1a524bcc41512f1 0xdcc4af46958cda 0x26961c083da92bf 0x10fa4d3c4010881)) (q (w 0x15bc42a49a98802 0x26b641282fa9357 0x26be06284011255 0x26c624486690889) (w 0x210a4d9c3c511fd 0x3140ac48438472 0xdbc1cc872a936b 0x26e60618626936f))) (q (q (w 0x171a4ddc5790b95 0xf342a949bd8a96 0x12f447449bf86f2 0x270e25b86ae9383) (w 0x122a4e2c3c700c9 0x14e43a649c78222 0xb143fa84e09393 0x272e0ff82fc8feb)) (q (w 0x212a488c4b71221 0x1d4a4e6c319096e 0x7cc11949cf858a 0x15043a649d185da) (w 0x44c08b85da93a7 0xa0614085ba93ab 0x230e18588c312f5 0x45608a81190bb1)))) (q (q (q (w 0xc024ebc4ab12d5 0x22d24ecc2fd050a 0x14f43a648b58612 0x3c38b49db8e9e) (w 0x1d424eec74b0026 0x92c11749c99392 0xf5e1e283d693bf 0x154a4eec00913b9)) (q (w 0x12a402749e18b5a 0x1cd64e9873493c7 0x23be20088ef0fe1 0x58a4f2c2450465) (w 0xf724f3c12f01aa 0x10ac20b49e980fe 0x234c0e6823693d7 0x27be25484dc93db))) (q (q (w 0x1872290c5210b71 0x2ac24c461d8ade 0xcec2e54499893e 0x27ce126823493e3) (w 0x12724fac30b1355 0xf6a4fbc4330856 0x15ac2cc49f9810e 0xf041da49fb89de)) (q (w 0x123c334843e93fb 0x27fe13682f88cd3 0x120e24183710909 0xbea242c74b13b9) (w 0xf0c481474b84e2 0x1472481c3d907b6 0x27761cd83850b1e 0x113601c844d01e1)))))))) (q (q (q (q (q (q (q (w 0xbe2500c1e70399 0x55a501c2fd0152 0x219c24e4a058216 0x6ac1228896940f) (w 0x8dc15583009413 0x282e052819e8557 0x128424f842d1315 0x8121cbc3971317)) (q (w 0x22e44f681cd0356 0x283e4f6805b141b 0x24144fec9fd07b5 0x6740cd82369423) (w 0xd7c1b089049427 0x285e1258190942b 0x21c11a81e30399 0xf6402f89ec9433))) (q (q (w 0x189631282ea9437 0xe5e1ee839707b1 0x263a50ec2610539 0x170c149498f849e) (w 0x1064216849e8527 0x340784a1f9282 0x10b420c4a21800a 0x23761c088dc9447)) (q (w 0x28961bc840f140d 0xfb4397839b07b5 0x28a61f68834944f 0x20d2515c39b1069) (w 0x145c2a94a2d8732 0x28c60688440945f 0x22519c0d10c4d 0x8ba51ac2470486)))) (q (q (q (w 0x3c004819d0336 0x115c4924a37836e 0x8bc02a89589473 0x100449249598466) (w 0x28f650189589477 0xbf251bc013146d 0x28fe0fd8a3d947a 0x1c2c004800f0c81)) (q (w 0x1c6a385c70b0026 0x1d9c004800f0026 0x156c1e588aa9483 0x2040ce43cb8aaa) (w 0x914117823503fa 0x1a8635085a09487 0x72e01980870395 0x8ba522c0ad0941))) (q (q (w 0x28e2523c1e903c6 0xcb44c04a398802 0x292e21684169493 0x171a2c3c8e30b0d) (w 0x14c450448e3930a 0x7ec46882fc930b 0x16162c3858491a3 0x161e25484ab0df5)) (q (w 0xc021fac3f50ab5 0x2040b146fb845a 0x1e92074c0e9149b 0x161e2c386f1096e) (w 0x269a527c5750b91 0xf34299466b8cd6 0xbe2528c5cb0b92 0x78c11a4a538652))))) (q (q (q (q (w 0x161e2c386f294ab 0x1d2c05584ef0ad5 0x124c52544ef802a 0x8d2379c56b0b26) (w 0x1c2a3a5c031006e 0x1352385c249048a 0x134c1e4876510ce 0x14f43864a57886a)) (q (w 0x296e0f4855494b3 0x297611a80570409 0x7a40f181ab148e 0x2986192835494bf) (w 0x295e2e48a570b99 0x298e2bf83290b91 0x298252cca590e1d 0x1740a04a6585b6))) (q (q (w 0xfc403c83d894cf 0x26c620089b094d3 0x1b2e365845b0cbd 0x29ae22b845b0db1) (w 0x29ac37184590f5d 0x1e3c22f86d68dc7 0x1b7a3c7c6e30f32 0xd523ccc7ab08b2)) (q (w 0x8ba3d7c243066e 0x1fc50d405780ae 0x15e02b82349437 0x10044d386950ac9) (w 0x7ac0f382348d2b 0x289e1b78a2683d7 0x29ae1b783b50fc9 0xf52536c5190795)))) (q (q (q (w 0x1c3a47ac7e111ea 0x1a436f89b5936a 0x29c6043874094df 0x1374343860914de) (w 0x15043e34a6f8f56 0x29bc2ad824b0e7e 0x20441d284510946 0x1ee43f088f50866)) (q (w 0x1cfe27187950f06 0x62e0c880770315 0x13244cc8a711369 0x137434386090316) (w 0x128c3ca84830e7e 0x1a43d584510dbe 0xdbc39584331022 0x1ee43f084e311ea))) (q (q (w 0x1bec0b1418b8f06 0x2252241c0e304de 0x9ac17d46fb80f6 0xbf40ff8a0a8e7f) (w 0x12742c3481185f6 0x14c03348958946 0x23d62c1837880cf 0x120241fc309107d)) (q (w 0x28841da836f06e6 0x68627d81a0936b 0xa4a27dc2150a75 0x14c4e24293886a) (w 0x14d627f85348a77 0x25124e2c03b0399 0x4c34749458aee 0x28be1f68a2e8d1f)))))) (q (q (q (q (q (w 0x26da4c2c1b31309 0xd7c4ee439f873e 0x27760028a18936f 0x240a50cc0051435) (w 0x23944c549038866 0x286e0d58a6c9317 0x3ca374c36f0dd1 0x1a3a077c0ef000e)) (q (w 0x9c427740f3836e 0x1a3e3f0890289df 0x2842481c1b31411 0x8442994a09810e) (w 0x17542f380709423 0x17424a83b480e3 0x175612683f4892b 0x12722f3c3191081))) (q (q (w 0x44451d4a6d8946 0x144154a3b8956 0x29be3ce83549057 0x812538c03b1401) (w 0x29ce11780570422 0x28dc53ac2c906a9 0x29e61b788aa94ef 0x28a647b8a291209)) (q (w 0x29ee27e84ff0aa9 0x20d253cca790a39 0x17c2e94a7d94d6 0x2a062b789c294ff) (w 0x23721a7c34f0b91 0x39c5094a838106 0x1fc3204a8581c6 0x21445b4641810a)))) (q (q (q (w 0x2a260098a12950f 0x91c0db8a35001e 0x4c32f4a358486 0x1f063e08009001e) (w 0x622545c2f10561 0xf6a546c3f307de 0x28da547c23509e6 0xbea548c321063e)) (q (w 0x6c444f86a98d52 0x944167489f863e 0x14c42c2898c859f 0xc6e18d81a28b0b) (w 0x18fa549c26901e5 0xd7c1ea460f8c1e 0x2646273863f9322 0x291609b8a4505f5))) (q (q (w 0x2a5608381050bb5 0xbda54bc12b093d 0xf2a54cc3230246 0xfec5364a7994f2) (w 0x2a6e546855a94db 0x1c4254ec61d09b9 0x4dc4ac4805900a 0xa4c27185b2953f)) (q (w 0x116c06388088527 0x98414f4809857e 0x2a8e19482fa9543 0x5a547c087151d) (w 0x1ee4009800f0012 0x2a9e0fd8a02954b 0x2aa600980090339 0x1e0a555c25106a9))))) (q (q (q (q (w 0x1cde39b8aad8a7e 0x2abe2a0853f0f8d 0x2a92558c1090de1 0x14fc0c54ab38a7e) (w 0x10cc1bc83990dde 0x16cc2c7846d0b96 0x172427f852f0a9a 0x62e1aa88790e6e)) (q (w 0x15fc38acab30e29 0x93c55588790316 0x14f4552418b86aa 0xccc19b86531557) (w 0x2ad61a98a7a9567 0x62c19b83330012 0x2acc55a800e956f 0x2adc0c583370666))) (q (q (w 0x2acc55a80129567 0x2ace0c58333066e 0x7c40e780871419 0x340038189007e) (w 0x2284273846d07e6 0x156c2e0852f0b66 0xce419285910aaa 0x9440c58519035e)) (q (w 0x1a5201fc0151566 0x1c8427580d104c2 0x1dd438b86550ca6 0x2c00887830e32) (w 0x11dc407846d12ea 0x16cc2c7859108a2 0xfa42aa85c10b8a 0xc9452c81890ab6)))) (q (q (q (w 0x9440c581af0672 0x2acc28c858d007e 0x58c22683dc839f 0x7c60d2813f0106) (w 0x7c4002807d0ba5 0xf444da816283e3 0x7c60f883b500ba 0x9840df80c710f5)) (q (w 0x1f1c3ca874f0dbe 0x1d82275c53f0fa6 0x256437784eb0a7e 0x221c24e82050206) (w 0x12041b6842b03e2 0x17142d985910b1e 0xfa41f685550b82 0xcdc19283030ab6))) (q (q (w 0x5b42c6803f0672 0x9440c58519039e 0xce454d403f9566 0x146401f817102fe) (w 0xfe0c58ab304a2 0x1d7a0b8c11b1561 0x139c2d941cf8a7a 0xfc2aa855b0b82)) (q (w 0x62c55982510a32 0x277c29f88de807f 0x2a940db819b033a 0x14c400780130012) (w 0xfc16d82d509fe 0x62c1a785548317 0xfe01f85af0b56 0x8ba0c5c32505f1))))))) (q (q (q (q (q (q (w 0x1b5a0f8c1b903e6 0x1c821a7c0d10186 0x2432d87230956 0x1c8a240c00f0026) (w 0x139e00780130012 0x1401982050465 0x44408d86e689d7 0x1b5e08586ea8d2b)) (q (w 0x1b3c38180c50eb5 0x1b3406287468d9f 0x1e9c273434f869e 0x4c004865289cf) (w 0x1f32373c7b5001e 0x156a381c753037e 0x344150471787e6 0x364070819c8e33))) (q (q (w 0x1e5429e879281b3 0x1c8646986ee81c3 0x19423a3c1c70469 0x85c51e475b895e) (w 0x12cc2578656901f 0x1d6e259875a895f 0x70a39fc1230e7d 0x48c3ba4025804a)) (q (w 0x237e30b81c290f7 0x55a4bac0851171 0xecc1ec49b593aa 0x283608b85d093bf) (w 0x12320f0c1e10399 0x1ba2292c5bd0a4a 0x6e441443e787ce 0x2ac606685d09537)))) (q (q (q (w 0x23c00f838b0c9d 0x16ec1de80450852 0x55c0aa84dd09be 0x1a0c3568149028e) (w 0x18ec31a85fd0bc2 0xc4408484b705d6 0xa141418878808b 0xe9c1d1855a811f)) (q (w 0xa164e283da8293 0x28021c5c96510cd 0x213c27443a38066 0x271e25589c6877b) (w 0x16ca559c5270ac5 0x8ba55ac2df0a32 0xf341bc4a5d94ba 0xa7255bc5591142))) (q (q (w 0x28320ddc2bd0376 0x32455842bd8226 0x16ee25485ba941b 0x6662eb86130331) (w 0x172a309c57d118d 0xd3c3834ab18aee 0x2ade2198ab68e0f 0x1bca55cc45109d1)) (q (w 0x156a379c56b0156 0xa2c2e44abb87de 0x108c2b94abd851e 0x23b2211c59f0b4a) (w 0x146c1bc457389a6 0x226644c87c691db 0xaec1a447c98f92 0x18863108266957f))))) (q (q (q (q (w 0xf2a560c53d0f99 0x14f400b4ac383f6 0x7fc4b94ac58ca6 0xc04107834292e7) (w 0x14fc3ea4ac785f6 0x2b2e29e87d49593 0x1bba566c0850469 0x6e410e8acf846a)) (q (w 0x188210ec23900d2 0x156a04cc1970132 0x256437741978a32 0x13841f184ae8c43) (w 0x2b4e11786ee95a3 0x1bba56ac23d0699 0x249c49c4ad78a7e 0x183c18e4ad981a2))) (q (q (w 0x183e46886ee863b 0x1daa468c6671461 0x21411b4adb95ae 0x2b7e43c86ee95bb) (w 0x2422570c45709b9 0x2b2437749098216 0x1464129855a9593 0x273c366425387e6)) (q (w 0x1dbc36846cd9182 0x31c36346d19182 0x2aa2363c43d069e 0x201a3b7c1b7001e) (w 0x4f2403c71d0956 0x28ca460c013001e 0x115c40349cf80de 0x242625589089553)))) (q (q (q (w 0x156a354c6a905f1 0x2b2c3e64ae38a36 0x2b9602a813c9597 0x2b9e37c810b0f45) (w 0x23063b788c10601 0x2ba625a84b10cad 0x190c176821b0695 0x86e30187e70c6e)) (q (w 0x20f622b82bb1079 0x208c11082251185 0x86e185811b0436 0x88627c84f50b39) (w 0x4f2112c12710f5 0x230243dc005000e 0x115c2d248c181e6 0x85c1e548c38576))) (q (q (w 0x12a43d04aeb8aaa 0x181c1634aed8fae 0x2bbe106876e8c0f 0x1bda578c3370b09) (w 0x4240ab4af382ee 0x2bde33d8a6095eb 0x20ee255883b1409 0x62257cc5410e19)) (q (w 0x62a12ac35504aa 0x21c4549818b8ede 0x2bf6062891c95f7 0x2bc257fc4590db9) (w 0x278c3e54af18362 0x1e7c3e787250efa 0x1d8c08d87a493c7 0x2c0e1e285589603)))))) (q (q (q (q (q (w 0x66a44fc269113d 0x1b7a0cdc88710a6 0x5fc36148878a7e 0x24743f886f0960b) (w 0x2c1e3cc87948de3 0x190224ac3c30929 0xc9c39f4641810e 0x1b1e14c86c68e7f)) (q (w 0x1ba2578c03f15e1 0x2943f946e986d6 0xf9e1b583e6814b 0x16123f9ca7b112d) (w 0x4b424145858362 0x225e53d8ab68907 0x196c32f8a810f19 0x26a43b946558caa))) (q (q (w 0x1dba32dc3570f0e 0xa9c17c47738422 0x62e079818a854f 0x219c2e5895f11e9) (w 0x1a4c2914787836a 0x9bc54c452390fa 0x1bd4088879e8f1b 0x197c22b86549503)) (q (w 0x35e06b87230eea 0x1b7232ac26f033d 0xbda32fc79308b6 0x8bc11982a502ba) (w 0x1fcc53d8a370422 0xb3c43c824b0592 0x84415347758dde 0xb243f98a7b146e)))) (q (q (q (w 0x1dd437782550496 0x9563e482cf155e 0x1c12168c2d115bd 0x8943c486d5135e) (w 0x1e3417b89590eee 0x9540e482a500d2 0x28dc108822f0466 0x92c16487f314f6)) (q (w 0xb943ba86ef10f2 0x1f24168878f059e 0x14f43e74225955e 0x1e40c442558fae) (w 0x1b4c4ea8ad0854b 0x1b6435c86db0d92 0x16dc36780c5019e 0x21ac341815902ae))) (q (q (w 0x1a9c34f86a50c12 0x14f43e542f78b42 0x15bc17b45b78fa6 0x29642db825501c2) (w 0x72c152817b1596 0x844117823300d2 0x1fcc53d8a370a56 0x21e412582b30592)) (q (w 0x1e3c16782250dde 0x72e55787c905a2 0x226c117815f1515 0xd4453d8a91038a) (w 0x180412a422586a6 0x3b40538159112a 0x1564158852b0182 0x1cc52c82f105e6))))) (q (q (q (q (w 0x226c11780690116 0x29ec0c48a91038a 0x1f2455786ef044a 0xc8c1a983510606) (w 0x1d2c06b40738396 0x8bc02b82f10562 0x1bbc53d8a91038a 0xc8c1a983510606)) (q (w 0x72c3e48aaf00e6 0x22e53c87f280e7 0xd4c06bc7f3042e 0x72c1a880730682) (w 0x71452e42258f92 0xcc419a8a37054b 0x1bbc1a98a7b044a 0x1f240e58aaf00e6))) (q (q (w 0x1060a4804080e7 0xa9a06bc34101ad 0x21e453a8a3703f6 0x5261258a7b059e) (w 0x1ccc4838a8d0d09 0x146c17882b10e96 0x2a440e283cb045e 0x5f40a483510642)) (q (w 0x92c53d81750306 0x8bc10889028293 0x21e453a8a370552 0x1bbc1258a7b059e) (w 0x35a0e5c7c9155e 0x92c0a481cb06a2 0x1f24039817d0dde 0x2bf43864073955e)))) (q (q (q (w 0x1e4c3af86dd0dea 0x1ec422b879a81af 0x1ce2ca80728293 0x1bda0bec1cf0ec1) (w 0x1e820e5c6f50a7a 0xf620e7c79f0a7a 0x90c1aa42258452 0x165c03942a7866a)) (q (w 0xaa655786ee80e7 0xb3c2c2889f15f5 0x1cc3a08595064a 0x92c4c28a768593) (w 0x21c416487c9059e 0x29d2164c073064a 0x91c15242cf8666 0x1f0422b84e6854b))) (q (q (w 0x115c3d642d18e3e 0x28da17bc7db0f2e 0x261453d82cf054a 0xb243e482a90496) (w 0x7ec3b7407380e6 0x15e0e28056854b 0xb2630285030dfd 0x9bc07184830561)) (q (w 0xd462cb80e0859f 0x2854509448388ae 0xdfc41b837889cf 0xbec137819c8c03) (w 0x204c1ed46b985fa 0x19a4247837b0ce2 0x1b262e983ab0cd3 0x1a0432587f90a8d))))))))) (q (q (q (q (q (q (q (q (w 0x15143bc45478d0e 0x15162a384e10a92 0x1ae22a3c4c90939 0x38c43b4549865e) (w 0x178e2f189d081c7 0xb2648582c9123d 0x1daa367c07b104d 0x12ac0e546d38a7a)) (q (w 0x21d403d82aa8db3 0xaae52c82a903fe 0x382369c6d30ed1 0x72c255810b1472) (w 0x27a236dc5950b6e 0x26a4244837b0756 0x137433e86670ce2 0xcbc4b946ff8802))) (q (q (w 0x115c37f84a904aa 0x165415485b701c2 0xaae0e782ab0db6 0xaaa305c05f0c15) (w 0x12ac37a42ab8b2e 0x115c4f1804f0a92 0x194c3c987cb002a 0x150429f87250efa)) (q (w 0x13e15586ef0b2e 0x1f1a29fc2270115 0x148c4d485610a12 0x19f433f86670d6e) (w 0x12a42b7840109ba 0x148e07082550b6e 0x148c36dc45701c1 0xb3c37e80028a47)))) (q (q (q (w 0xd2406982b30bde 0x5435c8303127e 0x42c0868027158a 0x249432d89a9021e) (w 0x19ac200864b0cce 0x16dc0e586870cfa 0x1b6414c84dd01c2 0x1cc02782ab0da6)) (q (w 0x152400a8ac4809f 0x1b6c1558523009e 0x13e0e785950b2e 0x34e38781650dbd) (w 0x14f438681650db9 0x13841ef891b01a6 0x182433e869d0fe2 0x269c33786670c96))) (q (q (w 0xd6433440d388ae 0x33c065811b00fe 0x10c29e87290e1e 0x46c03f86c88087) (w 0x30443980430e1a 0x12ac25381cb01a6 0x1b4c2db86ff0802 0x10e070845702fa)) (q (w 0x10a065c2c315a9 0xaa402780730b2e 0x1c9c1bc40438f92 0x34e29e86de819f) (w 0x15a021c5950085 0xdd44d940578492 0x43639583d506de 0x13841ef89a906f6))))) (q (q (q (q (w 0x18143f3885f0cfa 0x46c36480691046 0x14f4071870f021f 0x5f422b87c90552) (w 0x3842008043158a 0x43c38642ab809e 0x2b1420082ab01c6 0xaa4021817d0b6e)) (q (w 0x13c07084570f92 0xdcc1f480ce8087 0x43e55586e6809f 0xb22021c5970085) (w 0x165402142ab858a 0x9240e2822e8087 0x10e02181ce8593 0x1b4a167c9cb0d71))) (q (q (w 0xab411b435980e6 0x287c02c805f0602 0x71429f4375801a 0xc0415981fb0562) (w 0x16dc13780a71356 0x1f241ac849d158a 0x10c47282cf0606 0x1abc2b785b686b3)) (q (w 0xb3c18183590946 0xdd412a804311ca 0x1b9a1acc0430552 0x2a7412a453f8a7a) (w 0x165c1ac45498b6e 0x17141c543598906 0xde44638ae28717 0xe2c24e895f0822)))) (q (q (q (w 0x290412480570e36 0xe2a02bc8e50ece 0x212c11c838b94f6 0x2b8a2f7c3030946) (w 0x4c1bc88c70492 0x257c42e8ac50822 0x15c1ba85ef093a 0x239416783290b2e)) (q (w 0x1cc1ac82a9130a 0x165c36d87c90086 0xe9c1d2810080af 0x2841bc88c70e5e) (w 0x5c1acc0a70822 0x1ee436f83b10766 0xd6456243758a7a 0x1ed436e83b10766))) (q (q (w 0xb1424e849f06ea 0x15244d584a30566 0x16dc472817d0616 0x10c02b86d304aa) (w 0xd6624180730f92 0xd9c03489b50cb9 0x1d7c386837587b6 0x9c1bd83570e4a)) (q (w 0xe961fd8441087e 0xcec2a4c0790319 0xb244638aa507b6 0x2b1410285cb0822) (w 0x14242b083b30ada 0xdec1fd885d0a7a 0x231c1c383748a13 0xecc562841106f2)))))) (q (q (q (q (q (w 0x21dc28487250e1a 0x3041ab837b004e 0x199c35b8441087e 0x2394343867d0c12) (w 0x217424f859701c2 0x9e0be849d07f6 0x165c0708509087d 0xe74080435787f6)) (q (w 0x10408043758732 0xf6c03c822b1142 0xac436f804186ea 0x229a1ccc2b3058a) (w 0x10fc1ab85030d6e 0xb241bc83991196 0x29c20880a101c6 0xecc5628205015a))) (q (q (w 0x165c07088e50a7a 0x12741fd885d093e 0x10940ee43578da6 0x1814308868d0ff2) (w 0xd9c1d286590c9a 0x7763d9877d07f6 0xb1415880410db9 0xe1c0ee88cb0566)) (q (w 0x28407182c906f2 0x81405680a70822 0xee41ab83b3158a 0x9c26e84e107be) (w 0x150c26c86d30b6e 0x165c070845711ca 0x257c42e849f093a 0xd644c2805700e6)))) (q (q (q (w 0x9e02187c90552 0x51c084887714b1 0xabc51b82970162 0x16fc53981c5055a) (w 0xacc53d886712ca 0xc244b583490472 0x1b4c0be81cb0bde 0x17fc32584c911ca)) (q (w 0x9c25184dd0d0e 0x26142cb80e108ae 0x1cc02b83590552 0x9e2ca80430f92) (w 0x72a020c8c707a9 0x73a021c2550632 0x2b1202bc5970a46 0x72a071c1370272))) (q (q (w 0x8e412a86d3139a 0x4a455786ef12b2 0x4a6008800d00b6 0x72c2b7888d1385) (w 0x16dc12a817d0da6 0x38c0948ac5024a 0x9c03980570906 0x4a60348a0480af)) (q (w 0x3820e2c20704c9 0x1bbc25585970dfe 0x73c55785b70396 0x7760138ac5024e) (w 0x165c492840101c1 0x73c2db81cb0956 0x9c08181dd0246 0xacc15841dd8906))))) (q (q (q (q (w 0x9c07181dc84cb 0x275c11c895881c7 0x2abc0be81cb0dde 0x4402d86d3039e) (w 0x38c0138073027e 0x4fc08f8ac4827f 0x165c2e9413f804e 0x4fc533814100aa)) (q (w 0x4fe24180e3004e 0x16dc0be8a3b0395 0x4742cb80e1039e 0x38c013813f0906) (w 0x192c132834c823b 0x156c33782390456 0x4341bd8a2b087e 0x18244118a588283))) (q (q (w 0x5041ef84e10d0e 0x1bbc20086c900d2 0x2abc2db817d0da6 0x120c08180e1039e) (w 0x28c03980e3023a 0x1f24013813f0152 0x1542e9411d8b2e 0x211452c413f80ba)) (q (w 0x1a1c11c86090466 0x20d20a0c4dd12d6 0x15241ed41dd86ea 0x1b7a0eec2cb03ba) (w 0x35a115c53d0556 0x77411586dd12b6 0x27c05180e109b2 0x504251885d0026)))) (q (q (q (w 0x1cc36981250396 0x814164810302fa 0x2abc3778057130a 0x4bc52c87c901c6) (w 0x474013813f158a 0x160c27d85c6813f 0x27c1e888c70466 0x128c24c885d0026)) (q (w 0x49416481cb0282 0x2b141028015025e 0x1b4c3778985027e 0x40c0398aaf02fa) (w 0x47407187c9004e 0x1654241859700ae 0x11ca02bcacb004f 0x7244ba409f8762))) (q (q (w 0x8dc0f482a48147 0x21c27340d7846a 0x4760ff830081c7 0x287a0a0c05907b5) (w 0xf520eec00d0272 0x268a115c35f06c2 0x119c0674265825e 0x13f44cb42ab88c2)) (q (w 0x13f434442ad8d0a 0x11a415543578e5e 0x13fc2a942ab87de 0x248c24f435989fa) (w 0xd8404f43678766 0xdd620988ce813f 0x23621ccc409109d 0x1b1c383439d8206))))))) (q (q (q (q (q (q (w 0x10fe00283b4874b 0x2102230ca2102c5 0x27b2233c3190ade 0x16344c0448383fe) (w 0x1ef43c2837889cf 0x1426368874289fb 0x122a291ca730ab1 0x1fc4339848b8236)) (q (w 0x15861e486a28a93 0x24f211fc23f0d81 0x216c0aa4583908e 0x18461b7895c8bdf) (w 0x196618489551239 0xd3232dc81d0ed9 0x7ec079465d8d9a 0x25cc4d6466984da))) (q (q (w 0xbf433482fa8d0b 0x48c0ce89588cd3 0x67417c4127824e 0x25cc34288250246) (w 0x6760ff819c8d0b 0xd2411c83031479 0x6e41184689869a 0x564150823900d2)) (q (w 0x192c304862b069a 0xe141e289508463 0x1232351c3ef0ab2 0x8cc37746af8ce6) (w 0xd3c1d287008d73 0x18fc1ac809e869f 0x1bba04fc46907de 0x218422243a58496)))) (q (q (q (w 0xd401583a88d8f 0xea642888e48057 0x13a2019c0330399 0x42c4a446c98976) (w 0xb5451b46d18802 0xe8c11942db85b6 0x1fc436b43a3845e 0xb544c046d782aa)) (q (w 0xa9236cca61064a 0x299436c82d510e2 0x25da152ca61064a 0x53a16ac8230fd2) (w 0x26c32740a18142 0x244327441f883e 0x1ec4f24091884e 0x2b7403f819e884f))) (q (q (w 0x1b664fe83dc8c9f 0x2b6236dc53d0f51 0x123a37ec2610212 0xa2c2e5448f8802) (w 0x1c1e12486ee8dff 0x2a22372c1790dc9 0x80a38dc00f0012 0x83430583b5044a)) (q (w 0x7a455e876e844b 0x153c463857d0b66 0x29fa38fc20d0aa2 0x804102800500fe) (w 0x1cf40028a7e8e4f 0x152c52b472f8406 0x14644cd47338b66 0x14bc28b89528e7b))))) (q (q (q (q (w 0x1d0e11585590ab6 0x1cf628c873d0b65 0x23723bac2d70b65 0x28424e402b8056) (w 0xe6c39540a1824a 0x28b421f863e824b 0x10fe115872b08c6 0x776101805f03b9)) (q (w 0x6862b581a113f5 0x257a101c6cd0a11 0x9843124509899a 0x110443081548c4b) (w 0x262424f83fb0206 0x295451b46cd878a 0x1de628b855a8eef 0x16220eec1dd0401))) (q (q (w 0x1bfc2d942018a62 0x152e2a58aa50afe 0x2b122c4c9bd0b65 0x1e26009800f0012) (w 0xed23c6c8670b95 0x171c3cdc94f0786 0x145c2d3854d070a 0xaa22d3c58f0e86)) (q (w 0x1b4a3d6c3d3046e 0x1eb41ec47bd9126 0x29641a787bd00d2 0x1cac0d689c50472) (w 0x8942c882d70566 0x163c3a185530a5e 0x1eb62bf85a70b66 0xf6424a84610769)))) (q (q (q (w 0x21c03b825688c3 0xb5c2e587ad08c2 0x6b42bf85b30516 0x14c42c787430b22) (w 0x1de2d385530a5e 0xaa212bc0870551 0xed4002846193da 0x4c56247ad87b2)) (q (w 0x1bbc124807f0f83 0x14c41ac8035155e 0x14bc395858f0e86 0x14bc11285910f5a) (w 0x154c03b858f0e86 0x16fc39e40358b4e 0x1de1ac80130c2a 0x241bc857d0e79))) (q (q (w 0x1dc562835911ba 0x163c37483d90766 0x99203bc03504ae 0x1182132c37910ce) (w 0x16cc457820504ae 0x6a409782650a2e 0xd4374859106b2 0x95e03b857f0b1e)) (q (w 0x10ea132c07d13bd 0xf6c148803911e6 0x20c1bc88670f1a 0x15fc12b8a83126a) (w 0x163c374835900ee 0x90203bc03504ca 0xe8c1544257945e 0x8142d9854d08c3)))))) (q (q (q (q (q (w 0xd64004897f0516 0x14c42be873d0b96 0x6a4208843a8b4f 0x1cf42d387c10522) (w 0x219c1d9857d0b96 0x14c42c8838506f2 0xd642c786e904ae 0x170439e87c08877)) (q (w 0x6322d3c53106b2 0x4c12980650142 0xd641b385a7158a 0x14c42c786e91382) (w 0x1cf400787c08143 0x14c41ac80a10b7e 0x124424a80ae8143 0xf6403487bc84a7))) (q (q (w 0xecc250425384a6 0x94c0d484191246 0xb5c2e5834f01de 0xacc141828d0516) (w 0x8e4050857f0b66 0xdc428b802b0ab6 0x14c403b8a590876 0x163c01a86e904ae)) (q (w 0xae1ac858d0b22 0x54008800b1589 0x1eaa015c02b006b 0x152a03bc7a90a7a) (w 0x28629885c50a7e 0x2302129c33d021d 0xd2c11c8a7b0482 0xfa41f68a41067e)))) (q (q (q (w 0x164423042418606 0x90410782130aaa 0x137c343864b04a6 0x1dc050803507be) (w 0x295a050c02b07de 0xd41f681b30a62 0x15cc4634241821e 0x284120428387da)) (q (w 0x297c15440a18056 0x73c36880e08483 0x1a40ac85b70396 0x9044c0872f046a) (w 0x29641f682830f1a 0x7a40f1858d0356 0x14642d982df069e 0x6bc463857d0b1e))) (q (q (w 0x24ba120c591006a 0x1bbc32182350fce 0xa363698aaf0692 0xb7c1a782410606) (w 0x163c15981e903c6 0x2964463857d0b66 0x2840d785190b22 0x1182050c02b006a)) (q (w 0x1d72120c5510e4e 0xcec0c6433d8dae 0xcf219fc3f307de 0x40c457833d8de2) (w 0x137c343860912e2 0x163c1a7436787be 0x10ec1b380768877 0x1e3439982d7059a))))) (q (q (q (q (w 0x15fc52c833f0506 0xfbc1f680a1036a 0x184a050c02b006a 0x78c14642838a02) (w 0xacc18182e103d2 0xd2436941e98516 0xcb419e87e70c86 0x7a416f82530902)) (q (w 0x7a614582b30606 0x128c24085310b8d 0xb7c21d425384a6 0x296414581e904a6) (w 0xb7c1a7828c83d3 0x2abc3778a3703c6 0x153c52c858f0566 0xfa40f4825711c6))) (q (q (w 0x1624145830307de 0x128c01a82830b96 0x284251885d0b22 0xc0c30640a18056) (w 0x1e9c4388a7b0946 0x16ca0f4c76710ba 0x902129c51914b6 0xa2c19485b30b1e)) (q (w 0xfbc2c881e90f12 0x17142e1825307be 0x84c43682a88483 0x2882120c241041e) (w 0x1409f892d01fe 0x21b42a78a5681ff 0x7a415483ed142a 0x94e12083df07de)))) (q (q (q (w 0x3fc0f189c50db1 0x219c38f8733046a 0x21c50a858f0506 0x1cba07fc3ed0b22) (w 0x2ab4141898d0b1e 0x90412980ff0dde 0x3fe1ef83ef03d2 0x172c1418a150e6d)) (q (w 0x14c42a787768483 0x162414585ab0b8e 0xaa450a80870506 0xfbc0f480ff0482) (w 0x3fe01580a107be 0x261a0f4c245147d 0xfcc2ac42418216 0xc841218a3c84a7))) (q (q (w 0xcc117425783f6 0x76c34540338466 0xa0e23685b283b7 0xa2e2aa880f0795) (w 0x21c50484f30469 0xf342a68282851b 0xa0e4bf857f14c6 0x156a166c0850e8d)) (q (w 0x2b0c14542df918e 0xb4e16988788517 0xb861958327146d 0x432092c36f0249) (w 0x1e6c1c2432b888e 0x114c22a8656867b 0x190c34e891a867f 0xd9e0d581cc869f)))))))) (q (q (q (q (q (q (q (w 0x23a221dc53d0e9d 0x7fc31744619202 0x138443489a68903 0xd9c45c450188b2) (w 0x9243a34367840a 0x1e8c573848c8a33 0x21f429fc4a3097a 0x1644039454b8c06)) (q (w 0x15ce3f5834880e7 0x159c17d84f10939 0x14d2278c58d0ad2 0xba22b3c2170b8a) (w 0x148631b886b0a42 0x16260d585310fe5 0x110c2d3c6611541 0x105427881a08b57))) (q (q (w 0x25da2e0c015026e 0x5522e1caa110ae 0xb9c1a4460d8d8e 0xb9e0e981d9053a) (w 0x2b92309c2370ddd 0x1b1c4ca40a98152 0x1f8444b461581a2 0x1a2e12280f28cc3)) (q (w 0x19a363c2490f91 0x14e43da4067878e 0x1b4622b896c878f 0x1b5e0f188af0edd) (w 0xd52378c0c70885 0x8cc54881fb05b6 0x4fe002813e8e3f 0x1f941ec84fb14ad)))) (q (q (q (w 0x22fc1e28a108e5f 0xa2417d872f092a 0x95c5288235146a 0xd841ee4289864a) (w 0xf041ed472f86be 0x157c2dd43c187ba 0x21f443582eb0916 0x208c08d86030c6e)) (q (w 0x6c4524448b8952 0xfd647683f48b77 0x1852262c4c512bd 0x15f43c6461587f6) (w 0x20c0b1473386e2 0xdc42048a068e6f 0x20407381628e7b 0x13fc3b94081826a))) (q (q (w 0x13fe1fd88d082c7 0x109a07fc03f01fd 0xe8409241fd83fa 0xe861bb8732824b) (w 0x1982213c59109cd 0xddc39e44e794f6 0xfde1ac83f686ef 0xe12330c35911fd)) (q (w 0x1cce4a783858456 0x180239ec87114ad 0x6dc38d460186be 0x6560ca81f8836f) (w 0x17020edc4f503b5 0x163c19541f98b26 0xd6e1ad841e8657 0xe8220fc3cd0d99))))) (q (q (q (q (w 0x166c013436d86da 0xae01f802a804f 0x13a0fcc27103f1 0xb5c141404f86d6) (w 0x85e10b88aa8507 0x293216bc4f10ad5 0xf141da43a181b6 0x13d643686ee89e3)) (q (w 0x6860d083650ad5 0x1bca1b2c8cb0881 0xc9417d88eb06ba 0x1b3622b86a08b83) (w 0xdf208ec1390239 0x274222437d8a0e 0x108c133800106fa 0x175c32686990c3e))) (q (q (w 0x9e418b81a30bba 0x250c1a4834d03a6 0x1f9c2ef86430e32 0x27615d80d10c0a) (w 0x1fca13cc21d0e31 0xccc4dd43178422 0xc94438818a8667 0x63e080818e8317)) (q (w 0x1f6a1a4c32f0d09 0xdf63a8876d0576 0x1d8a211c2bb12ed 0x193644686eb0632) (w 0x1a2a34cc57913e1 0x193c11b468b8492 0x127c51184a08c9f 0xc6e13e831a8e37)))) (q (q (q (w 0x1c32305c3ef0c15 0x184a3a1c74d01a2 0x26fa3a3c1b9037e 0x65a219c4330fc2) (w 0x81c0ca41978492 0x13617582e9009a 0xdfc463814111f1 0xde429785cc8283)) (q (w 0x27c364420789a6 0x1d9e2c780e08d93 0x10044d480f90889 0x8fe29c823e81f3) (w 0x132c3b283c709f9 0x1aba1e3c885099a 0x1e4c36e88a50216 0x13f6386879f0dea))) (q (q (w 0x1b8429f86731149 0x1c4437c87970f46 0xdfc0b984fd0a72 0x29a40c083db0756) (w 0x12f426784a300f2 0x5ce1e383eb0e82 0x8e4125865d0da5 0x1d94015839b1576)) (q (w 0xd7c1f7835909c6 0x16dc07c834c8057 0xac03985950da6 0x217c33c864b06f6) (w 0x73c55d82390cea 0xd7c1ac87650736 0x1b72015c4bd07de 0x20440be40f981a6)))))) (q (q (q (q (q (w 0x12340c3811110ee 0x1bbc01585d50496 0x2abc0e781cb092a 0xe6c4b18abb0b8a) (w 0xfbc1ac87650702 0x12f426584cf0946 0x1f2407b83ab06be 0xc2417e817c8057)) (q (w 0x123433c864b0696 0x72c24a86d30216 0x296411c8225039e 0xe6c4b18abb0b8a) (w 0xd640c1816f0eca 0xac07c87c907de 0x12f426684cf0946 0x382015c3ab06be))) (q (q (w 0xfbc1ac876506fe 0x1f24015818186be 0xdf434d809c8057 0x116c07c81831042) (w 0x16543ed875110c6 0x217c32187d90b1a 0x18143f384010ff2 0x1c445738a050d62)) (q (w 0x1eec39687a30f2e 0x133c25185b50df2 0xdfc1c3837b097a 0xac3f2808700d2) (w 0x224a04ec3c70e82 0x60c410823f0576 0x1d343a188630cbe 0x222c2c685950f9a)))) (q (q (q (w 0x1e4c386810b0d62 0x27429c879f0dea 0x1f941bf8069010e 0x128c3a083c702e6) (w 0xac1bd84bd099e 0x1f9c45a817c813b 0x2b143698a051406 0x23dc03f824b14b2)) (q (w 0x2abc0e781cb0dde 0x2aec2e28239044a 0x1a43b28a2b12c6 0x6041ec8359087a) (w 0x133426783ef126e 0x274015835f097a 0x1bd44b0870c8057 0xfbc395409d8f3e))) (q (q (w 0x5ce01584bd099a 0x1e8c388854b1409 0x128c04e85390df2 0x1d044fc84bd099e) (w 0xf6c03483d50756 0x5cc01583c707d6 0x27600286d88057 0x1dac3a788b30fa9)) (q (w 0xbf405482f882e7 0x6cc1ac82588153 0x1a543754181835e 0x5c60b8875d0216) (w 0xd3a0d7c94902a9 0x235446c423f88b6 0x177c30186371542 0x14c43e443598c0a))))) (q (q (q (q (w 0xe06015832d0b9a 0x1de21c3c28f0dfd 0x2ac21e3c379118e 0x2b6438443eb89a2) (w 0xec04e44958e92 0x276043823713da 0x1bba265c38f0121 0x248c49644cf8452)) (q (w 0x138e04286ee89a3 0x1b4a27ec31f13fd 0x242c07c453f80e6 0xd3452c86430fce) (w 0x35c45782cb0206 0xb2e11a82390566 0x1b743e687f50f51 0x1b7c3fa87aa8a97))) (q (q (w 0x1b8c2a5853d0faa 0x37c54383df07de 0x6b413482590562 0x8e456e81fb00e6) (w 0x7242c88085046a 0x96436381b684b3 0x21411a8add03f6 0x72404082cb0392)) (q (w 0x14f43dc4081810a 0x20407042b18f6a 0x20629f82a90562 0xaa2165c3f30f91) (w 0x1f241ed803b13e6 0x20604082cb00ea 0x5e636e81790de9 0x1b622a5c3b507b9)))) (q (q (q (w 0x26843d445c58072 0x24d22eac7930f9a 0x964168465d855a 0x199c1a689a90566) (w 0xdec343867d0c96 0x1b641f781cf0b6e 0x21411a82390492 0x72456e81fb0f92)) (q (w 0xaa4002853f0b2a 0x2bb457042598102 0x175429e87d50f56 0x19741ef83ef04b2) (w 0xaa43e4808511ba 0x43a12cc0e10102 0x2c27d873d0652 0x6040278224821f))) (q (q (w 0x23740398259021e 0x8d41248add03f6 0xaa404280810392 0x1f22040c5910f92) (w 0x1d415481c913e6 0x1fa43f840758102 0xc445b408192ee 0x1c3410d879e821f)) (q (w 0x231c08641818a82 0x28e00280a28393 0x86e002807f0905 0x8961e483cd0aad) (w 0x7320d6c1ad11f9 0x79601681e5004e 0x265212cc4570a89 0x1824315834d04f2))))))) (q (q (q (q (q (q (w 0x4a13cc6a70c96 0x1ea2168c331066a 0xd4c548433195fe 0xa2e125828a866b) (w 0xd4e0d581fb0065 0x28da1e6c0730796 0xb4e53d833505a6 0x7ec19080a913c9)) (q (w 0x2a6243817702da 0xf7c28f84df0f55 0x14ac0858559091a 0x21ac33e85bd0396) (w 0x161c30187e710fa 0x72a190c4870b6a 0xc0c52c8321140a 0x7b40f5887900d2))) (q (q (w 0x5b40bb80a905a6 0x22a054c5b5079a 0x7b403980a90f3a 0x16d41e6832310f2) (w 0xa32054c0a90312 0x121c1e680a90df6 0x7ec16d40a98b6a 0x286c19a803310f2)) (q (w 0x16d453d80730152 0x29ec16d808a8153 0xa362da83cd03da 0x1cc14681fb0745) (w 0x7aa146c5b5079a 0xa3443c833500f2 0x29ec2da83cd0152 0xa3618b83a28153)))) (q (q (q (w 0x5640aa806d0579 0x261c15f8926862f 0x14c42e643218186 0x27cc50b4323865a) (w 0x92c0544335846a 0xf3615f82a08153 0x173a22dc45b0de1 0x1cf42ac448389a6)) (q (w 0x297229fc9650a3f 0x1b620f3c1ab03ce 0xf6a2abc3dd00be 0x161e2ad823514e2) (w 0x138201dc03b0db1 0x217c33e84431152 0xe8a32ec6050fce 0x14bc330454d8a9a))) (q (q (w 0x22c4246465f86de 0xc2c25687310222 0x2bac53783ca891b 0x16da339c0730496) (w 0xdc40a045938b26 0x129425387908283 0x1a562c685b68ceb 0x15dc17181ed05bd)) (q (w 0xb6c03985c1051e 0xbd41aa887104ae 0xa3e3e48325147a 0xa3c4378acd1049) (w 0xc9451e81ff045a 0x62c2bc85c0851f 0x21c436b81e305ea 0xa3c11a42df864a))))) (q (q (q (q (w 0xd5412b8a3d05be 0x16d412b858b064a 0x168a147c32506aa 0x17bc30285070ff2) (w 0x15b4382815310c6 0x1704034815d0efe 0xacc16f82f5046a 0x2c00886cb0f16)) (q (w 0x1b5406380150b1a 0xc941aa85b50b16 0x1cc147874501c2 0x13f407941538206) (w 0x19020aec2f9148e 0x21bc034825b1372 0x57416f8153046a 0x21c42da858b0daa))) (q (q (w 0x5419283550566 0x54e14780730e8a 0x40c12d8ad90e09 0x1e7433482f902da) (w 0x1d1415981ab03f6 0xa3c2c6815300e6 0xc9443880e106aa 0x62c2bc8a5082a7)) (q (w 0x54c12582470486 0xc945284153864a 0x1cbc144415d8496 0x8a4113832510e2) (w 0x91c0c5815d08f2 0xa942cc415d8496 0x5760a9807302ba 0x54c0ae81fb0b75)))) (q (q (q (w 0x2bc43a0415380e6 0x15d4537415d82a6 0xc94039882f041a 0x89e0a98740841b) (w 0x89c01f879d131d 0x1c4a0c1c0730306 0x1254366875315b2 0x182435e81568453)) (q (w 0xc8c35d86a715b2 0x115c25188030b42 0x1ce2114c4950452 0x84445f84a30d9a) (w 0x384114825b05f2 0x5b40c18153064a 0x1cc16e82b302fe 0x1afc4e787088453))) (q (q (w 0x22fc25186cd0e92 0x25a4437821104b6 0x60c07082290206 0x5fc0b681530dde) (w 0x1d020c1c0730566 0xc940c1856d131a 0x1c0c38c418382a6 0x1bc0ac86050bbe)) (q (w 0x1d4c38986c501a2 0x38415982dd0306 0x5b40a980730dde 0x15a42e4418382fe) (w 0x1f1410aca61042a 0x60e0ae83250306 0x60c106821505f1 0xb8a106c32502ba)))))) (q (q (q (q (q (w 0x8340d581b10b1a 0x576039815d0306 0x60e0a9803f0e81 0x83603981530e69) (w 0xafc4dc825b0d51 0x1f3436086dd00de 0x574192820d0a82 0x2be40a986ef0306)) (q (w 0x6140a981750dde 0x15e413685c080df 0x54c44386ee830b 0x83406389d2841b) (w 0x1cc0a980e10dde 0x54c0378738841b 0x62c0c28598842b 0xacc530822984a2))) (q (q (w 0x136a121c15d00e6 0x15a41ef88eb0946 0xd540f686a90ab6 0x16640c2818b04a2) (w 0x5740a9832500e6 0xa843148683030b 0x89c37781bf0486 0x54c03781830f1e)) (q (w 0x17020c5c215041a 0xa7c31e825b0ada 0x1a042cc862b0ff2 0xafc03981850d0e) (w 0x1e3c113818b0f9a 0x854106806f0306 0x274c0a986ef110e 0x1be03981530dde)))) (q (q (q (w 0x2984039803f0451 0x1d04037815d0cf6 0x30c07c406f82a6 0x133429785ce82a7) (w 0xdbc297851e82bb 0x61625e849c8307 0x241a0c5c3ef07b1 0x5520dfc35f06c2)) (q (w 0xe6c0e4420d86b2 0x1c020e4c51d06e2 0x97c175421582ea 0x267c2db4227861a) (w 0x46c18582ea8453 0x98415a804c8487 0x16542db404d83b2 0x94613685b683b3))) (q (q (w 0x16da12fc57b0b6d 0x20942db426d8ad6 0x9d62ae82748513 0x16da147c40b0b6d) (w 0x157420c42a5881e 0xbae2ae841a85bf 0x1662186c4150b6d 0x9c42db43238aba)) (q (w 0xd662ae88da84e3 0x16da1afc9450b6d 0x28942db436192f2 0x103e37985b68817) (w 0x161220ac4ef0b6d 0x293c2db44198aba 0xa4e2ae82928837 0x131224ac55d0f0d))))) (q (q (q (q (w 0x1a142db44c58aba 0x136e33485b6899b 0x772277c55d0a11 0x6842db41dd8aba) (w 0x7e60fc85b68343 0x16da27ec55d12dd 0x157438d42d785ae 0xd261a485b68a0f)) (q (w 0x16da199c3330b6d 0xfac2db45098d32 0x141c18a0887d7 0x21b2074c0e9026a) (w 0x6ac451451f8496 0x3a409880e28abb 0x3a40714569825a 0x3942b4887681d3))) (q (q (w 0xaec23340e581d2 0x21d403d848081d3 0x1ee2b480e50d9e 0x12b4188852505d9) (w 0x47c43940e58222 0x8e42f18686823f 0x23d2188c84b09ba 0x6d42e685cb0a5e)) (q (w 0x2ee05d814e836b 0x94c53883d71155 0x1e411a83f30e2e 0x1b3415d8ada84a7) (w 0x17242b68ac90e72 0x14c412782450426 0x3844b284bd0946 0x164c0d988670a62)))) (q (q (q (w 0x84c2c443d7806a 0xf5c240c5cd08cf 0x3fa1ebc6950a62 0x219c28b85530fc2) (w 0x149629881b3006a 0x15a62aa85b101fd 0x14942e688e30426 0x119c20c45258a62)) (q (w 0x134a1ebc3d70a4a 0x6cc1008035145e 0x261415440358a62 0x9143774035806a) (w 0x156427284d48403 0x172421a853f06d6 0xcdc12785310b9a 0x1bba127c03507ae))) (q (q (w 0x1dfc1968aaf03d2 0xd4c0be43378ebe 0xcdc2a086ef048a 0x264c07f43378532) (w 0x240c1b5c5690ab2 0x15043c186ef048a 0x106629881b30a7a 0xaec11c836b0f99)) (q (w 0x18d4321869b0696 0x1da43bf830911b2 0x6cc20c8a810dea 0xf5c12780350a62) (w 0x251c2cf41b3866e 0x1a542c4424f8576 0xf2433043378366 0x13540d986110836)))))))))) (q (q (q (q (q (w 0x17341eb85c9086a 0xd429883370426 0x1a5429884810056 0x9414e40358366) (w 0x231c4414025853e 0x1b7407f847708da 0x1ed415d82b90f9a 0xfa42ac41b38efe)) (q (w 0x16443e642138a5e 0x6ce0d9874d058a 0x1e7c32588bd0f19 0x1ed427085010d0e) (w 0x16b42ad42c58efe 0x1d3406382c507be 0x1ea40d986950b22 0x11cc36e87930afa))) (q (q (w 0x22842368463078e 0x11443bf87b50426 0x31c34841b381fe 0x84c55086948427) (w 0x1d32109c75f0b36 0x25fc10982c58b22 0x188c34184dd0946 0x11441a686430c92)) (q (w 0x924373823901fe 0xfc3b481b3048a 0xb12109c7c715ae 0x1f2401f87690572) (w 0xcec540848e858b 0x1e4c34a83ab0ebe 0x26444bf815d0f3e 0xac239809f08d2)))) (q (q (q (w 0x84c32187a90ce2 0x1dfc3da82c5069a 0x1b9c2bf823901fe 0x1da40d982450492) (w 0x1f1c56b87c9007e 0x1bd419d848282bb 0x1ba43af879f13ae 0xa0c46387a90a5e)) (q (w 0x11f423f846d08e2 0x15fc0ae86dd08ee 0x8e412482450dce 0x3fc3b484510366) (w 0x1f243bf87b5007e 0x244a0aec7c715ae 0x1bb43b841b38606 0x12b443f42138c9a))) (q (q (w 0x9e613c85a08507 0x962162c0a3004d 0x28c15442598576 0x3b403ac075066f) (w 0x2b12076c44b014e 0x37e05380ed01be 0x112c076c2eb03b1 0x1043a042eb814e)) (q (w 0xecc4f48363054a 0xcee15880df05d6 0x1a439c84571255 0x1d041ee87d511d2) (w 0x10ac216859115ae 0xfec060833b05be 0x3841d989e914b2 0x112c05380df05d6))))) (w 0x1bf 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(18,767611684168065468537604784168),(19,100614307520609),(21,16980386013),(25,819751900950118568),(26,139104395567159),(29,981876537518276743),(31,139104932995265),(32,8892357580804834508994),(33,138548934615101),(34,2535548817783202240660741470543901),(38,427413762655321143917864083924467887513646),(39,9335169526511074648264),(40,11584893080700599877643),(43,136351723864161),(51,111611974221965),(55,139102583791803),(56,163421989087055435124835434502),(57,1581239),(58,14362796167),(59,1835104),(61,118210050777247),(64,37782289463144991978414102),(69,9298276038360165613736),(71,1085473625216540847),(72,16617236399593237087901235419493253126),(74,2271877479334687806636249575604240),(75,846853145309220565352855535686),(76,282270278373146871828672757766),(78,981884786070339743),(79,1121528813467689177),(80,9335174030109896605854),(81,102266863739015),(82,103366643605651),(84,72846045642423973819949147),(93,66497856869814173953056908),(101,1441218405574451217),(103,626472622171576106913025818818),(105,10201391128),(107,68915671633582329186009230),(108,7932973744041330139274),(111,950368385308541079),(112,1753174),(113,788217355763269766),(114,940939013525403961419945697309),(116,37783396492987538466070557),(118,981902380672409746),(119,963870386419859607),(121,1026919683100868776),(124,1245208),(127,139104932995288),(134,1117025213370466502),(135,13959880839),(138,122407096840658888262115334),(142,986391134678147211),(143,788217356501565579),(146,15638151369),(147,58639802126322834567553158),(148,1288108114616508445),(159,14362566795),(160,8892357582454034808971),(164,9298167937122211668057),(169,83566574952471),(174,16980582502),(177,130304208887976),(184,8043618172539943247899),(185,11807033205447031865392),(188,123701903458328),(190,1523770),(192,8043492053602328338479),(193,9335137981520191914160),(194,1139534415481421978),(197,132506252296334),(199,4543794599350173914215480640536712),(202,262473513392659557448776220682),(203,1121528812326477993),(204,262474119626695491017844785186),(205,8117553796210526142598),(206,7158178969948368552070),(207,873796743799586950),(208,9150684056530854494322),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(214,1080969475833340048),(215,3394610782210705539094),(217,986391134678016061),(218,76473450412170705508991157),(219,8412526041763293757582),(221,11437526291494759424041),(223,16175079619),(225,10847144907794660253702),(226,2312442299146564760276648040136722),(228,74962293196214608969875624),(229,1277980),(230,100066833784966),(231,1785946),(236,1499250),(237,277330306866150144393750085666),(238,8080637770274096636019),(240,100067437764742),(242,91818415824993),(243,1049440979571302569),(244,8892204445222357557421),(245,128104850071694),(248,96768767647783),(252,1117013116661686386),(254,1085463729074856075),(256,132503030833198),(257,1116998272919207993),(258,102266125508746),(259,626470506071704371203474423965),(262,477898052143236709364611104790),(265,9298023806543120015419),(266,1013416031244697630),(267,138554371571901),(269,102816552444043),(270,3288653839),(272,206716307021912),(274,1085495068377850032),(275,11585073224685896048666),(276,842266599142613106),(277,1704131),(280,1072108970797933207916078424086),(287,124528251687765581784162329),(288,10551947467966604615705),(289,94905288935630121780789279),(295,4464634540573453680695),(296,102816485367922),(297,76171218786117066960502929),(298,2064508),(299,873804443132747949),(300,4464621025927757307959),(303,134704470073458),(306,120410483187851),(307,11289920815357093109778),(310,1099002567986659442),(312,102816350888050),(313,837769598330101906),(314,819754100241612915),(316,299616551602849656650003308575),(320,14020088496554242416693),(321,104576695600647841765367834),(322,936848789326848142),(324,7158178972145177116786),(325,76171219011306945141760175),(326,614091105863182888007342858408),(327,118211795902578),(329,75264192573692292235722867),(338,120410819158130),(339,869295894897729693),(340,174),(341,76473450448213247967027394),(342,9298276038362313351368),(344,229),(350,117570471193471488694116358),(354,837770147749896289),(356,1085468127255675049),(357,1712273),(358,96768768680071),(359,58639839069354977142194310),(360,8412584596254762442899),(361,596745436506224711679658492057),(362,37782289463144991978414094),(363,68312389427989571186147442),(365,75264044855604722401665196),(367,963886882650996851),(368,68915745429563624255717533),(371,792375319292005981896594251817),(379,9150666047630171045977),(390,120410684416114),(392,3549773284930045095105665733976090),(395,963203791195364248658964037649),(397,1000293334364073784938147889181),(398,2515266397298923014271456770277404),(400,4464359791307088150553),(401,136353804632179),(405,1085487371528102096),(408,1008889886260535383),(409,1139531664957284466),(410,72846045561347634380341390),(411,12483747975),(414,8154442782960093036738),(415,123314123386405015691821122),(416,76171218835662161023672476),(420,76471716269595242729095282),(423,124528251687765581851271193),(424,1499222),(425,842273197689004205),(427,9298276038362313359560),(428,1103499570611110003),(429,2028471242300489109506482273075206),(430,227),(431,1139540462795399282),(432,990912325082046578),(434,5131994359914411246737367526473750),(435,56221766015147039465226374),(436,14794739153262386675778),(438,1139547609620979900),(442,990912328974688403),(443,9335038907827223019674),(446,9150666030035837517881),(448,139103321940141),(450,117661704470728),(451,139102986379445),(453,76473450416684750496833712),(458,127243279833567804797796360),(459,8412701696993644462222),(460,68917073739273562312286402),(462,11585253399457786454071),(463,14631510217),(464,788217356300263559),(465,1049438780548047018),(466,132504104607790),(468,986395533261389980),(471,963884682889781387),(474,119860459298954),(478,8412728728488490205378),(480,13758939278),(483,75264524628591471094153392),(485,1135039612819210412),(486,11437526291493953937430),(499,123709756719309),(501,1139527816330846322),(506,596756016009261034817843495081),(507,1135039612819579088),(514,12470404365078758055954),(515,12470512453668838203410),(517,626466576730713201534865457266),(519,9003029042994028437618),(522,1098981675721973874),(523,981902380739747986),(527,71636935409357371346247702),(529,11806479223652350386231),(531,1121499673859096746),(537,72846340947973834647601346),(541,12214657078),(543,9187505489283728933068),(550,896316391606640786),(557,12618117929805699014681),(560,72846193360509896199078082),(566,9187505488733100589209),(569,9187505493132019597506),(570,8412728726838417309849),(572,134702725243050),(573,132505110650929),(578,819754099772031030),(581,309519770017737200168606097422),(582,596749967690269139898234003485),(586,5132063720829219372387287820574835),(588,120960977551507),(599,123315045737123898500644930),(605,8412728729038447247554),(609,8412710713539151020189),(610,9335169526510470668403),(613,136128400686889749762659555718424179056646),(614,58639839069350577887559794),(615,97318255845422),(616,114359880827019),(617,9335079443521531822237),(621,68915708536074926610923634),(625,9597673518),(627,1085489020795371696),(629,6862981525173181931655),(630,1621353595046060072),(631,9335169526510873321587),(632,130306759286922),(633,136355079839911),(634,96768433053742),(637,15906513073),(638,6899902032168378056819),(639,15237960912789815353375),(643,8080637785666051260531),(644,1139531664151781490),(647,13872496542763753201752),(650,13282160193960348811304),(652,1085463728806281351),(654,136355079848104),(655,1085473624813813919),(656,126035128903319903525101618),(657,8892267494516890919078),(665,131957301805228),(666,138554371711148),(669,111611974123661),(674,4464621025927824416824),(675,1139531116342124698),(676,3394610782212584628246),(677,981896882241519754),(678,8892398124745010569386),(683,119860056383630),(686,1135039609665093801),(688,132505983885488),(691,15906611389),(696,13872496542212319518776),(697,2398346976348290105366),(705,29319845736435871566487583),(707,8892267492317867663502),(713,1761394),(723,12654984380961251581974),(725,284752808613717738307371589654),(737,37783174906860530037088278),(738,981867741425254535),(744,14351864145614343323654),(745,117661301325958),(746,12987624843758776664144),(747,14315123789751604543522),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(751,3449143),(752,3514655),(754,1860050425496748082),(755,4612208486566060294173),(758,3350805),(761,3449113),(762,3514649),(763,3547417),(764,3416349),(766,3514653),(767,3547421),(768,76472970792329436978536602),(771,2434136759790973803798492227059736),(772,3547423),(773,132506252042379),(774,3210102802479893921814),(775,842268248410013742),(777,93469629595694),(778,7784917850759610228750),(779,3186983),(781,1139544862318362829),(782,13023964332520536506428),(783,3186995),(784,7158129427602614665262),(785,3383607),(786,34758831188952601950732314),(787,2066283061724846407694),(789,3547447),(791,819751350858604686),(793,3350841),(794,3383611),(795,3416379),(798,13872496542762679066649),(799,119311374614730),(805,3547457),(806,1135009371148263485),(807,7158142941151282643090),(808,14942313105852063088706),(809,80273610948710),(810,7158178974346951868550),(811,15052993570294320398402),(812,2398342472748662759446),(813,8855301932278463569979),(814,10589070662788589477910),(815,1139547061341520077),(817,3187027),(819,3383639),(821,34760196396652087829258262),(822,3514711),(824,3383643),(825,76171477306277264442646680),(826,117269494288334069109948482),(827,3514715),(829,9334921798841869369497),(833,3514721),(836,96721223748140282277273656),(837,8892357563211104788655),(839,1026942225639555214),(840,8053899350),(841,3416435),(842,2039922),(843,2515308503280075497729613917339700),(845,1441187618846343197),(848,4464634536726975152184),(849,72846082648516957008576688),(852,846779546229653676),(853,238048629981232),(859,3383667),(860,96768432914478),(868,616566985757479886245737332930),(870,4464634536726975143992),(872,12987070844371909402653),(873,1572928),(876,119860056146058),(877,15033262176),(882,1135030811692597272),(884,120410886242509),(887,1425454),(894,34759827313132582266462237),(899,132503030800430),(901,8892141388779454971934),(906,98967724851368),(908,11437373169657520111647),(910,10551947485560401289245),(911,616563055457122893113695993998),(912,93469830922286),(913,1008886590141939808),(915,117660227829931),(917,119860727742662),(921,117661704454283),(923,87421510402183),(924,15033811040),(925,1558357077675171922),(926,9335115465721481019580),(927,102816485187731),(929,819742000445841431),(931,765690008891220007),(933,96768768532615),(940,8412728729038447321282),(941,122408351372412926619615298),(946,9335079445721964413122),(947,2039894),(951,1026919682631098536),(954,9187577554574280925337),(957,72846488431799447537066040),(968,14315123807345938333762),(972,1008889886528970839),(983,1139516820946280621),(994,869297544769192109),(996,240),(1009,13557153873),(1011,3383583),(1012,2629919),(1014,1117015863091576921),(1015,157784281153584),(1016,1288079525166702614),(1019,157784281120816),(1020,3449209),(1021,3088705),(1022,16107962464),(1023,8412692696941886718105),(1024,188568324718606),(1025,4464634536726706651192),(1026,16107421726),(1027,29319808829440772280672285),(1028,4464580488031405129753),(1029,3579064711049407315990),(1030,2892091),(1032,58639839069350577686372486),(1034,16643981425),(1035,16644964472),(1036,16107913306),(1037,10551947485560669921311),(1039,1585329197751664657),(1041,1288079525166702606),(1044,11437526296992653131814),(1045,981886983818403975),(1046,1288059732078305294),(1048,2629947),(1049,1445688469694595114),(1050,117661167575174),(1051,139102919434394),(1052,14020088512500852293692),(1053,3579078221848289452046),(1054,36573585126071831024336951),(1055,29319845686888028321480733),(1056,4612208486566060326968),(1057,53499579748964551306518557),(1060,2580767),(1062,8264857497636577525856),(1063,1026944424327389378),(1065,14765744323),(1066,4464634531777360658488),(1068,1396214294534086678),(1071,3449175),(1073,3247018808627060531226),(1074,2547999),(1077,3416445),(1078,96768768688287),(1081,788217356300238987),(1083,96217939001494),(1084,1085473625686343855),(1085,981871590655615111),(1088,1135030815182258288),(1090,1966275),(1092,68916852360296740290715791),(1095,837755299443515453),(1096,1134992875118403645),(1097,2398328957551734079502),(1100,1966186),(1102,837756402579324955),(1104,132505715417264),(1109,138554371571884),(1110,7651246166),(1111,102816753819802),(1116,837765749099577482),(1117,9298167940976408625341),(1121,113643491624268673533354039),(1122,990912328639144095),(1123,1085492868750647490),(1124,96216797241383),(1126,76472970792326687528386754),(1127,990912328639144083),(1129,96218677321870),(1131,837765749099683982),(1132,11585073225236054728730),(1134,132504641192071),(1135,14352026281799475060742),(1136,132506722107441),(1137,139104597278893),(1139,1693488162481840216),(1140,132506252443864),(1141,1139544860908855483),(1143,34759975017706603835285526),(1144,91819892490375),(1147,114362766712991),(1148,132505581207753),(1149,120410617782426),(1154,111063963394207),(1156,3579078226246335963158),(1157,1288077324264357913),(1158,113647919311233919278841905),(1159,37781330205426611837419534),(1160,4612122915974116999197),(1162,1085497268139204777),(1163,3579064714901121007638),(1164,3579064714900986707990),(1166,1288061931101593622),(1168,12765709902292852490266),(1170,3579082731499056414746),(1172,2066283061724846440470),(1173,3247018815222519611406),(1176,68009973379528992255787142),(1177,15101206702),(1180,1288077325875011610),(1181,130307229155533),(1182,12765561280205473407007),(1184,986403780672577675),(1185,11437373169657520209951),(1189,869297544366366874),(1190,193528073035864),(1195,1139544860908806301),(1197,86749319824808420141703193),(1201,132506990485703),(1203,14905428604010761609222),(1204,1139516821147566234),(1206,1585335794821431325),(1208,3579082725447916797974),(1210,837765749099544711),(1211,1441220604597854264),(1213,1441220604597854256),(1214,1139544860908806325),(1217,132506721845329),(1218,1139547061341249709),(1221,8412701700842472407194),(1223,1085473625619234989),(1224,123709622501578),(1226,1288077325875011598),(1227,1135039612819472587),(1228,76171514199763214113800386),(1230,13288718411),(1234,114362699333767),(1235,12618090910408166268950),(1237,37783396492985339442855992),(1240,34760011924705551143452694),(1243,1049453075944235176),(1244,2066283061724846432270),(1248,1139543211977171160),(1250,109413622153383),(1251,12765583798204147130397),(1252,16107618358),(1254,4612122915974116933661),(1260,102816485294234),(1261,1490998),(1262,6826115059173484126347),(1264,1121528814205870288),(1267,986375739837407374),(1269,981904030141407378),(1270,819751350858530950),(1271,1585335794821455960),(1274,37783396492985339442847800),(1275,120411087610010),(1276,114362498277535),(1280,128105319817350),(1281,103366643761299),(1282,1288079523287638030),(1284,981893582163271818),(1285,873796744135131270),(1286,117570471175457090184601610),(1287,6863008546769805099142),(1289,7158124910807975280774),(1290,13087662239),(1292,114361424535691),(1293,1135044011469701289),(1294,11437499272096421175334),(1296,963870386017198219),(1299,138554639982734),(1300,8892294524910680924294),(1301,128107467563142),(1302,119311374540934),(1303,136905372827849),(1304,12617969311018801094687),(1305,3209985700644520189966),(1307,8412526042313250930856),(1310,7158183480145401471146),(1312,864790096045736000),(1313,72844938756707060769087634),(1314,986399381686542483),(1317,995415378779332754),(1321,1139513522210095274),(1324,1294366),(1326,837766299459616934),(1328,1139516821147680944),(1333,119860257472650),(1334,120406858768467),(1336,128106460790951),(1337,1067455378080784550),(1342,8043744295868559343750),(1344,981870487519322139),(1346,58639654547857848767987850),(1347,114360954577031),(1351,9150634513634136809631),(1352,68915893012529460567990440),(1353,8412557571359201657000),(1354,123615100178952994481725446),(1355,990912328102273181),(1357,11437733493362508881970),(1358,37783396492990289057349692),(1359,66195846802871445708161179),(1360,11437499272096421175318),(1361,1139513522210095258),(1362,98967590600810),(1363,846779546028318867),(1364,36573585121568230725640221),(1367,47),(1369,13651113095330942828587),(1370,9187577559522083152025),(1372,123709823778905),(1373,132506722246832),(1375,1441218405574606903),(1376,16643981419),(1378,9799024774),(1379,76169411027718040785748122),(1381,2031736),(1382,96768768655495),(1383,96768164479022),(1385,96768433111086),(1387,1425515),(1388,3209985700644520189978),(1391,1085473625686343726),(1392,1585333595798208599),(1396,123314123386407213708361757),(1398,1135026959979126877),(1399,1026919682966642856),(1401,106113140604956),(1402,1288061931101593614),(1403,9334921798841265389721),(1408,9298140900131283918875),(1409,1085481873164558512),(1410,106113140604944),(1411,1008923974476578905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c22280691001 0xecc1bd83fb06c6 0xbae158849301c2 0xbac24f81030c19) (w 0x3841d9837b07f6 0x37c2248a590182 0x37c22480a701da 0x29c06f8039158a)) (q (w 0x1f241f7810e81bf 0xbae06f80a701ea 0x16cc3ba80d71171 0x154456640d78562) (w 0xfe455786ef01ae 0x43c1758037000a 0xf041b180ef08da 0x37c07a80390062))) (q (q (w 0x29c16f837106b2 0x3d408782cb0562 0x1f2206bc0df014e 0xd8c06b82a5118e) (w 0x37c05380f5021e 0x5243ef40d78562 0x84c326875681df 0x1eac22b89168293)) (q (w 0x35c36d82138faa 0x3d4175810f07be 0xfec06f80e1014e 0x115c56042cb8182) (w 0x19f433384410596 0x43c1ef80d70426 0x38405380f505d6 0xb2e06083fb01be)))) (q (q (q (w 0x84c165853d0ba9 0xbac07083fb0182 0x29c07a810f07be 0x152a06bc0d701be) (w 0x1420b83730062 0x29c07a803901ae 0x43a06bc44b01be 0xf6a06fc2b1118e)) (q (w 0x3d615883630732 0x6b42e38275158d 0xdc56688b909f6 0x5ac0ad80f11442) (w 0xfbc1f8816f02ea 0xd8c427842d085e 0x29c22580d7010e 0x28842e2415b8562))) (q (q (w 0xa3c152816f01e2 0x35c053808702b6 0x24cc1588363109e 0x5be053893082b7) (w 0x35c224815f07b5 0x43c0b741ad82b6 0x56e0ad80d7035a 0x10b40b7c2df03b1)) (q (w 0x56c07580a709d2 0x10ac0b741ad81ae 0x56c07580a7035a 0xfbc3e4415b81ae) (w 0x59c29d415b82b6 0x38c154406780ce 0x39c2c8805682cf 0xecc076416f81ae))))) (q (q (q (q (w 0x5bc42685d281db 0x35c075815b01ce 0xebc39c41ad814e 0xf3c1d9841706e2) (w 0x29c0b7872301d6 0x6b40ad80d701ce 0x6b407683dc835b 0x3ac0b7884d0e46)) (q (w 0x56c06b80a701ce 0x3ae2488a4a81cf 0x19c19a8327029d 0x8dc52185190ede) (w 0x125c55786ef12ea 0x37c1e08431076a 0x3ac01b80830072 0xd8c22580f11442))) (q (q (w 0x39c0ad80d7014e 0x105a033c7c90562 0xaa2041c3730762 0x17c03e80e70c5e) (w 0x29c06e8083076a 0x59a041c0d700ce 0x29c06d80830766 0xe5a033c0d700ce)) (q (w 0x20e158806706c6 0x69c0d281a90e29 0xc4043807d01bf 0x35c05383630106) (w 0x58403383dc8063 0x37a03ec03101ae 0x4cc03e803901c6 0x35c05383630062)))) (q (q (q (w 0x105c1b888348063 0xe422480a70062 0xc40af83dc8063 0x1552018c0d700ce) (w 0xac41bc40678b5e 0x20e158876480fb 0x2222053c2b10ffd 0xac442740d78562)) (q (w 0x39e158847281bf 0x4a075c2b108e9 0xac400740138562 0x261588008801f) (w 0x130a076c2b11331 0xac423640f18562 0x56e15884d28267 0x262a0afc2b10d1d))) (q (q (w 0xac41cb41618562 0x3ce15880f282cf 0x23320b7c2b10815 0xac43ac41a78562) (w 0x84e15888c6835b 0x2a4a11bc2b1146d 0xac4548428f8562 0xb7e158876e8597)) (q (w 0x102067c2b1019d 0xac415540418562 0x13e158804e8557 0x136a175c2b10c01) (w 0xac425d433b8562 0x6de15881b686b3 0x10fa16dc2b105b5 0xac417043638562)))))) (q (q (q (q (q (w 0xdae1588aee85c3 0x1c7a1bcc2b107e9 0xac436443978562 0xebe15883c68733) (w 0x10ca103c2b1040d 0xac434543c18562 0xef615883bc878f 0x722168c2b105a1)) (q (w 0xac40a041c98562 0xac615884608283 0x8121e4c0c70799 0x7321e6c86d13ba) (w 0xf5e039803f1436 0x22a1f8c24b0f91 0x34432c43f58aba 0x3ec26580fc87f3))) (q (q (w 0xc0c55f440b8772 0x1df429e8780882f 0x106e2df84e88833 0x4ea215c7f702ad) (w 0x69a09dc49f0932 0x1f220d3c07d0812 0x129434b442d8a86 0xcc2217c419094e)) (q (w 0x116427044338a7a 0x1126124855a887f 0x112e004828f14a5 0x265222cc4cd0ddd) (w 0xef2230cabf0fd2 0xef62b685a108a2 0x13744f7827b085d 0xe243fc867d0b42)))) (q (q (q (w 0x202c56c86050fce 0x118e068893910c6 0x1f6c3a887bb06fa 0x9ec1c6842e86fb) (w 0x16842d284dd13de 0x18143f387f90cfa 0x10be0aa880b1252 0x1762001c4190005)) (q (w 0x10642ed44678832 0xda620c836888db 0x1e42239c4190ca1 0x106432b44758832) (w 0x11fe20c85d088ef 0x2a5208ac4190229 0x10643ad44818832 0x123e20c84ae8907))) (q (q (w 0x2832022c4190089 0x106415e44918832 0x124e20c8ae8857b 0x24204cc4190131) (w 0x106419f40918832 0x1c620c8070867f 0x19d218bc419062d 0x106420544978832)) (q (w 0x5c60a881708817 0x29720fcc69503f1 0x4fc283441989d6 0x7641d9800d087a) (w 0x16c4f6413f86a2 0x59c03f8005027e 0x16e03f83b30022 0x1dac3b084230fa9))))) (q (q (q (q (w 0xd0209fc7d70e9e 0x16c15443418aba 0xd4623f847480b7 0xece14f857104c6) (w 0x65224cc83312f5 0x23641778305060e 0x9840ab86030c6e 0x1260248194894b)) (q (w 0x1a0c2208a6d09b9 0x65632186490cce 0xe3c00d84a70121 0x3f407d84dd09c2) (w 0x11c31485f50d06 0x30c4dc829f1252 0x6c08c840a8123 0x55441684dd09c2))) (q (q (w 0x17d42f0868301fa 0x157c492401b8186 0xda41338119094e 0x17a42f5861f08fe) (w 0x740498429016a 0x9ec07e80fb0726 0xe341d980988127 0x138408c8021094e)) (q (w 0x1a1c0aa882d09ba 0x24c2f885f70fce 0x18f42d282a104f6 0x24400d86a50c52) (w 0x175a048c45f0186 0x6fc3c2409388fe 0x13241d440998a6e 0x232417740b590a6)))) (q (q (q (w 0x98419040fb9052 0x23644188abe8233 0x20a40f882ee84cf 0xd420f8c6290c76) (w 0xedc02583ff08ba 0x24f44e384dd09be 0x178433b868302ae 0x6e414e427b8956)) (q (w 0x7cc1aa822f0566 0x18ec46c82ef0606 0x632117c2610c52 0x6642b1429d85a6) (w 0x22e437741998376 0xb4e0ea86068377 0x1bba126c24d0ddd 0x35c00b43218152))) (q (q (w 0xb340f5835505e6 0xa741fa83a30f42 0x95c14580a902fe 0x92c03987830436) (w 0x112054c7d702ee 0x1f5c054876104c2 0x1d3c26c87b70e52 0x163c0b6870f00e6)) (q (w 0x1e82054c1770dee 0x9ec21880b90336 0xd5408085670426 0x156c06080cd0192) (w 0x8bc10682d9122a 0x4240f281cd1402 0x1ca43b08a5d0832 0x5b438787830f6e))))))) (q (q (q (q (q (q (w 0x1bdc125858f0faa 0x1bbc054803502ee 0x1cc3a787c9155e 0x92c054803515ee) (w 0x1d3c55787c90dde 0x11457940a980e6 0xfa41568040808b 0x11942238899009e)) (q (w 0x1e0c05480a708de 0x2bca054c5930b1e 0x1e5406887a11212 0x1c3c039874f0152) (w 0x1a543ea419b82da 0x1e540cd81e588ae 0x42c579419b8152 0x3440378aed035e))) (q (q (w 0x5b438780730e9e 0x1e543d0819b0802 0x12ac579427b8152 0x100413d87610a92) (w 0x1e5406887a10336 0x1c3c039874f0152 0x107c299419b82da 0x181c3d7887908ae)) (q (w 0x88c0ea85cd0dde 0xa8c181827d0412 0x18dc2ef88d905de 0x2b6430186050566) (w 0xd143db87291272 0x2a43ca80d101ee 0x1d84130816d0e1e 0x8260cd80730e9e)))) (q (q (q (w 0x1c3c104810915e5 0xb4a104c76102da 0x89c1518ae1061e 0x18dc2ef867d11b2) (w 0x1bf430186050fce 0x132437b8109123a 0x1edc39482090946 0x1e5406880f7068a)) (q (w 0x66c0b6870f0152 0x1cc3a7876104c2 0xe24011835a8413 0x3442d58a3109c2) (w 0x19b456c8a33008e 0x9844a186290d06 0x5b4022870e8447 0x1d8413087b70e52))) (q (q (w 0x8243eb80730e9e 0x110c1c484e0808b 0x826259848f067e 0xb1c13f827d028d) (w 0x34456c82a303aa 0x18142ef86030bf2 0x18458242279272 0x97423680b3028a)) (q (w 0x17b4319822704c6 0x17e407b83450e52 0x1cc3a789390c06 0x5161f08b0480c3) (w 0xbe435481370339 0x2cc0a3830305f6 0x412d825d0f8a 0x17ac03082270032))))) (q (q (q (q (w 0x11cc1b4833f0c62 0x25c422982dd028a 0x1b4425b84550faa 0x19f40bb86f712da) (w 0x24e430187e70bf2 0x3dc1a287830f6e 0x1cc3a7879501a2 0x1f5c0cd816d0e1e)) (q (w 0x66054804500de 0x52c38c85df0bf5 0x1f1c36180630382 0x7440bf82c70bba) (w 0x2cc181831f154a 0x96c12e87c505f6 0x1d3c1a287b70e52 0x18cc2f680f700e6))) (q (q (w 0xa8a030c1770dee 0x1f9c31189950042 0xc6c140406381a2 0x250c15181d5058e) (w 0x1b458241c181a2 0x177c23981c0844f 0x265426f8605028a 0x18c35682270cfa)) (q (w 0x1bdc082848100c2 0x114c22b845502ee 0x1d3c1a287b70e52 0x5b438780f700e6) (w 0x11403787d70f2a 0x18cc00c81030152 0x100c011846c80c3 0x26545188443008e)))) (q (q (q (w 0x1a1c33e86090cce 0x1f52031c0d109ba 0x18c22b806105ba 0x1c3c039874f0e52) (w 0x64054879502da 0x1f542b786cc80c3 0x1f5c3ca82b305ba 0x18e054804500de)) (q (w 0x1f444c7887903b9 0x2a74181842d05fa 0x1f5c0cd879508ae 0x40c054804500de) (w 0xb2a031c0630032 0x1bbc17d8ab50496 0x1f24557825b086a 0x18b40e0815f09ae))) (q (q (w 0x11fc233849d11f6 0x28c4034822707f6 0x18ac333886b132a 0x1a1c33e867f0c12) (w 0x1e0c3db872909ba 0x1cc3a7834509b2 0x1f5c0cd879501ee 0x41c08180a900de)) (q (w 0x1f540bb86f7020a 0x5b4387804500c6 0xefc2de415f8032 0xbec05983030296) (w 0x18b40e0825b04ba 0x89c23f84670bd2 0x17fc315886b132a 0x137c343867f0c12)))))) (q (q (q (q (q (w 0x57c229833f028a 0x5dc37b8107020a 0x1edc394806100c6 0x3dc039874f068a) (w 0x1f5c3ca816d0e1e 0x40c054804500de 0x12dc57940198032 0x1bc3eb801900c3)) (q (w 0x239a00cc0a9008a 0x1f543d788e308ae 0x641998695154a 0x247430287f90946) (w 0x1bc3b081770dee 0x1e5406880610fae 0x1c3c039874f0152 0x207c3e8404582da))) (q (q (w 0x1f541e884570892 0x79c20c869513da 0x1b0c02d87270276 0x1140d5824702fe) (w 0x19f4251819b0032 0x5dc37b891d0fce 0x1843eb806f0ec2 0x1d3c054879501a2)) (q (w 0xaa40b6870f00e6 0x84c28787d0808b 0x1e0c34a83db0faa 0x1a043fc87c706f6) (w 0x101c210841d00d2 0x1ca402380030cca 0x6422189950046 0x1a1c30489390136)))) (q (q (q (w 0x199c220819b090e 0x34402284dd0cfa 0x5b438780730e9e 0x640f280a90f2a) (w 0x2c1a001c0a90f2a 0x117c3ea84d90b1e 0x10fa00cc0030dbe 0x8e31483df0d06)) (q (w 0x95c16582db06a9 0x8440338878808b 0xcc023c205041e 0x1f2401f8a1b008a) (w 0x16c039878307e2 0x23ac11787608067 0xddc341856d0206 0x84c27088030982))) (q (q (w 0x1e0c339855b07be 0x1f1c29c87d10b26 0xc36f82bf07e2 0xcc3ea80730e9e) (w 0x20b438740458032 0x161c547806900c3 0x182434184e107be 0x14342d286a70d4a)) (q (w 0xfc429c87d1008a 0x1b7c3ea82bf0f8e 0xcc039874f0006 0x21640d040458032) (w 0x1b34343856d0c56 0xa34393406389ba 0x2022033c3a303ce 0xf7c0dc89190a06))))) (q (q (q (q (w 0x19c2aa855b14e6 0xb34045409b818e 0x1bc0fc8257002e 0x14e43e883230136) (w 0x1143ca87c707e2 0x1f5402d80190f06 0x1d3c00186df0066 0x19ac34a401780e6)) (q (w 0x5c3d0803f15da 0x1d3c00186df018e 0x21ca00cc7d500e6 0x28244828a2100ba) (w 0x1e5400c87c88067 0x125c28288de8033 0x16941c7801d03be 0x1a7407e83c915c2))) (q (q (w 0x199c2fb862b0cfa 0x31c22d89190cde 0x46c2314045857e 0x6c04886291542) (w 0xdec019870f100e 0x1ca400c82bf008a 0x5c3d082190f6e 0xc36f8795018e)) (q (w 0x72200cc0730e9e 0xfc2ad887903da 0x1b0c1f287d10496 0x1e0c576833902f6) (w 0x18200dc3df002e 0x1cc3a78069010e 0x1f22019c0030dbe 0xf641da83f11606)))) (q (q (q (w 0x137434386090066 0x1cc1ef8a190036 0xce443c401b802e 0xf5c0e6867303c6) (w 0x8cc2ab838314e2 0x1f24039824b046a 0x138434386090066 0x6400b80030036)) (q (w 0xfc411785928037 0x1c3c03d87610222 0x1a1c34186090482 0x6c37b84ab09ba) (w 0xc36f80730e9e 0x5e00c80170f42 0x2c1c22f858f0fa9 0xc36f84d9002e))) (q (q (w 0x7420540038552 0x3f415084e109ba 0x1f9c2f985df0cfa 0x5e22f82bf0c0a) (w 0x15b432584170b95 0x6627088030d0e 0x15b42b789570fad 0x2541f184828037)) (q (w 0x87c0e981a3063a 0xa7c150820b04ba 0x1a9c325862b02e6 0x6c42a85a11006) (w 0xa643db87290ec2 0x1dac2a2859b0946 0x11ea00dc6f70006 0x13840b985a507be)))))))) (q (q (q (q (q (q (q (w 0x188c34186430d3a 0x166c14c8aa10c52 0xc3b585450fa2 0x1a744868172803b) (w 0xce2cd80030c86 0x192c38781b3157d 0x169410e86a702b2 0x1dac11c855b0a1a)) (q (w 0x96c15087e70006 0xa640198623053e 0x11cc3468514808b 0x16941c681d70a0a) (w 0x1141a686470ff2 0xf7c01986230542 0x12d43eb87a10032 0x6c48884ab0962))) (q (q (w 0xa643db801d0ec2 0x1dac2a287d10946 0x13b4377401b8006 0x1452022c1d10492) (w 0x1d8450e81d70a0a 0x156c0228aa512fa 0x1f5c23980350d1a 0x14341c683df0772)) (q (w 0x15c4270856d0ade 0x1fe434185a10b4a 0x190c32386490c46 0x15143e884a30f6e) (w 0xca022c0030ed6 0x18a43118683129a 0x142c2f2803280c3 0x172c01283df0ada)))) (q (q (q (w 0x74c2eb86170032 0x1ca41308a1d043e 0x15143e880610f6e 0x9dc14c80030ed6) (w 0x1b7c061870e8067 0x2abc08086ef151e 0xf7c450855b074e 0x641c381b5052a)) (q (w 0x1e0c019876112fa 0x1dac2a287d10b36 0xce11c80c10006 0x1dec45583c5093d) (w 0x15bc095880307be 0x1f5c5768891027e 0x1f4425181b10066 0x82c181801b0a8a))) (q (q (w 0x1140b9876b157e 0xce001859b0532 0x6640b1825b05fd 0x1bbc35b877b0a82) (w 0x200c0f4869d07be 0x15bc18a812b0b42 0x1f5c5768891027e 0x1edc3948aa5006a)) (q (w 0x2afc10583030f06 0x1842cd804502e6 0xc3b585450fa2 0x2a5a019c0330532) (w 0x2bb4448813f055a 0x18625180030ed6 0x29c2e584390201 0x1e54030852f019e))))) (q (q (q (q (w 0x1c3c06180d10dbe 0x7b455786ef151e 0x156c3bd851b03de 0x8e406084a30f06) (w 0xc0c2cd829902e6 0x186001876b157e 0x200c2b780190fad 0x128c019806107be)) (q (w 0x11400d85450fa2 0x23a200cc0030ed6 0x984151401b8056 0x1160fd86ee8067) (w 0x882030c5a7134d 0x46c302842f0ff2 0x1a2437740958fe2 0x29e1be88048137))) (q (q (w 0x25e04b866308e9 0x1862054c1970ddd 0x132059c1c308ce 0x344019404d868e) (w 0x115c40a82f68067 0x3de06888ee819f 0x29643a180d10875 0x416122835281fb)) (q (w 0x1e943aa881b0ec5 0x4ee10e82a08223 0x18e03184ff0cf9 0x4fe06882bb085d) (w 0x99a0a2c2210f7d 0x164c070414b8616 0x24a0b1c0d102bf 0x190c17781f705ce)))) (q (q (q (w 0x18143f386370bbe 0x324411842b0c06 0x3da0b9c929019a 0x58c04040f788ae) (w 0x5c40a485728103 0x1ec409f87548293 0x3be3ef87c301de 0x34411f86e50291)) (q (w 0x4443aa87e70576 0x1fec2ce41118fbe 0x154c11c850d12f6 0x167209fc56f0ab2) (w 0x192c3fc897b08f6 0x14ac2dc86b50d66 0x4fe2b7830b027e 0xc5a0a4c5dd067d))) (q (q (w 0x18ec2eb85e10922 0x8f411d804d056a 0x5c6236848e82c7 0x124a049c3130125) (w 0x1ca40b8417b88ba 0x14b40a441718f6e 0x1a1c26f85bd0776 0x34400e41498d6a)) (q (w 0x763d5874f08ae 0x126c1bd80690c29 0xfa4263804107b2 0x2b82020c3730762) (w 0x18e068845700c6 0x9a0bfc8f9034d 0x276c5658027866e 0x8e40f8419780ee)))))) (q (q (q (q (q (w 0x1a4411842b0bc2 0x10aa0ccc11b0576 0x12442ee806b047a 0x6422e849708ee) (w 0xfcc2c186c3094e 0x10740cc83d907be 0x24a447c804f00fa 0xc1c18282610576)) (q (w 0x1e0c39487b704ce 0x6f402440198236 0x188c31a882905de 0x17405f814e8093) (w 0x56c1da807d00a6 0x5045354053809e 0x640cc805380a6 0x46413087830dbe))) (q (q (w 0x6608d82670606 0x32c28983950c8d 0x125c2eb845d007a 0x160c360806b0922) (w 0xf741ef83f306f6 0x1a4029806907b2 0x1ecc392877f02e6 0x1bbc00c853d0dba)) (q (w 0xaec4948119155e 0xc1c182830304c2 0x46c13383090396 0x1442524019839e) (w 0x10ac301823d0c6e 0xf608d82611046 0x190c24880cb0bad 0x1b0c01e80490096)))) (q (q (q (w 0x1f1c0cc83d907e6 0xaec13087b70e52 0x99c18383050dde 0x32a01ec3ab0236) (w 0x18d42eb80710c86 0x1c94177849102e6 0x14f429483ad0f66 0x3340648019007a)) (q (w 0x24a40708305060e 0x2abc08d80f704ce 0x98456582bb039e 0x6603b817d032e) (w 0xf6c20980851589 0x72c10982eb0a8e 0x16c081810906ee 0xf61548151016a))) (q (q (w 0x1a41e888e10855 0x234c2a782848093 0x153402482331172 0xc240e584c90b9a) (w 0x5fc01e82670606 0x2d402d801d01c2 0x276c15d82a902a2 0x1a4c55982ee803b)) (q (w 0x11740ed40498c6e 0x1a7c1a685a10b3e 0x172c2b680490c8a 0xc14183888f0992) (w 0xaec13082670606 0xd92024c53d0e4a 0x13241fd80d108ae 0xf444e854701c2))))) (q (q (q (q (w 0x7429e80490206 0x81416289db0576 0x150c0a882a9130a 0x64565805b098a) (w 0x3ea00cc07702fa 0x1f2200ec6230c6a 0x5c200cc2550032 0x44c1c880cd0a42)) (q (w 0x170c4208645022e 0x108c0a5824f13ea 0x9c4ed82610576 0x641858acb0ade) (w 0x55a00cc07702fa 0x34c0bc404980d6 0x73c1fd81848097 0x199c081811b0882))) (q (q (w 0xd3c4ad890b018a 0xac474845107de 0x3ac07080f900a3 0x23a40df865f0556) (w 0x640be802b07de 0x14e3e482551596 0x72a02ecab9027d 0xf6c25f806915ea)) (q (w 0x148c0f384f30392 0x192c304897b0472 0x128c1fb88390d6a 0xfbc11586ef00ba) (w 0x2b2c0be830b155e 0x1f2402985b50032 0x84c1ed40198da6 0x17627885cc80a7)))) (q (q (q (w 0x55a038c0a30ddd 0xab40c540a38bc2 0x16e205fc3ef144e 0x382062c4f909ee) (w 0x642c940cb88c2 0x115c15d809481a7 0x1dc0e789db01fa 0x7640a880d301c2)) (q (w 0x264204ac01902fa 0x197c1558733076a 0xfbc474839f037e 0x223a04ac0950056) (w 0x29a07bc65b0a72 0x164c07080cf04b2 0x6456581510ffa 0x29e0be811b1392))) (q (q (w 0x1fe42e583eb0779 0x15cc302830301ee 0x164c07080d11272 0x46c15d80a70056) (w 0x25440c88851392 0x640be8acb03b2 0x164c07780e08057 0x2560ec87a51602)) (q (w 0x254440811102bd 0x1f3c29c87dd03b2 0x652015c0190056 0x15b40d040958206) (w 0xd942d0827307f6 0x72c35383610a12 0x18c1fc82310946 0xaec07080fd08ae))))))) (q (q (q (q (q (q (w 0x54401389db0b26 0xfe4075804a80c7 0xaec07083e700a2 0x1dc4ed85931382) (w 0x2614102806303b2 0x5f4565805b0552 0x54400c802b016a 0x276a015c2550f92)) (q (w 0x1dc2548027107a 0x34c0708acb039e 0x12e0be802b0616 0xbb406281c512f5) (w 0x18dc43586430486 0xb0c15d82c1011a 0xb5456286030fce 0x1a403f80851046))) (q (q (w 0x2b2c0e780bf0236 0xc2c2da80190096 0x5f401581810dde 0xaec040404b82a2) (w 0x206440b81d91392 0xac0be80190096 0x3f404a85728097 0x108c15d80e108ae)) (q (w 0x1dc01389db0b26 0xac18581511596 0x9e00c804b02fa 0x7642c980cb13b5) (w 0x9c56580bf00d2 0xac18585b50032 0x6636987c902fa 0xa8c0ea81930165)))) (q (q (q (w 0x9e1308aa10226 0xa41dc847312cd 0x138426e83fd0712 0x75449581450886) (w 0x177c42f867d0066 0x189c30287e70ff2 0xae13080d1132a 0x1012001c0030f55)) (q (w 0x12e2b285630842 0x1ecc0ac80170d21 0xb8a00bc0c30e4a 0x71c0d882a70b1e) (w 0x8cc11a8367040a 0x92c070801700d2 0x73c02d811700e6 0x72c0bb86dd0236))) (q (q (w 0xb4456240178212 0xacc50d808510f2 0x2654313802b0cba 0x30c130824b0432) (w 0x9a028c1770dba 0x1a403685870046 0x8e06181170432 0x8c015803f00a1)) (q (w 0x16c36e80170662 0x72c0e786c102ee 0xc084811b0a7a 0x1cc3e4824b0432) (w 0x13840bd84de802f 0xf7c23687cd0396 0x161c035858f02ee 0x1ecc39286c10dba))))) (q (q (q (q (w 0x3840ab80690a7a 0x33406185e10d06 0x83411780d10192 0x1f241258003002e) (w 0x5e03989db00e6 0x19cc2ad83ed02dd 0x38434a804100ce 0x73c3bf81770b26)) (q (w 0x42408d853d0396 0x92c00180730206 0x22b2011c0170f92 0x260c2ea402b81a2) (w 0x19f42c9869500ce 0x14f401581550fce 0x92c00180730046 0x1cc4ed80170f92))) (q (q (w 0xfcc03c8586802f 0x1cc12580170047 0x1dc0018ad70f92 0x41c024401782fa) (w 0x161c11683a28057 0x1cc12585231576 0x1f24154801707de 0x10647b86ee802f)) (q (w 0x1bbc024c0870669 0x18e00b8a5880a3 0x16c1818a810c49 0xafc1b381b910f2) (w 0x1241e684190a3e 0x5f436e824b010e 0x1cc29e8ad71596 0x18c0b4816d0006)))) (q (q (q (w 0x19e3e4803f006a 0x164c393851f15ad 0x1f24001803500ce 0x289c28e406780c6) (w 0x92c04386730682 0xf5c002804680db 0x92c024851f00da 0x5b40b4806715ae)) (q (w 0x1600187c900c6 0x11e002817500c5 0xe64274851707ed 0x1bba024c3ef013e) (w 0x7fc3774063838e 0x1b604386ee80cf 0x1bba03cc9ed0ddd 0x284c377407f9412))) (q (q (w 0x21650786ee8103 0x1bba043ca150ddd 0x1c2c3774095947a 0x2ce11b86ee814f) (w 0x1bba05ac8110ddd 0x2a1437740c990ee 0x33e3a586ee8197 0x1bba069c9f90ddd)) (q (w 0x28a437740ef950e 0x3e60f586ee81ef 0x1bba07dc2cb0ddd 0x2a7c3774107954e) (w 0x23e04786ee8213 0x1bba088c2c90ddd 0x49c3774113859e 0x46e19d86ee8233)))))) (q (q (q (q (q (w 0x1bba093c3a30ddd 0xb6c377413f836e 0x5160fe86ee8283 0x1bba0a5c2e10ddd) (w 0xe5c377411d823a 0x5a61d086ee82a3 0x1bba0b6c2cd0ddd 0xf1c377416f8c9e)) (q (w 0x27604e86ee82e3 0x1bba0b9c21b0ddd 0x161c3774177959a 0x5ee1a486ee82f3) (w 0x1bba0bfc19d0ddd 0x41437741818622 0x64e12986ee820b 0x1bba071c0e30ddd))) (q (q (w 0x47c377407b80f6 0x65646b86ee823f 0x1bba0cbc4490ddd 0x8c377419986ce) (w 0x7600e86ee8047 0x16002807313b5 0x5c00280470429 0x40c064400580e6)) (q (w 0x5e550801d0182 0x190c2128667012d 0xaec55f883d10aa 0x18d41ce80c8803b) (w 0x25dc2e186430182 0xdec4ce40478616 0x564222848900d2 0x19f430486670ce2)))) (q (q (q (w 0x212412140978d0e 0x934011419b9036 0x43c41587368047 0x137c406804c821f) (w 0x4bc064419d907e 0x45c0108026825f 0xcc06889951272 0xae40638060804f)) (q (w 0x26604c878280c3 0x31e03681950191 0x29620cac0050da5 0x155a0d1c0050032) (w 0x3402d811f089a 0xd414c84f5040a 0x5a006c06d0f92 0x1b415d82610c46))) (q (q (w 0x72c0b2800c802f 0x190c1a6869b0472 0x65456582bb002e 0xd7a006c1a302fa) (w 0x2714069805309f6 0x1ae43908613013a 0xa6403680870e4e 0x68c3e48593006a)) (q (w 0x1b7a006caaf001a 0x250c06180e108e2 0x73a00bc2611542 0x55c41180e1007a) (w 0xd341dc80890446 0x1a0c32184dd09c2 0x5c31486230bc2 0x1edc0be80050da6))))) (q (q (q (q (w 0x2abc01186c30e52 0x14f434a80ff08a2 0xa643e4800d02ba 0x6e406080c6802f) (w 0x5e201aca1d1542 0x13841a683df0472 0x18a431186830c86 0x5c52c806d006a)) (q (w 0x5f455780050da6 0x3434a80ff08a2 0x278200bc2990f92 0x1b7c099852f07d2) (w 0x3fc3c180170572 0x1b4c0ae80770a7a 0x5e00687c9000a 0x73c07080610dbd))) (q (q (w 0x114404f846908fa 0x5740be853d0036 0x343e480050da6 0x360068695002e) (w 0x5e1b783c10c35 0x11a00dc3df02f1 0x645658a590576 0x14369800d04aa)) (q (w 0x1d9a01ac17d155e 0xa642e1804701fa 0x1b4c0068255155e 0xf601a817d000a) (w 0x190c31180330ecd 0x1ac051403392f6 0x1340b1863b022e 0x1a40f98746808f)))) (q (q (q (w 0x1f9c31a815905d2 0x25ec01986430536 0x1ca43e386c3008e 0x9841858aaf0f6e) (w 0x177c01387668067 0xba431d86390bc2 0x9e29e82610a4e 0x12c10481490885)) (q (w 0x1a4c42f867d0916 0x182400080210052 0x70c30186050fce 0x177430b8663062e) (w 0x8ec24c40018bae 0x2010c30b03ea 0x243a000c2610536 0x33424882bd00d6))) (q (q (w 0xa8c43283168053 0x842eb80010052 0x1c943d986c1004e 0xc2c55780330a7a) (w 0x615b82b504c2 0x12340dd8265039d 0x34c1d5899714e2 0x12dc0ce83df0082)) (q (w 0x1edc36f81650396 0x452c806d0572 0x1f2414c8023007a 0x14369817d006a) (w 0x86557800d04aa 0x184c06e81450e4d 0x1b43e480c70376 0x17f40588146804f))))))))) (q (q (q (q (q (q (q (q (w 0xb4228863b0202 0x40c042818111b2 0x9c03682990192 0x1e402f8652804f) (w 0x37406d80d501ee 0x5940e584b7004e 0x1b4010853d0dba 0xacc15c800114b2)) (q (w 0xc2c01a8023007a 0x1dc3698aaf02fa 0x1f2414c800504aa 0x66c3b34001801a) (w 0x43c02f81988043 0x5ac0368041013a 0x1240e7802114b2 0x3412a8299006a))) (q (q (w 0x2abc00286d30132 0x41f7817d04c2 0x1ba407640018f92 0x144400e40218426) (w 0x230c22b84b30a06 0x121c2c980e1107a 0x1b405f80770002 0x31432387f90f92)) (q (w 0x2964211864510d6 0xc2c5658aaf0032 0x95400286d302fa 0x2b840af4027801a) (w 0x43e3802715da 0x1f2403680bf00ee 0x296421186490d06 0x3412a8aaf0032)))) (q (q (q (w 0x2b2c0be80050da6 0x741bd80d2804f 0x115c1ef84b3071a 0x3842ea883d1186) (w 0x1dc00084870b26 0x1fe43e4806d017e 0x31432486830c8e 0x2964211864510d6)) (q (w 0xc2c5658aaf0032 0x95400286d302fa 0x76013853d001a 0x3943f681650395) (w 0x14f400e81cf13de 0x19c44358683004e 0x190c32286490c6a 0x1b405f80770846))) (q (q (w 0x1f2400c8acb14b2 0x14369800d04aa 0x434a817d155e 0x32c09780808003) (w 0x16043806d00b6 0x276a006ca7d0db1 0x138403b40018002 0x68a00cc7e70cfa)) (q (w 0x1da00ec0010b22 0xa6038802780ae 0x182c26882af0c25 0xfbc0c5865f076a) (w 0x1f2403880050052 0x1600e806d0002 0x1f2400280bf0051 0x164400e806d0002))))) (q (q (q (q (w 0xb94000caaf0002 0x42c9806e800b 0xa61348000803b 0x2019c26b0001) (w 0xca4000403584a2 0x11e1938000807b 0x2025c2890001 0x4dc000404d8272)) (q (w 0x15e095800080a7 0x202fc1350001 0xbd400040618262 0x1c6090800080df) (w 0x203cc12d0001 0xbe400040818246 0x21e17f8000810b 0x2044c2fb0001))) (q (q (w 0xc040004099865e 0x11602280008147 0x2033c0670001 0x9c400040b1864a) (w 0x31613780008183 0x2063c2f10001 0xbcc00040cb865a 0x36e33d800081ab)) (q (w 0x206ec4790001 0x8a400040e5919e 0x3de501800081db 0x207ec9410001) (w 0x2984000410f92d2 0x25604a8000822f 0x208fc4150001 0x22bc00041218c1e)))) (q (q (q (w 0x2d605a80008247 0x2095c28f0001 0x3ec00040a5814a 0x4b6522800081f7) (w 0x2097caa30001 0x1cfc0004107820e 0x42608480008263 0x2099c0050639)) (q (w 0x116400041138226 0x46608c8000826b 0x204dc09b0001 0x2314000411b8236) (w 0x4e60a58000826f 0x20a2c94b0001 0xdd40004147884e 0x47608e80008293))) (q (q (w 0x20a5c1510001 0xb5c000415189fa 0x5761c0800082b3 0x20b1c9570001) (w 0x5cc00041658642 0x5f64ec800082e7 0x20bdc17b0001 0x414000417f82fe)) (q (w 0x1ee03d8000820b 0x20c0c6550001 0x1404840018896 0x246390813e800b) (w 0xc340ac418b8242 0x1d20cac17f0096 0x35c07c40758b2e 0x64c1e583230312)))))) (q (q (q (q (q (w 0xe94058814501f6 0xe2a058c089020a 0xc8c00981490e0e 0x38206bc105007a) (w 0x210422b84a30292 0x95415d856f1356 0x35c4ed86d31596 0xc0c3e4817f0162)) (q (w 0xddc19140b18112 0x2b2c30e825481af 0x12741ef84a309be 0x3e61c1840907b6) (w 0xc8a0a2c70702d9 0xec403e80d701f2 0x2c427188dd02ce 0x1dc04483030f92))) (q (q (w 0x35e1d2808a8163 0x15bc25b82bb0bcd 0x2b2c12a81cb0da6 0x4140a280d713b6) (w 0x125403b80d78f92 0x138c0a288dd0012 0x2b140b6c7c9020a 0x2c406a805700a6)) (q (w 0x1ba403e40b180ce 0x64e271821311ba 0x56418682a5158a 0x2c42c980670f92) (w 0x97c136419986ba 0x5140c98009054a 0x14c56280098b26 0x41405881990337)))) (q (q (q (w 0x2c61ae80670f92 0x113c1e983cf02f1 0x3940b8832309ce 0x282c0568033025a) (w 0x31c03387c902fe 0x3c402140e58162 0x1f420480f9093a 0x9e2021c1670762)) (q (w 0x95415d84570ade 0x38452c89db1596 0x125404786d30086 0x1c13a80c711ba) (w 0x2c403780e509c6 0x46a003c0770f92 0x31c003804b028a 0x1f2403380b100de))) (q (q (w 0x49c1e88196800f 0x5c400980910942 0x5440be80a3015a 0xaec2154043820a) (w 0x29c520848500d2 0x1c1c1d282390122 0xf406b81a8811f 0x40c0828acb011e)) (q (w 0x424029804d00ae 0x1dc3e480070086 0x2140b6819e814f 0x15c0268053014e) (w 0x29e00387c90086 0x414051811d0335 0x89445d40ad86ba 0x3f424f82a50716))))) (q (q (q (q (w 0x49c03181a500b2 0x2b4c31080950d72 0xd4060817101e6 0x41400380a7015a) (w 0x28b41ed40078f92 0xebc0c98213099e 0xfc41b80a113ee 0x11c0c640598b1e)) (q (w 0x224143818e80c7 0xdc0168063012b 0xf44567814b039a 0x155416f81610b5e) (w 0x8c0828a1b0ab2 0x1e62016c6950086 0x72c12a89cd0866 0xa4408080770da6))) (q (q (w 0xe40178095008e 0x16cc2a883db1456 0x133c1b581230b02 0xb411c83a50e0e) (w 0xdc41b989f71156 0x41402180590042 0x8c34a858f01c2 0x632010c7c9000e)) (q (w 0x51427180230296 0x24e418c87ee805b 0x276c36981cb04aa 0x8e41d2802f94b2) (w 0x2b140c9836d005a 0x1f242c780e101aa 0x15c081805b000e 0xf6a016c02100a6)))) (q (q (q (w 0x641ef8ac509c6 0x276c431893906f6 0xbc52c80a108a2 0xb40848239074a) (w 0x84081805700a6 0x1c3e4858f01c2 0x1d4013400780b6 0x1e00385910043)) (q (w 0x9e271803b02ed 0x28c0cf84e30315 0x1b72016c0ed02fa 0x1c943d9879f000a) (w 0x50c3a6870d0f9a 0xacc06d81890a7a 0x1dc01f8003022e 0x1f240828007074a))) (q (q (w 0x1bdc0ad814e8007 0x96c414821d140a 0x1631586090112 0x72c00f806b0125) (w 0x40c040815702aa 0x1b7c11e80b9000a 0xc0c39487b70d86 0x16304808d0416)) (q (w 0x33410e811502ad 0x9414f88290c32 0x7e31586090576 0x40c015849102a9) (w 0x97405781330bae 0x2e411e801f04b6 0x1c943d986dd0d82 0x82c2da80050a7a))))))) (q (q (q (q (q (q (w 0x163048303014a 0x14061813b1059 0x1615d86090c56 0x7e36f853d0fd9) (w 0x15b42e584370202 0x7240f681ef0b3e 0x114422f855b0a1a 0x9626f84dd07be)) (q (w 0x72c21c8119029d 0x9425184ab0b96 0x1434386a7004b 0x23e4052807d081a) (w 0x9c1da806502fe 0xd3418182390306 0x6a002c2bb157e 0x281438384df00d2))) (q (q (w 0xf40e582df0956 0x1f200dc1050132 0x19405288f9004a 0x9c0c1817f076a) (w 0xed43f184de804b 0x29ac0da804f0946 0x9438384cf05be 0x1f9c3fc86830036)) (q (w 0x1432186470c92 0x8c0b986d30576 0x2b2c0e78323020a 0x72c0948090800b) (w 0x5ba00dc099007a 0x21407b825b1536 0x190c3f386230036 0x2b2c36982bb0136)))) (q (q (q (w 0x276c08281cf000a 0x8c001800714b2 0x237410340038f92 0x2640bd83eb09c6) (w 0x2b2c55481ca800b 0x276c52c8005039e 0x1c001859301c2 0x1c740e540038f92)) (q (w 0xd8c1ef8019039e 0xf0400b80e102c6 0x276c1cf85a90b5a 0x296407f858f08a2) (w 0x6400180768033 0x402001c7c9000e 0xfd40bf81ef016e 0x6601383cb0116))) (q (q (w 0x4c400dc3831589 0x1c1c26782df0db2 0x2a6a00cc0d90032 0x190c12d816f0c46) (w 0xaec04d808501ee 0x41409383ca804b 0x7c00c80248057 0x384181845108be)) (q (w 0x1b3442086a10396 0x12a436982bb01d2 0x73c12a81650ade 0x1f240b981051596) (w 0x664ed80070006 0x2b2c00fc45702bd 0x8e40138134804b 0x192c55f834d0606))))) (q (q (q (q (w 0x27bc48886870396 0x1b4c00f82bb039e 0x2b2c0e7825502ca 0xc0b987c9000e) (w 0x2b7a00cc9db0032 0xe9450d814101f6 0xf144db83d4803f 0x4141e585591156)) (q (w 0x4c40e5402f8152 0xf7c56780691076 0x2cc0178ac5039a 0x4140b98a1b004e) (w 0x2ec00d4037839e 0x10040e580e1008e 0x12241e181030216 0xeac1da853b1242))) (q (q (w 0xb7c26786d907b2 0xe1200dc1cf0952 0x1d9c21e84010e76 0x1a542de852b145e) (w 0x21a01dc3df0952 0x24e44a1810304b6 0xec181858f01c2 0x1a0c26f83df0036)) (q (w 0x1f9c311867110d6 0xd3432186450c92 0x5cc01b82390e0e 0x1b4c4ed86950046) (w 0x9542548105003e 0x4e40e5401b839e 0x2f403482971076 0xf7c1098acf0b02)))) (q (q (q (w 0xbc56281cd0066 0x41450d80270166 0x51a017c1cf02e6 0x25a019c5b301ba) (w 0x163c07080d10802 0x73c25489db0d2a 0x38406889b0806f 0xf641bd83ab0b1e)) (q (w 0x276c0b984cf0db2 0xea01fc1cf0952 0x190c322867110d6 0xa1c0b8403b8696) (w 0xf0c0818087029e 0x10041da853b035e 0x163c070838501a2 0xc6401981cb0a2e))) (q (q (w 0xf7c01f803b0606 0xbc11c803709be 0x5cc228801b0566 0x1b4c4ed86950046) (w 0x9542548105003e 0xdc4f7401b839e 0x29640e782550036 0x1c00187c90032)) (q (w 0x1644010800380ee 0x32c08340038006 0x1ec19140078026 0x1f2200dc0030033) (w 0xd4025813f028a 0x324090803102b2 0x17c1ae806d00b6 0xbe001801b003f)))))) (q (q (q (q (q (w 0x1ec020833d00b9 0x1cf2019c06d14d6 0x9c535803309f6 0xce03d806d001a) (w 0x9541d289cd0da5 0x8e43e481cb004a 0x3540198071004e 0x1b400680390192)) (q (w 0x5cc04e807f00f6 0x1dc001801b005e 0x7841eb401b8042 0x1f2401180510322) (w 0x2d4071814d13ce 0x1274036805b0036 0xc02f80c90062 0x28bc07880508043))) (q (q (w 0x3bc06784fb0f92 0x127401088f102d2 0x17c00d80c90062 0xe400640218006) (w 0x1b40b980c900fe 0x84001802580f6 0xc0308032805f 0x19e418c86aa806f)) (q (w 0x72c1d282830da6 0x3843e481cf04aa 0xdc34a823900f6 0x6c04e802701aa) (w 0x38c03881030042 0xc017806100f2 0x1f22001c01b0b22 0xdfc1ed84cf0ab2)))) (q (q (q (w 0x6140d683590a6a 0x11400184130292 0x1f2200dc17f0646 0x3d200dc01b0086) (w 0x138c0c283230706 0x9e05f87c88043 0xc00d84e30042 0x37c4d2807c8037)) (q (w 0x12e4152849c8043 0xf9c2718020805f 0xb41ae8593032a 0x6c001802f00b6) (w 0x860938aba8037 0xac4395837f0105 0x1f24017c3ef09de 0xde001801b0646))) (q (q (w 0x28ac455832b1275 0x138c26783cb0ab2 0x1f241f780bf021a 0xdc02280030036) (w 0x43c1d2802a806f 0xc01783228073 0x1b4c0a988928077 0x18fc235820314b2)) (q (w 0x1a44cb88e913b6 0xfbc05f81c907ee 0xac11c803f8e0e 0xdc3e480390076) (w 0x4ba01bc01b0006 0x146c3514039806a 0xb7c38380419576 0x164c022801b0072))))) (q (q (q (q (w 0xe601b80030f92 0x10600180410115 0x10602084cf017d 0x1143e485930072) (w 0x6e01b801b0006 0xdc00d81730059 0x138c1c183da8037 0x133c2b08356805b)) (q (w 0xcac05f837f11d2 0x5fc029802f021a 0x1f241f78323005a 0xc8a016c01b0006) (w 0x12f43e484ef0562 0x138c0d4402f8006 0x1f2408280bf011e 0x40c0018acb0212))) (q (q (w 0x6c0168053009a 0xe9401f402f805e 0x1f2401d802b0472 0xae017802d0006) (w 0x114029800902fd 0x106c4b1400980de 0x4f40758835023e 0x1432f818710f6)) (q (w 0xc2c983ef003a 0x164c004810d0082 0x3543e4802307de 0xac00d8003008a) (w 0x23a2002c35d02e6 0x68420780ab13d6 0x23c01a80dd015a 0x1f2408280210b26)))) (q (q (q (w 0xc1ae80051596 0x16015801b0206 0x1f24024809f1381 0x5a004c003000a) (w 0x3fc07385ad0b52 0x5e3e48003000a 0xfda00dc58f0009 0x265a00ec33d024a)) (q (w 0x7447489910b5a 0x5c004801d87de 0x6c3e48003000a 0x12004c019000b) (w 0x9a004c009003e 0x9404e80d50066 0x14001806d02e6 0x48c14940098012))) (q (q (w 0x3bc1cd80b50686 0x6140d6835901a6 0x5d40188121026e 0x1b401280c90d2a) (w 0x24002800302d6 0xcc00e87c8802f 0xc03d809d01aa 0x24002805f00c2)) (q (w 0x1c1c1bc4005802e 0x61401e80070822 0x85c2678558800f 0xf9c0bf8007017e) (w 0x44c0c085970146 0xfbc002807500b6 0x165c00240078006 0x28ac267855a8013)))))))) (q (q (q (w 0x1d40338009001a 0xc1f7810d000a 0x80409580a28013 0x2408881c90ab6) (w 0xc1f78005000e 0x362c88004800f 0x5fa003c7c9000e 0x14003805300ea)) (q (w 0x2b12004c7c90012 0x21401e8013001e 0x156a000c15d0002 0x73c0e481cb1086) (w 0x15456280530102 0x95403a80bf07de 0x1c0008acb0da6 0x764004811100e6))) (q (w 0x600280030f92 0xa406281710c41 0x1400487c90002 0x6557800d000e) (w 0x4400040038016 0x600a8000800b 0x400180051589 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h95 h103 h115 h117 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1071 u117 117),Z2076,Z3460⟩,⟨Z343,(R u18 Z1303 18),Z2271,Z3760⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3964⟩,⟨(R u80 Z821 80),(R u103 Z1779 103),Z3007,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z100 1),(R u55 Z1139 55),(R u34 Z2125 34),Z3560⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨Z647,Z1528,(R u55 Z2704 55),Z3998⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),(R Z4128 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1205,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z512,Z1407,Z2361,(R Z3912 u115 115)⟩,⟨Z670,Z1551,(R u63 (R u55 Z2824 55) 63),Z4030⟩,⟨Z937,(R u98 Z1932 98),Z3221,Z4150⟩⟩,⟨⟨Z249,Z1248,Z2250,Z3670⟩,⟨Z547,Z1441,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3936⟩,⟨Z761,(R u98 (R u65 Z1692 65) 98),(R (R Z2933 u59 59) u61 61),(R Z4060 u117 117)⟩,⟨(R u82 Z997 82),Z2026,Z3337,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1081 18),Z2091,Z3467⟩,⟨Z363,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3765⟩,⟨Z621,Z1503,(R u55 Z2606 55),Z3972⟩,⟨(R u80 Z825 80),(R u34 Z1800 34),Z3016,Z4098⟩⟩,⟨⟨(R u1 Z104 1),Z1158,(R u34 Z2137 34),Z3578⟩,⟨(R u65 Z449 65),(R u123 Z1376 123),Z2332,Z3866⟩,⟨Z653,Z1533,(R u55 Z2716 55),(R Z4007 u117 117)⟩,⟨(R u82 Z903 82),Z1850,(R u123 Z3100 123),(R Z4135 u115 115)⟩⟩,⟨⟨(R u1 Z206 1),Z1215,Z2211,Z3618⟩,⟨Z524,Z1421,Z2365,Z3920⟩,⟨(R Z695 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2869 55),Z4041⟩,⟨Z960,(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),(R Z4154 u115 115)⟩⟩,⟨⟨Z300,Z1262,Z2255,Z3718⟩,⟨Z556,(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3942⟩,⟨(R u80 Z806 80),(R u34 (R Z1729 u2 2) 34),(R u123 Z2942 123),(R Z4073 u115 115)⟩,⟨(R u82 Z1007 82),(R u103 Z2040 103),Z3412,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1109 82),Z2097,Z3493⟩,⟨(R u1 Z411 1),(R u82 Z1331 82),Z2307,Z3833⟩,⟨Z628,Z1510,Z2655,Z3977⟩,⟨(R u80 Z829 80),(R u34 Z1813 34),(R u127 (R u123 Z3051 123) 127),Z4117⟩⟩,⟨⟨(R u65 Z125 65),(R Z1178 u119 119),(R u98 Z2152 98),Z3586⟩,⟨Z459,(R Z1388 u95 95),Z2342,Z3875⟩,⟨Z658,Z1538,Z2794,Z4014⟩,⟨(R u82 Z910 82),(R u103 Z1880 103),Z3111,Z4140⟩⟩,⟨⟨(R u1 Z213 1),Z1226,Z2223,Z3633⟩,⟨Z531,Z1426,Z2374,Z3925⟩,⟨Z724,(R u80 Z1644 80),Z2904,Z4046⟩,⟨Z970,(R u103 Z1988 103),Z3317,(R Z4158 u117 117)⟩⟩,⟨⟨(R Z323 u39 39),Z1280,Z2259,Z3733⟩,⟨Z562,Z1478,(R Z2538 u115 115),Z3951⟩,⟨(R u80 Z811 80),(R u98 Z1736 98),Z2968,Z4078⟩,⟨Z1021,(R u103 Z2046 103),Z3432,Z1021⟩⟩⟩,⟨⟨⟨Z88,Z1129,Z2114,Z3505⟩,⟨(R u1 Z423 1),Z1341,(R (R Z2323 u111 111) u125 125),Z3849⟩,⟨Z633,Z1516,Z2691,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u123 (R Z3068 u115 115) 123),Z4122⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u98 Z2163 98),Z3593⟩,⟨Z489,Z1400,Z2356,Z3895⟩,⟨Z664,Z1542,(R u63 (R u55 Z2811 55) 63),Z4025⟩,⟨Z917,(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1234,Z2230,Z3644⟩,⟨Z542,Z1437,Z2435,Z3931⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z4052⟩,⟨(R u18 Z981 18),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3325,Z4162⟩⟩,⟨⟨(R u103 Z336 103),(R u18 Z1293 18),Z2266,Z3741⟩,⟨Z575,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨(R u80 Z816 80),(R u98 (R Z1745 u66 66) 98),Z2998,Z4086⟩,⟨Z1046,Z2063,Z3452,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1072 u117 117),Z2080,Z3462⟩,⟨(R u103 Z344 103),(R u82 Z1316 82),Z2272,Z3762⟩,⟨Z618,Z1500,(R u55 Z2600 55),Z3965⟩,⟨(R u80 Z822 80),(R u103 Z1790 103),Z3010,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z101 1),(R u55 Z1142 55),(R u34 Z2131 34),Z3572⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2329,Z3861⟩,⟨Z650,Z1529,Z2706,Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R Z3095 u59 59),Z4129⟩⟩,⟨⟨Z194,Z1210,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z518,Z1412,Z2362,(R Z3913 u117 117)⟩,⟨Z671,Z1552,Z2859,Z4035⟩,⟨Z940,(R u98 Z1936 98),Z3222,Z4151⟩⟩,⟨⟨Z261,Z1251,Z2252,Z3697⟩,⟨Z550,Z1444,(R u80 Z2474 80),Z3938⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R (R Z2934 u59 59) u61 61),Z4064⟩,⟨(R u82 Z998 82),Z2029,Z3339,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1087 18),Z2093,Z3488⟩,⟨(R u80 Z388 80),(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3794⟩,⟨Z622,Z1504,(R u55 Z2607 55),Z3974⟩,⟨(R u80 Z826 80),(R u34 Z1810 34),Z3017,Z4100⟩⟩,⟨⟨(R u65 Z115 65),Z1161,(R u98 Z2145 98),Z3579⟩,⟨(R u65 Z450 65),Z1381,Z2333,Z3868⟩,⟨Z654,Z1534,Z2753,(R Z4008 u117 117)⟩,⟨(R u82 Z906 82),Z1852,(R u123 Z3101 123),(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1217,(R u123 Z2212 123),Z3619⟩,⟨Z525,Z1423,Z2367,Z3921⟩,⟨(R Z697 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2897,Z4043⟩,⟨(R Z966 u115 115),(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),(R Z4155 u115 115)⟩⟩,⟨⟨Z302,Z1267,Z2256,Z3719⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),Z2499,Z3945⟩,⟨(R u80 Z807 80),(R u98 Z1731 98),(R Z2963 u125 125),(R Z4074 u117 117)⟩,⟨(R u82 Z1009 82),(R u103 Z2042 103),Z3417,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),Z2103,Z3495⟩,⟨(R u1 Z414 1),(R u82 Z1332 82),Z2309,Z3835⟩,⟨Z630,Z1512,Z2667,Z3979⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),(R u127 (R u123 Z3056 123) 127),(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3587⟩,⟨(R Z483 u2 2),Z1394,Z2343,Z3876⟩,⟨Z659,Z1539,(R Z2802 u117 117),Z4016⟩,⟨(R u82 Z912 82),(R u103 Z1893 103),(R Z3123 u128 128),(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1227,Z2224,Z3637⟩,⟨Z533,Z1432,Z2375,Z3926⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1646 80),(R (R Z2906 u119 119) u128 128),Z4048⟩,⟨(R u18 Z971 18),(R u103 Z1997 103),Z3318,(R Z4159 u117 117)⟩⟩,⟨⟨Z332,Z1282,Z2261,Z3735⟩,⟨Z563,Z1481,(R u34 (R u18 Z2551 18) 34),Z3952⟩,⟨(R u80 Z812 80),(R u98 Z1739 98),Z2990,Z4081⟩,⟨Z1023,(R u103 Z2047 103),Z3434,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u55 Z1133 55),Z2116,Z3521⟩,⟨(R u1 Z424 1),Z1349,(R Z2324 u111 111),Z3854⟩,⟨Z634,Z1520,Z2692,Z3988⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3071,Z4123⟩⟩,⟨⟨(R u65 Z130 65),Z1196,Z2166,Z3595⟩,⟨Z491,Z1401,Z2357,Z3897⟩,⟨Z665,Z1545,(R u63 (R u55 Z2815 55) 63),Z4027⟩,⟨Z922,(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),Z4145⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2233,Z3649⟩,⟨Z543,Z1438,(R (R Z2457 u16 16) u47 47),Z3932⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z4054⟩,⟨(R u18 Z983 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3327,Z4163⟩⟩,⟨⟨Z340,(R u18 Z1297 18),Z2267,Z3756⟩,⟨(R Z588 u16 16),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3960⟩,⟨(R u80 Z817 80),Z1746,Z3001,Z4090⟩,⟨Z1051,Z2064,Z3454,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1074 u117 117),Z2086,Z3463⟩,⟨(R u103 Z345 103),(R u82 Z1319 82),Z2274,Z3763⟩,⟨Z619,Z1501,(R u55 Z2601 55),Z3968⟩,⟨(R u80 Z823 80),(R Z1796 u115 115),Z3013,Z4096⟩⟩,⟨⟨(R u1 Z102 1),(R u55 Z1145 55),(R u34 Z2134 34),Z3574⟩,⟨(R u65 Z446 65),Z1369,Z2330,Z3863⟩,⟨Z651,Z1530,Z2710,(R Z4005 u115 115)⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4132⟩⟩,⟨⟨(R u1 Z195 1),Z1212,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z519,Z1413,Z2363,Z3916⟩,⟨(R Z693 u16 16),Z1606,(R u55 Z2865 55),Z4037⟩,⟨Z948,(R u98 Z1937 98),Z3223,Z4152⟩⟩,⟨⟨(R Z296 u66 66),Z1259,Z2253,Z3703⟩,⟨Z551,Z1447,(R u80 Z2476 80),Z3939⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u61 61),Z4066⟩,⟨(R u82 Z999 82),Z2031,Z3341,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),Z2094,Z3489⟩,⟨Z406,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3799⟩,⟨Z625,Z1506,Z2647,(R Z3975 u115 115)⟩,⟨(R u80 Z827 80),(R u34 Z1811 34),(R u127 (R u123 Z3045 123) 127),Z4102⟩⟩,⟨⟨(R u65 Z117 65),Z1167,(R u98 Z2148 98),Z3581⟩,⟨(R u65 Z452 65),(R u123 Z1382 123),Z2339,Z3873⟩,⟨Z656,Z1535,Z2762,Z4009⟩,⟨(R u82 Z907 82),Z1872,(R u123 Z3105 123),Z4137⟩⟩,⟨⟨(R u1 Z211 1),Z1218,(R u123 Z2216 123),Z3620⟩,⟨Z529,Z1424,Z2369,Z3923⟩,⟨(R u80 Z713 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2898,(R Z4044 u115 115)⟩,⟨(R Z967 u115 115),(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),(R Z4156 u115 115)⟩⟩,⟨⟨Z305,Z1268,Z2257,Z3722⟩,⟨Z560,(R (R Z1471 u31 31) u61 61),Z2511,Z3946⟩,⟨(R u80 Z809 80),(R u98 Z1732 98),Z2965,Z4075⟩,⟨(R u82 Z1011 82),(R u103 Z2043 103),Z3420,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1115 82),Z2109,Z3496⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),Z2311,Z3840⟩,⟨Z631,Z1513,Z2670,Z3982⟩,⟨(R u18 (R u1 Z836 1) 18),Z1824,(R u127 (R u123 Z3057 123) 127),(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3589⟩,⟨(R Z484 u2 2),Z1395,Z2344,Z3879⟩,⟨Z660,Z1540,(R Z2804 u117 117),Z4017⟩,⟨(R u82 Z914 82),(R Z1903 u117 117),Z3177,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1228,Z2228,Z3639⟩,⟨Z539,Z1433,Z2377,Z3927⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z4049⟩,⟨(R u18 Z972 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3321,(R Z4160 u117 117)⟩⟩,⟨⟨(R u103 Z333 103),Z1285,Z2262,Z3737⟩,⟨Z564,Z1490,(R u34 (R u18 Z2557 18) 34),(R Z3955 u115 115)⟩,⟨(R u80 Z813 80),(R u98 Z1740 98),Z2992,Z4082⟩,⟨Z1032,Z2051,Z3437,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1135,Z2117,Z3546⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3858⟩,⟨Z645,Z1525,(R Z2697 u115 115),Z3992⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4124⟩⟩,⟨⟨Z160,Z1199,Z2170,Z3596⟩,⟨Z495,Z1403,Z2358,Z3901⟩,⟨Z666,Z1546,(R u63 (R u55 Z2817 55) 63),(R Z4028 u115 115)⟩,⟨Z926,(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),Z4146⟩⟩,⟨⟨(R u65 Z238 65),Z1239,Z2240,Z3651⟩,⟨Z545,Z1439,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3934 u115 115)⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1669 1) 34),Z2912,Z4055⟩,⟨(R u18 Z985 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3328,Z4164⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1299 18),Z2268,Z3758⟩,⟨(R Z590 u16 16),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3961⟩,⟨(R u80 Z819 80),(R Z1769 u39 39),Z3003,(R Z4091 u115 115)⟩,⟨Z1052,Z2067,Z3456,Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),Z2089,Z3465⟩,⟨(R u103 Z346 103),(R u82 Z1322 82),Z2276,Z3764⟩,⟨Z620,Z1502,Z2604,Z3970⟩,⟨(R u80 Z824 80),Z1799,Z3015,Z4097⟩⟩,⟨⟨(R u1 Z103 1),Z1156,(R u34 Z2135 34),Z3575⟩,⟨(R u65 Z447 65),(R u123 Z1371 123),Z2331,Z3864⟩,⟨Z652,Z1532,(R u55 Z2713 55),(R Z4006 u115 115)⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u123 Z3099 123),Z4134⟩⟩,⟨⟨(R u1 Z205 1),Z1213,(R u123 Z2204 123),Z3616⟩,⟨Z522,Z1420,Z2364,Z3919⟩,⟨(R Z694 u16 16),Z1617,(R u55 Z2866 55),Z4039⟩,⟨Z949,(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1260,Z2254,Z3716⟩,⟨Z555,Z1452,(R u80 Z2479 80),Z3940⟩,⟨(R u80 Z805 80),(R u34 Z1719 34),(R u123 Z2941 123),Z4072⟩,⟨(R u82 Z1000 82),(R u103 Z2039 103),Z3385,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1107 82),Z2096,Z3491⟩,⟨(R u1 Z408 1),(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨Z627,Z1508,Z2652,(R Z3976 u117 117)⟩,⟨(R u80 Z828 80),(R u34 Z1812 34),(R u127 (R u123 Z3050 123) 127),Z4115⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3582⟩,⟨Z455,(R u123 Z1387 123),Z2341,Z3874⟩,⟨Z657,Z1536,Z2793,Z4012⟩,⟨(R u82 Z909 82),(R Z1875 u39 39),(R u123 Z3106 123),Z4139⟩⟩,⟨⟨(R u1 Z212 1),Z1223,(R Z2218 u111 111),Z3632⟩,⟨Z530,Z1425,Z2371,Z3924⟩,⟨Z722,Z1643,Z2901,(R Z4045 u117 117)⟩,⟨(R Z969 u115 115),(R u103 Z1985 103),(R Z3228 u125 125),(R Z4157 u115 115)⟩⟩,⟨⟨Z308,Z1273,Z2258,Z3724⟩,⟨Z561,(R (R Z1473 u31 31) u61 61),(R (R Z2537 u115 115) u117 117),Z3948⟩,⟨(R u80 Z810 80),(R u98 Z1735 98),Z2966,Z4077⟩,⟨(R u82 Z1012 82),(R u103 Z2045 103),Z3427,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1120 82),Z2112,Z3498⟩,⟨(R u1 Z421 1),Z1337,Z2320,Z3848⟩,⟨Z632,Z1514,Z2690,Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u127 (R u123 Z3063 123) 127),Z4120⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3591⟩,⟨Z486,Z1399,Z2345,Z3881⟩,⟨Z663,Z1541,(R u63 (R u55 Z2808 55) 63),Z4021⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1229,Z2229,Z3641⟩,⟨Z541,Z1436,Z2381,Z3929⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2908 u119 119),Z4050⟩,⟨(R u18 Z974 18),(R (R u103 Z2007 103) u119 119),Z3323,(R Z4161 u117 117)⟩⟩,⟨⟨(R u103 Z335 103),Z1288,Z2265,Z3739⟩,⟨Z565,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3956 u117 117)⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),Z2997,Z4084⟩,⟨Z1043,Z2054,Z3439,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1136 55),(R u34 Z2122 34),Z3553⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3859⟩,⟨Z646,Z1527,(R u55 Z2703 55),Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),(R Z4127 u115 115)⟩⟩,⟨⟨(R Z189 u66 66),Z1202,(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨Z498,Z1404,Z2359,Z3909⟩,⟨Z669,Z1547,(R u63 (R u55 Z2821 55) 63),(R Z4029 u117 117)⟩,⟨Z935,(R u34 Z1924 34),Z3220,Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1242,Z2242,Z3654⟩,⟨Z546,Z1440,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3935 u117 117)⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1689 65) 98),Z2922,(R Z4059 u115 115)⟩,⟨(R u18 Z986 18),Z2011,Z3333,Z4167⟩⟩,⟨⟨(R u103 Z342 103),(R u18 Z1302 18),Z2269,Z3759⟩,⟨(R u80 Z597 80),(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3962⟩,⟨(R u80 Z820 80),(R u103 Z1777 103),Z3004,(R Z4092 u115 115)⟩,⟨Z1063,Z2070,Z3458,Z1063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
