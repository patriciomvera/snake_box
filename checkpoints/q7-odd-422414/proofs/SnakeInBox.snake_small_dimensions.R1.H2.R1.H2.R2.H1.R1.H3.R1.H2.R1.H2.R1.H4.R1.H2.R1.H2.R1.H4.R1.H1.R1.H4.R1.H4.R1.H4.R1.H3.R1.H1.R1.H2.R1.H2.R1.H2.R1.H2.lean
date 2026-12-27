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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033171996) (lf 90119) (lf 90119)) (lf 15637749897) (lf 1486229663507824650) (lf 1666395641519816754)) (node (node (lf 9961448974183116652550) (lf 136351119769646) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030849681) (lf 120410819158163) (lf 139104597278908)) (node (node (lf 84023517546404981246148614) (lf 133055269191766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953558569) (lf 136904298930329) (lf 3326265)) (node (lf 10671579279) (lf 139101174472885) (lf 2007269) (lf 3309941))) (node (node (node (lf 1543626759) (lf 119857371365406) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 7315496973) (lf 68727597867093)) (node (node (lf 44533509398543) (lf 105565599039546) (lf 44533509398543) (lf 44533509398543)) (lf 92487031319405306755432466) (lf 6241820693) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 136354475212896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719513) (lf 120960977551514) (lf 3227973)) (node (lf 123158188458128) (lf 106115490054320) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 12886237248) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 13557612686) (lf 2039991)) (node (node (lf 3422773267) (lf 119859653066816) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 14564384979) (lf 3359007)) (node (node (lf 50029859659795) (lf 133057014022256) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272302936090) (lf 123709890978005) (lf 3211609)) (node (lf 1482925) (lf 1876169) (lf 68726792233005) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 132506252353737) (lf 16712016057)) (node (node (lf 10182981059645284720658) (lf 835651) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772796967) (lf 66526963769369) (lf 3244331)) (node (lf 981886983952621706) (lf 68723839311931) (lf 193520556802128) (lf 3309923)) (node (lf 783718705347707014) (lf 7047028807) (lf 7584194641) (lf 15369175064)))) (node (node (node (node (lf 1204359) (lf 16241279004) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 1794251) (lf 16443662547)) (node (node (lf 10671497359) (lf 12214362166) (lf 10671497359) (lf 10671497359)) (lf 132504104607889) (lf 8929206034056162730178) (lf 3187075)) (node (node (lf 87421443301511) (lf 14630559834) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136281) (lf 1794139) (lf 3506491)) (node (lf 12953313433) (lf 1135012671898681516) (lf 7047274567) (lf 3408249))) (node (node (node (lf 11208302727) (lf 10604036126) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 15906480331) (lf 139104933028083)) (node (node (lf 9731956873) (lf 119859250413626) (lf 9731956873) (lf 9731956873)) (lf 133603213615283) (lf 16443416787) (lf 3178773)) (node (node (lf 31337759285257) (lf 16107044965) (lf 31337759285257) (lf 31337759285257)) (lf 136902151184565) (lf 53332555817037) (lf 3293511)) (node (lf 811043) (lf 680003) (lf 1117020815994978472) (lf 86871082516496))) (node (node (node (lf 900812294652559497) (lf 14362632278) (lf 900812294652559497) (lf 900812294652559497)) (lf 11142049619144025096206) (lf 62128917192721) (lf 136355683942582)) (node (node (lf 12013707411) (lf 12885737536) (lf 12013707411) (lf 12013707411)) (lf 7852171285) (lf 14430134423) (lf 3490079)) (node (node (lf 50031738707979) (lf 138554706460786) (lf 50031738707979) (lf 50031738707979)) (lf 103916399583387) (lf 139103053766861) (lf 3490139)) (node (lf 1368103) (lf 1026937276964864194) (lf 16175177901) (lf 10200776728))) (node (node (node (lf 13624500363) (lf 102266258800686) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 1728595) (lf 2072701)) (node (node (lf 117110136316053) (lf 16241279043) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828630) (lf 136903762043093) (lf 3457327)) (node (lf 10478164980977407000588) (lf 68723570860077) (lf 15101305041) (lf 3244397)) (node (lf 3825606697) (lf 7047159881) (lf 7583965233) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 5436448843) (lf 16309313715)) (node (node (lf 11745222795) (lf 123157516910646) (lf 11745222795) (lf 11745222795)) (lf 1466419) (lf 8929206034056095482002) (lf 3285391)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023593) (lf 1558296054712582170) (lf 3408193)) (node (lf 15101075615) (lf 175926223011896) (lf 6913024039) (lf 3539321))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 15906480269) (lf 139104933028053)) (node (node (lf 7674638247921714299016) (lf 12483084346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 14832803989) (lf 3424537)) (node (node (lf 7969822186296669536392) (lf 16643981413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 51133398294557) (lf 3457357)) (node (lf 1859747) (lf 1728707) (lf 15235375275) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 15101206729) (lf 1693419988130267192)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 16443154611) (lf 53332287348821) (lf 3227941)) (node (lf 102815008776331) (lf 103366643826842) (lf 1135030266232520916) (lf 3375457)) (node (lf 56628540203047) (lf 12027736542807803314182) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 42333143965709) (lf 117659421818926) (lf 42333143965709) (lf 42333143965709)) (lf 91882494582086001678942224) (lf 50033618214931) (lf 1711436585663037500)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 12416639143) (lf 123709622509721) (lf 3277107)) (node (lf 17044242358287) (lf 68723839311917) (lf 1089996469384528034) (lf 3285391)) (node (lf 11879653543) (lf 15638012103) (lf 132506789224625) (lf 11677319196)))) (node (node (node (node (lf 873787397950750854) (lf 105563719991326) (lf 873787397950750854) (lf 873787397950750854)) (lf 6862972516324592599178) (lf 6241787981) (lf 68727597867123)) (node (node (lf 11745353871) (lf 131953610063926) (lf 11745353871) (lf 11745353871)) (lf 63225878470707) (lf 7852433491) (lf 3449251)) (node (node (lf 118208171532423) (lf 15369764960) (lf 118208171532423) (lf 118208171532423)) (lf 94300641436780481642561560) (lf 121510733373595) (lf 3522881)) (node (lf 15101075601) (lf 106115557171377) (lf 66527500755017) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 13624729743) (lf 9150688575524852891828)) (node (node (lf 3422724115) (lf 138550948364346) (lf 3422724115) (lf 3422724115)) (lf 8929043885775664726162) (lf 12617969311018801217558) (lf 3375389)) (node (node (lf 50029725442067) (lf 16107044966) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 68725987057749) (lf 3408215)) (node (lf 1482915) (lf 1646787) (lf 15839346858) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 15101206673) (lf 16712114409)) (node (node (lf 7748434236364146507923) (lf 14631329882) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 66526426882121) (lf 3211559)) (node (lf 120409073868939) (lf 1548349) (lf 1843297) (lf 3490145)) (node (lf 96218610196615) (lf 963880284776317062) (lf 843823) (lf 13087473688))) (node (node (node (lf 17043571204103) (lf 15369355310) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 120410953392339) (lf 139104664395965)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 123709622493337) (lf 3424567)) (node (lf 157232243359758) (lf 106115557187757) (lf 958565) (lf 3391859)) (node (lf 12416589993) (lf 14027399305) (lf 132506722107568) (lf 548892))))) (node (node (node (node (node (lf 155655) (lf 1875996) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 14698520779) (lf 1666395641519685682)) (node (node (lf 9731956875) (lf 138550143057966) (lf 9731956875) (lf 9731956875)) (lf 132504104607917) (lf 133605361377491) (lf 139104060407996)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558553) (lf 136903761928345) (lf 3359035)) (node (lf 10671546511) (lf 139101174472877) (lf 7047274595) (lf 3342709))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 100344827939109294114947084) (lf 68727597867061)) (node (node (lf 44533509398541) (lf 12482797626) (lf 44533509398541) (lf 44533509398541)) (lf 102816619602099) (lf 7852433429) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 138553498501216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 120410617757850) (lf 3260741)) (node (lf 319523) (lf 1597507) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 3154468903) (lf 1712209) (lf 1990871)) (node (node (lf 5570256915) (lf 123158187999296) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 14564384967) (lf 3408159)) (node (node (lf 32437673615371) (lf 136355548954736) (lf 32437673615371) (lf 32437673615371)) (lf 1414162721943142426) (lf 123709890977997) (lf 3359067)) (node (lf 1876141) (lf 1745101) (lf 13429734148748914294828) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 16912449571) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 132505178546321) (lf 136905641238745)) (node (node (lf 10182981059645553156114) (lf 1597542) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772698647) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 981886983751221386) (lf 33539064504349) (lf 193520556769360) (lf 3342691)) (node (lf 819747502366670982) (lf 5973352521) (lf 7584194609) (lf 10201382936)))) (node (node (node (node (lf 1335431) (lf 16643981340) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 14698504331) (lf 16443662515)) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (lf 7084346957107568115856) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 100615985504407) (lf 15369715802) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 1558296054712647754) (lf 3522875)) (node (lf 15100797081) (lf 1581121) (lf 7047274535) (lf 3424633))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 14832771277) (lf 139104664576213)) (node (node (lf 11879456911) (lf 123157785346106) (lf 11879456911) (lf 11879456911)) (lf 133602810945683) (lf 14832836821) (lf 3277077)) (node (node (lf 48932092846101) (lf 16108003440) (lf 48932092846101) (lf 48932092846101)) (lf 136901614280857) (lf 68725987057755) (lf 3342663)) (node (lf 1368227) (lf 811075) (lf 15906660555) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 14630469667) (lf 1006739467) (lf 1006739467)) (lf 97318524510375) (lf 15101206733) (lf 2039929)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 12416622771) (lf 14430036119) (lf 3522847)) (node (node (lf 85232590957988797898440714) (lf 138555109113976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 102816351084699) (lf 139103322218709) (lf 3539291)) (node (lf 30239724216359) (lf 1630279) (lf 16980484301) (lf 86871619387416))) (node (node (node (lf 7453250302387237781643) (lf 105564793733166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 50033618231379) (lf 68727329366077)) (node (node (lf 116558434312338) (lf 16241942642) (lf 116558434312338) (lf 116558434312338)) (lf 1396146674501730326) (lf 119311441764505) (lf 3211569)) (node (lf 10478164998020038606868) (lf 68723570860061) (lf 15101272273) (lf 3309933)) (node (lf 7046832169) (lf 7047028745) (lf 132507057856721) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 95668115193886) (lf 1597579) (lf 1597579)) (lf 12550791339) (lf 6241755211) (lf 16309182643)) (node (node (lf 96217938911367) (lf 12214640694) (lf 96217938911367) (lf 96217938911367)) (lf 32439284441139) (lf 1744981) (lf 3293443)) (node (node (lf 100615985488019) (lf 136354072559706) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023577) (lf 1558295504352788506) (lf 3440961)) (node (lf 12953264273) (lf 175926223011888) (lf 6912794663) (lf 3187075))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 14027415751) (lf 139104933028021)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 9003002018649834406036) (lf 3490073)) (node (node (lf 1269787) (lf 16644874360) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 68725718605901) (lf 3162451)) (node (lf 368681) (lf 1859779) (lf 15839543498) (lf 105562780467216))) (node (node (node (lf 2885804043) (lf 835619) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 16174948553) (lf 1693419988130136120)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 12685090997) (lf 53332287348809) (lf 3260709)) (node (lf 120407194820747) (lf 103366643761306) (lf 1135030266232520908) (lf 3408225)) (node (lf 56628540137479) (lf 14430052551) (lf 9298240007367613317292) (lf 102264782405656))) (node (node (node (lf 112161729912970) (lf 119858445107246) (lf 112161729912970) (lf 112161729912970)) (lf 106114751783085) (lf 63228026183699) (lf 1711436585662906428)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 136903762043081) (lf 3309875)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 827491) (lf 3309935)) (node (lf 12416524455) (lf 13490512009) (lf 132506990739664) (lf 12214255644)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 7315529805) (lf 66528306159701)) (node (node (lf 6420178585566483398790) (lf 133053121708086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225610002451) (lf 6241853525) (lf 3482023)) (node (node (lf 118209782210711) (lf 15033221216) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719541) (lf 120410684874907) (lf 3547567)) (node (lf 105563720712336) (lf 12953559225) (lf 66527500754985) (lf 3416479))) (node (node (node (lf 1122313) (lf 12482723875) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 13960298694) (lf 9298262528114529304756)) (node (node (lf 5570207763) (lf 12885450816) (lf 5570207763) (lf 5570207763)) (lf 8929061900174174208146) (lf 1540279456911474710) (lf 3391773)) (node (node (lf 50029725442059) (lf 16241279078) (lf 50029725442059) (lf 50029725442059)) (lf 33539064487963) (lf 68725987057741) (lf 3424599)) (node (lf 1417385) (lf 1679555) (lf 129757540335786) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 16241279011) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 16174948497) (lf 16712114393)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 66526426882073) (lf 3326247)) (node (lf 837756402512576650) (lf 35738222026805) (lf 53332555800657) (lf 3514795)) (node (lf 100616656707719) (lf 1646665) (lf 201218144911406) (lf 117657945423896))) (node (node (node (lf 25840603766799) (lf 11677777966) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 133605092925651) (lf 139104127525053)) (node (node (lf 30238650327047) (lf 15369683030) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 136903762026649) (lf 3506487)) (node (lf 157232243326990) (lf 139101174472891) (lf 1876195) (lf 3424627)) (node (lf 11879653513) (lf 15638143177) (lf 1990771) (lf 1597468))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 835612) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 1679563) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 9150593986187843240136) (lf 3391803)) (node (lf 87421510402190) (lf 864795044787683500) (lf 57731273482311) (lf 3252619))) (node (node (node (lf 4764917767) (lf 10604027934) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 14027432139) (lf 112434676543674628493180980)) (node (node (lf 10035389090457605750792) (lf 13087752250) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617462112403) (lf 14564368595) (lf 3457297)) (node (node (lf 1253401) (lf 835685) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 1810525) (lf 3293509)) (node (lf 352291) (lf 581699) (lf 1117024664621449384) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 1597603) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468879) (lf 53331750395921) (lf 1990839)) (node (node (lf 5570453523) (lf 12885729344) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 14430134471) (lf 3440927)) (node (node (lf 50029859659787) (lf 138554572243056) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648939) (lf 139103322218715) (lf 3391835)) (node (lf 1876149) (lf 1876173) (lf 16980517101) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 132506252353681) (lf 136904835801273)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 103972048137830297449857048) (lf 3326251)) (node (lf 8043618172539877081226) (lf 68723570860085) (lf 1585320401323098192) (lf 3211625)) (node (lf 1384489) (lf 7047094345) (lf 7584161873) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 16912449564) (lf 1597575) (lf 1597575)) (lf 11745468587) (lf 1663115) (lf 134706483716275)) (node (node (lf 96217938911371) (lf 117659958689846) (lf 96217938911371) (lf 96217938911371)) (lf 8855234388183685070992) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 118208171548823) (lf 14630568026) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023605) (lf 12765561280206010400794) (lf 3350935)) (node (lf 12953313425) (lf 35738222010417) (lf 57731273252903) (lf 3449251))) (node (node (node (lf 10134610055) (lf 133051511095326) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 15906513101) (lf 139104664576181)) (node (node (lf 114910844559501) (lf 12483076154) (lf 114910844559501) (lf 114910844559501)) (lf 102816619585683) (lf 16443449557) (lf 3211543)) (node (node (lf 10330573028832560988180) (lf 16241279077) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106115288604825) (lf 53332555816989) (lf 3162443)) (node (lf 1400995) (lf 1630403) (lf 15906660523) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 14631067738) (lf 2885787659) (lf 2885787659)) (lf 97318524510351) (lf 16174948557) (lf 66528305946681)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 12685058227) (lf 972895731106496662) (lf 3178789)) (node (lf 102815008776339) (lf 846779546229620890) (lf 139103322218701) (lf 3244381)) (node (lf 56628540153895) (lf 56630687899719) (lf 16980484269) (lf 10939990040))) (node (node (node (lf 15944059559947) (lf 11677491246) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 63228026200147) (lf 68727329235005)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 123709622509769) (lf 3162419)) (node (lf 10478164998020038606860) (lf 68723839311925) (lf 123709823844560) (lf 3342701)) (node (lf 7046766601) (lf 14027399367) (lf 132507057856689) (lf 10603446300)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 11745452171) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 10671480967) (lf 15369420854) (lf 10671480967) (lf 10671480967)) (lf 63225878454323) (lf 5973385299) (lf 3326211)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 66524279021593) (lf 121510733439179) (lf 3473729)) (node (lf 15100747921) (lf 175926222979120) (lf 1908841) (lf 3219847))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 14027415695) (lf 139104664330421)) (node (node (lf 1543675923) (lf 133053390143546) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 1761367) (lf 3522841)) (node (node (lf 32437673631771) (lf 16912449637) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 51133398229021) (lf 3293523)) (node (lf 10773348927599370633250) (lf 630857) (lf 15839543466) (lf 13087408144))) (node (node (node (lf 5033287691) (lf 1335398) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 14027399313) (lf 13872496542763149099064)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 66526963769431) (lf 3309861)) (node (lf 120409073901723) (lf 846779546229620890) (lf 1135028616763703500) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 13490512007) (lf 925799) (lf 105563317338136))) (node (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 119861129461846) (lf 47832447000599) (lf 47832447000599)) (lf 12282388631) (lf 119311441666201) (lf 3359031)) (node (lf 1288046537603203086) (lf 68723570745373) (lf 860261) (lf 3482023)) (node (lf 11342766217) (lf 14564335817) (lf 132506990739632) (lf 12482723868)))) (node (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 5436448781) (lf 68727329415253)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 7852466261) (lf 3514795)) (node (node (lf 118209782145159) (lf 131956428636256) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 120960977617098) (lf 3178821)) (node (lf 123155906756752) (lf 12953559217) (lf 108807456308923179341512744) (lf 3441021))) (node (node (node (lf 22541129293831) (lf 12483584058) (lf 22541129293831) (lf 22541129293831)) (lf 26941189316623) (lf 13960298638) (lf 2040051)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 1540279456911376406) (lf 3490077)) (node (node (lf 50031738724379) (lf 16643981414) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 68725987057693) (lf 3490135)) (node (lf 1482921) (lf 1679561) (lf 15168258218) (lf 15369109520))) (node (node (node (lf 13624254603) (lf 16241680498) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 132506252353741) (lf 16712114361)) (node (node (lf 15944596496403) (lf 15033983072) (lf 15944596496403) (lf 15944596496403)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3424553)) (node (lf 981871590588432522) (lf 35738222026797) (lf 1585320401323098192) (lf 3539297)) (node (lf 100617059360903) (lf 5436416071) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 25840603750411) (lf 131953073193006) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783057) (lf 118211795902611) (lf 139104597410012)) (node (node (lf 47830836371463) (lf 14362132566) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558581) (lf 136904298930377) (lf 3522871)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 1908965) (lf 3506547)) (node (lf 15637815465) (lf 15638012041) (lf 64329148424243) (lf 14362001436))))) (node (node (node (node (node (lf 1138823) (lf 16107044892) (lf 1138823) (lf 1138823)) (lf 10994466657705893576714) (lf 14698520779) (lf 16443662563)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (lf 132503030800529) (lf 133605361344659) (lf 3162371)) (node (node (lf 118207768879251) (lf 123159932829786) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 9150593986187843141784) (lf 3440955)) (node (lf 10671562897) (lf 1135011022429913260) (lf 57731273482279) (lf 3375481))) (node (node (node (lf 4765048839) (lf 15369224222) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 14832738507) (lf 112434676557187076642734132)) (node (node (lf 10035389090457605734408) (lf 117660227125306) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 102816485367955) (lf 14832804051) (lf 3522833)) (node (node (lf 48932092846103) (lf 1876070) (lf 48932092846103) (lf 48932092846103)) (lf 106115288703129) (lf 53332555817045) (lf 3342661)) (node (lf 417827) (lf 614467) (lf 1080992018976014504) (lf 9663905808))) (node (node (node (lf 900812294652502150) (lf 14362001443) (lf 900812294652502150) (lf 900812294652502150)) (lf 3154436111) (lf 62128917192777) (lf 1761463)) (node (node (lf 10403094675) (lf 15369502784) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 118211661586583) (lf 3473695)) (node (node (lf 50031738740763) (lf 136355683172466) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 139103053766869) (lf 3440987)) (node (lf 1026919682631073954) (lf 1876181) (lf 16175177933) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 100067235512366) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828646) (lf 123709622509781) (lf 3359023)) (node (lf 10478020865789331144716) (lf 33539064438813) (lf 15101305049) (lf 3342697)) (node (lf 3288670247) (lf 5436416009) (lf 7584161841) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 12550774955) (lf 14698504331) (lf 16309313747)) (node (node (lf 10671480971) (lf 119858981978166) (lf 10671480971) (lf 10671480971)) (lf 8855301943827363070096) (lf 8929206032956583854226) (lf 3260675)) (node (node (lf 100615582834823) (lf 131956025983066) (lf 100615582834823) (lf 100615582834823)) (lf 66524279119897) (lf 1558296054712647706) (lf 3375425)) (node (lf 15100797073) (lf 1441187618913452080) (lf 6913024071) (lf 3506553))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 15906611405) (lf 134706483601589)) (node (node (lf 14027202705) (lf 15369453626) (lf 14027202705) (lf 14027202705)) (lf 133603213631667) (lf 16443482325) (lf 3375385)) (node (node (lf 10330573028832560988168) (lf 16242221170) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136902151184553) (lf 68725718605909) (lf 3342667)) (node (lf 1466531) (lf 1663171) (lf 15906463915) (lf 100065222246416))) (node (node (node (lf 5033271307) (lf 15033172003) (lf 5033271307) (lf 5033271307)) (lf 97318524477583) (lf 14027432081) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 12148170901) (lf 1777753) (lf 3195173)) (node (lf 120407194820755) (lf 103366643826858) (lf 1008927827197329612) (lf 3318163)) (node (lf 30239724199943) (lf 56630687883271) (lf 139104396091597) (lf 95667712540696))) (node (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 63228026216531) (lf 1711436585663037532)) (node (node (lf 17044108140563) (lf 16644595832) (lf 17044108140563) (lf 17044108140563)) (lf 12416639155) (lf 136904298930391) (lf 3195187)) (node (lf 1302559) (lf 35738221912093) (lf 13060754226330580041762) (lf 3211631)) (node (lf 89464347826477860678582280) (lf 14564270279) (lf 132507057660081) (lf 1335324)))) (node (node (node (node (lf 1597587) (lf 102265185058846) (lf 1597587) (lf 1597587)) (lf 12550758539) (lf 5167996941) (lf 2007157)) (node (node (lf 11745222791) (lf 12214648886) (lf 11745222791) (lf 11745222791)) (lf 32439284424723) (lf 6241820755) (lf 3350935)) (node (node (lf 100615985488007) (lf 15033213024) (lf 100615985488007) (lf 100615985488007)) (lf 94300641405253634983526424) (lf 121510733439131) (lf 3506497)) (node (lf 15101075609) (lf 1441187618913452080) (lf 66528037642343) (lf 3375485))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14027382927) (lf 9298276040563618513076)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (lf 8929061901273753084066) (lf 1540279456911474758) (lf 3244315)) (node (node (lf 50029859676187) (lf 16913309820) (lf 50029859676187) (lf 50029859676187)) (lf 9150418326558640242840) (lf 68725718605853) (lf 3359063)) (node (lf 1417379) (lf 11953940565911115726914) (lf 129757540335786) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 16175079633) (lf 1693419987324829752)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 53332287348761) (lf 3326245)) (node (lf 120409073868947) (lf 102816283967642) (lf 1135030266232471756) (lf 3473761)) (node (lf 100617059377319) (lf 14430036103) (lf 925743) (lf 10201096216))) (node (node (node (lf 17043571204107) (lf 11677769774) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783081) (lf 102158438002440724053245970) (lf 139104664527037)) (node (node (lf 30238650327059) (lf 123159664394326) (lf 30238650327059) (lf 30238650327059)) (lf 12282290327) (lf 136904298930389) (lf 3408183)) (node (lf 157232243359766) (lf 106115557187765) (lf 893029) (lf 3359091)) (node (lf 15637749927) (lf 15638077641) (lf 132506990543024) (lf 12885426204)))) (node (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 7315628109) (lf 68727329415221)) (node (node (lf 26939175854093) (lf 138550679928886) (lf 26939175854093) (lf 26939175854093)) (lf 92487031301390908245950482) (lf 5973385237) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 133055940280416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 120960977617050) (lf 3195205)) (node (lf 123158188507280) (lf 12953526449) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 12885426211) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 13960265870) (lf 2040023)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 1540278906820018198) (lf 3522845)) (node (node (lf 32437673615379) (lf 16912449638) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 105180088500219139439820828) (lf 3539287)) (node (lf 1876137) (lf 1745097) (lf 1941613) (lf 9664512016))) (node (node (node (lf 10403045515) (lf 16643981347) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 132505178579089) (lf 16712016089)) (node (node (lf 46731190542357) (lf 1876163) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 66526963769417) (lf 3457321)) (node (lf 981886983952621714) (lf 35738222026781) (lf 193520556802136) (lf 3195235)) (node (lf 819750800968704162) (lf 5973286983) (lf 7584194665) (lf 123155503644696))) (node (node (node (lf 25840603750407) (lf 133052584837166) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607919) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 123709622395033) (lf 3211577)) (node (lf 10671579287) (lf 139100906021037) (lf 1941733) (lf 3539315)) (node (lf 15637881001) (lf 1663051) (lf 1666395641519816786) (lf 14630469660))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x996132826f10d5 0x9943d682630f65 0x21ec04587be84cb 0xf224a6c5d50bae) (w 0xfb421e494f87ea 0x175c43d49518882 0x176443e49539272 0x1b024a9c9530baa)) (q (w 0x255e38789558f46 0x13843f1495982ee 0x25763d1870e92b7 0x5dc4afc9570725) (w 0x247427087e492c3 0x51c0bb49639286 0x244c41788b712cb 0x25a6030809a92cf))) (q (q (w 0x10f24b5c0cd06a1 0x1c624b6c08b089e 0x25be1ca87198d3e 0x256e49e895b1235) (w 0x1b241ca869d0e2d 0x25ce3c6878a92e3 0xe5432889758e26 0x25e60a388aa92ef)) (q (w 0x1b2c329869f0f21 0x25f62ea891a92f7 0x1b9a27ac4f50791 0x1e343aa46e78f46) (w 0x158c4c0c78b12ff 0x20a24c2c6531307 0x165c32749878baa 0x24340a388b09313)))) (q (q (q (w 0x26364aa87509317 0x1e1a4c7c5d51055 0x26342b149918f46 0x26562ea89429327) (w 0x1d444cbc7a30e05 0x1efa4cdc3411333 0x1ea24cec9390892 0x1b524cfc82b0892)) (q (w 0x26860da87250e9e 0x25d41ca49a3876e 0x264c0bb49a58ca6 0x25f64be891c934f) (w 0x1bd24d4c5d511f9 0x102428e49919322 0xebc1d985b29357 0x26be212894e935b))) (q (q (w 0x11541e449b1887e 0x1d442b14455889e 0x26d62ea893c9367 0x1a7c36549b79286) (w 0x26ee10982589373 0x26f648785d51219 0xd3a4dfc13306a5 0x14b440349c1855e)) (q (w 0x1dd436349c3921e 0xf2c22049c58dd2 0x272607f8964938f 0x205a4e5c35f100d) (w 0x22ca4e6c8130426 0x158a4e7c8b10baa 0x175446449d18892 0x51c0bc49d39196))))) (q (q (q (q (w 0x26c64d8844093ab 0x135447a852d0ff9 0x624ebc5630ac2 0x10fa4ecc1af0566) (w 0x1e4c37649db88b2 0x6d414f86cd13bb 0x278608d818493bf 0x16a24f1c30505cd)) (q (w 0x11341e449e587e2 0x3c40bd49e787da 0x8b4117867e93d3 0x27b64cb870e93d7) (w 0x27be1b08391067a 0x23424f8c6c502f5 0x27ce46088c30a8a 0x17ca4fac5c50be5))) (q (q (w 0x17142d949f788ae 0xe4c4ab817a93f3 0x27f619381c693f7 0x27fe35587710e45) (w 0x28063cc879b0ea5 0x212400c4a038ac2 0x2644334a0591aa 0x28263508796940f)) (q (w 0x1c5c505c75b0eb1 0x1be2507c561141b 0x284617586998d32 0x1582504ca090d81) (w 0x28560ba8a13931a 0x285e3cc879b0e21 0x1e8c3a14a198726 0x1c2250ec7511437)))) (q (q (q (w 0x1e6c3824a1f8d3a 0x1d22510c6c30e0b 0x213400c4a1f943e 0x286c3cb484d91b2) (w 0x289650783929447 0x289e43288f30031 0x210645e88410031 0x214642888dd0031)) (q (w 0x20f6452883d0031 0x6d435587710da5 0x27fc0704a2981c2 0x11441e449ff876e) (w 0x152c1e44a2b8a86 0xcb44fe4a2d8a9a 0x13d627584f493fb 0x1ba2517ca0d0725))) (q (q (w 0x23c428469b8d36 0x28c604c88748dd3 0x57e0b0800f02bd 0x56a0b0c44b0791) (w 0x62519c013002e 0x147251ac14f02a6 0x1bd251bc3af0762 0x25d43294a398f46)) (q (w 0x28f651c870e9477 0x1a7437d4a3f85d6 0x290e36482eb1483 0x29162bf85810cf9) (w 0x1b14523c78d0e75 0x1cda525c4bd1493 0x1a643624a4d8f46 0x29460668122949f)))))) (q (q (q (q (q (w 0x20e644588390031 0x22fc44683051205 0x29562a483c894a7 0x224444684d51139) (w 0x2966526875094af 0x1e6252dc561097a 0x1a743644a5d8f36 0x1b264ae87368d3b)) (q (w 0x224446183051241 0x1bfc3ca86ce94bf 0x9dc0e346ff836a 0x23ec424887106ee) (w 0x27f2530c231114e 0xde41bd893710ca 0x299604c825494c7 0x1b4c15086910de1))) (q (q (w 0x23ec42481c68d23 0x212638e83b68da7 0x299e0d681af069d 0x29a62bf85810cfd) (w 0x71a4feca6713fa 0x27f4432c93710ca 0x1b5a4fec327065a 0x268234bc1b50d2e)) (q (w 0x12f236bc3b7058a 0x8ac1a749a18e6e 0xd42533c3790742 0x1941a74a6b86f6) (w 0x29be047884094db 0x612538c21304a5 0x16e2539c151011a 0x2640c24a758426)))) (q (q (q (w 0x29e613f83a094ef 0x1d1237bc7050ded 0x29f639c8a7b8f36 0xf4c21f4a7f8a1e) (w 0x2a0e237850e9503 0x2a16441827f1289 0x1be637c878d13e1 0x10fc21d80630135)) (q (w 0x2a1e1d683d893e3 0x21c4544ca4b02f5 0x17544734a8b9026 0x11bc4864a8d91c6) (w 0x2032548c93b151f 0x2012549c36106be 0x22d254ac8b106be 0x220a54bc80906be))) (q (q (w 0x5ea54cc7f106e6 0x1bfc18b4a9b92e2 0x21bc00c43179262 0x4dc48346ff906a) (w 0x84412a4a9d9002 0x279c2fc4a9f8122 0x7860d581e093cf 0x17dc2fa83f70b51)) (q (w 0x75c13b82569543 0x20a409a88049547 0xa8c1a74aa59162 0x17e2554c377154f) (w 0x2202555c3f507f6 0x241a556c87109aa 0x2abe40089230a6e 0x2ac611682350b71))))) (q (q (q (q (w 0x2ace2bf842d0ba5 0x2ad61df83c308cd 0x1c0e35087030681 0x2ade0dd81c1066d) (w 0x1dea55cc2610729 0x2aee383877b8f1a 0xe23bbc7a30eed 0x285c1c8403987ae)) (q (w 0x10e427a84cc957b 0x121408385230806 0x2b061eb8440957f 0x10fa2b2c9810ac9) (w 0x190c4a04ac38886 0x190c49d4ac591fe 0xb4c1a84ac791fa 0x29743c44ac98596))) (q (q (w 0xe42565c6510cde 0x27b419f4acd8e1e 0x2b463c98686959f 0x2b4e0da80050d9a) (w 0x194a56ac5950ca1 0x1384329461b8c36 0x2b6621a85f895af 0x1de256dc619105d)) (q (w 0x96c2fb47798f36 0x62418487de95bb 0x2b7e16f892114be 0x23f2570c1890fb5) (w 0x2b9649e8ae38c7e 0x240256dcadb1061 0x240a573c63d0c7e 0x2ba657389470c86)))) (q (q (q (w 0x2bae44686451201 0x2bac32386431135 0x1a24343800495d7 0x10f41f68a868d0f) (w 0x1c20586898882 0xc2414c8ae895db 0xba2577c2eb05da 0x10fa578c6a10dea)) (q (w 0x18643014af3806a 0xcf437b82ec95eb 0xbac4c8865695ef 0x2be625385569323) (w 0x2bee0d581ad04b1 0x2bf618183050fd1 0x77a57fc9ed0681 0xfe402441df8356))) (q (q (w 0xe8201cc1df0072 0x6ec0de8285070e 0x219c182886a8093 0x2c0622983c883bf) (w 0x11e4217843b0ba6 0x2c0e2918521098a 0x2b5a34fc69f0e15 0x13842b2870b8612)) (q (w 0x6c42bd85708acb 0x2c164cb879695af 0x16f2583c53d0cdd 0x1102584c06500ce) (w 0x8bc5814b0b8812 0x2b5c20485bd0b66 0x18c2de4b038c86 0xc141ca4b0d80c2))))))) (q (q (q (q (q (q (w 0x2c464c08656961f 0x1802589c5c50b69 0x81412c4b158c2e 0xdc12b4b178392) (w 0x1a0c257854e9633 0x2c7610982549637 0xb9a58dcb1b0cfd 0x171433e4b1f8dee)) (q (w 0x2c8e18288189643 0x2c96320863f1119 0x2c9e45e830511dd 0x15c2594c2990c09) (w 0x19142b84b2b8c7a 0x29562a38a54965b 0x12142914b2f8a3a 0x28f41744b3182ae))) (q (q (w 0x41c2664b338722 0x1a0259ac01709ea 0x185c3404b3785a2 0xeb41e98a549673) (w 0xcf259dc4410a3a 0x95259ecaef0dee 0x95259fc22f0466 0x9525a0c22d0462)) (q (w 0xcc0f14b4383e2 0x2d1612a825903e2 0x2b825a3c299067d 0x2b8616f8a530612) (w 0x151c5a4c47f0a39 0x2d36254848c9697 0x10fa5a7c31f0741 0x61c3db4b5188a6)))) (q (q (q (w 0x2d562df85f296a7 0x148a5abc4af0d05 0x1cca5acc3af0762 0x1cb2399c71d0f26) (w 0x65c3e54b5b8f26 0x28ae2a08a2a96bb 0x1bfa5afc4570ad9 0x95a5b0c0950132)) (q (w 0x165432b4b6384b6 0x2d9e1bd868096cb 0x2da61f983f10405 0x99443e82610f81) (w 0x2dae18488ce84cb 0x2db604a80330309 0x148a5b7c51b0309 0x150c1e444838906))) (q (q (w 0x2dce2a1851c96e3 0xf225bac36b0fed 0x26421e4b778956 0x2dee1e9843a96f3) (w 0xa3a537c09514dd 0x7f42d44b7d8382 0xf225bfc5f30bee 0x13b41e44b81895a)) (q (w 0x8c41c24b8389ce 0x2e1e22b85f6970b 0x2b725c4c4fd0791 0x129c1e44b8b8b7e) (w 0x2dc62a08b70971b 0x18645c7c4db0ca5 0x58622881609723 0x10ea5c9c0990881))))) (q (q (q (q (w 0x1f3400c4b9588ae 0x1e5c33a47cd8fb2 0x2b4438e46a18d42 0xf22568c3b7000a) (w 0x12b433e4b9788c2 0x23d409e87fc9733 0x28be517855e9737 0x15462a883c30aa5)) (q (w 0x154e2a484070a41 0xe525cec4090875 0x22040ef82e9147a 0x1eba5cfc86710d6) (w 0xa825d0c86700f6 0x1bb4174812d01ba 0x1e343c986f50d62 0x1c3c38986cd0f46))) (q (q (w 0xdcc3118391036a 0x1a440da46ed8c32 0x2e8e52484ba8d23 0x128c21082291345) (w 0x19cc33a830d0622 0x1e5c1c8816b02da 0x157a5d2c70f0d72 0x14940bb8ba7931a)) (q (w 0x2eae07981769753 0x1b0a5d6c36b0681 0x28840bc4baf8f36 0x2ece1b0833f1763) (w 0x2ed601f8315025d 0x2e922b8c6430ae1 0xd025d2c373026e 0x4d45d58bb79442)))) (q (q (q (w 0x1be637c82e89773 0xe425ddc3730721 0x1a843a14a3b9476 0x16c41ab46a18a16) (w 0x17d25dec1550a46 0x29642b14bbf850a 0x1d125e1c4bd1783 0x14444b28745975e)) (q (w 0x1cb42004baf828e 0x1c761db871d0f26 0x2b42396c41100aa 0xf22235c47108d6) (w 0x17e23c9c4ff09f2 0x195c5e2c25b0b2a 0x2e225e3c313072a 0x11745cb4b8989ee))) (q (q (w 0xb4416c834e972f 0x264e4c981789793 0x195a5e5c13502ed 0x260e2cb84e11306) (w 0x9625e6c52b0a21 0x17c21e4b439686 0x28742af4bcf80ce 0x1df25e9c50f17a3)) (q (w 0x2f563a485ff0eb6 0x100434a870d0e5d 0x172c2d94bd7800a 0xe425edc40517b3) (w 0x1cf25eec86b03be 0x293c1744a419482 0x220a5f0c17717bf 0x3d43e74be38b8a)))))) (q (q (q (q (q (w 0x25fc2af4be589f6 0x164c176497f8e76 0x1d643ad86fb17cf 0x116c4a94be981fe) (w 0x2fb6524817a97d7 0x292c0bb4bef8976 0x1f3a5f8c0ff1497 0x7c40f04bf38312)) (q (w 0x2fde5f1895297eb 0x1e8c3a8855f0a56 0x157a360c9650d82 0x1e663cc879b0ea6) (w 0x2fee2958bf98cde 0x2ff64ec822f0431 0x1b0640986c110d1 0x26825ffc52d0fe1))) (q (q (w 0x26863a88be90f46 0x185c3158bfb1105 0x3fc4d0855e97d3 0x300607481309343) (w 0x1fc2393c727076d 0x17144a94c0386d6 0x19442c582ea980b 0x30260478184980f)) (q (w 0x1582605ca170ce9 0x28043374c0d8886 0x220c295855d181f 0x2ff2608c6170c56) (w 0x2ff630885bd00c2 0x26c02f83570d81 0x1b0640980ff17d6 0xd3c601cc0310d1)))) (q (q (q (w 0x1e7c33a83591827 0x14ac2ae87590eb6 0x22423385c51106 0x2ff430a85ad0d82) (w 0x2ab4608864510ce 0xf0c2df88350ab2 0x10ec221844110e2 0x1b0631e886f07b2)) (q (w 0x254a5fec3090cad 0xf643608875172a 0x1b06439886f0c86 0x1fc2608c75b0e79) (w 0x62c0904c158a6e 0x30664cc8560982f 0x306e19f8b050ce9 0x219c55680ff1751))) (q (q (w 0x190c43886450c7a 0x4cc409854110ea 0x1b042918a350a3a 0x2fa2360c86f106a) (w 0x115c4a94a358b7e 0x21d45f4c56d1753 0x12bc2568873146a 0x2eec29b8c0a946b)) (q (w 0x21ac0ef87f11532 0x136c43a87cf032e 0x18ac4418a35155a 0x190c43886450b7e) (w 0x28d6439863d1102 0x1d7460ec7191775 0x21ac0ef87f1183f 0x204a610c1890abe))))) (q (q (q (q (w 0x219c43d8c211342 0x21c4322852b0522 0x2fdc31e88810c86 0x21d431e86430a0e) (w 0x3242a884b28a0f 0x20d4334840d0032 0x16ac51a861510de 0x1854439850717ee)) (q (w 0x141e36085ab146a 0x21aa2a8c71b0df9 0x6443878787178e 0x1be437a88130f46) (w 0x1f3c07a830905d2 0x4f460d46fd89f2 0x12cc29287f106d6 0x32443480750dfa))) (q (q (w 0x115c00c89d9087e 0x21bc41a8953081a 0x2204321887110ce 0x191430a82910c7a) (w 0xf642df850717ee 0x28d4321887310de 0x26a283c6c10b56 0x115c21f818b032a)) (q (w 0x21d43e78953081a 0x1b042838aad09b6 0x21bc32183d910e2 0x1b04204863d1102) (w 0x1b06221843a8a0f 0xc421d46fd8796 0x307c2af4bf7887a 0x307e1b5833e9837)))) (q (q (q (w 0x28d2611cb5f10e9 0x110251ac4af1356 0x2d841a58185006a 0x26842de88130432) (w 0x1c41a82910c22 0x21c432288670012 0x3096321863d155a 0x309430a85ad1825)) (q (w 0x1d6c3cf867506b2 0x2fdc221855d0eb2 0x17142e488830a56 0x28d443d85bf12a6) (w 0x21d455688730a0e 0x612609c6430c7a 0x7fc01a83a1068e 0x309614285f9087e))) (q (q (w 0x19d45e68359137d 0x1d6c3d1879f0e86 0x21cc2af87590ea2 0x26fe321863d155a) (w 0x1d0c3f8813d1799 0x21a42af87510f46 0x254c2e28883137e 0x304c1ff85af17fe)) (q (w 0x18f42df8875155a 0x2fda4dfc64310e6 0x141c4a98c1388ae 0x1e343a34c27937e) (w 0x4dc32b85110f16 0x1f3c3f883090a6e 0xa142fc81970b2a 0x195c2c484bc9853)))))))) (q (q (q (q (q (q (q (w 0x1e8c3ad87870e7a 0x77c17486f50df6 0x1bd643380ff1852 0x28ec5cf82670dd9) (w 0x1fc454c87ad01ea 0x77c0c5818f0f9e 0x204c5b08c2510d6 0xaa40e381e50dea)) (q (w 0x21dc41a88330672 0x219c004800710f2 0x220432188710c8a 0x220c22b82910c7a) (w 0x3fc60a8bae8ddb 0x63c14546f590ce 0x17e437a88130322 0x21a415a81bd0b52))) (q (q (w 0x172422b88830dda 0x21e441a89530b8a 0x21c4322800910f6 0xad632188730c7a) (w 0x6544358265173d 0x2bc45d246ed832e 0x65c3f8886b03be 0x17145af88830a4a)) (q (w 0x62c40980ff0dda 0x133c26d84d90f9e 0x16ac30a8291056a 0x21cc4df8c2707fe) (w 0x219c43b883310da 0x220432188710c8a 0xad62838a350c7a 0x18442de834b0431)))) (q (q (q (w 0xdac1a7886889b3 0x1e7c33a46ed86b2 0x157437ac7590eb6 0x14742928bf70886) (w 0x136430a85ad0dda 0x21d455689530b92 0x2d2c2a088830fe2 0x16fc41a85230a3a)) (q (w 0x28d431e8643000e 0xad420482b50a0e 0x13660448812856b 0xf6621d8bf707b1) (w 0x254a283c98d02f1 0x21bc15a83c90b8e 0x11242b042b590f2 0x1cf650e85608ddb))) (q (q (w 0x5da3d6ca030ce9 0x10b42b649bf81fe 0x1d3c3c04a03885e 0x28d61db86250e4a) (w 0x1d54578ca470975 0x2e7e1ff85bc9697 0x157a390c721076d 0x2f442854c158ea2)) (q (w 0x26ce22189b2984b 0x1f3a613c2d906a1 0x219c0ef8309032e 0x30ae1ff83d89853) (w 0x1d1c2ae850b0886 0x1cec3d1878d0ea2 0x3084409473b8e6e 0x12ec07a80ff0f9e))))) (q (q (q (q (w 0x21c4433886f0e76 0x308c4408aad0a56 0x11fc25284a710e6 0x17142e388830792) (w 0x1914321863d12a6 0x21bc43c82b508d2 0x21a40a38342856b 0x308e20283d89843)) (q (w 0x1442616c3c902c2 0x2a644354c2f8266 0x2dce2038b729863 0xeda619c1470a21) (w 0xc4c1c847258e4a 0x30de2268b7e986b 0x1d22399c733076d 0x56429147498eb6))) (q (q (w 0x26664cc83429873 0xba24aec95d0e85 0x115c5bf4c3b81fe 0x254a61ec87912a6) (w 0x151c33e4c3f96fe 0x14ac3aa855e9883 0x31164ba83909887 0x152c33e4c478cae)) (q (w 0x220a625c62b1893 0xabc6104c4d8cfa 0xa4429589a110ce 0x17d414181c6855f) (w 0xd641d049a1977e 0x18f415a8c3c9843 0x27ac1a28218987b 0x16d42d9861500d2)))) (q (q (q (w 0x16c422043458cfe 0x4cc03a886906ae 0x269c0bd89650796 0x17d22d8c0ff097a) (w 0x195c12d8c4f8b2a 0x314643581df072a 0x314e43380f517e5 0x2fce32b830917e5)) (q (w 0x204c62984bd0b12 0x1b2c43386110b62 0x1e8c39b875d0e36 0x1c5c3c78c510ea2) (w 0x14ac2ae87590eb6 0x2dfc43d88710886 0x190c556895310f2 0x18f44408c3d10ea))) (q (q (w 0x12f2629c2b50c8a 0x4cc0c280ed17ce 0xa441578bcd1026 0x185410283ff086a) (w 0x1d0c62985b50b66 0x1e8c37d87090e6e 0x15743ac87510eb6 0x110c32288670a56)) (q (w 0x21c461e8875155a 0x18f45bf887b0c86 0xabe4a98879056a 0x71c5df859517e5) (w 0x16c41c183811026 0x1e3c365873718a2 0x1d6c38d87a30e2e 0x15743ac875d0ea2)))))) (q (q (q (q (q (w 0x19f41a285250c22 0x110c15788830cfe 0x21e441a895316fe 0x21c43228867056a) (w 0x30f443a8aad1102 0x21a2157c6430c7a 0x26fc4098bbd175a 0x1d6c38d87090d96)) (q (w 0x184409987590eba 0x148c2ae87f1040a 0x102429285b90b66 0x110c62088831356) (w 0xabc439895316fe 0x21e461e8875155a 0x1914433863d056a 0x19f2157c64310e2))) (q (q (w 0x30dc4a94345945a 0x21bc43c82af0792 0x220a157c63d056a 0xf24439862b1886) (w 0x1e2c3c684050812 0x185c43788791312 0x16544d081de8b63 0x1e343c5864f0ca6)) (q (w 0x220c20488731886 0x10941e4862f0c56 0x2ab42d8887d16fe 0x181c2d98c3d10ea) (w 0x21e441a82af0c2e 0x191443d82b510de 0xabe321863d1102 0x19ca212c5950c9d)))) (q (q (q (w 0x30a41c845b1960a 0x1cde1d98ad68d97 0xaea3a1c3ad15ad 0xec424542bb835e) (w 0x18e62c086388917 0xae231dc5810c75 0xec424742b9835e 0x8660d68218891f)) (q (w 0x1232244c3b10911 0xec4248448d8762 0x78e0d581e28923 0x18da3acc57d13c9) (w 0x6bc15b46378b02 0x1e2e1d789ae856f 0x169a2d2c57d0b49 0x15fc2e945a78afa))) (q (q (w 0x16a62be85a88ba7 0x2d82132c38b04c9 0xec45a647a3811e 0x21f60d88b2a906b) (w 0x15c24d0c1b11659 0x69410345718362 0x16762ba859c840f 0x1002312c5790c49)) (q (w 0x6941044401874e 0x189e2bc86268413 0xa7a150c1a70541 0x15dc2e1429f834e) (w 0x11d61d484748b87 0x75223bc3a908ed 0xe941e841a38346 0xf460d4856e83ab))))) (q (q (q (q (w 0x240a2b7ca6313f9 0x2bec5a249af95c2 0x27f60478aec93cb 0xc5a4efc1a713bd) (w 0x2d64581431790be 0x2b5e1d38bd694c7 0x11aa55fcb59157d 0xeb44f3446b8752)) (q (w 0x1a4e349800493cf 0x1234ac6950009 0x1a34002468b8d16 0x1634780048d1b) (w 0x6d2347c6cd0369 0x1b440da46cd8d9e 0x6d636a81b48d9f 0x7ba368c6df03dd))) (q (q (w 0x1c7c1db41ef8dba 0xede39183b68dab 0x176a211c7310845 0x1dcc2ed46dd8ede) (w 0x1aee3cd86ba8bb7 0x7ba358c78d0d61 0x1dd435241ef8f1a 0x1b463ba86d08d4b)) (q (w 0x1aca211c7750845 0x1d6c35e46b38eb6 0x1a9e38d86a68d7b 0x1afa35ac71b0d69) (w 0x1e543af46bf8e36 0x1bbe3ca86ee8dbf 0x1b32345c7950d15 0x1e5436a46cd8f2a)))) (q (q (q (w 0x1a363c2868c8dab 0x1c82367c7850d9d 0x1dc4002471b8f0a 0xede3b883b6800b) (w 0x1cd238fc74f0e51 0x1d3c34947218e9e 0x1c8e3a787248d27 0x1b9236dc70d0db5)) (q (w 0x1c3438046e58e1a 0x1a5638686948e03 0x620d5c1ab0031 0x6c400c41b98372) (w 0x6b60d680188363 0x620d7c1af0031 0x210c00c41b7836e 0x1c9640880188e1b))) (q (q (w 0x62394c8550031 0x216400c473190ba 0x1d3e3f780188e6b 0x623adc8610031) (w 0x2c0e340198f56 0x4600881c68017 0x71a00ac015038d 0xeac1e841c7908a)) (q (w 0x7dc3ac43d18ae6 0x1d7e1d9887c8eb3 0x15c23b7c3b31341 0xecc0d845718766) (w 0x1c361d1870c8363 0x1c920e3c8df038d 0x238c3944725903a 0x1cc647587308e53))))))) (q (q (q (q (q (q (w 0x1d3a39ac8e70e69 0x23bc3ad474f8ff6 0x663da80188eb7 0x307a3b8c3cb0875) (w 0x2c143384773827a 0x4400581ae8eeb 0x1e361af83908f0b 0x268a3cac5cf0689)) (q (w 0xe4a3cdc5990b36 0x1d140bc47ab8e32 0x1bce34986f28f6b 0x26fa3f7c40307b1) (w 0x1fc440987fb826e 0x210e2e78b7e9023 0x144a422c1791025 0xdc434b48558e8a))) (q (q (w 0x2176511851090b3 0x14dc09e88618cea 0x136c5e3487d86d6 0xe4a4d0c86b0f9e) (w 0x28240bc49a39816 0x96c1c94ae18cea 0x2bee5d8834095db 0x2c0e1ca89750cad)) (q (w 0x17dc2f9825b0b2a 0x5400586fe9657 0x240b14b2d8022 0x2d3609b8baa968b) (w 0x2d860cb87cf0fe2 0x17dc3a5825b0f55 0x3cc5454bad8b7e 0x1b1426d8af0977b)))) (q (q (q (w 0x2f5e1bd868295e3 0x147a5f9c2fb1841 0x2eac25d813308d2 0x16fc3374c1f81e6) (w 0x30de511850e9843 0x3cc2878a7d0975 0x301a621c46f09b6 0x191c4338c2901e2)) (q (w 0x1f3c09b8c4310e2 0x314e0c881971026 0x21c42378c2b0a15 0x315661e887f10de) (w 0x2a6462a86470d95 0x286c4b98c5310d6 0x1e5c3ce87190aa2 0x2dfc2df866f0f42))) (q (q (w 0x150443987f10a4a 0x220c61e887f0c32 0x21bc43c83c90a96 0x22042b4895310f6) (w 0xca41978b2c8d97 0x1d142874c5390f2 0x1f3c09b8bab18ab 0x315e0c881971026)) (q (w 0xffc2858bad0d41 0x315c4358a9907b2 0x18fc438846f08ae 0x1fc42a588830a4a) (w 0xf244a9854110e6 0x21fc365886f10f2 0x30dc33946cb987a 0x143a61bc36b027a))))) (q (q (q (q (w 0x316633987730bfa 0x16ca62dc9570721 0xa645f04c5d8b7e 0x286650c867298bf) (w 0x318630c853706e6 0x16f4631c22f0ba5 0x3cc5784c658b66 0x204c2378b6115e3)) (q (w 0x2d860cb87cf0322 0x6aa633c0f50975 0x3cc25d4c69805e 0x170c391876a98d7) (w 0x2d7a637c22718db 0x1d942ce4c718d96 0x163c2ff4c738d9a 0x21ec63bc4b718eb))) (q (q (w 0x194c3c38a4d0eee 0x2cac5f183130c32 0x11bc5b0886b0626 0x13e42b588710f9e) (w 0x254c63884cf09ce 0x220443788790792 0x1bfa273cc3d10fe 0x2f3e28d8bcf17ee)) (q (w 0x2f8e17485fd0ca5 0x2fa2638c0450261 0x1c3c5e34be98d96 0x31e6362895512e6) (w 0x2fa463dc4a51355 0x21e41e484e710e6 0x1bfa273c6cb10de 0x2b5a365cb350222)))) (q (q (q (w 0x14dc61b4c7d882a 0x54c0a786fe986f 0x3206099852098ff 0x3192641c6310cf9) (w 0x13dc5f44c658812 0x21bc43c83c909ce 0x14dc09e8c5889cf 0x4dc29b850e97d3)) (q (w 0x185c30c8c4c98b3 0x321616c8682989b 0x2dfa643c2d90c71 0x1dec3a34c89885e) (w 0x2f565ea850a9917 0x321e33e8c870d05 0x158a646c4270b65 0x2cb2647c7171416))) (q (q (w 0x28bc4354b2d90f2 0x324e39984769923 0x2e6264ac3ff0a15 0x89c2e14b998956) (w 0x170a64bc66f0ce6 0x16545aa47698ed2 0x144264cc64f0cde 0x30c264dc1370f6a)) (q (w 0xfb42f94c318312 0xfdc2fa4c9d87e2 0xa242fc43f78bee 0x195c1638624993f) (w 0x11fc1574ca18c9e 0x328e43c886f0792 0x18042ff80c508e9 0x171c20385b288eb)))))) (q (q (q (q (q (w 0x329e2e28c9c994b 0x157a654c7990ce5 0x32b61c88cab941a 0x325e391876b192d) (w 0x86223ac73308e9 0x147c3418349045a 0x327436584cc8e67 0x21e4437873314aa)) (q (w 0x11e428a8c868d97 0x16d4203840f0d96 0x14562e287370b66 0xdec43581df1475) (w 0x1b2e3418c4d06b2 0x157a399c37b06a5 0xd7c5174b4b9696 0x32c629e855e995f))) (q (q (w 0x2f761ac837b17b9 0x2dfc659c5a30be5 0x32de16682b8996b 0x32ee1ab8cb986a6) (w 0x27d265eca1302ed 0x1bfa65fc3f507f6 0x1232660c111020e 0x2dcc661c52101aa)) (q (w 0x33161e18543080e 0x2e92663c469096d 0x2a6461a4ba58a6e 0x332610785d2986b) (w 0x30d2665c5ad0c29 0x195c3e787910e32 0x331a666c4cf09fe 0x33242d94ccf949a)))) (q (q (q (w 0x25cc64c4cc98b7a 0xf442ff4c9994ba 0x334e2e78c8699a3 0x318a66ac5c51655) (w 0x318e2d985bd085e 0x1b3c370c6e1040d 0x336612d8a2499af 0x336e29e836b0f59)) (q (w 0x16ca66ec5cf0cf9 0x13a41e44cdf8b8e 0x13ec1e444e989e6 0x2f0425d44f38a06) (w 0x12ac215894e89f7 0x253e2e385f28a07 0x2cb25e0ccc30a39 0xd841c84cc38666))) (q (q (w 0x338e1b0839299c3 0x1a0a5ecc40717b1 0x68a672c5cd06fe 0x34c15c46d98db2) (w 0x2f0a673c34f06a6 0xb6431d4ce981e6 0x33ae2ca89f48c77 0x139a676c22b0515)) (q (w 0x16ca677c3bf0786 0xffc2894cf18e6e 0x33d65cb89f499e7 0x17e267bc361145d) (w 0x2e5c4a74cf98886 0x33ee3a9855c929f 0x19ca67ec4430bed 0x8d43404cff957a))))) (q (q (q (q (w 0x340e07881769a03 0x3202682c42b0791 0x110c5aa4c818a4a 0x1d443cb855d0cde) (w 0xdb41c84b558a56 0x34262e8867e9a0f 0x1dc2685c3790741 0x337c4a9477187fe)) (q (w 0x2fa2686c4050e6e 0x1dc42854be986d6 0x1dc65268a1b096e 0x343e2678c15982a) (w 0x319463183c31781 0xf245f284ba9a23 0x343c1fa844d0e76 0x21e4437846f12a6))) (q (q (w 0xf6239dc871099e 0xf225f2c43b07de 0x2f941fa850318f6 0x21cc4a98ca50812) (w 0x18fc3af88670e76 0x21d443c886f0c82 0x140c33e473b90fe 0x1d43d188449a1f)) (q (w 0x1cac1da81d48f47 0x16405e869515ae 0x12dc285850f004a 0x31fc42240258976) (w 0x12dc23485230266 0x10f45fb83cb00ea 0x8bc10c40bd8876 0x211602d8342876b)))) (q (q (q (w 0x9c613886cd0dd5 0x1bae04380830dfd 0x189a5adcb5b0801 0x189e2ff86050586) (w 0x26aa63fc5cd0cfd 0x319a689c4af0952 0x320c1e44c6789ae 0x16438e4c8394aa)) (q (w 0x142c28784d309a2 0x344268aca1b0ee2 0x2a644d14d118812 0x5341688c269347) (w 0xa1404d8667165a 0x309e37f8c9f18a6 0x19bc17d86170ccd 0x1c6452e8d17872a))) (q (q (w 0x142a68cc75d0ea6 0x345650d8d150822 0x345438787971a2d 0x309c4358d190ac2) (w 0x1844f3821904b6 0xefc2cf85bf0b92 0x16f421d843d17ee 0x21e443783d90b66)) (q (w 0x3456438886d10ee 0xe4a408c1891021 0x17dc64b825b0cd6 0x19ae2ee85bf0836) (w 0x2a1c01a802b0261 0x19ac54c86a09a2f 0x134c268881110d6 0x319c2af85610f9e))))))))) (q (q (q (q (q (q (q (q (w 0x26e452387530f2e 0x1d1c53d8a1b0e32 0x34541ff850b0e96 0x21e43af886d10ee) (w 0x254c237864110ce 0x19ae441863f10e2 0x1844f38c270431 0x2fdc1df859f0b92)) (q (w 0x16cc2de843b087a 0x309e43c886f07b2 0x19fc10c837d1659 0x19642d0840d13d6) (w 0x17144fa85b30b6a 0x21e43af89530cd6 0x204640887ce8cd7 0x185c333832b1985))) (q (q (w 0x17142f588830cde 0xffc2d985bf0b92 0x2974633850b0f9e 0x1d443a98a4d1436) (w 0x19ac22189530ac2 0x190443388790ebe 0x19ae31f887108de 0x35c1a8867b0aad)) (q (w 0x2f0410c81570a46 0xef41df80610dfe 0x21bc1ec843d17ee 0x10242de85b3045e) (w 0x1c6454c83909987 0x314c43585610eba 0xf24689866705f6 0x254c22985c50bd6)))) (q (q (q (w 0x8bc6618443085a 0x21bc20485b30b7a 0x21cc43c875f0c7e 0x21d443f873b0cd6) (w 0x1cee2378c148cd7 0x186432785df0cdd 0xf242e58c86982b 0x96237802498a7)) (q (w 0x1d52212c42516a9 0x157c5aac7531932 0x325c20d85609933 0x18421e4cc38cde) (w 0x346620685bd1a2b 0x31da212c7870849 0x18642128a4d0eee 0x1b7c6684c7788de))) (q (q (w 0x31dc21286dd0eee 0x109623785dd0c32 0x31ea36ec3ff19e1 0x25cc60a46df8956) (w 0x15743a9875514ba 0x195c2f38394982b 0x194c32381de8bcf 0x31de2af875512e6)) (q (w 0x1bfa63dc40519bd 0x34645fb82191662 0x10242d985bd045e 0x157c2f08c0e99a3) (w 0x2f3a607c619182a 0x10244d5852101aa 0x28065008672979f 0x35425b87a3138d))))) (q (q (q (q (w 0x26ac29084690266 0x39c06c47a38812 0x305630c8672938f 0x153a4c0c9810abd) (w 0x2c845bf8cdf877e 0x185c30c88830b8a 0x346e44088790c9e 0x27d4441861916a9)) (q (w 0x1d544b98d1b0b2a 0x21d4668855f1102 0x2d5643c857118f6 0xd6420a8c2f06a1) (w 0x30be339866f192e 0xdec36584af0cfd 0x21a461788830b8a 0x166430082910532))) (q (q (w 0x21dc63b864f0b06 0x124c2ee886710da 0x10341bd82188b33 0x16cc628867f13d6) (w 0x186444185c50b6a 0x308444146cb8c2e 0x102428a85b31843 0x1f3c27a859910e6)) (q (w 0x29744b986cb0e16 0x1d5438c8a1b0eee 0xf243ae87510ea6 0x2d5422184530aba) (w 0x21ec323886710de 0x19ac440895318f6 0x21e42b8887510fe 0x9a413686968b33)))) (q (q (q (w 0x330a136c39504d3 0x21b443b87510f2e 0x10cc5bf46cb8bba 0x11a42668b5587a6) (w 0x10344398cc10a16 0x16fc20a85b30812 0x21dc43c866f192e 0x220430c85dd10da)) (q (w 0x2f343968178985f 0x31462b0872d826e 0x1fc462881891025 0x191c436887703be) (w 0x204c39687f098a3 0x1bfc07380d9029a 0x21dc2b084431a32 0xf4c1eb83c910da))) (q (q (w 0xa4414c84cd10d2 0x3b42ff860108d2 0x31443288c070b06 0x21ec323886710de) (w 0x255443c857118f6 0x1b2c3bb8a1b1472 0x303466846ff8c32 0x282c4b986ff10e6)) (q (w 0x286c617879f0f3a 0x220444186190d96 0x2c6a365c8790ae2 0x194443481df06f6) (w 0x2f5430185830532 0x1dec43d864710ce 0x21cc285874712e6 0x3134253854e8dff)))))) (q (q (q (q (q (w 0x2d5426684690dfe 0x16cc1ff840d1982 0x133c36585c50a2a 0x13843e784dd09be) (w 0x22042cc895318f6 0x15c443a887f0cd6 0x2604385451590f2 0x1b2e07f817a8b33)) (q (w 0x17ca37fc46f0ee1 0x110c2ca89f51842 0x1e1c3cb855d0c9e 0x1024678472d8ea2) (w 0x109433788730b7e 0x109643f875314ba 0x295443bcd131641 0x942c185fe96ab))) (q (q (w 0xf245aa887308de 0x220c4fa844d08a6 0x25cc3278595084a 0x21b443c886f0eaa) (w 0x1ddc50d8a4d1066 0x10962af887f0e5a 0x286c23786dd0a15 0x295422980bc8dbb)) (q (w 0x293436e88730812 0x21bc3ae87511372 0x157c2e2887f10f2 0x185c30c88831642) (w 0x21fc4408953084a 0x19ac28a8aad10e2 0x109c5bb40bd90ea 0x14560ef8394884b)))) (q (q (q (w 0x148a335c40d0879 0x2c0236ec48702ae 0x114c5bd472d889a 0x2c061de8c229067) (w 0x171465f8b990791 0x25be4b7875c96ef 0x14125bdc1f90bf1 0xd5a282c3bd0786)) (q (w 0x142c43942b38566 0x31ec2d98ca307fe 0xabc15a84690c1e 0x29ec2218cfa9733) (w 0x21e415a8b9916fe 0x254c31e8643155a 0x195c18488109733 0x300a408c5f30b2a))) (q (q (w 0x16bc33a835906a6 0x14544354bd58b7e 0x2f541fb881104b6 0x10244398bcd0266) (w 0x114c433843b07fe 0x220444189531732 0x26e438c864510e2 0x29743a88a1b0eba)) (q (w 0x157c3aa89730ea6 0x2f431e8643155a 0x30c4648451590ea 0x96c40987cf0312) (w 0x12f42fc80ff01ea 0x293428a83cb07e2 0x114c433855f0ea2 0x18f455689531732))))) (q (q (q (q (w 0x2f4322864310e2 0x109c5c6451590ea 0x183c33e85b3171b 0x21bc15782b50c12) (w 0x260432b42af90f2 0x195c40881de856b 0x1d743aa89b912e6 0x10242ca855f10e6)) (q (w 0x3274229843b0be6 0x191443385c5055e 0x22043218aad10e2 0x2f428a89530c7a) (w 0x286c01240bd90ea 0x962af8751149a 0x1e020efc7b50a1d 0x13542b142af8e46))) (q (q (w 0x1ed61e58ac28a2b 0x2f4441853d0fe1 0x29343d1481190ea 0x158c3ae87511372) (w 0x14945e7844310ea 0xd641c947a3817a 0x16d420682189587 0x2ffc4394b998b66)) (q (w 0x1df205ec0bd10ea 0xf0c6694bd59822 0x102460285b297ff 0x204639b8811017a) (w 0x2ab2601c42d0791 0x190c4084aad8c7a 0x301e1ea843e980b 0x301443887a30179)))) (q (q (q (w 0x21d44088c05155a 0x1e8e23784ba817b 0x2ff2408c46f096d 0x191443d88670b12) (w 0x25cc285846f10fe 0x2a2c36186c514f6 0x204c079888102f6 0x186451d487590e2)) (q (w 0xfbc20284e69517 0x33bc0b0843d087e 0x2ab64378879017a 0x3016079846f17dd) (w 0x30144388d0d1705 0x21bc43c80bd0bf6 0x31e44a94c21899e 0x220443880f302f6))) (q (q (w 0x21fc61e84fd09da 0x21cc55680751842 0x21e405e8cef02c2 0x2ab63e784cf10de) (w 0x30862858a7d097d 0x24016848f0999 0x10f2611c3d313e2 0x13bc61f4c2f880a)) (q (w 0x21e405e8cef02c2 0x2e0c4a985c710de 0x21bc43c80bd09da 0x30bc55684d89863) (w 0x17dc5c4850104ca 0x186412d85bf1102 0x2a6433983930cea 0x1dc4435870f0f2e))))))) (q (q (q (q (q (q (w 0x30c4438846f18ae 0x2f46778161099e 0x21cc29b886f10f2 0x33c226cc7f11106) (w 0x15542138a030bf6 0x33bc0b084d90ada 0x136605e886f10f2 0x32923b8ca1f0681)) (q (w 0x2f45c189530e6e 0x2a662fd886f10f2 0x139c556c3ef1739 0x17ec66280bc985f) (w 0x2f46778161185e 0x136454c886f10f2 0x5841e98b9c9533 0x139c437887919de))) (q (q (w 0x21aa617c0bd0a86 0x16fc12d89a39346 0x17cc2fc8409184e 0x220c2fd859f0e6e) (w 0x1c644b989a0984f 0x1e843ce81910316 0x16f4055866f12d2 0x327439b85f90b7e)) (q (w 0x2fdc21d843d07e2 0x21e467781610812 0x220430c85fb10de 0x254c6178871184e) (w 0x15b4292854309ce 0x33bc0b084d91532 0x220c4378879017a 0x162c07a82ea89b3)))) (q (q (q (w 0x1c3c66688671472 0x21ac61a83130c8a 0xffc43d88750322 0x1f3c21f843b00ea) (w 0x13fc1f7888110e2 0x15b426784fd09da 0x58443985550a6e 0x220c437887919de)) (q (w 0x21fc61e83bd0fe2 0x2ab243ac0bd09b2 0x21bc43c8cef02c2 0x2f426c887f187a) (w 0x30bc43a487b90ea 0x33bc0b0887b0ada 0x268605e886f10f2 0x1f3c40984db1779))) (q (q (w 0x268c43881970322 0x1d42fc85bf04b6 0x10f41e583f1193a 0x21e467781610876) (w 0x2204204888310de 0x30f44d089530c7a 0x149426c887f10ea 0x33bc0b0887b0ada)) (q (w 0x136605e886f10f2 0x2e2427785431781 0x21d65168c528a87 0x33bc27e84ef1859) (w 0x21ee05e886f10f2 0x21e42738a2d17fd 0x21ec05e84d910de 0x139e26c8953197e))))) (q (q (q (q (w 0x15b4516859f19e9 0x21e4677816109ce 0x254c26c80bd10de 0x644611887090f7) (w 0x2ac115828b16c2 0x17dc39b843f0b6a 0x33d42e285a307e2 0x15b4516887f10e6)) (q (w 0x1364677816109ce 0x254c05e886f10f2 0x332a273c87b1102 0x19fc10b815d01aa) (w 0xa4430b834f06a2 0x1c3c174865117ba 0x1b144aa869912e6 0x21cc40987fb01fe))) (q (q (w 0x2dda3f8c8670fe2 0x2ebc434487b877a 0x21cc40987f101fe 0x136c66a47f190ce) (w 0x62c0c887cf10d6 0x14943228c290fe2 0x190c43885950ada 0x167c440816110f6)) (q (w 0x33d41f88b9507fe 0x30f4437887919de 0x136405e84e712a6 0x139c2a28bce89cf) (w 0x21e4677816109b2 0x1be205ec0bd10de 0x10bc2f944d981e2 0x15145af44e78792)))) (q (q (q (w 0x1fc629e8ca88f9f 0x16ea434c13d0a1d 0x186450c45bb8c1a 0x21be2ea88968c1b) (w 0x158a43cc52b19ed 0xd4a43dc31312de 0x2ec51448838422 0x88c095849f058a)) (q (w 0x5b40b5850f03d2 0x1afc50d83910726 0xd7c3ae87510e32 0x107424f86d68257) (w 0x5b40b581e90446 0x1b5e10d8340893f 0x28ba4b7c53d1835 0x22724d0c3730a7a))) (q (q (w 0x84c1ab49a38626 0x28a61af83929433 0x2a662958a0f19c5 0x9525b0c36b0ce9) (w 0x2f3e1a08bbd840a 0x338a5eec53d0ce9 0x175c4334c0b9816 0x308e10b83569837)) (q (w 0x4543e884d71119 0xc4c6564c278206 0x176444b4c2989c2 0x30c61868d06985f) (w 0xdb41c882c70ce5 0x97412f868e858f 0xd8457f8ce2986b 0x5040a28692987b)))))) (q (q (q (q (q (w 0x158450e850c987f 0x31362968cae8a1b 0xc2e1ad830b0721 0x314612e825f0369) (w 0xd5a4b6c40512d9 0x315e1a98c53859a 0x22642da85ef087d 0x225c0f185d5006e)) (q (w 0x9640f888950ae2 0x3a43e84c7784aa 0xbec189835905ba 0x184438c83950726) (w 0xf242da875d0c5e 0x110c22985ef0ac6 0x101421f800b110e 0x2264220827504fe))) (q (q (w 0x78c32485d5006e 0x227444a888b112e 0x95412c81f104b6 0x18be63b8a571122) (w 0x225400a80111071 0x31e630c85fe98ef 0x14ac648cb9d111d 0x226264bc3f507de)) (q (w 0x227c65f886f90de 0x4dc3f94c97992e 0x157c3ae89b902f2 0x281c2048815111e) (w 0x222c4d8843b00ea 0xfbc1df84cf112a 0x225c2ec8c9707ea 0x3cc1898a9a992f)))) (q (q (q (w 0x281c13f8815110e 0x96c44b85d910ce 0x26c443780750bf2 0x13b444e87d1111a) (w 0x325c4488b8909fe 0xefc1fd83ef07ea 0x325e44a888b077a 0x3262651c27f04a5)) (q (w 0x2f4a64cc6190a56 0x2c63b4cbf8a5a 0x1cdc6468b209983 0x27d42e28b770cc6) (w 0x331632f85f29987 0x2244446852b0e75 0x33142e38b8909d2 0x22544458cc3113e))) (q (q (w 0x3262274c89b099e 0x1bfc3cb473b899e 0x14dc3f946ff8cde 0x22445c1888d0dfe) (w 0x171444f86190e76 0x225444585bf0b8e 0x22745bf889b099e 0x13a664b889509d2)) (q (w 0x324237fc1330681 0x7dc12944e989d2 0x31dc13d85f90e77 0x16ac2d786150556) (w 0x129431e8b7f0b92 0x25c1e48839095a 0x10ec21f8405081a 0x13a464b88951116))))) (q (q (q (q (w 0xaae44b85d910ce 0x223c274c52d0fe5 0xaac4374c778dbe 0x324629580248557) (w 0x95461982131109 0x330e10983529933 0x2a645e688850266 0xe4c1ac8685113e)) (q (w 0x1d743a887191436 0x9fc2f788870ac6 0x16a2342c44304b6 0x16bc2fa865f03ee) (w 0xffc342825704aa 0x140c26780991726 0x223c25684571122 0xaac22683c90dbe))) (q (q (w 0x33164458895192e 0x3314665cc2f10cd 0x15ac1554cc590de 0xacc39b85bc999b) (w 0x20e444281330426 0x24404b89d502f2 0x17644338075086a 0x31dc64c4cd1912e)) (q (w 0x334422083ff0d0a 0x1d743a889b91436 0x176444c88670ac6 0x110c26788970baa) (w 0x222c44a82ab0a06 0x33344488cc5102a 0x17bc12a44ad895a 0x31de1098a750d0b)))) (q (q (q (w 0x22144ea80751361 0x219c3ae8a751372 0x22643d785d713a2 0x1e2c226842d089e) (w 0x133c44a888b0792 0x331440a82ab192e 0x113e6668891095a 0x20e444c80971835)) (q (w 0xf2402f80d5089a 0x10244d585211362 0xaac2818c970dbe 0x2592155c88b112a) (w 0x223a256c46f1746 0x952155c2ab089e 0x45441c444f84ea 0x244220478b8232))) (q (q (w 0x1296252848a9363 0x2e8e5a181e304b1 0x2440038c1b842a 0x14ac2ae4c999996) (w 0x1a7c5f487f28abb 0x1ce453d8a5d0e7e 0xaac1e584cf1022 0x171c3af8b7e998b)) (q (w 0x175444c8c7b089a 0x29fa665c895112e 0x332a53fc81108de 0x16bc12c4ccb992e) (w 0x334602a8ad6999b 0x2212669c4c30555 0x2ddc109889f198a 0xdc44c886704b2)))))))) (q (q (q (q (q (q (q (w 0x2a1c2ea85d90062 0x1b7c44782ab112e 0x225464b8ccb0792 0x334c446889b1116) (w 0x33564eb8890998b 0x277a677c52b0abd 0xe440f48225018a 0x338c19f8bd30cea)) (q (w 0x14ac163814706c2 0x19d45c5839299e3 0x199432b889c9717 0x19d41ac83a105f6) (w 0x17e42fb85950b7e 0x962332c4cf04fe 0xd3c4ec8031006e 0x2e2c44283590426))) (q (q (w 0x222c332888719e2 0x14ac2fd82ab1126 0x29743ae869f0e32 0x33bc3aa89730ea6) (w 0x9fc12b4031899e 0x33c45438887006e 0x10dc63b88850986 0x1a7c52e80310866)) (q (w 0x33bc3ae87530e32 0x326415584cf1126 0x22645bb889f0bf6 0x225c2ec88670baa) (w 0xf2436f888f198a 0x332c4458895192e 0x10e401b8ccc8063 0x115c1ec8b7f150e)))) (q (q (q (w 0x22641558b891706 0x225c2ec88670baa 0x222c44a8c971996 0x61410981628987) (w 0x18f400480350c5e 0x20546698a07150e 0x219c26188910062 0x1b7c66288970bb2)) (q (w 0x22544458ccb0792 0xc664c82ab192e 0x1472155c6191401 0x2a22261c52101aa) (w 0x253c5c4462f81e6 0xa0412b466589ee 0x28061b08a8a90cf 0x12da544c099087d))) (q (q (w 0xd3a53ec51314fa 0x53441c4c778552 0xabc6504c9782a2 0x326644a8cc0855f) (w 0x138426b8b251139 0x330604582569943 0xfc41ec863f0b51 0x98c2cb8b02998b)) (q (w 0xd4265812084c7 0x33360fb81e29997 0x334e1bc83771931 0x33c61a980d3069d) (w 0x326267bc2310bed 0x5e267dc327065a 0x12a431c4d07826e 0x21c21f4d0d8c12))))) (q (q (q (q (w 0x295428f4d1b87ae 0x347e229843a9a3b 0x2a82690c2d10571 0xe4a691c1bb04ea) (w 0xc0c5994d2595fe 0x349e16683889667 0x28fc1ca4d298462 0x34ae06781ae947f)) (q (w 0x148c29084a71a09 0x9621f6c3ed1a0b 0x2e4a696c1ad0356 0x682697c3ad075e) (w 0xc0c51f4d3184fe 0x34ce22d87ba947f 0x16ca58fcb1f067d 0x1eda1dac5bd076a))) (q (q (w 0xfb421e4d358892 0x10242de43ed8882 0x19fc217854e9a6f 0x2aec3014d398d02) (w 0x34ee14c86029577 0xffc69ec5bf0b71 0x350621584669a7f 0xb9a6a1c7790c05)) (q (w 0xb4433f4d458532 0x342e1418d0a9a8f 0x18ea6a4c2990679 0x8d42e9463b8cf2) (w 0x353622489409a97 0x353e0a780d10309 0x354608b81131409 0x148269ec2051a79)))) (q (q (q (w 0x30e661c848d094e 0x354e003800f0241 0x246a6aac4a70919 0x61c3dd4d5783a2) (w 0x356e2438a049ab3 0x34725a8c3d516a1 0x10fa68ec3c908fe 0x114c5434d5d87e2)) (q (w 0x40c084884c9abf 0x358e1f88a869ac3 0x2a1a6b2c2cd0575 0x1bc5694d6787de) (w 0x3740b5406f80da 0x167c2f940dd8272 0x16d421485bc8273 0x355e6ab88909ad3))) (q (q (w 0x20026b5c0ff0975 0x4d44034d6d86e6 0x16d26b7c8b31056 0x3fc37c4d718b92) (w 0x35d62aa856c9ae7 0xd4a6bbcbbb0fd9 0x352e6b485b51a96 0x35e63e1827d1199)) (q (w 0x24bc008800b0e61 0x9dc139800a9af7 0x9dc13987849afb 0x44005883c9aff) (w 0x6ac1294d81915e 0x71c008800b035a 0x94c02f8c689b07 0x11bc5e94c6984aa)))))) (q (q (q (q (q (w 0x360600a8d809b0b 0x149429b8683113d 0x36266788c689b0f 0xd4a6c1c0151b05) (w 0x362e1058d899b12 0x123e28b84a7091d 0x209c00580110e49 0x18e26c6c827002a)) (q (w 0x1a0c6c7c67f095e 0x4400a88409b23 0x30da6c9c8c70016 0x36562378c378c32) (w 0x22fa4c0c9810ca5 0x35c2914d9789aa 0x16d411a834e9b33 0x366e107876f05de))) (q (q (w 0x94a6cec2d3069d 0x33926cfc1f903e6 0x363e1bf85cd1b1e 0x122a6d0c37f19cd) (w 0x2d5c31c4da3894e 0x2d5e680867c8c73 0x348a680c20d04b1 0x17342da4da58ba2)) (q (w 0xd4a6d4c20d1b4f 0x36726d5c20b1682 0x18e431b4d9d8596 0x14ac296880c8c6f) (w 0x5440a688508c73 0x13843e44dad9156 0x2e5c2fc4daf9016 0x260e22489829b63)))) (q (q (q (w 0x36ce455852d0fe9 0xd5a6dac5c50be9 0x24c0c24db784a2 0x15926ddc1191b73) (w 0x14ac5e945658c32 0x2b2415c83509b7b 0x1ffc29e89149b7f 0x186448846398c72)) (q (w 0x370e314867e9b83 0x16f24bfc97f0f45 0xefc2aa4dc58426 0x18e45574dc7877a) (w 0x190c28b8da2955f 0xcc12b4dc98c2a 0x9d46c64dcb805a 0x29542a74dcd84f6))) (q (q (w 0x373e257842b145a 0x20a46e8c5d91025 0x37561068d709ba7 0xac415280150e6e) (w 0x375e0fc85f48563 0x2c826ecc37b0741 0x1a0a642c5c5190a 0x19fa6e7c67f1b9e)) (q (w 0x17146edc63306fa 0x36d46e68dd09bbb 0x37626e8c5a11052 0x2e5c2b64ddf865e) (w 0x37466e88d8c9bc3 0x373410c4ddd9bba 0x16d42d98db500d2 0x6f4413875f0b8a))))) (q (q (q (q (w 0x19fa6f1cddd0b42 0x199c1698de58b8a 0xd646f24de78c66 0x21a43a5869f067e) (w 0x20843f6846f027a 0x209c40e852514aa 0x20b414c8b21105a 0x18fc31e8815103e)) (q (w 0x18cc6f3859f0c82 0x377440b8de31b1a 0x20743ca8b889bc7 0x198c5904795904e) (w 0x206456e8c4c9bcf 0xf242e7867f0702 0x140c25588210fda 0x1e544118de714aa))) (q (q (w 0x16842cf86631b1a 0x377440b8827103a 0x27d23cacde3099e 0x378c40e88270a06) (w 0x18cc59047958f2a 0xf223cac7951ba2 0x14ac4104add88c6 0x377629286829ba3)) (q (w 0x1c926f1c4090879 0x24404b85410986 0x20745ce844102c2 0x10f26f3c409104e) (w 0x30826f4c4590116 0x136c3e94deb88de 0x136c3e84ded916e 0x136c3ad4def913a)))) (q (q (q (w 0x136c3ef4df18f9a 0x135c4904df389aa 0x1f6a6facdf30fd2 0x240c6fbc8f709c2) (w 0xe0c1d04df59bea 0x1841294df984e6 0x191c6cb88ce80c3 0x18412b4d978c82)) (q (w 0x1e8c5ea860480c3 0x7dc12b4bd588de 0x36dc0c24dfb83fa 0x6aa6dbc113055a) (w 0x84469541ab9a5e 0x1cba6fec35106a6 0xfcc022472f8dca 0x38061098bc89bff))) (q (q (w 0x36c148861705b9 0x29740b5833f0ce6 0x380e1b586bb0e0a 0x20e2512c35f1449) (w 0x1d7a702c1030212 0x15ec3b7475f8af6 0x15c62bd85708edf 0x123a31dc4af0c75)) (q (w 0x22c375448f81aa 0x354608d8d508dd7 0x78a67dc32119f5 0x37cc6fb4e07806e) (w 0x10961d784249be7 0x38125c6c3b11719 0x18ac6204df78216 0x309e0898c269883))))))) (q (q (q (q (q (q (w 0x4e23c2c0150f09 0x70c6d2413988a6 0x33161d68cc49b4b 0x363a6cdc1c31b35) (w 0xea46494d8f8382 0x381631f8b7e9927 0x1c72674c4d719d1 0x2d64682471d874e)) (q (w 0x1fbe1de87ee9a0b 0x150a3cdc5750f35 0x71c3c2454389ee 0x348e0e18d228f0b) (w 0x1cda095c13d0255 0x22bc6c04e098c22 0x1c004815a9b03 0x38362048de89c17))) (q (q (w 0x3052707c37319fd 0x4f46c24e118a6e 0x1c5a24d858a5a 0x384e20483ec968b) (w 0x333270acab70741 0xc6c1d04e17806e 0x386e6e38de09c33 0x357e5bc8d5f1725)) (q (w 0x38762be857f0be9 0x348a70fc1bd03c1 0x75c5504e21846a 0xbe43228d649c47) (w 0xbe26b2c009005a 0x6643d44e2581da 0x288c60a4e279046 0x18643f84e298a22)))) (q (q (q (w 0x19fa716c36b1c57 0x2545a843998732 0xf361e6846a9c5f 0x11ae08981171a59) (w 0x38c604b80910e49 0x3052719c09715e5 0x35a42e94e3586d6 0x546964e378b6a)) (q (w 0x71c6be80111c73 0xbe271dc27304ee 0x1d6a71ec1dd022e 0x24cc0058011002a) (w 0x390639b85b49c7f 0x1c721c40d0d11 0x391e20583ec9c8b 0x392648387a311ed))) (q (q (w 0x18644824e4b923e 0x32144684e4d9202 0x171428c85b29c9f 0x394e2f785b29ca3) (w 0x29e272ac0cd02b9 0x288c3394e5786b2 0xff40234a2398b2 0x116c22b819c808f)) (q (w 0x10c621880729cb3 0x396e12b8759087d 0x39761bc83771b05 0x397e2fb84350b65) (w 0x2406681e105f1 0x398e2e28bd69cc3 0x17fa5a7c285169d 0x18dc6844e6588de))))) (q (q (q (q (w 0x14dc6214e678ba2 0x4400a81b09887 0x1e12734c57b0016 0x18644a04e6b8546) (w 0x14dc4894e6d928a 0x14dc4884e6f9016 0x2c642204e719012 0x186444e4b19812e)) (q (w 0x57273ac89b1ce7 0x39de678835300ce 0x10ea6f7cdef1119 0x15ac5f2cbe5075a) (w 0x39ee2cb86509cf3 0x36660ab8d9906a1 0x332273ec2131b11 0x33261d983af0776))) (q (q (w 0x95273fc40d0b79 0x21412c4e818502 0x3a1606683569d07 0xde410789c11b1d) (w 0x3a1e26d87a29b1f 0x39da744c4491309 0x77412c4e8b8a32 0x3a3e6e682529d1b)) (q (w 0x16d2748c2ad069d 0x157a749ce370466 0x261c41542ab8556 0x204c1098e8e930f) (w 0x204e0fb88290bb2 0x17e42df84430f59 0x261c14288130bea 0xde41bb8d8d06b2)))) (q (q (q (w 0xdec41888230a7a 0xeb41ec48138fda 0x199a747c409173a 0x264231dc63b0ace) (w 0x264618484db01ea 0xd4274ac29905d1 0x9846304e9786fa 0x44c08b87cc9d33)) (q (w 0x4400a87cc9d37 0x1f363f0800b0fc2 0x4cc2348abb0685 0x6b255dc5210a3a) (w 0xe8274ec0150016 0x373c2fb4e9f850a 0x3a8e09a87fe9d43 0x2c4a752c17913aa))) (q (q (w 0x440058ea7835a 0x3aa673481c7002a 0x3a7c6f285810c66 0x3a9a74fc3a10506) (w 0xe041c181c71cd2 0x3aae1ce8e1c9d4f 0x3a7c1c183810016 0x3a9c75580109d5b)) (q (w 0x3ab474f83830702 0x3a9c75580149d4f 0x3a7e74f83810706 0x3a7c14285a11b69) (w 0x3a9e3bd86c49d3f 0x17d2751c1471d45 0x198432e85c50732 0xdec1a743999d3e)))))) (q (q (q (q (q (w 0x3a7e2ec87288cbb 0x94a755c37b0cfd 0x1f6a756c1c9040a 0x2142757c0ff01e2) (w 0x3ac600880150016 0x3ace09e81470fd9 0x229a75ac1370fe9 0x3ade3e9881701e6)) (q (w 0x3abc3e880f31119 0x74407887e29d73 0x3ac648c8eb09d77 0x4400a800b0e51) (w 0x546bd4ebd924e 0x22740e8893c9af7 0x3b0603d89d49d7f 0x2212761c45b0bf1))) (q (q (w 0x190c32288a701fe 0x25ee4bd8d029d8b 0x340a763c0ff05d5 0x83c6d34ec9826a) (w 0x3b2e4ab89be9b4f 0x6b2766c3030721 0x2a6a083c1070222 0x34ea088c26100f6)) (q (w 0x14dc5114d3b88de 0xa242fb4a2386e6 0x1dc42884ecf8b8a 0x223475c8c5e8ee3) (w 0x240c6fa887a9da3 0x1ff243dc7db11ee 0x1cb2769c525144a 0x149447d88d510ee)))) (q (q (q (w 0x14f4482852d11ea 0xe4c38b8a0b0ac2 0x115c47b844306b2 0x2d0c05e48778ffa) (w 0x3b5e0ec82569dab 0x3ae276cc07b02f1 0x16f409a81730ede 0x6440cb8969103e)) (q (w 0x26e467188bf04fe 0xdac33a87a10e32 0x16fc03a8c130ffa 0x3784292825b193a) (w 0xfc42fc83ef0156 0x2e5c21e8b950792 0x170a0b9c8fb11aa 0x11142b0476b8ed6))) (q (q (w 0x1e7c0da8a0b0e46 0x137467f8673061a 0x14e4391496989be 0x21661b688589db7) (w 0x23fa76ec5d910e1 0x14e43934edf8baa 0x103c2de4ee18a76 0x3b6e29d8eda9dc7)) (q (w 0x30ca772c51d11e9 0x130c5024ee787fe 0x3bae0668a189dd3 0x23f2776c2050685) (w 0x2af43384eef8b2e 0x15840998506957b 0x3bce04882549de3 0x1ff277ac4090985))))) (q (q (q (q (w 0x176447e4ef78a7a 0x25c0ee82569df3 0x3bf62048bf69df7 0x14ac29d877708e9) (w 0x33fc38784dd09be 0x31b223ac3911516 0x125420883e3044a 0x143c2b0855f0cea)) (q (w 0x265c3a48a0b0f2e 0x30f41a087710e12 0x3bfe1b0852b028e 0x2b1a780c1430d0d) (w 0x294c5664f038baa 0x304a782c63d132e 0x17ac7474f078812 0x102433385b30b3e))) (q (q (w 0x3bfc63d88f509e6 0x1d7c57285d511fe 0x234c4f78a53060a 0x1f6c46a88fb11f2) (w 0xcf44cb870f1d9a 0x3bfe44688bf06c2 0x1c0a3b4c6cf0ed1 0xe443fe870f026a)) (q (w 0x22fc1b08a53117e 0x3c262d783d88e07 0x18f440f82050e05 0x27bc17d8efe8e07) (w 0x14945c54eff917e 0x175447f845716be 0x14045c5c8fd06c2 0xd8476687db0c92)))) (q (q (q (w 0x23fa785c8bf111a 0x19c42ea85bf0bea 0x185c12d865915ca 0x3bfc1c98a53060a) (w 0x1e5c78588f713de 0xa6419e89970e1e 0xd8444687031202 0x1c0e102881f117e)) (q (w 0x27be13d82750da5 0x2f32381c703114d 0xffc20488f5028e 0x2dfc64e843e9e17) (w 0xf641df81729e1b 0x16e20b9c45711aa 0x3c462e38f0f880a 0x3b92789c3f11739))) (q (q (w 0x16fc33a85250a56 0x3c2c2de85b90c1e 0x1c3c3888a1b14ba 0x2dfa772c3610722) (w 0x324c30a83db0b56 0xa5c299852f08d2 0x286c19f8c330a26 0xffc31e85fb132e)) (q (w 0x1e4c3ed4f15828e 0x1c3c3cb8ecd1716 0x2e2e1b088d511f6 0x324c5af83db1701) (w 0xa5c29285330a5e 0x3c5419f8c330a26 0x51c5c589971436 0x5cc1ff840911ea)))))))))) (q (q (w 0x3c4477288f708ae 0x23ec47c85d511fe 0x17ec563836111aa 0x22fc446863d14a6) (w 0x2e2c47b4b81903e 0x1c244cb87491e16 0x102447a8147067e 0xd8439b8d690b7a)) (w 0x22fc44689010532 0x2e0640f8b811717 0x33fc267852516bd 0x1dcb)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,2332729673507802052770283804704802),(24,14564114486),(28,35727241860989546055230714535740555399),(35,1049431082355728518),(36,9298244486775166140585),(48,96768768655499),(55,16616688715103144019930474951534026758),(94,1425454),(110,85837127803408787347546131),(131,7932973744041330139274),(136,2398328957001978265617),(149,7159938205905548295122350609023005),(156,136905372827849),(175,119859250970779),(176,1026944424327389378),(185,596755108909031924323190489147),(209,10847144907794660253702),(213,6457112614357087371398),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(234,1468229558448218118),(239,3394610782210705539086),(240,95668787273862),(241,100066833784966),(247,127243279689435022388150280),(259,1342097980676988938),(260,1342104577746755594),(268,837765199746654346),(305,36574175471422335386845231),(306,1080959577744744497),(308,123616834470152191827386402),(310,1012731670370424791560442249250),(312,2271877479334687806636249575604240),(335,11289920813158069854226),(336,11289920815357093109778),(341,37783396492990289057349692),(343,511805285337479959051515661745160391819330),(344,72846193171336169176498323),(345,1094477525197996179),(346,4464580493531446706232),(347,1089973376620331187),(348,1089971177462849682),(349,1089973376486105234),(355,14020966716625669070901),(389,1441187618846318617),(395,614054529363309102598229131288),(418,76473561164708137047490754),(460,139104932995265),(474,1017924578943811722),(475,14794739153262386675778),(486,17115838912022541379696567684838801414),(488,23757373539),(492,963884683024203970),(502,8412701696993644462222),(507,132506990485680),(512,181424519471114),(529,128452353245149422426865676),(530,1026942225639629000),(536,130303671771274),(551,1085463729074946190),(554,1026937277300359313),(565,58639654547857848767987850),(570,1393961290849892344165628883266785428359315512),(571,12470512451469814947858),(577,1094495120404332698),(580,1089990970954121427),(581,981902380739747986),(582,1089988771796639890),(583,133055739748507),(584,1089990970954113170),(591,25942769225122153660684405521167855167062856146970),(594,981904030141407378),(598,34759975017706603835285526),(609,120960977551507),(620,2066283061724846432270),(627,596757225045801650684908077250),(628,819708464737247286),(633,9187505488733100589209),(634,8412692696941886718105),(637,3579064714901121007638),(641,1026942225639678146),(642,1117015867454570701),(643,194065882890254),(646,29319845736436971480891418),(650,1585333595798167632),(673,616567287988934789903635005634),(680,3547447),(681,139102919434394),(686,12987070831177367224400),(690,309521584070576447957271765017),(695,7121285487298574753916),(696,1859799),(716,36574286124867380446683161),(718,13282160193960348811304),(722,136355549880488),(723,131957033337000),(724,136355079848104),(728,1418702609883824188),(733,9039999100583060857002),(737,1639371844329504812),(745,1135039063399170220),(749,222108865839150),(755,113650833504979999760326712),(774,37783396492987538466111536),(781,13872496542212319518776),(786,13724936101522781667380),(787,921139219441970303187357958226),(791,3247018808625449869326),(795,9150688575525389566132),(796,138553095626845),(797,75264561540101164989128888),(814,1139516821147631786),(818,75264524646614667106132162),(821,13959807115),(834,8892398111550401233038),(835,14351864145614343323654),(836,117661301325958),(837,14499438098204019736582),(838,14647012050793696149510),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,3481903),(846,3514655),(847,3547451),(848,37782916774058281973399612),(850,3481873),(851,3547409),(856,3449113),(857,3514649),(858,3547417),(861,3416349),(862,3514653),(863,3547421),(864,13557612625),(868,2810177),(869,1288077325875011598),(870,14499591230488700059682),(871,14647165183078376472610),(872,128452205509049651562856456),(873,963869287847886934),(874,14499591248083033849922),(875,11584825526706122367002),(876,14462706746241732370438),(877,3350823),(878,1094495119531794579),(879,14698619093),(880,1783450744159297546),(882,3350827),(883,3383599),(884,8264857497636577525856),(885,80274080784430),(886,1585329197751697425),(887,3219763),(889,11326598117525976858630),(890,1589839395187032124),(891,2580791),(892,2066283061724846407694),(894,13556654151),(895,1414215499172503594),(896,3350841),(897,529896372116492804428194095190),(898,3416379),(901,13872496542762679066649),(902,80273610948675),(908,3547457),(909,14647165200672710262850),(910,3689727158897085054986),(911,3318087),(912,3318099),(913,14942313105852063088706),(914,711649014735487006),(915,15052993570294320398402),(916,80273610948710),(918,1085492868750647490),(919,2711851),(920,1089951383434608754),(921,1139516821147566234),(922,1080944184179867760),(923,1982691),(925,1049435481946013865),(926,190771777732688),(929,16242204871),(930,2842911),(932,3514715),(935,80273610948636),(940,136355079839911),(941,1116972981198831736),(943,2040035),(948,277331515718200797126260490274),(949,1819515829424324652),(951,1859767),(952,27808651491857247890653210),(953,11585118278274758623261),(954,1418702609883955260),(955,3383667),(956,3416435),(957,3449203),(962,1026919683100868776),(965,7932919694248597602358),(966,1441187618846343197),(969,8412728726838417309849),(970,9335174030106943537182),(972,209463475404888),(973,2454431560583041301546289728946210),(977,12618090910408166268950),(981,238048629981232),(982,4612172460519632535612),(986,9530122311),(998,810742502202212376),(999,1139543211977171160),(1015,986405980098633922),(1016,4612208489316382900253),(1021,10551947485560401289245),(1032,12618090910408166268998),(1033,8265010643666361106462),(1049,132505581207753),(1050,1103514963975757970),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,76473708761178723719946440),(1058,11584893080700599877643),(1060,14315123807345938333762),(1062,981864992377716826),(1064,1008886590141939808),(1066,1292583126337929242),(1068,123617277192009961460531234),(1070,1715922041670549530),(1072,37782916774058281436413978),(1074,1135006073687965820),(1075,1085463728604979342),(1076,12765561280206010277917),(1079,16107618358),(1082,626472622208469602207538938050),(1083,72845676779601187205292080),(1084,37782510941183410327478320),(1085,614085967227338093559166804016),(1086,4612172457219889520669),(1089,846779546028163211),(1190,9597493264),(1191,72846340947976033335353538),(1192,13557637262),(1193,1966254),(1194,3383583),(1195,2629919),(1196,176473696845846),(1197,1117015863091576921),(1198,2842945),(1199,157784281153584),(1200,2398346971950243594262),(1201,9150666047626010296409),(1202,1288079525166702614),(1203,86447346669393529881427990),(1204,93547158688889452298654913203764119610857323640406033),(1205,846779546229465235),(1206,13758750865),(1207,4612122915974116999197),(1208,157784281120816),(1209,3449209),(1210,3088705),(1211,4464634540573453647920),(1212,8264979067335235330075),(1213,299616551602710039562318725145),(1214,16107962464),(1215,34760196396652087829258262),(1216,4464634536726975152184),(1217,36574175471427282584936465),(1218,4464634536726706651192),(1219,16107421726),(1220,13872496542763753201752),(1221,981886980193509403),(1222,2892063),(1223,131951999377438),(1224,4464580488031405129753),(1225,3579064711049407315982),(1226,136355548954727),(1227,3383611),(1228,1589803107410591770),(1229,1589803657770385434),(1230,1080943082252017745),(1231,8855148803293056737310),(1232,4612122915974116933661),(1233,9150404751430072582169),(1234,4464634531777360625712),(1235,3579064711049407315990),(1236,14362222678),(1237,14765744338),(1238,1933507),(1239,9150548918297141125175),(1240,111063963394187),(1241,226513421869144),(1242,16643981425),(1243,16644964472),(1244,3547423),(1245,102816082608270),(1246,16107913306),(1247,1288077325875011610),(1248,1094478076094898346),(1249,1080983764853334109),(1250,2482463),(1251,64383048328715367900954771),(1252,10551947485560669921311),(1253,1080925487582650427),(1254,770202401591640094),(1255,16107651130),(1256,1585329197751664657),(1257,16107700288),(1258,1288079525166702606),(1259,12987489730266156245072),(1260,8965991420966902775942),(1261,123708346867854),(1262,3186995),(1263,282280554095039643588122443794),(1264,968374535870169230),(1265,11437526296992653131814),(1266,819751350858604686),(1267,8892375604000108110000),(1268,1288059732078305294),(1269,139104596893867),(1270,2629947),(1271,8892294512816187367510),(1272,7674737343057508827270),(1273,8154325639884241059904),(1274,139104396050640),(1275,132506990739681),(1276,139104396001482),(1277,2398346971950243561486),(1278,120410885841035),(1279,2028448957264014187371640995880978),(1280,37783396492985339442847800),(1281,130307229155533),(1282,963850593868234838),(1283,819742552952848430),(1284,3121439),(1285,3514721),(1286,2892097),(1287,176478126571600),(1288,1896046233139855382),(1289,157786428899408),(1290,29319845686869334409003022),(1291,3121473),(1292,102816284008602),(1293,3383643),(1294,2892123),(1295,2842939),(1296,2580767),(1297,37783211917454912755327005),(1298,29319845686888028321480733),(1299,1134987379708313724),(1300,1441187618846277661),(1301,8412728729038447321282),(1302,9335079445721964413122),(1303,3579082729848245289008),(1304,1008893737302753326),(1305,107214867251355),(1306,2515308503280075497729613917339700),(1307,14765744323),(1308,3383607),(1309,4464634531777360658488),(1310,2629943),(1311,2398324453952576495638),(1312,2810167),(1313,1292563883072208918),(1314,16980418780),(1315,3449175),(1316,2810143),(1317,3247018808625449877526),(1318,3383639),(1319,2547999),(1320,7896026205551691227270),(1321,9150548936445525671993),(1322,9335079443522806939842),(1323,9150593984536427307062),(1324,2892119),(1325,29319845722928921377816598),(1326,3416445),(1327,9150593972441799458873),(1328,64684652643872754857623598),(1329,1135032465121534106),(1330,96768768688287),(1331,869297544769192109),(1332,16980418748),(1333,1139516821147631770),(1334,846779546229497995),(1335,864778549428609088),(1336,102816149790886),(1337,842269348257251467),(1338,129755929600175),(1339,96217939001494),(1340,1085473625686343855),(1341,3416411),(1342,27506309415048039130251290),(1343,34760011924706101771681818),(1344,118211460276366),(1345,12765664863547799822362),(1346,9298028305192797995054),(1347,117661167575174),(1348,114362498277535),(1349,37783396492985339442855992),(1350,1966275),(1351,981847947531182163),(1352,1089990963436904531),(1353,138542827675707),(1354,102261427019837),(1355,1089973372055986237),(1356,37782510941179012280967216),(1357,2398328957551734079502),(1358,1008926169741123611),(1359,102816149790859),(1360,9150670557827808231592),(1361,869295345141883022),(1362,102265185419291),(1363,846779546565255338),(1364,869297544702107818),(1365,132505715417264),(1366,120411087569097),(1367,138553499271261),(1368,13557538989),(1369,1135039063399211180),(1370,1080987070167130256),(1371,1116994424628682904),(1372,1441187618644942865),(1373,544759813427198308464242081834),(1374,4612208495362153349176),(1375,68916852360296740290715791),(1376,118211057139847),(1377,175934544551984),(1378,131949046661206),(1379,7651246166),(1380,102816753819802),(1381,37783396497499936804012088),(1382,226503757889592),(1383,1445688469694595098),(1384,2028448957264014187361744988487686),(1385,2028404384168011861222355525255174),(1386,1693481561117065272),(1387,2804242887868810346502),(1388,1085495067169652879),(1389,9298275992726473170974),(1390,72846193301957052991029393),(1391,9150593954294085918775),(1392,37782916774041236120223758),(1393,16710942806),(1394,8053899350),(1395,16711041110),(1396,8053997654),(1397,7651115062),(1398,175933739245628),(1399,93694924125857056217571350),(1400,10588976081698453446681),(1401,114359343890567),(1402,13651153631026661179442),(1403,18136064257745605462638614),(1404,1135030266232463564),(1405,2213875024314985824270),(1406,1116976274834137143),(1407,1445688469694529562),(1408,117661704495298),(1409,4464580488581832179760),(1410,3121467),(1411,14020088509751603503133),(1412,15167873163),(1413,14698463374),(1414,15167774859),(1415,1441218405574565936),(1416,1589837195895308344),(1417,139104396001450),(1418,1666466560019808306),(1419,96216797241383),(1420,111062486999175),(1421,9335115473969026269372),(1422,102816149790862),(1423,18136064262251954405949466),(1424,139104597450972),(1425,7084261359569871495198),(1426,16710811702),(1427,1116999922856960055),(1428,13651108582383788974135),(1429,72846488431799447537066040),(1430,810743601982406702),(1431,76472970792326687528386754),(1432,986406529451647123),(1433,2398346975799809351702),(1434,68916704763853643288092819),(1435,1139531664621740211),(1436,139102986403957),(1437,76472970792329436844343438),(1438,1744435796552443108459413546147862),(1439,130303873360014),(1440,103915594293390),(1441,96218677321870),(1442,119859250946183),(1443,11585073225236054728730),(1444,1094495670428672202),(1445,3579082729849721864214),(1446,10551947485558790660121),(1447,1085473625686335657),(1448,132504641192071),(1449,963857741700055056),(1450,76473450448209949163585730),(1451,139104597278893),(1452,14698438810),(1453,213860112490506),(1454,1013416029633888280),(1455,132506252443864),(1456,14020088505352482938909),(1457,96218408665137),(1458,1693481561116835896),(1459,1139544860908855483),(1460,7416487435123968778406),(1461,9150449786876590481433),(1462,91819892490375),(1463,8080624275417260540046),(1464,8412728729038447247554),(1465,123709756686541),(1466,864759852227338299),(1467,9335137994166119268546),(1468,114362766712991),(1469,1085495067505270953),(1470,8855301946026721869968),(1471,9150670557827808493768),(1472,4340911079169235655804947549306939),(1473,8412728726839155589314),(1474,864795044787683505),(1475,132506990682288),(1476,9187505493132019597506),(1477,4908873020455673107378584200634399),(1478,1026942225236975816),(1479,13872496542762007986201),(1480,113643639274792352479641625),(1481,111063963394207),(1482,132506252296390),(1483,8892357587952331268290),(1484,1062973769357050028),(1485,981902372282785819),(1486,14698545350),(1487,15167995979),(1488,6715398548333900587023),(1489,819751350858530950),(1490,560806112327559904653583697038207839625245),(1491,157786428899416),(1492,15101206702),(1493,1288077324264357913),(1494,12803125869021149798460),(1495,3394610777814538117142),(1496,173175161962510),(1497,37781330205426611837419534),(1498,84629271881429188815798289),(1499,1292566082363932698),(1500,26296350451642499535708185),(1501,1441220604597829661),(1502,96768768458795),(1503,1085497268139204777),(1504,8929215044004330766538),(1505,3579064714900986707990),(1506,132505110650929),(1507,931027632500442595834974445593),(1508,134702725243050),(1509,1288061931101593622),(1510,12765709902292852490266),(1511,94907170881870340119027738),(1512,190771777732696),(1513,3579082731499056414746),(1514,34760233285634986286137366),(1515,1139540462862344379),(1516,139103389311181),(1517,16980394189),(1518,14020088505352818491421),(1519,1292563883072307222),(1520,2066283061724846440470),(1521,7626953570371634206016490371997718),(1522,119311374614730),(1523,11437445235497895346198),(1524,940939013525403965817992208413),(1525,14027178129),(1526,188568324718606),(1527,3247018815222519611406),(1528,3247018808627060531226),(1529,106114683740217),(1530,97318457368710),(1531,13960298631),(1532,4612208495364301095000),(1533,4612208495364301086808),(1534,13872496536165005320217),(1535,9335169527061703000269),(1536,65289853400927223210492040),(1537,8744783628215627874498),(1538,34759975017706601956188174),(1539,114362699333767),(1540,87421510402187),(1541,37782916774043986845720624),(1542,193528073035868),(1543,37783396492999085485949016),(1544,3514711),(1545,132506252296327),(1546,14020088512500852293692),(1547,68009973379528992255787142),(1548,173179591688272),(1549,819751348979458182),(1550,1950127362490695709),(1551,846837433184856283151939657753),(1552,27808651550416138681237526),(1553,102816283836555),(1554,3579082731499056414794),(1555,5866744739803985289270),(1556,4464548965583463874585),(1557,963884682889936971),(1558,8412728725189686788290),(1559,12214255663),(1560,1441220608355999797),(1561,12765561280205473407007),(1562,117269494144196338226946082),(1563,37783396492986989851140125),(1564,599229175598864247485581377675),(1565,11437373169657520209951),(1566,4611978784841981575194),(1567,122407096840658888262115334),(1568,1139544312226996437),(1569,2535600816705940878192147867844633),(1570,207262304403512),(1571,4464580488581832212536),(1572,1139544861982859477),(1573,1139544312227045589),(1574,29319808829428677921341469),(1575,132506990280809),(1576,122105197422654854925770786),(1577,851283146058317978),(1578,1292583676697788442),(1579,102816485294234),(1580,12765709898993713274909),(1581,157784281153592),(1582,15168258157),(1583,34758794281953104282992662),(1584,37783396492986988710199325),(1585,1135039062661112010),(1586,1135039062661095628),(1587,12618009843415447429145),(1588,7158129430352400441490),(1589,12617969311018800898073),(1590,277331515718236839119298248748),(1591,277331515718236839119298248765),(1592,4381495706021261461097490666356870),(1593,2271889873848535090615370251567138),(1594,13651113095330674655303),(1595,1094478076094881962),(1596,13651153631026661310546),(1597,16175087821),(1598,4021727996733640753158),(1599,139104597016749),(1600,120410079993883),(1601,626472924218563573681246240962),(1602,139104395952309),(1603,9335169527061367455956),(1604,74962293173692761871327432),(1605,3039579),(1606,129757540491469),(1607,176478126538832),(1608,2535585957496681918855927258693666),(1609,282280555275775397087943393298),(1610,1558357077675171922),(1611,6899902026121131114550),(1612,819754099772031030),(1613,3394610777812659052558),(1614,132506990485703),(1615,1085495067505336465),(1616,819708464468508697),(1617,1085473624813813926),(1618,132506319544525),(1619,139104395796679),(1620,4612208489316651565116),(1621,176478126571608),(1622,3579082729848245289016),(1623,29319845722916825340444701),(1624,1585335794821431325),(1625,1085497266528657577),(1626,9150670557827808493737),(1627,1089975025887764626),(1628,73146911988722182323912850),(1629,8929066404872709161106),(1630,3579082725447916797974),(1631,3579078226249758515226),(1632,96768768655505),(1633,103366643802266),(1634,1049453075944235176),(1635,1540347076943732806),(1636,138554572824763),(1637,896316391606640786),(1638,128105319817350),(1639,1860102650487038022),(1640,2804242887868810387462),(1641,7121294495598012334134),(1642,871577495546550419284067745846),(1643,247603725590029681966163705866),(1644,6530584301839940329532),(1645,4612172460518827057181),(1646,1139544862318362829),(1647,1008927827197264073),(1648,1441220604597854264),(1649,1441220604597854256),(1650,139102986395821),(1651,8929070911221921120426),(1652,3579060207452397232153),(1653,139104395853929),(1654,7084346957107501006992),(1655,1585335794821455960),(1656,103366643761299),(1657,1558357077607989274),(1658,76473450466229296280797378),(1659,1085497266528559277),(1660,132506721845329),(1661,869296444452053046),(1662,132506990280785),(1663,4612208486566060326968),(1664,96218878623886),(1665,1288059732078313497),(1666,8412701700842472407194),(1667,1288079523287638030),(1668,1139544862318100653),(1669,1085473625619234989),(1670,136355885244596),(1671,76473561164708136510693570),(1672,9298249016216001405142),(1673,16443465941),(1674,114362766680203),(1675,65289890366482862352572564),(1676,15168307339),(1677,118211459817607),(1678,626471110534645705914879328410),(1679,132504708784326),(1680,1103514961828012178),(1681,1117025214578155693),(1682,2398346977998698528794),(1683,1135012671898673324),(1684,1135012671898673329),(1685,873796744135131270),(1686,7158124910807975280774),(1687,13087662239),(1688,8892339547163059224720),(1689,1085490669525139472),(1690,7895855044022946676817),(1691,15168397482),(1692,9335151502766045298876),(1693,111829918476942290041921591),(1694,13556883499),(1695,11409399883),(1696,8855446083207178027152),(1697,1878064824006098994),(1698,11437499272096421175334),(1699,1139540460714762419),(1700,11585073225236054728746),(1701,9298240001317547622554),(1702,8929305058264664907793),(1703,986404327542382734),(1704,824246153117778006),(1705,963870386017198219),(1706,1089992620221554834),(1707,1008906378531954727),(1708,1008893737973841936),(1709,73450324179379335143145558),(1710,128107064926350),(1711,8892294524910680924294),(1712,8043496572600890507354),(1713,128107467563142),(1714,57128607994349596349423751),(1715,119311374540934),(1716,15168282794),(1717,12617969311018801094687),(1718,1008875042450710589),(1719,1080966175754420251),(1720,132506319167658),(1721,3209985700644520189966),(1722,76170628652458287556067532),(1723,11806627844639076843550),(1724,8929021365024385925136),(1725,8929251051358054056050),(1726,8412584591307564245127),(1727,564559297937638673671957897362),(1728,837768498281513018),(1729,8412526042313250930856),(1730,34760196392146838867107869),(1731,71333560152741101678542877),(1732,7158183480145401471146),(1733,7158183480145401471149),(1734,810742502202261534),(1735,9335169500120043937965),(1736,9335169527061367193780),(1737,864790096045736000),(1738,37783396492986990186684445),(1739,864791740279365696),(1740,986399381686542483),(1741,102816753836205),(1742,102816753819818),(1743,101716571013289),(1744,76473487157030168680571050),(1745,995415378779332754),(1746,1139547061341249709),(1747,139103389049005),(1748,139103388950701),(1749,842269349196808334),(1750,8264857502583775559738),(1751,1116976276981882908),(1752,72846340947976033335263408),(1753,1008908577354244154),(1754,139104396050608),(1755,56524034363536646295732371),(1756,788217356300238983),(1757,968370137823658119),(1758,4612122917624928157722),(1759,73146948904731627220058258),(1760,8929205985121787617370),(1761,1139547611231781052),(1762,124258371461295),(1763,138553297944777),(1764,73753441132047226266411154),(1765,96768768532615),(1766,8892141388779454971934),(1767,76473265980763713637466300),(1768,8043492053604476100638),(1769,11678236702),(1770,132506319184045),(1771,1085497268139139241),(1772,1139516821147680944),(1773,1139547610761617589),(1774,139104060145757),(1775,9335174003719671251113),(1776,72846193360509896266252482),(1777,14698545294),(1778,139104597450940),(1779,8302021230351088861214),(1780,123708615549073),(1781,34760011924705551143452694),(1782,9150422813659485626426),(1783,9150548930945954291766),(1784,74959009283906837427200087),(1785,1008923974476701785),(1786,1117015867252736089),(1787,716156463526002742),(1788,1139516820946280621),(1789,128104850071694),(1790,58639839069350577686372486),(1791,896308694488260742),(1792,134702725243055),(1793,8458230325794783856397525666996250),(1794,8892393618398818992328),(1795,109413622153383),(1796,1859763),(1797,102265185853575),(1798,123709756399761),(1799,4612208486566060294173),(1800,114852565094406981922816029),(1801,1026941124584095886),(1802,74960522106096258035064984),(1803,128106460790951),(1804,869298094457921712),(1805,5111763976136230234897721209725122),(1806,16175112368),(1807,99517480624262),(1808,1117025211424039085),(1809,614091105974070521880817033383),(1810,828762948696850455),(1811,869281595943796752),(1812,309521584070553929408976486426),(1813,37783396492990288788684829),(1814,37783396492990288788676637),(1815,132504641331335),(1816,788216806007496734),(1817,114360954577031),(1818,114852565094406981989916701),(1819,1135039062660710570),(1820,4624869764775942602002249773301894),(1821,8412584591307564245134),(1822,6789226075725204021383),(1823,1116991675178483832),(1824,16242278570),(1825,117657274769542),(1826,14362460299),(1827,8412701692592913498251),(1828,846818694760842776950768074774),(1829,846824135148410040490903928854),(1830,9298249001915302977622),(1831,8892321541011289374784),(1832,9335137993066876199067),(1833,1085491769037635761),(1834,981871590588473482),(1835,1085473625417834557),(1836,132505178194072),(1837,9150634513634136809614),(1838,68915893012529460567990440),(1839,1085497267736412303),(1840,55617340012340322191499411),(1841,1139543211641413819),(1842,13651113095330339184727),(1843,76473708765689468830515373),(1844,124806650757288),(1845,8412557571359201657000),(1846,9298249016208954138736),(1847,1117012562744901725),(1848,1089990964980629597),(1849,9150404784419448447030),(1850,9150675031733708955702),(1851,8043694750228364476574),(1852,123709622501578),(1853,13872496542763753201720),(1854,873801694353686703),(1855,15167996043),(1856,1085463728873414798),(1857,788223404419457159),(1858,842270998262898835),(1859,103367622207080622914215958),(1860,36574286196927723263688721),(1861,66800641758581733673123995),(1862,824254950485901447),(1863,120410886242504),(1864,846779546565165203),(1865,1135039062660751530),(1866,11437499272096421175318),(1867,1139513522210095258),(1868,309521584070549411513885761553),(1869,6752224486891466080280),(1870,68915929865476964667949194),(1871,80273610948655),(1872,626470506366924333976865177776),(1873,119850727104539),(1874,1288149344155066382),(1875,3039519),(1876,9335137994163635978408),(1877,1139544861982597307),(1878,96768767647783),(1879,963853886832238615),(1880,1008905284121591904),(1881,86867525984283),(1882,837719562362544155),(1883,7896044219949998620695),(1884,963870386016215063),(1885,5608057922228349820951),(1886,98967590600806),(1887,1116992771199459367),(1888,10551947470166701629457),(1889,132506721845393),(1890,1094476967924981783),(1891,11437373169657520111647),(1892,10551803352778528759833),(1893,1445703312832978970),(1894,1441187618913443865),(1895,1139543210836107409),(1896,4340886311299181632979644197363738),(1897,547234178474543168018694234160),(1898,93469830922286),(1899,792729753027199111),(1900,1288055334031802385),(1901,122408351372412926619615298),(1902,117659421958230),(1903,131955757473878),(1904,123315045737123898500644930),(1905,124259512172683),(1906,596755105625115100309247983672),(1907,12766061180315008196639),(1908,66499000716590269586260054),(1909,842270998598443155),(1910,1414224295198343194),(1911,963836848294928470),(1912,5718927562596719779854),(1913,96768768688267),(1914,14765744275),(1915,963839046244343894),(1916,14362001455),(1917,100617126535303),(1918,14698545287),(1919,332151150858396478697785312159672066981919),(1920,963137300016918435382201303046),(1921,7651336278),(1922,779975674889402416646284910652),(1923,132506252435591),(1924,8744720575621217403051),(1926,9150670557827808493710),(1927,15839371434),(1928,16174915754),(1929,128107803181257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0e45387031701 0x19d422185bf1e19 0x381a5c0c52b0ac2 0x3c5612c8f0b9686) (w 0x2a245cd8341040a 0x23d45c088f708ae 0x175447f809911f6 0x3b4c4d54f1791fa)) (q (w 0x2c6447b847f04b6 0x357c22184570e5a 0x282c78b84091bc6 0x1c4438b899714ba) (w 0x235447d83910e1e 0x175447f809906c2 0x294a769c63d11fa 0x22fc7698f178c7a))) (q (q (w 0x3c660998a769da7 0x265c74a833f01da 0x2b3478dc2991472 0x2de278ec361159b) (w 0x2f342b083ff0886 0xcfc38487491416 0x3c7e47a852b1736 0x357c2d985ef1631)) (q (w 0x3c8604c84091bc6 0x3c840c58f1f11ed 0x23fc78e83030fb6 0xd8447e87370baa) (w 0x3b4c44689010532 0x14942b64ed3917e 0x3c7e0e482ec9e3b 0x1c0c769ced3114d)))) (q (q (q (w 0x3c861c38a788e07 0x78c0de81bb1b3e 0x1c141a082051946 0x1d404b89d50d86) (w 0x23da651c1470cd2 0x25945c08eb9032e 0x265c34e8a0b0f2e 0x95410283410e12)) (q (w 0x229c47d81471946 0x34f433a4b8184fe 0x1b0c3828a5d0682 0x148c292813302f2) (w 0x24450284870986 0x102458c868900ea 0x23fc13f8b8111ea 0x229c31e8ac70baa))) (q (q (w 0x8542de4b818bf6 0x207c5c087029947 0x3c8e1b587fc9703 0x3ae25c0c8a71702) (w 0x1d45de4f25832e 0x95a5dec1790682 0x4d43fe4f2780ea 0x112e22587ee9e53)) (q (w 0x3cae4dc869f1779 0x9fc796c9a911fd 0xcf47568aee9e5f 0x1b0c36287050d32) (w 0x8140e48b3c95df 0x27a403a825504ae 0x22343ed8eb915de 0x106c05a89fe95df))))) (q (q (q (q (w 0x5dc1f1861d0c3e 0x157c339867502d6 0x1e8435e869d0ac2 0xcfc79587090eba) (w 0x4943fe81350a7a 0xa6457788f911a6 0x3c940bb461d911a 0x3ca419f87090d3a)) (q (w 0x3cbc30e88f70c3f 0x2404453888d0532 0x187640f88a71e46 0x95c10281c915ed) (w 0x2e0430e49ff84aa 0x28840be461d8e06 0x37d47444aef8682 0x3cbc3814af791ee))) (q (q (w 0x2a842d78b92967b 0x95412b863d1c0e 0x23fc47d81bd0132 0x1b4a5c0c61d1352) (w 0x7cc7904e89841a 0x95412b8e890376 0x3a264d488ff0132 0x187438186691702)) (q (w 0x157c0938d449703 0x1c243838a0b0d32 0x27fc10281c9067a 0xdac04c825504ae) (w 0x23dc3fe87db0a7a 0x240414c81910312 0x1c0c44688a71702 0xe4230ecb3d0c3a)))) (q (q (q (w 0xcfa381c70f1e2e 0xd843fe81351e0a 0x229c30e8291117e 0x1f6c75c8b3293ff) (w 0x7244f14b33911a 0xbf41338ad2967b 0xe441c980f70602 0x1dc34e870f02ee)) (q (w 0x2ecc384899700f2 0x207a03cc361067e 0x65447b49ff93fe 0x4d403c87b71dfe) (w 0xb445c582050ffa 0x234c59989ff056e 0xa44446884711f2 0x229c45f83610c3a))) (q (q (w 0x3ec3434079903e 0x1e6769807893ff 0x2d401083e315a1 0x19cc20e804b0946) (w 0x5e40bb855f0ac2 0x282c3cb816d02d6 0x1c244cb86bd0d3a 0xdac09a853d067e)) (q (w 0x23e442387fd016b 0x1874148881f11a6 0x187c03c441d914e 0xdac40f841d11ee) (w 0x187414888a70ffa 0xb341658a78883b 0x23fc13f8e890c3f 0x1e430e86691352)))))) (q (q (q (q (q (w 0x3c0c47f4079883a 0x18762fd827b083b 0x2b4e4aa89971779 0xfe61fe83f90bf1) (w 0x22fc43b8e07087d 0x20243bc07504b6 0x8c443b828f013a 0x18b46f240818472)) (q (w 0x20420e82750da6 0x14c34582590d46 0x3dc07d8075040a 0x265c5e581790682) (w 0x18741c9870f12aa 0x17ec446884711a6 0x1ff409a88bf06be 0x1e4482825b103e))) (q (q (w 0x2b4c3814081914e 0x2e5c2fb46a3917e 0x3332381c62b0cee 0xd7c3514877805e) (w 0x207c3fe8135117e 0x1b4a040c081114e 0x1a04119862d0c3a 0x1c3c766461d8d06)) (q (w 0x23fa351cd0312aa 0x7dc47e85d51b6a 0x2cce0b0856c95a7 0x324a5c0c52d10d1) (w 0x374434841701be 0x1aec53d816d02d6 0x9ec64286d281bb 0x2b925c5c8ff04ea)))) (q (q (q (w 0x147c47a4bb38baa 0x180c099814708d2 0x180e4cb8777067e 0x2ef64ea807504a9) (w 0x1102576caed117d 0x9547038c938b5e 0x1e4482825715a6 0x1e4482867d1d13)) (q (w 0x8b411786829d9b 0x95476686330da6 0x1e4482825715a6 0xe440bc8a5300ea) (w 0x1a744cb870f15da 0x240414c833f0e12 0x1ff41af8135111a 0x20440f88a7117e))) (q (q (w 0x2cde1668b3695db 0x2402766c35f0ff9 0x223445382990102 0x2b3e09a8ace8103) (w 0x3dc07d804b0d0d 0x1a3c09a8bcb02f2 0x1af434e816d0446 0xc0417e833f0e12)) (q (w 0x23e446983930722 0x149445f888d108e 0x167c6d8404b826a 0x1ff4567804a8447) (w 0x287c619404b903e 0x1a1c02980550686 0x5dc0bc80f701f6 0x3b340254acf828e))))) (q (q (q (q (w 0x229c0408aed117e 0x20656689008097 0xa3a576c1331dd9 0xe140de82d91642) (w 0xb6603c89050462 0x29dc28f81031069 0xcfc0998b9b0d02 0x223430e89010532)) (q (w 0x28a4387899706be 0xb643fe88bf04b6 0x12c0c38079120a 0xa0420e4835914e) (w 0xd7c0258acd05b2 0x1f6c4468303114e 0xb663fe88bf106a 0x241416c861d0101))) (q (q (w 0x2234181804b00f2 0x1ff41af88350fb6 0xe12040c8bf114e 0x2645a088ff190a) (w 0x12c03c89051352 0x264744868285b3 0x2040258079120a 0x18a4340408185b2)) (q (w 0x2a2464e8b7e85b3 0x23ec47b8a250886 0x18760c7804a883b 0xe445a3830515d1) (w 0x15843ae87190d3e 0x28b452a88f71736 0x23ec2fb83f70886 0x2d4a41ac52511aa)))) (q (q (q (w 0x1c5c50585610892 0x294c61483910fb6 0x2eca566c8bf1206 0x17141fb4b538c96) (w 0x24142e2841c9767 0x149445388bf00f2 0x352220ec04b0102 0x107412c8ae7040a)) (q (w 0x9ec04c8a891c0e 0x2894221804b111a 0x1c3c4cb80810a4a 0x1ff41af88f70726) (w 0x107612d88bf114e 0x37d41818f1b15cd 0x11243db81870fb6 0xe4c387841d11fe))) (q (q (w 0x223447b8a25195e 0xd7c04085250096 0x96c45f88a70ffa 0x7342cd81ee883b) (w 0x1b84367868d007a 0x18f447e890314a6 0xa4c14b804d043e 0xd0419f816d1202)) (q (w 0x1c4c4cb86bb168e 0x1edc514870f0e22 0x10742a2861d1736 0x211c47c88d304b6) (w 0x1e44828239111a 0x1ff41af80810a4a 0x20d201ec8bf114e 0x2b340f7c8ff0b8a))))))) (q (q (q (q (q (q (w 0x1e4482888d11ee 0xd7c04085250096 0xf445f88a70ffa 0xd041028a64883b) (w 0x2e6c1c8870f132e 0x2414529841d0a8a 0xd7c040804b00f2 0xf445f88a70ffa)) (q (w 0x22345a981ee8097 0xd7c0408079120a 0x22fc025803d114e 0x265c5a3403d8ffa) (w 0x105c424404b8e1e 0xec5678511014e 0x4c44dc86a71436 0x1584076875d0ea2))) (q (q (w 0x20609a852d197a 0x7be47a84091781 0x137c26e82990102 0x261457b8901099e) (w 0x18b431a82db05aa 0x23e446986810c2e 0x23dc2248903108e 0xd9c347408191fe)) (q (w 0x1d444dc8603159e 0x234c29685610eba 0x7bc14c884711f2 0x18b431a83071202) (w 0x1ff434080810c2e 0xaf4481825b111a 0x9cc13b86d30702 0x9f43db88f70892)))) (q (q (q (w 0x10f2040c27f11fe 0x23d20f7c9511a82 0x7bc1ff8c330812 0x1ff409a817900ea) (w 0x1d743a889b91436 0x112404085250ac2 0x23fc13e87b711ee 0x65c768408184fe)) (q (w 0xe04340862d1202 0xc240cb87da85b7 0x1ff409a82da883b 0x1b4c40f8081083a) (w 0x2234481827304ee 0x65c7688f0285b7 0x107416d85451736 0x23fc446881f0102))) (q (q (w 0x2bda040c90304fe 0x1a0430b8189135e 0xb6e3db83811206 0xffc301c09903dd) (w 0x286c47a8b9b0a22 0x112429285610ea2 0x187647b88ff0f6e 0x180e30e84090c05)) (q (w 0x9cc13b86d305b6 0x64413f88ff04fa 0x241444688a70102 0x1a02040c03d00f2) (w 0x7fc6da42db85aa 0x23fc59c8af68c3b 0xb6c1d046cf8c3a 0x30342fb42db8702))))) (q (q (q (q (w 0x3cac2e2875d0dc3 0x20d645381350a5a 0x17dc28e84351bf5 0x2c8433b8d0d177e) (w 0xd6447b883511ea 0x1582566c3830da6 0x2b4c3ae8cc11a6a 0x23dc2968acf9e56)) (q (w 0x25c7744ae7826a 0x2b4c03082570812 0xe0c3698ae711ea 0x2b3447f835905b6) (w 0xf404087fd05b6 0x2b364538079120a 0x25ea569c5cd0da5 0x2b4c19687db1bea))) (q (q (w 0x223434086830c2e 0x1ff409a82db1206 0xbec4538079120a 0x204566803d0742) (w 0x1e4590890492f7 0x19dc67e8984959b 0x26bc6fa8acd0c2e 0xf448188f70312)) (q (w 0x2b364468079120a 0x94c32481d91ab5 0x343433e840f0b5e 0x4cc5cd85210a3e) (w 0x1a7c5a34ae78da6 0x260c4e88ac70eba 0x26bc3db87db1bea 0x23dc481818d0312)))) (q (q (q (w 0xe0c1ac888d15ce 0xb6c4538acd11fe 0x2414040897b103e 0xcda566c03d00f2) (w 0x6244d787b70d9e 0xb6c56683a1031a 0x2414446897b103e 0x204481803d00f2)) (q (w 0x3b7c3818b208d9f 0x23ec768890111fa 0x1ff4453813511aa 0x24140cb87db0612) (w 0xf4367808100f2 0x1c0e40f888d1206 0x23f447f86171cf5 0x1b1430e89730d02))) (q (q (w 0x241416d8d03066e 0x240c20e83a100f2 0x4d40cb87db111a 0xf404087030ffa) (w 0x644453881f0d9e 0x23d216dc03d0d9e 0x23ec1fb883514aa 0x4d456746cf91aa)) (q (w 0x1ff436788ff11ee 0xe041c1867b0da6 0x1e448288a706b2 0x23dc16d85250102) (w 0x3b243fe46cf807a 0x37d42af875d1372 0x23dc292888d0fb6 0x20d61fb8ea08e07)))))) (q (q (q (q (q (w 0x25ee46a88fb0ba2 0x25cc30b8eef0ca1 0x11242b087550cfe 0x1edc4bd88ff15a6) (w 0xc9c19681930da6 0x1b3c1d082fb0e06 0xf403c8905114e 0x23dc16d85250102)) (q (w 0x36d430144499206 0x1d544b986570b2a 0x6244d78df50abe 0x23dc224881f031a) (w 0x1e4482888d114e 0x14940408903007a 0x3b4406e408185b6 0x340c75c86c3175e))) (q (q (w 0x149444688f9103e 0x37c23b40dd8fb6 0x1bc0da81690e42 0x23f414b81d3039a) (w 0x1a6443482e905d6 0x1b0c36286bb14f6 0x3ae4768836306ce 0x3743ed87b71a06)) (q (w 0x6440cb8199103e 0xf6c47a8b9b083a 0x20451685450ffa 0x23e446982db0a4a) (w 0x229c46a884711f6 0xf403c8905111a 0xe6479640819206 0x1e4482803d0102)))) (q (q (q (w 0x1e61c186d2807b 0xf4040cef910e1 0x3764b98ad4807b 0x3c0206fc2891d85) (w 0x3dc4ff41d3827e 0xb6e2958672852f 0x1e220ec6310e59 0x1f434940798702)) (q (w 0x17142fb444980fe 0x180e75c881e88ef 0x3722367c4cf0ad9 0x17e2381c61501aa) (w 0x191401e472188ae 0x1d842c183d092f7 0x137c4b98edb0ca2 0x33fc54584750e26))) (q (q (w 0x23dc1b089010722 0x393446988f9114e 0x11d6481890512f6 0x16f4586806507d9) (w 0x1e8412d8f2a935f 0x14ac0a38c150c1a 0x358c5ce49ff86c2 0x23fc2fc8e5b012e)) (q (w 0x282c2b084430bd2 0x3054306879f04b6 0x240c453836111ee 0x229c4ff88f51dee) (w 0x20447b89011206 0x1fc4133896893ff 0x3bdc0c3860d0f6e 0x211c47c88d30ffa))))) (q (q (q (q (w 0x207c453836111ee 0x25ec4808e4d13fe 0x11d418983110fb6 0xf432089051206) (w 0x1b543a084e288eb 0x183650d8c3289c7 0x1f6e11582330b71 0x1b8222fc45f15b9)) (q (w 0xf2370c6750b7e 0x11d445f49698c82 0x1b4c7108e6688eb 0x21ea4bdc31d064a) (w 0x2cac221843516c6 0xbec178897b1bea 0xbc601e86451206 0x3b41ac8d4705f1))) (q (q (w 0x32142928baf0ee2 0xf413d824b0da6 0x229c0a382050b8a 0x388c21a825690f7) (w 0x23d4178887b08ee 0x2c4c2d983ff0812 0x23ec3b78da50b8a 0x19fa178c81f007a)) (q (w 0x9ec30e487b85a6 0x834711825292f7 0xb5443d49ff84ea 0x17144ff86d310f7) (w 0xbc447f49ff91f6 0xf44bd89fe85e3 0xac428c816292f7 0x93464282f9030a)))) (q (q (q (w 0x23ec13d89ef0496 0xac601e82151aa2 0x36d455080991bf5 0x171458985b30562) (w 0x25ec01e876f11f6 0x23fc23a88bf05e2 0x3be443889a912d2 0x195c24e862485e3)) (q (w 0x14dc71444758ca2 0xffc20488f51736 0x2c043fe890102e6 0xf446a84570c8a) (w 0x22fc453836105e2 0x240c47e8edf120a 0x12760ff85f482e7 0x5ce01e864102e5))) (q (q (w 0x23fc2e284571e19 0x25544ea85d500ea 0x189647e88f511f6 0x2e1a4b4cecd0725) (w 0x23f42ea88ff0b8a 0x1c3c4b4825b12f7 0x22fc0b982f10c4a 0x21ec1584625914e)) (q (w 0x171458989ef0b66 0x1dbc2ea897b11fe 0x189440f803d11fa 0x25ea158c17305e2) (w 0x151447e85d51716 0x2040b982f10562 0xac62d183c882e7 0x5ce01e864102e5)))))))) (q (q (q (q (q (q (q (w 0x2032178c0630fb5 0xe42312c8090c32 0x1bcc1504969860a 0x252c29589128de7) (w 0xe44336865292f7 0xa4098466d8f0e 0x2b361308b0e93ff 0x1c72567c52b1956)) (q (w 0x293c763405980b2 0xd5c1168388949f 0x1adc0a54ad386a2 0x106c33a414b8d1a) (w 0x1a3617e8c510e46 0x201435bc5d5100d 0x2b762ec893c95ab 0x5e2573c09704ad))) (q (q (w 0xea425f4af792ae 0x95c05e4b0f874a 0x96c03a81c9047a 0x69c06086f2847b) (w 0x1bce2d085f88183 0x2f259ccc690179 0x9ac1ca4b5384a6 0x2f25c5c30116c7)) (q (w 0x8040984b9b8bb2 0x3fc5ef89be9957 0x34362ec890c99fb 0xb6a69ac0911685) (w 0x176449f4d4194ba 0x352603d89fa9a8f 0xd5a6adcdab0179 0x349e10983531a4e)))) (q (q (q (w 0x26ea6d8c2131d05 0x25c12c4dc98392 0x35261308d489c43 0xd5c12982911e3d) (w 0x396e53c80bc9c53 0x11273dc4d50abd 0x350c3614e8387fa 0x25fa6a1cd0708de)) (q (w 0xa1c2fc4e898a56 0x1f42750c45b0b42 0x1f524d1cafd1346 0xad25b5cafd16d6) (w 0x3d43e542b58a56 0x35c2766c4b51d72 0x75c12b4d71841e 0x4474e427984f2))) (q (q (w 0x172c7874e9d838e 0x1fec2968ba69da3 0x54008815c9da7 0x27164e286ca9db7) (w 0x3b7e1bf837d1d61 0x3b4a774c07b1ae5 0x17144a14eed89aa 0x35ee4978d7a9ddf)) (q (w 0x3bde3e283050f5d 0x3bfe1c9839104c2 0x1ee2780c5a30bf1 0x20c2782c7c70a56) (w 0x4dc4874dd19ba2 0x3b6c1ab4f0d900e 0x8ec1c94f0f9d3a 0x2554382870f0682))))) (q (q (q (q (w 0x110c595423b8d86 0xc146564f1b8ac6 0x176448d4cad89aa 0x3c6e26a8f1a9e3f) (w 0x275412082451879 0x9161b081470476 0x193a790c477100d 0x232a791c5790aea)) (q (w 0x3fc4474ceb99d6 0x106c6374f2591ea 0x752637c66f0ce6 0x8fc5084f2987be) (w 0x240ae4a118d8a 0x1e147874f2b800e 0x3cbe2928c849e1f 0x23f202cc41100b1))) (q (q (w 0x4143924f3189aa 0x32641828e3e9e67 0x2c00a874e9e6b 0x5439a4f378022) (w 0x181279cc0110016 0x12f279dc29908de 0x3a721e6c4bb079a 0xe0c7334f3d8456)) (q (w 0x3d0609a81789e7f 0x341a2d3c1bd0b4d 0x20c27a1c52d1426 0xa327a2c8b913aa) (w 0x3d0a7a3c1bd0382 0x175c39a4cf999f2 0x3d2e03d8f429e93 0x27427a6c5d91051)))) (q (q (q (w 0x2c4264f4f931a 0x6727a8c0150022 0x3ce27a9c3a10512 0x242c7a84f399256) (w 0x3d5627088b69ea3 0x39ac7abce9d0cb9 0x1ec3d84f5994d2 0x13844a54f5b82f6)) (q (w 0x3d543e94f5d8fd6 0x3d7e0798bca9eab 0x1e927b0c53d1015 0x3b060a38ec11756) (w 0x12d47608eb71eb5 0x1fac26b89049d83 0x3d867b0894a9eb7 0x1f8a7b1ce590bed))) (q (q (w 0x39343394f6589ae 0xed2726c9051206 0x1dbc68c8f678812 0x307a68cc4430472) (w 0x1d44526875d1372 0x149468c8f4d0ac6 0x34661e58b0a983f 0x157c3a88a4d097a)) (q (w 0x26e4079817b00ea 0x3d3460f855f0eba 0x307c2958d0c983f 0x243c4728857004a) (w 0x1ee27b4c9451282 0xf2c21f845b1d82 0x5ec25e807500f6 0x1d743a889b9149a)))))) (q (q (q (q (q (w 0x3b04557855e9d83 0x307c07981250ab2 0x19147b44ec189ae 0x175c2ec84d7183e) (w 0x70479f4c1f9d82 0x2e662e28b989d83 0x8e479fcec10e6e 0x3dae5868e449ed3)) (q (w 0x307c7b4cf6912a5 0x307e11c86410c8a 0x3a7418d83771ea5 0x16cc2de857f0b92) (w 0x4942ac876f0812 0x1dbc6884f6d983e 0x191425a8f6d1edf 0x2384648893a9edb))) (q (q (w 0x3246486893f10a6 0x19147b68f718bb2 0xc6c7a94f6d89ae 0x3b04735834f1d3a) (w 0x254c1bd8a690732 0x8e460f8f6d0c8a 0x3a3a7a9c1250ab2 0x39640ce8c9f0b46)) (q (w 0x12d409285591ede 0x3d4c26b86451ee2 0x327e14289528b47 0xc7c60f85a31bb2) (w 0x2eba2d1c2391ea6 0x3d1448a4c1f87fe 0x22e40a389149e8b 0x3db63238ef89ea7)))) (q (q (q (w 0x3dbe32386411205 0x3db27b9c23912a5 0x85c2de45a38b46 0x31fe1c18c7e9edb) (w 0x35bc4e18bd3121d 0x173431b8c7e9eeb 0x36cc45443838706 0x168e2d18f4c8c6f)) (q (w 0x22a2146c2330519 0xaaa7bbc7f5026e 0x17643f14f7986d6 0x2014716893c9ef7) (w 0x1764458893f1276 0x1764798893c9efb 0x190432386451efa 0x3df605a88049e63))) (q (q (w 0x3cfe11c83991e7d 0x3dfe5e589650ffd 0x3cc411c8f3f12a5 0x190456e4f318c8a) (w 0x3e060d685bc9e7f 0x102452e8c5d160d 0x13542af8c910ea6 0x201447e853d0c32)) (q (w 0x3cfc2ec893f1276 0x317632386450e6e 0x1fc2401c8031e6d 0x148a79bc61909aa) (w 0xd2457cc52115f2 0x2f0279fc4090b7a 0x3e0e1e1840718c6 0x572778c5251de1))))) (q (q (q (q (w 0x39840328c851ca2 0x39ac32e83511d3a 0x39461bd8a691a16 0x8e4322873712a6) (w 0x8e464f8f3118ba 0x39867988c5d1bb2 0xc8c18f8d8f0f99 0x3174730831b0642)) (q (w 0x23d22d1cf310b46 0x24043fe890517d2 0x1d7434f8f71114e 0x1d4c52e87511436) (w 0x37d42ac8aaf0abe 0x27f47b34c5d8ab2 0x190439b823918ba 0x27f632285a30c8e))) (q (q (w 0x31763f284d711fd 0x39863e984d7114d 0x3cc63e484d70ff9 0x27f62d1818913f9) (w 0x10c2023c201008d 0x2647184237846e 0x38c60858e9a8863 0x3b0274dc2df1d99)) (q (w 0x7041c14ec18732 0x1fbe1dd87ee8707 0x2c024a7c3c5129d 0xbc6b24b018776) (w 0x25ae067896a9acb 0x2a82225c3bb0895 0x7047334aa19c3a 0x36de0a68db69ccf)))) (q (q (q (w 0x1da2636c57718d9 0xefc11147698aee 0x279e70e89e68447 0xaba745ce8b06a5) (w 0xeec4a742af9e46 0x88e1dc8222929f 0x289a766cca51f05 0x1cc43a7875b1c56)) (q (w 0xd441ac82171c57 0x19046fa82f506ae 0x5fc0c485590c8a 0x27f42d18113022e) (w 0x36640d7835085eb 0x3b342048f3f012a 0x15643228737161a 0x5545ac82f5030a))) (q (q (w 0x3a72586c9fd0b46 0xa1415185d9124e 0x342c1d0835106a6 0xd647b88e4c9e7f) (w 0x157c3a98a5d1e7e 0x19046fa8b0d155e 0x6242ac89fd0c8a 0x15fc3c24e4d8b46)) (q (w 0x2aa655485b5069e 0x1c4053812902d1 0x19bc1ba83150ed2 0xaf430c8c15171e) (w 0x3d4448a89130ffe 0x24443dc87dd11ea 0xffc22185111096 0x78401b8441087e))))))) (q (q (q (q (q (q (w 0xa14554834b05f2 0x1cdc2ee83a104b6 0x1a9c68582f5031a 0x1d4450d875d0d7e) (w 0x1d544b9875314ba 0x37d45868aaf0abe 0x156411c86450c82 0x39340c081330312)) (q (w 0x2a053c9fd0b46 0x38ac17c8e1d03b6 0xd641a3839d06ee 0x19143208df5014e) (w 0x342c17a81890ab2 0x168c726814d02a2 0x3a741a740a793fa 0xe6c70e82ef1b36))) (q (q (w 0x29c18f831b073e 0x29e7b9864713fa 0xd441158c9f1cd5 0xdec53482390e66) (w 0x14b43d34129814e 0x18d42a741698f72 0x3a742d9867f084e 0x2c4c14285c51cc6)) (q (w 0x5546c7873712a6 0x29a42ac82390252 0x29c6ec85a306f6 0x8bc74e41298c82) (w 0xbbe177834e85eb 0xc6c1918d9105ea 0xdec5348129063e 0x1e147ab4129814e)))) (q (q (q (w 0xc8e09e8cbe862b 0x35ec4018d851b01 0x2dfa1a3cf510da6 0x12bc2a783bd0856) (w 0xdd60e286830cfe 0x4a405382391ed1 0x4a41cc8f728253 0x3c7a053c645014e)) (q (w 0x17fa094c0a70322 0x25cc3bd864f0b0a 0x11bc2878a7f0e8e 0x29e0538f1e8b0b) (w 0x24fc4028c430fc5 0x2e722d1caa5121a 0x3014317890d0796 0x1efc3f1845700f6))) (q (q (w 0x18be7b985d91052 0x18bc353c5d91275 0x18bc26d8f7a8c5f 0x6640cb8add1df2) (w 0x19043228129014e 0x4a66f688a6814f 0x2032317cbe9121d 0x14dc3fa4747827a)) (q (w 0x387c17c47b99152 0xddc71f49fd859a 0x2c3c4694a7f86f2 0x301611a8e36961b) (w 0x310e402813d1219 0x29c64fc2770179 0x94c1098386997f 0x6ec0de80bd03ae))))) (q (q (q (q (w 0x29c26c2c31f0742 0x29c6c24a7183ae 0xab40d74cbf997e 0x2aa61098aa89b0b) (w 0x22ca6c7c5d51921 0x25044a288071c6a 0x157c3a98a5d1b1e 0x3cb46fa8d8f955e)) (q (w 0x229c26a88aa9b37 0x363e6c78f2c9bdb 0x363e6c784d51e59 0x22ac6cacd951001) (w 0x248c47b891f120e 0x26dc39b8d111b1e 0xe841398aa91b1f 0x33246c44e1f8e6e))) (q (q (w 0x34446cd4cc98426 0x3324190897d0e6e 0x2f465f8e1f073e 0x1f926cdc9b7014e) (w 0x1f8a70fc8ff09b6 0x3322726c8fd09b6 0x3cb605e8aa904e6 0x29343d18d111151)) (q (w 0x136c30c89890f0e 0x22d445988b11d6e 0x22dc3e988a71172 0x34442d148a78e6e) (w 0x175449d882911fa 0x344431745a38e6e 0x1b0c3828a7b14ba 0x35bc41588071756)))) (q (q (q (w 0x25044a288ff0fca 0x168e45387370b46 0x26da317c5d51c99 0x1cdc79685a38b46) (w 0x6440cb8cbf014e 0x84c71b48a79b36 0x1cdc6c7898986f2 0x363e45380a7017a)) (q (w 0x1f944158f5f100d 0xde44c48b2c9b37 0x64439b85a306ee 0x32fc4538d8f032e) (w 0x17246c14379814e 0x9fc18d8aa11c3a 0xde45a780bd14f2 0x29c472e45a3814e))) (q (q (w 0x29c05e8e1d114f 0x26262d1839d06f2 0x29c05e85af1abd 0x38f405380bd14ca) (w 0x1892596c0a7017a 0x32fe33a86710a7a 0x363e12a85af0d11 0x33040ee819d0116)) (q (w 0xe1c30f8b2d033a 0x2f41ce8aa1046a 0xe6c4c48049014e 0x2142596c3790b46) (w 0x35940828cc19c56 0xd6412b806105f2 0x16a41df84889c57 0x10d40af85f901b2)))))) (q (q (q (q (q (w 0x1cdc08285bd0812 0x363c12880911982 0xb5c1ac8e2b03ba 0x3665508235070e) (w 0x20f43a7813515dd 0x359407681050e4a 0x18417c820500ea 0x12261ac825304ae)) (q (w 0x4c21fcc3f90089 0x12240ee83f905ee 0x187c16b80d9099e 0x1245508235070e) (w 0x2f459681930312 0x168c1cd839d1312 0xbba06cc379014e 0x29e470c8d830416))) (q (q (w 0x229c13f8e1d169e 0x17e217bc27f1c3a 0x2e5472c84899ac6 0x94c12b85af1aca) (w 0xefc5558e1a8c3f 0x1d642d48b9d0772 0xee670e8e590bf2 0x19d433885370c49)) (q (w 0x1cc2453c6711b82 0x149430c89898986 0x187a555c6750ce2 0xe6c0248aa10772) (w 0x2f413f82f70b46 0xde406c81970322 0x24472240d9814e 0x20147af882885ef)))) (q (q (q (w 0xde647e88b10fc6 0xe6e47f8d9b1165 0xee649184d51209 0x3622d1c4d51235) (w 0x93421e40d98c8a 0x175449f461f8b72 0x362660c945165b 0x1d44ea40d98c8e)) (q (w 0x366e09a833e9acb 0x17644404dc186d6 0x14dc71a4881927a 0x109c0c8854e9c37) (w 0x16cc72886350a32 0xc6c73185c50cfe 0x399c7ac8e6b1d2e 0xdec5a78a690e6e))) (q (q (w 0x2d3e06c89530c8a 0xe0c554827714e1 0x3645a7873706f6 0xe0470c4aa98c8a) (w 0x7bc55a8bc0969f 0x386604c84091bc6 0x25044e18585121d 0x16162ea894311fe)) (q (w 0x2014715c3231219 0x185c2c288fd1522 0x273c1a3838105ba 0x58c06980c712fa) (w 0x11ac0c28aa30266 0x2a347b580991c32 0x6440c681891bea 0x254c39b8df91552))))) (q (q (q (q (w 0x81419e434781b2 0xd1e32283468b0b 0x3af475889830f79 0x1f3479c8e3f1b06) (w 0xbec4a980d90706 0x64418f83210636 0x19141a3839f031a 0x1f345dc8802868f)) (q (w 0xe0403c82051b1a 0xe8413c825506b2 0x1e60ce827d0116 0x24340bd80751615) (w 0x1d740a383cb1372 0x3cc4e889a719d2 0x20a448d87bf133a 0x9e62ea88fd0fc6))) (q (q (w 0x11a43dec5251355 0x2aa403c89ce8f9b 0x3644a98383068e 0x3ce42ea8ebc80f3) (w 0xe0c03c831b063e 0x2a44715407981b2 0x378c4a884668637 0xc6c5ec831f8812)) (q (w 0x1d744dc817900ea 0x201455287bf13a2 0x175447e88291236 0x3dd218dc9cf0e6e) (w 0x130a1c1c90f08de 0x25c1d087350cf6 0x16f42d9831f049a 0x24741c18bd90812)))) (q (q (q (w 0x3dac18d88ff1282 0xc844a98737068e 0x36455480790326 0x23fc26a891c80f3) (w 0x168c49e431f9286 0x1e418f85d511fa 0x11a42a289aa80f3 0x3a1c25d890d0643)) (q (w 0x1b1452387e301e6 0x24f449d882906f2 0xde64d481970baa 0x3a1c25d8321121d) (w 0x1f9436280f3148e 0x23fc4a0839b1056 0x2aa40cb83791286 0xc8603c80d9068e))) (q (q (w 0x250a1a3c62f1369 0x65c19083471c3e 0x37b445b407980f2 0x1e632280788643) (w 0x20821a3c52d1225 0x1e21bcceb31d46 0x191c05340798c8e 0x171472f40a7817a)) (q (w 0x19146c187371546 0x9fc6d28e1d169e 0x1e606c8079014e 0x182053c20b1d39) (w 0x6b471b406183ae 0x44c6db82f881b3 0x8d46784383855a 0x10f41198ab28737))))))))) (q (q (q (q (q (q (q (q (w 0x103404882550b72 0x175439445a3842a 0x352a401c7350c5f 0x324447e4aa39612) (w 0x175410985bd0812 0x2aa64a986470e6e 0x1cd2551c2111545 0x84c2da8e370736)) (q (w 0x254c554839b9546 0x191c47e4aa38e6e 0x254c1cd84d50baa 0xe6e32287371546) (w 0x14942958ef51219 0x24fc49d862f181e 0x18be4a985d50b46 0x2a8e295879905b5))) (q (q (w 0x2aa62048c630985 0x1cd45548aa3121d 0x251473683610b46 0x1cdc4e789d30c5e) (w 0x18be03c839b12a6 0x13545a7c64702e5 0xe6c03c862f181f 0x34bc696439b8c8a)) (q (w 0x324604481848c5f 0xd4c1a882ad0359 0x42e0858f3299d3 0x148423485251695) (w 0x20c3354b4b8a46 0x149454a8a2e8cd7 0x143c24c871c9a97 0x53c4e144998a22)))) (q (q (q (w 0x37e639b8e7e9b6f 0x1c3c393830b04d9 0x5dc4d38955088e 0x172c056846684db) (w 0x95421e895100d6 0x85420685b90122 0x2b610a8ee280d7 0xe6c035c55900d5)) (q (w 0x191c721430b92a6 0xd5a185c30b00be 0x9b2223c213055a 0x51c5d785290a4e) (w 0x1a241ff8409121a 0x9e441483130116 0x3b408281130fc6 0x249447088530ab2))) (q (q (w 0x26cc21f426d8baa 0x29f428983cb1436 0x172e3228a9084f3 0x9e634483ff04f1) (w 0x1d44a68f4f13a9 0x24340a385cb04f2 0x121c18d49b38baa 0x10241f685230116)) (q (w 0x9b453b88291366 0x2324546855902e6 0x111c4e785d5124e 0x1c644b985e684db) (w 0x2c0a18dc75d0eaa 0xc6c2b185e90bca 0x303c323826c8637 0xe6c03c8803088e))))) (q (q (q (q (w 0x2f4a136c30b12a6 0x243447e84d50b96 0x201429686470b97 0x4cc0ab85d5121a) (w 0x179e136830b1006 0x172c4d9c52d1009 0x17541368133121a 0x352c137894c8b97)) (q (w 0x172c20489ab0d12 0x9b440180d5181e 0x1e418585d51192 0x29da136c6470bce) (w 0x1ac39a85cb8226 0x179e13689530736 0x31a45a187db051d 0xd7c61487e5030e))) (q (q (w 0x54c45988071386 0x19c02f806502a2 0x29f64658013001e 0x264581c69f179d) (w 0x157c1af825b0eba 0x303c4598807195e 0x29f439a814d1b6e 0x1e42f381331196)) (q (w 0x254a2f3c26d12a6 0x29f61368735088e 0x2f3e23786451281 0x12dc2b183ff0df9) (w 0x29ec52387510a26 0x275436186c512aa 0x23fc5e7827900ea 0x20ac4878647028e)))) (q (q (q (w 0x1bf613688b30bce 0x1d42af8d6f0a0d 0x102429083ed0a4a 0x1cd400b892b0dfa) (w 0x179c415806b14fa 0x303c1cd895304da 0xe6c03c806b14fa 0x191c18f406b92a6)) (q (w 0x30a632388fe94fb 0x243c4e18bd3179e 0x29f437e813302ae 0x1ac18587350ab2) (w 0x1d428346fd84da 0x2cbc29289510abe 0x29f437e84091356 0xc2c39a801701aa))) (q (q (w 0x20ac495839b0ab2 0x1ac099826d0bce 0x9b604689e080d7 0x1d6a035c06b136d) (w 0x21ca185c14d02a2 0x6a4302439b8bb2 0x1cdc7b541a7834e 0x1a468a41a98c8a)) (q (w 0x10e02180b08a0f 0x27f20d4c6470351 0x26cc01245e79592 0x23f449d86fd89aa) (w 0x191c2ec885311c2 0xebc0d74873817a 0x111c10983570b7a 0x6a439b887313c3)))))) (q (q (q (q (q (w 0xe6c48648738c8a 0x41417c439b90e6 0x1cdc4f0839a820b 0x2d8a1cdc6450352) (w 0x1a142db48738622 0x8542068091087a 0x1a1642183c88b6f 0x182421c5d91161)) (q (w 0x13547b8406184f6 0x2c4c1168e6693fb 0xd845514a7d9732 0x2f3e49f8b638c32) (w 0x1cdc53e89fd169d 0x1ac03c839b017a 0x2d8c5134b4f8c8a 0x2d8e420883d0e62))) (q (q (w 0x25cc40885890c9d 0x157c3a88755149a 0x22d445c86190a56 0x17fa657c4d51162) (w 0x1d440a3877715b6 0x1b0268ac55f17a6 0x1d44289856307fe 0x2754361895514f6)) (q (w 0x37440a3827900ea 0x11bc1e5858f1a2a 0x51c03a82788d83 0x157c2958dd11e8a) (w 0x1cfc52689b90ea2 0x2d8c2e586c11022 0x6a45a78caf09aa 0xe6c03c817308de)))) (q (q (q (w 0x9e45e788c884f3 0x1e40b98caf09aa 0x105466842798736 0x3f44ea8c330cea) (w 0x26e450d8a5d12ca 0x1d743a88753105a 0x14ac1b0855f0b96 0x9e4466885b1292)) (q (w 0x13545b180b3195e 0xe6c0d48b4f02e6 0x397c12b427980f2 0x3604360c27b03ae) (w 0x11bc6128525190a 0x17142d983ff116a 0x1b0400a4bcf8e6e 0x33462e28c85148a))) (q (q (w 0x172c50d8c331059 0x157c612875108de 0x6b45e78cd10a4a 0x2c4c2d983ff075e) (w 0x135413c8da50b8a 0x6a41cd807902e6 0x191c39b806b169e 0x9e642a89d48353)) (q (w 0x21320d4c6450351 0x343405e87370b6e 0x75c1294b4f80d6 0x17246914bcf84f6) (w 0xd845578ca89a2b 0x23042ac89150c32 0x5cc26a89111152 0xcf41ac8d909a97))))) (q (q (q (q (w 0x412152c291054a 0xe5418987dd063a 0x54550825b0496 0x1c6434f82a50d82) (w 0x1494102855f0eba 0x352c66885c51626 0x343405e8b4f1baa 0x2304035817309aa)) (q (w 0x6a4454890b00f2 0x191432387370736 0x2c4c1168b98802b 0x1a40078c38820b) (w 0xe6e4418ce88353 0x2784441c40f1871 0x17644354b4f888e 0x1cdc00a8647169e))) (q (q (w 0xd4a435c0791192 0x6a65ac8ce90352 0x17d2441c00f1105 0xbe40f081f717ea) (w 0x147c29080d10b5e 0x2a2c65482fb0a4a 0x1a9c15683570c32 0x220c6a380bd1d3e)) (q (w 0x2d3c05e81a906b2 0x21ac00a873700d6 0x135477c41a98c8e 0x6a60d480bd0c8e) (w 0x6a44f082131dc5 0x23220d4c0150e6e 0x10c3f341e18bb2 0x10242d940438f86)))) (q (q (q (w 0x1cdc00a806b0b8a 0x3c020d4c1a910d7 0x2f2441c3c90e5a 0x3dac1da4a8b83c2) (w 0x3a7a5a7c7370812 0x147c2908485081e 0x24fc1b082aa881f 0x14942ec88b11276)) (q (w 0x2a2c05e8b4f081e 0x303c03c80150352 0x2fe2207c0790352 0x16cc29085bf0a4a) (w 0x234428fc6190812 0x2d3e39b88cd1b2e 0x16fc29287991555 0x10242db85b30a42))) (q (q (w 0x1cdc28f88b506c2 0x122421d451f969e 0x93425384850e5a 0x148c2de8521144e) (w 0x24dc20485b707da 0x103c39b8b590a3e 0x1e403580150352 0x560d48079181e)) (q (w 0x520d4c5bf1939 0xfcc098401590d6 0x191400a43ef87de 0xfce396843a802b) (w 0x1fda207cb631099 0x36f2244c8d10a7a 0x1cc45138a0508de 0x9447e451f909a))))))) (q (q (q (q (q (q (w 0x214c470890d1276 0x32fc48a47998bb2 0xffc2df83590a22 0x84c2de85b519e2) (w 0x286c52e8799017a 0x18e42af87510ea6 0x1cdc58481330a3e 0x255403a8d068a3f)) (q (w 0x96c5d2821304aa 0x1764630881f017a 0x234c47c87fd029a 0x22fc47e8901108e) (w 0x135426f88f5140a 0x1e4323851f0772 0x5439b8b090ab2 0x28141b98f368a3f))) (q (q (w 0x191c3988a271082 0x2c2428f81570e9e 0x147e39b801500f2 0x1d3e39b8b090029) (w 0x277a3ccc9fd02e5 0x1dcc5b081e9044a 0x202443c8c311776 0x2974466892d1292)) (q (w 0x1d4c23787190d3e 0x18e42af8bd30eba 0x5cc0598133195e 0x92c6c78e22909b) (w 0x86c3cd486b84a2 0x25cc67183410c9e 0x1e843ce87190d3e 0x21ac2da85bf0ce2)))) (q (q (q (w 0xc3429d853905f2 0xd8451d8ca905f6 0x244448a88a90c32 0x235c425890b121a) (w 0x1e6405e884d1182 0x1ac39b813305be 0x1d3c20780cd01a6 0x191c00a80790a3e)) (q (w 0x103e28f8079181e 0x10243a7ca371f01 0xd8430c8ca90a4a 0x20f43988a271082) (w 0x12247bc47998e6e 0x228446688d10fee 0x1fc61b987f08913 0x1fd454987bd1951))) (q (q (w 0x1b5c4ef47bd8fe2 0x1d7418880b50d3e 0x23a442d882d116a 0xdcc65889a112de) (w 0x15e431286230c32 0x266c2af40b58f7a 0x26ac2de8525040a 0x2d445c8a930812)) (q (w 0x2cc06a814f0912 0x1cdc58481330f32 0xb7c28f840f181e 0x6b205ac01500f2) (w 0x2c4c58485b3075e 0xdd46c8440f8b8a 0x1cdc2e28b130692 0x2d400a806b0ab2))))) (q (q (q (q (w 0x122617d82f886eb 0x541ba8157081d 0xdd603580b50e6e 0xbe2207c4890729) (w 0x14441258f5110f6 0x1d443608a1b1542 0x334426a85250abe 0x6b40b980d3019a)) (q (w 0x348c1ff83af0c8e 0x2c4c53e8b090b66 0x5409980790b8a 0xdd403580b50e6e) (w 0x19c02f86888a3f 0x1b5e16983848c4b 0x146464283850d05 0x171453e85b31a46))) (q (q (w 0x1cdc05a83750a3e 0x191400a806b00f2 0x2d622d866a802b 0x22021bac08b1d01) (w 0x9b417b451f802a 0x19ae00a875b0a3e 0x172e33585cb0a3d 0x1a24335c46f19e5)) (q (w 0x16dc3ad47999206 0x54035851f0e6e 0x1d43cc47bd8c8a 0x51c34e874913aa) (w 0x7a426b83168f33 0x19d41c88bd3044a 0xd842958ce3058e 0x389218bc82f028e)))) (q (q (q (w 0x38fc1528baf10f6 0x1494102886b07fe 0x334458985b30d82 0x375418b894b1dde) (w 0x1e6438b87090f3e 0x240c23789e1116e 0x20bc49985dd05be 0x3c03c88cf0b96)) (q (w 0x1cdc035851f0f7a 0x191c00a8913128e 0x100c5c442a58c8a 0x10246828b9c862f) (w 0x147e57f8a288807 0xd5a2e5c0990c5d 0x56461c462f8422 0xebc21d4159801e))) (q (q (w 0x10a45e046c1875a 0x10245f244298786 0x15f42bf85f28f33 0xc5e1d783168f7b) (w 0x2dca3f8c133168d 0x562260cb830982 0x10145c141598816 0x171c5c1484d875e)) (q (w 0x21345ca8b7f075a 0x180a276cb5f09da 0xa0c74e46039d36 0x21ae73b85bc90b7) (w 0x33fa06cc1b701b1 0x362440c3730c32 0x54439a40d98362 0x8445d148e9829a)))))) (q (q (q (q (q (w 0x27f631e8ce6926f 0x2aae49588e70791 0x2c725a7cd2f0769 0x16ca5b1c2131d26) (w 0x2dac4434b73885a 0x1d1e3a3891496d7 0x1d145d2c1470a1d 0xdac3b84bf592ca)) (q (w 0x4646954bf9827a 0x16842e48d8c981f 0x322261cc5f90bee 0x9bc3df4c898856) (w 0x2f465e88c32995f 0x5da65fc2910679 0xef466f4cd19486 0x33ce186868e99bf))) (q (q (w 0x316e1af8c5b1795 0x232a6a5cdcf16fd 0x268c1ca49cb9396 0xaa410587849b03) (w 0x36226c6c35306a2 0x363e1c8825b06b2 0xe526cbc0f1147d 0xa1442d4d8f9b1e)) (q (w 0x29a42e28d4a90b7 0x386c58287729a97 0xcfc5828c149b4b 0x6bc0168258960b) (w 0x3a326dbc2ad05e6 0x1d142884dbd805a 0x3ae430188149c33 0x2f943de83168c07)))) (q (q (q (w 0x2f218bc4ef08ae 0x387e70e8e1b84fe 0x17da5fcc53717f1 0x1dc23edc5c90fb6) (w 0x292425f4771827a 0x20a46b988969493 0xdac4584e2591fa 0x28cc5ac4e2b900a)) (q (w 0x38d601781e29467 0x201271ecb710ad9 0x1f8c45888291772 0x390e50f88689773) (w 0x360a332c6650ccd 0x952728c32f0652 0x3ad243bc25310ee 0x307a72ec17712ca))) (q (q (w 0xca46734c1f8a6e 0x29a731cdd906f6 0x377c731832914d2 0x21aa053cdd906f6) (w 0x2bdc5144ddf8426 0x20c21f4af7826a 0x1c007811e8107 0x125c0618ad09cc7)) (q (w 0x128405b8ad08187 0x12862e88cf6892f 0x5da568cc8f1571 0x2de077812d016e) (w 0x2ab2077c1511845 0x287428843f587ea 0x2ab60ee89ba943b 0x308e7108091035d))))) (q (q (q (q (w 0x962647c2ad1d09 0xbcc735825305e2 0x5446742f18422 0x36ac5a1801099ef) (w 0x29ec2854e778422 0x39ac1ab4e858e72 0x3a3605784669d0f 0x210274bc569087d)) (q (w 0x1a1274dc119022a 0x11761de83c308ba 0x144a158c2b119e9 0xb4c3404e9f88de) (w 0x3ad613d80bc9d63 0x33b2246cd4f0919 0x378c2de80ab049a 0x2c71c4eb78812))) (q (q (w 0x83422740118022 0x17411b444f8022 0x3a7202ec43d0162 0xf22058c3330656) (w 0x8de09c872d1602 0x992199c5a116f5 0x22ca132c25b14ca 0x21543fd4b7b8532)) (q (w 0xccc3334e39826e 0xcac33343338b42 0x3274055843e9d73 0x8841a040ab8bee) (w 0x268c5b54227844e 0x2dae2a68bfe9347 0x2f258fc299163d 0x18c46244bff9376)))) (q (q (q (w 0x3b8e13386969893 0x9e2777c59f0bf1 0x37ac4544279828e 0x2edc7bf4f01916a) (w 0x1e543018f011d46 0xd468b8b4514ee 0x93421f83cb1ac6 0x3a746ed8173020a)) (q (w 0xf2458984b1040a 0x109c29283590942 0xf6433e867f07fe 0x168432c86610bda) (w 0x190431e87bd0b3e 0x27d431f84770ebe 0x171409c8c828cb3 0x1ef431f86590fde))) (q (q (w 0x19862e289ac8cb3 0x1e3440046598cb2 0x22a233ec8c31156 0x115c0cf47959cba) (w 0x3dfc3ca47ef88b6 0x1fbe3f786588f2b 0x1a8a20ec5810839 0x230c44887df153a)) (q (w 0x198420e8b208b03 0x14941ac8cd8883b 0x291448c8a691c3a 0x375c3334a9d918e) (w 0x2d145b64c838b42 0x41472f8257199a 0x29522f8c5f10e6e 0x2a7422985f1135a)))))))) (q (q (q (q (q (q (w 0x199c33d844308ae 0x3aa4169837d0c7a 0x110c22b8641153a 0x17c633d86791906) (w 0x8b431e87371625 0x26b46e745f18be2 0x114c2f886798b8a 0x10742218457153a)) (q (w 0x362a20ec6590fde 0x84c6c745f184ea 0x1fbe0fe85a48cb3 0x2d9254ec4db18d5) (w 0x1cbc1034c6b8612 0x16c20984018802 0xcfc5d28513043a 0x1df434f87490686))) (q (q (w 0x1cbe0a386050efe 0x17da641c1371a05 0x191478b4cd988b6 0x375e32c80bc9b17) (w 0x14f42678b5f11ed 0x28ee7078a3b0a4a 0x23d422b879916bd 0x149429e853711ee)) (q (w 0x1043684799920a 0x1da4636879b039a 0x19d40b680710452 0x23f451d86210f32) (w 0x1c4438a86bb14ba 0xdf41c787fd120a 0x28641a7813306b2 0x177446988470426)))) (q (q (q (w 0x1edc13f88bf04b6 0x240c4f782bd0502 0xe3e2b088f68083 0x5e2310c4090a45) (w 0x38d412946d192aa 0x35c15c471584aa 0x1a0431881608f33 0x14b428848478ada)) (q (w 0xdf45e4867e9477 0x39761098b129c6b 0x23fa639c1eb18e5 0x3aa601e89a91cba) (w 0x16f2780c2130079 0x192c3244f2d886a 0x133c4d087fc9e67 0x17b4332866711ee))) (q (q (w 0x23542da8d9d1792 0x84c4f7825b11f6 0x17e279bc90311fe 0x3cb643b82551e5a) (w 0x3cdc10989a911fe 0x24144d4803d117e 0x3cb2482cf331d52 0x241413f8ea98426)) (q (w 0x1cdc4d488ff007a 0x117c1458bb2920b 0x16544bb4f2d9b9e 0x25de2fb85f304b6) (w 0x18cc4818a531e5a 0x22fc47d88d50da6 0x19fc34184af0c2e 0xdf44d488ff0b8a))))) (q (q (q (q (w 0x1c4a319c03d0da6 0x22421f40dd81ba 0x20648280809e5b 0x1b4c142861d0741) (w 0x26a447f803d06f6 0x17441418aa08c3b 0x23fc482c3990376 0x17147554f339352)) (q (w 0x23fc799861d0c5a 0x187601e80811352 0x220a799c0971dad 0x27bc31588fb0b9e) (w 0x27bc41a88d50c5a 0x23546f2862d0da6 0x26a447f808111f6 0x26a459088fe8b9f))) (q (q (w 0x110c1a2838e906b 0x149433d85f707ee 0xe4438b8a0b106a 0x23ec46a863d14a6) (w 0xd6430e88bf0102 0x23fc01e837d13de 0x3741c8438f9352 0x19dc4818a530bea)) (q (w 0x27bc1c786170c52 0xf42e7835906fa 0x22fc04089a911fe 0x1cb44bb40dd8c3a) (w 0x185c47d88d50cee 0x23dc5078acc871f 0x110c22f8b970f6e 0x235434189770a4a)))) (q (q (q (w 0xe3c2e283f791f6 0x18a4315890314a6 0x26a447f888d0c2e 0x21c430e88bf0102) (w 0x1184659438f81ba 0x110c65a4345868a 0x19ec1a288f70ac2 0x192c47d88d50a4a)) (q (w 0xe4438b8a0b1642 0x26a447f8de506b2 0x17ec574861d117e 0x1b4c1c78f170102) (w 0x18ca1a2c61d0102 0x37430e8345037a 0x240c52983f681bb 0x370c30b862b10e2))) (q (q (w 0xdfc2e88d090be2 0x23fc44688d501ba 0x22fc01e80811352 0x176456340dd8c3a) (w 0x21da1a2c0810bf6 0x2f419c8a610426 0x2021c7c03d068a 0x18f402043f79b16)) (q (w 0x1c54694804187ee 0x23fc06e8081111a 0x2f4109838f1352 0x1cea06ec03d068a) (w 0x2f410980dd04f6 0x26a447f803d068a 0xe3e5888cb081bb 0xf446a8f011b11)))))) (q (q (q (q (q (w 0xfde47e8edd01ba 0x27bc1548213069d 0x3741fb8345017a 0xf44d488ff0102) (w 0xaa4020888c81bb 0x9fc040803d13de 0x21c2020c9a911fe 0x1ff2020c041068a)) (q (w 0x23dc36e88f51e86 0x1c8421a8a05103e 0x17e42218a9f14ca 0x94c12a802f00ea) (w 0x23fc04080dd0426 0xd1443880411352 0x34f41a0403d807a 0xf62020c36b16c2))) (q (q (w 0x15ec1d98b7f0b56 0x1c9a040c5710ebe 0x2f1a06ec4d109a6 0x34aa1a2c70f0f0e) (w 0xfde4dd8a190066 0x1ccc3058c930cfd 0xd44695802d006a 0x3d1a22fc88b06f6)) (q (w 0x376433f83f70b8a 0x117c6df82b91a42 0xdec1a880cf1116 0x1a6034844088bf) (w 0xd440678ccb08be 0x6340c1837b0e66 0x85c1a9445f8312 0x2bac44e8c1506b2)))) (q (q (q (w 0x11866a984b50c7e 0x12ec44784690c41 0x222c607803d12fe 0x29742308a4d01da) (w 0x328465887510ea6 0x644448853d0fa2 0x62422f889f0fe6 0x346444744619136)) (q (w 0x2274592897f097a 0x11841a883590556 0x293429e818301da 0x1f446508cb10ea2) (w 0x1fcc0c888910312 0x118622f889f1136 0x6d41878623171d 0xf3403884230b82))) (q (q (w 0x2f34238813b0d26 0x110c1ff8409111e 0x2ed41e5843f0882 0x227425d84bd079e) (w 0x17ec31e8aeb112e 0x293450d897308c2 0x1d443ab87550d6a 0x227c29e8cb10eba)) (q (w 0x20dc444889308be 0x6343d7818301da 0x6444488ca10fe6 0x144209dc1890fa2) (w 0x2c2c1ff888f027a 0x286c25e83cb0882 0x157a187c885149a 0x1a441c43cd9942))))) (q (q (q (w 0xf408c81150996 0x20e2034c0ed061e 0x46408a85bd081a 0x1a4187803d0ae2) (w 0x32843f9818301da 0x1f441e687510276 0x1a60c888910312 0xd0209dc1350fe5)) (q (w 0x227c1b08e750eea 0x16cc10285bf0b8a 0xf42b886430b7a 0x93421f430f964a) (w 0x352c1e98bb308a6 0x29e424e8aa0879b 0x227c1b0888704fe 0x16bc1a08359079a))) (q (q (w 0xf4592888b040a 0x29e46cf8714879b 0xd641b0888704fe 0x117e5af88908847) (w 0x14445e680310a4a 0x108c33887971436 0x2c4c2df889f1cea 0xf42b886430b6a)) (w 0x102444783ff164a 0x847 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,68915929865478614002499726),(10,1116993321895403617),(12,657604719695413264),(18,2332729673507802052770283804704802),(24,14564114486),(28,35727241860989546055230714535740555399),(30,14362787926),(32,940929337986776363627123548186),(33,4908858160339018662918310913572880),(35,128103306305670),(36,9298244486775166140585),(37,11843327642267988451354),(44,3689727161645864124443),(46,8744693536427575722120),(48,1085468127255666827),(52,58337386127405701237801014),(53,1117024661265236065),(55,16616688715103144019930474951534026758),(60,16644579511),(64,132506386563272),(65,114362498031755),(83,626472924439766858985140256943),(85,1085497266528657553),(86,124259512213643),(88,9187505471138766872729),(90,16174424203),(91,86448526675474818955157523),(94,1425454),(96,282270278373146871828672757766),(97,16617236416925606785221221818539524102),(108,9298239983722609852550),(110,123314123386405015691821122),(111,132506721984657),(119,102816283877515),(130,9335137993064728445102),(131,7932973744041330139274),(133,6752197464743073595422),(136,2398328957001978265617),(148,9150548933144977547322),(149,7159938205905548295122350609023005),(156,136905372827849),(157,819687571398582299),(165,1825580289944514897476308764278790),(172,1089991520709730443),(175,119859250970779),(176,1026944424327389378),(180,981863890114289680),(185,117660630597718),(209,10847144907794660253702),(211,203417369329699),(212,132504641658989),(213,6457112614357087371398),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(233,117570471193471488694116358),(234,1468229558448218118),(239,3394610782210705539086),(240,12885426223),(241,100066833784966),(247,8855446083206707806350),(259,1342097980676988938),(260,1342104577746755594),(268,837765199746654346),(273,9187564041576979701936),(275,1414190210337841178),(283,75264524664629064877375682),(285,10588723865274370351130),(286,3288653839),(290,4612095881731566329887),(305,36574175471422335386845231),(306,8855202854738076377137),(308,123616834470152191827386402),(310,7932924206644854997131),(312,2271877479334687806636249575604240),(316,3357676757270472679438),(326,8855504605810728960144),(331,117570471175457090184601610),(335,11289920813158069854226),(336,11289920815357093109778),(338,9150566945894354174049),(341,37783396492990289057349692),(343,62476231120297846563851675032787419202),(344,626470506071762924596371144873),(345,1094477525197996179),(346,37783396443450693089165368),(347,1089973376620331187),(348,1089971177462849682),(349,1089973376486105234),(355,14020966716625669070901),(364,1139547611231649980),(365,14020088509750865256508),(375,846779546699489450),(376,564557181948514960797456326795),(378,1067478468093370536),(379,14362730635),(389,9150427321111833264248),(391,596748156404446019411018956826),(394,76472970675220451356410024),(395,1121528813467689177),(397,4464621025927824416824),(399,9150666047630171045977),(400,9150593984536695742522),(401,3579078226249758760989),(409,9187577559522083471529),(418,124528251687765581851271193),(419,9150566911255912357917),(442,132502896590993),(444,119857371111451),(449,6899911046515867771027),(455,37783396443450692887576605),(460,139104932995265),(461,58639839069354977142194310),(474,1017924578943811722),(475,14794739153262386675778),(476,9298167937122211668057),(486,52177087397931096595834044257640300570),(488,23757373539),(492,963884683024203970),(502,8412701696993644462222),(503,7416487435122425118868),(505,8892357580804834508994),(506,14698619081),(507,58639802121807689665331338),(508,8892123369431062618246),(512,2804242894467625213962),(513,1026941124987109530),(519,96720817879233314876301360),(526,1139547611097399488),(529,4888563373148584355113542009405466),(530,1026942225639629000),(532,8929291605748087439565),(536,96217066496030),(547,842273747377537171),(548,122406174417886809864421391),(549,123709756719309),(551,72846193220876314833387662),(554,1026937277300359313),(558,76473708761178724860797122),(559,8892321554205495787574),(565,58639654547857848767987850),(570,931043344219167655751412285492),(571,139104395854000),(577,1094495120404332698),(580,824256599484973113),(581,981902380739747986),(582,73148092724476232504434830),(583,133055739748507),(584,1089990970954113170),(587,16617236399593237087901235419493253126),(588,7018003431059210846814719629803530),(591,25942769225122153660684405521167855167062856146970),(592,1139543210836074669),(594,981904030141407378),(598,34759975017706603835285526),(608,8412728727938801524930),(609,120960977551507),(620,2066283061724846432270),(625,2434136767347830231678982132613144),(627,596757225045801650684908077250),(628,819708464737247286),(630,74962293173694961699971280),(633,9187505488733100589209),(634,8412692696941886718105),(637,3579064714901121007638),(641,1026942225639678146),(642,1117015867454570701),(643,13960044683),(646,29319845736436971480891418),(650,1585333595798167632),(655,19647258443765338347905050),(673,616567287988934789903635005634),(680,3547447),(681,139102919434394),(686,12987070831177367224400),(690,309521584070576447957271765017),(695,7121285487298574753916),(696,1859799),(704,554663031141388823450805043231),(706,1414224295265525810),(716,36574286124867380446683161),(718,13282160193960348811304),(721,138554572660875),(722,136355549880488),(723,131957033337013),(724,136355079848104),(728,1418702609883824188),(731,132506319184011),(733,9039999100583060857002),(737,1639371844329504812),(741,788217355763269766),(745,1135039063399170220),(749,222108865839150),(755,467997858884264306003884032134),(769,963870386419859479),(774,15237424986082553323551),(781,13872496542212319518776),(783,1062963874826166447),(784,14698561690),(786,117658147184774),(787,921139219441970303187357958226),(791,842270998598467723),(795,1008926175781429306),(796,138553095626845),(797,75264561540101164989128888),(812,11806790008317904691256),(814,1139516821147631786),(816,16980517059),(818,616567892931491473280401424568),(821,12766061192959392145434),(822,1020159311048953521966351392824),(828,9335137994165582364860),(830,11806925119056243327032),(834,626472622171576106913025818818),(835,14351864145614343323654),(836,117661301325958),(837,14499438098204019736582),(838,2329486767356351424437063343924869841002446768916767563810),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,3481903),(846,3514655),(847,3547451),(848,37782916774058281973399612),(849,2398346975798534291481),(850,3481873),(851,16241279023),(856,3449113),(857,3514649),(858,3547417),(859,16106971164),(861,3416349),(862,3514653),(863,3547421),(864,1704131),(868,2810177),(869,1288077325875011598),(870,14499591230488700059682),(871,123709823778905),(872,227051231723534),(874,14499591248083033849922),(875,864795044787724460),(876,14462706746241732370438),(877,3350823),(878,1094495119531794579),(879,14698619093),(880,940940824221138442079116689468),(882,3350827),(883,3383599),(884,8264857497636577525856),(885,80274080784430),(886,1585329197751697425),(887,3219763),(889,1121528812326486185),(890,1589839395187032124),(891,2580791),(892,2066283061724846407694),(894,299616249887948637348582408226),(895,1414215499172503594),(896,3350841),(897,9003105606939358675099),(898,3416379),(901,13872496542762679066649),(902,80273610948675),(906,819751900950118568),(908,3547457),(909,14647165200672710262850),(910,3689727158897085054986),(911,3318087),(912,132506722246832),(913,14942313105852063088706),(914,711649014735487006),(915,15052993570294320398402),(916,80273610948710),(918,1085492868750647490),(919,284755831075894770665110487071),(920,1089951383434608754),(921,1139516821147566234),(922,1080944184179867760),(923,1982691),(926,190771777732688),(929,16242204871),(930,2842911),(931,1135026961186775067),(932,3514715),(935,68312426362018359441178758),(940,136355079839911),(941,1116972981198831736),(943,2040035),(948,33853944681719847509622818),(949,1819515829424324652),(951,1859767),(952,27808651491857247890653213),(953,11585118278274758623261),(954,1418702609883955260),(955,3383667),(956,3416435),(957,3449203),(962,1026919683100868776),(965,7932919694248597602358),(966,1441187618846343197),(969,8412728726838417309849),(970,1288149352677892118),(972,1089987120515678387),(973,2454431560583041301546289728946210),(977,12618090910408166268950),(981,238048629981232),(982,4612172460519632535612),(986,9530122311),(988,981886981737521210),(990,16175112400),(998,14697603155),(999,1139543211977171160),(1005,132505111445677),(1015,136355549880497),(1016,11585253399457786454071),(1021,10551947485560401289245),(1025,131951194357894),(1032,12618090910408166268998),(1033,8265010643666361106462),(1049,132505581207753),(1052,819735405792378934),(1054,837749804301860922),(1056,864771402066083904),(1057,12482723887),(1058,11584893080700599877643),(1059,626472923923402158253572374716),(1060,14315123807345938333762),(1062,1026944424662982859),(1064,1008886590141939808),(1066,1292583126337929242),(1068,123617277192009961460531234),(1069,8892357570357997478059),(1070,1715922041670549530),(1072,37782916774058281436413978),(1074,1135006073687965820),(1075,1085463728604979342),(1076,12765561280206010277917),(1077,8338910209402127859870),(1079,16107618358),(1081,1441218405574451217),(1082,626472622208469602207538938050),(1083,1049438780548047018),(1084,37782510941183410327478320),(1085,139104060121269),(1086,4612172457219889520669),(1088,37783396492987538466078749),(1107,940910601112730715683128442940),(1140,8855279415932480438384),(1154,139104395731117),(1179,6899902034916351762566),(1190,9597493264),(1191,1085495068646342861),(1192,13557637262),(1193,1966254),(1194,3383583),(1195,2629919),(1196,176473696845846),(1197,1117015863091576921),(1198,2842945),(1199,157784281153584),(1200,2398346971950243594262),(1201,9150666047626010296409),(1202,1288079525166702614),(1203,86447346669393529881427990),(1204,1441218405574606903),(1205,103366643605651),(1206,13758750865),(1207,4612122915974116999197),(1208,157784281120816),(1209,3449209),(1210,3088705),(1211,72846488431799449416114232),(1212,8264979067335235330075),(1213,9298276025712023183453),(1214,16107962464),(1215,34760196396652087829258262),(1216,4464634536726975152184),(1217,36574175471427282584936465),(1218,4464634536726706651192),(1219,16107421726),(1220,73148129640476875603099762),(1221,981886980193509403),(1222,2892063),(1223,131951999377438),(1224,4464580488031405129753),(1225,3579064711049407315982),(1226,136355548954727),(1227,3383611),(1228,1589803107410591770),(1229,1589803657770385434),(1230,1080943082252017745),(1231,8855148803293056737310),(1232,4612122915974116933661),(1233,1116998272919207993),(1234,4464634531777360625712),(1235,3579064711049407315990),(1237,14765744338),(1238,1933507),(1239,8412733231537422090379),(1240,111063963394187),(1241,56081603338331),(1242,16643981425),(1243,16644964472),(1244,3547423),(1245,102816082608270),(1246,16107913306),(1247,1288077325875011610),(1248,1094478076094898346),(1249,1080983764853334109),(1250,1364638519540310030),(1251,64383048328715367900954771),(1252,10551947485560669921311),(1253,1080969471201878075),(1254,770202401591640094),(1255,16107651130),(1256,1585329197751664657),(1257,16107700288),(1258,1288079525166702606),(1259,12987489730266156245072),(1260,8965991420966902775942),(1261,123708346867854),(1262,3186995),(1263,282280554095039643588122443794),(1264,68311208714765065155330182),(1265,11437526296992653131814),(1266,819751350858604686),(1267,1085495067773821104),(1268,1288059732078305294),(1269,139104596893867),(1270,2629947),(1272,7674737343057508827270),(1273,8154325639884241059904),(1274,139104396050640),(1275,132506990739681),(1276,139104396001482),(1277,2398346971950243561486),(1278,9187325328253854843050),(1279,65288783413194361027068039),(1280,37783396492985339442847800),(1281,130307229155533),(1283,819742552952848430),(1284,3121439),(1285,3514721),(1286,2892097),(1287,176478126571600),(1288,10588683330128273858582),(1289,157786428899408),(1290,29319845686869334409003022),(1291,3121473),(1292,102816284008602),(1293,3383643),(1294,1589821252104175642),(1295,2842939),(1296,2580767),(1297,37783211917454912755327005),(1298,29319845686888028321480733),(1299,1134987379708313724),(1300,1441187618846277661),(1301,8412728729038447321282),(1302,9335079445721964413122),(1303,3579082729848245289008),(1304,1008893737302753326),(1305,120409610993822),(1306,2515308503280075497729613917339700),(1307,14765744323),(1308,3383607),(1309,12765583798203610013722),(1310,2629943),(1311,2398324453952576495638),(1312,2810167),(1313,1292563883072208918),(1314,16980418780),(1315,3449175),(1316,1292580927314640918),(1317,3247018808625449877526),(1318,3383639),(1319,10588822942266880737311),(1320,7896026205551691227270),(1322,9335079443522806939842),(1323,9150593984536427307062),(1324,2892119),(1325,29319845722928921377816598),(1326,3416445),(1327,9150593972441799458873),(1329,1135032465121534106),(1330,96768768688287),(1331,869297544769192109),(1332,16980418748),(1333,1139516821147631770),(1334,846779546229497995),(1335,864778549428609088),(1336,842273747444818089),(1337,842269348257251467),(1338,129755929600175),(1339,96217939001494),(1340,1085473625686343855),(1341,3416411),(1342,76473708765689471380701358),(1343,9150454359204419666040),(1344,118211460276366),(1345,12765664863547799822362),(1346,9298028305192797995054),(1347,117661167575174),(1348,114362498277535),(1349,12886327360),(1350,1966275),(1351,981847947531182163),(1352,1089990963436904531),(1353,138542827675707),(1354,102261427019837),(1355,1089973372055986237),(1356,37782510941179012280967216),(1357,2398328957551734079502),(1358,12618117929806504124441),(1360,1117025214578163880),(1361,4612208489316584456252),(1362,102265185419291),(1363,846779546565255338),(1364,1135039062661095571),(1365,1080980472493310064),(1366,842273747377438855),(1367,138553499271261),(1368,13557538989),(1369,1135039063399211180),(1370,1080987070167130256),(1371,1116994424628682904),(1372,1441187618644942865),(1373,544759813427198308464242081834),(1374,4612208495362153349176),(1375,68916852360296740290715791),(1376,118211057139847),(1377,175934544551984),(1378,131949046661206),(1379,7651246166),(1380,102816753819802),(1381,37783396497499936804012088),(1383,2535600811265774694448609651712017),(1384,29319698112935438443733009),(1385,9298023807094487400602),(1386,1966108),(1387,2804242887868810346502),(1388,1085495067169652879),(1389,9298275992726473170974),(1390,16643981359),(1391,9150593954294085918775),(1392,37782916774041236120223758),(1393,16710942806),(1394,8053899350),(1395,96768768655495),(1396,8053997654),(1397,7651115062),(1398,1414224301640867890),(1399,18136064199188363872485390),(1400,10588976081698453446681),(1401,114359343890567),(1402,13651153631026661179442),(1403,2398342468350616248334),(1404,9298167939876360110234),(1405,2213875024314985824270),(1406,1116976274834137143),(1407,1445688469694529562),(1408,14363001037),(1409,130872714015405558066536474),(1410,309521584070553912365539541018),(1411,14020088509751603503133),(1412,15167873163),(1413,14698463374),(1414,188030850195478),(1415,188022327369750),(1417,139104396001450),(1418,1666466560019808306),(1419,96216797241383),(1420,111062486999175),(1421,9335115473969026269372),(1422,102816149790862),(1423,34758831188952601950732314),(1424,139104597450972),(1425,7084261359569871495198),(1426,16710811702),(1427,1116999922856960055),(1428,13651108582383788974135),(1429,72846488431799447537066040),(1430,16912449649),(1431,76472970792326687528386754),(1432,986406529451647123),(1433,8412728728488490205378),(1434,68916704763853643288092819),(1435,139102986346675),(1436,7158129427602614665262),(1437,76472970792329436844343438),(1438,11437733493362508881970),(1439,130303873360014),(1440,103915594293390),(1441,96218677321870),(1442,119859250946183),(1443,11585073225236054728730),(1444,1094495670428672202),(1445,66196141802114400809312278),(1446,10551947485558790660121),(1447,8338838155656313430154),(1448,132504641192071),(1449,96768433111086),(1450,76473450448209949163585730),(1451,139104597278893),(1452,14698438810),(1453,213860112490506),(1454,1013416029633888280),(1455,132506252443864),(1456,14020088505352482938909),(1457,9298240001317547663502),(1458,1693481561116835896),(1459,1139544860908855483),(1460,7416487435123968778406),(1461,9335169527061703041229),(1462,91819892490375),(1463,8080624275417260540046),(1464,8412728729038447247554),(1465,124258841370826),(1466,864759852227338299),(1467,9335137994166119268546),(1468,114362766712991),(1469,8855274888140710928435),(1470,8855301946026721869968),(1471,9150670557827808493768),(1472,12765583798204147130397),(1473,8412728726839155589314),(1474,864795044787683505),(1475,132506990682288),(1476,9187505493132019597506),(1477,1441187618577784849),(1478,1026942225236975816),(1479,13872496542762007986201),(1480,113643639274792352479641625),(1481,111063963394207),(1482,132506252296390),(1483,8892357587952331268290),(1484,9335137993064527020204),(1485,1425511),(1486,14698545350),(1487,15167995979),(1488,6715398548333900587023),(1489,819751350858530950),(1490,12765561280206010277919),(1491,157786428899416),(1492,15101206702),(1493,1288077324264357913),(1494,12803125869021149798460),(1495,3394610777814538117142),(1496,173175161962510),(1497,139104395796656),(1499,1292566082363932698),(1500,56220880467810773134442538),(1501,1441220604597829661),(1502,86444690144583331139248159),(1503,1085497268139204777),(1504,8929215044004330766538),(1505,3579064714900986707990),(1506,132505110650929),(1508,134702725243050),(1509,1288061931101593622),(1510,12765709902292852490266),(1511,1085468127255675049),(1512,29319845736440269612998687),(1513,3579082731499056414746),(1514,34760233285634986286137366),(1515,1139540462862344379),(1516,139103389311181),(1517,16980394189),(1518,14020088505352818491421),(1519,1292563883072307222),(1520,2066283061724846440470),(1521,7626953570371634206016490371997718),(1522,119311374614730),(1523,11437445235497895346198),(1524,940939013525403965817992208413),(1525,14027178129),(1526,188568324718606),(1527,3247018815222519611406),(1528,3247018808627060531226),(1529,106114683740217),(1530,3394610782212584628246),(1531,13960298631),(1532,4612095886679368613917),(1533,4612208495364301086808),(1534,13872496536165005320217),(1535,102815478431790),(1536,65289853400927223210492040),(1537,8744783628215627874498),(1538,9298240007367478976682),(1539,114362699333767),(1540,87421510402187),(1541,37782916774043986845720624),(1542,193528073035868),(1544,3514711),(1545,132506252296327),(1546,14020088512500852293692),(1547,68009973379528992255787142),(1548,173179591688272),(1549,819751348979458182),(1550,1950127362490695709),(1551,61357597441320861768589334),(1552,27808651550416138681237526),(1553,58639506973911307412193423),(1554,3579082731499056414794),(1555,5866744739803985289270),(1556,131953677172822),(1557,963884682889936971),(1558,8412728725189686788290),(1559,12214255663),(1560,1441220608355999797),(1561,12765561280205473407007),(1562,117269494144196338226946082),(1563,37783396492986989851140125),(1564,75264524538501884481355806),(1565,11437373169657520209951),(1566,4611978784841981575194),(1567,122407096840658888262115334),(1568,1139544312226996437),(1569,119853613015067),(1570,207262304403512),(1571,4464580488581832212536),(1572,1139547610761928917),(1573,1139544312227045589),(1574,29319808829428677921341469),(1575,132506990280809),(1576,122105197422654854925770786),(1577,851283146058317978),(1578,1292583676697788442),(1579,102816485294234),(1580,12765709898993713274909),(1581,2398342472748662759446),(1582,8855401009271242760281),(1583,34758794281953104282992662),(1584,37783396492986988710199325),(1585,1135039062661112010),(1586,1135039062661095628),(1587,12618009843415447429145),(1588,7158129430352400441490),(1589,13873000948669119651865),(1590,33853944717761840547381292),(1591,63140865388219903148654454255768895554),(1592,4381495706021261461097490666356870),(1593,2271889873848535090615370587144226),(1594,13651113095330674655303),(1595,1094478076094881962),(1596,13651153631026661310546),(1597,16175087821),(1598,4021727996733640753158),(1599,139104597057709),(1600,120410079993883),(1601,10551947467966604615705),(1602,139104395952309),(1603,9335169527061367455956),(1604,9150670553429292196040),(1605,3039579),(1606,129757540491469),(1607,842273747041968275),(1608,87421510402193),(1610,1558357077675171922),(1611,6899902026121131114550),(1612,819754099772031030),(1613,3394610777812659052558),(1614,132506990485703),(1615,106114751733806),(1616,819708464468508697),(1617,124258371362955),(1618,132506319544525),(1619,139104395796679),(1620,4612208489316651565116),(1621,70427898814747242390536340),(1622,36573585126071831024336951),(1623,648580475593957425),(1624,1585335794821431325),(1627,1089975025887764626),(1628,73146911988722182323912850),(1629,8929066404872709161106),(1630,3579082725447916797974),(1631,1414228693312036906),(1632,16913399932),(1633,103366643802266),(1634,1049453075944235176),(1635,1540347076943732806),(1636,9298239980426826743983),(1638,128105319817350),(1639,1860102650487038022),(1640,2066283055127776673814),(1641,7121294495598012334134),(1642,871577495546550419284067745846),(1643,247603725590029681966163705866),(1644,132506990280849),(1645,4612172460518827057181),(1646,1139544862318362829),(1647,123160135155913),(1648,1441220604597854264),(1649,1441220604597854256),(1650,139102986395821),(1651,8929070911221921120426),(1652,58639839069354975732777094),(1653,9334989355580159500352),(1654,7084346957107501006992),(1655,1585335794821455960),(1656,103366643761299),(1657,960678044181140015910979174434),(1658,76473450466229296280797378),(1659,9150449852302700060736),(1660,596757223126781754132987617294),(1661,869296444452053046),(1662,3209985700644520189978),(1663,4612208486566060326968),(1664,96218878623886),(1665,1288059732078313497),(1666,8412701700842472407194),(1667,1288079523287638030),(1668,1139544862318100653),(1669,1085473625619234989),(1670,14630469679),(1671,76473561164708136510693570),(1672,9298249016216001405142),(1673,16443465941),(1674,136355616514221),(1675,65289890366482862352572564),(1677,118211459817607),(1678,626471110534645705914879328410),(1679,132504708784326),(1680,1103514961828012178),(1681,1117025214578155693),(1682,2398346977998698528794),(1683,9298023807094151807130),(1685,873796744135131270),(1686,7158124910807975280774),(1687,13087662239),(1688,8892339547163059224720),(1689,1085490669525139472),(1690,96218677321867),(1691,15168397482),(1692,9335151502766045298876),(1693,111829918476942290041921591),(1695,11409399883),(1696,15385147571205372076092),(1697,287236849089221406437960556558),(1698,11437499272096421175334),(1699,16912449583),(1700,2398346971400487747601),(1701,9335169526509195509948),(1702,8929305058264664907793),(1703,986404327542382734),(1704,824246153117778006),(1705,963870386017198219),(1706,1089992620221554834),(1707,1008906378531954727),(1708,1008893737973841936),(1709,842268248410013742),(1710,128107064926350),(1711,8892294524910680924294),(1712,8043496572600890507354),(1713,128107467563142),(1714,1288108114616737823),(1715,119311374540934),(1716,15168282794),(1717,12617969311018801094687),(1718,1008875042450710589),(1719,1080966175754420251),(1720,132506319282349),(1721,3209985700644520189966),(1722,76170628652458287556067532),(1723,11806627844639076843550),(1724,8929021365024385925136),(1725,1089970077414260850),(1726,8412584591307564245127),(1727,564559297937638673671957897362),(1728,11807033199947460124720),(1729,8412526042313250930856),(1730,7158178974346951868550),(1731,71333560152741101678542877),(1734,73450656103665879947215002),(1735,96721223748140282277273656),(1736,9335169527061367193780),(1737,864790096045736000),(1738,554634920996343352894042071099),(1739,2398324453952576544793),(1740,986399381686542483),(1741,11584825526706189361181),(1742,102816753819818),(1743,101716571013289),(1744,76473487157030168680571050),(1745,995415378779332754),(1746,37783396492986988307562525),(1747,139103389049005),(1748,139103388950701),(1749,842269349196808334),(1750,8264857502583775559738),(1751,1116976276981882908),(1752,842269348726972551),(1753,1008908577354244154),(1754,139104396050608),(1755,480377259277109102104450097290),(1756,788217356300238983),(1757,968370137823658119),(1758,824254950485975175),(1760,11585118260681968443421),(1761,1139547611231781052),(1762,124258371461295),(1763,138553297944777),(1764,102816082411559),(1765,96768768532615),(1766,8892141388779454971934),(1767,76473265980763713637466300),(1768,9298140884736309698590),(1769,11678236702),(1770,132506319184045),(1771,11806790008310522642478),(1772,1139516821147680944),(1773,1139547610761617589),(1774,139104060145757),(1775,8338910209402127900830),(1776,72846193360509896266252482),(1777,14698545294),(1778,139104597450940),(1779,8302021230351088861214),(1780,123708615549073),(1781,34760011924705551143452694),(1782,8265105217604838694970),(1783,9150548930945954291766),(1784,74959009283906837427200087),(1785,1008923974476701785),(1786,1117015867252736089),(1787,716156463526002742),(1788,16241737867),(1789,128104850071694),(1790,58639839069350577686372486),(1791,896308694488260742),(1792,134702725243055),(1793,8458230325794783856397525666996250),(1794,8892393618398818992328),(1795,109413622153383),(1796,1859763),(1797,102265185853575),(1798,123709756399761),(1799,4612208486566060294173),(1800,114852565094406981922816029),(1801,1026941124584095886),(1802,74960522106096258035064984),(1803,128106460790951),(1804,1292583676697722906),(1805,132504104607790),(1806,16175112368),(1807,132506520657966),(1808,96218677297287),(1809,614091105974070521880817033383),(1810,64684246675850311099629582),(1811,869281595943796752),(1812,767579348133044891700750114838),(1813,102262970826813),(1814,37783396492990288788676637),(1815,132504641331335),(1816,824246153117777944),(1817,114360954577031),(1818,1139540460647653546),(1819,1135039062660710570),(1820,27506272499037494252396573),(1821,8412584591307564245134),(1822,68917073739274111866699970),(1823,1116991675178483832),(1824,16242278570),(1825,11621863147636018077725),(1826,14362460299),(1827,8412701692592913498251),(1828,846818694760842776950768074774),(1829,846824135148410040490903928854),(1830,963853891262005337),(1831,8892321541011289374784),(1832,75264044855604722401665196),(1833,1085491769037635761),(1834,981871590588473482),(1835,1085473625417834557),(1836,132505178194072),(1837,1085473625686343726),(1838,1139543212044017839),(1839,1085497267736412303),(1840,7896044216647773003834),(1841,963857191877664907),(1842,13651113095330339184727),(1843,9335169527061702738093),(1844,124806650757288),(1845,8412557571359201657000),(1846,9298249016208954138736),(1847,1117012562744901725),(1848,1089990964980629597),(1849,9150404784419448447030),(1850,9150675031733708955702),(1851,68915671611061580860604555),(1852,123709622501578),(1853,1585333595798208599),(1854,873801694353686703),(1855,15167996043),(1856,1085463728873414798),(1857,1049431081818857606),(1858,1544785255830536266),(1859,68915671624570731549229210),(1860,37783175050993312446734358),(1861,8154375214670621786270),(1862,8855446076609772716209),(1863,120410886242504),(1864,846779546565165203),(1865,1135039062660751530),(1866,11437499272096421175318),(1867,123709890805902),(1868,309521584070549411513885761553),(1869,7932964730244871307328),(1870,1026919682631098536),(1871,12765664862997775466522),(1872,136905372278929),(1873,119850727104539),(1874,1288149344155066382),(1875,3039519),(1876,8892348559860342063279),(1877,1139544861982597307),(1878,96768767647783),(1879,963853886832238615),(1880,1139544860908789941),(1881,86867525984283),(1882,132503030800430),(1883,8338914723997207109800),(1884,9187577554574280925337),(1885,5608057922228349820951),(1886,98967590600806),(1887,1116992771199459367),(1888,1139543762806513837),(1889,132506721845393),(1890,1094476967924981783),(1891,11437373169657520111647),(1892,10551803352778528759833),(1893,1445703312832978970),(1894,9298249008518950207693),(1895,1139543210836107409),(1896,16980222122),(1897,29319808829440772280672285),(1898,93469830922286),(1899,792729753027199111),(1900,1288055334031802385),(1901,68916815309192502525018267),(1903,9335061411529963667552),(1904,123315045737123898500644930),(1905,1012665177679242374300435759121),(1906,596755105625115100309247983672),(1907,12766061180315008196639),(1908,26296202859679910470082577),(1909,842270998598443155),(1910,36573585121568230725640221),(1911,1121528812326690992),(1912,8154158991853547151374),(1913,96768768688267),(1914,14765744275),(1915,9150404794861318774800),(1916,14362001455),(1917,100617126535303),(1918,14698545287),(1919,96723215973965195295293487),(1921,7651336278),(1922,9298140877039728304144),(1923,132506252435591),(1924,8744720575621217403051),(1925,7342623892687260278926),(1926,1080983764852793371),(1927,68916815340722098231640222),(1928,16174915754),(1929,128107803181257),(1930,896316393150300302),(1932,96217938968603),(1933,871582634144947686614732644408),(1934,123709555343453),(1935,15033172015),(1936,1139525066746101788),(1937,206716307021912),(1938,8043744286519219970071),(1939,96768768655375),(1940,1468229559589068806),(1941,119857371897991),(1942,114362498146449),(1943,139104395632733),(1944,963853889651286044),(1945,96768768680071),(1946,74960116241692341310070841),(1948,1080962878159519856),(1949,111829881506892948957519927),(1950,1026919682966642856),(1952,1288061931101593614),(1953,3579078221848289452046),(1956,1080944184179867695),(1957,29319808793389983418523665),(1958,10603585566),(1961,9298140900131283918875),(1962,9150422813660022513722),(1965,9298122867041077305433),(1966,9298275989428407902297),(1967,10551929455767118389273),(1968,1135043453593067613),(1969,1085497264380821656),(1970,684603224963620951),(1971,1017933924792647818),(1973,15168356491),(1974,124258371461259),(1975,12281905238),(1977,1966127),(1979,981886977240719387),(1981,10200932376),(1982,2535553770451197476555529207955487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122230cb8316bd 0x127612b8e0703e6 0x9fc11c8a071726 0x9fc24e84408997) (w 0xe841ac8afa893b 0x1494270845e8b83 0x25cc33786530062 0x5e436186c514ba)) (q (w 0x170417d8cfb0fa2 0x132c40a849d00ea 0x221c44f827f1cea 0xc3c10285bf0b8a) (w 0x227432185bd0b66 0xf42b88dd5164a 0x13a4448430f8672 0x1444018852516be))) (q (q (w 0x223c1e687090e92 0xc3c1ff84090846 0x20543c58a76861f 0x16dc18781330276) (w 0x2792187c03d0ae2 0x2641fb83cd8422 0x108e4458c9714ee 0x26453b888b07ed)) (q (w 0x282c22b8cd488bf 0x36042ea87171132 0x12764438443113a 0x135c2b18a590f45) (w 0x31245fc889e8997 0x132c44881610fe6 0x225424e863d1136 0x96c3e8803d1116)))) (q (q (q (w 0x1fca24ec88f0886 0x16de1ce80691b0e 0x223c2db849d112d 0x117c4428b0b0b5e) (w 0x3884220820507fe 0x42401a8dcb1c66 0x29dc5b680ed0232 0x2d1422fc0070132)) (q (w 0x147a24ec0991376 0x16de443851f86be 0x3ac304861305b9 0x7bc55a851d091a) (w 0x6440c48d7d073e 0x2bc2db827f073a 0x2c2c6f187f307ae 0x96c442849d0812))) (q (q (w 0x388412b89bb040a 0x117c0998009112a 0x2d9c74940eb8132 0x2ad45e48e090a9e) (w 0x334c13f8d7d069e 0x6340b18213163a 0x2400388950322 0x286c28841ef83b2)) (q (w 0x14b450e856085bb 0xffc0998891091b 0x2c2c220888f0886 0xdc544845f0fe6) (w 0xd3a24ec09901d6 0x2d046738b630c22 0x115c14781c119ca 0x2c74057849d0ad2))))) (q (q (q (q (w 0x10140f781d90426 0xdc5448b0b0882 0x58c04c845f01d6 0x1c07580371616) (w 0x3ae04c845f0012 0x3ac0f7c0991745 0x223c296873c88bf 0x14441ff8688893b)) (q (w 0x223c29684b5093a 0x1274187886e893b 0x108c0a78133110a 0x117c10a88390fe6) (w 0x147a187c09901d6 0x1ebc44c888704de 0x22440c784570322 0x221409987f3061e))) (q (q (w 0x3ac22f82050846 0x4f457f430f8886 0x223c137835f1452 0x1fcc4d58899110e) (w 0x15a422b81910f5e 0x195a24ec885031e 0x225c44e89a30b12 0x226c3aa863d12e6)) (q (w 0x1f4426585631786 0x147427480688a3b 0x309c70980ed111e 0x34401e849d1122) (w 0xc3c53b8df7022a 0x26444588950886 0x85441c82050846 0x28ea034c0eb08be)))) (q (q (q (w 0xd6458d430f827a 0x14b45fc8771113e 0x2214448888f0fe6 0x378c07582050846) (w 0x10f42d7840507fe 0x127622f809900d2 0xd7c3b880311e39 0x12740c888870fe6)) (q (w 0x378c21e888f07fe 0x221422f820500d2 0x1a604c80eb0846 0x279a075c27b1dad) (w 0x1714643445f877e 0x13a62e28a74893b 0xe44133826b19e5 0x3c34288451d8726))) (q (q (w 0x16de2928545121e 0x31fa2e0c6c314f6 0x1cd22ddc5cd0b76 0x77467889c11bf2) (w 0xdfc79c45cd8426 0x17360eb85cd06fa 0x1dbc50c83491c6d 0x17340eb892b1cd6)) (q (w 0x8d43b785b48b9b 0xe6a116c5cd045a 0xe6e11681dd11ce 0xe6c0698e7f0e69) (w 0x8b44e0873703ba 0x8b4105834f0416 0x173e1098e908b9b 0x17347358a6d0e6a)))))) (q (q (q (q (q (w 0xe6c11681d71256 0x19146fc422d83ba 0x8c479c439b8422 0x173616982531b3e) (w 0x1e2177c2ef05f1 0x25c4dd40798c82 0xe6c1568735045a 0xbe42e682ee8737)) (q (w 0x3ce2116c22d0736 0x8b2177c31d064a 0x23a4317422d8426 0x8b408981170e6a) (w 0x17364ac83908737 0x9646de805f0e69 0x258446545f1845a 0x31a4008825b06ee))) (q (q (w 0xd6449588e71682 0x1cd402f81331056 0xd5c2f881d703ba 0x8b464780ed0736) (w 0x232c4fd882a8737 0x1d412d8d7f011a 0xbcc12c82531b6e 0x239c1ac839b0546)) (q (w 0x8b464780ed1256 0x96402f8db68547 0xa8c1a7835305e6 0x8b6109822d11ce) (w 0x3a12151c46f15e1 0x2282179c81108de 0x22ca1cdc8b7060a 0x32e22f8c90f028e)))) (q (q (q (w 0x2a82077c0ef042e 0x297a304c1bb0ba2 0x3702309c2fb0742 0x290474a461d9442) (w 0x18ce07a862f897a 0x184475585ad0cb9 0x2ddc20e45ad8c0e 0x3a5451e8ce08cef)) (q (w 0x132e07a84ca8da7 0x8da39dc5d51275 0x29240bb42378b8e 0x1d5e1ad81b48e7b) (w 0x328a3c5ce131221 0x2d5439647b7881a 0x10244d747fd88a6 0x17545898940906b))) (q (q (w 0x27d241cc93b0e6e 0x2f20fec47703fa 0x10244a8487184b2 0xc0c0788a9a9107) (w 0x9540f889ba911b 0x1d7c2da41f18426 0x235618184d8912b 0x21d2054c0a90261)) (q (w 0x2f227cc4f909fe 0x292436544ff8426 0x9d43c2487581fe 0x19863308a8c91eb) (w 0x23ee1c98a1705b5 0x20143df83731a91 0x2472495c8c9127e 0x3744411495998ba))))) (q (q (q (q (w 0x26a66b688c292c3 0x23244148d490f7d 0x249e2ea8926935f 0x243a4e0c2130b69) (w 0x5dc41749e592fe 0x28160c987e293df 0x22e44068f411061 0x11bc2958bf4940f)) (q (w 0x287626a8cb0942f 0x28ee0f98ac91d39 0x135c51ec0f50979 0x294e70b85f89483) (w 0x29660b08c071859 0x34bc08d82f708d5 0x1c3124a618132 0x29b62f7828e8c4b))) (q (q (w 0xdec32e8e8b166d 0xeb41d78440953f 0x187630e8bca959b 0x2bc65d285fd05b5) (w 0x1c1453d8a5d067e 0x14ac4ea81470d86 0x2c460e08da095f7 0x61258dc37f1af5)) (q (w 0xc9417c4b55812a 0x2d420edc10f03b6 0x15fc17a4325810e 0x20e04189f085eb) (w 0x42a4a7c3c3129d 0xe6420e410b821e 0x88e1e08222883b 0x27f2214c42f0851)))) (q (q (q (w 0x1ef45bf49f18c82 0x2dfe36083d893fb 0x3b325daca691b9d 0x115c2764bc797b2) (w 0x303e1de8c8889db 0x1172158c1bf0561 0x71c008445d878a 0x6960d28cd68023)) (q (w 0x19da0e3c57518e5 0x140427c45758732 0x20e003808289f3 0x30a055c45b0155) (w 0x54473b40c38752 0x3be00780ee8a03 0x126233bc00d14b1 0xe3434644998af2))) (q (q (w 0x5632580148d1b 0x117252cc3c5181d 0x4c41a43bb8776 0x1406046850088bb) (w 0x1ec130895f02f1 0x257e0848db8906b 0x303e12d8a650179 0xd445b385ad0e05)) (q (w 0x13544c045ad86f6 0x2c8e59188148e07 0x39ea0e3c25d038d 0x20644118391141a) (w 0x7562c681d484bb 0xc0ea80c5097d 0x1e0c4ee84750542 0x6d434b868f0e3e))))))) (q (q (q (q (q (q (w 0xe540f382c106de 0x1c3c7638c3b0722 0x3fc36289550d32 0x96c7934003860a) (w 0x2544601843c818b 0x1e0e09e880088eb 0xc52601c46f17e9 0x2e7a18ac37b14d2)) (q (w 0x14f43fa4b9f840a 0x17c0318d04984f 0x312659b878480c7 0x31ce4ea852b1425) (w 0x22da643ce9304a9 0x1c52644c7d30626 0x3ddc0bc4c8f841a 0xafc0604c939d4a))) (q (q (w 0x325e591882e857f 0x250a1cdc39b1109 0x328e44c88cb060a 0x20ac3d483091305) (w 0x20a440a882f0f96 0xc146704cb39046 0x32e60f18256996b 0x2a4c3fa83731171)) (q (w 0x23d613d88f49997 0x148a611cc2304b1 0x302a669c5211aaa 0x28ac5a44c0b86c2) (w 0x2d265ce840902c2 0x101466acdc51735 0x16cc17a85bc99af 0x54c0a7884085eb)))) (q (q (q (w 0x10f47198b6e99e7 0x266c2b04b6f8132 0xdac68cc2051337 0x28ac46882591186) (w 0x2cbc22180370a4a 0x378c58589ab12a2 0x26446388bd0812 0x1fdc0aa88a10266)) (q (w 0x33cc3104d298c42 0xd45854d299a52 0x353c4208a771a7b 0x1cda6a4cd290132) (w 0x17bc39685b308fe 0x110401b825713a6 0x33cc694851b16de 0x146e04c88c7117a))) (q (q (w 0x22f428d8e471a91 0xd0a28dc099118e 0x11bc14c8513143e 0x14ac59088d096df) (w 0xf2c1794cf38a4a 0xbce21e843f07fe 0x6aa694c5fb0e6d 0x6ae4dd814d006e)) (q (w 0xd0c1b082991291 0x10cc7294d498682 0x355673889489a9f 0x35b644b80ff1051) (w 0x12ae255850309cd 0x5ce0b980790079 0x1a3a273c27b0de5 0x7a433a82c7044a))))) (q (q (q (q (w 0x692163c3930722 0xcf402b868f8436 0xc4c41746f3867e 0xf8c24f4d7d8f96) (w 0x30e66e68c38893f 0x206218bc3171c79 0x35dc40c4d7f9c1e 0x35de40c87cb0626)) (q (w 0x21a46c3ca1f168d 0x36926c4c36b1d66 0x15a42fc4d8b8532 0xc245ae4da184fe) (w 0x2d764178815192e 0x17dc2ca85bf1595 0x9fc5cd4acb8bf2 0x14942b48acb1b4b))) (q (q (w 0x2b6c41788291062 0x20b4413881d145a 0x205441787cb0612 0x36e66bf87ec9b6f) (w 0xc246dc8db7131d 0x20a441885250f96 0x20745168adb105e 0x36de40a882d104e)) (q (w 0x36dc5ae81971afd 0x2b6c3f688310a4a 0x20b4413881d145a 0x18408581309aff) (w 0x96c39085a90402 0xf243c984b118c2 0x35dc1c88a5905f6 0x1e8405e882b0e32)))) (q (q (q (w 0xdcc60a85d90baa 0x20bc6bf80791032 0x20c45b888210a4a 0x209c40e87ed145a) (w 0x3232030c829105a 0x1cdc25783c9085e 0x2f92217c827103a 0x20742778503084a)) (q (w 0x182212c061104e 0x33544144c8d8c82 0x35de6ef80bc99ab 0x11bc6bfc63f0079) (w 0x18ea6c4c8171b12 0x30e46ce87150bda 0x27341998ddf1382 0x20745b885d9017a))) (q (q (w 0x1844148737104e 0x261c212842f191a 0x20546c483390ad2 0x14944168061191a) (w 0x28b44188b711042 0x186413881d0fda 0x16bc66a43338c7a 0x205c1ac808110d6)) (q (w 0x2dc42928b610cea 0x27f42df87ed1062 0x209c40e8a2d0666 0x21dc6d044258ad2) (w 0x2044358819073a 0x2dc45ae82131776 0x1e8438c87ed1062 0x10942ec80bd0c8a)))))) (q (q (q (q (q (w 0x207451683331052 0x1860308569104e 0x21f41a08081173d 0x18440b836b1d66) (w 0x16fc21287a10d3e 0x20c45b8882113fa 0x209c40e8a2d0fda 0x261c030c5690666)) (q (w 0x204409384be8103 0x1754790412788de 0xe443c6825b152a 0x17546574333872a) (w 0xd7c35b8a94884b 0x249c555442f939e 0x2a342a6854b145a 0x2d3409b8e188ad3))) (q (q (w 0x243440288fd0fc6 0x1d145a646b79052 0x23fc48787e50b6e 0x1adc2ea882b100e) (w 0x10fc1ff83d3031e 0x14940458de9032a 0x15a422889530a8a 0x250c217851c904f)) (q (w 0x1904343822d13a6 0x8403b8899032e 0x5e40bb89bf0fca 0x1d2c38c89b91756) (w 0x2cc2a28f0d0b6e 0x254c17b83d51006 0xf4c47f88270f82 0x215c47289290ad2)))) (q (q (q (w 0x250426d82f28b6f 0xbce32086451286 0x84c1818333139d 0x274c1798ba31132) (w 0x10cc21c83d50322 0x254c2b4890f1056 0x27d2199c5450a4a 0x115c3de8a2d07e2)) (q (w 0x1c641d6833310d7 0x329c51643338e96 0x27361d687e50fc2 0x22ca5a6c3ad10d5) (w 0x14440f7813d0426 0x10e41ea833305e6 0x243c2db882b0866 0x2d344a98569100e))) (q (q (w 0x7be1ff85450a4a 0xbce2db818b1055 0xeb40f789cd10d6 0xbcc4e641ef87fe) (w 0x225a179cb4d07fe 0x26fc1ac842f0b9e 0x1d2c38c89b90726 0x274c09b84250a22)) (q (w 0x1f8c0c581971052 0x1754486880511fa 0xffc2a2852505e6 0x200c1e9882712a6) (w 0x2d342b483d5081a 0xc0c1c1842285e7 0xe4c1ca842f05f6 0xfdc4e7433392a6))))) (q (q (q (q (w 0x1444099813d14ee 0x1094199870f1436 0x201435b819113a6 0x200c4a985d5121a) (w 0x7bc47f4333824a 0xf4c1ea82f30666 0x15a4413840d0872 0x151429283ff169a)) (q (w 0x1e3400141ef875a 0x27340cb89d31946 0x250c44c8bf109b6 0x1c3c4a0863d0c8a) (w 0x25542378973148e 0x3c3468381df0d8a 0x215c48788ff1056 0x149433488071252))) (q (q (w 0xf4c1ed83cb0a8a 0x7bc4a8809900ea 0x2a6a001c56912a6 0x65c4e98425060a) (w 0x225c6b68bf11c9a 0x2a4431e8645127a 0x23f4414813703be 0xc2ea890d100a)) (q (w 0x25441e980750132 0x14944a98569104e 0x2d340f783cb0a8a 0x34243038b128007) (w 0xa2c67682311cce 0x7f423b8a890322 0x326c41441ef88ae 0x27ca179c90d100a)))) (q (q (q (w 0x14944fd88a1175e 0xe0e4ae85108667 0x205c40c813d0726 0x3b419988210fda) (w 0x39433f813106b2 0x6c4303887b1c6a 0x2c4c734819b0e6e 0x25c126827504fe)) (q (w 0x7bc17985d9017a 0x15d41fe825b0156 0x103403a8a2d16ee 0x11dc0fe85c507fe) (w 0x10fc3de86c113ea 0x15643348457172a 0xc2a2854d0a4a 0x20ac2e08d068157))) (q (q (w 0xbcc2ea8807121e 0x254c54485450a4a 0x10fc03a843b07fe 0x2ac001856908a2) (w 0x4dc75987f48007 0x5da055cea31152 0x2c9c3c941ef98aa 0x136c1a242f38062)) (q (w 0xf560cb86028667 0x1c1474a8bf3168d 0xff636286990d86 0xac62e28c4b0561) (w 0x108e3ee83031181 0x1f2a217c1f10179 0x2e0a2a6c82f09b6 0x1e43fb4569929e)))))))) (q (q (q (q (q (q (q (w 0x16de18483130fe6 0x157a16ac2d51d61 0xe4c1c88561093e 0x255435d870f0ea2) (w 0x1f222e0c35f0d86 0xebc2de45b78b6e 0x19642e7c2130766 0x13dc27e8c2c8d6f)) (q (w 0x8de1e1823689ef 0x13f61e4872d1ddd 0x208a413caff0f19 0xf22435c89119fa) (w 0x22821fac6df07ea 0xbac36fc0751b92 0x26e42a889e912ca 0x158c2f2865690f7))) (q (q (w 0x268c43d875d0f22 0x2f43ea88cf110e 0x33ac468494f8bae 0x33bc32b894f0886) (w 0x21ec3ae87910ac6 0x3c44d188cf09c2 0x52a43dc7d5110e 0xbac74a802300a2)) (q (w 0x15444f48177016e 0x194c3c889b90d6a 0x27d446886191962 0x20fc45d85630886) (w 0x1b7a05bc0f109c2 0x15444f482eb1d2a 0x1baa0a5c0f11372 0x10246f187b30986)))) (q (q (q (w 0x165405b88cb13a2 0x157c32b84430a4a 0x52c3ae87910ac6 0x138411c887b1182) (w 0x1f544d18887119e 0x27d42f288ca816f 0x195c30c859511a2 0x110c27087910e16)) (q (w 0x17961f384968297 0x4b4175802300fa 0x15444f48177025e 0x10640a589b90d6a) (w 0x22ec46285630abe 0x1f607884e1107e 0x15444f4824705d5 0x2f403e875d1372))) (q (q (w 0x233c3ea80f1016e 0x16f203ec9a3110e 0x93405e40b78ae2 0x16bc2ec8e5f0297) (w 0x16c62d883408dbf 0x1bae23b81fd0515 0x29bc243814f0c41 0x253e04b80bc90f7)) (q (w 0x28624e6c8c90bb2 0x1d443a49d993b2 0x29be0488b9a945b 0x29bc42084870c41) (w 0x1044684a6f939a 0x39ec26788cf083a 0x6a45b040418abe 0x230c4f98b4916e2))))) (q (q (q (q (w 0x29743a889d30082 0x3d0436189550e0a 0x228420489ab0a4a 0x17c420848702ae) (w 0x1d43fb8a6f0266 0x14244e688bd118e 0x106464887b1032 0x1060208643117d)) (q (w 0x3a0a0d4c37718ed 0x384c46045098402 0x273630c8d3a90f7 0x274a4f9ce2304ad) (w 0x2104043843f08b6 0x219c05e4a6f80f2 0xdc46489d30bb2 0x1e4420808714de))) (q (q (w 0x2a467058e1294df 0x11bc57fc1470a25 0x2d525a4c3ff164f 0x51c40c8b4d822e) (w 0x29da5aec0790266 0x10245cfc11702c6 0x3cf25ddc0791082 0x43c0ed82f9063a)) (q (w 0x2eac1a187d50522 0x1e446389b90d3e 0x191446641db840a 0x76c3a5851308de) (w 0x23045ae8bbb1032 0x95c45083ff0812 0x21040ee8e21012e 0x14ac727431d80f2)))) (q (q (q (w 0x18f44664bbb8a4a 0x2e9473d846f119e 0xa3c60988c31776 0x2eee03c88c71e7a) (w 0x1d745dd827b13a5 0x25c12b88a103b6 0x21040ee8e21041a 0x210218ec31d00f2)) (q (w 0xc725cfc079173e 0x2e7c40c81db0e96 0x95c71088a11182 0x1e4420809703ba) (w 0x274c3b78d4e83b7 0x95c0ed8de31616 0x1e4420809703ba 0x4cc5ae887a83b7))) (q (q (w 0x76c03c88bd118e 0x1e44508841012e 0xc7603c8a8a83b7 0x25c55641db83b6) (w 0x76c420831d0edf 0x76e03c88bf14de 0x24fa18ec1551699 0x20143fe883506e6)) (q (w 0x342ec89530f7e 0x334c0998bf7017a 0x102439b85b30afe 0x76c3b780bd1e9a) (w 0x1a0218ec31d0c8a 0x11d41a48a551a26 0x16cc2de8d110afe 0x220c669873708b6)))))) (q (q (q (q (q (w 0x3432284091bc6 0x201218ec31d010e 0x3122420c93f06e6 0x1c18e487b948a) (w 0x3ccc4a9431d8012 0x169632085a50fde 0x24244968e6511f1 0x12da3f7c5790ae6)) (q (w 0x318440248bf89aa 0x24fc537c26111f3 0x1efc486893b127a 0x1e422b86eb0bb2) (w 0xc742d28d710c82 0x1cdc003800903b6 0x16963b780bd0c8a 0x24ec49e86fd1235))) (q (q (w 0x1bf648688e110a6 0x191418e86410bb2 0x3be42d2876f017a 0x24fa2d2c76f017a) (w 0x1ec4154a8b9d32 0x1dbc4a94aad8f82 0x176437e88fc969b 0x145448d46fd8c8a)) (q (w 0x1bf25aec8fd127a 0x2d3422b86fd863a 0x23e449f4b9f8c82 0x1764486893b127a) (w 0xa2c32081fd0c8a 0x17e42f9825b0466 0x76c03c80bd173e 0x169418e80070012)))) (q (q (q (w 0x2fac145c76f169a 0xf2c7968f4c8b4b 0x1dbe2378811153a 0x1a9c3b78a4d0689) (w 0xa2c6fa8d0d1df2 0x240ed8f7b063a 0xa1c743476f800e 0x3cac02e8d710b5e)) (q (w 0x10fc3de89fd0056 0xc74609818f16a2 0x2b72143c28b010e 0x16944a982870ede) (w 0xa1e3228737017a 0xa1c0ca86fd0179 0x7746d842878516 0xa1e320828b050e))) (q (q (w 0x20ac2f88bab0fc9 0x33844ab89648517 0x16960168af2863b 0x1bf641482451219) (w 0x176437e476f9a8e 0x1ef65858b448dfb 0xaee17c86450575 0x1a063408b570709)) (q (w 0x141e20685070b71 0x33606880cd0c41 0x24de0038091126d 0x28b254ec1bd16f9) (w 0x540f14a2d8796 0xc6a579c02903ea 0x1c643364b4d89aa 0x16d2336c73f149a))))) (q (q (q (q (w 0x17a43d64b7d980a 0x4543ad47ad8bc6 0x28346704b9f8232 0x14041088c529777) (w 0x187c10c4beb9bfa 0x10142e387db0bee 0x246a10cc44d1e22 0x19043ad47db9eca)) (q (w 0x4645a2818497e7 0x321c0d48736980b 0x84c58e827f1c76 0x6ec10587149827) (w 0xad627082b4985b 0x22443ef89911241 0x1494642897a9873 0x314e048875a9893))) (q (q (w 0x3156204845716f1 0x84c5be8e931991 0x24c046873096fb 0x1a9e353887e98c3) (w 0x3c4681830917bd 0x2f7e2218efc90ff 0x3d9a63bc0951809 0x3bf44c44c8788ba)) (q (w 0x17443414c8d8812 0x13845684c9b86fe 0x20cc5b84ad18626 0x4cc41a4ca78812) (w 0x1bac1188682995f 0x399a664c5c508ee 0x2f32250c6eb0942 0x84c41c46eb87fe)))) (q (q (q (w 0x335639d89409073 0x84c6e28a9f19cd 0x219c6984ceb80f2 0x96c4fd4d0384ae) (w 0x7c453888cd00ea 0x32ec1ac82f100f2 0x3b44978cc31432 0x8463538211001e)) (q (w 0x26ea178c3931199 0x3baa538c033005a 0x29c447587311a56 0x8444164d098d4e) (w 0x29c4475892f17d6 0x2c22108cd090d4e 0x84668482110e6e 0x3d025f5c30905d5))) (q (q (w 0x78a684cdc11442 0x116c0398d1b0086 0x85412b809d12da 0x10e3538255041a) (w 0x18fc58c85af1541 0x1c840cf407383c6 0x1cc6fd81f30092 0x3b244df89010086)) (q (w 0x17544a0825705be 0xd04384869d1276 0x4d43538255040a 0x202445a894906d6) (w 0x16bc7114043905a 0x77432386410d12 0x17544a080431136 0x1a9c497825504ae))))))) (q (q (q (q (q (q (w 0x355477340439276 0x378c21e8a1b1222 0x67c1c984570e1e 0x250413f8281119a) (w 0xdac353893b0baa 0x2524404882d04b6 0x2622021c8b50086 0x355420480970122)) (q (w 0x35ec70180738a4a 0x9dc139839f073a 0x1a9c12d8393119a 0xe7e4a4880906d6) (w 0x247c06a84511a09 0x14f44d58c8d0812 0x252449785251aaa 0xfc3f3496d9012))) (q (q (w 0x178c0cb81a5014a 0x247c10f804d0bc2 0x25b4376816d0cea 0x25243538239125a) (w 0x1b943b6403f9012 0x1c4103c2070b86 0x5b433a821f009a 0xfc2f1c96d0b87)) (q (w 0x22c04887c30e62 0x1a9452e86bb0472 0x94c01787510d8e 0x8144aa870f073e) (w 0x4d436187050682 0xa4c3538f4106d6 0x1d468480791136 0xfe41689491012)))) (q (q (q (w 0x1f0c398826f0bc5 0x23341c9808b0122 0xe7c129802f007e 0x29743878341040a) (w 0x1b0c4aa86bb0e0a 0x4d402180751e82 0xdac3538239105a 0xbe4a488b51012)) (q (w 0x355429e8c55123d 0xfe35388091292 0x10e35d8a5d0b85 0x95412d83930e22) (w 0x247a149c239040a 0x28c2df8561170e 0x282c3cb816d0cea 0x1c244cb825b0d7a))) (q (q (w 0xdac14983410a3e 0x3362051c9410d4e 0xa0422d843d0b5e 0xa4e35380991d02) (w 0xe7e099813d0f15 0xfc14987c30146 0x22d440488eb125e 0x1a9c01780991292)) (q (w 0x4cc5b640a39282 0x1a7c2fa8341199a 0x158466d875d0b7e 0x294c21f429386d6) (w 0x81401f82930886 0x64412a8257123e 0x28c466807904fe 0x2644048949116a))))) (q (q (q (q (w 0xbe4a0802f0d4e 0xfe12d827f05e1 0x28e475892f073d 0x87c02680710801) (w 0x29ec0b683410a22 0xba026c6bb0e0a 0x136c51e402f8e76 0x87e320889a80e3)) (q (w 0x6ec1c288390711 0x2c6a149c6a7037a 0x355443042f186fa 0x16fc4a484091222) (w 0x1cdc6e283ff1382 0xbc41ac81330d4e 0x17544a042938526 0x2640bc882c873f))) (q (q (w 0xba200c6a700ea 0x323a28fc6690672 0x83435345e38376 0x8961128768841b) (w 0x110c6bd8f2f0ac1 0x8346da847703ee 0x1a9c200825704aa 0x1a9a0fbca0b0d3a)) (q (w 0x16bc21e403f807e 0x100422b82550bee 0x1c3c01f81f7123e 0xd0438489970d3a) (w 0x7de353851f1292 0x83649784530cf1 0x11da200cbb30cf1 0x2332106c359041a)))) (q (q (q (w 0x7dc106827f152e 0x147c4a483390d4e 0x3532106ccd503ef 0x1a9c4668d7904fe) (w 0x84c28f88b48cf3 0x338445a451f8d4e 0x1b9635388eb0cb2 0x77400a473b860a)) (q (w 0x95c70b843e8edb 0x100620084768f17 0x10241eb80970881 0x2e4c3a185bc8f87) (w 0x19e454b83928e87 0x286c38c87510ac2 0x2444187852d0e96 0x1a9c3a183ff0812))) (q (q (w 0x814404833904b6 0x133c4ff4679841a 0x31840d089a11376 0x33c416789490e62) (w 0x29cc2ac834f1bca 0x367470088cd0422 0x84635388090426 0x84417882931a4d)) (q (w 0x9ec13a82811af6 0x335412d86a704fe 0x26405188088423 0x84445a86790d4e) (w 0x2024051820c8423 0x29941028213116a 0x28e10886a70132 0x832108c78b0bf1)))))) (q (q (q (q (q (w 0x384c1028911028e 0x1a9c475892f04aa 0x17e2178c0a3105a 0x19e636f843510ee) (w 0x81410681351011 0x22d417886790b7a 0x28c41686a71d52 0x24ec2ea89410e6e)) (q (w 0x3bec00a8946841b 0x1a9c10682f18c82 0xbc617886a6841b 0x81412a86790b79) (w 0xbc475488b503ee 0x1cdc10681330d4e 0x7de49d85d51282 0x67a106c3731011))) (q (q (w 0xa0413f80a30ab2 0x28e66a81f70d4e 0x1d4425e87b50ac5 0x67e3628955148e) (w 0x88402d8415040d 0x1c3c50d8c0b0a22 0xdec67541f799c6 0x9346ae42078322)) (q (w 0x88623b8b1313ea 0x1c8443b8213005d 0xb7c353827f08ee 0x2504051891f08ae) (w 0x2522178c93b0baa 0x17b443b451f8a3e 0x96c0398c0a8bdb 0x1a9c16f85ed0bf2)))) (q (q (q (w 0x2504051891f08ae 0x39042df893b0baa 0xbc446689490a3e 0x3c2c21f4073916a) (w 0x1a9c28f807304b2 0x28c48f845705be 0x1ce49d85d51282 0x13b4387852505b9)) (q (w 0x4cc4a386490e76 0x38046ce8c570cca 0x3aa4488827b1af6 0x35c42f683ff0812) (w 0x1cc10989c11b8a 0x1a9c475892f1292 0x17544a082df0e6e 0x2334051891f1276))) (q (q (w 0x7f46bd407385e2 0x1cc0018da9190a 0x1a9c2ea894108ae 0x1cdc49d80a3123e) (w 0x88432089fc80e7 0x1f9a110c7370b8a 0x24bc2678793068a 0x2334051891f11d6)) (q (w 0xb76039889b00f2 0x28c48f84570441 0xe7c039889b0d4e 0x1cc10f42f19276) (w 0xdcc21488a6843f 0x27f427885bf1012 0xb741a283bd0fce 0x226c03c88cd0f2e))))) (q (q (q (q (w 0x133c178894900e6 0x251c051891f19aa 0x6ac01742dd843e 0x20b4544809914ee) (w 0x162425e80ed01e6 0x1b9438989730cae 0xbdc3c987e70626 0x293427689011602)) (q (w 0x335410f894705ba 0x247c35388eb125e 0x1e4466893b0146 0xbc44a480731136) (w 0x28c48f8567099e 0x87e051891f0ad6 0x226c03c820d1199 0x836178894900e6))) (q (q (w 0xbc69382931cf9 0x23ac01f85f70b92 0xbc4039889b00f2 0x28c48f84570d4e) (w 0x2704017403f841a 0x1c4452e86750b7e 0x2d7c292820d007e 0x1cdc051891f0d4e)) (q (w 0xe7c10f82f11292 0x4f43fb402f9276 0x1ce52c84ec807f 0x1f8c03985d50fc9) (w 0x1f843ec8b8309de 0x28e2ea87e280e7 0x21f409e8bad0a21 0x3602106c3610a6e)))) (q (q (q (w 0x19bc3ea87a10e32 0x18642df825b04fe 0x149401789c11d52 0x2f45af86430ae2) (w 0x1f8c03986470bb2 0x1f2210fc7eb0fd2 0x2d7c65387dd1b16 0x1fa403987d90fc2)) (q (w 0x1fac321802f0fa2 0xba10fc21f0fa6 0x191c10f42938c86 0xc6f0421f8c7e) (w 0x1cc3ec87e1043e 0xb742a58b5e85bb 0x1f92039c073043e 0x2122039c0730146))) (q (q (w 0xba051c5270a52 0xdec73e421f8c7a 0xc5431685ac85bb 0x29a451d81f30696) (w 0x25cc32a41f386f6 0x2fc466886c50b1a 0x238c30b881d02ea 0x95c2d680750302)) (q (w 0x23bc17d81f30696 0x18f400680131be2 0x15bc3ec80f5002e 0xf41bd83a10cd2) (w 0x4cc03c82dd1116 0x367c0d4878482eb 0x136421842f1869e 0x95c53580750522))))))))) (q (q (q (q (q (q (q (q (w 0x1f6417881f302ea 0xbec53486690ade 0x222c00b837b0742 0x20720bac2dd00f2) (w 0x624099829119fa 0x82c55b8d8d069e 0x1e444582fb0376 0xe8416e863d02ea)) (q (w 0xdec5348079007a 0xc5410981a882eb 0x5d60ba827704e6 0x34e455a81ab087d) (w 0x371467585190302 0xdec6618b09040e 0x5d439b81f396ce 0xc54700827f04fa))) (q (q (w 0x29c324420784ee 0x29e0ba8079040e 0x5d4053820b1621 0x83c58840a780f2) (w 0x18a470a417580f2 0xdec03c89eb0456 0xb641468e14840f 0x6ec1bd807917ae)) (q (w 0x82c74585ba8417 0xdec103834f0332 0x342a105c175014e 0x65c1058399156e) (w 0x20ba105c19100f2 0x21ac381889d19fa 0x26e45d0817884ef 0x326c4cf879119fa)))) (q (q (q (w 0x135429289850ca6 0xd3a13bc86b04ee 0xf413b8291041e 0x62410580a706f6) (w 0x1e419882fb0326 0x1eec7748822841f 0x2f5c29287031122 0x1ccc535822f0522)) (q (w 0x82c01e820f0266 0x64c0c480a7017a 0x31fa105c07905f6 0x3b1a105c20b0c2e) (w 0x5ec36286991d7e 0x20bc3e280ff00f6 0xbec198820b113a 0x29c03c80bd007a))) (q (q (w 0x19fa105c1930312 0x83e6ec82330c16 0x5d41bd820b14ce 0x81c107834e8417) (w 0x81e1bd81750416 0x6ec0e0863d066d 0x1e40ba820b040e 0x29c1cc895282eb)) (q (w 0x29e05389528377 0x70631682a90b59 0x246c48e85971871 0x2262103c9211aae) (w 0x1002105c7e501ea 0x19240e08315050a 0x5d41bd8a6900f2 0x334a053c1bb014e))))) (q (q (q (q (w 0x157a0bac1551b32 0x392a0b4c9d102d2 0x27920ddc7df01ea 0x70648e820b1386) (w 0x34e069860b1a41 0x180c107c0f100e5 0xfbc0158044845f 0x10f2015c4cd0262)) (q (w 0xebc5ca423388ae 0xff40bb4277875a 0xb662fd8d90851b 0xcfa16ec1911029) (w 0x5f214ac363052a 0x3fc0a38f3b1d4e 0x83e1078eae82fb 0x133c27787a30079))) (q (q (w 0x1024126895085e3 0x181c01743159a6e 0xd2e521817a866f 0x15c44e085ef1329) (w 0x24f4477821318d2 0xf5c04b843f0012 0x2c2c602816486c7 0xf5c04b8009000e)) (q (w 0x2b0c678416586c6 0x17544a1827f119e 0x96c0bc89550e1e 0xd8e12c825300ea) (w 0x252c1ff8e6f0a21 0xe7e4898b131b8a 0x33343908cf91241 0x29ec1cf87370c8a)))) (q (q (q (w 0x1d412781790d86 0xfbe489880b105e 0x1cdc1c9895d073d 0x1e4322825b119e) (w 0x26541f78ba304aa 0xd8c0048cf106b2 0x5340ab8133105e 0x31244904363927a)) (q (w 0x14444a1844f08ae 0x1b0c1ff85d514f6 0xdc4df8441087e 0x25c710889d1686) (w 0x12d4312875b050e 0x24f409988ef1266 0x1cdc6e2439f9226 0x19e03389370c8a))) (q (q (w 0x5944818b0b073d 0x1d6c7108037012e 0x2abc606406780ce 0xdf421f89211416) (w 0x3cd401b818b0e2e 0xc2c0aa82590726 0x20bc218825b0462 0x4cc1b1817718d2)) (q (w 0x268c467835911de 0x5ec417439f94fe 0xd5a1f7c0750132 0x255451c82eb073e) (w 0x38fc1c982cd0e1e 0x9645a0825b0392 0x29fc467835904aa 0x96c71442cd913a)))))) (q (q (q (q (q (w 0x1b141b189fb0d32 0x25c1f7875b105e 0xb3403a80910132 0x29fc4678359113a) (w 0x1d6c1b18446859b 0x27ba1cfc091012e 0x255450c81330616 0x77473583930e1e)) (q (w 0x95412c8b4104b6 0x29fc46782cd073e 0x113a166c93306b2 0x24cc2ea8943154e) (w 0xe7e166893d11de 0x1d6c1b182ad0699 0xb341cf8091012e 0xe7e1668352869b))) (q (q (w 0x1754154844f1285 0x23bc4998e9f005e 0xa4417686fb0e92 0x2c2c1ff834f1226) (w 0xd3444e82cd0882 0x31a412781c90266 0x24f401b88ef06c6 0x2e8c1cf81651206)) (q (w 0xd8c634834d049e 0x962127c8ef073e 0xd8c1278e2118a6 0x9ec4db424f873e) (w 0x335c27a42cd84a6 0x3c448187e90262 0x324477893301fe 0x1bec34e83ee8193)))) (q (q (q (w 0xa4469580c905da 0x20bc6cf88ef06ae 0x24f40fa81c90132 0x1d6c1b182b30e6e) (w 0x227469a8b43012e 0x1c52064c2cd03ae 0x315c1568e3f0462 0x3241b18cf106ae)) (q (w 0x3bcc04b81b6855b 0xd4c71f82311682 0xab406488ef18ae 0xb341568066859b) (w 0x62c246892080cf 0x110c12780f50fd2 0x244c481889d07fe 0x7744058441087e))) (q (q (w 0x55412c8165006e 0x19c41784310616 0xab406482cd0266 0xba064c21300cf) (w 0x286405e41658566 0x51c1b0833e849f 0xa6417e86f2855b 0x1bdc1a141e983d2)) (q (w 0xb36322802e8567 0xba154c2a9005d 0x183c017430b8c2a 0xd8e308802e869b) (w 0xba15cc5fb0571 0x11ec017439f8c56 0xff623f802e87df 0xba214c5fb0921))))) (q (q (q (q (w 0x17ec3244447890e 0xade2fd82b6889f 0xba23dc483005d 0x3104017447f9896) (w 0x121e2fd8bc08907 0x150a246c6dd005d 0x347401744918bf6 0x123e2fd848e89df)) (q (w 0x39b228cc5fb1ccd 0x370c017451f8bf6 0x152e2fd863a8a87 0x339a2b3cec5005d) (w 0x17ec453456b8bf6 0x16362fd8ec08adf 0x29f22d6c5fb178d 0x17ec0ac45bb8bf6))) (q (q (w 0x17262fd8cb682b3 0x1272303c5fb16d5 0x17ec077449d8bf6 0x182e2fd8cba81df) (w 0x334a27cc5fb09f1 0xac4017460f8bf6 0x18462fd8d488563 0xba0d4c1a9005d)) (q (w 0x17ec25040418082 0x18562fd87ee8943 0x1e62017c9d9005d 0x17ec11046298bf6) (w 0x7ce2fd81f28443 0x6ea0bac5fb02e9 0x3bdc3d941bb8bf6 0x18ae4e588b28bf7)))) (q (q (q (w 0x101455589270791 0xd1c490462d85ea 0x18ee04989ba868f 0x2a2459f80af14d9) (w 0xdc0ec8b1d1382 0x76604985710c76 0x15c45b180d303e5 0xe7413f834f0526)) (q (w 0x7640c68213163a 0x34e6dd80930c8e 0x6c413f865d16f9 0x5340a88c69035e) (w 0xba0ecc5cf0426 0x173c2bd85011a52 0x7ce10981d918ae 0x7cc5be827f14c9))) (q (q (w 0x34c10981d90e66 0x140608a8a7683b3 0x53406981510b95 0x34e06985ca8b9f) (w 0x34c08a85cf14ed 0x18ee182888081a7 0x9b4539808d0799 0x1dca069c5cf01a6)) (q (w 0x23460d426d9c86 0x2c0c3ae43cd800e 0x173e517855f04b6 0x18f63878a391d29) (w 0x190e48384d51225 0x395a322c7750679 0x14b44cd464985f6 0x83a32ac13d06be))))))) (q (q (q (q (q (q (w 0xa8c5d54665832e 0x133424782928547 0x101c2a484868cf3 0x6444d143c38786) (w 0xffc18744078316 0xcd61698334890f 0x302a2a4ccc30179 0x2e72353c25b0b7e)) (q (w 0x120c39686dd993a 0x19840e18a550ba2 0x1b9611886088dbf 0x174436f86f78d06) (w 0x140c20e46df843e 0x198452a859f0be6 0x1072281c5d10386 0x8c4331c5f50cc6))) (q (q (w 0x1744281868316ae 0x140c37285188a07 0x3b4c40b45038dbe 0x1fd445488ab1bda) (w 0x1e3228cc2df007a 0x369c45846df8096 0x1cc66ea80bc8dcb 0x1b9669486e50bb2)) (q (w 0x198c2fb8d0f0839 0x2f413a8d230cc7 0x17440e185d9135a 0x96c331893c8e6f) (w 0x1c3c3c68393060a 0x238c1af8b47132e 0x1cdc62188051192 0x140c48285d10386)))) (q (q (q (w 0x297c33e46638dca 0xfe01f88c08cfb 0x244a372c783120d 0x31143284737827a) (w 0x1cdc405473b860a 0x198c10f86088e6f 0x150c21589fc8c13 0x12bc2a7866319be)) (q (w 0x8c434185030cfe 0x1bdc00185d10c12 0x8c6331821f0ba2 0xc0c0708b5b0d51) (w 0x13c16280bb08da 0x21a4288878d082e 0x1d24387816d02d6 0xcfc38489970d7a))) (q (q (w 0x13e14c813d06be 0x29a05dc27f0801 0x37ec00841d983b2 0xcfe07a8e94858b) (w 0xc8e4598323100d 0x18ac20bcd871701 0x10ae45988071132 0x6ea281c6c91571)) (q (w 0x6ee6088a0b0abe 0x24822a1c46f18cd 0x6246a945d192f6 0x53c0a9883c8c13) (w 0x332c5ba88d082a7 0x1b2629b8a828cc7 0xf042bd89f70c59 0x237c2bf857d078e))))) (q (q (q (q (w 0x387a37bc1c5037e 0xf042bd862d0bb2 0x70c75e88df078e 0xbd23a1c1c5037e) (w 0x714522854f0812 0xf1c1e281bf0af6 0x2a6445743c58dee 0x110c12d89c11216)) (q (w 0x387405e82f50812 0x15ec31685d90be6 0x15fc2be83c70782 0x219437b891911be) (w 0x6fc0e18ebd078a 0x1d0c46341bf838a 0x270405e41bf837e 0x71651c8d448387))) (q (q (w 0x374a17ac3051699 0x15321e0c0d10862 0x10a21e2c10b0c82 0x42a1e3c2cd02b2) (w 0x3082085c3c11c8a 0x2c8422b882112c2 0x10fc5858b8d07fe 0x2d4422086170b12)) (q (w 0x1e1c4158b8f0cae 0x20bc6be8a4d0baa 0x190401a802d0976 0x398c08f87cb078a) (w 0x34423480ed0216 0x207c41480791032 0x2152085c647037e 0x103439443c1828e)))) (q (q (q (w 0xf044b243c58bb2 0x153e1e280bc8783 0x34408f802d1615 0x6b469b411f8992) (w 0x47c087857b8362 0xb3208fc0d10762 0x34408f857d8852 0x13242be411f8992)) (q (w 0x114c4a9457f81a2 0x26c45858b9d00c6 0x6fc08f857f0816 0x12fc03a8bec80c7) (w 0xf2c23483b107da 0x6fc28b81730816 0x1484099873c823f 0x102c1e58469023e))) (q (q (w 0x42c07683c702e6 0x15f403184c701a2 0x42e03184c701a2 0x34403184c70af9) (w 0x42c0d681b11a6e 0x3441d88063006a 0x48c0168d3c80c7 0x252a085c06301a2)) (q (w 0x332c450411f8772 0x135427d43b98cc6 0x273c1e089bc89f7 0x11a44c3895314e2) (w 0xb4076844107fe 0x34409180350216 0x13544bd451780c6 0x291c3a884bb0ac2)))))) (q (q (q (q (q (w 0x259a2bec6c512aa 0x30f227dc57d09f6 0x230c49188ab028e 0x110c10f84fb120e) (w 0x96c13f82050b4a 0xcc0768dcb1c42 0x10a410f44fb94e2 0x30922bec0d10216)) (q (w 0x246c49f852b09aa 0x15822bfc90d127a 0x15fa316c7bb1e0a 0x11041ff857d0bb2) (w 0xf423484fb017a 0x2c842528b5f005a 0x368c24584a90a2e 0x48c01a810b0852))) (q (q (w 0x2a62016c06301a2 0x9fc2d288190886 0x29c440b8dcb04b6 0x208c41088311736) (w 0x2d7c590802d1052 0x129403181230a2e 0x42c24584a91b46 0x1f440c402d81a2)) (q (w 0xb6264802c80c7 0x2641d8817f1c25 0x3442648429005a 0x164c25f407d837e) (w 0x310c51c8a4d05d6 0x274c1c88d250e1e 0xee40348407139e 0x8141098681043e)))) (q (q (q (w 0x2b9c12c825b153a 0x62c0c881210066 0x1f41f783fd007a 0x34423480ed0132) (w 0xb4254845708b2 0x6fc1d88161094e 0x34460b40339752 0x131c0c1843e80fb)) (q (w 0x1f2085c033005a 0xcc016810b0b4a 0x5cc1e38d508067 0x1f6016811b01a2) (w 0xec41668e130851 0x60c0bf810b837e 0xb406880330236 0xec4723848a8067))) (q (q (w 0x29840164121837e 0x34408d810a8247 0x42e016817f005a 0xb408b80d11e91) (w 0x42a091c123017a 0x42e0168123011e 0x153a091c31317e5 0x34401681170b96)) (q (w 0x6428184b882c3 0x10f421d80890796 0x2f423480ed02c2 0x48c03e84d70b96) (w 0x45c718811b03b6 0x2ae20b0c0d1005a 0x158c00c875d0e32 0x48c0b0844308b6))))) (q (q (q (q (w 0x38c40ed80bd09ae 0x46c08b80d10b96 0x66085807d005a 0x110420586410549) (w 0x4841df8a870c4a 0x6404781170c4a 0x66068802d0236 0x45c00c86e90d11)) (q (w 0x344016811b0066 0x64206885080fb 0xcc016811701a2 0x724438401980fa) (w 0xce5cd8728805b 0x13d203ec1bf0791 0x6fc531410b837e 0x48e0df8a548243))) (q (q (w 0x2afa0b0c1bf1675 0x6fc59a417f837e 0xf1e0df8b968307 0x1e4a1e4c1bf1711) (w 0x6fc00543ef837e 0x101e0df8e048017 0x33d2214c1bf16ed 0x6fc279448b837e)) (q (w 0x12460df8490894b 0xfb2254c1bf1a09 0x6fc27743ed837e 0x131e0df8b2e8973) (w 0x28aa264c1bf1bc1 0x6fc39644ef837e 0x13d60df8d8289e7 0x3b6a27dc1bf1e1d)))) (q (q (q (w 0x6fc74e4503837e 0x153e0df86848a2f 0xfca260c1bf0981 0x6fc20143f3837e) (w 0x13b60df84ec8807 0x2dc22bec1bf1099 0x6fc42d457f837e 0x2c60df80b08cc7)) (q (w 0x3942008c1bf0021 0x6fc4234685837e 0x11560df84548dd3 0x117237bc1bf0ff9) (w 0x6fc2ba445d837e 0x19de0df86768aeb 0x11d227cc1bf09f1 0x6fc18b4475837e))) (q (q (w 0x13f60df84fc862f 0x13da255c1bf0955 0x6fc2b444f7837e 0xbce0df82f28ad3) (w 0x8da396c1bf11e9 0x6fc7094237837e 0x1d0e0df8b328e7b 0x304a3bac1bf13e5)) (q (w 0x6fc6434783837e 0x1e2e0df8a908f0b 0x10021fac1bf07e9 0x6fc05d4401837e) (w 0x11860df84608177 0x2faa0dfc1bf0589 0x3fc62d42c581ea 0x4b42f2812e8f27)))))))) (q (q (q (q (q (q (w 0xdac02644198832 0x199a2f2c53706f2 0x31e23cccbc91b3a 0x1fe23dac3a90756) (w 0xe9407f8c210a6e 0x1fe23f0c3a9074e 0x29dc0998b4706be 0x2c3c07680ff1036)) (q (w 0x1dfc3be869f1822 0xea41d582990c0a 0xcee19d8c3a8fcf 0x1fbe03a827911ad) (w 0x25a412d83590801 0x2ca23fec305072a 0x2bfa404c3a90756 0x22ea416c3a9074e))) (q (q (w 0x17e412d827f072a 0x158c32b84430b2a 0x293438c87510f0e 0xe9426a84b70e7e) (w 0x293419948398752 0x6443eb88bb00e2 0x20e446d818b08ae 0xcce1d2821f11da)) (q (w 0x1cf445189c911ad 0x5dc03a81331376 0xea41d183a510ea 0x154476381c901fe) (w 0x3fc586873f1372 0xa4c46983331036 0x1f5c099817e8667 0x3fc078834311a6)))) (q (q (q (w 0x2de42de881b040a 0x10246f18efd0e1a 0x3c6440d40ad815a 0x235c0bfc82d0a26) (w 0x1d2474a80ed015a 0x1dfc3be85510d3e 0xea41d382991012 0x26ea056c3331a52)) (q (w 0x1c3604c8a891c0e 0x1c3c47687770f69 0x1f844698d8f0c7e 0x1c3440d47e18746) (w 0x9ec72e88f10fc2 0x17b42fc827f1176 0x84c1998d291382 0x9ee16f80ad1146))) (q (q (w 0x371413d840911ad 0xccc69480ad1146 0x27042f78ea8815b 0x2bb42de427b9a52) (w 0x5fa386c4090952 0x235a0bfc3a9074e 0x3b4229817f0e1a 0x154434f87491d2a)) (q (w 0xa64404877f0efa 0x34a4056827b1146 0x21b2056c2df0666 0x2384056817f8bb2) (w 0xcce2ec88e0815b 0x21d413d829311a5 0x299403a85f91036 0xea41d28b1d10ee))))) (q (q (q (q (w 0x15aa13dc21305be 0xb7c3cc821f0712 0x84c78883a3094a 0x84c2f688948f33) (w 0x1f842ba87988fc3 0xc1418188ed0fae 0x9ec13a827f1176 0xccc43682131e22)) (q (w 0x9ee05682df0746 0x18fc10f87e711a5 0x1f8613d88a30f33 0x16bc2cf863f16fd) (w 0x9fc2fb85f90e2a 0x1f8445d459f89ce 0x235a3f0c2df0b3e 0x1245fc85a91e26))) (q (q (w 0x21dc47882050ff2 0x22ec13f84770bf2 0xe9c3f088ed060a 0x228c05682fb05be) (w 0x336c47847e184f6 0x13d455083810b7e 0x1fbc6fd44f584fe 0x13d40248db50dee)) (q (w 0x29e40c4881b0ff2 0x345418288bb04fe 0xea41d183a711da 0x9ec45180ad05f6) (w 0x13d622b88db0886 0x4d429e8d190e29 0xd6440d87f90092 0x228c13f8a790312)))) (q (q (q (w 0x1e6445d47e791e2 0x236c27a85750fce 0xe8c3f0844308ae 0x228c05682fb05be) (w 0x381c58544f584f6 0x2fe404c88d704ae 0x1c5410287f9033a 0x116c22b8049074e)) (q (w 0x167c13f88f11146 0xc0c47688bb0aea 0xe8c27a87d70612 0x9ec05682fb05be) (w 0x101430f85f6815b 0x5fc056844d0b8e 0xe9445f40ad91c2 0x1754470417f8752))) (q (q (w 0x2222056c0ad11ca 0x1f5a13dc0ad059a 0x191c44443a38626 0xd7c6cd43a7815a) (w 0x234c0bf88ec89eb 0x2b444486470c82 0x122441c417f91b6 0x190446988ed0eda)) (q (w 0x1de430282910c8e 0xea41d5817f0e72 0x1754472827b11b6 0x222447085d910da) (w 0x43c1d1417f815a 0x234c47680151072 0x1e445d86470c82 0x239446d80ad1112)))))) (q (q (q (q (q (w 0x23842ec886d0baa 0x4cc310417f82fe 0x66076801902ee 0x26e41ca80c502f5) (w 0xccc43640c58e32 0x2b411088888667 0x239422b833304f6 0xcce0bf88e10baa)) (q (w 0x149433983730ff1 0x1e5c25b84cf16be 0x1ed43be87771822 0x234c19988f10c32) (w 0xe942ea88e5074e 0x222403c88bb0752 0x9ec476817f015a 0x2b4444864111c2))) (q (q (w 0x248c05388c2815b 0xcf41c988a082ff 0x1b0c4aa87050e1e 0xcce4b8817884f7) (w 0x3bf21b9c22d1165 0xe8e632840916e6 0xe966da8dfb1541 0x102422084c502c1)) (q (w 0x1484261815a82c3 0x26ec0f881e2874f 0x1f423c84c68753 0x36ac62b80108757) (w 0x271a0f8c21303e2 0x116c68d447988fa 0x12de08c8b548913 0xafa262cbb702ed)))) (q (q (q (w 0x1b2c1768ec700a2 0x2b44dc8551137e 0x167e0a384c4857f 0x2b429485271469) (w 0x13bc04b8c068e73 0x32d445947998afe 0x251446588991286 0x5ec5088a9a8f6b)) (q (w 0xae234802a8faf 0x2df43c1809303e5 0x1f6c47e41f383b2 0x214c7be88288fc3) (w 0x2b448d893f124a 0x1d409981f08fcf 0x157a3f7c6cb137e 0x1a4c3b547f99386))) (q (q (w 0x8420a80550452 0x14440b68675017e 0x1aec52e817718b2 0x1c3c38889551436) (w 0x1a8a05fc0ad0a6e 0x5e23b5c8cb0c56 0x247403a88098b82 0x16cc292800308ea)) (q (w 0x2aa420489ab0a8e 0x1e446582cd1a52 0x4cc4948857002e 0x22cc0a7882b01aa) (w 0x206e056880702ae 0x11d41a180751761 0x151c2de85b3040a 0x5c55484091356))))) (q (q (q (q (w 0x53c41580d50266 0x22640ab88b30532 0x1b0a416cd291036 0x3fc4df84c50086) (w 0x1f04149836b11fe 0x4cc2a28e0d128a 0x201c0ab88b31056 0x17644a9881b1132)) (q (w 0x3544d585251272 0xc7a021c14f105a 0x1d442af821f0526 0x2b1241cc91d12aa) (w 0x14940218839137e 0x206c44c882d1356 0x53c41580d50266 0x3564c68e7a8087))) (q (q (w 0x111c40dc0430c41 0x1d9e3b3859c905b 0x24e21e9c3d30305 0x1b0c3bc86050b1e) (w 0x11a441686cb10ea 0x29dc415848511fe 0x1cf241cc0d10086 0x5c41c884780ea)) (q (w 0x5c39e48398086 0x2472426c0750086 0x15144038d6f1012 0x3bd42048c630a4a) (w 0x8b41b988cb1a52 0x20b4494885700f2 0x3440218a771056 0x2862068c0ad109a)))) (w 0xa6441c40438086 0x34444c882d1166 0x10e4a980d70086 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980386013),(2,14794586003383372562438),(5,98967590600839),(8,810744151738220686),(10,100614307520609),(12,1288149902233362463),(18,2332729673507802052770283804704802),(21,4381532844222440022505737640083539),(22,93468018196519),(23,58639802121807688792850546),(24,14564114486),(25,95667310641286),(28,35727241860989546055230714535740555399),(30,14362787926),(31,981890276178485275),(32,986393881107906624),(33,1080984321253335152),(35,128103306305670),(36,9298244486775166140585),(37,11843327642267988451354),(38,8457992613195251348015912824553489),(39,34760011924693455508791325),(44,3689727161645864124443),(46,8744693536427575722120),(48,8892344074953620176926),(49,614076294640216613692354863168),(51,1116995523670524024),(52,100067303481398),(53,1117024661265236065),(55,16616688715103144019930474951534026758),(56,12618117929805699014681),(57,123709487775768),(60,1581239),(62,116561924391106),(64,1013431425616298014),(65,936857585822449803),(81,117269494288334069109948482),(83,139102583791803),(84,65288783350142316842197135),(85,981886983951605787),(86,67),(88,1121498023584948377),(90,16174424203),(91,14430060714),(93,1139543209829433519),(94,1425454),(95,53337808909396279935152094368141361167),(96,282270278373146871828672757766),(97,2028471242300489109506482273075206),(98,130872677081342682534764566),(100,136351992635512),(102,14698078355),(105,118210050777247),(106,1292599620019126359),(108,9298239983722609852550),(110,123314123386405015691821122),(111,132506721984657),(117,1085463728806281351),(119,6899902026121064046707),(130,9335137993064728445102),(131,7932973744041330139274),(133,977399330331181209),(136,2398328957001978265617),(143,9298276029016866521177),(144,138553163702426),(145,1139532216458084546),(147,103367400738063147178860569),(148,9150548933144977547322),(149,7159938205905548295122350609023005),(156,136905372827849),(157,819687571398582299),(165,97318255845422),(169,8080511661237051899962),(172,986405978688807027),(175,119859250970779),(176,139102919516302),(178,842266599142613106),(180,12987489691782712402008),(185,14362820694),(186,66196584740194986375766131),(190,284755831075917288663582760974),(191,8265105218154795892800),(193,7933045819780329840787),(207,10589070662788589477910),(209,10847144907794660253702),(210,30225064158939170161885194),(211,203417369329699),(212,869297544567799922),(213,60150959396328725181218954),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873793445264703622),(220,873797843311214726),(221,71284395073523871926744963256978956343),(223,1049437680969285774),(224,4868332967907173220560988210397271),(225,129757540212782),(226,15237528551280588808230),(227,2271889873847502041422045460684834),(233,117570471193471488694116358),(234,12027750053606685204486),(236,1139516821147607199),(237,963870935370252352),(239,3394610782210705539086),(240,12885426223),(241,100066833784966),(244,52174531559270023069093006316749070382),(247,3394610782210705539094),(248,102816082509966),(249,1080970025991790751),(251,20771459291823392190458139155810836506),(254,139104395853993),(259,614090803299686577823835414575),(260,1342104577746755594),(261,8855256894083166822423),(262,596749967690269139898234003485),(263,1013393482733314071),(264,8892267492317867663502),(268,132504909987978),(271,2039922),(272,9335137983168721051763),(273,1121528813467541680),(274,33853944681719847845167138),(275,1414190210337841178),(278,1080966727188471920),(279,68008792679818029053501463),(280,139104395567159),(281,132506252296334),(283,1121528812729376962),(285,10588723865274370351130),(286,3288653839),(290,4612095881731566329887),(295,102816283836462),(302,4543735167950094162212434165039134),(305,36574175471422335386845231),(306,8855202854738076377137),(308,123616834470152191827386402),(310,37782326473739374294351901),(312,2271877479334687806636249575604240),(315,16175079619),(316,3357676757270472679438),(317,86747511944776467148570666),(323,117660295028871),(325,708174246064032567532456902743),(326,477898052143236709364611104790),(329,1761394),(330,11585073224685896048666),(331,117570471175457090184601610),(335,11289920813158069854226),(336,11289920815357093109778),(337,36574249204354882658844697),(338,9150566945894354174049),(340,102816485367922),(341,37783396492990289057349692),(342,94905288935630121780789279),(343,62476231120297846563851675032787419202),(344,76473450434690902668943474),(345,1400651923061030938),(346,37783396443450693088903193),(347,837769598330101875),(348,819754100241612915),(349,56221839838157080735432850),(351,8782565635006407006921443971874822),(354,11437526309087280939033),(355,7870515857365382719099762832277538),(358,1499250),(362,139102986379445),(364,9335169523759611019379),(365,14020088509750865256508),(366,1013416031244697630),(375,8855270421928506237040),(376,846826250805483333048840445974),(377,614086269569707707120303153209),(378,4464621025927757307959),(379,14362730635),(389,1099002567986659442),(391,12765583798203610259485),(394,1017933925799305391),(395,75264524615084520771223746),(397,4464621025927824416824),(398,37782289463144991978414102),(399,9150666047630171045977),(400,9150593984536695742522),(401,72542411870129661122642002),(402,132504641216647),(409,2398328957551734112270),(410,9150449855604658192552),(411,16443531378),(413,767549120744280908782603853851),(415,93695994163116321169399833),(418,124528251687765581851271193),(419,9150593986731289845789),(421,2066283055127776641038),(422,15235440754),(433,15235178610),(441,1080964527627829306),(442,132502896590993),(444,119857371111451),(449,1445706064028319770),(455,37783396443450692887576605),(460,139104932995265),(461,9150449853955188408377),(463,139104664330354),(465,1135039062661095559),(466,76473708761183119618728078),(467,8117553791813754798218),(468,842273197621624966),(469,76472638732915663712092354),(474,1017924578943811722),(475,14794739153262386675778),(476,138551351525437),(477,1139547061341659341),(480,3357676757270472679446),(481,1139531116610953331),(482,111610229211183),(483,1085491219483205826),(484,1121520016837673154),(486,100067303481483),(488,23757373539),(489,7933045819780531167379),(490,8301998709604642701335),(492,963884683024203970),(502,986399382088925326),(503,1013429226861772953),(505,1085484071986446530),(506,120411087536322),(507,58639802121807689665331338),(508,8892123369431062618246),(510,120410819158130),(512,139104395690160),(513,120409946636442),(515,1085497266998477000),(519,96720817879233314876301360),(523,2332717292293651395036583345496090),(524,25577393817150391245302906748612830453105021763590),(526,139104932995288),(529,8043645190834743615543),(530,79172421034033),(532,1139543211440177346),(533,39880734556760082290045131014464487450),(535,102815679758382),(536,96217066496030),(547,120410684416114),(548,122406174417886809864421391),(549,123709756719309),(551,136353804632179),(554,116562259886225),(558,15168397451),(559,1085495067035623600),(560,8892344074404871372994),(565,58639654547857848767987850),(570,1067469673476931726),(571,139104395854000),(572,64987621918987124745617555),(573,986406529451376754),(575,1139540463198052466),(577,1139540462795399282),(579,12766061183063787266077),(580,132505580740743),(581,9335137996365679460546),(582,986399381619105906),(583,121510196109427),(584,75263934292251464387018867),(587,16617236399593237087901235419493253126),(588,856689871660317657048476237834),(590,9335169526510537834611),(591,3166841946426044148030950735741819418986127386),(592,626472622171486023923079970931),(594,1121515617918664857),(596,986403230916870298),(597,8892375600152152965314),(598,34759975017706603835285526),(603,118208171556999),(604,76472638683373868250513522),(608,1013430327245988034),(609,120960977551507),(610,2213875024314985824278),(611,9335038905077705801922),(612,8892344074404938547394),(613,34760196392146288641499161),(620,2066283061724846432270),(625,2434136767347830231678982132613144),(627,1121528812326477993),(628,1139543210433405103),(630,1117025213840326871),(631,1013431426891784386),(633,132505379938498),(634,11584848044704326213661),(635,1121520016837755074),(636,9335065930523223466099),(637,8043622688235273388190),(638,9187564032779477336240),(639,12550758446),(640,968370137823658131),(641,8043591158639566766235),(642,1117015867454570701),(643,15839395979),(644,128102769434758),(646,29319845736436971480891418),(650,1585333595798167632),(651,98967590625448),(652,554663031953063580392747384887),(653,986393883255758912),(654,960738189015586725194300145681),(655,9298239943588489093232),(673,103367400765086945107173401),(676,103366643630126),(677,75264192573692292235722867),(678,9150296712869919252510),(679,76473708761169927626883266),(680,3547447),(681,139102919434394),(686,12987070831177367224400),(690,309521584070576447957271765017),(691,837732206746263575),(692,8892375602351176343746),(693,6936818044912748806259),(695,940910600226868163180298600508),(696,1859799),(698,1139547611097301186),(701,986394980821057670),(702,123709622509771),(703,1013431426891710658),(704,554663031141388823450805043231),(706,1414224295265525810),(710,1139543209829310579),(716,36574286124867380446683161),(718,13282160193960348811304),(719,3357577669831192469526),(721,138554572660875),(722,13959880839),(723,131957033337013),(724,136355079848104),(726,1017933926671949939),(728,37783211921946417352228890),(731,83571004350492),(733,76473708761177622731669619),(736,47688082829932397457944366957449158682),(737,517276387849255355810583884236451918069777),(740,851280397144834163),(741,788217355763269766),(742,2398346976348290105366),(743,3549773284930045095105665733976090),(744,9298276029017134923869),(745,1135039063399170220),(749,222108865839150),(753,100067370721453),(754,8458304594337056963242144364208145),(755,467997858884264306003884032134),(758,8892398124745010569386),(760,8855419042361449373723),(765,9150449851753615007760),(769,963870386419859479),(771,9335169526510873321587),(772,7896075758342000271499),(773,6899902032168378056819),(774,15237424986082553323551),(775,8080637785666051260531),(776,777502511240898437642916806682),(777,74961665804228828026634297),(778,1666451723256750181),(781,13872496542212319518776),(782,4611951758295274070038),(783,1062963874826166447),(784,14698561690),(786,14362566795),(787,921139219441970303187357958226),(788,950359589014364275),(789,1080969476168351805),(790,106394770294026689950908432),(791,284752808613717738307371589654),(793,284752808613717738307371589657),(795,1008926175781429306),(796,138553095626845),(797,37783396492987538466070557),(798,11843327641718031310870),(801,9150593986729276547159),(802,37783211994004011390222378),(804,1085473624812920889),(810,29319808793399880902328349),(812,11806790008317904691256),(814,1139516821147631786),(816,2072771),(817,1085473625149415595),(818,1013416022721683479),(821,12766061192959392145434),(822,103670001262959567227592760),(827,1013427578130776199),(828,8154433776309922652310),(830,96723216163142776045092960),(832,9335151500565276999860),(834,9187347845152077373612),(835,14351864145614343323654),(836,117661301325958),(837,14499438098204019736582),(838,284361177655804617240852458975203837999482091549876258),(839,30225064172451068555624458),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,3481903),(846,3514655),(847,3547451),(848,37782916774058281973399612),(849,2398346975798534291481),(850,3481873),(851,8744553896798023327803),(856,3449113),(857,3514649),(858,3547417),(859,1441254696840339512),(861,3416349),(862,3514653),(863,3547421),(864,1704131),(868,104576695600647841765367834),(869,1288077325875011598),(870,14499591230488700059682),(871,123709823778905),(872,227051231723534),(873,37783174906860530037088278),(874,14499591248083033849922),(875,864795044787724460),(876,14462706746241732370438),(877,3350823),(878,1085497267266912457),(879,284745856294081232964065402906),(880,940940824221138442079116689468),(882,1008926169741352987),(883,3383599),(884,76473745582604879591391420),(885,12766061198457352970266),(886,1585329197751697425),(887,3219763),(889,6368924221690545833409223779008552),(890,1589839395187032124),(891,1139543211574436034),(892,2066283061724846407694),(894,8043492053602328338479),(895,1414215499172503594),(896,3350841),(897,4464634536726975143992),(898,3416379),(901,13872496542762679066649),(902,94909015754472937713262642),(906,819751900950118568),(908,3547457),(909,14647165200672710262850),(910,3689727158897085054986),(911,3318087),(912,132506722246832),(913,14942313105852063088706),(914,711649014735487006),(915,15052993570294320398402),(916,80273610948710),(918,1085466478256726191),(919,284755831075894770665110487071),(920,132506319167534),(921,1139516821147566234),(922,1080944184179867760),(923,1117012562408857627),(924,2515308503280075556285756197109812),(925,4464634540573453680695),(926,120409543622798),(929,1013430876934668482),(930,2842911),(931,1135026961186775067),(932,3514715),(935,68312426362018359441178758),(939,1000285777286429109445917474850),(940,136355079839911),(941,1116972981198831736),(943,2040035),(947,15053047625036465766440),(948,33853944681719847509622818),(949,594269254159017262968834572313),(950,824254950284402785),(951,76170370127762595951108143),(952,27808651491857247890653213),(953,11585118278274758623261),(954,74962293209700666021634190),(955,3383667),(956,3416435),(957,3449203),(961,1135013221520236686),(962,124259512303790),(965,8080547704877679231111),(966,1441187618846343197),(969,26296534919090934823247901),(970,1288149352677892118),(972,8302030249096490901639),(973,2454431560583041301546289728946210),(977,12618090910408166268950),(981,238048629981232),(982,4612194978517769224241),(986,792357796619945127609552519280),(987,15168037003),(988,981886981737521210),(990,891814991203778695),(993,120410953080967),(998,14697603155),(999,1139543211977171160),(1003,19647110851797799667941390),(1005,1008889886260535383),(1008,1008923974476546137),(1011,9298167906334409187378),(1015,10552379879505288159263),(1016,11585253399457786454071),(1020,12987588811656377671768),(1021,10551947485560401289245),(1022,11807055750379109621815),(1025,131951194357894),(1032,12618090910408166268998),(1033,8265010643666361106462),(1037,1080984321186226288),(1043,19647258443769736394416154),(1049,132505581207753),(1050,2398346971400487780369),(1054,837749804301860922),(1056,138545310736445),(1057,12482723887),(1058,11584893080700599877643),(1059,120409543622671),(1060,14315123807345938333762),(1064,1008886590141939808),(1068,123617277192009961460531234),(1070,1715922041670549530),(1074,1135006073687965820),(1075,1085463728604979342),(1079,16107618358),(1080,93469629595694),(1081,1441218405574451217),(1082,3210102802481504575502),(1083,1049438780548047018),(1084,37782510941183410327478320),(1085,1139531664017686696),(1086,4612172457219889520669),(1087,4464359791307088150553),(1089,14698487950),(1094,2398324453952106733582),(1098,16712040618),(1130,2398324455051618361358),(1140,8855279415932480438384),(1148,37783396492993037769121840),(1149,37783211944481458322112560),(1173,76169410834020367063048214),(1179,102816552444043),(1190,9597493264),(1191,9597673518),(1192,13557637262),(1193,1966254),(1194,3383583),(1195,2629919),(1196,8855446079355061403737),(1197,1117015863091576921),(1199,788217356300263559),(1200,9298167939323516395550),(1201,9150666047626010296409),(1202,1288079525166702614),(1204,1441218405574606903),(1205,103366643605651),(1207,4612122915974116999197),(1209,3449209),(1210,3088705),(1211,72846488431799449416114232),(1212,8264979067335235330075),(1213,9298276025712023183453),(1214,16107962464),(1215,34760196396652087829258262),(1216,4464634536726975152184),(1217,36574175471427282584936465),(1218,4464634536726706651192),(1219,16107421726),(1221,981886980193509403),(1222,2892063),(1223,131951999377438),(1224,4464580488031405129753),(1225,3579064711049407315982),(1227,3383611),(1228,1589803107410591770),(1230,1080943082252017745),(1232,4612122915974116933661),(1233,1116998272919207993),(1234,4464634531777360625712),(1235,3579064711049407315990),(1236,1008911878036652093),(1237,14765744338),(1238,1933507),(1239,58034269161203918065491990),(1241,56081603338331),(1242,16643981425),(1243,16644964472),(1244,3547423),(1245,102816082608270),(1246,16107913306),(1247,1288077325875011610),(1249,1080983764853334109),(1250,1364638519540310030),(1252,10551947485560669921311),(1253,1080969471201878075),(1254,916113412467674390415538610231),(1255,16107651130),(1257,16107700288),(1258,1288079525166702606),(1259,12987489730266156245072),(1261,123708346867854),(1262,3186995),(1263,282280554095039643588122443794),(1264,68311208714765065155330182),(1265,11437526296992653131814),(1267,1085495067773821104),(1268,1288059732078305294),(1270,2629947),(1272,1121499673859096746),(1274,139104396050640),(1276,139104396001482),(1277,2398346971950243561486),(1278,1117025214578426056),(1280,37783396492985339442847800),(1281,130307229155533),(1282,106112603701272),(1283,10552672619533146488846),(1284,3121439),(1285,3514721),(1286,2892097),(1287,176478126571600),(1289,157786428899408),(1290,29319845686869334409003022),(1291,309519770017737215012013072406),(1293,3383643),(1294,12987070844371909402653),(1295,2842939),(1296,2580767),(1297,37783211917454912755327005),(1298,29319845686888028321480733),(1299,1134987379708313724),(1300,1441187618846277661),(1302,7342448203917374709791),(1303,3579082729848245289008),(1304,1008893737302753326),(1305,120409610993822),(1307,14765744323),(1308,3383607),(1311,2398324453952576495638),(1312,12618009843414642122777),(1315,3449175),(1316,1292580927314640918),(1317,3247018808625449877526),(1318,3383639),(1319,10588822942266880737311),(1320,7896026205551691227270),(1323,9150593984536427307062),(1325,29319845722928921377816598),(1326,3416445),(1327,9150593972441799458873),(1328,100617059295383),(1330,96768768688287),(1333,1139516821147631770),(1335,309521584070598965404646105105),(1338,129755929600175),(1339,96217939001494),(1340,1085473625686343855),(1341,3416411),(1344,118211460276366),(1345,12765664863547799822362),(1346,9298028305192797995054),(1347,117661167575174),(1348,114362498277535),(1349,5111466836370108868436161806442513),(1350,1966275),(1351,981847947531182163),(1353,138542827675707),(1354,102261427019837),(1356,37782510941179012280967216),(1357,2398328957551734079502),(1358,1080969475833340048),(1359,76472048338016765945921694),(1360,1117025214578163880),(1361,4612208489316584456252),(1362,102265185419291),(1364,1135039062661095571),(1366,8855148803294063091727),(1367,138553499271261),(1368,13557538989),(1369,1135039063399211180),(1372,1441187618644942865),(1373,544759813427198308464242081834),(1374,4612208495362153349176),(1376,118211057139847),(1378,131949046661206),(1379,7651246166),(1380,102816753819802),(1381,596749969571990183645884940344),(1382,1597582),(1383,2535600811265774694448609651712017),(1384,36573585072016539659739153),(1385,9298023807094487400602),(1386,1966108),(1387,2804242887868810346502),(1388,1085495067169652879),(1389,9298275992726473170974),(1390,16643981359),(1391,9150593954294085918775),(1392,37782916774041236120223758),(1393,16710942806),(1394,8053899350),(1395,96768768655495),(1396,8053997654),(1397,7651115062),(1399,18136064199188363872485390),(1400,517286689366230118061172669833153459150879),(1401,91818415824993),(1402,13651153631026661179442),(1403,2398342468350616248334),(1404,9298167939876360110234),(1405,309519770017737200168606097422),(1406,1116976274834137143),(1410,309521584070553912365539541018),(1411,14020088509751603503133),(1412,15167873163),(1413,14698463374),(1417,139104396001450),(1418,1666466560019808306),(1419,96216797241383),(1420,111062486999175),(1422,102816149790862),(1423,34758831188952601950732314),(1424,139104597450972),(1425,7084369466306188484638),(1426,16710811702),(1427,104576326557677776622018591),(1429,72846488431799447537066040),(1430,16912449649),(1432,986406529451647123),(1435,139102986346675),(1436,7158129427602614665262),(1438,11437733493362508881970),(1439,130303873360014),(1440,103915594293390),(1442,119859250946183),(1443,11585073225236054728730),(1444,104579573292723340455665695),(1445,66196141802114400809312278),(1447,8338838155656313430154),(1448,132504641192071),(1449,96768433111086),(1450,87421510402183),(1452,14698438810),(1453,213860112490506),(1454,12987624843758776664144),(1455,132506252443864),(1456,14020088505352482938909),(1458,1693481561116835896),(1460,7416487435123968778406),(1462,91819892490375),(1463,284753715308100463677694885914),(1468,114362766712991),(1469,8855274888140710928435),(1470,1135039062660833455),(1471,117661704470728),(1472,12765583798204147130397),(1474,864795044787683505),(1477,1441187618577784849),(1479,13872496542762007986201),(1480,113643639274792352479641625),(1481,111063963394207),(1482,132506252296390),(1484,9335137993064527020204),(1485,1425511),(1486,14698545350),(1487,9150553421901131235448),(1489,819751350858530950),(1490,12765561280206010277919),(1491,157786428899416),(1495,3394610777814538117142),(1497,139104395796656),(1498,9335115465721481019580),(1500,56220880467810773134442538),(1501,1589839392301080632),(1502,86444690144583331139248159),(1503,1085497268139204777),(1505,3579064714900986707990),(1506,132505110650929),(1508,134702725243050),(1509,1288061931101593622),(1510,12765709902292852490266),(1511,1085468127255675049),(1512,29319845736440269612998687),(1513,3579082731499056414746),(1514,34760233285634986286137366),(1516,139103389311181),(1517,16980394189),(1518,14020088505352818491421),(1519,14697947217),(1520,2066283061724846440470),(1521,7626953570371634206016490371997718),(1522,119311374614730),(1523,11437445235497895346198),(1524,940939013525403965817992208413),(1527,3247018815222519611406),(1528,3247018808627060531226),(1530,3394610782212584628246),(1531,13960298631),(1532,4612095886679368613917),(1533,4612208495364301086808),(1534,13872496536165005320217),(1535,102815478431790),(1536,65289853400927223210492040),(1537,34760011924705550136500246),(1540,87421510402187),(1541,4612172457769041354800),(1543,93469159071790),(1544,3514711),(1546,14020088512500852293692),(1548,173179591688272),(1550,1950127362490695709),(1551,61357597441320861768589334),(1553,7158142941151282643090),(1554,3579082731499056414794),(1555,837738256677969978),(1556,131953677172822),(1557,963884682889936971),(1558,842273197689004205),(1559,12214255663),(1560,1441220608355999797),(1561,12765561280205473407007),(1562,117269494144196338226946082),(1563,37783396492986989851140125),(1564,614085966046746482738434072614),(1566,4611978784841981575194),(1567,122407096840658888262115334),(1569,119853613015067),(1571,4464580488581832212536),(1574,29319808829428677921341469),(1575,132506990280809),(1576,122105197422654854925770786),(1579,102816485294234),(1580,12765709898993713274909),(1582,8855401009271242760281),(1583,34758794281953104282992662),(1586,1135039062661095628),(1587,12618009843415447429145),(1589,13873000948669119651865),(1590,33853944717761840547381292),(1591,63140865388219903148654454255768895554),(1592,4381495706021261461097490666356870),(1593,37782510941179011878084622),(1594,13651113095330674655303),(1595,981902928750305415),(1597,16175087821),(1598,4021727996733640753158),(1600,120410079993883),(1601,10551947467966604615705),(1602,139104395952309),(1604,9150422813657874776121),(1605,3039579),(1608,87421510402193),(1609,1288149352677892110),(1610,1558357077675171922),(1611,9150449851754554531870),(1612,819754099772031030),(1614,132506990485703),(1615,106114751733806),(1616,819708464468508697),(1617,9150666030035837517881),(1618,132506319544525),(1620,4612208489316651565116),(1621,70427898814747242390536340),(1622,36573585126071831024336951),(1623,5718783429814243287057),(1624,1585335794821431325),(1625,614090803299686581126128861214),(1626,11806479223652350386231),(1628,6715407572583236878470),(1630,3579082725447916797974),(1631,1414228693312036906),(1632,16913399932),(1634,1049453075944235176),(1635,1540347076943732806),(1636,76473450412175103421169808),(1637,138550947881021),(1639,1860102650487038022),(1643,124258572787815),(1644,132506990280849),(1646,1139544862318362829),(1647,123160135155913),(1648,1441220604597854264),(1649,1441220604597854256),(1650,139102986395821),(1652,58639839069354975732777094),(1654,7084346957107501006992),(1655,1585335794821455960),(1656,103366643761299),(1657,73753367191880368671907904),(1659,9150449852302700060736),(1661,869296444452053046),(1662,3209985700644520189978),(1663,4612208486566060326968),(1664,96218878623886),(1665,8892339546062943617166),(1667,1288079523287638030),(1673,16443465941),(1674,136355616514221),(1675,65289890366482862352572564),(1677,118211459817607),(1679,132504708784326),(1682,2398346977998698528794),(1684,1859699),(1686,7158124910807975280774),(1687,13087662239),(1689,1085490669525139472),(1691,15168397482),(1695,11409399883),(1696,15385147571205372076092),(1697,287236849089221406437960556558),(1698,11437499272096421175334),(1699,16912449583),(1701,9335169526509195509948),(1703,1085491769037611185),(1707,1008906378531954727),(1708,1008893737973841936),(1709,842268248410013742),(1711,8892294524910680924294),(1712,8043496572600890507354),(1713,128107467563142),(1714,1288108114616737823),(1715,119311374540934),(1716,15168282794),(1717,12617969311018801094687),(1718,819742000445841431),(1720,132506319282349),(1721,3209985700644520189966),(1722,76170628652458287556067532),(1723,8338910209402127761454),(1726,9150296712868308394014),(1727,16711598166),(1728,11807033199947460124720),(1730,7158178974346951868550),(1733,37783396492986988307603485),(1735,96721223748140282277273656),(1737,864790096045736000),(1738,554634920996343352894042071099),(1739,2398324453952576544793),(1740,986399381686542483),(1742,102816753819818),(1743,101716571013289),(1746,132504104607847),(1748,139103388950701),(1750,8264857502583775559738),(1751,1116976276981882908),(1753,1008908577354244154),(1754,139104396050608),(1762,124258371461295),(1763,138553297944777),(1766,8892141388779454971934),(1768,9298140884736309698590),(1769,11678236702),(1770,132506319184045),(1771,11806790008310522642478),(1773,1139547610761617589),(1774,139104060145757),(1775,8338910209402127900830),(1777,14698545294),(1778,139104597450940),(1779,8302021230351088861214),(1781,34760011924705551143452694),(1782,8265105217604838694970),(1783,9150548930945954291766),(1785,1008923974476701785),(1786,1117015867252736089),(1789,128104850071694),(1791,896308694488260742),(1792,134702725243055),(1795,109413622153383),(1796,1859763),(1798,123709756399761),(1800,114852565094406981922816029),(1805,132504104607790),(1810,64684246675850311099629582),(1811,869281595943796752),(1813,102262970826813),(1814,37783396492990288788676637),(1815,132504641331335),(1817,114360954577031),(1818,1139540460647653546),(1819,1135039062660710570),(1820,27506272499037494252396573),(1826,14362460299),(1828,846818694760842776950768074774),(1830,963853891262005337),(1833,1085491769037635761),(1834,981871590588473482),(1836,132505178194072),(1837,1085473625686343726),(1838,1139543212044017839),(1839,1085497267736412303),(1840,7896044216647773003834),(1844,124806650757288),(1847,1117012562744901725),(1849,9150404784419448447030),(1852,123709622501578),(1853,1585333595798208599),(1854,873801694353686703),(1856,1085463728873414798),(1860,37783175050993312446734358),(1861,8154375214670621786270),(1862,8855446076609772716209),(1863,120410886242504),(1866,11437499272096421175318),(1867,123709890805902),(1869,7932964730244871307328),(1871,12765664862997775466522),(1872,136905372278929),(1875,3039519),(1878,96768767647783),(1882,132503030800430),(1883,8338914723997207109800),(1884,9187577554574280925337),(1885,5608057922228349820951),(1886,98967590600806),(1887,1116992771199459367),(1889,132506721845393),(1891,11437373169657520111647),(1893,1445703312832978970),(1895,1139543210836107409),(1896,16980222122),(1897,29319808829440772280672285),(1898,93469830922286),(1900,1288055334031802385),(1903,9335061411529963667552),(1904,123315045737123898500644930),(1905,1012665177679242374300435759121),(1906,596755105625115100309247983672),(1910,36573585121568230725640221),(1912,8154158991853547151374),(1914,14765744275),(1917,100617126535303),(1918,14698545287),(1919,96723215973965195295293487),(1921,7651336278),(1923,132506252435591),(1924,8744720575621217403051),(1926,1080983764852793371),(1928,16174915754),(1930,896316393150300302),(1933,871582634144947686614732644408),(1935,15033172015),(1937,206716307021912),(1938,8043744286519219970071),(1940,1468229559589068806),(1941,119857371897991),(1942,114362498146449),(1944,963853889651286044),(1952,1288061931101593614),(1953,3579078221848289452046),(1957,29319808793389983418523665),(1958,10603585566),(1961,9298140900131283918875),(1962,9150422813660022513722),(1965,9298122867041077305433),(1966,9298275989428407902297),(1967,10551929455767118389273),(1968,1135043453593067613),(1969,1085497264380821656),(1973,15168356491),(1974,124258371461259),(1975,12281905238),(1977,1966127),(1981,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34639e8a2d1739 0x1b4a021c0431035 0x250a404c30301e2 0x288427a481b8c7e) (w 0x1904035482d9796 0x18f631e878c9073 0x29da426c18b1239 0x254a42ac9530206)) (q (w 0x20e448e485b94ee 0x213241cc0090316 0x9b2426c0431386 0x13c149486188de) (w 0x201c02188b3121e 0x62446588ff1132 0x2154426800911d2 0x11bc215404f9072))) (q (q (w 0x99610282648857 0x32b44a1842b043d 0x4cc48788cb0c56 0x2264021800911d2) (w 0x21340c5891d009e 0x13e0c488551072 0x10ae47f8c5d1785 0x22cc315813d104d)) (q (w 0xb345d183a9040a 0x201c46589430626 0x243c0048191043e 0x26402787e50086) (w 0x20e61498688904f 0x1d4450d830f07fe 0x22cc10f89630abe 0x201c48e80990752)))) (q (q (q (w 0xb3448e890f1386 0x13c0218009104e 0x534648482792a6 0x270c4bf832301da) (w 0x13c0c7891d12b2 0x243c41388ff08de 0x1e40d0484d8086 0x10c47f89590382)) (q (w 0x8b44a94855809e 0x216e089885a90d3 0x232a435c3030c79 0x21ae44c886b0322) (w 0x254c53b809907ed 0x216c105886b1166 0x13c3f2800f002e 0x213442a880711fe))) (q (q (w 0x3d443543f7904e 0x9941a0485b85be 0x99638c869f0726 0xffc4a980990d11) (w 0x18ac132874b0a26 0x216c44c80791196 0xfdc09988e91166 0x11bc403884d10aa)) (q (w 0x10c487800911fe 0x996413804f0fca 0x4f436f43f78c8e 0x232c403862b0606) (w 0x338236fc8b30322 0x1fe2426c52b141e 0xd0c4b187091416 0x2645d182050c7e))))) (q (q (q (q (w 0x243c403813d123a 0x362c40d47f992a6 0xa6436f87f890ab 0x10c48780090672) (w 0x994413804f0fca 0x254a027c3f71132 0x22ca132c26501a6 0xb12027c265009e)) (q (w 0x255c36541d183a2 0xea44a9426592d2 0x1b7e3f780bc87ef 0x209e45985f118bd) (w 0x232a2edc58f0bb5 0x22cc32680a70d6e 0x176c0be86270bfe 0x110403a809b0472))) (q (q (w 0x15b4391878108b2 0xffc26783cb07be 0x251429285310a6a 0x2a0c74f87a3097e) (w 0x2425a846f0d92 0x201c4878929001e 0x291c361877914f6 0x5dc4aa870f0d8a)) (q (w 0x13c41580431e1a 0x16c0d2417d815a 0x2d1c183834306ce 0x22cc4138299052a) (w 0x1b0c38288071252 0x37121b3cf0d02ee 0x18fc4a183671a52 0x29ec487851307fe)))) (q (q (q (w 0x10c78681770d86 0x5f447f804f1056 0x60c0cd43678472 0x335c045843906f6) (w 0x241fb8dc51bbe 0x24e416f804f0086 0x328c0cb87e487ef 0x34a41fb88270612)) (q (w 0x10c027882b05be 0xd9c234817d11fe 0x5f447f881b0c96 0xffc2df8a7486cf) (w 0x19bc28f881a87ef 0x2fa428888b307ee 0x243c1b389450a6e 0x297453d8705100e))) (q (q (w 0x10c78681770d86 0x5f447f804f1056 0x57c23c417d92a6 0x10dc31a83a9056e) (w 0x11f407384cd0966 0x5c278856d0e86 0x10c4a980030012 0x23fc10780ed05be)) (q (w 0x13c415817d01fe 0x21545be88b282bf 0x3fc47f890f128a 0x201c4a9815f1a52) (w 0x13c415817d0086 0x57c323889882bf 0x147c320894282fb 0x5f447f846f1446)))))) (q (q (q (q (q (w 0x20ac403890f128a 0x226403c88cb0086 0x5b20bec04f02be 0x18ac514809f813e) (w 0x2ab405e822d06e6 0x1afc3f281950f82 0x77c3a580f30e32 0x201c4158a8303de)) (q (w 0x77e23780791196 0x185c14880751a85 0x7ec34082f904ae 0x4c402281bd03ae) (w 0x1d0c177845101ce 0x34a427c8da90ada 0x243158835017a 0x149403c88cb100e))) (q (q (w 0x3c340af889903be 0x1f040768043121e 0x20ac07987e5032a 0x21a40be8017009e) (w 0x1a3a073c15f1132 0xa54514887300b6 0xdcc272862b0b3e 0x26c0928239045a)) (q (w 0x1d0422087c10336 0xf7c2b686d508b2 0x12fc1ff84cf0796 0x291c3878e9f0f46) (w 0x1b144aa870514f6 0x14d407381770d86 0x11bc0ef85250a62 0x243c494800f0012)))) (q (q (q (w 0x20ac78688070ab2 0x226403c88cb0086 0x30a4056804f02be 0xb34073c15f1132) (w 0x1c3c5c5869081e7 0x17344aa82c106de 0x3fc3fd879317c2 0x87c07988991946)) (q (w 0x243c49488570166 0x13c4158f0d100e 0x65c46580e70086 0x39c56281950f82) (w 0x5f62c982c482bf 0x87c4a181df80e2 0x1a6414988ff1272 0x226464186c5148e))) (q (q (w 0x8b63f2890f00f2 0x22643b583030cb1 0x232c7868953059a 0x226464189550e1e) (w 0x8b43f2890f01e6 0x10c415880702be 0x3ce02780e7002e 0x87c18f8ed3100d)) (q (w 0x10c48780f3123a 0x20ac47f82cd1132 0xf9439c415f809e 0x195c2af8cef0586) (w 0x25544b987510ca6 0x5dc4d38be10d8a 0x57e149815e845b 0x1a4a002c0ad0009))))) (q (q (q (q (w 0x2b434a4295815a 0xb06056871a856f 0x1c8a177c0ad076d 0x2b44244367815a) (w 0xdce056872686df 0x1a2a1dbc0ad0d0d 0x2b461f43f7815a 0x960568024886f)) (q (w 0x1ba157c0ad055d 0x2b43cd406f815a 0x11f60568c6c88b3 0x1122259c0ad1dc1) (w 0x2b414b4449815a 0x74e05681d2852f 0x31ba272c0ad0d19 0x2b406044f1815a))) (q (q (w 0x125e05684968183 0x372271c0ad09c5 0x2b424f40dd815a 0x13e605685c0893f) (w 0x1062051c0ad0145 0x24439a40ad815a 0x2ae0b780aa8833 0x1c5227bc63f09ed)) (q (w 0x5bc117451f8c82 0x14c6334856e845f 0x6ea0d5c1ab03e1 0xbdc4a941bb896a) (w 0x12d4312860e8a6b 0x15be166840b001e 0x15bc2e0c64702e5 0x15bc32381588adf)))) (q (q (q (w 0x1945d14159859a 0xfb4048800702b2 0x246048840b0026 0x56607f8a49137d) (w 0x97664b825d105d 0x11721f6c34d08b9 0x1176205847b1a52 0x3c30783ed0a45)) (q (w 0x284a007c40b08ba 0x34606886cb0886 0x19420580b71c89 0x3e007805f80be) (w 0x6c40078ef50e9d 0xdba032c4c3001e 0x186c14d836f876e 0x141c10c429b85d2))) (q (q (w 0x2f8a10cc44d0b8e 0x347c5bf43ed860a 0x21604288668817 0x95c15d81f90021) (w 0x7e47068a9c83f3 0x1e400489bb1a02 0xaee0ee809704ae 0x9ec5dc85d50515)) (q (w 0x96410281950772 0x7e454e818f04b6 0x95c03c80091a02 0x191c0b982f90522) (w 0xaec0ee80971376 0x9ec001887a84f7 0x34040fc81bd05f2 0x77404b89bb0012))))))) (q (q (q (q (q (q (w 0xa2e00182d484f7 0x273c66583791a49 0x9ec323828b03b6 0x1e454e818f0576) (w 0x95c12d8259040a 0x26ec0038d0103f2 0x9ee00481dd012e 0x8cc5a885af13f9)) (q (w 0x9ec320825908ae 0x2e4213dc1dd012e 0x322445b80c50f22 0x205c3e988b90c82) (w 0x244a062c17303ba 0x2e44406428b8032 0x6600c87dc8577 0x25945e5828b0576))) (q (q (w 0x20c215dc17301da 0xaec3e5882f1722 0x25544b9864102e6 0x3141ca870f0e26) (w 0x474087825704b6 0x26ec13d80ed022e 0x6215dc1dd012e 0x1c3c4aa828b0626)) (q (w 0x8141b08ce30b3e 0xc4c4a5401981da 0x19046be80190fd6 0x43c12c80c50576) (w 0x9ec0768117023a 0x25c4dd825704b6 0x2400381db03ba 0x1a0a00cc27b023a)))) (q (q (q (w 0x115c2d78a9d170a 0xc21f844113b6 0x95c12c80790032 0x25c4dd827b006a) (w 0xe4a00cc2cd03ba 0x14c0d2404b8096 0x43e1c5862a818b 0x1a744df863f02e5)) (q (w 0x22cc0878b470e12 0xe2c16f8ca30be2 0x2d1c4cb870f0722 0x43e08785f11166) (w 0x4761b482270ce9 0xf9c00e8529092d 0x4bc096855f0ac6 0x14437d86b31416))) (q (q (w 0x3c426c82e917c2 0x740a280ac80a3 0x5dc4f4855f0ac6 0x1acc34e8a0b025e) (w 0x17f45e9401d81e2 0xbbc15081450a52 0x1aa435589dd076e 0x7c05c84a301c6)) (q (w 0xb0c097812d07d6 0xf9414d80c0803f 0x158c0a280230a52 0x1d740bb89e90abe) (w 0x7c35786b512aa 0x1c2c32b82eb0586 0x14400e878f0df6 0x19200ec4e101e2))))) (q (q (q (q (w 0x19ba00fcefd0812 0x287c54140518c32 0x3bc451b40ad8682 0x110c63988d90a46) (w 0x214422080750d82 0x289c1098b95107a 0xeb41d886611006 0x6b46978725075e)) (q (w 0x1e6439a40338066 0x24607988e70122 0x180205ccb7b1131 0x2c5c1a140c18b0e) (w 0xd6469240e393c6 0x77614c887e81e7 0x84e5a389ed12d1 0x1c244f18ead0685))) (q (q (w 0xacc6a242598df6 0x137c1b7427b840a 0x1584208805508da 0x5e46198b810abe) (w 0x14b434e87491416 0xbec0e482e68517 0xd6410283a104a6 0x1bec3848b470686)) (q (w 0x16643e942538532 0x22e214dc8b71eaa 0xace292852b190a 0xaee46081471141) (w 0xb0e2878c8b15e9 0x2f2173c3750179 0xa0405e42ef8116 0xeb623e8b6086eb)))) (q (q (q (w 0x18ba1d8c5c30681 0x110c2ad843f0796 0x12f41ee856287cb 0x117629d84b301ba) (w 0x28e4365802305d9 0x2642011c0ff12aa 0x110c0e48bc30b12 0x125e1e5807088f7)) (q (w 0xe82251c00316bd 0x268448343298652 0x130e3ff88c1122a 0x13664e48ea71399) (w 0x13860ac858f0e5d 0x3262031c0631185 0x141e2c684010702 0x3c8a291cbbb19dd))) (q (q (w 0x51c362822d12e6 0xf9c39c455b92ca 0x33bc7918b8f0592 0x1e1c096812f0abe) (w 0x1cfc52686b50ea2 0x4b607a8a411786 0x2f2164cd8f0179 0x196440b41f183e2)) (q (w 0x9463a881087cf 0x2934295846f0c32 0x15be67787510eee 0x1a6452383ed0975) (w 0x1adc05e43ed92e6 0x22a474488b88b0f 0x176e13a85e28b1b 0x178a2f8c58d1155)))))) (q (q (q (q (q (w 0x2f2139c07904e6 0x371405e45e389ce 0x17fe4bc89068bfb 0x1ada0f4c38d03d1) (w 0x16f21c6c7ef12ae 0x3400b83af0066 0x2a8c1b0883e801b 0x5e26a86190ade)) (q (w 0x186e26a89b5063d 0x30b2312c0ff0959 0x84c3f9427584ea 0xf9a313c361186e) (w 0x7ba1f3c81d196a 0x1e4a317c0ab1b66 0x223c3ff8913060a 0x221428c88b68c6b))) (q (q (w 0x176e2ed89ce8a33 0x8b607f83050459 0x30a06ac0d51391 0xbac2b183dd004e) (w 0x28e450584bd1ad6 0x1c5c336853b0286 0x32d465685cd0e1e 0x13ca061c30506c2)) (q (w 0x1bd473d464d873e 0xe4413785fa8cb3 0x1354061426f8726 0xecc009800c8187) (w 0x17ee52786ca801b 0x22744a58361168d 0xd841094661919e 0x1a066c587f68cdb)))) (q (q (q (w 0x3fc343c29302e5 0x21cc1ae87568d17 0x14761db82950a3a 0x227c14c830519f9) (w 0x189e23781470c4e 0x189c44384d911a1 0x1a2c18e44d982e6 0x2ac1dc85cc8c4f)) (q (w 0x248c116889e8d1b 0x8b64a58935023e 0x1a32347c0ff0639 0x252c44f830501fe) (w 0x338c4ba864e8d1b 0x17dc2f9825b0b2a 0x2f1432746918c32 0x1e7438c897319c6))) (q (q (w 0x1a442df86710f42 0x264a348c61906c2 0x25c20c469380ea 0xa5614a86e28833) (w 0x7a15bc2b70965 0xfb2259c6f70246 0x15141d343ed81fe 0x74a1d3c00f0812)) (q (w 0x9040bc817b01fa 0xf9428a41d3986a 0x35cc3aa80751cf6 0x227c14c80ff07da) (w 0x74a1f2c4d51402 0x28bc3ae86231372 0xd8426a8e7b1952 0xfb63ba80bc83a7))))) (q (q (q (q (w 0x309216ac2d505f1 0xc84008846f0566 0x191c04b80eb02e6 0xffc2dd8dd5002a) (w 0x34a44fc84091152 0x1442159c8ab116e 0x151645480ab0c6e 0x22143fe870f1436)) (q (w 0x10241ff88b70566 0x103a34acd2913f2 0x1dd4148825b0496 0x1a7c03a80ed0686) (w 0x1d2c13c83c10e32 0x8140a38b2708de 0x149405585ce8497 0x446a58c8506b2))) (q (q (w 0x5404b80eb16a2 0x92c48989070c86 0x3754589864702e6 0xffc2e289ad0b76) (w 0x3ae69489f90812 0x92e296835f0ee1 0x814448888f0fe6 0x27e420483ff1626)) (q (w 0x202a13cc0eb1a52 0x19f4125c9130496 0xd0c4cb870f0ffa 0x10cc4fe440f8156) (w 0x11a424e84cd077e 0x30cc28980ed0a4a 0x1c2434e874902ee 0x51c5b7834302e6)))) (q (q (q (w 0x10a41ff8b13040a 0x27e463d85c5135a 0x103a219c2991a52 0x1a5407582790532) (w 0x27e410283ff0812 0xeaa075cd291626 0x96c12c42799066 0x9664ea83330d3a)) (q (w 0x278c1a181cd0189 0x273a0e6ca39132e 0x2cdc16a43ab81d6 0x2f4c076852503f2) (w 0x5cc26a846f095a 0x1db43238009012e 0x9620fcc147002a 0xa6412cc147060a))) (q (q (w 0x8f413d825485ab 0x734387839504b6 0x24a449c82d500ea 0xd741ad89530472) (w 0x26f40a383050426 0x265c071427b8532 0x14a41b940e39472 0xe542f482690ac2)) (q (w 0x1d4071870f0ea2 0x214c26e84df04b2 0x9ec2ea831b124a 0xa64182821306b6) (w 0x254c6d481f910de 0x25f469489bd028e 0x9a607583ab136e 0xf2c0b9831f198d)))))))) (q (q (q (q (q (q (q (w 0x220c5858ac1098e 0x3c02184190e6a 0x4cc39e427b8812 0x3bec4418e8c85ab) (w 0x2f6400a8efd012e 0x1a7c38643739a52 0x9ec4418de30e7e 0x48a1d5c0430832)) (q (w 0x200c032848507a6 0xbd44ad81730f86 0xc141d585d50636 0x28cc1b9886f0532) (w 0x2f644db89cf12a6 0x25f4204800f1a52 0x3ae075816f04d2 0x1702091c9bf02e5))) (q (q (w 0x96c12a8205015a 0xab2134c36119c6 0x265c50d8a5d15e2 0xdce1b0870f0e22) (w 0x1541f184110931 0x30cc677856105b6 0x265c3a48a0b0f2e 0xdcc13486610e12)) (q (w 0x25ec0a38afb00ea 0x22dc4a583611226 0xbe434f8cbe80ab 0x1a2433a82510f42) (w 0x19406686470a4a 0xbec12d8efb0066 0x3c1b08ce119c6 0x19d2128c2050812)))) (q (q (q (w 0x265c52e83411902 0x48a134c70f0e22 0x19429087c30266 0x1a743cb86750a4a) (w 0x22740f48709132e 0x9a46708ce304a2 0x16cc2de85bf040a 0xd8405e80550812)) (q (w 0x24f445b894b0bb2 0x15ba02acd291262 0x48e41d81730642 0x1d544b98c4f0ca1) (w 0x19bc27885bf0ac2 0x260426f84dd0bba 0x111413841e98a56 0x1584328859b08b2))) (q (q (w 0x1e7c3ce8a0b12e6 0x17642ee825b03d2 0x7a6295898109ba 0x297450584f10ac1) (w 0x7a41ca87110e2e 0xdb41b884dd09be 0x191c1cd8cff1302 0x22b42ee852b0246)) (q (w 0x7a645886191076 0x5477e85ef1df5 0x309c31d87f484e3 0x10242d98271110a) (w 0x176405e81e91152 0x15469488b91162 0x3134406432181d6 0x191c77d811f04b6))))) (q (q (q (q (w 0x278a1d5c915002a 0x1c1c34c8259047a 0xa642de82050c22 0x18440f380c4847b) (w 0x154434f89d513c6 0xd741ad82991372 0xffc11e40c58426 0x2f4062874b1866)) (q (w 0xe540e6870e83cf 0x32e20e6c3050666 0x9ac3e3808b0912 0x137c1b381b503ca) (w 0x14a429384590cae 0x96c06281e70f22 0x84c1ad835d039a 0x136444f8299060a))) (q (q (w 0x218c2ec80bd0756 0x245449f8f53126a 0xc8407580551a52 0x5c71687fe818b) (w 0x6d6323817309aa 0x86c61883110349 0xdcc67f889300a6 0x2bec47d866d0b62)) (q (w 0xd8430c81470a56 0x1c3c2c581c4839b 0x223c1828cb50e76 0x7161b08619121a) (w 0x7140e6c2450399 0x3ac02a80c5036a 0x4cc10940c58642 0xcc24286210772)))) (q (q (q (w 0xc141f281730f86 0x4cc57c41b5801e 0x19c43d0869f0682 0x6d444f8e7306c2) (w 0x16f42df8271040a 0x32943c284090b66 0x34a402a8321018a 0x96c5de405581d6)) (q (w 0x1e8410281f71372 0xd8430c8c150b62 0x2d242de40c5817a 0x6d638782051436) (w 0x3120e2cce3187a 0x176448385ff155e 0x22ac49089231236 0x79e07585dd00aa))) (q (q (w 0x9a4670825114bd 0x16cc2de85bf040a 0xd8405e81e70812 0x22ac48d89230bb2) (w 0x1560758d2900aa 0x26f20f3caa31379 0x13540b98647039a 0x26dc30c836103ce)) (q (w 0xe8c0078802839b 0x33040e681e79552 0x1540758d29139e 0x128a02ac05512fa) (w 0x23bc30380eb8852 0x7364db894b00aa 0x8f630389ad01d5 0x3a52122c0550b8a)))))) (q (q (q (q (q (w 0xfbc0984251841e 0x3b40dc80e504b3 0x2194202840d1bfe 0x2f3c119843f1796) (w 0x1c3c102807512aa 0x115c1c98d2515ee 0x23cc0ca8019026a 0x69407684c481cb)) (q (w 0x5b406d806d0262 0x692036c13502d6 0x265c503834100ee 0x149403686b912aa) (w 0x14242e383ef16be 0x96c13387210bee 0x1fac0ca87c701ca 0xbec18683130622))) (q (q (w 0x115c479893502de 0x6445c880d026a 0x494080406d817a 0x24540cd86ad164e) (w 0x378c1fb8e8107fe 0xa7410280530466 0x13d41a080750042 0x25544cb8a1b140e)) (q (w 0x1b41c885cd0e1e 0x203409a8213113e 0x115c05e8d150772 0x22e449f88630bb2) (w 0x1540e6816f048a 0x5cc323886e8043 0x273c0a382a303ba 0x18ac2ea880480db)))) (q (q (q (w 0x3964e780db86be 0x10941c981b51a49 0x39c2ea87e3032a 0x64323880302e6) (w 0x1b4072821310de 0x1edc1d389bd028e 0x273c4a98d2902de 0x73402a80211982)) (q (w 0x25547af8f6e8043 0x11c045805c80db 0x96c39085f70336 0x202c036870f19c6) (w 0x643f4845702de 0x2f43f48809113a 0x1d46f18912808f 0x265c4aa8f4117d2))) (q (q (w 0x1c4452e870f1436 0x22dc023802080db 0x11e49e85d900aa 0x26e435f809f1e81) (w 0x2d7c29286750f42 0x17dc2df85c707de 0x4d40368a2904b6 0x11c0ca880b0f8a)) (q (w 0x23bc45b836108ae 0x3312023c0550042 0x15fc4f3875916d2 0x2e742de824d0a82) (w 0x115c2048de3003e 0x27e23785c080db 0xe6c03688a91446 0x1fd430c8d2905f6))))) (q (q (q (q (w 0x16fc55e40e5914a 0x2f41dc80e512ee 0x19a445885d908ae 0x84023861900aa) (w 0x51c29280c481cb 0x1b426787dd16be 0x176405e84570d22 0xbec18987d90fc6)) (q (w 0x66a062c5dd1a52 0x133c292856d08ca 0x5bc0628a0119fe 0x1a42062c3610c32) (w 0x149422b81018d9e 0x338c3888a5d0ce6 0x16a2092c3610c32 0x371c07684b11956))) (q (q (w 0x1e120b5c7950aaa 0x26e4360816b00da 0x16fc2e386710f42 0x17dc08085f9099e) (w 0x18643348d290d22 0x115c12d82fb06c2 0x8407280c5024a 0x2802062c04700aa)) (q (w 0x3941b080c51dca 0x8402a80470c32 0x51c0e285c0808f 0x3140ca8424818b) (w 0x2aa42ea89bd0fc6 0x642d1880301ce 0x34a4182831310de 0x3164a989b70cd2)))) (q (q (q (w 0x1d340a381350a7d 0xfa423e82c1044e 0x265c4b986510bbe 0x1c3c3898577083e) (w 0x338467f8abd0936 0x273c1b080c51402 0x8402389b70c32 0x230a010c0550ab2)) (q (w 0x10cc44381f90946 0x345420484291182 0x34a44fc8bdb0b76 0x234446788a1117a) (w 0x11e01089d30042 0x1fda02ac53908b1 0x84062c8a1026a 0x3ec0298c7c81cb))) (q (q (w 0x5e41a18bcd0cde 0x1a7c3a4879702ee 0x1dfc3be87771372 0xc1c0d240538a56) (w 0x2f34328812580b6 0x1c1453d89730686 0x2e8a0b5c6c30d8a 0x1a7c1eb8343040a)) (q (w 0x19bc26787a1099a 0x13c20dac52b17f6 0x7162b0855f07c6 0x35141a181251799) (w 0x1d442a8869f1436 0x2c141b483650eba 0x11f2092c52b0532 0x157c20d81cd87c6))))))) (q (q (q (q (q (q (w 0x1d40da81250ac2 0x5ac0bb817901da 0x14c30085910b06 0xda4234847308da) (w 0xa6458282c306ca 0x5c0b98647110e 0x2284462883f0a56 0x176405e85d50c32)) (q (w 0x1e5c33740179192 0x2aec1a18525132e 0x16fc13888870532 0x10242de85b3040a) (w 0x34a407280171182 0x233c02386191142 0x23242ec80bd13a6 0x30dc3fb40178042))) (q (q (w 0x233c02388a1013e 0x1a0444340538042 0x11c46788a100a6 0x8142d840538042) (w 0x16f429283b9013f 0x14c4608409003e 0x5c4618457018a 0x11c334861913a6)) (q (w 0x34a401088a1119e 0x861dd82b0802f 0x11e2a98bb30971 0x1c3c4aa856702ed) (w 0x1f2029c8850ffa 0x27f2062c4551502 0x5428a8b510886 0x4961f889fc81cb)))) (q (q (q (w 0x27d20b5c0770a39 0x7a092c5c5024a 0x39ec28a85250886 0x77677d80bc836b) (w 0x11a0fccc510725 0x2ac20486f70c3e 0x171416680530266 0x273c45b88a5002e)) (q (w 0x11e45885d9017a 0x1cf422380971079 0x4cc055800f0c42 0x22c42ec80bd114a) (w 0x1c3c05f86d080a7 0x20ec1dc87f50722 0xe6c02985d51172 0x5c02388b1059a))) (q (q (w 0x26fc4c681b4844f 0x5ca122c29302e6 0xa4c03a83b904ca 0x102412288ab0466) (w 0x221402982271152 0x22dc4e78047059a 0x13e44e44047802e 0x2484149834702e6)) (q (w 0x51c44e885f1262 0x11fc26440539226 0x32741f942278006 0x14c20484b30906) (w 0x864214880b044e 0x252c4db85c5059a 0x377473d405391de 0x255411d875106b2))))) (q (q (q (q (w 0x28a405085608477 0x13e438887531a0e 0x2861af852d009a 0x1fca122c0170525) (w 0x224c41b87af0142 0x9361408cd88143 0xc1452f80a1111d 0x2862e2824d0472)) (q (w 0x1c6441b816b0f5d 0x15e407f80f901fa 0x26144d389930eba 0x135459584430a2a) (w 0x224476587fc82d7 0x2ac12680a102d6 0x5c02382cd0b8a 0x8ea050c24502e6))) (q (q (w 0x246c56389c9028e 0x17642e28897121a 0x11c16680a1017a 0xfec2a740a1802e) (w 0x11fc11383c70916 0x2840b5c5c5135a 0x36c2e640a1802e 0xc14149817301fe)) (q (w 0x2844de886f028e 0x5c0238053059a 0xb3434686868143 0x102a050c0170142) (w 0x171425986f7193a 0x28cc113c4090526 0x8ee0b780170142 0x9ec17a82cd10dd)))) (q (q (q (w 0x25f40da8751149a 0x254c1498173074e 0x14c0b78a330476 0x8ee00b80a1008e) (w 0xc144b4833b137d 0x26e42a882cd113e 0x99e0da875d0e32 0x1d41dc8265113d)) (q (w 0x99c4918233059a 0x10244a2829302e6 0x28411d893f0baa 0x14e023801700a6) (w 0x86c20887690ce9 0x297418082fd03ee 0xc742cf8cbd175e 0x22744e480ff0d86))) (q (q (w 0x51c1228173059a 0x244c49085d10bb2 0x19a400b885f127a 0x1774023805306c2) (w 0x2f4420a82248143 0x20dc29588790cb2 0xc44182830d111e 0x30a0fbc4d506c2)) (q (w 0x212c484888f1e4a 0x30e26a81f70a46 0x241c4488a5f0d1d 0x5c05082cd0186) (w 0x5cc2ee804700a6 0x359411940a1848a 0x83402683ff0d86 0x6544058e6f0f8a)))))) (q (q (q (q (q (w 0x22740a386a30fd2 0x5bc37e83611226 0xffc5bf40c388ae 0x1fcc6e3820d03ef) (w 0x268c179830516be 0x1eba112c4570cd2 0x3fc0ca87f30bca 0x338418e87110c06)) (q (w 0x18d40b786fd044a 0x864061829302e6 0x11c0298017059a 0xc1431340a18142) (w 0x26f44db82cd10de 0x14c02380170142 0x111c04b875a8143 0x3c47786210e7a))) (q (q (w 0x19d434b845c8187 0x16e467185bf0436 0x2974523870f0ea2 0x255418082fd040a) (w 0x173426286c30d8a 0xa4c0b980ff137e 0x30c09982cd113a 0x24842ec8409017a)) (q (w 0xd84498885f127a 0x5dc0998b4a844b 0x140a183408477 0xa7c4ef86f10436) (w 0x1bcc11d80f901fa 0x1c644dc869f19c6 0x20dc52b81b50eba 0xc141868a5f1126)))) (q (q (q (w 0x1620483610622 0x1b2c10dc133108d 0x6d446e8891137e 0x1c3c38b89551416) (w 0xa4c0b9800519c2 0x2841128239059a 0x1600b804700a6 0x114c3df8caf0951)) (q (w 0x74c563426788b6 0x246c133801f0a4a 0x1764204892510a6 0x8941b08005017a) (w 0x5c02380530142 0x1c8435385f2800b 0x7c1498d630a4a 0x102422b8f07172a))) (q (q (w 0x5c0508053008e 0x86c4df4005800a 0x2554149817304ca 0xb344378cb50e1e) (w 0x2840028a8d136e 0x5c023805306c2 0x39ec39c864e800b 0x1d4417f83dd0b12)) (q (w 0x156c5f889a712e6 0x135407f86c512aa 0x221c12281731392 0x22844628017059a) (w 0xaec46088c9119e 0x5ac4614047800a 0x1400b88d1008e 0xa4c06a8172808f))))) (q (q (q (q (w 0x228429582cd110e 0x15545af40539182 0x115c5bf8be5077e 0x2fc40be87d48143) (w 0x14945af84cf07de 0x1a6405083ff0a22 0x272436186c514f6 0xa4c1668173110e)) (q (w 0x19a402988c30432 0x233c45088bd008e 0x1415d88c11192 0x11e00289d3002e) (w 0x22f4204878b1071 0x1400b816f0082 0x34fc33a4005808e 0x1d4c2b040178a22))) (q (q (w 0x2e6411584008083 0x2012023c1051626 0x263411d40538a7a 0x2fbc3e6855e8143) (w 0x6d426a80a0820b 0x2abc5d340a18812 0x227a0bec5590f2a 0x74e448888f142e)) (q (w 0x110210dc53704d9 0x5bc55242259e2a 0x10c20c873c8457 0x8ac2ea8a8d137a) (w 0x192021c133028e 0x11d43e18ab30a8e 0x26fc03a81731bc6 0xd0c384869d02f2)))) (q (q (q (w 0xa642d985bd040a 0x282115c4091a52 0x26dc149817301fe 0x2a34139822b043e) (w 0x1d42115c07910de 0x16f42b083ff0c1a 0xd0c13e8205133a 0x14b4145870904a6)) (q (w 0x25f407b80fb100a 0x214c49282991a52 0x21bc31f89b70baa 0x436c424580f2) (w 0xbb410e81a50d9a 0x1c1434c8b470686 0x1b0c362830705fe 0x214c122817717c2))) (q (q (w 0xa6411c85d5124a 0x18fc4db807910de 0x16f424388068003 0x1c1453d8343040a) (w 0xf5c5d141a58532 0x110c1a1843f040a 0x270c14585610e12 0x1d4c0bc8075100e)) (q (w 0x3dc07d81a50d86 0x215c14c8d29137a 0x21bc31f89b71252 0x694361421d80f2) (w 0x25f4000821d02ee 0x1e44378d29137a 0x104c422871c8003 0xf045fa87050ae6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c26884d30e5e 0x3fc4df862508de 0x8e414c800102e6 0x8ac4de807910de) (w 0x2672000c04312fa 0x22c4b982af0b12 0x14a4293852b07ba 0x2fc44d3819f0d8a)) (q (w 0x186c07f89bf01aa 0x87c4db829302e6 0x21bc11589bd0002 0x254c03c804312fa) (w 0x286c37584408003 0x157452d87510796 0x1e2c54340438a56 0x67e56688831616))) (q (q (w 0x22e22d808b0421 0x2d6420482790241 0x129c27e41a5994a 0x1024310844f0a42) (w 0x32945ac821d834a 0x4cc000827f00f2 0x30a115c0ab1a52 0xa4c0b980ab0142)) (q (w 0x4cc115868b043e 0x58402481e28187 0x1d412b80790f86 0x17141d2422b84fe) (w 0x110c2b0863f155e 0x351417d822b0422 0x7241a187070d32 0x1d412a8257040a)))) (q (q (q (w 0x1a74505817302f2 0xa64146825301fe 0x30c000827f00f2 0x9162d788768457) (w 0x47440584450759 0x252c26884d30ac2 0x19411381050a4a 0x2c6447787c500ea)) (q (w 0x22c20480a1033e 0x9fc2ee816f00f2 0x4161498173043e 0x17dc2fc82450815) (w 0x202a122c4430796 0x47c32187c50bca 0x5bc31c817d1cf6 0x2974082808b0472))) (q (q (w 0x1d4407f86c30e0a 0xa4c0b989bf12aa 0x9fc061822b043e 0x1312082c0790002) (w 0x36d41ac8877040a 0x3fc082811f8176 0x30c115829302e6 0x30e000827f00f2)) (q (w 0x4ea082c1330349 0x16c209dc0c300f2 0x227c2928e7306d6 0x27e403282050fe6) (w 0x1e420487c31a6e 0x12d4592417d8c7e 0xaac32489808457 0xdac04f871484cb))))) (q (q (q (q (w 0x1f4467d87f30092 0x14ac73982651942 0x8ac44e827f113e 0x397c6fd426580f2) (w 0x1e42e285071b6a 0x5f4447826504fe 0x4ec06182730002 0x2b9a0bec0791a52)) (q (w 0xb5c09883f90052 0x29e413f8049070e 0x113a0c9ccfb0326 0x180a132c0790732) (w 0x5bc03c80ed0326 0x29e41ac84c48327 0x113c69b8685040a 0x5cc132819303a6))) (q (q (w 0x9fc694803102fa 0x1e406182730002 0xc40c9417d8276 0x1a4c0df419380f2) (w 0x36d423b83810886 0x180c67d8a790326 0x9cc13f816f00f2 0x292c12289a68327)) (q (w 0xa4c5758a570326 0x30c09d817d043e 0x30e000807904fe 0x2f42ec87851315) (w 0x5bc2ec87e68277 0x2f469480470532 0x3420bec0010186 0x1d429084690a4a)))) (q (q (q (w 0x34639e84090c42 0x24f20c9c17d0525 0x352122c0a1043e 0x243410f893d1366) (w 0x17640c98173048a 0x30c05e817d0d16 0x1e406180bd185e 0x237413f821c8187)) (q (w 0x4ec6948ca500f2 0x30c69481330bfe 0x3840b340d58002 0x184c17f806f06b2) (w 0x35143548921060e 0x124c34c82970c7e 0x1eec279870700ee 0x72404582110686))) (q (q (w 0x95412b8801040a 0x3c40bc817300ea 0x1a7407f80f701f6 0x9fc129828d0d7a) (w 0xa64427891711ba 0x406180791122 0x30c48d8b9b01aa 0x30c09a880080df)) (q (w 0xdac2e184c481ab 0x248c03285251002 0x177420482271632 0x248a032c23911ba) (w 0x241c40085e5023e 0x1b0c35d8a5d00ca 0x5cc3dd80ff137e 0x8e413f82930116)))))) (q (q (q (q (q (w 0x30c03c889102de 0x2e6c037800101aa 0x273c000c0c31236 0x1be000856680cb) (w 0x22dc0b980a10a31 0x5bc037821f0526 0x1be00088ab00f2 0x30e0bc81051925)) (q (w 0x16fc06ac619160d 0x27e42d988b71172 0x712070c4090c7e 0x27e427188b90c32) (w 0xffc20883e3092a 0x15147a1850f0abe 0x38445480ab0c6e 0x255453d8a5d0ea2))) (q (q (w 0x22ac45680c30d86 0x5cc2ee806f1a52 0x221407887f501fe 0x30e000806500f2) (w 0x31c0f1832d0261 0x1e40d287c302b6 0x35445c40e182de 0xffc56b89f9082a)) (q (w 0x1d4c50d8a5d0a22 0x22a431b85610ea2 0x18fc45b8af301c2 0x110c279821509d6) (w 0x1dc108825504ae 0x1fd4061807502e2 0x3c407b81730fa6 0x229407680ff01f6)))) (q (q (q (w 0x34a445588851076 0x9fc04587b100de 0x19445885d9017a 0x22da061c00100f2) (w 0xd6430c8a790d0a 0x309c06ac6750cde 0x16cc4fc85bf1172 0x1512070c27f0812)) (q (w 0x34a400089f907fe 0x352082c06500de 0x158422185f70b7e 0x22a408288b90a56) (w 0x29ec52e875101c2 0x34a445586c312aa 0x176c032827f00de 0x445885d9017a))) (q (q (w 0x1cf43ca406580f2 0x5dc0bd813300ea 0x445280c300ca 0x2214032c6650003) (w 0x280c632406f80f2 0x30e20485b3074e 0x30c24884c1089d 0x5bc03c84091466)) (q (w 0x21ba061cd290002 0x2032c07900ca 0x21fc4db40d5832e 0x403980ab0c7e) (w 0x273c06180d50532 0x126c1ef871c80e7 0xd0c30a841300b6 0x1de41e08bf502b2))))) (q (q (q (q (w 0x1b0c312846f0e0a 0x5cc0558177137a 0x30c4e7829900e6 0x16e03c886f00ca) (w 0x2bbc2ea8e2b127d 0x18844d581330122 0x180c1a68075040a 0x65c632819f0b72)) (q (w 0x10241d3844b0ba6 0x9cc4e7816f00f2 0x196000805b0526 0x40b7807907a9) (w 0x17540ef87e480e7 0x68c36d872a8123 0x9c1f581ed03aa 0xc24038812f0cae))) (q (q (w 0x2443f18e4d058a 0x25cc3588699148e 0x26f44db89c90d8a 0x1cc06a886f02e6) (w 0x8e4149821f00ca 0x254c02d89cf00f2 0x16e2d5830a804f 0xfc404d827f0e41)) (q (w 0x2e7400f857f0332 0x115c0078f071bc6 0x40b78a3300cb 0x14445b4073804e) (w 0x371c203863f0b7e 0x1b0c52e80031172 0x115c23085250f2a 0x146037800104ee)))) (q (q (q (w 0x149452382f116bd 0xa8c0f786c5116e 0x5cc23780ab02ee 0x31ec0cb87d300a2) (w 0x34a4013800100f2 0x14603988a900de 0x1c84739809f10ed 0x227c13f822b06d6)) (q (w 0x14942ec8003017a 0x2ac23088970fe6 0x1cc0b78603041e 0x9dc0cb805100f2) (w 0x396a04fc001004e 0xbb41ac82fb0486 0xa645a382510686 0x1fcc5f4889e8187))) (q (q (w 0x9dc03c84610006 0x2d7c2928a8281ab 0x223c06a803102e6 0x29ec52e86990186) (w 0x5dc36186c50e0a 0x1e40008197013e 0x9c03980510156 0x1460138d2918f6)) (q (w 0x1c8445b812918d5 0x2f413f8293043e 0x1e5436289730bb2 0x22c4442806f0fa6) (w 0x2e52037c00100f2 0x21dc04b85af1ac6 0x9fc39082111ec6 0x422b816f00f2))))))) (q (q (q (q (q (q (w 0x39e460f8d46812f 0x27e13b8b5f0852 0xc6e381f7175d 0x2434402809f0a4a) (w 0xa4c04b80bd0bb2 0x8640cb806f041e 0x1cc000845700a2 0x144149406f804e)) (q (w 0x14404b8b9a80a3 0x1e40cb806f112e 0x3b3a000c0270002 0x171436e402788b6) (w 0x261a028c6f70966 0x110c020406f8002 0x108411481cc8083 0x5b42af856116c2))) (q (q (w 0x11b435e8a0b0f2e 0x1dcc1368709132e 0x22c44028e2b1886 0x5a039c90d0a56) (w 0x38ac6218341040a 0x71204bc90d1162 0x1e4034409f89ba 0x1e1404c81608187)) (q (w 0x119a06acd29089e 0x41604c8b791106 0x18fc3af83c30f0a 0x10b45bc411f8812) (w 0x10243c285b318ca 0x41620481048253 0x35603c811f01a9 0x63406a8d290251)))) (q (q (q (w 0x26640b440d580de 0x2e8c4ad8c43040a 0x4be04c807918ee 0x244c3ee8309067d) (w 0x319c5c087c88263 0x293450d813108de 0x5a43ae87510aa2 0xa6409781731bea)) (q (w 0x175c2ea80bd139e 0x1fe2097c18d0312 0x258c0e0817318ee 0x1e409788b30172) (w 0x267426540b98312 0x3174191412f8fc6 0x5cc237812f0baa 0x62405c863f137a))) (q (q (w 0x21843ee40b9831a 0x18e479884d71eb6 0x1bc06a80b8825f 0x2de405e40b992fa) (w 0x4c61e8860481ab 0x201440585b71305 0x2c2a09ac7a70f92 0x29045a583cb0302)) (q (w 0x26f209dc40901ea 0xf2c09d8441090e 0x1d445e18a4d1436 0x26743f18b5d01ea) (w 0x2646fa85d5026a 0x1544162413592a6 0x158c215875d0b26 0x58c0c2415b8fca))))) (q (q (q (q (w 0x56c2218e331bc6 0x13c49c820b0e6a 0x5cc6fa8099026a 0x14d44a989b7139e) (w 0x6240c68293043e 0x2e40008079130e 0x13402040b992fa 0xde41ac84770a5a)) (q (w 0x2f405d827f0fda 0x9c2ec88210f52 0x2e440e882900a2 0x2be2013c001102e) (w 0x20840998409194a 0xdac14c8d8b160a 0x1b82020c8310fda 0x1c244cb8a0b0f2e))) (q (q (w 0x12438a8205067a 0xdac020882f0662 0x34a43f6819d0a7a 0x9c41888170532) (w 0x2e405e827f0116 0x1e400088290bb2 0x2a840ff80488083 0xdac32c85bf0bea)) (q (w 0x5cc41787ed0a7a 0x9fc0208293043e 0x2e441485d9017a 0x40138831102e) (w 0x10604c81be804f 0x2ec13f83811b6a 0x2ff449e4047808e 0x10405e85d90fc6)))) (q (q (q (w 0x36d43aa859512e6 0x14941ce83810abe 0x15c45908de51bea 0xe640238d29066e) (w 0x9c0c480b90462 0x4d62218c188177 0x2641028211067a 0xdac05e827f14ca)) (q (w 0x36bc14c85d90a7a 0x1e47aa895b1eba 0xa6a0adc1890172 0x1fd445b853d0c32) (w 0x53c01941619172 0x4843c28d370f86 0x162c6a24167801e 0x24fc4a583090cae))) (q (q (w 0x25cc3ae85510fd6 0x4cc28041698eaa 0xf3453282530066 0x1cc2ec80bd04fe) (w 0x177403c8a0b02d2 0x59c63b81610532 0x18e42af40339a52 0x113c69481670066)) (q (w 0x2ec05c807902b6 0x2902019c0270312 0xe3c3a88589149a 0x22dc4588309143a) (w 0x56e45c87d30fea 0x264681847b0421 0x3d42ec80bd150a 0x1e43f5893f1296)))))) (q (q (q (q (q (w 0xec20b0c1890bba 0x2be41b585d90266 0x10243d287c90fc6 0x1d7434f86bf0276) (w 0x1d4c52e8751149a 0x4f4026413b8abe 0x1e943e487dd06d6 0x244c39b8042827b)) (q (w 0x110c09e80f5058a 0x26468182110392 0x25c2ec80bd04fe 0x1a7c50d8a5d0276) (w 0x1d743a887530aa2 0x6342ee80790abe 0x37d40b0821902b6 0xcc14981730312))) (q (q (w 0x10e05c80270176 0x7c4d583fd09e5 0x10c2928aaf146e 0x7e01980bb0172) (w 0xce3e48be90fb9 0x3982021c0991a05 0x10a09dc1890c7e 0x1e145c98d5f006e)) (q (w 0x5cc097813d8812 0x2e409d82990c7e 0x7c05d80270312 0x18fc00f412f9a52) (w 0x297413980e08277 0x17642c68753017a 0x1fd445880f51962 0x38669488b90fa6)))) (q (q (q (w 0x56e3f585431229 0xcc07a8be71481 0x293450d815b00e6 0x1d4437d87090f3e) (w 0x4f431c855f0376 0x4ec0b980e10532 0x62405c85dd025e 0x87c69480bb004e)) (q (w 0x1045cd401f803e 0x37941ce83811b6a 0x8c40238d29066e 0x9e48d80011046) (w 0x362c48381670279 0x248c40088ab1a52 0x162460880708067 0x5cc1628c390df6))) (q (q (w 0x10c0e480330526 0x1f7c49085d9017a 0xdc3de40339236 0x1a1402481e316da) (w 0x28c413f82730086 0x1e401985d9017a 0x208c013891b0312 0x30432840278002)) (q (w 0xce14c86191a8a 0x7e05c801f004d 0xecc00983af169d 0x7c0c8806e8027) (w 0x1060c8881c804f 0x20a422b8da508ed 0x7c01381910002 0x15343c48b648087))))) (q (q (q (q (w 0x9fc0b9804d0e42 0xdac6e982930bb2 0xde41848d8b0a6e 0x65c71387cb0fda) (w 0x7c2ac80651042 0x20c44148817004e 0x6440008043105e 0x7c0008041003e)) (q (w 0x88c784851e8087 0x9fc273863f1ec6 0x20a422b85d9017a 0x1040c88001032e) (w 0x7c00080270086 0x1060eb80bc804f 0x26a021c0930179 0x23405e40478472))) (q (q (w 0x19604c80bc8093 0x2f201cc2390071 0x2d0405e406f967e 0x2365d180bc80e7) (w 0x2f2049c2390769 0x34bc05e40999a5a 0x2e66e680bc8137 0x2f205dcd9f0179)) (q (w 0x10c405e40c19bce 0x4be53b80bc81c3 0x2f209dc46b0179 0x2a2405e413d9632) (w 0x5866af80bc82b7 0x16ea0b4c61f0179 0x8e43c2416d8472 0x5c65e780bc82df)))) (q (q (q (w 0x2f20bec2390bcd 0x278405e419385ee 0x67611c8cec8333 0x2f20cfc8770179) (w 0x1a405e40118022 0x68e6d480bc80d3 0x2f20d2ce5d0179 0x39f405e41bb8f6e)) (q (w 0x70627480bc837f 0x20a0e2cb1d0179 0x257c05e40838472 0x75653080bc839b) (w 0x2f20ebc51b0179 0x1cb405e41df9846 0x6ae0d580bc83c7 0x2f20f6c2391991))) (q (q (w 0x8e425041f79c02 0xbe01780bc83ff 0x2f2107c9370179 0x1e0c05e421596fa) (w 0x8a657380bc843b 0x2f2110c2210179 0x32405e422b8bda 0x19e03380bc8193)) (q (w 0x2f2108c2110179 0x1db405e4239862a 0x9162e780bc8487 0x2f2128c2750179) (w 0x172c05e4253879a 0x34e06980bc84ab 0x2f20ecc1d90179 0x7cc05e42578752)))))))) (q (q (q (q (q (w 0x9961f380bc83e7 0x2f2042c0850179 0x9cc05e40198032 0x9ae1c680bc84cf) (w 0x2f2061c0c30179 0x1b405e408b8116 0x89611280bc80db 0x2f2082c1050179)) (q (w 0x38c05e424d849a 0x23e0478e44817b 0x440a8c2f00d1 0x30ba00fc01f00f2) (w 0xb72061c0c300f2 0x1e4000801f004e 0x7e50581b48003 0x9e0008005130d))) (q (q (w 0xde4296835f0099 0x176412687a90fda 0x14441087fd0e22 0x2064411881d102e) (w 0x20bc01385c50002 0x38e00080051052 0x16cc10285bf0c89 0x33fa136c4090b7a)) (q (w 0x9b4418836112c2 0xd8414c8d2915b6 0x38c40c88171062 0x400282df192e) (w 0xa4c0da803c84e3 0x20bc67087171416 0x1440c8817192e 0x400288230002)))) (q (q (q (w 0x974149881e84e7 0x9cc4b0881906c2 0x400288171062 0x38e16f80e304e2) (w 0x274a01bc0370451 0x24401e42298002 0x12dc0e68a39149a 0x84c1c881330e1e)) (q (w 0x36c12ec30505be 0x42ea804f1006 0x36c10942719ee6 0x256c086812f0266) (w 0x24e417a831b007a 0x3dcc4be825304e2 0x38c16f8001139e 0x26dc138c229060a))) (q (q (w 0x1d2418787f684e7 0x4bc09983430e12 0x230c74d88c10532 0x3402880011142) (w 0x9e6099812e84eb 0x18dc0d08511021a 0x171412680011152 0x1c3c50d800d00a2)) (q (w 0x2c4c10282750ffa 0x113c12989f907fe 0x38c1398d2902da 0x3b413c410d85be) (w 0xa6474a80bd04f3 0x1ff43878a39021a 0x113c13a8065060a 0x27e41ff8b13040a))))) (q (q (q (w 0x34a40b682df04a6 0x248205ec0e304e6 0x9d405e88b70496 0xffc129800d00a2) (w 0x113c589820513f2 0x38c1398d2902da 0xa4c01e40bd85be 0x5b616f82f5021b)) (q (w 0x1d4426383cb199d 0x10240da88831616 0x36c623424b89aa 0x732139c3050002) (w 0x162409687e5168a 0xc7c125890f04e6 0x24e44018293007a 0x2f44be816d009e))) (w 0x8a418289cf0026 0x38c03282df04a6 0x9c9b71ee6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,16980386013),(2,136352328269855),(5,98967590600839),(6,195),(7,1794187),(8,810742502202130478),(9,9335169525961050243127),(10,100614307520609),(11,940939008212741659945257631770),(12,123707340152878),(14,164713282907300581937537245383196120678425),(15,1932164644786151511),(16,76473708761177073512685682),(17,15237402448291596328967),(18,284757040223120367769810034722),(19,136355549495454),(21,4381532844222440022505737640083539),(22,93468018196519),(23,58639802027223300256448558),(24,14564114486),(25,62481221061005004897964556338986418231),(27,109413219229742),(28,35727241860987732076196471735348944943),(30,14362787926),(31,981890276178485275),(32,100616656707630),(33,87420772081710),(35,5829819724262903169071),(36,87420772114478),(37,34759015660898587941142554),(38,8457992613195251348015912824553489),(39,131952066846832),(40,139104395944130),(41,68726322634845),(42,20771641865699894035115444214281109538),(44,3689727161645864124443),(45,9003078576544293470322),(46,8744693536427575722120),(47,14698111115),(48,8892344074953620176926),(49,614085966415816501892018495552),(50,10671480878),(51,1116995523334570030),(52,100066228879406),(53,1117024661265236065),(54,614091105605122149400161222702),(55,130303738888238),(56,12618117929805699014681),(57,103915459821614),(60,1581239),(62,116561924391106),(64,1013431425616298014),(65,936857584748552239),(66,1085458779393286190),(69,1085467577566765102),(70,819748600200347694),(71,14362599563),(72,846844687477342010843352195127),(73,1017924578943516719),(75,940939013525822839618282504284),(76,7157994304219489812526),(77,13087531054),(79,63145469517485573458457559294058135641),(80,8080218893171848110102),(81,14315123814493904920648),(83,139102583791803),(84,65288783350142316842197135),(85,119859249930267),(86,284754017687187867269845041178),(88,1121498023584948377),(90,16174424203),(91,14430060714),(92,8892141388778313203742),(93,101716235460654),(94,9335169517162406502455),(95,53337808909396279935152094368141361167),(96,8302021230349947093022),(97,12953313334),(98,7933054826979316080782),(100,136351992184878),(102,14698078355),(104,66195846654209221389115423),(105,118210050646062),(106,114362766581806),(108,9298239983722609852550),(109,8855301948767983870011),(110,15052993577442018517068),(111,132506721984657),(112,80273945772062),(113,1117015865373737015),(114,7140022271591361857066786358042711),(115,1080987615492989040),(117,1139543211977048258),(119,6899902026121064046707),(121,6973162026276804182042),(128,4888617853996325480650741540986939),(130,72543814304623251613155374),(131,7932973744041330139274),(133,977399330331181209),(134,12214747222),(135,594277112176858300195715604511),(136,2398328957001978265617),(142,114859537981668596111482906),(143,5132066196407251041248910347731059),(144,138553163702426),(145,41210611658978166511178838177156390970),(146,1139547061341520071),(147,103367400738063147178860569),(148,9298240001319695237279),(149,7159938205905548295122350609023005),(150,20106885871129542798877226544669319193),(151,87421510402094),(152,13652184952041921724466),(154,173187107922012),(156,136905372827849),(157,58639654475795856079536174),(158,111062486671406),(165,97318255845422),(169,8080511661237051899962),(172,3210102802481504575514),(173,114362498146350),(175,131951261270128),(176,8892294524909606977582),(178,842266599142613106),(179,9298176947076352917663),(180,1062963874826166318),(181,1139547061341659250),(183,124259512303663),(184,1085468126920122414),(185,14362820694),(186,66196584740194986375766131),(190,467997858884264295008499187759),(191,8265105218154795892800),(193,7933045819780329840787),(201,14362435630),(204,68311208714753519209463854),(206,7084346955458032042031),(207,1049438780548005934),(209,139103388934190),(210,1139543212044017710),(211,203417369329699),(212,869297544567799922),(213,7342646401887424823342),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,1585387473478623319),(219,873793445264703622),(220,873797843311214726),(221,15167741998),(223,873801694353686574),(224,1139543210433404974),(225,129757540212782),(226,102816149520430),(227,2271889873847502041422045460684834),(230,716157013416009774),(232,93696215596118192817561625),(233,41875225666772935467006134626581471254),(234,100615985487918),(235,986393882181238830),(236,1139516821147476014),(237,963870935370252352),(238,100617126207534),(239,7158142938402234974254),(240,12885426223),(241,1085466478256726062),(243,138554573078747),(244,2765620474041787619402231331612409162858242106),(246,76473450412175103420923951),(247,3394610782210705539094),(248,102814673125422),(249,1080970025991659566),(251,134702725242926),(252,1000352269497798014158997151778),(254,139104395853993),(255,626472622171486023921066467375),(259,614090803299686577823835414575),(260,1342104577746755594),(261,8855256894083166822423),(262,596749967690269139898234003485),(263,102816552149038),(264,8892267492317867393070),(265,36574249087246450819522586),(266,1135039062660833326),(268,16174915770),(269,4612095891077415190557),(270,1135013221519966254),(271,2039922),(272,9335137983168720560174),(273,1121528813467541680),(274,909827191696637998),(275,1139543211574313074),(276,16107651136),(277,8892398124745010528302),(278,2810231492345568855069737275295586036127883290),(279,8301854571868054609943),(280,139104395567159),(281,132506252296334),(283,1121528812729376962),(284,1017933925799305262),(285,708167898612782921516478357526),(286,9335169526511611682931),(289,824250549150687278),(290,2880342351894699334834249099755546),(293,76472638638305981240189015),(294,132506990026798),(295,102816283836462),(296,1085470326748717102),(297,100066229575726),(298,716152614362857518),(299,842273195406966830),(300,557134680053386916845965181064),(302,326697493388942062870713791525963094745134),(305,36574175471422335386845231),(306,6490762300004344983617753751863326),(307,12953428014),(308,794823701362885652542287994922),(309,56520492093217505175519263),(310,68312389045144562277244978),(311,792356585627828941553341571132),(312,74962256262170968650047543),(315,16175079619),(316,87414261637143),(323,117660295028871),(329,1761394),(330,1346594981489491974),(336,11289920815357093109778),(338,9150566945894354174049),(340,102816485367922),(342,94905288935630121780789279),(345,626472622171558078219186757690),(346,37783396443450693088903193),(347,2535548817784198423378719775211526),(348,819754100241612915),(349,8043645209524696244251),(351,8782565635006407006921443971874822),(354,11437526309087280939033),(355,7870515857365382719099762832277538),(356,96721223748137526451699758),(358,1499250),(362,120409543524379),(364,9335169523759611019379),(365,14020088509750865256508),(371,132502560841774),(375,9731956782),(378,4464621025927757307959),(395,75264524615084520771223746),(397,4464621025927824416824),(402,132504641216647),(404,1121502422705283248),(409,2398328957551734112270),(410,9150449855604658192552),(418,124528251687765581851271193),(419,9150593986731289845789),(421,2066283055127776641038),(422,15235440754),(433,15235178610),(439,247613398103517339262421909510),(441,6510963002542203947807878729392159),(442,132503030603822),(444,119857371111451),(449,1445706064028319770),(455,37783396443450692887576605),(463,139104664330354),(472,4237569029563800524493242724849611595669782545),(475,1751918947952836614),(476,138551351525437),(482,111610229211183),(484,1121520016837673154),(488,23757373539),(492,963884683024203970),(502,74962293209700666021363758),(503,1013429226861772953),(506,120411087536322),(512,139104395690160),(513,120409946636442),(523,2332717292293651395036583345496090),(526,139104932995288),(529,8043645190834743615543),(530,79172421034033),(532,1139543211440177346),(535,102815679758382),(539,14942272545964605792262),(548,14942074387581001416719),(551,136353804632179),(556,299613227610234533879222730786),(559,1085495067035623600),(560,8892344074404871372994),(572,64987621918987124745617555),(574,4132561611054912176172),(580,132505580740743),(582,986399381619105906),(583,121510196109427),(587,12618469229269472436249),(591,386577386038335467288713041540026365878298),(594,1121515617918664857),(597,8892375600152152965314),(603,118208171556999),(609,76170591758956937809166384),(624,156547004439992124269309886307612993249306),(626,34712057819312087065533747433459632737751801389090),(630,1117025213840326871),(631,1013431426891784386),(633,132505379938498),(635,136904298930370),(637,8043622688235273388190),(638,9187564032779477336240),(639,12550758446),(641,8043591158639566766235),(642,1117015867454570701),(646,29319845736436971480891418),(650,1585333595798167632),(651,98967590625448),(657,37782510941183410327478328),(664,114855996206822390554787900),(676,103366643630126),(677,75264192573692292235722867),(678,9150296712869919252510),(680,3547447),(690,309521584070576447957271765017),(692,8892375602351176343746),(693,6936818044912748806259),(695,309521584070576447408053084194),(696,1859799),(698,1139547611097301186),(701,986394980821057670),(702,123709622509771),(704,554663031141388823450805043231),(706,1414224295265525810),(707,1441254689458290734),(716,36574286124867380446683161),(718,13282160193960348811304),(722,13959880839),(723,131957033337013),(726,1017933926671949939),(740,851280397144834163),(744,9298276029017134923869),(753,1121528812326428718),(760,5111721883151140672952913604591638),(765,3209985700643714883598),(766,124258371461166),(767,8265123232001669980187),(769,963870386419859479),(772,7896075758342000271499),(773,6899902032168378056819),(775,8080637785666051260531),(776,777502511240898437642916806682),(778,1666451723256750181),(782,4611951758295274070038),(784,14698561690),(788,950359589014364275),(790,106394770294026689950908432),(791,554663030919618028514742362134),(793,284752808613717738307371589657),(796,138553095626845),(797,37783396492987538466070557),(798,34759015656393339046174742),(806,9335156015710917378162),(810,29319808793399880902328349),(814,1139516821147631786),(816,6369300612286909530330409959120922),(817,1085473625149415595),(821,12766061192959392145434),(822,37783396492972694656442394),(827,1013427578130776199),(828,8154433776309922652310),(832,475406758482079012549906882615),(836,117661301325958),(844,3449143),(845,3481903),(846,3514655),(847,3547451),(848,37782916774058281973399612),(850,3481873),(862,3514653),(863,3547421),(869,1288077325875011598),(873,37783174906860530037088278),(875,864795044787724460),(879,10552379831124628979743),(882,1008926169741352987),(883,3383599),(884,76473745582604879591391420),(886,1585329197751697425),(887,3219763),(892,2066283061724846407694),(894,8043492053602328338479),(895,1414215499172503594),(896,3350841),(897,4464634536726975143992),(898,3416379),(901,13872496542762679066649),(902,94909015754472937713262642),(908,3547457),(910,3689727158897085054986),(911,3318087),(912,132506722246832),(916,80273610948710),(920,132506319167534),(921,1139516821147566234),(923,1117012562408857627),(926,120409543622798),(929,1013430876934668482),(930,2842911),(931,1135026961186775067),(932,3514715),(941,1116972981198831736),(943,2040035),(947,15053047625036465766440),(951,76170370127762595951108143),(955,3383667),(956,3416435),(957,3449203),(966,1441187618846343197),(970,1288149352677892118),(977,12618090910408166268950),(981,238048629981232),(982,4612194978517769224241),(986,792357796619945127609552519280),(988,981886981737521210),(999,1139543211977171160),(1003,19647110851797799667941390),(1005,1008889886260535383),(1008,1008923974476546137),(1016,11585253399457786454071),(1022,11807055750379109621815),(1025,131951194357894),(1033,8265010643666361106462),(1046,2398342469450127876118),(1056,138545310736445),(1057,12482723887),(1059,120409543622671),(1062,37782510941179012280967224),(1064,1008886590141939808),(1068,123617277192009961460531234),(1070,1715922041670549530),(1079,16107618358),(1080,93469629595694),(1082,3210102802481504575502),(1086,4612172457219889520669),(1087,4464359791307088150553),(1094,2398324453952106733582),(1098,16712040618),(1130,2398324455051618361358),(1148,37783396492993037769121840),(1173,76169410834020367063048214),(1190,9597493264),(1191,9597673518),(1192,13557637262),(1194,3383583),(1196,8855446079355061403737),(1197,1117015863091576921),(1200,9298167939323516395550),(1204,1441218405574606903),(1205,103366643605651),(1207,4612122915974116999197),(1209,3449209),(1211,72846488431799449416114232),(1214,16107962464),(1215,34760196396652087829258262),(1219,16107421726),(1221,981886980193509403),(1223,131951999377438),(1227,3383611),(1233,1116998272919207993),(1234,4464634531777360625712),(1236,1008911878036652093),(1239,58034269161203918065491990),(1243,16644964472),(1244,3547423),(1246,16107913306),(1247,1288077325875011610),(1250,1364638519540310030),(1252,10551947485560669921311),(1253,1080969471201878075),(1255,16107651130),(1257,16107700288),(1259,12987489730266156245072),(1265,11437526296992653131814),(1272,1121499673859096746),(1276,139104396001482),(1277,2398346971950243561486),(1278,1117025214578426056),(1282,106112603701272),(1284,3121439),(1285,3514721),(1286,2892097),(1290,29319845686869334409003022),(1291,309519770017737215012013072406),(1293,3383643),(1296,2580767),(1297,37783211917454912755327005),(1298,29319845686888028321480733),(1303,3579082729848245289008),(1304,1008893737302753326),(1308,3383607),(1311,2398324453952576495638),(1312,12618009843414642122777),(1315,3449175),(1317,3247018808625449877526),(1318,3383639),(1320,7896026205551691227270),(1323,9150593984536427307062),(1326,3416445),(1327,9150593972441799458873),(1333,1139516821147631770),(1335,309521584070598965404646105105),(1341,3416411),(1345,12765664863547799822362),(1347,117661167575174),(1349,5111466836370108868436161806442513),(1350,1966275),(1351,981847947531182163),(1353,138542827675707),(1354,102261427019837),(1356,37782510941179012280967216),(1357,2398328957551734079502),(1359,76472048338016765945921694),(1360,1117025214578163880),(1367,138553499271261),(1368,13557538989),(1372,1441187618644942865),(1374,4612208495362153349176),(1376,118211057139847),(1378,131949046661206),(1379,7651246166),(1380,102816753819802),(1381,596749969571990183645884940344),(1383,2535600811265774694448609651712017),(1384,36573585072016539659739153),(1385,9298023807094487400602),(1386,1966108),(1388,1085495067169652879),(1389,9298275992726473170974),(1390,16643981359),(1391,9150593954294085918775),(1392,37782916774041236120223758),(1393,16710942806),(1394,8053899350),(1396,8053997654),(1402,13651153631026661179442),(1404,9298167939876360110234),(1405,309519770017737200168606097422),(1406,1116976274834137143),(1412,15167873163),(1413,14698463374),(1417,139104396001450),(1418,1666466560019808306),(1423,34758831188952601950732314),(1424,139104597450972),(1425,7084369466306188484638),(1429,72846488431799447537066040),(1430,16912449649),(1432,986406529451647123),(1436,7158129427602614665262),(1438,11437733493362508881970),(1442,119859250946183),(1443,11585073225236054728730),(1448,132504641192071),(1449,96768433111086),(1450,87421510402183),(1453,213860112490506),(1454,12987624843758776664144),(1455,132506252443864),(1482,132506252296390),(1486,14698545350),(1487,9150553421901131235448),(1490,12765561280206010277919),(1498,9335115465721481019580),(1503,1085497268139204777),(1508,134702725243050),(1510,12765709902292852490266),(1514,34760233285634986286137366),(1517,16980394189),(1518,14020088505352818491421),(1519,14697947217),(1531,13960298631),(1532,4612095886679368613917),(1533,4612208495364301086808),(1535,102815478431790),(1536,65289853400927223210492040),(1537,34760011924705550136500246),(1540,87421510402187),(1541,4612172457769041354800),(1543,93469159071790),(1544,3514711),(1546,14020088512500852293692),(1550,1950127362490695709),(1554,3579082731499056414794),(1555,837738256677969978),(1557,963884682889936971),(1559,12214255663),(1566,4611978784841981575194),(1569,119853613015067),(1571,4464580488581832212536),(1579,102816485294234),(1580,12765709898993713274909),(1587,12618009843415447429145),(1592,4381495706021261461097490666356870),(1597,16175087821),(1602,139104395952309),(1610,1558357077675171922),(1611,9150449851754554531870),(1612,819754099772031030),(1614,132506990485703),(1615,106114751733806),(1617,9150666030035837517881),(1622,36573585126071831024336951),(1625,614090803299686581126128861214),(1626,11806479223652350386231),(1632,16913399932),(1634,1049453075944235176),(1637,138550947881021),(1644,132506990280849),(1646,1139544862318362829),(1647,123160135155913),(1648,1441220604597854264),(1649,1441220604597854256),(1650,139102986395821),(1652,58639839069354975732777094),(1655,1585335794821455960),(1656,103366643761299),(1657,73753367191880368671907904),(1659,9150449852302700060736),(1663,4612208486566060326968),(1667,1288079523287638030),(1673,16443465941),(1675,65289890366482862352572564),(1677,118211459817607),(1684,1859699),(1689,1085490669525139472),(1691,15168397482),(1696,15385147571205372076092),(1699,16912449583),(1701,9335169526509195509948),(1703,1085491769037611185),(1707,1008906378531954727),(1708,1008893737973841936),(1709,842268248410013742),(1712,8043496572600890507354),(1713,128107467563142),(1715,119311374540934),(1716,15168282794),(1718,819742000445841431),(1720,132506319282349),(1722,76170628652458287556067532),(1723,8338910209402127761454),(1727,16711598166),(1728,11807033199947460124720),(1730,7158178974346951868550),(1737,864790096045736000),(1738,554634920996343352894042071099),(1739,2398324453952576544793),(1740,986399381686542483),(1742,102816753819818),(1750,8264857502583775559738),(1763,138553297944777),(1768,9298140884736309698590),(1771,11806790008310522642478),(1773,1139547610761617589),(1777,14698545294),(1778,139104597450940),(1781,34760011924705551143452694),(1782,8265105217604838694970),(1783,9150548930945954291766),(1785,1008923974476701785),(1786,1117015867252736089),(1795,109413622153383),(1796,1859763),(1800,114852565094406981922816029),(1805,132504104607790),(1810,64684246675850311099629582),(1815,132504641331335),(1818,1139540460647653546),(1819,1135039062660710570),(1820,27506272499037494252396573),(1828,846818694760842776950768074774),(1830,963853891262005337),(1833,1085491769037635761),(1834,981871590588473482),(1836,132505178194072),(1840,7896044216647773003834),(1844,124806650757288),(1853,1585333595798208599),(1861,8154375214670621786270),(1863,120410886242504),(1866,11437499272096421175318),(1867,123709890805902),(1871,12765664862997775466522),(1872,136905372278929),(1882,132503030800430),(1883,8338914723997207109800),(1884,9187577554574280925337),(1885,5608057922228349820951),(1886,98967590600806),(1887,1116992771199459367),(1889,132506721845393),(1891,11437373169657520111647),(1896,16980222122),(1897,29319808829440772280672285),(1898,93469830922286),(1900,1288055334031802385),(1903,9335061411529963667552),(1905,1012665177679242374300435759121),(1910,36573585121568230725640221),(1914,14765744275),(1918,14698545287),(1919,96723215973965195295293487),(1921,7651336278),(1923,132506252435591),(1928,16174915754),(1933,871582634144947686614732644408),(1935,15033172015),(1938,8043744286519219970071),(1940,1468229559589068806),(1941,119857371897991),(1942,114362498146449),(1953,3579078221848289452046),(1957,29319808793389983418523665),(1958,10603585566),(1961,9298140900131283918875),(1968,1135043453593067613),(1973,15168356491),(1974,124258371461259),(1977,1966127),(1981,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574920 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1320b6c12502b5 0x1d4c67987f7007e 0x230c46087b30a2a 0x132139c0011142) (w 0x241c3dd88010dca 0x14943888cad1156 0xd64590827312d2 0x13cc2298bb5073e)) (q (w 0x89c126816d0886 0xa4c01e800d0b8a 0xb7c05e80e30026 0x28941028c0e849b) (w 0x202c2218655068e 0x34113816d1226 0x248400088cf116e 0x4c05e80e3049a))) (q (q (w 0x93600081e0844f 0x3c6c78f4273844e 0x2f416f8293007a 0x282c18282270b8a) (w 0x4c13987fd0e2e 0x10fa009c22715ba 0x2f622d8089024a 0x148c38b801f1379)) (q (w 0xbd426a87b5128a 0xf44e78229060a 0x4c00082710526 0x4964db897d05be) (w 0x1fdc01f83b90099 0xb143ea81870f66 0x230445086570b16 0x89e00085d903ae)))) (q (q (q (w 0xfc1dc83b10f65 0x89c4d181870fee 0x154434f8a5d12e6 0x1d743a987550d7e) (w 0xa4c01e84d51cf6 0x75c460852b0d02 0x177407182df0bb2 0x234446188c9024a)) (q (w 0xfe00088a10026 0x2a4c31e82790425 0x22e4113c305101a 0x1c5c00f8aae84e3) (w 0x2034549878d195a 0x9c4149803d060a 0x38c01f80131172 0x353c01b401f85be))) (q (q (w 0x1cf46f18b0b02a6 0x469481e91152 0x1fd201bc0650136 0xdc1498ded12de) (w 0x38c01f8305024a 0xb6c4864037803e 0xa6430c803304da 0x6d455741539a52)) (q (w 0x54c149803d195a 0x1ddc52e89731416 0x1c4438987171472 0xdc65a83610e1e) (w 0xc1400982df003e 0x148c486401f807e 0x54c56384d5036a 0x29744b98a0b0bb2))))) (q (q (q (q (w 0x1c4c38b8a390eee 0x32d41b0870f0e22 0x4c00f8d471086 0x1bfa00fc03f060a) (w 0x102439e8225040a 0x1b940268d58806f 0x241c4558801155e 0xb142c58c4682a7)) (q (w 0x54c3ef8df3036b 0x28c4149803d006e 0x1ddc4b985d90066 0x1c443898a39132e) (w 0x248c65a83610e1e 0x7c45588dd1236 0x38c16f803f060a 0x4cc330401f8026))) (q (q (w 0x1c3c4cb812f0526 0x233c4a583610722 0x158201fc253173e 0x1c2435e8a0b093e) (w 0x202c7b086610096 0x217c574812f0266 0x2e7c4a583611262 0x248401e803f04a6)) (q (w 0xb7c0718013116e 0xfe000801f119e 0x4bc0998f610489 0xf45cf803f00ca) (w 0x4c4a588b706c2 0x7c467892104a6 0xfe00082df01c6 0x106c23e87370239)))) (q (q (q (w 0x33bc33a83e309a2 0xdc48985d1109a 0x265c52e8a0b00ca 0xe4438787110e2e) (w 0x252c1b088ef1242 0x378c09a8036823b 0x338c77180dc826b 0x1342b08711088a)) (q (w 0x4d448987370256 0x202c7b081870f8a 0x217c49082df00ca 0x252c1b088ef1262) (w 0x91409a873681bb 0xbf406e80651ec2 0xfc08e8afd0602 0x4942ee80e305be))) (q (q (w 0x22dc1b088ef1242 0x7c46780131296 0x7c49e85d90002 0x171411e816a8027) (w 0x30200fc829131e 0x19d46e385bf193a 0xfbc5af85250102 0x6d201fc831103a)) (q (w 0xf401f87cb0a9a 0x25cc01982190526 0x20ac51c877714ba 0x175438787110e26) (w 0x7c4188361196a 0x206441488170026 0xb7c0008005192e 0x400288290bb2)))))) (q (q (q (q (q (w 0xfe22b816c803f 0x20600f8013139e 0x2b1451c8a4d0121 0x272c3c6825d0e1e) (w 0x17540278803100e 0x274c18282df04a6 0xb416240c18316 0x84c1a08ac7040a)) (q (w 0x28e44cb80371886 0x1f8c54a89690e1e 0x274c0c580650182 0xfc00682df0002) (w 0xb600f80130102 0x3dcc0c7845703d9 0x4c000802d0006 0x14dc026402d803e))) (q (q (w 0x24fc3df88051886 0xf401982928103 0x2042ea8091128a 0xdc4de818b031e) (w 0x265c526877712e6 0x1c3c38887131472 0xc140328ccb12d2 0x3dcc4e789d3151a)) (q (w 0x27f2040c2df0002 0x1fdc43e85bf193a 0x8cc0ad88c107fe 0x234422b81d700ca) (w 0x432048c0011142 0x332c3dc8071182a 0x293452e818b0fa6 0x96c1ca870f0e22)))) (q (q (q (w 0x56c6f182110796 0xb7c45c845700ca 0x125c01e40c1860a 0x1fac22b829302b6) (w 0x1f7206ec2df044e 0x1c410287c917f2 0xa4c703803d10e2 0x38e1e5806505be)) (q (w 0x38c33680331885 0x56c10883ff1d6a 0x115c0328233006e 0x265c51c830505be) (w 0x25cc3878777149a 0x37404d89690e26 0x25a43878a4d0316 0x20404880c11996))) (q (q (w 0xce009801f005a 0x34a4336816f1885 0x42ec88c91162 0xd340c08620806f) (w 0x25a048c16f1bc6 0xdc048890d0a6e 0x265c50d8a5d100a 0x115c65a870f0e22)) (q (w 0x176445888c9127e 0x401680810066 0x26dc00fc01f0026 0xb401f8012805b) (w 0x4002801f105e 0x244c106880a8067 0x19406a8de307fe 0xcc4a588cf08ae))))) (q (q (q (q (w 0x1441788b70026 0x1764016801f0002 0xaea009c01f127a 0x26fc3658133108e) (w 0x20b456a401f8002 0xf44e7829901fe 0x87c16f80130c7e 0x87c009402d8026)) (q (w 0x8a401689868067 0xde621804a805b 0x36c0c38425023e 0x273c009802d043e) (w 0x2062ea800113a6 0x2c2c6088a8f18cd 0x18cc74a83cb0df6 0x1f8c3ed830301ea))) (q (q (w 0xf410f85d50102 0x25f416f80130c7e 0x19400089d3139e 0x47c5a24081805a) (w 0x24610f81cd030e 0x163c5858bd51379 0x82c18186330796 0x200c04887e512b2)) (q (w 0x194040804f1272 0x44e789d30532 0x18fc01e821f04a6 0xb616f8013005a) (w 0x7e000801f1031 0x2062bc85730c01 0x199a016cf730059 0x18c436b83850b4e)))) (q (q (q (w 0x15b4374874308a2 0x40018bdb0792 0x68c006802d0026 0x3dcc009821f1a52) (w 0x14ac3d6804a8007 0xd842ea89bd1316 0x43c596800113a6 0x25f44e9898703ce)) (q (w 0x273c69480030002 0x302c2f08a98805b 0x24fc1b0852b0f5a 0x1fc409740918baa) (w 0x1b4c38780ed132e 0x73204bc36119c2 0x25c18187e502c6 0x2444a2804f1006))) (q (q (w 0x25f44e98129137a 0x44e7802d04a6 0x3dcc694800305be 0x1754156893e805b) (w 0x5dc361810f0e0a 0x26f40a382990006 0x30607f8d7e8123 0xb7c0f389870122)) (q (w 0x8a40098d290006 0x109401b4091939e 0x86c40340378baa 0x11bc0c78037128a) (w 0x18fc01e89bd0772 0x34a400180010252 0xb7c1148013005a 0xcc4e782990122))))))) (q (q (q (q (q (q (w 0x26fc09980d08007 0x345ed8574805b 0xde31f80128067 0x113420281690bed) (w 0x309c2b040918b8e 0x52c22f40d58886 0x2e746f18e8f198a 0x25543a880d50bc6)) (q (w 0x2294204802d1a6e 0x4c00180331172 0x18ba06ac2df007a 0x22ac06a88a908de) (w 0x3fc45885d91a52 0x205c01b82df007a 0x4cc382861081ab 0x248c01680d10d86))) (q (q (w 0x7a068c8d11062 0x1a7438782fb19c2 0x17ac38489970cce 0xefc6898e8f0e1a) (w 0x2441fa82df007a 0x10242d9800d0026 0x8e427e401f8006 0x814068801f00fa)) (q (w 0x34a401980011a6e 0x4c04880d50532 0x3416f8037007a 0x11bc270401f8006) (w 0x20c449f89151ea6 0x285c46040d18532 0x52c21f40dd9186 0x16fc22188950bee)))) (q (q (q (w 0x1ffa071c6750ac2 0xf407f82990c3a 0x2884156410f85be 0x3fc06e810f1392) (w 0x43e16f803d0532 0x265c505879701c5 0x2c419e8d170e12 0x16fc35040b1840a)) (q (w 0x38e2de85b507fe 0x158420884d30e39 0x1d24505850b19de 0xcf405687090292) (w 0xd8423780e3040a 0x20644118dd11042 0xcc249810f104a 0xb7c01e82991a52))) (q (q (w 0x206407f80dc821f 0x212c48482b681bb 0x51c09f85ff0046 0x12c38789610286) (w 0x3741b08ce31816 0xf6c09c825b0b7e 0x344087807d09fa 0xcc000800d003e)) (q (w 0x24406a82991a52 0xdc01e80130006 0x180c4bf401f85be 0x8e01e84cf094a) (w 0x232201bc20501c5 0x7c2ec816f0ede 0x34a4019800101aa 0x4f200fc0130006))))) (q (q (q (q (w 0x58406ac5b30bde 0x19420481671bc6 0xffc221850c81bb 0x2d14543816102b6) (w 0x40c12a410f8266 0x40e087812f039a 0x1f4c73080f50be1 0x43e45582df007a)) (q (w 0x4e44a885af01c5 0x14ac08781030772 0x22ac45c88a908de 0x37412980650002) (w 0xc6948033003e 0xb7c009863f007a 0x20343a384168207 0x248c48a846f0772))) (q (q (w 0x4e4058410f8002 0x58404680c70b5e 0x2abc0978b4502c6 0x25c21184a51ac2) (w 0x4460890706c2 0x244129809b00ca 0x40c08782990e62 0x37416f863f007a)) (q (w 0xc6948033003e 0x10445ad40978026 0x158404081a7058e 0x1dec38787970a16) (w 0x265c0a487491416 0xcf405687090e0e 0x1fdc1b080e3040a 0x2004237821b0a56)))) (q (q (q (w 0x43c04b846f0436 0x18fc01e81030532 0x7c06e82df0002 0xc0098d290066) (w 0x1a7c2c288948103 0x142c350874b0b7e 0x23c547809307fe 0x34a4325863f15ca)) (q (w 0x44648361121a 0x243414c852b1162 0x5bc458891b127e 0xcc00f80810bb2) (w 0x87c00980031a52 0xdd4045401f8026 0xc5c75b82228103 0x22e22b82770bc6))) (q (q (w 0x3fc23780ab03dd 0xf429288171152 0x300a049c2df0c7e 0x25e40c88c101fe) (w 0x1c2407f869d0f29 0xde46e38b4700c2 0x24c04b80d106c2 0x15d416f863f007a)) (q (w 0x2441e48b5f0a4a 0x7c694808b04ee 0x24e00080130006 0x25e2d28b4516a9) (w 0x371c04b863f150d 0x34a4045809302b6 0x2d7c2ba84570002 0x4c13b80910792)))))) (q (q (q (q (q (w 0x4c10f8003003e 0x176437e88c88127 0xcc00088431a8e 0x34a40b780130006) (w 0x8fc58f40ab8126 0x310c3f1804b0606 0x210c0c585d91192 0xcc0b780ab0772)) (q (w 0x7c04980011a52 0x4c10f80130006 0x4e0eb88188007 0x7e3fe8a0d1e35) (w 0x3cb2019c4090c1d 0x13942b0404b88b6 0x115c0c781fe8127 0x1e5c04983928157))) (q (q (w 0x4ba049c70f0ea2 0x1456d40b1829e 0x12ac66e40d18002 0x21643b34103877a) (w 0x4c5a28cf6821f 0x4e00080051186 0x378c34480af03b9 0x4160328409020a)) (q (w 0x1ae5a2806b12f9 0x34a45ed8647020a 0xc03481d5025e 0xc4374105804e) (w 0x754035812e823b 0x4140f38987023a 0x1ae6948001000a 0xc01382cd00d1)))) (q (q (q (w 0x1ae08e864100d6 0x3c09d80b10131 0x9a04cc09b00ca 0x1d2a013c11d0c82) (w 0x39c74f84250f56 0x64c344825507fe 0x26f406d864702e6 0x26400089cf13a6)) (q (w 0x1ac0c780650032 0x4740ea812f0266 0x9e08e82cd004e 0x440a863f0009) (w 0x354344406b8006 0x26669484091bc6 0xedc50d8797058d 0x3f403b8ba506e6))) (q (q (w 0x2bec237852b01f2 0x5cc04c888f03a6 0x1ebc449883700d6 0x15d444f83610102) (w 0x9c40a80050122 0x444388851116 0x199a035c0031122 0x344c17d8e8f0bd6)) (q (w 0x9a427e8ce1077e 0x16cc102814b0b7e 0x223c31f84091a6e 0xd84035807515f6) (w 0x140488575113e 0x22144458027102a 0x34a44488001110e 0x2b2035c0030062))))) (q (q (q (q (w 0x1ac10f4037806e 0xc0008815000a 0x83431f8c2a80d7 0x221c045888f1b8e) (w 0x15b42ba889f110a 0x222c1e484570fe6 0x440a80050122 0x1d7c001806b004e)) (q (w 0xc0008815000a 0x132035c00300d2 0x14943a987ed06f2 0x3214072882106b2) (w 0x20742e2824b1a96 0x77405c894f16a2 0x90c00a80850f52 0xb54410404d905e))) (q (q (w 0x134418856f187a 0x21c426a825b040a 0x90c0b981dd129e 0x1ac0138647002a) (w 0x207440b8819105e 0x1360008005101e 0x371a03bc4570441 0x18467f82fb00da)) (q (w 0x3441b081010a4a 0x208c22b80771062 0x206440b881d009a 0x9c0008005105e) (w 0x1aa026cd2900d6 0x4a026c04d0c82 0x4cc12d8d4b01e6 0xfb41598453040a)))) (q (q (q (w 0xfc0b68b13025e 0x34a403581d50b8a 0x9c026809b00ca 0xfe06e80268027) (w 0x22ac45481231171 0x36544834061916e 0xda036c9211246 0x544a5891308de)) (q (w 0x41dc8aaf00da 0x5cc0ea812f0266 0x34a4026803f00c2 0xfc5a2806b0026) (w 0x7540978d290026 0x1ac323806b009a 0x2a1c1df8d74806f 0x56c20286471ace))) (q (q (w 0xdc22b80190466 0x34a40358027007e 0x1904009804d00ca 0x4e03582cd00d6) (w 0x3d3400940279ee6 0x4a002c001000a 0xe00188970bb2 0x1f8a01bc24d0025)) (q (w 0x14940c58cff0626 0x24fc1b086190202 0x246c22b82cd0156 0x1764458893d002a) (w 0xc01380130002 0x2d12000c037000a 0x2a541c940379e0e 0x1efc3ae82610e32)))))))) (q (q (q (q (q (q (q (w 0x76c221845b16ba 0x176400480070c8e 0x45c5aa80370026 0x9c00280010006) (w 0x1c77e8096800f 0xa000c0050002 0x15d2000c0010c82 0x544284003846e)) (q (w 0x1e19c8000800b 0x260008293014d 0x12342fe894f0361 0x13fc1078409044a) (w 0x9ac47f40138002 0x2264149882b1946 0x4a013c0010716 0x10242fe8d29059a))) (q (q (w 0xa9c00040138002 0xfe1548000806f 0x2026c3770001 0x85c000406186fa) (w 0x1b627f800080d7 0x203bc1570001 0x544000408582aa 0x2460a680008117)) (q (w 0x204bc34f0001 0xd54000409986a6 0x2b61a880008137 0x822058c3570001) (w 0x1c15040d1800e 0x36e1bd800081ab 0x206ec37f0001 0x2f2400040e58692)))) (q (q (q (w 0x3ce246800081cf 0x207ccce50001 0x33c400040fd82ca 0x41639980008203) (w 0x208bc0071b59 0x356c000411d97fe 0x48e6ed8000823f 0x2092cac90001)) (q (w 0x25ac00041299b3a 0x4be6cc80008257 0x209ac8130001 0x3b7c00041398cba) (w 0x4f674580008277 0x209fc17d0001 0x33a400041438332 0x5261648000828f))) (q (q (w 0x20a5cad30001 0x13ec000414d9eda 0x5462b58000829f 0x20a9cd770001) (w 0x93c00041558a92 0x58671a800082af 0x20b1c1c30001 0x6fc0004165834a)) (q (w 0x5a60e0800082cf 0x20b6c42f0001 0x3bc000416f9bae 0x5ce4f8800081df) (w 0x20bec1c50001 0x35c400041818c16 0x66654f80008327 0x20d1c5870001))))) (q (q (q (q (w 0x6a400041a58356 0x6ae0fb80008353 0x20daca6b0001 0x83c000402f805e) (w 0x70610a8000837f 0x20e1c21d0001 0x29c00041c5850e 0x3260648000814f)) (q (w 0x20e6cc570001 0x19c000417582ea 0x74e128800080cf 0x2069c0d30001) (w 0x361400041d583b2 0x5fe0bf800083af 0x20eccb310001 0x7c400041db84ae))) (q (q (w 0x79e00382be83bb 0x20f4c1f30001 0x1c00e41ef8dbe 0x61358000800f) (w 0x47c00eced50021 0x7c61ff8224823f 0xcca0f9c6470389 0x364c64c8075060a)) (q (w 0x386c12d801d0172 0x143ad40b99d6a 0x160418d87e4800b 0x18c65989a311aa) (w 0x13340c184cf0062 0x10e431480cf089e 0x1d417783590522 0x16f40e68181020a)))) (q (q (q (w 0x3240ee815502ae 0x4c694806d1ad2 0x702031cd290382 0x9c46540c99a52) (w 0x6bc4a7811e819f 0x3f607e81cd0162 0x18c08fc1bf00da 0x36c0cc815080c7)) (q (w 0x60e79581da82a3 0x25540ccc17900ea 0x274c18281a30e1e 0x16f40a8898710de) (w 0x34a403381330382 0x546009806300da 0x25543a886ed1299 0x57c31c813502f2))) (q (q (w 0x253c64f80d902ce 0x7471b8e6900ea 0x4c0d4800904ce 0x478140d98266) (w 0x21bc4e98305004e 0x54406c8067130e 0x9e03181bf00da 0x702031c1330331)) (q (w 0x9c4be40d98ae2 0x38e42128806804f 0x274c07f846f13f6 0xbbc4c3886f137a) (w 0x2640ee835900ea 0x34a403685bd07fe 0x7bc3a28e9e82a3 0x261c01e886f137a)))))) (q (q (q (q (q (w 0x16f41ff81510266 0x29c01e8d2900da 0x4c013821f0c7e 0x9e013821f0192) (w 0x5ec099807503b9 0x10d40fe40c982ee 0x5a40b08e69003a 0x5460368b130b8a)) (q (w 0x57e70d8ad90385 0x19bc328853b00a9 0xdc41b68a5d12e6 0x68c55e87110e26) (w 0x24544608619060a 0x156447884b121a 0x4cc266843903b9 0xffc285851108d2))) (q (q (w 0x1fac0858aaf02d3 0x286c06480ed01e2 0x4387803d12aa 0x3c4446883050346) (w 0x3b40b4419980da 0xf44dc8a1b0192 0x133c26a87a10f2e 0x18642958bfb0cde)) (q (w 0x5a40cc889e82d3 0x16fc115815f00aa 0x54469485b50b7a 0x156036806703a6) (w 0x18e479284431429 0x67c14985f900ea 0x5a60368e1b0386 0xc14086c0010219)))) (q (q (q (w 0x54444781691182 0x6fc07e813303a6 0x3fc50a416980da 0x1d431c803d0886) (w 0x70c0cf82930bf2 0x23420ccc06d1c36 0x25543a88cef045a 0xa4c01e84d503de)) (q (w 0x4cc0e981510332 0x1540b481bf01fa 0x4c013806d00ce 0x2f3403a81f08333) (w 0x1d444dc8a1b02f2 0xa4c01e8e7b0eba 0x5a40cc889f0a56 0x6fc02a80fd0266))) (q (q (w 0x4c01381d302a2 0x99202ac06d00ce 0x1e8464b88190e32 0x16fc115866f02be) (w 0x34a42da8adb0b7a 0x20c440a806d00ce 0x59a0b4c1d302a2 0xf209ace1b026a)) (q (w 0x2f3473d83ff016e 0x1c3c38b8a1b1416 0x4d464b881904ca 0x20c40b480fd0266) (w 0x15440a88211ba2 0x5440df806d00ce 0x156009802703a6 0x39c338835902e5))))) (q (q (q (q (w 0x108c25286670c2e 0x2454460800105f6 0x297403688950b7e 0xeda000c1ef0d86) (w 0x14ac051893f079e 0x142c0a0814509a6 0x3a7c3d181a7097e 0x291c30a800108de)) (q (w 0x1b0c3628a7b0ef2 0xffc31f80ff03de 0x6036875f0b7a 0x1f44051c1ab1d71) (w 0x30941ac84d702e6 0x227c237852b01c6 0xf410f888f0062 0x1d7c2de83ff0c7e))) (q (q (w 0x28c3e5403180da 0x30941ac84d702e6 0x20c4237802301c6 0xc400088211ba2) (w 0xf411583ff02be 0x1d7c31f88950b7a 0x1b47888055043e 0x4c01381d302a2)) (q (w 0x14cc29784588003 0x29744b9866f0ca2 0x1c44389837106da 0x297c46181a3157a) (w 0x16f42df822b02be 0x246c69485b50c32 0x74c0a88923109e 0x8e0368067120e)))) (q (q (q (w 0xd6455785bf15c1 0x59c0cf85f500ea 0xc60368e1b0386 0xc452f810d1185) (w 0x6fc01180fd0266 0x544491889100da 0xf3c1b7402383a6 0x514299852f07be)) (q (w 0x142c72484bf0282 0x1b1453d8a471d3e 0x3fc0f7846f0d86 0x18fc2de803d07fe) (w 0x248c011821f0ebe 0x246c48b884f120e 0x1b400088911046 0x4c01381d302a2))) (q (q (w 0x77c51c8b3c8003 0x25c080870f0522 0x10ea011c3050292 0x540334027998a) (w 0x23da018c06d03e6 0x2abc32380e308de 0xd644be81651246 0x7cc0dd81d7012e)) (q (w 0x241c694806d0002 0xb3400080310026 0x600086410002 0x15600080d3089d) (w 0x94c017804303b9 0x402a8085005f 0x2de182816e8147 0x7544e981d302a1))))))) (q (q (q (q (q (q (w 0x70c28884c281c7 0x8941ff80e3155e 0x2dc50d806500da 0x275c3ae87510e32) (w 0x28c069803d09aa 0x2ce412d813300d2 0x19c02a802f0122 0x6940ad844300da)) (q (w 0x2de000825300ca 0x19a409d802302fd 0x230c1c183968047 0x248c55781c31352) (w 0x2dc4838adf0046 0x19c1128ed507fe 0x1a405180d300ca 0x24459c825b0266))) (q (q (w 0x1b40008055005e 0xc408b81dc8047 0x75a017c06503e6 0x7740ab80430092) (w 0x8c01780008063 0x403281dc8047 0x17bc0f4828e805f 0x1b469485b500de)) (q (w 0x2bc10f817d02da 0x1940d2817d02b6 0x4017808b0046 0x15b42be844e8003) (w 0x67c39040238cf6 0x8c0e081e3005f 0x16f40b181cd086a 0x1b40ee815702aa)))) (q (q (q (w 0xb2c1d040439a52 0x2024c5c90572 0x10fa021c11f0086 0x38202ac94f07ae) (w 0x1a600e807502f2 0x60c21a802302a5 0x34a40b185bd0382 0x10e472a84cc8047)) (q (w 0x15a4276808d091e 0x115c115844f00aa 0x42de81630046 0x1b402181bf1a52) (w 0x7d45a940238026 0x136c32b405583f6 0x15412c87d51346 0x31c13788c90b2e))) (q (q (w 0x57472a80bb05de 0x18406e8503003a 0x4c0df804306b2 0x1b4768800900ce) (w 0x8c0008293007a 0x255438786c512e6 0x1be080815c803b 0x9642cb854d188d)) (q (w 0x31c4148b231032 0x395403180bb00aa 0x37400e850300d2 0xf4037835900c2) (w 0x241498ed1019e 0x8c02181330002 0x1b40338013037e 0x10141f78c00803b))))) (q (q (q (q (w 0xa433b8011066a 0x4740e180730c06 0x3640ed8ed5044a 0x4064817900ea) (w 0x7472a806d0266 0x4600981bf0086 0x330400b853715a9 0x29741ac806d137a)) (q (w 0x4cc00886c314f6 0x4600e80130086 0x8c0088363012d 0x261c00e81c100da) (w 0x2d7c6e380448023 0x39540cd83ef04b2 0x4a404b82d71e56 0x386c05c8eb5007e))) (q (q (w 0x5447888081005e 0x4c033801103a6 0x10c099800100da 0x15b2008c1bf0046) (w 0x55400bc4350cf6 0x5c037401d83ba 0x10341e4801d0306 0x16f46b481630382)) (q (w 0x34a4000801100da 0x196c08140178026 0x4420e83c90cbe 0x53a00ec0170002) (w 0x12bc333813d05a6 0x13dc6ba822b16be 0x1b42de8d6902c6 0x400884570bc6)))) (q (q (q (w 0x5c0e980131a52 0x46008821f003a 0x1cc0e08e09012d 0x3a5c22b828f01f2) (w 0x6940b6817d02b6 0x63c0c8806500da 0x460088001037e 0x53c02080bb05f1)) (q (w 0x1b404b80611caa 0x4a46e38c70802f 0x5740a7856d018e 0x115c1f781951caa) (w 0x74173819a803b 0x8d400b81c102e2 0x6ec0eb8143012e 0xb3469481631ad2))) (q (q (w 0x400c80790026 0x1ca2009c06d0022 0x95200bc07700be 0x66048808b0032) (w 0x6400980310021 0x600980110002 0x39a2008c3050bf5 0x4e58985c502c2)) (q (w 0x200ccf730001 0x198c200401d83c2 0x1efa011c10501b6 0x2014486891b1e96) (w 0x14422b845b1052 0x145c0fe84430bb2 0x6469481931626 0x80402e40298002)))))) (q (q (q (q (q (w 0x3b0c22d8cd9029e 0x1d403d87bf0e7a 0xbe75e82850002 0x20147a184431595) (w 0x24fc0cb891b155e 0x3842018c285121a 0x2974056880506b2 0x5ec37c86c30522)) (q (w 0x186448680311d76 0x350448d403f927e 0x1f8c1ac81970d86 0xb8c18483a102f6) (w 0x1864486803f05f6 0xd2a01fc285127e 0xc601887e301e2 0x246c6838a0905b5))) (q (q (w 0x1f8c1ac8197100a 0xc417d83090742 0x243430c8285007e 0x24f449f8ebd005e) (w 0x64c00085d90242 0xa40008c2f1a52 0x47a68019089e 0xc61f4810e805f)) (q (w 0x18843b084371219 0x2bd4300846907a2 0xccc38782e50eee 0x73c11f83951536) (w 0xc1430c85d910a6 0x19440188652807f 0xc14387878712d2 0x243468388048063)))) (q (q (q (w 0xfc008803d0242 0x24fc30c803112aa 0x42ec8853124a 0x11e439440418bba) (w 0x2d42448043818a 0xa4401e80ed0fc6 0x3b1c1758d970f7e 0x91c120807b13c6)) (q (w 0xc451c804100ea 0x3af430c830503ca 0x249449e893f1192 0x42ec8c7b10a6) (w 0x34a40c980290bba 0x47a6802f0032 0x2017c001185e 0x116c31640458bb2))) (q (q (w 0x1efa02ac44308ae 0x29202ec07b1d42 0x17e410184430076 0x2c54333403b850a) (w 0x1f8c3b184a507a2 0x23244d788d510b2 0x214c17482fb0076 0x1efc2d081e5124a)) (q (w 0x1b1434c86c30ef2 0x1740bd86c70d4a 0xcbc01d405f8002 0x17c1708a9b1192) (w 0x3040bd86c70d4a 0x1efc2d081c9047e 0xee000805d1d42 0x20141ac8bdd1235))))) (q (q (q (q (w 0x2efc05687210b7e 0x81404d405f850a 0x26bc13083590492 0xbb4148805f1192) (w 0x1b1c52e86990d36 0x3040bd86c30d8a 0x17475087bf0076 0x11449f8ebd0b42)) (q (w 0x31ec0c980290002 0x3d346948019005e 0xa60008c2f0002 0x41c085802b15e9) (w 0x21fc36187e30ef2 0xae3df80011db2 0x243401581371009 0x1ac49e844f0242))) (q (q (w 0x24fc05682910132 0xc6479481268057 0x1d843b1871f0e02 0x243454787a30262) (w 0x291c17681cb0066 0x1b0c36287790d32 0x2b9471286cb01fe 0x1ec015864b0c7e)) (q (w 0x31ec2ec88290f7e 0x6bc6f282890036 0xdc16782d10092 0x2b4092806b0522) (w 0x41c5804d0132 0xa415e81bd1a52 0x1cac794401b8032 0x291c42c87a310ea)))) (q (q (q (w 0x1b144d7890d151e 0x345c36580ff0806 0xefc074863f15ca 0x214c0de819d09fa) (w 0x192c4648829124a 0x463d84a50656 0x345c21f402b9a52 0x6bc31f8325010e)) (q (w 0x116c1958037059e 0x1f8c252802b015a 0x73c0e58247111a 0x31ec49f88c91052) (w 0xae0358d290002 0x37aa017c9c50491 0x246c1e583ff0a56 0x116c0ca843f087a))) (q (q (w 0x1ec39e87bf121a 0x2b8c07f802f00ea 0x24fc0008d970fc6 0xae01581cc805f) (w 0xd6457180ff13f5 0x401782470056 0x6446488290052 0x6f4013402b8036)) (q (w 0x9c2d781cc804f 0x96c22d8ec319b2 0xac00082610f7e 0x6c46480190052) (w 0x9c10281cc804f 0x171409140278052 0x9e00c8029004e 0x1c3c373803f0491))))))))) (q (q (q (q (q (q (q (w 0x10a015c305072a 0x3b401e80b51a36 0x1efc02a87e30522 0x365c4f182eb1d8e) (w 0x1d4123807b0e7a 0x1c3c51c80011052 0xc141ca87171416 0x15c14a80d0805f)) (q (w 0xac0d980f701f6 0xbc020817b0666 0xe543878c7b12aa 0x214c00c8d290002) (w 0x9c49e83051052 0xae49f801b1192 0xac12f82410081 0x232441480190002))) (q (q (w 0xae013893d0036 0x67430b846312ed 0x17142008de51a96 0xc1401580611626) (w 0x44648027127a 0x6401481bd1a52 0x6e00085d90036 0x30ba013c04d0651)) (q (w 0x3bf200dc0010036 0xa600b84091ca6 0x24345478c591009 0x1b0c0138a7b0052) (w 0x34a425a89bf089e 0xc9c72c40278266 0x5c0148efd0742 0x27c6774029809a)))) (q (q (q (w 0x1d443618a5d0a56 0x16fc4fe402b92aa 0x115c2928dc70cde 0x2974015891b08c2) (w 0x24fc49285dd0d86 0x1efa015c90d0c7e 0x5dc76c80f1140a 0xa4015c0010056)) (q (w 0x9c01e8ae50c32 0x34a4414893f18f6 0x42ec801b0266 0x19d2013c001185e) (w 0x16fc48d8a5d00a6 0x2efc39086c306b2 0xcbc2d081790742 0xa6142813300ba))) (q (q (w 0xcb400b8e591df9 0xa1409983a10056 0x20a449f8029127a 0x14dc42e402b8002) (w 0x16fc1ff890d0a62 0x16d42de8d37100a 0x1864015835901ca 0x24fc014844f127a)) (q (w 0x444b88291d7a 0x31ec0c9801b0266 0x42ec8d29004e 0x24aa013c0011ee6) (w 0xbaa014c001013a 0xae181888d047e 0x1ca452880c70151 0x19ac486402f810e))))) (q (q (q (q (w 0xcac0178de3087a 0x116c01587e3094a 0xf46b680290f7e 0x34a463d88c91612) (w 0x1b1434c86c314f6 0x400d813302f2 0x72c018402b804e 0xac49e86190022)) (q (w 0x214c2ee8001007a 0x9c464893f124a 0x6c099817912aa 0xc40f583948023) (w 0x24f430c83050ca2 0x25cc38780110c7e 0x17740bc86c512aa 0x232449f892510a6))) (q (q (w 0x4600d8133004e 0x7e2015ca8f02b1 0x20144208449017e 0xf424487290166) (w 0x10fc48683cb0056 0x1ec3df845b1bc6 0x177415e801100ea 0x24944298d291612)) (q (w 0x401388c9127e 0xc2008c01b0266 0xa43df402b8c32 0xac49e80c11d42) (w 0x214c2ee817912aa 0x4cc464893f124a 0x90447c402983ca 0x24f422d8de3121a)))) (q (q (q (w 0x1d403d805d0f7e 0x23240088ebd0052 0x34a40c98027127e 0x42ec801b0002) (w 0x461780011e9a 0xf12008c0011ee6 0x327433c812b0b4a 0x10a403e84f3089e)) (q (w 0x19fc21384af0aea 0x17144fc80e50d06 0x9e69480011626 0x4400d80011ee6) (w 0x6e61780008023 0x3d843ad8bdf0ac1 0x42014c00f0142 0x10340a6402b8c82))) (q (q (w 0xc63238010805f 0x1f3c097813f0295 0x102400b83f5019a 0x201200bc0790002) (w 0x3ac49f86191446 0x246c00b890d151e 0x31ec00a81d70e52 0x24f44648f6b11fa)) (q (w 0x176401580791a52 0xc40e280190002 0x3d3400040118022 0x602008c011002b) (w 0x5e00880ef035a 0x14140de812518e1 0x155c1c483bd046e 0x32c55881a100a2)))))) (q (q (q (q (q (w 0x4bc04484850902 0x188406684091dea 0x10d40ff402b8e7a 0x15c405e818513f2) (w 0x23c0024031822a 0x44320811b0226 0x24fc53787be8067 0x22448688c9127a)) (q (w 0xac08a8031030a 0x6400880170c7e 0x158201dc0010bb2 0x113a01fc50b00b2) (w 0xfc54140418006 0x1c3c38b8a1b1416 0x1efc42082610726 0x134c26887db030e))) (q (q (w 0x10449f852b004a 0x214c4648a8f1236 0x5c015890d124a 0x42ec80190022) (w 0x246a01dc03b007a 0x3024002802b054a 0x6400880330c82 0x1601d80010bb2)) (q (w 0x42401a804b0341 0x64008800516aa 0x2440458728800b 0x18ec49f402b8022) (w 0x191c013889715ca 0x3072013c805096a 0x134c3a58a1b0126 0x94541893f1082)))) (q (q (q (w 0x71447e8041112e 0x14b403e8493004e 0x232448d880518f6 0x34a4486892510a6) (w 0xac71780850266 0x4400085d9000a 0x8c7b940058032 0x762011c1b5006e)) (q (w 0x18642cc40278812 0x24fc49e895b0fc6 0x2abc2ec80c31236 0x5c31f8023004e) (w 0x140c480790002 0x16f2011c011096e 0x40d681b1078a 0xae00880910116))) (q (q (w 0x36c09c85af05b1 0x24f42b287e28067 0x1764061891b127e 0x6f415c8033155e) (w 0x2b0421f84430072 0x4641eb818d0312 0x431f802b012a 0x214048800500f2)) (q (w 0x16b2011c0110046 0x29c2048af91a52 0x246c3ed80248057 0x6242ec890d10a6) (w 0x29c000802b155e 0x1403c8023007a 0x1824604402b8022 0x214c012403380f2))))) (q (q (q (q (w 0x1e401e87e1121a 0x29c55785d91236 0x8c01580850312 0x1600280110002) (w 0x8e0eb81ad0161 0x20143df80311515 0x3dcc49e88c9121a 0x4013863f0bb2)) (q (w 0x960088005031e 0x2e740928d630a95 0x5d4277814b089e 0x18842048ef501ae) (w 0x9e00b80050022 0x115c000800303fd 0x286c64a402b800a 0x14dc6e3870f07b2))) (q (q (w 0x24fc5af83031572 0x201454787bf0fc6 0x13dc44b88c9121a 0x1422b803d0002) (w 0x9c22780318056 0x17642eb804f0056 0x140c78001004a 0xba00bc0170022)) (q (w 0x2ac7b940259a52 0x44c09f814b004f 0x940eb81470046 0x4400080170c82) (w 0x115c7b94017800a 0x5c0008b550b4a 0x440c580050022 0x6440084017800a)))) (q (q (q (w 0x25a00bc017000a 0x6dc0d681b90712 0x5c048808b035e 0xc7b940238022) (w 0x401380010c7e 0x440c88011000a 0x17640184003800a 0x63c000863f0c82)) (q (w 0x4400b8005010a 0x4400281910032 0xf5c0e2844e802f 0x440118095087e) (w 0x6422b80170006 0x440028191000a 0xe00880050316 0xc10f40058526))) (q (q (w 0x2a840c7819c8023 0x171401082310026 0x20ba009c0030002 0x171440a8823003e) (w 0x9041238a3e802f 0x37d452540218fae 0x2c2c11981330796 0xc166803d0e7a)) (q (w 0x3c401040238812 0x42ec88970fc6 0xb34008801d1346 0x28fa010c0150006) (w 0x9675f87c504c2 0x28e450581d116b9 0x2cac38787170886 0x171407a80250ffa))))))) (q (q (q (q (q (q (w 0x7c3ef4025807a 0xf46fa80250fd2 0xa4c05e80130b8a 0x444d180210002) (w 0x3dcc00e8003059a 0x2b4444840138002 0x1ebc595844308ae 0x98c44c80bd0b8a)) (q (w 0x225c44e82931bde 0x8400080130fa2 0xc16680111346 0x2542bd4013803a) (w 0x214204873d01e6 0x2b74000401f8006 0x9e78f8000804b 0x188c38c81c71b01))) (q (q (w 0x4b4381875d07c2 0x243429582b519de 0xc0008853127e 0x185c02d402b89b6) (w 0xf2c23489a5172a 0x1c425d823f0522 0x28e452682c505d2 0x246c22b8b2b068a)) (q (w 0x3d426d85d90056 0xf400c85dd0002 0x84002808f003e 0x268c00e8013004a) (w 0x3dec00182cd0022 0xb340008c2f0002 0xc00440138006 0x355a010c0130013)))) (q (q (q (w 0xa2012cebf0142 0x8ec014c9550ea2 0xae001840901e6 0xc2401180750bf5) (w 0xac3ef82071242 0xf40108001004a 0x37d400980790c06 0x3b4c00340218022)) (q (w 0x24f448d890d0612 0x17643f1892510a6 0x1401e8df50042 0x4c03c80110002) (w 0x16bc0d4800a800f 0x17cc02382850506 0x20c21f80df0e42 0x195c1e58595172a))) (q (q (w 0x439f8791097a 0x1e40018293007a 0x91c162400b88ae 0x2c4dc855102f6) (w 0x24f472683091ee6 0x8bc00880010fc6 0xc0038293007a 0x3d34022801300f2)) (q (w 0x1e40008c2f0002 0xcc00f40078026 0x2e0038013010a 0x167406a86ef0ec9) (w 0xba40e5862307c2 0xb14385838f08e2 0x3d46338a410612 0x24342a88a4d12e6))))) (q (q (q (q (w 0x1f8c49e8805127e 0x175c3ae87510eaa 0x2c557855f0bb2 0x29c01e8df51e3e) (w 0x1e40008011000a 0x1c0c880130006 0x4c03c801b0026 0x3cc014802c800f)) (q (w 0x2e07f80030812 0x21440888d3317ed 0x3fc00588c314be 0x3cc028800f0002) (w 0x1401e80030812 0x30bc0088019002a 0x3e00182cd0002 0x282c7638f1b1aad))) (q (q (w 0x1ff438787171472 0x1a0a009c5c5060a 0x28bc1ac8d4b19be 0x22442e287f30a5a) (w 0x440028a57111e 0x98466c87ae8043 0x2b74009802104b6 0x400e8005007a)) (q (w 0x64008800f0b8a 0x5c002803c8027 0x440098819192e 0x91c0f340138032) (w 0x33bc3eb875d00fe 0x243449f830509aa 0x3fc022893d1236 0x7461780030002)))) (q (q (q (w 0x3c0008005007a 0xb3400a80110026 0x654495400f8006 0x1401e80ff008a) (w 0x40b58f728027 0x1c00080130006 0x4617800f0022 0xc16680011e9a)) (q (w 0x3c0c38006801f 0x2c8432681ec8023 0x2d72009c0030002 0x3bfc38b8a0b0bb2) (w 0x27f41ac844303c2 0x17140098cdf1a96 0x87c008800100a2 0x4e00c80030526))) (q (q (w 0x1efc48684d5159d 0x225c49e891b127e 0xf4047801f0bb2 0x410f801d000a) (w 0x4c008800f0006 0xb3400780070316 0x2600480058006 0x3e00280790035)) (q (w 0xf410f80090015 0x3c03c80030526 0x9c0008f4d000a 0x243477688048013) (w 0x9c0078045127a 0x1e410f8293007a 0x3d340048003000a 0x1400381890002)))))) (w 0x340038005032e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h78 h80 h95 h103 h115 h117 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3952 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),(R (R Z1875 u39 39) u53 53),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z323 u39 39),Z4032,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1218,Z2097,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z536,Z4121,Z536,Z536⟩,Z1399,Z2268,Z3587⟩,⟨(R u80 Z752 80),Z1539,(R u98 (R u82 Z2587 82) 98),Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3971,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),(R u34 Z1924 34),Z2977⟩,⟨⟨Z363,Z4050,Z363,Z363⟩,Z1260,(R u34 Z2135 34),Z3341⟩,⟨⟨Z562,Z4139,Z562,Z562⟩,Z1426,(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z1654 u95 95) u128 128),Z2691,Z3879⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,(R u55 Z1139 55),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4069,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),(R u123 Z2199 123),Z3460⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3726⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),Z2773,Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4014,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,Z2054,(R u123 Z3106 123)⟩,⟨⟨(R Z483 u2 2),(R Z4091 u115 115),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1343,Z2242,Z3521⟩,⟨(R Z668 u78 78),Z1504,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3773⟩,⟨(R Z966 u115 115),(R u34 Z1802 34),(R u55 Z2862 55),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1048 u53 53),(R u117 (R u103 Z1892 103) 117),(R u123 Z2941 123)⟩,⟨⟨(R u103 Z335 103),Z4036,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1228,Z2111,Z3318⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,Z1404,Z2276,Z3595⟩,⟨(R u80 Z809 80),(R Z1552 u78 78),(R u55 Z2600 55),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3975 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z2992⟩,⟨⟨(R u80 Z384 80),Z4055,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1268,(R u98 Z2151 98),Z3412⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,Z1433,Z2331,Z3649⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R Z2697 u115 115),Z3897⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3996,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1150 u31 31),Z2031,(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨(R u65 Z440 65),(R Z4073 u115 115),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1308 18),(R u123 Z2212 123),Z3465⟩,⟨⟨Z638,Z4166,Z638,Z638⟩,Z1481,Z2363,Z3739⟩,⟨Z917,(R u98 (R Z1745 u66 66) 98),(R u117 Z2783 117),(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4018,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2064,Z3177⟩,⟨⟨Z501,Z4097,Z501,Z501⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3540⟩,⟨(R Z693 u16 16),Z1509,(R u80 Z2476 80),Z3813⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),(R u55 Z2869 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,(R u34 Z1906 34),(R u123 Z2953 123)⟩,⟨⟨(R u103 Z342 103),Z4041,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1235,Z2116,Z3324⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1412,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨(R u80 Z813 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2607 55),Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z3003⟩,⟨⟨Z402,(R Z4059 u115 115),Z402,Z402⟩,Z1277,(R u98 Z2161 98),Z3434⟩,⟨⟨Z615,Z4149,Z615,Z615⟩,Z1439,Z2336,Z3675⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1694 65) 98),(R u117 Z2745 117),Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,(R u103 Z2042 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1323 82),Z2224,Z3491⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),(R Z2378 u78 78),Z3758⟩,⟨Z935,(R Z1769 u39 39),Z2794,Z3923⟩⟩,⟨⟨⟨Z262,Z4023,Z262,Z262⟩,Z1205,Z2077,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z518,Z4101,Z518,Z518⟩,(R u123 Z1376 123),Z2256,Z3559⟩,⟨Z735,Z1515,(R Z2538 u115 115),Z3823⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2904,(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3966,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1070,(R u34 Z1916 34),Z2966⟩,⟨⟨(R u103 Z346 103),Z4046,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1248,(R u34 Z2125 34),Z3333⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,Z1420,Z2311,Z3619⟩,⟨(R u80 Z823 80),Z1643,Z2655,Z3874⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,Z1129,(R u103 Z1997 103),Z3015⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1285,(R Z2192 u47 47),Z3451⟩,⟨⟨Z625,(R Z4154 u115 115),Z625,Z625⟩,Z1447,Z2341,Z3718⟩,⟨(R u82 Z903 82),(R u98 Z1730 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),(R u103 Z2046 103),(R u123 Z3099 123)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R u82 Z1332 82),Z2231,Z3500⟩,⟨Z664,Z1500,Z2435,Z3762⟩,⟨Z949,(R Z1796 u115 115),(R u63 (R u55 Z2824 55) 63),Z3927⟩⟩,⟨⟨⟨Z305,Z4027,Z305,Z305⟩,Z1214,Z2091,Z3222⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R Z1388 u95 95),Z2262,Z3575⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1528,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u82 Z1007 82),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),(R Z3947 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3954 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u103 Z1880 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z330 103),Z4033,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1223,Z2102,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,Z1400,Z2269,Z3589⟩,⟨(R u80 Z755 80),Z1541,(R u55 Z2595 55),Z3849⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3972,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),Z1929,Z2978⟩,⟨⟨Z369,Z4051,Z369,Z369⟩,Z1262,(R u34 Z2137 34),Z3384⟩,⟨⟨Z564,Z4140,Z564,Z564⟩,Z1427,(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),Z1659,Z2692,Z3881⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,(R u55 Z1142 55),Z2011,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4070,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),(R u123 Z2204 123),Z3462⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3733⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),(R Z2776 u53 53),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4015,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,Z2056,Z3111⟩,⟨⟨(R Z484 u2 2),(R Z4092 u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1349,Z2247,Z3524⟩,⟨(R Z669 u78 78),Z1506,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3774⟩,⟨(R Z967 u115 115),(R u34 Z1810 34),(R u55 Z2863 55),(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u103 Z1893 103),(R u123 Z2942 123)⟩,⟨⟨(R u103 Z336 103),Z4037,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1229,Z2112,Z3319⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,Z1406,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨(R u80 Z810 80),Z1606,(R u55 Z2601 55),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R u98 Z1942 98),Z2997⟩,⟨⟨(R u80 Z387 80),Z4056,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1271,(R u98 Z2154 98),Z3417⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,Z1436,Z2332,Z3651⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R u117 Z2732 117),Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3997,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1156,(R u103 Z2039 103),Z3071⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1316 82),(R u123 Z2216 123),Z3467⟩,⟨⟨Z643,Z4167,Z643,Z643⟩,Z1490,Z2367,Z3741⟩,⟨Z922,Z1746,(R u117 Z2787 117),Z3919⟩⟩,⟨⟨⟨Z244,Z4019,Z244,Z244⟩,Z1199,Z2065,Z3195⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4098,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,(R (R Z1366 u31 31) u59 59),Z2253,Z3546⟩,⟨(R Z694 u16 16),Z1510,(R u80 Z2479 80),Z3816⟩,⟨(R u18 Z983 18),(R u34 Z1815 34),Z2897,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3963,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u117 Z1064 117),(R u34 Z1910 34),(R u123 Z2954 123)⟩,⟨⟨Z343,Z4042,Z343,Z343⟩,Z1236,Z2117,Z3325⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,Z1413,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨(R u80 Z820 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2613 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R u103 Z1985 103),Z3004⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1280,Z2166,Z3437⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1440,Z2337,Z3697⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1695 65) 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4005 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z2043 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4081,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1325 82),Z2228,Z3493⟩,⟨Z659,(R (R Z1497 u95 95) u125 125),(R Z2379 u78 78),Z3759⟩,⟨Z937,(R u103 Z1777 103),Z2805,Z3924⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4024,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1210,Z2083,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1381,Z2257,Z3560⟩,⟨(R (R Z745 u16 16) u31 31),Z1516,(R u34 (R u18 Z2551 18) 34),Z3824⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u18 Z1077 18),(R u34 Z1917 34),Z2968⟩,⟨⟨Z347,Z4047,Z347,Z347⟩,Z1251,(R u34 Z2128 34),Z3335⟩,⟨⟨Z557,(R Z4135 u115 115),Z557,Z557⟩,Z1421,Z2320,Z3620⟩,⟨(R u80 (R Z824 u78 78) 80),(R u80 Z1644 80),Z2656,Z3875⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u55 Z1133 55),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3016⟩,⟨⟨(R u1 Z415 1),Z4065,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1286,(R (R Z2193 u47 47) u59 59),Z3452⟩,⟨⟨Z627,(R Z4155 u115 115),Z627,Z627⟩,Z1453,Z2343,Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1731 98),(R (R u117 Z2751 117) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4011,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R u103 Z2047 103),(R u123 Z3100 123)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R u82 Z1334 82),Z2233,Z3506⟩,⟨(R Z665 u78 78),Z1501,Z2446,Z3763⟩,⟨Z951,Z1799,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3929⟩⟩,⟨⟨⟨Z308,(R Z4028 u115 115),Z308,Z308⟩,Z1215,Z2093,Z3223⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1394,Z2265,Z3578⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1530,(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u82 Z1008 82),(R u98 Z1839 98),Z2912,(R Z3948 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3955 u78 78) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R u117 (R u103 Z1881 103) 117),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1226,Z2103,(R Z3229 u128 128)⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1401,Z2270,Z3591⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1547 u78 78),Z2597,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2990⟩,⟨⟨(R Z378 u16 16),Z4052,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1264,(R u98 Z2145 98),Z3395⟩,⟨⟨Z565,(R Z4141 u115 115),Z565,Z565⟩,Z1428,Z2329,Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R Z2695 u115 115),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3992,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 Z1145 55),Z2026,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4071,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),(R u123 Z2210 123),Z3463⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,Z1478,Z2358,Z3735⟩,⟨(R u82 Z914 82),(R u98 Z1740 98),(R u117 Z2781 117),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,Z2057,Z3117⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1355,Z2249,Z3525⟩,⟨Z670,Z1507,(R (R Z2461 u16 16) u64 64),Z3794⟩,⟨Z970,(R u34 Z1811 34),(R u55 Z2865 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3960 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u117 Z1053 117),(R u117 (R u103 Z1894 103) 117),Z2947⟩,⟨⟨Z340,Z4039,Z340,Z340⟩,Z1231,Z2114,Z3321⟩,⟨⟨Z545,(R Z4127 u115 115),Z545,Z545⟩,Z1407,(R Z2298 u47 47),Z3613⟩,⟨(R u80 Z811 80),Z1617,Z2604,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),(R u98 Z1943 98),Z2998⟩,⟨⟨Z395,Z4057,Z395,Z395⟩,Z1273,(R u98 Z2157 98),Z3424⟩,⟨⟨(R Z588 u16 16),Z4147,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1437,Z2333,Z3661⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1689 65) 98),(R u117 Z2733 117),Z3900⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3998,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1158,(R u103 Z2040 103),Z3087⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3488⟩,⟨Z656,(R Z1494 u95 95),Z2369,Z3745⟩,⟨Z926,Z1754,(R u117 Z2788 117),Z3921⟩⟩,⟨⟨⟨Z249,Z4020,Z249,Z249⟩,Z1200,Z2070,Z3196⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),Z2254,Z3553⟩,⟨(R Z695 u16 16),Z1513,(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u18 Z986 18),(R u98 Z1826 98),Z2898,(R Z3940 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1065 117),(R u34 Z1911 34),(R Z2963 u125 125)⟩,⟨⟨(R u103 Z344 103),Z4043,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1242,(R u34 Z2119 34),Z3327⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,Z1414,Z2307,Z3617⟩,⟨(R u80 Z821 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2647,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),(R u103 Z1988 103),Z3010⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,Z2170,Z3439⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1442,Z2338,Z3704⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1719 34),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4006 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),(R u103 Z2044 103),(R Z3095 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2229,Z3495⟩,⟨Z660,(R Z1498 u125 125),(R Z2380 u78 78),Z3760⟩,⟨Z940,(R u103 Z1779 103),(R u63 (R u55 Z2811 55) 63),Z3925⟩⟩,⟨⟨⟨Z300,Z4025,Z300,Z300⟩,Z1212,Z2086,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R u123 Z1383 123),Z2258,Z3572⟩,⟨(R (R Z746 u16 16) u47 47),Z1520,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3968,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),(R u34 Z1918 34),Z2971⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1254,(R u34 Z2131 34),Z3337⟩,⟨⟨Z558,Z4137,Z558,Z558⟩,Z1423,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u80 (R Z825 u78 78) 80),(R u80 Z1646 80),Z2670,Z3876⟩⟩,⟨⟨⟨Z147,Z3986,Z147,Z147⟩,Z1135,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4066,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,(R (R Z2195 u47 47) u59 59),Z3456⟩,⟨⟨Z628,(R Z4156 u115 115),Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),Z2345,Z3722⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,Z2051,(R u123 Z3101 123)⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,Z1337,Z2235,Z3510⟩,⟨(R Z666 u78 78),Z1502,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z960,(R u34 Z1800 34),Z2859,Z3930⟩⟩,⟨⟨⟨Z314,Z4030,Z314,Z314⟩,Z1216,Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z530,(R Z4118 u115 115),Z530,Z530⟩,Z1395,Z2266,Z3579⟩,⟨(R (R Z750 u31 31) u47 47),Z1533,(R u98 (R u82 Z2583 82) 98),Z3840⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2922,(R Z3950 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3957 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u53 53),(R u117 Z1886 117),(R u123 Z2940 123)⟩,⟨⟨(R u103 Z333 103),Z4035,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1227,Z2109,Z3317⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,Z1403,Z2274,Z3593⟩,⟨(R u80 Z808 80),(R Z1551 u78 78),Z2598,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2991⟩,⟨⟨(R Z379 u16 16),Z4054,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1267,(R u98 Z2148 98),Z3399⟩,⟨⟨Z575,(R Z4142 u115 115),Z575,Z575⟩,Z1432,Z2330,Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R Z2696 u115 115),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3995,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u55 Z1148 55),Z2028,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),Z2211,Z3464⟩,⟨⟨Z634,Z4165,Z634,Z634⟩,Z1479,Z2361,Z3737⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),(R u117 Z2782 117),Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4017,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,Z2063,(R Z3123 u128 128)⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,(R (R Z1363 u31 31) u59 59),Z2250,Z3536⟩,⟨(R Z692 u16 16),Z1508,(R u80 Z2474 80),Z3800⟩,⟨(R u18 Z971 18),(R u34 Z1812 34),(R u55 Z2866 55),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1058 117),(R u117 Z1898 117),(R u123 Z2952 123)⟩,⟨⟨(R u103 Z341 103),Z4040,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1234,Z2115,Z3323⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1410,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨(R u80 Z812 80),(R (R Z1628 u31 31) u64 64),(R u55 Z2606 55),Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),(R u98 Z1948 98),Z3001⟩,⟨⟨(R u80 Z399 80),Z4058,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1274,(R u98 Z2160 98),Z3432⟩,⟨⟨(R Z590 u16 16),Z4148,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1438,Z2335,Z3670⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1692 65) 98),(R u117 Z2736 117),Z3901⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3999,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1161,(R u103 Z2041 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1322 82),Z2223,Z3489⟩,⟨Z657,(R (R Z1495 u95 95) u125 125),(R Z2377 u78 78),Z3756⟩,⟨Z934,Z1766,Z2793,Z3922⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z1202,Z2076,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z513,Z4100,Z513,Z513⟩,(R u123 Z1371 123),Z2255,Z3555⟩,⟨Z724,Z1514,(R Z2511 u53 53),Z3820⟩,⟨Z995,(R u98 Z1827 98),Z2901,(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1069 117),(R u34 Z1912 34),Z2965⟩,⟨⟨(R u103 Z345 103),(R Z4044 u115 115),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1247,(R u34 Z2122 34),Z3328⟩,⟨⟨Z555,Z4133,Z555,Z555⟩,Z1418,Z2309,Z3618⟩,⟨(R u80 Z822 80),(R (R Z1632 u16 16) u64 64),Z2652,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u103 Z1991 103),Z3013⟩,⟨⟨(R u1 Z411 1),Z4063,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1283,(R (R Z2191 u47 47) u59 59),Z3445⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,Z1444,Z2339,Z3716⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2749 117) u119 119),Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),(R u103 Z2045 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),Z2230,Z3496⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),(R Z2381 u78 78),Z3761⟩,⟨Z948,(R u103 Z1790 103),(R u63 (R u55 Z2815 55) 63),Z3926⟩⟩,⟨⟨⟨Z302,Z4026,Z302,Z302⟩,Z1213,Z2088,Z3221⟩,⟨⟨Z524,Z4115,Z524,Z524⟩,(R u123 Z1387 123),Z2261,Z3574⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1527,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),(R Z3946 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),(R u34 Z1922 34),Z2972⟩,⟨⟨Z356,Z4049,Z356,Z356⟩,Z1259,(R u34 Z2132 34),Z3339⟩,⟨⟨Z560,Z4138,Z560,Z560⟩,Z1425,(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R u80 (R Z827 u78 78) 80),(R u80 Z1649 80),Z2690,Z3878⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,(R u55 Z1136 55),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4068,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),(R (R Z2196 u47 47) u59 59),Z3458⟩,⟨⟨Z630,(R Z4157 u115 115),Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),Z2351,Z3724⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),Z2753,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4013,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2053,(R u123 Z3105 123)⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,Z1341,Z2240,Z3512⟩,⟨(R Z667 u78 78),Z1503,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3767⟩,⟨(R Z965 u115 115),(R u34 Z1801 34),(R u55 Z2860 55),Z3931⟩⟩,⟨⟨⟨Z317,Z4031,Z317,Z317⟩,Z1217,Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1398,Z2267,Z3582⟩,⟨(R u80 Z751 80),Z1535,(R u98 (R u82 Z2586 82) 98),Z3841⟩,⟨(R u82 Z1011 82),Z1852,(R (R Z2933 u59 59) u61 61),(R Z3951 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
