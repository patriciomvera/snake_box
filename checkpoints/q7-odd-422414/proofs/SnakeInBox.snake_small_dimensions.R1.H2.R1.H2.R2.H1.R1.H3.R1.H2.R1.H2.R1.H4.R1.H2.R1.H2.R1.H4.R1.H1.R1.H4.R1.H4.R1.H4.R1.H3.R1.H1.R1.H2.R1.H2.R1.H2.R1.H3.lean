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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351656640566) (lf 90119) (lf 90119)) (lf 12684992683) (lf 62128917192777) (lf 1121530463204868280)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3424567)) (node (lf 7896026205551422750854) (lf 1531963) (lf 9298167940976811344076) (lf 3482023)) (node (lf 417827) (lf 1876169) (lf 7584194641) (lf 13087522846))) (node (node (node (lf 1543626759) (lf 13087801408) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 1728595) (lf 3162371)) (node (node (lf 1812127763) (lf 16643981414) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 119311441666201) (lf 3506497)) (node (lf 10671579275) (lf 35738222026797) (lf 958565) (lf 3219847)) (node (lf 1026919682631073954) (lf 5973352521) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 900803498022609030) (lf 15033983072) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446929) (lf 8929188018558074372242) (lf 3277077)) (node (lf 1243039680132456466) (lf 828762948696850582) (lf 120410684874907) (lf 3342675)) (node (lf 1548443) (lf 12953559221) (lf 66527500754985) (lf 117657408552976)) (node (lf 7046766631) (lf 14698520779) (lf 112434676543674628493180980) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 14362132566) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 16443482325) (lf 3309861)) (node (lf 47830836371463) (lf 94300641436780481642561560) (lf 123709890978005) (lf 3440993)) (node (lf 12953313433) (lf 106115490054320) (lf 13429734148748914294828) (lf 117657945423896)) (node (lf 102816082665643) (lf 15906480331) (lf 1990839) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 15101206733) (lf 1711436585663037532)) (node (node (lf 6420178585566483398790) (lf 835685) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1482805) (lf 66526426882073) (lf 3277113)) (node (lf 10330573028832560988168) (lf 1414163272302936090) (lf 193520556802136) (lf 3506547)) (node (lf 1466531) (lf 1026937276964864194) (lf 7583965233) (lf 10604027934))) (node (node (node (lf 4765048839) (lf 12885729344) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 50033618214931) (lf 3285391)) (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 136904298930377) (lf 3195205)) (node (lf 14698111123) (lf 68723839311925) (lf 2007269) (lf 3441021)) (node (lf 30239724199943) (lf 5973286921) (lf 16443662547) (lf 1597603))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 106114751783081) (lf 5973385299) (lf 3522841)) (node (lf 14295441557) (lf 35737953558569) (lf 990912328639266970) (lf 3490135)) (node (lf 1302559) (lf 16980123837) (lf 132506789159081) (lf 131951059927056)) (node (lf 7046766601) (lf 14698504331) (lf 139104664576181) (lf 16912769148))) (node (node (node (lf 17043571204107) (lf 138552827412566) (lf 17043571204107) (lf 17043571204107)) (lf 63225610002451) (lf 12617969311018801217558) (lf 3309867)) (node (lf 118207768879251) (lf 106115288719529) (lf 139103053766869) (lf 3162467)) (node (lf 1253521) (lf 680003) (lf 16980484301) (lf 10201382936)) (node (lf 12550791339) (lf 15906611405) (lf 66528305946681) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 3288719399) (lf 16174948553) (lf 139104664527037)) (node (node (lf 10035389090457605750792) (lf 16241279077) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852204085) (lf 66526963769369) (lf 3440955)) (node (lf 50029859659795) (lf 102816351084699) (lf 15101305041) (lf 3252619)) (node (lf 1417379) (lf 14430052551) (lf 132506990739664) (lf 133051511095326))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 120410953392339) (lf 3449251)) (node (lf 10403111059) (lf 11437233557518980268054) (lf 9150593986187843141784) (lf 3342661)) (node (lf 102815008776339) (lf 106115557187757) (lf 7047274535) (lf 83572547584016)) (node (lf 100617059377319) (lf 15638012103) (lf 16309313715) (lf 14631067738))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 7852466261) (lf 3440927)) (node (lf 30238247673875) (lf 66524279136281) (lf 53332555817037) (lf 3391835)) (node (lf 157232243326990) (lf 1581121) (lf 15906463915) (lf 86871619387416)) (node (lf 15637749927) (lf 6241755211) (lf 139104664330421) (lf 11677491246))) (node (node (node (lf 9731956875) (lf 14630568026) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 14564384967) (lf 3211569)) (node (lf 118207768879239) (lf 136901614280857) (lf 16980353243) (lf 3211625)) (node (lf 1843345) (lf 1728707) (lf 139104396091565) (lf 138548666662936)) (node (lf 1417261) (lf 14027382927) (lf 13872496542763149099064) (lf 117659958689846)))) (node (node (node (node (lf 873787397950750854) (lf 133053390143546) (lf 873787397950750854) (lf 873787397950750854)) (lf 3154436111) (lf 132506252353741) (lf 139104597278908)) (node (node (lf 14027202705) (lf 16912449637) (lf 14027202705) (lf 14027202705)) (lf 12685058227) (lf 119311441764505) (lf 3350935)) (node (lf 50031738707987) (lf 846779546229620890) (lf 1089996469384528034) (lf 3449251)) (node (lf 1876137) (lf 1646665) (lf 1990771) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 120410953375891) (lf 3383707)) (node (lf 14161240211) (lf 1396146124410372118) (lf 1558296054712582170) (lf 3162443)) (node (lf 120409073901723) (lf 139100906021045) (lf 6912794663) (lf 100065222246416)) (node (lf 783718705347707014) (lf 15638143177) (lf 66528306159701) (lf 1335398))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 132504104607889) (lf 14832804051) (lf 3178789)) (node (lf 47832447000599) (lf 66524816023593) (lf 68725987057749) (lf 3244381)) (node (lf 1302681) (lf 175926222979120) (lf 129757540335786) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 2040051) (lf 123156980039726))) (node (node (node (lf 11745239183) (lf 138553095848026) (lf 11745239183) (lf 11745239183)) (lf 102816619585683) (lf 972895731106496662) (lf 3309875)) (node (lf 118208171532423) (lf 136901614182553) (lf 15101305037) (lf 3309933)) (node (lf 15101075609) (lf 1646787) (lf 843823) (lf 100066161770526)) (node (lf 7315267629) (lf 13960265870) (lf 16712016089) (lf 15369420854))))) (node (node (node (node (node (lf 155659) (lf 138550679928886) (lf 155659) (lf 155659)) (lf 15906218155) (lf 53331750363153) (lf 2072701)) (node (node (lf 10671480967) (lf 133055940280416) (lf 10671480967) (lf 10671480967)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3506487)) (node (lf 1253401) (lf 33539064487963) (lf 1843297) (lf 3359091)) (node (lf 811043) (lf 1745101) (lf 7584194609) (lf 117658348077086))) (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 50033618231379) (lf 3187075)) (node (node (lf 3422740499) (lf 16912449638) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 136904298930389) (lf 3522881)) (node (lf 12550660251) (lf 68723839311931) (lf 1876195) (lf 3375485)) (node (lf 1368103) (lf 7047094345) (lf 1666395641519685682) (lf 12885426211))) (node (node (node (lf 900812294115631238) (lf 1876163) (lf 900812294115631238) (lf 900812294115631238)) (lf 91882494582086001678942224) (lf 8929206032956583854226) (lf 3375385)) (node (lf 10268876947) (lf 1515577) (lf 120960977617098) (lf 3359063)) (node (lf 1810587) (lf 139101174472885) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 3825606697) (lf 1679563) (lf 112434676557187076642734132) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 131955757547606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610018867) (lf 9003002018649834406036) (lf 3326245)) (node (lf 47832447049751) (lf 106115288719541) (lf 123709890977997) (lf 3490145)) (node (lf 15100797081) (lf 1597507) (lf 16980517101) (lf 119856968712216)) (node (lf 11745468587) (lf 13758980237) (lf 1761463) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 16174948557) (lf 1711436585663037500)) (node (node (lf 44533509398537) (lf 1876070) (lf 44533509398537) (lf 44533509398537)) (lf 3825639475) (lf 66526963769429) (lf 3326265)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 193520556802128) (lf 3539315)) (node (lf 1859747) (lf 1630279) (lf 132507057856721) (lf 15369224222))) (node (node (node (lf 11208302727) (lf 15369502784) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 63228026183699) (lf 3293443)) (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 123709622395033) (lf 3227973)) (node (lf 12550627467) (lf 68723839311917) (lf 7047274595) (lf 3506557)) (node (lf 56628540203047) (lf 7047028745) (lf 16443662515) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 16107724912) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 6241820755) (lf 3244315)) (node (lf 117110136316053) (lf 35737953558553) (lf 120410617757850) (lf 3539287)) (node (lf 1288046537603203086) (lf 16980091061) (lf 1117020815994978472) (lf 133050571571216)) (node (lf 11879653543) (lf 1663115) (lf 134706483601589) (lf 100067235512366))) (node (node (node (lf 17043571204103) (lf 123159932829786) (lf 17043571204103) (lf 17043571204103)) (lf 92487031301390908245950482) (lf 1540279456911474710) (lf 3326251)) (node (lf 87421443301511) (lf 101717107875993) (lf 14832853205) (lf 3195235)) (node (lf 1581209) (lf 811075) (lf 16980484269) (lf 131951596797976)) (node (lf 11745452171) (lf 15906480269) (lf 1693419988130267224) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 15369453626) (lf 1597579) (lf 1597579)) (lf 3288719375) (lf 14027399313) (lf 139104127525053)) (node (node (lf 9731956873) (lf 16242221170) (lf 9731956873) (lf 9731956873)) (lf 7852236853) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 32437673615371) (lf 103366643826858) (lf 15101272273) (lf 3375481)) (node (lf 1482915) (lf 13490512007) (lf 132506990739632) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 118211795902611) (lf 3482023)) (node (lf 12013723795) (lf 1396146674501828646) (lf 1794139) (lf 3162439)) (node (lf 120407194820755) (lf 12953559227) (lf 57731273252903) (lf 86871082516496)) (node (lf 96218610196615) (lf 13490512009) (lf 1099011914909499570) (lf 15033172003))) (node (node (node (lf 5033517067) (lf 16644595832) (lf 5033517067) (lf 5033517067)) (lf 132504104607917) (lf 6241820693) (lf 3473695)) (node (lf 17044108140551) (lf 35737953542169) (lf 68725987057755) (lf 3440987)) (node (lf 10671579287) (lf 35738222010417) (lf 15235375275) (lf 10939990040)) (node (lf 12416589993) (lf 7315497035) (lf 9298276040563618513076) (lf 13087653934))) (node (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 14430134471) (lf 3162419)) (node (lf 100615985488019) (lf 106115288604825) (lf 139103322218709) (lf 3309929)) (node (lf 1843393) (lf 1859779) (lf 9298240007367613317292) (lf 10603487262)) (node (lf 3288703019) (lf 13624729743) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 11142049619144025096206) (lf 132506252353737) (lf 139104060407996)) (node (node (lf 1204243) (lf 16913309820) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 123709622509769) (lf 3375425)) (node (lf 50031738707979) (lf 102816283967642) (lf 827491) (lf 3506553)) (node (lf 1482925) (lf 5436416071) (lf 64329148555315) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 133605361344659) (lf 3211529)) (node (lf 14161436819) (lf 12416639155) (lf 1558295504352788506) (lf 3342667)) (node (lf 120409073868947) (lf 12685107373) (lf 1908841) (lf 102264245534736)) (node (lf 819747502366670982) (lf 8560262142083443769480) (lf 68727597867093) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (lf 7084346957107568115856) (lf 16443416787) (lf 3195173)) (node (lf 30238650327059) (lf 66524816023577) (lf 68725987057741) (lf 3318163)) (node (lf 1302673) (lf 106115557171377) (lf 15839346858) (lf 105563317338136)) (node (lf 1400875) (lf 6241755149) (lf 2040023) (lf 11677769774))) (node (node (node (lf 96217938911371) (lf 15033213024) (lf 96217938911371) (lf 96217938911371)) (lf 133603213631667) (lf 1777753) (lf 3326259)) (node (lf 118209782210711) (lf 9150449853405433594008) (lf 16980386013) (lf 3342701)) (node (lf 15101075601) (lf 1679555) (lf 201218144911406) (lf 102265185058846)) (node (lf 4094009357) (lf 13557612686) (lf 16712016057) (lf 12214648886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 62128917192721) (lf 68727329366077)) (node (node (lf 11745222791) (lf 136354475212896) (lf 11745222791) (lf 11745222791)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3522871)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 53332555800657) (lf 3391859)) (node (lf 1368227) (lf 1876173) (lf 7584161873) (lf 119857371365406))) (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 63228026200147) (lf 3227907)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 123709622493337) (lf 3547567)) (node (lf 14698143899) (lf 68723570860085) (lf 1908965) (lf 3391869)) (node (lf 30239724216359) (lf 5436416009) (lf 1666395090623021106) (lf 12886237248))) (node (node (node (lf 900812294652559497) (lf 835651) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751783085) (lf 8929206034056095482002) (lf 3424537)) (node (lf 117108257235091) (lf 35737953558581) (lf 120960977617050) (lf 3408215)) (node (lf 1810621) (lf 12953559213) (lf 136905372803273) (lf 123154966773776)) (node (lf 7046832169) (lf 14698520779) (lf 139104933028083) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 1761367) (lf 3162407)) (node (lf 87421443301523) (lf 101717107974297) (lf 139103322218715) (lf 3514795)) (node (lf 15100797073) (lf 581699) (lf 16175177933) (lf 123155503644696)) (node (lf 12550774955) (lf 14832771277) (lf 136355683942582) (lf 136351119769646)))) (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 14027432081) (lf 1711436585662906428)) (node (node (lf 10035244958226898321416) (lf 16107044965) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094074931) (lf 66526426865689) (lf 3359035)) (node (lf 1269787) (lf 103916399648939) (lf 193520556769360) (lf 3309941)) (node (lf 368681) (lf 56630687883271) (lf 132507057856689) (lf 10604036126))) (node (node (node (lf 13355786375) (lf 12885737536) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 102157552558725185994768402) (lf 3326211)) (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 31339772698647) (lf 136904298930329) (lf 3260741)) (node (lf 14698111115) (lf 11658900734477227950124) (lf 57731273482279) (lf 3539325)) (node (lf 56628540137479) (lf 14027399367) (lf 134706483716307) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 16241279043) (lf 5033287691) (lf 5033287691)) (lf 106114751783057) (lf 7852433491) (lf 3359007)) (node (lf 1237015) (lf 66524816023607) (lf 1810525) (lf 3293529)) (node (lf 157232243359766) (lf 16980091053) (lf 15906660555) (lf 136349106503696)) (node (lf 12416524455) (lf 14698504331) (lf 139104933028053) (lf 102266258800686))) (node (node (node (lf 25840603766799) (lf 14630559834) (lf 25840603766799) (lf 25840603766799)) (lf 92487031319405306755432466) (lf 1540279456911376406) (lf 3359023)) (node (lf 100615985504407) (lf 106115288703129) (lf 139103053766861) (lf 3309923)) (node (lf 1843353) (lf 1630403) (lf 15906480301) (lf 133051108442136)) (node (lf 12550758539) (lf 14027415751) (lf 1693419988130267192) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 12483084346) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 16175079633) (lf 139104597410012)) (node (node (lf 11879456911) (lf 16643981413) (lf 11879456911) (lf 11879456911)) (lf 7852171285) (lf 123709622509781) (lf 3522875)) (node (lf 50029859659787) (lf 103366643826842) (lf 123709823844560) (lf 3408249)) (node (lf 1417385) (lf 14430036103) (lf 132506990543024) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 133605361361107) (lf 3514795)) (node (lf 14161207443) (lf 1396146674501828630) (lf 1558296054712647754) (lf 3293511)) (node (lf 102815008776331) (lf 139101174472891) (lf 6913024071) (lf 10939924496)) (node (lf 100616656707719) (lf 14564335817) (lf 2007157) (lf 15033720928))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 132504104607913) (lf 7852433429) (lf 3490079)) (node (lf 30238650343447) (lf 66524816023605) (lf 68725718605909) (lf 3490139)) (node (lf 10671579279) (lf 175926223011896) (lf 15839543498) (lf 95667712540696)) (node (lf 15637815465) (lf 6241787981) (lf 9150688575524852891828) (lf 117659421818926))) (node (node (node (lf 9731956871) (lf 133055537627226) (lf 9731956871) (lf 9731956871)) (lf 133603213615283) (lf 118211661586583) (lf 3227955)) (node (lf 118208171532435) (lf 136902151184553) (lf 15101305045) (lf 3342697)) (node (lf 12953264273) (lf 630857) (lf 925799) (lf 10940039198)) (node (lf 4094009387) (lf 13960298694) (lf 16712114409) (lf 123157516910646)))) (node (node (node (node (lf 1006706695) (lf 138550948364346) (lf 1006706695) (lf 1006706695)) (lf 97318524510375) (lf 132505178546321) (lf 1139544861982818492)) (node (node (lf 1812111379) (lf 16107044966) (lf 1812111379) (lf 1812111379)) (lf 16443154611) (lf 136904298930391) (lf 3408193)) (node (lf 10404369013426299748362) (lf 1548349) (lf 860261) (lf 3539321)) (node (lf 1876141) (lf 5973286983) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 1122313) (lf 14631329882) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 8929206034056162730178) (lf 3457297)) (node (lf 7748434236364146507923) (lf 12416639143) (lf 121510733439179) (lf 3211601)) (node (lf 120409073868939) (lf 139100906021037) (lf 66528037642343) (lf 105562780467216)) (node (lf 1384489) (lf 1663051) (lf 68727597867061) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 14362124374) (lf 11476885643) (lf 11476885643)) (lf 8855234388183685070992) (lf 14832836821) (lf 3227941)) (node (lf 47830836371475) (lf 66524279021593) (lf 12839366271999406669900) (lf 3375457)) (node (lf 1581215) (lf 12953559225) (lf 15168258218) (lf 10201096216)) (node (lf 10994466657705893576714) (lf 14027432139) (lf 2039991) (lf 15369355310))) (node (node (node (lf 10671480971) (lf 15369764960) (lf 10671480971) (lf 10671480971)) (lf 133603213598867) (lf 53332287348821) (lf 3359031)) (node (lf 118209782145159) (lf 9150418326558640242840) (lf 16980353237) (lf 3211631)) (node (lf 319523) (lf 1679561) (lf 1974385) (lf 105563719991326)) (node (lf 7315365933) (lf 1712209) (lf 136905641238745) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 12396716465226405969936) (lf 68727329235005)) (node (node (lf 11745353871) (lf 138553498501216) (lf 11745353871) (lf 11745353871)) (lf 8929061901273685835922) (lf 48934106505241) (lf 3211577)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 1585320401323098192) (lf 3424627)) (node (lf 1400995) (lf 1876181) (lf 7584161841) (lf 123155906297886))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 96768768688270) (lf 63228026216531) (lf 3260675)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 136903762026649) (lf 3178821)) (node (lf 12550627475) (lf 68723570860077) (lf 1941733) (lf 3416479)) (node (lf 56628540153895) (lf 7047159881) (lf 16443662563) (lf 1335363))) (node (node (node (lf 2885787659) (lf 1597542) (lf 2885787659) (lf 2885787659)) (lf 132503030849709) (lf 1744981) (lf 3490073)) (node (lf 12147957909) (lf 66524279136309) (lf 120960977551514) (lf 3424599)) (node (lf 990895282450497676) (lf 139101174472877) (lf 136905372803241) (lf 9664512016)) (node (lf 3825541129) (lf 1794251) (lf 139104664576213) (lf 16912449571))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 1540279456911474758) (lf 3244331)) (node (lf 100615582834835) (lf 136901614297269) (lf 15101305051) (lf 3539297)) (node (lf 15101075615) (lf 614467) (lf 16175177901) (lf 15369175064)) (node (lf 102816082649227) (lf 15906513101) (lf 2039929) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 15101206729) (lf 1711436585126035516)) (node (node (lf 10035389090457605750796) (lf 16108003440) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852171315) (lf 66526963769417) (lf 3391803)) (node (lf 32437673615379) (lf 103916399583387) (lf 15101305049) (lf 3342709)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 132507057660081) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 131954281152576) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 102158438002440724053245970) (lf 3350935)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 30239992635415) (lf 136903761928345) (lf 3293509)) (node (lf 14698373275) (lf 106115557187765) (lf 7047274567) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 16309313747) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 16241942642) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 6241853525) (lf 3408159)) (node (lf 17044108140563) (lf 66524279136297) (lf 53332555817045) (lf 3359067)) (node (lf 157232243359758) (lf 9298023808194401697964) (lf 15906660523) (lf 138548129792016)) (node (lf 11342766217) (lf 5436448843) (lf 139104933028021) (lf 105564793733166))) (node (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 102816619602099) (lf 1540278906820018198) (lf 3457327)) (node (lf 100615582834823) (lf 136902151184565) (lf 14832853197) (lf 3342691)) (node (lf 1581201) (lf 1663171) (lf 139104396091597) (lf 136349643374616)) (node (lf 6862972516324592599178) (lf 14027415695) (lf 1693419988130136120) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 3154468879) (lf 16174948497) (lf 139104597409980)) (node (node (lf 114910844559501) (lf 16644874360) (lf 114910844559501) (lf 114910844559501)) (lf 12416622771) (lf 136903762043093) (lf 3277117)) (node (lf 50031738740763) (lf 103366643761306) (lf 13060754226330580041762) (lf 3424633)) (node (lf 1482921) (lf 963880284776317062) (lf 132506722107568) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 133605361377491) (lf 3547567)) (node (lf 12013756563) (lf 1396146674501730326) (lf 1558296054712647706) (lf 3342663)) (node (lf 120407194820747) (lf 12685107381) (lf 6913024039) (lf 95667175669776)) (node (lf 100617059360903) (lf 15638077641) (lf 68727597867123) (lf 835619))) (node (node (node (lf 10403045515) (lf 16913031292) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 14564368595) (lf 3522847)) (node (lf 47830836387863) (lf 35737953443865) (lf 68725718605901) (lf 3539291)) (node (lf 87421510402190) (lf 175926223011888) (lf 15839543466) (lf 100065759117336)) (node (lf 15637881001) (lf 7315529805) (lf 9298262528114529304756) (lf 119858445107246))) (node (node (node (lf 10671497359) (lf 136354072559706) (lf 10671497359) (lf 10671497359)) (lf 133602810945683) (lf 14430134423) (lf 3277107)) (node (lf 100615985488007) (lf 136902151184537) (lf 139103322218701) (lf 3244397)) (node (lf 15100747921) (lf 11953940565911115726914) (lf 925743) (lf 95668115193886)) (node (lf 7315234859) (lf 13960298638) (lf 16712114361) (lf 12214640694)))) (node (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (lf 97318524510351) (lf 8855446076609772716176) (lf 1139544861982818492)) (node (node (lf 3422724115) (lf 16241279078) (lf 3422724115) (lf 3422724115)) (lf 12685090997) (lf 136903762043081) (lf 3440961)) (node (lf 10671579283) (lf 35738222026805) (lf 893029) (lf 3187075)) (node (lf 1876149) (lf 7047028807) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 15033172035) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446953) (lf 8043744303020015894674) (lf 3178773)) (node (lf 1220629) (lf 100617327796375) (lf 121510733439131) (lf 3162451)) (node (lf 8043618172539877081226) (lf 16980091067) (lf 66527500755017) (lf 13087408144)) (node (lf 3288670247) (lf 1486229663507824650) (lf 112434528969722038816768052) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 15369683030) (lf 13624369291) (lf 13624369291)) (lf 8855301943827363070096) (lf 16443449557) (lf 3260709)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 12839492374438441812044) (lf 3408225)) (node (lf 1843359) (lf 12953559217) (lf 1941613) (lf 13087473688)) (node (lf 10994520700901422022666) (lf 14832738507) (lf 1990871) (lf 11677777966))) (node (node (node (lf 11745222795) (lf 15033221216) (lf 11745222795) (lf 11745222795)) (lf 6863008549520194945170) (lf 48934106603545) (lf 3408183)) (node (lf 7895918115861830975622) (lf 9150449853405433495704) (lf 16980353229) (lf 3285391)) (node (lf 352291) (lf 1745097) (lf 7584194665) (lf 10603749406)) (node (lf 11879686315) (lf 53331750395921) (lf 136904835801273) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de11b82410f9d 0x8dc39b82350e79 0x1f7c03c8746846f 0xe2239bc5750aee) (w 0xeb41fb48b1876a 0x15dc3ef48b387f6 0x15e43f048b5913a 0x193245ac8b50aea)) (q (w 0x22e634d88b78e5e 0x12443b448bb829a 0x22fe397869a917b 0x534460c8b906ad) (w 0x2204248876a9187 0x45c0a648c5914e 0x21dc3c9881b118f 0x232e02c80889193))) (q (q (w 0x1a8a466c0b10629 0x233e1ac86a38c6e 0x22f645088bd10fd 0x19541ac86350d41) (w 0x234e38c871691a3 0xd642f688d58d3e 0x236608b880e91af 0xe2246dc57510fd)) (q (w 0x1cbc33644a18942 0x237638c86e08cdb 0x17bc28688df8e2e 0x238e2ba878c91c3) (w 0x2052472c53d0bd5 0x1b72473c871022e 0x15d43c748e9916e 0x23b6397871291d7)))) (q (q (q (w 0x1432477c72f0db9 0x15d445348f191d2 0x1a36397868c91e7 0x23d644e84050e8d) (w 0x1cce3c784050e65 0x63c35786db0cc1 0x23541ac48f786ee 0x23c40a648f98bde)) (q (w 0x236e46d888091f7 0x19f247ec57510c1 0xf1c26148ed91da 0xdbc1b9855491ff) (w 0x240e21b84c29203 0xfe4482c3dd1161 0x10342098388920f 0x242636e850c8827))) (q (q (w 0x229c485c5751141 0x243e31b8656921b 0x8aa488c117029e 0x15d4438491383d2) (w 0x43418b491590e6 0x246613d8312922f 0x246e33787010ca5 0x231a48ec38b07f5)) (q (w 0x15d440b491f81c6 0x10142864921902a 0x20bc2ba882c9247 0x249e08b814e924b) (w 0x1d82483c90707f5 0x120c248892982b2 0x9f400c492b8a1a 0x1c7c339492d8312))))) (q (q (q (q (w 0x63c13586590ce7 0x24c607d8156925f 0x152a499c2cd0565 0x102c1c449358762) (w 0x3540a84937875a 0x80410186169273 0x24f6346869a9277 0x24fe1918355060a)) (q (w 0x16424a0c65102a1 0x10542c849438ac6 0x1b6438886aa928b 0x252626e894786ee) (w 0x5424a5c5630aa9 0x6824a6c3571172 0x1c9c36f494f85da 0x254e28589518e4a))) (q (q (w 0x255641c87ad0031 0x1b8a4abc0870f95 0x256e35089598dca 0x18c4340495d8a16) (w 0x142a4afc2b70c63 0x1c9c34e496191d2 0x25961ab89638e4a 0x259e094812d0031)) (q (w 0x1b744b4c72f0d9d 0x25b631a869292d7 0x193c347c7270d1d 0x25b64b686d492df) (w 0x20243d089671019 0x20f43d8801892e3 0x4bc093812b0f63 0x215c00c497192e2)))) (q (q (q (w 0x1e9400c49738f92 0x210400c47a59042 0x1e8400c47b58f6a 0x13cc1c447a19012) (w 0xbcc4a7497589ee 0x126624c84a0929f 0x19ba250c95b06ad 0x1f43da46338c66)) (q (w 0x25de20483888cdf 0x4dc00c49799056 0xdc4261497b8266 0x1cbc33e497d86de) (w 0x260646a85ee92ff 0xadc4c1c97f0d35 0x261e31a8682930b 0x18524c4c655056e))) (q (q (w 0x1b1a4c5c5270a52 0x263e328898d8e32 0x1cbc361499188da 0x19424cac7131327) (w 0x2c408049978c62 0x1fbc3ce80189333 0x1fc416688668f3b 0x13b41c4499b9046)) (q (w 0x1fc4241880089db 0x264c36e499d8fea 0x26863938724933f 0x1b0a31ac6350ca9) (w 0xb344424655917e 0x196a4d1c7f5104e 0x1a1e0c786870e42 0xcd444d87c9129d)))))) (q (q (q (q (q (w 0x21c11349a58662 0x9b43148676934f 0x1eb40d046298cbe 0x1a9c1bb47ad90be) (w 0x61c0c483129353 0x149c29486169357 0x253e4d5894f135b 0x1f2644d87c90341)) (q (w 0x253e17682f3129e 0x18be0c7862f0cc5 0xc4a331c6c308d9 0x26ae198836103fe) (w 0xc4a4d7c3350629 0x7a411149b180ba 0x4d403d81569367 0x26de0f4855a936b))) (q (q (w 0xd824dcc08702ad 0x1a3c33f49bb849e 0x26fe39386d0937b 0x270e25b89c18d8a) (w 0x12da4e2c39107f1 0x105445449c7884e 0x1a0438c89409393 0xfd402d80888d03)) (q (w 0xdb41cb494187f2 0x27364c881509397 0x212a4e7c7770faa 0x21c24e8c8470aea) (w 0x275644f89d3884e 0xb7a4ebc8d102a1 0x62343c8950d0e 0x89a4ecc7990fa6)))) (q (q (q (w 0x165a4edc07f03ce 0x6140dc4937926e 0x164c1db854a8373 0x92411449dd8b2a) (w 0x9bc18949df8362 0x120c3f249e1865e 0xf9c2b949e38faa 0x65c17d49e58a4e)) (q (w 0x66c17e42fb85fe 0x8cc1ac42ff832a 0x1c1e38c870693cf 0x1cbc38149e98d22) (w 0x27ae4b183548e07 0xf041f9849908f1 0x27b621c80e90996 0xfe24f7c39507f5))) (q (q (w 0x177c44f49f187fa 0xa7c18a49f390c2 0x1a6c1aa49f5852e 0x27e649e830693ef) (w 0x19644fdc71f0c41 0x17ba4fec18f000a 0x12442f749ff8b72 0x280e1f785969403)) (q (w 0x1c12502c5b70f25 0x8b42ca47058e4e 0x28262ed8860940f 0x28143ca4a0b9142) (w 0x17642ed8864940b 0x22ac2ef8866941b 0x17844324a0d941a 0x177c3ff4a0f8fe2))))) (q (q (q (q (w 0xb02507ca0f0bc6 0x18840024a1184c2 0xeb44e546218c46 0x2832311c3fb07ee) (w 0xadc15c82d104ce 0x284e01b83f8941b 0xae250ac5b70b45 0x17ca50bc305137a)) (q (w 0x1d0250cc2b711da 0x61c1154a1b82b6 0xb343b74a1d830a 0x24f41aa4a1f8596) (w 0x288e49e83089443 0x28963e582cd0f9d 0x4bc4b3808503dd 0x10441c4496780b2))) (q (q (w 0xfa41fa8573144f 0x132c26384730862 0x18de31b86949453 0x146234ac2d11401) (w 0x1c8a500c18b0a46 0x17c2ae4a2b8d1a 0xf1c1fd4a2d80ba 0x15541018a28945f)) (q (w 0x177c50083c70aba 0x16402d855c9453 0x28ce2b185569463 0x8aa51ac5b50b41) (w 0x8a251bc1a303b6 0x7a41134a398072 0x16d418e86189477 0x28fe2b18614947b)))) (q (q (q (w 0x1fc2520c2cd0ef9 0x1692521c5dd0bb6 0x176428c4a4584ce 0x29262f08518948f) (w 0x130c276c4e909d9 0xd544c182b49497 0x12640748478949b 0xa7430c4a4f802e)) (q (w 0x294e2da861894a3 0x130c1b6839109d9 0x26f41824a5587f6 0x81c1134a57941a) (w 0x8141134a598406 0x72c1134a5b8402 0x72c01a81ba94bb 0xc1a52fc2270456))) (q (q (w 0xa6413f4a6184ce 0x9fe2f086190b66 0xfe2531c2e906c1 0x157c2c84a658822) (w 0x29a6230861a94cf 0x29ae1b783710995 0x1afe353871f0d7d 0x1452536c71f0d71)) (q (w 0x21c4ec4a6f882a 0x8b41144a718106 0x29d619a861894e7 0x76253bc5cd0c31) (w 0x1d2253cc3b30762 0x8d453dc7e10466 0x8dc53d4a7d8416 0x29fe168883294f7))))))) (q (q (q (q (q (q (w 0x2a06041803502ad 0x132a541c4c102ad 0x103c4bc4437886e 0x138c1c449799042) (w 0x2a1604383f689c7 0x97a543c39107e9 0x7542a54a898336 0xe22545c5910b2a)) (q (w 0x126c1c44a8d88be 0x10542ca4a8f892a 0x2a4e25483889523 0xe22503c55f140d) (w 0x13842714a9588b2 0x2a5e24485ee89c7 0x7ac1154a998b6e 0x25de20789769537))) (q (q (w 0xfd254ec08707f5 0x1d4c00c4a9f882a 0x1c8c30747538ebe 0x27ec35346398c72) (w 0xe224fdc377000a 0x9ec18d441b8836 0x2a8e22f86149543 0x1d52552c4570985)) (q (w 0xe5a553c7cb0596 0x12842844aa994f2 0x2aae1e383f48943 0xd62556c4e50c31) (w 0x1f9451282b51306 0x1ce2557c7cb0f9e 0x1f9a558c7cb00da 0x18a40c74ab38c32)))) (q (q (q (w 0x2ad64c7846a8c53 0x53455bc8e90a11 0x35c0a64ab9899a 0x2af6393864e9577) (w 0xc2228cc5df0a31 0x1a0415a4abf92de 0x26064c083548d03 0x18e625a86390d9d)) (q (w 0x1432560c2550b25 0x2b162368ac3933e 0x231c368cabd0da1 0xefa55ec1170972) (w 0xddc353871f0d72 0x12ac25283888d4f 0x8b429d85968d73 0xb6c1ac85f3158f))) (q (q (w 0x2a4e2518a929593 0xc4a20dc4190835 0x53a565c29d0546 0x12144c848f191e2) (w 0x12e2566cabb01ae 0x29741154acf89a6 0x17c02b83f694bb 0x25ae4b5850895a3)) (q (w 0x1b943844ad3896e 0x1aea56ac6d50b3e 0x141df862d0d32 0x2b662b4855495af) (w 0x261c3644adb8786 0x2b764cb82b4930f 0x158c3f34adf829a 0x129c06c875495c3))))) (q (q (q (q (w 0x1b1c46e850895c7 0x2b9629c82b891bb 0x38c37186e50d06 0x2ba620b88b495cf) (w 0x11ac575c98f02a1 0x26464c8814c95db 0x5843aa4aef81c6 0x2bce0e581b895e3)) (q (w 0x134c57acae11169 0x193439786dd0a12 0x1b7c284464d918e 0x182457bc7250e4e) (w 0x7ba57dc4d315f3 0x1f3257ec92d0406 0x1f9a326c7770c9a 0x198a57fc4d3067e))) (q (q (w 0x198e36e8ae70e5e 0x2ace2698aff1565 0x16d42e38afb0fcd 0x2ace2668ab295cf) (w 0x198e07186630a11 0x22d2358c6b106ed 0x14c415b4b018ac6 0x23bc33e4b038bda)) (q (w 0x2c1603e815691df 0xd54583c9630c1d 0x25443044b098646 0x1f9c26985071617) (w 0x2bf2586c5b50b8e 0x2bf62d8855d00b2 0x22402b831b0c99 0x2c3e3bb80e315d2)))) (q (q (q (w 0xc8c588c15d0f9d 0x183c18e83130f9a 0x141c37186e50e56 0x107c2b187e709a6) (w 0x16cc2a78b0f00ee 0x2c342f087cb15fa 0x157c3cc850313c6 0xff41fd87d50706)) (q (w 0x17643e9839707ea 0x1f6454f88b495fb 0x1f4c2ef839715fa 0x1b943644afd8fae) (w 0x10602081d8961b 0x1f2c4f180e31571 0x177c3ea85e10bb2 0x4343bb84e10fb2))) (q (q (w 0x2bf4265897b0986 0x2b9a4bdc7d30f32 0x105445a4ab98abe 0x2ae43ec8ae78a2a) (w 0x2ae6230845f0fae 0x12243ec816d0ea9 0x177c3ea8ab913c6 0x1dda55cc5d90fca)) (q (w 0x1f2c3ef81590cc6 0x2c4257ec4d304c2 0x364168864d1612 0x24b457e87cd0eaa) (w 0x157c3e984d30796 0x1f943ea85e10f96 0x16cc2ef87d70bb2 0x2bd43ec854d1572)))))) (q (q (q (q (q (w 0x1a943424af592f6 0x1c4c56487ce8d0b 0x1ddc39781670d36 0xb4415a86810cfa) (w 0x2bf6252875501b2 0x19c57e84f508c5 0x105400c83f9015e 0x1f4c3cc88b50796)) (q (w 0x1f942ef87d50f96 0x17842d982610bb2 0x177c3e9839715ea 0x118e4bd854d1572) (w 0xfe40b181770111 0x1d5445a83cb082a 0x118c4f184890fb2 0x177c1cb87d512f6))) (q (q (w 0xf1c2ec87e50fa6 0xff41fa446392f6 0xfd257ac38b12f7 0x1f6257ec3f70066) (w 0x23fc55c4b0994de 0xdc1fd4ab988c2 0x7bc538831102ae 0x16c4331855d0eee)) (q (w 0x24003879904c2 0x278c3ea85e10f96 0x1932587c5df0bb2 0x1f3c0ae877701c6) (w 0x153c18987cd0646 0x183c18e8b0f0b66 0x141c37186e50e56 0x1f9c2698afd07fa)))) (q (q (q (w 0x157c45a85630ace 0x1f542f087cb0fbe 0x278c3eb84631572 0x19362ef85d90fb2) (w 0x134c559827f0fcd 0x245a13fc799099a 0x1b3c3078acf063a 0x1b74372872f0e56)) (q (w 0x278c3eb85090dc6 0x1dda48bc5df0bb2 0x24ca559c66302ba 0x1c5433f85f30a62) (w 0xc8c30787250e4e 0x1f3455987cf144a 0x22d42b187e7122e 0x15442d9826104fe))) (q (q (w 0x278c32683bd0a9a 0x243ef855f0fb2 0x1f943ea85e10f96 0x1f5c2318ab90bb2) (w 0x105457e427f8bbe 0x9fc23188b50c9b 0x1c960b58a2488c7 0x1b242f9852f08d9)) (q (w 0x1a0c39786e50e26 0x5cc51282b50cfa 0x1dda33ec7cb01c6 0x1f542f0867d02be) (w 0x9842ec87e50bbe 0x29ec557467d8fbe 0x1b260bc81770f9e 0x38c36484f514dd))))) (q (q (q (q (w 0x12243aa81630eee 0x16cc130867d08f6 0x1f2c13f84630a9a 0x1f942ef87d50bc2) (w 0x1f3213fcab90bb2 0x1cac30744638626 0x130a33ec6e30dca 0x9fc1e3827f09d6)) (q (w 0xfd457e839684ff 0x1b26474814e872f 0x9fc1c485651169 0x142a13fc7dd0fa6) (w 0xc8c2314727880a 0x254c3074463863a 0x254e071814c922f 0x170435786db0e19))) (q (q (w 0x26342354a7b86ee 0xdda559c6e1155f 0x1b7428446ab8d56 0x2c3e4b584b49573) (w 0xc52484c3fd1211 0xef41cb4b118546 0x1b4c28384b507fa 0x1b1c39787190dba)) (q (w 0x5643bb46c78d86 0x2c4e06c80e30eaa 0x1f2c3e986c708d6 0x2c244f184d30faa) (w 0x10d422b84590fae 0x158c2b287e70712 0x17842ef85d9116a 0x1f4c3ee827f0842)))) (q (q (q (w 0x1f3408b830a84ff 0x2c561e183969613 0x12e258bc38912ee 0x45c25c4b19821a) (w 0x1abe35783769637 0x2a2a58ec2db06a9 0x1afc1bb4b1f8816 0x1b5637286d48d7f)) (q (w 0x1b3a590c13d0995 0x38c15a48bf917e 0x2c9603281469647 0x1f7445a84151515) (w 0x134c3708508964f 0x2cae46a83549653 0x13cc30a4b2d8be6 0x18543f34b2f8b8e))) (q (q (w 0x1f2c13d8b089663 0x9ee13084d30cc6 0x2b042c982530341 0x2c2618e83608cc7) (w 0x2c9e2ec827f164d 0x18449d830d03dd 0x185c2ab85550b66 0x2cce1998314861b)) (q (w 0x1f3418d855307f5 0x231c1c5810d00ce 0x38c23688fb02a2 0x2cde29d8592966b) (w 0x28941ac85f3045a 0x3645784b398f9e 0xb445784b3b8f96 0x11b42978af18be6)))))))) (q (q (q (q (q (q (q (w 0x16c459a87771676 0x1b9c35286570f96 0x2ce436e872f0d86 0x1b8c37286a10e36) (w 0x1f541fe84d30a0e 0x22d43ee8a8b0fbe 0x2c9c3ec85df13c6 0x9fc2f085d90fca)) (q (w 0x334572846c9677 0x2b3c3bb810d02ae 0xef41f7826104f6 0x155c2aa85b303b6) (w 0x1a4c36186cf1676 0x1b74372872f0d06 0x1f2c26985070dc6 0x1f644f183fd0bc2))) (q (q (w 0x1f7c2ef87d5164e 0x1f7413f85d91516 0x14ec578427b916a 0xd0c3bb81a11582) (w 0x1b0c59c8b35068e 0x1cbc350871b0cae 0x1b9c36e86e50d4a 0x13342d885070dc6)) (q (w 0x1f9c30b8615061a 0x22d454583fd04f6 0x1f2c13f87dd0f32 0x278c3f287d50bc2) (w 0x177c2ec8b270fb2 0x1f5c27588fe84f7 0x2c7c45a427b84f6 0x1f4c3ee827b0712)))) (q (q (q (w 0x1f9a13dc5d904fe 0xe243eb85c71652 0x1c5c38c83c3078e 0x16d43e987dd11ca) (w 0x14ec3318a24861b 0x1c6438b85eb0bde 0x1f9c1e387d71652 0xf741c485cb0b8e)) (q (w 0x278c18687e11516 0x169c2aa8b270fb2 0x1f743cc827b0b6a 0x17843ef827f0fa6) (w 0x9ee2ef85d90fca 0x1832186c53b0bd5 0xdcc50043dd9456 0x195e1b68a008b97))) (q (q (w 0x10fa142c1890509 0x14a42ea443f86e2 0x175e29485d68bab 0x110a141c1890505) (w 0x61c0f7444386e2 0x10f61b8843c83df 0x1112220c3710881 0x6140dd444586e2)) (q (w 0xa1e0c482868377 0x174a331c5251269 0x62414045d38a52 0x1b0e1b789048503) (w 0x152a2b9c5270ae5 0x1f4538454b8a4a 0x1b8e0c58a468d9f 0x146238bc18b1491))))) (q (q (q (q (w 0x5fc0ee45198316 0x150e28e854283bb 0xefa2e0c5210b81 0x5fc0ef43bf86ce) (w 0x170e29085c283bf 0x9b22dfc5210b7d 0x604135426d8302 0x158628f856084d7)) (q (w 0x10ba216c3690859 0x5f40d7442f86d2 0x6be1b2838e82fb 0x2a6a1c7c1830a2d) (w 0x26944a7451780f6 0x1e6650e8a5e8e5f 0x1a1a3f0c181125d 0x61c4b346878f86))) (q (q (w 0x24165358a2891cb 0x2b5a497c36d1551 0x29ac4f6493586ce 0x24de1b68936929f) (w 0x12315c62b0009 0x1894002462d8c5a 0x1631380048c4b 0x63a313c659031d)) (q (w 0x19740c746598cb6 0x197632f818e8cb7 0xdda0c7c661031d 0x1ab41bb465f8d52) (w 0x15ee37e857a86ef 0x18f2322c7190c89 0x1b94323463d8e02 0x192635286488c8f)))) (q (q (q (w 0x1aca330c71f0dd1 0x1c7c33246a58e3e 0x1aa639086ea8ccb 0x197a32cc7210cb1) (w 0x1c4433a465f8e42 0x189638886248ceb 0x1aaa32dc7110cb5 0x1bfc00246ab8e22)) (q (w 0x197637f865c800b 0x1ad21bbc6ff06ed 0x1b6c36646ad8db6 0x18ae36d862a8d67) (w 0x19aa357c6db0d5d 0x1a6433d466b8d32 0x1a2e34c868a8cf7 0x62316c6990c59))) (q (q (w 0x64c00c4185830a 0x62e0c580188327 0x620c3c1870031 0x64400c41898312) (w 0x1a663d380188323 0x6235ac7750031 0x1f0400c46cd8f72 0x1b963de80188db7)) (q (w 0x62374c7c50031 0x2c0d040198e6a 0x4600881a08017 0x68200ac0150341) (w 0xdac1c741a18f52 0x744331438f8a36 0x1b8e1b986e28cc7 0x1462375c3730e2d)))))) (q (q (q (q (q (w 0xdcc0c5451986e6 0x1a661b186988317 0x1ad20d0c8430341 0x211c36646b58f02) (w 0x1b6e42786da8d9b 0x1ba2372c84b0dc9 0x1cfc00c46e990a6 0x1bf61c583f48033)) (q (w 0x62237fca2b0c15 0x1652380c0110016 0x150447b471187d2 0x18ac33c47178a7e) (w 0x1c661e083968cf3 0x2a2a38fc8d30be5 0x53c3bb47218ade 0x1cfe36884ba8e6b))) (q (q (w 0x2c723bac32b0c5d 0x23542f947a78646 0x8b429d87a986b2 0x27623dcc5950b22) (w 0x1ef600880150016 0x1f063288489155d 0x2c223e2c3350c35 0x4bc3e649678586)) (q (w 0x13124d2c3550646 0x2aec235810d0842 0x157c30449ed81ae 0x287627a83889403) (w 0x1ef2514c7d30fba 0x291e3ee82ef05ea 0x2b7a524c6d1096d 0x25943064a5f84ce)))) (q (q (q (w 0x29c619f861892cb 0x157454dc2030ae5 0x35c3e04aa98aaa 0x2abe06c846a8f83) (w 0x2bb2560c0310309 0x11aa56bc48901ae 0x1abc37c4ae581ae 0x2c260fe8af18ac2)) (q (w 0x150a58eca2914dd 0x167a378c6590de2 0x2ca62338b1f8a6a 0x1c4c4c987030fbe) (w 0x2b8416d85b70bde 0x5cc3e782db0f72 0x144c3ea8755084e 0x2c7423d8495094a))) (q (q (w 0x1f4c3ee8389116a 0x125659387e30fca 0x13045688afd13b1 0xad42ce85ee95a3) (w 0x2b9e5148ae695c3 0x22dc469869b1591 0x115c47f4b1d8ca2 0x12543eb8ae7166b)) (q (w 0x28a43e987dd0712 0x293c07889d8892b 0x2cee1e989349453 0x2cf609b813313b1) (w 0x2aa259fc10d098d 0x128c5734aa9878e 0x1f4c3ee8389092a 0x16d42db8b30892b))))) (q (q (q (q (w 0x2cc6151861a95cf 0x2a2a5a0c2a30ba9 0x1c1c3694b4387d2 0x2d1e56a84b4968b) (w 0x2d0630a8b410c35 0x14325a4c3df0aa9 0x1ef25a5c6a112b2 0x1afc21747bd8fba)) (q (w 0x133457f861a969b 0x13f427f838895ff 0x2a8e22e8aa289ff 0x182430681fd0ac1) (w 0x1bde37b8560969f 0x17ac304853b14cd 0xec41d6859096a3 0x16541db859296a7))) (q (q (w 0x2d5612c8596876f 0x17ac2f982910b81 0xe2421a827a8b83 0x10b25abc7dd0fa6) (w 0x10b62d0859f0152 0x2d662b283c50aa9 0x1832392c5e30e49 0x256c2844b5b95ee)) (q (w 0x1be45a74b5d86aa 0x1afc21646f98d5e 0xc3c10081ee885b 0x11e235fc4c50c36) (w 0x1afc2768b531452 0x2d0235fc7dd0fa6 0xf3435f8431097a 0x172c2aa8557078a)))) (q (q (q (w 0x28944c044bd8ac6 0x2b9c18e83350f9e 0xcd418b46bf8c36 0x2ace55985089453) (w 0xa0a573c12f0629 0x2d7e18b8b4f8532 0x25840a64b618636 0xed41dc894296c7)) (q (w 0x2d9e095831696cb 0x2da607880e913b1 0x11025b5c0c30179 0x119a5b6c4c70172) (w 0x7942b94b6f8842 0x2dce4c98b6e96e3 0x2dc62ae8b710aa9 0x2d464d088d316a1))) (q (q (w 0x2d025bac38f0b3d 0x13ac1c44b778ade 0xfa454d44eb89de 0x7721f4c5550aba) (w 0x1552277c65b0cce 0x125c1c44a9b8aca 0x1740f74497893e 0x127e2aa855d0ada)) (q (w 0x129e25784a70711 0x22c2257cac308d5 0x16422b6c45d07ca 0x74c3de48b18aca) (w 0x2db65b684c29587 0xd5217cc2f90f79 0x4a42624b798646 0x2df6191835696f7))))))) (q (q (q (q (q (q (w 0x186a1e2c3c515b1 0xa0a56cc56b067a 0x2dfe1898317016e 0x186a5c0c0d71589) (w 0x2e162b58b83869a 0x12525c3c1ff04b5 0x15525c4c37f0706 0xef425d4b8b8b96)) (q (w 0x2e3e20d8942971b 0x2e461a5834d0f79 0x2e125c9c3230941 0xc843134b95899a) (w 0x22c620d88b0972f 0x18325ccc6df0a0d 0x3540a64b9b93d6 0x2e7e1f28388973b))) (q (q (w 0x299a5d0c4cd167d 0x1c8c283860907fa 0xd52533c4d30dba 0x159c5614ba38652) (w 0x185a561c5910b2e 0xcc41b04ba58ae2 0x1bf61de86fc974f 0xf0c2e58a9b1169)) (q (w 0x119c37e84b49753 0x2ae437ec99312d2 0x2db25d5c47b1573 0x2eb655483e90706) (w 0x1b1c1c48ae308d5 0x22d45d583b50816 0x11ec3ee87d3084e 0xebc1cb46c78faa)))) (q (q (q (w 0x2cd41c44ae387ea 0xf1c57183b50ada 0x1b1c3eb88b516b2 0x17742ed86e30f96) (w 0x1f8c3ec87dd0fa6 0x19c36787348d8f 0x1adc1ba81ae9757 0x144050862d126a)) (q (w 0x119c25a84b7004e 0x2cf439a40a188d6 0x119c21084cb021a 0xfdc57e838b00ce) (w 0x80c0f7437587ea 0x2cf60df88f68e6b 0x19c25d7c0530615 0x2762121c2430cb2))) (q (q (w 0xefa338c07500e2 0xa3c2e14a6d94da 0x185a5d8c59f0b4a 0x116c47f4bb38ad6) (w 0x12145574bb588c2 0x11f402886a6955f 0x1bf425a84b70902 0xf1c5d6405192d2)) (q (w 0x4c414e8b108dfb 0x95404486010f7a 0x2c464ec8b55148e 0xb0c5aac5b50c01) (w 0x26845d6c3590c12 0x2ede37386df0d46 0x25a402883cf0969 0x1a6c3918bac80a3))))) (q (q (q (q (w 0x1f3c5db850b00a2 0x24dc0f7822d1622 0x15142af856700b2 0xfd41fb8afd06fe) (w 0x1f4c1cb85550aba 0x1f543e887db0fba 0x8b4302835680a3 0x157c1eb85950df2)) (q (w 0xb408546058afa 0x2eaa588c9cb006e 0xc5c3de8273021a 0xc742a8856708c6) (w 0x19c2231c3230f9a 0x1ef412d82a504e6 0x118c2ab859503ca 0xe240648b1107f2))) (q (q (w 0x17ec2fa85450a8e 0x1f7437185db0fa6 0xc8c3e6831d0786 0xbc456144638f9e) (w 0x182423185b50c02 0x5ac3e786050c72 0x142c3aa848108fa 0x1b7c3918aaf0a12)) (q (w 0x25a4351890f131a 0x12d436b86d3137e 0x1f443ed8051077a 0x17743e587dd0dc6) (w 0x176c3ea88b5084e 0xce43de40518fce 0xf2c49d861703de 0x15542ab85f50a8e)))) (q (q (q (w 0x22d402885631286 0x1d52028c7dd0dc6 0xbc417c446382d6 0x1f9c30485b50c02) (w 0x157c2b385630b16 0x12d43aa83bd0aaa 0x264c4b489a1155e 0x22d428586dd0dbe)) (q (w 0x1f74371805107fa 0x1f5421385dd0f96 0x175c30040518bb6 0x184c55483371586) (w 0x4ec26580bb062a 0x1644ec8b6d03de 0x2bf41be837f0762 0x1f4c1cb83f507ee))) (q (q (w 0xf1c2ae85550406 0x175e27584c685f3 0x142c37386a3134a 0x18041618a470f9e) (w 0x162c1c487e7176a 0xf9c45a84110ac6 0x157410182f907fa 0x176c3e983c70aaa)) (q (w 0x1443eb87dd0dc6 0x1463ec87e30d8e 0x11ac2338027035d 0xbe62138ab8804f) (w 0x16dc2f5857f0c11 0x28621380a08c0b 0x1b82186c30d14cd 0x1424338c6df16a2)))))) (q (q (q (q (q (w 0x1be41eb850a8d8f 0x1641fb47bd8c12 0x26961e5855d00b3 0x2ca2186c7130619) (w 0x16dc18689930e06 0x1aa45ba4a47884e 0x291c186857b0e06 0xc36213857d0b6e)) (q (w 0x2cd22bdc3bd1715 0x234c30246a988ba 0x141c36f86e11342 0x17cc2c383588c0b) (w 0x17bc2f18a248b0f 0x291e28486e111a6 0x2c2a533c3c31535 0x16dc30285090b02))) (q (q (w 0x131c05c8ad08c0b 0x183254dc3c711fe 0x2eac48e495192a2 0x108408680b908ce) (w 0x24761e388ff098e 0x183255cc0c50179 0x237c2844ac38b6e 0xb44392875491bf)) (q (w 0x178c3e587e50be6 0x1f9c2db867095a3 0x234c568853b1286 0x1f6428487e50dc2) (w 0xf4c58c831495a3 0x183430486f9063a 0x1afc23086169617 0x2c2c3f38563066a)))) (q (q (q (w 0x168413082670f9a 0x291c2f5852b0a7e 0x15f43e587d10fb6 0xcd40f746bf888e) (w 0x2ce430b893b0796 0x1f9c2b185570aaa 0x1f9a523c5b50b6e 0x12f42aa8a019402)) (q (w 0x126435f87d7078e 0x234c52386950eaa 0x1a8c4b487031342 0x1b9c36e86df0dc2) (w 0xff420885070712 0x178c3e587d315a2 0x1f9445a8a670fbe 0x14643ec87e300a2))) (q (q (w 0x8fc31746bf8fba 0x8fe1ac823b8476 0x1f6c36e87230f79 0x2a2a3dec57d0fa2) (w 0x11e4523c39107da 0x1f5c5b484b50842 0xf4c2aa83c70796 0x1f7430486f90abe)) (q (w 0x16dc2be87d10fb6 0x49c05e46f98fca 0xff44d289d9018a 0xe441ca83890a16) (w 0x98413384790f9a 0x3342cf85a10842 0x1c942f68b030a56 0x1f7c2f187cb0fa6))))) (q (q (q (q (w 0x25fc3ee851914ce 0x234c2db87bd0e06 0x1be4395872912b2 0x1f9c2db87bd12d2) (w 0x3163ee85190fca 0x2d1c29587250bd9 0x12d436988d30fbe 0xcfc0f746f98fae)) (q (w 0x1be42da86171276 0x2da452384790842 0x155c2aa83bd0796 0x11ec0628563097a) (w 0x12443aa848b091e 0x1443f286bf116a 0x1f7428c87d90fc6 0x12f60718150818b))) (q (q (w 0x14ec4a18a010b21 0x1c8c28385eb07fa 0x2e2a35fc6dd0e26 0x1f5c2af86f9878e) (w 0x1b7c4d0830d0c12 0x2ed451f430d8fc6 0x14ac2cf472589da 0x1c943eb84270142)) (q (w 0x250c20584110712 0x17ac29d830d0fce 0x1f743e986e111a6 0x25a44c987970fa2) (w 0x14243f186bf0e06 0x109c2bd84b4861b 0x10441ba457b92d2 0x15ec3eb83c709da)))) (q (q (q (w 0x1b9c36e890f1326 0x158c3f187dd0fa6 0x16dc3f38a3f0a12 0x1f9445a830d0b6a) (w 0x3144f187d50fc6 0x1f82028c7d900a2 0x1c342df40c58516 0x13c430c430d8d5e)) (q (w 0x15ee512835886eb 0xa4e14984510619 0x1822186c3cb07ed 0x132a149c60f0526) (w 0x289a228c43b0276 0x104454346bf8816 0x1f6e1be8b148f7b 0x158c5b28aa30711))) (q (q (w 0x233e46786e68fbf 0x1f2a4ecc3bd07f5 0x249c07187cd1542 0x9f418d4a0182a2) (w 0xef425a87d684fb 0x16bc533855516ae 0x289e13d827f0842 0x2a2c4df83fd1731)) (q (w 0x278c3ee827f144e 0x289e45a85d90bbe 0x14ec2f982d108c5 0x2bc0a344638b22) (w 0x1ddc03b86cf00ca 0x183c2d98a01063a 0x157c2b3854d0aa2 0xf1c3eb805b00ce))))))))) (q (q (q (q (q (q (q (q (w 0x8b42bd87ce8d9f 0x16d436783b708c6 0x2b3c3388421021a 0xf1c3eb8501096a) (w 0x1f2c1fc83f5077a 0x289c208837f06fa 0x1f543f287e7116a 0x1b9c48786a30bc2)) (q (w 0x1b7c4d086dd12d2 0x278c28486e111a6 0x1f6402885d90bbe 0xe2c589846c8af7) (w 0x142436e89930af6 0x1f542ec89e30f96 0x1f6402885e10bbe 0x19c61ef8a948af7))) (q (q (w 0x16a42d786150aaa 0x1f743e9827b04fe 0x16a646f85f284ff 0x234c2f984631449) (w 0x164429d85090dc2 0x1f2c2b1827f0822 0x1f942ef89e30bc2 0x1442bd88b50bb2)) (q (w 0x25a405040518fb2 0x28628486dd1326 0x143213fc6af0e19 0xe2c4f844638906) (w 0x172c24f8aa88af7 0x13341e384c7025e 0x1443f384d30fae 0x264c48e449f8fb2)))) (q (q (q (w 0x143437386dd121e 0x133454d83fd0fb2 0x159c0f746cf80a2 0x4b42e585550aba) (w 0x13341e384c7025e 0x1f6402884d30fae 0x2dea24fc49f0fce 0x10445ab491d8876)) (q (w 0x127c45a8a9b0816 0x1f643f384d30fae 0x7ba24fc051099a 0x28062aa85570796) (w 0x28962b18b9515fe 0x1f643eb85cb116a 0x1c22513c051093e 0xe0c5bb4a47961a))) (q (q (w 0xf1c5808554950f 0x289e2e5849f144e 0x250a54ac3e70711 0x2e4413d85490822) (w 0x158c51f861b0b5a 0x289c45a84cd144a 0x1f6402887d7093e 0x9ee2ec89e280a3)) (q (w 0x14224fc5df144d 0x9ec24f87d50d9e 0x1463ec8a27093e 0x119a13dc42708d5) (w 0x16dc4c0449f884e 0x1b3e0b880508b5b 0xfe41d783c30929 0x1445c4897707ee))))) (q (q (q (q (w 0x2bb23ecc7d30fba 0x2a3a4f1c0d7084e 0x16644f187d51752 0x11ec3e987dd00a2) (w 0x54458e88b4944b 0x126c3f287d501ae 0x28943f18b270952 0x25dc3eb87d900ce)) (q (w 0x1f4c3ee80511712 0x1ddc54d875508f6 0x5cc0af816d0f9e 0x1445c489770a2a) (w 0x11ba3ecc7d30fba 0xc62512c4b51382 0x16441e58551125a 0x289421387e3116a))) (q (q (w 0x1f5406b8abd0f9a 0xe2c1c883b10726 0x25dc1fb83f9077a 0x12543e987dd1712) (w 0x11e23e6c75500a2 0x2504004802f0886 0xe2c54f4a278722 0x12d423788b5077a)) (q (w 0x193c32889bf131a 0x1f5406b842702a2 0x2e244bb8599144e 0x1f5c3e987dd00a2) (w 0x9b2513c0670eee 0x19dc34083550652 0x178400287cb154e 0x12d425c8429022a)))) (q (q (q (w 0x25041de801b157a 0x25dc3cb87d107ea 0x1f4c3ee80511712 0x1a6c32789bf0fc6) (w 0x1d5406b8151116e 0x1b8c3f244298eee 0x273c46584890aba 0x10a41c583f30726)) (q (w 0x1f8c2ef87d501ae 0x1d543e68067144e 0x57c0b687cf0eee 0x143c0b98143028a) (w 0x13e427384950fae 0x1f7402887d9099a 0xc22214c6cf0fce 0xebc55546cf92da))) (q (q (w 0x12a424e8b168eab 0x1443e987dd1712 0x12544ba8a868f2f 0x14421487d30fba) (w 0x10a445a8b650f2e 0x7fc0b9825a892b 0x172c1fc8557012a 0x158c2a483b10b2a)) (q (w 0x125428a8975171e 0x1f742148b8912ee 0x125645a80510fa6 0x14523cbc37d0fbd) (w 0x25dc3cb87cd89f6 0x2c9c3e987dd1712 0x10a40288495116a 0x10a606a868080a3)))))) (q (q (q (q (q (w 0x19224ac5c90c31 0x16dc4b243e387c6 0x1f4e2ba87fa8f2f 0x2e4a3ebc15b0e71) (w 0x7ac2ad47d989a6 0xb6c467850c8fbb 0x232e0f383168fcf 0x2002467c11f0f39)) (q (w 0x7a418d496585b6 0x134c4ae8b7c92eb 0x289e0ed8226939f 0x2df2467c121119d) (w 0x15dc3e54a9b960e 0x2a9e0f6831a9543 0x3d43ab84850fe1 0xb6c5ae4ad181ca))) (q (q (w 0x15e43fd4aed8922 0x43c089862c95ff 0x2c0e16a8ba29603 0xca41aa82910c19) (w 0x8bc1188626960f 0xc8c5118b7c9617 0x44408a862a9627 0x13e627c8a1c962b)) (q (w 0xb4c1aa4a1d8a2a 0xa6418d4b19863e 0xfe2593c317163b 0x443ce4b298b1e) (w 0x167a59ac7f9002a 0x2aac3f94b398b6e 0xed41d784d3168f 0x1f4e3e987fc96a3)))) (q (q (q (w 0x2d465a8880316ca 0x4343f48b271669 0x249c103821f0496 0x243c2cb8591029e) (w 0x1de43f985090dce 0x19c4ab8085078e 0x1fe43f7890707ea 0xebc1dc837f08f6)) (q (w 0x15d43fe8b51076a 0x2d463fd85790f96 0x1fac06b82db13ad 0x1f2c4ab824f0ef2) (w 0x165c11687fb0af2 0x1fc448387d300ce 0x12ac24d88010eae 0xed45a887f51526))) (q (q (w 0xdf41bf83b9075e 0x1b1a255c7f90fde 0x2cd2363c5b709a6 0x2d2451f49578016) (w 0x158c3ef85fd0b96 0x17e42c845fd9286 0x1fc426982f89693 0x159454984970fea)) (q (w 0x1fbc2fe88031692 0xbe63ff847b0ff2 0xfe224bc47b0d8d 0x57c3bc89e300ce) (w 0x1ae454787570fe2 0x158c40184970fea 0x11ec3fc87ef0aca 0xbe44008a8b0ffe))))) (q (q (q (q (w 0xc2217cc4ab0ff2 0xbe45a34497821a 0x165c0e8822285f3 0x16cc13b8b350496) (w 0x2a2c2b3854d0aa2 0x1e7422f84570bb2 0xf0c1e580850712 0x1fe43f783f507f2)) (q (w 0x15e43e582f90956 0xcfc30d42778ff6 0xd2c52e895685f3 0x2a8c30c8b850aa2) (w 0x11743fc84d31006 0x117635487f308be 0x28213bc2770fa5 0x7a43f445fd89a6))) (q (q (w 0xc5a363c2271636 0x1fa40868aa383d2 0x187c40189cf159e 0x1a8c4b48357063a) (w 0x1fac28686e70dba 0xff4116824f0b1e 0x17e40e8854a966b 0x8a411385510b26)) (q (w 0x21c54e83bd166a 0x10543fa856d08f6 0xe2435487f308be 0x1fe425582770816) (w 0x2bfc3e54b478fde 0x2d1e3e98b471693 0x15725a8c51304ed 0x4340f4827d0b96)))) (q (q (q (w 0x249c0a7879d0fd2 0x19c1f7807f010a 0x2d5e3fd85790f96 0xef459a845d0d8d) (w 0x243c4b48b5707f6 0x1f2c28686e70dba 0x1fec2ba85790ffa 0x9dc2b683fd08f6)) (q (w 0x2d1c3bc87ef0ff2 0x117622f8b510fea 0x26dc22fc58f044d 0x19c48346c783d2) (w 0x26dc48787e9124e 0x15dc49187cb0dce 0xf9c20687fd0e72 0x1fbc1c486c30816))) (q (q (w 0x9dc255847b0ff2 0x1fd422e8b470ef2 0x214550440d96a2 0x2e4205879d0ffa) (w 0x131c483838900ae 0x12ac35483c711fe 0x1fbc3fc82770ada 0x109c55a88c684ef)) (q (w 0x9dc20687f288bb 0x1036123822684ef 0x10fa2b6c07f07f5 0x6ec11546c388ae) (w 0x2a860f5890794ba 0x2ad65a4807f000e 0x1faa283c4d30a0d 0x1e9e40087570f4e))))))) (q (q (q (q (q (q (w 0x129625184a502e6 0x1a9c3bc84030fad 0x12d408b811b079e 0x1fd42698507096e) (w 0x1fdc3f68447094a 0x264c36e86a3084e 0x127c36289bf0d96 0x129613b838b08f6)) (q (w 0x102c2b286e31515 0x1fec2ba87fd14ce 0x109c4e145078ff2 0x12ac28347d7893e) (w 0x270e2a8822a8a0f 0x9da49ac04d1269 0x12943f44b3588e2 0x8ac3ef81e91006))) (q (q (w 0xcc01c87fd0f96 0x1fec4e585750af2 0xe2435487f304ee 0x1fbc3fc84ab0a0e) (w 0x129659a87f10ffe 0x1422495c92b0fe9 0x2a43f04b4789a6 0x183c1aa81c303f2)) (q (w 0xc8c5be830715a6 0x2a62698b07022e 0x281e3078a0706ad 0xb0c2ff85f31001) (w 0x157c307831d06c2 0x93c2cb85950a76 0xe411545ff88f6 0x7a4189892d0066)))) (q (q (q (w 0x2a450387e9063a 0x1fdc3f785ff0fd6 0x1a8c269859904ee 0x1b7c4d086e70c6e) (w 0x11ec5a386e111a6 0xe412782288067 0x11c405489cb0fd6 0xfb41f886c70fd2)) (q (w 0x1a8c31b89a10066 0x1fdc5a386e70dbe 0x166455a827708f6 0x15d43fe87df1006) (w 0x12943fd85790f96 0x12ac1c486a90fe6 0xce28387ef0ff2 0x272c1f980391385))) (q (q (w 0x2a3c20a83971516 0x15d43fe82771526 0x141c3fd85790f96 0x2a63f787f90956) (w 0x2cd42ec81590961 0x2a43fa80330ef2 0x2542019c4ab094a 0x2e426140a98b6e)) (q (w 0x35c4e64277898e 0x128c4588a9287e3 0x1296128822888e3 0xfe2255c3230b59) (w 0x270423344b1810e 0x9d418945078976 0x9fe13f85c08bff 0x20022e0c7f912ad))))) (q (q (q (q (w 0x1b1e24884851486 0x152a458c0790451 0x25461d883970bb6 0x8d611a853d0f51) (w 0xc4a4abc1d10375 0x16524e0c317016e 0x1d41fc49c3840a 0x10441fa49cd872a)) (q (w 0x2cd614e8282956b 0x2d260ca824713b9 0x1d92511ca2306ad 0xb2c5264b518596) (w 0x26164c28358949b 0x2e7a5abc0b30311 0x2d9626584c708b2 0x61411543ad875a))) (q (q (w 0xdbc54e4b69830e 0xb2c4c24b7586da 0x2dde20b8744930b 0x1cd62ae87350aa9) (w 0xeb61fd83ad07ed 0x168a5bdc3c70ab9 0x99c2d149e993d2 0x2e2e1f2841e9713)) (q (w 0x185a5c8c2670565 0x146c4fe4b93853a 0x94c5d34b9586d6 0x2e7e10485729733) (w 0x2e8e09980b502ad 0x2e9e07b80f312a9 0x2c842208459098d 0x110622c84409643)))) (q (q (q (w 0x29925d4c1ab10fd 0xec41fc43938726 0x2eae20889ca94cb 0xa125d6c3b11395) (w 0xebc4e54bb78532 0x2eee2a285909773 0xf862ab83e10ab9 0x11aa5d4cba90fe9)) (q (w 0x159c2ab4bbd81c6 0x2f060718680977f 0xc5a5e1c1430a29 0x2e7e1f08557173e) (w 0x1b6a5e2c62b0cd1 0x2f1e44980110016 0x2f2612482450015 0x2f2e12482450e01))) (q (q (w 0x204c008800b0f41 0x61c0c28222979b 0x2f3e0d080110016 0x89c11180571581) (w 0x2f3600a8bcc9583 0x2f3a5e8c9c11581 0x2f4418b4bcf802a 0x12fc22c844297a3)) (q (w 0x2c00886b48887 0x1e2e3c580150f16 0x186c30b84610ba9 0x4400a87a497a7) (w 0x17ba5eac82b0016 0x120c41148df91be 0x2f6605d84ca97af 0x88a5edc29f0625)))))) (q (q (q (q (q (w 0x2dfa5eec1d3039a 0x116421f4bdf867a 0x175653485d497c3 0x2d22534c1e30455) (w 0x15ac2ab4be38ae2 0x296c18b4be583c6 0xa5c5ed4be783c2 0x174e2ea85d297b7)) (q (w 0x203c09a81310f69 0x21dc24887628bab 0x2fae20d859697d3 0x55a5f6c5630b25) (w 0x2fc607c8bef8102 0x185a5f9c4d315a5 0x237413d4bf58b8a 0x2fde0f4855c91bb))) (q (q (w 0x16cc2ef84bf17c1 0xbc01a822897f3 0x92c123878a97f7 0x1e342bc877697fb) (w 0x2ffe0f18bbe8eef 0x30061e6812d098d 0x28fa601c33506c1 0x186a598c5631662)) (q (w 0xce430b4c0589fe 0xbd46014c078b9e 0x302e20d85149813 0x1e12606c5630c2d) (w 0xc740a34c0f89a6 0x304e266861a9823 0x289260ac3c707ed 0xcc418b4c17884e)))) (q (q (q (w 0x206c24487589833 0x200424487569837 0x1d4c24486e8983b 0x3dc0db803a983f) (w 0x12243b2403b8102 0x12144424c218906 0x1d82611cc210ede 0x1d42612c85b0922)) (q (w 0x30944334c278922 0x12144414c299846 0x2f5c4194c2b8eda 0x1925ebc5dd0bc6) (w 0x291c2d243eb87d6 0x8a2523c42704f6 0x542616c1d503a2 0x9cc18a4c2f921e))) (q (q (w 0x6165ba81849863 0xc5418b81e716ad 0x1aee33586ba9867 0xe2261ac1e91595) (w 0x3ac3ce4c378ba2 0x148c3714c3981ca 0x1bae29186ea8dc7 0x110a28cc5230a31)) (q (w 0x1541f144438172 0xf8e07d8ba680ab 0x30925d3c0390375 0xdc43384c219842) (w 0x30960768c388ce3 0x1c02568c0f315a1 0x10445dd4701802a 0x2f8e0ce8be29777))))) (q (q (q (q (w 0x25425cac1831729 0xda45a6495186da 0x2e062428b80969b 0x2d92353c3670d4d) (w 0xdf438c4b6594d6 0x1c5e28e87168e33 0x2d22380c1a10e01 0x16c42e54b49833a)) (q (w 0x2f364098bcc9873 0xd8261dc3c70759 0xe44ab4c3d85fe 0x31061718360987f) (w 0x2eae5428bab1539 0x310e2f080b70509 0x311629285270b25 0x2772623c2091691))) (q (q (w 0x17845db4c498362 0x2ede004802f0582 0xfdc1c583bd0a0d 0x313606682c09897) (w 0xe4a1adc35b0c2d 0x3dc5b44c4f8106 0x1fc35a4c5181e6 0x2145094c53810a)) (q (w 0x155c1f0857298ab 0x315e00a8b688ae7 0x9240d08bc90022 0x3dc1604bc9848a) (w 0x543744c59836e 0x316e44b800b0022 0x188a62ec5cb0aad 0x31860038c5f8796)))) (q (q (q (w 0x216a631c3c90759 0x21a2632c86b04f6 0x20d2633c8650b6e 0x163c2aa4c699662) (w 0x31b60f1822298d7 0xfe2637c31d1375 0x2f3a638c2290cc6 0x1552198c331065e)) (q (w 0x298a639c59507de 0x109c2cf4a6384aa 0x15c42e98ba498eb 0x4400a818a974b) (w 0x1c0263bc5230016 0x16dc4524c7984de 0x197434b4c7b9152 0x21451c83fa8d2f))) (q (q (w 0x31f62db88009473 0x31fe17a824906c1 0xfd260ecc1d0fe1 0xc52571cae306da) (w 0x2f425ecc13b17b2 0xdec5b84c8183d2 0xfe25b8c37306de 0xf2c2ae4c838072)) (q (w 0x321e039822a990b 0x9ea644c0b10635 0x10144704c8b8912 0x323e0db822a991b) (w 0x155a648c2790625 0x1422649c573040e 0x238c3c740a98152 0x2aac1b6839691c7)))))))) (q (q (q (q (q (q (q (w 0x36450c4c95878e 0xad250cc2d10912 0x3dc3a94c9784ce 0x543a94c9981e6) (w 0x1d9c00587670022 0x10844f4830a8ea7 0x27a626384c3021a 0x61a0e3c1c711ed)) (q (w 0xd8247bc0150016 0x61c5194c9b84aa 0x54008800b193b 0x173c63b8c9f8342) (w 0x94c64d8c0d0a52 0x31dc64e4c9b86c2 0x32761a183470342 0x2c650c35f1889))) (q (q (w 0x328e64d83470686 0xd0c64e8ca10021 0x32766518c9b068e 0xd1c64e8ca10029) (w 0x2fb264dcc9b0686 0x326e64d82550a8e 0x164a64ec7070ca1 0x17ec2fb856306b6)) (q (w 0xcd4189435b9936 0x17ee2bc86cc8bef 0x88a64dc3350c2d 0x1fc2650c1a303b6) (w 0x1d82651c7610852 0x1ed2652c0e301aa 0x329e00880150016 0x1d643bd80d71015)))) (q (q (q (w 0x1d5c06b87f09953 0x3543b44cab994a 0x21f46534cad8356 0x5400586cc994f) (w 0x2f1a657c88b0022 0x6ac4504bc7802a 0x1b44934cb19002 0x32d620b85969967)) (q (w 0x178440580e30fd1 0x38c15b4cb78bbe 0x32ee45c89529973 0x61a65ec2cb06a9) (w 0x275a074c0e901e2 0x2e22078c23300da 0x19ec3874b89884e 0x16fe147826b0b7e))) (q (q (w 0xdd6434837510b1 0x8de53e8237105d 0x297a33dc6cf0971 0x1f9a367c7f11956) (w 0x1d8442d88671852 0x13fc5be88688fcf 0x133428586e70d46 0x131a53ec83910be)) (q (w 0x29740284cbf878e 0x330e0d982289983 0x208a662c06d029d 0x165c116817316fa) (w 0x249a663ca9f0762 0x216434d8783116e 0x19c2738cc702be 0xe241d78c0b07ee))))) (q (q (q (q (w 0x217c41c841b153e 0x332626c86ae998f 0x1d823bac3290ee9 0x218a665c2db02da) (w 0x13643584ccd8aea 0xf342ae4ccf89b6 0x332626d8cc899a3 0x2162669c1690e81)) (q (w 0x49c4aa44c38986 0x335e1de8b1a99ab 0x1d0266cc0b112e9 0x76c1854cdb80f2) (w 0x337e29e886099bb 0x5f24f5c9eb0c15 0x94313817d8cca 0x142c08686c8804b))) (q (q (w 0x338603f82268ccb 0x2182671c3c704ed 0x6dc1144ce58af2 0xf1c57e4ce7810a) (w 0x136c381842c99d3 0x1a6c245848f09a6 0x10b61aa85ad1736 0x10ec2d985530995)) (q (w 0xe840fc8af099d7 0x14243078449079e 0x256439184b70a16 0x19ec349868d0daa) (w 0x134c08b8b130612 0x4a46754ced8646 0x1424224842e99df 0x2c4c11d86c1096e)))) (q (q (q (w 0x256436a84d319da 0xc8c08b83090d26 0x1b060b6885a885f 0x1a6c65e842f0ec2) (w 0x216408b83090d1a 0x217441b809b19de 0x208c19187f10f56 0x10be2cc81db0f06)) (q (w 0x21641e380850759 0x217c42e883719da 0x33be411883903b6 0x27ca678c1130c41) (w 0x33d62cc8cf38aea 0x1764346899b13ed 0x33d4677810d0612 0x33be0ed88230646))) (q (q (w 0x32fa510c3231441 0x45c42c84e7021a 0x76c1918a210612 0x33d61e3864c9443) (w 0x208c2ec899b1441 0x2554677885b0f06 0x202c3c181eb085e 0x180c1a782a30512)) (q (w 0x162c64a442f8402 0xf1c30085550a8a 0x33b45338859094e 0x1b8c505857510c6) (w 0x20dc49f899b059a 0x1d8441c885f10ba 0xc14346869b197a 0x33de3f888230646)))))) (q (q (q (q (q (w 0x1a6c65e87610d82 0x219413383050d1a 0x1b063f888230646 0xd3c151829f085e) (w 0x1e0c40586030402 0x8c0a8442f83b6 0xc2458080df056e 0x333c45b897f0d1a)) (q (w 0xd545cd848f0d36 0x20dc433899b1302 0xc8c3f887ab10ba 0x196c37b4cf99046) (w 0xc240868cea8cb7 0x33bc42c868d12aa 0x15d41aa8ced0d36 0x208c191885d106e))) (q (q (w 0x1bde4cd81eb03b6 0x11ec42c84e714dd 0x22dc3228107118e 0xa9434d869f017e) (w 0x1d8417d8cab197a 0x266c41187f102da 0xe5a05fc8230646 0x165c2ca85490aa2)) (q (w 0x1eb41258839082a 0x78c2ba8863017e 0x27cc3c186f710b6 0x208a05fc5d90b32) (w 0x33e442d899b1442 0x176405f81db0b6a 0xb0c67b40bf8f06 0x281a17dc823127e)))) (q (q (q (w 0x218c20a8a6f099a 0x191643083230aea 0x32f43b085e5095a 0x12b641187f10646) (w 0x15d42af859310c5 0x8b42fa8a0b0c16 0xd5c4cd82cd0b6a 0x12b442d893f05f6)) (q (w 0xc14346869b0e46 0x1fc405f886504ce 0x76c3c188230646 0x92c12387ac817f) (w 0x202c21780be895b 0x216408b8ace817f 0xfe2217c3bd078e 0x331a37bca8b16a6))) (q (q (w 0x105441c839706fe 0x15941e1855a940f 0x133426984c29443 0x156c2d7855f0c1e) (w 0x25a44d0842f0aba 0xc8c1aa869b0d3a 0xe642a68a8a8987 0x13542108b4d0b66)) (q (w 0x2c6c25d826509ae 0x16643468969060e 0x331e08b83bd0bb2 0x32f432286b90ec1) (w 0x20e442f869b0e46 0xe6454646458646 0x135c26a8b4d14de 0x2c6c25d8265099a))))) (q (q (q (q (w 0x1a344b48cc7060e 0xf1c42c81170c8a 0x216c20a8a07077a 0x15d44318a210986) (w 0xc8c41c885f10ba 0x17644cd859913e6 0x281e3c188230fe2 0x1b54217864510b5)) (q (w 0x45c18386930d1a 0xf842ae83c710b2 0x219413383230b96 0x281c1f0c8230fe2) (w 0xf244aa442f8f06 0x11ec2668a6e8c8b 0x180c63385ad1736 0x2fc2174a0790ca))) (q (q (w 0x157c37b40bf9016 0x134c285860f07fa 0x2a3652e8ba6885f 0x57c42d4cc78456) (w 0x21c42f8859085e 0x10be430857510c6 0x10d41168a7d11fd 0x105435f8a3910b6)) (q (w 0x30545d588b307fa 0x26844ac842f078e 0x217c1aa869d0d42 0x218c04383231072) (w 0x10be2ec88610aea 0x10bc53ec5d91335 0x4344dc442f9046 0x325c18380cd19d7)))) (q (q (q (w 0x27dc133897f0d1a 0xb2c49449f78646 0x10bc3f8886513ee 0x2fc217c80b1046) (w 0x24a60b58caa817f 0x231a4fbc1eb0ab9 0x132a55bc4d3156e 0x255421d8ced8252)) (q (w 0xf1c51c862300fe 0x32ac6148ab710b2 0x93c0b9816b10b6 0x17644f9857510c6) (w 0x24a44634ab78b32 0x2fc55b880a9253 0x10ec5b54cef8f06 0x5444aa8761019a))) (q (q (w 0x19c03f80851272 0xc240338a2696d7 0x19c1144a27829e 0x1026204871899ef) (w 0x1c664878637144d 0xf3c21283a10d4d 0x12dc284850b00a6 0x26fc36e830b159e)) (q (w 0x24a432788b70d1e 0x1fc4133885d09a6 0x5cc42d4929822e 0x218a494c80b1252) (w 0x33ee1278cf991fa 0x217c67ec0671875 0x32845064cff9072 0x19443478631060a))))))) (q (q (q (q (q (q (w 0x68c52b4a0d8c9e 0x19c113822903b6 0x1d846558a0d1272 0x1fc4133816b0fe2) (w 0x2836432880b19f6 0x1b3c651810d19fd 0x99c1b0816b0586 0x33ec40587f110ca)) (q (w 0x24a442c8a0d063a 0x285a494c78310ca 0x89c11481db0346 0x2fc6778928941b) (w 0x216c6148c8c942f 0x285c0ae80be94af 0x17644cd84c2817f 0x5b442d84c39046))) (q (q (w 0x1a6c346830503b6 0x208c191822d06ae 0xb2c15a4a1784c2 0x25fc50b87611956) (w 0x9843f883570d36 0x2fc11688230646 0x76c1f04a179016 0x1a6c3468305142e)) (q (w 0x2fc130822d06ae 0x1e0c40588230646 0x16ac0ed82fa942f 0x202c05f82610986) (w 0x2834033868085f7 0x1fc43b08cab0596 0x283653e83548987 0xbec42d816d0985)))) (q (q (q (w 0x208c19180bf04c2 0x32ac52642fb9016 0xbea261c7f10ec2 0x1b0217dc783142e) (w 0xa7414b83e103b6 0x202c05f82fb0502 0x37c31040bf8f06 0x2fe21780be85f7)) (q (w 0x2fc4058ab70f05 0x2fa1f0c0bf1252 0x218a05fc3e102ba 0x166412583e199e6) (w 0xd2c1a687ac885f 0x45c5a684b68d83 0xe64433848b07fe 0xbc4250850b10b2))) (q (q (w 0xa9426684f109fe 0x21742e480c70c32 0x1d042cc883910be 0x256434d896902d2) (w 0x5b442d83570d42 0x218c2668726854b 0x1eb410382470c36 0x256421786c1054a)) (q (w 0x1d0411683570d42 0xa960b6885b02d2 0x1c9e45b868d144d 0x1912494ca0d1045) (w 0x8a41d6891d0366 0x191641c885f16d6 0x22dc393811710b2 0x50436089290d36))))) (q (q (q (q (w 0x1eb248ec7f1028a 0x18642e48b850c8a 0x43408b885909e2 0x24a434d88b70e4e) (w 0x27e2322c7f1123a 0xa941ab810f04ca 0x208c3f88645045a 0x1724606825e84cb)) (q (w 0xd62152c1690336 0x266c266840512ba 0x91c5fa861b10c6 0x10bc15287ad040e) (w 0x216c0b48741045a 0x13fa152c82302da 0x15c4322c61b076e 0x217c2b18644923b))) (q (q (w 0xa941f086459072 0x16644058265063a 0x9963c180bf10d2 0x13fc30a85c70d7d) (w 0x217c2b18595076e 0xa962cc83e11072 0x1b021f0c03112ad 0x255e4348929885e)) (q (w 0x16d42e2869510cd 0x13c44abc9570c32 0x22dc46988c710b2 0x216c1ac869b0d3e) (w 0x257611682cb10d2 0x81c2e4842f0f59 0x13ec494861b0c32 0x1e0c3f8886912ba)))) (q (q (q (w 0xa961528868885f 0x32ac2178929817e 0x208c13287610f06 0x32f2132c80b017e) (w 0x25765ce88b70d36 0x21842ba8bed10c5 0x12543d649f983a2 0x25dc28a44958d82)) (q (w 0x92c59887ac92ef 0x23f4506c863048e 0x170e22685c2942f 0x289e18e861910d1) (w 0x325c29881c10049 0x219c4cd85ed1266 0x219413387ab10ba 0x208c18f83210fe2))) (q (q (w 0x179c29b8a0a804b 0xc2c025814e8383 0x36c06f8b950226 0x7045c882b90592) (w 0x289c2da85a1004a 0x25fc346870311a6 0x99c34d869f116e 0xc7c19087f110ca)) (q (w 0x15d450540259046 0x2e143d6824b10c6 0x266c16686190b9e 0x82c3f8802506b2) (w 0x208c18e822d10d2 0x70650b8868804b 0xdd448e85cf0f59 0x2e4436088631336)))))) (q (q (q (q (q (w 0x88c0d189f911fa 0x1c9c182811703b6 0x20e442f897f0d1a 0x1fc4432826710d2) (w 0x8a41208cda86eb 0x1b042b189f910c6 0x164a2e7c6190c2a 0x191436086110a8e)) (q (w 0x266c2e788fd10c6 0xdd434d835506ae 0x208c05f88691016 0x21a42b18cf886eb) (w 0x2fc434861b017e 0x89a2e7c375063a 0x173a308c92700ce 0x9943c180bf0382))) (q (q (w 0x24cc65083048b9f 0xd5434d897f0d1a 0x1fc440588671336 0xdd42ec82611046) (w 0x173c3c180bf0382 0xdd614c8a508383 0x51c30f816907d5 0x2dc057819b053a)) (q (w 0xa061438281001e 0xc7414085ab0c31 0x2fc43485cf0382 0x99c13288648383) (w 0x9963f8880b04c2 0x92140c4c30f05 0x1d843c18cab085e 0xa94012c8230502)))) (q (q (q (w 0x202c05f82650382 0x13242a88226850f 0x1a043678067021a 0x1a0c31a88c710b2) (w 0x1c142da85a30842 0x1fc46558c970cfe 0x219430c861b1016 0xa0418e8025050e)) (q (w 0x202c0e087610596 0x208c05f88690fe2 0x27ea012c2650f06 0x1340e0c449079e) (w 0x142428580db01be 0x231c4938b1b096e 0x1a4c31a86d512b2 0xe6442d8117060e))) (q (q (w 0x13c427f84fb10b2 0x1eac42f885d106e 0xa0626687831072 0x1fc2143c54517d5) (w 0x12c0e042818502 0x142428580db01be 0x53c1858b1b096e 0x1a344b48959029a)) (q (w 0x45c34d86a1116e 0xc2c4b68b1a8383 0x37c310804b009a 0x45c0a6814f01b6) (w 0x14242128492854b 0x22dc4df86dd096e 0x176443282a50c9e 0xb24313818f0d66))))) (q (w 0x217441b899b059a 0xe6408187f10f56 0x334a1f5c823022e 0x20dc1528627047a) (w 0x152c7ab10ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,544758301901304197518923645014),(19,103375185313602399407587400),(25,14564114486),(29,7305734908138730094727),(32,4706014259679983407852216439144582),(40,1425454),(42,111611974123661),(44,114362766680203),(80,2332729673507802052770283804704802),(84,37783396492990289057349692),(95,7896044233145682206806),(98,282280554205729115229634494482),(116,7932973744041330139274),(120,2398328957001978265617),(190,14352026281799475060742),(194,6457112614357087371398),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,14905419600110310195234),(200,873793445264703622),(201,873797843311214726),(208,107214464712872),(215,1468229558448218118),(220,95668787273862),(221,100066833784966),(224,3579405733429689045504359295168932186398408735),(227,16617053857906804222971016431100248073),(238,1342097980676988938),(239,1342104577746755594),(247,837765199746654346),(282,36574175471422335386845231),(283,8855301942176215605295),(285,123616834470152191827386402),(287,1012731670370424791560442249250),(289,2271877479334687806636249575604240),(306,529896372116492806627217031219),(309,11289920813158069854226),(310,11289920815357093109778),(315,120960977551507),(317,12618090910408166268950),(318,1094477525197996179),(319,511805285337479959051515661745160391819330),(320,5131996863905483431181675263385650),(321,1089971177462849682),(322,1089973376486105234),(323,616566985757479882396976824496),(329,517249969341432039186687935647780430217282),(338,214030157048170323665265427620356195384859029406056479),(380,139104060407995),(381,963137299869344482792256454666),(383,1116994424628682904),(390,13959807115),(408,68915893012529460567990440),(429,139104932995265),(442,139102986346675),(443,14794739153262386675778),(455,23757373539),(457,132504641192071),(459,963884683024203970),(470,8412701696993644462222),(475,132506990485680),(479,181424519471114),(482,139103389311181),(494,1418702609883824188),(496,128105319817359),(497,824246153117778006),(500,1135039062661112010),(501,1311966606577751084688691849274513263983897627708465971231),(504,3247018808625449869326),(516,1013430327044579522),(518,1085463729074946190),(521,1026937277300359313),(525,8892357587952331268290),(532,2066283061724846432270),(534,1393961290849892344165628883266785428359315512),(539,1094495120404332698),(542,1089990970954121427),(543,981902380739747986),(544,1089992620221554834),(545,133055739748507),(546,1089990970954113170),(552,1094495119531794579),(558,34759975017706603835285526),(559,8892398111550401233038),(561,1585333595798167632),(568,75264524646614667106132162),(586,76473524199154695452033110),(587,1414215499172503594),(588,8412692696941886718105),(591,12618090910408166268998),(592,3579082729848245289008),(594,1085463728604979342),(595,9187505488733100589209),(597,37783396492985339442847800),(598,8892294512816187367510),(599,3579064714901121007638),(600,114362498277535),(606,1288077325875011598),(625,8412728729038447247554),(629,1026942225773822146),(630,9335079443522806939842),(631,247603725590029681966163705866),(636,1026944424931295426),(639,1139536064882999490),(643,27506309415048039130251290),(651,96218408804491),(652,1859799),(673,13282160193960348811304),(677,136355079848104),(688,1639371844329504812),(694,111063963394187),(697,1135039062660710570),(701,9530122311),(707,113650833504979999760326712),(724,4464580493531446706232),(726,37783396492985339442855992),(735,36272091640008663909163026),(736,819754099772031030),(737,13724936103172250427444),(741,1982691),(745,9150688575525389566132),(746,8264857502583775559738),(747,8412701696994047443098),(763,1139516821147631786),(765,80273610948655),(766,2535585957496681918855927258693666),(767,1094478076094881962),(770,37783396492999085485949016),(776,86444690144583331139248159),(784,14351864145614343323654),(785,117661301325958),(786,14647012050793696149510),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,3481903),(794,3514655),(795,3547451),(796,37782916774058281973399612),(798,3481873),(803,3514649),(804,3547417),(806,132506252296327),(810,2810177),(811,16242204871),(812,14499591230488700059682),(813,277331515718200797126260490274),(814,14794739135668052885538),(815,14499591248083033849922),(816,3187043),(817,136355079839911),(818,5718927562596719779854),(821,3350827),(822,3383599),(823,8264857497636577525856),(824,1026942225236975816),(825,3186995),(826,3252531),(828,11326598117525976858630),(829,27808651491857247890653210),(830,1589839395187032124),(832,2066283061724846407694),(834,3547447),(835,614054529363309102598229131288),(837,3350841),(838,3383611),(839,3416379),(842,13872496542762679066649),(843,11695686131284848214050),(844,80273610948675),(849,3547457),(850,3187015),(851,3689727158897085054986),(852,14698619093),(853,14647165200672710262850),(854,3318087),(855,14942313105852063088706),(856,15052993570294320398402),(858,711649014735487006),(860,8412728726838417309849),(861,2711851),(863,1085492868750647490),(865,981904030141407378),(867,819708464468508697),(868,194065882890254),(870,80273610948710),(872,2842911),(874,3514715),(877,1089951383434608754),(881,2040035),(882,1080944184179867760),(884,1116972981198831736),(885,1859767),(888,2271889873848535090615370251567138),(891,9150670557827808493710),(892,16242278619),(894,9298249016216001405142),(895,1418702609883955260),(896,1026919683100868776),(897,3383667),(898,3416435),(899,3449203),(904,1085489020191482032),(907,2454431560583041301546289728946210),(908,130872714015360478022459418),(911,1896081970556502072),(912,76473708761178723719946440),(914,76473450448209949163585730),(919,7121285487298574753916),(921,8855148803293056737310),(922,1017924578943811722),(923,9597493264),(927,1292583126337929242),(937,810742502202212376),(938,120411087569097),(954,123617277192009961460531234),(955,11678236702),(965,810742502202261534),(971,37783396492987538466111536),(972,819751350858604686),(974,819735405792378934),(976,837749804301860922),(978,864771402066083904),(979,792356585627828945952193339446),(980,4464580488581832179760),(982,963869287847886934),(984,981864992377716826),(986,1008886590141939808),(988,72846488431799447537066040),(990,132505581207753),(992,10588976081698453446681),(994,1139540462862344379),(996,1135006073687965820),(998,139103322177744),(1001,16107618358),(1003,34760011924706101771681818),(1004,37782510941183410327478320),(1005,117661704495298),(1006,129755929501835),(1007,9335137994166119268546),(1008,282280554095039643588122443794),(1011,614085967227338093559166804016),(1112,96768768655505),(1113,13557637262),(1114,1966254),(1115,3383583),(1116,2629919),(1117,176473696845846),(1118,1117015863091576921),(1119,2842945),(1120,157784281153584),(1121,2398346971950243594262),(1122,9150666047626010296409),(1123,1288079525166702614),(1124,86447346669393529881427990),(1125,846779546028163211),(1126,846779546229465235),(1127,819742553758810166),(1128,157784281120816),(1129,3449209),(1130,3088705),(1131,4464634540573453647920),(1132,8264979067335235330075),(1133,16107962464),(1134,34760196396652087829258262),(1135,4464634536726975152184),(1136,4464634536726706651192),(1137,16107421726),(1138,8080547697181970358415),(1139,981886980193509403),(1140,2892063),(1141,131951999377438),(1142,3088695),(1143,2892087),(1144,3579064711049407315982),(1145,136355548954727),(1146,1080943082252017745),(1147,68915929865476964667949194),(1148,4464634531777360625712),(1149,3579064711049407315990),(1150,14362222678),(1151,14765744338),(1152,1933507),(1153,1094495670428688586),(1154,1135032465121534106),(1155,819751350858530950),(1156,226513421869144),(1157,16643981425),(1158,16644964472),(1159,3547423),(1160,1950108670390165518),(1161,102816082608270),(1162,16107913306),(1163,4612172460519632535612),(1164,1094478076094898346),(1165,2482463),(1166,76473450448196203590320301),(1167,10551947485560669921311),(1168,16107651130),(1169,1585329197751664657),(1170,16107700288),(1171,1288079525166702606),(1172,73450139585821868113125462),(1173,871577495398832338861931757622),(1174,8965991420966902775942),(1175,64684873982283097050497158),(1176,968374535870169230),(1177,11437526296992653131814),(1178,2804242887868810387462),(1179,8892375604000108110000),(1180,1288059732078305294),(1181,139104596893867),(1182,2629947),(1183,4611978784842518511658),(1184,7674737343057508827270),(1185,139104396050640),(1186,132506990739681),(1187,12876277769596593307714),(1188,247617025508246573941046968386),(1189,139104396001482),(1190,2398346971950243561486),(1191,68916852360296740290715791),(1192,1049453075944235176),(1193,1288077325875011610),(1194,963850593868234838),(1195,4192884503458844172305201215886651245881384985),(1196,3514721),(1197,2892097),(1198,2398346975798534291481),(1199,1896046233139855382),(1200,157786428899408),(1201,3121473),(1202,9150404751430072582169),(1203,106114683740217),(1204,3383643),(1205,190771777732696),(1206,2842939),(1207,2580767),(1208,85221144477754),(1209,1134987379708313724),(1210,102816284008602),(1211,8412728728488490205378),(1212,1013426478418231360),(1213,13557612625),(1214,14765744323),(1215,3383607),(1216,4464634531777360658488),(1217,2629943),(1218,2398324453952576495638),(1219,2810167),(1220,1292563883072208918),(1221,16980418780),(1222,3449175),(1223,2810143),(1224,3247018808625449877526),(1225,3383639),(1226,3088727),(1227,2547999),(1228,7896026205551691227270),(1230,9150593984536427307062),(1231,2892119),(1232,3416445),(1233,9150593972441799458873),(1234,15168307339),(1235,96768768688287),(1236,14315123807345938333762),(1237,869297544769192109),(1238,16980418748),(1239,1139516821147631770),(1240,846779546229497995),(1241,102816149790886),(1242,842269348257251467),(1243,129755929600175),(1244,96217939001494),(1245,1085473625686343855),(1246,2580791),(1247,3416411),(1248,103366643761299),(1249,1085497266528559277),(1250,118211460276366),(1251,12765664863547799822362),(1252,1135030815182258288),(1253,117661167575174),(1254,118211459817607),(1255,37782510941179012280967216),(1256,1966275),(1257,981847947531182163),(1258,1089990963436904531),(1259,2398328957551734079502),(1260,13288718411),(1261,102816149790859),(1262,9150670557827808231592),(1263,869295345141883022),(1264,869297544702107818),(1265,34759975017706601956188174),(1266,1135039063399211180),(1267,1441187618644942865),(1268,544759813427198308464242081834),(1269,4612208495362153349176),(1270,846837433184856283151939657753),(1271,118211057139847),(1272,13288718417),(1273,7651246166),(1274,102816753819802),(1275,124258371362955),(1276,9335016368385656414294),(1277,2028448957264014187361744988487686),(1278,2028404384168011861222355525255174),(1279,13872496542212319518776),(1280,1062973769357050028),(1281,1085495067169652879),(1282,9298275992726473170974),(1283,40214035490345885029913842492155330616),(1284,16710942806),(1285,8053899350),(1286,76472675621885366284189782),(1287,7651115062),(1288,828762947891413043),(1289,114359343890567),(1290,13651153631026661179442),(1292,4464580488031405129753),(1293,117658415185936),(1294,8412728726288929980610),(1295,1116976274834137143),(1296,16174915754),(1297,2398346977998698528794),(1298,27808651550416138681237526),(1300,1139516821147566234),(1301,3121467),(1302,15167873163),(1303,14698463374),(1304,15167774859),(1305,139104396001450),(1306,1666466560019808306),(1307,96216797241383),(1308,111062486999175),(1309,102816149790862),(1310,139102985822269),(1311,139104597450972),(1312,7084261359569871495198),(1313,16710811702),(1314,13651108582383788974135),(1315,34760233285634986286137366),(1316,1292583676697788442),(1317,76472970792326687528386754),(1319,68916704763853643288092819),(1321,139102986403957),(1322,76472970792329436844343438),(1323,41210611658967890494115642141108011025),(1324,130303873360014),(1325,103915594293390),(1326,96218677321870),(1327,34758794281953104282992662),(1328,11585073225236054728730),(1329,1085473625686335657),(1330,128107064926350),(1331,16175087821),(1332,96218878623886),(1333,14698438810),(1334,213860112490506),(1335,132506252443864),(1336,139104597278907),(1337,96218408665137),(1338,1139544860908855483),(1339,1139547609688088764),(1340,7416487435123968778406),(1341,2515308503280075497729613917339700),(1343,9150449786876590481433),(1344,91819892490375),(1345,8080624275417260540046),(1346,114362766712991),(1347,9335169527061703000269),(1348,8855301946026721869968),(1349,9150670557827808493768),(1350,7342623892687260278926),(1351,8412728726839155589314),(1352,132506990682288),(1353,9187505493132019597506),(1354,8744783628215627874498),(1355,13872496542762007986201),(1356,113643639274792352479641625),(1357,37782916774043986845720624),(1358,111063963394207),(1359,132506252296390),(1360,819751348979458182),(1361,103366643802266),(1362,990912329109119178),(1363,102816283836555),(1364,1135039062661095628),(1365,14698545350),(1366,1139544861244612796),(1367,12618009843415447429145),(1368,6715398548333900587023),(1369,3579082729849721864214),(1370,132504708784326),(1372,64383048328715367900954771),(1373,1288077324264357913),(1374,3394610777814538117142),(1375,1292566082363932698),(1376,7158129430352400441490),(1377,14020088512500852293692),(1378,3579064714900986707990),(1379,132505110650929),(1380,931027632500442595834974445593),(1381,134702725243050),(1382,3579060201952221806617),(1383,12765709902292852490266),(1384,5866744739803985289270),(1385,3579082731499056414746),(1386,1562812850090295378),(1387,4464503924087350042638),(1388,139102986395821),(1389,16980394189),(1390,1292563883072307222),(1391,2066283061724846440470),(1392,7626953570371634206016490371997718),(1393,119311374614730),(1394,12617969311018800898073),(1395,120409141239986),(1396,14027178129),(1397,188568324718606),(1398,4464548965583463874585),(1399,3247018808627060531226),(1400,277331515718236839119298248748),(1401,97318457368710),(1402,13556654151),(1403,209463475404888),(1404,4612208495364301095000),(1405,4612208495364301086808),(1406,13960298631),(1407,12214255663),(1408,123615100291544634567647238),(1409,1441220608355999797),(1410,87421510402187),(1411,14020966716625669070901),(1412,277331515718236839119298248765),(1413,117269494144196338226946082),(1414,3514711),(1415,3579082731499056414794),(1416,65289890366482862352572564),(1417,4611978784841981575194),(1418,122407096840658888262115334),(1419,8412728725189686788290),(1420,1441187618846318617),(1421,12765561280205473407007),(1422,851283146058317978),(1423,13651113095330674655303),(1424,599229175598864247485581377675),(1425,11437373169657520209951),(1426,544755279439118142566552436874),(1427,102816485294234),(1428,1085497815613186190),(1429,207262304403512),(1430,4464580488581832212536),(1431,1139544312227045589),(1432,139104395952309),(1433,106115422896282),(1434,1103514961828012178),(1435,132506990280809),(1436,13651153631026661310546),(1437,4021727996733640753158),(1438,16617053857906804222948496783695994914),(1439,120960977551387),(1440,9335169527061367455956),(1441,74962293173692761871327432),(1442,3039579),(1443,1585335794821455960),(1444,1117025214578155693),(1445,176478126538832),(1447,1089975025887764626),(1448,8264825944946160115767),(1449,132506990485703),(1450,1121523865061097589),(1451,873796744135131270),(1452,132506319544525),(1453,4612208489316651565116),(1454,3579082729848245289016),(1455,73146911988722182323912850),(1456,8929066404872709161106),(1457,3579082725447916797974),(1458,8412701700842472407194),(1459,103366643761291),(1460,7158124910807975280774),(1462,8929215044004330766538),(1463,1540347076943732806),(1464,138554572824763),(1465,1860102650487038022),(1466,13087662239),(1467,1085490669525139472),(1468,1441220604597854264),(1469,15168397482),(1470,1441220604597854256),(1471,8929070911221921120426),(1472,3579060207452397232153),(1473,139104060407981),(1474,16980345005),(1475,7084346957107501006992),(1476,111829918476942290041921591),(1477,8855446083207178027152),(1478,1558357077607989274),(1479,76473450466229296280797378),(1480,11437499272096421175334),(1481,1139540460714762419),(1483,960671696029296940649682370594),(1484,1085473625619234989),(1485,4612208486566060326968),(1486,1288059732078313497),(1487,9298240001317547622554),(1488,120410079993883),(1489,986404327542382734),(1490,76473708765689468830515373),(1491,109413622153383),(1492,1008906378531954727),(1493,8892294524910680924294),(1494,128107467563142),(1495,11584893080700599877643),(1496,921139219441970303187357958226),(1497,139104597016749),(1498,16443465941),(1499,57128607994349596349423751),(1500,119311374540934),(1501,136905372827849),(1502,12617969311018801094687),(1503,132506319167658),(1504,3209985700644520189966),(1505,123709555343515),(1506,11031450212346624032774),(1507,8929251051358054056050),(1508,8412584591307564245134),(1509,564559297937638673671957897362),(1510,837768498281513018),(1511,8412526042313250930856),(1512,7158183480145401471146),(1513,9335169527061367193780),(1514,864790096045736000),(1515,864791740279365696),(1516,986399381686542483),(1517,102816753819818),(1518,101716571013289),(1519,76473487157030168680571050),(1520,995415378779332754),(1521,1139547061341249709),(1522,139103388950701),(1523,842269349196808334),(1524,9150566928848098377817),(1526,139104396050608),(1527,788217356300238983),(1528,968370137823658119),(1529,4612122917624928157722),(1531,124258371461295),(1532,73753441132047226266411154),(1533,96768768532615),(1534,8892141388779454971934),(1535,132506319184045),(1536,14765744267),(1537,1139516821147680944),(1538,9335115476166841483452),(1539,1139547610761617589),(1540,9335174003719671251113),(1541,72846193360509896266252482),(1542,139104597450940),(1543,8043492053604476100638),(1544,990876590350106685),(1545,139104060145757),(1546,14698545294),(1547,34760011924705551143452694),(1548,869297544030929050),(1549,9150422813659485626426),(1550,9150548930945954291766),(1551,74959009283906837427200087),(1552,1008923974476701785),(1553,1117015863091470423),(1554,716156463526002742),(1555,5829855740962542395422),(1556,1117015867252736089),(1557,8929233021562488823895),(1558,128104850071694),(1559,238046347968526),(1560,846779546430816403),(1561,58639839069350577686372486),(1562,134702725243055),(1563,76473598022154291630325941),(1564,1859763),(1565,1026941124584095886),(1566,74960522106096258035064984),(1567,128106460790951),(1568,869298094457921712),(1569,837770148085915803),(1570,16175112368),(1571,1117025211424039085),(1572,614091105974070521880817033383),(1573,515043205641529215043431448602),(1574,828762948696850455),(1575,132504641331335),(1576,58639654547857848767987850),(1577,788216806007496734),(1578,114360954577031),(1579,4624869764775942602002249773301894),(1580,6789226075725204021383),(1581,1116991675178483832),(1582,16242278570),(1583,117657274769542),(1584,14362460299),(1585,8412701692592913498251),(1586,846818694760842776950768074774),(1587,9298249001915302977622),(1588,8892321541011289374784),(1589,1085491769037635761),(1590,96768768712870),(1591,1085473625417834557),(1592,9150634513634136809614),(1593,1085497267736412303),(1594,13651113095330339184727),(1595,124806650757288),(1596,8412557571359201657000),(1597,9298249016208954138736),(1598,9150404784419448447030),(1599,1121502422705234089),(1600,873801694353686703),(1601,114360417632391),(1602,15167996043),(1603,788223404419457159),(1604,842270998262898835),(1605,103367622207080622914215958),(1607,824254950485901447),(1608,846779546565165203),(1609,1135039062660751530),(1610,120410886242504),(1611,11437499272096421175318),(1612,6752224486891466080280),(1613,1139544861982597307),(1614,3039519),(1615,76473450448213795239461032),(1616,96768767647783),(1618,963853886832238615),(1619,1008905284121591904),(1620,7896044219949998620695),(1621,963870386016215063),(1622,5608057922228349820951),(1623,98967590600806),(1624,1116992771199459367),(1625,10551947470166701629457),(1626,132506721845393),(1627,1094476967924981783),(1628,11437373169657520111647),(1629,1445703312832978970),(1630,1441187618913443865),(1631,14765744282),(1632,93469830922286),(1633,792729753027199111),(1634,1288055334031802385),(1635,896316393150300302),(1636,122408351372412926619615298),(1637,8301998670015780888633),(1638,131955757473878),(1639,123315045737123898500644930),(1640,124259512172683),(1642,7896048721899419648086),(1643,12766061180315008196639),(1644,842270998598443155),(1646,1414224295198343194),(1647,963836848294928470),(1648,96768768688267),(1649,14765744275),(1650,14362001455),(1651,100617126535303),(1652,14698545287),(1653,96217938968603),(1654,120410617757843),(1656,963137300016918435382201303046),(1657,7651336278),(1658,132506252435591),(1659,96768768655375),(1660,16107880534),(1662,1026941124584095759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec35e823d080d 0x1abc358865f031e 0x14242858449079e 0x26fc36e8b1b096e) (w 0xd64152864f116e 0x216c08b81c107d6 0x13fc27d88590732 0xa04190831f09e2)) (q (w 0x1eac42f885d106e 0x1e0c41187f11072 0x112459e4281899a 0x12dc15885090642) (w 0x32f458c8359079e 0x2d8c4df86310dba 0x193c32888b70382 0x216c08b88c7157a))) (q (q (w 0x13fc27d88590732 0x217c42e883709e2 0xb2c26688390f56 0x9414087611956) (w 0x21a43f8880b04ca 0x963c18823017e 0x255c42d41c182b2 0x1a7c469815f10d2)) (q (w 0x1d84165822d06b2 0xa060868cdc84cb 0x68c04389b90456 0x99c64b8b91019a) (w 0x25fc346826510ca 0xb2c11683590d36 0x16d451f42658ec2 0x43454081ba854b)))) (q (q (q (w 0x2e4433f868f0616 0x8a40ed81a313f2 0x21941338087044e 0x9943b082cb1252) (w 0x21a441180250382 0x70640587f1017e 0x250a132c5c50c31 0x101450d42b18a8a)) (q (w 0x30a41fe82b110c6 0x1a844ac85090a16 0x13fc266822d06b2 0x13ec42d885f1072) (w 0x158c1db42b182b2 0x217c41c84ff076f 0x5643b082cb0562 0x208c01281c10fe2))) (q (q (w 0x9667c80bf10d2 0x70634d868d14c1 0xb4449188ef192d 0x1d846558c2910ca) (w 0x219c3f8816b092a 0x93c43182450492 0xac642d824d0e82 0x13c465588c710b1)) (q (w 0x2e2c1fb43eb82d6 0x243c1f544079166 0xac4266850b0dce 0x9343a0885b080a) (w 0x1e0c0b9824f10c6 0x2fc434880b02ba 0xa8430c424d804a 0x75e0eb8bec8563))))) (q (q (q (q (w 0x75c4318a5314ad 0xbfc3a082b10f5a 0x5ac1b0816f0586 0x219c05f88690692) (w 0x1eb20ebc24d004a 0xd2443442b18ad6 0x921f5c025017e 0x21620ebc1d702e6)) (q (w 0x1b9c48788c709e2 0x13346558c290a12 0x217c48e442f90b6 0x337c2f644499072) (w 0x1b8430b88d30b6a 0x218c15884050a16 0x5d43d687410892 0xb0c21782ed05e6))) (q (q (w 0x21a440583eb06c2 0x13341268025017e 0x936433885b03ae 0x94126815d0f05) (w 0x2fc43481d709f6 0x75c1ad8cf883af 0x9605f8869004a 0x9405fcce50fa9)) (q (w 0x75e12c8cb4804b 0x189c126c10f19e1 0xbee06d82fa8563 0x1afa1f5c4d30c19) (w 0x170c2d2442f8b9a 0x1984387838f0b42 0x1862224c6270c5e 0x158c2ca44938b8e)))) (q (q (q (w 0x130e6558782892b 0x2fe2264c47b0a29 0x165a2d1c5b30172 0x178401245c3882a) (w 0x1bb4295838e8b9f 0x123c4698cc90bda 0x2e6c2d6842d0d3e 0xc8c5cd442d86aa)) (q (w 0xc8c21688648c3f 0x20dc42e880b10b6 0x219c43485cf18ce 0x28c402e83ac885b) (w 0x8b438c46458aba 0x45c56187970e5a 0x2aaa32fc32309a6 0x165c6388085175a))) (q (q (w 0x142c1fe858910c6 0x1e5c395822d12b2 0x202c191885b1586 0x2c4451746b390ce) (w 0x23941bf86a90192 0x2ffc2ae8b6d098e 0x172c2ba8863078e 0x1acc266883910c2)) (q (w 0x219c405865f10b2 0x197e05f885b10ca 0x173c32f81590f05 0x10b416182db0ec2) (w 0x942ee886910ce 0x7fc103855a885b 0xc1405280c48b9f 0x177401240c58612)))))) (q (q (q (q (q (w 0x10b621688228cbf 0xbac3d68c471749 0x29cc3f346b385ca 0x30a43dc83fd07de) (w 0x219c16182bd0d66 0xb0215ec0250bc2 0x19ec066831d1726 0x1eb459884cd157a)) (q (w 0x158c012824b043a 0x1ace405811703b6 0x125462483ef0451 0xf1c42c82bd0d66) (w 0x158c5198555077a 0x9442f86eb17c6 0xa7c30b42bd8f06 0xaf443146b38542))) (q (q (w 0x2cc40a18156857b 0x7ac1f184ad043e 0x21c61646bd804a 0x28cc35e8bed13ba) (w 0x94375885f0ac6 0x218c2168823057a 0x33943ea88fd0cbe 0x10b627f8a76857b)) (q (w 0x942f08ccb140d 0x208c4058323057a 0x219c4308ccd10d2 0x1bda32fc0250bba) (w 0x19c4318563082a 0x217c45b89270aea 0xd62360c86110b2 0x158c54846cf9996)))) (q (q (q (w 0x1bde430857510c6 0x1b0434d86cf045a 0x208c433865f057a 0x1af451946c19016) (w 0x1bac2ba86f710c6 0x1b043c1802510c2 0x1bda35ec65f057a 0x13944308575141a)) (q (w 0x2fc32f82bd0d7a 0x197e2a48388857b 0xaf601285dd0579 0xd5235ec05b0b9d) (w 0x19e413646c1859a 0x22bc26988768cf3 0xd5430385ee8d9f 0x79c5b346f78e26))) (q (q (w 0x1c6630385088e1f 0x472393c9971971 0x228208ec6250c96 0x214114464b8af2) (w 0x23c1d2803e8e83 0xda4237403f811a 0x8a4028408d86ca 0x19c0d1820f0ec3)) (q (w 0x29433c420f845a 0x151c2cb40a58302 0x1e5e56080508cf3 0xb243d5c23d06b1) (w 0x1fc62bc80508fcf 0x216e0718add12a5 0x21c2196c6970659 0x1fc52e46978af2))))) (q (q (q (q (w 0x23964d083ea90bf 0x2532477c5791145 0x2f9c028491d80da 0x255e0f48c869253) (w 0x24724cbc0850455 0x120c284491d8466 0x27e626988dc9337 0x105c2a382570b2d)) (q (w 0x287c4b2875684af 0x287c53f875a92cb 0x16a626985a8940f 0x119465580d90ea1) (w 0x285e0f28bbe941b 0x23de0d0801111ed 0x2f0248dc91b0979 0x158c4534a1b80da))) (q (q (w 0x29361c5849e944f 0x1d0a528c893178d 0x1e52529c74f09a6 0x8541854a57981e) (w 0xc241068356842b 0x193c45b868f0d36 0x14341fe87b8841b 0x120c1668b5c94e7)) (q (w 0x29f62bc887e94ef 0x2c4a539c48314e5 0x8344938213042e 0x17aa53fc323022e) (w 0x1fca540c5210a3a 0x2c2242cc85901c6 0x2a46304860d07ae 0x257a0d7c39d035d)))) (q (q (q (w 0x33524afc6510422 0x1dd46674ab78256 0x2cf614e87009613 0x2d360038009027d) (w 0x2cc25aec1170fd1 0x49c3da4b67899a 0x39c35a4b6b8256 0xb3424185f29717)) (q (w 0xcec19b878a9727 0x1eb619b87ac972b 0x2efe2e082cd18b5 0x4400580150dc9) (w 0x46408d862a978f 0x2fae0ff88f68233 0x1e525fac3471749 0x1b925fcc81d124e))) (q (q (w 0x15e43c64c0f8aee 0x319e1298360988f 0x1ec2638c8e91245 0x321e00a80110016) (w 0x321a5e3c88f178d 0x124440d4c8790de 0x328e47b85f6991b 0x33260a8806d0e75)) (q (w 0x332e3b88491115d 0x1cc2646cc8d0eb1 0x1cc608b8cb31576 0x11943988ca91991) (w 0x1dc424288688e63 0x332624287689967 0x2694666c3c70e69 0x26961fe820b0dd6))))))) (q (q (q (q (q (q (w 0x264c373890f13d9 0x2694623850d0dba 0xe2c51749a5899a 0x142436e899308da) (w 0x243c06b815100ce 0x311c4d285090dce 0xd141a08c86934b 0x2694269869693db)) (q (w 0x21243dd80a119a7 0x335645488a510e6 0xfe420b87310e85 0x11b4033806d0716) (w 0x1b74487899302a2 0x1b44f147318dce 0x5bc45688790e9e 0x40c398850919a6))) (q (q (w 0x12144d285e101ae 0x26942f08cd48207 0x40c2bb8579090a 0x15de0cd8bf48207) (w 0x172c398c5631401 0x31823a1c20b0aee 0x1d0c45a49a59462 0x82c2ee85e10206)) (q (w 0x23dc1978ae68207 0x1574293856718f2 0x40c37583c70aaa 0x280637586fc8e87) (w 0x1d0e2f084650e86 0x1edc42285fd113d 0x15e42fec8711146 0x21cc4fc88a49463)))) (q (q (q (w 0x1d0c5184ae79152 0x2cc23a1c4850bc2 0xc4c18a88f70286 0xd6c5fac57718f2) (w 0x178445a8335135a 0x1d0e10581030e86 0xba412a833306c1 0x178451884651402)) (q (w 0x28060818743090a 0x280460182551169 0x82c3a182e90206 0xba65fc88788207) (w 0x1d0e40e811710f1 0x219a500c5e319c9 0x22d25fcc5e30bba 0x40c5004cd38416))) (q (q (w 0x28061a38c668207 0xa125d9c3471765 0x174c5d94c67853a 0x311a1a3c3470ad6) (w 0x81c12e41038206 0x15ae2bc876884bb 0x1572081c16b0206 0x133433245d3830e)) (q (w 0x40e0ae81028ccb 0x33563b5848510c5 0x336e3ac84851015 0x8da629c08718a5) (w 0x3b464c42378416 0x28361538a0c9933 0xd1a2bbc35b0aed 0xdec3ed43478336))))) (q (q (q (q (w 0x2ede0188bb68fb7 0x1022466c0b31199 0x31144ee440986f6 0x2e960cd8ba493bb) (w 0x196a578c51f15e1 0xdfc143465b8a3e 0x175e53585d6850f 0x9fa49bcc45126d)) (q (w 0xde4143427f9502 0xc4c2938700850f 0x23da1bcc9e10aae 0xaec18949e18406) (w 0x328e3808ca28577 0x3376081816714f9 0x2aaa081c10314f9 0x278c1f888710716))) (q (q (w 0x1d1c3b4841500da 0x278e66985790f1a 0x278c66fc579113d 0x278c244856a93c7) (w 0x5ec0bc864b19ca 0x17742f08cdd0206 0x278e04688368207 0x26ca66ec2090ae5)) (q (w 0x9e40c449b38362 0xde60f4837899df 0x2b9a678c5750bf9 0x33c43c7876b01ae) (w 0x236c67c8c2902ba 0x202c241880e95cf 0x1bf40b58ae69017 0x2dc45e846fd8b96)))) (q (q (q (w 0x12243b44ae783d2 0x5cc37e4b7190c2 0x31142b38bce8dfb 0x26ec12782e313ba) (w 0x40c37e8a6300a2 0x31144d9833085c7 0xd7c37e810300a2 0x1544311433185c6)) (q (w 0x10440204cf1844e 0x31cc2a883f50b16 0x277c1118bb7125e 0xd041a28bcf0362) (w 0x172c1af8c4502de 0xd74081833100a2 0x1060b586fd05c6 0x1b6a171cbad0b2d))) (q (q (w 0x13342db833184ee 0x31821a2c60f0c16 0x120c434435d80fe 0x178402046fd910e) (w 0x21a60b9887e8083 0x24be2ad821f07ed 0x22a45dbc5751145 0x1062f1804099f3)) (q (w 0x1f9645085790fc9 0xcd453189ad17e9 0x298e02088b50bc2 0xd1c1bc82491365) (w 0x10453185cb066a 0xd0c62043478bc2 0x298e0ed830486f3 0x19c5174bf5863a)))))) (q (q (q (q (q (w 0xe2c487887102a2 0x23ec5c086e7022e 0x1d1c47a80d71246 0x21843b4878d10fe) (w 0x33f44394c418aea 0x2aec4638151021a 0x23fa67dc0d7111e 0x21cc67fc421099a)) (q (w 0x1b74645846b0a12 0x33ec32888b7131a 0x22043c7876b01ae 0x31044538863114a) (w 0xd1c4e8892102de 0xd1e0b58c2902ba 0x229c43184831101 0xd1e0b9834699f7))) (q (q (w 0xd1a680c80b1035 0x40a1a3c5e30bc2 0x31ca081c0510bc6 0x2f3c2e589df0ac6) (w 0x2f8c62283790bc2 0x1041a38103049e 0x40e0f088f68083 0x27021a3c52f0e3d)) (q (w 0x81c4f243798412 0x1fc113855b07ee 0x1b3238fc1eb0796 0x340e37289df8aea) (w 0x21825cfca2d173d 0x7a42ae83c70bfa 0x22d42f185cb0aea 0x2e7e0f38b9e9a0b)))) (q (q (q (w 0x155c2b983790dc9 0x34141bccb9f03d2 0x21825cfc5cb116a 0xde424185750bc6) (w 0x17842e58b9f116a 0x134c671887086f3 0x227c4ef8605099a 0x22d42ba871f1146)) (q (w 0x134c57b83ea8c0b 0xf1c1f4827693bf 0x2e7c4ef8872973f 0x31ec191871f0dca) (w 0x248449286051152 0x1041bc88b50b96 0x31ee2f182bc8c0b 0x1043028d058906))) (q (q (w 0x2da21bcc5e106f2 0x9e40c3460596ea 0x2e2a5b4c317062a 0x133455940ed81da) (w 0x2ace26584c70842 0x1a9a186c0710619 0x113625c84b7089a 0x8fa5c5c5cb1909)) (q (w 0x100434d86b11632 0x8fe0a688fb116e 0x18c2b48097083d 0x1fc11383f71166) (w 0x18e0f583cb0ab6 0x18a04bc1eb19a1 0x22d41bc80638a06 0x15c2f18c5e8803))))) (q (q (q (q (w 0x9e418d44018802 0x133c11f4c5f83d2 0x21c408b8abd09a2 0x1e431183bd078e) (w 0x1da4620878d05b6 0x140c06680e701e6 0x15d444488450f6e 0x25a448483f8847f)) (q (w 0x141e28384bb0716 0x141a484c5e113a9 0x249a283c623077a 0x141c033873718e2) (w 0x15d443881171212 0xf1c27882768e6f 0x8fc4dc878d0e6e 0x24842ba882d057a))) (q (q (w 0x234c2c3423f98be 0x161e37386e10d46 0x14342c485850f51 0x178c11f45878b0e) (w 0x1046818c5f1a0a 0x8fe20088b506f2 0x8fc20081271a05 0x47c39b878c8f53)) (q (w 0x205411f8d031a0a 0x10043d4857510c2 0x13c447f47378082 0x8fc68180b90e6e) (w 0x8fe2f183790802 0x26e239bc33f16d1 0x18c37287a981e6 0x242611f88b506f2)))) (q (q (q (w 0x310652e85cf04bd 0x2424090811f0dc9 0x5a43a44121847e 0x1b9462f88b49213) (w 0x17844524c71847e 0xef457a4d07884e 0x1b7425d84670a1a 0x194445b89bf131a)) (q (w 0x141c03389270c9e 0x178c08b88631a0e 0x205c090878f10e6 0x13c42634af5847e) (w 0x18c6388af5078e 0x31c46828379116a 0x22d41bc804100c6 0x31c62f18cfa80c7))) (q (q (w 0x140c638812715e9 0x8fc03184010dca 0x142403386c895eb 0x23fc52584cd1166) (w 0x2e46388af5078e 0x140c20086e5002e 0x4843c7888f06f2 0x18e031810d047e)) (q (w 0x243205cc07b1261 0x60c2d2406380c6 0x172c4d241218302 0x18402c41818bc2) (w 0x6062f1818080b3 0x5c24187370bf9 0x178c2bc86cd10c2 0x6220c1c18100a2)))))))) (q (q (q (q (q (q (q (w 0x7a418d855d06de 0x172c0c1823f98be 0xb020c1c5e10302 0xb643d5437981ce) (w 0xfdc22f85588803 0x117e0f583cb00fe 0x20522acc7210711 0x120c51845fd8af2)) (q (w 0x28cc1008ba48d93 0xc8c4ef47218e62 0x1cde45187318b6e 0x172c39086c918f5) (w 0x18c020818300a2 0x1cc44b947ab8bc2 0x1cc63d287a10db6 0x234c24f852f0bd5))) (q (q (w 0x142436e86e11326 0x206440e85b709a6 0x167a498c483102a 0x1b7408b8703140a) (w 0x25ea518c50915a6 0x1b7425d850d077a 0x249c32788b7137e 0x295c08b850700ce)) (q (w 0x109c1c585351462 0x45c033850692f7 0x14242698a5705d2 0x1b2c4c9890f0dba) (w 0x1cc43d4897b093e 0x6043d589310906 0x60c02082bd084e 0xba439b882c85d3)))) (q (q (q (w 0x10415e89310906 0xf4c49a42e98306 0x3844938b1b0c1e 0x243c4b489a1118e) (w 0x1b9c36e86df0f22 0x134c19185090f52 0xba441887bf115a 0x120c398809b1262)) (q (w 0x60c0c087ab057a 0x31cc11442e98082 0x2f3436fc24b0362 0x109c58784cd1662) (w 0x158c2aa83bd1032 0x1b7c00a47378b96 0x24d62b18b311316 0x1ea44b48b1b0f21))) (q (q (w 0x142458786dd084e 0x61c39b8935099a 0x28cc2aa83bd06de 0x120c1748be30ac6) (w 0x6040c18041057a 0x178c2e580630f56 0xba639f89268303 0x1ec20c0c5e10301)) (q (w 0x1a5c02885cb08be 0x6c4111473780c6 0x159c5a447ab8496 0x22c453380649463) (w 0xd3c12581b1028e 0xd3e00782710e02 0x115c08581690085 0x2f40d8843d06fe))))) (q (q (q (q (w 0x1334061834f0582 0xb6c3b180e716b6 0x16dc19185ad0586 0x2034437882510f2) (w 0x2f615e848310ea 0x9c4182831d17a5 0xb941bc427184c2 0x8741ac82db0ec6)) (q (w 0x1b7c00a89dd045a 0x1b9c351863704e2 0x28cc26681db0a12 0x2ffc05e89350ac6) (w 0x120c34b80510e6e 0x1044128063057a 0x60c0c0880d10de 0x562f085e30b96))) (q (q (w 0x186030800f1641 0x2c8205ec8cb16d1 0x317c11f8181879a 0x60c2bc87ce8307) (w 0x20b42e580150bc6 0x18418b434f8082 0x602030ca6b16d2 0x2bcc2c94181801e)) (q (w 0x154416081b903a2 0x133426284c7016a 0x16dc2d68b5b0586 0x17ec66f82790636) (w 0xc740c088ef00a2 0x18c0c1805100c2 0x178c1a780150b96 0x178c2418ce480c3)))) (q (q (q (w 0x3342030c06100a2 0x172c030823f03d2 0x15e44164061802a 0x158c1e385548303) (w 0x60e2e5801500c6 0x604028406180c2 0xf1c4d287348373 0xf342fd434f8b96)) (q (w 0xde626284c70872 0x227c45183230151 0xde42668579102a 0x1840dc8051069e) (w 0x1846828041002a 0x133457c434f8082 0xf1c2aa84c70abe 0x2f5c41a83798b6e))) (q (q (w 0xd121e6c5cb1062 0x131c2af84cd15ee 0xc8c1e3845f0aaa 0xf342e583791032) (w 0x1afc17183f4868b 0x25cc10f84590872 0xeb4265855d098e 0xd1444d83c708be)) (q (w 0x1841a785cb14d6 0x34140208063002a 0x560c180610082 0x1861d783b30215) (w 0x520c1c2330e8d 0x1cc43d840158bc2 0xd162138bf285c7 0x1ec436d897312aa)))))) (q (q (q (q (q (w 0x172c516810d024e 0xd3c2418ab6869f 0x5409780150bc6 0x172c5168014869f) (w 0xebe36482bc86f3 0xd1641883451069 0xc2416c81f30fc1 0x1a8c31b8355060e)) (q (w 0x2a429085bd0dce 0xc8c26989df0a12 0x244436543b38fb2 0x25ec283846700ce) (w 0x228c4568795084e 0x24c408f83450766 0x26e15e809b021a 0x88410e8cf11891))) (q (q (w 0x17ac0f98716868b 0x18dc4698b7d0612 0x182c39687290d46 0xb041a285570abe) (w 0xb0c16a84db09b2 0x16dc191898116b6 0x21c443a8879101a 0x209441d87af10de)) (q (w 0xa9c1d780510136 0x2dc03185cb021a 0xd3c1bc82e30162 0x34142f180150082) (w 0x174a04dc34f0082 0x13341e382e392fa 0x1e9419185b716b6 0x172c3d086db12e6)))) (q (q (q (w 0x34142e58a2d0252 0x54020834f0136 0x15541b781868137 0x49c2b18a33145a) (w 0x26c00a80630b96 0xde616182c0869f 0x1acc16043af86b2 0x277425c821d190e)) (q (w 0x142436e86df12d2 0x2c449a8483099a 0x178c0c382bd016e 0x15545a483bd06de) (w 0x158c5198721145a 0x172c00a810d0082 0xd3e1a780630136 0xece02f80570c45))) (q (q (w 0x61a1e6c0611395 0x28b42aa836f0252 0x26c1a785631466 0x178400a80630b96) (w 0x26e20b830c802b 0xd72186c0150fc9 0x54374830d0172 0xd3c3d4830c869f)) (q (w 0x10f62138b8c869f 0x1ba222bc8670c46 0x18c18685cb08be 0x115a22fc5e1002a) (w 0x18d436a892700ce 0x12143434457822e 0xd5456981f90386 0x134c5be8b070c1e))))) (q (q (q (q (w 0x141e3c981170646 0x9c455e86b31899 0x76c1a283bd18b6 0x28cc2aa86df099a) (w 0x141c4578a27126a 0x1a84349872b17fe 0x109c11f881b08ae 0x225c2be82a710ce)) (q (w 0x104419834f0f26 0x18c186845f001e 0x5443b88ab0b96 0x2a4a031c5e10bc6) (w 0x2d9455542718782 0x504556430d878e 0x21c3024345976a 0xf060f3831a869f))) (q (q (w 0x4f6007813d1641 0x115e1b6836f07e9 0x117e29285270b21 0x2982138c36f04e1) (w 0xf2409e4507821a 0xdbc1e18a8e827b 0xdb42b28a8e8ba7 0x126c2e98a9f1516)) (q (w 0x2834261449b94de 0x17ee4768c968987 0x181609881350dc9 0x2dfa343c1e7120d) (w 0x212c1c446c98bb2 0x2dd439a46df911e 0x7a46498a3a8e63 0x1ec61f385548e6f)))) (q (q (q (w 0x12da3e7ca070fd5 0x231c36887e5822e 0xdf41bf85009137 0x151c2b3878a8a03) (w 0x1c423c5c5970b2a 0xf945a1471187ca 0xb3c0d382b687cb 0x90612087469163)) (q (w 0xc12465c96b1635 0x26240a648ed84c2 0x24c616a86269223 0x1c0249ac96506b1) (w 0xc5c18a827503c2 0x4ac093818a92d7 0x26960b582fc92f7 0xd54116831d17a1))) (q (q (w 0x283606a8984940f 0xd62513c16b0eb1 0x158c6024a07940e 0x28ac5614aad935a) (w 0xbc1154a2b860e 0x2bce13c82bf0312 0x1de257ac02f191d 0x9c2261ccab0986)) (q (w 0x127420a8ae308be 0x2b8e127805084e3 0x173c2ca4af7988a 0x263c23745678ace) (w 0x1e345e087fa931f 0xc40dd4af990c2 0x2d0e27185149643 0x2f3a238c4710c01))))))) (q (q (q (q (q (q (w 0x89a5a4c2f505de 0x2dfa1f0c22307c2 0x2da6601833505de 0x2da417789ad0205) (w 0x40e60183351812 0x2da649388b916f1 0x3fa038c07107f1 0x27ea5c6c007001e)) (q (w 0x27ea053c44b014e 0x270a225c453013a 0x2d2c4f344538ae2 0x41c04e814c9387) (w 0x39436d409d819e 0xbb452849fb81d6 0x4d455342ed85e6 0x2a9e1728a5085e7))) (q (q (w 0x1d5217cc56305f1 0x6dc48943b5876a 0x2d2e13c8c888eab 0x31e411186bd0455) (w 0x20ca35ec1e7057e 0x265454b4bcf802a 0x424cacc8b0b6e 0x2f460f38be714ba)) (q (w 0xfe25ebc099083d 0x3d43d245118a22 0x10642ac4bf381f2 0x2e3a20cc37d0706) (w 0x109c25d465f8cbe 0x313614f86189813 0x1dc262fc24b00a1 0x87c5c34c7182da)))) (q (q (q (w 0xf1c60a855d012a 0xac5d383ba812b 0x2c62b43bb8376 0x78c20640118022) (w 0x1f6c1c4440d8022 0x137a62bcbbb0d7e 0x1802243c487128e 0x3643f544df85e2)) (q (w 0x7dc18449478eb6 0x25943e74c7b83fa 0x13de27b8a868f9f 0x2e0a4b2c5450b2d) (w 0x45c1744a878ae2 0x163427f861485d3 0x125422f85450bea 0x158c48045f59286))) (q (q (w 0x327a2fac5f50c2b 0x2f541ab822d188a 0x1a8c2e5831d069a 0x8045194b838dce) (w 0xff45c1850a9913 0x32246534b838bb2 0x10542ec85cb1706 0x10b435f4b838bea)) (q (w 0x2e0c4d6842d8822 0x2fb25c1c5f50c2a 0x1afc2e6860103a6 0x18545c181990a8e) (w 0xd2c21645cd8bea 0x17d430a85cd033e 0x28fc294842e885b 0x17d421684cd0c2a))))) (q (q (q (q (w 0x158c4808c04885b 0x17360f48a06885f 0x7722fac48915c9 0x14c1e883bf0d76) (w 0xc1c3f284bb03ea 0x1c2431b86d50616 0x7d608b85a50e16 0xc4a1dfc4170b29)) (q (w 0x1aee25681e9066e 0x30c2572c3c70995 0x1eb255bc955156e 0x2c84111433b8676) (w 0x2ec14147ad844e 0xa3614686288177 0x2c8619c8acb0c2d 0x1bc25c1c1e91465))) (q (q (w 0x1c3c55b46f1838a 0xfbc2ae4ab78676 0x2146418996980b 0x12b42ab858f156e) (w 0x2ade43181e90496 0xf841138c050b2d 0x7a447e8863180b 0x2ade47e8025156e)) (q (w 0x2ada602c1e91809 0x14ec46b4ab78b96 0x235e2ca8591045a 0x2fa618c07707f1) (w 0x15e44f940bf956e 0x1aea55bc0bf0b32 0x2fc01284ad04ea 0x1f52256c8fd10c6)))) (q (q (q (w 0xc6a256c4ad156e 0x276c4968955024e 0x7a411182270062 0x1f542568839017e) (w 0x186a012c025156e 0x15341cb40318ac6 0x1b8c29183731516 0x120435840bf8a32)) (q (w 0x1c4c56444ad88fa 0x87c1fc46bb8d36 0xe441db84110fab 0x23f62bc87ca9073) (w 0x1e624aac1410c35 0x1054495479983ce 0x15d435087fd12b2 0x1fac1fe8801126a))) (q (q (w 0x14344cf827a9257 0x57c3fa499f890a 0x24ac2ec87ff133e 0xff41168757004a) (w 0x28bc0ae87fb0fe6 0x3ac01b8bfb18aa 0x21c4dc80cd01f2 0x22cc20f8a849257)) (q (w 0x186c2b485510ac6 0x1d5c36387d91006 0x5040ac87f50fd6 0x57c0a1815d02b6) (w 0x8b44cb892b0fe6 0x21c48987e90452 0x12e220fc92b024a 0x10bc401456992d2)))))) (q (q (q (q (q (w 0x25a43fe8acf0726 0x1b1c28686dd0aea 0x5040ac87f50eae 0xef41fe87f302be) (w 0x1fec1fd84b1145e 0x4343fc841f0072 0x241a20fc0871256 0x233a495c41f010e)) (q (w 0x14bc2f948cf883e 0x234c3fd88010f9e 0x2b143ff86e10bb2 0x5743ab899f0a1a) (w 0x30ec4edc0cd0fe6 0x940af87f515a2 0x233c4dc8c2501ea 0x21c3f787f907fa))) (q (q (w 0x107c49581eb0f3a 0x200c5d68942919f 0x1ce42028b470ffa 0x276c4c986dd02b6) (w 0x3d4568802508da 0xe2c3ce80cd184a 0x1fd408f89b90fe6 0xfe420f81eb0f3a)) (q (w 0x24ac04388cf182a 0x92c661440582be 0x233e1bf8936883f 0x26da495c5631681) (w 0x8f449849b78ac6 0x24c61ab83550472 0x276e1ff84031351 0x270448c8b8b0dc9)))) (q (q (q (w 0x2f1a55bc1e9036e 0x6c455b8339067a 0x25d41878572956f 0x6c44478c790dd6) (w 0x1bac2ab4ab7956e 0x80655b82010412 0x8040db884b0179 0x2dc64286e4817b)) (q (w 0x24642e581b7017a 0x78418981e10402 0x7a464849198402 0x246463c89b10dca) (w 0x2f410081b1111e 0x17845c540bd836e 0x8145e3420183ce 0x246614f822317ba))) (q (q (w 0x10215dc2bb0581 0x21448940418bba 0x80413c86e5017a 0xb0448c82ba8403) (w 0x2f60f480bd0402 0x3dc37286050781 0xd52100c0bd01e6 0x15c37242bb9176)) (q (w 0xf0605e822b15ea 0x8b419788c3105d 0x212c52d8ac10022 0x4343c7831d111e) (w 0x6c40db86e500ae 0x334100831b0782 0x1e3a100c0bd1696 0x2f2c03d882f129a))))) (q (q (q (q (w 0x88c5798067045a 0x80413782bf0456 0x334447884b063a 0x2bca100c0bd1696) (w 0xc5c15f822b00ae 0x2f442582010626 0x109c3e040bd83d2 0x9be191867a8403)) (q (w 0xafe40d82cd1009 0xf064398117102d 0xbce17981ed16bd 0x18160ca857113b9) (w 0x19ee2368987192d 0x153c2fb47c181b2 0x153e2d385b11936 0x2de2216c7df0859))) (q (q (w 0x267a2d3cc971306 0x203c3ac881901b2 0x15d444f45b1901a 0x223e2b28c569097) (w 0x63a45dc98f0299 0xf2c4fb48c3863e 0x104439286be9233 0x19161e386448e4b)) (q (w 0x172c2ba8a331149 0x7544a14983913e 0x8ac0284987892a 0x27de1e388b29363) (w 0x2ade16580d513ad 0x7a411381cb1225 0x2b2637185568397 0x42a568c2cb0851)))) (q (q (q (w 0x7a402840938126 0x38c4c784bc95e7 0x2d06123870095eb 0xfaa30ac61513a1) (w 0x22024b1c35712c6 0x295c3c34b4b99aa 0x1e3448e874696bf 0x15d4445491d905a)) (q (w 0x2e2e0f485569117 0x226a5e3c1750ed1 0x23da5e5c42709a6 0x11b247bc1cd13ea) (w 0x309624289f581b2 0xdf4533840b017d 0x3ec1ae8c50817f 0xeca628c08716ea))) (q (q (w 0x163c12f43b3800e 0x28a40a1837498af 0xdbc1fd4c798bee 0x16741f54c8386da) (w 0x26841838c858fca 0x45c327868f137e 0xfe2644c4d3124e 0x66c5ef4c8b80f2)) (q (w 0x17462e8861c97bf 0xb0230ec08302ad 0x6d607781b505d6 0x2782647c0750725) (w 0x1c44a049e18a4e 0x3b607780ec80e3 0x1b22143c381050d 0x117c54546c98bba))))))))) (q (q (q (q (q (q (q (q (w 0xe5e22b839688bf 0xf9224dc4150935 0x66432f437d86fa 0x10661c2841887cb) (w 0x13ba008c1a10021 0x1474378417f82fe 0x10b61ad842c8343 0x29a038c00700e1)) (q (w 0x4d45e840a786d2 0xbce00782f289df 0x52226c5210899 0xe141be40158bce) (w 0xdee1bd841886fb 0x13ba1c2c0130c89 0x23040a7441980f6 0x2fba277c06d0466))) (q (q (w 0x153c2d1451d81d6 0x153e19a831514ea 0x1de22d1c48311bd 0x8bc0d046459482) (w 0xd544ad899a8343 0x33da117c77d0f0e 0x2a541fb465f845a 0x109c44d46f19166)) (q (w 0xcd44d68ca29183 0x13344b884c69283 0x16c5b244b38966 0x134c3b1405b80ae) (w 0x143428584851966 0x134c4b04a4188ca 0x324c1134a95924e 0x1d8c06a87f297a3)))) (q (q (q (w 0x1dc434a880297df 0x206a648c887115e 0x237a64dc75905b6 0x78c3d64c9f8922) (w 0xa2e14580a49947 0x1fa2322c6450f25 0xb3445342bf857e 0x2de2653c7fd105e)) (q (w 0xc8c4ae4cab859a 0x330e0dd82289967 0x33463b886bb1151 0x132a5a0c24b1681) (w 0x2a6a220c4c70882 0xec45454a9b8646 0x87c53383f9085a 0x12542b18987170e))) (q (q (w 0x20ac4108a331286 0x7542a8822499e3 0x198c1d8854b1516 0x7f60fe865a83ab) (w 0x8961e18bf70fe1 0x152e2aa89e10ab9 0x278609b81330f49 0x21c1fb8c551505)) (q (w 0x2a2e0928ae49507 0x26e467bc037145d 0x2a2c0438ba30f4a 0x155421a85ca9747) (w 0x8a4492858f0d7e 0x130454183fb0072 0x20ac41089e11516 0x318c5d144c1810e))))) (q (q (q (q (w 0x21c41588210982 0x12ec4b6830a8983 0x172a4f0c42704ce 0xe40c24a838b32) (w 0x31020c2c9130262 0x310c1604a8b810e 0x87412f819703a6 0x26e404c8a8b03c6)) (q (w 0x99c4564a8b8082 0x2e8e184830b0646 0x1e32620c3ed18d5 0x92621c7fb01c6) (w 0x19e215ec2bd0082 0x7e431346798496 0xd540e1860f160e 0x7cc0bf4d0586ae))) (q (q (w 0x341e1838305009e 0x3143f0800302fd 0x1e4a001c2910a42 0x2522062c75105b6) (w 0x9c45a1429187b2 0x25262ed802484e3 0x109c24f810508dd 0x9062ba82409687)) (q (w 0x235a684c16d0ed5 0x29240a64d0b859a 0x343624486ba9493 0x1a3c64b896714c1) (w 0x259e32886310c9e 0x1a3c5308a3d1711 0x2cbc1f24a3d8e0a 0xb2c41243e58ac6)))) (q (q (q (w 0x2d743f94d0f8ec6 0x34460e5805096bb 0x1d4256cc4fb15b1 0x3132689c7930912) (w 0xdbc2ae4c4d8542 0x173468ac1e906e6 0x128c2548b169a2f 0xe0e1c1888e8947)) (q (w 0x12a61c486bf12c9 0x1e1a249c4fd0925 0x62a447c7f510b6 0x172c57e85af19da) (w 0xd742ad855d0b1e 0xed41c44b17878e 0xe9422543b58d52 0x33b628c855c8d53))) (q (q (w 0x31cc68cc21f00a1 0xc2268dc5510af2 0x261c12d43dd87ba 0x214028425b892a) (w 0x347e41685791a3b 0x348602b81290f49 0x2b92496c92d12e9 0x2bd2690cd1f1a42)) (q (w 0x1fc3f84d2380ce 0x347c690843b0f4a 0xcbc2ff4d21905a 0x349661d88248bff) (w 0x8a25c4c5b71711 0x105c4924c499892 0x1043d2807507f2 0x15e425280509a4f)))))) (q (q (q (q (q (w 0x349c01c882d124a 0x349e02087a500ea 0xdfc21a84eb11fd 0x13ae08b84ba886b) (w 0x34ae1de8d29884e 0x1df4696c0f70c39 0x34be020810d022e 0x34c6567861b1069)) (q (w 0x20d441783fd19e1 0x1b745a389230a1a 0x209c2428d3112d2 0x5040af81430eb6) (w 0x1cf407b89b902b2 0x265c2a88553077a 0xf1c4128d2f036e 0x1cf602087a5100a))) (q (q (w 0x6d416082e517d5 0xc2c3ad826101de 0x20ac48786371576 0x20c20dac1db0082) (w 0x1b5c25d84270bc2 0x34bc39e877d036a 0x20141de83c7104a 0x6dc4cb80850452)) (q (w 0x31a2172c0410f4a 0x20c239ec4cd09a6 0x266c21388330bb2 0x1934413873d0fca) (w 0x1044158beb04be 0x193412589248c9b 0x8a440281b50dce 0x6dc4cb81e3010a)))) (q (q (q (w 0x193617280410f4a 0x121439e87d71061 0x1d6c4138beb0bc2 0x2a2c0ac815f0496) (w 0x3dc54e8a850716 0x6dc11489971056 0x10441287a5010a 0x6d436b864c8e7b)) (q (w 0x2014412873d0efa 0x2140db8229132e 0x6d617280410f4a 0x28bc49286eb1881) (w 0x6dc11481b5182a 0x6d602087a5010a 0x20ac0868d2f1a49 0x2140da80411042))) (q (q (w 0x6d602088050f4a 0x6d40dcc0410371 0xb960428754836b 0x349c0da87a50372) (w 0x11020dac0411046 0x242f083c7025e 0x224463a885c8373 0x1936290851b10da)) (q (w 0x1da2375c48308cd 0x1d5656b873d82da 0x133426982f91145 0x228443f84830142) (w 0x21c442287b7113e 0x1e960918d2c85f3 0x22d23aac06d0ea9 0xbe443047d785ca))))) (q (q (q (q (w 0x21fa17cc5e10af2 0x208e43088a108c6 0x1e3242ec1b905f1 0x218445089d50eaa) (w 0x17842bc82f90e8e 0x6e402885dd0f4a 0x2ba4172c2e50fae 0xe2c6188c4685f3)) (q (w 0x1d56213849f0bea 0x337c3aa89930d75 0xb94614869719ca 0x240da856b0372) (w 0x5c417241b9800e 0x1a5c0dc864a8d2f 0x178402882f9116a 0x5dc42e80508373))) (q (q (w 0x6e645a82e50372 0xb940dc81b712ad 0x2aec3b541b98bba 0x231a172c78f0782) (w 0x2aea17ccb791172 0x1a5e3b887950e86 0x21c23aac02f1425 0x23bc3d2c78d14fe)) (q (w 0x1e962bc87a48faf 0xa1616085e10509 0x156a3eec3cb0fb9 0x2b9202cc3cb00b2) (w 0x1a1a058c0b50162 0x2a22343c00700fe 0xe2c691485d832e 0x73c00a81ba92af)))) (q (q (q (w 0x120c2c341bb8056 0x264c35186f693ab 0x33742ab46f78d96 0x160c2c489169427) (w 0x3e407a86e88b07 0x2a264ad8b78922f 0x30cc20c81e71639 0x165449781ee9517)) (q (w 0x28841e185650ace 0x35446341ef8816 0x2ba6664887e8acf 0x172a618c5dd0dd1) (w 0x93c5e48bd10bfe 0x1eb25e4c1e91476 0x16a25e8c19503c2 0x286444245a98922))) (q (q (w 0x932619c7f50eca 0x31a60a8814d00d6 0x31d62668b310d9d 0x2b9a158cb190561) (w 0x284e0f48a131926 0x2b9e040807b0db5 0x2b723f1ccdf0fc5 0x2b7606a8b9d05a2)) (q (w 0x3332649cc2b0a19 0x22c0844cc9870a 0xf1c6748330999b 0xcf42b8861a8663) (w 0xb6c24889c2867b 0x337608684ee9387 0x96e12d84531749 0x2532229c84b1149))))))) (q (q (q (q (q (q (w 0x26cc4188067045a 0xc7435e80410396 0x224c551897516c2 0x1f8c0f3800f019a) (w 0x1af61ab883083cf 0x26ce01a802f1225 0x213c36d8b5719b1 0x1e4266cc7e31366)) (q (w 0x213c4498a8b03ce 0x79e66c87e31366 0x33640f385cb1459 0x2a2e0b6876c83cf) (w 0x1bea66cc2d1056d 0x15860ee85610cd6 0x19ae116824f0d79 0x341a35ec48913e9))) (q (q (w 0x1b9c11c86370006 0x1d2c44185090942 0x17a43b6816902da 0x224416d82d9059a) (w 0x9aa001c7e30416 0x24fc087824d01be 0x31ec0fb867318d2 0x2bc44d4874b0f22)) (q (w 0x16041eb816902b2 0x1424285876d0742 0x224442687bf15da 0x256434d868d116e) (w 0x21d237dcb790d42 0x159c086815119fa 0x213c449895d01aa 0x21d42738cbe93eb)))) (q (q (q (w 0x2bb640c810d022e 0x28c13586750ccd 0x53c0a6804b03ba 0x2bb4184830718f6) (w 0x57c3b6879113ea 0x1a3437d888302da 0xc5bc869b116e 0x1f8c10585bb0b7a)) (q (w 0x2f12001c8ad1032 0xc1c63d81dd0146 0x17743ff45bb8612 0xc37dc8ab0ceb) (w 0xe456860d0c1e 0x1b6a306c6f91699 0x229237cc129025a 0x50c30d49f58aea))) (q (q (w 0x124438c4aed8282 0x1db40b988830d2a 0x1ffc5a482ed1156 0xc8c41880411376) (w 0x234c36e8309063a 0x193c32888b70d1e 0x1e42176c7e31126 0x1f8c0338087029e)) (q (w 0x1a406789fc8e33 0x53458c82390042 0x1e443b6874b029e 0x1efc0af816d02e2) (w 0xd540e18891109a 0x1a4c34686350d36 0x20c458983230612 0x2794306402182e6))))) (q (q (q (q (w 0x131c19886db024a 0x21d41e38c0104ee 0xcc630184cd09a6 0x18363f1824f08a5) (w 0x1f8c4fec1951945 0x2e743b64b198082 0xbb40ae816b0f22 0x183402087ff1632)) (q (w 0xcc2176c89f13ea 0x1f8c452858303c6 0x18360f187e28663 0x30ec51780390df1) (w 0x196a37cc84f1126 0x183c1e781f983f2 0x2b3c2698b070a16 0x21d2583c3550386))) (q (q (w 0xcc42be8b070df2 0x1c8c38c8229044e 0x18d436a89590d36 0x8b418486930d1a) (w 0xbb44188b130646 0x1f8c3df80211106 0x2d9c28542ed8602 0x12540e883fd14a2)) (q (w 0x8a4113860d17da 0x256431a87e30e32 0xcc633587e283a3 0x89c2ca855107ed) (w 0x7444418719082a 0x1a3431a869b0662 0xbb445683090d26 0x104421741d18fc6)))) (q (q (q (w 0xedc217460d9126 0xc743068494885f 0x1afc27f85d08c1b 0x213c449858f0822) (w 0x1f8c125824714a2 0x2d4c3ea89828ba3 0x213c4498b3109fe 0x1f8c125824714a2)) (q (w 0x18342e885630cd7 0xbb445681d1063a 0xbb616d88aa83a3 0x2a9a306c1d108a5) (w 0x8440c42eb85d6 0x863f181db03d2 0x206237cc3231159 0x1f8c42785cd16f2))) (q (q (w 0x1bea3eac2cd0e33 0x5237dc2c905b2 0x30fc1fc4aa7836e 0x2141fd4b078452) (w 0x157258cc3c7072a 0x2b3a32bca9d0cae 0x22b245fcb7d117e 0x20c245fc8bf1306)) (q (w 0xf1c43a88bf02ba 0x8b43f18657077a 0x19aa45fc60d03b6 0x29442b1834b0ba2) (w 0x17463f1824b048e 0x294419b81231545 0x114c3f1824b048e 0x256449188a48cd7)))))) (q (q (q (q (q (w 0xd6445686a10ba2 0x1d2c41882cb0fb2 0x2b9443a815b02ba 0x206445f810d045a) (w 0x1db44328c2b0cd6 0x2d407280f50ffe 0x1f8c4dc850301e6 0x19ac40c88bf021a)) (q (w 0xff464988649247 0x256436d8c5517e2 0xd640d186a10a2e 0x57441882cb130a) (w 0x5643b68c510ffe 0x248c5738157019a 0x19ac40c88bf021a 0x145e28187e3045a))) (q (q (w 0x2564084808b0a19 0xadc61586830c8e 0x3d44c282cb10ca 0x2fec62886db0ffe) (w 0x68c3b68503019a 0x269c0f580870452 0x1832045c7e30a2e 0x7a440c81db021a)) (q (w 0x20c2335c7e3134e 0x56c0ae874b0116 0x145c3f1866b1372 0x19ae58385968117) (w 0x79e3f181e71371 0x79c09881e91581 0x79e28b87e3109e 0x20644d381db0c19)))) (q (q (q (w 0x4343f1851703ce 0x26e40f589fa83cf 0x22c28b87e3134e 0x45c306408b83ce) (w 0x89c61d81db10ea 0x1e443f1884f1126 0xf842cb41e78116 0x179228bcd1b07de)) (q (w 0x175c482837f0952 0x76c306811710ea 0x31cc2b185170aba 0x224c602881903ce) (w 0x172c04587910fc6 0x227c2ba88a5017e 0x5445541e7909e 0x79c45fc5dd19ce))) (q (q (w 0x22fc3f141e78fc6 0x89c28b855c917f 0x301440c81d103b6 0x79c08687e3117e) (w 0x227c2ba88a50b96 0x7ec1d481c683a3 0x244285844f07b6 0x194c31e88f1011e)) (q (w 0x23e0a788b70dba 0x2cc445686fb1611 0x224442687bf099a 0xd64123824b14a2) (w 0xcc4116824f1062 0x1f8c128874b0806 0x1bec1ac41c783a2 0x8b43f1824f1062))))) (q (q (q (q (w 0x17a430441e783a2 0x7ee448884d0526 0x7ec149c5d11159 0x71c28481e703fa) (w 0xd64047840307fe 0x268434d86dd0662 0x1efc0a7864f116e 0x22c3c88891109a)) (q (w 0x93c418857d045a 0x294414482510e96 0x7443f182470496 0x71e2e881d0811f) (w 0x172c2ab80391651 0x1c3c09389130db6 0x2df440c81e91546 0xcc418e81c7115a))) (q (q (w 0x1f8c1278831045a 0x6ec16f41e783a2 0x1a2417d89130216 0x19743138819018e) (w 0x21343df832b0646 0x22c3c887e31122 0x1db406682c30512 0x42c01586da8377)) (q (w 0xcdc063870f1382 0x1f8c0f489130fc6 0x113c2f485be83f7 0x183c30582ab0146) (w 0x7ec40c85bb060e 0x82c42687bf0376 0x92c528824f1062 0x11ec034806b048e)))) (q (q (q (w 0x1a744d0868d0586 0x534082876d019a 0x1d2c0f3869b116e 0x19c0e887e304a2) (w 0xa4c0458791011e 0x93c41886fb03a2 0x1be20ddc1d10fc6 0x189405183071306)) (q (w 0x18340ed81dd0cce 0x1f8c105884d0f7e 0x1e4445b814d0d1a 0x31c08541dd8116) (w 0x9ac15389070056 0xc1c05180050cee 0x7740ed83210456 0x1efc0fd88190c1a))) (q (q (w 0x92c5288289109a 0x1a40358067048e 0x11ec128874b011e 0x22dc0a680cd0d1a) (w 0x20c40dd83590d36 0x74411687e3049e 0x283a015c08b0f22 0xac3b68c2b01aa)) (q (w 0x1a6c45b814d0a06 0x93c41881bb06b2 0x1e440e8822d0fc6 0xb9c455402b8116) (w 0x1e4406a84910ffe 0x333c28540a38116 0x123c24589db0c5a 0x1ffc45582fb01b6)))))))) (q (q (q (q (q (q (q (w 0x28c3b682eb05e2 0xa7c1508c0d115a 0x22dc4ac814d0056 0x6ec1ac869b0d42) (w 0x8b4448884d0f7e 0x92c528824f1062 0x23c034806b048e 0x7443f182510e96)) (q (w 0x21d2015c08b0f22 0x14345a383fd182a 0x1b9c35181e680d7 0x71c456406b80d6) (w 0x23c033802b00d6 0xf1c2e7402b88a6 0x2a8c40c811710ea 0x22c3c887e3040a))) (q (q (w 0x1ae015810d03a2 0x175c10f87bd162d 0x45c43a83c71876 0x1e44086884f1126) (w 0x212c452802b0116 0x2a8a045c1d10fc6 0x22c40c81e9163a 0x212c452824b14a2)) (q (w 0xac08681d10fc6 0x15ec286402b80d6 0x22dc4c686dd08da 0xf4c2b0406b8ca2) (w 0x2a6c25c81f700a6 0x22e5be869b12d2 0x28cc4a1821f14c9 0x50c551408f892a)))) (q (q (q (w 0xac0b988828147 0x2eb448288748377 0x87c3c885c3022e 0xfd41fb8a8515fa) (w 0x10543f188930aa2 0x43444f8575114a 0x22b401588830042 0x7542fc8a1c8043)) (q (w 0x24bc10f83f916a6 0x224c01085950b22 0x220c20a87e3109e 0x227c2ba88a50056) (w 0x16341f040219032 0x1e4455b8a8a838f 0x165c1168067010e 0x10543f182a7038e))) (q (q (w 0x15d4452802b1106 0x20c40108c5d113e 0x2a341fc41d18376 0x1f8c01081d10456) (w 0xac4418415054e 0x8644f8575114a 0x126c34d84cd0ad1 0x43445585e50faa)) (q (w 0x30d45ed8b2708e2 0x301443a824b14a2 0x285c0e383bd078e 0x840f48b8b17ee) (w 0x1f8c4278893115a 0x15d445282a70b96 0x20c40158883113e 0x261c52840218376))))) (q (q (q (q (w 0x8427d8be51662 0x1f8c2ba88a5082a 0x172c44f802b1106 0x23c2ee845e8043) (w 0x1054047c5cb0ac6 0x1ffc3f1802b1106 0x6ee44f89f50042 0x2a2a0e8c0210ce9)) (q (w 0x1ffc02088310d76 0x220c229847b0042 0x7560e888ab0056 0x11b406b815f0f21) (w 0x1a7c46985f30a5e 0x1ae43b682db0e32 0x264c24d88650fb6 0x114c0e888ab03aa))) (q (q (w 0xac441884f1126 0x1ffc0208831113e 0x11ec0dd88ad0042 0x144c01588830a1e) (w 0x20620e8c02b1106 0x1f8c18e83230146 0x843ff80411062 0x74453781bb115a)) (q (w 0xbb20eac02b1106 0x5b427a876d0952 0x20c438c884f1126 0xcc438881bb115a) (w 0x843ff804103aa 0xac44181d114de 0x157c5c5800283bb 0x77434e89a10c1e)))) (q (q (q (w 0x1f8c53784cd03aa 0x20c42e5802b1106 0x22b401087ff0082 0x227c4fa81d10376) (w 0x862108ad68007 0x1daa015c37d0935 0x12743b4802b0aea 0xae3b3875f151e)) (q (w 0x24d20ddc5750ed1 0x18243ad872d0d46 0x16dc2af822d049e 0x13340018b8b180a) (w 0x14453785df0a32 0x1da401585e30af2 0x187a0e8c7710ede 0x13340b9875b0f9e))) (q (q (w 0x1d643b8802b14de 0x177c00141d183a2 0x1dc40e885b703ab 0x7462ed85e30ede) (w 0x1d9c0e884fb1815 0x29ba0eec02b0ebe 0xac0e881dd09e6 0xac0dd876a8057)) (q (w 0x6ee269826e8057 0x74626784d11351 0x32020eec5d90005 0x17242a741e7866a) (w 0x23dc0e683111282 0x17c20e6c335135a 0x2444328853311a6 0x16d43c0814b15de)))))) (q (q (q (q (q (w 0x153c0338155108e 0xb0c0e683110452 0x340098c1f10a6 0x1d7c06c80170bb2) (w 0xcd41b086030e5e 0x1040f387ef004a 0x17fc3804155821a 0x314a0fdc31317ba)) (q (w 0x26bc03382610852 0x7ec0e681550452 0x26b4301872f0ebe 0x5c19a83610586) (w 0x5560f380410fde 0x434130885b0f01 0xbfc4b5831302c2 0x1fbc161819503c2))) (q (q (w 0x79c2ec81550082 0x26b4020802506c2 0x7a42ff4155866a 0x55412482451282) (w 0x29d419a80a282ab 0x9244a08c350147 0x73408185e4839b 0x2f7a081c1550082)) (q (w 0x1040aa810303c2 0x1040f28bde8207 0x7fc2e28c3c82ab 0x73619a80411276) (w 0x1f14132825d1879 0x50c0ca83350082 0x40c0e68c1902f6 0xbfc5cc417b82aa)))) (q (q (q (w 0x1040bc817b06b6 0x200442d879282f7 0x53a0f0c88f0b46 0x1c7442d890f1562) (w 0x23842f7833d0e66 0x223c0f08483099a 0x9840f2831283c3 0x40c19a802503c2)) (q (w 0xb0c0ba816102f6 0x1e1a0f0c04105ee 0x168c3fa87451436 0x80c13087c5099a) (w 0x7840868a29135e 0x40c028817b004a 0x104161817502c2 0x5ec2da8bb282f7))) (q (q (w 0x18c46588cb882f7 0x38c03681510ca2 0x5ec40087930e9a 0x14401282c305ee) (w 0x5d40b081030082 0x81c2d5861682c3 0x5844d581759806 0xc4a0b0c155066a)) (q (w 0x5540b081cd02ea 0x176417e4175866a 0x5840ba81950336 0x22d20aac04102aa) (w 0x22d20b0c10306b6 0x9d42a741038206 0x14f461941758b92 0x22145d4887f1102))))) (q (q (q (q (w 0x1dac06c87fc82f7 0x250412a842e839b 0x26b402085e502ea 0x5840818155066a) (w 0x2dc2d58b348207 0xae06a802a816f 0xb402141558986 0xb623c810b00c2)) (q (w 0xfda021c5291679 0xdbc54f4061882a 0x2694500416186da 0xd6c020819b032a) (w 0x6564b3814c82eb 0x1de20cdc59917a5 0x28f432741e182ce 0x28f4266889a83cb))) (q (q (w 0xae0158ca483cf 0x2dec1e3821f1165 0x7f64c4815083f7 0x14645c5858f11e5) (w 0x228442981e91582 0xe5404283f90012 0x155c1038c5683ff 0x29740ae85190132)) (q (w 0x1c517813f134e 0xe5404283f90012 0x22140dd88ae8407 0x57c0a188330c36) (w 0x76c2a8815d0282 0x28bc1018877027e 0x24003810d1036 0xe5404283fb077a)))) (q (q (q (w 0x31d4442413f83fe 0x12e4453840d082a 0x193c1de8575137e 0xe44a983fb07f2) (w 0x2144cb880114ba 0x11941d986e90372 0x22840868853112e 0x172c5fb41bb90ee)) (q (w 0x7fe02f86870bc2 0x4fc4338a2f0375 0x1ba44cb8039010a 0x5443c9413f83fe) (w 0x24320ddc067010e 0x12620ffc2230496 0x219c3b7810b044a 0x214c44b80e301aa))) (q (q (w 0x18d40dd40af815e 0x2d5c05782b90d06 0x2f74429831b04c2 0x73c0d180870f26) (w 0x49c13e85cb1142 0x217c52e80850dd2 0x2be0ff81b11002 0x9e462d82050f59)) (q (w 0x49c4e0831b164e 0x2140c8410b815e 0x316c1028a5b19c2 0x2bc4298b27062e) (w 0x42c09f40af8216 0x48c3c9410b815e 0xa057c0af0216 0x25d4028410b84fa))))))) (q (q (q (q (w 0x45c1918306827f 0x99c1628d068323 0x91c63641b18386 0x70e4de830a8377) (w 0xa0e7cc270f25 0x9d400141ff8bc2 0x81e2e480028407 0xa112c5b30005)) (q (w 0x166414142498b5e 0x9962e3800284bb 0xa137c5990889 0x16642f242758876) (w 0x9f621b800284f3 0x2db2141cb2f0005 0x114400142938b32 0xa862cc8442853f))) (q (q (w 0xa155c5991749 0x16645bf42df996e 0xbae2cc857685cf 0x4f2176c5990e41) (w 0x240c001413d8b32 0xbf62cc8b4e85ef 0x24aa17fc59909ed 0x16642d843118b32)) (q (w 0xbce2cc82f28663 0x110219ec59916c1 0xf94001437d8b32 0xf6e2cc8ba28753) (w 0xa1f2c4930005 0x3484001440d8bfe 0x96e2cc825a886f 0xa21dc5990c99)))) (q (q (w 0x16646334441925a 0x2ee2cc80ba8887 0x195a001c4350005 0x166404744358b32) (w 0x1b7c4458388811f 0x244a222c54b0786 0x26462b44518102 0x28ec5c584b114b2)) (w 0x146422880390366 0x1b38102 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026941125859491954),(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,100614307520609),(12,657604719695413264),(16,7785070982491178999822),(18,14362787926),(19,103375185313602399407587400),(21,1013393482733314071),(22,4381532852081048213366829793575056),(24,139104395952316),(25,14564114486),(29,7305734908138730094727),(31,5517469059042582719095983793340422),(32,1581239),(33,134702188298408),(40,1425454),(42,111611974123661),(44,15839395979),(45,8412701700842337722507),(48,132506252296334),(49,9150566945894354174049),(53,10589070662788589477910),(56,936857585822449803),(69,20771459291823392190458139155810836506),(70,188022327369750),(71,9335137983168721051763),(73,65288783350142316842197135),(74,8338914723997207109800),(75,124259512213643),(77,16174424203),(78,86448526675474818955157523),(80,2332729673507802052770283804704802),(81,1139544859096866991),(82,282270278373146871828672757766),(83,2028471242300489109506482273075206),(84,37783396492990289057349692),(87,1116995523670524024),(88,14698078355),(91,134702389682331),(92,7932924206644854997131),(93,950359589014364275),(94,1080966727188471920),(95,1974477),(98,9150296712868308394014),(116,7932973744041330139274),(118,824242854582894622),(120,2398328957001978265617),(129,139102583791803),(133,842266599142613106),(140,122407096840672632358789126),(142,222849156487367540645478612998),(144,203417369329699),(158,986405978688807027),(159,102816283836462),(170,68008792679818029053501463),(176,16175079619),(186,139104395731117),(189,614090803299686577823835414575),(190,14352026281799475060742),(191,30225064158939170161885194),(192,12885426223),(193,648574425796845615),(194,60150959396328725181218954),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,14905419600110310195234),(200,94905288935630121780789279),(201,873797843311214726),(202,477898052143236709364611104790),(205,9335169523759611019379),(208,2271889873847502041422045460684834),(215,1468229559589068806),(216,52174531559270023069093006316749070382),(217,7932964745639644881031),(218,963870935370252352),(220,117660295028871),(221,132502896615590),(224,11843327642267988451354),(225,1400651923061030938),(227,8892398124745010569386),(229,102816082632846),(230,8855256894083166822423),(231,9150296712870456139806),(232,117269494288334069109948482),(234,1761394),(235,132506721984657),(238,2039922),(239,1342104577746755594),(240,1013416031244697630),(242,5821678020403071053908916688052250),(243,567633027192194490825643574447325862641686),(247,132504909987978),(250,284755831075894770665110487071),(252,33853944681719847845167138),(253,1017933925799305391),(254,2066283055127776641038),(255,1499250),(256,86744892187379471762055193),(257,102816485367922),(259,139104664068210),(262,10588723865274370351130),(263,3288653839),(266,11584821018158558404634),(274,1099002567986659442),(279,4543735167950094162212434165039134),(282,36574175471422335386845231),(283,1080969473349263407),(285,123616834470152191827386402),(287,68311208714765065155330182),(288,79172421034033),(289,2271877479334687806636249575604240),(292,15235440754),(294,117570471193471488694116358),(299,136905372278929),(301,626472622171486023923079970931),(302,819754100241612915),(306,139104664330354),(309,11289920813158069854226),(310,11289920815357093109778),(311,981902380672106611),(312,616566985757479886245737332930),(314,120410684416114),(315,120960977551507),(316,136353804632179),(317,12618090910408166268950),(318,986406529451376754),(319,62476231120297846563851675032787419202),(320,1414224301640867890),(321,1139540463198052466),(322,56221839838157080735432850),(323,1121528813467541680),(325,282270278373169389826809610246),(326,2312442301262406305528384630046738),(328,269901155251897012058617086018),(329,8117553798412569755763),(335,986399381619105906),(336,121510196109427),(338,139104395952245),(341,9335169526508390031475),(344,3568255355679117545971117879083974054243409926),(349,2398346976348290105366),(350,14362820694),(351,9150449853955188408377),(367,837732206746263575),(369,68312426362018359441178758),(370,708174246064032567532456902743),(371,6936818044912748806259),(372,3357676757270472679438),(373,1139543209829310579),(374,76473708761177622731669619),(377,6899902026121064046707),(379,990912328974811250),(380,37782289463144991978414102),(381,117570471175457090184601610),(382,851280397144834163),(383,9335169526510873321587),(390,1026941124987109530),(392,9335169526510537834611),(406,307039355139028688265558687778),(408,4543799549295761541004495906357303),(413,963874236656844886),(414,6899902032168378056819),(418,1139534415481446555),(419,15532703502249109282872),(423,788217355763269766),(429,139104932995265),(430,14362730635),(442,139102986346675),(443,14794739153262386675778),(444,824256599484973113),(445,1139547061341659341),(446,8080637785666051260531),(449,9187564041576241537218),(450,125359493963915),(455,23757373539),(457,132504641192071),(459,117661704470728),(468,76473450434690902668943474),(470,8412701696993644462222),(471,96720817879233314876301360),(473,14362566795),(474,1026941126128009410),(475,139104395796656),(477,70125667467947570286100647),(479,132506990280849),(480,8855419042361449373723),(482,139103389311181),(486,64684873982270451391561862),(493,777502511240898437642916806682),(494,37783211921946417352228890),(496,1049438780548047018),(497,824246153117778006),(498,139102516641906),(500,1135039062661112010),(501,14020088509750865256508),(504,3247018808625449869326),(512,1441218405574451217),(514,100067303481398),(515,8855446083206707806350),(516,123709756719309),(518,869297544567799922),(521,1026937277300359313),(524,8412557569709665673355),(525,8892357587952331268290),(527,1085463728806281351),(532,2066283061724846432270),(534,9335174030110702010562),(535,1139543212178243760),(538,909823343406080115),(539,986393881107906624),(541,1666451723256750181),(542,12766061192959392145434),(543,981902380739747986),(544,58639802121807688792850546),(545,1103484175300837491),(546,72543888060072152385618088),(548,503638508511097501600358499547805483597858),(549,16617236399593237087901235419493253126),(550,856689871660317657048476237834),(555,1704131),(558,34759975017706603835285526),(559,1117025214578426056),(561,1585333595798167632),(579,20605062413339159549062761540888313881),(587,1414215499172503594),(589,9150670553429560754391),(591,12618090910408166268998),(592,3579082729848245289008),(593,9187505493132019679426),(594,1085463728604979342),(595,9187505488733100589209),(596,75264524628591471094153392),(597,37783396492985339442847800),(598,123314123386405015691821122),(599,3579064714901121007638),(600,114362498277535),(601,986399378061893690),(606,1288077325875011598),(608,986393883255758912),(609,963870386419859479),(612,123709823778905),(623,9187577554574280925337),(625,8412728729038447247554),(629,12765556771658043711519),(630,9335079443522806939842),(631,2398346971400487780369),(636,1026944424931295426),(639,1139536064882999490),(640,1135030266232520905),(643,11585253399457786454071),(648,123709890805902),(652,1859799),(654,788217356300263559),(673,13282160193960348811304),(677,124258371403944),(684,626472622171576106913025818818),(691,10551947470167238500377),(693,10200932376),(694,111063963394187),(697,1135039062660710570),(705,4612194978517769224241),(707,4464621025927824416824),(721,4464634536726975143992),(723,37783174906860530037088278),(724,37783396443450693088903193),(726,37783396492985339442855992),(736,819754099772031030),(737,132506722246832),(742,11806790008317904691256),(745,1026944424662982859),(746,8264857502583775559738),(747,1026941125121343642),(762,12618117929806504124441),(763,1139516821147631786),(765,13909362977973501091862),(766,12482723887),(770,1139547061341257901),(776,86444690144583331139248159),(778,2072771),(782,87421510402183),(784,14351864145614343323654),(785,117661301325958),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,3481903),(794,3514655),(795,3547451),(796,37782916774058281973399612),(798,3481873),(802,9150449851754554531870),(803,3514649),(804,3547417),(805,16643981359),(810,2810177),(812,14499591230488700059682),(813,33853944681719847509622818),(815,96218407903247),(816,3187043),(817,136355079839911),(818,8154158991853547151374),(821,8892267492317867663502),(822,3383599),(823,8264857497636577525856),(824,1026942225236975816),(825,3186995),(828,1121528812326477993),(829,284752808613717738307371589654),(830,1589839395187032124),(832,2066283061724846407694),(834,3547447),(835,102816552444043),(837,3350841),(838,3383611),(839,3416379),(842,13872496542762679066649),(843,708177872841491411419981119575),(844,80273610948675),(849,3547457),(850,3187015),(851,3689727158897085054986),(852,136128400686889749762659555718424179056646),(853,14647165200672710262850),(854,3318087),(855,14942313105852063088706),(856,15052993570294320398402),(857,139104060121269),(858,711649014735487006),(860,8412728726838417309849),(861,124528251687765581851271193),(862,12618117929805699014681),(863,1085492868750647490),(864,1441218405574606903),(865,981904030141407378),(867,819708464468508697),(868,1121499673859096746),(870,80273610948710),(871,9298276025712023183453),(872,2842911),(874,3514715),(881,2040035),(882,1080944184179867760),(884,1116972981198831736),(885,12618117935304398225478),(888,8744783628215158063246),(891,103670001262959567227592760),(894,9298167937122211668057),(895,1418702609883955260),(897,3383667),(898,3416435),(899,3449203),(907,2454431560583041301546289728946210),(911,138554572660875),(914,9335137994166253527234),(915,10588822942266880737311),(920,8338838155656313430154),(922,1017924578943811722),(923,9298240001317547663502),(926,15100330008),(927,1292583126337929242),(928,96768768655495),(929,9298140900131283918875),(937,810742502202212376),(938,13959880839),(944,96768164479022),(954,123617277192009961460531234),(955,11678236702),(965,75264524538501884481355806),(971,7158129427602614665262),(972,6899902034916955766923),(974,819735405792378934),(976,837749804301860922),(978,8043492053602328338479),(979,792356585627828945952193339446),(980,824254949747802259),(981,1085468127255675049),(982,819751900950118568),(984,124258841370826),(986,1008886590141939808),(988,72846488431799447537066040),(990,132505581207753),(992,284752808613717738307371589657),(996,1135006073687965820),(998,139103322177744),(999,1116998272919207993),(1001,16107618358),(1003,76170370127762595951108143),(1004,37782510941183410327478320),(1006,15839125643),(1007,9335137994166119268546),(1008,282280554095039643588122443794),(1010,12765561280206010277919),(1011,1441187618577784849),(1016,1425511),(1029,8265105217604838694970),(1041,12987624843758776664144),(1052,9335137987018219708587),(1068,8043744286519219970071),(1069,3209985700644520189978),(1070,1080969475833340048),(1076,12952846432),(1095,554652149554246349471216975898),(1101,3394610782212584628246),(1112,11437526317883373985814),(1113,13557637262),(1114,1966254),(1115,3383583),(1116,2629919),(1117,3210102802479893921814),(1118,1117015863091576921),(1120,34760011924705550136500246),(1121,1000285777286429109445917474850),(1122,9150666047626010296409),(1123,1288079525166702614),(1124,86447346669393529881427990),(1125,29319845736440269612998687),(1126,103366643605651),(1127,1085495067035623600),(1128,157784281120816),(1129,3449209),(1130,3088705),(1131,72846488431799449416114232),(1132,8264979067335235330075),(1133,16107962464),(1134,34760196396652087829258262),(1135,4464634536726975152184),(1136,4464634536726706651192),(1137,16107421726),(1138,15385147571205372076092),(1139,981886980193509403),(1140,2892063),(1141,131951999377438),(1142,1414228693312036906),(1143,16912449583),(1144,3579064711049407315982),(1146,1080943082252017745),(1148,4464634531777360625712),(1149,3579064711049407315990),(1150,100067235913782),(1151,14765744338),(1152,1933507),(1154,1135032465121534106),(1155,819751350858530950),(1156,131951663906832),(1157,16643981425),(1158,16644964472),(1159,3547423),(1161,102816082608270),(1162,16107913306),(1163,9150553421901131235448),(1164,15168037003),(1165,1364638519540310030),(1166,58034269161203918065491990),(1167,10551947485560669921311),(1168,16107651130),(1170,16107700288),(1171,1288079525166702606),(1172,842268248410013742),(1175,1062963874826166447),(1176,960738189015586725194300145681),(1177,11437526296992653131814),(1178,11807033199947460124720),(1179,1085495067773821104),(1180,1288059732078305294),(1182,2629947),(1183,4611978784842518511658),(1185,139104396050640),(1186,132506990739681),(1187,7084369463005371957271),(1188,16711598166),(1189,139104396001482),(1190,2398346971950243561486),(1191,68916852360296740290715791),(1192,1049453075944235176),(1193,1288077325875011610),(1194,139104060407963),(1195,7342448203917374709791),(1196,3514721),(1197,2892097),(1198,2398346975798534291481),(1199,10588683330128273858582),(1200,157786428899408),(1201,37783211944481458322112560),(1202,1121528812326690992),(1204,3383643),(1206,2842939),(1207,2580767),(1208,85221144477754),(1209,1134987379708313724),(1210,102816284008602),(1211,8412728728488490205378),(1212,1013426478418231360),(1213,124807120380038),(1214,14765744323),(1215,3383607),(1216,4464634531777360658488),(1218,2398324453952576495638),(1219,139104395853993),(1221,16980418780),(1222,3449175),(1223,1292580927314640918),(1224,3247018808625449877526),(1225,3383639),(1226,309521584070549423609117614102),(1227,96218677297287),(1228,7896026205551691227270),(1229,1585333595798208599),(1230,9150593984536427307062),(1231,34760196392146288641253398),(1232,3416445),(1233,9150593972441799458873),(1235,96768768688287),(1236,14315123807345938333762),(1240,93469629595694),(1241,102816082485383),(1242,842269348257251467),(1243,1139543210433405103),(1244,96217939001494),(1245,1085473625686343855),(1247,3416411),(1249,36573585072016539659739153),(1250,118211460276366),(1251,12765664863547799822362),(1252,1135030815182258288),(1253,117661167575174),(1254,118211459817607),(1255,37782510941179012280967216),(1256,1966275),(1257,981847947531182163),(1258,4464621025927757307960),(1259,2398328957551734079502),(1260,13288718411),(1261,117269494288329120636485649),(1262,1117025214578163880),(1263,4612208489316584456252),(1264,284753715308100463677694885914),(1265,188030850195478),(1266,1135039063399211180),(1267,1441187618644942865),(1268,544759813427198308464242081834),(1269,4612208495362153349176),(1270,981890834323800154),(1271,118211057139847),(1272,13288718417),(1273,7651246166),(1275,14698487950),(1276,37783175050993312446734358),(1278,100067370721453),(1279,13872496542212319518776),(1281,1085495067169652879),(1282,9298275992726473170974),(1283,96721223748140282277273656),(1284,16710942806),(1285,8053899350),(1286,2398324453952576544793),(1287,7651115062),(1288,828762947891413043),(1289,1135039062660833455),(1290,13651153631026661179442),(1291,132506319282349),(1292,4464580488031405129753),(1294,8412728726288929980610),(1295,1116976274834137143),(1296,16174915754),(1297,2398346977998698528794),(1298,27808651550416138681237526),(1299,106115354804248),(1300,1139516821147566234),(1301,309521584070553912365539541018),(1302,15167873163),(1303,14698463374),(1304,136355616514221),(1305,139104396001450),(1306,1666466560019808306),(1307,96216797241383),(1308,111062486999175),(1309,102816149790862),(1311,139104597450972),(1312,106394770266968805148909648),(1313,16710811702),(1314,13651108582383788974135),(1315,34760233285634986286137366),(1316,3394610782210705539094),(1317,76472970792326687528386754),(1318,12618469225971206258775),(1319,68916704763853643288092819),(1321,9298140877039728304144),(1322,76472970792329436844343438),(1323,9298140884736309698590),(1324,130303873360014),(1325,103915594293390),(1326,96218677321870),(1327,34758794281953104282992662),(1328,11585073225236054728730),(1329,1414224295265525810),(1331,16175087821),(1332,96218878623886),(1333,14698438810),(1334,213860112490506),(1335,132506252443864),(1336,139104597278907),(1337,871582634144947686614732644408),(1339,36573585126071831024336951),(1340,7416487435123968778406),(1341,2515308503280075497729613917339700),(1342,15033172015),(1343,4612095881731566329887),(1344,206716307021912),(1345,1859699),(1346,114362766712991),(1347,139104395952301),(1348,1589839392301080632),(1352,63140865388219903148654454255768895554),(1353,9187505493132019597506),(1354,37782510941179011878084622),(1355,13872496542762007986201),(1356,113643639274792352479641625),(1357,4612172457769041354800),(1359,132506252296390),(1360,819751348979458182),(1361,103366643802266),(1362,990912329109119178),(1363,824254950284402785),(1364,1135039062661095628),(1365,14698545350),(1366,1139543210299244732),(1367,12618009843415447429145),(1369,66196141802114400809312278),(1370,132504708784326),(1371,2398324453952106733582),(1372,64383048328715367900954771),(1373,1288077324264357913),(1374,3394610777814538117142),(1375,1292566082363932698),(1376,7158129430352400441490),(1377,14020088512500852293692),(1378,3579064714900986707990),(1379,132505110650929),(1380,16712040618),(1381,134702725243050),(1382,3579060201952221806617),(1383,12765709902292852490266),(1384,2398324455051618361358),(1385,3579082731499056414746),(1386,1562812850090295378),(1388,139103321940141),(1389,16980394189),(1390,4464359791307088150553),(1391,2066283061724846440470),(1392,7626953570371634206016490371997718),(1393,132504104607790),(1394,14698561690),(1396,1008889886260535383),(1397,188568324718606),(1398,16980476059),(1399,3247018808627060531226),(1400,33853944717761840547381292),(1401,12550758446),(1402,3210102802481504575502),(1403,132506520657966),(1404,64684246675850311099629582),(1405,4612208495364301086808),(1406,13960298631),(1407,12214255663),(1408,123615100291544634567647238),(1409,1441220608355999797),(1410,87421510402187),(1412,20771215915288153484462613428554760226),(1413,117269494144196338226946082),(1414,3514711),(1415,3579082731499056414794),(1416,65289890366482862352572564),(1417,4611978784841981575194),(1418,122407096840658888262115334),(1420,120410953080967),(1421,12765561280205473407007),(1423,13651113095330674655303),(1424,1139540460647653546),(1425,11437373169657520209951),(1426,544755279439118142566552436874),(1427,102816485294234),(1428,1085497815613186190),(1429,207262304403512),(1430,4464580488581832212536),(1432,139104395952309),(1433,106115422896282),(1435,132506990280809),(1436,13651153631026661310546),(1437,4021727996733640753158),(1439,120960977551387),(1440,8892357563211104788655),(1441,103367400738063147178860569),(1442,3039579),(1443,1585335794821455960),(1444,75264044855604722401665196),(1445,8855446079355061403737),(1446,981886983952621703),(1448,8264825944946160115767),(1449,132506990485703),(1450,1121523865061097589),(1452,132506319544525),(1453,4612208489316651565116),(1454,8043618185727237677083),(1455,9298167939323516395550),(1457,3579082725447916797974),(1458,8412701700842472407194),(1460,37782289463144991978414094),(1461,1008909131271159904),(1463,1540347076943732806),(1464,963853891262005337),(1465,1860102650487038022),(1466,13087662239),(1467,1085490669525139472),(1468,1441220604597854264),(1469,15168397482),(1470,1441220604597854256),(1472,3579060207452397232153),(1473,1139543212044017839),(1474,16980345005),(1475,7084346957107501006992),(1476,916113412467674390415538610231),(1477,129757540212911),(1478,963857191877664907),(1479,76473450466229296280797378),(1480,11437499272096421175334),(1481,113643491624268673533354039),(1482,851283145185804318),(1483,960671696029296940649682370594),(1485,4612208486566060326968),(1487,1135039062661095571),(1488,120410079993883),(1491,109413622153383),(1492,1008906378531954727),(1493,8892294524910680924294),(1494,128107467563142),(1495,11584893080700599877643),(1496,921139219441970303187357958226),(1498,16443465941),(1499,16912449649),(1500,119311374540934),(1501,136905372827849),(1502,12617969311018801094687),(1503,74960116241692341310070841),(1504,3209985700644520189966),(1505,123709555343515),(1507,106112603701272),(1508,9298185939980077359246),(1509,309519770017737215012013072406),(1510,837768498281513018),(1511,9150449852302700060736),(1512,842273197689004205),(1514,864790096045736000),(1515,8855446076609772716209),(1516,986399381686542483),(1517,102816753819818),(1520,995415378779332754),(1521,1139547061341249709),(1522,139103388950701),(1523,842269349196808334),(1524,9150566928848098377817),(1525,1026919682966642856),(1526,139104396050608),(1527,8043600154838469697559),(1528,968370137823658119),(1529,7932964730244871307328),(1530,1414234198319259698),(1531,124258371461295),(1532,12281905238),(1533,96768768532615),(1534,8892141388779454971934),(1535,132506319184045),(1538,8892348559860342063279),(1539,1139547610761617589),(1540,12765664862997775466522),(1541,72846193360509896266252482),(1542,139104597450940),(1543,1080944184179867695),(1544,990876590350106685),(1545,139104060145757),(1546,14698545294),(1547,34760011924705551143452694),(1549,9150422813659485626426),(1550,9150548930945954291766),(1552,1008923974476701785),(1553,1117015863091470423),(1554,12618009843414642122777),(1556,1117015867252736089),(1558,128104850071694),(1559,238046347968526),(1560,824239005419749496),(1562,134702725243055),(1563,76473598022154291630325941),(1564,1859763),(1565,1026941124584095886),(1568,1085491769037611185),(1569,819742000445841431),(1570,16175112368),(1571,10603585566),(1572,614091105974070521880817033358),(1573,515043205641529215043431448602),(1574,139102986379445),(1575,132504641331335),(1576,100617059295383),(1577,96217066496030),(1580,6789226075725204021383),(1581,1116991675178483832),(1583,132503030800430),(1584,14362460299),(1585,8412701692592913498251),(1586,846818694760842776950768074774),(1588,963203791195364248658964037649),(1589,1085491769037635761),(1591,1085473625417834557),(1592,138553565610008),(1593,1085497267736412303),(1595,124806650757288),(1596,1139516821147656362),(1597,1414190210337841178),(1598,9150404784419448447030),(1599,1121502422705234089),(1600,873801694353686703),(1601,1597582),(1602,517286689366230118061172669833153459150879),(1603,981883686357368922),(1604,309519770017737200168606097422),(1605,114362498277521),(1606,9150422813660022513722),(1607,132504641216647),(1608,931007081019835655304376189044),(1610,120410886242504),(1611,11437499272096421175318),(1612,824246153117777944),(1613,9150422813657874776121),(1614,3039519),(1615,4464634536726974890009),(1616,96768767647783),(1619,9150666030035837517881),(1620,7896044219949998620695),(1621,11806479223652350386231),(1622,5608057922228349820951),(1623,98967590600806),(1624,1116992771199459367),(1625,37781330205429360616488985),(1626,132506721845393),(1628,11437373169657520111647),(1629,1445703312832978970),(1630,1441187618913443865),(1632,93469830922286),(1633,6715407572583236878470),(1634,1288055334031802385),(1635,896316393150300302),(1636,1026944974552776878),(1637,9298275989428407902297),(1638,693273021356469244245145993233),(1639,123315045737123898500644930),(1640,8356976741354039034996823241195585),(1641,1966127),(1642,8855401009271242760281),(1643,12766061180315008196639),(1644,11437526291493953937430),(1645,7896044216647773003834),(1646,5718783429814243287057),(1649,14765744275),(1651,100617126535303),(1652,14698545287),(1653,96217938968603),(1654,14430060714),(1655,7158178974346951868550),(1657,7651336278),(1658,132506252435591),(1659,120406657843335),(1660,16913399932),(1661,9150666047630171045977),(1663,14697603155),(1664,9150593984536695742522),(1665,131951194357894),(1666,7870515857365382719099762832277538),(1667,6368924221690545833409223779008552),(1668,131956495745048),(1669,72846488431799449416114231),(1670,124528251687765581784162329),(1671,8043645190834743615543),(1672,102815679758382),(1673,9150296712869919252510),(1674,13087760559),(1675,1441254696840339512),(1676,97318255845422),(1678,9597673518),(1679,105562713940032),(1684,104576326557677776622018591),(1685,104579573292723340455665695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146439b80b70145 0x28ec1af824f0626 0x2042f181b303d2 0x17dc50940a397e2) (w 0x2b040c4818b049e 0x34540f48131026a 0x10645418440816f 0x2dc5938d150a46)) (q (w 0x93c4d341b383d2 0x2dc51481b31426 0xd3a05bc0a303d2 0xd7e09880a3026a) (w 0x26e2051c0a3069d 0x28e05180f506be 0x2e44da807b0f31 0x2a82051c35f0146))) (q (q (w 0x30da05cc00700f6 0x67c30d86190ade 0x21ac241887686bf 0x114637f83048833) (w 0x2aea229c2c318dd 0xa840ea42018402 0x2a9414942a188f2 0x2b0c148860a8527)) (q (w 0x9444b242918b6e 0x1fec55188fc88e3 0x125655180508927 0x19c4b48cd71165) (w 0x1fa43d38b690d36 0x57c0a287790926 0x200c2078bc30fe6 0x133427d84f909ce)))) (q (q (q (w 0x1fac01987ef0ff2 0x29bc3e9440f8f9e 0x5cc20744938066 0x13ec537440f8926) (w 0x8b42af8a9a8927 0xa1c5dd87e90933 0x15e43e5840f1546 0x133427c8143028a)) (q (w 0x1fac249880314de 0x1fbc3fc817302da 0x103e3e987fb0066 0x206c40782bf0b45) (w 0x13ce5a98aaa893b 0x81615582050c09 0x2a1c30a8bbb09fd 0x814155c571033a))) (q (q (w 0x15e4685882c840b 0x91c028864b0d7e 0xaac0ce842f1202 0x81430b85b507ca) (w 0x5d60ba8571069a 0x17b2102cbff00a1 0x10ba155c2cd1656 0x2dc081434d849e)) (q (w 0x13d60ae878e816f 0x4b6094812d0f39 0x279a27bcc2d0021 0x109c557450f8caa) (w 0x145e36788848a27 0x1e82299cd151901 0x111209bc133026e 0xe1c1c08523128a))))) (q (q (q (q (w 0x66442185270a4a 0x15e457b453d833e 0xe1c1c08523088a 0x6640ce8caf1086) (w 0x51430b454f833e 0x14a64c585270a52 0x2e2c43789cf1025 0x152c1e383fd045a)) (q (w 0x15e42c88c4500a2 0xe1c1c08523088a 0x21f442185270a4a 0x32bc29487c90a7a) (w 0x6660cf8199033a 0x6660cc854f1055 0x2e420cecb8b00a1 0xb344ea419f92fe))) (q (q (w 0xe1e273897c8703 0x111605a8c530eed 0x148e07685dd1a25 0x4f60ff813d04dd) (w 0x3b62228c6101d9 0x10543c28b5f1449 0x28bc33883bd147e 0xfec2da852f07f2)) (q (w 0x1e3c54b85f30726 0x3144c985750e26 0xdc017846b0f26 0x3fc3a885230bba) (w 0x108406680ed171a 0x1e34020877d016a 0x3b62f181990f06 0x1b32222c1170e7d)))) (q (q (q (w 0x231a291c5790796 0x148c0284445888a 0x3fc0178a2e8a4b 0x2dea07fc477016a) (w 0x3bc293c18b030e 0x3fe05a837101fe 0x3fc294c26f03fd 0x14a207fc477016a)) (q (w 0x22d229ec0b508ee 0x28bc555805b0822 0x3fc29e83c90ada 0x19c575405b8332) (w 0x10841b883ad08de 0x12fc15e83c90716 0x43445d40ff8332 0xe2c21080ff098e))) (q (q (w 0x33409e82bd0792 0x16c23a80b501da 0x16c23a80b50a52 0x16c23a852881db) (w 0x61c0c58b7b016a 0xdc402d803701da 0xbc67b405b816a 0x3b602d80b50202)) (q (w 0x12ba07fc6fd115d 0x111448a43ad8906 0x238c45a89b31242 0x3341fd83bd0842) (w 0x40401b80ed005e 0x1b3a23ac05b016a 0x1b74235850b0906 0x12be32888b7131a)))))) (q (q (q (q (q (w 0xeb625783ad1191 0x221c40781171625 0x7741d6886b104e 0x93c0ed875507fa) (w 0x3345fd8997045a 0x77201ac9b3006a 0xeb605a80ed04de 0x228c2698483161d)) (q (w 0x12be43888a110fe 0x12fe3a28a530a15 0xef41d68579095d 0x108401a805107f6) (w 0x1b0c537802f004a 0x10fc22d8475147e 0xdc076826f17c2 0xbe02d80b50202))) (q (q (w 0x1d543be83fd139d 0x1dec5fd822d049e 0x1e143ca87f11366 0x28fc017878d0f0e) (w 0x16c080847514de 0x10fc22d8be10d86 0xbe23b80b501da 0x4f41f1403582be)) (q (w 0xbc07d80b5057a 0x7fc61d826e80b7 0x10fa076c19906e2 0x4060cc837118c6) (w 0x3b209ecc51005d 0x54c01780b501f6 0x2d460740ed805e 0x4f4028802f01ee)))) (q (q (q (w 0x4f403e80ec827b 0xb6c61840ed805e 0x3dc1a78524827b 0x11a20a9c0b5005e) (w 0x1dc1c580190a1e 0x3340a983f707ea 0x12141a780510842 0x3ec0da813d00b6)) (q (w 0x2d401780f71932 0x1b9c35189e682a7 0xff420b850d0032 0x144242813d02a6) (w 0x2d41a78c99036a 0x16c01780fb01ee 0x1774031401981da 0x272c1d983fb0792))) (q (q (w 0x3dc1d9810106fe 0xbc07d801900fa 0x19bc3114019816a 0x3ec01a80f70032) (w 0x1ed202dc0b5005e 0x3dc05a80190796 0x6602d8035005e 0xe22017c7f10d99)) (q (w 0x66448240358332 0x3b60cc84ec80b7 0x253a080c19914a9 0x664527413d8332) (w 0x9be0cc841a82a7 0x1ae21c4c1991525 0x66400543ad8332 0xece0cc87de8017))))) (q (q (q (q (w 0x129a1e5c199171d 0x66450e43e38332 0x10fe0cc84fe8837 0x292a22dc19916c9) (w 0x66460544698332 0x11de0cc86be88eb 0x1562253c1990bad 0x66418644af8332)) (q (w 0x126e0cc849a861b 0x138a276c1990ba5 0x66427c44e38332 0x460cc801089f3) (w 0x2faa27fc1991691 0x664209450f8332 0x14960cc87248827 0x10b21c2c1990709))) (q (q (w 0x664378442d8332 0x9c60cc82708a53 0x128a254c1990951 0x6645a044a38332) (w 0xe0e0cc83828a7b 0x25da2a5c1991875 0x664624454f8332 0x15860cc8bc88ab3)) (q (w 0xa2b4c1991991 0x6641da40038332 0x10be0cc842e876b 0x13da1a6c1990699) (w 0x36466c41998332 0x31fc5fa8a5c89ef 0x41c35481088adb 0x130c4cf43d587aa)))) (q (q (q (w 0x18022b7c7510f06 0x2ce22b8cacb17b6 0x1d722bbc36906d6 0x167c0b68607197a) (w 0x134c3518705107e 0x23451286cb0d8a 0xdac1b3836501c6 0x5643ae457b86d2)) (q (w 0x23407180d90efe 0x99c2d28709161a 0x2c8a046c36906d6 0xc7421743038606) (w 0xb341ac86c1045a 0x10fc15282aa8b1b 0x10bc1db853b063a 0x2912152c5630b26))) (q (q (w 0x13aa2c9c36906d6 0x207a275c36906ce 0x165c116824f06b2 0x14342f983fd0a76) (w 0x264c35186dd0e26 0xd9424184670d96 0x264c686459986d2 0x59c3ae881f0d7a)) (q (w 0x166441f8163082a 0x16ae1b281dd10a2 0x152c403891f1075 0x534033810d1226) (w 0xda41b1836515ea 0x1a1465c81a301c6 0x38c4f186cb121e 0x75441b85ab0efe))))))) (q (q (q (q (q (q (w 0x1d74086813c8b57 0x38c06a830b106e 0x2a142ae877f03b6 0xf1c60a8ce90d32) (w 0x33ac3bf4097812e 0x20ec09ec4eb0976 0x1b5464b80cd012e 0x1c2c38486850c6e)) (q (w 0xda41b382670b26 0x244a04bc5ab1506 0x13ae04384b1174e 0x1a6c42887030aed) (w 0x15ec41b8a070bb6 0x13ac3bf45af86c6 0x92c5c188550b5e 0x71c2cb824f103e))) (q (q (w 0x7a42d58a831716 0x16be1538097100e 0x2fdc2d783c71075 0x16ac5418097100e) (w 0x2e2c2c78c04812f 0xa042ae45af9506 0x4f2140c3c708b6 0x20ea09ec36906ce)) (q (w 0x334208813d0502 0x1a1431b86d5192e 0x99c2c9870b0e12 0x2a0c04b85af100e) (w 0x1f4204bc2a70b56 0x211404b813d8af2 0xd9e2bc8844812f 0x2bd42d781d5106d)))) (q (q (q (w 0x269c03385970efe 0xda41b28a3b07c2 0x2b222c9c1e9054e 0x15ec4b845ab8b1e) (w 0x20dc00589750efe 0x15c402181dd09d6 0xc0415386010bb6 0x28841b183e3103e)) (q (w 0x2b22021c85503d2 0x10a275c1e9038e 0x1d742d584eb085a 0x207c16682cb10a2) (w 0x164c123824f0496 0xd9c3e881e91442 0x25c16182a706c6 0x77404688368087))) (q (q (w 0x10e02188070bb6 0x15442a285db072d 0x93c2ca85970f5a 0x5ac40f408d8cf2) (w 0x25c0218851059a 0x1dfc5c088368087 0x105441f815d0bb6 0x2343ae836507fa)) (q (w 0xb441658851103e 0x25c15380430eba 0x1baa021c845027a 0x2112046c36906ca) (w 0x10e02188490aea 0x25e02181ff0fd9 0x1fb209ec2db0eb9 0x21421b1c0430bc6))))) (q (q (q (q (w 0x178c2ee8837011a 0x23641f80430fda 0x214455383790b31 0x9842f185dd106e) (w 0x23436287050b4a 0x25c41f836906d6 0x15e43e885751092 0x23602187ed108a)) (q (w 0x542cc80ef0279 0x178c2ee883710a2 0x10c3f68041103e 0x1f442ba8849107e) (w 0x23604688450af2 0x640a6810d15c9 0x197c0a84019819a 0x4f6351890f06b2))) (q (q (w 0x1fb21b3c3670fa1 0xd9c04b8043011e 0x21142ba8849082a 0x5b43ae4367811a) (w 0x1c2458684670912 0x20dc1b388550aee 0x2341b4836506c6 0x1fb42ee809710a2)) (q (w 0x23440a740438086 0xf1c3d88ce8811b 0x3d44b940979552 0x30b44ee436381f2) (w 0x11cc080436597da 0x11a2080c3c707f6 0x421b3c0350862 0x7a40e58be7164e)))) (q (q (q (w 0xda62198ab88397 0x18721b5c4171399 0x2afc0a640f981f2 0x32e4024828a86f3) (w 0x1a144a984bd0572 0xde2145c043121e 0x133c53d4431822e 0x205a219c04309a2)) (q (w 0x20bc3fe88a71956 0x257c4eb44679152 0x1084016447382a2 0x158404081b2805b) (w 0x143205bc0b71426 0x4340e541b3890a 0x13ae25e895300ce 0x229c44088c511bd))) (q (q (w 0x15de474899a8ae3 0x9d42bdc12915c9 0x166637a85428b27 0x152a1c8c39102a5) (w 0x13c41f445ab80ce 0x164c5418ce3078e 0x152c4ab8aaa87d3 0xb2c06a85a68b27)) (q (w 0x22d407289b88b5f 0x133460840e5823e 0x16d445385711302 0x154c02a822503ba) (w 0x3d41658cd50c46 0x20bc05a80ab0166 0x47c0ae815b1372 0x7fc3fe890703c6)))))) (q (q (q (q (q (w 0x24043815f1102 0x15645a80e50ed6 0x1a8c3248ccd06b1 0x267c41786cb0596) (w 0x3343fe815d04f6 0xfa443989b90f52 0x2ae08f80e50ed6 0x1c141ac82db1761)) (q (w 0x9c36586c50d46 0x1984352870d071e 0x10c20189db0d5e 0x229c2ee81cc804f) (w 0x8dc01389c3133e 0x133c26984f5105e 0x1442bc80a109a2 0x22343dd87490156))) (q (q (w 0x3354213876b0292 0x21cc072805510c6 0x9e0ad804307d2 0x220202ac2cb13cd) (w 0x22d2013c02702be 0x47c4dc40ab817a 0x9e01380f5116a 0x12f2059c1ab09ed)) (q (w 0x32ca05ac6c11172 0x110205ec8170782 0x3c00b8009024e 0x1dac16580f100a2) (w 0x5c43a48173105e 0x5b40ff87fd0056 0x153a072c0270f1e 0x6ae2da85ef08f6)))) (q (q (q (w 0xf9446988a70c32 0x194418e81dd09f6 0x2f42b3895d1152 0xb2c07288170782) (w 0x1dac41781ff0ffa 0x21cc00b816d02e6 0x2f6013878f07d2 0x177445382011a11)) (q (w 0xf042f18863017a 0xfa443980270f1e 0x11fc24340ab8156 0x11144c683d108d6) (w 0xb9406b86511136 0x1e3c439888d084e 0x35e021876b102e 0x284a072c4eb00a1))) (q (q (w 0xcfc55141e39506 0xf0452f4237824e 0x8dc0f142e5902e 0x5c43a480f100a2) (w 0x5cc41782cb05ca 0x1ff40b6802b0ed6 0x9c3c780bd0156 0x14e427b40ab87d2)) (q (w 0x10ca0f1c6bd017b 0x17bc2848b47051e 0x22dc1cd88d30dba 0x2bbc47d885b0ca2) (w 0x329c11bc0e312a6 0x100e45387fd111a 0x2d1c14783a30865 0x1b742f785f30a12))))) (q (q (q (q (w 0x2b7c32888b711a6 0x1223fc14d11f6 0x10c31540058086 0x13d6021862c890f) (w 0xdda2a9c0430d55 0x10c35743778086 0x15c602189a88acf 0x18822d8c0430d61)) (q (w 0x10c58a45b38086 0x28602180a08b77 0x9fa2dfc0431601 0x10c38b427f8086) (w 0x171e0218af08b8b 0xbea2e4c043199d 0x10c12642fb8086 0x476021811c849b))) (q (q (w 0x2922e5c0431521 0x10c08c40a58086 0x112e021844a8233 0x276a256c0430959) (w 0x10c15845cf8086 0x17460218c688563 0x7422e9c0431611 0x10c14841d18086)) (q (w 0x10e02183d48523 0xaf203fc07f0dc9 0x176c251433b8676 0x5560a4815487ab) (w 0xaf20c2c1850395 0x263c4a944a38bc6 0x8bc3c945d781c6 0x9241c2422f8c8a)))) (q (q (q (w 0x9f454183848493 0x924265427d8792 0xf2413e800f06fa 0x12f41fe8960801f) (w 0x33b463042498b26 0x15e02b805d0792 0x338c171400f801e 0x9dc007818b001e)) (q (w 0x9de168804280bb 0x9a413ec5b30ae1 0x7ba134c2b513fe 0x166205856500b2) (w 0xe5a0f7c2cd15c1 0x1cc25242e3956a 0xe160b6875a80e7 0xd5418382c31421))) (q (q (w 0x193c45b868f0d36 0x74c0084307829e 0x21720e9c229050a 0x2453481d302e2) (w 0x21448982290082 0x154422f43c9836e 0x8ac20a80610726 0x6dc04283c90bba)) (q (w 0x117c1dc85908793 0xa4e28a82930aa2 0x206c09e871d1531 0x1d6440e85dd1936) (w 0x129615e81b70ef6 0x13122b8c01910ed 0x17d434b842109ce 0x643b144c59532)))))))) (q (q (q (q (q (q (q (w 0x4342b884c50033 0xaf406688c7029a 0x1e4c54c8794898b 0x177415e84c50ea2) (w 0x1a7c45b899311a6 0x8b425283590d36 0x3dc07e80ef0452 0x21448983c9019a)) (q (w 0xb6c00c44c5836e 0x10c434d88b70ae2 0x3340ed832316fa 0x1dc416d88ae8033) (w 0x13142ee80c50032 0x3f4077822b094a 0x8b41e480cd01ee 0x6dc04289130452))) (q (q (w 0x3f40048007036a 0x1c0da40198792 0x45c3c644a58012 0xc742ba8a2310e2) (w 0x1544490861b01ae 0xfe41fd8a2f082a 0x6430184fb094a 0x8b411581db0a06)) (q (w 0x3bc01b80f70452 0x244c1e480fd057a 0x660ff81b7010a 0x34401bc1590ed5) (w 0x189c17d85b30f1e 0x1eec4468817063e 0x35e0e0835681a3 0x3de16580d505c9)))) (q (q (q (w 0x1daa07ec04b02fd 0x8e43a480f702d2 0x7061e0881701ae 0x189c121806905f5) (w 0x84c16482c50382 0x1a6c0a7814d06aa 0x35c349868d0c6a 0x205c3dd888d14c2)) (q (w 0x1a448441c18782 0x1eec0a7814d05f6 0x11c01f87488457 0x5fc0b480010096) (w 0x196431d876b0af2 0xc2c22487bb111a 0x194c34787050c7a 0xd4c313822b0c9e))) (q (q (w 0x1eec44682c9059a 0x3dc3b583c104ce 0x7041918321063e 0x31ec3074001902e) (w 0x7408e403f864e 0x11e0248109013a 0xe9400e84d10895 0x42408385090a1a)) (q (w 0x124341864712b2 0x35421482b515be 0x7408a80428093 0x53449c85090a1a) (w 0x191c31a89590212 0x1674569401d81aa 0xddc136811509a2 0x18fc32086730b66))))) (q (q (q (q (w 0x7c04f84550182 0xa3c08481070756 0xe8c13480a48087 0x143408a802309a2) (w 0x1b9c0a689390a12 0x10c3218649116e 0x1a542f982b7051e 0x12400e871b0d06)) (q (w 0x17200ec49101aa 0x1266748043878e 0x276184896d138d 0x20f4265866512f9) (w 0x19c22b83fd152a 0x2a7c3d087b507f6 0x1854681897303d2 0x1ad41b7836d06e2))) (q (q (w 0xbe017818716ea 0x168204fc4f112f9 0x28dc18540c18a5a 0x99c56e411d9266) (w 0x298449e86c082d3 0x24cc650830a83d3 0x2e42115c6830d26 0xaca0e1c1db0386)) (q (w 0xd8411182c30346 0x2984185831d03b6 0x88e13386830d26 0x13342698b311039) (w 0xd2c21f835e84d3 0x209408b880484db 0xd5e21c857a851f 0x45c13384d31455)))) (q (q (q (w 0xccc1a487590ee2 0xccc299435f863a 0x12dc5a28a1486db 0xdde2f189a286e3) (w 0x19ea1d1c25100a1 0xff428283f90716 0x11b41cd850c8757 0xf0626d85c9095a)) (q (w 0x25fc25e80230571 0x5f2011c0e3116e 0x7c0e481d10a62 0x13dc4cd85f3074a) (w 0x1a1436e87130212 0x2b1436589930c92 0x5f616880d90d7a 0x1af20e4c6850569))) (q (q (w 0xbbc1b043c98716 0x10a613382b885df 0x112648f8c9d1711 0x112e2eb853503e9) (w 0x170222ac27b10ed 0xbae175842f0686 0x1dea1a1ca89168d 0x1fa43cf8811003a)) (q (w 0x1614297854288af 0x13442b3827f0de6 0x11ac2848b470846 0x234c4c686dd0736) (w 0x194445b8acd11f6 0x1fa43bc88c7022e 0xb4416e87f70fe6 0x2b341a387fa85bb)))))) (q (q (q (q (q (w 0x1de446381170ca2 0xd1e16e87f30fd2 0x194423f88d31501 0x2862211c8c7022e) (w 0x5f4248c52f0a72 0x1e243bb878d0416 0xd1c16e84570846 0x7c13b417d804a)) (q (w 0x1b7408482b70a12 0x264c08986490d0a 0x30945778b810d96 0xa541d28432803f) (w 0x14245a38a81152e 0x1b7438981070212 0x2b1436589930c92 0x238a083c0d9184a))) (q (q (w 0x72c02841098806 0x243c32480468397 0x2bbc1f8801f0d96 0x203200fc2d1184a) (w 0x17343bd4047932a 0x11e023869684ef 0x16dc0508b1f093d 0x1c0c4c984d3084e)) (q (w 0x11aa14acb470dba 0x234c318898d03de 0xb7668b805083df 0xd1e40689f91039) (w 0x203a1d2c24713f9 0x9144fe4347868e 0x19e402842458082 0x100e5fb805087e3)))) (q (q (q (w 0x6c222bc8d910d5 0xd4e64b81b186a6 0x115224fc8b91a2d 0x13aa22ac98d03de) (w 0xd4c5be449f893e 0xd4e35186850c6e 0x5c1b7802f0ab9 0x10a60718428802f)) (q (w 0x1e8a006c00d002d 0x16dc14a89df0646 0x242c67d40178906 0x79c32744a58906) (w 0x12b6071845c83cf 0x2072123c24717a1 0x12de43c8803123e 0x131619181e9081d))) (q (q (w 0x9de3c08cab04ed 0x11fa1d2c3a51241 0x247a23fc0e3059a 0xa405344cb8aee) (w 0x2ef415b850d0736 0x44c4bf895908da 0x1a6c35086f709b6 0xc8c6558a770576)) (q (w 0xd2c6064029859a 0x19f44cd40a7840e 0xa62418028840f 0x361b980130019) (w 0x29821a5c7270979 0x20cc40088af0646 0x141619181e889d7 0xaf2296c1690709))))) (q (q (q (q (w 0x150e071853383aa 0x1d8c5f482db0b59 0x29341fa457190ee 0x19441de83fd131a) (w 0x45c49382e911e2 0x5b460d4577884e 0x38c34f84551a02 0x201440d87e90b1a)) (q (w 0xb344474455857a 0x15ee4ce848304ce 0x230a2c2cc4b07f1 0x121c49884010642) (w 0x1a435184018b66 0x105c23187390dce 0x15dc033858507fa 0x1fdc3cd80dd01c2))) (q (q (w 0x15ec256845d0fea 0x15de21381170292 0x200c13382cd10b5 0x131608b8577098a) (w 0x13143f584491069 0x150c17c4449857a 0x203c6808b46898b 0x164e68687588af7)) (q (w 0x2c8c5c981c50c51 0x1a14469832b06b2 0x29dc08885bd0d46 0x8dc2d186e70dc2) (w 0x203c680857b09a6 0x206c3cf8811057a 0x221c23f8802846f 0x11fe457889901fe)))) (q (q (q (w 0x31c22d6c0e305f1 0x22bc25b88b71a1a 0x2df446a85ea896f 0x16542c8822d0a76) (w 0x2b1c2f545cd8b6e 0x1ca435188d316fa 0x17342af860b0e5a 0x1fa2e6c5b70646)) (q (w 0x121c334407f810a 0x13d627a85c88bb3 0x172629280ed0091 0x131a0f7c0e303dd) (w 0xe1c272854f068a 0x3841264345878e 0x2c2c109814f02a2 0x266c1d58462870f))) (q (q (w 0x7bc5e086e100ce 0x12ac401826701c6 0x243c1c341ef8906 0x2d6c25086e70b7a) (w 0xe1e19184831336 0x2c3a272cc4d0581 0x3404008842704d2 0x178c042841f057a)) (q (w 0xef41768bff002a 0x2a0c4a583c7101a 0x12d22a7c80f1036 0x9a435980c7005a) (w 0x87c3ac801101d2 0xa9400e824b04a2 0x11542c6869b12d2 0x203c2a787e9057e))))))) (q (q (q (q (q (q (w 0x2034408879f1036 0xbb43ee8bff1466 0x158c48083b3077a 0x2a0c4a583c714ce) (w 0x8b410e83ae805b 0x334185855904c2 0x1114351863700ce 0x34a421386d705d2)) (q (w 0x42074c1db022e 0x21420f839304da 0x3a443b886b002a 0x2ffc51985e3057a) (w 0xef42b1890105da 0x3a6541894b078e 0x92c1f7819917d9 0x2cc41bf85c108be))) (q (q (w 0x252c5ff85630622 0x20e421f41999506 0x158c4808a330332 0x15dc15e41999506) (w 0xbb440087f30332 0x3a4541894b078e 0xdfc1f6845e81d3 0x1334210831108f2)) (q (w 0x53458d84bb019a 0xaf434986350daa 0x76c08b89e10616 0x24041d983bd1466) (w 0x2a0c4a58a670ac6 0x9345cb419984ce 0xc1414481a7035a 0x1a3400889330616)))) (q (q (q (w 0x1a6c125821f12fe 0x21dc438858d054a 0x99c0cc87af10da 0x76c1e3802d01d2) (w 0x28cc5ff894b1202 0xb6541856305da 0x8aa074c7bd06cd 0x249c0468635045a)) (q (w 0xc2c0d380fc843b 0x8ae4bf868d1266 0x1392126c02d1241 0x33426681d306ea) (w 0x120c213845d15a6 0x178c0048085057a 0xba608b8015154e 0x87608b82cd0439))) (q (q (w 0x70c113431184ce 0x1a6c1ac822d041e 0x227418880670456 0xc7c45a820b111a) (w 0x45c16681e90642 0x4720e1c267122a 0x16c208ec97f0d1a 0x162411d850b09a2)) (q (w 0x47434d86dd06b2 0x122c247821d00ce 0x15d42c388890f6e 0xb340f4831f0386) (w 0x2f9417487d304ce 0x2a0c48a8117116a 0xb4126890d11b6 0xaf467d8b6e8387))))) (q (q (q (q (w 0x28bc4f784690716 0xfa403f86e513ee 0x152a11dc3c7001e 0x27dc5eb424d821a) (w 0x54674808519ce 0xa02188ca83078a 0x27dc60a86cb0c6e 0xd9e1f4807f0476)) (q (w 0x17421c839101d9 0x22f415e8b191a06 0xd9c2ba85870702 0xc443e98267059a) (w 0x243449088b5013e 0xf1c0078a83078a 0xb601681c311b6 0x182a076c9530579))) (q (q (w 0x70e683859b03f2 0x89c0ed809d0945 0xc461918b7d045a 0x25a44d08c850321) (w 0xc8c34d869d0d1a 0xe841e7844c86cf 0x2d1c28583eb009a 0x1b544ac87231636)) (q (w 0xc4427586930d1a 0x45c644806706ce 0x22bc19188770d9e 0x18dc476404d9036) (w 0x183c110872d0582 0x2c42f184cd0c46 0x8b4673802f00ba 0xc8c5bc8b7d0586)))) (q (q (q (w 0x2c60ed83c7001e 0x26841848ba10c1d 0xc4634d869d0d1a 0x131c58c810d01d9) (w 0x1c8c30784cd00ba 0x6c4349868d0c6a 0x2de45be80b11002 0x15742af81db0622)) (q (w 0x14402683c70aaa 0x206c45785790646 0x13654188951142 0x1e7c15e8d010529) (w 0x234c59b85ec81db 0x172c2af850b0dc2 0x123c245857d0c12 0x90a0d8c4d311be))) (q (q (w 0x17b42a085c507fe 0x1ca44ac88d30a16 0x15f411681b10e56 0x134c46f848b0af2) (w 0x25642e5850a8363 0xd6434e86a11342 0xcac245848f0362 0xafc5cd88df0652)) (q (w 0x15f426980ed0bc6 0x20542db879f1022 0x33a42c78ce68363 0x2c643d04375802a) (w 0x11aa1c8c00f06ae 0x38c24e86f719fe 0xafc3f482bd1a02 0xf1c2aa83750722)))))) (q (q (q (q (q (w 0x15e402881b1101a 0x2a0c40e88150b6e 0x2c921c8c02d009a 0x31c266840b063a) (w 0x2b4c2c287711446 0x109c10081db0022 0x1cc0dd822d0496 0x21415e80ff132e)) (q (w 0x2a9c0038b4d19ce 0x21e40a480150bc6 0x83c49943af8e86 0xf6c3488631043a) (w 0x83e133855d03b6 0x24cc1ed81bf01f9 0x243c3428637124e 0x7a4190831f04ce))) (q (q (w 0x2c6c1de820e81fb 0x6fe02880fd0dae 0x2341ac822b0d35 0xdac661420f859a) (w 0x6f411e874f00f2 0x17cc2478567031e 0x1c7426884cf0b8a 0x83c11680fd037e)) (q (w 0xb340f4831f0642 0xebc224880304ce 0x22643e3857900a2 0x2a0c43c88a30e86) (w 0x3f61c8802d009a 0x1cc06382991649 0x2fc0dd82850582 0x15e40778051154e)))) (q (q (q (w 0x21c42b882c3099a 0x120c00b84ab0152 0x245a685e3057a 0x2fe1918015000e) (w 0x7cc58182d902fd 0xd9c5cd87f70096 0x32244b1850507ba 0xc8c2db811709a6)) (q (w 0x1a6c298819e81df 0x1fcc1668cab0556 0x67e19185b710e2 0x67c077ca7f01dd) (w 0x1340a480fd017e 0xba05fc391005a 0x7bc15e8b1906ae 0xaf207ec00f059a))) (q (q (w 0x133425382070f7a 0x18dc184810d098e 0x31f4191860b0e5a 0xdd40ed80fd1006) (w 0xf1c2aa855d0abe 0x1341c880bf0ad2 0x1842026c02d1506 0x76c045890f045a)) (q (w 0x16dc56183dd0e5a 0x157205fc0510646 0x1a6c0ed89691a56 0xc1a07ecb7d1626) (w 0x15741fd80670442 0x1c8c0e1859e833f 0x1b4c4b486370e0e 0xef40cf41bb8dae))))) (q (q (q (q (w 0x30c1e681bb1a52 0x8b467387b501ce 0xaf41ae842701fa 0xb6c16c876506ee) (w 0x1ecc54182c305aa 0x135c19185b710f6 0x14428287f5017e 0x21fc2bc886b08ae)) (q (w 0x1344078885110e 0x171a061c02d0afa 0x182c2f68c7b0a7e 0x1a7c34689a111a6) (w 0x30c5bc869b0d3a 0x115c05f84d709aa 0x22142db857d10d6 0x203c01688870646))) (q (q (w 0x30e026887f0af2 0xc445bc80b11345 0x15542ae855f03b6 0xc8c02880c3078e) (w 0x203c43f88870af2 0x1360168a83009a 0x2452058c9df1229 0x120c15e85e301de)) (q (w 0x24342db83230162 0x25c0078d028163 0x33e40588097973e 0x1340168a831242) (w 0x124a016c04d11b6 0x214c17f804d8766 0x2c648688af005a 0x13617f89010099)))) (q (q (q (w 0x53a061c02d0ac6 0x33c158848700d2 0x189c12185d101a6 0xa4c5bd40cf831e) (w 0x178c15e869709ce 0x34e0b684151506 0x200a015c02b192d 0x22dc4bf802b01a6)) (q (w 0xae0b6881d0292 0x15242a885e30f59 0x106c2e185950f7a 0xd6415e847b045a) (w 0xac34d8d0d19a2 0x15f40b6877105b6 0x15e4028841510ae 0xb405880c31146))) (q (q (w 0x30e1da83448057 0x643b580f70ff9 0x24640558d0302da 0x2a0c56d80c3116a) (w 0x178c3e940d393a2 0x45c1008169057a 0x15d439e40e79242 0x30c48a80e701a6)) (q (w 0x33e44e88a8315b6 0xae058802d0056 0x2c608b80fd17f1 0x12ea021c4e70085) (w 0x182c0bf859d00a6 0x26fc4d08d070612 0x193c06740d38d1e 0x1d3411c80d30d3a))))))))) (q (q (q (q (q (q (q (q (w 0x8b42ca81710abe 0x10c43b81170162 0x22542be82d305ae 0x6420a83230f86) (w 0x1443b785af1002 0x45c55d8bf88163 0x1a6c45b804310ee 0x200400c80b116f2)) (q (w 0xac541876f0b5e 0x15e4028802d1036 0x2c6016816d1142 0x2a5c266849b0579) (w 0x1a7c4d088d30c12 0x32a402340cf8d3a 0x133424d8049057a 0x1c5448789a10c12))) (q (q (w 0x170c29d85ed0e3a 0x157c0678359045a 0x180c64d875911ae 0x2542023c4150b6e) (w 0x138c49b866314f2 0x2aac2ae821f09c2 0x10541e38c150092 0x34e21384a2819f)) (q (w 0xb40a4816d008d 0x2fa023c02b0162 0x1d8c5378117099a 0x10542e680cf08f6) (w 0x1d7c3b4857900a2 0x15f454182c305b6 0x31ec08b8290817f 0x234c2f683a70b8e)))) (q (q (q (w 0x147c1ec868d1342 0x1a6c34e869f089e 0x12ac5bc8b9b13d6 0x16dc2be8503017e) (w 0x13242e640bf8646 0x11c0b680be819f 0x11e015802d0162 0x2c608b80fd0945)) (q (w 0x1da405881770481 0x2ac5cf8575122a 0x1f4c00c871f1a06 0x180c54182cd05b6) (w 0x1372055c8b5121a 0x154c63d86d9022e 0x17b42bf83a70b8e 0x147c1ec868d11a6))) (q (q (w 0x27ac227869b0d3e 0x2ac2558b791736 0x24342db89210646 0xb4281802b008e) (w 0xba424988268057 0xecc41281990fd6 0x2b6c1768a31078e 0x20144108a831296)) (q (w 0x249401588351066 0x13642e2402d8056 0xe2c57a82bc808f 0x2f3c55a87bd0fd6) (w 0x10840338d1f094e 0xa3c572854b078e 0xac4928821021a 0x37c0258b3a8157))))) (q (q (q (q (w 0x53c1858acf0c12 0x18dc36a8723029a 0x1c2c3848703121e 0xb3c0bf404b89a6) (w 0x2b3c2f6805380a6 0x1a3c4df88d30616 0x241a058c64f0ca2 0x18dc1ca830b03b6)) (q (w 0x182423d872d08f2 0x172a05fc4d315f6 0x39e28585090742 0x2e441858053159d) (w 0x1b74342863712d2 0x28ac19383250dce 0x171a029c4d304ce 0x142c28483d70742))) (q (q (w 0x33403380bf00a6 0x14ac058814d029e 0x109402585a10a6e 0xc9419384210856) (w 0x1fac1338a2b06e2 0x134c00b82bd0bc6 0x16dc40288290f46 0x20b42bc80510aea)) (q (w 0x1a343918608802f 0x99c4f4830b099a 0x76c2af83750fd6 0x20941e3855d0aaa) (w 0x201454180ab002e 0x2494419802d0b6e 0xac416857900a2 0x12e67a8042802f)))) (q (q (q (w 0x34c2cf4053851e 0x2ae41985b70e0a 0xef40698ad50975 0x193c0a7806700c2) (w 0x20cc01685b70156 0x249400b882700a6 0xf4c2e340ab8056 0x12343048b1b007e)) (q (w 0x106c3ad84cd0732 0x17ac23d816d14de 0x1a3c4df89a111a6 0x16dc410864f0ca2) (w 0x4142f5403f882a 0x5b4469875b0bda 0xef406984bb0da6 0x5340a7806700c2))) (q (q (w 0x2014055852b007e 0x15d4419802d0b6e 0x5c4138053105a 0x1faa016c02b124a) (w 0x20cc402802d0a5a 0x249400b882700a6 0x12c412402d8056 0x249400b8827005a)) (q (w 0xdec1d440178056 0xb60d389328057 0xd201fc73d10fd 0x117a029c413138a) (w 0x1a420040ab8762 0x158c05589428163 0x2fe1fe80488157 0x34e4cd8463099a)))))) (q (q (q (q (q (w 0x164a061c4090185 0x142077c16d082a 0xa3415a40f799ce 0xb431340fd9162) (w 0x3f406f82fb014a 0x2f32016c1150222 0x202405382a50496 0x5c5f181ff0fd2)) (q (w 0x15e402889211036 0xcac01640a5902a 0x1a8434183551606 0x3f61e483f8805b) (w 0x5b420a80670eb2 0x75415e857b097a 0xb431a8b0d12b2 0x1fa43cf8811101a))) (q (q (w 0x206c490881503fe 0x9d404287a0805b 0xb40078ae50a96 0x15e40288809021a) (w 0x22dc077402d902a 0x75415e823712a6 0x7fc15f802d0fd2 0x29440e881b1242)) (q (w 0x23a406940ef802e 0x4160ea82bd12a6 0x2034082804b101d 0x1fa415f802d01de) (w 0x2484052881d03fe 0x28fa016c0171036 0xedc23b843f04ca 0x316c052c24b130e)))) (q (q (q (w 0x11d2077c853014e 0x3ba082c4fb0506 0x24342bc80511462 0x266a077c8a1115e) (w 0x83436e831d1826 0x5c0ea417f916e 0xa941258c868333 0x67e08b8b5d014e)) (q (w 0x2efa0ddc251077d 0x158c48080a7014a 0x1e6c0588738814b 0x38c06e80e10d46) (w 0x23ec47886e70a42 0x1ee41fe846311c2 0x32ec2c640b18906 0x6ec05280b10fea))) (q (q (w 0x7fc2b18901033e 0xaf45f18017005a 0x45c0bf40a58332 0x21c443f89f3123e) (w 0x1442bc85630ff6 0x5c01681ff014a 0xf2c1dc84ae814b 0x2404141810504de)) (q (w 0x5c05280b18ac6 0x12941c08108814b 0x52446d81d5057a 0x45c3e9801701de) (w 0xf940d54105805a 0x194418e88d30c32 0xaf407189530576 0xb3408284fb03aa))))) (q (q (q (q (w 0x24544e887d3022e 0xb407781ff014a 0x11fc15e40a5802e 0x7fc43c874303aa) (w 0x272425b8532820b 0x15d445481ff020a 0x29600b80a51146 0x17242928b5305c5)) (q (w 0x27c1e381d50ac6 0x1f4a082c017014a 0x264c11d838103fe 0x30c46d80d30dba) (w 0x41445a81d5057a 0x5c05280ef013e 0x1b041818952813f 0x1a140ff8803059a))) (q (q (w 0x34c37386a3121e 0x4140258886820b 0x15d445481d5057a 0x3bc052809f1146) (w 0x183a025c02d002e 0x22c0f983cf0cb6 0x2af44d082c9058a 0x193c17c843116c6)) (q (w 0x7fc400891f01c6 0x15e408b8199057a 0x228443b88850a2e 0xc8c30180170f86) (w 0x22e2be802d0096 0x81c46583d303f1 0x1fcc3cd84d30fb2 0xc8c16c82cd05aa)))) (q (q (q (w 0x2164014409f8906 0xd0c3d7886d0fe6 0x16b2014c483013e 0xa443587f51346) (w 0x12c00b808b03fe 0x66415e857d005a 0x25740b6876e8053 0xc8c43b8801022e)) (q (w 0x27e0b687ce8117 0x27c17c816d0985 0x264c07e409f8292 0x5b434d80670ec6) (w 0x27c3f98cab016a 0x7fc04581d5057a 0xb40258323002e 0x1312014c029082a))) (q (q (w 0x24340ff87d3059a 0xb400b8029122a 0x21437440298096 0x214c572854b04ea) (w 0x18bc1e0408b801e 0x2df42af81f30c1e 0x263434d86dd0ab6 0xb2416281db1342)) (q (w 0xde43278651116e 0xaf407189530576 0x4340ff880103aa 0x15e41e380510116) (w 0x22543e188a1110a 0x434559409f8646 0x44c18440a5829a 0x1f8433b81f3000a))))))) (q (q (q (q (q (q (w 0x29406e80e104d6 0x243c31b8b7d1a0e 0x267406986e70d46 0xb544d187f70f36) (w 0xf1c19182d9059a 0x3be08685aa800b 0x21043fa8953097a 0x1a8445b895901a6)) (q (w 0xaf40028b790d36 0x27c10581ff03aa 0x5c016804b0052 0x1d1c66e845a800b) (w 0x27ca07ec4170822 0x3f402484cd070e 0xf1c44487b710fe 0xc8c00280510af2))) (q (q (w 0xb40258029013e 0x12642c84005802e 0x7545d684cd0b86 0x105467a8a9f0092) (w 0xa4025802d078e 0x254a002c005002e 0x75415e80b501de 0x1f4c655869b116e)) (q (w 0x144e8890d03fe 0xb402583230052 0x10cc2f54005802e 0xb1c1cd852f1336) (w 0x2bbc47d88d30dba 0x38c32888b70846 0x66415e891f0906 0x20a400b81ff0fd6)))) (q (q (q (w 0x20944168833100a 0x209a014c005051e 0x5c41a80290162 0x132c15e4029800a) (w 0x134c0ff87eb03aa 0xe12016c825100a 0x1054171838b0d7a 0x2bbc05e875a8093)) (q (w 0x1334537847b075a 0x263402483bd0972 0x193c32889bf0c62 0x7fc15e87eb123e) (w 0xb4413805903aa 0x20cc40288210052 0x141478825105a 0xa60028925002e))) (q (q (w 0x1faa016c8210005 0xaf40da84210bae 0x101c17b8ce311fe 0xe2c01684770826) (w 0x152c5178c15021a 0x10dc410800f078e 0x1260148005002e 0x10dc60a802d12f1)) (q (w 0xa400280170092 0x120c47480a4800b 0x308a00bc3c701a6 0x5f4513402982d6) (w 0xb442fd8694805b 0x21dc3b188790b6e 0x12e10b830a8093 0x45c3738bef185d))))) (q (q (q (q (w 0x200a04fc8f10a1a 0x2963fa87f31796 0x18d4347804b0295 0xfea025c6830cfe) (w 0x92415e40b5998e 0x108436684cd06ae 0x2b940338085098e 0x239c007854b078e)) (q (w 0x104423887f0ff6 0x1fc2a54085821a 0x15d44e8891507d2 0x1fe0868117010a) (w 0x2c644f284e900b9 0x19c15e8c150a52 0x1a4c31a814f12a6 0x15542ae81db0616))) (q (q (w 0x1761e38a8304ce 0x75415e80e3002d 0x91402e81dd121a 0x21602087d313a2) (w 0x15d4077c16b0ed1 0x1f4c2ed890d02d2 0x5ac3b540fd8082 0x176c486816901fa)) (q (w 0x1a9a07ec0410fa6 0x1a3c28d83d1175e 0x12040fa84451136 0x12b4213864f08fa) (w 0x3f415e80e312a6 0x1043e9820b04ce 0x1fc46d8085122a 0x9fc29788f481fb)))) (q (q (q (w 0x134c1cd807911a6 0x1ac32884d1099e 0x254c2658aef11f6 0x75415e84a501c6) (w 0x245407e81dd121a 0x1fc46d87d3010a 0xd2035c8b50082 0xe64189f70006)) (q (w 0x19aa03fc16b17dd 0x16a03cc41700f2 0x2d6453583c701d2 0x38c15e807f010b) (w 0x12a203fc10d0082 0x2b9413c84c708b2 0x29ac074c085078e 0x1ac127804116b2))) (q (q (w 0xd3207eca83021a 0x18dc2b641058692 0x27c28680670dce 0x27b4242867907fa) (w 0x13fc2ed89bb057a 0x5ac3b181050092 0x99c122824f0082 0x3f408b8a8300fe)) (q (w 0x5c045404980d6 0x1d8c248801e80ff 0x21b443b841902d6 0xaf403f88e70f5e) (w 0x1242a181dd03aa 0x21200fc10d022e 0x1264dd8a830282 0x1b3c0b5835f17dd)))))) (q (q (q (q (q (w 0xd92045c0d50082 0x142c2ed808b0ac6 0x26ec024866b07fa 0x1a443188b910586) (w 0x8a40ed81a30616 0xaf40a78067044e 0x88c071863512b2 0x93c0208267032a)) (q (w 0xf82024c01f00d6 0x4a4374408b8aa2 0xd7403f80171472 0xaf40ee824f078e) (w 0x22c171409f83aa 0xff41c585950b2e 0x30a452089910117 0x38c04f816b057a))) (q (q (w 0xaf44a988b70dba 0x7c02481dd03aa 0x27e020806b049e 0xc741f081db06f1) (w 0x38c04f834d17da 0x7c02481d5057a 0x7e035824f0082 0x2aca024c10d0109)) (q (w 0xaf4261809f878e 0x4340a48a830092 0x2d740b587570d8e 0x130c03f40498082) (w 0x1240ea81dd141e 0x1040868b5d02d6 0x12600f806b0292 0x1040428b190259)))) (q (q (q (w 0x2162328a4280ff 0x2a6054845311bd 0x2a4363816b0ead 0x200440184d318fa) (w 0x30b2042c041010a 0x158c1758bed18e6 0x1fcc042824f0082 0x2a0c00f806b00fe)) (q (w 0xd6c13c407f8082 0x5ac26140858082 0xde207ec1490082 0x13fc0ed89bb063a) (w 0x3f4052827916f6 0x2a0c03f82bd010a 0x7c122806b049e 0x23ea03fc0490082))) (q (q (w 0x267407e89910116 0x1fc0ee81d5141e 0x104127801f0092 0x15a4473401f80d6) (w 0x2a0c024c0510af2 0x3542bc80ee80ff 0x852042c01f00a2 0x12c32782b90d1e)) (q (w 0x99c03f8085029a 0x922025c01f00a2 0x19c2638421099a 0x1fe2a583c715ca) (w 0x2282042c04b03a9 0xc2045c01703ba 0x133426988a30692 0x21c40ee88a10996))))) (q (q (q (q (w 0x15e404282bd0116 0x144035804b0a86 0x7c0288aff003e 0x93c074401f8082) (w 0x2a0c5ac80411082 0x2a0c08684570092 0x1d92018c06b003e 0x93c0ca80d502d6)) (q (w 0x1ac00f80410fea 0x7c43f87f10062 0x2b9403380208063 0x1d9444282bd0a96) (w 0x21040b581dd03aa 0xc400f810d08ae 0x1d9405e8aee8043 0x18c4442816b0052))) (q (q (w 0x1043fa89530ca2 0x21fc0ee81d5057a 0x7e0188021003e 0x7c16f40219242) (w 0x5c016880c8053 0x75440d82bd1a02 0x1040a4802903ba 0x289a014c01f101e)) (q (w 0x7c02087e901aa 0x26ec27f881a805b 0x183c304831d0b6e 0x157c40e84b30063) (w 0xf1c2aa894b1472 0x4140104049849e 0x16542af80308097 0x2074269850b07fa)))) (q (q (q (w 0x1b74024880d0096 0x203c32788b71342 0x8412780291506 0x20542bc8051074a) (w 0x206a018c041003e 0x1a1415b82d10bb6 0x134c15e850b0dce 0x5ac40e87590662)) (q (w 0xff40d1880d020a 0x19c33582290a96 0xc40a68151021a 0x15e4028824f005a) (w 0x1043f488151012 0x84014801f101e 0x78c3b5401f82e6 0x153411240218aea))) (q (q (w 0xb627b87628053 0x14942e4856309e5 0x12600f88e28063 0x402025c48b01cd) (w 0x2a0c13c8569010e 0x2aa41f38a8480d7 0x2161e385690aaa 0x1692024c15d0091)) (q (w 0x414028408b871e 0x7c024878d0af2 0x133405f8b5e817b 0x73c16880a911c2) (w 0x1d443ca8793140a 0x1e14242809e8153 0x176c2b782bd0986 0xd040a0878b07fa)))))))) (q (q (q (q (q (q (w 0x1d4405484ff1376 0x93c05e804102d6 0x15e402882450092 0x314a04fc01f0f1a) (w 0xf1c0018ab30252 0x5f43c24003857a 0x5ac3a884c30006 0x1e342bc80510082)) (q (w 0x1e4c15e8483003e 0x27c0ea805903ba 0xba001c01f0092 0x15a45bd8b190266) (w 0x2e42017c00f00b6 0x22bc16885f30a62 0x1b9c34287711146 0xa024c6e111a6))) (q (q (w 0x144c43c400382ba 0x5743c340598ee2 0x3042f6409f803e 0x2a613385b71722) (w 0x1cc2001c003013d 0x4e1b9801306de 0x14204fc1730005 0x6dc02840bd83d6)) (q (w 0x2060408050817f 0x142044c20b0111 0x21c028407b80f6 0x30652c8050810f) (w 0x1cd2073ca5b00a1 0x2dd402840e98416 0x3f65f1805081df 0x142080cbfd00a1)))) (q (q (q (w 0xec028410594d2 0x4264dc80508077 0x142094cc5900a1 0x12c4028412d9472) (w 0x5265d580508267 0xbb20a5c92f00a1 0x82c2b441698416 0x5fe3d5805082fb)) (q (w 0x1420cac71f00a1 0x8fc028419986ba 0x6ae1058b86833f 0x1420dbc3e100a1) (w 0x101402840118022 0x6fe5f280508377 0x1420e1c91900a1 0x26dc02841cf9902))) (q (q (w 0x7ae20f805083c7 0x1c20f7ca3b00a1 0x147402840718416 0x7d6628805083e7) (w 0x1420fcc4c100a1 0x61402842078a7a 0x83661a8050830b 0x96a107c7dd00a1)) (q (w 0x1104028420b8416 0x85e3438050842b 0x14210eca1300a1 0x1d04028421f8ac2) (w 0x23e04780508443 0x1420e3c1c700a1 0x2bc0284223886a 0x7ee0fd8050815f))))) (q (q (q (q (w 0x142112caa700a1 0x11c40284227848e 0x2e605c80508453 0x142115c34f00a1) (w 0x4f402840a38146 0x2de05b8050827b 0x14211bc27700a1 0x1cc02841d383a6)) (q (w 0x6600c805080e7 0x14211cc24500a1 0x127c028423b86da 0x1e603c8050847b) (w 0x14202ec05d00a1 0x2d4028423f9916 0x14608e8050816b 0x6ea03ec07d18c1))) (q (q (w 0x10400f877915fe 0x27c0f040038006 0xe020801f0006 0x238a00fc95901a5) (w 0x63a04fc003000a 0x6b40d383210232 0x2e44182830b0512 0xa944bf868d0202)) (q (w 0xc43c2858d0d36 0x1df43c087890ee6 0x5a42ab81db04ce 0x1e343c9877b1506) (w 0xa9c00180050c8a 0xa9208cc09f0ac6 0x15e43c080a70202 0x27c08c80030efa)))) (q (q (q (w 0xc002878d0f26 0x76c2af84508233 0x4761e3855d0aaa 0x1e541918b5f1735) (w 0x99c5418a05023a 0x1df43bd87950646 0x1415386450232 0x34c012418f8006)) (q (w 0x2de4350895903aa 0x1df43bd86450f26 0x143c38003000a 0x7543c141e18006) (w 0x2d7c3be8323045e 0x143bd879503c2 0xa9c08c818f0006 0x63e01c82208233))) (q (q (w 0x920f0c0031249 0x7cc4bf89930042 0xd54086869b01f2 0x7ce16682a703d2) (w 0x5644f888c50a19 0xd6411687610072 0x34201cc69b0dba 0x24cc64b811b034e)) (q (w 0xc8401c897f00a2 0x9c681801b03e6 0x236c13382cd0aea 0x22f2013ccd3010e) (w 0x22742c3803982b2 0x236c48a80b9004e 0x464153892119a6 0x1ac0f08027859a)))))) (q (q (q (w 0x1ae48682a70232 0x1b5425c84cd12a9 0x424086830b0d26 0x20145f9882504ce) (w 0x3401885630006 0x143c134850881a3 0xa940ac8c5f191a 0x20342c686a112b2)) (q (w 0x422018c00d0062 0xc440741a7821a 0xef451981db01a2 0x5a413c80b91296) (w 0xa9c08c806b1506 0x14406681a68063 0x25fc0188267192e 0x21c166858d0d36))) (w 0x28cc0ed827901a2 0xa9c05c894b077a 0x4640358a8302d2 0x63)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4868318102952823195203302366568479),(1,1581242),(2,136352328269855),(5,98967590600839),(6,195),(7,1794187),(8,810742502202130478),(9,13087752351),(10,100614307520609),(11,8080218893171848110102),(12,123707340152878),(14,20106601917395090568547027024315932697),(15,1932164644786151511),(16,846844687477342010843352195127),(17,15237402448291596328967),(18,14362787926),(19,5030631860632360764242299909054519),(20,9003078576544293470322),(21,76473708761177073512685682),(22,767588716422459951173956198438),(23,9298176947076352917663),(24,76473708684594434471256119),(25,14564114486),(26,116561924391106),(27,131952066560024),(28,1117015863561338969),(29,7305734899341093560366),(31,6845890584),(32,1581239),(33,15101288582),(35,20771641865699894035115444214281109538),(36,7160314586827848676126927016648759),(37,63145469517485573458457559294058135641),(38,9335169526511611682931),(40,8376986777851701318903018849419290),(41,7933054826979316080782),(42,11806208971389616201745),(43,14698111115),(44,6937208072120736654353789046415415),(45,138553163702426),(46,326707463795733565787951848869427262251034),(48,132506252296334),(49,9150566945894354174049),(53,76473708756672923592187959),(56,936857584748552239),(57,1085458779393286190),(60,1085467577566765102),(61,87420772114478),(62,14362599563),(63,66195846654209221389115423),(64,87420772081710),(66,9298240001319695237279),(67,10671480878),(68,5829819724262903169071),(69,13652184952041921724466),(70,2398328957551734112270),(71,9335137983168720560174),(73,65288783350142316842197135),(74,8338914723997207109800),(75,138554573078747),(77,16174424203),(78,284754017687187867269845041178),(79,136355549495454),(80,284757040223120367769810034722),(81,118210050646062),(82,41875225666772935467006134626581471254),(83,139104395632754),(84,62481221061005004897964556338986418231),(85,1139547061341520071),(87,1116995523334570030),(88,1139547061341659250),(89,93696215596118192817561625),(90,909827191696637998),(91,1080970025991659566),(92,100066229575726),(93,950359589014364275),(94,11476754478),(95,100616522227758),(96,130303738888238),(97,1139534415481454786),(98,9150296712868308394014),(103,4888617853996325480650741540986939),(105,1585387473478623319),(107,34759015660898587941142554),(114,10552379831124628979743),(115,103915459821614),(116,1017924578943516719),(118,41210611658978166511178838177156390970),(119,13087531054),(120,2398328957001978265617),(123,100617126207534),(124,118208171556999),(126,1139547061341233198),(127,9298276029016866521177),(128,8892141388778313203742),(129,139102583791803),(130,95118897037358),(131,20106885871129542798877226544669319193),(132,87421510402094),(133,842266599142613106),(140,1117015865373737015),(142,68312389045144562277244978),(144,203417369329699),(148,6789226075724130082862),(150,111062486671406),(153,114362498146350),(155,8080511661237051899962),(158,130872344585080844925001750),(159,102816283836462),(164,8892294524909606977582),(165,1062963874826166318),(169,7933045819780329840787),(170,8301854571868054609943),(176,16175079619),(180,76473708761177622731186223),(186,139104395567159),(189,614090803299686577823835414575),(190,124259512303663),(191,1085468126920122414),(192,12885426223),(193,648574425796845615),(194,7342646401887424823342),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,109413219229742),(200,94905288935630121780789279),(201,873797843311214726),(202,138554572365870),(204,14362435630),(205,9335169523759611019379),(206,129757540212782),(207,68311208714753519209463854),(208,2271889873847502041422045460684834),(213,7084346955458032042031),(215,1468229559589068806),(216,2765620474041787619402231331612409162858242106),(217,1585320400987488281),(218,963870935370252352),(219,1049438780548005934),(220,117660295028871),(221,100066228879406),(223,139103388934190),(224,4868318102952823195203302567895071),(225,15167741998),(227,8892398124745010528302),(228,1950089428668399638),(229,102814673125422),(230,8855256894083166822423),(231,873801694353686574),(232,14315123814493904920648),(233,3772981326741597458334482080841774),(234,1761394),(235,132506721984657),(238,2039922),(239,1342104577746755594),(240,16107651136),(241,1139543210433404974),(242,5821678020403071053908916688052250),(243,390686196393306489824688778582806392684566),(244,36574249087246450819522586),(245,1085460428459401262),(247,102816149520430),(250,100615985487918),(252,986393882181238830),(253,1017933925799305262),(254,2066283055127776641038),(255,1499250),(256,36574249204354882658844697),(257,102816485367922),(258,132506319167534),(259,1085466478256726062),(261,626472622171486023921066467375),(262,134702725242926),(263,15838830638),(266,58639802027223300256448558),(267,102816552149038),(270,1135039062660833326),(271,1135013221519966254),(273,909820593888452654),(274,824250549150687278),(275,1085470326748717102),(276,9187564030580252352558),(277,716152614362857518),(282,36574175471422335386845231),(283,6490762300004344983617753751863326),(284,12953428014),(285,106115422879790),(286,56520492093217505175519263),(287,114362498031662),(294,120409543524379),(299,136905372278929),(302,819754100241612915),(306,139104664330354),(310,1139543210299244725),(312,75264524615084520771223746),(316,136353804632179),(317,12618090910408166268950),(318,247613398103517339262421909510),(320,94909015754472937713262642),(323,1121528813467541680),(325,8782565635006407006921443971874822),(327,8043645209524696244251),(330,309521584070576447408053084194),(335,986399381619105906),(336,8154433776309922652310),(350,14362820694),(366,1441254689458290734),(370,4868318102952823195198354429829142),(371,6936818044912748806259),(375,1121502422705283248),(377,6899902026121064046707),(381,14351814606019314769930),(382,851280397144834163),(390,120409946636442),(392,794823701362885652542287994922),(406,307039355139028688265558687778),(413,117660429123670),(414,6899902032168378056819),(417,37782510941183410327478328),(419,5111721883151140672952913604591638),(421,3209985700643714883598),(425,8782592878151301594139630334492694),(433,9298127374490807648380),(435,6510963002542203947807878729392159),(436,64987621918987124745617555),(437,132505580740743),(444,2213875024314985824278),(446,8080637785666051260531),(448,4464621025927757307959),(449,1121528812729376962),(452,1121520016837673154),(455,23757373539),(457,132504641192071),(459,117661704470728),(465,132503030603822),(469,23596129642475155042909435547246583830),(473,1139543211440177346),(474,120411087536322),(477,70125667467947570286100647),(479,132506990280849),(480,8276094731445308154166524626264086),(490,136904298930370),(493,777502511240898437642916806682),(497,1121515617918664857),(498,139102516641906),(501,14020088509750865256508),(504,1121528812326428718),(513,124258371461166),(518,869297544567799922),(519,15100985398),(532,93695994163116321102151711),(534,1139547611097301186),(535,139104395690160),(541,1666451723256750181),(542,12766061192959392145434),(545,1103484175300837491),(549,156547004439992124269309886307612993249306),(555,8265123232001669980187),(563,792357796619945127609552519280),(564,9335038905077705801922),(569,19647110851797799667941390),(571,132505379938498),(575,2810231492345568855069737275295586036127883290),(584,4464575984432851640345),(586,103366643630126),(587,1414215499172503594),(588,8744553896798023327803),(589,1117025213840326871),(592,3579082729848245289008),(596,9187564032779477336240),(601,986399378061893690),(606,1288077325875011598),(607,106394770294026689950908432),(609,963870386419859479),(623,9187577554574280925337),(629,6369300612286909530330409959120922),(630,123709622509771),(631,2398346971400487780369),(634,2535548817784198423378719775211526),(635,11437526309087280939033),(636,123709890822338),(640,1135030266232520905),(643,11585253399457786454071),(648,123709890805902),(652,1859799),(657,111610229211183),(659,986394980821057670),(677,120409543622798),(693,10200932376),(697,1135039062660710570),(705,4612194978517769224241),(706,62869381905153601038860314),(710,11807055750379109621815),(716,15053047625036465766440),(721,4464634536726975143992),(723,37783174906860530037088278),(724,37783396443450693088903193),(725,120409543622671),(727,37783174906860529969782809),(729,1751918947952836614),(733,14942272545964605792262),(735,15089702383366206349318),(736,819754099772031030),(737,132506722246832),(738,299613227610234533879222730786),(743,14315123814493300858897),(745,2535548817784198423395765091368994),(746,8264857502583775559738),(747,3210102802481504575514),(748,1346594981489491974),(762,12618117929806504124441),(766,12482723887),(782,87421510402183),(785,117661301325958),(787,14315123789751604543522),(791,15089887040847405711394),(792,3449143),(793,3481903),(794,3514655),(795,3547451),(796,37782916774058281973399612),(798,3481873),(802,9150449851754554531870),(805,16643981359),(822,3383599),(832,2066283061724846407694),(834,3547447),(837,3350841),(838,3383611),(839,3416379),(849,3547457),(851,3689727158897085054986),(854,3318087),(861,124528251687765581851271193),(862,12618117929805699014681),(864,1441218405574606903),(868,1121499673859096746),(870,80273610948710),(872,2842911),(874,3514715),(881,2040035),(884,1116972981198831736),(897,3383667),(898,3416435),(899,3449203),(929,9298140900131283918875),(937,810742502202212376),(938,13959880839),(954,123617277192009961460531234),(971,7158129427602614665262),(978,8043492053602328338479),(986,1008886590141939808),(988,72846488431799447537066040),(992,284752808613717738307371589657),(998,139103322177744),(999,1116998272919207993),(1001,16107618358),(1003,76170370127762595951108143),(1004,37782510941183410327478320),(1010,12765561280206010277919),(1011,1441187618577784849),(1029,8265105217604838694970),(1041,12987624843758776664144),(1069,3209985700644520189978),(1070,1080969475833340048),(1076,12952846432),(1115,3383583),(1120,34760011924705550136500246),(1126,103366643605651),(1127,1085495067035623600),(1129,3449209),(1131,72846488431799449416114232),(1133,16107962464),(1134,34760196396652087829258262),(1135,4464634536726975152184),(1137,16107421726),(1138,15385147571205372076092),(1139,981886980193509403),(1141,131951999377438),(1143,16912449583),(1148,4464634531777360625712),(1158,16644964472),(1159,3547423),(1162,16107913306),(1163,9150553421901131235448),(1165,1364638519540310030),(1166,58034269161203918065491990),(1167,10551947485560669921311),(1168,16107651130),(1170,16107700288),(1172,842268248410013742),(1177,11437526296992653131814),(1178,11807033199947460124720),(1183,4611978784842518511658),(1187,7084369463005371957271),(1188,16711598166),(1189,139104396001482),(1190,2398346971950243561486),(1192,1049453075944235176),(1193,1288077325875011610),(1196,3514721),(1197,2892097),(1204,3383643),(1207,2580767),(1208,85221144477754),(1209,1134987379708313724),(1213,124807120380038),(1215,3383607),(1218,2398324453952576495638),(1219,139104395853993),(1222,3449175),(1224,3247018808625449877526),(1225,3383639),(1228,7896026205551691227270),(1229,1585333595798208599),(1230,9150593984536427307062),(1231,34760196392146288641253398),(1232,3416445),(1233,9150593972441799458873),(1240,93469629595694),(1247,3416411),(1249,36573585072016539659739153),(1251,12765664863547799822362),(1254,118211459817607),(1255,37782510941179012280967216),(1256,1966275),(1257,981847947531182163),(1259,2398328957551734079502),(1260,13288718411),(1262,1117025214578163880),(1269,4612208495362153349176),(1273,7651246166),(1275,14698487950),(1281,1085495067169652879),(1282,9298275992726473170974),(1284,16710942806),(1285,8053899350),(1286,2398324453952576544793),(1290,13651153631026661179442),(1291,132506319282349),(1295,1116976274834137143),(1296,16174915754),(1302,15167873163),(1303,14698463374),(1305,139104396001450),(1306,1666466560019808306),(1311,139104597450972),(1315,34760233285634986286137366),(1316,3394610782210705539094),(1323,9298140884736309698590),(1329,1414224295265525810),(1331,16175087821),(1334,213860112490506),(1335,132506252443864),(1336,139104597278907),(1337,871582634144947686614732644408),(1342,15033172015),(1345,1859699),(1357,4612172457769041354800),(1359,132506252296390),(1365,14698545350),(1366,1139543210299244732),(1367,12618009843415447429145),(1371,2398324453952106733582),(1380,16712040618),(1381,134702725243050),(1383,12765709902292852490266),(1384,2398324455051618361358),(1388,139103321940141),(1389,16980394189),(1391,2066283061724846440470),(1393,132504104607790),(1394,14698561690),(1396,1008889886260535383),(1398,16980476059),(1401,12550758446),(1402,3210102802481504575502),(1404,64684246675850311099629582),(1405,4612208495364301086808),(1406,13960298631),(1407,12214255663),(1410,87421510402187),(1414,3514711),(1415,3579082731499056414794),(1416,65289890366482862352572564),(1417,4611978784841981575194),(1424,1139540460647653546),(1427,102816485294234),(1428,1085497815613186190),(1430,4464580488581832212536),(1433,106115422896282),(1439,120960977551387),(1441,103367400738063147178860569),(1443,1585335794821455960),(1445,8855446079355061403737),(1448,8264825944946160115767),(1449,132506990485703),(1450,1121523865061097589),(1455,9298167939323516395550),(1461,1008909131271159904),(1464,963853891262005337),(1465,1860102650487038022),(1467,1085490669525139472),(1468,1441220604597854264),(1469,15168397482),(1470,1441220604597854256),(1474,16980345005),(1481,113643491624268673533354039),(1482,851283145185804318),(1485,4612208486566060326968),(1492,1008906378531954727),(1498,16443465941),(1499,16912449649),(1500,119311374540934),(1501,136905372827849),(1503,74960116241692341310070841),(1504,3209985700644520189966),(1505,123709555343515),(1507,106112603701272),(1509,309519770017737215012013072406),(1510,837768498281513018),(1514,864790096045736000),(1516,986399381686542483),(1539,1139547610761617589),(1540,12765664862997775466522),(1542,139104597450940),(1546,14698545294),(1547,34760011924705551143452694),(1550,9150548930945954291766),(1552,1008923974476701785),(1553,1117015863091470423),(1556,1117015867252736089),(1564,1859763),(1568,1085491769037611185),(1569,819742000445841431),(1571,10603585566),(1574,139102986379445),(1575,132504641331335),(1583,132503030800430),(1586,846818694760842776950768074774),(1589,1085491769037635761),(1595,124806650757288),(1596,1139516821147656362),(1604,309519770017737200168606097422),(1607,132504641216647),(1608,931007081019835655304376189044),(1610,120410886242504),(1611,11437499272096421175318),(1615,4464634536726974890009),(1619,9150666030035837517881),(1621,11806479223652350386231),(1622,5608057922228349820951),(1623,98967590600806),(1624,1116992771199459367),(1626,132506721845393),(1628,11437373169657520111647),(1632,93469830922286),(1634,1288055334031802385),(1637,9298275989428407902297),(1641,1966127),(1645,7896044216647773003834),(1649,14765744275),(1652,14698545287),(1654,14430060714),(1655,7158178974346951868550),(1657,7651336278),(1661,9150666047630171045977),(1666,7870515857365382719099762832277538),(1670,124528251687765581784162329),(1671,8043645190834743615543),(1672,102815679758382),(1673,9150296712869919252510),(1676,97318255845422),(1678,9597673518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc448b8aed0211 0x5a413c80b90ac6 0xa9c08c806b1506 0x1ae0ea80248063) (w 0x2dca068c2a70702 0x28bc36e84690716 0x120c1e380d313ee 0x264c0ac802082d3)) (q (w 0x2e4c38e87130d0a 0x14bc08380368043 0x33ec0b488730042 0x34444e81d5004a) (w 0xb34009803111b6 0x46404382a703c2 0x4ca009c90d19a6 0x13f451f40218156))) (q (q (w 0x34010847704ca 0x8601881190026 0x84068c0030301 0x945398a7c82d3) (w 0x158c01882a703aa 0x1a844ac82cd0042 0x192c00981690b1a 0x2ac1fc40138042)) (q (w 0x9a010c41700ee 0x4c0f08a83010a 0x7c48a40278232 0x119c45483430d42) (w 0x78416683810906 0x9c0ea80251242 0x236c15380130006 0x1f3c64f401f921a)))) (q (q (q (w 0xa9c2db81590eb6 0x5643ad402789a6 0xc2f9853109ee 0xc40ac87ce8063) (w 0x1b9c370868511a6 0x75401284831336 0x7e441284d3004e 0x20b408c82a70af2)) (q (w 0xc0098835104e 0x17cc1ff85c4804f 0x332c3a785b90a1a 0x1c4c0ac815b1922) (w 0x144190831f0dba 0xd8c084810d03d2 0x1f1c04382cd054e 0x266a018c81d04ce))) (q (q (w 0x12406c81b30756 0x9407f81590ee2 0x21c16682a70062 0x152a018c8a3103a) (w 0x12604380ef024a 0x12443c8491020d 0x9407f81590ee2 0x4c451803103aa)) (q (w 0x46405c8027059a 0x31040c74031854e 0x152c60a8a2f026e 0xc54181b1101a) (w 0x41a028c08701de 0x1d6440685a90a5e 0x9440581590092 0x7c40a805103aa))))) (q (q (q (q (w 0xa9c08c8027059a 0xfac438401f8062 0x99c2db80a9023a 0x14c401640499506) (w 0x34c1a1887102b2 0x75401284831726 0x268446989590092 0x1a7c350897f0e06)) (q (w 0x32ac191869b0d3a 0x4641538031003e 0x21c200fc027059a 0x27cc24180d30686) (w 0x234c4ac85790092 0x1a844bf87031342 0xc8c34d869d0d3e 0x7c47785fd1956))) (q (q (w 0x7e01382cd0026 0x152c05a81db092d 0x14c4596402d878e 0x1d94610803189ee) (w 0x2a40ea802502b2 0x1a7c4bf870311a6 0x221c65583230d36 0xb3400f880f10fe)) (q (w 0x4c08c82a7004e 0x75408684ea803f 0xd5434d868d0212 0x245c41988af0646) (w 0x56450f40278172 0x206c01280270093 0x20cc15381190026 0x308a013c003003e)))) (q (q (q (w 0xb443b8b4702b2 0x1a843468959010e 0x214c44283550d36 0x9c02488af0646) (w 0x4c40d8119054e 0x15e4001801f1066 0x2c2009c01f1142 0x1e344758563009a)) (q (w 0x1d446898030803f 0x2a40ea802502da 0x1a7c4bf870311a6 0x1e541918cab0d36) (w 0x1e343bd8013003e 0xc00286450efa 0x57c009401f854e 0x1e4a00fc01f0027))) (q (q (w 0x7c00180050026 0x4342d5828e8027 0x7e0018953097a 0x2f0408685ab11cd) (w 0x13c459f402790b6 0x6fc00683c700ba 0x79c0a6402d9506 0xb4473887113a6)) (q (w 0x4c2ed802501c6 0x41724031854e 0x38c0188575005a 0x4c2ed80251242) (w 0xb600981dd054e 0x238a018c1dd0025 0x564016c1e1005a 0x2c344e98aae8093)))))) (q (q (q (q (q (w 0x325c1c58683145e 0x2ba416580d90f82 0x7742ba80490ed2 0xa9c00985db004a) (w 0xc492892111b6 0x2452024c02d010e 0xe2c29a8a2f148e 0x2d2c0e682cb0f82)) (q (w 0x12444e81590ed6 0x24844928267010e 0x176c01281dd0006 0xb61538013005a) (w 0x7e001801f0ef9 0x126290851b0b41 0x792016ccd30059 0x238c48a891f022e))) (q (q (w 0x248401684fb0186 0x176c0af82a7004a 0x774006802d0026 0x9c505402d8026) (w 0x274413380130bce 0x76c5bd402791c6 0x22a4191893f0382 0x2a0c01680270aea)) (q (w 0xc492892104ce 0x160c06b402791c6 0x15d448a88e709a6 0x2edc00189250646) (w 0x238c01380970002 0xb400188db124a 0x273a013c9211506 0x134c2c18a9b0b02)))) (q (q (q (w 0x1362ba88a30646 0x33434685070211 0xc8c5bc85a70d36 0x144165803680a3) (w 0x21448a804d1152 0x248401388db124a 0x334c541802d0006 0x15d40c888a2804f)) (q (w 0x2b7c32780010d1e 0x45c133802d029a 0x38c4a44001922a 0x25c4718001006f) (w 0x4c541802d054e 0x9a000c92103c2 0x6018800102be 0x9e4a9810d00fd))) (q (q (w 0x4f2016cadb0859 0xb2018c2cb01aa 0x176c009402d801a 0xf0c0a58594809b) (w 0x12ca02ec5650816 0xff42c7850b025a 0x254468c88ce80ef 0xfc45558c15192a)) (q (w 0x155445b86dd00ee 0x20241e3802716f6 0xa9c01280130002 0x19c1c589d880ef) (w 0x25a40a8846f096a 0x1b9c36e890f1326 0x16cc2e7873a810b 0x305c588838d047e))))) (q (q (q (q (w 0xd40648397077a 0x205440488110f3e 0xa8c0a3409787fa 0x8a428084df00ca) (w 0xbc404b80c70a8a 0x142c1fe83f1179a 0x43408a8111010a 0x11ec66d847d1492)) (q (w 0x20341a384d3084e 0x2074407820500ee 0x402e8a83005a 0x20542bc81990026) (w 0x134153802501c6 0x1a3c1ed40658ef6 0x9c03f864f021a 0x9e41a8795110e))) (q (q (w 0x1a6c1618b79003d 0x1a4c34686010c6a 0x2ed464a82810b16 0xed4153802506fe) (w 0x1554006801300ba 0x12a200fc001078e 0x9c00f803503f6 0xb40018b7b03b6)) (q (w 0x17403282671506 0xa9c02680250026 0x112a00fc001001a 0x228c43c8743084e) (w 0x2092013c2670f2a 0xfe203bc8271796 0xff456485951a32 0x216307850b0abe)))) (q (q (q (w 0x1a440d686310851 0x99c1bc83050b7e 0x71c5aa409781c6 0x76c0fb85570c16) (w 0x2141e0862f012e 0x1b2c373872d1622 0x1d8c1a980c907c6 0x1ebc436886b10e2)) (q (w 0xdfc006805d1506 0xb2416185af0646 0x9407185a7058a 0x25bc0c84085854e) (w 0x38c03b8085123e 0x216153802504ce 0x155c1de855f0c71 0x120435340978aba))) (q (q (w 0x12d45a3850b079e 0x1a4c08d86d512b2 0x25c0ed8305013a 0x295c3c28323084e) (w 0x2143c4877d0f0e 0x99c541802d088e 0x1da042c2a7004a 0x13d203bc77d01c6)) (q (w 0x115c01187af10da 0x2d7c0898117021e 0x2df454d80d70d36 0x8b42af80770646) (w 0xd425483991776 0x3400f8027010a 0x99c541802d0006 0x4c000805d00ca))))))) (q (q (q (q (q (q (w 0x7e153804d004a 0x11ec1f184c311b9 0x1f5c4164023804a 0x19400f857902fa) (w 0x4541802d0006 0x163c096401f8026 0x30540a4804d8aaa 0xbe04383c7005e)) (q (w 0x1d6466d80d9068d 0x56440782a7004a 0x2a0c016801f005e 0x19600985db0002) (w 0x1b2c16580d90391 0x221c0ac80590ee2 0x1661338003106a 0x209402881591a1d))) (q (q (w 0x9403280590006 0x7c01782a70bb6 0x4c0008a83005a 0x251c24288dc80ef) (w 0x29b2042c1590eb6 0x1240908d05079e 0x1a6c39184b50a16 0x46c36a89590e0e)) (q (w 0x27434986910d1a 0xc8c04b81db060a 0x12621384d3010a 0x209c028815916a1) (w 0x99c02c80770092 0xc2ed802500ca 0xb400f802f054e 0x12600080131506)))) (q (q (q (w 0x157c31b8a631591 0xef425a86390dae 0x282c03e89d301d2 0x21c454185e70bb6) (w 0x2054001882d0646 0x228c438826709a6 0x15e40be881510fe 0x2a0c016801f0092)) (q (w 0x4c0ee80130002 0x1261d18078803f 0xfc41388095050d 0x11ba028c41502c2) (w 0x261401885390d96 0xa1c2a2822d0776 0x109c0b684f90eb2 0x20143bd880d01c6))) (q (q (w 0x941f88003102a 0x2302018c2a70bb6 0x1663be882501c6 0x13e45dd8499050d) (w 0x940188059004e 0x105421682a70bb6 0x1741c48a6f099a 0x7c541805102c2)) (q (w 0x57c00180130002 0x9e00981dd003e 0x23bc2bc87a51059 0x401680030bfa) (w 0x9c541817d0026 0x4c0ee801f02be 0x17c05e82228003 0x16344ad8a728027))))) (q (q (q (q (w 0x9e1e3837c803f 0x5941054031824a 0x145024051882a 0x1dd42cc40598006) (w 0x4a462681d280bf 0x18641158443017e 0x21c0a08143023e 0x70c0df80658212)) (q (w 0x40dd81f51506 0x43e94077813e 0x41442e81d280f3 0x47c11580bf01ee) (w 0x424043800302b6 0x238c0ca807903ea 0x1de001800500ee 0x404f81ff0375))) (q (q (w 0x1de03c85dd00ee 0xc3bc85db0009 0x13431140798002 0x13654183c7182a) (w 0x16cc4b487231a09 0x38403487e506ce 0x322421384d301ba 0xaf402687f3014a)) (q (w 0x1ce43fb879b00f2 0x10b440183230092 0x1dc3bc800500ba 0xc3f587e90fde) (w 0x1802024c0010fea 0x2ed41618c950b16 0xc442548b7906fe 0x15540ed8d190abe)))) (q (q (q (w 0x1fcc2ed83c716f6 0xc8c02480671912 0x1402e842d1006 0x1fa43f780770ef2) (w 0x2a0c3fa80030fd6 0x140ee80010066 0x103c00080030ef2 0x12600081bb0002)) (q (w 0x34741c9878104d9 0x1e4c00a80f70202 0x2c4c1268784809b 0x76c0268795052a) (w 0x34744d88483045a 0x5411282bd01ee 0x1e4c02480770bc6 0x1dcc3c0877b0efa))) (q (q (w 0x23a026c003000a 0x5b4062405d882a 0xc8c06784cd1736 0x105402e879500b2) (w 0x1df43bd804d0f0e 0x1dc00180050f26 0x1774024404d8092 0x83c032404d809a)) (q (w 0x13402481f50ac6 0x1da02cc07701fa 0x3b440e402f805e 0x17640d880f101a) (w 0x424009811f0455 0x196024804d03ea 0x21e462084270b09 0x30a40228b130076)))))) (q (q (q (q (q (w 0x26c4116815903b6 0x313c03981eb036a 0x19400480bf01ee 0x21c03b82bd00ba) (w 0x2a0c02c802f021a 0x1340fa81090026 0x4e02485e30092 0x4cc2f18bb91785)) (q (w 0x42400984150032 0x134024807703ea 0x1240ff80490bba 0x4a017ccd30027) (w 0x160018005188e 0x43fd85790025 0xee06880128003 0x58c5cd82db0ed1))) (q (q (w 0xc8c2db80cf099a 0x10540ff80511146 0x2054450801510fe 0xbc00980030af2) (w 0xe01d80050002 0x1da201dc5fd0025 0x105c3a389c302b2 0x1c2f181b507fa)) (q (w 0x15e443f88a10012 0xc000815f0026 0x1f62022c02f000a 0x21c4451815b0306) (w 0x1141fc8ce90156 0x15e4450887f0906 0xaf404180130076 0x2400385e3036a)))) (q (q (q (w 0x14001800102be 0x17740004003805e 0xe0c21640018006 0x1600a87b48007) (w 0x40a003c3010001 0x62a009c00103aa 0x2d414f84031a3a 0x45798217078e)) (q (w 0x329c11e8862805f 0xd443fe81d50f1e 0x7fc017403b8002 0x41e384031506) (w 0x1161398000805f 0x2024c2030001 0xce4000404d865e 0x16619b800080a3))) (q (q (w 0x202ec1ed0001 0x4ec000406595e6 0x1ce097800080d3 0x203bc1390001) (w 0x4ac0004079826a 0x23e0918000810b 0x204ac1310001 0x49c000409d8666)) (q (w 0x2961898000813f 0x2054c3170001 0xc5400040ab8632 0x2f619f80008163) (w 0x77a05fc31b0001 0xcd400040c3800e 0x31e1878000818b 0x2064c00712e1))))) (q (q (q (q (w 0xa7c00040cf9596 0x34e085800081a3 0x206bc0070ba9 0x301c00040dd9252) (w 0x3a6466800081c3 0xcb2076cbd90001 0x2dac00040ef800e 0x3f65ca800081ef)) (q (w 0x207fc19f0001 0xb9c000410392f6 0x42624a8000820b 0x2085c13f0001) (w 0x2ccc000410f9642 0x45e0ce80008227 0x208cc1cf0001 0x3444000411b83c6))) (q (q (w 0x47e1798000823b 0x2091c6c90001 0xcf4000412583de 0x4a650b8000824f) (w 0x2095cc790001 0xb74000412d95b2 0x4c60c28000825f 0x209aca710001)) (q (w 0x8340004137881a 0x4ee10a80008273 0x209ec2170001 0x87c000413f843a) (w 0x5260dc8000828f 0x20a5cb270001 0x89c00040af815e 0x28e051800082b7)))) (q (q (q (w 0x20b0ccef0001 0x1c14541638396 0x2de05b800082d3 0x72072c0e50001) (w 0x8ec0004007800e 0x611e8000803b 0x374008ccc10021 0x2d61de80b481bb)) (q (w 0x2320bec5e30291 0x2f542e08067059a 0x2b8c11680110202 0x14374410198be) (w 0x60e05e8108800b 0x4fa0c2ca83027e 0x347406e418b9506 0x34c0a580bf0312))) (q (q (w 0x34e09e8065017f 0x4ac08240dd830a 0x4e409a40c5818a 0x12e403384cd0022) (w 0x1a6c45b8969029e 0x245449282cd025e 0xef406288e30fa6 0x43409f81bf0aba)) (q (w 0x3740328a83015e 0x34740814105805e 0x4c11c80110ae6 0x46794013826e) (w 0x1f4c49282cd0076 0x41400980af11c6 0x3022009c0dd00ca 0x1f4c48a80e50da2)))))))) (q (q (q (q (q (q (q (w 0x60c08688e3004a 0x2a0c032855d077a 0xbc00981dd0bb6 0x4c0ee803b8316) (w 0x434033816281bb 0x261a081c14d02a2 0x43c63b801107de 0x19451985630236)) (q (w 0x2b8c50181468023 0x17b426d8046820b 0xca44d088d30c12 0x27ac34e869f0656) (w 0x20942db82cd025e 0x1fcc3d7887110f2 0x11e41f98162808f 0x12d425c8421021a))) (q (q (w 0x2ec0a9411b877a 0x42c0a5812707e6 0x2ca205dc06502c6 0x25cc3cb8067072a) (w 0x2ec086809f029e 0x22dc08180d50ee2 0x4bc000869b004a 0x1945108835059a)) (q (w 0x40c066811a8177 0x1c8c012890f12d2 0x182423d84830e5a 0x40e2db84d315f6) (w 0x11c08180bb1005 0x15742af81c7020a 0x4409e8a830aae 0x11e03280af02b6)))) (q (q (q (w 0x1aa00ecae30039 0x2094166806b8002 0x20d205dc7f3003a 0x22dc36e8b4708fe) (w 0x754012848301ca 0x4340ad8011003a 0x11c05d813d017e 0xbc06e8065015e)) (q (w 0x2b3c03380b48207 0x1b744878969029e 0x754012899b0dce 0x2ec081880309a6) (w 0x4f402380bf021a 0xbc06e815b0022 0x8da023c065015e 0x1cb4322877d0d46))) (q (q (w 0x157c0e38609020a 0x2a0c2ab8a050aba 0x1e543bc8065015e 0x46205ac15b0022) (w 0x9205dcae3013a 0x2b3c4cd83bd19da 0x1a6c350896912b2 0x2ec322877d046e)) (q (w 0x1e5405a80bf021a 0x11c3bc878514ae 0x4409e8065015e 0x11e01780dd02b6) (w 0x33c305831d0245 0x343c1f186010b6a 0x21e441280010586 0x26840328ac90abe))))) (q (q (q (q (w 0x16ca000c0e50c9e 0x134c0e888a3071a 0x12d408881150902 0x302413d812108de) (w 0x263421d8001084e 0x193c32889bf0e0a 0xef42ed80e301ca 0x603286e30aba)) (q (w 0x1d5c05ac13909bd 0x2c3c18e84850246 0x200c21384d3012e 0x940ee87f30066) (w 0x1b8c2ae83bd0bb6 0x2d43a8403380ca 0x2c3c18e84850246 0x1e542138023012e))) (q (q (w 0xcc000878514ae 0x940e383bd020a 0x1b8c2ed8ac90aba 0x194510804703ba) (w 0xbc06e815b0022 0x135c26a85c48003 0x268446986090bda 0x1a7434f832b0652)) (q (w 0x268c413812f13d6 0x15742af81c7020a 0x21fc54185570b6e 0x56c00888870f66) (w 0x8e03280af10d6 0x744d1806b104d 0x9f200ec7f50046 0x135c26a839d071a)))) (q (q (q (w 0x31942378111022a 0x26fc4c68c09096a 0x394213864f0ca2 0x157401283bd01c6) (w 0x740ee86e30bb6 0x21ec3d9886b110e 0x43fa878710fe 0x3740ad801100ca)) (q (w 0x25441fa4001805e 0x5f400a80ae8023 0x3dc07f401d80ca 0x2a0c000817d0386) (w 0x40ff8001003a 0x21404f81928047 0x42ee8022805f 0x405182788003))) (q (q (w 0x4ec04081628047 0x4011808f0172 0x7406b81628047 0x58200ec08702fa) (w 0x58c085808100f6 0x8c00e80008067 0x40438162803b 0x163c05b825e8047)) (q (w 0x19454185570182 0x2640ee8125023a 0x21c09881250266 0x40118079003a) (w 0x145427682788003 0x6dc2e1401d8c26 0x7409f82070047 0x157408b814b07de)))))) (q (q (q (q (q (w 0x1940b1810b0212 0xa5c1b0401d9506 0x2023c2fd04ba 0x97a00ec0d3003a) (w 0x1ae660812502e2 0x13b403583ef0f99 0x4fc062812d04f2 0x126a035ca830aba)) (q (w 0x403582790286 0x292035c065003a 0x8c080804900b2 0x194057801302b6) (w 0x1ac00e810d0002 0x8c0a582068027 0xf545e180650216 0xec0008013082a))) (q (q (w 0x292009c01303ba 0x2e14073813f1872 0x4cc288841504be 0x194098811d024a) (w 0x4f40b28167010e 0x292009c0130002 0x1d4a00ec065017a 0x32407e833b0402)) (q (w 0x178c0b6810d00b2 0x82400e813f02fe 0x2bc0b080ff014a 0x2a0c2ee81170386) (w 0x4c000801903fe 0x15c366401d80ca 0x64115402380d2 0x4a00cc09500f2)))) (q (q (q (w 0x400c801d0066 0xd2a000c01d0026 0x43c63b4013859a 0x200cca330ac6) (w 0x604000401d99a6 0x98c16282b28067 0x158c05e819a8077 0x74541802d003a)) (q (w 0x1b40b78746805b 0x98408940498002 0x15e0b58cad0d02 0x5e432788e510fd) (w 0xd840a88769063a 0x15c16182ad05a2 0x95445185b710e2 0x1da406a81fc80af))) (q (q (w 0x2741b0405982d6 0x95402b80590586 0x16c4508caf0092 0x2a0c09480010af2) (w 0x9e4016800115fe 0x1260008c47003a 0x21c202bc3a700bd 0xe3c57286ed0b76)) (q (w 0x1c0c50a85a10842 0x275c046869b055e 0x1edc0d4821106b2 0x16616685b70af2) (w 0x1b042f680570bdd 0x15e166869b0e26 0x134c313832b1735 0x45406a803f05f6))))) (q (q (q (q (w 0x21c40a781510076 0x164009802500b6 0x15c4bf88b7059a 0x1edc44488a30b6e) (w 0xee2be80010af2 0x14e02983690d99 0x3343b4809b06d6 0x28343a38261004a)) (q (w 0x1b44998cb9056e 0xec03382190426 0xb340de805712fe 0x228c4168caf0b6e) (w 0x299c3db88891142 0xb42be80010af2 0x12400e8a830252 0x457f8001188e))) (q (q (w 0x17e2bc80008093 0xff420a8417097d 0x1b412b874680cb 0xff401e809080d3) (w 0xf612a859703b2 0xf8c1c78a350c01 0x2b443ba87690dde 0xb0c01e882d123a)) (q (w 0x6f444487b7056a 0x193c38287470a8e 0x194c31e86510c62 0x1ae000806902a2) (w 0x275c41682f50079 0x194c31e806b0552 0x68c108803702a2 0x1a412b87470a8e)))) (q (q (q (w 0x76c055403d8002 0x2474119831d0436 0xae41308113105a 0x194432986310c66) (w 0x1d1c01e803702a2 0x228c657806904ae 0x4a4016800100be 0x2a0c00e804914ce)) (q (w 0x457f8001188e 0x1e1688006805b 0x5cc0b5887f0ed2 0x228413c805b10e2) (w 0x2d0a01bc8890f6e 0x1ab434582e1035e 0x9ec04586ed0dde 0x694013887113a6))) (q (q (w 0x1c14318898d0572 0x12f4071864f0ca2 0x179c2ed8a0b15f2 0x1e343a3806d006e) (w 0x303412c801b0af2 0x11414e80470312 0x2a4058805d04c2 0xa240008351009a)) (q (w 0x6ba00dc01d005a 0x1dd413d8af50d6e 0x247443889d3131a 0x12f4071830d0ca2) (w 0x32c2ed8a0b1622 0x65c0d584a906fe 0x20b43c688890f6e 0x299c1f182f10bce))))))) (q (q (q (q (q (q (w 0xfe2013ca830002 0x176c64780751622 0xbc4022829b0312 0xf8c01380b1082e) (w 0x69410c8ab70ed2 0x228c416878d0352 0x174541800114ce 0xde48d821a804f)) (q (w 0xe2c1de84d3182d 0x5dc1fc83f710fe 0x152c3a38871082e 0x38c01b806700da) (w 0x450687691412 0x9c0a540379146 0x2824071894c804f 0xdc10c8027063a))) (q (q (w 0x20b43c6802d0002 0x42013c01b003a 0x15440a54011832e 0x105c65a83bf0022) (w 0x41198747045a 0x20b400e802d004e 0x76c0a540118036 0x382008c02d0022)) (q (w 0x7401680110ac6 0x19b402c821a8023 0x9e16683590d36 0x9404d89cd00a5) (w 0x1943b48261019a 0x24cc15b8cb90e8e 0x864036854b141a 0x25fc000878d00ce)))) (q (q (q (w 0xd6435089590d36 0x17640614037859a 0x63406d80df009e 0xec0a8808d004e) (w 0x1a6c53388b7006e 0x74541800106b2 0x2284166878d0f6e 0x228c00d882d0022)) (q (w 0x8c4109803a804f 0x1e3400e8001004e 0x44450801b105a 0x16d420e88d6804f) (w 0x10bc6068aad0356 0x9c0288a330ac6 0x20b400888a1059a 0xb40cb8a830002))) (q (q (w 0x42bc801b003a 0x6e02682ee8023 0x46000801115fd 0x8c1e38c6b19d1) (w 0x271c26988688047 0x6c4df802310e2 0x11944a982790c9e 0x2d1a00dc10d1506)) (q (w 0x193c4d084d30096 0x15f443488b70dba 0x8e43888a31112 0x331406a8bc70e8d) (w 0x1cc0008023029a 0x6c50585b70047 0x44086878d1146 0x457f80010af2))))) (q (q (q (q (w 0xbd40a083608037 0x434011402784aa 0x16dc3c680271142 0x32bc45180271142) (w 0x6c09480110ff6 0x334c00085791506 0x174c4e3401b8002 0xfc4388b470902)) (q (w 0x1543f384ef00e6 0x22243db810d0002 0x193c4df882d1146 0x8e45b86dd0d36) (w 0xb2c55b8211056d 0x26640568092804f 0x21c2016c0750d9a 0xb460a83f7087a))) (q (q (w 0x9c3b483e305e2 0x310c0118747082e 0x299c4168a2d004a 0x18c432789bf1506) (w 0x44086814f0ca2 0x15a013c01b0002 0x22842db8013034a 0x15f40008025004e)) (q (w 0x20b445188890f6e 0x4340a788b70036 0x7141ac40138022 0x16dc16685ed00ae) (w 0x1a6c00985db1142 0x53c32888b711a6 0x228c44487b70afa 0x44086801b105a)))) (q (q (q (w 0x9e4e985d68027 0x9c012836b005d 0x105c60a83f90716 0x4c033806d0e8e) (w 0x4e008810d0002 0x1d1a013c5b700ad 0x176c12b80250046 0x53c45b80271142)) (q (w 0x228c44487b70afa 0x8e0de810d105a 0x53456780d5007d 0x22dc4b48871077a) (w 0x105c0138c1507ee 0x1b403487471142 0x32bc0de802300ce 0x2224451882d0026))) (q (q (w 0x4a42be801b0f6e 0x4408680011506 0x462380010af2 0x4669800115fe) (w 0x3a43aa85228027 0x11dc13c8b530542 0x118421683b3006a 0x31c30d861707be)) (q (w 0x451985631296 0x440008cd31506 0x4e2ee80118026 0x17d200dc5e30021) (w 0x274c01f8d0d1326 0x5443f84150086 0x104450882d10c2 0x7400085790026)))))) (q (q (q (q (q (w 0x46008801b0292 0x44009cc470001 0x47c0c381268023 0x51407640158022) (w 0x82a00dc3c719c6 0x840ab894b07de 0x12011c0f50a32 0x177407d80f300fa)) (q (w 0xe446f40278022 0x228c16685b709a6 0x1fec416887f1142 0x176c00d802310e2) (w 0x15e400e8011002a 0xc13c40238002 0x2840ac8ae88007 0x21fc00188a309a6))) (q (q (w 0x5400d88710f6e 0x42bc801d0022 0x21fa001c023004a 0x2c14002801b00c6) (w 0x15e400880270bba 0x1da2001c0030002 0xc4438887f133e 0x3ac3aa802507fa)) (q (w 0x187407c8149019a 0x15e400880030012 0x574008808f0002 0xe008815f0022) (w 0xc0ee400583aa 0x27740b281aa8013 0x158c01581750032 0x1e4a008c0030002)))) (q (q (q (w 0x158c3bc8787003e 0x84c10c8984802b 0x30a44c8401988e6 0x28bc030810d0716) (w 0xc0ff80250a96 0x35400c401b878e 0x42bc87fb0ed2 0x7fc00480330f9e)) (q (w 0x261200cc0130006 0x8e658874d0466 0x25fc4ac80b31045 0x1ee434d86a107fa) (w 0x158c06c80230b1a 0x7c3b24023804a 0x9461480230ede 0x75401080110ac6))) (q (q (w 0x243e780190002 0x334c019800303fe 0x270c3fa40118002 0x1ce43dc83fd082a) (w 0x8d43fe80210ac6 0x1fec40081d5183a 0x6400080110eae 0xc0ff80090f9e)) (q (w 0x20c29340118066 0x1dc1e3854b01a2 0x192c000401f8006 0x1a8c0d089348043) (w 0x168c373839f0b7a 0x134c2d48b47020e 0x43db88a310e2 0xa2011c4890006))))) (q (q (q (q (w 0x108447c8a9f0b6a 0x11ac10882610716 0x264c27b82b50d7a 0x10543dc86bb12fe) (w 0x12242bc802310fe 0x742be800101b2 0x1403e801f004a 0xcc00880210032)) (q (w 0xc0ff80090f9e 0x457f80010ad6 0x2ea2008c00303fe 0x1fa00bccb1002e) (w 0x19c1a5401980e6 0x5ec44282d10036 0x400b80190eca 0x4402084c3004a))) (q (q (w 0x1c43840178012 0x22243db88a110fe 0x1400b85790ed2 0x2a003c0090002) (w 0x9541298551026e 0x75c2e185910112 0x14ec54f807107f2 0x1c7423685f30716)) (q (w 0x75401280010d96 0x2e20a80410006 0x1a140a8821909ed 0xb44669800b121e) (w 0x43b488a116e2 0x75401281550012 0x440208003000e 0x2bfc0008c4700be)))) (q (q (q (w 0x57400880410002 0x2ddc57e40078022 0x209c4d187b501e2 0x3c00080e30032) (w 0x9400183c701a2 0x2400e8013000a 0xc0ff800115fe 0x32e45398ba88017)) (q (w 0x1a6c350897f12b2 0x3e2b182cd0b1a 0xb545df81f101dd 0x1ee44c384a105b2) (w 0xf9430d8477099a 0x180c00180a7017a 0x1fdc3cd80090ac6 0x24002899d0fea))) (q (q (w 0x8cc1df87388023 0x192c0078011045a 0x40198005004a 0x3e00e80090ac6) (w 0x191400a80050049 0x74004800f0efa 0x1bc10c8168801f 0x120c5a384730dce)) (q (w 0x21fc43888a3059a 0x4071805f1142 0x940198aff0006 0x3c0058001000a) (w 0xc0ff80130012 0x40b680068003 0x40ac80068003 0x40b580068003))))))))) (w 0x1a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),Z2028,(R Z3123 u128 128)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,Z1283,Z2228,Z3575⟩,⟨Z564,Z1447,Z2376,Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u55 Z2862 55),Z3968⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4066,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,Z2064,Z3317⟩,⟨⟨(R u1 Z417 1),(R Z4156 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2258,Z3618⟩,⟨(R u78 Z646 78),Z1502,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4086,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1202,Z2114,Z3417⟩,⟨(R (R Z484 u2 2) u14 14),(R Z1388 u95 95),Z2320,Z3706⟩,⟨(R u80 (R u78 Z700 78) 80),(R u78 Z1538 78),Z2656,Z3907⟩,⟨(R u18 Z974 18),(R u103 Z1880 103),Z2990,Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4118 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u98 Z2160 98),Z3495⟩,⟨Z530,Z1420,Z2356,Z3760⟩,⟨(R u80 Z809 80),(R (R Z1654 u95 95) u128 128),(R Z2776 u53 53),Z3929⟩,⟨Z1051,(R u98 Z1937 98),(R u127 (R u123 Z3057 123) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),(R u103 Z2039 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z347,(R Z4141 u115 115),Z347,Z347⟩,Z1288,Z2233,Z3585⟩,⟨(R Z590 u16 16),(R (R Z1471 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),(R u55 Z2869 55),Z3973⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),Z2077,Z3324⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,Z2266,Z3633⟩,⟨(R u78 Z651 78),Z1513,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z934,(R u34 Z1814 34),(R u123 Z2941 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1213,(R u34 Z2119 34),Z3439⟩,⟨(R u78 Z498 78),Z1399,(R Z2327 u125 125),Z3722⟩,⟨Z724,(R u78 Z1542 78),Z2692,Z3914⟩,⟨(R u18 Z986 18),(R u103 Z1893 103),Z2998,Z4016⟩⟩,⟨⟨⟨Z302,Z4123,Z302,Z302⟩,Z1251,(R Z2192 u47 47),Z3524⟩,⟨Z542,Z1425,Z2361,Z3765⟩,⟨(R u80 (R u78 Z814 78) 80),(R u34 (R u1 Z1668 1) 34),(R u117 Z2787 117),(R Z3934 u115 115)⟩,⟨(R u117 Z1064 117),(R u98 Z1948 98),Z3087,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u55 Z1136 55),(R u103 Z2043 103),Z3221⟩,⟨⟨(R Z378 u16 16),Z4147,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1303 18),Z2242,Z3593⟩,⟨Z631,Z1490,(R u80 Z2476 80),Z3854⟩,⟨(R u82 Z902 82),(R u103 Z1777 103),(R (R Z2906 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,Z2091,Z3333⟩,⟨(R u65 Z443 65),(R Z1362 u31 31),Z2274,Z3641⟩,⟨Z656,Z1528,(R u55 Z2601 55),Z3895⟩,⟨Z948,(R u98 Z1828 98),(R u123 Z2953 123),Z3998⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u34 Z2131 34),Z3463⟩,⟨Z515,Z1404,Z2331,Z3735⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1606,(R u117 Z2736 117),Z3919⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3010,Z4020⟩⟩,⟨⟨⟨(R u103 Z330 103),(R Z4127 u115 115),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1264,(R u123 Z2204 123),Z3546⟩,⟨Z547,Z1436,(R u78 Z2365 78),Z3794⟩,⟨(R u80 (R u78 Z818 78) 80),(R u98 (R u65 Z1694 65) 98),Z2794,Z3939⟩,⟨Z1076,(R u103 Z1991 103),(R Z3095 u59 59),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4062,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u55 Z1148 55),Z2051,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u80 Z399 80),Z4151,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1319 82),Z2253,Z3613⟩,⟨Z637,(R Z1498 u125 125),(R Z2538 u115 115),Z3861⟩,⟨(R u82 Z909 82),Z1799,Z2912,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,Z2103,Z3341⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z660,Z1533,(R u55 Z2613 55),Z3901⟩,⟨(R Z966 u115 115),(R u98 Z1839 98),Z2968,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1228,(R u98 Z2148 98),Z3488⟩,⟨Z522,Z1412,Z2341,Z3745⟩,⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R u117 Z2749 117) u119 119),Z3924⟩,⟨Z1021,(R u34 Z1922 34),(R u127 (R u123 Z3045 123) 127),Z4025⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4132,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1273,(R Z2218 u111 111),Z3560⟩,⟨Z556,Z1440,(R u78 Z2370 78),Z3816⟩,⟨(R u80 Z822 80),(R u98 Z1730 98),(R u63 (R u55 Z2824 55) 63),Z3964⟩,⟨(R u18 Z1089 18),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u123 Z3105 123),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4049,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1109 82),Z2029,Z3177⟩,⟨⟨(R u103 Z344 103),Z4138,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1285,Z2229,Z3578⟩,⟨Z565,Z1453,Z2435,Z3833⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R u55 Z2863 55),Z3970⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4068,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2065,Z3318⟩,⟨⟨(R u1 Z420 1),(R Z4157 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2261,Z3619⟩,⟨(R u78 Z647 78),Z1504,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z917,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4090,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1205,Z2115,Z3432⟩,⟨(R u78 Z486 78),Z1394,(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R u80 (R u78 Z701 78) 80),Z1539,Z2670,Z3908⟩,⟨(R u18 Z981 18),(R u117 (R u103 Z1881 103) 117),Z2991,Z4013⟩⟩,⟨⟨⟨Z244,Z4120,Z244,Z244⟩,Z1239,Z2166,Z3496⟩,⟨Z531,Z1421,Z2357,Z3762⟩,⟨(R u80 Z810 80),Z1659,(R u117 Z2781 117),Z3930⟩,⟨(R u117 Z1053 117),(R u98 Z1938 98),(R u127 (R u123 Z3063 123) 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u103 Z2040 103),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z372,(R Z4142 u115 115),Z372,Z372⟩,(R u18 Z1290 18),Z2235,Z3587⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2897,Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),Z2083,Z3325⟩,⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,Z2267,Z3635⟩,⟨(R u78 Z652 78),Z1515,(R u55 Z2595 55),Z3878⟩,⟨Z935,(R u34 Z1815 34),(R u123 Z2942 123),Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4096,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,(R u34 Z2122 34),Z3445⟩,⟨Z501,Z1400,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R (R Z746 u16 16) u47 47),(R u78 Z1545 78),(R Z2697 u115 115),Z3915⟩,⟨(R u82 Z997 82),(R u117 (R u103 Z1894 103) 117),Z3001,Z4017⟩⟩,⟨⟨⟨Z305,Z4124,Z305,Z305⟩,Z1259,(R (R Z2193 u47 47) u59 59),Z3525⟩,⟨Z543,Z1428,(R u78 Z2362 78),Z3767⟩,⟨(R u80 (R u78 Z815 78) 80),(R u34 (R u1 Z1669 1) 34),(R u117 Z2788 117),Z3936⟩,⟨(R u117 Z1065 117),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u55 Z1139 55),(R u103 Z2044 103),Z3223⟩,⟨⟨(R u80 Z384 80),Z4148,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u18 Z1306 18),Z2247,Z3595⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),(R u80 Z2479 80),Z3858⟩,⟨(R u82 Z903 82),(R u103 Z1779 103),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z2094,Z3335⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),Z2276,Z3642⟩,⟨Z657,(R u78 Z1529 78),Z2604,Z3897⟩,⟨Z949,(R u98 Z1829 98),(R Z2963 u125 125),Z3999⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4100,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1223,(R u34 Z2135 34),Z3464⟩,⟨Z517,Z1406,Z2332,Z3737⟩,⟨(R u80 Z751 80),Z1617,(R u117 Z2745 117),Z3921⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z3013,Z4021⟩⟩,⟨⟨⟨Z332,Z4129,Z332,Z332⟩,Z1267,(R u123 Z2210 123),Z3553⟩,⟨Z550,Z1437,Z2367,Z3799⟩,⟨(R u80 (R u78 Z819 78) 80),(R u98 (R u65 Z1695 65) 98),Z2805,Z3961⟩,⟨(R u18 Z1077 18),(R u103 Z1997 103),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R Z1150 u31 31),Z2054,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R u82 Z1322 82),Z2254,Z3614⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2921,Z3983⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1197,Z2109,Z3352⟩,⟨(R u65 Z452 65),(R u123 Z1371 123),(R (R Z2302 u47 47) u61 61),Z3670⟩,⟨Z663,(R u78 Z1534 78),Z2647,Z3902⟩,⟨(R Z967 u115 115),Z1850,Z2977,Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4115,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1229,(R u98 Z2151 98),Z3489⟩,⟨Z524,Z1413,Z2343,Z3756⟩,⟨(R u80 (R u78 Z805 78) 80),Z1643,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3925⟩,⟨Z1023,(R u34 Z1923 34),(R u127 (R u123 Z3050 123) 127),Z4026⟩⟩,⟨⟨⟨Z340,Z4133,Z340,Z340⟩,Z1274,Z2223,Z3561⟩,⟨Z557,Z1443,(R u78 Z2371 78),Z3817⟩,⟨(R u80 Z823 80),(R u98 Z1731 98),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3965⟩,⟨(R u18 Z1093 18),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u123 Z3106 123),(R Z4044 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2031,Z3195⟩,⟨⟨(R u103 Z345 103),Z4139,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1286,Z2230,Z3579⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),Z2446,Z3835⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R u55 Z2865 55),Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1178 u119 119),Z2070,Z3321⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,Z2262,Z3620⟩,⟨(R u78 Z648 78),Z1507,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z922,(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4091 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1210,Z2116,Z3434⟩,⟨Z489,Z1395,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨(R u80 (R u78 Z713 78) 80),(R u78 Z1540 78),Z2690,Z3909⟩,⟨(R u18 Z983 18),(R u117 Z1886 117),Z2992,Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2170,Z3498⟩,⟨Z539,Z1423,Z2358,Z3763⟩,⟨(R u80 Z812 80),(R u34 (R u1 Z1663 1) 34),(R u117 Z2782 117),Z3931⟩,⟨(R u117 Z1058 117),(R u98 Z1942 98),(R u123 (R Z3068 u115 115) 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u55 Z1133 55),(R u103 Z2041 103),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4145,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1293 18),Z2239,Z3589⟩,⟨Z618,Z1478,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848⟩,⟨(R u18 Z890 18),Z1766,Z2898,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4073 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2086,Z3327⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1349,Z2268,Z3637⟩,⟨(R u78 Z653 78),(R Z1525 u14 14),Z2598,Z3879⟩,⟨Z937,(R u98 Z1826 98),Z2946,Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4097,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1216,(R u34 Z2125 34),Z3460⟩,⟨Z512,Z1401,Z2329,Z3730⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u78 Z1546 78),(R u117 Z2732 117),Z3916⟩,⟨(R u82 Z998 82),(R u117 Z1898 117),Z3003,Z4018⟩⟩,⟨⟨⟨Z308,Z4125,Z308,Z308⟩,Z1260,(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨Z544,Z1432,Z2363,Z3773⟩,⟨(R u80 (R u78 Z816 78) 80),(R u98 (R u65 Z1689 65) 98),(R u117 Z2789 117),Z3937⟩,⟨(R u117 Z1069 117),(R u103 Z1985 103),(R (R Z3093 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4059 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u55 Z1142 55),(R u103 Z2045 103),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z387 80),Z4149,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1308 18),Z2250,Z3596⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3859⟩,⟨(R u82 Z906 82),(R u103 Z1790 103),(R (R Z2909 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2096,Z3337⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3649⟩,⟨Z658,Z1530,(R u55 Z2606 55),Z3899⟩,⟨Z951,(R u98 Z1836 98),Z2965,Z4000⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1226,(R u34 Z2137 34),Z3465⟩,⟨Z518,Z1407,Z2335,Z3739⟩,⟨(R u80 Z752 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3922⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z3015,Z4023⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4130,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1268,Z2211,Z3557⟩,⟨Z551,Z1438,(R u78 Z2368 78),Z3800⟩,⟨(R u80 Z820 80),(R u34 Z1719 34),(R u63 (R u55 Z2811 55) 63),Z3962⟩,⟨(R u18 Z1081 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z3099 123),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1156,Z2056,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z411 1),(R Z4154 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1323 82),Z2255,Z3615⟩,⟨(R Z643 u14 14),Z1500,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),Z2922,Z3984⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1199,Z2111,Z3395⟩,⟨Z455,(R u123 Z1376 123),Z2307,Z3690⟩,⟨Z664,Z1535,Z2652,Z3903⟩,⟨Z970,Z1852,Z2978,Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1231,(R u98 Z2154 98),Z3491⟩,⟨Z525,Z1414,(R Z2351 u14 14),Z3758⟩,⟨(R u80 (R u78 Z806 78) 80),(R u80 Z1644 80),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3926⟩,⟨(R Z1046 u53 53),(R u98 Z1932 98),(R u127 (R u123 Z3051 123) 127),Z4027⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4134,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1280,Z2224,Z3572⟩,⟨Z558,Z1444,(R u78 Z2374 78),Z3820⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2859,Z3966⟩,⟨(R u18 Z1094 18),Z2011,Z3111,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R Z2034 u39 39),Z3196⟩,⟨⟨(R u103 Z346 103),Z4140,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1287,Z2232,Z3582⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3837⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R u55 Z2866 55),Z3972⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1179 u95 95) u119 119),Z2076,Z3323⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2265,Z3632⟩,⟨(R u78 Z650 78),Z1509,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z926,(R u34 Z1813 34),(R u123 Z2940 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4092 u115 115),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1212,Z2117,Z3437⟩,⟨(R u78 Z497 78),Z1398,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨(R u78 Z722 78),Z1541,Z2691,(R Z3912 u115 115)⟩,⟨(R u18 Z984 18),(R u117 (R u103 Z1892 103) 117),Z2997,Z4015⟩⟩,⟨⟨⟨Z300,Z4122,Z300,Z300⟩,Z1248,(R (R Z2191 u47 47) u59 59),Z3521⟩,⟨Z541,Z1424,(R u78 Z2359 78),Z3764⟩,⟨(R u80 Z813 80),(R u34 (R u1 Z1666 1) 34),(R u117 Z2783 117),Z3933⟩,⟨Z1063,(R u98 Z1943 98),Z3071,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,(R u103 Z2042 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4146,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1297 18),Z2240,Z3591⟩,⟨Z630,Z1481,(R u80 Z2474 80),Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1769 u39 39),Z2901,Z3977⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,Z2088,Z3328⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1355,Z2269,Z3639⟩,⟨(R u78 Z654 78),Z1527,(R u55 Z2600 55),Z3881⟩,⟨Z940,(R u98 Z1827 98),(R u123 Z2952 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4098,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,(R u34 Z2128 34),Z3462⟩,⟨Z513,Z1403,Z2330,Z3733⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1548,(R u117 Z2733 117),Z3917⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z3004,Z4019⟩⟩,⟨⟨⟨Z317,Z4126,Z317,Z317⟩,Z1262,(R (R Z2196 u47 47) u59 59),Z3540⟩,⟨Z546,Z1433,(R u78 Z2364 78),Z3774⟩,⟨(R u80 (R u78 Z817 78) 80),(R u98 (R u65 Z1692 65) 98),Z2793,Z3938⟩,⟨Z1070,(R u103 Z1988 103),(R (R Z3094 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u55 Z1145 55),(R u103 Z2047 103),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,(R u82 Z1316 82),Z2252,Z3602⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R Z2511 u53 53),Z3860⟩,⟨(R u82 Z907 82),(R Z1796 u115 115),(R (R Z2910 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2102,Z3339⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3651⟩,⟨Z659,(R u78 Z1532 78),(R u55 Z2607 55),Z3900⟩,⟨Z960,(R u98 Z1837 98),Z2966,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4102,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,(R u98 Z2145 98),Z3467⟩,⟨Z519,Z1411,Z2337,Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3923⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),Z3016,Z4024⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4131,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1271,(R u123 Z2212 123),Z3559⟩,⟨Z555,Z1439,Z2369,Z3813⟩,⟨(R u80 Z821 80),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),Z3963⟩,⟨(R u18 Z1083 18),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u123 Z3101 123),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4065,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1158,Z2063,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4155 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1325 82),Z2257,Z3616⟩,⟨(R u78 Z645 78),Z1501,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4085,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1200,Z2112,Z3412⟩,⟨Z459,Z1381,Z2309,Z3697⟩,⟨Z670,(R u78 Z1536 78),Z2655,Z3905⟩,⟨(R u18 Z971 18),(R (R Z1875 u39 39) u53 53),Z2989,Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4117,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1234,(R u98 Z2157 98),Z3493⟩,⟨Z529,Z1418,(R Z2355 u14 14),Z3759⟩,⟨(R u80 (R u78 Z807 78) 80),(R u80 Z1646 80),Z2753,Z3927⟩,⟨(R Z1048 u53 53),(R u98 Z1936 98),(R u127 (R u123 Z3056 123) 127),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u103 Z342 103),(R Z4135 u115 115),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1282,Z2227,Z3574⟩,⟨Z560,Z1445,(R u78 Z2375 78),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u55 Z2860 55),Z3967⟩,⟨(R u82 Z1103 82),Z2026,Z3117,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
