import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 61026049810471) (lf 1008927826794610844) (lf 119857371365406)) (node (lf 6493974569610265067656) (lf 35737953558581) (lf 129758144512202) (lf 136351925076026)) (node (lf 120407194820755) (lf 581699) (lf 8389615723) (lf 16644014200)) (node (lf 1368227) (lf 7852433491) (lf 3244397) (lf 1368227))) (node (node (lf 13355835527) (lf 35737416605713) (lf 106993846205060452603936802) (lf 14362632278)) (node (lf 117108525703317) (lf 1116998273120764072) (lf 7449960495) (lf 15435874371)) (node (lf 8117414157133615939732) (lf 14698520779) (lf 1056891) (lf 8117414157133615939732)) (node (lf 88859811084653856798556166) (lf 423386199232135190) (lf 105562780467216) (lf 88859811084653856798556166))) (node (node (lf 11476885643) (lf 7084346957107568115856) (lf 495452590436827174) (lf 11677491246)) (node (lf 711652314142883974) (lf 35738222026781) (lf 64329148555315) (lf 126458467762266)) (node (lf 35736342749209) (lf 14832738445) (lf 8657838145) (lf 35736342749209)) (node (lf 15637749897) (lf 136354475983060) (lf 102264782405656) (lf 15637749897))) (node (node (lf 87420906365063) (lf 12416622771) (lf 136904835915945) (lf 15033172022)) (node (lf 1269787) (lf 1532063) (lf 112434676543674628493180980) (lf 16643981413)) (node (lf 88521357631633) (lf 131956429389968) (lf 3162411) (lf 88521357631633)) (node (lf 4094009387) (lf 53332555817037) (lf 102265050841116) (lf 4094009387)))) (node (node (node (lf 1335431) (lf 495421800352890894) (lf 6376087639) (lf 128653464518686)) (node (lf 10403094675) (lf 66524816023607) (lf 129207784521898) (lf 119859653066816)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 8255332443) (lf 120409073868947)) (node (lf 10773348927599370633250) (lf 16443416787) (lf 3309941) (lf 10773348927599370633250))) (node (node (lf 84122371432583) (lf 91880723694654925561987088) (lf 128658297348258) (lf 15435874339)) (node (lf 47830836387863) (lf 67623924949035) (lf 62129856946225) (lf 1015875)) (node (lf 10805829787) (lf 14698504331) (lf 1007711) (lf 10805829787)) (node (lf 783718705347707014) (lf 118211661586583) (lf 123154966773776) (lf 783718705347707014))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 127558852821158) (lf 11677769774)) (node (lf 252219172996694036) (lf 68723570860077) (lf 549502933931802674) (lf 136354072559706)) (node (lf 53330676293663) (lf 13624729743) (lf 3326211) (lf 53330676293663)) (node (lf 58827831894059) (lf 4501428942933745877066) (lf 119856968712216) (lf 58827831894059))) (node (node (lf 10671480971) (lf 12685090997) (lf 1925227) (lf 16241279030)) (node (lf 32437673615371) (lf 35738222010417) (lf 136905641074869) (lf 133056342933606)) (node (lf 123705863954577) (lf 120410953392339) (lf 3162419) (lf 123705863954577)) (node (lf 11879686315) (lf 68725718605901) (lf 128653330300956) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 792729753094504590) (lf 70375254507612) (lf 10604216350)) (node (lf 14161207443) (lf 66524816023577) (lf 132507057873101) (lf 128655746220096)) (node (lf 3394471143134332141580) (lf 15503909063) (lf 8255135803) (lf 3394471143134332141580)) (node (lf 1417385) (lf 1745045) (lf 3219847) (lf 1417385))) (node (node (lf 2885787659) (lf 106114751783057) (lf 860261) (lf 16107462768)) (node (lf 47832447049751) (lf 549471593488007194) (lf 576522882093219888) (lf 126458199326806)) (node (lf 10671546511) (lf 1679563) (lf 8658067569) (lf 10671546511)) (node (lf 3825606697) (lf 14430150809) (lf 133050571571216) (lf 3825606697))) (node (node (lf 112711552966797) (lf 133603213615283) (lf 1908841) (lf 133052584837166)) (node (lf 10268893333) (lf 106115557187741) (lf 134156727894226) (lf 128657893703776)) (node (lf 35736342732817) (lf 1679505) (lf 3293461) (lf 35736342732817)) (node (lf 129205167038635) (lf 120410684874907) (lf 131951596797976) (lf 129205167038635))) (node (node (lf 11745353871) (lf 16443154581) (lf 61030076801067) (lf 12482797626)) (node (lf 87421711769739) (lf 576496490458251296) (lf 2039929) (lf 133056611369066)) (node (lf 123708011454621) (lf 120410819158163) (lf 3178821) (lf 123708011454621)) (node (lf 11879686285) (lf 68725987057693) (lf 10603487262) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 26941189333009) (lf 1843421) (lf 12885426211)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 7584211051) (lf 12885917760)) (node (lf 103914386137229) (lf 126458200121478) (lf 70926889492541) (lf 103914386137229)) (node (lf 1368103) (lf 52232641470487) (lf 10939924496) (lf 1368103))) (node (node (lf 10403029131) (lf 106114751733905) (lf 61029942616163) (lf 1335420)) (node (lf 118208171548823) (lf 846779546229620890) (lf 16175145137) (lf 136353804124246)) (node (lf 18144022470673) (lf 1810637) (lf 8658034785) (lf 18144022470673)) (node (lf 15637749927) (lf 16711950549) (lf 86871619387416) (lf 15637749927))) (node (node (lf 25840603750411) (lf 1089973376486105250) (lf 66527500755017) (lf 12885426230)) (node (lf 101715094446217) (lf 1581243) (lf 2007157) (lf 15033401440)) (node (lf 53328528744465) (lf 16175079629) (lf 3260709) (lf 53328528744465)) (node (lf 129205167022219) (lf 120960977551514) (lf 86871887822876) (lf 129205167022219))) (node (node (lf 97316510998665) (lf 30790016974870) (lf 4501501008774590709802) (lf 126456320278586)) (node (lf 102814874558603) (lf 12953559201) (lf 70376865202232) (lf 136355548954736)) (node (lf 319523) (lf 133605361344659) (lf 3162451) (lf 319523)) (node (lf 8707709976289488486540) (lf 121510733455517) (lf 102265185058846) (lf 8707709976289488486540))))) (node (node (node (node (lf 9518817198302440800262) (lf 495422350444281894) (lf 6510338139) (lf 123155906297886)) (node (lf 3422724115) (lf 66524279136309) (lf 129758144512170) (lf 12483264570)) (node (lf 102815008776331) (lf 614467) (lf 8389615707) (lf 102815008776331)) (node (lf 1400995) (lf 7852433429) (lf 3342701) (lf 1400995))) (node (node (lf 11208417415) (lf 35737416572945) (lf 106994141352965631956762658) (lf 14630469667)) (node (lf 954862087519248530) (lf 1116994424494424216) (lf 7449927727) (lf 15704342595)) (node (lf 8117414157133615939724) (lf 15772262603) (lf 1056879) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 14430134471) (lf 9664225296) (lf 127005338443943))) (node (node (lf 13624369291) (lf 8855301943827497320616) (lf 128108608643271) (lf 117659421818926)) (node (lf 963853893275631750) (lf 68723839311931) (lf 64329148424243) (lf 128657491050586)) (node (lf 53328528793625) (lf 1663175) (lf 3162371) (lf 53328528793625)) (node (lf 1400875) (lf 123159665344664) (lf 105563317338136) (lf 1400875))) (node (node (lf 9731956871) (lf 12685058227) (lf 136905372803241) (lf 15435874358)) (node (lf 32437673631771) (lf 1433759) (lf 112434676557187076642734132) (lf 1015909)) (node (lf 123705863954589) (lf 1728595) (lf 3244331) (lf 123705863954589)) (node (lf 3020251149) (lf 68725987057755) (lf 105563585773596) (lf 3020251149)))) (node (node (node (lf 1204363) (lf 11745452199) (lf 6376087583) (lf 131951999451166)) (node (lf 12013707411) (lf 31339772715033) (lf 1941613) (lf 123158187999296)) (node (lf 120409073868939) (lf 1745101) (lf 8255332411) (lf 120409073868939)) (node (lf 1384611) (lf 14295916693) (lf 3342709) (lf 1384611))) (node (node (lf 92919001325703) (lf 106114751783085) (lf 133056343859362) (lf 15436374118)) (node (lf 47832447000599) (lf 549472143847866410) (lf 576522882093252712) (lf 119861129461846)) (node (lf 10805829775) (lf 15772246155) (lf 909407) (lf 10805829775)) (node (lf 1035920284480454790) (lf 118211594469526) (lf 126453501706256) (lf 1035920284480454790))) (node (node (lf 112710479093899) (lf 32439284424723) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 252219172996694024) (lf 68723570860061) (lf 549502383035138098) (lf 14630748250)) (node (lf 18143888220177) (lf 13557612686) (lf 3350935) (lf 18143888220177)) (node (lf 90068884478223274941366282) (lf 4501428942933745877018) (lf 123155503644696) (lf 90068884478223274941366282))) (node (node (lf 11745222795) (lf 12416622741) (lf 61030211084363) (lf 16643981366)) (node (lf 50029859659787) (lf 35737953509409) (lf 136355885498580) (lf 136354877866086)) (node (lf 88521223381137) (lf 133605092925651) (lf 3277107) (lf 88521223381137)) (node (lf 11611234445) (lf 68725718605853) (lf 131951865233436) (lf 11611234445)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 576514084926357536) (lf 11678277678)) (node (lf 12013756563) (lf 106115288703129) (lf 132507057873069) (lf 131954281152576)) (node (lf 86322065875085) (lf 14430036103) (lf 68727732084797) (lf 86322065875085)) (node (lf 1482921) (lf 16443482325) (lf 83572547584016) (lf 1482921))) (node (node (lf 2885804043) (lf 106114751766673) (lf 893029) (lf 16241680498)) (node (lf 87421443301523) (lf 12550824107) (lf 16175177961) (lf 128657222615126)) (node (lf 720663361889681550) (lf 14832738507) (lf 8658067553) (lf 720663361889681550)) (node (lf 11879653543) (lf 16711950551) (lf 136349106503696) (lf 11879653543))) (node (node (lf 918828891648401546) (lf 133602810945683) (lf 66528037642343) (lf 136351119769646)) (node (lf 101715094462601) (lf 106115557138589) (lf 134156727894194) (lf 131956428636256)) (node (lf 53328528777233) (lf 1974497) (lf 3178789) (lf 53328528777233)) (node (lf 129204227498123) (lf 120960977617098) (lf 133051108442136) (lf 129204227498123))) (node (node (lf 79724190736521) (lf 9002857885867424759956) (lf 4501501009324950700106) (lf 117660227125306)) (node (lf 120407194837147) (lf 576496490189815840) (lf 70376865300584) (lf 136355146301546)) (node (lf 106113677861009) (lf 133605361377491) (lf 3260741) (lf 106113677861009)) (node (lf 15906250925) (lf 123709890978005) (lf 10940039198) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 35737416622097) (lf 1843361) (lf 12886237248)) (node (lf 10182981059645553156114) (lf 136902151184553) (lf 7584211047) (lf 14362001475)) (node (lf 121508719730829) (lf 7047028745) (lf 4722929499901061333052) (lf 121508719730829)) (node (lf 30239724216359) (lf 51682885648454) (lf 95667175669776) (lf 30239724216359))) (node (node (lf 13624254603) (lf 132504104607913) (lf 61029808365639) (lf 11677384750)) (node (lf 118207768879239) (lf 1548349) (lf 132506990739632) (lf 14362312790)) (node (lf 35736342749213) (lf 1941709) (lf 8658034753) (lf 35736342749213)) (node (lf 12416589993) (lf 15101239449) (lf 10939990040) (lf 12416589993))) (node (node (lf 25840603750407) (lf 1089973376418857106) (lf 66527500754985) (lf 548918)) (node (lf 12416393365) (lf 1581231) (lf 68727597867123) (lf 15435874405)) (node (lf 53330676293657) (lf 15101173905) (lf 3326245) (lf 53330676293657)) (node (lf 6862972516324592599178) (lf 120410617757850) (lf 10940022812) (lf 6862972516324592599178))) (node (node (lf 11879456909) (lf 30790016876566) (lf 130307900334283) (lf 128655343566906)) (node (lf 120407060603019) (lf 12953526449) (lf 16712114409) (lf 16107143280)) (node (lf 352291) (lf 1089990970954121427) (lf 3318163) (lf 352291)) (node (lf 1433647) (lf 121510733389981) (lf 105563719991326) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 495422350444281870) (lf 6510338135) (lf 10604027934)) (node (lf 5570453523) (lf 35737953558569) (lf 1062978719843958954) (lf 12885450816)) (node (lf 120407194820747) (lf 680003) (lf 8389615675) (lf 120407194820747)) (node (lf 1466531) (lf 1745107) (lf 3244399) (lf 1466531))) (node (node (lf 13355901063) (lf 62126769446953) (lf 106994141370980030466244642) (lf 14631067738)) (node (lf 1237015) (lf 1531963) (lf 13503521126143666995246) (lf 16107044931)) (node (lf 8117414157133615890572) (lf 129207314784459) (lf 1056863) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 14430134423) (lf 117657408552976) (lf 127004935774343))) (node (node (lf 13624500363) (lf 8855234388183685070992) (lf 127008828350631) (lf 119858445107246)) (node (lf 963857191810515078) (lf 68723570860085) (lf 549502933931933778) (lf 131956025983066)) (node (lf 35736342749201) (lf 1663119) (lf 3187075) (lf 35736342749201)) (node (lf 32438747504683) (lf 136354475966616) (lf 10201096216) (lf 32438747504683))) (node (node (lf 10671497359) (lf 12148170901) (lf 131957033582760) (lf 15704342582)) (node (lf 50031738724379) (lf 105565599940766) (lf 136905641320661) (lf 128658296356966)) (node (lf 88521357598865) (lf 63228026216531) (lf 3326251) (lf 88521357598865)) (node (lf 7315234859) (lf 53332555816989) (lf 117658213859356) (lf 7315234859)))) (node (node (node (lf 1335435) (lf 11745452175) (lf 6376054815) (lf 133051511095326)) (node (lf 10403111059) (lf 66524279136297) (lf 68727060930667) (lf 12885729344)) (node (lf 6862900449933387776138) (lf 1736908) (lf 8255266907) (lf 6862900449933387776138)) (node (lf 1417379) (lf 1810645) (lf 3252619) (lf 1417379))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 133056612294818) (lf 15704809578)) (node (lf 30238650327059) (lf 549472143847866394) (lf 4722875450107926216752) (lf 123159664394326)) (node (lf 87421577519247) (lf 129207314768011) (lf 70376932360286) (lf 87421577519247)) (node (lf 3288670247) (lf 15101255893) (lf 128652524994576) (lf 3288670247))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 127558852591782) (lf 128654538260526)) (node (lf 84122774184073) (lf 35738221977629) (lf 134706483716275) (lf 15033213024)) (node (lf 35736342732825) (lf 1843405) (lf 3178773) (lf 35736342732825)) (node (lf 90068884532266470469812234) (lf 4501428942933745811482) (lf 126454038577176) (lf 90068884532266470469812234))) (node (node (lf 10671480967) (lf 16443187381) (lf 61030211084331) (lf 1015862)) (node (lf 50031738740763) (lf 576496490458316848) (lf 134706416484532) (lf 15436054630)) (node (lf 106113677893785) (lf 118211795902611) (lf 3309875) (lf 106113677893785)) (node (lf 15906218155) (lf 68725987057749) (lf 133051376877596) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 35737416622125) (lf 576514084926357536) (lf 1335350)) (node (lf 14161240211) (lf 136902151184565) (lf 130307833036972) (lf 133053792796736)) (node (lf 103914386186389) (lf 15503777927) (lf 68727732019261) (lf 103914386186389)) (node (lf 1482925) (lf 14832803989) (lf 85771570872336) (lf 1482925))) (node (node (lf 2885902347) (lf 132504104607917) (lf 958565) (lf 16644333688)) (node (lf 118207768879251) (lf 12550824091) (lf 132507057856689) (lf 131955757547606)) (node (lf 1318945) (lf 15906480331) (lf 8658067521) (lf 1318945)) (node (lf 12416524455) (lf 15101255833) (lf 9664692240) (lf 12416524455))) (node (node (lf 1171471) (lf 133603213598867) (lf 62129454243913) (lf 11677958190)) (node (lf 10268893321) (lf 106115557073053) (lf 134156727763122) (lf 133055940280416)) (node (lf 53330676293661) (lf 1843345) (lf 3195173) (lf 53330676293661)) (node (lf 129205167055019) (lf 990912328639266970) (lf 136349643374616) (lf 129205167055019))) (node (node (lf 9731956877) (lf 31339772698647) (lf 4501501009324950700074) (lf 119859250413626)) (node (lf 102814874558611) (lf 12953559225) (lf 576527280542384184) (lf 15704490090)) (node (lf 123708011454609) (lf 120410953375891) (lf 3342661) (lf 123708011454609)) (node (lf 12684992653) (lf 123709890977997) (lf 95668115193886) (lf 12684992653)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 1859683) (lf 1335363)) (node (lf 86321931657363) (lf 136902151184537) (lf 7584210991) (lf 14630469699)) (node (lf 6936696433977169445004) (lf 1663051) (lf 4722929499901061201980) (lf 6936696433977169445004)) (node (lf 30239724199943) (lf 51682885648406) (lf 9664118800) (lf 30239724199943))) (node (node (lf 10403045515) (lf 132503030800529) (lf 61029808136231) (lf 102266258800686)) (node (lf 118208171532435) (lf 35738222026805) (lf 1990771) (lf 123159932829786)) (node (lf 53328528793629) (lf 1679501) (lf 8657969249) (lf 53328528793629)) (node (lf 11879653513) (lf 16711852185) (lf 95667712540696) (lf 11879653513))) (node (node (lf 87420906365067) (lf 7852171315) (lf 136905372803303) (lf 14362001462)) (node (lf 12416393353) (lf 1581215) (lf 68727329415221) (lf 15704342629)) (node (lf 53330676293649) (lf 16174915729) (lf 3162407) (lf 53330676293649)) (node (lf 8633859947400709554314) (lf 1810525) (lf 95667980976156) (lf 8633859947400709554314))) (node (node (lf 11879456905) (lf 30239925518358) (lf 130307900334251) (lf 131953878499386)) (node (lf 120409073885339) (lf 12953460897) (lf 136905574121656) (lf 136355683172466)) (node (lf 417827) (lf 981902380739747986) (lf 3162467) (lf 417827)) (node (lf 61026184060971) (lf 123709890928797) (lf 10603749406) (lf 61026184060971))))) (node (node (node (node (lf 1204359) (lf 495422350444249102) (lf 6510338079) (lf 126454441230366)) (node (lf 10134659219) (lf 35737953558553) (lf 129758144315562) (lf 117660629778496)) (node (lf 120409073901723) (lf 811075) (lf 8255332459) (lf 120409073901723)) (node (lf 1859747) (lf 14832804051) (lf 3285391) (lf 1859747))) (node (node (lf 13356032135) (lf 62126769446929) (lf 133606435250403) (lf 15033720928)) (node (lf 30238650343447) (lf 67624059232307) (lf 1974385) (lf 16643981379)) (node (lf 1302559) (lf 15772377291) (lf 1007727) (lf 1302559)) (node (lf 127005338427527) (lf 14430036119) (lf 119856431841296) (lf 127005338427527))) (node (node (lf 42333143965709) (lf 1466419) (lf 127558852821190) (lf 123156980039726)) (node (lf 1253401) (lf 33539064438813) (lf 549502933931933746) (lf 133055537627226)) (node (lf 53328528793617) (lf 1630351) (lf 3285391) (lf 53328528793617)) (node (lf 32438747488267) (lf 1794139) (lf 117657945423896) (lf 32438747488267))) (node (node (lf 11745239183) (lf 16443154611) (lf 136355549880488) (lf 16107044918)) (node (lf 32437673615379) (lf 1581121) (lf 136905641320629) (lf 131956831289446)) (node (lf 123705863954585) (lf 102157552558725185994768402) (lf 3326257) (lf 123705863954585)) (node (lf 4094042157) (lf 68725718605909) (lf 123155772080156) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 11745419407) (lf 1843297) (lf 136350046027806)) (node (lf 12013723795) (lf 66524279136281) (lf 110016382146554406048989228) (lf 126456722931776)) (node (lf 8043618172539877081226) (lf 1630279) (lf 8255266875) (lf 8043618172539877081226)) (node (lf 1482915) (lf 2007253) (lf 3187075) (lf 1482915))) (node (node (lf 92368641532038) (lf 132503030849709) (lf 827491) (lf 16107044899)) (node (lf 30238650327047) (lf 549472143847800858) (lf 576522882093252656) (lf 14362124374)) (node (lf 10671579287) (lf 1053962173263995018) (lf 8658067577) (lf 10671579287)) (node (lf 3825541159) (lf 16711868629) (lf 131951059927056) (lf 3825541159))) (node (node (lf 112710479126669) (lf 92487031319405306755432466) (lf 127008761233574) (lf 131953073193006)) (node (lf 101715094462613) (lf 68723839311901) (lf 133605898215603) (lf 126458870415456)) (node (lf 53328528777241) (lf 1974477) (lf 3277077) (lf 53328528777241)) (node (lf 129204361732267) (lf 4501428942383386017818) (lf 128653061865496) (lf 129204361732267))) (node (node (lf 11745222791) (lf 16443220149) (lf 67627280850987) (lf 105565599039546)) (node (lf 87421711769747) (lf 576496490458316832) (lf 136355885252788) (lf 131957099724906)) (node (lf 106113677893777) (lf 133605361361107) (lf 3350935) (lf 106113677893777)) (node (lf 12685025453) (lf 68725987057741) (lf 10469998620) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 26941189365777) (lf 70375254507552) (lf 12483584058)) (node (lf 14161436819) (lf 136901614280857) (lf 131957301805228) (lf 136352327729216)) (node (lf 103914386186381) (lf 127008023044231) (lf 68727731888189) (lf 103914386186381)) (node (lf 98967590600866) (lf 1761367) (lf 86871082516496) (lf 98967590600866))) (node (node (lf 5033517067) (lf 132503030833297) (lf 1892455) (lf 1015843)) (node (lf 87421443301511) (lf 12550758555) (lf 16175177905) (lf 133055269191766)) (node (lf 18144022470681) (lf 13758980237) (lf 8658034801) (lf 18144022470681)) (node (lf 11342766217) (lf 16711868569) (lf 85772107743256) (lf 11342766217))) (node (node (lf 25840603766799) (lf 837768498751226002) (lf 62129454243881) (lf 12482723894)) (node (lf 12416393367) (lf 864795044787683500) (lf 133605831098546) (lf 136354475212896)) (node (lf 35736342700049) (lf 1974417) (lf 3227941) (lf 35736342700049)) (node (lf 129204361715851) (lf 120960977617050) (lf 10201563160) (lf 129204361715851))) (node (node (lf 97316511015049) (lf 30790016974886) (lf 4501501009324950503466) (lf 123157785346106)) (node (lf 120407060603027) (lf 12953559217) (lf 70376865300536) (lf 133057014022256)) (node (lf 8265006124671624741008) (lf 133605092909203) (lf 3162443) (lf 8265006124671624741008)) (node (lf 15906349229) (lf 123709890977949) (lf 10603642910) (lf 15906349229)))) (node (node (node (lf 11208351879) (lf 62125695688721) (lf 63229100089443) (lf 14362001443)) (node (lf 99516339658901) (lf 864792845361676440) (lf 7449960551) (lf 15033172035)) (node (lf 8117288054694580748428) (lf 12175256454401242972170) (lf 4722929499900524331068) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 51682885550102) (lf 102264245534736) (lf 56628540203047))) (node (node (lf 11476787339) (lf 132504104607889) (lf 495453140528414758) (lf 105564793733166)) (node (lf 118208171532423) (lf 35738222026797) (lf 67627817787443) (lf 14630559834)) (node (lf 18144022437905) (lf 15906611405) (lf 8657969217) (lf 18144022437905)) (node (lf 15637881001) (lf 16711950489) (lf 10200989720) (lf 15637881001))) (node (node (lf 9731956875) (lf 7852204085) (lf 132506789404841) (lf 14630469686)) (node (lf 6789122479188201341064) (lf 1532079) (lf 112434528969722038816768052) (lf 16107044965)) (node (lf 88521357631641) (lf 16175079569) (lf 3211559) (lf 88521357631641)) (node (lf 3288703019) (lf 53332555817045) (lf 10469425180) (lf 3288703019))) (node (node (lf 11879587985) (lf 1515577) (lf 129207851638955) (lf 133053390143546)) (node (lf 102815008776339) (lf 869298094524989600) (lf 8389615731) (lf 16241361010)) (node (lf 811043) (lf 1089988771796639890) (lf 3342691) (lf 811043)) (node (lf 61026184060967) (lf 123709890863261) (lf 117658348077086) (lf 61026184060967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0e2d4821f0c8d 0x1c1610f82270c7d 0x1c142cd821d0b41 0x1b9c24e864a8e0b) (w 0x126c251864e8e0f 0x15c10247078e0e 0x1c2e10d82f28e13 0x1b5a220c19f0881)) (q (w 0xbc2386c6cf08a6 0x89c179470f8582 0x1c4e21384468e23 0x52438ac407082d) (w 0x1c66288852c8e2f 0xf4a38dc28904ed 0x6e4233471d864e 0x1c86198830c8e3f))) (q (q (w 0xe6a391c3510619 0x67c1014725861e 0x1ca610e82f28e4f 0x1cae36283e50bd5) (w 0x1cb6286850f0ce9 0x1cbe24c849f0dcd 0x1cc620184050d55 0x1cc435684090d79)) (q (w 0x1cce390834a8e63 0x1cd620184070c01 0x1cd435e840b0c05 0x1cde0e482048e6b) (w 0x1ce60a481450b51 0x1cee0c282550021 0xbb22b4c58f0ad1 0x874101473d8586)))) (q (q (q (w 0x1d061a7830c8e7f 0x1c823a1c2c305dd 0xf641eb8745870a 0xb7416d85f48e8f) (w 0x1d2e31080108e93 0x18023a6c4070829 0x3ec008474f8812 0x140c341475181ee)) (q (w 0x14d436c47538cea 0x185c3a886748eab 0x189631280108eaf 0x1d5c07e80f501f2) (w 0x1d5e31c801081eb 0x423acc61b0021 0x185c008475b8c4e 0xc242a585748c2f))) (q (q (w 0xfd4186475d8ab6 0x1d861d8830c8ebf 0x1d6a3b1c0690c49 0x1a4008476580d2) (w 0x1d9e3b284050c42 0x1a1a3b4c0710c8d 0x190a3b5c68b080a 0x1da63b4840500e2)) (q (w 0x1db632184050c8d 0x1aea3b7c34d0619 0x1a1a3b8c611081a 0x423b9c5fb081a) (w 0x1b2a3bac101020a 0xab23bbc6d90806 0x93413e4779848e 0x185630a80108ef7))))) (q (q (q (q (w 0x1a1c32e82890d71 0x1a2c14486d68efb 0xfcc186477f8cc2 0x1e0e27f851c8f03) (w 0x156412785470ad5 0x188631081968a8f 0x156a31cc639032d 0xf622a5c1890a96)) (q (w 0x1014301455b8652 0xea41a54785881a 0x19dc20286728f0f 0x1e2e03487588f13) (w 0x18423c6c4270905 0x14bc34b478f8a5e 0xd4c37d47918a6a 0x1ad422e86b08f27))) (q (q (w 0x14cc29786d68f2b 0x17d420686428f2f 0x19ec28886c28f33 0x1d3c2ff472d8e5a) (w 0x103420586aa8e9f 0xca41e9474f8e9e 0x182c24c86088f37 0xb0c16085ee8f3b)) (q (w 0x183c20586c88f3f 0x183c20686b88f43 0x1e9630980108f47 0x1e1435684070bfd) (w 0x1b3c20386068f0b 0x183420f86088f4f 0x1b5420f86d08f53 0x17ca3d4c7a9080e)))) (q (q (q (w 0x1bba313c627080e 0x193a3d5c49f0936 0x19323d6c6ef0942 0x1eb63d6849d0932) (w 0x191c3d7c4a10da1 0x1ece19d84968f63 0xaba3dac4db09ed 0x65415147b78392)) (q (w 0x149438542a38322 0x1eee12682ac8f73 0xa823dec48b0975 0x1b023dfc191032a) (w 0x1ee23e0c65f033e 0x93426347c382ba 0x2fc05e80108f8b 0x1f2616582ae8f8f))) (q (q (w 0x183a3e5c2cb0a3d 0xe6413c47cd89b6 0x1a421ccc5290992 0x18423e7c6f30512) (w 0xb2c3c147cd8f9a 0x15142a180028fa3 0x151614784f68a87 0xaaa3e9c48d0a3d)) (q (w 0xa3c13d47d5849a 0x1f66080875a8faf 0xd2a3edc28704f5 0x14943a147dd8632) (w 0x1f8612382788fbf 0x17523f1c19904f5 0x18fa3f2c2870512 0xf5a3f3c63b0512)))))) (q (q (q (q (q (w 0x67c13d47e9820e 0x1fb612682b08fd7 0xa1c2e347ef8a52 0x61c21547f18ed6) (w 0x10402184888857 0x1f463e885e68fe7 0xe623fac3270695 0xc9c398439989b6)) (q (w 0x1fe614482f28fef 0x14ac292821f0961 0x1ff619387348ff7 0x1ffe29282c105dd) (w 0x172a400c24d04ed 0x17ea401c5b9080e 0x101c2fb48058512 0x93426548078cc2))) (q (q (w 0x202e10f82049013 0x2036084837507b5 0x81a313c6270021 0x29c13c480f833e) (w 0x9e2409c28f1023 0x101c2fa4815849a 0x4241eb48178c8e 0x1b4420386089033)) (q (w 0x19dc0e487ee9037 0x8e404047ef8daa 0x207e0b285a4903b 0x1b43b284030ec5) (w 0x19d420186768ec7 0x1b3c20186c08ecb 0x15e62c785789043 0x15da411c4d909ed)))) (q (q (q (w 0xc2418f85710b1e 0x15c61f9875e863f 0x1c603680710f49 0x13e22bbc32707b5) (w 0x1494388475f88a2 0x193c10d85ae904b 0x20a60fd821d104f 0x1d62413c705104d)) (q (w 0xf4c1ec8095020a 0x20b6036834a9057 0xc32417c28f0d2d 0xe141864831875a) (w 0x20d61b983da9067 0xd2a41bc48d095d 0xfd41e948398622 0x20f616585e29077))) (q (q (w 0xeaa41fc3ad0edd 0xc32420c023004e 0x211619c8843871a 0xc323c5c06d0f15) (w 0x20fc34548478672 0x1a22424c6890806 0x1a62425c4030652 0xd4c3498705106e)) (q (w 0x2136348852b0a4a 0x1a2a3e4c5290f91 0x100c343884f9062 0xc8c19386890812) (w 0x1dcc203884e90a3 0x18fa427c2e30bf6 0xb2c198884f0f6e 0x38429485e30d32))))) (q (q (q (q (w 0x1ede33788510d22 0x1dcc427c3130755 0x186c1e880f30ea2 0x214e198832e8ea3) (w 0x1d4642880430ea2 0x4243b9884f0eb1 0x214602183d1020e 0x1a2420582e10bf5)) (q (w 0x1d463a887b710a2 0xc843dbc3690619 0xc341c683d690a3 0xc843a8885110ab) (w 0x1f5e05587d690a3 0xb8c0b483271099 0x21443b9876b0266 0x1f2434c41698ea2))) (q (q (w 0xc8c07286910392 0x20c4337863f0bc6 0x4cc17082e302c6 0x102c343868b0bf6) (w 0x5a434484090806 0x136c26241638ea2 0x1d460cf87d682d3 0xf5a0b1c34502c5)) (q (w 0xda43b743338666 0xdc43c547c98756 0xf4c3ebc34b0ede 0x1f260b187c90ee6) (w 0xdd42fd878b0695 0x1dac34583ab080e 0x1dba3e4c1630f92 0x1a2c1a5878b06da)))) (q (q (q (w 0x58c20486870806 0x1f24344840b0bf6 0x1a2420486870756 0xe1c186436d8f92) (w 0x1f261b683390756 0x1a22426c3f51061 0x1a1c3b584090ae2 0xf4a1b6c36d0f92)) (q (w 0x102434487c9870a 0x58c3b7883f0d0e 0x21141ec4851908a 0x17ec189877510af) (w 0x1a240b1861b080e 0x1dac1b6868b0806 0x1a43c3416390a2 0x17ec30d87c71096))) (q (q (w 0xf6c0b1868b080e 0x17ec3e3884b020a 0x58c30d868b080e 0x186e12684c886db) (w 0x12c21b6c83f06d9 0x21223c3c52b0a4a 0x4bc3b9436d86da 0x1e023e3c16306da)) (q (w 0x1f1c1eb876b0642 0xdb434384090d12 0x1dac1c2876e8f03 0x1f5a3c0c36d0f02) (w 0x1a2441583d3004a 0x1dcc34384090f02 0x15c40b1836d0ed6 0x1a1c20486890ed6))))))) (q (q (q (q (q (q (w 0x4b41a5402586da 0x58e2dd8010825b 0x42137c26f09dd 0x1d740c4418b8316) (w 0x16ee26c851c86db 0x13523aec19f04f9 0x149417945bb8b76 0x190c20486448ed7)) (q (w 0x14cc2a086988ee7 0x4cc021834a8f03 0xe4c26847c780d2 0x20ae1b783d70faf) (w 0x97425f85470311 0x2126294839c8a8f 0xf4c425c3dd0825 0xccc1ed485186e6))) (q (q (w 0x2166222842a8667 0xbba42dc2c30559 0x14fc296485d8a76 0x218611d84ba90bf) (w 0x140424c848d08e5 0x218e07683cc88e7 0xc32432c3bb0619 0xd6418648678772)) (q (w 0xc3419d848490d3 0x2a41cf44858e42 0x164c09c85b690d7 0x21be18883aa90db) (w 0x21c628183e30799 0x135222ac4550955 0x14bc32a47e18fc2 0x21d6058839e90e7)))) (q (q (q (w 0x19521f2c3e50825 0x112243bc52d0a06 0xf8c209487988be 0x21f61f8841290f7) (w 0x14b22bac5750611 0x69443c487f8a0a 0x21da0d2c197092e 0x1d2431f48778e0e)) (q (w 0x21de201887690f3 0x1042440c5030a59 0xb0c31e488387c6 0x51c20b48858c7e) (w 0x222614784f8910f 0x1cea445c3b90c8d 0xe3c268488d83b2 0xab223dc47b111f))) (q (q (w 0x2202072c2cb01ca 0x20c432388918806 0x1dcc29648938616 0x191444986450a06) (w 0x2256076885a9127 0x213c189801d0695 0x1d241708884912f 0x220c32348858bea)) (q (w 0x224c295870706a6 0xf4a449c6550c8a 0x11ec4498899871a 0x224e213888e88f7) (w 0x219c323447b88f6 0x222a44dc64f0a7a 0x21cc32986550a66 0x14c4296447b88f6))))) (q (q (q (q (w 0x227622884aa9117 0x11ec44fc33b0619 0x228616182aa88f7 0x18ea451c0ed0795) (w 0xcec41948899112 0x2274223447b88f6 0x229618a844e913b 0x1c7e223871f089d)) (q (w 0x220a453c0ed055d 0x1c1c44048a98806 0x51c0ae88789157 0x205c09e8850915b) (w 0x184c44b87750bea 0xf4c1fd85dd081e 0x21dc3228333064a 0xecc3234775861a))) (q (q (w 0x3b415847758eea 0x14c432a48518c7a 0x22be456859a90ef 0x22ae32184051155) (w 0xc94458c33907a5 0xc3445588b38c8a 0x22d63b786469157 0x193c43b87751156)) (q (w 0x20ee192883a8eeb 0x22423bac7750ca9 0x224632386530a6e 0x76c26a819509dd) (w 0x10400881090126 0x121c44886450666 0x11ec3098323112e 0xc941e94891861a)))) (q (q (q (w 0x1c1c448864e9157 0x99c27748918eea 0x222245bc4d109ae 0x193c32984530a6e) (w 0x22441da85bd0c96 0x14dc44148898eea 0x22d432184090ca6 0x22cc44487750c9e)) (q (w 0x14dc2794775861a 0x1dd432a488988a6 0x50c0ad88788eeb 0x1d043ba48798826) (w 0x19541f188788eeb 0xc2c44d83bd0b7a 0x166c456841490f3 0xf1c3b9887906ae))) (q (q (w 0x191c32a853307c6 0x2246058827890f3 0xc2c1d7886710f1 0x42c1ed48798eea) (w 0x191419388989137 0x218a43cc77510f2 0xe3c3ba48638a22 0x70c15988509133)) (q (w 0x22141554851848e 0x70c15988510c7a 0x1c1a428c503048e 0x220c323888106a6) (w 0xe3432a871d0c8a 0x65412b48b38eea 0xacc020809303b6 0xace193848707b6)))))) (q (q (q (q (q (w 0x191a45ac14d0ffd 0x19143b98403075a 0x226426a88b30566 0xace3ba847b0c26) (w 0xaca309c1c30555 0xace43c865310e6 0xaca1f9c3f30e39 0x214432a47759126)) (q (w 0x1dd418683250c8a 0x1e3421384d70902 0x1952159c47b0566 0xbca3bac6470a66) (w 0x61c2144851850e 0x6a60c081a88853 0x76a216c1870859 0x60c0ee41db8306))) (q (q (w 0x6ae0c081aa83bb 0x96212dc18504b5 0x61412b4259830a 0x209e173882684af) (w 0x1c23b1c7630e69 0x5ec0e5407180d2 0x138621a84e08397 0x73238bc5410e2d)) (q (w 0x10d427141cd82f6 0x137e21a84de89c7 0x123a127c17d049d 0xc141b3448f8866) (w 0x6860bc81a086cf 0x1082211c17f0845 0x5fc212442182fe 0x1da63b48784884b)))) (q (q (q (w 0x15123b3c7670f09 0x100c43848798a72 0x224e29e841690e3 0xf222a3c4350a8d) (w 0x150420948998a06 0x216e282885a9167 0xf2a45cc40310f5 0x14ec20b48bb8806)) (q (w 0x69600481a4917b 0x622001c5490005 0x15540c445498aa6 0x15562ab81888aa7) (w 0xc220c4c5590311 0x161425243098ae6 0x155e2c7857c894b 0x15822acc58f0ab9))) (q (q (w 0x16442a9455d8b1e 0x15562c685548aa7 0xc220c4c5870311 0x15ec2a843098b0e) (w 0x15862b785648aa3 0xa2b2c56f0acd 0x60400840038ade 0x63e0c780108303)) (q (w 0x420c3c1870021 0x61400841838306 0x6360c68010830b 0x422b3c61d0021) (w 0x18ac008456f8be6 0x15ee31980108ae7 0x422bec6310021 0x18d400845858bb6))))) (q (q (q (q (w 0x163631680108b0f 0x65a008c5990021 0x340cb40098012 0x3e0078196801b) (w 0x10820cbc3070845 0xc1c2124421860e 0x65e21781968847 0x108a210c42f0841)) (q (w 0x14d439e4423885e 0x5f60be8546884b 0x1cfa217c40b10c5 0x14cc45c4547893a) (w 0x164620688748b1f 0x1dba2ccc8330565 0x193a2ccc5990616 0x13421acc87706b2))) (q (q (w 0x240c245db8852 0x116c1b645f3801a 0xb0c178436d88b2 0x116e439865288b3) (w 0x1f5a30ec0b10739 0xe2426b462b870e 0xd4c3d6462d89a6 0xbba319c8810c63)) (q (w 0x18cc32a46358522 0x11cc32746338b32 0x19541a9873d8c9a 0x18cc32283d3063a) (w 0x10742cc830d071a 0xc341c2830d111e 0xdbc1b587728b33 0x18f43f388b48c67)))) (q (q (q (w 0x3cc170863f0bba 0x16f432983d705ba 0xeec43387730f32 0xe342cc8633075a) (w 0xb0c31a4599861a 0x18d616782f08c67 0x14b239fc36309a9 0xaec42e47d78a1e)) (q (w 0x3841b183d68fcf 0x16661a685989067 0x166418683b908b5 0x14b21acc59906b2) (w 0x29c40a45998a12 0x21ce0f6849690c7 0x18ea43ac4810912 0x16f432a84db0a8a))) (q (q (w 0xc9c1ec48778776 0x22d626d8888911f 0xc3245fc30f0fe9 0xd64328865310ee) (w 0x21de0ab82f28ca7 0x194a460c2c310b9 0xc9c43a465390ce 0x230e0cc844890eb)) (q (w 0x123a462c41d0995 0x108426345818b02 0x232621388b6918f 0xf62465c4270901) (w 0xdbc15948cd81e6 0xc9424042b3861a 0xb4c00648cf8922 0x234e0a482ee91a3)))))))) (q (q (q (q (q (q (q (w 0x2356085832d07b1 0x232a46bc4d91111 0x99c12b447b88f6 0x1d7e3af844c91b3) (w 0xdfa46dc09d0131 0x20ec46ec3d9012a 0x20ee18583f5064a 0xc3246fc3bd0619)) (q (w 0x21ca1fdc3fb07f2 0x21ce2408489067e 0x158e2aa85630395 0x93415688330995) (w 0x2214170863d0c76 0xbac13b463d8bea 0x18fc31d84c10332 0xb7431e84490a36))) (q (q (w 0x6a2175c5f5110a 0x9e2248447004e 0xc32260c4910901 0x1040ed463d875e) (w 0x20ce46e83d28c7f 0x194a442c0f707ad 0x3b443846538616 0xcfc19a83d291bb)) (q (w 0x1c741c2883291c3 0x2396248830c91c7 0xc7a473c311088d 0xd941cd431f806e) (w 0x23ae1c2871c91d3 0x1c720f6c1ed03b5 0xf621c4c3930712 0xe3447548ed87f6)))) (q (q (q (w 0x130619184c091d7 0x1e0a477c01f0351 0xc9c23d478389b6 0x23c627284d088f7) (w 0xf6a159c3510565 0x176a479c3790212 0x191a2edc38f070a 0x98c12b48f58822)) (q (w 0x218622f886091ef 0x1cf423a8455063d 0x13fc3208649083e 0x1934327848d0f5a) (w 0x23e618a834a863f 0xc3247dc4170c8d 0x23fe1a788fd91d6 0x1132442c3791109))) (q (q (w 0x2344374901862a 0x2c44244903812a 0xc3c2c886429093 0x114422382eb11ce) (w 0x1eb424684ab095e 0xc34475864d085a 0x22b42cd863b06a2 0xf8c32288fb07ba)) (q (w 0x194427f864711ea 0xc7a175c64f0caa 0xbac186864b11d6 0x22b42cd835706a2) (w 0x19141f783ed11f6 0x191c47a865507c6 0x107444e42eb8ca2 0xf4c18e83430e7a))))) (q (q (q (q (w 0x166c1a8830d06de 0x1eb41ee88fb115a 0x191423d864d091a 0xbac32388f507c6) (w 0x22ba18fc6550c9e 0x191c47d831f06ae 0x77c2b28228863f 0x115423b84570aea)) (q (w 0x17d40a484ab095e 0xf4c1eb831d01e6 0xc34280848d06de 0x166c15983510c9a) (w 0xfbc1f686410c92 0xfc42ee82eb11f6 0x191c32a83e30c8a 0x127c32788f507ba))) (q (q (w 0x22b42cd82b30c9a 0xf8c32282eb11f6 0x192c32388f50caa 0x22b42cd8357063e) (w 0xe72114c64711f6 0xd9439242b386ca 0xc7e077813285d7 0x8a611486530edd)) (q (w 0x20ca1f6c0a90565 0xe3c27e43ef87ea 0x115e1a6886688ab 0x8a422d82290eea) (w 0x116e1c784ec8453 0x107421f447789fa 0xcde19b805288f7 0x1c7a276c4510961)))) (q (q (q (w 0x212c1ec4565884e 0x166e1f188b28aeb 0x18522eec1d7090d 0x70c10245f581de) (w 0x192e1f888b28c93 0xdd41d5834907b5 0x193e148866a8c9b 0xcba329c4270911)) (q (w 0xd2a197c34b06a2 0x1956427831307a2 0x213c18983850e65 0x1cf624c88368e4b) (w 0x105a2fac0f10be9 0x141432b4775880a 0x1f4e28087d2906f 0xc32425c21d05e1))) (q (q (w 0x18521fec3ff07fa 0x224a1ffc00f001a 0x22762ce8893828e 0x13421ffc00907fd) (w 0x17da456c38f070a 0x1c5c32c48af85c6 0x196438b85f691eb 0x19b247dc2db05c6)) (q (w 0x86c22c48839106 0x1964336815d120b 0xb8416e863b0cae 0xd5c330859d05c6) (w 0x18ea483c52306a6 0x199c24e890985c6 0x221c2ce4907920e 0x22b2486c3571217)))))) (q (q (q (q (q (w 0x2274333490f884e 0x14ac186834f06a2 0x18ea44ec9070bee 0x1854333806f093a) (w 0xc3401e8095069e 0xc9c38e83d90e66 0x1982488c84511d6 0x19a244ec76f113a)) (q (w 0x2a4331890f0566 0x199c32e85bf0936 0x14ac1a983ad0776 0x18ec16d88f4875b) (w 0xeb43308667093a 0x17dc488865f113a 0xeb4330890d120e 0x17dc488865f113a))) (q (q (w 0xeb62958523120e 0x19842958523110d 0x199c1ab859d06a6 0x22bc1d686650932) (w 0xeb433284a10c76 0x221e035834a875b 0xd3c18683850f35 0x109c242489d908a)) (q (w 0x75c475871d06fe 0x126433186650622 0x211444e86670936 0x19a2242c00b075a) (w 0x14ac21388af91d2 0xeb4188865d061e 0x198c33281d70912 0x197c333849b0932)))) (q (q (q (w 0x148c4414485890a 0x1982441c65f0a56 0xd0c242835311f6 0x23a432f4485875a) (w 0x14ac48788ae91eb 0x197c33183ad061e 0x19741a7830d11d6 0x199433186670622)) (q (w 0x18ec25084a3093a 0xeb2242c3ad090a 0x1972175c52b05d6 0xbac32e48af91d2) (w 0x126c1a7866685d7 0x20cc47a48e98cc6 0x211419d88cb0cd2 0xc8c47483110cba))) (q (q (w 0xeb4187852b0616 0x23ac175865e91d3 0xbae33488e9061a 0x19b432c86330cad) (w 0x50c31d82db05be 0x19842df866b0946 0x20c43b0863d0cc6 0xeb429182eb0622)) (q (w 0x128c48442eb91d2 0x22bc1d683110cc6 0x14ac33482eb0bee 0x23ac32f83ad061e) (w 0x16fa175c8e9061a 0x20c4432865d10d6 0x18ce1d6830f0a56 0x196432b82471129))))) (q (q (q (q (w 0xb6c16f84d50bee 0xe141c7852705c6 0x128c31d866d061a 0x197c175890f0cc6) (w 0xbae474830d11d6 0xc3231dc4bd10b1 0x18cc2fb43ef87de 0xe341c283d70202)) (q (w 0x198c18a8615061a 0x199424283ad093e 0xde41e9463385d6 0xc2c19083f507de) (w 0xc5430a83110c66 0xbac332849f0cc6 0x19b21f7c485075a 0x177c1fac13d10fa))) (q (q (w 0xf5c08080f70bee 0xc5430a852b0a46 0xbac332849f0cc6 0xeb41f78661090a) (w 0xfbe190830d070a 0x18ce1ec809507a5 0x198c18a861507de 0xeb41758665093e)) (q (w 0x19844418845090a 0x199424c866706a6 0xee443442eb85d6 0xfbe1ad8864875b) (w 0xffa242c5410a59 0x49242cc2d505a6 0x14a044c1230112 0x7d608f812103ea)))) (q (q (q (w 0x21ae149829907fd 0x1624127850509c1 0xbba270c25d0ada 0xb04301813b0a4a) (w 0x42433b80f70bce 0xedc2e5456d8e6a 0x15b42c4c2870efe 0x15b64038785004a)) (q (w 0x1b52441c5290559 0xb2c441824d0b76 0xc8431983dd0db2 0x24c07085290a4a) (w 0x3dc2f3878506ea 0x16ee39a81090cee 0x13543f782db102d 0xc34475838f1036))) (q (q (w 0x424070856d0b76 0x1e1439a83750126 0x1f3443c456d900e 0x1d84401863d0c1e) (w 0x101c3c287350642 0x134426c88788b77 0x10dc21485bb0c1a 0x18f430783d10ffa)) (q (w 0x1cd419087611006 0x1d7a2ddc4070f0a 0x240c18886271082 0x200c14785bb0c0e) (w 0xf4431e87610c1e 0x1e1429283210652 0x182a2ddc4070e6a 0xc34228834f0ff6))))))) (q (q (q (q (q (q (w 0xda42268597102e 0x225c00f806300de 0xc441a5803d0c4e 0x101c39a87851206) (w 0x1fbe44f84808ebf 0x87c103819f100d 0x165c40b834f0c16 0x154031806f061a)) (q (w 0x1d7c3d3852b0696 0x101c189884f06d2 0x17623fdc7850e6a 0x1fec1ec484182a6) (w 0x1fee3018735108a 0xf5c2ddc5bb100d 0xf5404686269107 0x23a63e68888915f))) (q (q (w 0x11e247ac3d30e69 0x225c45748fb883a 0x220c457c7350f0a 0xeac3018735108a) (w 0xf41ea48838f0a 0x241e194834b108a 0x22ba441c7351106 0x211447a48af908a)) (q (w 0x1312441c8830686 0x189a262c5290f9a 0x1d0247ac06b00de 0x1e1439a888306d2) (w 0x243600e87fa9213 0x176416583f10fa5 0x189c08580fb0bf2 0xce41ec83a50ff6)))) (q (q (q (w 0x180c292863d0642 0x1e1439a83750c22 0x242440d84c50c16 0x1cd41b9860d0f52) (w 0x131644183630f0a 0xdcc1b4842b0fdd 0x1ea63fe87350f0a 0x1cd43fdc8450e39)) (q (w 0x13143d487fa9107 0x13ca262c4370e6a 0x114431e860f0f9a 0x1494306842d088e) (w 0x1e1426286070622 0x13ce39a83210ffa 0x13cc1b985bb10a9 0x1e1430187350642))) (q (q (w 0x189c1ba83d489e7 0xd2c39a801f108a 0x13cc3af87850622 0x16ee30184c50c0e) (w 0x1fec48683750c4d 0xd2c2dd844f085a 0x181c3af88350622 0x1cd42798603098a)) (q (w 0x211c1ec45bb8f0a 0x13cc39a86030ebe 0x241a279c4c50c0e 0xc442dd84f306d2) (w 0x1cd43c284c50c0e 0x13ce3f1844e898b 0xa3c27987e10859 0xe3c1d788030dae))))) (q (q (q (q (w 0x201c05287fb0762 0x1cd426284070622 0x22ba279c78510de 0x241c279830d0642) (w 0x1cd43c2831110de 0x241c45783aa89e7 0x19da2ddc7350f0a 0x67c126881705be)) (q (w 0x13cc3d3827b04f2 0x18f436b828f014a 0x1d8440183ab100e 0x101c39a85bb0642) (w 0x101c36a8785098a 0x740c245bb898a 0x22b426b8733011e 0xeac21489070b76))) (q (q (w 0x13cc39a87850ff6 0x1d7e19088b08b77 0x220c2ed47a78e6a 0x13ce27987a7061a) (w 0xf5a2edc1c908f1 0x101c39a838d0ada 0x16ec1898627098a 0xfe43e8456d8f0a)) (q (w 0xebc3c243f987ba 0x1cd429283f8875f 0x1e6c26d84c5080e 0x226c33b83af0dae) (w 0x1cd42b683290db2 0x131420384f30daa 0xebc3af830c875f 0x101c36c43af8e6a)))) (q (q (q (w 0x1fbc40d873d098a 0xdcc29284370856 0x1bc031870307a2 0x1ccc1ba803d0c4e) (w 0x1e141d1873506d2 0xfe62628407075e 0xfe436784ed0899 0x1bc00f80630e06)) (q (w 0x1494399803d0c4e 0xdd426284070a56 0x1e141d1873506d2 0x1ff41ec43f9875e) (w 0x14ac10344ed8e6a 0xdd447a873289e7 0x1e141d1873506d2 0x1cf436c456d875e))) (q (q (w 0xfe42ad87348b77 0x206c29285ba8ebf 0x15b438183f909da 0x189c03184c5080e) (w 0x1cd41d783750ebe 0x1cd41b487330f0a 0xfe61d787850746 0x101c1fc87410da5)) (q (w 0x1e141d78369098a 0xbba1d7c8450e6a 0xb041fcc525050e 0x13b61438278898b) (w 0x15b626b88d909a1 0x135a2ddc7db0049 0x189e1b984d104ce 0xdcc313825709ad)))))) (q (q (q (q (q (w 0x1c0e19988548c4f 0x9f239ac22708b1 0x1494428475f8332 0x1e9e17183ae8f0b) (w 0x189605f80bd0c49 0x111c22781b90351 0x1b1c12688c50f53 0x1ccc3b1806d06ee)) (q (w 0x14a44378363070a 0x1cc418887a7075e 0x176c36147d18cbe 0xd2c20e831d0656) (w 0x2fc31281310f52 0xc4417086750fa2 0x1cc41d785290a56 0x169a312c7a70c8a))) (q (q (w 0x87410d86c506ae 0x114c10e87868fa3 0xedc36487410d8a 0x1f443b547e18762) (w 0x1f842e4815b050e 0x1f8632f82dd004a 0xeba3f1c0f10265 0x191435e87310fc2)) (q (w 0x189631288210f4e 0x1c3a3f0c2dd075d 0x154279470f82a2 0xebc03285a90436) (w 0x100c32387e1004a 0x1b52279c7a70c4a 0x10741b183771012 0x1b3c18887a910de)))) (q (q (q (w 0x191c29484f3033e 0xb8433b86610f4e 0x2f400386250806 0x1982279c731075e) (w 0x149417645898b12 0xd5c2d442ed8582 0x87410d86d30fdf 0x179c2c482ed0ff7)) (q (w 0x2f4279813301de 0x943d386470e62 0xebc17086770fc2 0x213a176c6250806) (w 0x16243b544f3870a 0x1d6c07885e702a2 0x16a41a7830d09e6 0x1f8401287fb06ae))) (q (q (w 0xebc09987a70c8e 0x189420182ed0ec6 0x5342e544f38e62 0x1c342c483b70ed6) (w 0x1fec07885e70f0e 0x1d8c09987e1004a 0x191c21b873105da 0x13cc36983af0f4e)) (q (w 0x1b3a279c6250806 0x1d6c3e384f30622 0x100c39883af0e4a 0x13ce17687630c4a) (w 0x20822c4c1571049 0x1e9c32383110fd6 0x2e42e58287014a 0x1f84012873109e6))))) (q (q (q (q (w 0x189420183af0cc2 0x1b3c47d87a88ed7 0x1b440e4827b033e 0x1dac1a5831d0656) (w 0x2e43ad85cb050e 0x1d8c27980a5017e 0xb84330867705da 0x100c32387e1004a)) (q (w 0x14a429587310c4a 0x11e2176c7a7075e 0x14ac032834b063a 0x16a223cc3af0a52) (w 0x113c20e847910ee 0x1e9c32387fb0a4a 0x30c046885689e7 0x30e18a83110686))) (q (q (w 0x1b44193812d10ad 0xbb41d780c309e6 0x1b447c40c3818e 0x215c08281010eb6) (w 0x1f62096c3af064e 0xd1c0998625820a 0xebc06184f3062a 0x30e176812d0da2)) (q (w 0xc541a1862510ad 0x1d6a279c2ed075e 0xd1409980b70166 0xbb41d788570652) (w 0x19dc38785e6868b 0xebc292810701e6 0x172c14380c28ec7 0x11e42d48763068a)))) (q (q (q (w 0x1b44279844f083a 0xbb40cf86cf025a 0x1e9c32387fb0332 0x72417086768187) (w 0xebc061812d0da2 0x19840cf86cf05da 0xbc2061c7a70c8e 0x23ac368412d8a4a)) (q (w 0x80c3d386470392 0x5442d48351061a 0x179c16087fb025a 0x14ac08380f30cee) (w 0x1e9c32382ed075e 0xd142e540c38186 0x30e0618661050e 0x1fec06184250db1))) (q (q (w 0xb8433b87a70c8e 0x7b424040c3875e 0xb74345412d8912 0x58a061c3af0186) (w 0x113a0f6c5c7017a 0x1ee400843458622 0x1b4032806900e2 0x4c41d74071875e)) (q (w 0x11e61db85868263 0x30c0ae80710512 0x1b43b380650022 0x92279c3af00d2) (w 0x1854279876385ba 0x58c1d7806d00d2 0x13ce1d7806d00d2 0x1aec10d852508b1))))))))) (q (q (q (q (q (q (q (q (w 0xc8442b4767804a 0x1e240ae87668ed7 0x9432687690b4a 0x13cc08082dd05c2) (w 0x194061840505da 0x1f0a279c131075e 0x169432e80250fe2 0x40432682dd0ed2)) (q (w 0x194061840505da 0x13cc0638131075e 0x9414380708263 0x1b403482dd0c2a) (w 0x4c40088159075e 0x1a4032806d09e6 0x58a038c0c3075e 0x4c6143828908f2))) (q (q (w 0x161409881550ffd 0x30c32a86150c2e 0x4cc08280f305c2 0x1c416e802505da) (w 0x119427e4131875e 0x64c138834f02c7 0x37c1de88df0146 0x237a00dc3150036)) (q (w 0x1fc400d834b0662 0x3cc16e827f0efa 0xbb409981050e96 0xebc06184050cba) (w 0x1e242f281550ffe 0xb8407980250262 0xbb41d7813305ba 0x6e03880c3080a)))) (q (q (q (w 0xebc17084c50f11 0xebc3b180c3029e 0x48415d83f88147 0xfec18683d70716) (w 0xb743b5802502b6 0x171c05185e501e6 0x101417683af016e 0x41442b40a38186)) (q (w 0x28c32e41318652 0xbb41d781310e96 0x28e00d80c3080a 0x18540cf82dd0b75) (w 0x6040c3844f0ae6 0xfec2c241818262 0x185c1eb815b098a 0xb74170812f004a))) (q (q (w 0x7b405281810752 0x4c430a84050172 0x2fc09887a5017e 0x1e9c1d7801b0146) (w 0x1aea00dc0c305da 0x56c1fc80a38586 0x943c4865d0b8e 0xb7417080bd0166)) (q (w 0x1c400d81010266 0x30c20282ed075e 0x1c618887a88037 0x30e00d8129075d) (w 0x121a097c21f0b3d 0x215a098c31d0916 0x15742a441818652 0x9c610e885083db))))) (q (q (q (q (w 0xd82176c451087d 0x100c2d3438b8672 0x100c2e443a98b52 0x100c32243f98b96) (w 0x100c32f44798c8e 0x1e9c23c44c58cc2 0x20e43a2886e88f3 0xe141d1873289e7)) (q (w 0x9416187768abb 0xebc170876505ba 0xea40b283f88b77 0xbc4177821b050e) (w 0x11e400d81350a4a 0x16ec1d782dd004a 0x107c21f43a9898a 0x11e6188844c87f3))) (q (q (w 0x30c1d4855d0e05 0x72429482aa8187 0x7c010844e8753 0x15763248486898b) (w 0x30a1a4c3490259 0x30e00d83af0256 0x4ae06187a70ed9 0x30c39887f710ad)) (q (w 0xe6612683988b77 0x1b3a1bfc38706fd 0x207c3f84645833e 0x149417882ef0436) (w 0x94095801b026a 0x30c1d7865d05ba 0x1e2416e80250146 0x28e06183af05c2)))) (q (q (q (w 0x14ac18688fb1055 0x215c190831d0a52 0x4a42dd86d10392 0x28c20287310036) (w 0xebc17087890256 0xea436846478186 0x4ac00d81290b76 0x1e2432386d5049a)) (q (w 0x101433080c305c2 0x13b2094c3af0146 0x179c0af85cb0156 0x1b5412681290582) (w 0x28c20286610c8e 0xb7417080250f12 0x6e061801b075e 0xaaa051c45d0891))) (q (q (w 0x6d422a40c3848e 0xaaa094c449004e 0x1e12095c249058a 0xeec3b7424982ae) (w 0x17241d7c01b0753 0x6a124c4090492 0x102412485a706aa 0x1a22124c4090fa2)) (q (w 0x10243a7824905ba 0x115610d82f08493 0x92620482490cbd 0x6a276c5250f69) (w 0xb8c3a745bb88ae 0xc32124c2490ee6 0xcd42444647915a 0xcc424046498906)))))) (q (q (q (q (q (w 0x1982323c6470676 0xb3c42546458c8a 0x168232ac5310c9b 0x1cc634585fb028e) (w 0x1bea3a2c4930905 0x242bd47658a7e 0x2430b4767801a 0x13223b4c00f001a)) (q (w 0x342b7476b86ca 0x12523b6c00f0012 0x113a24ac4bb0676 0x109c2244773884e) (w 0x16d426d85b08eef 0x1e1e20e844e8f0b 0x11d239fc4d90e7d 0xd6c1864789883a))) (q (q (w 0xcb407d83d88f4b 0x1ee624e84b08f4f 0xc323e1c54105e5 0x117425d47d18c5a) (w 0x1f861b284ca8fb3 0xf5a3f8c29b09f9 0x6c2cd47f781fa 0x109c323459b881e)) (q (w 0x1ff61f186008ff7 0xc32230c4610891 0x141430847ff921e 0x14e438048038bf2) (w 0x1a2a3cbc7970db2 0x1db23aac7810eaa 0x1db23c0c2d505a6 0x1832403c23b046a)))) (q (q (q (w 0xe3c47248178ff6 0x125240dc49509fa 0x574301481f88c6 0x49239cc7390b2e) (w 0xbfc03d8821908a 0x8cc11c83ff013e 0xbde17b82fb05fa 0xbf611d823507fd)) (q (w 0x19b21f2c13d07c9 0x14cc43f482b8a66 0x10341d9865c906b 0x70c24348558036) (w 0x177c17b890a90ef 0xf0c336853307ea 0x198416e85f70616 0x199c29984b085ef))) (q (q (w 0x13f422884b90cda 0xbec17b830d071e 0x215422b866105d6 0xbde10982dd0bee) (w 0x50c3368533082d 0xedc1d985bf0cc2 0xb742fb885505ee 0xfd629e87b885ef)) (q (w 0x12c6119823907fd 0x121a3dcc3f70e8d 0x1972198c3310676 0x215600d840d107e) (w 0x195c336852f10fd 0x215417b866b05b2 0xbde17582dd0bee 0xb2c42ac0e30559))))) (q (q (q (q (w 0x128429648838a0a 0x22c60ca87b2915f 0x185239bc4a10e6d 0x92246cc0b3016e) (w 0xec19b4249872e 0xcde39c87308077 0x1cf2398c53508b1 0x3c2f947398a62)) (q (w 0x138625f84e08be7 0x1e0a095c5050255 0x14c43e9473d8a5e 0x1876206861c8f07) (w 0x3923e9c4090565 0x14bc3da40e58a06 0x1cd629f87348f6b 0x207a325c1550c95))) (q (q (w 0x10241e7481f8322 0xfb620583ec8813 0x105a1b6c43106d9 0x14d448248f58a72) (w 0x9c629f827091f7 0x1162483c53310f9 0x14d443f44598a82 0x242e29f87289213)) (q (w 0x243631684ef09a5 0x244600280070219 0x215a1f5c3eb0e79 0xb2c39e4913864e) (w 0x245e0a785e2922b 0x76a48cc4670891 0x246e2418481008a 0x232c02281e903b5)))) (q (q (q (w 0xd94204478d8f1a 0x120c32484968813 0x3400785868907 0xcac3ee45878012) (w 0x136c35d491d800a 0x11f425d491f8d6e 0x34007818688fb 0x136c37b49218012)) (q (w 0x136c33549238df6 0x23e603788f8924b 0x226a493c32b0911 0x87c2cb432d865a) (w 0xf2c39f851c9137 0x1cfe24d86068797 0x1822494c5030a39 0x1404495c60d0ff6))) (q (q (w 0x13fc263492d89fe 0x1fc414a8920925f 0x4a418647f189fa 0xb3c22a412988ba) (w 0xf6407082b09263 0x34004858c9267 0x12843724935801e 0x117401349378946)) (q (w 0x24ee02b82069273 0x12ea49ec50b0f75 0x2ac3e9493f85f6 0x171c408865c9283) (w 0x142c283867a9287 0x2c405385c6928b 0x252629c852c928f 0x3400780090eb5))))))) (q (q (q (q (q (q (w 0x48401c80529297 0x2a432e494d824a 0x16a2054c9470b7e 0x424a7c13f0286) (w 0x242b94951801a 0x1d9a006c00d001e 0x67c3754767801e 0xdcc38149538cd6)) (q (w 0x255e058827a92ab 0x2566143814105dd 0xd0608e83410241 0xc324adc38f09d5) (w 0xd9430d495d8982 0x13a627487408c37 0x13a4275842712b9 0x148c254851a92bb))) (q (q (w 0x20a438286928953 0x6ee0dd82428e0b 0x181a121c00b04ad 0x112a414c5cd0282) (w 0x15c2ff444b834e 0x258628984f492bf 0x80c10380330399 0x7360d388a48067)) (q (w 0x80e14682830a95 0x223a141c0490239 0x247c3e2488f81fa 0x1f1635d85050d6e) (w 0x150a452c3270c65 0x117427e40e981d2 0x258e0a48416923f 0x11824b2c7d50d6d)))) (q (q (q (w 0xbba0d1c4270346 0x1602230c2c30a6a 0xe3c27745818aaa 0x25a61a986b492cf) (w 0xc7419388dd0d55 0x1ef622887bc91bb 0xc8e2488323090d 0x1ab24b5c3bf0b8d)) (q (w 0x14d41df801b12c6 0x1d3a4b1c2870b8e 0xfbc2d2496d864e 0x25c62e3814512df) (w 0x234e29a88d30d59 0x234c230814112e1 0x1df2469c5ff0586 0x1a1c32e88d312c6))) (q (q (w 0x1ab2469c6730bfe 0x171c0a4814512de 0x18b41be49638282 0xa24230437d89ae) (w 0x234e17188d292df 0x234a4b8c53110f5 0xfec38e48d385b6 0x25d607b857692e7)) (q (w 0x101e299840710f5 0xbca153c2a704f1 0xe04271487b8a7e 0x25de28582ac89c7) (w 0x1aea160c2c110a9 0x874398485591a6 0x25e61d686b491a7 0x1aea4bdc85505c9))))) (q (q (q (q (w 0x16924bec67308c2 0x1ad44be815d06ae 0x14b43568643093a 0x14d428288550efa) (w 0x6c35d86730d0e 0x109c260812892fb 0x179419388cc8253 0xf741f183f10d56)) (q (w 0x25fe1ae88de919b 0x56c0ae85c70b4a 0x1ad435988cd1166 0x2424321849d0942) (w 0x19cc00d86ad12fa 0x25ec34386bb10aa 0x1ad41af85a4919b 0x10944bdc21d0436))) (q (q (w 0x1aec34388cd0c86 0x25f63be867310aa 0x25ec212828712d5 0x197434388cd12fa) (w 0x19cc35d88550c86 0x134c4ae890c919b 0x1adc4aec4270c5a 0x25ae13c8247049a)) (q (w 0x19cc28280c312b9 0x1acc24e86b50d76 0x190c25186b10942 0x141432e896510aa) (w 0x194a061c6bb0ce6 0x1ada4aec6bb11ba 0x70c100895d1002 0x1ab4339865d0186)))) (q (q (q (w 0x128c35884a10d66 0x1f124b2c8550c86 0x80c2bf842112ba 0x259406181c3038a) (w 0x19cc32e861f0d5e 0x128435986ad0bfe 0x215432184a30d62 0xa3c4b540c38d72)) (q (w 0x19740b685c70152 0x1284359849d0d6a 0x71635c84a30d62 0x1ac421384c10ffd) (w 0x1acc24e86b50946 0x257642a86430942 0x152c2bf84210f89 0x128c250861f0d5e))) (q (q (w 0x259635d82c50592 0x9344b2819b04ed 0x1974339895d0d6e 0x30c35c88550c86) (w 0x1e3425a802684ef 0x8ec21087c5084e 0x9fc10182ff0afe 0x197430f86af04ee)) (q (w 0x1284359849d0d6a 0xaec35c84a30d62 0xb2c2f281c50592 0x23342ff86bb0186) (w 0x30e33988550c86 0x116a0e2c1ff1001 0x4a414e891f09d2 0x1aec28287d484ef)))))) (q (q (q (q (q (w 0x1acc35881290d6e 0x1ad4251865d0942 0x231a22dc643093a 0x152c48f857f09b2) (w 0x171c4a1828b04fe 0x141416482c504ee 0x1ac409486b7049a 0x187c35d865d0d66)) (q (w 0x13643f842778d5e 0x1224249841d125e 0x9dc22d81c3090e 0x4a435b824d11ba) (w 0x1acc35880c30f2a 0x127425084a30d6a 0x2154321865d0ce6 0x1aec35685ff119a))) (q (q (w 0x1aec41a86ac8187 0x30e06186730036 0x25a2073c0e701d1 0x24f2074c643093a) (w 0x21fa13bc2cb01c6 0x1ae4297885501d2 0xa2e06186730d76 0x23ac10f87390d65)) (q (w 0xd543b786b50b4a 0x190c145874f06a6 0xa2e06186bb10aa 0x116e296853112f1) (w 0x116a25ac35b10cd 0x3a414585bb0a0a 0x215433986bb0186 0x132a061c8cd05ba)))) (q (q (q (w 0x162c21084c709c6 0x3a62a4854b0aae 0x202a145c0a90bfd 0x3b41e5442180ae) (w 0x215a1e5c50507c6 0x4b422dc4890082 0x1de41e544e3864e 0x121a1e5c50501da)) (q (w 0xc320f4c1e903e6 0x8dc31041f386ba 0x206c25d4237847a 0x1cbc3d586e4847b) (w 0x13a614482ee86bb 0x155e28085030d85 0x1b2230fc4ff0d8d 0x197a310c70107c6))) (q (q (w 0x86c3fc46af8b1e 0x10ee21d84ca8e5f 0xe823bcc3630c39 0x1cfa3c6c301060a) (w 0x1cfe3ce860b0ff6 0x18723e2c21b0e11 0xf8c49447d586ca 0x187e281861e8fe3)) (q (w 0x200628084ff0de1 0x7de0fb81ef0fb1 0x1bfa405c4990d89 0x187e30f86cb0a12) (w 0x19b240dc5010da1 0x14c436948358a02 0x233613886f690ab 0x193e3f2864f0b7d))))) (q (q (q (q (w 0x20be3f2882f0b85 0xe5c05480ab0b71 0x7460e8874491bb 0x1ca2407c4a3101d) (w 0xa242ce49298512 0xf8c2d3492f8b66 0x1ff430849438b6a 0x17ac16786fa8ffb)) (q (w 0x259627f86b692bb 0x13a62fb84e90c1d 0x93413e82010561 0x2140be49698162) (w 0x1dae293876a82fb 0x1b2a4b5c92b0c0d 0x2c432f49798a0a 0x5243e1497b8d56))) (q (q (w 0x145e28b885c8f87 0x2024bec1ff04f5 0x1ca44ae4981805a 0x3c4a8472985de) (w 0x99c2f949518012 0x14003810e84cf 0x1c1c21387ac9307 0x1bec282867c930b)) (q (w 0x25e62888978930f 0x212a494c53b1251 0xb406f484b8a7e 0x5540ae85949313) (w 0x1bec28086ee9317 0x1b2c28686f4931b 0x140c362450d8aae 0x211408f45578df6)))) (q (q (q (w 0x26460508124931f 0x13f24c9c24d0fc1 0x1f4c344499589ce 0x266609e85e2932f) (w 0x17824cdc50b0cdd 0x141c37a499d827a 0x267e11a89208a0f 0x2686340850f0de5)) (q (w 0x268e304850f0bf1 0x269609e81470b29 0x182a48cc1a91231 0x141433d489b9136) (w 0x26a60a3859e934f 0x26ae28785010d05 0x26b629e85330df5 0x26be32b850f0cc9))) (q (q (w 0x26c630485010c21 0x21064d288410b2d 0x1832097c12f0cf9 0x25e43a949a58a16) (w 0x1da428286388ea7 0x142c28286fe8ed3 0x1a0c27f867e92f3 0x140c2d349b392f2)) (q (w 0x26de28186c0936b 0x179a4dac9b50b69 0x144433f49b98272 0x50c2e149bb8a12) (w 0x142c36349bd8292 0x16e24ddc9bb0cea 0x16da4dfc14902b6 0x17624e0c143027a)))))))) (q (q (q (q (q (q (q (w 0x53e4e085b9029e 0x27060a381590b71 0x27042cb81430b25 0x5bc11982fe9383) (w 0x271616987669387 0x4b24d3c9ab134d 0x141c37f49c7864e 0x269c37a45079002)) (q (w 0x22b445b48019356 0x269e16a89c2916f 0x26ae34180ed0d95 0x1c7a468c2d511a1) (w 0x72437a471f8622 0x5bc17f49c38d06 0x76424449c985a2 0x273618887329397))) (q (q (w 0x12520b7c16f0241 0x273e0c8823b08be 0x27460b688d105fd 0x141c46a837f0659) (w 0x60c244432d8c3e 0x274e27f86ba91ab 0x1c124eac10512a9 0x100c4b8470583f6)) (q (w 0xcb6005832c92e3 0x186a3e5c5050f95 0x143c457461b8a12 0x16062198580915f) (w 0x11521f2c40307c9 0x5143854455828a 0x1426284899293af 0x1fc229cc53909ed)))) (q (q (q (w 0x100c15947f18a66 0x104e29184128567 0xf2a499c50b1265 0xcb44d943cb8806) (w 0x100e29d872e865b 0xf2a202c4050825 0x79415543cb8a66 0x167c28885a683cb)) (q (w 0xfae16583ea8827 0x16e2397c13f0b29 0x4dc2f5486d90da 0xb4c17f49938c16) (w 0x21b409b872e93b3 0xeee1dd88688e5f 0x1ba2434c78d0d35 0x1bb2374c6f1093e))) (q (q (w 0x180a4edc6f5093e 0x26e642085a91372 0x19e248ec06b1239 0x1b0a4eec67b093e) (w 0x17424efc6c1093e 0x13fc37d49939326 0x278e27f870093c3 0xf4a4f2c1370bcd)) (q (w 0x144436049e786e6 0x52c2cb49e98cf2 0x52e397886d0bb2 0x1cbe33e849b0cf1) (w 0x21b6369849b0d9d 0x1c724d2c9a50bf1 0x19f24f5c36307ba 0x142c34049ed8a16))))) (q (q (q (q (w 0x19dc28786d093df 0x27ce11c82fe93e3 0x27d637c849b0dd5 0x242a4fbc1830905) (w 0x26fc2fd49f98522 0x5642d049fb937a 0x19bc0ad85c082b3 0x27fe1c984d493fb)) (q (w 0x170a141c16b0505 0x5ac06f415982b2 0x26642fd4a01813a 0x249e493835c9333) (w 0x1a22501c16b0239 0x1762502c66f0a22 0x26664cc81550292 0x281e34781490c0d))) (q (q (w 0x1b12504c02f01bd 0x1c02505c67d0a22 0x1a42506c6810a0a 0x2432507c68f093e) (w 0x6160c3818f030a 0x1aea0c7c58f0d05 0xfc42f1496592ca 0x127c3044a118d32)) (q (w 0x5dc4a64a138c0e 0x10c01e87dc942b 0x24c04a84d68087 0x5740ad8592942f) (w 0x16160aa85849433 0x262c2f181530b41 0xf2e16183ca82a7 0x262e304840d0d65)))) (q (q (q (w 0x1fd409683150855 0x6a096c005064e 0x102c3084a1b9062 0x102c2dc4a1d8d96) (w 0x22d435b4a1f8b92 0x1d2c206856e916b 0x1ac420686068e97 0x1ad4206860a9443)) (q (w 0x1034474860c9447 0x102c30648e98f46 0x4142ad4a258d8e 0x226c20685a48ab7) (w 0x17e244dca23043e 0x1972339c673081a 0x22d2513c5f7081a 0x238a45aca2111d2))) (q (q (w 0xd3450d48e392da 0xa3c1cc48e98036 0x19cc206860d0b72 0x1e62206ca270186) (w 0x12ac44d84510896 0x123429585250e72 0x20643a588b51446 0x1e6c1e98343081a)) (q (w 0xd341aa8865070a 0x6c3b783531446 0x262c21687a30ee2 0x23a4471440d91d2) (w 0x103600d8457081a 0x102e2fb840b0cbd 0x14941da8545143d 0x136c205874f0036)))))) (q (q (q (q (q (w 0x28742068a250f42 0x286c3a7440b881a 0xecc205444b869a 0x102e206874f0036) (w 0x95c0ca82631299 0x135404982b5021a 0xe3c3a3879b0816 0x1dbc20d836f0722)) (q (w 0x102c00d8355069a 0xa2e46e828a8817 0x102e00d840b0895 0x102c206c4190035) (w 0x167439a86568817 0xb7420544198cda 0x5340ab85948837 0x123603481328897))) (q (q (w 0x27da255c41b0049 0xb840614525831a 0x19ce170840a8a57 0x61c29247358186) (w 0x1d2e32782f28a4b 0x207a3a7c2870e15 0x24e422e84490366 0x9441785888ee3)) (q (w 0x31c32788248f33 0x23a439a47a182ae 0x40c2be47358492 0x89c39c40ff81fe) (w 0x16c42c485d28207 0x16cc2c485d48f47 0x13b63d1864f09da 0x102c0e482e306b1)))) (q (q (q (w 0x17ac16582af0036 0x38408380f30cfa 0x1bbc294836f07ae 0x10341a6830d0f26) (w 0x6c1a9840b0e6a 0x102c144876286b3 0x14a600d83530cce 0xe643b1c2e10cf9)) (q (w 0x1e4c1ac86f70a52 0x1be447486b50816 0xd6600d83530cce 0x164a1ccc0ab1029) (w 0x1f7c2cf41038206 0x3cc08185890896 0x6c1aa836f07ae 0x6c1a6830d0816))) (q (q (w 0x16b43d085ce8207 0x6c1aa82890206 0x40e206873506b2 0x40c2ce85890b7d) (w 0xd5420d80250c9e 0x40e1d783590036 0xebc2ea841b0f31 0xd54081866b0b66)) (q (w 0x13b2081c3590036 0xd5420d80250c9e 0x219408183590036 0xd62012c01b069a) (w 0x6c1aa85b50f42 0x942eb84ab004a 0xb8400d834d10ca 0xfca012c5bb0816))))) (q (q (q (q (w 0x924081c76f06de 0x6c01288e90186 0x92447480c286b3 0xebe18a87f48493) (w 0x156c319852500da 0xc9c43a842b0ae2 0x9420583590492 0x19cc00d8353069a)) (q (w 0x9619d84808037 0x1962124c01b0a59 0x14bc37d4359905e 0x14c437c43f38a6e) (w 0x4ec2ca440b8a5e 0x6c451440d828a 0x112e22c85fa8837 0x27042e5894f0c05))) (q (q (w 0x1b440a486908957 0x14a60a4868889db 0x14b62d3815d0d11 0x105229bc15d0b59) (w 0x14a430044158036 0x156e27686088a53 0x173a2c4c01b1115 0x22022cac69102b6)) (q (w 0x14dc36845bb8036 0x172c0ab85a88a6f 0x14a435e46739432 0x1cd602e858c8a53) (w 0x1a4a3ccc2270b55 0x1c023d0c5310a6a 0x165436843f387e6 0x179c09d86028b2b)))) (q (q (q (w 0x1c623d1c9990d16 0x144420d47198036 0x19cc0ac868a8fbf 0x1c0429d869882b3) (w 0x4ec34c453b8f22 0x102c1f947918bde 0x102e1c389fe87e7 0x1a621e4c01b0791)) (q (w 0x1b623b2c7a10eca 0x25223d0c9ad10aa 0x5442cb48198036 0x554369481f8bb2) (w 0x52430748258bd6 0x5242fb48558dae 0x103440f48818cc2 0xe6e00d839a881b))) (q (q (w 0xf3220bc01b082d 0x6c20843cd8036 0xe7e00d839e8823 0xe721d0c01b0741) (w 0x6c1e7439d8036 0x207e00d8898879f 0x22ca2ccc01b0b31 0x6c483488b8036)) (q (w 0x8a600d82289133 0x192a44dc01b1211 0x6c47a464b8036 0x1f5e00d87d69147) (w 0x21fa457c01b115d 0x6c3c6487f8036 0x121600d84848f1b 0x21f242fc01b10bd))))))) (q (q (q (q (q (q (w 0x6c434487d8036 0x22ce00d88bc90d3 0x224a2bac01b0ae9 0x14cc37f401b8036) (w 0x22d616e860c9127 0x64c231829b08ed 0x2a414585f688c7 0xa2e187839e8153)) (q (w 0x169223bc2db0451 0x84411448bd92be 0x238e1f186fe91bb 0x19fa474c2e30c19) (w 0xb8c11448f585c2 0x2426024811e920f 0x1a524a4c2df0451 0xb7434a494f85b6))) (q (q (w 0x25b63a186fe92bf 0x1bfa40fc31d103d 0xdd4437498b880e 0x26b639886fe9333) (w 0x1bfa4e0c4930fb1 0x4ca4fbc67f0586 0x16c407789ff80ca 0x4d40aa85ed02ba)) (q (w 0x15ea50cc1490c1a 0x104250dc06100ba 0x2840f944118a82 0x1bfc1f18410943b) (w 0x287e24e82488823 0x10443634a218dee 0x286450d813301e6 0x5542f6815d0b62)))) (q (q (q (w 0x104609a81490c1a 0x194437b849d0909 0x47c1c681f29433 0xb8c4d98a19143a) (w 0x15ec02480f105c2 0x16c420880b3016e 0x57430685d30bda 0x4d40a4815b02aa)) (q (w 0x45c40e87668823 0x287a40ec2d505a6 0x10444af453d8a7a 0x269c11c876692bf) (w 0x334067809f0102 0x8fc29e86f6819f 0x34c4e8453d8d2a 0x194429e8081005a))) (q (q (w 0x3e407d89bb129e 0x174c34a8049007a 0xa4c3b340d38b62 0x14f6067882081f3) (w 0x253e1e382d9021d 0x3f412d895b04e5 0xa4c46f894f0d8e 0x13440e82390ece)) (q (w 0x253e2f68113009e 0xbfc07cc29901f1 0x207429e804d129e 0x34c2bd801d002e) (w 0x16c42e98695011a 0x22a436340178bda 0xf041c280d387ae 0x14cc20780bb11be))))) (q (q (q (q (w 0x15ec04880d28a7b 0x46c37f85330a7a 0x3e4027804905fe 0xb6412d40d3809a) (w 0xe342758273011e 0x27c16988df02de 0x3e406982390ece 0x34e2f6804d009e)) (q (w 0xb4c3b382391301 0x34c067811d05aa 0x17c2bd40cf8bda 0x1d400e898f010e) (w 0x16c42f68017019e 0x50c0a3813d0ba6 0x1a5409a895f0c1a 0xe5442340178822))) (q (q (w 0x13416a8123023a 0x33e0508722810f 0x37c08e802d1389 0x34e04380f9019e) (w 0x27c08c89f30ecd 0x27643b3416f81f2 0x5bc06f802d00f2 0x17b404380f901a6)) (q (w 0x18340a3813d0b62 0x104434a813505ba 0x36c4104087802e 0x34e02682d5134e) (w 0xb4c08a89890ecd 0x1f406f411581f2 0xbfc11c8767013e 0x17b406980f9022a)))) (q (q (q (w 0x4d40a3813d0b62 0x21c00b84110d2a 0x5e2088695116a 0x5c2e981431169) (w 0x49200bc4110d2a 0xd5436a407d80f6 0x4fc45a4087802e 0x21e2e980870b62)) (q (w 0x21c00b83bb0da9 0x1bfc4d98588810f 0xb6c328849d05b2 0x922043c0870dee) (w 0x34e34a86ff0a6a 0x187a07cc35f0ded 0x1b5208ac5071076 0x23a20b7c0170752))) (q (q (w 0x1a540b785d30282 0x87407c425b810e 0x5c36a825b0ca2 0x5bc2e981570b62) (w 0x23d207cc0870d2a 0x174c0a0860d084a 0xa44043869502de 0x1b541ad88670dfa)) (q (w 0x174c0ab85b1002e 0x1bfc043869502de 0x3c408f401781f2 0x64c23340878092) (w 0x5be374824881f3 0x108212dc49d10bd 0x4fc2e14273893a 0x10461b283c8872b)))))) (q (q (q (q (q (w 0x2242210c36f0fd1 0xeb429d4425849a 0x170a233c7550eca 0xd62275c6591282) (w 0x3b41e743598c9e 0x14ee2338248879f 0x1b4229ec4670829 0x504428457b893e)) (q (w 0x1ba64db86ec8c9f 0x10523aac28912ad 0xf741fd85e502aa 0xb842ff47658a82) (w 0x30a3b3c9630186 0x1d9c34387e985b2 0x1d603a898e8ecf 0xfbc3568767082d))) (q (q (w 0x207606182d908ce 0x47a423c7170d59 0xb7c061485f813a 0x171e40e85c690cf) (w 0x922454c2951329 0x14042c448b58a02 0x23a62dd86aa8b13 0x92247ac21d0c9d)) (q (w 0xa1c2e3494f89fe 0xfdc31a85e48b8f 0x1ab435d85030d56 0x87412483dd082a) (w 0x190c24e87670d0e 0x193231ac7e908ce 0x3f43a3464d8ece 0x140c355864d0bca)))) (q (q (q (w 0x1a1c12480c30d76 0x1fa42338643093a 0xb6434346358c6a 0x256e24c82488c9b) (w 0x16224afc49b0491 0xb7c31a45898932 0xa2442e46358186 0x207420185a490bb)) (q (w 0x1d9c2e382f2903b 0xfec44745c78cba 0x223c45c86aa911f 0x1aec1a986ad0ece) (w 0x92425086b30186 0x18d435a88670c86 0x1aac43e85e48d57 0xd4c35687670d76))) (q (q (w 0x17964b286350d6a 0x119a355c4a10491 0x30c2f288b985b2 0x147c23583cc8bcb) (w 0x19743b3881c88d7 0x30c16f86430d0e 0x25844be8248903b 0x207405482ef0e96)) (q (w 0x1d9c17082df0c86 0x30c35d88b90cba 0x1df434386b908a2 0x1acc21381d08d73) (w 0x1d2e25184a10d62 0x191a35cc7e90d71 0x128c22885e508f6 0x1ae43ca865d033e))))) (q (q (q (q (w 0x22d4359477d8c6a 0x22e4251877d103b 0x1ae43ca80c30d76 0x1ae606189490c6a) (w 0x22d2393c4a30e4d 0x219c321877d8942 0x1acc35d80c31172 0x1ac421380268f2b)) (q (w 0x1e5443386b90bca 0x6542e38240916b 0x84c06188b90326 0x9063f4868710ce) (w 0x67c17088bd040d 0x1ad411b82130946 0x109c0d98448846f 0x1ae42f286b1116a))) (q (q (w 0x90411b41b38f2a 0x19740d980c30c6a 0x22f20d9c8670c86 0x22e440785c70a56) (w 0x108211bc65d0186 0xd7c35688e90eca 0x17fa120c8b903e6 0x1694120835f108e)) (q (w 0x1ad406182370436 0x128c35d85e50c6a 0x125211bc0c30c9a 0x64c0ca8027084e) (w 0x108621387d08483 0x22e4210877d0d65 0x108625d833b0d76 0x22e43a584931039)))) (q (q (q (w 0x12ec2f280c30d76 0x6cc35c86350d6a 0xd0c44684888a57 0x12543898427034a) (w 0xcec06184210a56 0x8dc35882410976 0x179435c81b303f6 0x190a0d9c6350d6a)) (q (w 0x6ce06181b305be 0x1c8a11bc78f0c1d 0x122c43b42418726 0x108616587cb055e) (w 0x14ea24ac8990cd9 0xcf408f452b85ce 0xb0c282851e8b4b 0x179639b86ee8b8f))) (q (q (w 0x4ee2f4813b0d21 0x17fe34082890cdd 0x18d636280ed0cf9 0x257a321c9bd0d15) (w 0x105c36a464d8a62 0xb6c233801706aa 0x1ab61a8863c8cbb 0x25b2358c3570ded)) (q (w 0x119c170867f002e 0xb7434a86690512 0xa1c4bf85d28d67 0x1cc410d85b10e86) (w 0x19a41718229002e 0xb7434a84670cfe 0xb8437f86b30dfa 0x1bdc46986fe8437)))))))))) (q (q (q (q (w 0xb8433f80170436 0xb7434a82e30452 0x1ace27986b68437 0x119c00b89f705e1) (w 0x5c4d646b985ce 0x3b448986c68d77 0x1cde10d860d01c2 0x86c30680171315)) (q (w 0x194432e85b08e97 0x197635c821d044e 0x1ae617384670d55 0x8a23b2c65d0d61) (w 0x237c37e46b98d72 0xa1c3bec2890ba6 0x29405886b28f1f 0x1e3e1a7878e8d67))) (q (q (w 0x114422e84f90df9 0x9ec0cc84498892 0x86c30686b30f1e 0x119c0b782e708ce) (w 0x1ace21686f705ce 0x119c216844902dd 0x83c334878f05ce 0x1bc435c86690d66)) (q (w 0x12220b7c65d0dee 0x842107c32b03ae 0x110c35d821308fa 0x1bfa222c42b088a) (w 0xd4c18e86d510e2 0x1cdc3fa834b0d8e 0xc3c2c886688893 0x11f610d860d0892)))) (q (w 0xec42e9828712d9 0x130423e86b7061a 0x119c3348449088a 0x5bc32e86f705ce) (w 0x222c0170cfe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,1035926881885814886),(7,98967590600851),(8,657604719695413264),(11,16241279009),(13,62128916783121),(18,129207784546506),(19,1044962122310992040),(25,737845512785097024938428432422),(29,111611974123661),(33,1035945572442398854),(56,1040455773166354566),(58,5903665253400882323599),(62,66497856851801424912351377),(67,66496823753066854013345931),(68,8117414157133615882380),(81,1121528813870399654),(84,117658348617751),(97,14362820694),(103,86321931657361),(105,1089976671128141934),(114,562999985160208413),(115,117570471193471488694116358),(116,1382812280044708729097662321852305690207780898),(122,707150362641645626),(124,136355549880501),(127,8855279415932480438384),(129,133606435201243),(138,1089994819244761211),(148,9187573055923731357870),(149,562982392705753130),(150,73148683042790293212610695),(151,8855274904080005603375),(152,129204025663563),(157,8633941003393546067999),(165,711654513233231905),(167,711654513232846881),(169,864776900026572833),(172,1008911879848984609),(177,9187577558973266985128),(180,4612235524110098907218),(183,8929278076250997276737),(190,37178785865093753489162280),(192,14698102923),(193,94018043199622),(194,1117026308049682566),(195,124804368777350),(196,14794739135668052885538),(197,92918531571846),(198,95117554827398),(199,837722863112241184),(203,194621209362531),(208,10847144907794660253702),(209,9187573052624927580329),(210,71637378225854510466957447),(212,95668787273862),(213,126455112851590),(217,1753174),(221,8855301948225745174700),(226,34760712756848120325087279),(229,10994736874783114616842),(230,127008761045127),(232,1085496717980688557),(237,837765199746654346),(238,1053937981860438154),(242,4501496479333822644269),(244,129206173704365),(246,11031603344631304355874),(249,16174973073),(250,544755278406032920444406988938),(251,1121528813870096557),(257,123617129618052973334986786),(263,129207784300683),(269,16241647730),(276,1425454),(283,136350046101534),(286,9187564043773251289260),(288,16443482257),(289,102266662445195),(292,8590934126),(295,11289920815357093109778),(299,102266662445202),(300,133053390684339),(301,67077793128495),(307,134702188298408),(311,136355885252797),(312,4169256924873861890073),(313,508932599234945041),(315,4612203964823819771933),(321,56825306493165181198278795),(325,13355376662),(337,136351858401432),(339,4538173794149170864150),(345,517967289569173526),(352,4501298320399858393117),(373,909366),(374,1049399193229869094),(379,12953460790),(382,1085473625149415478),(388,14794739153262386675778),(399,5903674262249538740366),(401,132506923409578),(406,133055269396603),(407,8634058120076220022922),(408,15772262570),(409,120410617782426),(411,1008911880251637793),(416,7564011834922329391252),(418,127008761372838),(420,71032730726999372837544074),(428,136352327991353),(430,131957100691567),(435,12470404365078758055954),(438,2454431560583041301546289728946210),(446,8966135553199758000274),(447,1089992620221554834),(452,134705946779861),(453,131956429529232),(458,7084234306634415071249),(460,4243142982560129671193),(461,5839142982),(462,5839142934),(463,5839044630),(464,47834259308566),(468,1843353),(470,16712081633),(471,1058472920723079303),(477,16175079577),(484,549489738181656650),(485,73446855664506345747865631),(486,549489738181591066),(487,4501415426636164587551),(498,576514084724531229),(501,4612231017210325721117),(502,517963990765395993),(503,15100747921),(505,16644964481),(506,508963939007463471),(508,4243246591743059877926),(509,14832853149),(510,15101304989),(511,98967590600758),(513,4464404830053214715921),(514,499952891126800416),(515,563003285842427935),(516,4501523517975896342554),(517,133605495578802),(518,711654512695713825),(520,4501523518525920698442),(521,981886983012835344),(522,70375254491168),(523,8590729248),(524,6862837375893064040480),(525,4501419935184131153951),(528,4766866423324252306434960310640666),(529,194621209395299),(530,4243142982560129671199),(532,15705358563),(533,16242229475),(534,16242262243),(535,414381198463688735),(541,36876480749339332015874098),(544,4058747620858488348719),(546,73146875063688493326549057),(549,475416732267583703443721945118),(554,4722659249833927499793),(555,2040033),(556,4612122903329330561056),(557,1058470171944501387),(560,562985691509096480),(561,1121529364297031849),(563,1572993),(565,2596457951153568316700270065582106),(569,563012083009732682),(571,1581102),(572,127558852731046),(573,1022377595532795942),(577,1080993118353195178),(578,67077592064065),(582,720663361889681547),(583,13429734148749316948012),(586,53329938087965),(594,14610325770566240092206),(596,37783433390990833471684657),(597,1008893188151312417),(600,869293696008462390),(602,16711950481),(608,132506923581645),(610,127008760782983),(623,13724918087124272185396),(624,14905523218638552064018),(625,1058470171944370350),(628,74959230563730791508213790),(629,7084234334675854352448),(630,8634085138372831223839),(633,127008022642830),(643,16242262139),(644,4243192539750297198647),(646,15705260155),(651,37783470306985980824322080),(658,1080993112984207494),(660,8265123235304366096417),(661,8188182593),(662,8043645186437167136801),(667,8634085111984552419361),(668,66528238903352),(669,12885901422),(670,105559626580000),(673,14351864145614343323654),(674,576527280541982745),(675,508942495175229478),(676,14315123789751604543522),(677,15089887040847405711394),(680,3318037),(681,14499591230488700059682),(682,14647165183078376472610),(683,131956026073200),(684,3186983),(685,8634085138376321482785),(686,71335294236765365886902286),(688,3350827),(689,2150183021712667094620374800023562),(690,9150679567226556440774),(691,80273610948675),(692,3186995),(694,1094498968359354514),(695,711649014735487006),(696,15101305051),(697,1035908187906162790),(698,8080583716080498516000),(699,129207314825370),(700,3187027),(701,1053965465556934752),(702,1080944184179867760),(704,277331515939561726010775109666),(706,47153494035810483368894497),(707,1116991675178483832),(708,8389533803),(710,1053922586415644778),(711,68725987041312),(712,47833453879327),(714,8634085138375918829601),(716,70376462598235),(717,563003285842698272),(722,8117490718327281238164),(733,70377133686875),(739,4722929492202868973627),(749,36876296263881447094837295),(750,1062978718233125003),(754,72544182757539843632652302),(761,98968060395688),(762,716158662817660982),(767,9150449853946866901047),(777,770182610516664370),(778,80273610948662),(779,837749804301860922),(781,4280162589091381600311),(782,47834259185695),(783,16242131067),(784,1117012562409168989),(786,8265127720761850642528),(787,8966135553749580988562),(789,133605831188693),(790,133605831123122),(792,128657961369711),(793,120960977551507),(794,8855419042361449373723),(796,98967590600828),(797,124807925784691),(798,16711868620),(799,837765199746654363),(801,8265006119717513207839),(802,1035951066040360999),(803,16309379298),(804,129207784546474),(805,68725986828317),(806,68727664943207),(807,4722659247085215539225),(809,1094503917571096746),(810,4612194960922563051549),(814,1089973372056379457),(825,1008889889078911009),(853,70376932335663),(854,16711868561),(855,981853444753506336),(856,133050638680176),(884,126458467934310),(897,14698561690),(898,1080969473349263407),(899,131956831797359),(900,4058499894839557218321),(901,4722659247634904252433),(902,9150621011627119288416),(903,4722659249284238778385),(904,4722875425365424341009),(905,1094503917638443206),(906,70375253999647),(907,6510092319),(908,70376126898235),(909,544971292731129894),(910,129207382008018),(911,1117024664487215319),(912,1736907),(913,1736849),(914,118207567478919),(915,463901001410535466),(916,72541305137525238052282400),(917,8855419025868775497821),(918,128657491705979),(919,1080990366889271354),(920,562985691509030944),(921,14228701326),(922,70728027169676516144496746),(924,68727060914224),(925,1094477525801844870),(926,563016481593065532),(927,1094506661450473502),(928,1974484),(929,4722929468561154310176),(930,1085496717980573866),(931,14765744282),(932,12952387614),(933,133048558166107),(934,576514084791648287),(935,38688024552121536008626193),(936,4464575984431777832985),(937,14631256187),(938,4464503914743111925791),(939,80273610948732),(940,864771402066083904),(941,1008886590141939808),(942,463901001544753174),(943,91812912316438),(944,14430077081),(945,131952066560058),(946,1089973374136762433),(947,14362001441),(948,837768498281513083),(949,4280162600086766542898),(950,810742502202261534),(951,1843412),(952,9187564044875917443246),(953,1094503917571063974),(954,70375254450208),(955,1094503917638443174),(956,116004315652127),(957,517946396431925270),(958,73147538871713234040578072),(959,1117015865775882297),(960,7121294485151041167390),(961,563012083009683516),(962,1089950282781990928),(963,127006881923171),(964,8375371309099063795754),(965,864778549428609088),(966,5839020054),(968,864776898683871263),(969,15100510320),(971,16644833409),(972,8486150854381987700785),(973,120960977617035),(974,1080992564033478686),(975,85766269542459),(976,16107962497),(977,1008911880251736097),(978,15101231249),(979,1058466873409249419),(980,1040455772025503878),(981,131957099716711),(982,131957100232815),(983,1053965465556877359),(984,1053965469784858720),(985,16108069036),(986,68727597850680),(987,120410953375948),(988,123709756252314),(989,4501523500931586908186),(990,132502963200105),(991,136352328261805),(992,1035947767102824487),(993,436884901741330463),(994,4058576456033222516753),(995,891800697821118603),(996,120960977641674),(998,1116979576859156510),(999,9150639008432972570679),(1001,63228026216470),(1002,517963990765592607),(1003,70376127029307),(1004,1121528814205984944),(1005,292764214899187734),(1006,1035945575596540038),(1007,414381199000559647),(1008,4501523521824455581746),(1009,5903674262249538699403),(1010,1116976274834137143),(1011,851246854389039136),(1013,463901551636111382),(1014,4501523500381562552346),(1015,132506184318992),(1016,563013731606028348),(1017,129207784136843),(1018,129207314727054),(1019,990912328639144093),(1020,4722911454162376327200),(1021,16309379303),(1022,981871586695684126),(1023,133606435250380),(1024,15704998011),(1025,102265185591326),(1026,7084261359569871495198),(1027,8892199937224012447774),(1028,4501523521823851372599),(1029,1080983764786307162),(1030,986406529451647123),(1031,463901001410535438),(1032,252231819058208793),(1033,544965794837291033),(1034,517946396499173398),(1035,1058472916629209118),(1036,67078330368097),(1037,1053965466496622688),(1039,914299450007707730),(1040,846764701413179532),(1041,134698765328440),(1042,8855446047466539458593),(1043,1080959577744744497),(1044,8486213926217247629345),(1045,8657838134),(1046,111063963263111),(1047,1116998270905163831),(1048,15101255884),(1049,8929215044004330766538),(1050,8255266870),(1051,102262970998838),(1052,127008023068814),(1053,8929282601297611768013),(1054,7084252354570109820987),(1055,1843415),(1056,711654512695975969),(1057,1810636),(1058,221),(1060,553990588425756703),(1061,508942496047685664),(1062,123709890978007),(1063,118211594076295),(1064,4722659247085215547417),(1065,128657491845258),(1066,9150593953745940783137),(1067,14698496154),(1068,869298643206905910),(1069,562985691509047322),(1070,544971293066715168),(1071,66496823744058005826723980),(1072,1085497268072095913),(1073,4243016880121228550169),(1074,15101165721),(1076,14361845782),(1077,869296444452053046),(1078,1080990369439408224),(1079,127008023134358),(1080,563003285842771994),(1081,1080993118353596618),(1082,1080993118353580236),(1084,544999333096251417),(1085,508942495779258400),(1086,576529478289981469),(1087,70377133686843),(1088,1008893182312103969),(1089,562982392370028573),(1090,1094495670428213395),(1091,111063963394187),(1092,66528239034471),(1093,53332488495136),(1095,129207314636957),(1096,391843957598208031),(1097,133049564938337),(1098,37783433278374451018612767),(1099,118211594502279),(1100,68725986557981),(1101,68726859243579),(1102,16175030411),(1103,1941716),(1104,4612235493320014839850),(1105,8120967200),(1106,129207382007955),(1107,4501415414540529909791),(1108,1121529913448865973),(1109,1058466873409683661),(1110,16309305557),(1111,70375925309487),(1112,16108069045),(1113,66526963572768),(1115,136355751149778),(1117,4501442453732627988506),(1119,129207314268231),(1120,4612230989720387518496),(1121,127558852821031),(1122,1022384193340588082),(1123,106994436563929452900040754),(1124,9150679564477508780242),(1125,1094504467595583690),(1126,599235518769451343822939488281),(1127,1085496717980950733),(1128,869298643206905995),(1129,4612194960923368480800),(1130,8670987639219748421766),(1131,134698295500903),(1132,716156463526002742),(1133,63475173277808086433841299),(1134,792727004046802990),(1135,16711778457),(1136,130306826453197),(1137,1089933788496765019),(1138,132507057873108),(1139,127558852821207),(1141,15772377301),(1142,120410080518298),(1143,95668787273871),(1144,1121529913046376658),(1145,1094495119531794579),(1146,38689795484593007452479513),(1147,103916332540050),(1148,127007150432391),(1149,4611978784841914384401),(1150,15772377292),(1151,16175161563),(1152,127558852329607),(1153,127008022683795),(1154,38690238206452975504982033),(1155,1302574),(1156,66496823744058005491163275),(1157,508942495779250208),(1158,1117026313418735794),(1159,133606435250389),(1160,837756402579759239),(1161,15772377242),(1162,4612231017210392829981),(1163,7084252339176946802713),(1164,74962256293718159831400582),(1165,8707921672960638042284),(1166,1058472370631991435),(1167,1121530463808970936),(1168,124806650757288),(1169,1090003059340124272),(1170,1116961434917298230),(1171,8855473107551103574127),(1172,4464621008333423632416),(1173,1040418382992457758),(1174,1040418383730794526),(1175,1116971876787626000),(1176,38690238206446377428557841),(1177,66499000662499239999717418),(1178,1053941280395296874),(1179,128658296397871),(1180,9187564043226314031272),(1181,4058499894839288782865),(1182,517946946456313882),(1183,1085497268139204793),(1184,517963990765592601),(1185,981863890114289680),(1186,128655343706227),(1187,963853886832238615),(1188,1531950),(1189,1008905284121591904),(1190,544755279439118145865691332752),(1191,70377133727854),(1192,810742502202146832),(1193,1117019159478525991),(1194,133605361377434),(1195,391843957598109727),(1196,4722659249834464370713),(1197,70376932384875),(1198,1080949679992610877),(1199,70376932384871),(1203,16645005492),(1204,2474738731405440922702194254536730),(1205,711631420401696798),(1207,4612230989720387510304),(1208,563012082338586656),(1209,129207314825373),(1210,1058466323049455763),(1211,517946946456272922),(1212,16241352763),(1213,981902372550991895),(1214,4095429416182511689750),(1217,981886983952621703),(1218,1094506666081501295),(1219,131953878589552),(1222,131957099815024),(1223,720662262378037388),(1224,66498779238544706291048588),(1225,8855148809893817745441),(1227,8043645170493577232406),(1228,1040451924875460755),(1229,864793391291850816),(1230,6862891410292029530143),(1231,8892353066758370107560),(1232,1117021362931589240),(1233,1053944577990287390),(1234,1089973375009251358),(1235,869295894763380881),(1236,6862837367096501084191),(1237,981886981669904411),(1239,128655343706166),(1240,128653464657950),(1241,16241868923),(1242,119856432111632),(1244,1008893188419747873),(1247,711652310518341665),(1248,9187564045425672847533),(1249,1053944575707963435),(1251,8670987648568281907338),(1252,7121285486749087408273),(1253,1058470170803527819),(1254,127008023150734),(1255,1085496168560468137),(1257,117655999504470),(1258,1094495120403980427),(1259,4722659247634904244241),(1261,128658296504431),(1262,1053968769125048378),(1263,1053968771272532058),(1264,131949650665584),(1265,136347697217651),(1266,8264843959342521901081),(1267,1094495670428688586),(1268,1035947773545898086),(1269,129207313866835),(1270,1080966173405634672),(1271,1116994970424639603),(1272,1053965470590263392),(1274,1117024664419237999),(1276,4464621008332886638617),(1277,864778000075071521),(1278,7084387477404552478753),(1279,720663361889681553),(1280,55616380669045303061651592),(1281,56825306493165181198278796),(1282,981890284366291008),(1283,8486367051903113371681),(1284,455612715245090992391564951686),(1285,1080983769819603056),(1286,136351925100664),(1287,1053968769527701568),(1288,864776896872423488),(1289,1053968767246000158),(1290,304929558669131933395574768967812839014544),(1291,133605830647955),(1296,8929305065962924294191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112611488fb0dfd 0x1d942d88017088a 0x5c22444458cfe 0x25643be44498cfe) (w 0xc8c37f82c30e86 0x1114224820d0cd2 0x5c3b285b102de 0x119c33f821b0c1a)) (q (w 0x5be32e86f705ce 0x1bda106c0b10741 0xe86298821b86a6 0x92410dc49d0435) (w 0x5bc34a82db0452 0x11141d086fe888b 0xb6c51082288743 0x1a541d086d51126))) (q (q (w 0x238c20a444582de 0x23fc36344499126 0x92425086f10e96 0xe8436a8893088a) (w 0x5bc34a82db0452 0x5bc4bc867e82df 0xe8605387da82df 0x5ba222c32708b5)) (q (w 0xa1c408445b85b2 0x1f603f807c88fb 0x172c30181410c85 0x87439c407f93f6) (w 0x175c27f85d28c1b 0x197630f82488c87 0x1a62343c9970d0d 0x180a359c6fb043a)))) (q (q (q (w 0x127436946b78ffa 0x19e428286ec8d73 0x1a0c4b886748d77 0x144435e46fd8cfa) (w 0x1ce629986108e6f 0x18e2021c0050085 0x1fc22c3c5870a5e 0x3b4156841b0986)) (q (w 0x11542d6441b87c6 0x1d2e3fc86f28e87 0x1a423b2c2d90d21 0x13523bec66f0a1e) (w 0xa6417f478f9046 0x4e42d047958472 0x103620685e30bf6 0x1b623e5c2d91001))) (q (q (w 0x13b428086990292 0x5ce0b9879489db 0x1c42043c161010d 0x5ec2b147118a7e) (w 0x14fe29f88f48ac7 0x105a20dc50b0835 0x119c17845418a82 0x51438842f185ce)) (q (w 0x14d629a85c68f2b 0x26c427685710e8d 0x14343e5880105c2 0x1e44280813a8b8f) (w 0xb844d885c701fa 0x4ee40087cb0a1a 0x25642e783ef0e85 0x21f436845c78cca))))) (q (q (q (q (w 0xb3c16f82290b8e 0x1a4437a80fd0bd2 0x1434400813b0a42 0xefc38a86d88b8f) (w 0x171c280813b0a42 0x93c04180c88e87 0xb340d681890ad6 0x29c13c82f303ce)) (q (w 0x175c14389590742 0x141c25e85210e86 0x17bc34c82a50276 0x19b4371863701fa) (w 0x143440085c70a02 0x1d1e1b9878e8e87 0x15ac12780850c39 0x255c44881ad0312))) (q (q (w 0x79c16687470366 0x1c0414482f305de 0x19b431b86e30e86 0x171c28086990bde) (w 0x4ec28384bd0a42 0x143440080fd054a 0xe740be84f6810b 0xa4c004417d8a42)) (q (w 0xb6404241898532 0x20d433241ad9002 0xb363f3870083cf 0x114277819503b9) (w 0xb7c1eb83db0726 0x1a6414482cd0572 0x4ec28384d505b2 0x1c040f3850d1002)))) (q (q (q (w 0x4ee0f381ad0ef2 0x135419984e50619 0x141c09d81ad0a1a 0x215c190830c8277) (w 0x1434283813b06de 0xdbc391413b835a 0xf5a0eec50d0a0e 0x141c0ee84d50482)) (q (w 0x1d920eec50d035a 0x16b440085270f8a 0x90609d850103ba 0xaec16c84550d21) (w 0x16b412081c30572 0x6b4400852103ba 0x20044a4813b0a02 0x20bc29c86d08277))) (q (q (w 0x1d8431e88310de6 0x79c3e580850666 0x14341b984d509b2 0x6b6283813b0366) (w 0x1c0441785390db1 0xccc3b0863d1062 0x135426c81e7010a 0x4ec0d9850d06e6)) (q (w 0x2160d685010a0e 0x21209dc5210a89 0x1b62042c80105b2 0x140438041ad9036) (w 0xb844d841dd8de6 0x19c2042c801010a 0x17da120c6a30a1e 0xd8c10642cd900a)))))) (q (q (q (q (q (w 0x1c426289cc88ab 0x15ae1b287de89df 0x171e2da852f0b65 0x14be340852f0d05) (w 0x1d0e2f785310bd5 0x1d1e36c85050ced 0x1a64344858f0d15 0x1e3e4fe86768ecb)) (q (w 0x1e460a789e50b95 0x197c3e2c5030cd9 0x1724053865e8fa3 0x17e422586108fb7) (w 0x1a2428186988897 0x90e12181da8fcf 0x1fa61bb825509ad 0x1a5a39cc7390c05))) (q (q (w 0xb3430747f190aa 0x17fe2ff86568ff3 0x199c34982890df1 0x201616189588ffb) (w 0x17ec30582270b2d 0x16ec308444b8896 0x1fe443d481b8c02 0x1b6240ec21d0bf6)) (q (w 0x1a2a411c6bd0a06 0x1a0a402c467100a 0xb3e3cf85e1059e 0x1ba40cf87c50f81) (w 0x180428186108dd3 0xde412a84d48f3f 0xf641bf83da84ab 0x1a4c24d868e86ff)))) (q (q (q (w 0x1bec24d86ec8f8b 0xb0c12686fe905f 0x19b241ac2af0562 0x141434c4837906e) (w 0x1a2c0a885a8908f 0x17020a9c1530bce 0x20da42ac5d70a0a 0x21141e983631092)) (q (w 0x21263a98801064a 0x6341cd830f1059 0xd8c4248803020a 0x21141e9863307b2) (w 0x237c19283b70186 0x2472416c8010ea6 0x1da440089b30346 0xd2c187839a8347))) (q (q (w 0xc941e9836300de 0x62c4008753108a 0x18cc3b480c30346 0x21143a98801064a) (w 0x18fc24388008317 0x20b41ec818b0676 0x237c19283b7108a 0x58a0c5c7531002)) (q (w 0x232c27381930e82 0xc9414b833b1366 0x237c0c588010ea6 0xd341e14163877a) (w 0x20041cb88eb061a 0x16d20b1c75302c6 0x18f20c5c59f0a0a 0x58c06189e7064a))))) (q (q (q (q (w 0x20043a988451366 0x178428285ee82c7 0x1a0428886c88347 0x77c2b1429782c6) (w 0xd615682ab006a 0xa462dc82910c1d 0x1ee2156c2db00fd 0x141c124439781fa)) (q (w 0xd6e1ad88308737 0x1e62072c24d01c9 0x126433d43d98936 0x1d2c33244e78cfa) (w 0x91c042463f8d22 0xa1c344474b9122 0xd4c3a147698b92 0x20b618587408f33))) (q (q (w 0x267a424c427142d 0x5342f34867939e 0x21e426d869890ef 0x21ee32c86970b86) (w 0x15da43ec4a30881 0x22363c583790202 0x19ba449c8470491 0x1c3c54847908e)) (q (w 0x22e62dd8698916b 0x1a3c251806f0451 0x1a2423388b8917b 0x843b988bd1173) (w 0xc9c2ba4021803e 0x22f623381030d16 0x119c08184170d15 0x119c44948e38042)))) (q (q (q (w 0x115622a86589127 0x238c0818063066d 0x1d62010c8b50042 0x15dc081c03d01ee) (w 0xcdc45e48b58042 0x1d643d383f700be 0x8408188b506f2 0x103445e4103911a)) (q (w 0x17e081888d00be 0x17c3ac83790aed 0x224c337405f8042 0x119c2108698911b) (w 0xc9c38e83dd108e 0x1d641bc81090cde 0x178c02f80e1007a 0x163a010c0210206))) (q (q (w 0x704017405f80fe 0x16bc0a2860a805f 0xeec1ca41038d26 0xeec2c941c18b42) (w 0x7060e08141028a 0x1daa1cac5030a75 0x2062210c4db049a 0x2dc09948478a06)) (q (w 0x1df412448b580c2 0xdbc4b98910917b 0x119c45e48e39226 0x16bc02b860a917b) (w 0x17540a0860e91d3 0x1b4c46986d891eb 0x226c37d48d38cee 0x7e419f81229137))))))) (q (q (q (q (q (q (w 0x8741fa41f980a2 0xfd639b8676867f 0x1cde2e485030bad 0x1bd22eec32b0bb9) (w 0x17409948fb8a66 0x194279491181e2 0x16b41138690923b 0x258e1a7863c92c3)) (q (w 0x1c924b2c1c30561 0xd1403888ef0046 0x1bb42c786ce8047 0x25b61db81b291df) (w 0xeaa488c1611221 0x134426a8443011e 0xb7c0b7444389f6 0x141c2bb861e82df))) (q (q (w 0x141c35586f089a3 0x1bc6328845b08ce 0x194433483571199 0x116c34a85d302b6) (w 0x34e22d80d2919b 0x119c34a815b0e9d 0x16c4334865108b6 0x19a23a7c5d3119a)) (q (w 0x1c2c34a8669850e 0x16c40ab865108ce 0x233622d86950ba6 0x23343a7835f0da9) (w 0x1d3c48586f68e9f 0x116c34a80170ca2 0x116c34a85d30cd2 0x86e10d86508ba7)))) (q (q (q (w 0x34c43283b50229 0x1c8a069c5d30436 0x141c30f871d070a 0x5c29e86d4822b) (w 0x4541ee845b01a6 0x119c328849d0492 0x17b208ac6b108b6 0x194437f888f1262)) (q (w 0x116c34a801708ce 0x1bfa10dc1150b62 0x119c10d867f120a 0x16c422d8695002e) (w 0x4563788651022a 0x45436384490da9 0x5e0b780d3002e 0x72c24785610b05))) (q (q (w 0x78c018804708da 0xd2a018c1110a3e 0x11e193831300de 0x34e173846712b1) (w 0x1f5a088c1f705ad 0x215412441158932 0x12741ab85d082df 0x78e17185bd0397)) (q (w 0x172a10dc773002d 0x78c1708855090a 0x78e33985cb137e 0x175c29982d902dd) (w 0x12ac16d85bd0396 0x78c2e185cb05ba 0x172c29985d682df 0x16cc0a386d68397))))) (q (q (q (q (w 0x2ac33342d78c1e 0x1f4c36444498ba2 0x255c0d8820688b7 0xd4c36844858336) (w 0x1bd2247c6ef11f6 0x270a247c48f0a62 0x123c0e486770a66 0x14c41d6867c8a7b)) (q (w 0x72429e89c30a5e 0x72623382d9091e 0x123e2da85310b5d 0x14be33685310ccd) (w 0x14f64a585330c71 0x158636f85310dc5 0x160e30885310c15 0x16c636785330dd9))) (q (q (w 0x16f62da85330b51 0x1b422e9c9410d95 0x20ac33045ed91f6 0x1dc4393800c8c73) (w 0x98417e89210b0e 0x8ec10981c903f6 0x171a006c467046a 0x72429182370e12)) (q (w 0x8dc25c84fc846f 0x8d4133800d05ba 0x84c233823b047e 0x148c384848e801b) (w 0x119c16e85830426 0xfcc3d083b90f4a 0x1e22006c00d0392 0x204431c42378916)))) (q (q (q (w 0x91c13f829d0396 0x119c16e87390f2e 0x247c266842c84cf 0x25b40e542fd8ee2) (w 0x16c43ae80a70162 0x91c0fd826705fa 0x1ce431c87970f42 0xbf6233826785ba)) (q (w 0x160c02b8355091d 0x220c37d44b986a6 0x123c102821f025e 0x5c40ba8799099b) (w 0x5c62c184670a46 0x9fc1d988910365 0x14bc2c1817105fe 0xbf425c835307e6))) (q (q (w 0x119c00682d905ba 0xc32006c2470392 0x13320b8c3fd0b4a 0x1e9424780570a46) (w 0x160c1dc81710e86 0xbe416e82d907e6 0x23dc049808b08ce 0x91c0e4846705b2)) (q (w 0x1a0a006c353001a 0x99a045c6770a66 0x10b2006c467001a 0x5c622e87711152) (w 0x107c1fc87bd08e9 0x7242918521002e 0x5d631c819f0bda 0x10a4006862d0e81)))))) (q (q (q (q (q (w 0x1c9a006c175086e 0x18e40e4800d0426 0x219c11b84ba801b 0x148422e877102e2) (w 0x16c20b8c4670a46 0x17b43cb8171001a 0x361a981fb0392 0x1bba0b8c4d7002d)) (q (w 0x160a0bac6f50a62 0xfca11bc48f00ae 0x99e00687a1096a 0x1464126819708e9) (w 0x15fc07382af0562 0x674095854b0a92 0x18bc35286fb033e 0x87c10b812f0412))) (q (q (w 0x123c11b87090432 0xb6416e858304ce 0x34297856102ea 0x119c29185210392) (w 0x4ae3fd8016801b 0x4be22b835307e5 0x20b446f41758f42 0x16f20e4c175032f)) (q (w 0x85e097805706ae 0xa5448f875d0b61 0x5c231824d0a7a 0xb7439c80a70116) (w 0x4bc0e481cb0c72 0x3416c81750926 0xa6c29e421988ce 0x12cc23388a909fa)))) (q (q (q (w 0x5d400684930432 0x148c1764219825e 0x109c2d8819f083a 0x4bc31c800d0c8e) (w 0x119c49f84fc843f 0x5c126875c846f 0x8dc22e821f0b62 0x29c16c808b0432)) (q (w 0x5d431c82dd0e72 0x4bc0e481cb08ce 0x1c8410b855c8117 0x3429184bb0426) (w 0x4bc23382dd0e72 0x22c1c784fb11ca 0x4bc3cb800d02ea 0x22e41f8946801b))) (q (q (w 0x36233800d08ed 0x1e7429d412f8492 0x7261aa840c82eb 0x3443f41cb8f46) (w 0x86600685ba842f 0x175a10fc00d08d5 0x1b9211bc5cf0a02 0x78c2e142498a02)) (q (w 0x16ac0a2868e84cf 0x49419e894c852b 0x164a135c26b04d2 0x16e214dc5970282) (w 0xa6e14d8157028a 0xd2176c2c31279 0xd60d8824d0502 0x22620d8c2c30835))))) (q (q (q (q (w 0x3408a42f9827a 0xbf6006894e822b 0x5a1b9c373002d 0x94c00b425184a2) (w 0xe3e269801684a7 0x5a1dcc4d5002d 0x1cec00b43f3884e 0xff625e842c87f3)) (q (w 0xbca206c4cf002d 0x3420b42f3801a 0x10560068414882f 0x13e220fc00d09ed) (w 0x3427a4427801a 0xdae1b58016885b 0xdea1b7c36f002d 0xde400b437b897a))) (q (q (w 0xdde1bb801686f3 0x147a233c00d095d 0x34256446b801a 0x123e006851a88eb) (w 0x962256c00d0a39 0x139400b4259897a 0xbbe00682ee895f 0x10aa25cc00d0e99)) (q (w 0x3438a442b897a 0x133e4648016899b 0x1512269c713002d 0x18ac00b44d5801a) (w 0x1396316801689af 0x5a27ac00d0b31 0x12f441944f79196 0x13ee479801689f3)))) (q (q (q (w 0x5a27ec4bd1075 0x22b400b45198aca 0x147648780168a37 0x5a28fc885002d) (w 0x3442845218c4e 0x14be006870e8a47 0x1e12298c00d0e31 0x243400b4533897a)) (q (w 0x151625e89228a7b 0x5a2aec56d002d 0x34457456192aa 0xdf61be80168acb) (w 0x5a094c129002d 0x1cfc00b456d8ca6 0x13a600684e88b07 0x1c2a1f2c00d07c9))) (q (q (w 0x261400b4587801a 0x165e00689d68b27 0xcb22ccc4bd1365 0x275400b432d897a) (w 0x15d600685748b4b 0x26920c2c185002d 0x12f409645b1897a 0x16ee50b8016825b)) (q (w 0x118a2dec9e7002d 0x343274463897a 0x17b63bb80168b8f 0x5a313c00d0ee9) (w 0x12f430f462b9152 0x141e25e85068c3f 0x1ca2316c4bd0c85 0x23c400b4639801a)))))))) (q (q (q (q (q (q (q (w 0xdfe25e837e8c87 0x20d2323c00d0d55 0x3440d464f897a 0x194e3f480168ca3) (w 0x5a12ac255002d 0x3431f43cb8796 0x19a642480168c7f 0x5a339c7ff002d)) (q (w 0x344af40218042 0x1a56006895a8cff 0x5a018c00d0061 0x12f426846ab916e) (w 0x1ac6471801689a3 0x197600684bd0cb9 0xe6a221c443002d 0x5a006c4bd001a))) (q (q (w 0x24bc2d040178816 0x102e469868a8737 0x199a25ec4d90959 0x123a08ac657022a) (w 0x128411446c78586 0x1b9640586c28dab 0x226044810f0245 0x43e33284990ccd)) (q (w 0x1052091c35d025d 0x4f430446f187ba 0x1eb409746f78bd2 0x1c2620a86608dff) (w 0x1962385c3f11229 0x13e2387c5f705ba 0x1c4e1e984f9870a 0x1c5617582fd0cd9)))) (q (q (q (w 0x1ee217bc2f705fd 0xa7417b471981e6 0x50c0a485bf0cb2 0x50c0ad870e85ef) (w 0x1c9e10c866c8e43 0x16fc33083ef0b39 0x17dc09b813d0272 0x210a09bc5df05ba)) (q (w 0xd542ce47298616 0x19640aa866102a2 0x220209bc5df026e 0xbfc30a8659116a) (w 0x4d408c8113013a 0x1c0a089c1370092 0x196432f82ff022e 0xc344408847070a))) (q (q (w 0xbac46f88d90cd6 0x4d4330811301be 0x4dc024833d0cda 0x1ee19e886500f6) (w 0x2362089c2d30961 0x44c32c8881010e 0x4d406f884500fa 0x2041f780cf026e)) (q (w 0x44e09b813500f6 0x17602e80610c29 0x18520a8c0cf026d 0x37c01e808d003a) (w 0x4d403d8151131e 0x220203dc113026e 0x2164410411387de 0x36c09b81350532))))) (q (q (q (q (w 0x2040f981ba82a3 0x3bc03a81328377 0xee203ac0db01ae 0x1d408940d78126) (w 0x196403d8137026a 0x44e18587a480eb 0x6ec42281ef00f9 0x2204171805d0102)) (q (w 0x4d418580750226 0x196403d80db026e 0x1d641b812e80bb 0x1f6432888105c2) (w 0x17632c82eb00ba 0x196402e804f00f9 0x54202ec2eb026e 0x4dc02e886b009a))) (q (q (w 0xfc0fc405d80f6 0x28404e830d0c2a 0xfe09b8135023a 0x1ee32c80651101) (w 0xfe09b803f10b2 0x27c50182d300f5 0xfe09b803f07fe 0x196442c80dd05fd)) (q (w 0x4d401f85f51102 0x1dc0168029026e 0xfe1f7805d00e6 0x4ca039c2690541) (w 0x196444085f501aa 0xa409b813510b2 0xfbc01f805d005a 0x33414188d880ef)))) (q (q (q (w 0x4dc09a85f50266 0x1dc01f805d0052 0xfe39483c08053 0xfc03dc3b10e45) (w 0x4d433085f705ee 0xfe1f7802900ee 0x27c06c84b105fd 0xbfa03ec137026a)) (q (w 0x494026807910d6 0x220432c807d007e 0x1741f780770052 0x1982014c137026a) (w 0x17dc0a3803f8752 0x176014859d05ba 0x17432c815d007d 0x1c3a014c0290b3a))) (q (q (w 0xd542ce813f02ae 0x4ba01fc0290b7e 0x1c84330405d893a 0xa601485bf007e) (w 0x1cc201fc7270cbd 0x1de29382c30952 0x14e203cc1e7025d 0x1f634086770bfe)) (q (w 0x24f2066c163025d 0x136421640d581c2 0x36e49b812e81b3 0x28141fa815d0825) (w 0x44e251812e81bb 0x19bc2f081550ced 0x1f641178938826f 0xb8c36a41518322)))))) (q (q (q (q (q (w 0x1d6c0a3801082af 0x7be05d875a8377 0x4ba0f9c05d0da5 0x12743a441f98daa) (w 0x9a60ad8876845f 0x99c13489170d15 0x53e0a7860284d3 0x8a2141c50b00b9)) (q (w 0x16ec2b042a180ba 0xc842de42f78a42 0x177c01484948783 0x20c433083730fee) (w 0xbac03a43ff8782 0x1c221ffc3ff00eb 0xffc1ee8029109a 0x98e131825887ff))) (q (q (w 0x186a24ac4db09a9 0xe1c1bd44a989b6 0x12c62c786fa86f7 0x1d62290c5850eb1) (w 0x1616008875b02ba 0x10b2015c02b01bd 0x20f434c45bb88a2 0x87423a45f5859e)) (q (w 0x185616186fa88eb 0x24222bdc57b0d9d 0x524349416b82d6 0x1c2641382f08c37) (w 0x4ba387c801025d 0x140409747219362 0x17d4167866e8e53 0xd8c052839c859f)))) (q (q (q (w 0x27c409745f58366 0xc2c1c381f48e73 0xe1e4c6812e83eb 0x1b0239dc19f12ad) (w 0x1bb239fc6c50936 0x23bc36047438b1e 0x1d3e3a9812e8e9b 0x15ba3b9c16d023d)) (q (w 0x207c24441bb8376 0x1dde383812e8eeb 0xb7c3d6478585be 0x182c40e85fa8f13) (w 0xe961d285f48f2f 0x22c22fac2e30f51 0x95c0c980270966 0x60c0eb84e51396))) (q (q (w 0x1e662b683f309ee 0x1cca3d0c4e90bf5 0x19da1d3c3a70762 0x5b44c747339352) (w 0xf41d3404b8096 0x31406887610096 0x4ba01ec0050182 0x233c30f404b8b32)) (q (w 0x1abc33640c18a0e 0x128c4b540d18cc2 0x21a20b6c2290daa 0x5a21d3c69b0162) (w 0x176a0b4c305060e 0xc1c18182290daa 0x176e33884690482 0x1e32357c3cf0d39))))) (q (q (q (q (w 0x1e962fe878d8162 0x1ee616c82db0bb5 0x90616f8241025d 0x14ea3dec5010d51) (w 0xb7c36a87bd0f72 0x1ef417185da8f7b 0xd3c3b047a58f4a 0x504266869e8faf)) (q (w 0x1e9434d87d70b8a 0x1e961a987b90d0a 0x1e943dcc2e30bf9 0x17f22edc7bd0bb6) (w 0x13fc0b447a5874e 0x1ef61f187de82d3 0x19ca3ecc2db0d09 0x20223efc3f30982))) (q (q (w 0xc1c15287df0b32 0x1fa62ed86a3060a 0x1fa43fdc2df0ce1 0xc1c28588088fff) (w 0x138c3574809860a 0xa943ff83050606 0x1abe2ed86a307e6 0x1abc3ffc5050d51)) (q (w 0xc1418183ce8d5f 0xf3e40486ae860b 0x176e2ed88ff0d45 0x20c4354805f0d3d) (w 0x1a6c16c834f0ec2 0xf3c33881270f1a 0x15b202fc5db0d3a 0x69412187a90686)))) (q (q (q (w 0x124c24883f30a7a 0x1fa41708670834b 0xc1202fc05f0bfa 0x1ffc33843058a22) (w 0x118435443cf85be 0x17f41ab85a3028a 0x19c416d868505c6 0xc143dc45db85be)) (q (w 0x1abe40486708d37 0x1e3624480e112c9 0x190206cc45101b1 0xc042ed87e990fa) (w 0x176e02f86a1060e 0x1a84183830110f9 0x1a9c14487d89017 0x1f6240dc5db11be))) (q (q (w 0x176c40d85c5050e 0xc1c18087e9069e 0x11ca02fc05f0d42 0x17c35283070606) (w 0x5a435443018d52 0x1fc13841698d4e 0xe9c1db83b30b8a 0x17c35286410bfa)) (q (w 0x5a60b482e10d0a 0xadc0b883d10ad9 0x1a8c48983f3056a 0x140c34e81690602) (w 0x5a6320880b0d52 0x17c352805d0c81 0x5a616c81690603 0x5a433887ff0601))))))) (q (q (q (q (q (q (w 0xc061f984e282d3 0xc0e1f9851b09dd 0x902183c2df02d1 0x17c35286a10936) (w 0x6c34f424182d2 0xd4435385a30766 0xee426c830d1112 0x17c35286a10126)) (q (w 0x23ac1bb857706ee 0xc1c33883050d3a 0x11c2b3401b8482 0x6c1b988e10bba) (w 0x19c4182869d11fa 0x1ee40b48241060e 0xb8c0b4401b82d2 0x1aba00dc01b0f4a))) (q (q (w 0x5a200dc01b060e 0x1a6c34e4241879e 0xddc1d343058aee 0x19a417185fd060a) (w 0xfcc10781cd0ace 0x1a8c00d81691012 0x1a94120812f0932 0x6e0b487fb00be)) (q (w 0x196a02fc3dd0971 0x64c013401b8036 0x1a620b4c25707e6 0xc9c012420f85b2) (w 0xb84308402590ea 0xc163b085d68483 0x4ee40984bf0275 0x1d8431e862d13c6)))) (q (q (q (w 0x141c183c3250cda 0x187c2cc82e10c22 0xdd438143a789fe 0x41c09d8610879f) (w 0x215c2cc84ff0c3e 0x1d8431e862d13c6 0x187c1d384ff0cda 0x41c1988506820f)) (q (w 0x187c3db83da820f 0x4ee0838599056e 0x16d44f082730c21 0xd2c391874100da) (w 0x60c09d830b0626 0x70c27f861f101a 0x41c0ea822903b2 0x187c18385070b32))) (q (q (w 0x166412084ff0a0e 0x1b4392410789fe 0x7561c683c48277 0x170c2d0813f0bf5) (w 0x12bc1e142418536 0xc442c881b28537 0xb843a94307861e 0x1b6438c86108617)) (q (w 0x5340ad81410bde 0x1b641aa85b4829b 0xb743088143027e 0x16d20a6c14d0d32) (w 0x50c09f86d906b6 0x53418543118c22 0x18440a0820e8617 0x5360a687530616))))) (q (q (q (q (w 0x128c37a81290dd9 0x1432107c1fb0daa 0x3641c7430b8256 0x66404283f30bda) (w 0x36613c827b048e 0xfcc262851d1399 0xddc28d84ce8627 0x3e40b4438f87e6)) (q (w 0x64c48c40f984ae 0x19240eb80f90a7a 0xe3c29283f30ce6 0x149419a89cb0626) (w 0xe3c33983f30922 0x60c02284f70626 0x19cc3248313071e 0xe8c2ae404587e6))) (q (q (w 0x2c0eb81d90f52 0xfcc33986490626 0x6a40c8824281f3 0x5c42f682530416) (w 0x60c1bb86530886 0x1924189804501f2 0x1dda022c3f30ce6 0x105c36940f983f6)) (q (w 0x17440d983b502d3 0x75e33380a70162 0x75c0ecc97d05e5 0xb9c3fe86670a56) (w 0x5860b0831e83af 0x1a4a105c4db091d 0x214c41c424385b2 0x94e1898005003a)))) (q (q (q (w 0x109a173c557025d 0xed437c85d1051e 0x90a189c6670766 0x90e2d7814703ae) (w 0x174434987050b8d 0x1b4c12183b705b2 0x113430584510626 0x1bc00f806d0452)) (q (w 0xeac1b584f30e46 0x155c18b866704a6 0x1be1db871e803f 0x1a4a121c2df0e0d) (w 0x182c129c2db0582 0x27b407b85eb0202 0x199c084867d049a 0x4244c3812e8627))) (q (q (w 0x1b4c1f785ae862f 0x182c4c9813d0272 0xc415741398bd6 0x1bec2d782cb0063) (w 0x42433e80e106aa 0x1b9c25185270bd6 0xd7404a871d07ba 0x40407b8139062e)) (q (w 0x4f420a86d2827b 0xc5c1ae871d07ba 0x3dc08080950272 0x123c23682ae827b) (w 0xee426c86fb0596 0x24c07086690dde 0x17ac084867d012a 0xabe293813d01ee)))))) (q (q (q (q (q (w 0x266433389690d69 0x23407083130452 0x42433e81010c16 0xc5c1578527027a) (w 0x15dc17187ac827b 0xc4e44d867c855f 0x220c12384bd0771 0x4f415742cb8596)) (q (w 0xc4c34942af86f2 0x1742157c2af05ba 0xfec1eb431391be 0xc7e1bc813d062f) (w 0x1b4c18f81390829 0xde409e83d707ba 0x1bec4c382ca8273 0x19f41ee83f70bd6))) (q (q (w 0x4f41eb81390c16 0xc4a09cc2af06f2 0xaec137869301a6 0xe4c30582b905b2) (w 0xccc12a82e108fe 0xfe40b8866707ae 0xde41ed8139000e 0xe1a12ac00b027a)) (q (w 0x5c412a82df0b26 0x2c09c83f906f2 0xb843054139800e 0x1bbc2b2867c82e3) (w 0x1a4c3fe82ee84ab 0x2c46289c684df 0xabe1b1813913da 0x15da12ac2550451)))) (q (q (q (w 0x93409e8255055e 0x1ad212ac1390cfa 0xb8c30583750ef2 0x21437f42af8cce) (w 0xabc04b813d1226 0x95612a8666812f 0x952157c5e50451 0x25c18b42b985c6)) (q (w 0xa1c43142cb827a 0xb2c12985ea8627 0x134412682b90c16 0x19f409c813d012e) (w 0x1bfc16f866704aa 0x4f404b84d10aee 0xd0446f40978272 0x4e604e809904c6))) (q (q (w 0x4f63d6812b0e0d 0x1b9c1f983490f51 0x19441382af101e 0x19f4333800b000e) (w 0x27fa129c22900aa 0xdec09c416582ca 0x161c15d87fd0242 0xea4369815d05e2)) (q (w 0x94c29785eb013a 0x25c17081330cfa 0x59441385af0452 0x4e605982dd0d26) (w 0x59c369872b0829 0x25c09c813502be 0x57e505812e8273 0x161a09cc2e30271))))) (q (q (q (q (w 0xedc36987fd02ba 0x8a40b285af076a 0xb74349813905c6 0x25c0af41398166) (w 0x1eb4072866882bf 0x25c362815f0e0e 0x3fc17186fb0cfa 0x4e407785eb000e)) (q (w 0xb8c09e40e58cce 0x4e63e986c481ff 0x3fc0728449012e 0xd8c46240e58d6a) (w 0x1c1c437807102bf 0x19f412682e30a4e 0x39405e866705c2 0x1444097800701fe))) (q (q (w 0x2f63b180970d8a 0x1e22072c09705cd 0x16ba07fc2430256 0x4f209fc13f06aa) (w 0x1bea0b3c0e505b6 0x59c349828708c2 0x3fc33e85d1027e 0xea405e860b01ca)) (q (w 0xb0c06940e58cce 0x187430540ff8cfa 0x3941b28667017a 0xed435a80970d8a) (w 0x20fc1f686b4827f 0x174407280970d8a 0x39605e860b027e 0x19f209fc7ab025d)))) (q (q (q (w 0xff42274167902a 0x94e25886c48487 0xa12ac35111bd 0x6c18440038036) (w 0xabe00d854284c7 0x39a15cc01b06d9 0x164c240401b8036 0xb8c3bb40e78f5a)) (q (w 0xb9e37883d68597 0x1bea184c14906e6 0xc2407e85eb0c96 0x5c436982d90d26) (w 0x21341e0883082e3 0x1e120b8c1710613 0x1e1218bc1710aae 0x7e0b88557003e))) (q (q (w 0x155c0388593025d 0xb7c18b801f02e2 0x1c60938790803f 0x53a01ec00b0079) (w 0x654135407180e2 0x5c60e08336829f 0xda42bd805f0f35 0x249c509874106a6)) (q (w 0x10ac2228945025e 0x10416d81cb05be 0x41403583291072 0x12dc108405f81f6) (w 0x64c0ca81ab092e 0x1004243801704ae 0xbdc2b883390852 0x10407d805f0b7a))))))))) (q (q (q (q (q (q (q (q (w 0x20e416f800b000a 0xca442b806b0652 0x15c43e4876e802f 0x1eec087405f8652) (w 0x58c070812f09ce 0x6ae08580fb059e 0x7061b788450f35 0x106432c41ab8356)) (q (w 0xd8c0ba820d0cce 0xc34391833907a6 0x6cc443830f0356 0x4140e58329002e) (w 0xb6c08580fb02c6 0x704422871282eb 0xca400b81750e82 0x6ae1cf81b282eb))) (q (q (w 0x2c433287830cd9 0x6cc0d587a104de 0x19b417c86608357 0x4ba135c61d0bbe) (w 0xd8c13582df8f3a 0x22740d583dd07a6 0x17c0ba8801059e 0x6cc1948887061e)) (q (w 0xb6c0e5810b002e 0x125a02fc0fb020a 0xcec10884b703d2 0x1114243856d0c76) (w 0x1ac3ee888700be 0x5c00280410652 0x17e058877a802f 0x5e194801710ad)))) (q (q (q (w 0x1a4433d896f0de5 0x17a2035c6f50cca 0x199433d860904ee 0x5d609786d50dea) (w 0x62c40181470e8d 0x121c475889e8357 0x7a60c080410652 0x10a108c945025d)) (q (w 0x604085821105ee 0x8a40f489370852 0x4543324043802e 0x1d04073812e822b) (w 0x7041948017113e 0x42c020856d1002 0x10e0c083290086 0x3ec00b894502e9))) (q (q (w 0x60402181050216 0x10e19888fc802f 0x5e0c08041002e 0x10611484e3126d) (w 0x61c00b88a511a9 0x16d2073c633002e 0xed436c814706a2 0x175c1d88611061a)) (q (w 0x1fcc09941058622 0x107c26182788217 0x266c09741758512 0x1b4c1f785d08303) (w 0x182c08181490282 0x29c0b341c18d26 0x13cc06141e9850e 0x9340b38891014a))))) (q (q (q (q (w 0x4fc37341678cfa 0x17444f683fd00de 0x93444880c303d2 0x24f433e406f8cfa) (w 0x4fe33e86150c6a 0x3ac1f084c31175 0xabc13184e1049e 0x15342a785510ad2)) (q (w 0x4c04183830136 0x50c06580c90636 0x21e4213827b04ba 0xab2009c0a71022) (w 0x20e063840f05c6 0x12ac04dc3570c15 0x326114849d018e 0x103c0a1808305ba))) (q (q (w 0x32c1ab86928197 0x20c114849d02b6 0x32c16e81588197 0x31c0a180830192) (w 0x51c3054083881e 0xa644a840c78b5e 0x16ec25d40c98526 0x32e30784930f9a)) (q (w 0xa4c14e82fb0eda 0x1b5430484ab04fe 0x3ae16e82db02da 0xc8c04680530239) (w 0x282401e81db0ade 0xbfc11a8807013e 0x12ac16c813501d6 0x1e0416d86d50c12)))) (q (q (q (w 0x210c4a6405385ba 0x76c04f832301d7 0x1417f8235100e 0x62417d80ca823b) (w 0x14c08e827f053a 0x182425581350f02 0xb740b682d90daa 0xaec247405385b6)) (q (w 0x18443e6848b05fe 0x8ec430829908c6 0x4d40b6860700a6 0x128c16e84ab0a4e) (w 0x82a029c2db0452 0xaec0d285b50a4e 0x8f424582ff05ae 0x8ec22f88610532))) (q (q (w 0xb6409a81930322 0x1b542d682dd0956 0xb6c11484a30b56 0xb5416989508197) (w 0x27c1a780ea823b 0xbfc11a8951013f 0x3ae08e84ab026a 0xfcc1268533098d)) (q (w 0x135a0d2c527083a 0x250c0d980890ad6 0x8c0e981eb0b4e 0x1d040d2874509c6) (w 0x3ac14e80c905ae 0x16ac2cf80cb023a 0x31c02981470b5a 0x1b54255849d0946)))))) (q (q (q (q (q (w 0xb6c16e82d90452 0x14e014840f026a 0x14e02982dd1081 0x1a4c044c49d120d) (w 0x57404485ae818f 0x103c0298337018e 0x32e17183368193 0x3ae17083490be9)) (q (w 0x117403988450241 0x6a45048347089a 0x2640fa874080e7 0x1ce039819304b2) (w 0x3bc04e81330fbe 0x26617080110166 0x47620e850907e5 0x93425988c304f9))) (q (q (w 0x69608e855d0902 0x20e405283a50ece 0x3c4195852d0266 0x4d4005801700d2) (w 0x16ac36a85ad02a6 0xb842cf80290946 0xcdc06480cb0452 0x246a005c40f00a6)) (q (w 0x117425980df0f7e 0x6622784470032 0x2842968767023a 0xd3c3a087f50ec2) (w 0x2640368315016e 0xb84014859f0016 0x1b5425185ad0b56 0x99c09a80cb0452)))) (q (q (q (w 0x14c0a983370106 0x1a22005c0c9081e 0x4ec09687670a12 0x4ca04cc66f00da) (w 0x61c077809d00e6 0xa41f9841d0132 0xcdc09a87c705c6 0x1ce19b82e102a6)) (q (w 0x54c07783470265 0x1f8a04cc135066e 0xc5404c87590f16 0x54c19b813500e6) (w 0x1a6034810a80e7 0x1d6407780eb0265 0x4d4171831500d2 0x1d04050801880d3))) (q (q (w 0x1a42fa82e305c2 0x54c19b813500e6 0xb8c25182288033 0x1a42039c68f00d3) (w 0x694337409982ae 0x5c195868905c2 0x1d643b380a5074a 0x2dc05980b90052)) (q (w 0x57403980990032 0x99c19b80c90016 0x2e041840f00a6 0x1d9c043811d10e5) (w 0x1c8c05c86c50142 0xa448880170656 0x19ca00cc2e10cfa 0x1d9c362831d0812))))) (q (q (q (q (w 0x1d843fa834b01c2 0x642be8315116a 0xb8c114849d017a 0x4d403283510a4e) (w 0x6404488248033 0x103c0418267018e 0x6600583570016 0x17e2039c61b0c15)) (q (w 0x1a62043c66f0292 0x204a044c6110292 0x3b43374099849a 0x8ac19b40b78d12) (w 0x2d40f740bd845a 0x3264ce85f8818f 0x20c09782d91005 0x20c09740cb8286))) (q (q (w 0x32e16e80ca8107 0x12a075c37512e9 0x191c2e7410b854a 0x103c065816e8267) (w 0x50e15189a68197 0x55e13682610771 0x4ba0b7c053025d 0x20fc2e541a58e6e)) (q (w 0x12741ab86d28353 0xdcc1fa41d38452 0x74c085812f02ae 0x50c4a582d305fe) (w 0x4d435682d90cee 0x1ce20a1c0cb05b6 0x1b420abc7b105b2 0x32c0ab41e98c8e)))) (q (q (q (w 0x74c097415785b6 0x32c4e4874703a7 0x11e436741eb85b6 0x191413d41ef8946) (w 0x7bc08585ed03eb 0x82c16c86768417 0x7ac13f81bf036a 0x180c053814302ae)) (q (w 0xb7406581a90052 0x50e1ad82db0452 0x191a0abc1f50451 0x11920dac6d113e2) (w 0x7a4141862b0256 0xa414786d702c6 0xb6c11486d30352 0x6d20dfc0cb0cee))) (q (q (w 0x6fc0858157008a 0x29c24e82d90cee 0xd6c30186d31296 0x50c11f82390466) (w 0xb7406581a90052 0x1c2022c2db0452 0x11616e804506b6 0x12aa038c50d025d)) (q (w 0x11616e8045107e 0x1ec02240cb876a 0x55e401812e8287 0x6540c9809f0489) (w 0x4d414982d305fe 0x11406581431372 0xac004409f85b6 0x6ea004c0bb0312))))))) (q (q (q (q (q (q (w 0x26e402280b5007a 0x260a015c0cb0286 0x6f417f40b585b2 0x1d8205dc29901be) (w 0x2ec007805180a2 0xe405a802b0376 0x11409a8121024a 0x27c06581431372)) (q (w 0x24f439986b6801f 0x2c0f740398e7a 0x24c01c83b8816b 0xcf408f80e1012a) (w 0xedc3b0896705ae 0xb4415d8029020a 0x32c0a189b9001e 0xe609a8045013e))) (q (q (w 0x23440db80b5025d 0x8a401780390376 0x24168875305b6 0x50c4dc800f05aa) (w 0x4d4022809f0196 0xbc17a80de805f 0x3c16a80090056 0x50c4dc8045026a)) (q (w 0x6ea007c09f0196 0xae4dc80fb01ee 0xac3b9803b11d9 0x11409a82d50012) (w 0x27c06581431372 0x144004402f801e 0xbc09081250056 0x26e40228135001e)))) (q (q (q (w 0x211404f80cb0286 0x2405087408013 0x32c0a189b9008a 0x6ac0b781f28013) (w 0x8a4065814305b2 0x2616e800905b6 0x4ea007c37701ad 0x281c367402b817e)) (q (w 0xe60438676805f 0xac004835b0481 0x1cb4097403b876a 0x1fc03d8336808b) (w 0x24015803b00a3 0xee04486d88057 0x1892043c101079d 0x54a044c0f30a42))) (q (q (w 0x1ee004826900f6 0x99a049c2e303a5 0x24c00480b90106 0x25608982288127) (w 0x24740b082e30ae6 0xac03280931222 0x3bc42f406580f6 0x27e078848c8127)) (q (w 0x1d842c2833d0125 0x56405c8845013e 0x2409a807b00ca 0x16b2032c83f0056) (w 0x1b4a03dc92b028a 0x24028409380e6 0x90204fc06500a3 0x27c050c3550752))))) (q (q (q (q (w 0x8a2032c0650012 0x23d434b409f80ce 0x1e3c282814c816b 0x194004883f04ce) (w 0x15842d280888173 0xae0158009010e 0xec4015872301b9 0x166405c80650012)) (q (w 0x2e2015c83f00ca 0x14140824087876a 0x19401580870072 0x20fc02840098012) (w 0xe6c0a287f88057 0x24170802a80a3 0x156c17088008013 0xcba015c40f0f96))) (q (q (w 0x3cc06d8005062a 0xb8c1148061116a 0x1a4429b81550bd2 0x156c09a802b0b2a) (w 0xd5c3d64005881e 0x95c1328a0280c3 0x12b437a406591ee 0x21e15d83dd09b2)) (q (w 0x280c043804b0771 0xe9403080cf02d6 0x124032891105c6 0xb84002858d01e2) (w 0x5542f4855b0056 0x103c2ca86910a6e 0x2cc0778164800b 0x14dc0aa85e9000a)))) (q (q (q (w 0x103c348855b0b2a 0x2804046898e800b 0x1cd40624049813a 0x33c06f401d803a) (w 0x240408049003a 0x24d414c8239005a 0x4d400282d505a6 0xee43e986c2803b)) (q (w 0xc341c2804987ae 0xb44004876711ee 0x122030c0a5000a 0x259c030808f0122) (w 0x13c06f88df014a 0x7408d8119022e 0xb5449a8299005a 0x243b3813505a6))) (q (q (w 0x8fc37f401d800a 0x24d414982ff0462 0x5cc0158135009a 0x2082016c005003a) (w 0x33c00e802d026a 0x7404185ce803b 0x2c097401d8056 0x1200ec02b003a)) (q (w 0x1600e86f705ba 0x133200ec2db0129 0xae16e8609000a 0x14e2016c005082d) (w 0x10ec106404989b6 0x13e43d868a809b 0x1ed2030c90b0ccd 0x5d41ce40658522)))))) (q (q (q (q (q (w 0x20e28b84148103 0x19d2043c36f0c85 0xd943de40898566 0x23e0448676811b) (w 0x1b42048c58f0c21 0xba401a402d805a 0x2560588080806b 0x206343808108b5)) (q (w 0x1bca04ec18f0ce9 0x1992059c6eb093e 0x126c33140b9893e 0x139c09740bb8cce) (w 0x27604e8676817f 0x31637d84990de9 0x32e36986950da1 0x33e2fd82c309d1))) (q (q (w 0xe21180030afd 0x198406bc96f0db1 0x19ac176870081bb 0x12434140df8d2e) (w 0x3be33b86810bfe 0xbba06fc0ed01bd 0xeec2e140f1859e 0x197c4b786ca81f7)) (q (w 0xb0c42e865e8203 0x45e20b8660820b 0x1a0c1a9858f0ced 0x46e3eb85d68233) (w 0x1b6208fc3530ced 0x101c3bf4121899a 0x1a2a092c12108c2 0xd4c092813b899a)))) (q (q (q (w 0x224406141198232 0x1a2408086c8824b 0x1a42080c1190cea 0xd5c0b841198c8e) (w 0x53608081270287 0xbcc25282230aa9 0x19c23485af0a62 0x59c03782bf057a)) (q (w 0x75c3fe893d0452 0x19f431786df0c6a 0x187c0a684370cce 0x5862a0867680df) (w 0x93407441658a62 0x3a414282f281d3 0x89c17882bf057a 0x37c0b040e9886e))) (q (q (w 0x5ae144871482cf 0x5ac38885410b51 0x1c54052881482df 0x1504330417389e6) (w 0x5ac0b980c30faa 0x5840b3816f00ce 0x1bc0b2849d0452 0x19c2a086bc80cf)) (q (w 0x586045827880cf 0x167a06fc0df0d01 0x17fc3ca816586aa 0x37a037c06700de) (w 0x9340b040df82d6 0x1c520b0c715076a 0x37c0b080c3084a 0x2052037c06700de))))) (q (q (q (q (w 0x197c144883f12f6 0x19c03786750d92 0xa43bf842480cf 0x5243b381270072) (w 0x37e033806f8012 0x2052081c3550205 0x5941aa802900a2 0x1d9c09380290162)) (q (w 0x37c0338009028a 0x19e20b868a80a3 0x196441f87d50185 0x1a62033c68900ce) (w 0x243b380290952 0x1a24337869700ce 0x19e095805180a2 0x19c396814d017d))) (q (q (w 0x58624c853081bf 0x43c29841658de6 0x1854137410f8512 0x1bd20b3c0df029a) (w 0x43c298849908c2 0x19c06f816702ca 0x1b9429540df829a 0x53406f812b0e5a)) (q (w 0x58434840df80a2 0x1a24337869300ce 0x37e0a680df021f 0x49c36986950ab5) (w 0x40a0b0c72d0292 0x19c0224165824e 0x12641aa807a808b 0x19c0b08165008a)))) (q (q (q (w 0x14409380df029a 0x19f2022c14d021e 0x23fc022405180ba 0x23e437880e680cf) (w 0x27bc36b86f90542 0x2114073407b864e 0x1984494822911f2 0x19c03d88b30da6)) (q (w 0x15da033c045064e 0x7340c183790cd2 0x19c1f9856d09c6 0x4ec0228327002e) (w 0x166402e81d680cf 0xd4c47c85190452 0xc9c2b880e7062a 0x60203dc04500ce))) (q (q (w 0x1a4c114836f093a 0x1d641a988f90ede 0x5c2b8863307a6 0x114033807b064e) (w 0x1c72037c06f00cf 0x1ee19383fb09f2 0x23e406fc3fb01cd 0x1bc1f9832709c6)) (q (w 0x19c02281270f46 0x49c1af817080df 0x23e41508102821f 0x43c2cc832701ce) (w 0x1bc09381c907ee 0x1dba087c04500ce 0xfdc087871d06de 0x114093806f0392)))))))) (q (q (q (q (q (q (q (w 0x1ec022406f80ce 0x49c03381cb0012 0x1ac4334879880f7 0x1ec19388570e46) (w 0x49c0338045066e 0x147c1d78758821f 0xfdc3d3807b0042 0x19c03781cb021e)) (q (w 0x19b2022c045024e 0x1be2033c8c1012a 0xcda037c6f30932 0x256093807b86ae) (w 0x49c3f884cd0dad 0x53637885bc821f 0x18ba0b0c5610185 0x1b4a0b2c1790a8e))) (q (q (w 0x228c08741678d2a 0x5ac06e867682d7 0x11408a40dd821e 0x143c04a8166821f) (w 0x37401c855b0292 0x4ec04ac127008a 0x25402288bc822b 0x12641ab807282cf)) (q (w 0x1a2c08a833702ce 0x11409380950d22 0x43e0878353012b 0x1be037896f0189) (w 0xd4c08780bf0a56 0x2fe04a80451002 0x1a641a985890d25 0x25402280bf0d22)))) (q (q (q (w 0x43e1aa8240817f 0x25405f81270141 0x2fe4ee800c812b 0x152205cc0b90cc5) (w 0x456076801b0d7e 0x118439880350cd5 0x1bac34087010946 0x11a42cc80950dc2)) (q (w 0x1a0c26d807c82cf 0x193a03ec04b02ce 0x10bc18e84890386 0xf7c15c842682d7) (w 0xaf415f816b07c2 0x18dc3368289127a 0x10ac36586ed1356 0x12c0b38599012a))) (q (q (w 0x6c4082416b80fa 0x1f4025816702d6 0x15dc16780d4820b 0x11c0c1837501d6) (w 0x5c14480670186 0x19b449286c6808f 0x1204244848b008e 0x1f40828041064e)) (q (w 0x166404a842b02ce 0x1dfc23040418096 0x10602086770db2 0x32023c9f5025d) (w 0x19e04a804113b6 0x25402080b30019 0x4bc4b780b880fb 0x2fc2cc806700fa))))) (q (q (q (q (w 0x1061a980950082 0x254020882f025d 0x1f617e80678b32 0x13fc375864d0df1) (w 0x114c2ff842c8167 0x2e626d86790cfa 0x2ea05fc62f0b01 0x1f446080b30512)) (q (w 0x19c02080b30172 0x19e0c08041812a 0x4ba03ec0410d31 0x23b42f140b38f8a) (w 0x38405b80e3064e 0x2540338a0f0cde 0xa342b140b78082 0xac4438842d006e))) (q (q (w 0xb1416484c70872 0x1a3432c824d12ee 0x127c26d899b0cde 0x196201bc68f0946) (w 0xc9c24481c30fda 0x10ac05b80370d12 0x1a5c03e899b0cde 0x2540208067141e)) (q (w 0xdc1a9868a806f 0x10403380950f8a 0x1060588160806f 0x492033c2a705dd) (w 0x26bc17b82470512 0x1f621489a1010a 0x1d8436c83250299 0x29c06185d7076a)))) (q (q (q (w 0x19b414480670162 0x4bc03e86830e02 0x19e01b80950e9e 0x1f621a8433091d) (w 0x4bc1778513083d 0x85c2ff868100ce 0x105c08f406780ce 0x2de03380950e5e)) (q (w 0x1bb424d87930241 0xd6205cc09500ce 0x2e41a7846110ca 0x25bc05d40d5816e) (w 0x2de4fa80b70172 0x25405b80d501b9 0x404059406780ce 0x2de04a8067140a))) (q (q (w 0xe243ee800f0eb1 0x244c19380170d62 0x115406140b98042 0x1c8c1c585bd0e3a) (w 0x1fd418780b90e82 0xdc0108127064e 0x2ee05b809500ce 0x49c05d80b90edd)) (q (w 0x2dc0338037012a 0xdc50788bc806f 0x21b201bc09500ce 0xd5414a406786ae) (w 0x49c1f78170816f 0x2dc24d810f0206 0xf34098846a816f 0x4bc0a487468173)))))) (q (q (q (q (q (w 0xfbc42a40bb806e 0x50409780bb0316 0xcda05dc037028a 0x52405d80b700ce) (w 0x19e01b8095024e 0x50c3e240b7911a 0x25401b8067016e 0x8941794037824e)) (q (w 0xb2408a4067850a 0x2de2c78674812b 0x9f205dc02b13e1 0xc0206ac2090552) (w 0xc0405d40dd85b6 0x2002075c12f0a1e 0x12c16d812f0602 0xb6c36a41018e9e))) (q (q (w 0xe744f58414820b 0x3841b18576821f 0x80420e82b10996 0x456293822909c6) (w 0x90a08fc2db0f61 0x2c402f81990516 0x48608080c305d6 0x24f42f382c70aa5)) (q (w 0x68407080f70abe 0xe7c1b1801507b6 0x6bc0bc80b1073a 0x1b34126889100be) (w 0x10743c683da81c3 0x149c26484c706c6 0x3843ad4125864e 0x934448825f002e)))) (q (q (q (w 0x23e407381250ae2 0x10dc02f811503f6 0xbac0908327049a 0x3860618101082e) (w 0xb6c01586310da1 0x40407080dd020a 0x404082867a81c3 0x48627e88fc822b)) (q (w 0x45608a84170cee 0x45408280dd0cf5 0x8a06ec10101c2 0xd1447381b905b6) (w 0x1b4a070c0dd07fa 0x20fc2d4822904e6 0x60c39188f911fe 0x240c20b80430386))) (q (q (w 0x38419388eb10ae 0x47a021c0dd002e 0xbdc18483f3099a 0x10e08080dd0086) (w 0x80c16481e5091d 0x15fc46340dd84f2 0x1d0206ec24d01ba 0x9f2070c86f070a)) (q (w 0xea42e841058402 0x199c33e86f90132 0x8a424e84170da6 0x136c06e41158202) (w 0x188c35f86c90d96 0x149c21b80b10faa 0x40402182eb0daa 0x179c01e80c681bb))))) (q (q (q (q (w 0x1b6404c83eb0b96 0x38441f86bd0dae 0xbac09380dd0186 0x4040218417022a) (w 0x12541dd85c0807b 0xf434086770d06 0x105c080811505d6 0x4f41a987b0807b)) (q (w 0x1f7c20b8101007a 0xb6c080803d027a 0x10e24e8168807b 0x115c08082db0452) (w 0xb6c3b84099807a 0x23433640c787fa 0xaaa06ec6610cbe 0x1b2c26e82b1012a))) (q (q (w 0x5e4100819d0336 0x93402f8509098e 0x25629380c301ba 0x237c33b80a90111) (w 0x258c061882d012a 0x23fc1148027083a 0x49c06382db075a 0x264231845d0202)) (q (w 0x138c3d64027807a 0xb204ac2db0b26 0xb6c36a812906a6 0xf404c80270202) (w 0x363d6800c804f 0x1fd4489806301e9 0x3240a3859f060e 0xf1c01481270cee)))) (q (q (q (w 0xf60048120805b 0x4b2016c10b0059 0x1b4c2be805300c6 0xf4016849d012e) (w 0x341148027002e 0x197424e8138801b 0x1d9c01480b1001a 0xb6c11480270012)) (q (w 0x1b5400287b0801b 0xfec0828932805b 0x49c19383571372 0x93400487670162) (w 0x42c01682290052 0x3201ec00d004e 0x6643c3409986ae 0x83402f8509061e))) (q (q (w 0x1d9c00586bd06ca 0x9c08580290012 0xf616d8099007a 0x17e0a383570b3d) (w 0x34013803d0cee 0xf41a9800c807b 0x1600286d0801b 0x3aa01ec50f0175)) (q (w 0x25404cc00d05b6 0x4f204ac74f001a 0x25604a82db001a 0xb204cc0990e9d) (w 0x25400680270fbe 0x1c3a04ac2db0132 0xc04013c027005a 0x12743a74099801a))))))) (q (q (q (q (q (w 0x25404c82290cfa 0xb6c00680270fbe 0xb6c40086fe804f 0x9c1a9800d0256) (w 0x9e01586d0801b 0xae01e800d0245 0x132c263838106cd 0xe0bf8002812b)) (q (w 0x26600682db0eed 0xdcc1fd88ab0609 0x283446b800e8177 0x5c08686bb130e) (w 0x3409380410176 0x2c406180a702c6 0x8240e38002801f 0x1c8c2094041887e))) (q (q (w 0x114c1d8804100ae 0x282c14b87db0f82 0x2bc061800f13d2 0x142c23480b1015a) (w 0x1c1c04c85050a22 0x3401582db0452 0x1641258002801f 0x35413e843f00b6)) (q (w 0x1b3c36986450e1a 0x11a400784170a16 0xb6c38382290056 0x45c04c8163001a) (w 0x26409381aa8007 0x3435d400f8006 0xc3435883188083 0xd443a980598fea)))) (q (q (q (w 0x1040cf80d500aa 0x2c40068127001e 0x149c01480090ece 0x26428582db0452) (w 0x7e2001c02b0006 0x15d2007c02705b6 0x163c360402b864e 0x23f43a186c08083)) (q (w 0x3409784a3069e 0xb6c114800f0006 0x16e0898662801f 0x3c056c01d0d9d) (w 0xb4097400f801a 0xd5c02940bb85b6 0x2b4001800f025e 0x67c06a400f801a))) (q (q (w 0x2b63a3800e80a7 0x16402a80530d75 0x1d4c2858527024e 0x2c416d8229069e) (w 0x105c00487670052 0xc007803d015a 0x7433c4003801a 0x138a007c003001a)) (q (w 0x67c293875308f6 0x19f422986790452 0xb6c00781630d02 0x3400186790cae) (w 0x19da00ec00f1002 0x3c0b186811146 0xc33b805f0006 0xd3447e4003803a))))) (q (q (q (q (w 0x2643a98003001f 0x48a001c00306a6 0xc387401d9002 0x3416d8229126e) (w 0xce42de40038006 0x244300400d8642 0x8bc305403d8c06 0x128c3a440538006)) (q (w 0x105c30140598c0e 0x24616e800300bf 0x1c1a04cc5d30bad 0x19fc30340ad85c6) (w 0x31e41f81208187 0x8a2064c1cf0451 0x7ec0ed40d5834e 0x3860fd82e481bb))) (q (q (w 0x1eb2075c1fb0e0d 0x7ec271410183f6 0x4360fd812c820b 0x8a08ac1fb0ee1) (w 0x7ec384402383f6 0x47e0fd816c822f 0x4f2090c1fb0605 0x2f4114412383f6)) (q (w 0xb60fd802c817b 0x1d9a092c8f90451 0x11ec08240098012 0x4a60018156824f) (w 0x16616e800300b2 0x4b6082815f0e39 0x4bc24e809b0015 0x16c430184770122)))) (w 0x1660018059102e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12953534495),(2,128657893703713),(4,704545),(5,79172287078433),(6,120410953326706),(7,15772426459),(8,657604719695413264),(9,164713282907300581937537245383196120678425),(11,1794187),(12,71032915162900064906256417),(13,14351832620417824284678),(14,131957100691642),(15,1080982120619196528),(16,8670956108524597166144),(17,1040455773166305327),(18,131957167767771),(19,128657894416490),(20,442401),(21,1058466319290867744),(22,1053965465556475937),(23,8486511185786645037089),(24,1393962651314664880570083367646480179606536209),(25,737845512785097024938428432422),(26,20273059675297900876215268911184486446),(27,136352328269855),(28,8265006138415519318049),(29,1008911880251473953),(30,1008926173901881374),(31,14630633526),(32,8486484127351483146272),(33,1080987063320698912),(34,9150643533478849101855),(35,1117024664419254392),(36,563016481593106488),(37,12483190894),(38,2474738731406031344628186470563871),(39,9150593972439786348608),(40,1080966173338058799),(41,1080970025924542575),(44,1058469070687912094),(45,126452024918063),(46,8188207151),(47,123155905773598),(48,8854729920146313699360),(50,614066017663796609091663044638),(51,508942495712092192),(52,10671218791),(53,9150639008438341681184),(55,614090803668301655893244043296),(56,15705260142),(57,8855301933377975492641),(58,1523766),(59,37783212016550047476310048),(60,15704375350),(61,1085490668384796705),(62,68727664844860),(63,1008911880251703329),(64,614084153838788831543887847446),(65,37783470306988179847577632),(66,15704932475),(67,1121520566727778418),(68,65893319875759999275188246),(69,1013393482733314071),(70,37783175050993312379396127),(71,67707889516568129596506134),(72,123158255845408),(73,8855446067260836151329),(74,836884343037607851222110715922),(75,131956093378672),(76,8043465031458163974199),(78,1008926175781142560),(79,9731956782),(80,123707944321057),(81,1121528813870399654),(84,117658348617751),(86,131956831674479),(89,1080990367292014656),(90,9150449838560012861473),(91,8043618154394042187808),(92,581883202423697859108082778138),(93,1053965471060017185),(94,8264938577274283081761),(95,594245072801799372982586802216),(96,1085491768768553075),(97,1035914783902015518),(98,131957099823215),(99,129207717552243),(100,129204227498030),(101,1080992568462753888),(102,16711630958),(103,74960485077468777860562974),(104,123159932485664),(105,292766964819157017),(106,127004801294382),(107,67704310442866373810380832),(108,69820004526785198222139414),(109,128658296487983),(110,837764100167647279),(111,1058466322512584838),(112,105565599809583),(114,131956496031856),(115,1058466873409618054),(116,172866049648598676195836967355507195020854825821929489),(117,131956831281199),(119,9150593972442068049978),(120,7084387479601428234272),(122,707150362641645626),(124,131956831371311),(125,1085491218139840536),(127,594267438519785069531676008473),(128,131957099716655),(129,8855450570860463521825),(130,1058470171944370223),(131,14429413491),(133,7718420539),(134,71032472414011353874718767),(135,8670956056294036078614),(136,75264524642091273853288628),(137,8188125231),(138,9187564044875917443119),(139,8855085709465080946720),(140,1053947874108768303),(141,132505580568600),(142,71032915320488666857955383),(143,711631420736790558),(144,1058472920454414383),(145,131949046652975),(146,127007150104622),(147,581898014015436878710384746534),(148,106115355623534),(149,15772475506),(150,581898317464719174700598968367),(151,999534),(153,1053925883876073496),(155,8265006138415385100321),(156,8855419003328787046422),(157,1008911873942487071),(159,594277112176858300195715604511),(161,1085473073916026911),(165,711654513233231905),(167,8117400657879807271056),(168,9187564045975429071021),(169,1008911880117420065),(172,1008911879848984609),(177,16711630971),(178,1080899647851282467),(190,2495035989034939175332391986462742),(194,1116972981198831730),(195,124804368777350),(197,102264246067216),(198,95117554827398),(203,16712081561),(208,10847144907794660253702),(209,102265051373596),(210,119856968876056),(212,118207701319704),(214,128657893843040),(217,1753174),(224,1080969474289303585),(226,34760712756848120325087279),(228,1013415479879106593),(229,105563720744993),(232,1085496717980688557),(234,136354476040344),(235,614090799536235486981126357023),(236,33550089823267360696696854),(238,136355146326136),(241,1008889883777048600),(243,15704481846),(244,1053965466295074863),(246,11031603344631304355874),(251,1121528813870096557),(263,9187563984394925236271),(268,8389509211),(269,1058472919313989746),(271,309521886154502435021900972058),(283,128653062004760),(288,864778000075456545),(292,1053968765031506022),(296,102816485367922),(297,1080983764853334048),(298,16711360657),(301,67077793128495),(307,1008911879848075288),(312,4169256924873861890073),(321,63229502382127),(325,13355376662),(333,9187582053775727329394),(352,4501298320399858393117),(357,131956831674490),(358,864777997994369054),(359,105565599793213),(367,1080992564033568798),(371,986403777450614816),(376,35738154827808),(377,35737886392352),(388,123709756727410),(389,127008223748210),(393,4243043903368260214809),(406,117657073311859),(411,1008911880251637793),(415,508963939007602735),(418,127008761372838),(428,136352327991353),(439,120410819158130),(441,120410953375858),(444,120410684416114),(446,8338910223695174844530),(447,8080637785666051260531),(453,131956429529232),(458,105561505775707),(459,123709756498077),(460,4243142982560129671193),(463,5839044630),(464,292764214899236889),(468,1843353),(470,16712081633),(477,16175079577),(484,549489738181656650),(485,37783138157505163483897887),(492,8486150854382591680561),(498,53332421107741),(505,129208120270962),(508,842271545871089778),(509,14832853149),(510,15705333875),(511,120410952581174),(513,4464404830053214715921),(514,499952891126800416),(516,4501523517975896342554),(517,72543814183016161840848928),(518,124808731189362),(520,4501523518525920698442),(522,6510313504),(523,794656),(525,37783175050993310567456799),(527,8121122872),(528,309521584070639497802768932919),(532,15705358563),(533,15436898419),(544,4058747620858488348719),(549,594269254159224477484390285342),(555,2040033),(556,4612122903329330561056),(560,562985691509096480),(563,62129789829168),(565,563017030879117372),(570,4169459615997977174063),(574,292764215704543257),(577,1080993118353195178),(578,33248670020594948546748430),(583,563017031416119356),(599,136905641074802),(602,16711950481),(608,132506923581645),(610,127008760782983),(614,6509821983),(617,1058473471284658290),(618,66528238559257),(623,13724918087124272185396),(626,124259109585010),(629,7084234334675854352448),(630,8634085138373972074527),(634,7718420571),(637,986399381619105906),(643,15704481907),(646,15705260155),(655,990912325082046578),(657,292764215570333721),(658,1080993112984207494),(660,8265123235304366096417),(661,8188182593),(666,563009333223759931),(669,12885901422),(671,4169256924873861881881),(674,1080930438875078768),(675,508942495175229478),(676,14315123789751604543522),(677,15089887040847405711394),(683,131956026073200),(684,3186983),(695,711649014735487006),(700,3187027),(701,1053968771675185248),(702,1080944184179867760),(705,1080950779638833182),(711,68725987041312),(715,292764765259030545),(716,12483256435),(717,563003285842698272),(739,292764215570325529),(761,98968060395688),(774,563012083009462319),(777,770182610516664370),(779,837749804301860922),(783,14630740083),(784,1117012562409168989),(787,6510272544),(790,83571139043352),(794,8855419042361449373723),(796,8855139752660340957216),(798,16711868620),(799,9150639008432972496928),(802,1035951066040360999),(803,8188157999),(806,68727664943207),(808,119857371529246),(810,4612194960922563051549),(814,14630674542),(831,8188207207),(842,8188207211),(853,136354610167922),(856,71032472535632734613201010),(857,1080969472007086127),(859,1008926173902381086),(860,1080987063321100335),(861,126456320450662),(882,1080992568060010586),(884,1035947769317416999),(894,8855419042360442961952),(898,1080969473349263407),(901,4612231017210728374301),(903,15704997998),(906,942134),(907,6510092319),(909,544971292731129894),(910,129207382008018),(912,128653464551454),(915,7382720566),(916,8389509227),(919,1080990366889271354),(920,562985691509030944),(923,119856968982552),(925,3800421123141765816351),(927,1080990369036755034),(928,1974484),(931,123157785567328),(933,8633630217082751082527),(934,1035951074228092960),(936,4464575984431777832985),(937,14631256187),(938,4464503914743111925791),(939,80273610948732),(940,864771402066083904),(942,463901001544753174),(943,91812912316438),(944,14430077081),(946,1008926176183844896),(948,8043645190834743615543),(949,4280162600086766542898),(951,1843412),(954,71032730596361443035799634),(958,1053947878404218944),(959,1117015865775882297),(971,74962256118040382444666910),(975,119857371635742),(977,1008911880251736097),(983,1053965465556877359),(985,16108069036),(993,436884901741330463),(994,1080990367291924544),(998,1116979576859156510),(999,9150639008432972570679),(1000,14630740022),(1001,63228026216470),(1002,517963990765592607),(1003,16174997657),(1005,981868287690530839),(1007,132506923622514),(1008,4501523521824455581746),(1010,1116976274834137143),(1011,119859653337152),(1013,463901551636111382),(1015,132506184318992),(1016,9150593972440189042721),(1018,129207314727054),(1019,990912328639144093),(1020,1116998271307816990),(1024,15704998011),(1025,102265185591326),(1026,554655170651310261786093281305),(1030,986406529451647123),(1035,1058472916629209118),(1036,67078330368097),(1041,123159933050976),(1044,8486213926217247629345),(1046,1974477),(1047,131956831387759),(1055,1843415),(1058,221),(1061,508942496047685664),(1063,118211594076295),(1067,14698496154),(1069,562985691509047322),(1078,1080990369439408224),(1089,562982392370028573),(1093,53332488495136),(1094,105565599416384),(1095,129207314636957),(1096,391843957598208031),(1097,105560498765883),(1098,37783433278374451018612767),(1099,118211594502279),(1104,4612235493320014839850),(1106,129207382007955),(1107,4501415414540529909791),(1114,5903674260600472608903),(1116,119859653230656),(1119,129207314268231),(1133,63475173277808086433841299),(1134,792727004046802990),(1135,16711778457),(1139,127558852821207),(1140,8855148803294063091727),(1142,120410080518298),(1150,15772377292),(1151,16175161563),(1152,127558852329607),(1155,1302574),(1157,508942495779250208),(1160,716158662482206859),(1161,15772377242),(1167,1121530463808970936),(1172,4464621008333423632416),(1174,1040418383730794526),(1179,128658296397871),(1181,4058499894839288782865),(1185,981863890114289680),(1188,1531950),(1193,1117019159478525991),(1195,391843957598109727),(1198,1080949679992610877),(1200,8633940996796946661425),(1201,16712081623),(1219,131953878589552),(1222,131957099815024),(1224,66498779238544706291048588),(1233,1053944577990287390),(1237,981886981669904411),(1240,128653464657950),(1242,119856432111632),(1248,9187564045425672847533),(1253,1058470170803527819),(1257,117655999504470),(1261,128658296504431),(1262,1053968769125048378),(1263,1053968771272532058),(1264,131949650665584),(1276,4464621008332886638617),(1283,8486367051903113371681),(1286,136351925100664),(1287,1053968769527701568),(1288,864776896872423488),(1289,1053968767246000158),(1290,304929558669131933395574768967812839014544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ea04dc3fb0259 0x24400180591346 0xb74094400385ba 0xa029c2dd00a6) (w 0x19fa001c05306a6 0x1fe423040539006 0x184403d80ce80b3 0xc01b860b0bf2)) (q (w 0xc01b860700a6 0x24600180b280a7 0x14a059c2cb00a5 0x1f1444940bb920e) (w 0x261a067c0030cde 0xa2405d80f91216 0xc44640cf819e 0x1a6428288188253))) (q (q (w 0xc337868b0f8a 0x4c60798912825b 0x1d1c3a981550346 0x33c09680530166) (w 0x2cc50680468167 0x14c0348128808f 0x19da034c0030d1e 0x2ce034841701ae)) (q (w 0x2a067c113120d 0x2cc097800b86ae 0xde446d4047808e 0x294488875701af) (w 0xa2438d827b048e 0x35c30b412981e6 0x91c05285051222 0x22d438d827b0252)))) (q (q (q (w 0x68c0c5819f01e6 0x11c2cc86bb0ea6 0x5740ad81e3120e 0x14c034828902aa) (w 0x33a023c0b3026a 0x14c02386cf0e8e 0x1bac08980ba808f 0x182a023c047141a)) (q (w 0x11c40180c306a6 0x14e4838003006e 0x49c3a9406981f2 0x1aec4c3819f08a6) (w 0xd4c02980eb00d2 0x28340344053808e 0xd4c023405380a6 0x58c048404780a6))) (q (q (w 0x3340234053808e 0x181c24d860a80d3 0x2ce14383988123 0x11c0b1864d0d05) (w 0x37a05dc67d0cf2 0x13d429440c3864e 0x126c44a86ec819f 0x9340238163027e)) (q (w 0x9409780910e7e 0x14c023842b02c6 0x58c07c89070176 0x105c4364053808e) (w 0x1ac43b740bb80d2 0x1cc41ec80e5030e 0x2ec1aa8017004a 0x14c00187c50e5e))))) (q (q (q (q (w 0x2fa05dc069105e 0x162c26f848f00ee 0xfa41f381df0a96 0x70c05c807d0e62) (w 0x229c142828102f6 0x2ec39f80ed08c2 0x1f142c1882f0586 0x11a400180690e5e)) (q (w 0x14c023816309e2 0x22fc2204053920e 0x14a010c68f0042 0x14e023816301f2) (w 0x1f140a480ad0121 0x14c001806910da 0x3ac48380a080ef 0xc029807700d2))) (q (q (w 0x11c260863c80a7 0x23a03bc42b00a6 0x1dc0d980b111fa 0x1de02985f9069e) (w 0x1f6023896300a5 0x1bb436583650099 0x1a22026c24d0c22 0x1dd2046c68b011a)) (q (w 0x2342fd40918c26 0x225446f85c8811b 0x242056c24d0626 0x2b435b860106ca) (w 0x23f4026808d0586 0xc1a7807d0366 0x14c215806902c6 0x13603b824d008e)))) (q (q (q (w 0x6cc2e080ab011d 0x136483804c80ef 0xb0c15581fd08b1 0x1a3c36786ed049a) (w 0xc02684a30cf2 0x136034804702c6 0x2c413d843d073d 0xa1c46f85d680fb)) (q (w 0x1a6430886ed00fa 0x1f60d980470006 0x1722047c0b70ced 0x180416188df01a6) (w 0x237c2e540918d12 0x2442c78603100a 0x241c47f807d011e 0xd3c31e80690006))) (q (q (w 0x10203ec04700a6 0x83c25186cf11fe 0x14c034804d00fa 0x241c19b4041808e) (w 0x1a203ec357009b 0x2e02080530016 0x58c00581130d9d 0x14c023804100fa)) (q (w 0x11c02983ad0006 0xd601a87308017 0x17e2020c28708c1 0x241c2fd4047920e) (w 0x1a61fd88a480a7 0x183c16687cd083d 0x241c001800b008a 0x19bc494867c811f)))))) (q (q (q (q (q (w 0x246001808f0d02 0x142c001805d0d25 0x4ba055c091011e 0xa2428582f3038a) (w 0x2ac04880ad811e 0x2dc12d86f8816f 0x244285808f0156 0x2ae00c86b88123)) (q (w 0xdfa028c051011d 0x107408240b7864e 0x1dac26386c50173 0x934085849d0a8a) (w 0x24047859900a2 0xa0c37c40518122 0x14604780510d02 0x1c2c34481310bc5))) (q (q (w 0x19bc34586990b1e 0x2c02285fb0d2e 0x135407d40918006 0x1a5c048869909b6) (w 0x3ba048c0510006 0x166c36440bb8006 0x1b408640bf91fe 0x1b5c05f870080db)) (q (w 0x24402880bb015a 0x12a048c05106a6 0xc01c86770032 0x131c05c86bc8097) (w 0x6436c84db0842 0x142c126800900f6 0x23c028804b0216 0x23e001800b0122)))) (q (q (q (w 0x23c30780190dad 0x2c022804b0216 0x1441a980910006 0x12e095800a808b) (w 0x640974045808a 0x23e066804480a3 0x11f42e583b70089 0x19dc12680030d16)) (q (w 0x2b608e85288123 0xc337811d0d11 0x37424340b98016 0x105205dc017064e) (w 0x2fe33b80030072 0x39a034c0690f45 0xc941a881250716 0x1ecc05d800b11fa))) (q (q (w 0x104205dc8fd069e 0x19dc341867507c6 0x1a62066c04502c6 0x26ac204408d811a) (w 0x23445086110d96 0x93402281630006 0x70c48381b3019a 0x1b2a06bc0bb0906)) (q (w 0x225435e40dd8fc2 0x23406e84170c06 0x37620e824d0366 0x58c00180d7120e) (w 0x6cc18e80cd008a 0x1adc1e440d78176 0x14a41b2840901da 0xc7406680d7120e))))) (q (q (q (q (w 0x2ec02281630006 0x241c01c40cd8366 0x37e001809d01af 0x37c48380ad01b9) (w 0x18f40d980cd0902 0x2c02281630006 0x19da056c4970176 0x112c30140cd8dfa)) (q (w 0x105c04840df8006 0x39620b86bc8123 0x1b8c37d80e90b69 0x23407288950c6e) (w 0xc06f80910366 0x58c278800b08d2 0xd44066824d008a 0x13448380bb015a))) (q (q (w 0x136056800306a2 0x23e33e849d011d 0x102c097849d04a5 0x2b602281630006) (w 0xc067849d0125 0x334055812e819b 0x58c0058003015a 0x2ec02680ab808a)) (q (w 0x2ec46f8076809b 0x1140268963105a 0x2b6275868880ef 0x2cc2e4858f0b95) (w 0x6cc46f8099015a 0xc4b1882d00ee 0x1de022804d0176 0x20b446f835702b1)))) (q (q (q (w 0x114001804d00ee 0x220c07b85e2809b 0x1a64029824d0056 0x634001866f0d16) (w 0x2c0268327024a 0xb042f74077802e 0x184401580f70133 0xb0c235402b8a6a)) (q (w 0x2fc126802b0db2 0x63407383dd00ee 0x121c092848b120e 0x58c0058017064e) (w 0xae02680c9008a 0x241c1a8809101bd 0x23203bc0450c7a 0x1dc0d9808d920e))) (q (q (w 0x24601580030cde 0x1842056c02b0139 0x39205dc6cb0faa 0x1dd205fc24d112a) (w 0x2fc30086b706ca 0x6cc02680c90176 0x1dc056809101ba 0xc02281630056)) (q (w 0x10c085402b920e 0x272015c02b011e 0x1b2a021c02b11fe 0x10c05c8731023a) (w 0x258c0a882130366 0xac47f84931382 0xae026800b008a 0x4dc483806d0185))))))) (q (q (q (q (q (q (w 0x63201cc0030072 0x5c092890700d2 0x26c3d14043864e 0x9340b180510006) (w 0xac02280430072 0x146001800b009a 0x1b4a034c48b08cd 0xe402180510506)) (q (w 0x134005800311fe 0x23433740398056 0xe401580090006 0x14600180d68087) (w 0x56c1338255066d 0x1b400c810a80db 0x2c43af88dc8033 0xcdc05e8603013e))) (q (q (w 0x241c06480090006 0x10c028824d0032 0x134022800b0006 0x26440a940198056) (w 0xd5c0f8884502b2 0x2ac4e081f70e82 0x2c02280030032 0xe40158135009a)) (q (w 0x661d485b88017 0x2e02284570015 0x1a4c344849d0431 0x2c025402b8d32) (w 0x1a4c24c86908017 0x1b4c48380728073 0x284021c0050932 0x87431f40458006)))) (q (q (q (w 0x404097404b8dde 0xc01b8046809b 0x19ec4008694808f 0xb7a028c67d0016) (w 0x241c00180370016 0x182a036c00b009a 0x12c4834073920e 0x1df428789a3000a)) (q (w 0x2c001803700da 0x10c097404b80a2 0xc01b80528087 0x1b6400804c80a7) (w 0xe438740778016 0x7201cc0030016 0x314097401d8016 0x1c3a046c00b1002))) (q (q (w 0x1042e7408f8016 0x9544b087308083 0x23404784990006 0x2c028804b0072) (w 0x23404784990082 0x10600580510072 0x49412a832106c1 0x24604b80170afa)) (q (w 0x1b9431a83e3043d 0x7402588010122 0xe4028808d0586 0x2c02086ef011e) (w 0x12e07f85d0803b 0x1040468039003a 0x2004065804100e6 0x76005806d0016))))) (q (q (q (q (w 0x2004001804d0085 0x23a00ec01d0016 0x2c01c805100de 0x126406985ce8083) (w 0x31402580c50586 0x200416f808f077e 0x14400e80390082 0x7603b89070016)) (q (w 0x200400e8045025d 0x2c03689070016 0x283c23089da803b 0xe600589dd0006) (w 0xd649b86dd0069 0x10612684710555 0x5420d839f0129 0x15642bc81a10002))) (q (q (w 0x88439840018a92 0x93413a8000802b 0x2bc00d885a8003 0x542a4800104fa) (w 0x18a436d85ab0082 0xb0c49b8035093e 0x61428281049a 0x400ac9071425)) (q (w 0x277400e83570072 0x20044ed8003141e 0x23c2bd800b126e 0x241c50340018016) (w 0x23c016857b093e 0x2c0018001000a 0x52000c01d06a6 0x23c49b8003006e)))) (q (q (q (w 0x21c3a040058016 0x4214801d002b 0x277a00dc0050016 0x27744ed801b0796) (w 0x23c0008003141e 0xefc2e740018016 0x127c1df85cc8037 0x42bd80d30036)) (q (w 0x283c4ee89db0586 0x14001800b011e 0x2c49b89068003 0x23c0008a13011e) (w 0x241c30840018016 0x6e016807c800b 0x1600180370009 0x14001803700b1))) (q (q (w 0x164838053008e 0x2c00284a100d5 0x2c00d8003011e 0xd4c001808f003a) (w 0xd0c1ea4005803a 0x9343af80a28037 0x17ec01ac0b107fa 0x240201bc9630366)) (q (w 0xfec28f403981aa 0x1012020c0170eb2 0x10e4b181b307c6 0x28442f180e30061) (w 0x10c3448041059e 0x17ec34585a1006e 0x2004001866f0d32 0xd5c253808f0016)))))) (q (q (q (q (q (w 0x74002845d0072 0xdc400d40318002 0x185c00dc82d061a 0x111c1e3801701ea) (w 0x2c1fe884508ba 0x224000801d000a 0x6cc33b85f90162 0xde00e800512c6)) (q (w 0x5c2b780f70035 0x180c308859b0c02 0x258c0d98037006a 0x117422380310072) (w 0x400283fd108a 0x222a00dc00b003a 0x19dc2f0803587e2 0x26430840378d06))) (q (q (w 0x220c46f85b68073 0x180c01a85d88083 0x93401c80b30082 0x20041a7801b006e) (w 0x144b181b30016 0x285200dc031003a 0x53c088829f0322 0x5dc0028001003a)) (q (w 0x247c13f80f10006 0x12bc1c683bd0722 0xc400d834f0e82 0x74002800306ae) (w 0x1f200dc9070002 0x6e00d801d0006 0x3cc3a0836f07ad 0xf741f885e901c2)))) (q (q (q (w 0x166c44583fd0d86 0xb408a86910dea 0xc00d84a10f5e 0x74002808f0016) (w 0xd4c00e40018002 0x166c33640018002 0xa6c48f40038cbe 0x60008074800b)) (q (w 0x2e3458a110829 0x200dc2a50001 0x944000401d85b2 0xd61fc80008063) (w 0x201bc1090001 0x2524000403981fa 0x10e17080008083 0x2022c2b50001))) (q (q (w 0x13ec0004047856e 0x1463fb80008097 0x2019c01b0065 0x223c00040539396) (w 0x1ae00d817c80b3 0x2036c1d10001 0x2034000406f872e 0x600f800080e7)) (q (w 0x1a62009c01b0025 0x1aaa00dc5010512 0x140c380401f86e6 0x8dc09740758d92) (w 0x1f6280869880ef 0x52a00dc01b0f9d 0x21e03784b5077e 0x102044c4b50481))))) (q (q (q (q (w 0x7b4019408d81f2 0x9430f403383c2 0x136c144841e811f 0x102048c6ed0d1e) (w 0x237c2e640958226 0x130434786070b8e 0x26600e808d0856 0x130446f83a10b99)) (q (w 0x4bc020842b03fe 0x1a3c303808d0132 0x74048408d803a 0x104089808d0dd6) (w 0x10406d804100b6 0x1c0446f862c80b7 0x13fc4ab8755050e 0x13fc34c810713a6))) (q (q (w 0x141a046c0c1003a 0x1bb40cf808d011e 0x104215805b09fe 0x19b402d84ff0c22) (w 0x212a02dc05b09fe 0x87403385470066 0x1862033c2810067 0x4ba046c17b02ca)) (q (w 0x246308808f925a 0x8140e18069090d 0x149c020801d0d66 0x141c30f832713c2) (w 0xc543ab406989fe 0x15448987f5006e 0x141c083832d00d2 0x1c12034c4ff0c3e)))) (q (q (q (w 0x18f42e885c706a2 0x2663498041076e 0x25741a58063022d 0x2dc0c38039062a) (w 0xc9c00b8025012e 0x2640d980b10272 0x4bc24e869303ae 0x10402680690082)) (q (w 0x13600e805b00d2 0x187c06384170db1 0x4a031c12f09fe 0x1b64380828707ca) (w 0x1b8c08d86990d96 0x1242ea40138c6e 0x1f940ec80a70352 0x4c1a78761009e))) (q (q (w 0x10447f883f12c6 0x1da2009c04d00c6 0x1f4c34481d911be 0x2c4020882d11fe) (w 0x764087877e8093 0x10406380590016 0x18c0d980490162 0x6cc05880490102)) (q (w 0x2e02680630026 0xc541ab80370021 0x4600b87f51226 0x8a005c01d0015) (w 0x4e1a288e70372 0x128434887cf03b1 0xde0588023825e 0x13408a85070045)))))))) (q (q (q (q (q (q (q (w 0xff400981b30162 0x8e020805b0016 0x141c1a98647004d 0x13401180410016) (w 0x182c24e808e8017 0x2c02d86110082 0x2c063805e8047 0x62013c00b007a)) (q (w 0xeb43e6860f09aa 0x660058023004e 0x182402d84a10121 0x1c54020800b0032) (w 0x10cc23a86de8017 0xcac02940198862 0x9e01c88ec8047 0xfec186838500a1))) (q (q (w 0x1e8c01383210f46 0x2c0e480278016 0x9e00e802700de 0x2c020805d0125) (w 0xe600e80270c3e 0x10432e849d0205 0x7401c800b004e 0x9c0a1800a804f)) (q (w 0x1ec0134039803a 0x194307400b8016 0x9c1d683bb0c22 0x7401c85fb0016) (w 0x174432a85b68017 0x9e31c82870bae 0x10201cc77f1215 0xc9c039403d822a)))) (q (q (q (w 0x2e021800a8093 0x1ca434c404d8256 0x1d4434b404f8d22 0x1462e186590d1e) (w 0x4485813b0bf5 0x600583590082 0x1042cb84cd0fdd 0x16e030804080a7)) (q (w 0x14aa02fc3f30049 0x404143890b131a 0x18608080770082 0x18e020800b00be) (w 0x199c332860d0cd9 0x2c02f806300cb 0x17c080804f0082 0x1742031c0410016))) (q (q (w 0x184020406984b6 0x14ac138855680c3 0x1cdc034406f8082 0x762034c04100de) (w 0x404038406f850e 0x18e0208063009a 0x1ce34884a1009d 0x103417340778082)) (q (w 0x14ac04281ad008a 0xf600587df007a 0x11625081d90cc9 0x258c002827f007a) (w 0xd4c00580410fbe 0x1f7c4b180a900ee 0x46201ec00b00c6 0x11409740778a1a))))) (q (q (q (q (w 0x1043ef800504fe 0x14341a9800b12c6 0xf403b800b0fbe 0x18c3ef89630152) (w 0x225a002c00b0082 0x8432c403d86e6 0x9a010c00b0082 0x1982013c04100b2)) (q (w 0x6cc013862708ae 0x12c292803d0042 0x10740058327002e 0x1402080eb004a) (w 0x13c03080648043 0x1402080eb0042 0x23fc21480148043 0x56002800b0042))) (q (q (w 0x14fc0d240219172 0x692012c03f0082 0x155c07c4027814e 0x16e429185f6809f) (w 0x3ac027821d004a 0x3ac01080258082 0x13e00a80050082 0x10434784a30041)) (q (w 0xd5c4da4021800a 0x1041438597025e 0x13c00a803f034a 0x5600a86510042) (w 0x198c2e680a700dd 0x10400a84a3023e 0x1601080050016 0x5600580d90cb1)))) (q (q (q (w 0x127434887df0d25 0x10400a812f0942 0x29c002869706b2 0x17ec2e1800b0cb2) (w 0x543f5868e802b 0x17ec2e18659014e 0x5600283590082 0xd6418480530001)) (q (w 0x600a800b000a 0x4402584c50309 0x2c1f9805f064e 0x3640ee4011802e) (w 0x12e005852b0043 0x4402581e70a75 0x10400080a90b2e 0x600a800506b2))) (q (q (w 0x2c020812100e1 0xd64034805a8097 0xd4272830c809f 0x6e42f940358016) (w 0xdf4269821b0062 0x1e01a8007062a 0x13c018c06d0982 0x1c400583f30046)) (q (w 0x5400280010096 0xd605381d88003 0x2c09085cf0cca 0xc2025c0410942) (w 0x1141f980110046 0x75c02580a90b2e 0x1040008527093a 0x2c00a800506b2)))))) (q (q (q (q (q (w 0x47c40b87208003 0x600580410002 0xc9c024803d0309 0x9ea008c00b002e) (w 0x4bc02080318dd2 0x41ac8011007e 0x75438e4011800a 0x1161ff83730116)) (q (w 0x1143ed80270e4d 0x4600580050022 0x44214801f00e1 0x4600580050002) (w 0x12144a9821500d5 0x7e448895705e6 0x9e0d9828b0fe9 0x14ac0138055003d))) (q (q (w 0x7e0d983590082 0x27e433083530ccd 0x7c2df866b082e 0xc4295401f8082) (w 0xd5c2ce40278082 0x400f8025004e 0xd6400880a90b2e 0x7e0208015000a)) (q (w 0x7c03c874b0a55 0x541ac80110366 0xd42e64011800a 0x10400884a30cc6) (w 0x14000801506b2 0x124427856e8023 0x4ba00ac01706e6 0x2c00fc041023e)))) (q (q (q (w 0x26c400a879e804b 0x9ec05280a9004a 0x442fb8607033e 0x10400283590002) (w 0x128439440018016 0x1a64020804d0d22 0x224004804100a2 0x4ca002c00100fe)) (q (w 0x504020804d046e 0x20a2008c001000a 0x2402080110e76 0x1fc04483590052) (w 0x20a2008c0050002 0x16e4308808f0ea2 0x2d40028011023e 0x2403f80290112))) (q (q (w 0x10c00580410002 0x1612486ec8003 0xc9c024803d0a49 0x1912008c00b002e) (w 0x740004015882e 0x2c3ef805e8003 0x215c0238486802f 0xc9c00088df0676)) (q (w 0xc63bf8956804f 0x6cc0208015082e 0x114c19f40118022 0x198433586670cc6) (w 0x1043cb80110cb2 0x1fba008c027002e 0x105c345877f0b2e 0x20c01240158082))))) (q (q (q (q (w 0x1fe4301860f0c22 0x9c00880150bf6 0x56411805c8023 0x1a6434485030129) (w 0x9544da40278d1e 0x1ba42ab821d1276 0x14ac02080eb0002 0xd6013804101d6)) (q (w 0x182c485819f00cd 0x18142fd85f70c0e 0x13407580350be2 0xd600884690082) (w 0x64140808d0065 0x1ba42ab821d0f86 0x14ec02080eb1046 0x10200cc04101d6))) (q (q (w 0x1d2015c0110056 0x10412d80411252 0x34400880350056 0x155c0eb40338022) (w 0x44020802b0066 0xae0058817006a 0x3ac01f8019004d 0xd401587970082)) (q (w 0x6600884690082 0x2015c00b0fbd 0xd600c8033832e 0x4c2608023000d) (w 0x2c02083f300da 0x19b2003c0190022 0x1f5c0004013872a 0x1d543e840198032)))) (q (q (q (w 0x8e02086e900ea 0x9c01180950e99 0x4400380190366 0x1e7c0124007806a) (w 0x115c003c011000e 0x3e00780068023 0x2c007812b004d 0x81c14489528033)) (q (w 0x24a42d9402385e6 0x1c14011805711d2 0x4ac020812306aa 0x1c00880190016) (w 0x1e00380010776 0x197c33184a30025 0x104007812b000e 0x3c32840078016))) (q (q (w 0x2c0208007023e 0x5c3f3805c800f 0xac00380410382 0x1643f3864c801f) (w 0x3c017803b0396 0x65c0494011800e 0x1c00080110027 0x206402c87e68023)) (q (w 0x1c251868b0396 0xbc00887f10082 0x52007c007001e 0x52402081c1002e) (w 0x460158007001e 0x5600380590395 0xec00a88230c99 0x44017800f0292))))))) (q (q (q (q (w 0x1c0008013000e 0x52400886450062 0x240148041001e 0x543284007800e) (w 0x2c0208007023e 0x1cc003c0010752 0x11bc233400f8082 0x16d2008c21d040a)) (q (w 0x1bd4008805704aa 0x263402081010002 0xbc428a84668023 0x4044c68011043a) (w 0x104080852b0082 0x3e003800f0066 0x4600589b1003d 0x1b4a007c007001e))) (q (q (w 0x4ec02087170072 0x24a44c64013801e 0xdc0d9401583ba 0x6600d81dc802f) (w 0x1d8200dc4cd0359 0x5c000800b001a 0x3c00380410036 0x19940f38646801b)) (q (w 0x360038041001a 0x105431084031285 0x1041ab876503d2 0x342868013001e) (w 0xc330400f800e 0xe006800f0cb2 0xc006c0070021 0xc00384ec8007)))) (q (q (q (w 0x1c020802d0a76 0x10401687210006 0x1a42001c003000e 0xeec00a400f80fa) (w 0xc000804108ae 0x3e003800f03ce 0x1992008c4570005 0x6cc09784a1006e)) (q (w 0xc0038041107e 0x360068011001e 0x404043830b025d 0x10400180010776) (w 0x3e005800d000e 0x4bc00580190041 0x341dd81010052 0x1c02080030002))) (q (q (w 0xa400480b1001e 0x91c3ae400b801a 0x1c0208085000a 0x3400480290162) (w 0xeec080812f0016 0x10400380030002 0x1041dd81010e42 0x10c00180070002)) (w 0x3a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h95 h97 h103 h104 h108 h114 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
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
  have u171 := (R Z3724 u216 216)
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
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1142,(R Z2381 u126 126),Z3971⟩,⟨Z400,Z1395,(R (R Z2747 u119 119) u125 125),Z4063⟩,⟨Z657,(R u34 (R u1 Z1663 1) 34),(R u63 Z3126 63),(R Z4167 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2125 34),Z3813,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2511,Z3996⟩,⟨Z498,(R Z1442 u91 91),(R u63 Z2821 63),Z4091⟩,⟨Z720,(R u103 Z1880 103),(R u63 Z3232 63),Z720⟩,⟨Z940,(R (R Z2196 u59 59) u171 171),Z3903,Z940⟩⟩,⟨⟨(R u65 Z237 65),Z1229,(R (R Z2620 u59 59) u179 179),Z4020⟩,⟨(R Z559 u91 91),Z1503,Z2921,Z4127⟩,⟨Z783,(R u98 Z1949 98),(R u63 Z3274 63),Z783⟩,⟨(R u82 Z1012 82),(R u108 (R Z2270 u100 100) 108),Z3924,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,(R u82 Z1316 82),Z2682,(R Z4041 u91 91)⟩,⟨Z618,(R u127 (R u95 Z1595 95) 127),Z2990,Z4149⟩,⟨Z805,(R u104 (R Z2063 u100 100) 104),Z3517,Z805⟩,⟨(R u18 Z1081 18),Z2331,Z3945,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u151 151),(R u63 Z2394 63),Z3976⟩,⟨(R u65 Z437 65),Z1401,(R (R Z2752 u119 119) u125 125),Z4069⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R u63 Z3136 63),Z663⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2151 98),Z3848,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z172,Z1203,(R (R Z2537 u97 97) u114 114),Z4005⟩,⟨Z519,Z1465,Z2863,(R Z4101 u126 126)⟩,⟨(R u95 Z753 95),(R u103 Z1893 103),(R u63 Z3239 63),(R u95 Z753 95)⟩,⟨(R Z964 u91 91),Z2211,Z3909,(R Z964 u91 91)⟩⟩,⟨⟨Z275,Z1236,(R (R Z2642 u119 119) u123 123),Z4026⟩,⟨(R (R Z588 u44 44) u140 140),Z1509,(R (R Z2935 u59 59) u185 185),Z4131⟩,⟨Z787,(R u103 Z1997 103),Z3327,Z787⟩,⟨Z1038,(R Z2297 u173 173),Z3930,Z1038⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1325 82),Z2700,(R Z4047 u91 91)⟩,⟨Z632,Z1617,Z3007,Z4155⟩,⟨Z812,Z2091,Z3553,Z812⟩,⟨(R u82 Z1103 82),Z2337,Z3956,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1178 u119 119),(R (R (R Z2456 u40 40) u44 44) u176 176),(R Z3980 u126 126)⟩,⟨(R u65 Z447 65),Z1413,Z2782,Z4074⟩,⟨(R Z695 u142 142),(R u103 Z1789 103),(R u63 Z3140 63),(R Z695 u142 142)⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z2158 98) 108),Z3868,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1216,(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨Z531,(R (R Z1473 u31 31) u157 157),(R (R Z2884 u40 40) u184 184),Z4118⟩,⟨(R u95 Z767 95),(R u104 (R u98 Z1932 98) 104),(R u63 Z3266 63),(R u95 Z767 95)⟩,⟨(R u18 Z981 18),(R u108 Z2253 108),Z3915,(R u18 Z981 18)⟩⟩,⟨⟨Z293,Z1268,Z2647,Z4031⟩,⟨(R u108 Z595 108),Z1529,(R (R Z2959 u123 123) u125 125),Z4136⟩,⟨Z791,(R u104 (R u103 Z2041 103) 104),Z3418,Z791⟩,⟨Z1058,Z2320,Z3936,Z1058⟩⟩,⟨⟨(R u103 Z346 103),(R u82 Z1334 82),Z2713,Z4051⟩,⟨Z646,(R (R Z1630 u31 31) u160 160),Z3071,Z4159⟩,⟨Z819,Z2097,Z3632,Z819⟩,⟨(R u82 Z1114 82),Z2345,Z3961,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1188,(R u108 (R u104 Z2472 104) 108),Z3987⟩,⟨Z455,Z1437,(R u63 Z2808 63),(R Z4078 u126 126)⟩,⟨Z714,(R (R Z1796 u97 97) u100 100),Z3192,Z714⟩,⟨Z917,Z2183,Z3899,Z917⟩⟩,⟨⟨(R u65 Z225 65),Z1225,Z2595,(R Z4016 u126 126)⟩,⟨Z545,(R Z1498 u125 125),(R u104 Z2904 104),Z4122⟩,⟨Z779,(R u104 (R u98 Z1942 98) 104),(R u63 Z3270 63),Z779⟩,⟨(R u82 Z1000 82),(R u108 Z2261 108),Z3919,(R u82 Z1000 82)⟩⟩,⟨⟨Z314,(R Z1283 u91 91),Z2655,(R Z4035 u91 91)⟩,⟨Z605,(R u127 (R u95 Z1583 95) 127),Z2965,(R Z4140 u126 126)⟩,⟨Z795,(R u104 Z2051 104),Z3493,Z795⟩,⟨Z1069,(R (R Z2326 u111 111) u125 125),Z3940,Z1069⟩⟩,⟨⟨Z391,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2726 u181 181),Z4059⟩,⟨Z652,(R u95 Z1635 95),(R (R (R Z3096 u44 44) u59 59) u188 188),Z4163⟩,⟨(R u18 (R u1 Z833 1) 18),Z2109,Z3697,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1126,Z2362,Z3965,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u151 151),(R u63 Z2385 63),Z3972⟩,⟨(R u1 Z414 1),Z1398,(R (R Z2748 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),(R u63 Z3127 63),Z658⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2137 34),Z3817,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,Z2512,Z3997⟩,⟨(R Z510 u66 66),(R Z1444 u91 91),(R u63 Z2824 63),Z4093⟩,⟨Z721,(R u103 Z1881 103),(R u63 Z3234 63),Z721⟩,⟨Z950,(R u108 Z2198 108),Z3904,Z950⟩⟩,⟨⟨(R u65 Z238 65),Z1230,Z2623,Z4023⟩,⟨(R Z562 u91 91),Z1504,Z2922,Z4128⟩,⟨Z784,(R u104 (R u103 Z1985 103) 104),Z3317,Z784⟩,⟨Z1023,(R u108 (R Z2271 u100 100) 108),Z3925,Z1023⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1319 82),Z2691,(R Z4044 u91 91)⟩,⟨Z621,(R u127 (R u95 Z1599 95) 127),Z2991,(R Z4151 u126 126)⟩,⟨Z807,Z2064,Z3521,Z807⟩,⟨(R u18 Z1082 18),Z2332,Z3946,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1166 95),(R u63 Z2398 63),Z3977⟩,⟨(R u65 Z440 65),Z1402,Z2753,Z4070⟩,⟨Z664,(R u98 Z1739 98),(R u63 Z3137 63),Z664⟩,⟨(R u82 Z901 82),(R u98 Z2152 98),Z3849,(R u82 Z901 82)⟩⟩,⟨⟨Z175,Z1210,(R (R Z2538 u97 97) u114 114),Z4006⟩,⟨Z522,(R (R Z1469 u31 31) u157 157),(R (R Z2880 u40 40) u184 184),Z4114⟩,⟨(R u95 Z758 95),(R u103 Z1894 103),(R u63 Z3244 63),(R u95 Z758 95)⟩,⟨(R Z967 u91 91),(R (R Z2222 u111 111) u123 123),Z3912,(R Z967 u91 91)⟩⟩,⟨⟨Z282,Z1247,(R Z2643 u119 119),Z4028⟩,⟨(R (R Z590 u44 44) u140 140),Z1510,(R (R Z2938 u59 59) u185 185),(R Z4132 u126 126)⟩,⟨Z788,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3328,Z788⟩,⟨Z1046,(R Z2299 u173 173),Z3931,Z1046⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1328 82),Z2703,(R Z4048 u91 91)⟩,⟨Z633,Z1623,(R (R Z3012 u114 114) u126 126),Z4156⟩,⟨Z814,Z2093,Z3559,Z814⟩,⟨(R u82 Z1108 82),Z2339,Z3957,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,(R (R Z2458 u44 44) u176 176),Z3982⟩,⟨(R u65 Z449 65),Z1432,Z2783,Z4075⟩,⟨Z702,(R u103 Z1790 103),Z3184,Z702⟩,⟨(R u82 Z907 82),(R u98 Z2160 98),Z3895,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1222,(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨Z539,(R u95 Z1484 95),(R u104 Z2897 104),Z4119⟩,⟨(R Z772 u111 111),(R u98 Z1936 98),(R u63 Z3267 63),(R Z772 u111 111)⟩,⟨(R u82 Z997 82),(R u108 Z2255 108),Z3916,(R u82 Z997 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1271,Z2652,Z4032⟩,⟨Z599,Z1538,(R (R Z2960 u123 123) u125 125),Z4137⟩,⟨Z792,(R u104 (R u103 Z2045 103) 104),Z3488,Z792⟩,⟨Z1059,(R (R Z2323 u111 111) u125 125),Z3937,Z1059⟩⟩,⟨⟨Z380,Z1337,(R Z2721 u181 181),Z4054⟩,⟨Z648,(R (R Z1631 u31 31) u160 160),(R (R (R Z3092 u44 44) u59 59) u188 188),Z4160⟩,⟨Z820,Z2102,Z3637,Z820⟩,⟨(R u82 Z1115 82),Z2356,Z3962,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1190,(R u108 (R u104 Z2479 104) 108),Z3988⟩,⟨(R Z484 u2 2),Z1438,(R u63 Z2811 63),Z4081⟩,⟨Z717,(R u34 Z1815 34),(R Z3199 u190 190),Z717⟩,⟨Z922,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3900,Z922⟩⟩,⟨⟨(R u65 Z227 65),Z1226,Z2606,(R Z4017 u91 91)⟩,⟨Z547,Z1500,(R (R Z2907 u119 119) u128 128),(R Z4123 u126 126)⟩,⟨Z780,(R u104 (R u98 Z1943 98) 104),(R u63 Z3271 63),Z780⟩,⟨(R u82 Z1007 82),(R u108 Z2262 108),Z3921,(R u82 Z1007 82)⟩⟩,⟨⟨Z317,(R Z1287 u91 91),Z2656,(R Z4036 u91 91)⟩,⟨(R u108 Z607 108),(R u127 (R u95 Z1588 95) 127),Z2966,Z4141⟩,⟨Z796,(R u104 Z2052 104),Z3496,Z796⟩,⟨Z1070,(R (R Z2328 u111 111) u125 125),Z3942,Z1070⟩⟩,⟨⟨(R u104 Z395 104),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2732,Z4060⟩,⟨Z653,(R u95 Z1637 95),(R u108 Z3111 108),(R Z4164 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2111 u97 97),Z3756,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,Z2364,Z3966,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u151 151),(R u63 Z2388 63),Z3973⟩,⟨(R u1 Z426 1),Z1399,(R Z2749 u119 119),Z4065⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),(R u63 Z3128 63),Z659⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z2145 98) 108),Z3821,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1200,Z2513,Z3998⟩,⟨Z512,Z1447,(R Z2829 u39 39),Z4095⟩,⟨Z723,Z1886,(R u63 Z3235 63),Z723⟩,⟨Z953,(R u108 Z2200 108),Z3907,Z953⟩⟩,⟨⟨(R u65 Z239 65),Z1231,Z2636,Z4024⟩,⟨(R Z564 u91 91),Z1507,(R (R Z2933 u59 59) u185 185),Z4129⟩,⟨Z785,(R u104 (R u103 Z1988 103) 104),Z3318,Z785⟩,⟨Z1025,(R u108 (R Z2275 u100 100) 108),Z3926,Z1025⟩⟩,⟨⟨(R u103 Z335 103),(R u82 Z1322 82),(R (R Z2696 u100 100) u114 114),(R Z4045 u91 91)⟩,⟨Z628,(R u95 (R Z1600 u91 91) 95),Z2994,Z4153⟩,⟨Z808,Z2076,Z3525,Z808⟩,⟨(R u18 Z1083 18),Z2333,Z3950,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1169 95),(R u63 Z2401 63),Z3978⟩,⟨(R u65 Z443 65),Z1403,Z2755,Z4071⟩,⟨Z665,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R u63 Z3138 63),Z665⟩,⟨(R u82 Z902 82),(R u108 (R u98 Z2154 98) 108),Z3854,(R u82 Z902 82)⟩⟩,⟨⟨Z184,Z1211,(R (R Z2539 u97 97) u114 114),Z4008⟩,⟨Z524,(R (R Z1470 u31 31) u157 157),(R Z2881 u184 184),Z4115⟩,⟨Z761,Z1898,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),Z761⟩,⟨(R u18 Z971 18),(R u108 Z2250 108),Z3913,(R u18 Z971 18)⟩⟩,⟨⟨Z287,Z1248,(R (R Z2645 u119 119) u123 123),Z4029⟩,⟨Z593,Z1512,Z2947,Z4133⟩,⟨Z789,(R u104 (R u103 Z2039 103) 104),Z3412,Z789⟩,⟨Z1048,(R Z2300 u173 173),Z3934,Z1048⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1329 82),Z2704,(R (R Z4049 u91 91) u126 126)⟩,⟨Z634,(R (R Z1628 u31 31) u160 160),(R (R Z3016 u114 114) u126 126),(R Z4157 u126 126)⟩,⟨Z815,Z2094,Z3560,Z815⟩,⟨(R u82 Z1109 82),Z2341,Z3958,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1184,(R (R Z2459 u40 40) u176 176),(R Z3984 u91 91)⟩,⟨(R u65 Z450 65),Z1433,(R (R Z2804 u114 114) u126 126),Z4076⟩,⟨Z703,(R u103 Z1791 103),Z3186,Z703⟩,⟨(R u82 Z910 82),(R u98 Z2161 98),Z3896,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1223,(R u34 (R u18 Z2561 18) 34),Z4014⟩,⟨Z542,(R u95 Z1485 95),Z2898,Z4120⟩,⟨Z777,(R u98 Z1937 98),(R u63 Z3268 63),Z777⟩,⟨(R u82 Z998 82),(R u108 Z2256 108),(R Z3917 u126 126),(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1280,Z2653,(R Z4033 u126 126)⟩,⟨(R u108 Z600 108),Z1540,(R (R Z2961 u123 123) u125 125),Z4138⟩,⟨Z793,(R u104 (R u103 Z2046 103) 104),Z3489,Z793⟩,⟨Z1064,(R Z2324 u111 111),Z3938,Z1064⟩⟩,⟨⟨(R u104 Z383 104),Z1349,(R Z2722 u181 181),Z4055⟩,⟨Z650,(R u95 Z1633 95),(R (R Z3093 u59 59) u188 188),(R Z4161 u126 126)⟩,⟨Z823,Z2103,Z3641,Z823⟩,⟨(R u82 Z1119 82),Z2357,Z3963,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,Z2488,Z3991⟩,⟨Z486,Z1439,(R u63 Z2815 63),Z4083⟩,⟨Z718,Z1852,(R Z3200 u190 190),Z718⟩,⟨Z934,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3901 u91 91),Z934⟩⟩,⟨⟨(R u65 Z231 65),Z1227,Z2613,Z4018⟩,⟨Z551,Z1501,Z2912,Z4124⟩,⟨Z781,(R u104 (R u98 Z1944 98) 104),(R u63 Z3272 63),Z781⟩,⟨(R u82 Z1008 82),(R u108 Z2265 108),Z3922,(R u82 Z1008 82)⟩⟩,⟨⟨Z328,(R u18 Z1297 18),Z2678,(R Z4039 u91 91)⟩,⟨(R u108 Z611 108),(R u127 (R u95 Z1589 95) 127),Z2972,Z4143⟩,⟨Z797,(R u104 Z2053 104),Z3498,Z797⟩,⟨Z1072,Z2329,Z3943,Z1072⟩⟩,⟨⟨(R u104 Z398 104),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2733,Z4061⟩,⟨Z654,(R u95 Z1640 95),(R (R Z3119 u123 123) u128 128),Z4165⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2112 u97 97),Z3765,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1133,Z2368,Z3967,Z1133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u151 151),(R u63 Z2392 63),Z3975⟩,⟨(R u65 Z434 65),Z1400,(R (R Z2750 u119 119) u125 125),Z4068⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),Z660⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),Z3823,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1202,Z2525,Z4000⟩,⟨Z518,Z1454,Z2859,Z4099⟩,⟨Z724,(R u103 Z1892 103),(R u63 Z3238 63),Z724⟩,⟨Z962,(R u108 Z2205 108),Z3908,Z962⟩⟩,⟨⟨Z262,Z1235,(R (R Z2641 u119 119) u123 123),Z4025⟩,⟨Z565,Z1508,(R (R Z2934 u59 59) u185 185),Z4130⟩,⟨Z786,(R u104 (R u103 Z1991 103) 104),Z3324,Z786⟩,⟨Z1037,Z2276,Z3929,Z1037⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1323 82),(R (R Z2699 u100 100) u114 114),(R Z4046 u91 91)⟩,⟨Z630,Z1606,Z2995,Z4154⟩,⟨Z810,Z2086,Z3551,Z810⟩,⟨(R u18 Z1087 18),Z2335,Z3952,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1172 95),Z2435,Z3979⟩,⟨(R u65 Z446 65),Z1404,Z2776,Z4073⟩,⟨Z670,Z1746,(R u63 Z3139 63),Z670⟩,⟨(R u82 Z903 82),(R u108 (R u98 Z2157 98) 108),Z3866,(R u82 Z903 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1212,(R u34 (R u18 Z2551 18) 34),Z4009⟩,⟨Z529,(R (R Z1471 u31 31) u157 157),(R (R Z2883 u40 40) u184 184),Z4116⟩,⟨(R u95 Z762 95),(R Z1903 u97 97),(R u63 Z3265 63),(R u95 Z762 95)⟩,⟨(R u18 Z972 18),(R u108 Z2252 108),Z3914,(R u18 Z972 18)⟩⟩,⟨⟨Z288,Z1260,(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z594,Z1516,Z2958,Z4135⟩,⟨Z790,(R u104 (R u103 Z2040 103) 104),Z3417,Z790⟩,⟨Z1053,(R Z2302 u173 173),Z3935,Z1053⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1332 82),Z2709,Z4050⟩,⟨Z645,(R (R Z1629 u31 31) u160 160),(R (R Z3017 u114 114) u126 126),Z4158⟩,⟨Z817,Z2096,Z3613,Z817⟩,⟨(R u82 Z1113 82),Z2343,(R Z3960 u126 126),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1185,(R (R (R Z2460 u40 40) u44 44) u176 176),Z3986⟩,⟨(R u65 Z452 65),Z1436,(R (R Z2805 u114 114) u126 126),Z4077⟩,⟨Z705,Z1792,Z3187,Z705⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2170,Z3897,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,Z2594,(R Z4015 u126 126)⟩,⟨Z543,(R u95 Z1487 95),(R u104 Z2901 104),Z4121⟩,⟨Z778,(R u98 Z1938 98),(R u63 Z3269 63),Z778⟩,⟨(R u82 Z999 82),(R u108 Z2259 108),Z3918,(R u82 Z999 82)⟩⟩,⟨⟨Z308,(R Z1282 u91 91),Z2654,(R Z4034 u91 91)⟩,⟨(R u108 Z601 108),(R Z1548 u126 126),(R (R Z2964 u123 123) u125 125),Z4139⟩,⟨Z794,(R u104 (R u103 Z2047 103) 104),Z3491,Z794⟩,⟨Z1065,(R (R Z2325 u111 111) u125 125),(R Z3939 u126 126),Z1065⟩⟩,⟨⟨Z385,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2724 u181 181),Z4056⟩,⟨Z651,(R u95 Z1634 95),(R (R (R Z3094 u44 44) u59 59) u188 188),Z4162⟩,⟨Z828,Z2106,Z3661,Z828⟩,⟨(R u82 Z1120 82),Z2359,(R Z3964 u91 91),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1192,Z2499,Z3995⟩,⟨Z497,(R Z1441 u91 91),(R u63 Z2817 63),Z4085⟩,⟨Z719,(R Z1874 u39 39),(R Z3201 u190 190),Z719⟩,⟨Z935,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3902,Z935⟩⟩,⟨⟨(R u65 Z232 65),Z1228,(R (R Z2616 u59 59) u179 179),Z4019⟩,⟨Z556,Z1502,Z2919,Z4125⟩,⟨Z782,(R u98 Z1948 98),(R u63 Z3273 63),Z782⟩,⟨(R u82 Z1011 82),(R u108 Z2268 108),(R Z3923 u91 91),(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1303 18),Z2680,(R Z4040 u91 91)⟩,⟨Z612,(R u127 (R u95 Z1594 95) 127),Z2989,Z4145⟩,⟨Z804,(R u104 Z2057 104),Z3500,Z804⟩,⟨(R u18 Z1077 18),Z2330,(R Z3944 u91 91),(R u18 Z1077 18)⟩⟩,⟨⟨(R u104 Z399 104),Z1394,Z2745,Z4062⟩,⟨Z656,(R Z1658 u128 128),(R u63 Z3125 63),(R Z4166 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2114 u97 97),Z3774,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1136,Z2370,Z3970,Z1136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
